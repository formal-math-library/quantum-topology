/-
Extension by the identity of diffeomorphisms along an embedding of surfaces.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.SurfaceInjection
import Canon.Surface.MappingClassGroup

/-!
# Extension by the identity

Let `e : S → X` be a smooth injective map of surfaces with bijective differentials, `S` compact.
A diffeomorphism of `S` which is the identity near the boundary extends by the identity to a
diffeomorphism of `X`.

## Main definitions

* `StableMappingClass.nearFixing o`: the diffeomorphisms that are the identity near the boundary.
* `StableMappingClass.extendMap e f`: `e ∘ f ∘ e⁻¹` on the range of `e`, the identity elsewhere.
* `StableMappingClass.extendHom`: the extension as a homomorphism into the diffeomorphism group.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}

variable (o) in
/-- The diffeomorphisms of a surface with boundary which are the identity near the boundary. -/
def nearFixing : Subgroup (S ≃ₜ S) where
  carrier := {f | f ∈ Surface.diffeoGroup o (∅ : Set S) ∧
    ∀ b ∈ (𝓡∂ 2).boundary S, ∀ᶠ x in 𝓝 b, f x = x}
  one_mem' := ⟨one_mem _, fun _ _ => Eventually.of_forall fun _ => rfl⟩
  mul_mem' := fun {f g} hf hg => ⟨mul_mem hf.1 hg.1, fun b hb => by
    filter_upwards [hf.2 b hb, hg.2 b hb] with x hfx hgx
    change f (g x) = x
    rw [hgx, hfx]⟩
  inv_mem' := fun {f} hf => ⟨inv_mem hf.1, fun b hb => by
    filter_upwards [hf.2 b hb] with x hx
    change f.symm x = x
    rw [Homeomorph.symm_apply_eq, hx]⟩

/-- Diffeomorphisms that are the identity near the boundary belong to the diffeomorphism group. -/
theorem nearFixing_le : nearFixing o ≤ Surface.diffeoGroup o (∅ : Set S) := fun _ hf => hf.1

variable {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H'}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  {o' : Manifold.Orientation I' X}

open Classical in
/-- The self-map of `X` which is `e ∘ f ∘ e⁻¹` on the range of `e` and the identity elsewhere. -/
def extendMap (e : S → X) (f : S → S) : X → X := extend e (e ∘ f) id

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [TopologicalSpace X]
  [ChartedSpace H' X] in
/-- On the range of the embedding the extension is the given map. -/
theorem extendMap_apply {e : S → X} (he : Injective e) (f : S → S) (x : S) :
    extendMap e f (e x) = e (f x) :=
  he.extend_apply _ _ x

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [TopologicalSpace X]
  [ChartedSpace H' X] in
/-- Off the range of the embedding the extension is the identity. -/
theorem extendMap_of_notMem (e : S → X) (f : S → S) {y : X} (hy : y ∉ range e) :
    extendMap e f y = y :=
  extend_apply' _ _ _ hy

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [TopologicalSpace X]
  [ChartedSpace H' X] in
/-- Extension respects composition. -/
theorem extendMap_extendMap {e : S → X} (he : Injective e) (f g : S → S) (y : X) :
    extendMap e f (extendMap e g y) = extendMap e (f ∘ g) y := by
  by_cases hy : y ∈ range e
  · obtain ⟨x, rfl⟩ := hy
    simp [extendMap_apply he]
  · simp [extendMap_of_notMem e _ hy]

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [TopologicalSpace X]
  [ChartedSpace H' X] in
/-- The extension of a map that fixes every point is the identity. -/
theorem extendMap_of_forall_eq {e : S → X} (he : Injective e) {f : S → S} (hf : ∀ x, f x = x)
    (y : X) : extendMap e f y = y := by
  by_cases hy : y ∈ range e
  · obtain ⟨x, rfl⟩ := hy
    rw [extendMap_apply he, hf]
  · exact extendMap_of_notMem e f hy

variable [CompactSpace S] [T2Space X] {e : S → X}

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [IsManifold I' ∞ X] in
/-- Near the image of a boundary point the extension of a map that is the identity near the
boundary is the identity. -/
theorem extendMap_eventuallyEq_id_of_boundary (hec : Continuous e) (he : Injective e) {f : S → S}
    {b : S} (hf : ∀ᶠ x in 𝓝 b, f x = x) : extendMap e f =ᶠ[𝓝 (e b)] id := by
  obtain ⟨W, hW, hWo, hbW⟩ := eventually_nhds_iff.1 hf
  have hK : IsClosed (e '' Wᶜ) := (hWo.isClosed_compl.isCompact.image hec).isClosed
  have hb : e b ∉ e '' Wᶜ := fun ⟨w, hw, h⟩ => hw (he h ▸ hbW)
  filter_upwards [hK.isOpen_compl.mem_nhds hb] with y hy
  by_cases hyr : y ∈ range e
  · obtain ⟨x, rfl⟩ := hyr
    rw [extendMap_apply he, hW x (by_contra fun hx => hy ⟨x, hx, rfl⟩), id]
  · exact extendMap_of_notMem e f hyr

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [IsManifold I' ∞ X] in
/-- Away from the range the extension is the identity. -/
theorem extendMap_eventuallyEq_id_of_notMem (hec : Continuous e) (f : S → S) {y : X}
    (hy : y ∉ range e) : extendMap e f =ᶠ[𝓝 y] id := by
  filter_upwards [(isCompact_range hec).isClosed.isOpen_compl.mem_nhds hy] with z hz
  exact extendMap_of_notMem e f hz

omit [IsManifold (𝓡∂ 2) ∞ S] [IsManifold I' ∞ X] [CompactSpace S] [T2Space X] in
/-- At the image of an interior point the extension is `e ∘ f` after a local inverse of `e`. -/
theorem extendMap_eventuallyEq_localInverse (he : Injective e) (f : S → S) {x : S}
    (hloc : IsLocalDiffeomorphAt (𝓡∂ 2) I' ∞ e x) :
    extendMap e f =ᶠ[𝓝 (e x)] e ∘ f ∘ hloc.localInverse := by
  filter_upwards [hloc.localInverse.open_source.mem_nhds hloc.localInverse_mem_source] with y hy
  conv_lhs => rw [← hloc.localInverse_right_inv hy]
  rw [extendMap_apply he]
  rfl

omit [CompactSpace S] [T2Space X] in
/-- At interior points an immersion of surfaces is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_of_interior (hes : ContMDiff (𝓡∂ 2) I' ∞ e)
    (hed : ∀ x, Bijective (mfderiv (𝓡∂ 2) I' e x)) {x : S}
    (hx : (𝓡∂ 2).IsInteriorPoint x) : IsLocalDiffeomorphAt (𝓡∂ 2) I' ∞ e x :=
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hx
    (Eventually.of_forall fun y => hes y) (hed x)

/-- The three kinds of points of the target: at each of them the extension is, nearby, either the
identity or `e ∘ f` after a local inverse of `e`. -/
theorem extendMap_cases (hes : ContMDiff (𝓡∂ 2) I' ∞ e) (he : Injective e)
    (hed : ∀ x, Bijective (mfderiv (𝓡∂ 2) I' e x)) {f : S → S}
    (hf : ∀ b ∈ (𝓡∂ 2).boundary S, ∀ᶠ x in 𝓝 b, f x = x) (y : X) :
    extendMap e f =ᶠ[𝓝 y] id ∨ ∃ (x : S) (hloc : IsLocalDiffeomorphAt (𝓡∂ 2) I' ∞ e x),
      e x = y ∧ extendMap e f =ᶠ[𝓝 y] e ∘ f ∘ hloc.localInverse := by
  by_cases hy : y ∈ range e
  · obtain ⟨x, rfl⟩ := hy
    by_cases hx : x ∈ (𝓡∂ 2).boundary S
    · exact Or.inl (extendMap_eventuallyEq_id_of_boundary hes.continuous he (hf x hx))
    · rw [← (𝓡∂ 2).compl_interior, notMem_compl_iff] at hx
      exact Or.inr ⟨x, isLocalDiffeomorphAt_of_interior hes hed hx, rfl,
        extendMap_eventuallyEq_localInverse he f _⟩
  · exact Or.inl (extendMap_eventuallyEq_id_of_notMem hes.continuous f hy)

/-- The extension of a smooth map that is the identity near the boundary is smooth. -/
theorem contMDiff_extendMap (hes : ContMDiff (𝓡∂ 2) I' ∞ e) (he : Injective e)
    (hed : ∀ x, Bijective (mfderiv (𝓡∂ 2) I' e x)) {f : S → S}
    (hfs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f)
    (hf : ∀ b ∈ (𝓡∂ 2).boundary S, ∀ᶠ x in 𝓝 b, f x = x) :
    ContMDiff I' I' ∞ (extendMap e f) := fun y => by
  rcases extendMap_cases hes he hed hf y with h | ⟨x, hloc, rfl, h⟩
  · exact contMDiffAt_id.congr_of_eventuallyEq h
  · refine ContMDiffAt.congr_of_eventuallyEq ((hes _).comp (e x) ?_) h
    exact (hfs _).comp (e x) hloc.localInverse_contMDiffAt

/-- The extension preserves orientation. -/
theorem preserves_extendMap (hes : ContMDiff (𝓡∂ 2) I' ∞ e) (he : Injective e)
    (hed : ∀ x, Bijective (mfderiv (𝓡∂ 2) I' e x)) (heo : o.Preserves o' e) {f : S → S}
    (hfs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f) (hfo : o.Preserves o f)
    (hf : ∀ b ∈ (𝓡∂ 2).boundary S, ∀ᶠ x in 𝓝 b, f x = x) :
    o'.Preserves o' (extendMap e f) := fun y => by
  rcases extendMap_cases hes he hed hf y with h | ⟨x, hloc, rfl, h⟩
  · exact (o'.preservesAt_id y).congr_of_eventuallyEq h.symm
  · refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ h.symm
    have hψ : MDifferentiableAt I' (𝓡∂ 2) hloc.localInverse (e x) :=
      hloc.localInverse_mdifferentiableAt (by simp)
    have hli : o'.PreservesAt o hloc.localInverse (e x) :=
      Manifold.Orientation.PreservesAt.of_comp_right (heo x)
        ((o.preservesAt_id x).congr_of_eventuallyEq hloc.localInverse_eventuallyEq_left.symm) hψ
        ((hes x).mdifferentiableAt (by simp))
    have hfd : MDifferentiableAt I' (𝓡∂ 2) (f ∘ hloc.localInverse) (e x) :=
      ((hfs _).mdifferentiableAt (by simp)).comp (e x) hψ
    exact Manifold.Orientation.PreservesAt.comp (f := f ∘ hloc.localInverse) (g := e) (heo _)
      ((hfo _).comp hli ((hfs _).mdifferentiableAt (by simp)) hψ)
      ((hes _).mdifferentiableAt (by simp)) hfd

omit [IsManifold I' ∞ X] [CompactSpace S] [T2Space X] in
/-- The extension fixes the boundary of the target. -/
theorem extendMap_boundary (hec : Continuous e) (he : Injective e) {f : S → S}
    (hf : ∀ b ∈ (𝓡∂ 2).boundary S, ∀ᶠ x in 𝓝 b, f x = x) {y : X} (hy : y ∈ I'.boundary X) :
    extendMap e f y = y := by
  by_cases hyr : y ∈ range e
  · obtain ⟨x, rfl⟩ := hyr
    by_cases hx : x ∈ (𝓡∂ 2).boundary S
    · rw [extendMap_apply he, (hf x hx).self_of_nhds]
    · rw [← (𝓡∂ 2).compl_interior, notMem_compl_iff] at hx
      have h : e x ∈ I'.interior X :=
        Manifold.isInteriorPoint_of_continuous_injective hec he hx
      rw [← I'.compl_interior] at hy
      exact absurd h hy
  · exact extendMap_of_notMem e f hyr

/-- The extension by the identity of a diffeomorphism which is the identity near the boundary, as
a homeomorphism. -/
def extendHomeo (hes : ContMDiff (𝓡∂ 2) I' ∞ e) (he : Injective e)
    (hed : ∀ x, Bijective (mfderiv (𝓡∂ 2) I' e x)) (f : nearFixing o) : X ≃ₜ X where
  toFun := extendMap e (f : S ≃ₜ S)
  invFun := extendMap e (f : S ≃ₜ S).symm
  left_inv y := by
    rw [extendMap_extendMap he]
    exact extendMap_of_forall_eq he (f : S ≃ₜ S).symm_apply_apply y
  right_inv y := by
    rw [extendMap_extendMap he]
    exact extendMap_of_forall_eq he (f : S ≃ₜ S).apply_symm_apply y
  continuous_toFun := (contMDiff_extendMap hes he hed f.2.1.1.1.1 f.2.2).continuous
  continuous_invFun :=
    (contMDiff_extendMap hes he hed (inv_mem f.2).1.1.1.1 (inv_mem f.2).2).continuous

/-- **Extension by the identity.**  Along an orientation-preserving embedding the diffeomorphisms
that are the identity near the boundary act by diffeomorphisms of the target fixing its
boundary. -/
def extendHom (hes : ContMDiff (𝓡∂ 2) I' ∞ e) (he : Injective e)
    (hed : ∀ x, Bijective (mfderiv (𝓡∂ 2) I' e x)) (heo : o.Preserves o' e) :
    nearFixing o →* Surface.diffeoGroup o' (∅ : Set X) where
  toFun f := ⟨extendHomeo hes he hed f,
    ⟨⟨contMDiff_extendMap hes he hed f.2.1.1.1.1 f.2.2,
      contMDiff_extendMap hes he hed (inv_mem f.2).1.1.1.1 (inv_mem f.2).2,
      preserves_extendMap hes he hed heo f.2.1.1.1.1 f.2.1.1.1.2.2 f.2.2⟩,
      fun _ hy => extendMap_boundary hes.continuous he f.2.2 hy⟩, image_empty _⟩
  map_one' := Subtype.ext (Homeomorph.ext fun y => extendMap_of_forall_eq he (fun _ => rfl) y)
  map_mul' f g := Subtype.ext (Homeomorph.ext fun y => by
    change extendMap e ((f : S ≃ₜ S) ∘ (g : S ≃ₜ S)) y =
      extendMap e (f : S ≃ₜ S) (extendMap e (g : S ≃ₜ S) y)
    exact (extendMap_extendMap he _ _ y).symm)

/-- The extension as a function. -/
theorem coe_extendHom (hes : ContMDiff (𝓡∂ 2) I' ∞ e) (he : Injective e)
    (hed : ∀ x, Bijective (mfderiv (𝓡∂ 2) I' e x)) (heo : o.Preserves o' e) (f : nearFixing o) :
    ⇑(extendHom hes he hed heo f : X ≃ₜ X) = extendMap e (f : S ≃ₜ S) :=
  rfl

end StableMappingClass
