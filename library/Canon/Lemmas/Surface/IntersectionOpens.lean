/-
Isotopies with compact support of an open subset, extended to the whole space.
-/
import Canon.Lemmas.Surface.Intersection
import Mathlib.Topology.Sets.Opens

/-!
# Isotopies with compact support of an open subset

An isotopy with compact support of an open subset `U` of a Hausdorff space `X` extends to an
isotopy with compact support of `X` which fixes every point outside `U`.  Hence a pair of
subsets of `U`, each enlarged by points outside `U`, has in `X` at most the geometric
intersection number which the two subsets have in `U`: removing points from a surface does not
lower intersection numbers.

## Main results

* `Surface.continuous_extendOpens`: the extension by the identity of a continuous family of maps
  of `U` which are the identity outside a compact subset is continuous.
* `Surface.IsotopicWithCompactSupport.image_opens_union`: subsets isotopic with compact support
  in `U` stay so in `X`, together with any points outside `U`.
* `Surface.geometricIntersection_image_opens_union_le`: the intersection number in `X` of two
  subsets of `U`, each enlarged by points outside `U`, is at most their intersection number in
  `U`.
-/

open Set Topology

namespace Surface

variable {X : Type*} [TopologicalSpace X]

open Classical in
/-- The extension to the whole space, by the identity, of a map of an open subset `U` to
itself. -/
noncomputable def extendOpens (U : TopologicalSpace.Opens X) (f : U → U) (x : X) : X :=
  if hx : x ∈ U then (f ⟨x, hx⟩ : X) else x

/-- At a point `x` of `U`, the extension `extendOpens U f` takes the value `f x`. -/
theorem extendOpens_of_mem (U : TopologicalSpace.Opens X) (f : U → U) {x : X} (hx : x ∈ U) :
    extendOpens U f x = f ⟨x, hx⟩ := by
  unfold extendOpens
  rw [dif_pos hx]

/-- On the points of `U`, the extension `extendOpens U f` agrees with `f`. -/
@[simp]
theorem extendOpens_coe (U : TopologicalSpace.Opens X) (f : U → U) (x : U) :
    extendOpens U f x = f x :=
  extendOpens_of_mem U f x.2

/-- The extension `extendOpens U f` fixes every point outside `U`. -/
theorem extendOpens_of_notMem (U : TopologicalSpace.Opens X) (f : U → U) {x : X} (hx : x ∉ U) :
    extendOpens U f x = x := by
  unfold extendOpens
  rw [dif_neg hx]

/-- The extension of a map which is the identity outside a subset `S` of `U` is the identity
outside the image of `S` in the whole space. -/
theorem extendOpens_of_notMem_image (U : TopologicalSpace.Opens X) (f : U → U) {S : Set U}
    (hf : ∀ x ∉ S, f x = x) {x : X} (hx : x ∉ ((↑) : U → X) '' S) : extendOpens U f x = x := by
  by_cases hxU : x ∈ U
  · rw [extendOpens_of_mem U f hxU, hf ⟨x, hxU⟩ fun h => hx ⟨⟨x, hxU⟩, h, rfl⟩]
  · exact extendOpens_of_notMem U f hxU

/-- **Extension by the identity is continuous.**  Let `h p`, for `p` in a space `T`, be maps of
an open subset `U` of a Hausdorff space to itself, jointly continuous and all equal to the
identity outside one compact subset of `U`.  Then their extensions by the identity are jointly
continuous. -/
theorem continuous_extendOpens [T2Space X] {T : Type*} [TopologicalSpace T]
    (U : TopologicalSpace.Opens X) (h : T → U → U)
    (hc : Continuous fun p : T × U => h p.1 p.2) {S : Set U} (hS : IsCompact S)
    (hsupp : ∀ t, ∀ x ∉ S, h t x = x) :
    Continuous fun p : T × X => extendOpens U (h p.1) p.2 := by
  have hK : IsClosed (((↑) : U → X) '' S) := (hS.image continuous_subtype_val).isClosed
  rw [continuous_iff_continuousAt]
  rintro ⟨t, x⟩
  by_cases hx : x ∈ U
  · -- near a point of `U` the extension is the given family
    have he : IsOpenEmbedding (Prod.map (id : T → T) ((↑) : U → X)) :=
      IsOpenEmbedding.id.prodMap U.isOpen.isOpenEmbedding_subtypeVal
    have hcomp : Continuous ((fun p : T × X => extendOpens U (h p.1) p.2) ∘
        Prod.map (id : T → T) ((↑) : U → X)) := by
      have : ((fun p : T × X => extendOpens U (h p.1) p.2) ∘
          Prod.map (id : T → T) ((↑) : U → X)) = fun p : T × U => ((h p.1 p.2 : U) : X) := by
        funext p
        simp
      rw [this]
      exact continuous_subtype_val.comp hc
    exact (he.continuousAt_iff (x := (t, (⟨x, hx⟩ : U)))).1 hcomp.continuousAt
  · -- near a point outside `U` the extension is the identity
    have hxK : x ∉ ((↑) : U → X) '' S := fun ⟨y, _, hy⟩ => hx (hy ▸ y.2)
    have hev : (fun p : T × X => extendOpens U (h p.1) p.2) =ᶠ[𝓝 (t, x)] Prod.snd := by
      have hopen : IsOpen {p : T × X | p.2 ∉ ((↑) : U → X) '' S} :=
        hK.isOpen_compl.preimage continuous_snd
      filter_upwards [hopen.mem_nhds (show (t, x) ∈ {p : T × X | p.2 ∉ ((↑) : U → X) '' S}
        from hxK)] with p hp
      exact extendOpens_of_notMem_image U (h p.1) (hsupp p.1) hp
    exact continuousAt_snd.congr hev.symm

/-- A homeomorphism of `U` which is the identity outside a subset `S` has an inverse which is the
identity outside `S`. -/
theorem symm_apply_eq_of_notMem {U : Type*} [TopologicalSpace U] (f : U ≃ₜ U) {S : Set U}
    (hf : ∀ x ∉ S, f x = x) {x : U} (hx : x ∉ S) : f.symm x = x := by
  rw [Homeomorph.symm_apply_eq]
  exact (hf x hx).symm

/-- The extension by the identity of a homeomorphism of an open subset `U` of a Hausdorff space
which is the identity outside a compact subset of `U`: a homeomorphism of the whole space. -/
noncomputable def extendHomeomorph [T2Space X] (U : TopologicalSpace.Opens X) (f : U ≃ₜ U)
    {S : Set U} (hS : IsCompact S) (hf : ∀ x ∉ S, f x = x) : X ≃ₜ X where
  toFun := extendOpens U f
  invFun := extendOpens U f.symm
  left_inv x := by
    by_cases hx : x ∈ U
    · rw [extendOpens_of_mem U f hx, extendOpens_coe, Homeomorph.symm_apply_apply]
    · rw [extendOpens_of_notMem U f hx, extendOpens_of_notMem U _ hx]
  right_inv x := by
    by_cases hx : x ∈ U
    · rw [extendOpens_of_mem U _ hx, extendOpens_coe, Homeomorph.apply_symm_apply]
    · rw [extendOpens_of_notMem U _ hx, extendOpens_of_notMem U f hx]
  continuous_toFun := by
    have h := continuous_extendOpens (T := Unit) U (fun _ => f)
      (f.continuous.comp continuous_snd) hS fun _ => hf
    exact h.comp (Continuous.prodMk_right ())
  continuous_invFun := by
    have h := continuous_extendOpens (T := Unit) U (fun _ => f.symm)
      (f.symm.continuous.comp continuous_snd) hS fun _ x hx => symm_apply_eq_of_notMem f hf hx
    exact h.comp (Continuous.prodMk_right ())

/-- The homeomorphism `extendHomeomorph U f hS hf` acts on points as `extendOpens U f`. -/
@[simp]
theorem extendHomeomorph_apply [T2Space X] (U : TopologicalSpace.Opens X) (f : U ≃ₜ U)
    {S : Set U} (hS : IsCompact S) (hf : ∀ x ∉ S, f x = x) (x : X) :
    extendHomeomorph U f hS hf x = extendOpens U f x :=
  rfl

/-- **Isotopies of an open subset extend.**  Subsets of an open subset `U` of a Hausdorff space
`X` which are isotopic with compact support in `U` are isotopic with compact support in `X`, and
the isotopy fixes every point outside `U`: so they stay isotopic after the same set `P` of
points outside `U` is added to both. -/
theorem IsotopicWithCompactSupport.image_opens_union [T2Space X] {U : TopologicalSpace.Opens X}
    {K K' : Set U} (h : IsotopicWithCompactSupport K K') {P : Set X}
    (hP : Disjoint P (U : Set X)) :
    IsotopicWithCompactSupport (((↑) : U → X) '' K ∪ P) (((↑) : U → X) '' K' ∪ P) := by
  obtain ⟨h, hc, h0, ⟨S, hS, hsupp⟩, h1⟩ := h
  refine ⟨fun t => extendHomeomorph U (h t) hS (hsupp t), ?_, ?_,
    ⟨((↑) : U → X) '' S, hS.image continuous_subtype_val, ?_⟩, ?_⟩
  · exact continuous_extendOpens U (fun t => h t) hc hS hsupp
  · ext x
    by_cases hx : x ∈ U
    · simp [extendOpens_of_mem U _ hx, h0]
    · simp [extendOpens_of_notMem U _ hx]
  · intro t x hx
    exact extendOpens_of_notMem_image U (h t) (hsupp t) hx
  · rw [image_union, ← h1]
    congr 1
    · ext x
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨h 1 y, ⟨y, hy, rfl⟩, by simp⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨y, ⟨y, hy, rfl⟩, by simp⟩
    · ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hyU : y ∉ U := fun hyU => (Set.disjoint_left.1 hP hy) hyU
        simpa [extendOpens_of_notMem U _ hyU] using hy
      · intro hx
        have hxU : x ∉ U := fun hxU => (Set.disjoint_left.1 hP hx) hxU
        exact ⟨x, hx, by simp [extendOpens_of_notMem U _ hxU]⟩

/-- **Removing points does not lower intersection numbers.**  Let `U` be an open subset of a
Hausdorff space `X`, let `α` and `β` be subsets of `U`, and let `P` and `Q` be disjoint sets of
points of `X` outside `U`.  The geometric intersection number in `X` of `α ∪ P` and `β ∪ Q` is at
most the geometric intersection number of `α` and `β` in `U`. -/
theorem geometricIntersection_image_opens_union_le [T2Space X] {U : TopologicalSpace.Opens X}
    (α β : Set U) {P Q : Set X} (hP : Disjoint P (U : Set X)) (hQ : Disjoint Q (U : Set X))
    (hPQ : Disjoint P Q) :
    geometricIntersection (((↑) : U → X) '' α ∪ P) (((↑) : U → X) '' β ∪ Q) ≤
      geometricIntersection α β := by
  refine le_geometricIntersection fun α' β' hα hβ => ?_
  refine (geometricIntersection_le_encard_inter (hα.image_opens_union hP)
    (hβ.image_opens_union hQ)).trans ?_
  have hPU : ∀ (γ : Set U), Disjoint P (((↑) : U → X) '' γ) := fun γ =>
    hP.mono_right (by rintro _ ⟨y, -, rfl⟩; exact y.2)
  have hQU : ∀ (γ : Set U), Disjoint Q (((↑) : U → X) '' γ) := fun γ =>
    hQ.mono_right (by rintro _ ⟨y, -, rfl⟩; exact y.2)
  have e : (((↑) : U → X) '' α' ∪ P) ∩ (((↑) : U → X) '' β' ∪ Q) =
      ((↑) : U → X) '' (α' ∩ β') := by
    rw [union_inter_distrib_right, inter_union_distrib_left, inter_union_distrib_left,
      (hQU α').symm.inter_eq, (hPU β').inter_eq, hPQ.inter_eq, union_empty, union_empty,
      union_empty, image_inter Subtype.val_injective]
  rw [e, Subtype.val_injective.encard_image]

end Surface
