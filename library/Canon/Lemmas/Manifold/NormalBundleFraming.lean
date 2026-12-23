import Canon.Geometry.Manifold.VectorBundle.Tangent
import Canon.Topology.VectorBundle.Framing

/-!
# Trivializations of normal bundles in a Euclidean space

The total space of the normal bundle of a continuous map `f` of a manifold `M` into a Euclidean
space `V` is a subspace of `M × V`.  A continuous family of linear maps of `V` onto the model
fibre that are isomorphisms on the normal spaces is therefore a trivialization of the normal
bundle.

## Main definitions

* `Manifold.NormalBundle.toProd f`: a normal vector of `f`, as a point of `M × V`.
* `Manifold.NormalBundle.framingOfFamily`: the trivialization given by a family of linear maps.
* `Manifold.NormalBundle.framingOfConst`: a trivialization of the normal bundle of a constant
  map.

## Main statements

* `Bundle.Framing.snd_toTrivialization_eq_zero_iff`: a trivialization is injective on fibres.
* `Bundle.Framing.homotopic_of_toTrivialization_eq`: trivializations with the same underlying map
  are homotopic.
* `Bundle.Framing.snd_pos_iff_of_homotopic`: homotopic trivializations of a line bundle are
  positive on the same vectors.
* `Manifold.NormalBundle.isEmbedding_toProd`: the total space is embedded in `M × V`.
* `Manifold.NormalBundle.normalSpace_const`: the normal spaces of a constant map.
-/

open Bundle Set
open scoped Manifold Topology

noncomputable section

namespace Bundle.Framing

section Fibre

variable {R B F : Type*} [Semiring R] [TopologicalSpace B] [TopologicalSpace F] [AddCommMonoid F]
  [Module R F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommMonoid (E x)]
  [∀ x, Module R (E x)]

/-- The domain of a trivialization over the whole base is the whole total space. -/
theorem mem_source_toTrivialization (φ : Bundle.Framing R F E) (p : TotalSpace F E) :
    p ∈ φ.toTrivialization.source := by
  rw [φ.toTrivialization.source_eq, φ.baseSet_eq_univ]
  exact mem_univ _

/-- A trivialization covers the identity of the base. -/
theorem fst_toTrivialization (φ : Bundle.Framing R F E) (p : TotalSpace F E) :
    (φ.toTrivialization p).1 = p.proj :=
  φ.toTrivialization.coe_fst (φ.mem_source_toTrivialization p)

/-- A trivialization is linear on every fibre. -/
theorem isLinearMap_snd_toTrivialization (φ : Bundle.Framing R F E) (x : B) :
    IsLinearMap R fun v : E x => (φ.toTrivialization ⟨x, v⟩).2 :=
  φ.isLinear.linear x (φ.baseSet_eq_univ ▸ mem_univ x)

/-- A trivialization is injective. -/
theorem injective_toTrivialization (φ : Bundle.Framing R F E) :
    Function.Injective φ.toTrivialization := fun p q h =>
  φ.toTrivialization.injOn (φ.mem_source_toTrivialization p) (φ.mem_source_toTrivialization q) h

/-- A trivialization sends only the zero vector of a fibre to zero. -/
theorem snd_toTrivialization_eq_zero_iff (φ : Bundle.Framing R F E) (x : B) (v : E x) :
    (φ.toTrivialization ⟨x, v⟩).2 = 0 ↔ v = 0 := by
  have h0 : (φ.toTrivialization ⟨x, 0⟩).2 = 0 := (φ.isLinearMap_snd_toTrivialization x).map_zero
  constructor
  · intro h
    have he : φ.toTrivialization ⟨x, v⟩ = φ.toTrivialization ⟨x, 0⟩ :=
      Prod.ext ((φ.fst_toTrivialization ⟨x, v⟩).trans (φ.fst_toTrivialization ⟨x, 0⟩).symm)
        (h.trans h0.symm)
    exact TotalSpace.mk_inj.1 (φ.injective_toTrivialization he)
  · rintro rfl
    exact h0

/-- Two trivializations with the same underlying map are homotopic. -/
theorem homotopic_of_toTrivialization_eq {φ ψ : Bundle.Framing R F E}
    (h : ∀ p, φ.toTrivialization p = ψ.toTrivialization p) : Homotopic R F E φ ψ := by
  refine ⟨fun t => if t = 0 then φ else ψ, if_pos rfl, if_neg (by norm_num), ?_⟩
  have e : (fun q : unitInterval × TotalSpace F E =>
      (if q.1 = 0 then φ else ψ).toTrivialization q.2) =
      fun q => φ.toTrivialization q.2 := by
    funext q
    split_ifs
    · rfl
    · exact (h q.2).symm
  rw [e]
  exact φ.continuous_toTrivialization.comp continuous_snd

end Fibre

section Line

variable {B : Type*} [TopologicalSpace B] {E : B → Type*}
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 1)) E)] [∀ x, AddCommMonoid (E x)]
  [∀ x, Module ℝ (E x)]

/-- Two homotopic trivializations of a real line bundle are positive on the same vectors: along
a homotopy the coordinate of a non-zero vector never vanishes, so it keeps its sign. -/
theorem snd_pos_iff_of_homotopic {φ ψ : Bundle.Framing ℝ (EuclideanSpace ℝ (Fin 1)) E}
    (h : Homotopic ℝ (EuclideanSpace ℝ (Fin 1)) E φ ψ) (x : B) (v : E x) :
    0 < (φ.toTrivialization ⟨x, v⟩).2 0 ↔ 0 < (ψ.toTrivialization ⟨x, v⟩).2 0 := by
  obtain ⟨H, rfl, rfl, hH⟩ := h
  have hcont : Continuous fun t : unitInterval => ((H t).toTrivialization ⟨x, v⟩).2 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp
      (continuous_snd.comp (hH.comp (continuous_id.prodMk continuous_const)))
  by_cases hv : v = 0
  · have h0 : ∀ t, ((H t).toTrivialization ⟨x, v⟩).2 0 = 0 := fun t => by
      rw [((H t).snd_toTrivialization_eq_zero_iff x v).2 hv]
      rfl
    rw [h0, h0]
  · have hne : ∀ t, ((H t).toTrivialization ⟨x, v⟩).2 0 ≠ 0 := fun t h0 =>
      hv (((H t).snd_toTrivialization_eq_zero_iff x v).1 (by
        ext i
        rw [Subsingleton.elim i 0, h0]
        rfl))
    have key : ∀ a b : unitInterval, 0 < ((H a).toTrivialization ⟨x, v⟩).2 0 →
        0 < ((H b).toTrivialization ⟨x, v⟩).2 0 := by
      intro a b ha
      by_contra hb
      obtain ⟨c, hc⟩ := intermediate_value_univ b a hcont
        (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hb, ha.le⟩)
      exact hne c hc
    exact ⟨key 0 1, key 1 0⟩

end Line

end Bundle.Framing

namespace Manifold.NormalBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F' : Type*}

/-- A normal vector of a map `f` into a Euclidean space `V`, as a point of `M × V`. -/
def toProd (f : M → V) (p : TotalSpace F' (NormalBundle I 𝓘(ℝ, V) f)) : M × V :=
  (p.proj, (OrthogonalComplement.inclusion p).2)

/-- The second component of a normal vector is normal. -/
theorem snd_toProd_mem (f : M → V) (p : TotalSpace F' (NormalBundle I 𝓘(ℝ, V) f)) :
    (toProd f p).2 ∈ (normalSpace I 𝓘(ℝ, V) f p.proj : Submodule ℝ V) :=
  (p.2 : normalSpace I 𝓘(ℝ, V) f p.proj).2

/-- The total space of the normal bundle of a continuous map `f` into a Euclidean space `V` is
embedded in `M × V` by `(x, v) ↦ (x, v)`. -/
theorem isEmbedding_toProd {f : M → V} (hf : Continuous f) :
    Topology.IsEmbedding (toProd (I := I) (F' := F') f) := by
  have hincl : @Topology.IsInducing _
      (TotalSpace V (f *ᵖ (TangentSpace 𝓘(ℝ, V) : V → Type _))) _ _
      (fun p : TotalSpace F' (NormalBundle I 𝓘(ℝ, V) f) =>
        OrthogonalComplement.inclusion (E := fun y : M => TangentSpace 𝓘(ℝ, V) (f y)) p) :=
    ⟨rfl⟩
  have hemb := inducing_pullbackTotalSpaceEmbedding (F := V)
    (E := (TangentSpace 𝓘(ℝ, V) : V → Type _)) f
  have hk := ((Homeomorph.refl M).prodCongr
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V))).isInducing.comp (hemb.comp hincl)
  have hg : Continuous (toProd (I := I) (F' := F') f) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).comp hk.continuous
  have hψ : Continuous (fun q : M × V => ((q.1, (f q.1, q.2)) : M × (V × V))) :=
    continuous_fst.prodMk ((hf.comp continuous_fst).prodMk continuous_snd)
  refine ⟨Topology.IsInducing.of_comp hg hψ hk, ?_⟩
  rintro ⟨x, v⟩ ⟨x', v'⟩ h
  obtain ⟨rfl, hv⟩ := Prod.mk.inj h
  have : v = v' := Subtype.ext hv
  rw [this]

variable [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- A trivialization of the normal bundle of a continuous map `f` into a Euclidean space `V`,
from a continuous family of linear maps `Λ x` of `V` to the model fibre that restrict to
isomorphisms of the normal spaces, with inverses `R x`. -/
def framingOfFamily {f : M → V} (hf : Continuous f) (Λ : M → V →L[ℝ] F') (R : M → F' →L[ℝ] V)
    (hΛ : Continuous fun q : M × V => Λ q.1 q.2) (hR : Continuous fun q : M × F' => R q.1 q.2)
    (hmem : ∀ x u, R x u ∈ (normalSpace I 𝓘(ℝ, V) f x : Submodule ℝ V))
    (hΛR : ∀ x u, Λ x (R x u) = u)
    (hRΛ : ∀ x, ∀ v ∈ (normalSpace I 𝓘(ℝ, V) f x : Submodule ℝ V), R x (Λ x v) = v) :
    Bundle.Framing ℝ F' (NormalBundle I 𝓘(ℝ, V) f) :=
  Bundle.Framing.ofHomeomorph
    { toFun := fun p => (p.proj, Λ p.proj (toProd f p).2)
      invFun := fun q => ⟨q.1, (⟨R q.1 q.2, hmem q.1 q.2⟩ : normalSpace I 𝓘(ℝ, V) f q.1)⟩
      left_inv := fun p => (isEmbedding_toProd hf).injective
        (Prod.ext rfl (hRΛ p.proj _ (snd_toProd_mem f p)))
      right_inv := fun q => Prod.ext rfl (hΛR q.1 q.2)
      continuous_toFun :=
        (continuous_fst.comp (isEmbedding_toProd hf).continuous).prodMk
          (hΛ.comp (isEmbedding_toProd hf).continuous)
      continuous_invFun := by
        rw [(isEmbedding_toProd hf).isInducing.continuous_iff]
        exact continuous_fst.prodMk hR }
    (fun _ => rfl)
    (fun x => ⟨fun v w => (Λ x).map_add _ _, fun c v => (Λ x).map_smul c _⟩)

/-- The normal space of a constant map is the whole space. -/
theorem normalSpace_const (c : V) (x : M) :
    (normalSpace I 𝓘(ℝ, V) (fun _ : M => c) x : Submodule ℝ V) = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  change v ∈ (LinearMap.range (mfderiv I 𝓘(ℝ, V) (fun _ : M => c) x :
    TangentSpace I x →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) c))ᗮ
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨u, rfl⟩
  rw [mfderiv_const]
  exact inner_zero_left _

/-- The trivialization of the normal bundle of a constant map, whose fibres are all of `V`,
given by a linear isomorphism of `V` with the model fibre. -/
def framingOfConst (c : V) (L : V ≃L[ℝ] F') :
    Bundle.Framing ℝ F' (NormalBundle I 𝓘(ℝ, V) (fun _ : M => c)) :=
  framingOfFamily continuous_const (fun _ => (L : V →L[ℝ] F')) (fun _ => (L.symm : F' →L[ℝ] V))
    (L.continuous.comp continuous_snd) (L.symm.continuous.comp continuous_snd)
    (fun x u => by
      rw [normalSpace_const]
      exact trivial)
    (fun _ u => L.apply_symm_apply u) (fun _ v _ => L.symm_apply_apply v)

end Manifold.NormalBundle
