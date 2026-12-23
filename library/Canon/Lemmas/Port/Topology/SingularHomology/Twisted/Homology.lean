import Canon.Lemmas.Port.Algebra.Homology.RelativeHomology
import Canon.Lemmas.Port.Topology.SingularHomology.Twisted
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Twisted homology of subsets

The twisted homology of a subset and of a pair of subsets, the chain map of a continuous map, the
agreement of the homology of an embedded space with that of its image, small chains inside a
union, and the finite generation of the homology of a union of two open sets over a Noetherian
ring.
-/

noncomputable section

open Finsupp

namespace Port

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : Type} [CommRing R] {k : ℕ}

/-- The twisted homology of a subset `A` modulo a subset `B`. -/
abbrev EdgeTwist.PairHomology (θ : EdgeTwist X R) (A B : Set X) (k : ℕ) : Type :=
  RelHomology θ.boundary (twistedWithin R A) (twistedWithin R B) k

/-- The map of twisted chains induced by a continuous map. -/
def pushTwisted (R : Type) [CommRing R] (f : C(X, Y)) (k : ℕ) :
    TwistedChains X R k →ₗ[R] TwistedChains Y R k :=
  lmapDomain R R fun σ ↦ f.comp σ

@[simp]
lemma pushTwisted_single (f : C(X, Y)) (σ : SingularSimplex X k) (a : R) :
    pushTwisted R f k (single σ a) = single (f.comp σ) a :=
  mapDomain_single

/-- The induced map lands in any set containing the image. -/
lemma pushTwisted_mem_within (f : C(X, Y)) {A : Set X} {B : Set Y} (h : Set.MapsTo f A B)
    {c : TwistedChains X R k} (hc : c ∈ twistedWithin R A k) :
    pushTwisted R f k c ∈ twistedWithin R B k := by
  rw [← sum_single c, Finsupp.sum, map_sum]
  refine sum_mem fun σ hσ ↦ ?_
  rw [pushTwisted_single]
  refine single_mem_supported R _ ?_
  rintro _ ⟨t, rfl⟩
  exact h (hc hσ ⟨t, rfl⟩)

/-- A chain map for the twist pulled back. -/
lemma EdgeTwist.boundary_pushTwisted (θ : EdgeTwist Y R) (f : C(X, Y))
    (c : TwistedChains X R (k + 1)) :
    pushTwisted R f k ((θ.comap f).boundary k c) = θ.boundary k (pushTwisted R f (k + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ a =>
    rw [← smul_single_one σ a]
    simp only [map_smul, pushTwisted_single, EdgeTwist.boundary, linearCombination_single,
      map_sum, smul_single_one]
    rfl

/-- The chains within an intersection are those within both sets. -/
lemma twistedWithin_inter (A B : Set X) :
    twistedWithin R (A ∩ B) k = twistedWithin R A k ⊓ twistedWithin R B k := by
  rw [twistedWithin, twistedWithin, twistedWithin, ← supported_inter]
  congr 1
  ext σ
  exact Set.subset_inter_iff

/-- All chains lie within the whole space. -/
lemma twistedWithin_univ : twistedWithin R (Set.univ : Set X) k = ⊤ := by
  rw [eq_top_iff]
  exact fun c _ σ _ ↦ Set.subset_univ _

/-- A zero-simplex is constant. -/
lemma eq_const_vertex (σ : SingularSimplex X 0) :
    σ = ContinuousMap.const _ (σ (simplexVertex 0)) :=
  ContinuousMap.ext fun t ↦ congrArg σ (@Subsingleton.elim (stdSimplex ℝ (Fin 1)) _ t _)

/-- The faces of a path are its ends. -/
lemma face_eq_const (σ : SingularSimplex X 1) (i : Fin 2) :
    σ.face i = ContinuousMap.const _ (σ (simplexVertex (i.succAbove 0))) :=
  ContinuousMap.ext fun t ↦ by
    obtain rfl : t = simplexVertex 0 := @Subsingleton.elim (stdSimplex ℝ (Fin 1)) _ _ _
    exact congrArg σ (stdSimplex.map_vertex _ _)

/-- An injective map induces an injective chain map. -/
lemma pushTwisted_injective {f : C(X, Y)} (hf : Function.Injective f) :
    Function.Injective (pushTwisted R f k) :=
  mapDomain_injective fun _ _ h ↦ ContinuousMap.ext fun t ↦ hf (DFunLike.congr_fun h t)

/-- A chain within the range of an embedding comes from the embedded space. -/
lemma exists_pushTwisted_eq_of_range {f : C(X, Y)} (hf : Topology.IsEmbedding f)
    {c : TwistedChains Y R k} (hc : c ∈ twistedWithin R (Set.range f) k) :
    ∃ c₀, pushTwisted R f k c₀ = c := by
  classical
  have hinj : Function.Injective fun σ : SingularSimplex X k ↦ f.comp σ := fun _ _ h ↦
    ContinuousMap.ext fun t ↦ hf.injective (DFunLike.congr_fun h t)
  refine ⟨c.comapDomain _ hinj.injOn, mapDomain_comapDomain _ hinj c fun σ hσ ↦ ?_⟩
  choose g hg using fun t ↦ hc hσ ⟨t, rfl⟩
  exact ⟨⟨g, hf.continuous_iff.2 (by simpa [Function.comp_def, hg] using σ.continuous)⟩,
    ContinuousMap.ext hg⟩

/-- The inclusion of a subset, as a chain map, has a lift for every chain within the subset. -/
lemma exists_pushTwisted_eq {A : Set X} {c : TwistedChains X R k}
    (hc : c ∈ twistedWithin R A k) :
    ∃ c', pushTwisted R (subtypeInclusion A) k c' = c :=
  exists_pushTwisted_eq_of_range Topology.IsEmbedding.subtypeVal
    (twistedWithin_mono Subtype.range_coe.ge hc)

lemma pushTwisted_subtype_injective (A : Set X) :
    Function.Injective (pushTwisted R (subtypeInclusion A) k) :=
  pushTwisted_injective Subtype.val_injective

namespace EdgeTwist

variable (θ : EdgeTwist X R)

/-- Inside a union of open sets a chain with small boundary becomes small by adding the boundary
of a chain in the union. -/
theorem exists_sub_boundary_mem_small_within {ι : Type*} {U : ι → Set X} (hU : ∀ i, IsOpen (U i))
    {c : TwistedChains X R (k + 1)} (hc : c ∈ twistedWithin R (⋃ i, U i) (k + 1))
    (hdc : θ.boundary k c ∈ twistedSmall R U k) :
    ∃ w ∈ twistedWithin R (⋃ i, U i) (k + 2),
      c - θ.boundary (k + 1) w ∈ twistedSmall R U (k + 1) := by
  set A := ⋃ i, U i
  set f := subtypeInclusion A
  obtain ⟨c', rfl⟩ := exists_pushTwisted_eq hc
  have hsmall : ∀ {m : ℕ} (e : TwistedChains A R m),
      pushTwisted R f m e ∈ twistedSmall R U m ↔ e ∈ twistedSmall R (fun i ↦ f ⁻¹' U i) m := by
    classical
    intro m e
    have hinj : Function.Injective fun σ : SingularSimplex A m ↦ f.comp σ := fun _ _ h ↦
      ContinuousMap.ext fun t ↦ Subtype.ext (DFunLike.congr_fun h t)
    simp only [twistedSmall, mem_supported, pushTwisted, lmapDomain_apply,
      mapDomain_support_of_injective hinj, Finset.coe_image, Set.image_subset_iff]
    refine forall_congr' fun σ ↦ imp_congr_right fun _ ↦ exists_congr fun i ↦ ?_
    rw [← Set.image_subset_iff (f := f), ← Set.range_comp]
    rfl
  rw [← boundary_pushTwisted, hsmall] at hdc
  obtain ⟨w, hw⟩ := (θ.comap f).exists_sub_boundary_mem_small
    (fun i ↦ (hU i).preimage f.continuous)
    (fun x ↦ (Set.mem_iUnion.1 (show (x : X) ∈ ⋃ i, U i from x.2)).imp fun _ h ↦ h) c' hdc
  refine ⟨pushTwisted R f _ w, pushTwisted_mem_within f (A := Set.univ) (fun x _ ↦ x.2)
    (by rw [twistedWithin_univ]; trivial), ?_⟩
  rw [← boundary_pushTwisted, ← map_sub, hsmall]
  exact hw

omit θ in
/-- The chains small for two sets are the sums of chains within either. -/
lemma twistedSmall_cond (U V : Set X) (m : ℕ) :
    twistedSmall R (fun b : Bool ↦ cond b U V) m = twistedWithin R U m ⊔ twistedWithin R V m := by
  rw [twistedSmall, twistedWithin, twistedWithin, ← supported_union]
  congr 1
  ext σ
  simp [or_comm]

/-- Inside a union of two open sets a chain with small boundary is a sum of chains within either,
up to a boundary in the union. -/
theorem exists_add_boundary_eq {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    {c : TwistedChains X R (k + 1)} (hc : c ∈ twistedWithin R (U ∪ V) (k + 1))
    (hdc : θ.boundary k c ∈ twistedWithin R U k ⊔ twistedWithin R V k) :
    ∃ u ∈ twistedWithin R U (k + 1), ∃ v ∈ twistedWithin R V (k + 1),
      ∃ w ∈ twistedWithin R (U ∪ V) (k + 2), u + v + θ.boundary (k + 1) w = c := by
  rw [Set.union_eq_iUnion] at hc
  rw [← twistedSmall_cond] at hdc
  obtain ⟨w, hw, h⟩ := θ.exists_sub_boundary_mem_small_within
    (fun b ↦ by cases b; exacts [hV, hU]) hc hdc
  rw [twistedSmall_cond] at h
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 h
  exact ⟨u, hu, v, hv, w, by rwa [Set.union_eq_iUnion], by rw [huv, sub_add_cancel]⟩

end EdgeTwist

end Port
