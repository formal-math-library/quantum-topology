/-
The Euler characteristic of the parts of a gluing along collared faces.
-/
import Canon.Lemmas.Bordism.CollaredGluingEuler
import Canon.Lemmas.Bordism.EulerContractible
import Canon.Lemmas.Bordism.EulerCharExamples
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.SingularHomology.EulerPartition

/-!
# The Euler characteristic of open–closed gluings

A gluing of open–closed surfaces is a space covered by two compact pieces which meet in a face,
a disjoint union of circles and closed intervals with collars in both pieces.  The formula
`χ(X) + χ(F) = χ(A) + χ(B)` of `AlgebraicTopology.eulerCharacteristic_add_of_collars` holds on
every clopen part of `X`, in particular on every component, and `χ(F)` is the number of the
intervals.

## Main results

* `AlgebraicTopology.eulerCharacteristic_eq_card_of_intervals_circles`: `χ` of finitely many
  intervals and circles.
* `AlgebraicTopology.eulerCharacteristic_clopen_add_of_collars`: the formula on a clopen part of
  a gluing of compact manifolds, with corners allowed.
-/

open Set Function Manifold Topology TopologicalSpace

namespace AlgebraicTopology

/-- The Euler characteristic of finitely many closed intervals and circles is the number of the
intervals. -/
theorem eulerCharacteristic_eq_card_of_intervals_circles {Y : Type} [TopologicalSpace Y]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace κ] [DiscreteTopology κ]
    (e : Y ≃ₜ ((ι × Icc (0 : ℝ) 1) ⊕ (κ × Circle))) :
    (∃ n, IsHomologyFinite Y n) ∧ eulerCharacteristic Y = Fintype.card ι := by
  let U : ι ⊕ κ → Set Y := Sum.elim
    (fun i => e ⁻¹' (Sum.inl '' {q : ι × Icc (0 : ℝ) 1 | q.1 = i})) (fun j => e ⁻¹' (Sum.inr '' {q : κ × Circle | q.1 = j}))
  have hI : ∀ i, ↥(U (Sum.inl i)) ≃ₜ Icc (0 : ℝ) 1 := fun i =>
    { toFun := fun y => ((e y.1).elim Prod.snd fun _ => ⟨0, by simp⟩)
      invFun := fun t => ⟨e.symm (Sum.inl (i, t)), ⟨(i, t), rfl, (e.apply_symm_apply _).symm⟩⟩
      left_inv := fun y => by
        obtain ⟨⟨i', t⟩, rfl : i' = i, hy⟩ := y.2
        exact Subtype.ext (by simp [← hy, e.symm_apply_eq])
      right_inv := fun t => by simp
      continuous_toFun := (continuous_snd.sumElim continuous_const).comp
        (e.continuous.comp continuous_subtype_val)
      continuous_invFun := (e.symm.continuous.comp
        (continuous_inl.comp (Continuous.prodMk_right i))).subtype_mk _ }
  have hC : ∀ j, ↥(U (Sum.inr j)) ≃ₜ Circle := fun j =>
    { toFun := fun y => ((e y.1).elim (fun _ => 1) Prod.snd)
      invFun := fun t => ⟨e.symm (Sum.inr (j, t)), ⟨(j, t), rfl, (e.apply_symm_apply _).symm⟩⟩
      left_inv := fun y => by
        obtain ⟨⟨j', t⟩, rfl : j' = j, hy⟩ := y.2
        exact Subtype.ext (by simp [← hy, e.symm_apply_eq])
      right_inv := fun t => by simp
      continuous_toFun := (continuous_const.sumElim continuous_snd).comp
        (e.continuous.comp continuous_subtype_val)
      continuous_invFun := (e.symm.continuous.comp
        (continuous_inr.comp (Continuous.prodMk_right j))).subtype_mk _ }
  have : ContractibleSpace (Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
  obtain ⟨nC, fC⟩ := exists_isHomologyFinite_of_compactSpace (𝓡 1) Circle
  obtain ⟨hfin, hχ⟩ := exists_isHomologyFinite_sum_of_partition U (by
      rintro (i | j)
      · exact ((isOpenMap_inl (X := ι × Icc (0 : ℝ) 1) (Y := κ × Circle)) _
          ((isOpen_discrete {i}).preimage continuous_fst)).preimage e.continuous
      · exact ((isOpenMap_inr (X := ι × Icc (0 : ℝ) 1) (Y := κ × Circle)) _
          ((isOpen_discrete {j}).preimage continuous_fst)).preimage e.continuous)
    (fun s t hst => disjoint_left.2 fun y hs ht => hst (by
      rcases s with i | j <;> rcases t with i' | j' <;>
        obtain ⟨q, rfl, hq⟩ := hs <;> obtain ⟨q', rfl, hq'⟩ := ht <;>
        simp_all [← hq]))
    (eq_univ_of_forall fun y => mem_iUnion.2 (by
      rcases h : e y with q | q
      · exact ⟨Sum.inl q.1, q, rfl, h.symm⟩
      · exact ⟨Sum.inr q.1, q, rfl, h.symm⟩))
    (by
      rintro (i | j)
      · exact ⟨1, isHomologyFinite_of_contractibleSpace.of_homeomorph (hI i).symm⟩
      · exact ⟨nC, fC.of_homeomorph (hC j).symm⟩)
  refine ⟨hfin, hχ.trans ?_⟩
  have h0 : eulerCharacteristic Circle = 0 := BordismB.eulerCharacteristic_circle
  simp [Fintype.sum_sum_type, fun i => eulerCharacteristic_eq_of_homeomorph (hI i),
    fun j => eulerCharacteristic_eq_of_homeomorph (hC j), h0,
    BordismB.eulerCharacteristic_eq_one_of_contractibleSpace]

/-- The homology of a clopen part of a compact manifold, with corners allowed, is of finite
type. -/
theorem exists_isHomologyFinite_of_isClopen {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [T2Space M] [CompactSpace M] {S : Set M} (hS : IsClopen S) :
    ∃ n, IsHomologyFinite ↥S n := by
  let O : Opens M := ⟨S, hS.2⟩
  have : CompactSpace ↥O := isCompact_iff_compactSpace.1 hS.1.isCompact
  exact exists_isHomologyFinite_of_compactSpace I ↥O

/-- **The Euler characteristic of a part of a gluing along a collared face.**  Let `X` be glued
from the compact manifolds `A` and `B`, with corners allowed, along the face `F` collared in
both.  For a clopen part `Z` of `X`, with `F_Z` the points of the face in it,
`χ(Z) + χ(F_Z) = χ(A ∩ Z) + χ(B ∩ Z)`. -/
theorem eulerCharacteristic_clopen_add_of_collars {E₁ E₂ E₃ : Type} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃]
    [NormedSpace ℝ E₃] {H₁ H₂ H₃ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂]
    [TopologicalSpace H₃] (I₁ : ModelWithCorners ℝ E₁ H₁) (I₂ : ModelWithCorners ℝ E₂ H₂)
    (I₃ : ModelWithCorners ℝ E₃ H₃) {A B F X : Type} [TopologicalSpace A] [ChartedSpace H₁ A]
    [T2Space A] [CompactSpace A] [TopologicalSpace B] [ChartedSpace H₂ B] [T2Space B]
    [CompactSpace B] [TopologicalSpace F] [ChartedSpace H₃ F] [T2Space F] [CompactSpace F]
    [TopologicalSpace X] [T2Space X]
    {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B}
    (hc₁ : IsOpenEmbedding c₁) (hc₂ : IsOpenEmbedding c₂) {j₁ : A → X} {j₂ : B → X}
    (hj₁ : Continuous j₁) (hj₂ : Continuous j₂) (hi₁ : Injective j₁) (hi₂ : Injective j₂)
    (hcov : range j₁ ∪ range j₂ = univ)
    (heq : ∀ a b, j₁ a = j₂ b ↔ ∃ y : F, a = c₁ (halfLineMk 0, y) ∧ b = c₂ (halfLineMk 0, y))
    {Z : Set X} (hZ : IsClopen Z) :
    eulerCharacteristic ↥Z +
        eulerCharacteristic ↥{y : F | j₁ (c₁ (halfLineMk 0, y)) ∈ Z} =
      eulerCharacteristic ↥(j₁ ⁻¹' Z) + eulerCharacteristic ↥(j₂ ⁻¹' Z) := by
  set S := {y : F | j₁ (c₁ (halfLineMk 0, y)) ∈ Z}
  have hS : IsClopen S := hZ.preimage (hj₁.comp (hc₁.continuous.comp (Continuous.prodMk_right _)))
  have hA := hZ.preimage hj₁
  have hB := hZ.preimage hj₂
  have : CompactSpace ↥(j₁ ⁻¹' Z) := isCompact_iff_compactSpace.1 hA.1.isCompact
  have : CompactSpace ↥(j₂ ⁻¹' Z) := isCompact_iff_compactSpace.1 hB.1.isCompact
  have : CompactSpace ↥S := isCompact_iff_compactSpace.1 hS.1.isCompact
  -- the collars stay in the part
  have hconn : ∀ (W : Type) [TopologicalSpace W] (c : EuclideanHalfSpace 1 × F → W)
      (hc : Continuous c) (P : Set W) (hP : IsClopen P) (p : EuclideanHalfSpace 1 × F),
      c p ∈ P ↔ c (halfLineMk 0, p.2) ∈ P := fun W _ c hc P hP p => by
    have hpre : IsPreconnected (range fun t : EuclideanHalfSpace 1 => c (t, p.2)) :=
      isPreconnected_range (hc.comp (continuous_id.prodMk continuous_const))
    exact ⟨fun h => hpre.subset_isClopen hP ⟨_, ⟨p.1, rfl⟩, h⟩ ⟨halfLineMk 0, rfl⟩,
      fun h => hpre.subset_isClopen hP ⟨_, ⟨halfLineMk 0, rfl⟩, h⟩ ⟨p.1, rfl⟩⟩
  have hseam : ∀ y, j₁ (c₁ (halfLineMk 0, y)) = j₂ (c₂ (halfLineMk 0, y)) := fun y =>
    (heq _ _).2 ⟨y, rfl, rfl⟩
  have h₁ : ∀ p, c₁ p ∈ j₁ ⁻¹' Z ↔ p.2 ∈ S := fun p => hconn A c₁ hc₁.continuous _ hA p
  have h₂ : ∀ p, c₂ p ∈ j₂ ⁻¹' Z ↔ p.2 ∈ S := fun p => by
    rw [hconn B c₂ hc₂.continuous _ hB p, mem_preimage, ← hseam]
    rfl
  obtain ⟨n₁, f₁⟩ := exists_isHomologyFinite_of_isClopen I₁ hA
  obtain ⟨n₂, f₂⟩ := exists_isHomologyFinite_of_isClopen I₂ hB
  obtain ⟨n₃, f₃⟩ := exists_isHomologyFinite_of_isClopen I₃ hS
  have hincl : IsOpenEmbedding (Prod.map (id : EuclideanHalfSpace 1 → _) (Subtype.val : S → F)) :=
    IsOpenEmbedding.id.prodMap hS.2.isOpenEmbedding_subtypeVal
  exact eulerCharacteristic_add_of_collars
    (c₁ := fun p : EuclideanHalfSpace 1 × S => (⟨c₁ (p.1, p.2.1), (h₁ _).2 p.2.2⟩ : ↥(j₁ ⁻¹' Z)))
    (c₂ := fun p : EuclideanHalfSpace 1 × S => (⟨c₂ (p.1, p.2.1), (h₂ _).2 p.2.2⟩ : ↥(j₂ ⁻¹' Z)))
    (IsOpenEmbedding.of_comp _ hA.2.isOpenEmbedding_subtypeVal (hc₁.comp hincl))
    (IsOpenEmbedding.of_comp _ hB.2.isOpenEmbedding_subtypeVal (hc₂.comp hincl))
    (j₁ := fun a => (⟨j₁ a.1, a.2⟩ : ↥Z)) (j₂ := fun b => (⟨j₂ b.1, b.2⟩ : ↥Z))
    ((hj₁.comp continuous_subtype_val).subtype_mk _)
    ((hj₂.comp continuous_subtype_val).subtype_mk _)
    (fun a a' h => Subtype.ext (hi₁ (congrArg Subtype.val h)))
    (fun b b' h => Subtype.ext (hi₂ (congrArg Subtype.val h)))
    (eq_univ_of_forall fun z => by
      rcases hcov.symm ▸ mem_univ z.1 with ⟨a, ha⟩ | ⟨b, hb⟩
      · exact Or.inl ⟨⟨a, show j₁ a ∈ Z by rw [ha]; exact z.2⟩, Subtype.ext ha⟩
      · exact Or.inr ⟨⟨b, show j₂ b ∈ Z by rw [hb]; exact z.2⟩, Subtype.ext hb⟩)
    (fun a b => by
      constructor
      · intro h
        obtain ⟨y, ha, hb⟩ := (heq a.1 b.1).1 (congrArg Subtype.val h)
        exact ⟨⟨y, (h₁ (halfLineMk 0, y)).1 (ha ▸ a.2)⟩, Subtype.ext ha, Subtype.ext hb⟩
      · rintro ⟨y, rfl, rfl⟩
        exact Subtype.ext (hseam _))
    f₁ f₂ f₃

end AlgebraicTopology
