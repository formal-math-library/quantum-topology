/-
The Euler characteristic of a colour and of the colour of the core.
-/
import Canon.Lemmas.Bordism.CollaredGluingEuler
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.SingularHomology.Betti
import Canon.Lemmas.SingularHomology.EulerHandles
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.DiscSystem

/-!
# Euler characteristics of colours under cuts along discs

A colour of the core is the colour outside the open bands with two discs for each band of that
colour, and the colour is the same set with annuli instead.  So each band lowers the Euler
characteristic by two.

## Main results

* `LowDimensionalTopology.DiscSystem.eulerCharacteristic_colour_add`.
-/

open Set Metric Topology Function AlgebraicTopology
open Manifold (halfLineCoord halfLineMk)

noncomputable section

namespace LowDimensionalTopology.DiscSystem

open CylinderPush (Disc)

/-- The real sign of a side. -/
private def sideSign (s : Bool) : ℝ := bif s then 1 else -1

private theorem abs_sideSign (s : Bool) : |sideSign s| = 1 := by
  cases s <;> simp [sideSign]

private theorem abs_sideSign_mul (s : Bool) {r : ℝ} (hr : 0 ≤ r) : |sideSign s * r| = r := by
  rw [abs_mul, abs_sideSign, one_mul, abs_of_nonneg hr]

private theorem decide_pos_sideSign_mul (s : Bool) {r : ℝ} (hr : 0 < r) :
    decide (0 < sideSign s * r) = s := by
  cases s <;> simp [sideSign, hr, hr.le]

private theorem sideSign_mul_abs {t : ℝ} (ht : t ≠ 0) : sideSign (decide (0 < t)) * |t| = t := by
  rcases ht.lt_or_gt with h | h
  · simp [sideSign, abs_of_neg h, h.le.not_gt]
  · simp [sideSign, abs_of_pos h, h]

/-- The side of a nonzero number is continuous. -/
private theorem continuous_decide_pos {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    (hf : Continuous f) (h0 : ∀ a, f a ≠ 0) : Continuous fun a => decide (0 < f a) := by
  refine continuous_discrete_rng.2 fun b => ?_
  cases b
  · convert isOpen_Iio.preimage hf (t := Iio (0 : ℝ)) using 1
    ext a
    simp [(h0 a).le_iff_lt]
  · convert isOpen_Ioi.preimage hf (t := Ioi (0 : ℝ)) using 1
    ext a
    simp

/-- A point of the circle as a point of the rim. -/
private def rimOf (ω : Circle) : Disc := ⟨ω, mem_closedBall_zero_iff.2 (Circle.norm_coe ω).le⟩

private theorem continuous_rimOf : Continuous rimOf := continuous_subtype_val.subtype_mk _

variable {X : Type} [TopologicalSpace X] (D : DiscSystem X) {ι : Type*} [Finite ι]
  {col : ι → Set X}

/-- **A band lowers the Euler characteristic of its colour by two.** -/
theorem eulerCharacteristic_colour_add [T2Space X] [CompactSpace D.core]
    (hc : IsBoundaryColouring col) (j : ι) {N : ℕ}
    (hfin : IsHomologyFinite (D.coreColour col j) N) :
    eulerCharacteristic (col j) + 2 * (Nat.card {i // D.base i ∈ col j} : ℤ) =
      eulerCharacteristic (D.coreColour col j) := by
  let I : Type := {i // D.base i ∈ col j}
  let k := Nat.card I
  have hrim : ∀ {q : Fin D.num × Disc × ℝ}, D.band q ∈ col j →
      ‖(q.2.1 : ℂ)‖ = 1 ∧ D.base q.1 ∈ col j := fun {q} hq => by
    have h1 := (D.band_mem_boundary q).1 (hc.iUnion_eq.le (mem_iUnion.2 ⟨j, hq⟩))
    exact ⟨h1, (D.band_mem_iff hc h1).1 hq⟩
  -- the colour outside the open bands
  let A : Set X := col j ∩ D.core
  have hAcpt : IsCompact A :=
    (isCompact_iff_compactSpace.2 ‹CompactSpace D.core›).inter_left (hc.isClosed j)
  have : CompactSpace A := isCompact_iff_compactSpace.1 hAcpt
  -- the colour of the core is that with discs
  let A' : Set (D.coreColour col j) := {x | ((x : D.core) : X) ∈ col j}
  let εT : Fin (Nat.card (I × Bool)) ≃ I × Bool := (Finite.equivFin _).symm
  let e : Fin (Nat.card (I × Bool)) → Disc × PUnit.{1} → D.coreColour col j := fun i p =>
    ⟨⟨D.band ((εT i).1.1, p.1, sideSign (εT i).2),
      D.band_mem_core_iff.2 (abs_sideSign _).ge⟩, Or.inr ⟨((εT i).1.1, p.1, sideSign (εT i).2),
      abs_sideSign _, (εT i).1.2, rfl⟩⟩
  have hinj : ∀ i i' p p', e i p = e i' p' → i = i' ∧ p = p' := fun i i' p p' h => by
    have h' := D.isOpenEmbedding.injective (congrArg (fun x : D.coreColour col j => (x.1.1 : X)) h)
    obtain ⟨h1, h2⟩ := Prod.mk.inj h'
    obtain ⟨h2, h3⟩ := Prod.mk.inj h2
    refine ⟨εT.injective (Prod.ext (Subtype.ext h1) ?_), Prod.ext h2 rfl⟩
    cases hs : (εT i).2 <;> cases hs' : (εT i').2 <;>
      simp [sideSign, hs, hs'] at h3 ⊢ <;> norm_num at h3
  have hcov : ∀ x, x ∈ A' ∨ ∃ i p, e i p = x := by
    rintro ⟨⟨x, hx⟩, h | ⟨⟨i, z, t⟩, ht, hi, hxe⟩⟩
    · exact Or.inl h
    · refine Or.inr ⟨εT.symm (⟨i, hi⟩, decide (0 < t)), (z, PUnit.unit),
        Subtype.ext (Subtype.ext ?_)⟩
      have h0 : t ≠ 0 := fun h => by simp [h] at ht
      have hts : sideSign (decide (0 < t)) = t := by simpa [ht] using sideSign_mul_abs h0
      simpa [e, hts] using hxe
  have hbd : ∀ i p, e i p ∈ A' ↔ ‖(p.1 : ℂ)‖ = 1 := fun i p =>
    ⟨fun h => (hrim h).1, fun h => (D.band_mem_iff hc
      (p := ((εT i).1.1, p.1, sideSign (εT i).2)) h).2 (εT i).1.2⟩
  have hA'c : IsClosed A' :=
    (hc.isClosed j).preimage (continuous_subtype_val.comp continuous_subtype_val)
  have he : ∀ i, Continuous (e i) := fun i =>
    ((D.isOpenEmbedding.continuous.comp (continuous_const.prodMk
      (continuous_fst.prodMk continuous_const))).subtype_mk _).subtype_mk _
  have hpt : IsHomologyFinite PUnit.{1} 1 := isHomologyFinite_of_contractibleSpace
  obtain ⟨hiff, hχ⟩ := eulerCharacteristic_of_handles hA'c e he hinj hcov hbd hpt
  obtain ⟨M, hM⟩ := hiff.2 ⟨N, hfin⟩
  have hT := hχ ⟨M, hM⟩
  let eA : A' ≃ₜ A :=
    { toFun := fun x => ⟨x.1.1.1, x.2, x.1.1.2⟩
      invFun := fun x => ⟨⟨⟨x.1, x.2.2⟩, Or.inl x.2.1⟩, x.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _).subtype_mk _ }
  rw [eulerCharacteristic_eq_of_homeomorph eA] at hT
  -- the colour is that with annuli
  let j₂ : I × Circle × (Icc (-1 : ℝ) 1) → col j := fun b => ⟨D.band (b.1.1, rimOf b.2.1, b.2.2.1),
    (D.band_mem_iff hc (p := (b.1.1, rimOf b.2.1, b.2.2.1)) (Circle.norm_coe _)).2 b.1.2⟩
  have hj₂ : Continuous j₂ := (D.isOpenEmbedding.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_rimOf.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))).subtype_mk _
  have hi₂ : Injective j₂ := fun b b' h => by
    have h' := D.isOpenEmbedding.injective (congrArg Subtype.val h)
    simp only [rimOf, Prod.mk.injEq, Subtype.mk.injEq] at h'
    exact Prod.ext (Subtype.ext h'.1) (Prod.ext (Circle.ext h'.2.1) (Subtype.ext h'.2.2))
  -- the collars
  let P : Set (Fin D.num × Disc × ℝ) := D.band ⁻¹' A
  have hP : ∀ q ∈ P, D.base q.1 ∈ col j ∧ ‖(q.2.1 : ℂ)‖ = 1 ∧ 1 ≤ |q.2.2| := fun q hq =>
    ⟨(hrim hq.1).2, (hrim hq.1).1, D.band_mem_core_iff.1 hq.2⟩
  have hP0 : ∀ q : P, (q.1.2.2 : ℝ) ≠ 0 := fun q h => by
    have := (hP q.1 q.2).2.2
    rw [h, abs_zero] at this
    exact zero_lt_one.not_ge this
  have hpos : ∀ a : EuclideanHalfSpace 1, 0 < 1 + halfLineCoord a := fun a => by
    have := Manifold.halfLineCoord_nonneg a; linarith
  let Φ₁ : EuclideanHalfSpace 1 × ((I × Bool) × Circle) ≃ₜ P :=
    { toFun := fun x => ⟨(x.2.1.1.1, rimOf x.2.2, sideSign x.2.1.2 * (1 + halfLineCoord x.1)),
        (D.band_mem_iff hc (p := (x.2.1.1.1, rimOf x.2.2, sideSign x.2.1.2 *
          (1 + halfLineCoord x.1))) (Circle.norm_coe _)).2 x.2.1.1.2,
        D.band_mem_core_iff.2 (by
          rw [abs_sideSign_mul _ (hpos _).le]
          linarith [Manifold.halfLineCoord_nonneg x.1])⟩
      invFun := fun q => (halfLineMk (|q.1.2.2| - 1), ((⟨q.1.1, (hP q.1 q.2).1⟩,
        decide (0 < q.1.2.2)), ⟨(q.1.2.1 : ℂ), mem_sphere_zero_iff_norm.2 (hP q.1 q.2).2.1⟩))
      left_inv := fun x => by
        simp only [abs_sideSign_mul _ (hpos _).le, add_sub_cancel_left, Manifold.halfLineMk_coord,
          decide_pos_sideSign_mul _ (hpos _)]
        rfl
      right_inv := fun q => by
        refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
        simp only [Manifold.halfLineCoord_mk_of_nonneg (sub_nonneg.2 (hP q.1 q.2).2.2),
          add_sub_cancel, sideSign_mul_abs (hP0 q)]
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)) _
        · exact continuous_subtype_val.comp (continuous_fst.comp
            (continuous_fst.comp continuous_snd))
        · exact continuous_rimOf.comp (continuous_snd.comp continuous_snd)
        · exact ((continuous_of_discreteTopology (f := sideSign)).comp (continuous_snd.comp
            (continuous_fst.comp continuous_snd))).mul (continuous_const.add
              (Manifold.continuous_halfLineCoord.comp continuous_fst))
      continuous_invFun := by
        refine (Manifold.continuous_halfLineMk.comp (by fun_prop)).prodMk
          ((((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
            (continuous_decide_pos (by fun_prop) hP0)).prodMk (Continuous.subtype_mk ?_ _))
        fun_prop }
  let c₁ : EuclideanHalfSpace 1 × ((I × Bool) × Circle) → A :=
    A.restrictPreimage D.band ∘ Φ₁
  have hc₁ : IsOpenEmbedding c₁ :=
    (D.isOpenEmbedding.restrictPreimage A).comp Φ₁.isOpenEmbedding
  let W : Set (I × Circle × (Icc (-1 : ℝ) 1)) := {b | (b.2.2.1 : ℝ) ≠ 0}
  have hW : IsOpen W := isOpen_ne_fun (by fun_prop) continuous_const
  have hW1 : ∀ b : W, (1 : ℝ) ≤ |b.1.2.2.1|⁻¹ := fun b =>
    (one_le_inv₀ (abs_pos.2 b.2)).2 (abs_le.2 b.1.2.2.2)
  have hmem : ∀ x : EuclideanHalfSpace 1 × ((I × Bool) × Circle),
      sideSign x.2.1.2 * (1 + halfLineCoord x.1)⁻¹ ∈ Icc (-1 : ℝ) 1 := fun x => abs_le.1 (by
    rw [abs_sideSign_mul _ (inv_nonneg.2 (hpos _).le)]
    exact inv_le_one_of_one_le₀ (by linarith [Manifold.halfLineCoord_nonneg x.1]))
  let Φ₂ : EuclideanHalfSpace 1 × ((I × Bool) × Circle) ≃ₜ W :=
    { toFun := fun x => ⟨(x.2.1.1, x.2.2,
          ⟨sideSign x.2.1.2 * (1 + halfLineCoord x.1)⁻¹, hmem x⟩), fun h => by
        have h' : |sideSign x.2.1.2 * (1 + halfLineCoord x.1)⁻¹| = 0 := abs_eq_zero.2 h
        rw [abs_sideSign_mul _ (inv_nonneg.2 (hpos _).le)] at h'
        exact (inv_ne_zero (hpos _).ne') h'⟩
      invFun := fun b => (halfLineMk (|b.1.2.2.1|⁻¹ - 1),
        ((b.1.1, decide (0 < b.1.2.2.1)), b.1.2.1))
      left_inv := fun x => by
        simp only [abs_sideSign_mul _ (inv_nonneg.2 (hpos _).le), inv_inv, add_sub_cancel_left,
          Manifold.halfLineMk_coord, decide_pos_sideSign_mul _ (inv_pos.2 (hpos _))]
      right_inv := fun b => by
        refine Subtype.ext (Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_)))
        simp only [Manifold.halfLineCoord_mk_of_nonneg (sub_nonneg.2 (hW1 b)), add_sub_cancel,
          inv_inv, sideSign_mul_abs b.2]
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.prodMk ?_ (Continuous.prodMk ?_
          (Continuous.subtype_mk ?_ _))) _
        · exact continuous_fst.comp (continuous_fst.comp continuous_snd)
        · exact continuous_snd.comp continuous_snd
        · exact ((continuous_of_discreteTopology (f := sideSign)).comp (continuous_snd.comp
            (continuous_fst.comp continuous_snd))).mul ((continuous_const.add
              (Manifold.continuous_halfLineCoord.comp continuous_fst)).inv₀
                fun x => (hpos _).ne')
      continuous_invFun := by
        have ht : Continuous fun b : W => (b.1.2.2.1 : ℝ) := by fun_prop
        exact (Manifold.continuous_halfLineMk.comp ((ht.abs.inv₀ fun b =>
          (abs_pos.2 b.2).ne').sub continuous_const)).prodMk
          (((continuous_fst.comp continuous_subtype_val).prodMk
            (continuous_decide_pos ht fun b => b.2)).prodMk
              (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))) }
  let c₂ : EuclideanHalfSpace 1 × ((I × Bool) × Circle) → I × Circle × (Icc (-1 : ℝ) 1) :=
    Subtype.val ∘ Φ₂
  have hc₂ : IsOpenEmbedding c₂ := hW.isOpenEmbedding_subtypeVal.comp Φ₂.isOpenEmbedding
  let j₁ : A → col j := fun x => ⟨x.1, x.2.1⟩
  have hcov₂ : range j₁ ∪ range j₂ = univ := eq_univ_of_forall fun y => by
    by_cases hy : (y : X) ∈ D.core
    · exact Or.inl ⟨⟨y, y.2, hy⟩, rfl⟩
    · obtain ⟨⟨i, z, t⟩, ht, hye⟩ := not_not.1 hy
      obtain ⟨hz, hi⟩ := hrim (hye.symm ▸ y.2)
      exact Or.inr ⟨(⟨i, hi⟩, ⟨(z : ℂ), mem_sphere_zero_iff_norm.2 hz⟩,
        ⟨t, abs_le.1 (le_of_lt ht)⟩), Subtype.ext hye⟩
  have hzero : halfLineCoord (halfLineMk 0) = 0 :=
    Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have heq : ∀ a b, j₁ a = j₂ b ↔ ∃ y, a = c₁ (halfLineMk 0, y) ∧ b = c₂ (halfLineMk 0, y) := by
    intro a b
    constructor
    · intro h
      have h' : (a : X) = D.band (b.1.1, rimOf b.2.1, b.2.2.1) := congrArg Subtype.val h
      have h1 : |(b.2.2.1 : ℝ)| = 1 := (abs_le.2 b.2.2.2).antisymm
        (D.band_mem_core_iff.1 (h' ▸ a.2.2))
      have h0 : (b.2.2.1 : ℝ) ≠ 0 := fun e => by simp [e] at h1
      have hs : sideSign (decide (0 < (b.2.2.1 : ℝ))) = b.2.2.1 := by
        simpa [h1] using sideSign_mul_abs h0
      refine ⟨((b.1, decide (0 < (b.2.2.1 : ℝ))), b.2.1), Subtype.ext (h'.trans ?_),
        Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_))⟩
      · simp [c₁, Φ₁, hzero, hs]
      · simp [c₂, Φ₂, hzero, hs]
    · rintro ⟨y, rfl, rfl⟩
      refine Subtype.ext ?_
      simp [j₁, j₂, c₁, c₂, Φ₁, Φ₂, hzero]
  -- the homology of the face and of the annuli
  have hcirc : IsHomologyFinite (Circle × PUnit.{1}) (1 + 2) ∧
      eulerCharacteristic (Circle × PUnit.{1}) = 0 :=
    Manifold.eulerCharacteristic_circle_prod_eq_zero hpt
  obtain ⟨hF, hF0⟩ := hcirc.1.fin_prod (Nat.card (I × Bool))
  let eF : Fin (Nat.card (I × Bool)) × (Circle × PUnit.{1}) ≃ₜ (I × Bool) × Circle :=
    (Homeomorph.ofDiscrete εT).prodCongr (Homeomorph.prodPUnit Circle)
  have : ContractibleSpace (Icc (-1 : ℝ) 1) :=
    (convex_Icc (-1 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  obtain ⟨hann, hann0⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero
    (isHomologyFinite_of_contractibleSpace (X := (Icc (-1 : ℝ) 1)))
  obtain ⟨hB, hB0⟩ := hann.fin_prod k
  let eB : Fin k × (Circle × (Icc (-1 : ℝ) 1)) ≃ₜ I × Circle × (Icc (-1 : ℝ) 1) :=
    (Homeomorph.ofDiscrete (Finite.equivFin I).symm).prodCongr (Homeomorph.refl _)
  have : CompactSpace (Icc (-1 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
  have hglue := eulerCharacteristic_add_of_collars hc₁ hc₂
    (j₁ := j₁) (continuous_subtype_val.subtype_mk _) hj₂
    (fun a b h => Subtype.ext (congrArg (fun y : col j => (y : X)) h)) hi₂ hcov₂ heq
    (hM.of_homeomorph eA) (hB.of_homeomorph eB) (hF.of_homeomorph eF)
  rw [← eulerCharacteristic_eq_of_homeomorph eF, hF0, hcirc.2,
    ← eulerCharacteristic_eq_of_homeomorph eB, hB0, hann0] at hglue
  have hone : eulerCharacteristic PUnit.{1} = 1 := by
    rw [eulerCharacteristic_eq_sum_range 1 fun n hn =>
      bettiNumber_of_contractibleSpace (by omega) _, Finset.sum_range_one,
      bettiNumber_zero_of_pathConnectedSpace]
    simp
  rw [hone, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hT
  push_cast at hT hglue ⊢
  linarith [show eulerCharacteristic (col j) = eulerCharacteristic A from by simpa using hglue]

end LowDimensionalTopology.DiscSystem
