import Canon.Other.Proofs.FiniteType.LieWeightSystem
import Canon.Other.Proofs.Lemmas.FiniteType.LieSuperalgebra.OrderSign

/-!
# Invariance of chord products

For a representation of a metrised Lie superalgebra, the product along a chord word with the
Casimir tensor at every chord and the signs of the crossings is even, commutes with the whole image
of the representation and does not depend on the first point of the word. Where only scalars
commute with the representation it is a multiple of the identity.
-/

namespace Canon.FiniteType

open Module

variable {K L A : Type*} [Field K] [AddCommGroup L] [Module K L] [Ring A] [Algebra K A]

/-- Moving an element to the end of a product costs the scalars of the factors it passes. -/
theorem mul_prod_ofFn_sub_smul_prod_ofFn_mul (a : A) : ∀ {m : ℕ} (z : Fin m → K) (f : Fin m → A),
    a * (List.ofFn f).prod - (∏ k, z k) • ((List.ofFn f).prod * a) =
      ∑ k, (∏ l, if l < k then z l else 1) •
        (List.ofFn (Function.update f k (a * f k - z k • (f k * a)))).prod
  | 0, z, f => by simp
  | m + 1, z, f => by
    have h := mul_prod_ofFn_sub_smul_prod_ofFn_mul a (fun k : Fin m => z k.succ) fun k => f k.succ
    have h0 : ∀ k : Fin m, (Fin.succ k ≠ 0) := Fin.succ_ne_zero
    have hs : ∀ (c : A) (k : Fin m),
        (fun j : Fin m => Function.update f k.succ c j.succ) =
          Function.update (fun j : Fin m => f j.succ) k c := fun c k =>
      Function.update_comp_eq_of_injective f (Fin.succ_injective m) k c
    simp only [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, Fin.prod_univ_succ,
      Function.update_self, Function.update_of_ne (h0 _).symm, Function.update_of_ne (h0 _), hs,
      lt_irrefl, Fin.succ_pos, if_true, if_false, Fin.not_lt_zero, Fin.succ_lt_succ_iff,
      Finset.prod_const_one, mul_one, one_smul]
    simp only [mul_smul, ← mul_smul_comm _ (f 0), ← Finset.mul_sum, ← Finset.smul_sum, ← h]
    simp only [sub_mul, mul_sub, smul_sub, mul_smul_comm, smul_mul_assoc, mul_assoc]
    abel

variable {I α : Type*} [DecidableEq α] {m : ℕ} {w : Fin m → α} {R : Type*} [CommRing R]

/-- A position with the letter of a chord is one of its ends. -/
theorem IsChordWord.eq_or_eq (hw : IsChordWord w) {q : Fin m × Fin m} (hq : q ∈ chordEnds w)
    {l : Fin m} (hl : w l = w q.1) : l = q.1 ∨ l = q.2 := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := mem_chordEnds.1 hq
  exact h.2 ((hw q.1).unique ⟨h.1, hl⟩ ⟨h1.ne', h2.symm⟩)

/-- Chords with the same letter are equal. -/
theorem IsChordWord.eq_of_apply_eq (hw : IsChordWord w) {q x : Fin m × Fin m}
    (hq : q ∈ chordEnds w) (hx : x ∈ chordEnds w) (h : w x.1 = w q.1) : x = q := by
  obtain ⟨hq1, -⟩ := mem_chordEnds.1 hq
  obtain ⟨hx1, hx2⟩ := mem_chordEnds.1 hx
  obtain h1 | h1 := hw.eq_or_eq hq h <;> obtain h2 | h2 := hw.eq_or_eq hq (hx2.symm.trans h) <;>
    simp only [Prod.ext_iff, Fin.ext_iff, Fin.lt_def] at * <;> omega

/-- A sum over the positions of a chord word, taken chord by chord. -/
theorem IsChordWord.sum_eq_sum_chordEnds (hw : IsChordWord w) {M : Type*} [AddCommMonoid M]
    (f : Fin m → M) : ∑ l, f l = ∑ q ∈ chordEnds w, (f q.1 + f q.2) := by
  rw [← (Equiv.ofBijective _ hw.bijective).sum_comp f, Fintype.sum_prod_type,
    ← Finset.sum_coe_sort (chordEnds w) fun q => f q.1 + f q.2]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Fintype.sum_bool, add_comm]
  rfl

/-- Changing the parity of one chord changes the crossing sign by the parities between its ends. -/
theorem crossingSign_add_chord (hw : IsChordWord w) {q : Fin m × Fin m} (hq : q ∈ chordEnds w)
    {t : Fin m → ZMod 2} (ht : ∀ r ∈ chordEnds w, t r.1 = t r.2) (e : ZMod 2) :
    crossingSign R w (fun l => t l + if w l = w q.1 then e else 0) =
      crossingSign R w t * koszulSign R e (∑ l, if q.1 < l ∧ l < q.2 then t l else 0) := by
  have hiff : ∀ x ∈ chordEnds w, (w x.1 = w q.1 ↔ x = q) := fun x hx =>
    ⟨hw.eq_of_apply_eq hq hx, fun h => h ▸ rfl⟩
  have hne : ∀ r ∈ chordCrossings w, ¬(r.1 = q ∧ r.2 = q) := fun r hr h => by
    have := (mem_chordCrossings.1 hr).2.1
    rw [h.1, h.2] at this
    exact lt_irrefl _ this
  have hsum : ∑ r ∈ chordCrossings w,
      ((if r.1 = q then t r.2.1 else 0) + if r.2 = q then t r.1.1 else 0) =
        ∑ l, if q.1 < l ∧ l < q.2 then t l else 0 := by
    have hL : ∑ r ∈ chordCrossings w, (if r.1 = q then t r.2.1 else 0) = ∑ x ∈ chordEnds w,
        if q.1 < x.1 ∧ x.1 < q.2 ∧ q.2 < x.2 then t x.1 else 0 := by
      rw [chordCrossings, Finset.sum_filter, Finset.sum_product,
        Finset.sum_eq_single_of_mem q hq fun x _ hx => Finset.sum_eq_zero fun y _ => by simp [hx]]
      simp
    have hR : ∑ r ∈ chordCrossings w, (if r.2 = q then t r.1.1 else 0) = ∑ x ∈ chordEnds w,
        if x.1 < q.1 ∧ q.1 < x.2 ∧ x.2 < q.2 then t x.1 else 0 := by
      rw [chordCrossings, Finset.sum_filter, Finset.sum_product_right,
        Finset.sum_eq_single_of_mem q hq fun x _ hx => Finset.sum_eq_zero fun y _ => by simp [hx]]
      simp
    rw [hw.sum_eq_sum_chordEnds, Finset.sum_add_distrib, hL, hR, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← ht x hx]
    obtain ⟨hq1, hq2⟩ := mem_chordEnds.1 hq
    obtain ⟨hx1, hx2⟩ := mem_chordEnds.1 hx
    by_cases hxq : x = q
    · subst hxq
      simp
    · have h1 : x.1 ≠ q.1 := fun h => hxq ((hiff x hx).1 (by rw [h]))
      have h2 : x.1 ≠ q.2 := fun h => hxq ((hiff x hx).1 (by rw [h, hq2]))
      have h3 : x.2 ≠ q.1 := fun h => hxq ((hiff x hx).1 (by rw [hx2, h]))
      have h4 : x.2 ≠ q.2 := fun h => hxq ((hiff x hx).1 (by rw [hx2, h, hq2]))
      have h22 : ∀ u : ZMod 2, u + u = 0 := by decide
      simp only [Fin.lt_def, ne_eq, Fin.ext_iff] at *
      split_ifs <;> first | omega | simp [h22]
  rw [← hsum, koszulSign_sum_right, crossingSign, crossingSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r hr => ?_
  obtain ⟨⟨h1, h2⟩, -⟩ := mem_chordCrossings.1 hr
  simp only [hiff _ h1, hiff _ h2]
  by_cases ha : r.1 = q <;> by_cases hb : r.2 = q <;>
    simp [ha, hb, koszulSign_add_left, koszulSign_add_right]
  · exact absurd ⟨ha, hb⟩ (hne r hr)
  all_goals rw [koszulSign_comm e]

variable [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- Sliding an element of parity `e` over both ends of a chord gives zero when its matrix `M` and
the matrix `C` at the chord satisfy `hMC`. -/
theorem sum_slideCasimir_eq_zero (hw : IsChordWord w) {p : I → ZMod 2} {e : ZMod 2}
    {C M : Matrix I I K} (hC : ∀ a d, p a ≠ p d → C a d = 0)
    (hM : ∀ a d, p a ≠ p d + e → M a d = 0)
    (hMC : ∀ a d, (∑ x, M a x * C x d) + koszulSign K e (p a) * ∑ x, C a x * M d x = 0)
    {q : Fin m × Fin m} (hq : q ∈ chordEnds w) (j : Fin m → I) :
    (∑ u ∈ {q.1, q.2}, ∑ a,
      crossingSign K w (p ∘ Function.update j u a) *
        (∏ r ∈ chordEnds w, C (Function.update j u a r.1) (Function.update j u a r.2)) *
        koszulSign K e (∑ l, if l < u then p (j l) else 0) * M (j u) a) = 0 := by
  classical
  obtain ⟨hlt, hwq⟩ := mem_chordEnds.1 hq
  rw [Finset.sum_pair hlt.ne]
  set Z := ∏ r ∈ (chordEnds w).erase q, C (j r.1) (j r.2) with hZ
  have hends : ∀ r ∈ (chordEnds w).erase q, ∀ u, u = q.1 ∨ u = q.2 → r.1 ≠ u ∧ r.2 ≠ u := by
    intro r hr u hu
    obtain ⟨hrq, hr⟩ := Finset.mem_erase.1 hr
    have hu' : w u = w q.1 := by rcases hu with rfl | rfl <;> [rfl; exact hwq.symm]
    exact ⟨fun h => hrq (hw.eq_of_apply_eq hq hr (h ▸ hu')),
      fun h => hrq (hw.eq_of_apply_eq hq hr ((mem_chordEnds.1 hr).2.trans (h ▸ hu')))⟩
  have hrest : ∀ u, u = q.1 ∨ u = q.2 → ∀ a,
      ∏ r ∈ (chordEnds w).erase q, C (Function.update j u a r.1) (Function.update j u a r.2) = Z :=
    fun u hu a => Finset.prod_congr rfl fun r hr => congrArg₂ C
      (Function.update_of_ne (hends r hr u hu).1 a j)
      (Function.update_of_ne (hends r hr u hu).2 a j)
  simp only [← Finset.mul_prod_erase _ _ hq, hrest q.1 (.inl rfl), hrest q.2 (.inr rfl),
    Function.update_self, Function.update_of_ne hlt.ne, Function.update_of_ne hlt.ne']
  by_cases hZ0 : Z = 0
  · simp [hZ0]
  by_cases hpq : p (j q.1) = p (j q.2) + e
  swap
  · rw [Finset.sum_eq_zero fun a _ => ?_, Finset.sum_eq_zero fun a _ => ?_, add_zero]
    · by_cases ha : p (j q.1) = p a
      · rw [hM _ _ fun h => hpq ?_, mul_zero]
        rw [ha, h, add_assoc, (by decide : ∀ u : ZMod 2, u + u = 0) e, add_zero]
      · simp [hC _ _ ha]
    · by_cases ha : p a = p (j q.2)
      · rw [hM _ _ fun h => hpq (ha ▸ h), mul_zero]
      · simp [hC _ _ ha]
  set t : Fin m → ZMod 2 := fun l => if w l = w q.1 then p (j q.2) else p (j l) with htdef
  have ht : ∀ r ∈ chordEnds w, t r.1 = t r.2 := by
    intro r hr
    obtain ⟨-, hwr⟩ := mem_chordEnds.1 hr
    simp only [htdef, ← hwr]
    split_ifs with h
    · rfl
    · by_contra hne
      refine hZ0 (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨?_, hr⟩) (hC _ _ hne))
      rintro rfl
      exact h rfl
  set S := ∑ l, if q.1 < l ∧ l < q.2 then p (j l) else 0 with hS
  have hin : (∑ l, if q.1 < l ∧ l < q.2 then t l else 0) = S := by
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with h
    · exact if_neg fun hl => by rcases hw.eq_or_eq hq hl with rfl | rfl <;> simp at h
    · rfl
  have h0 : ∀ a, crossingSign K w (p ∘ Function.update j q.1 a) * (C a (j q.2) * Z) * M (j q.1) a =
      crossingSign K w t * (C a (j q.2) * Z) * M (j q.1) a := by
    intro a
    by_cases ha : p a = p (j q.2)
    · congr 3
      funext l
      simp only [Function.comp_apply, htdef, Function.update_apply]
      by_cases h1 : l = q.1
      · simp [h1, ha]
      by_cases h2 : l = q.2
      · simp [h2, hlt.ne', hwq]
      rw [if_neg h1, if_neg fun h => (hw.eq_or_eq hq h).elim h1 h2]
    · simp [hC _ _ ha]
  have h1 : ∀ a, crossingSign K w (p ∘ Function.update j q.2 a) * (C (j q.1) a * Z) * M (j q.2) a =
      crossingSign K w t * koszulSign K e S * (C (j q.1) a * Z) * M (j q.2) a := by
    intro a
    by_cases ha : p (j q.1) = p a
    · rw [← hin, ← crossingSign_add_chord hw hq ht e]
      congr 3
      funext l
      simp only [Function.comp_apply, htdef, Function.update_apply]
      by_cases h2 : l = q.2
      · simp [h2, hwq, ← ha, hpq]
      by_cases h1 : l = q.1
      · simp [h1, hlt.ne, hpq]
      rw [if_neg h2, if_neg fun h => (hw.eq_or_eq hq h).elim h1 h2,
        if_neg fun h => (hw.eq_or_eq hq h).elim h1 h2, add_zero]
    · simp [hC _ _ ha]
  have hpre : (∑ l, if l < q.2 then p (j l) else 0) =
      (∑ l, if l < q.1 then p (j l) else 0) + p (j q.1) + S := by
    have hsingle : p (j q.1) = ∑ l, if l = q.1 then p (j l) else 0 := by simp
    conv_rhs => rw [hsingle, hS, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases lt_trichotomy l q.1 with h | h | h
    · simp [h, h.ne, h.not_gt, h.trans hlt]
    · simp [h, hlt]
    · simp [h, h.ne', h.not_gt]
  set P := koszulSign K e (∑ l, if l < q.1 then p (j l) else 0) with hP
  rw [Finset.sum_congr rfl fun a _ => show
      crossingSign K w (p ∘ Function.update j q.1 a) * (C a (j q.2) * Z) * P * M (j q.1) a =
        crossingSign K w t * P * Z * (M (j q.1) a * C a (j q.2)) by linear_combination P * h0 a,
    Finset.sum_congr rfl fun a _ => show
      crossingSign K w (p ∘ Function.update j q.2 a) * (C (j q.1) a * Z) *
          koszulSign K e (∑ l, if l < q.2 then p (j l) else 0) * M (j q.2) a =
        crossingSign K w t * P * Z * koszulSign K e (p (j q.1)) * (C (j q.1) a * M (j q.2) a) by
      rw [hpre, koszulSign_add_right, koszulSign_add_right, ← hP]
      linear_combination P * koszulSign K e (p (j q.1)) * koszulSign K e S * h1 a +
        crossingSign K w t * P * Z * koszulSign K e (p (j q.1)) * C (j q.1) a * M (j q.2) a *
          koszulSign_mul_self (R := K) e S,
    ← Finset.mul_sum, ← Finset.mul_sum]
  linear_combination crossingSign K w t * P * Z * hMC (j q.1) (j q.2)

omit [Fintype I] [DecidableEq I] in
/-- The parities along a chord word add up to zero when the two ends of every chord agree. -/
theorem sum_parity_eq_zero (hw : IsChordWord w) {p : I → ZMod 2} {C : Matrix I I K}
    (hC : ∀ a d, p a ≠ p d → C a d = 0) {i : Fin m → I}
    (h : ∏ q ∈ chordEnds w, C (i q.1) (i q.2) ≠ 0) : ∑ k, p (i k) = 0 := by
  rw [hw.sum_eq_sum_chordEnds]
  refine Finset.sum_eq_zero fun q hq => ?_
  rw [show p (i q.1) = p (i q.2) from by_contra fun hne =>
    h (Finset.prod_eq_zero hq (hC _ _ hne))]
  exact (by decide : ∀ u : ZMod 2, u + u = 0) _

variable {g : LieSuperalgebra K L} {B : LinearMap.BilinForm K L} {b : Basis I K L}
  {p : I → ZMod 2}

/-- The bracket with an element of parity `e` shifts parities by `e`, and preserves the Casimir
tensor of a metric. -/
theorem toMatrix_bracket_casimir (hb : IsHomogeneousBasis g.toSuperGrading b p)
    (hB : g.IsMetric B) {e : ZMod 2} {y : L} (hy : y ∈ g.part e) :
    (∀ a d, p a ≠ p d + e → LinearMap.toMatrix b b (g.bracket y) a d = 0) ∧
      ∀ a d, (∑ x, LinearMap.toMatrix b b (g.bracket y) a x *
            (LinearMap.BilinForm.toMatrix b B)⁻¹ x d) +
          koszulSign K e (p a) * ∑ x, (LinearMap.BilinForm.toMatrix b B)⁻¹ a x *
            LinearMap.toMatrix b b (g.bracket y) d x = 0 := by
  refine ⟨fun a d h => ?_, fun a d => ?_⟩
  · rw [LinearMap.toMatrix_apply]
    exact hb.repr_eq_zero (g.bracket_mem y hy _ (hb d)) (by rwa [add_comm e])
  set G := LinearMap.BilinForm.toMatrix b B with hG
  set C := G⁻¹ with hC
  set M := LinearMap.toMatrix b b (g.bracket y) with hM
  set D : Matrix I I K := Matrix.diagonal fun a => koszulSign K e (p a) with hD
  have hu : IsUnit G.det := isUnit_iff_ne_zero.2
    ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1 hB.nondegenerate)
  have hGM : G * M + D * (M.transpose * G) = 0 := by
    ext a d
    have h₁ : (G * M) a d = B (b a) (g.bracket y (b d)) := by
      conv_rhs => rw [← b.sum_repr (g.bracket y (b d)), map_sum]
      simp only [Matrix.mul_apply, hG, hM, LinearMap.BilinForm.toMatrix_apply,
        LinearMap.toMatrix_apply, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have h₂ : (M.transpose * G) a d = B (g.bracket y (b a)) (b d) := by
      conv_rhs => rw [← b.sum_repr (g.bracket y (b a)), map_sum, LinearMap.sum_apply]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hG, hM,
        LinearMap.BilinForm.toMatrix_apply, LinearMap.toMatrix_apply, map_smul,
        LinearMap.smul_apply, smul_eq_mul]
    rw [Matrix.add_apply, h₁, hD, Matrix.diagonal_mul, h₂, ← hB.invariant,
      g.skew _ (hb a) _ hy, koszulSign_comm (p a)]
    simp
  have hCD : C * D = D * C := by
    ext a d
    rw [hD, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
    by_cases h : p a = p d
    · rw [h]
    · rw [hC, hG, hb.inv_toMatrix_eq_zero hB.nondegenerate hB.even h, mul_zero, mul_zero]
  have hMC : M * C + D * (C * M.transpose) = 0 := by
    calc M * C + D * (C * M.transpose)
        = C * (G * M + D * (M.transpose * G)) * C := by
          rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc C G, hC,
            Matrix.nonsing_inv_mul _ hu, Matrix.one_mul, ← hC, ← Matrix.mul_assoc C D, hCD]
          simp only [Matrix.mul_assoc, hC, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
      _ = 0 := by rw [hGM, Matrix.mul_zero, Matrix.zero_mul]
  have h := congrFun (congrFun hMC a) d
  rw [Matrix.add_apply, hD, Matrix.diagonal_mul] at h
  simpa [Matrix.mul_apply, Matrix.transpose_apply] using h

/-- The Casimir tensor is killed by the bracket. -/
theorem sum_casimir_bracket_eq_zero (hb : IsHomogeneousBasis g.toSuperGrading b p)
    (hB : g.IsMetric B) (h2 : (2 : K) ≠ 0) :
    ∑ x, ∑ a, (LinearMap.BilinForm.toMatrix b B)⁻¹ x a • g.bracket (b x) (b a) = 0 := by
  set S := ∑ x, ∑ a, (LinearMap.BilinForm.toMatrix b B)⁻¹ x a • g.bracket (b x) (b a) with hS
  have h : S = -S := by
    conv_lhs => rw [hS, Finset.sum_comm]
    rw [hS, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hb.inv_toMatrix_comm hB.nondegenerate hB.even hB.supersymm a x,
      g.skew _ (hb a) _ (hb x), smul_neg, smul_smul, mul_right_comm, koszulSign_mul_self, one_mul]
  have h' : (2 : K) • S = 0 := by rw [two_smul]; nth_rw 2 [h]; rw [add_neg_cancel]
  exact (smul_eq_zero.1 h').resolve_left h2

/-- In a representation the product along a chord word, with the Casimir tensor at every chord and
the signs of the crossings. -/
noncomputable def LieSuperalgebra.Representation.chordProduct {V : Type*} [AddCommGroup V]
    [Module K V] {G : SuperGrading K V} [FiniteDimensional K L] (ρ : g.Representation G)
    (B : LinearMap.BilinForm K L) (w : Fin m → α) : Module.End K V :=
  ∑ i : Fin m → _, (crossingSign K w (g.toSuperGrading.homogeneousParity ∘ i) *
    ∏ q ∈ chordEnds w,
      (LinearMap.BilinForm.toMatrix g.toSuperGrading.homogeneousBasis B)⁻¹ (i q.1) (i q.2)) •
    (List.ofFn fun k => ρ.toLinearMap (g.toSuperGrading.homogeneousBasis (i k))).prod

variable {V : Type*} [AddCommGroup V] [Module K V] {G : SuperGrading K V} [FiniteDimensional K L]
  (ρ : g.Representation G)

omit [Fintype I] [DecidableEq I] in
/-- A contraction of a coefficient form is the functional at the product along the word. -/
theorem contract_coefficientForm_eq (φ : Module.End K V →ₗ[K] K) :
    contract g.toSuperGrading B w (ρ.coefficientForm φ m) = φ (ρ.chordProduct B w) := by
  rw [LieSuperalgebra.Representation.chordProduct, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; rfl

omit [FiniteDimensional K L] in
/-- The contracted products along a chord word are even. -/
theorem sum_chordWord_mem_endPart (hB : g.IsMetric B)
    (hb : IsHomogeneousBasis g.toSuperGrading b p) (hw : IsChordWord w) :
    (∑ i : Fin m → I, (crossingSign K w (p ∘ i) *
        ∏ q ∈ chordEnds w, (LinearMap.BilinForm.toMatrix b B)⁻¹ (i q.1) (i q.2)) •
      (List.ofFn fun k => ρ.toLinearMap (b (i k))).prod) ∈ G.endPart 0 := by
  have hprod : ∀ {n : ℕ} (s : Fin n → ZMod 2) (f : Fin n → Module.End K V),
      (∀ k, f k ∈ G.endPart (s k)) → (List.ofFn f).prod ∈ G.endPart (∑ k, s k) := by
    intro n
    induction n with
    | zero => intro s f _ i v hv; simpa using hv
    | succ n ih =>
      intro s f hf i v hv
      rw [List.ofFn_succ, List.prod_cons, Module.End.mul_apply, Fin.sum_univ_succ,
        add_comm (s 0), ← add_assoc]
      exact hf 0 _ _ (ih _ _ (fun k => hf k.succ) i v hv)
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hc : ∏ q ∈ chordEnds w, (LinearMap.BilinForm.toMatrix b B)⁻¹ (i q.1) (i q.2) = 0
  · simp [hc]
  refine Submodule.smul_mem _ _ ?_
  have h := hprod _ _ fun k => ρ.map_mem _ (hb (i k))
  rwa [sum_parity_eq_zero hw (p := p)
    (fun a d h => hb.inv_toMatrix_eq_zero hB.nondegenerate hB.even h) hc]
    at h

omit [Fintype I] [DecidableEq I] in
/-- The product along a chord word is even. -/
theorem chordProduct_mem_endPart (hB : g.IsMetric B) (hw : IsChordWord w) :
    ρ.chordProduct B w ∈ G.endPart 0 :=
  sum_chordWord_mem_endPart ρ hB g.toSuperGrading.isHomogeneousBasis_homogeneousBasis hw

omit [FiniteDimensional K L] in
/-- An element of parity `e` commutes with the contracted products along a chord word. -/
theorem commute_sum_chordWord (hB : g.IsMetric B) (hb : IsHomogeneousBasis g.toSuperGrading b p)
    (hw : IsChordWord w) {e : ZMod 2} {y : L} (hy : y ∈ g.part e) :
    Commute (ρ.toLinearMap y) (∑ i : Fin m → I, (crossingSign K w (p ∘ i) *
        ∏ q ∈ chordEnds w, (LinearMap.BilinForm.toMatrix b B)⁻¹ (i q.1) (i q.2)) •
      (List.ofFn fun k => ρ.toLinearMap (b (i k))).prod) := by
  classical
  set C := (LinearMap.BilinForm.toMatrix b B)⁻¹
  have hC : ∀ a d, p a ≠ p d → C a d = 0 := fun a d h =>
    hb.inv_toMatrix_eq_zero hB.nondegenerate hB.even h
  obtain ⟨hM, hMC⟩ := toMatrix_bracket_casimir hb hB hy
  set M := LinearMap.toMatrix b b (g.bracket y)
  let c : (Fin m → I) → K := fun i =>
    crossingSign K w (p ∘ i) * ∏ q ∈ chordEnds w, C (i q.1) (i q.2)
  let pre : (Fin m → I) → Fin m → K := fun i u =>
    koszulSign K e (∑ l, if l < u then p (i l) else 0)
  let P : MultilinearMap K (fun _ : Fin m => L) (Module.End K V) :=
    (MultilinearMap.mkPiAlgebraFin K m _).compLinearMap fun _ => ρ.toLinearMap
  have hterm : ∀ i, ρ.toLinearMap y * (c i • P (b ∘ i)) - (c i • P (b ∘ i)) * ρ.toLinearMap y =
      ∑ u, ∑ a, (c i * pre i u * M a (i u)) • P (b ∘ Function.update i u a) := by
    intro i
    by_cases hc : c i = 0
    · simp [hc]
    have hz : ∏ k, koszulSign K e (p (i k)) = 1 := by
      rw [← koszulSign_sum_right, sum_parity_eq_zero hw hC (right_ne_zero_of_mul hc),
        koszulSign_zero_right]
    have key := mul_prod_ofFn_sub_smul_prod_ofFn_mul (ρ.toLinearMap y)
      (fun k => koszulSign K e (p (i k))) fun k => ρ.toLinearMap (b (i k))
    rw [hz, one_smul] at key
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    refine (congrArg (c i • ·) key).trans ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hupd : (fun k => ρ.toLinearMap (Function.update (b ∘ i) u (g.bracket y (b (i u))) k)) =
        Function.update (fun k => ρ.toLinearMap (b (i k))) u
          (ρ.toLinearMap y * ρ.toLinearMap (b (i u)) -
            koszulSign K e (p (i u)) • (ρ.toLinearMap (b (i u)) * ρ.toLinearMap y)) := by
      funext k
      obtain rfl | hk := eq_or_ne k u
      · simp [ρ.map_bracket y hy _ (hb (i k))]
      · simp [hk]
    rw [← hupd, smul_smul, show (∏ l, if l < u then koszulSign K e (p (i l)) else 1) = pre i u by
      simp only [pre, koszulSign_sum_right, apply_ite (koszulSign K e), koszulSign_zero_right]]
    change _ • P (Function.update (b ∘ i) u _) = _
    rw [← b.sum_repr (g.bracket y (b (i u))), P.map_update_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [P.map_update_smul, smul_smul, Function.comp_update]
    simp only [M, LinearMap.toMatrix_apply]
  have hflip : ∀ u, ∑ i, ∑ a, (c i * pre i u * M a (i u)) • P (b ∘ Function.update i u a) =
      ∑ j, (∑ a, c (Function.update j u a) * pre j u * M (j u) a) • P (b ∘ j) := by
    intro u
    have hinvol : Function.Involutive fun x : (Fin m → I) × I =>
        (Function.update x.1 u x.2, x.1 u) := fun x => by simp
    simp only [Finset.sum_smul]
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Equiv.sum_comp hinvol.toPerm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hpre : pre (Function.update x.1 u x.2) u = pre x.1 u := congrArg (koszulSign K e)
      (Finset.sum_congr rfl fun l _ => ite_congr rfl (fun h => by simp [h.ne]) fun _ => rfl)
    simp [hpre]
  rw [Commute, SemiconjBy, ← sub_eq_zero, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.sum_congr rfl fun i _ => hterm i).trans ?_
  rw [Finset.sum_comm]
  simp only [hflip]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_smul, hw.sum_eq_sum_chordEnds, Finset.sum_eq_zero fun q hq => ?_, zero_smul]
  rw [← sum_slideCasimir_eq_zero hw hC hM hMC hq j,
    Finset.sum_pair (mem_chordEnds.1 hq).1.ne]

omit [Fintype I] [DecidableEq I] in
/-- The product along a chord word commutes with the whole image of the representation. -/
theorem commute_chordProduct (hB : g.IsMetric B) (hw : IsChordWord w) (y : L) :
    Commute (ρ.toLinearMap y) (ρ.chordProduct B w) := by
  have h : ∀ e, ∀ y ∈ g.part e, Commute (ρ.toLinearMap y) (ρ.chordProduct B w) :=
    fun e y hy => commute_sum_chordWord ρ hB
      g.toSuperGrading.isHomogeneousBasis_homogeneousBasis hw hy
  rw [← Submodule.projection_add_projection_eq_self g.isCompl y, map_add]
  exact (h 0 _ (Submodule.projection_apply_mem _ _)).add_left
    (h 1 _ (Submodule.projection_apply_mem _ _))

section Rotate

variable {w : Fin (m + 1) → α}

omit [FiniteDimensional K L] in
/-- The sum that compares the two base points of a word is killed by the Casimir tensor. -/
theorem sum_slide_first_eq_zero (hB : g.IsMetric B) (h2 : (2 : K) ≠ 0)
    (hb : IsHomogeneousBasis g.toSuperGrading b p) (hw : IsChordWord w)
    (Q : (Fin m → I) → K) :
    ∑ j : Fin (m + 1) → I, (∑ k : Fin m, ∑ a,
      crossingSign K w (p ∘ Function.update j k.succ a) *
        (∏ q ∈ chordEnds w, (LinearMap.BilinForm.toMatrix b B)⁻¹
          (Function.update j k.succ a q.1) (Function.update j k.succ a q.2)) *
        koszulSign K (p (j 0)) (p (j 0) + ∑ l, if l < k.succ then p (j l) else 0) *
        LinearMap.toMatrix b b (g.bracket (b (j 0))) (j k.succ) a) * Q (Fin.tail j) = 0 := by
  classical
  obtain ⟨c, ⟨hc, hwc⟩, -⟩ := hw 0
  obtain ⟨c, rfl⟩ := Fin.exists_succ_eq.2 hc
  have hq : ((0 : Fin (m + 1)), c.succ) ∈ chordEnds w :=
    mem_chordEnds.2 ⟨Fin.succ_pos c, hwc.symm⟩
  set C := (LinearMap.BilinForm.toMatrix b B)⁻¹
  have hC : ∀ a d, p a ≠ p d → C a d = 0 := fun a d h =>
    hb.inv_toMatrix_eq_zero hB.nondegenerate hB.even h
  let t : (Fin (m + 1) → I) → Fin (m + 1) → ZMod 2 := fun j l =>
    if w l = w 0 then 0 else p (j l)
  let Z : (Fin (m + 1) → I) → K := fun j =>
    ∏ q ∈ (chordEnds w).erase (0, c.succ), C (j q.1) (j q.2)
  have hmem : ∀ r ∈ (chordEnds w).erase (0, c.succ), ∀ l, w l = w 0 → r.1 ≠ l ∧ r.2 ≠ l := by
    intro r hr l hl
    obtain ⟨hrq, hr⟩ := Finset.mem_erase.1 hr
    exact ⟨fun h => hrq (hw.eq_of_apply_eq hq hr (h ▸ hl)),
      fun h => hrq (hw.eq_of_apply_eq hq hr ((mem_chordEnds.1 hr).2.trans (h ▸ hl)))⟩
  have key : ∀ j : Fin (m + 1) → I, (∑ k : Fin m, ∑ a,
      crossingSign K w (p ∘ Function.update j k.succ a) *
        (∏ q ∈ chordEnds w, C (Function.update j k.succ a q.1) (Function.update j k.succ a q.2)) *
        koszulSign K (p (j 0)) (p (j 0) + ∑ l, if l < k.succ then p (j l) else 0) *
        LinearMap.toMatrix b b (g.bracket (b (j 0))) (j k.succ) a) =
      crossingSign K w (t j) * Z j *
        ∑ a, C (j 0) a * b.repr (g.bracket (b (j 0)) (b a)) (j c.succ) := by
    intro j
    set e := p (j 0) with he
    obtain ⟨hM, hMC⟩ := toMatrix_bracket_casimir hb hB (hb (j 0))
    set M := LinearMap.toMatrix b b (g.bracket (b (j 0))) with hMdef
    let T : Fin (m + 1) → K := fun u => ∑ a, crossingSign K w (p ∘ Function.update j u a) *
      (∏ q ∈ chordEnds w, C (Function.update j u a q.1) (Function.update j u a q.2)) *
      koszulSign K e (e + ∑ l, if l < u then p (j l) else 0) * M (j u) a
    have hall : ∑ u, T u = T 0 + T c.succ := by
      rw [hw.sum_eq_sum_chordEnds, Finset.sum_eq_single_of_mem _ hq fun q hq' hne => ?_]
      refine (Eq.trans ?_ (congrArg (koszulSign K e e * ·)
        (sum_slideCasimir_eq_zero hw hC hM hMC hq' j))).trans (mul_zero _)
      rw [Finset.sum_pair (mem_chordEnds.1 hq').1.ne, mul_add, Finset.mul_sum, Finset.mul_sum]
      simp only [T, koszulSign_add_right]
      congr 1 <;> exact Finset.sum_congr rfl fun a _ => by ring
    rw [Fin.sum_univ_succ] at hall
    refine (add_left_cancel hall).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_prod_erase _ _ hq, Finset.prod_congr rfl fun r hr => congrArg₂ C
      (Function.update_of_ne (hmem r hr _ hwc).1 a j)
      (Function.update_of_ne (hmem r hr _ hwc).2 a j)]
    simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero c).symm, hMdef,
      LinearMap.toMatrix_apply]
    change _ * (_ * Z j) * _ * _ = _
    by_cases ha : p a = e
    swap
    · simp [hC (j 0) a (Ne.symm ha)]
    by_cases hZ : Z j = 0
    · simp [hZ]
    have ht : ∀ r ∈ chordEnds w, t j r.1 = t j r.2 := by
      intro r hr
      obtain ⟨-, hwr⟩ := mem_chordEnds.1 hr
      simp only [t, ← hwr]
      split_ifs with h
      · rfl
      · by_contra hne
        refine hZ (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨?_, hr⟩) (hC _ _ hne))
        rintro rfl
        exact h rfl
    have hs : p ∘ Function.update j c.succ a = fun l => t j l + if w l = w 0 then e else 0 := by
      funext l
      simp only [Function.comp_apply, t, Function.update_apply]
      by_cases h0 : l = 0
      · simp [h0, ← he, (Fin.succ_ne_zero c).symm]
      by_cases h1 : l = c.succ
      · simp [h1, hwc, ha]
      rw [if_neg h1, if_neg fun h => (hw.eq_or_eq hq h).elim h0 h1,
        if_neg fun h => (hw.eq_or_eq hq h).elim h0 h1, add_zero]
    have hpre : e + ∑ l, (if l < c.succ then p (j l) else 0) =
        ∑ l, if 0 < l ∧ l < c.succ then t j l else 0 := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← he, if_pos (Fin.succ_pos c), ← add_assoc,
        (by decide : ∀ u : ZMod 2, u + u = 0) e, if_neg (by simp)]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Fin.succ_pos, true_and]
      split_ifs with h
      · refine (if_neg fun hl => ?_).symm
        rcases hw.eq_or_eq hq hl with h' | h'
        · exact Fin.succ_ne_zero l h'
        · exact h.ne h'
      · rfl
    rw [hs, crossingSign_add_chord hw hq ht, hpre]
    linear_combination crossingSign K w (t j) * (C (j 0) a * Z j) *
      b.repr (g.bracket (b (j 0)) (b a)) (j c.succ) *
      koszulSign_mul_self (R := K) e (∑ l, if 0 < l ∧ l < c.succ then t j l else 0)
  rw [Finset.sum_congr rfl fun j _ => congrArg (· * Q (Fin.tail j)) (key j),
    ← (Fin.consEquiv fun _ => I).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun j' _ => ?_
  have hind : ∀ x y,
      t (Fin.cons x j') = t (Fin.cons y j') ∧ Z (Fin.cons x j') = Z (Fin.cons y j') :=
    fun x y => by
    refine ⟨funext fun l => ?_, Finset.prod_congr rfl fun r hr => ?_⟩
    · simp only [t]
      split_ifs with h
      · rfl
      · obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 (show l ≠ 0 from fun h' => h (h' ▸ rfl))
        simp
    · obtain ⟨h₁, h₂⟩ := hmem r hr 0 rfl
      obtain ⟨u, hu⟩ := Fin.exists_succ_eq.2 h₁
      obtain ⟨v, hv⟩ := Fin.exists_succ_eq.2 h₂
      simp [← hu, ← hv]
  rcases isEmpty_or_nonempty I with hI | ⟨⟨x₀⟩⟩
  · simp
  have hS := congrArg (fun z => b.repr z (j' c)) (sum_casimir_bracket_eq_zero hb hB h2)
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul, map_zero, Finsupp.zero_apply] at hS
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.tail_cons, Fin.cons_zero, Fin.cons_succ,
    (hind _ x₀).1,
    (hind _ x₀).2]
  rw [← Finset.sum_mul, ← Finset.mul_sum, hS, mul_zero, zero_mul]

omit [FiniteDimensional K L] in
/-- Read in a representation, a chord word may be started at any point. -/
theorem contractInBasis_coefficientForm_rotate (hB : g.IsMetric B) (h2 : (2 : K) ≠ 0)
    (hb : IsHomogeneousBasis g.toSuperGrading b p) (hw : IsChordWord w)
    (φ : Module.End K V →ₗ[K] K) :
    contractInBasis b p B (w ∘ finRotate (m + 1)) (ρ.coefficientForm φ (m + 1)) =
      contractInBasis b p B w (ρ.coefficientForm φ (m + 1)) := by
  classical
  let F : MultilinearMap K (fun _ : Fin (m + 1) => L) K :=
    ((ρ.coefficientForm φ (m + 1)).domDomCongr (finRotate (m + 1))).compLinearMap
      fun k => if k = 0 then g.toSuperGrading.parityOperator else LinearMap.id
  have hF : ∀ i : Fin (m + 1) → I, F (b ∘ i) = koszulSign K (p (i 0)) (p (i 0)) *
      φ ((List.ofFn fun k : Fin m => ρ.toLinearMap (b (i k.succ))).prod *
        ρ.toLinearMap (b (i 0))) := by
    intro i
    simp only [F, MultilinearMap.compLinearMap_apply, MultilinearMap.domDomCongr_apply,
      LieSuperalgebra.Representation.coefficientForm_apply, List.ofFn_succ', finRotate_apply,
      Fin.coeSucc_eq_succ, Fin.last_add_one, List.concat_eq_append, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one, Function.comp_apply, if_true,
      if_neg (Fin.succ_ne_zero _), LinearMap.id_apply,
      g.toSuperGrading.parityOperator_apply_mem (hb (i 0)), map_smul, mul_smul_comm, smul_eq_mul]
  rw [contractInBasis_rotate hb hB.nondegenerate hB.even hB.supersymm hw F]
  swap
  · intro i
    rw [hF, ← mul_assoc, koszulSign_mul_self, one_mul,
      LieSuperalgebra.Representation.coefficientForm_apply, List.ofFn_succ']
    simp [List.prod_append, Fin.coeSucc_eq_succ]
  rw [eq_comm, ← sub_eq_zero, contractInBasis, contractInBasis, ← Finset.sum_sub_distrib]
  set C := (LinearMap.BilinForm.toMatrix b B)⁻¹
  have hC : ∀ a d, p a ≠ p d → C a d = 0 := fun a d h =>
    hb.inv_toMatrix_eq_zero hB.nondegenerate hB.even h
  let c : (Fin (m + 1) → I) → K := fun i =>
    crossingSign K w (p ∘ i) * ∏ q ∈ chordEnds w, C (i q.1) (i q.2)
  let pre : (Fin (m + 1) → I) → Fin m → K := fun i k =>
    koszulSign K (p (i 0)) (p (i 0) + ∑ l, if l < k.succ then p (i l) else 0)
  let P : MultilinearMap K (fun _ : Fin m => L) K := ρ.coefficientForm φ m
  let M : (Fin (m + 1) → I) → Matrix I I K := fun i =>
    LinearMap.toMatrix b b (g.bracket (b (i 0)))
  have hterm : ∀ i, c i * ρ.coefficientForm φ (m + 1) (b ∘ i) - c i * F (b ∘ i) =
      ∑ k, ∑ a, c i * pre i k * M i a (i k.succ) *
        P (Fin.tail (b ∘ Function.update i k.succ a)) := by
    intro i
    by_cases hc : c i = 0
    · simp [hc]
    have hz : ∏ k : Fin m, koszulSign K (p (i 0)) (p (i k.succ)) =
        koszulSign K (p (i 0)) (p (i 0)) := by
      have h := sum_parity_eq_zero hw hC (right_ne_zero_of_mul hc)
      rw [Fin.sum_univ_succ] at h
      rw [← koszulSign_sum_right]
      congr 1
      exact ((by decide : ∀ u v : ZMod 2, u + v = 0 → v = u) _ _ h)
    have key := congrArg φ (mul_prod_ofFn_sub_smul_prod_ofFn_mul (ρ.toLinearMap (b (i 0)))
      (fun k : Fin m => koszulSign K (p (i 0)) (p (i k.succ)))
      fun k => ρ.toLinearMap (b (i k.succ)))
    rw [hz, map_sub, map_smul, smul_eq_mul, map_sum] at key
    rw [LieSuperalgebra.Representation.coefficientForm_apply, List.ofFn_succ, List.prod_cons, hF,
      ← mul_sub]
    refine (congrArg (c i * ·) key).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hupd : (fun l => ρ.toLinearMap
          (Function.update (fun l : Fin m => b (i l.succ)) k
            (g.bracket (b (i 0)) (b (i k.succ))) l)) =
        Function.update (fun l => ρ.toLinearMap (b (i l.succ))) k
          (ρ.toLinearMap (b (i 0)) * ρ.toLinearMap (b (i k.succ)) -
            koszulSign K (p (i 0)) (p (i k.succ)) •
              (ρ.toLinearMap (b (i k.succ)) * ρ.toLinearMap (b (i 0)))) := by
      funext l
      obtain rfl | hl := eq_or_ne l k
      · simp [ρ.map_bracket _ (hb (i 0)) _ (hb (i l.succ))]
      · simp [hl]
    have hpre : (∏ l, if l < k then koszulSign K (p (i 0)) (p (i l.succ)) else 1) = pre i k := by
      simp only [pre, Fin.sum_univ_succ, Fin.succ_pos, if_true, Fin.succ_lt_succ_iff,
        ← add_assoc, (by decide : ∀ u : ZMod 2, u + u = 0), zero_add, koszulSign_sum_right,
        apply_ite (koszulSign K _), koszulSign_zero_right]
    rw [← hupd, map_smul, smul_eq_mul, hpre, ← mul_assoc]
    change _ * P (Function.update _ k _) = _
    rw [← b.sum_repr (g.bracket (b (i 0)) (b (i k.succ))), P.map_update_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [P.map_update_smul, smul_eq_mul, ← mul_assoc, Function.comp_update, Fin.tail_update_succ]
    simp only [M, LinearMap.toMatrix_apply]
    rfl
  refine (Finset.sum_congr rfl fun i _ => hterm i).trans ?_
  rw [Finset.sum_comm]
  have hflip : ∀ k, ∑ i, ∑ a, c i * pre i k * M i a (i k.succ) *
        P (Fin.tail (b ∘ Function.update i k.succ a)) =
      ∑ j, (∑ a, c (Function.update j k.succ a) * pre j k * M j (j k.succ) a) *
        P (Fin.tail (b ∘ j)) := by
    intro k
    have hinvol : Function.Involutive fun x : (Fin (m + 1) → I) × I =>
        (Function.update x.1 k.succ x.2, x.1 k.succ) := fun x => by simp
    simp only [Finset.sum_mul]
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Equiv.sum_comp hinvol.toPerm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h0 : Function.update x.1 k.succ x.2 0 = x.1 0 :=
      Function.update_of_ne (Fin.succ_ne_zero k).symm _ _
    have hpre : pre (Function.update x.1 k.succ x.2) k = pre x.1 k := by
      simp only [pre, h0]
      exact congrArg (fun z => koszulSign K _ (_ + z))
        (Finset.sum_congr rfl fun l _ => ite_congr rfl (fun h => by simp [h.ne]) fun _ => rfl)
    simp [hpre, M, h0]
  simp only [hflip]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  exact sum_slide_first_eq_zero hB h2 hb hw fun i => P (b ∘ i)

end Rotate

omit [Fintype I] [DecidableEq I] in
/-- Where only scalars commute with a representation among even endomorphisms, the product along a
chord word is a multiple of the identity. -/
theorem exists_contract_coefficientForm_eq_of_commutant (hB : g.IsMetric B) (ρ : g.Representation G)
    (hρ : ∀ T ∈ G.endPart 0, (∀ y, Commute (ρ.toLinearMap y) T) → ∃ c : K, T = c • 1)
    (hw : IsChordWord w) :
    ∃ c : K, ∀ φ : Module.End K V →ₗ[K] K,
      contract g.toSuperGrading B w (ρ.coefficientForm φ m) = c * φ 1 := by
  obtain ⟨c, hc⟩ := hρ _ (chordProduct_mem_endPart ρ hB hw) (commute_chordProduct ρ hB hw)
  exact ⟨c, fun φ => by rw [contract_coefficientForm_eq, hc, map_smul, smul_eq_mul]⟩

omit [Fintype I] [DecidableEq I] in
/-- A contraction along a list only depends on the word that spells it. -/
theorem contract_get_eq {l : List α} (h : l = List.ofFn w)
    (Ψ : ∀ n, MultilinearMap K (fun _ : Fin n => L) K) :
    contract g.toSuperGrading B l.get (Ψ l.length) = contract g.toSuperGrading B w (Ψ m) := by
  obtain rfl : l.length = m := by simp [h]
  rw [List.ofFn_injective ((List.ofFn_get l).trans h)]

omit [Fintype I] [DecidableEq I] in
/-- The coefficients of the product along a word of chord ends do not see where it starts. -/
theorem contract_coefficientForm_isRotated (hB : g.IsMetric B) (h2 : (2 : K) ≠ 0)
    (ρ : g.Representation G) (φ : Module.End K V →ₗ[K] K) {l l' : List α} (h : l ~r l')
    (hl : ∀ a ∈ l, l.count a = 2) :
    contract g.toSuperGrading B l.get (ρ.coefficientForm φ _) =
      contract g.toSuperGrading B l'.get (ρ.coefficientForm φ _) := by
  obtain ⟨n, rfl⟩ := h
  induction n generalizing l with
  | zero => rw [List.rotate_zero]
  | succ n ih =>
    cases l with
    | nil => rw [List.rotate_nil]
    | cons x t =>
      have hstep : contract g.toSuperGrading B (x :: t).get (ρ.coefficientForm φ _) =
          contract g.toSuperGrading B ((x :: t).rotate 1).get (ρ.coefficientForm φ _) := by
        rw [contract_get_eq (l := (x :: t).rotate 1)
          (w := (x :: t).get ∘ finRotate (t.length + 1)) (by
            rw [List.ofFn_succ']
            simp [Fin.coeSucc_eq_succ]) (ρ.coefficientForm φ),
          contract_get_eq (w := ((x :: t).get : Fin (t.length + 1) → α)) (List.ofFn_get _).symm
            (ρ.coefficientForm φ)]
        exact (contractInBasis_coefficientForm_rotate ρ hB h2
          g.toSuperGrading.isHomogeneousBasis_homogeneousBasis (isChordWord_get hl) φ).symm
      rw [hstep, ih fun a ha => by
        rw [((x :: t).rotate_perm 1).count_eq]
        exact hl a (List.mem_rotate.1 ha), List.rotate_rotate, Nat.add_comm 1 n]

end Canon.FiniteType
