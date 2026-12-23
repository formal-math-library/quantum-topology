/-
Integer flattenings with vanishing values along a basis of cycles on the cusp.
-/
import Canon.Lemmas.SpineCalculus.Flattening.Parity
import Canon.Lemmas.SpineCalculus.ShapePairing
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Integer flattenings

The equations of a flattening have an integer solution exactly if no family of coefficients in
`ℚ/ℤ` kills all rows and not the right-hand sides.  Such coefficients are twice integral at the
cycles, since these form a basis of the homology of the cusp; then the coefficients at the edges
are one constant plus halves, and the parity lemma says that the right-hand sides are killed.

## See more

* W. D. Neumann, *Combinatorics of triangulations and the Chern–Simons invariant*, Section 6.
-/

noncomputable section

open Finset Equiv

namespace SpineCalculus

open TuraevViro TuraevViro.GluedTetrahedra

/-- Finitely many elements of `ℚ/ℤ` have a common denominator. -/
theorem exists_common_denominator {ι : Type*} [Fintype ι] (x : ι → AddCircle (1 : ℚ)) :
    ∃ D : ℕ, 0 < D ∧ ∃ n : ι → ℤ, ∀ i, x i = (((n i : ℚ) / D : ℚ) : AddCircle (1 : ℚ)) := by
  choose q hq using fun i => QuotientAddGroup.mk_surjective (x i)
  refine ⟨∏ i, (q i).den, prod_pos fun i _ => (q i).pos, ?_⟩
  have : ∀ i, ∃ n : ℤ, q i = (n : ℚ) / ((∏ i, (q i).den : ℕ) : ℚ) := fun i => by
    obtain ⟨m, hm⟩ := dvd_prod_of_mem (fun i => (q i).den) (mem_univ i)
    have hne : ((∏ i, (q i).den : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.2 (prod_pos fun i _ => (q i).pos).ne'
    refine ⟨(q i).num * m, ?_⟩
    rw [eq_div_iff hne, hm, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ← mul_assoc,
      Rat.mul_den_eq_num]
  choose n hn using this
  exact ⟨n, fun i => by rw [← hq, ← hn]⟩

/-- A fraction with denominator `D` vanishes in `ℚ/ℤ` exactly if `D` divides its numerator. -/
theorem coe_div_eq_zero_iff {D : ℕ} (hD : 0 < D) (n : ℤ) :
    (((n : ℚ) / D : ℚ) : AddCircle (1 : ℚ)) = 0 ↔ (D : ℤ) ∣ n := by
  have hne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hD.ne'
  rw [AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    rw [zsmul_one, eq_div_iff hne] at hm
    exact ⟨m, by rw [mul_comm]; exact_mod_cast hm.symm⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m, by rw [zsmul_one, Int.cast_mul, Int.cast_natCast]; field_simp⟩

/-- The element of order two of `ℚ/ℤ`. -/
def half : AddCircle (1 : ℚ) :=
  (((1 : ℤ) : ℚ) / (2 : ℕ) : ℚ)

/-- A multiple of the half vanishes exactly if it is even. -/
theorem zsmul_half_eq_zero_iff (n : ℤ) : n • half = 0 ↔ (2 : ℤ) ∣ n := by
  rw [half, ← AddCircle.coe_zsmul, zsmul_eq_mul, ← mul_div_assoc, ← Int.cast_mul, mul_one]
  exact coe_div_eq_zero_iff two_pos n

/-- Every element killed by two is a multiple of the half. -/
theorem exists_eq_zsmul_half {x : AddCircle (1 : ℚ)} (h : 2 • x = 0) : ∃ n : ℤ, x = n • half := by
  obtain ⟨D, hD, n, hn⟩ := exists_common_denominator fun _ : Unit => x
  rw [hn (), ← AddCircle.coe_nsmul, nsmul_eq_mul, ← mul_div_assoc, ← Int.cast_natCast (R := ℚ) 2,
    ← Int.cast_mul, coe_div_eq_zero_iff hD] at h
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  have hm' : (2 : ℚ) * n () = D * m := by exact_mod_cast hm
  rw [hn (), half, ← AddCircle.coe_zsmul, zsmul_eq_mul]
  refine congrArg _ ?_
  have hne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hD.ne'
  field_simp
  push_cast
  linarith

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- Corner weights with coefficients in an abelian group. -/
def weightCombination {ι A : Type*} [Fintype ι] [AddCommGroup A]
    (w : ι → T.Tet → Fin 4 → Fin 4 → ℤ) (p : ι → A) (t : T.Tet) (a b : Fin 4) : A :=
  ∑ i, w i t a b • p i

/-- The turning row as a sum over the pair of opposite edges. -/
theorem turningRow_eq_oppositeSum (w : T.Tet → Fin 4 → Fin 4 → ℤ) (t : T.Tet) (j : Fin 3) :
    turningRow w t j = oppositeSum (fun t a b => w t a b + w t b a) t j := by
  rw [turningRow, Fin.sum_univ_four]
  fin_cases j
  · show w t 0 1 + w t 1 0 + w t 2 3 + w t 3 2 = w t 0 1 + w t 1 0 + (w t 2 3 + w t 3 2)
    ring
  · show w t 0 2 + w t 1 3 + w t 2 0 + w t 3 1 = w t 0 2 + w t 2 0 + (w t 1 3 + w t 3 1)
    ring
  · show w t 0 3 + w t 1 2 + w t 2 1 + w t 3 0 = w t 0 3 + w t 3 0 + (w t 1 2 + w t 2 1)
    ring

/-- A combination of edge rows is a sum over the pair of opposite edges. -/
theorem sum_edgeCount_smul_eq_oppositeSum {A : Type*} [AddCommGroup A] (k : T.Edge → A)
    (t : T.Tet) (j : Fin 3) :
    ∑ e, (T.edgeCount e t j : ℤ) • k e =
      oppositeSum (fun t a b => k (T.joinEdge t a b)) t j := by
  classical
  have h : ∀ e, (T.edgeCount e t j : ℤ) = T.pairWeight (Pi.single e 1) t j := fun e =>
    congrFun (congrFun (edgeCount_eq_pairWeight e) t) j
  simp [h, GluedTetrahedra.pairWeight, oppositeSum, add_smul, sum_add_distrib, Pi.single_apply]

/-- Corner weights with a cycle as flux have opposite side differences on glued sides. -/
theorem cornerWeight_flux_glue (hO : T.IsOrientedIdeal) {w : T.Tet → Fin 4 → Fin 4 → ℤ}
    (hw : T.sideFlux w ∈ T.peripheralCycles) (f : T.Face) (π : Perm (Fin 4))
    (hπ : Perm.sign π = 1) (hb : π 1 = (T.side (f, false)).2) :
    w (T.side (f, true)).1 (T.perm f (π 0)) (T.perm f (π 3)) -
        w (T.side (f, true)).1 (T.perm f (π 0)) (T.perm f (π 2)) =
      -(w (T.side (f, false)).1 (π 0) (π 2) - w (T.side (f, false)).1 (π 0) (π 3)) := by
  set π' := T.perm f * π * Equiv.swap 2 3 with hπ'
  have h' : Perm.sign π' = 1 := by
    rw [hπ', Perm.sign_mul, Perm.sign_mul, hπ, hO.2 f, Perm.sign_swap (by decide)]
    rfl
  have h0 : π' 0 = T.perm f (π 0) := by simp [hπ', swap_apply_of_ne_of_ne]
  have h1 : π' 1 = (T.side (f, true)).2 := by
    simp [hπ', swap_apply_of_ne_of_ne, hb, T.perm_apex]
  have h := peripheralCycle_glue hw f (a := π 0) (hb ▸ π.injective.ne (by decide))
  rw [← h0, ← h1, ← hb, sideFlux_eq _ _ _ h', sideFlux_eq _ _ _ hπ] at h
  simpa [hπ', swap_apply_of_ne_of_ne] using h

/-- **Coefficients with equal opposite sums are twice integral at a basis of cycles.** -/
theorem two_nsmul_eq_zero_of_oppositeSum_eq {ι : Type*} [Fintype ι] (hO : T.IsOrientedIdeal)
    (w : ι → T.Tet → Fin 4 → Fin 4 → ℤ) (hw : ∀ i, T.sideFlux (w i) ∈ T.peripheralCycles)
    (hgen : ∀ z ∈ T.peripheralCycles, ∃ c : ι → ℤ,
      z - ∑ i, c i • T.sideFlux (w i) ∈ T.peripheralBoundaries)
    (hind : ∀ c : ι → ℤ, ∑ i, c i • T.sideFlux (w i) ∈ T.peripheralBoundaries → c = 0)
    (k : T.Edge → AddCircle (1 : ℚ)) (p : ι → AddCircle (1 : ℚ))
    (hk : ∀ t j, oppositeSum (cornerEdgeWeight k (weightCombination w p)) t j =
      oppositeSum (cornerEdgeWeight k (weightCombination w p)) t 1)
    (i : ι) : 2 • p i = 0 := by
  obtain ⟨v, hv⟩ := exists_cuspVertex_lift (weightCombination w p) (fun f π hπ hb => by
    simp only [weightCombination, ← sum_sub_distrib, ← sub_smul, ← sum_neg_distrib, ← neg_smul,
      cornerWeight_flux_glue hO (hw _) f π hπ hb]) k hk
  obtain ⟨D, hD, n, hn⟩ := exists_common_denominator (Sum.elim p v)
  set P : ι → ℤ := fun i => 2 * n (Sum.inl i)
  set U : T.CuspVertex → ℤ := fun x => n (Sum.inr x)
  have hmem : T.sideFlux (T.vertexWeight U) ∈ T.peripheralBoundaries := ⟨U, rfl⟩
  set Z := ∑ i, P i • T.sideFlux (w i) - T.sideFlux (T.vertexWeight U) with hZdef
  have hZ : Z ∈ T.peripheralCycles :=
    sub_mem (sum_mem fun i _ => zsmul_mem (hw i) _) (peripheralBoundaries_le hO hmem)
  have hdvd : ∀ t a b, (D : ℤ) ∣ Z t a b := by
    intro t a b
    rcases eq_or_ne a b with rfl | hab
    · rw [hZ.1]; exact dvd_zero _
    obtain ⟨π, hπ, rfl, rfl⟩ := exists_even_ordering a b hab
    have h2 : π 0 ≠ π 2 := π.injective.ne (by decide)
    have h3 : π 0 ≠ π 3 := π.injective.ne (by decide)
    set u : AddCircle (1 : ℚ) := (((1 : ℚ) / D : ℚ) : AddCircle (1 : ℚ))
    have hu : ∀ m : ℤ, (((m : ℚ) / D : ℚ) : AddCircle (1 : ℚ)) = m • u := fun m => by
      rw [← AddCircle.coe_zsmul, zsmul_eq_mul, mul_one_div]
    have hp : ∀ i, n (Sum.inl i) • u = p i := fun i => (hu _).symm.trans (hn (Sum.inl i)).symm
    have hv' : ∀ x, U x • u = v x := fun x => (hu _).symm.trans (hn (Sum.inr x)).symm
    rw [← coe_div_eq_zero_iff hD, hu]
    simp only [hZdef, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, sideFlux_eq _ _ _ hπ,
      vertexWeight, dif_pos h2, dif_pos h3, smul_eq_mul, P, sub_smul, Finset.sum_smul, mul_smul,
      hv', hv, weightCombination, smul_sub, smul_sum, sum_sub_distrib, ← natCast_zsmul,
      Nat.cast_ofNat]
    have hmul : ∀ i (a : ℤ), (2 * n (Sum.inl i) * a) • u = (2 * a) • p i := fun i a => by
      rw [← hp, smul_smul, mul_right_comm]
    simp only [smul_smul, ← mul_assoc, hmul]
    abel
  choose z hz using hdvd
  have hD' : (D : ℤ) ≠ 0 := by exact_mod_cast hD.ne'
  have hzmem : z ∈ T.peripheralCycles := by
    refine peripheralCycle_of_laws (fun t a => ?_) (fun t a => ?_) (fun f a ha => ?_)
      fun t a _ hta => absurd (hO.1 t a) hta
    · exact (mul_eq_zero.1 ((hz t a a).symm.trans (peripheralCycle_self hZ t a))).resolve_left hD'
    · refine (mul_eq_zero.1 ?_).resolve_left hD'
      rw [mul_sum, ← peripheralCycle_sum hZ t a]
      exact sum_congr rfl fun b _ => (hz t a b).symm
    · refine mul_left_cancel₀ hD' ?_
      rw [mul_neg, ← hz, ← hz, peripheralCycle_glue hZ f ha]
  obtain ⟨c, hc⟩ := hgen z hzmem
  have hrel : ∑ i, (P i - D * c i) • T.sideFlux (w i) ∈ T.peripheralBoundaries := by
    have hZz : Z = (D : ℤ) • z := funext fun t => funext fun a => funext fun b => hz t a b
    have heq : ∑ i, (P i - D * c i) • T.sideFlux (w i) =
        (D : ℤ) • (z - ∑ i, c i • T.sideFlux (w i)) + T.sideFlux (T.vertexWeight U) := by
      rw [smul_sub, ← hZz, hZdef, smul_sum]
      simp only [smul_smul, sub_smul, sum_sub_distrib]
      abel
    exact heq ▸ add_mem (zsmul_mem hc _) hmem
  have hP : 2 * n (Sum.inl i) = D * c i := sub_eq_zero.1 (congrFun (hind _ hrel) i)
  have hp : p i = (((n (Sum.inl i) : ℚ) / D : ℚ) : AddCircle (1 : ℚ)) := hn (Sum.inl i)
  rw [hp, ← AddCircle.coe_nsmul, nsmul_eq_mul, ← mul_div_assoc, ← Int.cast_natCast (R := ℚ) 2,
    ← Int.cast_mul, coe_div_eq_zero_iff hD]
  exact ⟨c i, hP⟩

/-- With halves at the cycles and equal opposite sums, the sum of the opposite sums is twice the
sum of the edge coefficients. -/
theorem sum_oppositeSum_eq_two_nsmul_sum {ι : Type*} [Fintype ι] (hO : T.IsOrientedIdeal)
    (hcusp : ∃ x, ∀ y, Relation.EqvGen T.VertexStep x y)
    (hcard : Fintype.card T.Edge = Fintype.card T.Tet)
    (w ℓ : ι → T.Tet → Fin 4 → Fin 4 → ℤ)
    (hw : ∀ i, T.sideFlux (w i) ∈ T.peripheralCycles)
    (hpar : ∀ i t a b, (2 : ℤ) ∣ w i t a b - ℓ i t a b)
    (hcross : ∀ i f (π : Perm (Fin 4)), π 1 = (T.side (f, false)).2 →
      ℓ i (T.side (f, true)).1 (T.perm f (π 0)) (T.perm f (π 2)) +
          ℓ i (T.side (f, true)).1 (T.perm f (π 0)) (T.perm f (π 3)) =
        ℓ i (T.side (f, false)).1 (π 0) (π 2) + ℓ i (T.side (f, false)).1 (π 0) (π 3))
    (k : T.Edge → AddCircle (1 : ℚ)) (p : ι → AddCircle (1 : ℚ)) (hp : ∀ i, 2 • p i = 0)
    (hk : ∀ t j, oppositeSum (cornerEdgeWeight k (weightCombination w p)) t j =
      oppositeSum (cornerEdgeWeight k (weightCombination w p)) t 1) :
    ∑ t, oppositeSum (cornerEdgeWeight k (weightCombination w p)) t 1 = 2 • ∑ e, k e := by
  choose h hh using fun i => exists_eq_zsmul_half (hp i)
  set N : T.Tet → Fin 4 → Fin 4 → ℤ := fun t a b => ∑ i, h i * ℓ i t a b with hN
  have hwA : weightCombination w p = fun t a b => N t a b • half := by
    funext t a b
    simp only [weightCombination, hN, hh, sum_smul, smul_smul]
    refine sum_congr rfl fun i _ => sub_eq_zero.1 ?_
    rw [← sub_smul, zsmul_half_eq_zero_iff, mul_comm (h i), ← sub_mul]
    exact dvd_mul_of_dvd_left (hpar i t a b) _
  have htwo : ∀ t a b, 2 • weightCombination w p t a b = 0 := fun t a b => by
    rw [hwA, ← natCast_zsmul, smul_smul, zsmul_half_eq_zero_iff]
    exact Dvd.intro _ rfl
  obtain ⟨d, hd⟩ := exists_two_nsmul_eq hcusp _ htwo (fun f π hπ hb => by
    simp only [weightCombination, ← sum_sub_distrib, ← sub_smul, ← sum_neg_distrib, ← neg_smul,
      cornerWeight_flux_glue hO (hw _) f π hπ hb]) k hk
  choose ε hε using fun e => exists_eq_zsmul_half (x := k e - d)
    (by rw [nsmul_sub, hd, sub_self])
  set E : T.Tet → Fin 4 → Fin 4 → ℤ := fun t a b => ε (T.joinEdge t a b) + (N t a b + N t b a)
  have hE : cornerEdgeWeight k (weightCombination w p) = fun t a b => d + E t a b • half := by
    funext t a b
    simp only [cornerEdgeWeight, hwA, E, add_smul, ← hε]
    abel
  have hopp : ∀ t j, oppositeSum (cornerEdgeWeight k (weightCombination w p)) t j =
      2 • d + oppositeSum E t j • half := fun t j => by
    rw [hE]
    simp only [oppositeSum, add_smul]
    abel
  have hglue : ∀ f : T.Face, sideSum E (T.side (f, true)).1 (T.side (f, true)).2 =
      sideSum E (T.side (f, false)).1 (T.side (f, false)).2 := by
    intro f
    obtain ⟨π, hb⟩ : ∃ π : Perm (Fin 4), π 1 = (T.side (f, false)).2 :=
      ⟨swap 1 _, swap_apply_left _ _⟩
    have hs : ∀ t a b, E t a b = E t b a := fun t a b => by
      simp only [E, joinEdge, TetEdge.join_comm a b, add_comm (N t a b)]
    have i := (T.perm f).injective.comp π.injective
    have hne : ∀ j, j ≠ 1 → π j ≠ (T.side (f, false)).2 := fun j hj => hb ▸ π.injective.ne hj
    have hcrossN : ∀ σ : Perm (Fin 4), σ 1 = (T.side (f, false)).2 →
        N (T.side (f, true)).1 (T.perm f (σ 0)) (T.perm f (σ 2)) +
            N (T.side (f, true)).1 (T.perm f (σ 0)) (T.perm f (σ 3)) =
          N (T.side (f, false)).1 (σ 0) (σ 2) + N (T.side (f, false)).1 (σ 0) (σ 3) :=
      fun σ hσ => by simp only [N, ← sum_add_distrib, ← mul_add, hcross _ f σ hσ]
    have c0 := hcrossN π hb
    have c2 := hcrossN (π * swap 0 2) (by rw [← hb]; rfl)
    have c3 := hcrossN (π * swap 0 3) (by rw [← hb]; rfl)
    simp only [Perm.mul_apply, swap_apply_left, swap_apply_right,
      show (swap (0 : Fin 4) 2) 3 = 3 by decide, show (swap (0 : Fin 4) 3) 2 = 2 by decide]
      at c2 c3
    rw [← T.perm_apex f, ← hb,
      sideSum_eq hs (T.side (f, false)).1 (a := π 0) (b := π 2) (c := π 3)
        (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide))
        (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide)),
      sideSum_eq hs (T.side (f, true)).1 (a := T.perm f (π 0)) (b := T.perm f (π 2))
        (c := T.perm f (π 3)) (d := T.perm f (π 1)) (i.ne (by decide : (0 : Fin 4) ≠ 2))
        (i.ne (by decide : (0 : Fin 4) ≠ 3)) (i.ne (by decide : (0 : Fin 4) ≠ 1))
        (i.ne (by decide : (2 : Fin 4) ≠ 3)) (i.ne (by decide : (2 : Fin 4) ≠ 1))
        (i.ne (by decide : (3 : Fin 4) ≠ 1))]
    simp only [E, T.joinEdge_glue f (π.injective.ne (show (0 : Fin 4) ≠ 2 by decide))
        (hne 0 (by decide)) (hne 2 (by decide)),
      T.joinEdge_glue f (π.injective.ne (show (0 : Fin 4) ≠ 3 by decide))
        (hne 0 (by decide)) (hne 3 (by decide)),
      T.joinEdge_glue f (π.injective.ne (show (2 : Fin 4) ≠ 3 by decide))
        (hne 2 (by decide)) (hne 3 (by decide))]
    linarith
  have ha : ∀ t j, (2 : ℤ) ∣ oppositeSum E t j - oppositeSum E t 1 := fun t j => by
    have := hk t j
    rw [hopp, hopp, add_right_inj, ← sub_eq_zero, ← sub_smul, zsmul_half_eq_zero_iff] at this
    exact this
  have hsum := even_sum_of_oppositeSum hcusp hglue _ ha
  simp only [hopp, sum_add_distrib, ← sum_smul, (zsmul_half_eq_zero_iff _).2 hsum, add_zero,
    smul_sum, hd, sum_const, card_univ, hcard]

/-- **Integer flattenings exist.**  On a one-cusped oriented ideal gluing with as many edges as
tetrahedra, let the fluxes of the corner weights `w i` form a basis of the cycles on the cusp
modulo boundaries and `w i` be congruent modulo two to crossing counts `ℓ i`, equal on glued sides.
Then integers at the pairs of opposite edges have sum `1` in each tetrahedron, `2` around each
edge and `0` along each row. -/
theorem exists_flattening_of_basis {ι : Type*} [Fintype ι] (hO : T.IsOrientedIdeal)
    (hcusp : ∃ x, ∀ y, Relation.EqvGen T.VertexStep x y)
    (hcard : Fintype.card T.Edge = Fintype.card T.Tet)
    (w ℓ : ι → T.Tet → Fin 4 → Fin 4 → ℤ)
    (hw : ∀ i, T.sideFlux (w i) ∈ T.peripheralCycles)
    (hgen : ∀ z ∈ T.peripheralCycles, ∃ c : ι → ℤ,
      z - ∑ i, c i • T.sideFlux (w i) ∈ T.peripheralBoundaries)
    (hind : ∀ c : ι → ℤ, ∑ i, c i • T.sideFlux (w i) ∈ T.peripheralBoundaries → c = 0)
    (hpar : ∀ i t a b, (2 : ℤ) ∣ w i t a b - ℓ i t a b)
    (hcross : ∀ i f (π : Perm (Fin 4)), π 1 = (T.side (f, false)).2 →
      ℓ i (T.side (f, true)).1 (T.perm f (π 0)) (T.perm f (π 2)) +
          ℓ i (T.side (f, true)).1 (T.perm f (π 0)) (T.perm f (π 3)) =
        ℓ i (T.side (f, false)).1 (π 0) (π 2) + ℓ i (T.side (f, false)).1 (π 0) (π 3)) :
    ∃ f : T.Tet → Fin 3 → ℤ, (∀ t, ∑ j, f t j = 1) ∧
      (∀ e, ∑ t, ∑ j, (T.edgeCount e t j : ℤ) * f t j = 2) ∧
      ∀ i, ∑ t, ∑ j, turningRow (w i) t j * f t j = 0 := by
  classical
  let R : T.Tet ⊕ T.Edge ⊕ ι → T.Tet → Fin 3 → ℤ :=
    Sum.elim (fun t s _ => if s = t then 1 else 0)
      (Sum.elim (fun e t j => (T.edgeCount e t j : ℤ)) fun i => turningRow (w i))
  let rhs : T.Tet ⊕ T.Edge ⊕ ι → ℤ := Sum.elim 1 (Sum.elim (fun _ => 2) 0)
  let Φ : (T.Tet → Fin 3 → ℤ) →ₗ[ℤ] T.Tet ⊕ T.Edge ⊕ ι → ℤ :=
    { toFun := fun f r => ∑ t, ∑ j, R r t j * f t j
      map_add' := fun f g => by
        funext r
        simp [mul_add, sum_add_distrib]
      map_smul' := fun m f => by
        funext r
        simp [mul_sum, mul_left_comm] }
  suffices rhs ∈ LinearMap.range Φ by
    obtain ⟨f, hf⟩ := this
    refine ⟨f, fun t => ?_, fun e => congrFun hf (Sum.inr (Sum.inl e)),
      fun i => congrFun hf (Sum.inr (Sum.inr i))⟩
    simpa [Φ, R, rhs, ite_mul] using congrFun hf (Sum.inl t)
  rw [← Submodule.Quotient.mk_eq_zero]
  refine CharacterModule.eq_zero_of_character_apply fun χ => ?_
  let ψ : (T.Tet ⊕ T.Edge ⊕ ι → ℤ) →ₗ[ℤ] AddCircle (1 : ℚ) :=
    χ.toIntLinearMap.comp (LinearMap.range Φ).mkQ
  let y (r : T.Tet ⊕ T.Edge ⊕ ι) : AddCircle (1 : ℚ) := ψ (Pi.single r 1)
  have hψ : ∀ v, ψ v = ∑ r, v r • y r := fun v => by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp only [y, map_sum, map_zsmul]
  have hrow : ∀ f, ψ (Φ f) = 0 := fun f => by
    show χ (Submodule.Quotient.mk (Φ f)) = 0
    rw [(Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self Φ f)]
    exact map_zero χ
  set k : T.Edge → AddCircle (1 : ℚ) := fun e => y (Sum.inr (Sum.inl e))
  set p : ι → AddCircle (1 : ℚ) := fun i => y (Sum.inr (Sum.inr i))
  have hk : ∀ t j, oppositeSum (cornerEdgeWeight k (weightCombination w p)) t j =
      -y (Sum.inl t) := by
    intro t j
    have h1 : ∀ r, Φ (Pi.single t (Pi.single j 1)) r = R r t j := fun r => by
      show ∑ s, ∑ i, R r s i * _ = _
      rw [sum_eq_single t (fun s _ hs => by simp [hs]) (by simp),
        sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
      simp
    have h := hrow (Pi.single t (Pi.single j 1))
    simp only [hψ, h1, Fintype.sum_sum_type, R, Sum.elim_inl, Sum.elim_inr, ite_smul, one_smul,
      zero_smul, sum_ite_eq, mem_univ, if_true] at h
    rw [sum_edgeCount_smul_eq_oppositeSum k t j] at h
    rw [eq_neg_iff_add_eq_zero, ← h, add_comm]
    refine congrArg (_ + ·) ?_
    simp only [turningRow_eq_oppositeSum, oppositeSum, cornerEdgeWeight, weightCombination,
      add_smul, sum_add_distrib, p, k]
    abel
  have hk' : ∀ t j, oppositeSum (cornerEdgeWeight k (weightCombination w p)) t j =
      oppositeSum (cornerEdgeWeight k (weightCombination w p)) t 1 := fun t j => by rw [hk, hk]
  have htotal := sum_oppositeSum_eq_two_nsmul_sum hO hcusp hcard w ℓ hw hpar hcross k p
    (two_nsmul_eq_zero_of_oppositeSum_eq hO w hw hgen hind k p hk') hk'
  show ψ rhs = 0
  simp only [hk, sum_neg_distrib, smul_sum] at htotal
  simp [hψ, Fintype.sum_sum_type, rhs, k] at htotal ⊢
  simp only [two_zsmul, two_nsmul] at htotal ⊢
  rw [← htotal]
  abel

end SpineCalculus

end
