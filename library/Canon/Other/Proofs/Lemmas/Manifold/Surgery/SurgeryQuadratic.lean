import Canon.Other.Proofs.Lemmas.Knot.LinkingMatrixSymm
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeParity
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianExists
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianLiftRelations
import Canon.Other.Proofs.Manifold.Surgery.SpincPhase
import Mathlib.Data.ZMod.Basic

/-!
# The quadratic linking function modulo one

Modulo two a symmetric integral form is its diagonal, so the quadratic function of a Chern vector
with the parity of the diagonal does not see even changes of lifts. The same congruence shows that
the function agrees modulo one on two presentations related by linking matrices of carried cores.

## Main results

* `Canon.surgeryQuadratic_add_two_mul`
* `Canon.surgeryQuadratic_eq_of_transfer`
* `Canon.SpatialFramedLink.surgeryQuadratic_eq_of_isMeridianLift`
-/

noncomputable section

open Finset
open scoped Manifold ContDiff

namespace Canon

/-- The function is `-(a·a)/8 - (a·s)/4`. -/
theorem surgeryQuadratic_eq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (s : Fin n → ℤ)
    (a : Fin n → ℂ) :
    surgeryQuadratic B s a =
      -(∑ i, ∑ j, a i * (B i j : ℂ) * a j) / 8 - (∑ i, a i * (s i : ℂ)) / 4 := by
  simp only [surgeryQuadratic, div_mul_eq_mul_div, mul_div_assoc', div_div, ← Finset.sum_div]
  ring

/-- A charge, of the parity of one plus the linking with the other components, gives a Chern
vector with the parity of the framings. -/
theorem two_dvd_chernVectorOfCharge_sub {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (k : Fin n → ℤ)
    (i : Fin n) (h : (2 : ℤ) ∣ k i + 1 + ∑ j ∈ Finset.univ.erase i, B i j) :
    (2 : ℤ) ∣ chernVectorOfCharge B k i - B i i := by
  rw [chernVectorOfCharge, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  omega

/-- Modulo two the value of a symmetric form on a vector is the sum of the diagonal terms. -/
theorem two_dvd_form_sub_diagonal : ∀ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ), B.IsSymm →
    ∀ m : Fin n → ℤ, (2 : ℤ) ∣ (∑ i, ∑ j, m i * B i j * m j) - ∑ i, B i i * m i
  | 0, _, _, _ => by simp
  | n + 1, B, hB, m => by
    obtain ⟨l, hl⟩ := two_dvd_form_sub_diagonal (fun i j : Fin n => B i.succ j.succ)
      (Matrix.IsSymm.ext fun i j => hB.apply i.succ j.succ) fun i => m i.succ
    obtain ⟨e, he⟩ := even_iff_two_dvd.1 (Int.even_mul_succ_self (m 0 - 1))
    refine ⟨l + (∑ j : Fin n, m 0 * B 0 j.succ * m j.succ) + B 0 0 * e, ?_⟩
    simp only [Fin.sum_univ_succ, Finset.sum_add_distrib]
    have hs : ∑ i : Fin n, m i.succ * B i.succ 0 * m 0 = ∑ j : Fin n, m 0 * B 0 j.succ * m j.succ :=
      Finset.sum_congr rfl fun i _ => by rw [hB.apply 0 i.succ]; ring
    linear_combination hl + hs + B 0 0 * he

/-- For a Chern vector with the parity of the framings and numbers `a` that the matrix carries into
`2ℤ`, as the lifts of a class of the surgery are, another lift changes the function by an
integer. -/
theorem surgeryQuadratic_add_two_mul {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.IsSymm)
    (s : Fin n → ℤ) (hs : ∀ i, (2 : ℤ) ∣ s i - B i i) (a : Fin n → ℂ)
    (ha : ∀ i, ∃ l : ℤ, ∑ j, (B i j : ℂ) * a j = 2 * l) (m : Fin n → ℤ) :
    (QuotientAddGroup.mk (surgeryQuadratic B s fun i => a i + 2 * m i) :
        ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) = QuotientAddGroup.mk (surgeryQuadratic B s a) := by
  choose l hl using ha
  choose t ht using hs
  obtain ⟨w, hw⟩ := two_dvd_form_sub_diagonal B hB m
  obtain ⟨p, hp⟩ : ∃ p : ℤ, ∑ i, (B i i * m i + s i * m i) = 2 * p := by
    refine ⟨∑ i, (B i i * m i + t i * m i), ?_⟩
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by linear_combination m i * ht i
  have h1 : ∑ i, ∑ j, (m i : ℂ) * (B i j : ℂ) * a j = ∑ i, (m i : ℂ) * (2 * l i) :=
    Finset.sum_congr rfl fun i _ => by rw [← hl i, Finset.mul_sum]; simp [mul_assoc]
  have h2 : ∑ i, ∑ j, a i * (B i j : ℂ) * (m j : ℂ) = ∑ i, ∑ j, (m i : ℂ) * (B i j : ℂ) * a j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hB.apply i j]; ring
  have h3 : (∑ i, ∑ j, (m i : ℂ) * (B i j : ℂ) * (m j : ℂ)) + ∑ i, (m i : ℂ) * (s i : ℂ) =
      2 * (w : ℂ) + 2 * (p : ℂ) := by
    have h : (∑ i, ∑ j, m i * B i j * m j) + ∑ i, m i * s i = 2 * w + 2 * p := by
      rw [Finset.sum_add_distrib] at hp
      rw [show ∑ i, m i * s i = ∑ i, s i * m i from Finset.sum_congr rfl fun i _ => mul_comm _ _]
      linear_combination hw + hp
    exact_mod_cast h
  have e1 : ∑ i, ∑ j, (a i + 2 * m i) * (B i j : ℂ) * (a j + 2 * m j) =
      (∑ i, ∑ j, a i * (B i j : ℂ) * a j) + 2 * (∑ i, ∑ j, a i * (B i j : ℂ) * (m j : ℂ)) +
        2 * (∑ i, ∑ j, (m i : ℂ) * (B i j : ℂ) * a j) +
        4 * ∑ i, ∑ j, (m i : ℂ) * (B i j : ℂ) * (m j : ℂ) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ i, (a i + 2 * m i) * (s i : ℂ) =
      (∑ i, a i * (s i : ℂ)) + 2 * ∑ i, (m i : ℂ) * (s i : ℂ) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h4 : ∑ i, (m i : ℂ) * (2 * l i) = 2 * ∑ i, (m i : ℂ) * (l i : ℂ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [QuotientAddGroup.eq, surgeryQuadratic_eq, surgeryQuadratic_eq, e1, e2, h2, h1, h4]
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨(∑ i, m i * l i) + w + p, ?_⟩
  simp only [zsmul_eq_mul, mul_one]
  push_cast
  linear_combination (-1 / 2 : ℂ) * h3

/-- The functions of two vectors agree modulo one if the integers `X`, `Λ` and `Y`, the linking
of carried cores with the second link, among themselves and with the carried zeros, relate the
lifts and the charges, with the parities that framings give. -/
theorem surgeryQuadratic_eq_of_transfer {n n' : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    {B' : Matrix (Fin n') (Fin n') ℤ} {Λ : Matrix (Fin n) (Fin n) ℤ} (hB : B.IsSymm)
    (hB' : B'.IsSymm) (hΛ : Λ.IsSymm) (X : Fin n → Fin n' → ℤ) (Y d k m : Fin n → ℤ)
    (k' : Fin n' → ℤ) (a : Fin n → ℂ) (a' : Fin n' → ℂ)
    (hm : ∀ l, ∑ i, (B l i : ℂ) * a i = 2 * m l)
    (hrow : ∀ j, ∑ i, (B' j i : ℂ) * a' i + ∑ l, (X l j : ℂ) * (2 * m l) = 0)
    (hcol : ∀ l, ∑ j, (X l j : ℂ) * a' j + ∑ i, (Λ l i : ℂ) * (2 * m i) = -a l)
    (hk : ∑ l, a l * ((k l : ℂ) - 1) = ∑ j, a' j * ((k' j : ℂ) - 1) +
      2 * ∑ l, (m l : ℂ) * (Y l : ℂ) + 2 * ∑ l, (m l : ℂ) * (d l : ℂ))
    (hpar : ∀ l, (∑ j, (X l j : ZMod 2)) + (Y l : ZMod 2) = 1 + (Λ l l : ZMod 2) + (d l : ZMod 2)) :
    (QuotientAddGroup.mk (surgeryQuadratic B (chernVectorOfCharge B k) a) :
        ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) =
      QuotientAddGroup.mk (surgeryQuadratic B' (chernVectorOfCharge B' k') a') := by
  obtain ⟨w, hw⟩ := two_dvd_form_sub_diagonal Λ hΛ m
  have he : ∀ l, (2 : ℤ) ∣ (∑ j, X l j) + Y l - (1 + Λ l l + d l) := fun l => by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
    push_cast
    rw [hpar l, sub_self]
  choose e he using he
  obtain ⟨p, hp⟩ : ∃ p : ℤ, (∑ i, ∑ j, m i * Λ i j * m j) +
      ∑ l, m l * (Y l + d l - 1 - ∑ j, X l j) = 2 * p := by
    refine ⟨w + ∑ l, m l * (Λ l l + d l + e l - ∑ j, X l j), ?_⟩
    have h : ∑ l, (Λ l l * m l + m l * (Y l + d l - 1 - ∑ j, X l j)) =
        ∑ l, 2 * (m l * (Λ l l + d l + e l - ∑ j, X l j)) :=
      Finset.sum_congr rfl fun l _ => by linear_combination m l * he l
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h
    linear_combination hw + h
  have hpC : (∑ i, ∑ j, (m i : ℂ) * (Λ i j : ℂ) * (m j : ℂ)) +
      ∑ l, (m l : ℂ) * ((Y l : ℂ) + (d l : ℂ) - 1 - ∑ j, (X l j : ℂ)) = 2 * (p : ℂ) := by
    exact_mod_cast hp
  -- the squares and the sums of rows
  have e1 : ∑ i, ∑ j, a i * (B i j : ℂ) * a j = 2 * ∑ l, a l * (m l : ℂ) := by
    simp only [mul_assoc, ← Finset.mul_sum, hm]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have e2 : ∑ i, a i * ∑ j, (B i j : ℂ) = 2 * ∑ l, (m l : ℂ) := by
    rw [Finset.mul_sum, ← Finset.sum_congr rfl fun l _ => hm l, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hB.apply i j]; ring
  have hrow' : ∀ j, ∑ i, (B' j i : ℂ) * a' i = -∑ l, (X l j : ℂ) * (2 * m l) := fun j => by
    linear_combination hrow j
  have e3 : ∑ i, ∑ j, a' i * (B' i j : ℂ) * a' j = 2 * ∑ l, a l * (m l : ℂ) +
      4 * ∑ i, ∑ j, (m i : ℂ) * (Λ i j : ℂ) * (m j : ℂ) := by
    calc ∑ i, ∑ j, a' i * (B' i j : ℂ) * a' j
        = ∑ i, a' i * -∑ l, (X l i : ℂ) * (2 * m l) := by
          simp only [mul_assoc, ← Finset.mul_sum, hrow']
      _ = ∑ l, -(2 * (m l : ℂ)) * ∑ j, (X l j : ℂ) * a' j := by
          simp only [Finset.mul_sum, mul_neg, ← Finset.sum_neg_distrib]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ l, (2 * (a l * (m l : ℂ)) + 4 * ((m l : ℂ) * ∑ i, (Λ l i : ℂ) * (m i : ℂ))) :=
          Finset.sum_congr rfl fun l _ => by
            rw [show ∑ j, (X l j : ℂ) * a' j = -a l - 2 * ∑ i, (Λ l i : ℂ) * (m i : ℂ) from by
              rw [Finset.mul_sum, eq_sub_iff_add_eq, ← hcol l]
              exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)]
            ring
      _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
          exact congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
  have e4 : ∑ i, a' i * ∑ j, (B' i j : ℂ) = -2 * ∑ l, (m l : ℂ) * ∑ j, (X l j : ℂ) := by
    calc ∑ i, a' i * ∑ j, (B' i j : ℂ)
        = ∑ j, ∑ i, (B' j i : ℂ) * a' i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [hB'.apply i j]; ring
      _ = _ := by
          simp only [hrow', Finset.sum_neg_distrib, Finset.mul_sum]
          rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
  have hs : ∀ {r : ℕ} (C : Matrix (Fin r) (Fin r) ℤ) (h : Fin r → ℤ) (b : Fin r → ℂ),
      ∑ i, b i * (chernVectorOfCharge C h i : ℂ) =
        (∑ i, b i * ∑ j, (C i j : ℂ)) - ∑ i, b i * ((h i : ℂ) - 1) := fun C h b => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [chernVectorOfCharge]; push_cast; ring
  have e5 : ∑ l, (m l : ℂ) * ((Y l : ℂ) + (d l : ℂ) - 1 - ∑ j, (X l j : ℂ)) =
      (∑ l, (m l : ℂ) * (Y l : ℂ)) + (∑ l, (m l : ℂ) * (d l : ℂ)) - ∑ l, (m l : ℂ) -
        ∑ l, (m l : ℂ) * ∑ j, (X l j : ℂ) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [QuotientAddGroup.eq, surgeryQuadratic_eq, surgeryQuadratic_eq, hs, hs, e1, e2, e3, e4, hk]
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨-p, ?_⟩
  simp only [zsmul_eq_mul, mul_one]
  push_cast
  linear_combination (1 / 2 : ℂ) * hpC - (1 / 2 : ℂ) * e5

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M] {L : SpatialFramedLink}
  {o : ManifoldOrientation (𝓡 3) M}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M} {u : NonsingularVectorField 3 M}
  {k : Fin L.numComponents → ℤ} {c : singularHomology 1 M →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
  {a b : Fin L.numComponents → ℂ}

/-- On one presentation the function of a charge does not depend on the lifts of a class. -/
theorem SpatialFramedLink.surgeryQuadratic_eq_of_isMeridianLift
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber) (hk : L.toLink.HasCharge o τ ψ σ u k)
    (ha : L.IsMeridianLift ψ c a) (hb : L.IsMeridianLift ψ c b) :
    (QuotientAddGroup.mk (surgeryQuadratic L.linkingMatrix
        (chernVectorOfCharge L.linkingMatrix k) b) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) =
      QuotientAddGroup.mk (surgeryQuadratic L.linkingMatrix
        (chernVectorOfCharge L.linkingMatrix k) a) := by
  have hm : ∀ i, ∃ m : ℤ, b i = a i + 2 * m := fun i => by
    obtain ⟨γ, hγ⟩ := hτ.1.exists_isMeridianLoop i
    let γ' : C(Circle, M) := (hk.1.exteriorMap.comp L.toLink.complementMap).comp γ
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1
      (QuotientAddGroup.eq.1 ((ha i γ γ' hγ fun _ => rfl).trans (hb i γ γ' hγ fun _ => rfl).symm))
    exact ⟨m, by simp only [zsmul_eq_mul] at hm; linear_combination -hm⟩
  choose m hm using hm
  obtain rfl : b = fun i => a i + 2 * m i := funext hm
  exact surgeryQuadratic_add_two_mul _ L.isSymm_linkingMatrix _
    (fun i => two_dvd_chernVectorOfCharge_sub _ k i (two_dvd_of_hasCharge hk i)) a
    (ha.exists_linkingMatrix_sum_eq hτ hk.1) m

end Canon

end
