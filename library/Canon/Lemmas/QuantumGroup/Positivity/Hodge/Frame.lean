/-
Forms of degree two as bilinear forms and smooth unitary frames.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.FubiniStudy.TwoForm
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.KahlerFrame

/-!
# Forms of degree two and unitary frames

A form of degree two is an antisymmetric bilinear form on vectors and pullback is composition.
A smooth field of forms of degree two that `J` fixes and that is positive on complex lines is
carried to `∑ dx_k ∧ dy_k` by a smooth field of complex linear automorphisms.

## Main results

* `HodgeRiemann.Form.bilin`: the values of a form of degree two on pairs of vectors.
* `HodgeRiemann.Form.bilin_pullback`: pullback is composition.
* `HodgeRiemann.Form.exists_unitaryFrame`: the frame of a positive invariant field.
-/

open Finset
open scoped ContDiff Matrix

noncomputable section

namespace HodgeRiemann

namespace Form

variable {d e : ℕ}

/-- The values of the part of degree two of a form on pairs of vectors. -/
def bilin : Form d →ₗ[ℝ] (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ) →ₗ[ℝ] ℝ where
  toFun f := ∑ a, ∑ b, if a < b then f ({a, b} : Finset (Coord d)) •
    ((coordFun a).smulRight (coordFun b) - (coordFun b).smulRight (coordFun a)) else 0
  map_add' f g := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    split_ifs <;> simp [add_apply, add_smul]
  map_smul' r f := by
    simp only [RingHom.id_apply, smul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    split_ifs <;> simp [smul_apply, smul_smul]

theorem bilin_apply (f : Form d) (u v : Fin d → ℂ) : bilin f u v = ∑ a, ∑ b,
    if a < b then f ({a, b} : Finset (Coord d)) *
      (coordFun a u * coordFun b v - coordFun b u * coordFun a v) else 0 := by
  simp only [bilin, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  split_ifs <;> simp [smul_eq_mul]

theorem bilin_antisymm (f : Form d) (u v : Fin d → ℂ) : bilin f u v = -bilin f v u := by
  simp only [bilin_apply, ← sum_neg_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  split_ifs <;> ring

theorem pair_eq_iff {a b c g : Coord d} (hab : a < b) (hcg : c < g) :
    ({a, b} : Finset (Coord d)) = {c, g} ↔ a = c ∧ b = g := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have ha : a = c ∨ a = g := by
    have := mem_insert_self a ({b} : Finset (Coord d))
    rw [h] at this
    simpa using this
  have hb : b = c ∨ b = g := by
    have := mem_insert_of_mem (a := b) (b := a) (mem_singleton_self b)
    rw [h] at this
    simpa using this
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd hab (lt_irrefl _)
  · exact ⟨rfl, rfl⟩
  · exact absurd (hab.trans hcg) (lt_irrefl _)
  · exact absurd hab (lt_irrefl _)

theorem bilin_coordVec (f : Form d) {a b : Coord d} (h : a < b) :
    bilin f (coordVec a) (coordVec b) = f ({a, b} : Finset (Coord d)) := by
  rw [bilin_apply, sum_eq_single a, sum_eq_single b]
  · simp [h, h.ne, h.ne', coordFun_coordVec]
  · intro g _ hg
    simp [coordFun_coordVec, hg, h.ne]
  · simp
  · intro c _ hc
    refine sum_eq_zero fun g _ => ?_
    split_ifs with hcg
    · simp only [coordFun_coordVec, hc]
      by_cases hca : g = a
      · subst hca
        simp [(hcg.trans h).ne]
      · simp [hca]
    · rfl
  · simp

/-- A form of degree two is the combination of the products of coordinate covectors. -/
theorem sum_pairs {f : Form d} (hf : f ∈ gr d 2) : (∑ a, ∑ b, if a < b then
    f ({a, b} : Finset (Coord d)) • (coordForm a * coordForm b) else 0) = f := by
  have hprod : ∀ {a b : Coord d}, a < b → coordForm a * coordForm b = monomial {a, b} :=
    fun {a b} h => coordForm_mul_coordForm_of_lt h
  ext s
  simp only [sum_apply]
  by_cases hs : s.card = 2
  · obtain ⟨a, b, hab, rfl⟩ : ∃ a b, a < b ∧ s = {a, b} := by
      obtain ⟨a, b, hne, rfl⟩ := card_eq_two.1 hs
      rcases hne.lt_or_gt with h | h
      · exact ⟨a, b, h, rfl⟩
      · exact ⟨b, a, h, pair_comm a b⟩
    rw [sum_eq_single a, sum_eq_single b]
    · simp [hab, hprod hab, smul_apply, monomial_apply]
    · intro g _ hg
      split_ifs with h
      · simp [hprod h, smul_apply, monomial_apply, pair_eq_iff hab h, Ne.symm hg]
      · rfl
    · simp
    · intro c _ hc
      refine sum_eq_zero fun g _ => ?_
      split_ifs with h
      · simp [hprod h, smul_apply, monomial_apply, pair_eq_iff hab h, Ne.symm hc]
      · rfl
    · simp
  · rw [hf s hs]
    refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
    split_ifs with h
    · rw [hprod h, smul_apply, monomial_apply, if_neg, mul_zero]
      rintro rfl
      exact hs (card_pair h.ne)
    · rfl

/-- A form of degree two is determined by its values on pairs of vectors. -/
theorem eq_of_bilin_eq {f g : Form d} (hf : f ∈ gr d 2) (hg : g ∈ gr d 2)
    (h : bilin f = bilin g) : f = g := by
  rw [← sum_pairs hf, ← sum_pairs hg]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  split_ifs with hab
  · rw [← bilin_coordVec f hab, ← bilin_coordVec g hab, h]
  · rfl

/-- The values of a product of two coordinate covectors. -/
theorem bilin_coordForm_mul (c g : Coord d) (u v : Fin d → ℂ) :
    bilin (coordForm c * coordForm g) u v =
      coordFun c u * coordFun g v - coordFun g u * coordFun c v := by
  have hlt : ∀ {c g : Coord d}, c < g → bilin (coordForm c * coordForm g) u v =
      coordFun c u * coordFun g v - coordFun g u * coordFun c v := fun {c g} h => by
    rw [bilin_apply, sum_eq_single c, sum_eq_single g]
    all_goals rw [coordForm_mul_coordForm_of_lt h]
    · simp [h, monomial_apply]
    · intro b _ hb
      split_ifs with hcb
      · simp [monomial_apply, pair_eq_iff hcb h, hb]
      · rfl
    · simp
    · intro a _ ha
      refine sum_eq_zero fun b _ => ?_
      split_ifs with hab
      · simp [monomial_apply, pair_eq_iff hab h, ha]
      · rfl
    · simp
  rcases lt_trichotomy c g with h | rfl | h
  · exact hlt h
  · simp [coordForm_mul_self]
  · rw [coordForm_mul_coordForm, map_neg, LinearMap.neg_apply, LinearMap.neg_apply, hlt h]
    ring

/-- Pullback of a form of degree two is composition with the linear map. -/
theorem bilin_pullback (f : (Fin d → ℂ) →ₗ[ℝ] (Fin e → ℂ)) {a : Form e} (ha : a ∈ gr e 2)
    (u v : Fin d → ℂ) : bilin (pullback f a) u v = bilin a (f u) (f v) := by
  have hsum : ∀ (p : Coord e) (x : Fin d → ℂ),
      ∑ b, coordFun p (f (coordVec b)) * coordFun b x = coordFun p (f x) := fun p x => by
    conv_rhs => rw [← sum_coordFun x]
    simp [map_sum, mul_comm]
  conv_lhs => rw [← sum_pairs ha]
  rw [bilin_apply a]
  simp only [map_sum, LinearMap.sum_apply]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  split_ifs with hpq
  · rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
    congr 1
    rw [map_mul, pullback_coordForm, pullback_coordForm, sum_mul_sum]
    simp only [smul_mul_smul_comm, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      bilin_coordForm_mul, smul_eq_mul, mul_sub, sum_sub_distrib]
    rw [← hsum p u, ← hsum q v, ← hsum q u, ← hsum p v, sum_mul_sum, sum_mul_sum]
    congr 1
    · exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring
    · rw [sum_comm]
      exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring
  · simp

/-- A smooth positive invariant field of forms of degree two has a smooth unitary frame. -/
theorem exists_unitaryFrame {w : (Fin d → ℂ) → Form d} (hw : ContDiff ℝ ∞ w)
    (hgr : ∀ z, w z ∈ gr d 2) (hJ : ∀ z, J d (w z) = w z)
    (hpos : ∀ z (v : Fin d → ℂ), v ≠ 0 → 0 < top 1 (pullback
      ((LinearMap.toSpanSingleton ℂ (Fin d → ℂ) v ∘ₗ
        LinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).restrictScalars ℝ) (w z))) :
    ∃ A B : (Fin d → ℂ) → Matrix (Fin d) (Fin d) ℂ,
      (∀ i j, ContDiff ℝ ∞ fun z => A z i j) ∧ (∀ i j, ContDiff ℝ ∞ fun z => B z i j) ∧
        (∀ z, A z * B z = 1 ∧ B z * A z = 1) ∧
          ∀ z, pullback ((Matrix.toLin' (A z)).restrictScalars ℝ) (w z) =
            ∑ k, coordForm (toLex (k, 0)) * coordForm (toLex (k, 1)) := by
  have hI : ∀ z u v, bilin (w z) (Complex.I • u) (Complex.I • v) = bilin (w z) u v :=
    fun z u v => by
      conv_rhs => rw [← hJ z, J, bilin_pullback _ (hgr z)]
      rfl
  have hposW : ∀ z v, v ≠ 0 → 0 < bilin (w z) v (Complex.I • v) := fun z v hv => by
    have h := hpos z v hv
    set g := (LinearMap.toSpanSingleton ℂ (Fin d → ℂ) v ∘ₗ
      LinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).restrictScalars ℝ with hg
    have huniv : (univ : Finset (Coord 1)) = {toLex (0, 0), toLex (0, 1)} := by decide
    have hlt : (toLex (0, 0) : Coord 1) < toLex (0, 1) := by decide
    have htop : top 1 (pullback g (w z)) =
        bilin (pullback g (w z)) (coordVec (toLex (0, 0))) (coordVec (toLex (0, 1))) := by
      rw [bilin_coordVec _ hlt, ← huniv]
      rfl
    rw [htop, bilin_pullback g (hgr z)] at h
    simpa [hg, coordVec] using h
  have hsm : ∀ u v, ContDiff ℝ ∞ fun z => bilin (w z) u v := fun u v =>
    (LinearMap.toContinuousLinearMap
      (((LinearMap.applyₗ v).comp (LinearMap.applyₗ u)).comp bilin)).contDiff.comp hw
  obtain ⟨A, B, hA, hB, hAB, hAW⟩ := exists_contDiff_kahler_frame (fun z => bilin (w z)) hsm
    (fun z => bilin_antisymm _) hI hposW
  refine ⟨A, B, hA, hB, hAB, fun z => eq_of_bilin_eq (pullback_mem_gr _ (hgr z))
    (sum_mem fun k _ => mul_mem_gr (coordForm_mem_gr _) (coordForm_mem_gr _))
    (LinearMap.ext₂ fun u v => ?_)⟩
  rw [bilin_pullback _ (hgr z)]
  simp only [LinearMap.restrictScalars_apply, Matrix.toLin'_apply, hAW, map_sum,
    LinearMap.sum_apply, bilin_coordForm_mul, dotProduct, Complex.im_sum]
  refine sum_congr rfl fun k _ => ?_
  simp [coordFun]
  ring

end Form

end HodgeRiemann
