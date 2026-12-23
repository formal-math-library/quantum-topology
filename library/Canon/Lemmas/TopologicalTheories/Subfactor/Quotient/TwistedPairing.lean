import Canon.Lemmas.TopologicalTheories.Subfactor.Quotient.GradedVectors
import Canon.Lemmas.Subfactor.Normalizer.Basic

/-!
# The element of a twist in the fourth relative commutant

Let `j` map `T 1` into a tracial algebra `C` and let an involutive automorphism `s` of `C` fix the
image of `T 0`. The map `x e₁ y ↦ j x * s (j y)` of `T 2` into `C`, twisted by `s`, gives a
bimodular form and so an element of `(T 0)' ∩ T 4`. When an intermediate algebra of constant `2 τ`
is twisted outerly, this element is no scalar on some vector annihilated by the projections of
the intermediate algebra.

## Main results

* `FarTopology.Subfactor.exists_twistedMap`
* `FarTopology.Subfactor.exists_mul_ne_smul_of_twist`
-/

open Subfactor Subfactor.Tower

universe u v

namespace FarTopology.Subfactor

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
  {C : Type v} [Ring C] [StarRing C] [Algebra ℂ C] [StarModule ℂ C]
  (h : IsAlgebraicJonesTower T e tr) (j : T 1 →⋆ₐ[ℂ] C) (s : C ≃⋆ₐ[ℂ] C)
  (hfix : ∀ p : T 1, (p : B) ∈ T 0 → s (j p) = j p)
include h hfix

omit [StarModule ℂ C] in
/-- The map `x e₁ y ↦ j x * s (j y)` is linear on `T 2` and bimodular for `T 0`. -/
theorem exists_twistedMap :
    ∃ π : B → C, (∀ x y : T 1, π ((x : B) * e 1 * y) = j x * s (j y)) ∧
      (∀ (N : ℕ) (w : Fin N → B), (∀ k, w k ∈ T 2) → π (∑ k, w k) = ∑ k, π (w k)) ∧
      (∀ (c : ℂ), ∀ w ∈ T 2, π (c • w) = c • π w) ∧
      (∀ p : T 1, (p : B) ∈ T 0 → ∀ w ∈ T 2,
        π ((p : B) * w) = j p * π w ∧ π (w * p) = π w * j p) := by
  classical
  obtain ⟨n, u, v, huv⟩ := exists_isBasisPair h
  have hue : ∀ i, ∀ w ∈ T 2, w * u i ∈ T 2 := fun i w hw => mul_mem hw (h.mono 1 (huv.1 i))
  have hy : ∀ (i : Fin n) (w : B), ∃ y : T 1, w ∈ T 2 → w * u i * e 1 = y * e 1 := fun i w => by
    by_cases hw : w ∈ T 2
    · obtain ⟨y, hy, hye⟩ := Normalizer.exists_mem_mul_e_one_eq h (hue i w hw)
      exact ⟨⟨y, hy⟩, fun _ => hye⟩
    · exact ⟨0, fun h' => absurd h' hw⟩
  choose Y hY using hy
  have huniq : ∀ i w, w ∈ T 2 → ∀ y : T 1, w * u i * e 1 = y * e 1 → Y i w = y :=
    fun i w hw y hye => Subtype.ext (sub_eq_zero.1 (h.eq_zero_of_mul_e 0
      (sub_mem (Y i w).2 y.2) (by rw [sub_mul, sub_eq_zero, ← hY i w hw, hye])))
  let π : B → C := fun w => ∑ i, j (Y i w) * s (j ⟨v i, huv.2.1 i⟩)
  have hsum : ∀ (N : ℕ) (w : Fin N → B), (∀ k, w k ∈ T 2) → π (∑ k, w k) = ∑ k, π (w k) :=
    fun N w hw => by
      have e1 : ∀ i, Y i (∑ k, w k) = ∑ k, Y i (w k) := fun i =>
        huniq i _ (sum_mem fun k _ => hw k) _ (by
          rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => hY i _ (hw k))
      simp only [π, e1, map_sum, Finset.sum_mul]
      exact Finset.sum_comm
  have hsmul : ∀ (c : ℂ), ∀ w ∈ T 2, π (c • w) = c • π w := fun c w hw => by
    have e1 : ∀ i, Y i (c • w) = c • Y i w := fun i =>
      huniq i _ ((T 2).smul_mem hw c) _ (by
        rw [smul_mul_assoc, smul_mul_assoc, hY i w hw, ← smul_mul_assoc]; rfl)
    simp only [π, e1, map_smul, smul_mul_assoc, Finset.smul_sum]
  have hpure : ∀ x y : T 1, π ((x : B) * e 1 * y) = j x * s (j y) := fun x y => by
    have hxy : (x : B) * e 1 * y ∈ T 2 :=
      mul_mem (mul_mem (h.mono 1 x.2) (h.e_mem 0)) (h.mono 1 y.2)
    let c : Fin n → T 1 := fun i =>
      ⟨cexp T tr 0 ((y : B) * u i), h.mono 0 (cexp_mem T tr 0 _)⟩
    have e1 : ∀ i, Y i ((x : B) * e 1 * y) = x * c i := fun i => huniq i _ hxy _ (by
      show _ = (x : B) * cexp T tr 0 (y * u i) * e (0 + 1)
      rw [mul_assoc (x : B) (cexp T tr 0 _), ← e_mul_mul_e_eq_cexp h (mul_mem y.2 (huv.1 i))]
      simp only [mul_assoc, zero_add])
    have e2 : ∑ i, c i * ⟨v i, huv.2.1 i⟩ = y := Subtype.ext (by
      simpa only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, c] using
        huv.sum_cexp_mul h y.2)
    conv_rhs => rw [← e2, map_sum j, map_sum s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e1, map_mul, map_mul j, map_mul, hfix (c i) (cexp_mem T tr 0 _), mul_assoc]
  refine ⟨π, hpure, hsum, hsmul, fun p hp w hw => ?_⟩
  have hp2 : (p : B) ∈ T 2 := h.mono 1 p.2
  obtain ⟨N, x, y, hx, hy, rfl⟩ := h.exists_sum_mul_e_mul_eq 0 hw
  have hxy : ∀ k, x k * e 1 * y k ∈ T 2 := fun k =>
    mul_mem (mul_mem (h.mono 1 (hx k)) (h.e_mem 0)) (h.mono 1 (hy k))
  have hk : ∀ k, π (x k * e 1 * y k) = j ⟨x k, hx k⟩ * s (j ⟨y k, hy k⟩) := fun k =>
    hpure ⟨x k, hx k⟩ ⟨y k, hy k⟩
  constructor
  · rw [Finset.mul_sum, hsum N _ fun k => mul_mem hp2 (hxy k), hsum N _ hxy, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hk, ← mul_assoc, ← mul_assoc, ← mul_assoc (j p), ← map_mul j]
    exact hpure (p * ⟨x k, hx k⟩) ⟨y k, hy k⟩
  · rw [Finset.sum_mul, hsum N _ fun k => mul_mem (hxy k) hp2, hsum N _ hxy, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hk, mul_assoc, mul_assoc (j _), ← hfix p hp, ← map_mul s, ← map_mul j]
    exact hpure ⟨x k, hx k⟩ (⟨y k, hy k⟩ * p)

variable {Q : ℕ → StarSubalgebra ℂ B} {f : ℕ → B} {ρ : ℕ → ℂ}

/-- **An outer twist gives an element that no word sees.** With an intermediate algebra of
constant `2 τ` on which `s` is twisted outerly, and orthogonal elements `x`, `y` of `T 1` outside
it with a nonzero twisted pairing, some `z` in `(T 0)' ∩ T 4` is no scalar on an element
annihilated on the right by `f₁`, `f₂`, `f₃`. -/
theorem exists_mul_ne_smul_of_twist (hs : Intermediate.IsSequence T e tr Q f ρ)
    (hρ0 : ρ 0 = 2 * tr (e 1)) (hss : ∀ ξ, s (s ξ) = ξ) (t : C →ₗ[ℂ] ℂ)
    (htr : ∀ p : T 1, (p : B) ∈ T 0 → ∀ ξ, t (j p * ξ) = t (ξ * j p))
    (hrep : ∀ ξ, ∃ c ∈ T 0, ∀ p : T 1, (p : B) ∈ T 0 → tr ((p : B) * c) = t (j p * ξ))
    (hQ : ∀ q : T 1, (q : B) ∈ Q 0 → ∃ q' : T 1, (q' : B) ∈ Q 0 ∧ s (j q) = j q')
    (houter : ∀ q : T 1, (q : B) ∈ Q 0 →
      (∀ g : T 1, (g : B) ∈ Q 0 → j g * j q = j q * s (j g)) → j q = 0)
    {x y : T 1} (hx : Intermediate.expect tr (Q 0) (x : B) = 0)
    (hy : Intermediate.expect tr (Q 0) (y : B) = 0) (hxy : star (x : B) * y = 0)
    (hne : t (star (j x * s (j y)) * (s (j y) * j x)) ≠ 0) :
    ∃ q z : B, (∀ k, 1 ≤ k → k < 4 → q * f k = 0) ∧ z ∈ relativeCommutant (T 0) (T 4) ∧
      ∀ c : ℂ, q * z ≠ c • q := by
  classical
  obtain ⟨π, hpure, hsum, hsmul, hbim⟩ := exists_twistedMap h j s hfix
  obtain ⟨z, hz, hzform⟩ := exists_mem_relativeCommutant_of_form h
    (fun v w => t (star (π (star v)) * s (π w)))
    (fun N v hv w _ => by
      simp only [star_sum, hsum N _ fun k => star_mem (hv k), Finset.sum_mul, map_sum])
    (fun v _ N w hw => by
      simp only [hsum N w hw, map_sum, Finset.mul_sum])
    (fun v hv w hw p hp => by
      have h1 := (hbim ⟨star p, h.mono 0 (star_mem hp)⟩ (star_mem hp) _ (star_mem hv)).1
      have h2 := (hbim ⟨p, h.mono 0 hp⟩ hp w hw).1
      simp only at h1 h2 ⊢
      rw [star_mul, h1, h2, map_mul s, hfix ⟨p, h.mono 0 hp⟩ hp, star_mul, ← map_star j,
        show star (⟨star p, h.mono 0 (star_mem hp)⟩ : T 1) = ⟨p, h.mono 0 hp⟩ from
          Subtype.ext (star_star p), mul_assoc])
    (fun v hv w hw p hp => by
      have h1 := (hbim ⟨star p, h.mono 0 (star_mem hp)⟩ (star_mem hp) _ (star_mem hv)).2
      have h2 := (hbim ⟨p, h.mono 0 hp⟩ hp w hw).2
      simp only at h1 h2 ⊢
      rw [star_mul, h1, h2, map_mul s, hfix ⟨p, h.mono 0 hp⟩ hp, star_mul, ← map_star j,
        show star (⟨star p, h.mono 0 (star_mem hp)⟩ : T 1) = ⟨p, h.mono 0 hp⟩ from
          Subtype.ext (star_star p), mul_assoc, ← mul_assoc (star (π (star v))),
        ← htr ⟨p, h.mono 0 hp⟩ hp])
    (fun v hv w hw => by
      obtain ⟨c, hc, hcp⟩ := hrep (star (π (star v)) * s (π w))
      refine ⟨c, hc, fun p hp => ?_⟩
      have h1 := (hbim ⟨star p, h.mono 0 (star_mem hp)⟩ (star_mem hp) _ (star_mem hv)).2
      have h2 := hcp ⟨p, h.mono 0 hp⟩ hp
      simp only at h1 h2 ⊢
      rw [h2, star_mul, h1, star_mul, ← map_star j,
        show star (⟨star p, h.mono 0 (star_mem hp)⟩ : T 1) = ⟨p, h.mono 0 hp⟩ from
          Subtype.ext (star_star p), mul_assoc])
  set d : B := (2 : ℂ) • e 1 - f 1 with hd
  have hf1 : f 1 ∈ T 2 := (hs.projection 0).mem
  have hd2 : d ∈ T 2 := sub_mem ((T 2).smul_mem (h.e_mem 0) _) hf1
  obtain ⟨n, a, b, hb, -⟩ := (hs.intermediate 0).exists_basis
  have hdstar : star d = d := by
    rw [hd, star_sub, star_smul, h.star_e 0, (hs.projection 0).star_eq h hb]
    simp
  let a' : Fin n → T 1 := fun i => ⟨a i, hb.le_right (hb.left_mem i)⟩
  let b' : Fin n → T 1 := fun i => ⟨b i, hb.le_right (hb.right_mem i)⟩
  choose b'' hb'' hsb using fun i => hQ (b' i) (hb.right_mem i)
  -- the image of `f₁` intertwines the twist, hence vanishes
  have hm : ∑ i, j (a' i) * s (j (b' i)) = 0 := by
    have hcoe : ∑ i, j (a' i) * s (j (b' i)) = j (∑ i, a' i * b'' i) := by
      simp only [map_sum, map_mul, hsb]
    have hπf : π (f 1) = ∑ i, j (a' i) * s (j (b' i)) := by
      rw [(hs.projection 0).eq_sum h hb, hsum n _ fun i => mul_mem
        (mul_mem (h.mono 1 (a' i).2) (h.e_mem 0)) (h.mono 1 (b' i).2)]
      exact Finset.sum_congr rfl fun i _ => hpure (a' i) (b' i)
    rw [hcoe]
    refine houter _ ?_ fun g hg => ?_
    · simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul]
      exact sum_mem fun i _ => mul_mem (hb.left_mem i) (hb'' i)
    · rw [← hcoe]
      have hgf : (g : B) * f 1 = f 1 * g := ((hs.projection 0).commute h hb hg).symm
      have hl : π ((g : B) * f 1) = j g * ∑ i, j (a' i) * s (j (b' i)) := by
        rw [(hs.projection 0).eq_sum h hb, Finset.mul_sum, hsum n _ fun i => mul_mem (h.mono 1 g.2)
          (mul_mem (mul_mem (h.mono 1 (a' i).2) (h.e_mem 0)) (h.mono 1 (b' i).2)), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← map_mul j]
        exact hpure (g * a' i) (b' i)
      have hr : π (f 1 * (g : B)) = (∑ i, j (a' i) * s (j (b' i))) * s (j g) := by
        rw [(hs.projection 0).eq_sum h hb, Finset.sum_mul, hsum n _ fun i => mul_mem (mul_mem
          (mul_mem (h.mono 1 (a' i).2) (h.e_mem 0)) (h.mono 1 (b' i).2)) (h.mono 1 g.2),
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_assoc (a i * e 1), mul_assoc (j _), ← map_mul s, ← map_mul j]
        exact hpure (a' i) (b' i * g)
      rw [← hl, ← hr, hgf]
  have hπ : ∀ p r : T 1, π ((p : B) * d * r) = (2 : ℂ) • (j p * s (j r)) := fun p r => by
    have h1 : (p : B) * e 1 * r ∈ T 2 :=
      mul_mem (mul_mem (h.mono 1 p.2) (h.e_mem 0)) (h.mono 1 r.2)
    have h2 : (p : B) * f 1 * r ∈ T 2 := mul_mem (mul_mem (h.mono 1 p.2) hf1) (h.mono 1 r.2)
    have h3 : π ((p : B) * f 1 * r) = 0 := by
      rw [(hs.projection 0).eq_sum h hb, Finset.mul_sum, Finset.sum_mul, hsum n _ fun i =>
        mul_mem (mul_mem (h.mono 1 p.2) (mul_mem (mul_mem (h.mono 1 (a' i).2) (h.e_mem 0))
          (h.mono 1 (b' i).2))) (h.mono 1 r.2)]
      calc _ = ∑ i, j p * (j (a' i) * s (j (b' i))) * s (j r) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [show (p : B) * (a i * e 1 * b i) * r = ((p * a' i : T 1) : B) * e 1 * (b' i * r :
              T 1) by simp only [MulMemClass.coe_mul, a', b', mul_assoc],
              hpure, map_mul, map_mul, map_mul]
            simp only [mul_assoc]
        _ = 0 := by rw [← Finset.sum_mul, ← Finset.mul_sum, hm, mul_zero, zero_mul]
    have h4 : (p : B) * d * r = ∑ k : Fin 2,
        ![(2 : ℂ) • ((p : B) * e 1 * r), (-1 : ℂ) • ((p : B) * f 1 * r)] k := by
      simp [Fin.sum_univ_two, hd, sub_eq_add_neg, mul_add, add_mul]
    rw [h4, hsum 2 _ (Fin.forall_fin_two.2 ⟨(T 2).smul_mem h1 _, (T 2).smul_mem h2 _⟩),
      Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hsmul _ _ h1, hsmul _ _ h2, h3, smul_zero, add_zero, hpure]
  set w₀ : B := (x : B) * d * y with hw₀
  have hw₀m : w₀ ∈ T 2 := mul_mem (mul_mem (h.mono 1 x.2) hd2) (h.mono 1 y.2)
  refine ⟨twoStepProj e * star w₀, z, fun k hk hk' => ?_, hz, fun c hc => ?_⟩
  · have h1 := congrArg star (f_mul_gradedVector h hs hρ0 x.2 y.2 hx hy hk hk')
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rwa [star_zero, star_mul, star_mul (f _), star_twoStepProj h,
      ((hs.isStarProjection h m).isSelfAdjoint.star_eq), ← mul_assoc] at h1
  · have hw' : (y : B) * d * x ∈ T 2 := mul_mem (mul_mem (h.mono 1 y.2) hd2) (h.mono 1 x.2)
    have hform := hzform (star w₀) (star_mem hw₀m) c hc _ hw'
    have hzero : star w₀ * ((y : B) * d * x) = 0 := by
      rw [hw₀, star_mul, star_mul, hdstar]
      calc star (y : B) * (d * star (x : B)) * ((y : B) * d * x)
          = star (y : B) * d * (star (x : B) * y) * (d * x) := by simp only [mul_assoc]
        _ = 0 := by rw [hxy]; simp
    rw [hzero, map_zero, mul_zero] at hform
    simp only [star_star, hw₀, hπ, map_smul, star_smul, smul_mul_assoc, mul_smul_comm, map_mul,
      hss, smul_eq_mul] at hform
    simp only [star_mul] at hne
    simp [h.tau_ne_zero, hne] at hform

end FarTopology.Subfactor
