/-
Reduction of the core powers of a filling by a relation of the peripheral action.
-/
import Canon.Lemmas.Skein.LensSpace
import Canon.Lemmas.Skein.SolidTorus

/-!
# Reduction by a relation with one top term

Let the boundary torus act on a module, followed by a linear map to `W` which factors, at each
vector, through the skein module of a solid torus glued by a matrix `(a p; b r)` of determinant
minus one.  The degree of the curve `u` in the core is then `|a u.1 + p u.2|`.  If the element
`z` has a single term of largest degree `d > 0` with invertible coefficient and `z` sends `v` into
a submodule `𝒲` after every action, then all values at `v` lie in `𝒲` and the values of the first
`d + 1` powers of the core.

## Main results

* `Skein.lowerSpan`: the elements of smaller degree.
* `Skein.exists_fg_forall_mem_sup`: the reduction.
-/

noncomputable section

namespace Skein

open QuantumTorus

variable {R : Type*} [CommRing R] (A : Rˣ) (a p : ℤ)

/-- The degree in the core of the curve `u`, up to sign. -/
def coreDegree (u : ℤ × ℤ) : ℤ := a * u.1 + p * u.2

/-- The combinations of the unit and of the curves of degree less than `d`. -/
def lowerSpan (d : ℤ) : Submodule R (symmetricSubalgebra A detForm) :=
  Submodule.span R (insert 1 (threaded A detForm '' {u | |coreDegree a p u| < d}))

/-- The unit is of lower degree. -/
theorem one_mem_lowerSpan (d : ℤ) : 1 ∈ lowerSpan A a p d :=
  Submodule.subset_span (Set.mem_insert _ _)

/-- A curve of degree less than `d` is of lower degree. -/
theorem threaded_mem_lowerSpan {d : ℤ} {u : ℤ × ℤ} (h : |coreDegree a p u| < d) :
    threaded A detForm u ∈ lowerSpan A a p d :=
  Submodule.subset_span (Set.mem_insert_of_mem _ ⟨u, h, rfl⟩)

variable {A a p} {b r : ℤ} (hdet : a * r - b * p = -1)

/-- A curve of degree less than `n` has class in the span of the core powers below `n`. -/
theorem solidTorusClass_gluing_mem_coreSpan {n : ℕ} {u : ℤ × ℤ}
    (h : |coreDegree a p u| < (n + 1 : ℕ)) :
    solidTorusClass R A (torusGluing R A a b p r (threaded A detForm u)) ∈ coreSpan R A n := by
  rw [torusGluing_threaded]
  refine coreSpan_mono R A ?_ (solidTorusClass_mem_coreSpan R A _ _)
  unfold coreDegree at h
  rw [abs_lt] at h
  omega

include hdet in
/-- The product with a curve of degree `n + 1 - d` of an element with a single top term of degree
`d` has class a unit times the power `n + 1` of the core modulo the lower powers, for `n + 1 > d`. -/
theorem exists_mul_class_sub_mem {z : symmetricSubalgebra A detForm} {u₀ : ℤ × ℤ} {c : Rˣ}
    {d : ℕ} (hd : 0 < d) (hu : coreDegree a p u₀ = d)
    (hz : z - (c : R) • threaded A detForm u₀ ∈ lowerSpan A a p d) {n : ℕ} (hn : d ≤ n) :
    ∃ (x : symmetricSubalgebra A detForm) (e : Rˣ),
      solidTorusClass R A (torusGluing R A a b p r (x * z)) -
        (e : R) • solidTorusClass R A (threaded A detForm (1, 0) ^ (n + 1)) ∈
          coreSpan R A n := by
  set k : ℤ := (n + 1 : ℕ) - (d : ℤ) with hk
  set w : ℤ × ℤ := (-r * k, b * k) with hw
  have hdw : coreDegree a p w = k := by
    simp only [hw, coreDegree]
    linear_combination (-k) * hdet
  set Φ : symmetricSubalgebra A detForm →ₗ[R] SolidTorusSkein R A :=
    (solidTorusClass R A).comp (torusGluing R A a b p r) with hΦ
  -- the lower terms
  have hlow : ∀ y ∈ lowerSpan A a p d, Φ (threaded A detForm w * y) ∈ coreSpan R A n := by
    intro y hy
    refine (Submodule.span_le (p := (coreSpan R A n).comap (Φ.comp
      (LinearMap.mulLeft R (threaded A detForm w))))).2 ?_ hy
    rintro _ (rfl | ⟨u, hu', rfl⟩)
    · show Φ (threaded A detForm w * 1) ∈ coreSpan R A n
      rw [mul_one]
      exact solidTorusClass_gluing_mem_coreSpan (by rw [hdw, abs_lt]; omega)
    · show Φ (threaded A detForm w * threaded A detForm u) ∈ coreSpan R A n
      rw [threaded_mul_threaded, map_add, map_smul, map_smul]
      have hu'' : |coreDegree a p u| < d := hu'
      refine add_mem (Submodule.smul_mem _ _ (solidTorusClass_gluing_mem_coreSpan ?_))
        (Submodule.smul_mem _ _ (solidTorusClass_gluing_mem_coreSpan ?_))
      · have e : coreDegree a p (w + u) = k + coreDegree a p u := by
          rw [← hdw]
          simp only [coreDegree, Prod.fst_add, Prod.snd_add]
          ring
        rw [e, abs_lt]
        rw [abs_lt] at hu''
        omega
      · have e : coreDegree a p (w - u) = k - coreDegree a p u := by
          rw [← hdw]
          simp only [coreDegree, Prod.fst_sub, Prod.snd_sub]
          ring
        rw [e, abs_lt]
        rw [abs_lt] at hu''
        omega
  -- the top term
  have htop : a * (w + u₀).1 + p * (w + u₀).2 = ((n + 1 : ℕ) : ℤ) := by
    have := hdw
    unfold coreDegree at this hu
    simp only [Prod.fst_add, Prod.snd_add]
    linarith
  set σ : ℤ := b * (w + u₀).1 + r * (w + u₀).2 with hσ
  set ν : Rˣ := (-A⁻¹ ^ 3) ^ σ * A ^ (-((n : ℤ) * σ)) with hν
  refine ⟨threaded A detForm w, c * A ^ detForm w u₀ * ν, ?_⟩
  have hsecond : Φ (threaded A detForm (w - u₀)) ∈ coreSpan R A n := by
    refine solidTorusClass_gluing_mem_coreSpan ?_
    have e : coreDegree a p (w - u₀) = k - d := by
      rw [← hdw, ← hu]
      simp only [coreDegree, Prod.fst_sub, Prod.snd_sub]
      ring
    rw [e, abs_lt]
    omega
  have hfirst : Φ (threaded A detForm (w + u₀)) -
      (ν : R) • solidTorusClass R A (threaded A detForm (1, 0) ^ (n + 1)) ∈ coreSpan R A n := by
    rw [hΦ, LinearMap.comp_apply, torusGluing_threaded, htop]
    exact solidTorusClass_sub_mem_coreSpan R A n σ
  have key : Φ (threaded A detForm w * z) -
      (((c * A ^ detForm w u₀ * ν : Rˣ)) : R) •
        solidTorusClass R A (threaded A detForm (1, 0) ^ (n + 1)) =
      Φ (threaded A detForm w * (z - (c : R) • threaded A detForm u₀)) +
        ((c : R) * ((A ^ detForm w u₀ : Rˣ) : R)) • (Φ (threaded A detForm (w + u₀)) -
          (ν : R) • solidTorusClass R A (threaded A detForm (1, 0) ^ (n + 1))) +
        ((c : R) * ((A ^ (-detForm w u₀) : Rˣ) : R)) • Φ (threaded A detForm (w - u₀)) := by
    rw [mul_sub, mul_smul_comm, threaded_mul_threaded, map_sub, map_smul, map_add, map_smul,
      map_smul, Units.val_mul, Units.val_mul]
    module
  show Φ (threaded A detForm w * z) - _ ∈ _
  rw [key]
  exact add_mem (add_mem (hlow _ hz) (Submodule.smul_mem _ _ hfirst))
    (Submodule.smul_mem _ _ hsecond)

include hdet in
/-- **Reduction by a relation with a single top term.** -/
theorem exists_fg_forall_mem_sup {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W]
    [Module R W] (ρ : symmetricSubalgebra A detForm →ₐ[R] Module.End R V) (ε : V →ₗ[R] W) (v : V)
    (hfac : ∃ G : SolidTorusSkein R A →ₗ[R] W, ∀ x,
      ε (ρ x v) = G (solidTorusClass R A (torusGluing R A a b p r x)))
    {z : symmetricSubalgebra A detForm} {u₀ : ℤ × ℤ} {c : Rˣ}
    (hu : coreDegree a p u₀ ≠ 0)
    (hz : z - (c : R) • threaded A detForm u₀ ∈ lowerSpan A a p |coreDegree a p u₀|)
    (𝒲 : Submodule R W) (hrel : ∀ x, ε (ρ (x * z) v) ∈ 𝒲) :
    ∃ N : Submodule R W, N.FG ∧ ∀ x, ε (ρ x v) ∈ 𝒲 ⊔ N := by
  obtain ⟨G, hG⟩ := hfac
  obtain ⟨u₁, d, hd, hu₁, hz₁⟩ : ∃ (u₁ : ℤ × ℤ) (d : ℕ), 0 < d ∧ coreDegree a p u₁ = d ∧
      z - (c : R) • threaded A detForm u₁ ∈ lowerSpan A a p d := by
    refine ⟨if 0 < coreDegree a p u₀ then u₀ else -u₀, (coreDegree a p u₀).natAbs,
      Int.natAbs_pos.2 hu, ?_, ?_⟩
    · have hneg : coreDegree a p (-u₀) = -coreDegree a p u₀ := by
        simp only [coreDegree, Prod.fst_neg, Prod.snd_neg]
        ring
      split_ifs <;> omega
    · rw [Int.natCast_natAbs]
      split_ifs
      · exact hz
      · rw [threaded_neg]
        exact hz
  refine ⟨(coreSpan R A d).map G, Submodule.FG.map _ (Submodule.fg_span
    ((Set.finite_Iic d).image _)), fun x => ?_⟩
  have hpow : ∀ n, (coreSpan R A n).map G ≤ 𝒲 ⊔ (coreSpan R A d).map G := by
    intro n
    induction n with
    | zero => exact le_sup_of_le_right (Submodule.map_mono (coreSpan_mono R A (Nat.zero_le d)))
    | succ n ih =>
      by_cases hn : n + 1 ≤ d
      · exact le_sup_of_le_right (Submodule.map_mono (coreSpan_mono R A hn))
      obtain ⟨y, e, he⟩ := exists_mul_class_sub_mem hdet hd hu₁ hz₁ (n := n) (by omega)
      rw [coreSpan, Submodule.map_span_le]
      rintro _ ⟨j, hj, rfl⟩
      rcases Nat.lt_or_ge j (n + 1) with hj' | hj'
      · exact ih ⟨_, Submodule.subset_span ⟨j, Nat.lt_succ_iff.1 hj', rfl⟩, rfl⟩
      obtain rfl : j = n + 1 := le_antisymm hj hj'
      have h1 : G (solidTorusClass R A (torusGluing R A a b p r (y * z))) ∈ 𝒲 := hG _ ▸ hrel y
      have h2 := ih ⟨_, he, rfl⟩
      rw [map_sub, map_smul] at h2
      have h3 := Submodule.sub_mem _ (Submodule.mem_sup_left h1) h2
      rw [sub_sub_cancel] at h3
      have h4 := Submodule.smul_mem _ ((e⁻¹ : Rˣ) : R) h3
      rwa [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at h4
  rw [hG]
  set y := solidTorusClass R A (torusGluing R A a b p r x)
  have hy : y ∈ Submodule.span R
      (Set.range fun n : ℕ => solidTorusClass R A (threaded A detForm (1, 0) ^ n)) := by
    rw [span_solidTorusClass_pow]
    trivial
  clear_value y
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨n, rfl⟩ := hy
    exact hpow n ⟨_, Submodule.subset_span ⟨n, Set.mem_Iic.2 le_rfl, rfl⟩, rfl⟩
  | zero => simp
  | add y y' _ _ hy hy' => rw [map_add]; exact add_mem hy hy'
  | smul t y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy

end Skein

end
