/-
Seifert fibred complements of model links in the 3-sphere, and their invariance.
-/
import Canon.Knot.SeifertLink
import Canon.Lemmas.Knot.ConjPow
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.Knot.KeyChain
import Canon.Lemmas.Knot.TorusKnotComplement
import Canon.Lemmas.Knot.TorusLines

/-!
# Seifert fibred complements in the 3-sphere

The 3-sphere is the unit sphere of Euclidean 4-space, with complex coordinates `x₀ + i x₁` and
`x₂ + i x₃`.

* `Manifold3.nonempty_seifertFibration_compl_image_iff`,
  `Manifold3.nonempty_seifertFibration_compl_iff_of_ambientIsotopic`: whether the complement of a
  set admits a Seifert fibration depends only on the set up to homeomorphisms of the ambient
  space, in particular only up to ambient isotopy.
* `Manifold3.nonempty_seifertFibration_compl_seifertLink`: the complement of a link
  `S(p, q | X)`, with `p` and `q` not zero, admits a Seifert fibration.
* `Manifold3.nonempty_seifertFibration_compl_keyChainLink`: the complement of a key-chain link
  admits a Seifert fibration.
* `Manifold3.nonempty_seifertFibration_compl_setOf_coord_eq`: the complement of a round circle
  on which one coordinate is constant and another one vanishes admits a Seifert fibration; the
  circle is carried onto a great circle by a Möbius transformation of the sphere.
-/

namespace Manifold3

open Metric Knot

/-! ### Invariance -/

/-- A homeomorphism of the ambient space does not change whether the complement of a set admits a
Seifert fibration. -/
theorem nonempty_seifertFibration_compl_image_iff {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] (f : M ≃ₜ N) (K : Set M) :
    Nonempty (SeifertFibration ↥(f '' K)ᶜ) ↔ Nonempty (SeifertFibration ↥Kᶜ) :=
  nonempty_seifertFibration_congr
    ((Homeomorph.setCongr (Set.image_compl_eq f.bijective).symm).trans (f.image Kᶜ).symm)

/-- The complements of ambient isotopic sets either both admit a Seifert fibration or neither
does. -/
theorem nonempty_seifertFibration_compl_iff_of_ambientIsotopic {M : Type*} [TopologicalSpace M]
    {K K' : Set M} (h : AmbientIsotopic K K') :
    Nonempty (SeifertFibration ↥Kᶜ) ↔ Nonempty (SeifertFibration ↥K'ᶜ) := by
  obtain ⟨f, rfl⟩ := h.exists_homeomorph
  exact (nonempty_seifertFibration_compl_image_iff f K).symm

/-! ### Links of fibres -/

/-- Multiplying by a unit complex number `θ` multiplies the signed power by `θ ^ n`. -/
theorem conjPow_circle_mul (θ : Circle) (z : ℂ) (n : ℤ) :
    conjPow ((θ : ℂ) * z) n = ((θ ^ n : Circle) : ℂ) * conjPow z n := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simp [conjPow, mul_pow]
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [conjPow]
    · have h : ¬ (0 : ℤ) ≤ -(k : ℤ) := by omega
      simp only [conjPow, if_neg h, neg_neg, Int.toNat_natCast, map_mul, mul_pow, zpow_neg,
        zpow_natCast, Circle.coe_inv, ← Circle.coe_inv_eq_conj, Circle.coe_pow, inv_pow]

/-- The signed power is continuous. -/
theorem continuous_conjPow_apply {X : Type*} [TopologicalSpace X] {f : X → ℂ} (hf : Continuous f)
    (n : ℤ) : Continuous fun x => conjPow (f x) n := by
  unfold conjPow
  split_ifs
  · exact hf.pow _
  · exact (Complex.continuous_conj.comp hf).pow _

/-- For non-zero `p` and `q` the complement of `S(p, q | X)` admits a Seifert fibration: the link
is a union of fibres of the Seifert fibration of type `(q, p) / gcd(p, q)` of the 3-sphere. -/
theorem nonempty_seifertFibration_compl_seifertLink {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0)
    (X : Set (Fin 2)) : Nonempty (SeifertFibration ↥(seifertLink p q X)ᶜ) := by
  have hd : 0 < Int.gcd p q := Int.gcd_pos_of_ne_zero_left q hp
  have hab := isCoprime_div_gcd hd
  have e1 : q / (Int.gcd p q : ℤ) * (Int.gcd p q : ℤ) = q :=
    Int.ediv_mul_cancel (Int.gcd_dvd_right p q)
  have e2 : p / (Int.gcd p q : ℤ) * (Int.gcd p q : ℤ) = p :=
    Int.ediv_mul_cancel (Int.gcd_dvd_left p q)
  have ha0 : q / (Int.gcd p q : ℤ) ≠ 0 := fun h0 => hq (by rw [← e1, h0, zero_mul])
  have hb0 : p / (Int.gcd p q : ℤ) ≠ 0 := fun h0 => hp (by rw [← e2, h0, zero_mul])
  have hcomm : q / (Int.gcd p q : ℤ) * p = p / (Int.gcd p q : ℤ) * q := by
    calc q / (Int.gcd p q : ℤ) * p
        = q / (Int.gcd p q : ℤ) * (p / (Int.gcd p q : ℤ) * (Int.gcd p q : ℤ)) := by rw [e2]
      _ = p / (Int.gcd p q : ℤ) * (q / (Int.gcd p q : ℤ) * (Int.gcd p q : ℤ)) := by ring
      _ = p / (Int.gcd p q : ℤ) * q := by rw [e1]
  obtain ⟨S, hS⟩ := exists_seifertFibration_sphere hab ha0 hb0
  have hz : ∀ a b : ℝ, (⟨a, b⟩ : ℂ) = 0 ↔ a = 0 ∧ b = 0 := fun a b => Complex.ext_iff
  have hsat : ∀ x ∈ seifertLink p q X, ∀ y, S.fibres.r x y → y ∈ seifertLink p q X := by
    rw [seifertLink_eq_conjPow]
    intro x hx y hxy
    obtain ⟨θ, h1, h2⟩ := (hS x y).1 hxy
    rcases hx with (hx | ⟨hX, hx2, hx3⟩) | ⟨hX, hx0, hx1⟩
    · refine Or.inl (Or.inl ?_)
      rw [Set.mem_ofPred_eq] at hx ⊢
      rw [h1, h2, conjPow_circle_mul, conjPow_circle_mul, ← zpow_mul, ← zpow_mul, hcomm, hx]
    · refine Or.inl (Or.inr ⟨hX, ?_⟩)
      rw [(hz _ _).2 ⟨hx2, hx3⟩, mul_zero] at h2
      exact (hz _ _).1 h2
    · refine Or.inr ⟨hX, ?_⟩
      rw [(hz _ _).2 ⟨hx0, hx1⟩, mul_zero] at h1
      exact (hz _ _).1 h1
  have hA : IsClosed (seifertLink p q X) := by
    rw [seifertLink_eq_conjPow]
    have hmk : ∀ i j : Fin 4, Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (⟨x.1 i, x.1 j⟩ : ℂ) := fun i j => Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_apply_sphere i).prodMk (continuous_apply_sphere j))
    refine ((isClosed_eq (continuous_conjPow_apply (hmk 0 1) p)
      (continuous_conjPow_apply (hmk 2 3) q)).union ?_).union ?_
    · exact isClosed_const.inter ((isClosed_eq (continuous_apply_sphere 2) continuous_const).inter
        (isClosed_eq (continuous_apply_sphere 3) continuous_const))
    · exact isClosed_const.inter ((isClosed_eq (continuous_apply_sphere 0) continuous_const).inter
        (isClosed_eq (continuous_apply_sphere 1) continuous_const))
  exact ⟨S.restrictCompl _ hA hsat⟩

/-- The complement of a key-chain link admits a Seifert fibration. -/
theorem nonempty_seifertFibration_compl_keyChainLink (n : ℕ) :
    Nonempty (SeifertFibration ↥(keyChainLink n)ᶜ) :=
  nonempty_seifertFibration_compl_greatCircle_union_circles n

/-! ### Round circles -/

/-- For `c² < 1` a Möbius transformation of the 3-sphere carries the round circle `x₂ = c`,
`x₃ = 0` onto the great circle `x₂ = 0`, `x₃ = 0`. -/
theorem exists_homeomorph_image_setOf_snd_eq {c : ℝ} (hc : c ^ 2 < 1) :
    ∃ f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      f '' {x | x.1 2 = c ∧ x.1 3 = 0} = sphereUnknot := by
  have hpos : ∀ (b : ℝ), b ^ 2 < 1 → ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      0 < 1 - b * x.1 2 := by
    intro b hb x
    nlinarith [sum_sq_apply_sphere x, sq_nonneg (x.1 0), sq_nonneg (x.1 1), sq_nonneg (x.1 3),
      sq_nonneg (b - x.1 2)]
  have hs : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by linarith)
  have hs0 : √(1 - c ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have hsum : ∀ (b : ℝ), b ^ 2 = c ^ 2 → ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (√(1 - c ^ 2) * x.1 0 / (1 - b * x.1 2)) ^ 2 + (√(1 - c ^ 2) * x.1 1 / (1 - b * x.1 2)) ^ 2 +
        ((x.1 2 - b) / (1 - b * x.1 2)) ^ 2 +
        (√(1 - c ^ 2) * x.1 3 / (1 - b * x.1 2)) ^ 2 = 1 := by
    intro b hb x
    have hd := (hpos b (hb ▸ hc) x).ne'
    rw [div_pow, div_pow, div_pow, div_pow, ← add_div, ← add_div, ← add_div,
      div_eq_one_iff_eq (pow_ne_zero _ hd), mul_pow, mul_pow, mul_pow, hs]
    linear_combination (1 - c ^ 2) * sum_sq_apply_sphere x + (1 - x.1 2 ^ 2) * hb
  obtain ⟨F, hF⟩ : ∃ F : (b : ℝ) → b ^ 2 = c ^ 2 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ∀ b h x, F b h x =
        sphereMk (√(1 - c ^ 2) * x.1 0 / (1 - b * x.1 2))
          (√(1 - c ^ 2) * x.1 1 / (1 - b * x.1 2)) ((x.1 2 - b) / (1 - b * x.1 2))
          (√(1 - c ^ 2) * x.1 3 / (1 - b * x.1 2)) (hsum b h x) :=
    ⟨_, fun _ _ _ => rfl⟩
  have hinv : ∀ b (h : b ^ 2 = c ^ 2) (h' : (-b) ^ 2 = c ^ 2) x, F (-b) h' (F b h x) = x := by
    intro b h h' x
    have hd := (hpos b (h ▸ hc) x).ne'
    have key : 1 - -b * ((x.1 2 - b) / (1 - b * x.1 2)) = (1 - c ^ 2) / (1 - b * x.1 2) := by
      rw [eq_div_iff hd]
      field_simp
      linear_combination (-1 : ℝ) * h
    have hs' : (1 - c ^ 2 : ℝ) ≠ 0 := by linarith
    apply sphere_ext_apply <;> simp only [hF, sphereMk_apply_zero, sphereMk_apply_one,
      sphereMk_apply_two, sphereMk_apply_three, key]
    · field_simp
      linear_combination x.1 0 * hs
    · field_simp
      linear_combination x.1 1 * hs
    · rw [sub_neg_eq_add, div_add' _ _ _ hd, div_div_div_cancel_right₀ hd, div_eq_iff hs']
      linear_combination (-(x.1 2)) * h
    · field_simp
      linear_combination x.1 3 * hs
  have hcont : ∀ b h, Continuous (F b h) := by
    intro b h
    have hd : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, 1 - b * x.1 2 ≠ 0 :=
      fun x => (hpos b (h ▸ hc) x).ne'
    have hden : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => 1 - b * x.1 2 :=
      continuous_const.sub (continuous_const.mul (continuous_apply_sphere 2))
    have e : F b h = fun x => sphereMk _ _ _ _ (hsum b h x) := funext (hF b h)
    rw [e]
    exact continuous_sphereMk ((continuous_const.mul (continuous_apply_sphere 0)).div hden hd)
      ((continuous_const.mul (continuous_apply_sphere 1)).div hden hd)
      (((continuous_apply_sphere 2).sub continuous_const).div hden hd)
      ((continuous_const.mul (continuous_apply_sphere 3)).div hden hd) _
  let f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    { toFun := F c rfl
      invFun := F (-c) (neg_sq c)
      left_inv := fun x => hinv c rfl (neg_sq c) x
      right_inv := fun x => by
        have h := hinv (-c) (neg_sq c) (by rw [neg_neg]) x
        simp only [neg_neg] at h
        exact h
      continuous_toFun := hcont c rfl
      continuous_invFun := hcont (-c) (neg_sq c) }
  refine ⟨f, image_eq_of_forall_mem_iff f fun x => ?_⟩
  show (F c rfl x).1 2 = 0 ∧ (F c rfl x).1 3 = 0 ↔ x.1 2 = c ∧ x.1 3 = 0
  simp only [hF, sphereMk_apply_two, sphereMk_apply_three, div_eq_zero_iff,
    (hpos c hc x).ne', or_false, mul_eq_zero, hs0, false_or, sub_eq_zero]

/-- For two different coordinates of Euclidean 4-space and a number `c` with `c² < 1`, the
complement of the round circle on which the first coordinate is `c` and the second one is `0`
admits a Seifert fibration. -/
theorem nonempty_seifertFibration_compl_setOf_coord_eq {i j : Fin 4} (hij : i ≠ j) {c : ℝ}
    (hc : c ^ 2 < 1) :
    Nonempty (SeifertFibration
      ↥{x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | x.1 i = c ∧ x.1 j = 0}ᶜ) := by
  obtain ⟨f, hf⟩ := exists_homeomorph_image_setOf_snd_eq hc
  obtain ⟨σ, hσ2, hσ3⟩ : ∃ σ : Equiv.Perm (Fin 4), σ 2 = i ∧ σ 3 = j := by
    refine ⟨(Equiv.swap 2 i).trans (Equiv.swap (Equiv.swap 2 i 3) j), ?_, ?_⟩
    · have h3 : i ≠ Equiv.swap 2 i 3 := by
        intro h
        have := congrArg (Equiv.swap 2 i) h
        rw [Equiv.swap_apply_right, Equiv.swap_apply_self] at this
        exact absurd this (by decide)
      rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h3 hij]
    · rw [Equiv.trans_apply, Equiv.swap_apply_left]
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm
  let g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    L.toHomeomorph.subtype fun x => by
      simp [L]
  have hg : g '' {x | x.1 i = c ∧ x.1 j = 0} = {x | x.1 2 = c ∧ x.1 3 = 0} := by
    apply image_eq_of_forall_mem_iff
    intro x
    show (L x.1) 2 = c ∧ (L x.1) 3 = 0 ↔ x.1 i = c ∧ x.1 j = 0
    simp [L, Equiv.piCongrLeft', hσ2, hσ3]
  have h := nonempty_seifertFibration_compl_sphereUnknot
  rw [← hf, ← hg] at h
  exact (nonempty_seifertFibration_compl_image_iff g _).1
    ((nonempty_seifertFibration_compl_image_iff f _).1 h)

end Manifold3
