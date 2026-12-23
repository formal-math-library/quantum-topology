import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldQuantization.Coboundary
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldQuantization.TwistLimit
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.Character
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldTwist.Linearised

/-!
# A trivialised Hopf algebra can be gauged to a given hexagon pair

Let the coproduct twisted from the cocommutative one by `F` be coassociative with R-matrix `R`,
and let `(E, Φ₀)` be a hexagon pair with `E` symmetric. If a character that separates symmetric
invariant tensors takes the values of `E` on `R`, then multiplying `F` by an invariant series makes
the gauged pair equal to `(E, Φ₀)`. Degree by degree, an antisymmetric correction makes the
R-matrices differ symmetrically; the difference is then a tensor, which the character shows to
vanish; the associators then differ by the coboundary of a symmetric correction.

## Main statements

* `IsTrivialisedHopf.exists_gauge_eq`: the theorem.
-/

open scoped TensorProduct

noncomputable section

namespace Canon.FiniteType

open EnvelopingPower

universe u

/-- The coefficient conditions on an invariant normalised series in degree `i`. -/
structure IsNormalisedInvariant {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g]
    (i : ℕ) (a : EnvelopingPower k g 2) : Prop where
  invariant : IsInvariant a
  counit_left : legMap ![some (1 : Fin 2)] a = if i = 0 then 1 else 0
  counit_right : legMap ![some (0 : Fin 2)] a = if i = 0 then 1 else 0

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

theorem IsNormalisedInvariant.zero {i : ℕ} (hi : i ≠ 0) :
    IsNormalisedInvariant (k := k) (g := g) i 0 :=
  ⟨fun _ ↦ Commute.zero_right _, by rw [map_zero, if_neg hi], by rw [map_zero, if_neg hi]⟩

theorem IsNormalisedInvariant.add {i : ℕ} (hi : i ≠ 0) {a b : EnvelopingPower k g 2}
    (ha : IsNormalisedInvariant i a) (hb : IsNormalisedInvariant i b) :
    IsNormalisedInvariant i (a + b) :=
  ⟨fun x ↦ (ha.invariant x).add_right (hb.invariant x),
    by rw [map_add, ha.counit_left, hb.counit_left, if_neg hi, add_zero],
    by rw [map_add, ha.counit_right, hb.counit_right, if_neg hi, add_zero]⟩

variable {F R f f' : (PowerSeries (EnvelopingPower k g 2))ˣ} {n : ℕ}

/-- Corrections that agree below degree `n` change the gauged pair in degree `n` by the
antisymmetrisation and the coboundary of their difference. -/
theorem IsTrivialisedHopf.coeff_gauged_sub (h : IsTrivialisedHopf F R) (hn : n ≠ 0)
    (hf : IsInvariantSeries f.val) (hf' : IsInvariantSeries f'.val)
    (hf₀ : PowerSeries.coeff 0 f.val = 1) (hag : AgreeBelow n f'.val f.val) :
    let a := PowerSeries.coeff n f'.val - PowerSeries.coeff n f.val
    AgreeBelow n (gaugedRMatrix (F * f') R).val (gaugedRMatrix (F * f) R).val ∧
      AgreeBelow n (gaugedAssociator (F * f')).val (gaugedAssociator (F * f)).val ∧
      PowerSeries.coeff n (gaugedRMatrix (F * f') R).val -
          PowerSeries.coeff n (gaugedRMatrix (F * f) R).val =
        a - legMap ![some 1, some 0] a ∧
      PowerSeries.coeff n (gaugedAssociator (F * f')).val -
          PowerSeries.coeff n (gaugedAssociator (F * f)).val =
        legMap ![some 0, some 0, some 1] a + legMap ![some 0, some 1, none] a -
          legMap ![none, some 0, some 1] a - legMap ![some 0, some 1, some 1] a := by
  intro a
  have hi : AgreeBelow n (legMapSeries ![some (1 : Fin 2), some 0] f'⁻¹.val)
      (legMapSeries ![some 1, some 0] f⁻¹.val) := hag.units_inv.map _
  have hi₀ : PowerSeries.coeff 0 (legMapSeries ![some (1 : Fin 2), some 0] f⁻¹.val) = 1 :=
    coeff_zero_legMapSeries _ (AgreeBelow.coeff_zero_units_inv hf₀)
  have hg₀ : PowerSeries.coeff 0 (gaugedRMatrix F R).val = 1 := h.coeff_zero_gaugedRMatrix
  have ha := coeff_twistSeries_sub (Φ := (gaugedAssociator F).val) hn hag hf₀
    h.coeff_zero_associator
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [gaugedRMatrix_mul, ← map_inv, Units.val_mul, coe_legUnit]
    exact (hi.mul (.refl _)).mul hag
  · rw [gaugedAssociator_mul hf, gaugedAssociator_mul hf']
    exact ha.1
  · simp only [gaugedRMatrix_mul, ← map_inv, Units.val_mul, coe_legUnit]
    rw [AgreeBelow.coeff_mul_sub hn (hi.mul (.refl _)) hag (coeff_zero_mul_eq_one hi₀ hg₀) hf₀,
      AgreeBelow.coeff_mul_sub hn hi (.refl _) hi₀ hg₀, sub_self, add_zero, coeff_legMapSeries,
      coeff_legMapSeries, ← map_sub, AgreeBelow.coeff_units_inv_sub hn hag hf₀, map_neg]
    exact (add_comm _ _).trans (sub_eq_add_neg _ _).symm
  · rw [gaugedAssociator_mul hf, gaugedAssociator_mul hf']
    exact ha.2

/-- A trivialised Hopf algebra whose R-matrix has, under a separating character, the values of a
symmetric hexagon pair `(E, Φ₀)` is gauged to that pair by an invariant normalised series. -/
theorem IsTrivialisedHopf.exists_gauge_eq [Algebra ℚ k] {C : Type*} [CommRing C] [Algebra k C]
    [Algebra ℚ C] (h : IsTrivialisedHopf F R) {E : (PowerSeries (EnvelopingPower k g 2))ˣ}
    {Φ₀ : (PowerSeries (EnvelopingPower k g 3))ˣ} (h₀ : IsHexagonPair E Φ₀)
    (hE : legMapSeries ![some 1, some 0] E.val = E.val) (χ : SwapCharacter k g C)
    (hF : ∀ i, PowerSeries.coeff i F.val ∈ χ.domain)
    (hR : ∀ i, PowerSeries.coeff i R.val ∈ χ.domain)
    (hRE : ∀ i, χ.toAlgHom ⟨_, hR i⟩ =
      χ.toAlgHom ⟨_, χ.invariant_mem _ (h₀.invariant_rMatrix i)⟩)
    (hsep : ∀ (s : g ⊗[k] g) (hs : IsInvariant (placeTwo (k := k) (0 : Fin 2) 1 s)),
      legMap ![some 1, some 0] (placeTwo (k := k) (0 : Fin 2) 1 s) = placeTwo 0 1 s →
      χ.toAlgHom ⟨_, χ.invariant_mem _ hs⟩ = 0 → placeTwo (k := k) (0 : Fin 2) 1 s = 0) :
    ∃ f : (PowerSeries (EnvelopingPower k g 2))ˣ,
      (∀ i, IsNormalisedInvariant i (PowerSeries.coeff i f.val)) ∧
      PowerSeries.coeff 0 f.val = 1 ∧ gaugedAssociator (F * f) = Φ₀ ∧
      gaugedRMatrix (F * f) R = E := by
  have hEc : ∀ i, legMap ![some (1 : Fin 2), some 0] (PowerSeries.coeff i E.val) =
      PowerSeries.coeff i E.val := fun i ↦ by rw [← coeff_legMapSeries, hE]
  have hRswap : ∀ i, χ.swap (χ.toAlgHom ⟨_, hR i⟩) = χ.toAlgHom ⟨_, hR i⟩ := fun i ↦ by
    rw [hRE, ← χ.map_swap]
    exact congrArg _ (Subtype.ext (hEc i))
  have mulInv : ∀ {G : (PowerSeries (EnvelopingPower k g 2))ˣ},
      (∀ i, IsNormalisedInvariant i (PowerSeries.coeff i G.val)) →
      PowerSeries.coeff 0 G.val = 1 → IsTrivialisedHopf (F * G) R := fun {G} hG hG₀ ↦
    h.mul_invariant (fun i ↦ (hG i).invariant) hG₀
      (Units.ext (PowerSeries.ext fun i ↦ by
        rw [coe_legUnit, coeff_legMapSeries, (hG i).counit_left, Units.val_one,
          PowerSeries.coeff_one]))
      (Units.ext (PowerSeries.ext fun i ↦ by
        rw [coe_legUnit, coeff_legMapSeries, (hG i).counit_right, Units.val_one,
          PowerSeries.coeff_one]))
  have memF : ∀ {G : (PowerSeries (EnvelopingPower k g 2))ˣ}, IsInvariantSeries G.val →
      ∀ i, PowerSeries.coeff i (F * G).val ∈ χ.domain := fun {G} hG i ↦ by
    rw [Units.val_mul, PowerSeries.coeff_mul]
    exact sum_mem fun p _ ↦ mul_mem (hF p.1) (χ.invariant_mem _ (hG p.2))
  let P : ℕ → (ℕ → EnvelopingPower k g 2) → Prop := fun n a ↦
    IsNormalisedInvariant n (a n) ∧ (n = 0 → a n = 1) ∧
      ∀ G : (PowerSeries (EnvelopingPower k g 2))ˣ, IsInvariantSeries G.val →
        (∀ i ≤ n, PowerSeries.coeff i G.val = a i) →
        PowerSeries.coeff n (gaugedAssociator (F * G)).val = PowerSeries.coeff n Φ₀.val ∧
          PowerSeries.coeff n (gaugedRMatrix (F * G) R).val = PowerSeries.coeff n E.val
  suffices hs : ∀ n a, (∀ i < n, P i a) → ∃ b, P n (Function.update a n b) by
    obtain ⟨a, ha⟩ := exists_seq (fun n a a' e hp ↦
      ⟨e n le_rfl ▸ hp.1, fun h ↦ (e n le_rfl).symm.trans (hp.2.1 h),
        fun G hG hc ↦ hp.2.2 G hG fun i hi ↦ (hc i hi).trans (e i hi).symm⟩) hs
    have ha₀ : a 0 = 1 := (ha 0).2.1 rfl
    have hc : ∀ i, PowerSeries.coeff i (twistOfCoeff a ha₀).val = a i := coeff_twistOfCoeff a ha₀
    refine ⟨twistOfCoeff a ha₀, fun i ↦ (hc i).symm ▸ (ha i).1, (hc 0).trans ha₀, ?_, ?_⟩ <;>
      refine Units.ext (PowerSeries.ext fun n ↦ ?_)
    · exact ((ha n).2.2 _ (fun i ↦ (hc i).symm ▸ (ha i).1.invariant) fun i _ ↦ hc i).1
    · exact ((ha n).2.2 _ (fun i ↦ (hc i).symm ▸ (ha i).1.invariant) fun i _ ↦ hc i).2
  intro n a hprev
  rcases eq_or_ne n 0 with rfl | hn
  · refine ⟨1, ?_, fun _ ↦ Function.update_self _ _ _, fun G hG hc ↦ ?_⟩
    · rw [Function.update_self]
      exact ⟨fun _ ↦ Commute.one_right _, map_one _, map_one _⟩
    · have hG₀ : PowerSeries.coeff 0 G.val = 1 := by rw [hc 0 le_rfl, Function.update_self]
      rw [h₀.coeff_zero, h₀.coeff_zero_rMatrix, gaugedAssociator_mul hG, gaugedRMatrix_mul,
        ← map_inv, Units.val_mul, Units.val_mul, coe_legUnit]
      exact ⟨coeff_zero_twistSeries hG₀ h.coeff_zero_associator, coeff_zero_mul_eq_one
        (coeff_zero_mul_eq_one (coeff_zero_legMapSeries _ (AgreeBelow.coeff_zero_units_inv hG₀))
          h.coeff_zero_gaugedRMatrix) hG₀⟩
  -- the correction found so far, continued by a value in degree `n`
  let T : EnvelopingPower k g 2 → ℕ → EnvelopingPower k g 2 := fun b i ↦
    if i < n then a i else if i = n then b else 0
  have hT₀ : ∀ b, T b 0 = 1 := fun b ↦ by
    simp only [T, if_pos (Nat.pos_of_ne_zero hn)]
    exact (hprev 0 (Nat.pos_of_ne_zero hn)).2.1 rfl
  let G := fun b ↦ twistOfCoeff (T b) (hT₀ b)
  have hGc : ∀ b i, PowerSeries.coeff i (G b).val = T b i := fun b ↦ coeff_twistOfCoeff _ _
  have hGn : ∀ b, PowerSeries.coeff n (G b).val = b := fun b ↦ by simp [hGc, T]
  have hG₀ : ∀ b, PowerSeries.coeff 0 (G b).val = 1 := fun b ↦ (hGc b 0).trans (hT₀ b)
  have hGQ : ∀ {b}, IsNormalisedInvariant n b →
      ∀ i, IsNormalisedInvariant i (PowerSeries.coeff i (G b).val) := fun {b} hb i ↦ by
    rw [hGc]
    rcases lt_trichotomy i n with hi | rfl | hi
    · simpa [T, hi] using (hprev i hi).1
    · simpa [T] using hb
    · simpa [T, hi.not_gt, hi.ne'] using
        IsNormalisedInvariant.zero (k := k) (g := g) (i := i) (by omega)
  have hGag : ∀ b b', AgreeBelow n (G b).val (G b').val := fun b b' i hi ↦ by
    simp [hGc, T, hi]
  have hlow : ∀ {b}, IsNormalisedInvariant n b →
      AgreeBelow n (gaugedRMatrix (F * G b) R).val E.val ∧
        AgreeBelow n (gaugedAssociator (F * G b)).val Φ₀.val := fun {b} hb ↦ by
    have key := fun i (hi : i < n) ↦ (hprev i hi).2.2 (G b) (fun j ↦ (hGQ hb j).invariant)
      fun j hj ↦ by simp [hGc, T, hj.trans_lt hi]
    exact ⟨fun i hi ↦ (key i hi).2, fun i hi ↦ (key i hi).1⟩
  have hzero : IsNormalisedInvariant n (0 : EnvelopingPower k g 2) := .zero hn
  -- the antisymmetric correction
  let D := PowerSeries.coeff n (gaugedRMatrix (F * G 0) R).val - PowerSeries.coeff n E.val
  let sw : EnvelopingPower k g 2 →ₐ[k] EnvelopingPower k g 2 := legMap ![some 1, some 0]
  have swsw : ∀ u, sw (sw u) = u := fun u ↦ by
    simp only [sw, legMap_legMap]
    rw [show (fun j ↦ ((![some (1 : Fin 2), some 0] : Fin 2 → _) j).bind
      ![some (1 : Fin 2), some 0]) = (some : Fin 2 → _) by decide, legMap_some_apply]
  let c₄ : k := algebraMap ℚ k (-1 / 4)
  let b₁ := c₄ • (D - sw D)
  have hD : IsInvariant D := fun x ↦
    (((mulInv (hGQ hzero) (hG₀ 0)).invariant_rMatrix n) x).sub_right (h₀.invariant_rMatrix n x)
  have hDc : ∀ i : Fin 2, legMap ![some i] D = 0 := fun i ↦ by
    simp only [D, map_sub, ← coeff_legMapSeries]
    rw [(mulInv (hGQ hzero) (hG₀ 0)).isHexagonPair.counit_rMatrix, h₀.counit_rMatrix, sub_self]
  have hswc : ∀ i j : Fin 2, i ≠ j →
      legMap ![some i] (sw D) = legMap ![some j] D := fun i j hij ↦ by
    simp only [sw, legMap_legMap]
    refine congrArg (fun e ↦ legMap e D) (funext fun l ↦ ?_)
    fin_cases l
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hb₁ : IsNormalisedInvariant n b₁ :=
    ⟨fun x ↦ ((hD x).sub_right (hD.legMap _ x)).smul_right _,
      by rw [map_smul, map_sub, hDc, hswc 1 0 (by decide), hDc, sub_self, smul_zero, if_neg hn],
      by rw [map_smul, map_sub, hDc, hswc 0 1 (by decide), hDc, sub_self, smul_zero, if_neg hn]⟩
  have t₁ := mulInv (hGQ hb₁) (hG₀ b₁)
  let D₁ := PowerSeries.coeff n (gaugedRMatrix (F * G b₁) R).val - PowerSeries.coeff n E.val
  have hD₁ : sw D₁ = D₁ := by
    have e : D₁ = D + (b₁ - sw b₁) := by
      have := (h.coeff_gauged_sub hn (fun i ↦ (hGQ hzero i).invariant)
        (fun i ↦ (hGQ hb₁ i).invariant) (hG₀ 0) (hGag b₁ 0)).2.2.1
      simp only [hGn, sub_zero] at this
      simp only [D₁, D, sw, ← this]
      abel
    have h4 : (4 : k) * c₄ = -1 := by
      simp only [c₄, ← map_ofNat (algebraMap ℚ k) 4, ← map_mul]
      norm_num
    have h4' : ((4 : k) * c₄) • (D - sw D) = -(D - sw D) := by rw [h4, neg_one_smul]
    simp only [e, b₁, map_add, map_sub, map_smul, swsw]
    rw [← sub_eq_zero]
    linear_combination (norm := module) -h4'
  -- the symmetric difference is a tensor, which the character kills
  obtain ⟨s, hs⟩ := h₀.exists_eq_placeTwo t₁.isHexagonPair hn (hlow hb₁).1 (hlow hb₁).2 hD₁
  have hsi : IsInvariant (placeTwo (k := k) (0 : Fin 2) 1 s) := by
    rw [hs]; exact fun x ↦ (t₁.invariant_rMatrix n x).sub_right (h₀.invariant_rMatrix n x)
  have hχ := χ.eq_coeff_gaugedRMatrix t₁ (memF fun i ↦ (hGQ hb₁ i).invariant) hR hRswap (n := n)
    fun i hi ↦ by
      rcases hi.lt_or_eq with hi | rfl
      · rw [(hlow hb₁).1 i hi, hEc]
      · have := hD₁
        simp only [D₁, sw, map_sub, hEc] at this
        exact sub_left_inj.1 this
  have hR₁ : PowerSeries.coeff n (gaugedRMatrix (F * G b₁) R).val = PowerSeries.coeff n E.val := by
    have hz := hsep s hsi (by rw [hs]; exact hD₁) (by
      rw [show (⟨_, χ.invariant_mem _ hsi⟩ : χ.domain) =
          ⟨_, χ.invariant_mem _ (t₁.invariant_rMatrix n)⟩ -
            ⟨_, χ.invariant_mem _ (h₀.invariant_rMatrix n)⟩ from Subtype.ext hs, map_sub, hχ, hRE,
        sub_self])
    exact sub_eq_zero.1 (hs.symm.trans hz)
  -- the symmetric correction
  have hR₁' : AgreeBelow (n + 1) (gaugedRMatrix (F * G b₁) R).val E.val := fun i hi ↦ by
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi | rfl
    · exact (hlow hb₁).1 i hi
    · exact hR₁
  obtain ⟨b₂, hb₂, hd⟩ := (h₀.linearRelations t₁.isHexagonPair hn hR₁'
    (hlow hb₁).2).exists_isSymmetricInvariant hn
  have hb₂' : IsNormalisedInvariant n (-b₂) :=
    ⟨fun x ↦ (hb₂.invariant x).neg_right, by rw [map_neg, hb₂.counit_left, if_neg hn, neg_zero],
      by rw [map_neg, hb₂.counit_right, if_neg hn, neg_zero]⟩
  have hb := hb₁.add hn hb₂'
  refine ⟨b₁ + -b₂, by rw [Function.update_self]; exact hb, fun e ↦ absurd e hn,
    fun G' hG' hc ↦ ?_⟩
  have hag : AgreeBelow n G'.val (G b₁).val := fun i hi ↦ by
    rw [hc i hi.le, Function.update_of_ne hi.ne, hGc]
    simp [T, hi]
  obtain ⟨-, -, eR, eΦ⟩ := h.coeff_gauged_sub hn (fun i ↦ (hGQ hb₁ i).invariant) hG' (hG₀ b₁) hag
  have hdiff : PowerSeries.coeff n G'.val - PowerSeries.coeff n (G b₁).val = -b₂ := by
    rw [hc n le_rfl, Function.update_self, hGn]; abel
  simp only [hdiff, map_neg, hb₂.symm, sub_self] at eR eΦ
  refine ⟨?_, ((sub_eq_zero.1 eR).trans hR₁)⟩
  rw [← sub_left_inj (a := PowerSeries.coeff n (gaugedAssociator (F * G b₁)).val), eΦ]
  linear_combination (norm := abel) -hd

end Canon.FiniteType

end
