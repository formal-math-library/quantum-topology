/-
Reconstruction by induction on the degree.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Values
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Kappa
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.RStep
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.SmoothVariation
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.TangentFamily

/-!
# Reconstruction by induction on the degree

The first difference of a semisimple theory and of an action on its part of degree zero is a
tangent family.  On the smooth curves of large genus it is zero in odd degree and the first
variation by some `δ` in even degree, so after changing one coefficient of the inverse series it
vanishes there, and detection makes it zero.  In the limit the action is the theory; without
points this follows from the classes with one point.

## Main definitions

* `StableMappingClass.Recon.ActionFamilies f P`: the actions for all `R`.
* `StableMappingClass.Recon.DetectsTangentFamilies f`: detection.
* `StableMappingClass.Recon.HasStableVariations f`: the stable part of tangent families.
* `StableMappingClass.Recon.AgreeBelow O P q`: the same parts of degree below `q` with points.

## Main results

* `StableMappingClass.Recon.exists_agreeBelow_add_two`: the induction step.
* `StableMappingClass.Recon.exists_rMatrix_of_actionFamilies`: reconstruction.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {F : UnitalCohFT M V}

/-- Multilinear classes on all moduli spaces. -/
abbrev MultilinearClasses (M : ModuliIntersectionData.{1}) (V : Type) [AddCommGroup V]
    [Module ℂ V] :=
  ∀ g n, MultilinearMap ℂ (fun _ : Fin n => V) (ComplexCohomology (M.space g n))

/-- The parts of degree below `q` agree on the spaces with points. -/
def AgreeBelow (O P : MultilinearClasses M V) (q : ℕ) : Prop :=
  ∀ p < q, ∀ g n, 1 ≤ n → 2 < 2 * g + n → ∀ v,
    degreePart (M.space g n) p (O g n v) = degreePart (M.space g n) p (P g n v)

/-- **The actions of all `R`-matrices** on the part of degree zero of a theory, as gluing
families with its values in degree zero and the forget law on the smooth curves. -/
structure ActionFamilies (f : Frame F) (P : RMatrix F.pairing → MultilinearClasses M V) :
    Prop where
  /-- Each family is the action on the topological theory. -/
  exists_action : ∀ R, ∃ Θ : M.ClassFamily V,
    M.IsTranslation (R.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ ∧
      M.IsRMatrixAction F.pairing_nondegenerate R Θ (fun g n => ⇑(P R g n))
  /-- The gluing laws. -/
  isGluingFamily : ∀ R, IsGluingFamily F.pairing F.pairing_nondegenerate (P R)
  /-- The part of degree zero is the topological theory. -/
  degreePart_zero : ∀ R g n, 1 ≤ n → 2 < 2 * g + n → ∀ v,
    degreePart (M.space g n) 0 (P R g n v) = f.tqftValue g v • 1
  /-- On smooth curves forgetting a point inserts the unit. -/
  forget : ∀ R G (h : 2 < 2 * G + 1) (v : Fin 1 → V),
    ComplexCohomology.pullback (smoothInclusion M G 2)
        (ComplexCohomology.pullback (M.forget h) (P R G 1 v)) =
      ComplexCohomology.pullback (smoothInclusion M G 2) (P R G 2 (Fin.snoc v F.unit))
  /-- The dilaton equation without points. -/
  dilaton : ∀ R g (h : 2 < 2 * g + 0) (v : Fin 0 → V),
    IsPushforward (M.forget h) (M.integral g 1) (M.integral g 0)
      (M.psiClass (Fin.last 0) * P R g 1 (Fin.snoc v F.unit))
      ((2 * (g : ℂ) - 2) • P R g 0 v)

/-- Detection: a tangent family which vanishes stably vanishes on the spaces with points. -/
def DetectsTangentFamilies (f : Frame F) : Prop :=
  ∀ (q : ℕ) (Δ : MultilinearClasses M V),
    IsTangentFamily F.pairing F.pairing_nondegenerate (fun g _ => f.tqftValue g) q Δ →
      TangentVanishesStably M Δ → ∀ g n, 1 ≤ n → 2 < 2 * g + n → ∀ v, Δ g n v = 0

/-- The stable part: a tangent family with the forget law is stably zero in odd degree and a
first variation in even degree. -/
structure HasStableVariations (f : Frame F) : Prop where
  /-- Tangent families of odd degree vanish stably. -/
  odd : ∀ (q : ℕ) (Δ : MultilinearClasses M V),
    IsTangentFamily F.pairing F.pairing_nondegenerate (fun g _ => f.tqftValue g) q Δ → Odd q →
      TangentVanishesStably M Δ
  /-- Those of even degree are stably first variations. -/
  even : ∀ (k : ℕ) (Δ : MultilinearClasses M V),
    IsTangentFamily F.pairing F.pairing_nondegenerate (fun g _ => f.tqftValue g) (2 * (k + 1)) Δ →
      (∃ G₀, ∀ G, G₀ ≤ G → ∀ (h : 2 < 2 * G + 1) (v : Fin 1 → V),
        ComplexCohomology.pullback (smoothInclusion M G 2)
            (ComplexCohomology.pullback (M.forget h) (Δ G 1 v)) =
          ComplexCohomology.pullback (smoothInclusion M G 2) (Δ G 2 (Fin.snoc v F.unit))) →
      ∃ δ : Module.End ℂ V, (∀ u w, F.pairing (δ u) w = (-1) ^ k * F.pairing u (δ w)) ∧
        ∃ G₀, ∀ G, G₀ ≤ G → ∀ m, 1 ≤ m → ∀ v,
          ComplexCohomology.pullback (smoothInclusion M G m) (Δ G m v) =
            ComplexCohomology.pullback (smoothInclusion M G m)
              (firstVariation f δ (k + 1) (kappaClass M (k + 1) G m) v)

/-- The first difference in degree `q`. -/
def difference (O P : MultilinearClasses M V) (q : ℕ) : MultilinearClasses M V :=
  fun g n => (degreePart (M.space g n) q).compMultilinearMap (O g n - P g n)

omit [FiniteDimensional ℂ V] in
/-- Its values. -/
theorem difference_apply (O P : MultilinearClasses M V) (q g n : ℕ) (v : Fin n → V) :
    difference O P q g n v =
      degreePart (M.space g n) q (O g n v) - degreePart (M.space g n) q (P g n v) := by
  simp [difference]

variable {f : Frame F} {P : RMatrix F.pairing → MultilinearClasses M V}
  (H : IntersectionFacts M) (hP : ActionFamilies f P)

include H hP

/-- The first difference of the theory and of an action is tangent. -/
theorem ActionFamilies.isTangentFamily_difference {R : RMatrix F.pairing} {q : ℕ} (hq : 1 ≤ q)
    (h : AgreeBelow F.omega (P R) q) :
    IsTangentFamily F.pairing F.pairing_nondegenerate (fun g _ => f.tqftValue g) q
      (difference F.omega (P R) q) :=
  (IsGluingFamily.of_cohFT F).isTangentFamily_degreePart_sub (hP.isGluingFamily R) hq
    (fun g n hs v => H.hasTQFTValues f g n hs v) h

/-- Agreement in one more degree, from detection. -/
theorem ActionFamilies.agreeBelow_succ (hdet : DetectsTangentFamilies f) {R : RMatrix F.pairing}
    {q : ℕ} (hq : 1 ≤ q) (h : AgreeBelow F.omega (P R) q)
    (hst : TangentVanishesStably M (difference F.omega (P R) q)) :
    AgreeBelow F.omega (P R) (q + 1) := by
  intro p hp g n hn hs v
  rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | rfl
  · exact h p hp g n hn hs v
  · rw [← sub_eq_zero, ← difference_apply]
    exact hdet p _ (hP.isTangentFamily_difference H hq h) hst g n hn hs v

/-- Every action agrees in degree zero. -/
theorem ActionFamilies.agreeBelow_one (R : RMatrix F.pairing) : AgreeBelow F.omega (P R) 1 := by
  intro p hp g n hn hs v
  obtain rfl : p = 0 := by omega
  rw [hP.degreePart_zero R g n hn hs]
  exact H.hasTQFTValues f g n hs v

/-- **Agreement below `2k` only sees the coefficients below `z^k`.** -/
theorem ActionFamilies.agreeBelow_congr (hdet : DetectsTangentFamilies f)
    {R R' : RMatrix F.pairing} {k : ℕ} (hR : ∀ j < k, R'.invCoeff j = R.invCoeff j)
    (h : AgreeBelow F.omega (P R) (2 * k)) : AgreeBelow F.omega (P R') (2 * k) := by
  suffices key : ∀ q ≤ 2 * k, AgreeBelow F.omega (P R') q from key _ le_rfl
  intro q hq
  induction q with
  | zero => exact fun p hp => absurd hp (Nat.not_lt_zero p)
  | succ q ih =>
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · exact hP.agreeBelow_one H R'
    refine hP.agreeBelow_succ H hdet hq0 (ih (by omega)) ⟨2, fun G hG m hm v => ?_⟩
    have hs : 2 < 2 * G + m := by omega
    obtain ⟨Θ, hΘ, hΩ⟩ := hP.exists_action R
    obtain ⟨Θ', hΘ', hΩ'⟩ := hP.exists_action R'
    have e := H.pullback_degreePart_action_congr hΘ hΩ hΘ' hΩ' hR hs v (q := q) (by omega)
    rw [difference_apply, map_sub, e, h q (by omega) G m hm hs v, sub_self]

/-- **The induction step**: agreement in two more degrees after changing one coefficient. -/
theorem exists_agreeBelow_add_two (hst : HasStableVariations f) (hdet : DetectsTangentFamilies f)
    (hκ : ∀ j g n (h : 2 < 2 * g + n), IsPushforward (M.forget h) (M.integral g (n + 1))
      (M.integral g n) (M.psiClass (Fin.last n) ^ (j + 1)) (kappaClass M j g n))
    {R : RMatrix F.pairing} (k : ℕ) (h : AgreeBelow F.omega (P R) (2 * k + 1)) :
    ∃ R', (∀ j ≤ k, R'.invCoeff j = R.invCoeff j) ∧
      AgreeBelow F.omega (P R') (2 * (k + 1) + 1) := by
  have h2 : AgreeBelow F.omega (P R) (2 * (k + 1)) :=
    hP.agreeBelow_succ H hdet (by omega) h
      (hst.odd _ _ (hP.isTangentFamily_difference H (by omega) h) ⟨k, rfl⟩)
  obtain ⟨δ, hδ, G₀, hG₀⟩ := hst.even k (difference F.omega (P R) (2 * (k + 1)))
    (hP.isTangentFamily_difference H (by omega) h2) ⟨0, fun G _ hG v => by
      rw [difference_apply, difference_apply]
      simp only [map_sub, ← degreePart_pullback]
      rw [hP.forget R G hG, F.omega_forget hG]⟩
  obtain ⟨R', hlt, hk⟩ := exists_rMatrix_invCoeff_add R (Nat.succ_pos k) δ fun u w => by
    rw [hδ, pow_succ]
    ring
  refine ⟨R', fun j hj => hlt j (by omega), ?_⟩
  refine hP.agreeBelow_succ H hdet (by omega) (hP.agreeBelow_congr H hdet hlt h2)
    ⟨max G₀ (k + 2), fun G hG m hm v => ?_⟩
  have hs : 2 < 2 * G + m := by omega
  obtain ⟨Θ, hΘ, hΩ⟩ := hP.exists_action R
  obtain ⟨Θ', hΘ', hΩ'⟩ := hP.exists_action R'
  have e := H.pullback_degreePart_action_sub hΘ hΩ hΘ' hΩ' hlt f (Nat.succ_pos k)
    (show k + 1 + 2 < 3 * G + m by omega) hs v (hκ (k + 1) G m hs)
  rw [show R'.invCoeff (k + 1) - R.invCoeff (k + 1) = δ from sub_eq_of_eq_add' hk,
    ← hG₀ G (by omega) m hm v, difference_apply] at e
  simp only [map_sub] at e
  rw [difference_apply, map_sub]
  exact sub_eq_zero.2 (sub_left_injective e).symm

/-- **Reconstruction.** -/
theorem exists_rMatrix_of_actionFamilies (hst : HasStableVariations f)
    (hdet : DetectsTangentFamilies f)
    (hκ : ∀ j g n (h : 2 < 2 * g + n), IsPushforward (M.forget h) (M.integral g (n + 1))
      (M.integral g n) (M.psiClass (Fin.last n) ^ (j + 1)) (kappaClass M j g n))
    (hκ0 : ∀ g, 2 < 2 * g + 0 → kappaClass M 0 g 0 = (2 * (g : ℂ) - 2) • 1) :
    ∃ (R : RMatrix F.pairing) (Θ : M.ClassFamily V),
      M.IsTranslation (R.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ ∧
        M.IsRMatrixAction F.pairing_nondegenerate R Θ (fun g n => ⇑(F.omega g n)) := by
  let R₀ : RMatrix F.pairing :=
    { series := 1
      constantCoeff_series := map_one _
      symplectic := fun k u w => by
        rw [Finset.sum_eq_single (k, 0)]
        · rcases k with _ | k <;> simp [PowerSeries.coeff_one]
        · rintro ⟨a, b⟩ hp hne
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          have hb : b ≠ 0 := fun hb => hne (by simp only [Prod.mk.injEq]; omega)
          simp [PowerSeries.coeff_one, hb]
        · exact fun h => absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero k)) h }
  let next : ∀ k, {R // AgreeBelow F.omega (P R) (2 * k + 1)} →
      {R // AgreeBelow F.omega (P R) (2 * (k + 1) + 1)} := fun k R =>
    ⟨_, (exists_agreeBelow_add_two H hP hst hdet hκ k R.2).choose_spec.2⟩
  let seq : ∀ k, {R // AgreeBelow F.omega (P R) (2 * k + 1)} := fun k =>
    Nat.rec (motive := fun k => {R // AgreeBelow F.omega (P R) (2 * k + 1)})
      ⟨R₀, hP.agreeBelow_one H R₀⟩ next k
  obtain ⟨S, hS⟩ := exists_rMatrix_limit (R := fun k => (seq k).1) fun m j hj =>
    (exists_agreeBelow_add_two H hP hst hdet hκ m (seq m).2).choose_spec.1 j hj
  have hagree : ∀ g n, 1 ≤ n → 2 < 2 * g + n → ∀ v, F.omega g n v = P S g n v := by
    intro g n hn hs v
    refine ext_degreePart fun p => ?_
    refine hP.agreeBelow_congr H hdet (R := (seq (p + 1)).1) (k := p + 1)
      (fun j hj => hS _ j hj.le) (fun i hi => (seq (p + 1)).2 i (by omega)) p (by omega) g n hn hs v
  obtain ⟨Θ, hΘ, hΩ⟩ := hP.exists_action S
  refine ⟨S, Θ, hΘ, fun g n hs v r b => ?_⟩
  suffices hv : F.omega g n v = P S g n v by
    obtain ⟨β, hβ, hsum⟩ := hΩ g n hs v r b
    exact ⟨β, hβ, hv.trans hsum⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  swap
  · exact hagree g n hn hs v
  -- without points
  have hc : (2 * (g : ℂ) - 2) ≠ 0 := by
    intro hc
    have : ((2 * g : ℕ) : ℂ) = (2 : ℕ) := by push_cast; linear_combination hc
    have := Nat.cast_injective this
    omega
  have hF : IsPushforward (M.forget hs) (M.integral g 1) (M.integral g 0)
      (M.psiClass (Fin.last 0) * F.omega g 1 (Fin.snoc v F.unit))
      ((2 * (g : ℂ) - 2) • F.omega g 0 v) := by
    have h0 := IsPushforward.projection (hκ 0 g 0 hs) (F.omega g 0 v)
    rw [show M.psiClass (Fin.last 0) ^ (0 + 1) = M.psiClass (g := g) (Fin.last 0) from pow_one _,
      hκ0 g hs, smul_mul_assoc, one_mul, ← F.omega_forget hs] at h0
    exact h0
  have hD := hP.dilaton S g hs v
  rw [← hagree g 1 le_rfl (by omega) (Fin.snoc v F.unit)] at hD
  exact smul_right_injective _ hc
    (IsPushforward.unique (H.eq_zero_of_integral_mul g 0 hs) hF hD)

end StableMappingClass.Recon
