import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Disc
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.PartsGlue
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.UnknottedModel

/-!
# The cable with one meridian of an unknot is unknotted

If the tube is unknotted and `|p| = 1`, the exterior of the tube about the cable is the region of
the boundary of the bidisc in which the cable space has coordinates `(u ^ p, w)` and the
complementary solid torus `(D ^ p, m)`, and that region is a solid torus.

## Main results

* `Canon.CableSurface.exists_homeomorph_region`
* `Canon.CableSurface.isUnknottedTube_cableTube`
-/

noncomputable section

open Set Topology Complex
open scoped ComplexConjugate

namespace Canon.CableSurface

open UnknottedModel

/-- A complex number, conjugated for negative `p`. -/
def signedConj (p : ℤ) (z : ℂ) : ℂ := if 0 < p then z else conj z

theorem continuous_signedConj (p : ℤ) : Continuous (signedConj p) := by
  unfold signedConj; split_ifs <;> fun_prop

theorem norm_signedConj (p : ℤ) (z : ℂ) : ‖signedConj p z‖ = ‖z‖ := by
  unfold signedConj; split_ifs <;> simp

theorem signedConj_signedConj (p : ℤ) (z : ℂ) : signedConj p (signedConj p z) = z := by
  unfold signedConj; split_ifs <;> simp

theorem signedConj_coe {p : ℤ} (hp : |p| = 1) (u : Circle) :
    signedConj p u = ((u ^ p : Circle) : ℂ) := by
  rcases (abs_eq zero_le_one).1 hp with rfl | rfl
  · simp [signedConj]
  · rw [signedConj, if_neg (by norm_num), zpow_neg_one, Circle.coe_inv_eq_conj]

/-- `D ^ p` on the disc factor. -/
def signedFlip (p : ℤ) : SolidTorus ≃ₜ SolidTorus where
  toFun y := (y.1, ⟨signedConj p y.2, by
    rw [mem_closedBall_zero_iff, norm_signedConj]
    exact mem_closedBall_zero_iff.1 y.2.2⟩)
  invFun y := (y.1, ⟨signedConj p y.2, by
    rw [mem_closedBall_zero_iff, norm_signedConj]
    exact mem_closedBall_zero_iff.1 y.2.2⟩)
  left_inv y := Prod.ext rfl (Subtype.ext (signedConj_signedConj p _))
  right_inv y := Prod.ext rfl (Subtype.ext (signedConj_signedConj p _))
  continuous_toFun := by
    have := continuous_signedConj p
    fun_prop
  continuous_invFun := by
    have := continuous_signedConj p
    fun_prop

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {τ : SolidTorus → X}
  {p : ℤ} {q : ℕ} {f : Circle × ℂ → X} (hf : IsOpenEmbedding f)
  (hfτ : ∀ x : SolidTorus, τ x = f (x.1, x.2)) (hq : 2 ≤ q) (hpq : IsCoprime p (q : ℤ))
  (hτ : IsTube τ) (hp : |p| = 1)

include hp in
/-- In the coordinates `(u ^ p, w)` the condition on the cable space is the one of the region. -/
theorem norm_orbitCoord_sub_one_eq (y : Circle × ℂ) :
    ‖orbitCoord p q y - 1‖ =
      ‖axisPow q (signedConj p y.1, y.2) - radialPow q (signedConj p y.1, y.2)‖ := by
  have hB : radialPow q (signedConj p y.1, y.2) = ((y.1 ^ p : Circle) : ℂ) := by
    simp only [radialPow, signedConj_coe hp, Circle.norm_coe, one_pow, ofReal_one, one_mul]
  have h : orbitCoord p q y - 1 =
      (axisPow q (signedConj p y.1, y.2) - ((y.1 ^ p : Circle) : ℂ)) *
        ((y.1 ^ (-p) : Circle) : ℂ) := by
    rw [sub_mul, ← Circle.coe_mul, ← zpow_add, add_neg_cancel, zpow_zero, Circle.coe_one]
    rfl
  rw [hB, h, norm_mul, Circle.norm_coe, mul_one]

include hp in
/-- The exterior of the cable is the region, with coordinates `(u ^ p, w)` on the cable space. -/
theorem exists_homeomorph_region (hU : IsUnknottedTube hτ) :
    ∃ e : knotExterior (cableTube τ p q (one_le_two.trans hq)) ≃ₜ region q,
      ∀ y : space p q, (e (fromSpace hf hfτ _ hpq y) : ℂ × ℂ) = (signedConj p y.1.1, y.1.2) := by
  obtain ⟨Φ, hΦ⟩ := hU
  have hq1 : 1 ≤ q := one_le_two.trans hq
  have hq0 : q ≠ 0 := by omega
  obtain ⟨g, hgX, hgC⟩ := exists_glue hf hfτ hq1 hpq hτ (W := Unit)
    ⟨fun x => ((signedConj p (Φ.symm x.2).2, ((Φ.symm x.2).1 : ℂ)) : ℂ × ℂ), by
      have := continuous_signedConj p; fun_prop⟩
    ⟨fun x => ((signedConj p x.2.1.1, x.2.1.2) : ℂ × ℂ), by
      have := continuous_signedConj p; fun_prop⟩
    fun _ z y hy => by
      show (signedConj p ((Φ.symm (hτ.isTubeFamily.boundaryTorus () z)).2 : ℂ),
        ((Φ.symm (hτ.isTubeFamily.boundaryTorus () z)).1 : ℂ)) = (signedConj p y.1.1, y.1.2)
      rw [← hΦ z, Φ.symm_apply_apply, hy]
      rfl
  set G : knotExterior (cableTube τ p q hq1) → ℂ × ℂ := fun x => g ((), x) with hG
  have hX : ∀ m, G (fromCompanion hq1 m) = (signedConj p (Φ.symm m).2, ((Φ.symm m).1 : ℂ)) :=
    hgX ()
  have hC : ∀ y, G (fromSpace hf hfτ hq1 hpq y) = (signedConj p y.1.1, y.1.2) := hgC ()
  have hmem : ∀ x, G x ∈ region q := fun x => by
    rcases (range_union_range hf hfτ hq1 hpq).ge (mem_univ x) with ⟨m, rfl⟩ | ⟨y, rfl⟩
    · rw [hX]
      refine ⟨?_, ?_⟩
      · rw [Prod.norm_def, norm_signedConj, Circle.norm_coe]
        exact max_eq_right (mem_closedBall_zero_iff.1 (Φ.symm m).2.2)
      · have hB : ‖radialPow q (signedConj p (Φ.symm m).2, ((Φ.symm m).1 : ℂ))‖ ≤ 1 := by
          rw [norm_radialPow hq0, norm_signedConj]
          exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 (Φ.symm m).2.2)
        have hA : (2 : ℝ) ≤ ‖axisPow q (signedConj p (Φ.symm m).2, ((Φ.symm m).1 : ℂ))‖ := by
          rw [axisPow, norm_pow, norm_mul, Complex.norm_ofNat, Circle.norm_coe, mul_one]
          exact le_self_pow₀ one_le_two hq0
        have h := norm_sub_norm_le (axisPow q (signedConj p (Φ.symm m).2, ((Φ.symm m).1 : ℂ)))
          (radialPow q (signedConj p (Φ.symm m).2, ((Φ.symm m).1 : ℂ)))
        linarith
    · rw [hC]
      refine ⟨?_, ?_⟩
      · rw [Prod.norm_def, norm_signedConj, Circle.norm_coe]
        exact max_eq_left y.2.1
      · rw [norm_radialPow hq0, norm_signedConj, Circle.norm_coe, one_pow,
          ← norm_orbitCoord_sub_one_eq hp]
        linarith [y.2.2]
  let F : knotExterior (cableTube τ p q hq1) → region q := fun x => ⟨G x, hmem x⟩
  have hbd : ∀ z : Torus, G (fromCompanion hq1 (hτ.isTubeFamily.boundaryTorus () z)) =
      (signedConj p z.1, (z.2 : ℂ)) := fun z => by
    rw [hX, ← hΦ z, Φ.symm_apply_apply]
    rfl
  -- two points with the same image are equal
  have hmix : ∀ m y, G (fromCompanion hq1 m) = G (fromSpace hf hfτ hq1 hpq y) →
      fromCompanion hq1 m = fromSpace hf hfτ hq1 hpq y := fun m y h => by
    rw [hX, hC, Prod.ext_iff] at h
    have h1 : ((Φ.symm m).2 : ℂ) = y.1.1 := by
      have := congrArg (signedConj p) h.1
      rwa [signedConj_signedConj, signedConj_signedConj] at this
    have hm : m = hτ.isTubeFamily.boundaryTorus () (y.1.1, (Φ.symm m).1) := by
      rw [← hΦ]
      refine (Φ.apply_symm_apply m).symm.trans (congrArg Φ ?_)
      exact Prod.ext rfl (Subtype.ext h1)
    rw [hm]
    refine Subtype.ext ((coe_boundaryTorus hτ hfτ _).trans (congrArg f ?_))
    exact Prod.ext rfl h.2
  have hinj : Function.Injective F := fun x x' h => by
    have h' : G x = G x' := congrArg Subtype.val h
    rcases (range_union_range hf hfτ hq1 hpq).ge (mem_univ x) with ⟨m, rfl⟩ | ⟨y, rfl⟩ <;>
      rcases (range_union_range hf hfτ hq1 hpq).ge (mem_univ x') with ⟨m', rfl⟩ | ⟨y', rfl⟩
    · rw [hX, hX, Prod.ext_iff] at h'
      refine congrArg _ (Φ.symm.injective (Prod.ext (Circle.ext h'.2) (Subtype.ext ?_)))
      have := congrArg (signedConj p) h'.1
      rwa [signedConj_signedConj, signedConj_signedConj] at this
    · exact hmix m y' h'
    · exact (hmix m' y h'.symm).symm
    · rw [hC, hC, Prod.ext_iff] at h'
      refine congrArg _ (Subtype.ext (Prod.ext (Circle.ext ?_) h'.2))
      have := congrArg (signedConj p) h'.1
      rwa [signedConj_signedConj, signedConj_signedConj] at this
  have hsurj : Function.Surjective F := fun ⟨z, hz⟩ => by
    have hn := hz.1
    rw [Prod.norm_def] at hn
    rcases max_choice ‖z.1‖ ‖z.2‖ with h | h <;> rw [h] at hn
    · let u : Circle := ⟨signedConj p z.1,
        mem_sphere_zero_iff_norm.2 ((norm_signedConj p _).trans hn)⟩
      have hu : signedConj p (u : ℂ) = z.1 := signedConj_signedConj p _
      have hy : (u, z.2) ∈ space p q := by
        refine ⟨hn ▸ max_eq_left_iff.1 h, ?_⟩
        rw [norm_orbitCoord_sub_one_eq hp, hu]
        have := hz.2
        rw [norm_radialPow hq0, hn, one_pow] at this
        linarith
      exact ⟨fromSpace hf hfτ hq1 hpq ⟨_, hy⟩, Subtype.ext ((hC _).trans (Prod.ext hu rfl))⟩
    · refine ⟨fromCompanion hq1 (Φ (⟨z.2, mem_sphere_zero_iff_norm.2 hn⟩,
        ⟨signedConj p z.1, ?_⟩)), Subtype.ext ((hX _).trans ?_)⟩
      · rw [mem_closedBall_zero_iff, norm_signedConj]
        exact hn ▸ max_eq_right_iff.1 h
      · rw [Φ.symm_apply_apply]
        exact Prod.ext (signedConj_signedConj p _) rfl
  have : CompactSpace (knotExterior (cableTube τ p q hq1)) :=
    isCompact_iff_compactSpace.1 (isTube_cableTube hq1 hf hfτ hpq).isClosed_knotExterior.isCompact
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hinj, hsurj⟩)
    ((g.continuous.comp (by fun_prop)).subtype_mk _), hC⟩

include hp in
/-- The cable with one meridian of an unknotted tube has an unknotted tube. -/
theorem isUnknottedTube_cableTube (hU : IsUnknottedTube hτ) :
    IsUnknottedTube (isTube_cableTube (one_le_two.trans hq) hf hfτ hpq) := by
  obtain ⟨e, he⟩ := exists_homeomorph_region hf hfτ hq hpq hτ hp hU
  have hq1 : 1 ≤ q := one_le_two.trans hq
  have hq0 : q ≠ 0 := by omega
  refine ⟨((e.trans (toSolidTorus hq0)).trans (signedFlip p)).symm, fun x =>
    (Homeomorph.symm_apply_eq _).2 ?_⟩
  obtain ⟨s, w'⟩ := x
  set z₁ : Circle := w' * s ^ (-(p * q))
  set ζ : ℂ := 1 + (z₁ : ℂ) / 2 with hζ
  set y : Circle × ℂ := tubeMap p q (s, (z₁ : ℂ))
  have hy1 : y.1 = s ^ (q : ℤ) := rfl
  have hy2 : y.2 = ((s ^ p : Circle) : ℂ) * root q ζ / 2 := by
    show _ * root q (1 + squeeze (z₁ : ℂ) / 2) / 2 = _
    rw [squeeze_of_norm_eq_one (Circle.norm_coe _)]
  have hmem : y ∈ space p q := by
    refine ⟨(norm_tubeMap_lt p q hq1 _).le, ?_⟩
    rw [norm_orbitCoord_tubeMap_sub_one p q hq1,
      squeeze_of_norm_eq_one (Circle.norm_coe z₁), Circle.norm_coe]
  have ht : (isTube_cableTube hq1 hf hfτ hpq).isTubeFamily.boundaryTorus () (s, w') =
      fromSpace hf hfτ hq1 hpq ⟨y, hmem⟩ := by
    refine Subtype.ext ?_
    show cableTube τ p q hq1 (SolidTorus.boundaryMap (s, w')) = f y
    rw [cableTube_apply hq1 hfτ]
    refine congrArg f (congrArg (tubeMap p q) ?_)
    simp [shear, z₁, SolidTorus.boundaryMap]
  rw [ht]
  set z := e (fromSpace hf hfτ hq1 hpq ⟨y, hmem⟩)
  have hz : (z : ℂ × ℂ) = (signedConj p y.1, y.2) := he _
  set b : Circle := s ^ (p * (q : ℤ))
  have hB : radialPow q z.1 = b := by
    rw [hz, radialPow, norm_signedConj, Circle.norm_coe, one_pow, ofReal_one, one_mul,
      signedConj_coe hp, hy1, ← zpow_mul, mul_comm (q : ℤ)]
  have hA : axisPow q z.1 = (b : ℂ) * ζ := by
    have hroot : (root q ζ) ^ q = ζ := Complex.cpow_nat_inv_pow ζ hq0
    rw [hz, axisPow, hy2, mul_div_cancel₀ _ (two_ne_zero' ℂ), mul_pow, hroot, ← Circle.coe_pow,
      ← zpow_natCast, ← zpow_mul]
  have hζre : (1 / 2 : ℝ) ≤ ζ.re := by
    have h := (abs_le.1 ((abs_re_le_norm (z₁ : ℂ)).trans_eq (Circle.norm_coe z₁))).1
    have : ζ.re = 1 + (z₁ : ℂ).re / 2 := by simp [ζ]
    rw [this]
    linarith
  have hζ0 : ζ ≠ 0 := fun h => by simp [h] at hζre; linarith
  have hden : (4 * ζ - 3) ≠ 0 := fun h => by
    refine mem_region_ne_zero hq0 z ?_
    rw [hA, hB]
    linear_combination (b : ℂ) * h
  -- the angle of the core
  have hAB : axisPow q z.1 - radialPow q z.1 = ((1 / 2 : ℝ) : ℂ) * (w' : ℂ) := by
    have hbz : (b : ℂ) * (z₁ : ℂ) = w' := by
      rw [← Circle.coe_mul]
      congr 1
      simp only [b, z₁]
      rw [mul_left_comm, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
    rw [hA, hB, hζ, ← hbz]
    push_cast
    ring
  obtain ⟨h1, h2⟩ := toSolidTorus_eq hq0 z
  refine Prod.ext ?_ (Subtype.ext ?_)
  · show w' = (toSolidTorus hq0 z).1
    rw [h1]
    exact (dir_eq (by norm_num) hAB).symm
  show (s : ℂ) = signedConj p ((toSolidTorus hq0 z).2 : ℂ)
  suffices ((toSolidTorus hq0 z).2 : ℂ) = ((s ^ p : Circle) : ℂ) by
    rw [this, signedConj_coe hp, ← zpow_mul, (Int.isUnit_iff_abs_eq.2 hp |> Int.isUnit_mul_self),
      zpow_one]
  -- the disc coordinate
  set R := (axisPow q z.1 - radialPow q z.1) / (4 * axisPow q z.1 - 3 * radialPow q z.1)
  have hR : R = ((1 / (6 * (1 / 2) * ‖4 * ζ - 3‖ ^ 2) : ℝ) : ℂ) * (3 * (z₁ : ℂ) / 2 *
      conj (4 * ζ - 3)) := by
    have hb0 : (b : ℂ) ≠ 0 := Circle.coe_ne_zero b
    rw [show R = (ζ - 1) / (4 * ζ - 3) by
      simp only [R, hA, hB]
      field_simp]
    have hn : ((‖4 * ζ - 3‖ : ℝ) : ℂ) ^ 2 = conj (4 * ζ - 3) * (4 * ζ - 3) := by
      rw [← ofReal_pow, ← normSq_eq_norm_sq, normSq_eq_conj_mul_self]
    rw [show ζ - 1 = (z₁ : ℂ) / 2 by rw [hζ]; ring]
    push_cast
    rw [hn]
    have := (map_ne_zero (starRingEnd ℂ)).2 hden
    field_simp
    ring
  have hR' : R = ((1 / ‖4 * ζ - 3‖ ^ 2 : ℝ) : ℂ) * ζ := by
    rw [hR]
    have hc : (z₁ : ℂ) * conj (z₁ : ℂ) = 1 := by
      rw [mul_conj, Circle.normSq_coe, ofReal_one]
    have e : 3 * (z₁ : ℂ) / 2 * conj (4 * ζ - 3) = 3 * ζ := by
      simp only [hζ, map_sub, map_add, map_mul, map_div₀, map_ofNat, map_one]
      linear_combination (3 : ℂ) * hc
    rw [e]
    push_cast
    ring
  have hrd : rootDir q R = rootDir q ζ := by
    rw [hR', rootDir_real_mul q (div_pos one_pos (by positivity))]
  have hroot : root q ζ = ((‖ζ‖ ^ ((q : ℝ)⁻¹) : ℝ) : ℂ) * rootDir q ζ := by
    rw [root, rootDir, Circle.coe_exp, Complex.cpow_def_of_ne_zero hζ0,
      Real.rpow_def_of_pos (norm_pos_iff.2 hζ0), ofReal_exp, ← Complex.exp_add]
    congr 1
    rw [Complex.log]
    push_cast
    ring
  set m : ℝ := scale q z.1 * ‖ζ‖ ^ ((q : ℝ)⁻¹)
  have hval : ((toSolidTorus hq0 z).2 : ℂ) = (m : ℂ) * ((s ^ p : Circle) : ℂ) := by
    have h2z : (z : ℂ × ℂ).2 = y.2 := congrArg Prod.snd hz
    rw [h2, hrd, h2z, hy2, mul_div_cancel₀ _ (two_ne_zero' ℂ), hroot]
    have hu : (rootDir q ζ : ℂ) * ((rootDir q ζ)⁻¹ : Circle) = 1 := by
      rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
    simp only [m, ofReal_mul]
    linear_combination ((scale q z.1 : ℂ) *
      ((s ^ p : Circle) : ℂ) * ((‖ζ‖ ^ ((q : ℝ)⁻¹) : ℝ) : ℂ)) * hu
  have hm : m = 1 := by
    have hpow : m ^ q = 1 := by
      rw [mul_pow, scale_pow hq0, Real.rpow_inv_natCast_pow (norm_nonneg _) hq0, hA, hB]
      rw [show 4 * ((b : ℂ) * ζ) - 3 * (b : ℂ) = (b : ℂ) * (4 * ζ - 3) by ring, norm_mul,
        Circle.norm_coe, one_mul]
      have e : ‖4 * ζ - 3‖ = 2 * ‖ζ‖ := by
        have h' : (4 : ℂ) * ζ - 3 = (z₁ : ℂ) * (2 * conj ζ) := by
          have hc : (z₁ : ℂ) * conj (z₁ : ℂ) = 1 := by
            rw [mul_conj, Circle.normSq_coe, ofReal_one]
          simp only [hζ, map_add, map_div₀, map_ofNat, map_one]
          linear_combination (-1 : ℂ) * hc
        rw [h', norm_mul, Circle.norm_coe, one_mul, norm_mul, RCLike.norm_conj, Complex.norm_ofNat]
      rw [e]
      have := norm_pos_iff.2 hζ0
      field_simp
    exact (pow_eq_one_iff_of_nonneg (by unfold m scale; positivity) hq0).1 hpow
  rw [hval, hm, ofReal_one, one_mul]

end Canon.CableSurface

end
