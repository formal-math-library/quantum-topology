import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.CurlResolution
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.CurlStraightening
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.TransportCurves
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.KnotSphereValue
import Canon.Other.Proofs.Lemmas.Skein.PretzelTwoThree.CoreReadout

/-!
# The band relation beside inner stacks of cores

For `n ≤ -1`, inside stacks of cores, the graph curve `(n - 3, 2)` slides to the curled curve, and
the curl resolves into the curve `(n - 2, 2)` and a meridian beside the curve `(n - 1, 1)`. Both
sides have the same value in the three-sphere, so this holds with no factor of framing.

## Main results

* `Canon.PretzelTwoThree.exists_bandStackRelation`
* `Canon.PretzelTwoThree.coreReadout_bandRelation`
-/

noncomputable section

open Real Set Function
open Canon.Polynomial Canon.Skein
open scoped Manifold ContDiff Polynomial

namespace Canon.PretzelTwoThree

variable {n : ℤ} {S : Type*} [CommRing S] {B : Sˣ}

/-- An inner stack lies inside the top level. -/
theorem sq_lt_of_isStraightLink_innerStack {a b : ℕ}
    {L : FramedLink (𝓡 3) (modelKnot n).sphereComplement}
    (hL : IsStraightLink n L (coreStack (stackTime (-1)) a b)) :
    ∀ p ∈ L.image, (p.1.1 2) ^ 2 + (p.1.1 3) ^ 2 < knotRadius (18 / 100) ^ 2 := by
  intro p hp
  obtain ⟨y, hy, hyp⟩ := hL.image_val.le (mem_image_of_mem _ hp)
  obtain ⟨k, hk⟩ : ∃ k, y.2.2 = stackTime (-1) k := by
    simp only [coreStack, mem_union, mem_iUnion, mem_range, coreCircle] at hy
    rcases hy with ⟨k, -, t, rfl⟩ | ⟨k, -, t, rfl⟩ <;> exact ⟨k, rfl⟩
  have hlt : y.2.2 < 18 / 100 := by
    rw [hk, stackTime]
    have : 0 < 1 / (100 * ((k : ℝ) + 1)) := by positivity
    push_cast
    rw [neg_div]
    linarith
  have hge : 0 ≤ y.2.2 := hk ▸ (by linarith [(stackTime_mem (σ := -1) (.inr rfl) k).1])
  rw [← show toSphereThree (straightPoint n y) = p.1 from hyp, straightPoint,
    coe_toSphereThree_torusPoint (knotRadius_sq_lt_one _)]
  simp only [torusVector, PiLp.toLp_apply, Matrix.cons_val, mul_pow]
  rw [← mul_add, cos_sq_add_sin_sq, mul_one]
  refine pow_lt_pow_left₀ (mul_lt_mul_of_pos_left (sin_lt_sin_of_lt_of_le_pi_div_two
    (by nlinarith [pi_pos]) (by nlinarith [pi_pos]) (mul_lt_mul_of_pos_left hlt pi_pos))
    (by norm_num)) (mul_nonneg (by norm_num) (sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg pi_pos.le hge) (by nlinarith [pi_pos]))) two_ne_zero

/-- Up to framing, an inner stack beside the curve `(n - 3, 2)` resolves. -/
theorem exists_bandStackRelation_up_to_framing (hn : n ≤ -1) (a b : ℕ) :
    ∃ L U, (modelKnot n).IsMeridianExtension L U ∧
      SkeinModule.mk _ S B L = graphStackClass n S B (-1) (n - 1) 1 a b ∧
      Skein.IsFramingMultiple (modelKnot n).complementOrientation S B
        (graphStackClass n S B (-1) (n - 3) 2 a b)
        ((B : S) • graphStackClass n S B (-1) (n - 2) 2 a b +
          (↑B⁻¹ : S) • SkeinModule.mk _ S B U) := by
  obtain ⟨L, hLs⟩ := (isStraightSet_stack (n := n) (σ := -1) (.inr rfl) a b).2
  have hL := sq_lt_of_isStraightLink_innerStack hLs
  have hθ : (18 / 100 : ℝ) ∈ Icc (3 / 20 : ℝ) (9 / 20) := ⟨by norm_num, by norm_num⟩
  have band : ∀ {K a b : ℤ} {g : ℝ → ℝ}, IsGraph K a b g →
      ∃ ν, IsStraightBand n ν (levelCurve (18 / 100) (graphLoop g)) := fun hg =>
    exists_isStraightBand (isStraightKnot_levelCurve hg.isLevelLoop hθ).1
      (isStraightKnot_levelCurve hg.isLevelLoop hθ).2
  have off : ∀ {ν : FramedLink (𝓡 3) (modelKnot n).sphereComplement} {c : ℝ → ℝ × ℝ},
      IsStraightBand n ν (levelCurve (18 / 100) c) → Disjoint L.image ν.image :=
    fun hν => hν.disjoint fun _ => hL
  have hg₁ : IsGraph (n - 1) (n - 3) (n - 3 + 2) (latticeGraph (n - 3) 2) := by
    have h := isGraph_latticeGraph (n - 3) 2
    rwa [show n - 3 + 2 = n - 1 by ring] at h ⊢
  have hgG : IsGraph n (n - 1) (n - 1 + 1) (latticeGraph (n - 1) 1) := by
    have h := isGraph_latticeGraph (n - 1) 1
    rwa [sub_add_cancel] at h ⊢
  have hgB : IsGraph n (n - 1 - 1) (n - 1 + 1) (latticeGraph (n - 2) 2) := by
    have h := isGraph_latticeGraph (n - 2) 2
    rw [sub_add_cancel] at h ⊢
    rwa [show n - 1 - 1 = n - 2 by ring]
  obtain ⟨ν₁, hν₁⟩ := band hg₁
  obtain ⟨νG, hνG⟩ := band hgG
  obtain ⟨νB, hνB⟩ := band hgB
  obtain ⟨ε, hε0, hε, hnε⟩ : ∃ ε : ℝ, ε ≠ 0 ∧ |ε| ≤ 1 / 10 ∧ 0 < (n : ℝ) * ε :=
    ⟨-1 / 20, by norm_num, by norm_num,
      mul_pos_of_neg_of_neg (by exact_mod_cast (show n < 0 by omega)) (by norm_num)⟩
  have hb : IsCurlBase 0 ε (graphLoop (unitRepeat (n : ℝ) (slopedBase n (n - 1) ε))) :=
    ⟨(isGraph_slopedBase n (n - 1) ε).isLevelLoop, n - 1, 0, fun t ht => by
      simpa [graphLoop] using isPinned_slopedBase (n := n) (a := n - 1) (ε := ε) t ht⟩
  obtain ⟨ν, hν⟩ := exists_isStraightBand_curl (n := n) hb hε0 hε (k := 0) (α := 1 / 6) (σ := 1)
    (.inl ⟨rfl, rfl, rfl⟩) (show (0 : ℝ) < 3 / 100 by norm_num) (θ := 18 / 100)
    ⟨by norm_num, by norm_num⟩
  have hd : Disjoint L.image ν.image := hν.disjoint fun u p hp =>
    sq_lt_knotRadius_curl (hL p hp) (by norm_num) ⟨by norm_num, by norm_num⟩ u
  have hslide := mk_union_topFinger_isFramingMultiple (show n ≠ 1 by omega) hε hnε hg₁
    (isGraph_slopedBase n (n - 1) ε) isPinned_slopedBase hL hν₁ hν (off hν₁) hd B
  obtain ⟨L', U, hL', hU, hres⟩ := exists_mk_union_curl_eq hε0 hε
    (isGraph_slopedBase n (n - 1) ε) isPinned_slopedBase hL hν hgG hgB hνG hνB hd
    (off hνG) (off hνB) B
  have hs : (-1 : ℤ) = 1 ∨ (-1 : ℤ) = -1 := .inr rfl
  rw [mk_union_eq_graphStackClass (i := n - 3) (j := 2) B hs (isGraph_latticeGraph _ _) hLs hν₁]
    at hslide
  rw [mk_union_eq_graphStackClass (i := n - 2) (j := 2) B hs (isGraph_latticeGraph _ _) hLs hνB]
    at hres
  exact ⟨L', U, hU, (SkeinModule.mk_eq_mk_of_isIsotopic hL').trans
    (mk_union_eq_graphStackClass (i := n - 1) (j := 1) B hs (isGraph_latticeGraph _ _) hLs hνG _),
    hslide.trans hres⟩

/-- The band relation beside an inner stack, exactly. -/
theorem exists_bandStackRelation [IsDomain S] (hn : n ≤ -1)
    (hbase : HasGraphBases n S B)
    (hB : ∀ k : ℤ, B ^ k = 1 → k = 0) (h₂ : -(B : S) ^ 2 - (↑B⁻¹ : S) ^ 2 ≠ 0)
    (h₄ : -(B : S) ^ 4 - (↑B⁻¹ : S) ^ 4 ≠ 0) (a b : ℕ) :
    ∃ L U, (modelKnot n).IsMeridianExtension L U ∧
      SkeinModule.mk _ S B L = graphStackClass n S B (-1) (n - 1) 1 a b ∧
      graphStackClass n S B (-1) (n - 3) 2 a b =
        (B : S) • graphStackClass n S B (-1) (n - 2) 2 a b +
          (↑B⁻¹ : S) • SkeinModule.mk _ S B U := by
  obtain ⟨L, U, hU, hL, h⟩ := exists_bandStackRelation_up_to_framing (B := B) hn a b
  refine ⟨L, U, hU, hL, ?_⟩
  have hid : Units.map (RingHom.id S).toMonoidHom B = B := Units.ext rfl
  have hv : ∀ i j, (modelKnot n).sphereValue B (graphStackClass n S B (-1) i j a b) =
      loopEvaluation B
        (graphBeside B (-(B : S) ^ 2 - (↑B⁻¹ : S) ^ 2) (i, j) (monomialPair S a b)) := fun i j => by
    have := hbase.readout_inner ((modelKnot n).sphereValue B)
      (fun L U h => Knot.sphereValue_meridianExtension h) i j a b
    rwa [coreReadout_sphereValue, hid] at this
  have hne : (modelKnot n).sphereValue B (graphStackClass n S B (-1) (n - 3) 2 a b) ≠ 0 := by
    rw [hv, loopEvaluation_graphBeside]
    exact mul_ne_zero (mul_ne_zero h₂ (Units.ne_zero _)) (pow_ne_zero _ h₄)
  have hz := loopEvaluation_bandRelation B n (monomialPair S a b)
  simp only [bandRelation, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    map_sub, map_add, map_smul, ← hv, sub_eq_zero, smul_eq_mul] at hz
  have hval : (modelKnot n).sphereValue B (graphStackClass n S B (-1) (n - 3) 2 a b) =
      (modelKnot n).sphereValue B ((B : S) • graphStackClass n S B (-1) (n - 2) 2 a b +
        (↑B⁻¹ : S) • SkeinModule.mk _ S B U) := by
    rw [map_add, map_smul, map_smul, Knot.sphereValue_meridianExtension hU, hL, smul_eq_mul,
      smul_eq_mul, ← hz]
    ring
  exact Knot.eq_of_isFramingMultiple_of_sphereValue hB h hval (hval ▸ hne)

/-- A semilinear map that reads meridians as `x` sends the band relations to zero. -/
theorem coreReadout_bandRelation [IsDomain S] (hn : n ≤ -1)
    (hbase : HasGraphBases n S B)
    (hB : ∀ k : ℤ, B ^ k = 1 → k = 0) (h₂ : -(B : S) ^ 2 - (↑B⁻¹ : S) ^ 2 ≠ 0)
    (h₄ : -(B : S) ^ 4 - (↑B⁻¹ : S) ^ 4 ≠ 0)
    {R : Type*} [CommRing R] {φ : S →+* R} {M : Type*} [AddCommGroup M] [Module R M]
    (Φ : SkeinModule (modelKnot n).complementOrientation S B →ₛₗ[φ] M) {x : R}
    (hX : ∀ L U, (modelKnot n).IsMeridianExtension L U →
      Φ (SkeinModule.mk _ S B U) = x • Φ (SkeinModule.mk _ S B L)) (f : R[X][X]) :
    coreReadout Φ (bandRelation (Units.map φ.toMonoidHom B) x n f) = 0 := by
  rw [eq_sum_monomialPair f]
  simp only [map_sum, map_smul]
  refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun a _ => ?_
  obtain ⟨L, U, hU, hL, e⟩ := exists_bandStackRelation hn hbase hB h₂ h₄ a b
  simp only [bandRelation, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    map_sub, map_add, map_smul, ← hbase.readout_inner Φ hX, e, map_smulₛₗ, hX L U hU, hL,
    smul_smul, Units.coe_map, Units.coe_map_inv]
  refine smul_eq_zero_of_right _ ?_
  exact sub_eq_zero.2 (add_comm _ _)

end Canon.PretzelTwoThree

end
