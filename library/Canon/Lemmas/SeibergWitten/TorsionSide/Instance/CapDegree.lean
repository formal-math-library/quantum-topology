/-
The degrees of a datum against another frame and field in coordinates of the ends.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.EndExtension
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.Parity
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Datum

/-!
# Degrees against other representatives

Far out on the ends a datum is a positive frame whose first two fields are tangent to the tori and
a field along a fixed horizontal vector of the coordinates.  So is every representative of the
centre, and two such have degrees which differ by integers: the two directions are opposite on
whole ends only.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Data.exists_int_degree_sub`: the comparison.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Manifold Matrix Module

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.Data

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.Data b)

/-- A vector tangent to the torus of an end is horizontal in the frame of a datum. -/
theorem exists_coeff_mfderiv_endCollar (i : Fin P.numEnds) (w : Fin 3 → ℝ) (hw : w 2 = 0) :
    ∃ v : Fin 3 → ℝ, v 2 = 0 ∧ (w ≠ 0 → v ≠ 0) ∧ ∀ y : Fin 3 → ℝ, 0 < y 2 → ∀ k,
      d.isFrame.coeff k (P.endCollar i y)
          (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (P.endCollar i) y w) =
        ∑ a, v a * axisTurn (direction d.isFrame d.endField (P.endCollar i y)) a k := by
  refine ⟨(d.endCoord i).symm w, ?_, fun h0 hv => h0 ((d.endCoord i).symm.injective ?_),
    fun y hy k => ?_⟩
  · rw [← d.endCoord_two i ((d.endCoord i).symm w), ContinuousLinearEquiv.apply_symm_apply, hw]
  · rw [hv, map_zero]
  set z := (d.endCoord i).symm y with hz
  have hy' : d.endCoord i z = y := (d.endCoord i).apply_symm_apply y
  have hz2 : 0 < z 2 := by rwa [← d.endCoord_two i z, hy']
  have hcm : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (P.endCollar i) (d.endCoord i z) :=
    (contMDiffAt_end (fun ℓ => P.isTorusCollar_endCollar i ℓ) _).mdifferentiableAt (by simp)
  have hc := mfderiv_comp z hcm ((d.endCoord i).differentiableAt.mdifferentiableAt)
  rw [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv] at hc
  set D : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (P.endMap i (d.endCoord i)) z with hD
  have hw' : (mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (P.endCollar i) y w : EuclideanSpace ℝ (Fin 3)) =
      D ((d.endCoord i).symm w) := by
    conv_lhs => rw [← hy', ← (d.endCoord i).apply_symm_apply w]
    exact (DFunLike.congr_fun hc ((d.endCoord i).symm w)).symm
  have hsum : D ((d.endCoord i).symm w) = ∑ a, (d.endCoord i).symm w a •
      (flatField d.isFrame d.endField a (P.endMap i (d.endCoord i) z) :
        EuclideanSpace ℝ (Fin 3)) := by
    conv_lhs => rw [pi_eq_sum_univ' ((d.endCoord i).symm w), map_sum]
    exact Finset.sum_congr rfl fun a _ => (map_smul D _ _).trans
      (congrArg ((d.endCoord i).symm w a • ·) (d.mfderiv_endMap i z hz2 a))
  have hx : P.endMap i (d.endCoord i) z = P.endCollar i y := by rw [endMap, hy']
  rw [hx] at hsum
  refine (congrArg (d.isFrame.coeff k (P.endCollar i y)) (hw'.trans hsum)).trans ?_
  simp only [flatField, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => congrArg ((d.endCoord i).symm w a * ·) ?_
  have hself : ∀ l, d.isFrame.coeff k (P.endCollar i y) (d.frame l (P.endCollar i y)) =
      if l = k then 1 else 0 := fun l => d.isFrame.coeff_self (mem_univ _) k l
  simp [hself]

/-- **Degrees against another representative.**  Let the first two fields of a positive frame be
tangent to the tori far out on the ends and let a field be there a positive multiple of a fixed
horizontal vector of the coordinates of each end.  Its degree differs from that of a field of a
datum by an integer. -/
theorem exists_int_degree_sub {u : P.Field} (hu : IsEndField d.isFrame d.endField u)
    {e : Fin 3 → P.Field} (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = P.orientation.toFun x)
    {u' : P.Field}
    (hu' : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u' x⟩ : TangentBundle (𝓡 3) P.carrier))
    (hu'0 : ∀ x, u' x ≠ 0) {c : ℝ}
    (hplane : ∀ i, ∀ y : Fin 3 → ℝ, c < y 2 → ∀ a : Fin 3, a ≠ 2 → ∃ v : Fin 3 → ℝ, v 2 = 0 ∧
      e a (P.endCollar i y) = mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (P.endCollar i) y v)
    (hfield : ∀ i, ∃ w : Fin 3 → ℝ, w 2 = 0 ∧ ∀ y : Fin 3 → ℝ, c < y 2 → ∃ r : ℝ, 0 < r ∧
      u' (P.endCollar i y) = r • mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (P.endCollar i) y w)
    (j : Fin n) :
    ∃ k : ℤ, d.degree u j - IsTuraevClass.degree P.orientation he (d.circleMap j) u' = k := by
  classical
  obtain ⟨K₁, hK₁, hK₁u⟩ := hu.exists_compact
  set C := max c 0 with hC
  set K := K₁ ∪ {x | d.exhaustion x ≤ C} with hKdef
  have hout : ∀ x ∉ K, ∃ i y, C < y 2 ∧ P.endCollar i y = x ∧
      direction d.isFrame u x = direction d.isFrame d.endField x := by
    intro x hx
    have hlt : C < d.exhaustion x := not_le.1 fun h => hx (Or.inr h)
    obtain ⟨i, p, hp, rfl⟩ := (d.exhaustion_pos_iff x).1 ((le_max_right c 0).trans_lt hlt)
    rw [d.exhaustion_torusEnd i p hp] at hlt
    obtain ⟨y, rfl⟩ := surjective_torusCover p
    exact ⟨i, y, hlt, rfl, hK₁u _ fun h => hx (Or.inl h)⟩
  have hhor : ∀ i, ∀ y : Fin 3 → ℝ, C < y 2 → ∀ a : Fin 3, a ≠ 2 →
      d.isFrame.coeff 2 (P.endCollar i y) (e a (P.endCollar i y)) = 0 := by
    intro i y hy a ha
    obtain ⟨v, hv, hev⟩ := hplane i y ((le_max_left c 0).trans_lt hy) a ha
    obtain ⟨v', hv', -, hcoe⟩ := d.exists_coeff_mfderiv_endCollar i v hv
    rw [hev, hcoe y ((le_max_right c 0).trans_lt hy)]
    simp [Fin.sum_univ_three, axisTurn, hv']
  choose w hw hr using hfield
  have hd2 : ∀ x ∉ K, direction d.isFrame u x 2 = 0 ∧ direction he u' x 2 = 0 ∧
      d.isFrame.coeff 2 x (e 0 x) = 0 ∧ d.isFrame.coeff 2 x (e 1 x) = 0 := by
    intro x hx
    obtain ⟨i, y, hy, rfl, hdir⟩ := hout x hx
    have hy0 : 0 < y 2 := (le_max_right c 0).trans_lt hy
    have hpos : 0 < d.exhaustion (P.endCollar i y) := by
      rw [endCollar, d.exhaustion_torusEnd i _ hy0]
      exact hy0
    refine ⟨?_, ?_, hhor i y hy 0 (by decide), hhor i y hy 1 (by decide)⟩
    · rw [hdir, d.direction_two _ hpos]
    · set x := P.endCollar i y
      obtain ⟨r, -, hur⟩ := hr i y ((le_max_left c 0).trans_lt hy)
      obtain ⟨v', hv', -, hcoe⟩ := d.exists_coeff_mfderiv_endCollar i (w i) (hw i)
      have h2 : d.isFrame.coeff 2 x (u' x) = 0 := by
        rw [hur, map_smul, hcoe y hy0]
        simp [Fin.sum_univ_three, axisTurn, hv']
      have hexp : ∀ z, z = ∑ k, he.coeff k x z • e k x := fun z => by
        conv_lhs => rw [← (he.toBasisAt (mem_univ x)).sum_repr z]
        simp [IsLocalFrameOn.coeff]
      have hz0 : d.isFrame.coeff 2 x (e 0 x) = 0 := hhor i y hy 0 (by decide)
      have hz1 : d.isFrame.coeff 2 x (e 1 x) = 0 := hhor i y hy 1 (by decide)
      have hne : d.isFrame.coeff 2 x (e 2 x) ≠ 0 := fun h0 => by
        have h1 : d.isFrame.coeff 2 x (d.frame 2 x) = 1 := by
          simpa using d.isFrame.coeff_self (mem_univ x) 2 2
        rw [hexp (d.frame 2 x), map_sum, Fin.sum_univ_three] at h1
        simp only [map_smul, smul_eq_mul, hz0, hz1, h0, mul_zero, add_zero, zero_ne_one] at h1
      have h3 : he.coeff 2 x (u' x) = 0 := by
        rw [hexp (u' x), map_sum, Fin.sum_univ_three] at h2
        simp only [map_smul, smul_eq_mul, hz0, hz1, mul_zero, zero_add, mul_eq_zero] at h2
        exact h2.resolve_right hne
      simp [direction, h3]
  refine Cylinder.exists_int_degree_sub_degree P.orientation d.isFrame d.orientation_eq he ho
    (d.contMDiff_circleMap j) (d.isWindingHom_circleMap j).2.1 hu.contMDiff hu.ne_zero hu' hu'0
    (hK₁.union (d.isCompact_le C)) (fun x hx => (hd2 x hx).1) (fun x hx => (hd2 x hx).2.1)
    (fun x hx => (hd2 x hx).2.2.1) (fun x hx => (hd2 x hx).2.2.2) ?_
  -- opposite on whole ends only
  have hKc : IsClosed K := (hK₁.union (d.isCompact_le C)).isClosed
  have hval : ∀ i, ∃ a : ℝ, ∀ y : Fin 3 → ℝ, C < y 2 → P.endCollar i y ∉ K →
      1 + direction d.isFrame u (P.endCollar i y) ⬝ᵥ
        direction d.isFrame u' (P.endCollar i y) = a := by
    intro i
    obtain ⟨v', hv', -, hcoe⟩ := d.exists_coeff_mfderiv_endCollar i (w i) (hw i)
    refine ⟨1 + v' 0 / Real.sqrt (v' 0 ^ 2 + v' 1 ^ 2), fun y hy hK => ?_⟩
    set x := P.endCollar i y with hx
    have hy0 : 0 < y 2 := (le_max_right c 0).trans_lt hy
    obtain ⟨r, hr0, hur⟩ := hr i y ((le_max_left c 0).trans_lt hy)
    set m := direction d.isFrame d.endField x with hm
    have hpos : 0 < d.exhaustion x := by
      rw [hx, endCollar, d.exhaustion_torusEnd i _ hy0]
      exact hy0
    have hm2 : m 2 = 0 := d.direction_two _ hpos
    have hm1 : m 0 ^ 2 + m 1 ^ 2 = 1 := by
      have h := d.isRotatedFlatRegion.sum_direction_sq x hpos
      rw [← hm, Fin.sum_univ_three, hm2] at h
      simpa using h
    have hco : ∀ k, d.isFrame.coeff k x (u' x) =
        r * ∑ a, v' a * axisTurn m a k := fun k => by
      rw [hur, map_smul, hcoe y hy0, smul_eq_mul]
    have hsum : ∑ k, d.isFrame.coeff k x (u' x) ^ 2 = r ^ 2 * (v' 0 ^ 2 + v' 1 ^ 2) := by
      simp [hco, Fin.sum_univ_three, axisTurn, hv']
      linear_combination r ^ 2 * (v' 0 ^ 2 + v' 1 ^ 2) * hm1
    rw [(hK₁u x fun h => hK (Or.inl h)), ← hm,
      show direction d.isFrame u' x = (Real.sqrt (∑ k, d.isFrame.coeff k x (u' x) ^ 2))⁻¹ •
        fun k => d.isFrame.coeff k x (u' x) from rfl, hsum, Real.sqrt_mul (sq_nonneg r),
      Real.sqrt_sq hr0.le, dotProduct_smul, add_right_inj, smul_eq_mul]
    have hdot : m ⬝ᵥ (fun k => d.isFrame.coeff k x (u' x)) = r * v' 0 := by
      simp [dotProduct, hco, Fin.sum_univ_three, axisTurn, hv', hm2]
      linear_combination r * v' 0 * hm1
    rw [hdot]
    field_simp
  refine isOpen_iff_mem_nhds.2 fun x ⟨hxK, hx0⟩ => ?_
  obtain ⟨i, y, hy, rfl, -⟩ := hout x hxK
  obtain ⟨a, ha⟩ := hval i
  have hnhds : P.torusEnd i '' {p | C < p.2} ∈ 𝓝 (P.endCollar i y) :=
    ((P.isOpenEmbedding_torusEnd i).isOpenMap _
      (isOpen_lt continuous_const continuous_snd)).mem_nhds
      ⟨torusCover y, hy, rfl⟩
  filter_upwards [hKc.isOpen_compl.mem_nhds hxK, hnhds] with z hzK ⟨p, hp, hpz⟩
  obtain ⟨y', rfl⟩ := surjective_torusCover p
  subst hpz
  refine ⟨hzK, ?_⟩
  rw [show P.torusEnd i (torusCover y') = P.endCollar i y' from rfl] at hzK ⊢
  rw [ha y' hp hzK, ← ha y hy hxK, hx0]

end SeibergWitten.TorsionSide.TorusManifold.Data

end
