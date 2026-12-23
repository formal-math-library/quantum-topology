/-
Two data on one manifold with torus ends: their frames span one plane on the ends, and their
degrees differ by integers.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.Parity
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Datum

/-!
# The parity of degrees does not depend on the datum

The exhaustions of two data agree on the ends, so their first two fields span one plane there, and
in the coordinates of an end the end field of one is a constant combination of the turned fields of
the other: the two directions are antipodal on whole ends only.  So the degrees of fields of two
data against one map to the circle differ by an integer, and twice a degree is an integer.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Data.coeff_two_frame`: one plane.
* `SeibergWitten.TorsionSide.TorusManifold.Data.exists_int_two_mul_degree`: half integers.
* `SeibergWitten.TorsionSide.TorusManifold.Data.exists_int_degree_sub_degree`: the parity.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Manifold MeasureTheory Module Matrix

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

open Cylinder

namespace Data

variable {P : TorusManifold} {n n' : ℕ} {b : Basis (Fin n) ℤ P.H} {b' : Basis (Fin n') ℤ P.H}
  (d : P.Data b) (d' : P.Data b')

/-- The exhaustions are positive at the same points. -/
theorem exhaustion_pos_iff_pos (x : P.carrier) : 0 < d'.exhaustion x ↔ 0 < d.exhaustion x := by
  rw [d.exhaustion_pos_iff, d'.exhaustion_pos_iff]

/-- There they agree. -/
theorem exhaustion_eq {x : P.carrier} (hx : 0 < d.exhaustion x) :
    d'.exhaustion x = d.exhaustion x := by
  obtain ⟨i, p, hp, rfl⟩ := (d.exhaustion_pos_iff x).1 hx
  rw [d.exhaustion_torusEnd i p hp, d'.exhaustion_torusEnd i p hp]

/-- The first two fields of the frames span one plane on the ends. -/
theorem coeff_two_frame {x : P.carrier} (hx : 0 < d.exhaustion x) {i : Fin 3} (hi : i ≠ 2) :
    d.isFrame.coeff 2 x (d'.frame i x) = 0 := by
  set D : TangentSpace (𝓡 3) x →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ) d.exhaustion x
  have hev : d'.exhaustion =ᶠ[𝓝 x] d.exhaustion :=
    eventually_of_mem ((isOpen_Ioi.preimage d.contMDiff_exhaustion.continuous).mem_nhds hx)
      fun z hz => d.exhaustion_eq d' hz
  have h0 : D (d'.frame i x) = 0 := by
    have h := d'.frameDeriv_exhaustion ((d.exhaustion_pos_iff_pos d' x).2 hx) i
    rw [Pi.single_eq_of_ne hi] at h
    refine Eq.trans ?_ h
    exact congrArg (fun L : TangentSpace (𝓡 3) x →L[ℝ] ℝ => L (d'.frame i x))
      hev.mfderiv_eq.symm
  have hk : ∀ k, D (d.frame k x) = (Pi.single 2 1 : Fin 3 → ℝ) k :=
    fun k => d.frameDeriv_exhaustion hx k
  have h1 := congrArg D (d.isFrame.coeff_sum_eq (d'.frame i) (mem_univ x))
  rw [h0, map_sum] at h1
  simp only [map_smul, hk, smul_eq_mul, Fin.sum_univ_three] at h1
  simpa using h1.symm

/-- Coordinates of an end are differentiable. -/
theorem mdifferentiableAt_endMap (i : Fin P.numEnds) {y : Fin 3 → ℝ} (hy : 0 < y 2) :
    MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (P.endMap i (d.endCoord i)) y := by
  by_contra h
  have h2 := d.mfderiv_endMap i y hy 2
  rw [mfderiv_zero_of_not_mdifferentiableAt h, flatField_two] at h2
  exact (d.isFrame.linearIndependent (mem_univ _)).ne_zero 2 h2.symm

/-- **The end fields in one frame.**  On each end the first turned field of the second datum is a
constant combination of the first two of the first. -/
theorem exists_coeff_flatField_eq (i : Fin P.numEnds) :
    ∃ c₀ c₁ : ℝ, ∀ y : Fin 3 → ℝ, 0 < y 2 → ∀ k,
      d.isFrame.coeff k (P.endMap i (d'.endCoord i) y)
          (flatField d'.isFrame d'.endField 0 (P.endMap i (d'.endCoord i) y)) =
        c₀ * axisTurn (direction d.isFrame d.endField (P.endMap i (d'.endCoord i) y)) 0 k +
          c₁ * axisTurn (direction d.isFrame d.endField (P.endMap i (d'.endCoord i) y)) 1 k := by
  set L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    ((d'.endCoord i).trans (d.endCoord i).symm : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) with hL
  have hL2 : ∀ v, L v 2 = v 2 := fun v => by
    have h := d.endCoord_two i (L v)
    simp only [hL, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.apply_symm_apply, d'.endCoord_two i v] at h
    exact h.symm
  set c : Fin 3 → ℝ := L (Pi.single 0 1) with hc
  refine ⟨c 0, c 1, fun y hy k => ?_⟩
  have hy' : 0 < L y 2 := by rwa [hL2]
  have hmap : P.endMap i (d'.endCoord i) = P.endMap i (d.endCoord i) ∘ L := by
    funext z
    simp [endMap, hL]
  set x := P.endMap i (d'.endCoord i) y with hx
  have hxL : P.endMap i (d.endCoord i) (L y) = x := (congrFun hmap y).symm
  set D : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (P.endMap i (d.endCoord i)) (L y) with hD
  have h1 : flatField d'.isFrame d'.endField 0 x = D c := by
    rw [← d'.mfderiv_endMap i y hy 0, hmap,
      mfderiv_comp y (d.mdifferentiableAt_endMap i hy') L.differentiableAt.mdifferentiableAt,
      mfderiv_eq_fderiv, L.fderiv]
    rfl
  have h2 : D c = ∑ j, c j • flatField d.isFrame d.endField j x := by
    conv_lhs => rw [← Finset.univ_sum_single c]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (Pi.single j (c j) : Fin 3 → ℝ) = c j • Pi.single j 1 by simp [← Pi.single_smul],
      map_smul]
    exact congrArg (c j • ·) ((d.mfderiv_endMap i (L y) hy' j).trans (by rw [hxL]))
  have h3 : ∀ j, d.isFrame.coeff k x (flatField d.isFrame d.endField j x) =
      axisTurn (direction d.isFrame d.endField x) j k := by
    intro j
    simp only [flatField, map_sum, map_smul]
    rw [Finset.sum_eq_single k (fun l _ hl => by rw [d.isFrame.coeff_self (mem_univ x)]; simp [hl])
      (by simp), d.isFrame.coeff_self (mem_univ x)]
    simp
  rw [h1, h2, map_sum, Fin.sum_univ_three]
  simp only [map_smul, h3, smul_eq_mul]
  rw [show c 2 = 0 from (hL2 _).trans (by simp)]
  ring

/-- Outside a compact set which holds the compact core, the directions of fields of two data are
antipodal on an open set only. -/
theorem isOpen_setOf_antipodal {u u' : P.Field} (hu' : ∀ x, u' x ≠ 0) {K : Set P.carrier}
    (hK : IsCompact K) (hK0 : ∀ x ∉ K, 0 < d.exhaustion x)
    (h : ∀ x ∉ K, direction d.isFrame u x = direction d.isFrame d.endField x)
    (h' : ∀ x ∉ K, direction d'.isFrame u' x = direction d'.isFrame d'.endField x) :
    IsOpen {x | x ∉ K ∧ 1 + direction d.isFrame u x ⬝ᵥ direction d.isFrame u' x = 0} := by
  choose c₀ c₁ hc using d.exists_coeff_flatField_eq d'
  -- on an end the condition does not depend on the point
  have hkey : ∀ i y, 0 < y 2 → P.endMap i (d'.endCoord i) y ∉ K →
      (1 + direction d.isFrame u (P.endMap i (d'.endCoord i) y) ⬝ᵥ
          direction d.isFrame u' (P.endMap i (d'.endCoord i) y) = 0 ↔ c₀ i < 0 ∧ c₁ i = 0) := by
    intro i y hy hxK
    set x := P.endMap i (d'.endCoord i) y with hx
    set m := direction d.isFrame d.endField x
    obtain ⟨s, hs, hsx⟩ := exists_direction_eq_smul_sum d.isFrame d'.isFrame u' (hu' x)
    have hm2 : m 2 = 0 := d.direction_two x (hK0 x hxK)
    have hm1 : m 0 ^ 2 + m 1 ^ 2 = 1 := by
      have := d.isRotatedFlatRegion.sum_direction_sq x (hK0 x hxK)
      rw [Fin.sum_univ_three, show direction d.isFrame d.endField x 2 = 0 from hm2] at this
      simpa [m] using this
    have hm'2 : direction d'.isFrame d'.endField x 2 = 0 :=
      d'.direction_two x ((d.exhaustion_pos_iff_pos d' x).2 (hK0 x hxK))
    have hrow : ∀ l, axisTurn (direction d'.isFrame d'.endField x) 0 l =
        direction d'.isFrame d'.endField x l := fun l => by
      fin_cases l <;> simp [axisTurn, hm'2]
    have hv : ∀ k, direction d.isFrame u' x k =
        s * (c₀ i * axisTurn m 0 k + c₁ i * axisTurn m 1 k) := fun k => by
      rw [← hc i y hy k, hsx, h' x hxK]
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, flatField, map_sum, map_smul]
      congr 1
      exact Finset.sum_congr rfl fun l _ => by rw [hrow]
    have hunit := dotProduct_direction_self d.isFrame u' (hu' x)
    rw [h x hxK]
    simp only [dotProduct, Fin.sum_univ_three, hv] at hunit ⊢
    simp [axisTurn] at hunit ⊢
    have hunit' : s ^ 2 * (c₀ i ^ 2 + c₁ i ^ 2) = 1 := by
      linear_combination hunit - s ^ 2 * (c₀ i ^ 2 + c₁ i ^ 2) * hm1
    have hdot : m 0 * (s * (c₀ i * m 0 + -(c₁ i * m 1))) +
        m 1 * (s * (c₀ i * m 1 + c₁ i * m 0)) = s * c₀ i := by
      linear_combination s * c₀ i * hm1
    rw [hdot]
    constructor
    · intro h1
      refine ⟨by nlinarith, ?_⟩
      have h2 : s ^ 2 * c₁ i ^ 2 = 0 := by
        linear_combination hunit' - (s * c₀ i - 1) * h1
      simpa [hs.ne'] using h2
    · rintro ⟨h0, h1⟩
      rw [h1] at hunit'
      have h2 : (s * c₀ i - 1) * (1 + s * c₀ i) = 0 := by linear_combination hunit'
      refine (mul_eq_zero.1 h2).resolve_left (ne_of_lt ?_)
      nlinarith
  refine isOpen_iff_mem_nhds.2 fun x ⟨hxK, hx⟩ => ?_
  obtain ⟨i, y, hy, rfl⟩ := d'.exists_endMap_eq ((d.exhaustion_pos_iff_pos d' x).2 (hK0 x hxK))
  refine mem_of_superset ((((P.isOpenEmbedding_torusEnd i).isOpenMap _
    (isOpen_lt continuous_const continuous_snd)).inter hK.isClosed.isOpen_compl).mem_nhds
    ⟨⟨torusCover (d'.endCoord i y), show 0 < d'.endCoord i y 2 by rwa [d'.endCoord_two], rfl⟩,
      hxK⟩) ?_
  rintro _ ⟨⟨p, hp, rfl⟩, hzK⟩
  obtain ⟨v, rfl⟩ := surjective_torusCover p
  have hz : P.endMap i (d'.endCoord i) ((d'.endCoord i).symm v) =
      P.torusEnd i (torusCover v) := by simp [endMap, endCollar]
  have hv2 : 0 < (d'.endCoord i).symm v 2 := by
    have h := d'.endCoord_two i ((d'.endCoord i).symm v)
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    rw [← h]
    exact hp
  refine ⟨hzK, ?_⟩
  rw [← hz] at hzK ⊢
  exact (hkey i _ hv2 hzK).2 ((hkey i y hy hxK).1 hx)

/-- A compact set outside which a field of the datum has the direction of the ends. -/
theorem exists_compact_direction {u : P.Field} (hu : IsEndField d.isFrame d.endField u) :
    ∃ K, IsCompact K ∧ ∀ x ∉ K, 0 < d.exhaustion x ∧
      direction d.isFrame u x = direction d.isFrame d.endField x := by
  obtain ⟨K, hK, hd⟩ := hu.exists_compact
  exact ⟨K ∪ {x | d.exhaustion x ≤ 0}, hK.union (d.isCompact_le 0), fun x hx =>
    ⟨not_le.1 fun h => hx (Or.inr h), hd x fun h => hx (Or.inl h)⟩⟩

/-- **Twice the degree of a field is an integer.** -/
theorem exists_int_two_mul_degree {u : P.Field} (hu : IsEndField d.isFrame d.endField u)
    {θ : P.carrier → ℂ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ x, ‖θ x‖ = 1) :
    ∃ k : ℤ, 2 * IsTuraevClass.degree P.orientation d.isFrame θ u = k := by
  obtain ⟨K, hK, hKd⟩ := d.exists_compact_direction hu
  exact Cylinder.exists_int_two_mul_degree P.orientation d.isFrame d.orientation_eq hθ hθ1
    hu.contMDiff hu.ne_zero hK fun x hx => by
      rw [(hKd x hx).2]
      exact d.direction_two x (hKd x hx).1

/-- **Parity.**  The degrees of fields of two data against one map to the circle differ by an
integer. -/
theorem exists_int_degree_sub_degree {u u' : P.Field} (hu : IsEndField d.isFrame d.endField u)
    (hu' : IsEndField d'.isFrame d'.endField u') {θ : P.carrier → ℂ}
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ x, ‖θ x‖ = 1) :
    ∃ k : ℤ, IsTuraevClass.degree P.orientation d.isFrame θ u -
      IsTuraevClass.degree P.orientation d'.isFrame θ u' = k := by
  obtain ⟨K, hK, hKd⟩ := d.exists_compact_direction hu
  obtain ⟨K', hK', hKd'⟩ := d'.exists_compact_direction hu'
  have hl : ∀ x ∉ K ∪ K', 0 < d.exhaustion x ∧
      direction d.isFrame u x = direction d.isFrame d.endField x :=
    fun x hx => hKd x fun h => hx (Or.inl h)
  have hr : ∀ x ∉ K ∪ K', 0 < d'.exhaustion x ∧
      direction d'.isFrame u' x = direction d'.isFrame d'.endField x :=
    fun x hx => hKd' x fun h => hx (Or.inr h)
  exact Cylinder.exists_int_degree_sub_degree P.orientation d.isFrame d.orientation_eq d'.isFrame
    d'.orientation_eq hθ hθ1 hu.contMDiff hu.ne_zero hu'.contMDiff hu'.ne_zero (hK.union hK')
    (fun x hx => by rw [(hl x hx).2]; exact d.direction_two x (hl x hx).1)
    (fun x hx => by rw [(hr x hx).2]; exact d'.direction_two x (hr x hx).1)
    (fun x hx => d.coeff_two_frame d' (hl x hx).1 (by decide))
    (fun x hx => d.coeff_two_frame d' (hl x hx).1 (by decide))
    (d.isOpen_setOf_antipodal d' hu'.ne_zero (hK.union hK') (fun x hx => (hl x hx).1)
      (fun x hx => (hl x hx).2) fun x hx => (hr x hx).2)

end Data

end SeibergWitten.TorsionSide.TorusManifold

end
