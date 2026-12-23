import Canon.Lemmas.Lie.TrigonometricRMatrix.LoopCoordinates
import Canon.Lemmas.Lie.TrigonometricRMatrix.LoopTriple
import Canon.Lemmas.Lie.TrigonometricRMatrix.TripleCayley

/-!
# A normalised family and the family of its triple

Let the partner of each root vector of a label of the first set of a triple be the root vector of
its image, and let the other labels have no partner. Then on coordinates of nonnegative sum the
family is the one of the triple, by induction along the decompositions of roots into labels, and on
the other coordinates by the invariance of the form. So the two families differ by the degrees only.

## Main results

* `SharedLemmas.Trigonometric.isLoopPair_tripleStep`: the partners.
* `SharedLemmas.Trigonometric.exists_regrading`: the comparison of the families.
-/

noncomputable section

open Module LieModule TensorProduct LieAlgebra LieAlgebra.BelavinDrinfeld LieAlgebra.IsKilling

namespace SharedLemmas.Trigonometric

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra] {b : (rootSystem H).Base} {θ : H.root}
  (hθ : ∀ β : H.root, b.height β ≤ b.height θ)
  {N : ℕ} {V : ℤ → Submodule ℂ g} {F : ℤ → Module.End ℂ g} {deg : H.root → ℤ}
  {B : LinearMap.BilinForm ℂ g}
  {T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ)} {e : Dual ℂ H → g}
  {ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
    rootSubalgebra (extendedSimpleRoot b θ hθ) T.target}
  {E E' : Option b.support → g} {r₀ : H ⊗[ℂ] H}
  (he : IsNormalisedRootVectors B H e)
  (hEF : ∀ o, E o ∈ rootSpace H (extendedSimpleRoot b θ hθ o) ∧
    E' o ∈ rootSpace H (-extendedSimpleRoot b θ hθ o) ∧ B (E o) (E' o) = 1)
  (hϑ : IsTripleIsomorphism T E E' ϑ) (hs : B.IsSymm) (hinv : B.lieInvariant g)
  (hL : IsLevelFrame H N V F deg (startLevel b)) (hF : IsLoopCayley (killingForm ℂ g) N V F)
  (hpair : ∀ γ : T.source, IsLoopPair V F (labelDegree b θ N deg γ) (E γ) (E (T.map γ)))
  (hzero : ∀ o ∉ T.source, IsLoopPair V F (labelDegree b θ N deg o) (E o) 0)

include hθ he hEF hϑ hs hinv hL hF hpair hzero in
/-- The partner of a weight vector with coordinates of positive sum is its step. -/
theorem isLoopPair_tripleStep {c : Option b.support → ℤ} (hc : 0 < ∑ o, c o) {x : g}
    (hx : x ∈ rootSpace H (labelSum b θ c : H → ℂ)) :
    IsLoopPair V F (coordDegree b θ N deg c) x (tripleStep T e ϑ (∑ o, c o) x) := by
  classical
  induction hm : (∑ o, c o).toNat using Nat.strong_induction_on generalizing c x with
  | _ m ih =>
  subst hm
  rcases eq_or_ne x 0 with rfl | hx0
  · simpa using IsLoopPair.zero _
  have hM := extendedPeriod_cast (b := b) hθ
  have hh := one_le_height_highest hθ
  have hxV := hL.mem_coord hθ hF hx
  -- beyond the period the step vanishes
  have hbig : (extendedPeriod b θ : ℤ) ≤ ∑ o, c o → tripleStep T e ϑ (∑ o, c o) x = 0 := fun h ↦ by
    rw [tripleStep_eq_zero hθ (Finset.eq_empty_of_forall_notMem fun β hβ ↦ ?_),
      LinearMap.zero_apply]
    obtain ⟨-, -, -, -, -, -, h'⟩ := exists_coeff_of_mem_sourceRootsOfDegree hθ hβ
    omega
  by_cases h0 : labelSum b θ c = 0
  · obtain ⟨hsum, hg⟩ := coord_zero (deg := deg) (N := N) hθ h0
    have hpos : 0 < c none := pos_of_mul_pos_left (hsum ▸ hc) (by omega)
    have hN : 0 < (N : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hF.grading.ne_zero
    rw [hbig (by rw [hsum, hM]; exact le_mul_of_one_le_left (by omega) hpos)]
    refine ⟨by rwa [sub_zero], ?_⟩
    rw [sub_zero, hg hL.exists_eq]
    exact hL.map_cartan_of_pos hF (by simp) (mul_pos hN hpos)
      ⟨x, mem_cartan_of_labelSum_eq_zero hx h0⟩
  obtain ⟨β, hβ, hxβ⟩ := exists_root_of_mem hx hx0 h0
  obtain ⟨hsum, hdeg⟩ := coord_root (deg := deg) (N := N) hθ hβ
  rcases ((startLevel_le_iff hθ hβ).1.2 hc).lt_or_eq with hlt | heq
  · obtain ⟨c', hnone, hls, hs'⟩ := exists_labelCoeff (b := b) (θ := θ) β (c none - 1)
    have h1 : 0 < ∑ o, c' o := (startLevel_le_iff hθ hls).1.1 (by omega)
    rw [hbig (by rw [hsum, hM]; linarith), hdeg hL.exists_eq]
    exact hL.pair_zero_of_lt hF hlt hxβ
  have hsingle : ∀ o : Option b.support, labelSum b θ (Pi.single o 1) =
      extendedSimpleRoot b θ hθ o := fun o ↦ by simp [labelSum_def (hθ := hθ), Pi.single_apply]
  have hsum1 : ∀ o : Option b.support,
      ∑ p, (Pi.single o 1 : Option b.support → ℤ) p = 1 := fun o ↦ by simp [Pi.single_apply]
  have hE : ∀ o, E o ∈ rootSpace H (labelSum b θ (Pi.single o 1) : H → ℂ) := fun o ↦ by
    rw [hsingle]; exact (hEF o).1
  have hstep : ∀ o, IsLoopPair V F (labelDegree b θ N deg o) (E o) (tripleStep T e ϑ 1 (E o)) :=
    fun o ↦ by
      by_cases ho : o ∈ T.source
      · obtain ⟨_, h1, -⟩ := tripleStep_apply_sourced hθ he hEF hϑ hs hinv (fun p hp ↦
          Pi.single_eq_of_ne (by rintro rfl; exact hp ho) _) (hsum1 o) one_pos (hE o)
        obtain ⟨⟨_, h2⟩, -⟩ := hϑ.2.2.2 ⟨o, ho⟩
        rw [h1, h2]
        exact hpair ⟨o, ho⟩
      · rw [tripleStep_apply_of_ne_zero hθ he hinv (hsum1 o) ho (by simp) (hE o)]
        exact hzero o ho
  by_cases hlab : ∃ o, β = labelIndex b θ o
  · obtain ⟨o, rfl⟩ := hlab
    obtain rfl : c = Pi.single o 1 := labelCoeff_eq_of_none hθ
      (by rw [hβ, root_labelIndex, hsingle])
      (by rw [← heq, (startLevel_labelIndex (N := N) (deg := deg) hθ o).1])
    obtain ⟨a, rfl⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root _)
      (mem_rootSpace_labelIndex (hEF o).1) (rootVector_ne_zero hEF o) hxβ
    rw [coordDegree_single, hsum1, map_smul]
    exact (hstep o).smul a
  -- a root that is no label is the sum of a root and a label
  push Not at hlab
  obtain ⟨γ, l, hγ, hlev⟩ := exists_level_decomposition hθ hlab
  obtain ⟨c', hnone, hc', -⟩ := exists_labelCoeff (b := b) (θ := θ) γ (startLevel b γ)
  obtain rfl : c = c' + Pi.single l 1 := labelCoeff_eq_of_none hθ
    (by rw [hβ, hγ, labelSum_add, hc', root_labelIndex, hsingle])
    (by rw [← heq, hlev, Pi.add_apply, hnone, (startLevel_labelIndex (N := N) (deg := deg) hθ l).1])
  have hpos : 0 < ∑ o, c' o := (startLevel_le_iff hθ hc').1.1 hnone.ge
  have hadd : ∑ o, (c' + Pi.single l 1 : Option b.support → ℤ) o = ∑ o, c' o + 1 := by
    simp only [Pi.add_apply, Finset.sum_add_distrib, hsum1]
  obtain ⟨y, hy, z, hz, hyz⟩ := exists_lie_ne_zero_of_add (H.isNonZero_coe_root γ)
    (β := (labelIndex b θ l).1) (γ := β.1) (funext fun k ↦ LinearMap.congr_fun hγ k)
  obtain ⟨s, rfl⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root _)
    (mem_rootSpace_labelIndex (hEF l).1) (rootVector_ne_zero hEF l) hz
  have hy' : y ∈ rootSpace H (labelSum b θ c' : H → ℂ) := by rw [hc']; exact hy
  have hw := mem_rootSpace_labelSum_add hy' (hE l)
  rw [hβ] at hw
  obtain ⟨t, rfl⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root β) hw
    (fun h ↦ hyz (by rw [lie_smul, h, smul_zero])) hxβ
  have h := (ih _ (by omega) hpos hy' rfl).lie hF (hstep l)
  rw [← tripleStep_lie hθ he hEF hϑ hs hinv hpos one_pos (rootSpace_labelSum_le_heightPart hθ rfl
    hy') (rootSpace_labelSum_le_heightPart hθ (hsum1 l) (hE l)), ← coordDegree_single,
    ← coordDegree_add, ← hadd] at h
  rw [map_smul]
  exact h.smul t

variable (hB : B.Nondegenerate)
  (hD : ∀ γ : T.source, labelDegree b θ N deg (T.map γ) = labelDegree b θ N deg γ)
  (hr₀ : ∀ t : H, cartanOperator B r₀ (t : g) = t - F 0 t) {a : H}
  (ha : ∀ c : Option b.support → ℤ, labelSum b θ c a =
    ((∑ o, c o : ℤ) : ℂ) / extendedPeriod b θ - (coordDegree b θ N deg c : ℂ) / N)

include hθ he hEF hϑ hs hinv hL hF hpair hzero hB hD hr₀ ha in
/-- On coordinates of nonnegative sum the family is the one of the triple, and it commutes with an
element that measures the difference of the degrees. -/
theorem tripleOperator_apply_of_nonneg {c : Option b.support → ℤ} (hc : 0 ≤ ∑ o, c o) {x : g}
    (hx : x ∈ rootSpace H (labelSum b θ c : H → ℂ)) :
    tripleOperator T e ϑ r₀ (∑ o, c o) x = F (coordDegree b θ N deg c) x ∧
      ⁅(a : g), F (coordDegree b θ N deg c) x⁆ =
        labelSum b θ c a • F (coordDegree b θ N deg c) x := by
  rcases hc.eq_or_lt with h0 | hpos
  · rcases eq_or_ne x 0 with rfl | hx0
    · simp
    have hls : labelSum b θ c = 0 := by
      by_contra h1
      obtain ⟨β, hβ, -⟩ := exists_root_of_mem hx hx0 h1
      exact (startLevel_le_iff hθ hβ).2 h0.symm
    have hdeg : coordDegree b θ N deg c = 0 := by
      have h1 := coord_zero (deg := deg) (N := N) hθ hls
      have h2 := one_le_height_highest hθ
      rw [h1.2 hL.exists_eq, (mul_eq_zero.1 (h1.1.symm.trans h0.symm)).resolve_right (by omega),
        mul_zero]
    have hxH := mem_cartan_of_labelSum_eq_zero hx hls
    rw [hdeg, ← h0]
    refine ⟨?_, lie_eq_labelSum_smul (b := b) (θ := θ) (c := c) ?_ a⟩
    · simp only [tripleOperator, lt_irrefl, if_false]
      change x - cartanOperator B r₀ x = F 0 x
      rw [hr₀ ⟨x, hxH⟩, sub_sub_cancel]
    · rw [hls]
      change F 0 x ∈ rootSpace H (0 : H → ℂ)
      rw [rootSpace_zero_eq]
      exact hL.map_cartan hF ⟨x, hxH⟩
  -- the chain of a vector under the step
  suffices ∀ (k : ℕ) {c : Option b.support → ℤ} {x : g}, 0 < ∑ o, c o →
      x ∈ rootSpace H (labelSum b θ c : H → ℂ) → (tripleStep T e ϑ (∑ o, c o) ^ k) x = 0 →
      tripleOperator T e ϑ r₀ (∑ o, c o) x = F (coordDegree b θ N deg c) x ∧
        ⁅(a : g), F (coordDegree b θ N deg c) x⁆ =
          labelSum b θ c a • F (coordDegree b θ N deg c) x from
    this (finrank ℂ g) hpos hx (by
      rw [tripleStep_pow_finrank hθ he hEF hϑ hs hinv, LinearMap.zero_apply])
  intro k
  induction k with
  | zero =>
    rintro c x - - (rfl : x = 0)
    simp
  | succ k ih =>
    intro c x hc hx h0
    obtain ⟨d, hd, hdeg, hdx⟩ : ∃ d : Option b.support → ℤ, ∑ o, d o = ∑ o, c o ∧
        coordDegree b θ N deg d = coordDegree b θ N deg c ∧
        tripleStep T e ϑ (∑ o, c o) x ∈ rootSpace H (labelSum b θ d : H → ℂ) := by
      by_cases hsrc : ∀ o ∉ T.source, c o = 0
      · obtain ⟨_, -, h⟩ := tripleStep_apply_sourced hθ he hEF hϑ hs hinv hsrc rfl hc hx
        have h1 := T.sum_pushCoeff c (labelDegree b θ N deg)
        have h2 := T.sum_source hsrc (labelDegree b θ N deg)
        simp only [smul_eq_mul, hD] at h1 h2
        exact ⟨_, T.sum_pushCoeff_eq hsrc, h1.trans h2.symm, h⟩
      · push Not at hsrc
        obtain ⟨o, ho, hco⟩ := hsrc
        refine ⟨c, rfl, rfl, ?_⟩
        rw [tripleStep_apply_of_ne_zero hθ he hinv rfl ho hco hx]
        exact zero_mem _
    obtain ⟨h1, h2⟩ := ih (hd ▸ hc) hdx (by rwa [hd, ← Module.End.mul_apply, ← pow_succ])
    rw [ha, hd, hdeg, ← ha] at h2
    rw [hd, hdeg] at h1
    have h3 := (isLoopPair_tripleStep hθ he hEF hϑ hs hinv hL hF hpair hzero hc hx).2
    have h4 := IsTriplePair.operator_sub (r₀ := r₀) hθ he hEF hϑ hB hs hinv (x := x)
      ⟨fun _ ↦ rfl, fun h ↦ absurd hc h.not_gt, fun h ↦ absurd h hc.ne'⟩
    rw [map_sub, sub_eq_iff_eq_add] at h3 h4
    rw [h4, h3, h1, lie_add, h2, lie_eq_labelSum_smul hx, smul_add]
    exact ⟨rfl, rfl⟩

/-- Every weight has coordinates on the labels. -/
theorem exists_labelSum_eq_weight (χ : Weight ℂ H g) :
    ∃ c : Option b.support → ℤ, (labelSum b θ c : H → ℂ) = χ := by
  by_cases hχ : χ.IsZero
  · exact ⟨0, by rw [labelSum_zero, hχ.eq]; rfl⟩
  · obtain ⟨c, -, hc, -⟩ := exists_labelCoeff (b := b) (θ := θ)
      (⟨χ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hχ⟩⟩ : H.root) 0
    exact ⟨c, by rw [hc]; rfl⟩

include hθ hL in
/-- Coordinates of a weight move by multiples of the periods. -/
theorem exists_coord_add_period (c : Option b.support → ℤ) (k : ℤ) :
    ∃ d : Option b.support → ℤ, labelSum b θ d = labelSum b θ c ∧
      ∑ o, d o = ∑ o, c o + extendedPeriod b θ * k ∧
      coordDegree b θ N deg d = coordDegree b θ N deg c + N * k := by
  let z : Option b.support → ℤ := fun o ↦ o.elim k fun j ↦ k * rootCoef b θ j
  have hz : labelSum b θ z = 0 := by
    rw [labelSum_eq, root_eq_sum_simpleRoot (b := b) θ]
    simp [z, mul_smul, ← Finset.smul_sum]
  obtain ⟨h1, h2⟩ := coord_zero (deg := deg) (N := N) hθ hz
  refine ⟨c + z, by rw [labelSum_add, hz, add_zero], ?_, ?_⟩
  · simp only [Pi.add_apply, Finset.sum_add_distrib, h1, extendedPeriod_cast hθ, z,
      Option.elim_none, mul_comm]
  · rw [coordDegree_add, h2 hL.exists_eq]
    rfl

include hθ he hEF hϑ hs hinv hL hF hpair hzero hB hD hr₀ ha in
/-- The family is the one of the triple, and it commutes with an element that measures the
difference of the degrees. -/
theorem tripleOperator_apply (hT : IsCompatibleCartanPart T r₀) {c : Option b.support → ℤ} {x : g}
    (hx : x ∈ rootSpace H (labelSum b θ c : H → ℂ)) :
    tripleOperator T e ϑ r₀ (∑ o, c o) x = F (coordDegree b θ N deg c) x ∧
      ⁅(a : g), F (coordDegree b θ N deg c) x⁆ =
        labelSum b θ c a • F (coordDegree b θ N deg c) x := by
  have hpos := fun {d : Option b.support → ℤ} (hd : 0 ≤ ∑ o, d o) {z : g} hz ↦
    tripleOperator_apply_of_nonneg hθ he hEF hϑ hs hinv hL hF hpair hzero hB hD hr₀ ha hd
      (x := z) hz
  rcases le_or_gt 0 (∑ o, c o) with hc | hc
  · exact hpos hc hx
  obtain ⟨q, hq, hBκ⟩ := IsSimple.exists_eq_mul_killingForm hB hinv
  have hF' : IsLoopCayley B N V F := by
    rw [show B = q • killingForm ℂ g from LinearMap.ext₂ fun x y ↦ by simpa using hBκ x y]
    exact hF.smul q
  have hG := isLoopCayley_tripleOperator hθ he hEF hϑ hB hs hinv hT
  set m := ∑ o, c o with hm
  set n := coordDegree b θ N deg c with hn
  have hxV : x ∈ V n := hL.mem_coord hθ hF hx
  have hxW := rootSpace_labelSum_le_heightPart hθ hm.symm hx
  have hxa := lie_eq_labelSum_smul hx a
  have horth : ∀ {u v : g} {s t : ℂ}, ⁅(a : g), u⁆ = s • u → ⁅(a : g), v⁆ = t • v → s + t ≠ 0 →
      B u v = 0 := fun {u v s t} hu hv h ↦ by
    have h1 := hinv a u v
    rw [hu, hv, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      eq_neg_iff_add_eq_zero, ← add_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left h
  have hM : (extendedPeriod b θ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hF.grading.ne_zero
  have hval : ∀ d : Option b.support → ℤ, labelSum b θ c a + labelSum b θ d a =
      ((m + ∑ o, d o : ℤ) : ℂ) / extendedPeriod b θ - ((n + coordDegree b θ N deg d : ℤ) : ℂ) / N :=
    fun d ↦ by
      rw [ha, ha, ← hm, ← hn, Int.cast_add, Int.cast_add]
      ring
  -- the products with the weight vectors
  have key : ∀ {d : Option b.support → ℤ} {z : g}, z ∈ rootSpace H (labelSum b θ d : H → ℂ) →
      (labelSum b θ c a + labelSum b θ d a ≠ 0 → B (F n x) z = 0) ∧
        B (tripleOperator T e ϑ r₀ m x) z = B (F n x) z := by
    intro d z hz
    have hshift : ∀ k, ∃ d' : Option b.support → ℤ, z ∈ rootSpace H (labelSum b θ d' : H → ℂ) ∧
        labelSum b θ d' = labelSum b θ d ∧ ∑ o, d' o = ∑ o, d o + extendedPeriod b θ * k ∧
        coordDegree b θ N deg d' = coordDegree b θ N deg d + N * k := fun k ↦ by
      obtain ⟨d', h1, h2⟩ := exists_coord_add_period hθ hL d k
      exact ⟨d', h1 ▸ hz, h1, h2⟩
    have h1 : labelSum b θ c a + labelSum b θ d a ≠ 0 → B (F n x) z = 0 := fun hne ↦ by
      by_cases hd : (N : ℤ) ∣ n + coordDegree b θ N deg d
      · obtain ⟨k, hk⟩ := hd
        obtain ⟨d', hz', hls, -, hdeg⟩ := hshift (-k)
        replace hdeg : coordDegree b θ N deg d' = -n := by rw [hdeg]; linarith
        rcases le_or_gt 0 (∑ o, d' o) with h | h
        · have h2 := hF'.form_map hxV (hdeg ▸ hL.mem_coord hθ hF hz')
          rw [← hdeg, horth hxa (hpos h hz').2 (hls ▸ hne),
            horth hxa (lie_eq_labelSum_smul hz' a) (hls ▸ hne), add_zero] at h2
          exact h2
        · rw [hBκ, hF.form_eq_zero_of_add_ne_one (a := 0) (b := 0) (by simp)
            (hF.map_mem_eigen (hL.mem_zero_of_sum_neg hθ hF hx hc))
            (hdeg ▸ hL.mem_zero_of_sum_neg hθ hF hz' h), mul_zero]
      · exact hF'.grading.form_eq_zero hd (hF'.map_mem hxV) (hL.mem_coord hθ hF hz)
    refine ⟨h1, ?_⟩
    by_cases hd : (extendedPeriod b θ : ℤ) ∣ m + ∑ o, d o
    · obtain ⟨k, hk⟩ := hd
      obtain ⟨d', hz', hls, hsum, -⟩ := hshift (-k)
      replace hsum : ∑ o, d' o = -m := by rw [hsum]; linarith
      obtain ⟨h2, h3⟩ := hpos (by omega) hz'
      have h4 := hG.form_map hxW (hsum ▸ rootSpace_labelSum_le_heightPart hθ rfl hz')
      rw [← hsum, h2] at h4
      by_cases hdeg : coordDegree b θ N deg d' = -n
      · have h5 := hF'.form_map hxV (hdeg ▸ hL.mem_coord hθ hF hz')
        rw [← hdeg] at h5
        exact add_right_cancel (h4.trans h5.symm)
      · have hne : labelSum b θ c a + labelSum b θ d' a ≠ 0 := by
          rw [hval, hsum, add_neg_cancel, Int.cast_zero, zero_div, zero_sub, neg_ne_zero]
          exact div_ne_zero (Int.cast_ne_zero.2 (by omega)) hN
        rw [horth hxa h3 hne, horth hxa (lie_eq_labelSum_smul hz' a) hne, add_zero] at h4
        rw [h4, h1 (hls ▸ hne)]
    · rw [hG.grading.form_eq_zero hd (hG.map_mem hxW) (rootSpace_labelSum_le_heightPart hθ rfl hz)]
      by_contra h0
      have h2 := hval d
      obtain ⟨k, hk⟩ : (N : ℤ) ∣ n + coordDegree b θ N deg d := by_contra fun h ↦ h0
        (hF'.grading.form_eq_zero h (hF'.map_mem hxV) (hL.mem_coord hθ hF hz)).symm
      rw [not_ne_iff.1 fun h ↦ h0 (h1 h).symm, hk, Int.cast_mul, Int.cast_natCast,
        mul_div_cancel_left₀ _ hN, eq_comm, sub_eq_zero, div_eq_iff hM] at h2
      exact hd ⟨k, by rw [mul_comm]; exact_mod_cast h2⟩
  -- weight vectors span
  have hext : ∀ w, (∀ {d : Option b.support → ℤ} {z : g},
      z ∈ rootSpace H (labelSum b θ d : H → ℂ) → B w z = 0) → w = 0 := fun w h ↦ hB.1 w fun z ↦ by
    have hz : z ∈ ⨆ χ : Weight ℂ H g, (rootSpace H χ).toSubmodule := by
      rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top']; trivial
    induction hz using Submodule.iSup_induction' with
    | zero => exact map_zero _
    | add u v _ _ hu hv => rw [map_add, hu, hv, add_zero]
    | mem χ z hz =>
      obtain ⟨d, hd⟩ := exists_labelSum_eq_weight (b := b) (θ := θ) χ
      exact h (d := d) (hd ▸ hz)
  refine ⟨sub_eq_zero.1 (hext _ fun hz ↦ ?_), sub_eq_zero.1 (hext _ fun {d z} hz ↦ ?_)⟩
  · rw [map_sub, LinearMap.sub_apply, (key hz).2, sub_self]
  rw [map_sub, LinearMap.sub_apply, hinv a, lie_eq_labelSum_smul hz a, map_smul, map_smul,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← neg_add', ← add_mul, neg_eq_zero, mul_eq_zero,
    add_comm]
  exact or_iff_not_imp_left.2 (key hz).1

omit ha in
include hθ he hEF hϑ hs hinv hL hF hpair hzero hB hD hr₀ in
/-- On the weight vectors the family and the one of the triple differ by the degrees only, and an
element of the Cartan subalgebra measures the difference. -/
theorem exists_regrading (hT : IsCompatibleCartanPart T r₀) : ∃ a : g, ∀ (χ : Weight ℂ H g),
    ∀ x ∈ rootSpace H χ, ∃ n m : ℤ, x ∈ V n ∧ x ∈ heightPart b (extendedPeriod b θ) m ∧
      ⁅a, x⁆ = ((m : ℂ) / extendedPeriod b θ - n / N) • x ∧ ∀ k : ℤ,
        tripleOperator T e ϑ r₀ (m + extendedPeriod b θ * k) x = F (n + N * k) x ∧
          ⁅a, F (n + N * k) x⁆ = ((m : ℂ) / extendedPeriod b θ - n / N) • F (n + N * k) x := by
  obtain ⟨a, ha⟩ := hL.exists_regrading_element hθ hF.grading.ne_zero
  refine ⟨a, fun χ x hx ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_labelSum_eq_weight (b := b) (θ := θ) χ
  rw [← hc] at hx
  refine ⟨_, _, hL.mem_coord hθ hF hx, rootSpace_labelSum_le_heightPart hθ rfl hx, ?_, fun k ↦ ?_⟩
  · rw [← ha, lie_eq_labelSum_smul hx a]
  · obtain ⟨d, hls, hsum, hdeg⟩ := exists_coord_add_period hθ hL c k
    rw [← ha, ← hsum, ← hdeg, ← hls]
    exact tripleOperator_apply hθ he hEF hϑ hs hinv hL hF hpair hzero hB hD hr₀ ha hT (hls ▸ hx)

end SharedLemmas.Trigonometric

end
