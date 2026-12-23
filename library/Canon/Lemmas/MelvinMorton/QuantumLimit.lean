/-
The Alexander–Conway power series by its two relations, and as a limit of quantum invariants.
-/
import Canon.Lemmas.Checks.Knot.ConwayOfClosure
import Canon.Lemmas.MelvinMorton.AlexanderConway

/-!
# The Alexander–Conway power series and the invariants of `sl_N`

Chmutov, Duzhin and Mostovoy define the Alexander–Conway power series `A` of a link in two ways.  It
is the limit for `N → 0` of `θ_N / N`, where `θ_N` is the invariant of links from the standard
representation of `sl_N` at `q = e^h`, whose skein relation and whose value on the unknot make sense
for every real `N`.  And it is determined by the relations
`A(L₊) - A(L₋) = (e^{h/2} - e^{-h/2}) A(L₀)` and `A(unknot) = h / (e^{h/2} - e^{-h/2})`.  Both ways
lead to `MelvinMorton.alexanderConwaySeries` on the closures of braids, which are all links.

## Main definitions

* `MelvinMorton.IsSkeinInvariant a z u F`: an isotopy invariant `F` of links with the relations
  `a F(L₊) - a⁻¹ F(L₋) = z F(L₀)` and `F(unknot) = u`.
* `MelvinMorton.IsSlInvariant`: the relations of the invariant of `sl_N`, for a real number `N`.

## Main results

* `MelvinMorton.existsUnique_isSkeinInvariant`,
  `MelvinMorton.IsSkeinInvariant.apply_eq_alexanderConwaySeries`: the two relations of `A`.
* `MelvinMorton.existsUnique_isSlInvariant`, `MelvinMorton.tendsto_slInvariant_div`: the limit.
-/

noncomputable section

open scoped Manifold Topology

open Diagram PowerSeries Filter LinkPoly

namespace MelvinMorton

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The oriented links of `ℝ³` with `n + 1` components. -/
private abbrev SpaceLink (n : ℕ) : Type := Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)

/-- An isotopy invariant `F` of the oriented links of `ℝ³` with at least one component, with the
value `u` on the unknot, that satisfies the skein relation `a F(L₊) - a⁻¹ F(L₋) = z F(L₀)`: the
three links have diagrams that are the same outside one crossing, which is positive, negative and
smoothed. -/
structure IsSkeinInvariant (a : Rˣ) (z u : R)
    (F : (n : ℕ) → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1) → R) : Prop where
  /-- Isotopic links have the same value. -/
  isotopic : ∀ n L L', L.IsotopicB L' → F n L = F n L'
  /-- The value on the unknot. -/
  unknot : F 0 Knot.unknot = u
  /-- The skein relation. -/
  skein : ∀ (n m : ℕ) (Lp Lm : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1))
    (L0 : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1)) (P M Z : Σ D : PD, D.Orientation),
    PD.IsSkeinTriple P M Z → P.1.IsDiagramOf P.2 Lp → M.1.IsDiagramOf M.2 Lm →
      Z.1.IsDiagramOf Z.2 L0 → a * F n Lp - (a⁻¹ : Rˣ) * F n Lm = z * F m L0

/-- The relations determine the invariant. -/
theorem IsSkeinInvariant.eq {a : Rˣ} {z u : R} (hz : IsLeftRegular z) {F G : ∀ n, SpaceLink n → R}
    (h : IsSkeinInvariant a z u F) (h' : IsSkeinInvariant a z u G) : F = G :=
  funext fun n => funext fun L => Knot.skein_unique a.isUnit (a⁻¹).isUnit hz h.isotopic h'.isotopic
    h.skein h'.skein (h.unknot.trans h'.unknot.symm) n L

/-- A ring homomorphism keeps the relations. -/
theorem IsSkeinInvariant.map (f : R →+* S) {a : Rˣ} {z u : R} {F : ∀ n, SpaceLink n → R}
    (h : IsSkeinInvariant a z u F) :
    IsSkeinInvariant (Units.map (f : R →* S) a) (f z) (f u) fun n L => f (F n L) where
  isotopic n L L' hL := congrArg f (h.isotopic n L L' hL)
  unknot := congrArg f h.unknot
  skein n m Lp Lm L0 P M Z t hP hM hZ := by
    simpa only [map_sub, map_mul, ← map_inv, Units.coe_map, MonoidHom.coe_coe] using
      congrArg f (h.skein n m Lp Lm L0 P M Z t hP hM hZ)

/-- Multiples of an invariant with a skein relation. -/
theorem IsSkeinInvariant.const_mul (c : R) {a : Rˣ} {z u : R} {F : ∀ n, SpaceLink n → R}
    (h : IsSkeinInvariant a z u F) : IsSkeinInvariant a z (c * u) fun n L => c * F n L where
  isotopic n L L' hL := congrArg (c * ·) (h.isotopic n L L' hL)
  unknot := congrArg (c * ·) h.unknot
  skein n m Lp Lm L0 P M Z t hP hM hZ := by
    linear_combination c * h.skein n m Lp Lm L0 P M Z t hP hM hZ

/-- Invariants with a given skein relation exist if `z` divides `a - a⁻¹`. -/
theorem exists_isSkeinInvariant (a : Rˣ) (z u δ : R) (hδ : z * δ = a - (a⁻¹ : Rˣ)) :
    ∃ F, IsSkeinInvariant a z u F := by
  obtain ⟨P, hP⟩ := exists_isHomflyPT a z δ hδ
  choose D o hD using fun (n : ℕ) (L : SpaceLink n) => PD.exists_isDiagramOf_link L
  have key (n) (L : SpaceLink n) (D' : PD) (o' : D'.Orientation) (h : D'.IsDiagramOf o' L) :
      P ⟨D n L, o n L⟩ = P ⟨D', o'⟩ := hP.eq_of_planarChain ((hD n L).planarChain h)
  suffices h : IsSkeinInvariant a z 1 fun n L => P ⟨D n L, o n L⟩ from
    ⟨_, by simpa using h.const_mul u⟩
  refine ⟨fun n L L' h => (key n L' _ _ ((hD n L).of_isotopic h)).symm, ?_, ?_⟩
  · obtain ⟨D', o', h, h0⟩ := KhovanovRozansky.exists_isDiagramOf_unknot
    exact (key 0 _ D' o' h).trans (hP.unknot ⟨D', o'⟩ h0
      (KhovanovRozansky.loops_eq_of_isDiagramOf_of_numCrossings_eq_zero h h0))
  · intro n m Lp Lm L0 P' M Z h hP' hM hZ
    simp only [key n Lp _ _ hP', key n Lm _ _ hM, key m L0 _ _ hZ]
    exact hP.skein P' M Z P'.1.planar.out h

/-! ### The two relations -/

theorem isLeftRegular_expHalfSub : IsLeftRegular expHalfSub := by
  refine (IsRegular.of_ne_zero fun h => ?_).left
  have h1 := congrArg (PowerSeries.coeff 1) (X_mul_expHalfSubDivX.trans h)
  rw [← zero_add 1, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_expHalfSubDivX, map_zero] at h1
  exact one_ne_zero h1

/-- **The two relations of the Alexander–Conway power series.**  Exactly one isotopy invariant `A`
of oriented links satisfies `A(L₊) - A(L₋) = (e^{h/2} - e^{-h/2}) A(L₀)` and is
`h / (e^{h/2} - e^{-h/2})` on the unknot. -/
theorem existsUnique_isSkeinInvariant :
    ∃! A, IsSkeinInvariant 1 expHalfSub hDivExpHalfSub A := by
  obtain ⟨A, hA⟩ := exists_isSkeinInvariant 1 expHalfSub hDivExpHalfSub 0 (by simp)
  exact ⟨A, hA, fun B hB => hB.eq isLeftRegular_expHalfSub hA⟩

/-- The invariant with the two relations is the Alexander–Conway power series. -/
theorem IsSkeinInvariant.apply_eq_alexanderConwaySeries
    {A : (n : ℕ) → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1) → PowerSeries ℚ}
    (hA : IsSkeinInvariant 1 expHalfSub hDivExpHalfSub A) {m : ℕ} [NeZero m]
    {β : Braid.BraidGroup m} {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)}
    (h : Braid.IsClosure β L) : A n L = alexanderConwaySeries β := by
  obtain ⟨C, hC, -⟩ := Checks.ConwayOfClosure.existsUnique_isConway
  have h1 : IsSkeinInvariant 1 Polynomial.X 1 C := ⟨hC.isotopic, hC.unknot, by simpa using hC.skein⟩
  have h2 := (h1.map (Polynomial.eval₂RingHom (Int.castRingHom (PowerSeries ℚ))
    expHalfSub)).const_mul hDivExpHalfSub
  rw [map_one, map_one, mul_one, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] at h2
  rw [hA.eq isLeftRegular_expHalfSub h2]
  exact congrArg _ (congrArg _ (hC.apply_eq h))

/-! ### The limit -/

/-- The series `e^{c h}` as a unit. -/
def expAt [Algebra ℚ R] (c : R) : (PowerSeries R)ˣ where
  val := rescale c (exp R)
  inv := rescale (-c) (exp R)
  val_inv := by rw [exp_mul_exp_eq_exp_add, add_neg_cancel, rescale_zero_apply]; simp
  inv_val := by rw [exp_mul_exp_eq_exp_add, neg_add_cancel, rescale_zero_apply]; simp

/-- **The invariant of links from the standard representation of `sl_N`** at `q = e^h`, for a real
number `N`: an isotopy invariant `θ` of oriented links with the skein relation
`e^{N h / 2} θ(L₊) - e^{-N h / 2} θ(L₋) = (e^{h/2} - e^{-h/2}) θ(L₀)` and the value `u` on the
unknot, where `(e^{h/2} - e^{-h/2}) u = e^{N h / 2} - e^{-N h / 2}`. -/
def IsSlInvariant (N : ℝ)
    (θ : (n : ℕ) → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1) → PowerSeries ℝ) : Prop :=
  ∃ u, PowerSeries.map (algebraMap ℚ ℝ) expHalfSub * u = expAt (N / 2) - (expAt (N / 2))⁻¹.val ∧
    IsSkeinInvariant (expAt (N / 2)) (PowerSeries.map (algebraMap ℚ ℝ) expHalfSub) u θ

/-- The series `(e^{ν h / 2} - e^{-ν h / 2}) / (ν h)` over the polynomials in `ν`. -/
private def sinhSeries : PowerSeries (Polynomial ℝ) :=
  PowerSeries.mk fun n => Polynomial.C (((1 / 2 : ℝ) ^ (n + 1) - (-(1 / 2)) ^ (n + 1)) *
    (1 / (n + 1).factorial)) * Polynomial.X ^ n

/-- The half of the variable `ν`. -/
private def half : Polynomial ℝ := Polynomial.C (1 / 2) * Polynomial.X

private theorem mul_sinhSeries :
    PowerSeries.C Polynomial.X * (X * sinhSeries) = (expAt half).val - (expAt half)⁻¹.val := by
  show _ = rescale half (exp (Polynomial ℝ)) - rescale (-half) (exp (Polynomial ℝ))
  ext1 n
  rw [map_sub, coeff_rescale, coeff_rescale, coeff_exp, coeff_C_mul]
  rcases n with _ | n
  · simp
  · rw [coeff_succ_X_mul, sinhSeries, coeff_mk, ← sub_mul, half, Polynomial.algebraMap_apply,
      ← neg_mul, ← Polynomial.C_neg, mul_pow, mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow]
    simp only [map_mul, map_sub, map_div₀, map_one, map_natCast]
    ring

/-- The value of a power series over the polynomials in `ν` at `ν = N`. -/
private abbrev atN (N : ℝ) : PowerSeries (Polynomial ℝ) →+* PowerSeries ℝ :=
  PowerSeries.map (Polynomial.evalRingHom N)

private theorem map_expAt (N : ℝ) :
    Units.map (atN N : PowerSeries (Polynomial ℝ) →* PowerSeries ℝ) (expAt half) =
      expAt (N / 2) := by
  ext1
  rw [Units.coe_map]
  show PowerSeries.map (Polynomial.evalRingHom N) (rescale half (exp (Polynomial ℝ))) =
    rescale (N / 2) (exp ℝ)
  ext n
  rw [coeff_map, coeff_rescale, coeff_rescale, coeff_exp, coeff_exp, half]
  simp [Polynomial.algebraMap_apply, div_eq_inv_mul]

private theorem atN_map (N : ℝ) (f : PowerSeries ℚ) :
    atN N (PowerSeries.map (algebraMap ℚ (Polynomial ℝ)) f) =
      PowerSeries.map (algebraMap ℚ ℝ) f := by
  ext n
  simp [Polynomial.algebraMap_apply]

private theorem isLeftRegular_map :
    IsLeftRegular (PowerSeries.map (algebraMap ℚ ℝ) expHalfSub) := by
  refine (IsRegular.of_ne_zero fun h => ?_).left
  exact isLeftRegular_expHalfSub.ne_zero
    (PowerSeries.map_injective _ (algebraMap ℚ ℝ).injective (h.trans (map_zero _).symm))

/-- Over the polynomials in `ν` there is an invariant whose multiple by `ν` has the relations. -/
private theorem exists_universal : ∃ (w : PowerSeries (Polynomial ℝ))
    (G : (n : ℕ) → SpaceLink n → PowerSeries (Polynomial ℝ)),
    PowerSeries.map (algebraMap ℚ (Polynomial ℝ)) expHalfSub * (PowerSeries.C Polynomial.X * w) =
        (expAt half).val - (expAt half)⁻¹.val ∧
      atN 0 w = PowerSeries.map (algebraMap ℚ ℝ) hDivExpHalfSub ∧
      IsSkeinInvariant (expAt half) (PowerSeries.map (algebraMap ℚ (Polynomial ℝ)) expHalfSub) w
        G := by
  set ι : PowerSeries ℚ →+* PowerSeries (Polynomial ℝ) := PowerSeries.map (algebraMap ℚ _)
  have h : ι expHalfSub * (PowerSeries.C Polynomial.X * (sinhSeries * ι hDivExpHalfSub)) =
      (expAt half).val - (expAt half)⁻¹.val := by
    have h1 : ι expHalfSubDivX * ι hDivExpHalfSub = 1 := by
      rw [← map_mul, expHalfSubDivX_mul_hDivExpHalfSub, map_one]
    have h2 : ι expHalfSub = X * ι expHalfSubDivX := by
      rw [← X_mul_expHalfSubDivX, map_mul, PowerSeries.map_X]
    rw [← mul_sinhSeries, h2]
    linear_combination X * PowerSeries.C Polynomial.X * sinhSeries * h1
  obtain ⟨G, hG⟩ := exists_isSkeinInvariant (expAt half) (ι expHalfSub)
    (sinhSeries * ι hDivExpHalfSub) _ h
  refine ⟨_, G, h, ?_, hG⟩
  have h3 : atN 0 sinhSeries = 1 := by
    ext n
    rw [coeff_map, sinhSeries, coeff_mk, coeff_one]
    rcases n with _ | n
    · norm_num
    · simp
  rw [map_mul, h3, one_mul, atN_map]

/-- The invariant of `sl_N` for the real number `N` as a value of a universal one. -/
private theorem isSlInvariant_universal {w : PowerSeries (Polynomial ℝ)}
    {G : (n : ℕ) → SpaceLink n → PowerSeries (Polynomial ℝ)}
    (hw : PowerSeries.map (algebraMap ℚ (Polynomial ℝ)) expHalfSub *
      (PowerSeries.C Polynomial.X * w) = (expAt half).val - (expAt half)⁻¹.val)
    (hG : IsSkeinInvariant (expAt half) (PowerSeries.map (algebraMap ℚ (Polynomial ℝ)) expHalfSub) w
      G) (N : ℝ) : IsSlInvariant N fun n L => PowerSeries.C N * atN N (G n L) := by
  have h := (hG.map (atN N)).const_mul (PowerSeries.C N)
  rw [map_expAt, atN_map] at h
  refine ⟨_, ?_, h⟩
  have h1 := congrArg (atN N) hw
  rw [map_mul, atN_map, map_mul, map_sub, PowerSeries.map_C, Polynomial.coe_evalRingHom,
    Polynomial.eval_X] at h1
  rw [h1, ← map_expAt N, ← map_inv]
  rfl

/-- The relations of the invariant of `sl_N` have exactly one solution for every real `N`. -/
theorem existsUnique_isSlInvariant (N : ℝ) : ∃! θ, IsSlInvariant N θ := by
  obtain ⟨w, G, hw, -, hG⟩ := exists_universal
  obtain ⟨u, hu, h⟩ := isSlInvariant_universal hw hG N
  refine ⟨_, ⟨u, hu, h⟩, ?_⟩
  rintro θ ⟨v, hv, hθ⟩
  obtain rfl : v = u := isLeftRegular_map (hv.trans hu.symm)
  exact hθ.eq isLeftRegular_map h

/-- **The Alexander–Conway power series is the limit of the invariants of `sl_N`.**  If `θ N` is the
invariant of `sl_N` at `q = e^h` for every real `N`, then the coefficients of `θ N / N` tend for
`N → 0` to those of the Alexander–Conway power series. -/
theorem tendsto_slInvariant_div
    {θ : ℝ → (n : ℕ) → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1) → PowerSeries ℝ}
    (hθ : ∀ N, IsSlInvariant N (θ N)) {m : ℕ} [NeZero m] {β : Braid.BraidGroup m} {n : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)} (h : Braid.IsClosure β L) (k : ℕ) :
    Tendsto (fun N => PowerSeries.coeff k (θ N n L) / N) (𝓝[≠] 0)
      (𝓝 ((PowerSeries.coeff k (alexanderConwaySeries β) : ℚ) : ℝ)) := by
  obtain ⟨w, G, hw, hw0, hG⟩ := exists_universal
  have h0 : ((PowerSeries.coeff k (alexanderConwaySeries β) : ℚ) : ℝ) =
      (PowerSeries.coeff k (G n L)).eval 0 := by
    obtain ⟨A, hA, -⟩ := existsUnique_isSkeinInvariant
    have h1 := hG.map (atN 0)
    have h2 := hA.map (PowerSeries.map (algebraMap ℚ ℝ))
    rw [map_expAt, atN_map, hw0, zero_div] at h1
    have h3 : (expAt (0 : ℝ) : (PowerSeries ℝ)ˣ) = 1 := by
      ext1
      show rescale (0 : ℝ) (exp ℝ) = 1
      rw [rescale_zero_apply]
      simp
    rw [map_one] at h2
    rw [h3] at h1
    have h4 := congrFun (congrFun (h1.eq isLeftRegular_map h2) n) L
    have h5 := congrArg (PowerSeries.coeff k) h4
    rw [coeff_map, coeff_map, hA.apply_eq_alexanderConwaySeries h] at h5
    exact h5.symm
  rw [h0]
  refine (((PowerSeries.coeff k (G n L)).continuous.tendsto 0).mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with N hN
  rw [(existsUnique_isSlInvariant N).unique (hθ N) (isSlInvariant_universal hw hG N), coeff_C_mul,
    mul_div_cancel_left₀ _ hN, coeff_map]
  rfl

end MelvinMorton
