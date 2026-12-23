/-
The projective connection of plumbed curves as a series in the parameter.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.FormsBand
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.FormsRecursion
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.Lift
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.PathBounds
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.SecondKindBound
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Connection

/-!
# The connection of plumbed curves

The normalised forms of the second kind of a plumbed curve are the sums of the series across the
node of those of the curve, so the series of its normalised projective connection is a series in
the parameter, with bounds which depend on a disc radius of the curve alone; along a smooth path
of curves with fixed points they are uniform.

## Main definitions

* `FarTopology.ConformalBlocks.connectionOfForms`: the series of expansions of forms.

## Main results

* `FarTopology.ConformalBlocks.exists_connectionSeries`: the series for one curve.
* `FarTopology.ConformalBlocks.eventually_exists_connectionSeries`: along a path.
-/

noncomputable section

open BordismB BordismB.MarkedSurface CFT Filter Metric Set AlgebraicTopology
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks

/-- The series `6 ∑ (n + 1) (a n)` shifted by `n`, whose value at the normalised forms is the
projective connection. -/
def connectionOfForms (a : ℕ → LaurentSeries ℂ) : LaurentSeries ℂ :=
  HahnSeries.ofSuppBddBelow
    (fun k : ℤ => if k < 0 then 0 else
      6 * ∑ n ∈ Finset.range (k.toNat + 1), (n + 1 : ℂ) * (a n).coeff (k - n))
    ⟨0, fun _ hk => le_of_not_gt fun hlt => hk (if_pos hlt)⟩

/-- The coefficients of the series of forms. -/
theorem coeff_connectionOfForms (a : ℕ → LaurentSeries ℂ) (k : ℤ) :
    (connectionOfForms a).coeff k = if k < 0 then 0 else
      6 * ∑ n ∈ Finset.range (k.toNat + 1), (n + 1 : ℂ) * (a n).coeff (k - n) :=
  rfl

/-- The series grows geometrically when the diagonal coefficients do. -/
theorem norm_coeff_connectionOfForms_le {a : ℕ → LaurentSeries ℂ} {A X : ℝ} (hA : 0 ≤ A)
    (hX : 0 ≤ X) (h : ∀ n k : ℕ, n ≤ k → ‖(a n).coeff ((k : ℤ) - n)‖ ≤ A * X ^ k) (j : ℤ) :
    ‖(connectionOfForms a).coeff j‖ ≤ 6 * A * (4 * X) ^ j.natAbs := by
  rw [coeff_connectionOfForms]
  split_ifs with hj
  · rw [norm_zero]
    positivity
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hj)
  rw [Int.natAbs_natCast, Int.toNat_natCast, norm_mul, Complex.norm_ofNat, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (norm_sum_le_of_le _ fun n hn => ?_ : _ ≤ ∑ _n ∈ Finset.range (k + 1),
    ((k : ℝ) + 1) * (A * X ^ k)).trans ?_
  · have hnk : n ≤ k := by have := Finset.mem_range.1 hn; omega
    rw [norm_mul]
    refine mul_le_mul ?_ (h n k hnk) (norm_nonneg _) (by positivity)
    rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    push_cast
    exact_mod_cast Nat.add_le_add_right hnk 1
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow, Nat.cast_add_one,
      ← mul_assoc, show A * (4 ^ k * X ^ k) = 4 ^ k * (A * X ^ k) by ring]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h2 : (k : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    calc ((k : ℝ) + 1) * ((k : ℝ) + 1) ≤ 2 ^ k * 2 ^ k :=
          mul_le_mul h2 h2 (by positivity) (by positivity)
      _ = 4 ^ k := by rw [← mul_pow]; norm_num

/-- The forms of the second kind bounded by a disc radius are forms with one pole. -/
theorem exists_isPoleBasis {r : ℝ} (hr : 0 < r) :
    ∃ M R : ℝ, 0 ≤ M ∧ 1 ≤ R ∧ ∀ {S : MarkedSurface} {m : ℕ} (c : PointedCurve S m),
      IsDiscRadius c.insertion r →
      letI := c.complexStructure.chartedSpace
      letI := c.complexStructure.isRiemannSurface
      letI P : InsertionData S.surface.carrier (PointIndex S m) := c.insertion
      ∃ (η : PointIndex S m → ℕ → CovectorField S.surface.carrier)
        (a : PointIndex S m → ℕ → PointIndex S m → LaurentSeries ℂ),
        IsPoleBasis S.lagrangian P r M R η a ∧
        ∀ i n, IsNormalisedSecondKind S.surface S.lagrangian (c.point i) (c.insertion.coord i) n
          (η i n) (a i n i) := by
  obtain ⟨M, R, hM, hR, h⟩ := exists_secondKind_bound hr
  refine ⟨M, R, hM, hR, fun {S m} c hc => ?_⟩
  let := c.complexStructure.chartedSpace
  have := c.complexStructure.isRiemannSurface
  have hC := c.complexStructure.hasRegularCharts
  set P : InsertionData S.surface.carrier (PointIndex S m) := c.insertion
  obtain ⟨η, a, hη, ha, hgrow, hbound⟩ := h c hc
  have hsub : ∀ i, (range P.point)ᶜ ⊆ ({c.point i}ᶜ : Set S.surface.carrier) := fun i =>
    compl_subset_compl.2 (singleton_subset_iff.2 ⟨i, rfl⟩)
  refine ⟨η, a, ⟨hc, hM, hR, fun i n => (hη i n).1.mono (hsub i),
    fun i n b hb γ hγ hr => (hη i n).2.1 b hb γ hγ (hr.trans (hsub i)), ha, fun i n j k hk => ?_,
    hgrow, hbound⟩, hη⟩
  rcases eq_or_ne j i with rfl | hji
  · simpa using (hη j n).2.2.1 k hk
  · obtain ⟨d, hd0, hd⟩ := exists_isFormExpansion_of_isHolomorphicFormOn P (hη i n).1
      isOpen_compl_singleton (i := j)
      (fun e => hji (P.point_injective (mem_singleton_iff.1 e)))
    rw [IsFormExpansion.unique hC (P.2 j).1 (zero_mem_coord_target P j) (ha i n j) hd, hd0 k hk,
      if_neg fun h => hji h.1]

open Classical in
/-- **The connection of the plumbed curves as a series**, with constants from a disc radius of
the curve alone. -/
theorem exists_connectionSeries {r : ℝ} (hr : 0 < r) :
    ∃ (M R δ₀ : ℝ), 0 ≤ M ∧ 1 ≤ R ∧ 0 < δ₀ ∧ ∀ {S S' : MarkedSurface} {p q : S.points}
      {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
      {m : ℕ} (G : S.Glueing p q g S') (c : PointedCurve S m),
      IsDiscRadius c.insertion r →
      ∃ (σ : PointIndex S m → LaurentSeries ℂ) (σs : ℕ → PointIndex S' m → LaurentSeries ℂ),
        IsNormalisedConnectionAt c σ ∧ (∀ i (j : ℤ), ‖(σ i).coeff j‖ ≤ M * R ^ j.natAbs) ∧
        (∀ i, σs 0 i = σ (glueingPointIndex G i)) ∧
        (∀ k i, ∀ j < (0 : ℤ), (σs k i).coeff j = 0) ∧
        (∀ k i (j : ℤ), ‖(σs k i).coeff j‖ ≤ M * R ^ (k + j.natAbs)) ∧
        ∀ (t δ : ℝ) (w : S'.surface.carrier → ℂ) (c' : PointedCurve S' m),
          IsBandCurve G c t δ w c' → δ ≤ δ₀ → t < δ ^ 2 → t * R < 1 →
            IsNormalisedConnectionAt c' fun i => liftSum σs 0 (t : ℂ) i := by
  obtain ⟨M, R, hM, hR, hB⟩ := exists_isPoleBasis hr
  set T := seriesRate r M R with hTdef
  set X : ℝ := 4 * max R T ^ 4 with hX
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hmax : 1 ≤ max R T := hR.trans (le_max_left _ _)
  have hX1 : 1 ≤ X := le_trans (by norm_num)
    (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hmax))
  have h4X : 4 * max R T ≤ X :=
    mul_le_mul_of_nonneg_left (le_self_pow₀ hmax (by norm_num)) (by norm_num)
  have hTpos : 0 < T := add_pos_of_nonneg_of_pos (by positivity) (inv_pos.2 hr)
  refine ⟨6 * M, X, (2 * T ^ 2)⁻¹, mul_nonneg (by norm_num) hM, hX1, by positivity,
    fun {S S' p q g m} G c hc => ?_⟩
  have hpq : p ≠ q := G.isGlueingMap.1
  let := c.complexStructure.chartedSpace
  have := c.complexStructure.isRiemannSurface
  have hC := c.complexStructure.hasRegularCharts
  set P : InsertionData S.surface.carrier (PointIndex S m) := c.insertion
  obtain ⟨η, a, hbasis, hη⟩ := hB c hc
  let b : Bool → PointIndex S m := fun x => Sum.inl (cond x q p)
  have hbsplit : ∀ {j : PointIndex S m}, (∀ x, j ≠ b x) ↔ j ≠ Sum.inl p ∧ j ≠ Sum.inl q :=
    fun {j} => ⟨fun h => ⟨h false, h true⟩, fun h x => by cases x; exacts [h.1, h.2]⟩
  set gi := glueingPointIndex (m := m) G
  have hgi : ∀ i, ∀ x, gi i ≠ b x := fun i => hbsplit.2 (PointedCurve.glueingPointIndex_ne G i)
  let e : PointIndex S m → ℕ := fun j => if ∀ x, j ≠ b x then 0 else 1
  let s : ℕ → PointIndex S m → ℕ := fun n j => if ∀ x, j ≠ b x then n + 1 else 0
  have hser := fun (i : PointIndex S' m) (n : ℕ) =>
    hbasis.exists_formSeries hC c.complexStructure.contMDiffOn_chart (b := b)
      (fun h => hpq (Sum.inl_injective h)) (e := e) (s := s n)
      (fun x => if_neg fun h => h x rfl) (i := gi i) (hgi i) n
      (fun j hj => ⟨if_pos hj, if_pos hj⟩)
  choose u d hF hu0 hd0 hper hmatch hpolar using hser
  set σs : ℕ → PointIndex S' m → LaurentSeries ℂ := fun k i =>
    connectionOfForms fun n => d i n k (gi i) with hσs
  refine ⟨fun i => connectionOfForms fun n => a i n i, σs, fun i => ?_, fun i j => ?_, fun i => ?_,
    fun k i j hj => ?_, fun k i j => ?_, fun t δ w c' hband hδ ht htX => ?_⟩
  · refine ⟨⟨(P.2 i).1, (P.2 i).2.1, (P.2 i).2.2⟩, η i, fun n => a i n i, hη i, fun k hk => ?_,
      fun k => ?_⟩
    · rw [coeff_connectionOfForms, if_pos hk]
    · rw [coeff_connectionOfForms, if_neg (by omega), Int.toNat_natCast]
  · refine (norm_coeff_connectionOfForms_le hM hR0 (fun n k hnk => ?_) j).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) h4X) _)
        (by positivity))
    refine (hbasis.growth i n i _).trans_eq ?_
    rw [show n + ((k : ℤ) - n).natAbs = k by omega]
  · simp only [hσs, hd0]
  · rw [hσs, coeff_connectionOfForms, if_pos hj]
  · refine (norm_coeff_connectionOfForms_le (A := M * T ^ k) (X := max R T) (by positivity)
      (by positivity) (fun n l hnl => ?_) j).trans ?_
    · refine ((hF i n).growth k _ _).trans ?_
      rw [show ((l : ℤ) - n).natAbs = l - n by omega, pow_add,
        show M * R ^ n * (T ^ k * T ^ (l - n)) = M * T ^ k * (R ^ n * T ^ (l - n)) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      conv_rhs => rw [show l = n + (l - n) by omega, pow_add]
      gcongr
      exacts [le_max_left _ _, le_max_right _ _]
    · rw [pow_add, ← mul_assoc 6 M, mul_assoc (6 * M)]
      refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) h4X _)
        (by positivity) (by positivity)) (by positivity)
      exact pow_le_pow_left₀ hTpos.le ((le_max_right R T).trans
        ((le_mul_of_one_le_left (zero_le_one.trans hmax) (by norm_num)).trans h4X)) k
  · intro i
    let := c'.complexStructure.chartedSpace
    have := c'.complexStructure.isRiemannSurface
    set P' : InsertionData S'.surface.carrier (PointIndex S' m) := c'.insertion
    obtain ⟨σ', hσ'⟩ := exists_isNormalisedConnectionAt c'
    obtain ⟨hchart, η', cc, hcc, -, -⟩ := hσ' i
    have htpos := hband.parameter_pos
    have hnt : ‖(t : ℂ)‖ = t := Complex.norm_of_nonneg htpos.le
    have htT : t * T ^ 4 < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ hTpos.le (le_max_right R T) 4).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num))) htpos.le) htX
    have hinj : ∀ i', gi i' = gi i → i' = i := fun i' h => P'.point_injective
      (G.bijOn_collapse.injOn (hband.point i').1 (hband.point i).1
        ((hband.point i').2.trans ((congrArg c.point h).trans (hband.point i).2.symm)))
    -- the expansions of the form of each order
    have hexp : ∀ n, ∀ l : ℤ, (cc n).coeff l = ∑' k, (t : ℂ) ^ k * (d i n k (gi i)).coeff l := by
      intro n
      have hFn := hF i n
      have hbr : ∀ x ∈ ({p, q} : Set S.points), e (Sum.inl x) = 1 ∧ s n (Sum.inl x) = 0 :=
        fun x hx => by
          have hnot : ¬∀ y, (Sum.inl x : PointIndex S m) ≠ b y := fun h => by
            rcases hx with rfl | hx
            · exact h false rfl
            · exact h true (congrArg Sum.inl (mem_singleton_iff.1 hx))
          exact ⟨if_neg hnot, if_neg hnot⟩
      have hδ2 : δ * (2 * T ^ 2) ≤ 1 := by
        refine (mul_le_mul_of_nonneg_right hδ (by positivity)).trans_eq ?_
        exact inv_mul_cancel₀ (by positivity)
      obtain ⟨θ, hθ, hθper, hθexp⟩ := hFn.exists_form_of_isBandCurve hband hδ hδ2 ht htT hbr
        (fun j h1 h2 => if_pos (hbsplit.2 ⟨h1, h2⟩)) (hper i n) (hmatch i n)
      let D : PointIndex S' m → LaurentSeries ℂ := fun i' =>
        liftSum (fun k i'' => d i n k (gi i'')) (n + 2) (t : ℂ) i'
      have hlow : ∀ k i' l, l < -((n + 2 : ℕ) : ℤ) → (d i n k (gi i')).coeff l = 0 :=
        fun k i' l hl => hFn.below k _ l (by
          simp only [e, s, if_pos (hgi i')]
          omega)
      have hD : ∀ i' l, (D i').coeff l = ∑' k, (t : ℂ) ^ k * (d i n k (gi i')).coeff l :=
        fun i' l => by
          rw [coeff_liftSum]
          split_ifs with hl
          · rw [tsum_congr fun k => by rw [hlow k i' l hl, mul_zero], tsum_zero]
          · rfl
      have hreg : ∀ i', i' ≠ i → ∃ x : LaurentSeries ℂ, (∀ l < 0, x.coeff l = 0) ∧
          IsFormExpansion (η' n) (P'.coord i') x := fun i' hi' =>
        exists_isFormExpansion_of_isHolomorphicFormOn P' (hcc n).1 isOpen_compl_singleton
          fun e => hi' (P'.point_injective (mem_singleton_iff.1 e))
      choose x hx0 hx using hreg
      let D' : PointIndex S' m → LaurentSeries ℂ := fun i' =>
        if h : i' = i then cc n else x i' h
      have hself : IsFormExpansion (η' n) (P'.coord i) (cc n) := by
        obtain ⟨f, hf, hfη⟩ := (hcc n).2.2.2
        refine ⟨f, hf, ?_⟩
        rw [coord_symm_zero P' i]
        filter_upwards [mem_nhdsWithin_of_mem_nhds
          ((P'.coord i).open_source.mem_nhds (P'.2 i).2.1), self_mem_nhdsWithin]
          with y hy (hne : y ≠ P'.point i)
        exact hfη y ⟨hy, hne⟩
      have hsub : (range P'.point)ᶜ ⊆ ({c'.point i}ᶜ : Set S'.surface.carrier) :=
        compl_subset_compl.2 (singleton_subset_iff.2 ⟨i, rfl⟩)
      have hDD : D = D' := expansion_eq_of_polar_eq c'.complexStructure
        S'.isIntegralLagrangian P' hθ hθper (fun i' => hθexp i' _ (hD i'))
        ((hcc n).1.mono hsub) (fun a ha γ hγ hr => (hcc n).2.1 a ha γ hγ (hr.trans hsub))
        (fun i' => by
          by_cases h : i' = i
          · subst h; simpa only [D', dif_pos rfl] using hself
          · simpa only [D', dif_neg h] using hx i' h)
        fun i' l hl => by
          rw [hD, tsum_eq_single 0 fun k hk => by
            rw [hpolar i n k (Nat.one_le_iff_ne_zero.2 hk) _ (hgi i') l hl, mul_zero],
            pow_zero, one_mul, hd0, hbasis.polar _ _ _ _ hl]
          by_cases h : i' = i
          · subst h
            simp only [D', dif_pos rfl, true_and]
            exact ((hcc n).2.2.1 l hl).symm
          · simp only [D', dif_neg h, hx0 i' h l hl]
            exact if_neg fun hh => h (hinj i' hh.1)
      intro l
      rw [← hD i l, hDD]
      simp only [D', dif_pos rfl]
    refine ⟨hchart, η', cc, hcc, fun k hk => ?_, fun k => ?_⟩
    · rw [coeff_liftSum, if_pos (by simpa using hk)]
    have hsum : ∀ n, HasSum (fun K => (t : ℂ) ^ K * (d i n K (gi i)).coeff ((k : ℤ) - n))
        ((cc n).coeff ((k : ℤ) - n)) := fun n => by
      rw [hexp n]
      refine (Summable.of_norm_bounded (((summable_geometric_of_lt_one (by positivity)
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_self_pow₀ (hF i n).one_le
          (by norm_num)) htpos.le) htT))).mul_left
            (M * R ^ n * T ^ ((k : ℤ) - n).natAbs)) fun K => ?_).hasSum
      rw [norm_mul, norm_pow, hnt, mul_pow]
      refine (mul_le_mul_of_nonneg_left ((hF i n).growth K _ _) (by positivity)).trans_eq ?_
      rw [pow_add]
      ring
    rw [coeff_liftSum, if_neg (by simp)]
    refine HasSum.tsum_eq (((hasSum_sum fun n _ => (hsum n).mul_left (n + 1 : ℂ)).mul_left
      (6 : ℂ)).congr_fun fun K => ?_)
    rw [hσs, coeff_connectionOfForms, if_neg (by omega), Int.toNat_natCast, mul_left_comm,
      Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun n _ => mul_left_comm _ _ _)

/-- **The connection of the plumbed curves along a path**: uniform bounds near each time. -/
theorem eventually_exists_connectionSeries {S S' : MarkedSurface} {p q : S.points}
    {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    {m : ℕ} (G : S.Glueing p q g S') {c : ℝ → PointedCurve S m}
    (hc : PointedCurve.IsSmoothPath c) (hpt : ∀ s, (c s).point = (c 0).point) (s₀ : ℝ) :
    ∃ (M R δ₀ : ℝ), 0 ≤ M ∧ 1 ≤ R ∧ 0 < δ₀ ∧ ∀ᶠ s in 𝓝 s₀,
      ∃ (σ : PointIndex S m → LaurentSeries ℂ) (σs : ℕ → PointIndex S' m → LaurentSeries ℂ),
        IsNormalisedConnectionAt (c s) σ ∧ (∀ i (j : ℤ), ‖(σ i).coeff j‖ ≤ M * R ^ j.natAbs) ∧
        (∀ i, σs 0 i = σ (glueingPointIndex G i)) ∧
        (∀ k i, ∀ j < (0 : ℤ), (σs k i).coeff j = 0) ∧
        (∀ k i (j : ℤ), ‖(σs k i).coeff j‖ ≤ M * R ^ (k + j.natAbs)) ∧
        ∀ (t δ : ℝ) (w : S'.surface.carrier → ℂ) (c' : PointedCurve S' m),
          IsBandCurve G (c s) t δ w c' → δ ≤ δ₀ → t < δ ^ 2 → t * R < 1 →
            IsNormalisedConnectionAt c' fun i => liftSum σs 0 (t : ℂ) i := by
  obtain ⟨ρ, _, hρ, -, -, -, hev⟩ := PointedCurve.eventually_isDiscRadius hc hpt s₀
  obtain ⟨M, R, δ₀, hM, hR, hδ₀, h⟩ := exists_connectionSeries hρ
  exact ⟨M, R, δ₀, hM, hR, hδ₀, hev.mono fun s hs => h G (c s) hs.1⟩

end FarTopology.ConformalBlocks

end
