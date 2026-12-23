/-
The ideals of colength two of `ℂ{x, y}` and the tangent directions at the origin.
-/
import Canon.Lemmas.Grassmannian.ZariskiClosedPairTopology
import Canon.Lemmas.PlaneCurve.Truncation
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.RingTheory.MvPowerSeries.Order
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Tangent directions

The ideals of colength two of `ℂ{x, y}` are the ideals of the series with vanishing value and
vanishing derivative along a non-zero vector `d`.  They form a projective line.  For a germ in
`(x, y)^2` they are the points of the punctual Hilbert scheme of two points, and for a germ in
`(x, y)^3` each of them needs two generators.

## Main results

* `PlaneCurve.exists_eq_directionIdeal`.
* `PlaneCurve.continuous_directionPoint`.
* `PlaneCurve.exists_bijective_of_directions`.
* `PlaneCurve.surjective_directionPair`.
* `PlaneCurve.finrank_generators_directionIdeal`.
-/

open Module

namespace PlaneCurve

attribute [local instance] Grassmannian.classicalTopology

/-- The ring structure of the local ring of a germ, named for a shorter instance search. -/
noncomputable local instance localRingCommRingDirections (f : convergentSeries) :
    CommRing (LocalRing f) :=
  Ideal.Quotient.commRing _

theorem mem_origin_iff (g : convergentSeries) :
    g ∈ origin ↔ MvPowerSeries.constantCoeff g.1 = 0 :=
  ⟨constantCoeff_eq_zero_of_mem_origin, mem_origin_of_constantCoeff_eq_zero⟩

theorem coeff_single_one_mul (i : Fin 2) (g h : MvPowerSeries (Fin 2) ℂ) :
    MvPowerSeries.coeff (Finsupp.single i 1) (g * h) =
      MvPowerSeries.constantCoeff g * MvPowerSeries.coeff (Finsupp.single i 1) h +
        MvPowerSeries.coeff (Finsupp.single i 1) g * MvPowerSeries.constantCoeff h := by
  classical
  rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.sum_antidiagonal_succ, MvPowerSeries.coeff_zero_eq_constantCoeff]

/-- The value at the origin and the derivative at the origin along `d`. -/
noncomputable def jetMap (d : ℂ × ℂ) : convergentSeries →ₗ[ℂ] (Fin 2 → ℂ) :=
  LinearMap.pi ![MvPowerSeries.coeff 0 ∘ₗ convergentSeries.val.toLinearMap,
    (d.1 • MvPowerSeries.coeff (Finsupp.single 0 1) +
      d.2 • MvPowerSeries.coeff (Finsupp.single 1 1)) ∘ₗ convergentSeries.val.toLinearMap]

theorem mem_ker_jetMap (d : ℂ × ℂ) (g : convergentSeries) :
    jetMap d g = 0 ↔ MvPowerSeries.constantCoeff g.1 = 0 ∧
      d.1 * MvPowerSeries.coeff (Finsupp.single 0 1) g.1 +
        d.2 * MvPowerSeries.coeff (Finsupp.single 1 1) g.1 = 0 := by
  simp [funext_iff, Fin.forall_fin_two, jetMap]

/-- The functions vanishing at the origin with derivative zero along `d`. -/
def directionIdeal (d : ℂ × ℂ) : Ideal convergentSeries where
  carrier := {g | jetMap d g = 0}
  zero_mem' := map_zero _
  add_mem' {g h} hg hh := by
    rw [Set.mem_ofPred_eq] at hg hh ⊢
    rw [map_add, hg, hh, add_zero]
  smul_mem' r g hg := by
    rw [Set.mem_ofPred_eq, mem_ker_jetMap] at hg ⊢
    obtain ⟨h0, h1⟩ := hg
    refine ⟨?_, ?_⟩
    · show MvPowerSeries.constantCoeff (r.1 * g.1) = 0
      rw [map_mul, h0, mul_zero]
    · show d.1 * MvPowerSeries.coeff _ (r.1 * g.1) + d.2 * MvPowerSeries.coeff _ (r.1 * g.1) = 0
      rw [coeff_single_one_mul, coeff_single_one_mul, h0, mul_zero, mul_zero, add_zero, add_zero]
      linear_combination MvPowerSeries.constantCoeff r.1 * h1

theorem mem_directionIdeal (d : ℂ × ℂ) (g : convergentSeries) :
    g ∈ directionIdeal d ↔ jetMap d g = 0 := Iff.rfl

theorem directionIdeal_le_maximal (d : ℂ × ℂ) : directionIdeal d ≤ Ideal.span {X 0, X 1} :=
  fun g hg => (mem_origin_iff g).2 ((mem_ker_jetMap d g).1 hg).1

theorem sq_le_directionIdeal (d : ℂ × ℂ) :
    Ideal.span {X 0, X 1} * Ideal.span {X 0, X 1} ≤ directionIdeal d := by
  rw [Ideal.mul_le]
  intro a ha b hb
  rw [mem_origin_iff] at ha hb
  rw [mem_directionIdeal, mem_ker_jetMap]
  refine ⟨?_, ?_⟩
  · show MvPowerSeries.constantCoeff (a.1 * b.1) = 0
    rw [map_mul, ha, zero_mul]
  · show d.1 * MvPowerSeries.coeff _ (a.1 * b.1) + d.2 * MvPowerSeries.coeff _ (a.1 * b.1) = 0
    rw [coeff_single_one_mul, coeff_single_one_mul, ha, hb]
    ring

theorem jetMap_one (d : ℂ × ℂ) : jetMap d 1 = ![1, 0] := by
  ext i; fin_cases i <;> simp [jetMap, MvPowerSeries.coeff_one]

theorem jetMap_linear (d : ℂ × ℂ) (u v : ℂ) :
    jetMap d (u • X 0 + v • X 1) = ![0, d.1 * u + d.2 * v] := by
  classical
  ext i; fin_cases i <;>
    simp [jetMap, X, MvPowerSeries.coeff_X, Finsupp.single_eq_single_iff]

theorem mem_directionIdeal_linear (d : ℂ × ℂ) (u v : ℂ) :
    u • X 0 + v • X 1 ∈ directionIdeal d ↔ d.1 * u + d.2 * v = 0 := by
  rw [mem_directionIdeal, jetMap_linear]
  simp

theorem rank_quotient_directionIdeal {d : ℂ × ℂ} (hd : d ≠ 0) :
    Module.rank ℂ (convergentSeries ⧸ directionIdeal d) = 2 := by
  have hker : LinearMap.ker (jetMap d) = (directionIdeal d).restrictScalars ℂ := rfl
  obtain ⟨u, v, huv⟩ : ∃ u v : ℂ, d.1 * u + d.2 * v = 1 := by
    by_cases h : d.1 = 0
    · exact ⟨0, d.2⁻¹, by rw [mul_zero, zero_add, mul_inv_cancel₀ fun h' => hd (Prod.ext h h')]⟩
    · exact ⟨d.1⁻¹, 0, by rw [mul_zero, add_zero, mul_inv_cancel₀ h]⟩
  have hs : Function.Surjective (jetMap d) := fun w =>
    ⟨w 0 • 1 + w 1 • (u • X 0 + v • X 1), by
      rw [map_add, map_smul, map_smul, jetMap_one, jetMap_linear, huv]
      ext i; fin_cases i <;> simp⟩
  rw [← (Submodule.Quotient.restrictScalarsEquiv ℂ (directionIdeal d)).rank_eq, ← hker,
    ((jetMap d).quotKerEquivOfSurjective hs).rank_eq]
  simp

/-- A series of `(x, y)` is a linear one up to `(x, y)²`. -/
theorem exists_linear_add (g : convergentSeries) (hg : g ∈ Ideal.span {X 0, X 1}) :
    ∃ u v : ℂ, ∃ r ∈ Ideal.span {X 0, X 1} * Ideal.span {X 0, X 1},
      g = u • X 0 + v • X 1 + r := by
  obtain ⟨s, hs, r, hr, rfl⟩ := Submodule.mem_sup.1
    (origin_pow_le 1 (show g ∈ (origin ^ 1).restrictScalars ℂ by simpa using hg))
  rw [pow_one] at hs
  obtain ⟨u, v, rfl⟩ := Submodule.mem_span_pair.1 hs
  exact ⟨u, v, r, pow_two (Ideal.span {X 0, X 1}) ▸ (Submodule.restrictScalars_mem ℂ _ r).1 hr, rfl⟩

/-- Two directions have the same ideal exactly when they are proportional. -/
theorem directionIdeal_eq_iff {d e : ℂ × ℂ} (hd : d ≠ 0) (he : e ≠ 0) :
    directionIdeal d = directionIdeal e ↔ d.1 * e.2 = d.2 * e.1 := by
  constructor
  · intro h
    have hg := (mem_directionIdeal_linear d d.2 (-d.1)).2 (by ring)
    rw [h, mem_directionIdeal_linear] at hg
    linear_combination -hg
  · intro h
    refine Ideal.ext fun g => ?_
    rw [mem_directionIdeal, mem_directionIdeal, mem_ker_jetMap, mem_ker_jetMap]
    refine and_congr_right fun _ => ?_
    set cx := MvPowerSeries.coeff (Finsupp.single 0 1) g.1
    set cy := MvPowerSeries.coeff (Finsupp.single 1 1) g.1
    rw [Ne, Prod.ext_iff, not_and_or] at hd he
    constructor
    · intro h'
      rcases hd with hd | hd <;> apply (mul_eq_zero.1 _).resolve_left hd
      · linear_combination e.1 * h' + cy * h
      · linear_combination e.2 * h' - cx * h
    · intro h'
      rcases he with he | he <;> apply (mul_eq_zero.1 _).resolve_left he
      · linear_combination d.1 * h' - cy * h
      · linear_combination d.2 * h' + cx * h

/-- An ideal of colength two between `(x, y)^2` and `(x, y)` is the ideal of a direction. -/
theorem exists_eq_directionIdeal {K : Ideal convergentSeries} (hKm : K ≤ origin)
    (hsq : origin * origin ≤ K) (hK : Module.rank ℂ (convergentSeries ⧸ K) = (2 : ℕ)) :
    ∃ d : ℂ × ℂ, d ≠ 0 ∧ K = directionIdeal d := by
  have : Module.Finite ℂ (convergentSeries ⧸ K) :=
    Module.rank_lt_aleph0_iff.1 (hK ▸ Cardinal.natCast_lt_aleph0)
  let Λ : (ℂ × ℂ) →ₗ[ℂ] convergentSeries ⧸ K :=
    (Ideal.Quotient.mkₐ ℂ K).toLinearMap ∘ₗ
      ((LinearMap.fst ℂ ℂ ℂ).smulRight (X 0) + (LinearMap.snd ℂ ℂ ℂ).smulRight (X 1))
  have hΛ : ∀ w, Λ w = Ideal.Quotient.mk K (w.1 • X 0 + w.2 • X 1) := fun w => rfl
  have hninj : ¬ Function.Injective Λ := by
    intro h
    obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_prod, finrank_self, finrank_eq_of_rank_eq hK])).1 h 1
    rw [hΛ, ← map_one (Ideal.Quotient.mk K), Ideal.Quotient.eq] at hw
    classical
    simpa [X] using (mem_origin_iff _).1 (hKm hw)
  rw [injective_iff_map_eq_zero] at hninj
  push Not at hninj
  obtain ⟨⟨a, b⟩, hab, hne⟩ := hninj
  rw [hΛ, Ideal.Quotient.eq_zero_iff_mem] at hab
  have hd : ((b, -a) : ℂ × ℂ) ≠ 0 := fun h => hne (by
    rw [Prod.ext_iff] at h ⊢
    exact ⟨neg_eq_zero.1 h.2, h.1⟩)
  have hdK : directionIdeal (b, -a) ≤ K := by
    intro g hg
    obtain ⟨u, v, r, hr, rfl⟩ := exists_linear_add g (directionIdeal_le_maximal _ hg)
    have huv := (mem_directionIdeal_linear _ u v).1
      (((directionIdeal _).add_mem_iff_left (sq_le_directionIdeal _ hr)).1 hg)
    refine K.add_mem ?_ (hsq hr)
    obtain ⟨c, rfl, rfl⟩ : ∃ c : ℂ, u = c * a ∧ v = c * b := by
      by_cases ha : a = 0
      · have hb : b ≠ 0 := fun hb => hne (by rw [ha, hb]; rfl)
        subst ha
        refine ⟨v / b, ?_, (div_mul_cancel₀ v hb).symm⟩
        simpa [hb] using huv
      · refine ⟨u / a, (div_mul_cancel₀ u ha).symm, ?_⟩
        field_simp
        linear_combination -huv
    rw [mul_smul, mul_smul, ← smul_add]
    exact Submodule.smul_of_tower_mem K c hab
  refine ⟨(b, -a), hd, (le_antisymm hdK fun g hg => ?_).symm⟩
  have : Module.Finite ℂ (convergentSeries ⧸ directionIdeal (b, -a)) :=
    Module.rank_lt_aleph0_iff.1
      (rank_quotient_directionIdeal hd ▸ Cardinal.natCast_lt_aleph0)
  have hinj : Function.Injective ((Submodule.factor hdK).restrictScalars ℂ) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((finrank_eq_of_rank_eq (n := 2) (by exact_mod_cast rank_quotient_directionIdeal hd)).trans
        (finrank_eq_of_rank_eq hK).symm)).2 (Submodule.factor_surjective hdK)
  refine (Submodule.Quotient.mk_eq_zero _).1 (hinj ?_)
  rw [map_zero]
  exact (Submodule.Quotient.mk_eq_zero _).2 hg

/-- The colength of the image, in a quotient of `ℂ{x, y}`, of an ideal containing the kernel. -/
theorem rank_quotient_map_of_le {L K : Ideal convergentSeries} (h : L ≤ K) :
    Module.rank ℂ ((convergentSeries ⧸ L) ⧸ (K.map (Ideal.Quotient.mk L)).restrictScalars ℂ) =
      Module.rank ℂ (convergentSeries ⧸ K) := by
  let g : convergentSeries →ₗ[ℂ]
      ((convergentSeries ⧸ L) ⧸ (K.map (Ideal.Quotient.mk L)).restrictScalars ℂ) :=
    ((K.map (Ideal.Quotient.mk L)).restrictScalars ℂ).mkQ.comp (Ideal.Quotient.mkₐ ℂ L).toLinearMap
  have hg : Function.Surjective g :=
    (Submodule.mkQ_surjective _).comp (Ideal.Quotient.mkₐ_surjective ℂ L)
  have hker : LinearMap.ker g = K.restrictScalars ℂ := by
    ext a
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.restrictScalars_mem, Submodule.restrictScalars_mem]
    show Ideal.Quotient.mk _ a ∈ _ ↔ _
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.2 h]
  rw [← (Submodule.Quotient.restrictScalarsEquiv ℂ K).rank_eq, ← hker]
  exact (g.quotKerEquivOfSurjective hg).rank_eq.symm

/-- The tangent directions at the origin. -/
abbrev Direction : Type :=
  {d : ℂ × ℂ // d ≠ 0}

variable {L : Ideal convergentSeries} (hL : ∀ d, L ≤ directionIdeal d)

include hL in
theorem exists_directionPoint (d : Direction) :
    ∃ P : Grassmannian ℂ (convergentSeries ⧸ L) 2,
      P.toSubmodule = ((directionIdeal d.1).map (Ideal.Quotient.mk L)).restrictScalars ℂ :=
  Grassmannian.exists_toSubmodule_eq _ ((rank_quotient_map_of_le (hL d.1)).trans
    ((rank_quotient_directionIdeal d.2).trans (by norm_num)))

/-- The ideal of a direction as a point of the Grassmannian of a quotient of `ℂ{x, y}`. -/
noncomputable def directionPoint (d : Direction) : Grassmannian ℂ (convergentSeries ⧸ L) 2 :=
  (exists_directionPoint hL d).choose

theorem directionPoint_toSubmodule (d : Direction) : (directionPoint hL d).toSubmodule =
    ((directionIdeal d.1).map (Ideal.Quotient.mk L)).restrictScalars ℂ :=
  (exists_directionPoint hL d).choose_spec

theorem directionPoint_eq_iff (d e : Direction) :
    directionPoint hL d = directionPoint hL e ↔ d.1.1 * e.1.2 = d.1.2 * e.1.1 := by
  rw [← directionIdeal_eq_iff d.2 e.2]
  refine ⟨fun h => ?_, fun h => Grassmannian.ext (by
    rw [directionPoint_toSubmodule, directionPoint_toSubmodule, h])⟩
  have h' := congrArg Grassmannian.toSubmodule h
  rw [directionPoint_toSubmodule, directionPoint_toSubmodule] at h'
  have key := congrArg (Ideal.comap (Ideal.Quotient.mk L))
    (Submodule.restrictScalars_injective ℂ _ _ h')
  rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker, sup_eq_left.2 (hL d.1), sup_eq_left.2 (hL e.1)] at key

/-- The point of a direction moves continuously. -/
theorem continuous_directionPoint : Continuous (directionPoint hL) := by
  let V := convergentSeries ⧸ L
  let φ (d : ℂ × ℂ) : Fin 2 → Dual ℂ V := fun i =>
    ((L.restrictScalars ℂ).liftQ ((LinearMap.proj i).comp (jetMap d)) fun g hg => by
      simp [(mem_directionIdeal d g).1 (hL d hg)]) ∘ₗ
        (Submodule.Quotient.restrictScalarsEquiv ℂ L).symm.toLinearMap
  have hφ : ∀ d i g, φ d i (Ideal.Quotient.mk L g) = jetMap d g i := fun d i g => rfl
  have hker : ∀ d, (⨅ i, LinearMap.ker (φ d i)) =
      ((directionIdeal d).map (Ideal.Quotient.mk L)).restrictScalars ℂ := fun d => by
    ext a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Submodule.mem_iInf, Submodule.restrictScalars_mem,
      ← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.2 (hL d),
      mem_directionIdeal, funext_iff]
    simp only [LinearMap.mem_ker]
    rfl
  have hli : ∀ d : Direction, LinearIndependent ℂ (φ d.1) := fun d => by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := LinearMap.congr_fun hc (Ideal.Quotient.mk L 1)
    have h := fun u v : ℂ => LinearMap.congr_fun hc (Ideal.Quotient.mk L (u • X 0 + v • X 1))
    simp only [Fin.sum_univ_two, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      hφ, jetMap_one, jetMap_linear] at h0 h
    have hx := h 1 0
    have hy := h 0 1
    simp at h0 hx hy
    fin_cases i
    · exact h0
    · by_contra hc'
      exact d.2 (Prod.ext (hx.resolve_left hc') (hy.resolve_left hc'))
  let _ : TopologicalSpace (Dual ℂ V) := moduleTopology ℂ (Dual ℂ V)
  have : IsModuleTopology ℂ (Dual ℂ V) := ⟨rfl⟩
  have : ContinuousSMul ℂ (Dual ℂ V) := IsModuleTopology.toContinuousSMul ℂ _
  have : ContinuousAdd (Dual ℂ V) := IsModuleTopology.toContinuousAdd ℂ _
  refine continuous_induced_rng.2 ?_
  have hc : Continuous fun d : Direction => (⟨φ d.1, hli d⟩ :
      {ψ : Fin 2 → Dual ℂ V // LinearIndependent ℂ ψ}) := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · refine (continuous_const (y := φ (1, 0) 0)).congr fun d => LinearMap.ext fun a => ?_
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
      rfl
    · refine ((continuous_subtype_val.fst.smul continuous_const).add
        (continuous_subtype_val.snd.smul continuous_const)).congr
          (f := fun d : Direction => d.1.1 • φ (1, 0) 1 + d.1.2 • φ (0, 1) 1)
          fun d => LinearMap.ext fun a => ?_
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
      show d.1.1 * jetMap (1, 0) g 1 + d.1.2 * jetMap (0, 1) g 1 = jetMap d.1 g 1
      simp [jetMap]
  let _ : TopologicalSpace (Submodule ℂ V) :=
    .coinduced (fun ψ : {ψ : Fin 2 → Dual ℂ V // LinearIndependent ℂ ψ} =>
      ⨅ i, LinearMap.ker (ψ.1 i)) inferInstance
  exact (continuous_coinduced_rng.comp hc).congr fun d =>
    (hker d.1).trans (directionPoint_toSubmodule hL d).symm

open OnePoint Filter Topology in
/-- A space parametrised continuously by the directions, each point by one line of directions,
is a continuous bijective image of the projective line. -/
theorem exists_bijective_of_directions {Y : Type} [TopologicalSpace Y] {P : Direction → Y}
    (hP : Continuous P) (hs : Function.Surjective P)
    (heq : ∀ d e, P d = P e ↔ d.1.1 * e.1.2 = d.1.2 * e.1.1) :
    ∃ ψ : OnePoint ℂ → Y, Continuous ψ ∧ Function.Bijective ψ := by
  let ψ : OnePoint ℂ → Y := fun p =>
    p.elim (P ⟨(0, 1), by simp⟩) fun t => P ⟨(1, t), by simp⟩
  refine ⟨ψ, ?_, ⟨fun p q h => ?_, fun W => ?_⟩⟩
  · rw [OnePoint.continuous_iff, coclosedCompact_eq_cocompact]
    refine ⟨?_, hP.comp
      (Continuous.subtype_mk (f := fun t : ℂ => ((1, t) : ℂ × ℂ)) (by fun_prop) fun t => by simp)⟩
    have hlim : Tendsto (fun t : ℂ => (⟨(t⁻¹, 1), by simp⟩ : Direction))
        (cocompact ℂ) (𝓝 ⟨(0, 1), by simp⟩) := by
      rw [tendsto_subtype_rng, ← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded.prodMk_nhds tendsto_const_nhds
    refine ((hP.tendsto _).comp hlim).congr' ?_
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with t ht
    refine (heq _ _).2 ?_
    have : t ≠ 0 := ht
    field_simp
  · induction p using OnePoint.rec <;> induction q using OnePoint.rec <;>
      simp [ψ, heq] at h ⊢
    exact h.symm
  · obtain ⟨⟨⟨u, v⟩, hd⟩, rfl⟩ := hs W
    by_cases hu : u = 0
    · refine ⟨∞, ?_⟩
      subst hu
      simp [ψ, heq]
    · refine ⟨((v / u : ℂ) : OnePoint ℂ), ?_⟩
      simp only [ψ, OnePoint.elim_some, heq]
      field_simp

/-! ### The punctual Hilbert scheme of two points -/

variable {f : convergentSeries}

theorem truncationKernel_le_directionIdeal (hf : f ∈ origin ^ 2) (d : ℂ × ℂ) :
    Ideal.span {f} ⊔ origin ^ (2 + 0) ≤ directionIdeal d := by
  rw [show (2 + 0 : ℕ) = 2 from rfl,
    sup_eq_right.2 ((Ideal.span_singleton_le_iff_mem _).2 hf), pow_two]
  exact sq_le_directionIdeal d

theorem directionPair_mem (hf : f ∈ origin ^ 2) (d : Direction) :
    ((directionPoint (truncationKernel_le_directionIdeal hf) d,
      directionPoint (truncationKernel_le_directionIdeal hf) d) :
        Grassmannian ℂ (Truncation f (2 + 0)) 2 × Grassmannian ℂ (Truncation f (2 + 0)) (2 + 0)) ∈
      nestedHilbertImage f 2 0 (2 + 0) := by
  have hle : Ideal.span {f} ≤ directionIdeal d.1 :=
    le_sup_left.trans (truncationKernel_le_directionIdeal hf d.1)
  set I := (directionIdeal d.1).map (Ideal.Quotient.mk (Ideal.span {f}))
  have hr : Module.rank ℂ (LocalRing f ⧸ I) = (2 : ℕ) := by
    have e : (LocalRing f ⧸ I) ≃ₗ[ℂ] convergentSeries ⧸ directionIdeal d.1 :=
      (DoubleQuot.quotQuotEquivQuotOfLEₐ ℂ hle).toLinearEquiv
    rw [e.rank_eq, rank_quotient_directionIdeal d.2]
    norm_num
  have ht : truncate f (2 + 0) I =
      (directionPoint (truncationKernel_le_directionIdeal hf) d).toSubmodule := by
    rw [directionPoint_toSubmodule, truncate, Ideal.comap_map_of_surjective _
      Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.2 hle]
  exact ⟨(I, I), ⟨le_rfl, Ideal.mul_le_right, hr, hr⟩, ht, ht⟩

/-- The point of `C^{[2]}` given by a direction at the origin, for a germ in `(x, y)^2`. -/
noncomputable def directionPair (hf : f ∈ origin ^ 2) (d : Direction) :
    nestedHilbertSpace f 2 0 :=
  ⟨_, directionPair_mem hf d⟩

theorem continuous_directionPair (hf : f ∈ origin ^ 2) : Continuous (directionPair hf) :=
  ((continuous_directionPoint (truncationKernel_le_directionIdeal hf)).prodMk
    (continuous_directionPoint (truncationKernel_le_directionIdeal hf))).subtype_mk _

theorem directionPair_eq_iff (hf : f ∈ origin ^ 2) (d e : Direction) :
    directionPair hf d = directionPair hf e ↔ d.1.1 * e.1.2 = d.1.2 * e.1.1 := by
  rw [← directionPoint_eq_iff (truncationKernel_le_directionIdeal hf)]
  exact ⟨fun h => congrArg (fun W : nestedHilbertImage f 2 0 (2 + 0) => W.1.1) h,
    fun h => Subtype.ext (Prod.ext h h)⟩

/-- The ideals of colength two of a germ are among those of the directions. -/
theorem exists_direction_of_mem
    {p : Ideal (LocalRing f) × Ideal (LocalRing f)} (hp : p ∈ nestedPairs f 2 0) :
    p.2 = p.1 ∧ ∃ d : Direction,
      p.1 = (directionIdeal d.1).map (Ideal.Quotient.mk (Ideal.span {f})) := by
  obtain ⟨hle, -, hI, hJ⟩ := hp
  have hfin : Module.Finite ℂ (LocalRing f ⧸ p.2) :=
    Module.rank_lt_aleph0_iff.1 (hJ ▸ Cardinal.natCast_lt_aleph0)
  refine ⟨le_antisymm hle fun a ha => ?_, ?_⟩
  · have : Module.Finite ℂ (LocalRing f ⧸ p.1) :=
      Module.rank_lt_aleph0_iff.1 (hI ▸ Cardinal.natCast_lt_aleph0)
    have hinj : Function.Injective ((Submodule.factor hle).restrictScalars ℂ) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        ((finrank_eq_of_rank_eq hJ).trans (finrank_eq_of_rank_eq hI).symm)).2
        (Submodule.factor_surjective hle)
    refine (Submodule.Quotient.mk_eq_zero _).1 (hinj ?_)
    rw [map_zero]
    exact (Submodule.Quotient.mk_eq_zero _).2 ha
  set K := p.1.comap (Ideal.Quotient.mk (Ideal.span {f}))
  have hfK : Ideal.span {f} ≤ K := (Ideal.mk_ker).ge.trans (Ideal.ker_le_comap _)
  have hKI : K.map (Ideal.Quotient.mk _) = p.1 :=
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _
  have hKm : K ≤ origin := by
    intro g hg
    refine (mem_origin_iff g).2 (by_contra fun hne => ?_)
    have htop : p.1 = ⊤ := Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_comap.1 hg)
      ((isUnit_of_constantCoeff_ne_zero hne).map _)
    rw [htop, rank_subsingleton'] at hI
    norm_num at hI
  have hsq : origin * origin ≤ K := by
    have h := maximalIdeal_pow_le_of_rank_eq hI
    rw [pow_two, maximalIdeal, ← Ideal.map_mul, Ideal.map_le_iff_le_comap] at h
    exact h
  have hK : Module.rank ℂ (convergentSeries ⧸ K) = (2 : ℕ) := by
    have e : (LocalRing f ⧸ K.map (Ideal.Quotient.mk (Ideal.span {f}))) ≃ₗ[ℂ] convergentSeries ⧸ K
        :=
      (DoubleQuot.quotQuotEquivQuotOfLEₐ ℂ hfK).toLinearEquiv
    rw [← e.rank_eq, hKI, hI]
  obtain ⟨d, hd, hKd⟩ := exists_eq_directionIdeal hKm hsq hK
  exact ⟨⟨d, hd⟩, by rw [← hKd, hKI]⟩

theorem surjective_directionPair (hf : f ∈ origin ^ 2) :
    Function.Surjective (directionPair hf) := by
  rintro ⟨W, p, hp, hW₁, hW₂⟩
  obtain ⟨h₂, d, h₁⟩ := exists_direction_of_mem hp
  have hle : Ideal.span {f} ≤ directionIdeal d.1 :=
    le_sup_left.trans (truncationKernel_le_directionIdeal hf d.1)
  have ht : (directionPoint (truncationKernel_le_directionIdeal hf) d).toSubmodule =
      truncate f (2 + 0) p.1 := by
    rw [directionPoint_toSubmodule, h₁, truncate, Ideal.comap_map_of_surjective _
      Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.2 hle]
  refine ⟨d, Subtype.ext (Prod.ext (Grassmannian.ext (ht.trans hW₁)) (Grassmannian.ext ?_))⟩
  rw [h₂] at hW₂
  exact ht.trans hW₂

/-! ### The number of generators -/

theorem le_order_of_mem_origin_pow {N : ℕ} {g : convergentSeries} (hg : g ∈ origin ^ N) :
    (N : ℕ∞) ≤ g.1.order := by
  induction N generalizing g with
  | zero => simp
  | succ N ih =>
    rw [pow_succ] at hg
    induction hg using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      refine le_trans ?_ MvPowerSeries.le_order_mul
      push_cast
      exact add_le_add (ih ha)
        (MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.2 (constantCoeff_eq_zero_of_mem_origin
            hb))
    | add a _ b _ ha hb => exact (le_min ha hb).trans MvPowerSeries.min_order_le_add

/-- The second derivative at the origin along `d`, halved. -/
noncomputable def secondJet (d : ℂ × ℂ) : convergentSeries →ₗ[ℂ] ℂ :=
  (d.1 * d.1) • MvPowerSeries.coeff (Finsupp.single 0 2) ∘ₗ convergentSeries.val.toLinearMap +
    (d.1 * d.2) • MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1) ∘ₗ
      convergentSeries.val.toLinearMap +
    (d.2 * d.2) • MvPowerSeries.coeff (Finsupp.single 1 2) ∘ₗ convergentSeries.val.toLinearMap

theorem secondJet_eq_zero_of_mem (d : ℂ × ℂ) {g : convergentSeries} (hg : g ∈ origin ^ 3) :
    secondJet d g = 0 := by
  have h : ∀ e : Fin 2 →₀ ℕ, Finsupp.degree e = 2 → MvPowerSeries.coeff e g.1 = 0 := fun e he =>
    MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (by rw [he]; norm_num)
      (le_order_of_mem_origin_pow hg))
  simp [secondJet, h]

theorem secondJet_linear_mul (d : ℂ × ℂ) (u v u' v' : ℂ) :
    secondJet d ((u • X 0 + v • X 1) * (u' • X 0 + v' • X 1)) =
      (d.1 * u + d.2 * v) * (d.1 * u' + d.2 * v') := by
  classical
  have h0 : ((u • X 0 + v • X 1) * (u' • X 0 + v' • X 1) : convergentSeries) =
      (u * u') • (X 0 * X 0) + (u * v' + v * u') • (X 0 * X 1) + (v * v') • (X 1 * X 1) := by
    simp only [Algebra.smul_def, map_add, map_mul]
    ring
  rw [h0]
  simp [secondJet, X, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial,
    MvPowerSeries.coeff_monomial, Finsupp.ext_iff, Fin.forall_fin_two, ← Finsupp.single_add]
  ring

/-- The second derivative along `d` of a product of two series vanishing at the origin is the
product of the first derivatives. -/
theorem secondJet_mul (d : ℂ × ℂ) {a b : convergentSeries} (ha : a ∈ origin) (hb : b ∈ origin) :
    secondJet d (a * b) = jetMap d a 1 * jetMap d b 1 := by
  obtain ⟨u, v, r, hr, rfl⟩ := exists_linear_add a ha
  obtain ⟨u', v', r', hr', rfl⟩ := exists_linear_add b hb
  have h1 : r * (u' • X 0 + v' • X 1 + r') ∈ origin ^ 3 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two]
    exact Ideal.mul_mem_mul hr hb
  have h2 : (u • X 0 + v • X 1) * r' ∈ origin ^ 3 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one, pow_two]
    refine Ideal.mul_mem_mul ?_ hr'
    simpa using sub_mem ha (Ideal.mul_le_left hr)
  rw [show (u • X 0 + v • X 1 + r) * (u' • X 0 + v' • X 1 + r') =
      (u • X 0 + v • X 1) * (u' • X 0 + v' • X 1) +
        ((u • X 0 + v • X 1) * r' + r * (u' • X 0 + v' • X 1 + r')) by ring,
    map_add, secondJet_eq_zero_of_mem d (add_mem h2 h1), secondJet_linear_mul,
    map_add (jetMap d) _ r, map_add (jetMap d) _ r',
    (mem_directionIdeal d r).1 (sq_le_directionIdeal d hr),
    (mem_directionIdeal d r').1 (sq_le_directionIdeal d hr'), jetMap_linear, jetMap_linear]
  simp

/-- For a germ in `(x, y)^3` the ideal of a direction needs two generators. -/
theorem finrank_generators_directionIdeal (hf : f ∈ origin ^ 3) (d : Direction) :
    finrank ℂ (((directionIdeal d.1).map (Ideal.Quotient.mk (Ideal.span {f}))) ⧸
      (maximalIdeal f • ⊤ : Submodule (LocalRing f)
        ((directionIdeal d.1).map (Ideal.Quotient.mk (Ideal.span {f}))))) = 2 := by
  classical
  set q := Ideal.Quotient.mk (Ideal.span {f})
  set D := directionIdeal d.1
  obtain ⟨s, t, hst⟩ : ∃ s t : ℂ, d.1.1 * s + d.1.2 * t = 1 := by
    by_cases h : d.1.1 = 0
    · exact ⟨0, d.1.2⁻¹, by
        rw [mul_zero, zero_add, mul_inv_cancel₀ fun h' => d.2 (Prod.ext h h')]⟩
    · exact ⟨d.1.1⁻¹, 0, by rw [mul_zero, add_zero, mul_inv_cancel₀ h]⟩
  -- the derivative across the direction and the second derivative along it
  let Φ : convergentSeries →ₗ[ℂ] (Fin 2 → ℂ) :=
    LinearMap.pi ![(LinearMap.proj 1).comp (jetMap (t, -s)), secondJet d.1]
  have hΦ : ∀ g, Φ g = ![jetMap (t, -s) g 1, secondJet d.1 g] := fun g => by
    ext i; fin_cases i <;> rfl
  have hsq : origin ^ 2 ≤ D := (pow_two origin).le.trans (sq_le_directionIdeal d.1)
  have hfD : Ideal.span {f} ≤ D :=
    (Ideal.span_singleton_le_iff_mem _).2 (hsq (Ideal.pow_le_pow_right (by norm_num) hf))
  have h3 : origin ^ 3 ≤ origin * D := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one]
    exact Ideal.mul_mono le_rfl hsq
  have hfmD : Ideal.span {f} ≤ origin * D :=
    (Ideal.span_singleton_le_iff_mem _).2 (h3 hf)
  have hΦ0 : ∀ g ∈ origin * D, Φ g = 0 := fun g hg => by
    refine Submodule.mul_induction_on hg (fun a ha b hb => ?_) fun a b ha hb => by
      rw [map_add, ha, hb, add_zero]
    have hb' := directionIdeal_le_maximal _ hb
    rw [hΦ, (mem_directionIdeal (t, -s) (a * b)).1
        (sq_le_directionIdeal _ (Ideal.mul_mem_mul ha hb')),
      secondJet_mul d.1 ha hb', (mem_directionIdeal d.1 b).1 hb]
    simp
  have hker : ∀ g ∈ D, Φ g = 0 → g ∈ origin * D := fun g hg h => by
    obtain ⟨u, v, r, hr, rfl⟩ := exists_linear_add g (directionIdeal_le_maximal _ hg)
    rw [hΦ, map_add, (mem_directionIdeal (t, -s) r).1 (sq_le_directionIdeal _ hr), add_zero,
      jetMap_linear] at h
    have h0 : t * u + -s * v = 0 := by simpa using congrFun h 0
    have huv := (mem_directionIdeal_linear _ u v).1
      ((D.add_mem_iff_left (sq_le_directionIdeal _ hr)).1 hg)
    have hu : u = 0 := by linear_combination (-u) * hst + s * huv + d.1.2 * h0
    have hv : v = 0 := by linear_combination (-v) * hst + t * huv - d.1.1 * h0
    subst hu hv
    rw [zero_smul, zero_smul, zero_add, zero_add] at h ⊢
    have hQ : secondJet d.1 r = 0 := by simpa using congrFun h 1
    -- split the quadratic part along `d` and across it
    let m : convergentSeries := s • X 0 + t • X 1
    suffices ∀ z ∈ origin * origin, z - secondJet d.1 z • (m * m) ∈ origin * D by
      simpa [hQ] using this r hr
    intro z hz
    have hm : m ∈ origin :=
        Ideal.add_mem _ (Submodule.smul_of_tower_mem origin s (Ideal.subset_span (Or.inl rfl)))
      (Submodule.smul_of_tower_mem origin t (Ideal.subset_span (Or.inr rfl)))
    have hjm : jetMap d.1 m 1 = 1 := by simp [m, jetMap_linear, hst]
    have hsub : ∀ a ∈ origin, a - jetMap d.1 a 1 • m ∈ D := fun a ha => by
      rw [mem_directionIdeal, map_sub, map_smul]
      ext i; fin_cases i
      · simp [((mem_origin_iff a).1 ha), ((mem_origin_iff m).1 hm), jetMap]
      · simp [hjm]
    refine Submodule.mul_induction_on hz (fun a ha b hb => ?_) fun a b ha hb => ?_
    · rw [secondJet_mul d.1 ha hb]
      set α := jetMap d.1 a 1
      set β := jetMap d.1 b 1
      have e : a * b - (α * β) • (m * m) = a * (b - β • m) + (β • m) * (a - α • m) := by
        simp only [Algebra.smul_def, map_mul]
        ring
      rw [e]
      exact add_mem (Ideal.mul_mem_mul ha (hsub b hb))
        (Ideal.mul_mem_mul (Submodule.smul_of_tower_mem origin β hm) (hsub a ha))
    · rw [map_add, add_smul, add_sub_add_comm]
      exact add_mem ha hb
  let Φ' : LocalRing f →ₗ[ℂ] (Fin 2 → ℂ) :=
    (Ideal.span {f}).restrictScalars ℂ |>.liftQ Φ fun g hg => hΦ0 g (hfmD hg)
  let ψ : D.map q →ₗ[ℂ] (Fin 2 → ℂ) := Φ'.comp ((D.map q).subtype.restrictScalars ℂ)
  have hψ : Function.Surjective ψ := fun w => by
    let m : convergentSeries := s • X 0 + t • X 1
    have hm : m ∈ origin :=
        Ideal.add_mem _ (Submodule.smul_of_tower_mem origin s (Ideal.subset_span (Or.inl rfl)))
      (Submodule.smul_of_tower_mem origin t (Ideal.subset_span (Or.inr rfl)))
    let ℓ : convergentSeries := d.1.2 • X 0 + (-d.1.1) • X 1
    have hℓ : ℓ ∈ D := (mem_directionIdeal_linear _ _ _).2 (by ring)
    have hℓj : jetMap (t, -s) ℓ 1 = 1 := by
      rw [jetMap_linear]
      simp
      linear_combination hst
    have hmj : jetMap d.1 m 1 = 1 := by simp [m, jetMap_linear, hst]
    have hmm : jetMap (t, -s) (m * m) = 0 :=
      (mem_directionIdeal _ _).1 (sq_le_directionIdeal _ (Ideal.mul_mem_mul hm hm))
    let g := w 0 • ℓ + (w 1 - w 0 * secondJet d.1 ℓ) • (m * m)
    have hg : g ∈ D := add_mem (Submodule.smul_of_tower_mem D _ hℓ)
      (Submodule.smul_of_tower_mem D _ (sq_le_directionIdeal _ (Ideal.mul_mem_mul hm hm)))
    refine ⟨⟨q g, Ideal.mem_map_of_mem _ hg⟩, ?_⟩
    show Φ g = w
    ext i
    fin_cases i <;> simp [hΦ, g, hℓj, hmm, secondJet_mul d.1 hm hm, hmj]
  have hkerψ : LinearMap.ker ψ = (maximalIdeal f •
      ⊤ : Submodule (LocalRing f) (D.map q)).restrictScalars ℂ := by
    ext ⟨z, hz⟩
    rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, Submodule.mem_smul_top_iff, smul_eq_mul]
    obtain ⟨g, hg, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hz
    show Φ g = 0 ↔ q g ∈ maximalIdeal f * D.map q
    rw [maximalIdeal, ← Ideal.map_mul, ← Ideal.mem_comap,
      Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.2 hfmD]
    exact ⟨hker g hg, hΦ0 g⟩
  have e := (Submodule.quotEquivOfEq _ _ hkerψ).symm.trans (ψ.quotKerEquivOfSurjective hψ)
  rw [← (Submodule.Quotient.restrictScalarsEquiv ℂ _).finrank_eq, e.finrank_eq, finrank_fin_fun]

end PlaneCurve
