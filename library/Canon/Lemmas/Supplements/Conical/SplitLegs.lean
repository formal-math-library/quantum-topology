/-
The line cut at a point, its half-lines in two strata.
-/
import Canon.Lemmas.Topology.Conical.IdentityChart
import Canon.Lemmas.Topology.Conical.MetStrata
import Canon.Lemmas.Topology.Conical.TwoPoints

/-!
# The line cut at a point, its half-lines in two strata

The cone on two points is the line cut at a point. Its two half-lines may be one stratum above the
point, as in `Topology.Conical.coneFiniteSet Bool`, or two strata that are not comparable. Both give
conically smooth stratified spaces, and the identity between them is conically smooth in both
directions, as conical smoothness does not look at the strata of a link but only at its charts.

## Main definitions

* `Supplements.IsReading a u φ`: the chart `φ` is a chart of the structure `a`, but for the strata
  of the link.
* `Supplements.splitLegs`: the line cut at a point, its half-lines in two strata.

## Main results

* `Supplements.smoothOn_of_readings`, `Supplements.smoothOn_readings_symm`: between structures
  with the same charts, but for the strata of the links, the identity is conically smooth.
* `Supplements.smoothOn_splitLegs`, `Supplements.smoothOn_splitLegs_symm`: so it is between
  the line with its half-lines in two strata and that with its half-lines in one.
-/

open Set Topology Topology.Conical Topology.ConicalLevel
open scoped NNReal

noncomputable section

namespace Supplements

variable {X X' : StratifiedSpace.{0}}

/-- The chart `φ` of `X'` becomes, under the map `u` of the points, a chart of the structure `a` of
`X` after a change of the link which is conically smooth in both directions. -/
def IsReading (a : ConicallySmoothStructure X) (u : X'.carrier → X.carrier)
    (φ : BasicChart ConicallySmoothStructure X') : Prop :=
  ∃ β ∈ a.charts,
    ∃ (i : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier →
        EuclideanSpace ℝ (Fin β.dim) × OpenCone β.link.carrier)
      (j : EuclideanSpace ℝ (Fin β.dim) × OpenCone β.link.carrier →
        EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier),
      conicallySmoothLevel.SmoothOn φ.str β.str (EuclideanSpace ℝ (Fin φ.dim))
        (EuclideanSpace ℝ (Fin β.dim)) univ i ∧
      conicallySmoothLevel.SmoothOn β.str φ.str (EuclideanSpace ℝ (Fin β.dim))
        (EuclideanSpace ℝ (Fin φ.dim)) univ j ∧
      (∀ z, β.map (i z) = u (φ.map z)) ∧ ∀ z, u (φ.map (j z)) = β.map z

variable {a : ConicallySmoothStructure X} {u : X'.carrier → X.carrier}

/-- The change between two charts with readings in one structure is conically smooth. -/
theorem smoothOn_transition_of_isReading (hu : Function.Injective u)
    {φ ψ : BasicChart ConicallySmoothStructure X'} (hφ : IsReading a u φ) (hψ : IsReading a u ψ)
    (hφi : Function.Injective φ.map) (hψi : Function.Injective ψ.map)
    {g : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier →
      EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier}
    {U : Set (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier)}
    (hg : EqOn (ψ.map ∘ g) φ.map U) :
    conicallySmoothLevel.SmoothOn φ.str ψ.str (EuclideanSpace ℝ (Fin φ.dim))
      (EuclideanSpace ℝ (Fin ψ.dim)) U g := by
  obtain ⟨β, hβ, i, j, hi, hj, hiβ, hjβ⟩ := hφ
  obtain ⟨γ, hγ, i', j', hi', hj', hiγ, hjγ⟩ := hψ
  have hji : ∀ z, j (i z) = z := fun z => hφi (hu ((hjβ _).trans (hiβ z)))
  have hji' : ∀ z, j' (i' z) = z := fun z => hψi (hu ((hjγ _).trans (hiγ z)))
  have ht := smoothOn_transition a hβ hγ (i' ∘ g ∘ j) (j ⁻¹' U) fun z hz =>
    (hiγ _).trans ((congrArg u (hg hz)).trans (hjβ z))
  refine (hj'.comp (ht.comp (hi.mono (subset_univ U)) fun z hz => ?_)
    (mapsTo_univ _ _)).congr fun z _ => ?_
  · rwa [mem_preimage, hji]
  · simp only [Function.comp_apply, hji, hji']

variable {a' : ConicallySmoothStructure X'}

/-- If the charts of `a'` in a cover have readings in `a`, the map of the points is conically smooth
in all charts. -/
theorem smoothOn_of_readings
    (h : ∀ x : X'.carrier, ∃ β ∈ a'.charts, x ∈ range β.map ∧ IsReading a u β)
    {φ : BasicChart ConicallySmoothStructure X'} (hφ : φ ∈ a'.charts)
    {ψ : BasicChart ConicallySmoothStructure X} (hψ : ψ ∈ a.charts)
    {g : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier →
      EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier}
    {U : Set (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier)}
    (hg : EqOn (ψ.map ∘ g) (u ∘ φ.map) U) :
    conicallySmoothLevel.SmoothOn φ.str ψ.str (EuclideanSpace ℝ (Fin φ.dim))
      (EuclideanSpace ℝ (Fin ψ.dim)) U g := by
  refine ConicalLevel.SmoothOn.of_local fun x _ => ?_
  obtain ⟨β, hβ, hx, γ, hγ, i, j, hi, -, hiγ, -⟩ := h (φ.map x)
  have : Nonempty (EuclideanSpace ℝ (Fin β.dim) × OpenCone β.link.carrier) := ⟨(0, OpenCone.apex)⟩
  have : Nonempty (EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier) := ⟨(0, OpenCone.apex)⟩
  have hinv : ∀ z ∈ φ.map ⁻¹' range β.map, β.map (Function.invFun β.map (φ.map z)) = φ.map z :=
    fun z hz => Function.invFun_eq hz
  refine ⟨φ.map ⁻¹' range β.map, (a'.isOpenEmbedding_map hβ).isOpen_range.preimage
    (a'.isOpenEmbedding_map hφ).continuous, hx, ?_⟩
  have h₁ := smoothOn_transition a' hφ hβ (Function.invFun β.map ∘ φ.map)
    (U ∩ φ.map ⁻¹' range β.map) fun z hz => hinv z hz.2
  have h₂ := smoothOn_transition a hγ hψ (Function.invFun ψ.map ∘ γ.map)
    (γ.map ⁻¹' range ψ.map) fun z hz => Function.invFun_eq hz
  have hval : ∀ z ∈ U ∩ φ.map ⁻¹' range β.map,
      γ.map (i (Function.invFun β.map (φ.map z))) = ψ.map (g z) := fun z hz => by
    rw [hiγ, hinv z hz.2]
    exact (hg hz.1).symm
  refine (h₂.comp ((hi.comp h₁ (mapsTo_univ _ _))) fun z hz => ?_).congr fun z hz => ?_
  · exact ⟨g z, (hval z hz).symm⟩
  · refine (a.isOpenEmbedding_map hψ).injective ((hval z hz).symm.trans ?_)
    exact (Function.invFun_eq (⟨g z, (hval z hz).symm⟩ : γ.map _ ∈ range ψ.map)).symm

/-- If the charts of `a'` in a cover have readings in `a`, the inverse of the map of the points is
conically smooth in all charts. -/
theorem smoothOn_readings_symm (hu : Function.Injective u)
    (h : ∀ x : X'.carrier, ∃ β ∈ a'.charts, x ∈ range β.map ∧ IsReading a u β)
    {φ : BasicChart ConicallySmoothStructure X'} (hφ : φ ∈ a'.charts)
    {ψ : BasicChart ConicallySmoothStructure X} (hψ : ψ ∈ a.charts)
    {g : EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier →
      EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier}
    {U : Set (EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier)}
    (hg : EqOn (u ∘ φ.map ∘ g) ψ.map U) :
    conicallySmoothLevel.SmoothOn ψ.str φ.str (EuclideanSpace ℝ (Fin ψ.dim))
      (EuclideanSpace ℝ (Fin φ.dim)) U g := by
  refine ConicalLevel.SmoothOn.of_local fun x hx => ?_
  obtain ⟨β, hβ, hxβ, γ, hγ, i, j, -, hj, hiγ, hjγ⟩ := h (φ.map (g x))
  have : Nonempty (EuclideanSpace ℝ (Fin γ.dim) × OpenCone γ.link.carrier) := ⟨(0, OpenCone.apex)⟩
  have : Nonempty (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) := ⟨(0, OpenCone.apex)⟩
  have hrange : ∀ z ∈ U, φ.map (g z) ∈ range β.map ↔ ψ.map z ∈ range γ.map := fun z hz => by
    rw [← hg hz]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨i w, (hiγ w).trans (congrArg u hw)⟩
    · rintro ⟨w, hw⟩
      exact ⟨j w, hu ((hjγ w).trans hw)⟩
  have hinv : ∀ z ∈ ψ.map ⁻¹' range γ.map, γ.map (Function.invFun γ.map (ψ.map z)) = ψ.map z :=
    fun z hz => Function.invFun_eq hz
  refine ⟨ψ.map ⁻¹' range γ.map, (a.isOpenEmbedding_map hγ).isOpen_range.preimage
    (a.isOpenEmbedding_map hψ).continuous, (hrange x hx).1 hxβ, ?_⟩
  have h₁ := smoothOn_transition a hψ hγ (Function.invFun γ.map ∘ ψ.map)
    (U ∩ ψ.map ⁻¹' range γ.map) fun z hz => hinv z hz.2
  have h₂ := smoothOn_transition a' hβ hφ (Function.invFun φ.map ∘ β.map)
    (β.map ⁻¹' range φ.map) fun z hz => Function.invFun_eq hz
  have hval : ∀ z ∈ U ∩ ψ.map ⁻¹' range γ.map,
      β.map (j (Function.invFun γ.map (ψ.map z))) = φ.map (g z) := fun z hz =>
    hu ((hjγ _).trans ((hinv z hz.2).trans (hg hz.1).symm))
  refine (h₂.comp ((hj.comp h₁ (mapsTo_univ _ _))) fun z hz => ?_).congr fun z hz => ?_
  · exact ⟨g z, (hval z hz).symm⟩
  · refine (a'.isOpenEmbedding_map hφ).injective ((hval z hz).symm.trans ?_)
    exact (Function.invFun_eq (⟨g z, (hval z hz).symm⟩ : β.map _ ∈ range φ.map)).symm

/-! ### The half-lines in two strata -/

instance : CompactSpace (stratifiedPoints apart).carrier := inferInstanceAs (CompactSpace Bool)

/-- The structure of two points in two strata in rank less than `2`. -/
def apartLink₂ : (upTo 2).Str (stratifiedPoints apart) :=
  .inr (exists_stratifiedPoints apart hasRank_apart emptyLink₁ zero_lt_one).choose

theorem pointChart_mem_apart (b : Bool) :
    (⟨0, StratifiedSpace.empty, toStructure 1 emptyLink₁, fun _ => b⟩ :
      BasicChart ConicallySmoothStructure (stratifiedPoints apart)) ∈
        (toStructure 2 apartLink₂).charts :=
  mem_image_of_mem _ ((exists_stratifiedPoints apart hasRank_apart emptyLink₁
    zero_lt_one).choose_spec ⟨b, rfl⟩)

theorem pointChart_mem_finiteSet (b : Bool) :
    (⟨0, StratifiedSpace.empty, toStructure 1 emptyLink₁, fun _ => b⟩ :
      BasicChart ConicallySmoothStructure (finiteStratifiedSpace Bool)) ∈
        (toStructure 2 (finiteLink₂ Bool)).charts :=
  mem_image_of_mem _ ((exists_finiteSet Bool).choose_spec ⟨b, rfl⟩)

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The strata of two points do not matter for conical smoothness. -/
theorem smoothOn_id_apart :
    conicallySmoothLevel.SmoothOn (toStructure 2 apartLink₂) (toStructure 2 (finiteLink₂ Bool))
      E E univ fun z : E × OpenCone Bool => z :=
  smoothOn_id_of_common_charts _ _ (Homeomorph.refl Bool) E
    (fun b _ _ hb => ⟨_, pointChart_mem_apart b, ⟨(0, OpenCone.apex), rfl⟩,
      by rintro _ ⟨_, rfl⟩; exact hb, pointChart_mem_finiteSet b⟩)
    univ _ (fun _ => rfl) (fun _ _ _ => rfl) continuous_id fun _ => .id

theorem smoothOn_id_apart_symm :
    conicallySmoothLevel.SmoothOn (toStructure 2 (finiteLink₂ Bool)) (toStructure 2 apartLink₂)
      E E univ fun z : E × OpenCone Bool => z :=
  smoothOn_id_of_common_charts _ _ (Homeomorph.refl Bool) E
    (fun b _ _ hb => ⟨_, pointChart_mem_finiteSet b, ⟨(0, OpenCone.apex), rfl⟩,
      by rintro _ ⟨_, rfl⟩; exact hb, pointChart_mem_apart b⟩)
    univ _ (fun _ => rfl) (fun _ _ _ => rfl) continuous_id fun _ => .id

/-- The line cut at a point, its half-lines in two strata, as a stratified space. -/
abbrev splitStratified : StratifiedSpace.{0} := (stratifiedPoints apart).openCone

/-- The chart onto the points of radius less than `ε`. -/
def splitBall (ε : ℝ) : BasicChart (upTo 2).Str splitStratified :=
  ⟨0, stratifiedPoints apart, apartLink₂, fun x => shrink ε x.2⟩

/-- The chart of a half-line onto an interval. -/
def splitLeg (b : Bool) (c : EuclideanSpace ℝ (Fin 1)) (r : ℝ) :
    BasicChart (upTo 2).Str splitStratified :=
  ⟨1, StratifiedSpace.empty, emptyLink₂, (legChart b c r).map⟩

theorem isReading_splitBall {ε : ℝ} (hε : 0 < ε) :
    IsReading (coneFiniteSet Bool).str (fun x : OpenCone Bool => x)
      (BasicChart.mapStr (fun _ => toStructure 2) (splitBall ε)) :=
  ⟨BasicChart.mapStr (fun _ => toStructure 2) (coneBallChart Bool ε),
    mem_image_of_mem _ ((exists_coneFiniteSet Bool).choose_spec (.inl ⟨ε, hε, rfl⟩)),
    _, _, smoothOn_id_apart _, smoothOn_id_apart_symm _, fun _ => rfl, fun _ => rfl⟩

theorem isReading_splitLeg (b : Bool) (c : EuclideanSpace ℝ (Fin 1)) {r : ℝ} (hr : 0 < r) :
    IsReading (coneFiniteSet Bool).str (fun x : OpenCone Bool => x)
      (BasicChart.mapStr (fun _ => toStructure 2) (splitLeg b c r)) :=
  ⟨BasicChart.mapStr (fun _ => toStructure 2) (legChart b c r),
    mem_image_of_mem _ ((exists_coneFiniteSet Bool).choose_spec (.inr ⟨b, c, r, hr, rfl⟩)),
    _, _, smoothOn_id _ _ _, smoothOn_id _ _ _, fun _ => rfl, fun _ => rfl⟩

/-- The charts at the point and on the half-lines. -/
def splitCharts : Set (BasicChart (upTo 2).Str splitStratified) :=
  {φ | (∃ ε, 0 < ε ∧ φ = splitBall ε) ∨ ∃ b c r, 0 < r ∧ φ = splitLeg b c r}

theorem isReading_of_mem_splitCharts {φ : BasicChart (upTo 2).Str splitStratified}
    (hφ : φ ∈ splitCharts) :
    IsReading (coneFiniteSet Bool).str (fun x : OpenCone Bool => x)
      (BasicChart.mapStr (fun _ => toStructure 2) φ) := by
  rcases hφ with ⟨ε, hε, rfl⟩ | ⟨b, c, r, hr, rfl⟩
  exacts [isReading_splitBall hε, isReading_splitLeg b c hr]

theorem isPreAtlas_splitCharts : (upTo 2).IsPreAtlas 2 splitStratified splitCharts := by
  have hemb : ∀ φ ∈ splitCharts, IsStratifiedOpenEmbedding
      (StratifiedSpace.basicStrat (EuclideanSpace ℝ (Fin φ.dim)) φ.link) splitStratified.strat
        φ.map := by
    rintro _ (⟨ε, hε, rfl⟩ | ⟨b, c, r, -, rfl⟩)
    · refine ⟨isOpenEmbedding_coneBallChart (K := Bool) hε,
        ⟨⟨_, (isOpenEmbedding_coneBallChart (K := Bool) hε).continuous⟩, ContinuousMap.id _,
          fun x => ?_⟩, rfl, Function.injective_id.injOn⟩
      have key : ∀ d : OpenCone Bool, (stratifiedPoints apart).openConeStrat (shrink ε d) =
          (stratifiedPoints apart).openConeStrat d := fun d => by
        rcases OpenCone.eq_apex_or_eq_mk d with rfl | ⟨t, k, ht, rfl⟩
        · exact congrArg _ (shrink_apex (X := Bool) ε)
        · show (if Real.toNNReal (ε / (1 + OpenCone.radius (OpenCone.mk t k))) * t = 0
              then _ else _) = if t = 0 then _ else _
          rw [if_neg (mul_ne_zero (Real.toNNReal_pos.2 (by positivity)).ne' ht.ne'), if_neg ht.ne']
      exact key x.2
    · exact isStratifiedOpenEmbedding_of_emptyLink (isOpenEmbedding_legChart b c r)
        (WithUpper.toUpper ((apart b : Antichain₂) : WithBot Antichain₂))
        fun x => if_neg (Real.toNNReal_pos.2 (Real.exp_pos _)).ne'
  refine ⟨?_, ?_, hemb, ?_, fun φ hφ ψ hψ g hg => ?_⟩
  · rintro _ (⟨ε, -, rfl⟩ | ⟨b, c, r, -, rfl⟩)
    · exact inferInstanceAs (CompactSpace Bool)
    · exact inferInstanceAs (CompactSpace PEmpty)
  · rintro _ (⟨ε, -, rfl⟩ | ⟨b, c, r, -, rfl⟩)
    · exact (Nat.cast_lt.2 Nat.one_lt_two : ((1 : ℕ) : ℕ∞) < (2 : ℕ))
    · exact (zero_lt_two : (0 : ℕ∞) < 2)
  · have hset : ((fun φ => range φ.map) '' splitCharts : Set (Set (OpenCone Bool))) =
        (fun φ => range φ.map) '' coneCharts Bool := by
      ext U
      constructor
      · rintro ⟨_, ⟨ε, hε, rfl⟩ | ⟨b, c, r, hr, rfl⟩, rfl⟩
        exacts [⟨_, .inl ⟨ε, hε, rfl⟩, rfl⟩, ⟨_, .inr ⟨b, c, r, hr, rfl⟩, rfl⟩]
      · rintro ⟨_, ⟨ε, hε, rfl⟩ | ⟨b, c, r, hr, rfl⟩, rfl⟩
        exacts [⟨_, .inl ⟨ε, hε, rfl⟩, rfl⟩, ⟨_, .inr ⟨b, c, r, hr, rfl⟩, rfl⟩]
    exact hset ▸ (isPreAtlas_coneCharts (K := Bool)).isTopologicalBasis
  · rw [← isSmoothOpenEmbedding_toStructure]
    have hφe := (hemb φ hφ).1
    have hψe := (hemb ψ hψ).1
    refine ⟨.of_comp g hψe (hg.symm ▸ hφe), ?_, fun h hh => ?_⟩
    · exact smoothOn_transition_of_isReading Function.injective_id
        (isReading_of_mem_splitCharts hφ) (isReading_of_mem_splitCharts hψ) hφe.injective
        hψe.injective fun x _ => congrFun hg x
    · refine smoothOn_transition_of_isReading Function.injective_id
        (isReading_of_mem_splitCharts hψ) (isReading_of_mem_splitCharts hφ) hψe.injective
        hφe.injective ?_
      rintro _ ⟨x, rfl⟩
      exact (congrArg φ.map (hh x)).trans (congrFun hg x).symm

theorem hasRank_split : splitStratified.HasRank 2 := .of_nat (m := 2) fun n => by
  refine ⟨fun ⟨c, hc⟩ => ?_, fun h => ?_⟩
  · by_contra hn
    have key : ∀ p q r : WithBot Antichain₂, p < q → ¬ q < r := fun p q r hpq hqr => by
      obtain ⟨q, rfl⟩ := WithBot.ne_bot_iff_exists.1 (bot_le.trans_lt hpq).ne'
      obtain ⟨r, rfl⟩ := WithBot.ne_bot_iff_exists.1 (bot_le.trans_lt hqr).ne'
      rw [WithBot.coe_lt_coe] at hqr
      exact hqr.ne (antichain₂_eq_of_le hqr.le)
    exact key _ _ _ (c.step ⟨0, by omega⟩) (c.step ⟨1, by omega⟩)
  · interval_cases n
    · exact ⟨RelSeries.singleton _ (⊥ : WithBot Antichain₂), rfl⟩
    · exact ⟨(RelSeries.singleton _ ((apart true : Antichain₂) : WithBot Antichain₂)).cons
        (⊥ : WithBot Antichain₂) (WithBot.bot_lt_coe _), rfl⟩

theorem exists_splitLegs :
    ∃ A : (upTo 2).Atlas 2 splitStratified, splitCharts ⊆ A.charts :=
  haveI : Finite (WithUpper (stratifiedPoints apart).poset) := inferInstanceAs (Finite Antichain₂)
  exists_atlas_superset hasRank_split (.openCone (isCZeroStratified_stratifiedPoints apart))
    isPreAtlas_splitCharts

/-- The line cut at a point, its half-lines in two strata that are not comparable. -/
def splitLegs : ConicallySmoothStratifiedSpace :=
  ⟨_, 2, exists_splitLegs.choose⟩

/-- The half-lines are two strata. -/
theorem strat_splitLegs {t : ℝ≥0} (ht : 0 < t) (b : Bool) :
    splitLegs.toStratifiedSpace.strat (OpenCone.mk t b) =
      WithUpper.toUpper ((apart b : Antichain₂) : WithBot Antichain₂) :=
  if_neg ht.ne'

/-- All points of radius less than `ε` lie in one chart that has a reading. -/
theorem exists_reading {ε : ℝ} (hε : 0 < ε) : ∃ β ∈ splitLegs.charts,
    (∀ x : OpenCone Bool, (OpenCone.radius x : ℝ) < ε → x ∈ range β.map) ∧
      IsReading (coneFiniteSet Bool).str (fun x : OpenCone Bool => x) β :=
  ⟨_, mem_image_of_mem _ (exists_splitLegs.choose_spec (.inl ⟨ε, hε, rfl⟩)),
    fun x hx => ⟨(0, expand ε x), shrink_expand hx⟩, isReading_splitBall hε⟩

theorem exists_reading_at (x : splitLegs.carrier) : ∃ β ∈ splitLegs.charts,
    x ∈ range β.map ∧ IsReading (coneFiniteSet Bool).str (fun x : OpenCone Bool => x) β := by
  obtain ⟨β, hβ, h, hr⟩ := exists_reading (ε := OpenCone.radius (X := Bool) x + 1) (by positivity)
  exact ⟨β, hβ, h x (lt_add_one _), hr⟩

/-- The identity from the half-lines in two strata to those in one is conically smooth in all
charts, also with parameters. -/
theorem smoothOn_splitLegs {φ : BasicChart ConicallySmoothStructure splitLegs.toStratifiedSpace}
    (hφ : φ ∈ splitLegs.charts)
    {ψ : BasicChart ConicallySmoothStructure (coneFiniteSet Bool).toStratifiedSpace}
    (hψ : ψ ∈ (coneFiniteSet Bool).charts)
    {g : (E × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier →
      EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier}
    {U : Set ((E × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier)}
    (hg : ∀ z ∈ U, (ψ.map (g z) : OpenCone Bool) = φ.map (z.1.2, z.2)) :
    conicallySmoothLevel.SmoothOn φ.str ψ.str (E × EuclideanSpace ℝ (Fin φ.dim))
      (EuclideanSpace ℝ (Fin ψ.dim)) U g := by
  have := splitLegs.str.compactSpace_link hφ
  have : Nonempty (EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier) := ⟨(0, OpenCone.apex)⟩
  have h := smoothOn_of_readings (a := (coneFiniteSet Bool).str) (a' := splitLegs.str)
    (u := (fun x => x : splitLegs.carrier → (coneFiniteSet Bool).carrier)) exists_reading_at hφ hψ
    (g := Function.invFun ψ.map ∘ φ.map) (U := φ.map ⁻¹' range ψ.map) fun z hz =>
      Function.invFun_eq hz
  refine (h.comp (smoothOn_base φ.str (U := U)
    (u := fun p : E × EuclideanSpace ℝ (Fin φ.dim) => p.2) isOpen_univ contDiff_snd.contDiffOn
    (mapsTo_univ _ _)) fun z hz => ⟨g z, hg z hz⟩).congr fun z hz =>
      ((coneFiniteSet Bool).str.isOpenEmbedding_map hψ).injective ((hg z hz).trans ?_)
  exact (Function.invFun_eq (⟨g z, hg z hz⟩ : φ.map (z.1.2, z.2) ∈ range ψ.map)).symm

/-- The identity from the half-lines in one stratum to those in two is conically smooth in all
charts, also with parameters. -/
theorem smoothOn_splitLegs_symm
    {φ : BasicChart ConicallySmoothStructure splitLegs.toStratifiedSpace}
    (hφ : φ ∈ splitLegs.charts)
    {ψ : BasicChart ConicallySmoothStructure (coneFiniteSet Bool).toStratifiedSpace}
    (hψ : ψ ∈ (coneFiniteSet Bool).charts)
    {g : (E × EuclideanSpace ℝ (Fin ψ.dim)) × OpenCone ψ.link.carrier →
      EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier}
    {U : Set ((E × EuclideanSpace ℝ (Fin ψ.dim)) × OpenCone ψ.link.carrier)}
    (hg : ∀ z ∈ U, (φ.map (g z) : OpenCone Bool) = ψ.map (z.1.2, z.2)) :
    conicallySmoothLevel.SmoothOn ψ.str φ.str (E × EuclideanSpace ℝ (Fin ψ.dim))
      (EuclideanSpace ℝ (Fin φ.dim)) U g := by
  have := (coneFiniteSet Bool).str.compactSpace_link hψ
  have : Nonempty (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) := ⟨(0, OpenCone.apex)⟩
  have h := smoothOn_readings_symm (a := (coneFiniteSet Bool).str) (a' := splitLegs.str)
    (u := (fun x => x : splitLegs.carrier → (coneFiniteSet Bool).carrier)) Function.injective_id
    exists_reading_at hφ hψ
    (g := Function.invFun φ.map ∘ ψ.map) (U := ψ.map ⁻¹' range φ.map) fun z hz =>
      Function.invFun_eq hz
  refine (h.comp (smoothOn_base ψ.str (U := U)
    (u := fun p : E × EuclideanSpace ℝ (Fin ψ.dim) => p.2) isOpen_univ contDiff_snd.contDiffOn
    (mapsTo_univ _ _)) fun z hz => ⟨g z, hg z hz⟩).congr fun z hz =>
      (splitLegs.str.isOpenEmbedding_map hφ).injective ((hg z hz).trans ?_)
  exact (Function.invFun_eq (⟨g z, hg z hz⟩ : ψ.map (z.1.2, z.2) ∈ range φ.map)).symm

end Supplements

end
