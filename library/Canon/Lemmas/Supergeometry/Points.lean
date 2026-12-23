import Canon.Lemmas.Manifold.SuperPoint.Grassmann
import Canon.Supergeometry.ModuleSheaf

/-!
# Points of supermanifolds

A chart chosen at `x₀` evaluates the functions on an open set at each of its points in the domain
of the chart, with values in the exterior algebra.  These evaluations separate functions, and a
compatible choice of values that is locally that of functions is that of exactly one function.

## Main results

* `Supermanifold.chartEval`: the evaluations.
* `Supermanifold.ext_chartEval`: they separate functions.
* `Supermanifold.existsUnique_chartEval`: functions glue from their values.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold

variable (S : Supermanifold.{u})

/-- Every point of a supermanifold lies in the domain of a trivialisation. -/
theorem exists_trivialization (x₀ : S.space) : ∃ t : Trivialization S, x₀ ∈ t.domain := by
  obtain ⟨U, W, e, hx, φ, hc, hp, hr⟩ := S.locallyTrivial x₀
  exact ⟨⟨U, W, e, fun V h => AlgEquiv.ofRingEquiv (f := φ V h) fun r => (congrArg (φ V h)
    (((S.restrict _).toAlgHom.comp S.constants).commutes r).symm).trans (hc V h r), hp, hr⟩, hx⟩

/-- The trivialisation chosen at `x₀`. -/
def trivializationAt (x₀ : S.space) : Trivialization S := (S.exists_trivialization x₀).choose

/-- The domain of the chart chosen at `x₀`. -/
def chartDomain (x₀ : S.space) : Opens S.space := (S.trivializationAt x₀).domain

/-- The image of the chart chosen at `x₀`. -/
def chartImage (x₀ : S.space) : Opens (EuclideanSpace ℝ (Fin S.evenDim)) :=
  (S.trivializationAt x₀).image

/-- The chart chosen at `x₀`. -/
def chartMap (x₀ : S.space) : S.chartDomain x₀ ≃ₜ S.chartImage x₀ := (S.trivializationAt x₀).chart

/-- The chart at `x₀` contains `x₀`. -/
theorem mem_chartDomain (x₀ : S.space) : x₀ ∈ S.chartDomain x₀ :=
  (S.exists_trivialization x₀).choose_spec

/-- The trivialisation over the chart chosen at `x₀`. -/
def chartTriv (x₀ : S.space) :
    ∀ V : Opens (EuclideanSpace ℝ (Fin S.evenDim)), V ≤ S.chartImage x₀ →
      (S.functions (chartPreimage (S.chartMap x₀) V) ≃ₐ[ℝ]
        grassmannFunctions S.evenDim S.oddDim V) :=
  (S.trivializationAt x₀).triv

/-- The trivialisation respects parity. -/
theorem chartTriv_parity (x₀ : S.space) (V) (h : V ≤ S.chartImage x₀)
    (a : S.functions (chartPreimage (S.chartMap x₀) V)) :
    (S.chartTriv x₀ V h ((S.functions _).parity a)).1 =
      grassmannParity (S.chartTriv x₀ V h a).1 :=
  (S.trivializationAt x₀).triv_parity V h a

/-- The trivialisation respects restriction. -/
theorem chartTriv_restrict (x₀ : S.space) (V V') (h : V ≤ V') (h' : V' ≤ S.chartImage x₀)
    (a : S.functions (chartPreimage (S.chartMap x₀) V')) (z : V) :
    (S.chartTriv x₀ V (h.trans h')
        (S.restrict (chartPreimage_mono (S.chartMap x₀) h) a)).1 z =
      (S.chartTriv x₀ V' h' a).1 ⟨z.1, h z.2⟩ :=
  (S.trivializationAt x₀).triv_restrict V V' h h' a z

/-- The coordinates of the points of `V` in the chart at `x₀`. -/
def chartCoords (x₀ : S.space) (V : Opens S.space) : Opens (EuclideanSpace ℝ (Fin S.evenDim)) :=
  ⟨Subtype.val '' ((fun z => ((S.chartMap x₀).symm z).1) ⁻¹' V),
    (S.chartImage x₀).2.isOpenMap_subtype_val _
      (V.2.preimage (continuous_subtype_val.comp (S.chartMap x₀).symm.continuous))⟩

/-- The coordinates of a set lie in the image of the chart. -/
theorem chartCoords_le (x₀ : S.space) (V : Opens S.space) :
    S.chartCoords x₀ V ≤ S.chartImage x₀ := by
  rintro _ ⟨z, -, rfl⟩
  exact z.2

/-- Larger sets have larger coordinates. -/
theorem chartCoords_mono (x₀ : S.space) {V V' : Opens S.space} (h : V ≤ V') :
    S.chartCoords x₀ V ≤ S.chartCoords x₀ V' :=
  Set.image_mono fun _ hz => h hz

/-- The points with coordinates in those of `V` lie in `V`. -/
theorem chartPreimage_chartCoords_le (x₀ : S.space) (V : Opens S.space) :
    chartPreimage (S.chartMap x₀) (S.chartCoords x₀ V) ≤ V := by
  rintro _ ⟨p, ⟨z, hz, hzp⟩, rfl⟩
  obtain rfl : z = S.chartMap x₀ p := Subtype.ext hzp
  simpa using hz

/-- The coordinates of a point of `V` in the chart at `x₀`. -/
def chartPoint (x₀ : S.space) {V : Opens S.space} {p : S.space} (hp : p ∈ S.chartDomain x₀)
    (hpV : p ∈ V) : S.chartCoords x₀ V :=
  ⟨(S.chartMap x₀ ⟨p, hp⟩).1, S.chartMap x₀ ⟨p, hp⟩, by simpa using hpV, rfl⟩

/-- The point `p` of `V` lies in the set of points with coordinates in those of `V`. -/
theorem mem_chartPreimage_chartCoords (x₀ : S.space) {V : Opens S.space} {p : S.space}
    (hp : p ∈ S.chartDomain x₀) (hpV : p ∈ V) :
    p ∈ chartPreimage (S.chartMap x₀) (S.chartCoords x₀ V) :=
  ⟨⟨p, hp⟩, (S.chartPoint x₀ hp hpV).2, rfl⟩

/-- **Evaluation at a point** in the chart chosen at `x₀`. -/
def chartEval (x₀ : S.space) {V : Opens S.space} {p : S.space} (hp : p ∈ S.chartDomain x₀)
    (hpV : p ∈ V) : S.functions V →ₐ[ℝ] ExteriorAlgebra ℝ (Fin S.oddDim → ℝ) :=
  (Pi.evalAlgHom ℝ (fun _ : S.chartCoords x₀ V => ExteriorAlgebra ℝ (Fin S.oddDim → ℝ))
      (S.chartPoint x₀ hp hpV)).comp
    ((Subalgebra.val _).comp
      ((S.chartTriv x₀ _ (S.chartCoords_le x₀ V)).toAlgHom.comp
        (S.restrict (S.chartPreimage_chartCoords_le x₀ V)).toAlgHom))

/-- Evaluation commutes with restriction. -/
theorem chartEval_restrict (x₀ : S.space) {V V' : Opens S.space} (h : V ≤ V') {p : S.space}
    (hp : p ∈ S.chartDomain x₀) (hpV : p ∈ V) (a : S.functions V') :
    S.chartEval x₀ hp hpV (S.restrict h a) = S.chartEval x₀ hp (h hpV) a := by
  have e : S.restrict (S.chartPreimage_chartCoords_le x₀ V) (S.restrict h a) =
      S.restrict (chartPreimage_mono (S.chartMap x₀) (S.chartCoords_mono x₀ h))
        (S.restrict (S.chartPreimage_chartCoords_le x₀ V') a) := by
    rw [S.restrict_restrict, S.restrict_restrict]
  show (S.chartTriv x₀ _ (S.chartCoords_le x₀ V)
    (S.restrict (S.chartPreimage_chartCoords_le x₀ V) (S.restrict h a))).1 _ = _
  rw [e]
  exact S.chartTriv_restrict x₀ _ _ (S.chartCoords_mono x₀ h) (S.chartCoords_le x₀ V') _ _

/-- Evaluation respects parity. -/
theorem chartEval_parity (x₀ : S.space) {V : Opens S.space} {p : S.space}
    (hp : p ∈ S.chartDomain x₀) (hpV : p ∈ V) (a : S.functions V) :
    S.chartEval x₀ hp hpV ((S.functions V).parity a) =
      CliffordAlgebra.involute (S.chartEval x₀ hp hpV a) := by
  show (S.chartTriv x₀ _ (S.chartCoords_le x₀ V)
    (S.restrict (S.chartPreimage_chartCoords_le x₀ V) ((S.functions V).parity a))).1 _ = _
  rw [(S.restrict _).map_parity, S.chartTriv_parity]
  rfl

/-- **Evaluations separate functions.** -/
theorem ext_chartEval {V : Opens S.space} {a b : S.functions V}
    (h : ∀ x₀ p (hp : p ∈ S.chartDomain x₀) (hpV : p ∈ V),
      S.chartEval x₀ hp hpV a = S.chartEval x₀ hp hpV b) : a = b := by
  let U : V → Opens S.space := fun x => chartPreimage (S.chartMap x.1) (S.chartCoords x.1 V)
  have hU : ∀ x, U x ≤ V := fun x => S.chartPreimage_chartCoords_le x.1 V
  have hV : V = iSup U := le_antisymm (fun p hp => Opens.mem_iSup.2
    ⟨⟨p, hp⟩, S.mem_chartPreimage_chartCoords p (S.mem_chartDomain p) hp⟩) (iSup_le hU)
  have heq : ∀ x, S.restrict (hU x) a = S.restrict (hU x) b := fun x => by
    refine (S.chartTriv x.1 _ (S.chartCoords_le x.1 V)).injective (Subtype.ext (funext ?_))
    rintro ⟨_, z, hz, rfl⟩
    have key := h x.1 ((S.chartMap x.1).symm z).1 ((S.chartMap x.1).symm z).2 hz
    have e : S.chartPoint x.1 ((S.chartMap x.1).symm z).2 hz = ⟨z.1, z, hz, rfl⟩ :=
      Subtype.ext (show (S.chartMap x.1 _).1 = z.1 from
        congrArg (fun w => w.1) ((S.chartMap x.1).apply_symm_apply z))
    exact (congrArg ((S.chartTriv x.1 _ (S.chartCoords_le x.1 V) (S.restrict (hU x) a)).1) e.symm
      ).trans (key.trans
        (congrArg ((S.chartTriv x.1 _ (S.chartCoords_le x.1 V) (S.restrict (hU x) b)).1) e))
  obtain ⟨c, -, hc⟩ := S.glue U (fun x => S.restrict (hU x) a) fun i j => by
    rw [S.restrict_restrict, S.restrict_restrict]
  have ha := hc (S.restrict hV.ge a) fun x => by rw [S.restrict_restrict]
  have hb := hc (S.restrict hV.ge b) fun x => by rw [S.restrict_restrict, heq]
  have := congrArg (S.restrict hV.le) (ha.trans hb.symm)
  rwa [S.restrict_restrict, S.restrict_restrict, S.restrict_refl, S.restrict_refl] at this

/-- **Functions glue from their values**: values which near each point are those of a function
are those of exactly one function. -/
theorem existsUnique_chartEval (V : Opens S.space)
    (c : ∀ x₀ p, p ∈ S.chartDomain x₀ → p ∈ V → ExteriorAlgebra ℝ (Fin S.oddDim → ℝ))
    (h : ∀ p ∈ V, ∃ (W : Opens S.space) (hW : W ≤ V) (a : S.functions W), p ∈ W ∧
      ∀ x₀ q (hq : q ∈ S.chartDomain x₀) (hqW : q ∈ W),
        S.chartEval x₀ hq hqW a = c x₀ q hq (hW hqW)) :
    ∃! a : S.functions V, ∀ x₀ q (hq : q ∈ S.chartDomain x₀) (hqV : q ∈ V),
      S.chartEval x₀ hq hqV a = c x₀ q hq hqV := by
  choose W hW a hpW ha using h
  let U : V → Opens S.space := fun x => W x.1 x.2
  have hV : V = iSup U := le_antisymm (fun p hp => Opens.mem_iSup.2 ⟨⟨p, hp⟩, hpW p hp⟩)
    (iSup_le fun x => hW x.1 x.2)
  obtain ⟨g, hg, -⟩ := S.glue U (fun x => a x.1 x.2) fun i j =>
      S.ext_chartEval fun x₀ q hq hqV => by
    rw [S.chartEval_restrict, S.chartEval_restrict, ha, ha]
  refine ⟨S.restrict hV.le g, fun x₀ q hq hqV => ?_, fun b hb => S.ext_chartEval
    fun x₀ q hq hqV => ?_⟩
  all_goals
    have hq' : q ∈ U ⟨q, hqV⟩ := hpW q hqV
    have e := congrArg (S.chartEval x₀ hq hq') (hg ⟨q, hqV⟩)
    rw [S.chartEval_restrict, ha] at e
    rw [S.chartEval_restrict]
  · exact e
  · rw [hb, e]

/-- The augmentation of the value of a function is nonzero when the function is a unit. -/
theorem algebraMapInv_chartEval_ne_zero (x₀ : S.space) {V : Opens S.space} {p : S.space}
    (hp : p ∈ S.chartDomain x₀) (hpV : p ∈ V) {a : S.functions V} (ha : IsUnit a) :
    ExteriorAlgebra.algebraMapInv (S.chartEval x₀ hp hpV a) ≠ 0 :=
  ((ha.map (S.chartEval x₀ hp hpV)).map ExteriorAlgebra.algebraMapInv).ne_zero

end Supermanifold

end
