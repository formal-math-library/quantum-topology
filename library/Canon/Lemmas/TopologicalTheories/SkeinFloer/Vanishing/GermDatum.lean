/-
Oriented local data at the critical points of a family of charts.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.MorseCoordinates
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.OrientationNaturality

/-!
# Oriented local data

At a critical point `z` of a family an oriented datum is a neighbourhood, a function `η` on it
with `gen = ∑ (ηᵢ) ^ 2`, vanishing at the critical points, and a continuous square root of the
projection ratio whose value at `z` is the orienting root of the derivative of `η`.  The generator
of the stalk of the vanishing cycles is read off from such a datum.

## Main definitions

* `FarTopology.SkeinFloer.OrientedDatum`.

## Main results

* `FarTopology.SkeinFloer.MorseCoordinates.exists_orientedDatum`: existence, good at nearby points.
* `FarTopology.SkeinFloer.OrientedDatum.root_eq_mul`: two roots differ near the point by a sign.
-/

open Matrix Set Filter Topology TopologicalSpace

noncomputable section

namespace FarTopology.SkeinFloer

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : PairData V} {k m : ℕ}

/-- An oriented datum at a critical point. -/
structure OrientedDatum (c : ChartFamily L) (e : Fin L.halfDim ≃ Fin m ⊕ Fin k)
    (ν : V → V [⋀^Fin k]→ₗ[ℂ] ℂ) (z : c.crit) where
  /-- The function. -/
  coord : Coord c.paramDim × Coord L.halfDim → Fin m → ℂ
  /-- The neighbourhood. -/
  nhd : Opens c.base
  /-- The point is in it. -/
  mem : z.1 ∈ nhd
  /-- The root. -/
  root : C(nhd, ℂ)
  /-- The function is holomorphic. -/
  analyticAt_coord : ∀ w ∈ nhd, AnalyticAt ℂ coord w.1
  /-- The generating function is its sum of squares. -/
  gen_eq : ∀ w ∈ nhd, c.gen w.1 = ∑ i, coord w.1 i ^ 2
  /-- It vanishes at critical points. -/
  coord_eq_zero : ∀ z' : c.crit, z'.1 ∈ nhd → coord z'.1.1 = 0
  /-- The root is a square root of the ratio. -/
  root_sq : ∀ w : nhd, root w ^ 2 = projectionRatio L c.map c.gen w.1.1
  /-- The root has no zero. -/
  root_ne_zero : ∀ w : nhd, root w ≠ 0
  /-- The root at the point is the orienting root. -/
  root_eq : root ⟨z.1, mem⟩ = c.orientingRoot e ν z (coordDerivMatrix coord z.1.1)

namespace OrientedDatum

variable {c : ChartFamily L} {e : Fin L.halfDim ≃ Fin m ⊕ Fin k}
  {ν : V → V [⋀^Fin k]→ₗ[ℂ] ℂ} {z : c.crit}

/-- A datum on a smaller neighbourhood. -/
def restrict (D : OrientedDatum c e ν z) (W : Opens c.base) (hW : W ≤ D.nhd) (hz : z.1 ∈ W) :
    OrientedDatum c e ν z where
  coord := D.coord
  nhd := W
  mem := hz
  root := D.root.comp ⟨Set.inclusion hW, continuous_inclusion hW⟩
  analyticAt_coord w hw := D.analyticAt_coord w (hW hw)
  gen_eq w hw := D.gen_eq w (hW hw)
  coord_eq_zero z' hz' := D.coord_eq_zero z' (hW hz')
  root_sq w := D.root_sq ⟨w.1, hW w.2⟩
  root_ne_zero w := D.root_ne_zero ⟨w.1, hW w.2⟩
  root_eq := D.root_eq

/-- Two roots related by a sign at the point are related by it nearby. -/
theorem root_eq_mul (D D' : OrientedDatum c e ν z) {ε : ℂ} (hε : ε ^ 2 = 1)
    (h : D'.root ⟨z.1, D'.mem⟩ = ε * D.root ⟨z.1, D.mem⟩) :
    ∃ W : Opens c.base, z.1 ∈ W ∧ ∃ (h₁ : W ≤ D.nhd) (h₂ : W ≤ D'.nhd),
      ∀ (w : c.base) (hw : w ∈ W), D'.root ⟨w, h₂ hw⟩ = ε * D.root ⟨w, h₁ hw⟩ := by
  let g : ↥(D.nhd ⊓ D'.nhd) → ℂ := fun w =>
    D'.root ⟨w.1, w.2.2⟩ + ε * D.root ⟨w.1, w.2.1⟩
  have hg : Continuous g := by fun_prop
  have h0 : g ⟨z.1, D.mem, D'.mem⟩ ≠ 0 := by
    simp only [g, h, ← two_mul]
    exact mul_ne_zero two_ne_zero (mul_ne_zero (by rintro rfl; simp at hε) (D.root_ne_zero _))
  refine ⟨⟨Subtype.val '' {w | g w ≠ 0}, (D.nhd ⊓ D'.nhd).isOpen.isOpenMap_subtype_val _
    (isOpen_ne_fun hg continuous_const)⟩, ⟨_, h0, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨w, -, rfl⟩; exact w.2.1
  · rintro _ ⟨w, -, rfl⟩; exact w.2.2
  · rintro _ ⟨w, hw, rfl⟩
    have hsq : D'.root ⟨w.1, w.2.2⟩ ^ 2 = (ε * D.root ⟨w.1, w.2.1⟩) ^ 2 := by
      rw [mul_pow, hε, one_mul, D'.root_sq, D.root_sq]
    exact (sq_eq_sq_iff_eq_or_eq_neg.1 hsq).resolve_right fun he =>
      hw (by simp only [g, he, neg_add_cancel])

/-- A datum pulled back along a map of families. -/
def pullback {c' : ChartFamily L} (g : ChartFamily.Hom c' c) {z : c'.crit}
    (D : OrientedDatum c e ν (g.critMap z)) : OrientedDatum c' e ν z where
  coord w := D.coord (g.param w.1, w.2)
  nhd := (Opens.map g.baseMap).obj D.nhd
  mem := D.mem
  root := ⟨fun w => D.root ⟨g.baseMap w.1, w.2⟩, D.root.continuous.comp
    ((g.baseMap.hom.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  analyticAt_coord w hw := by
    have hp : AnalyticAt ℂ
        (fun u : Coord c'.paramDim × Coord L.halfDim => (g.param u.1, u.2)) w.1 := by
      refine AnalyticAt.prod ?_ analyticAt_snd
      exact (g.analyticOn_param _ w.2).comp
        (f := fun u : Coord c'.paramDim × Coord L.halfDim => (u.1, u.2, (0 : Coord L.halfDim)))
        (analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const))
    exact AnalyticAt.comp (g := D.coord)
      (f := fun u : Coord c'.paramDim × Coord L.halfDim => (g.param u.1, u.2))
      (D.analyticAt_coord (g.baseMap w) hw) hp
  gen_eq w hw := (g.gen_eq w.1 w.2).trans (D.gen_eq _ hw)
  coord_eq_zero z' hz' := D.coord_eq_zero (g.critMap z') hz'
  root_sq w := (D.root_sq ⟨g.baseMap w.1, w.2⟩).trans (g.projectionRatio_eq w.1.2).symm
  root_ne_zero w := D.root_ne_zero _
  root_eq := by
    rw [g.coordDerivMatrix_comp (D.analyticAt_coord _ D.mem).differentiableAt,
      ← g.orientingRoot_critMap]
    exact D.root_eq

end OrientedDatum

variable {c : ChartFamily L} {l : ℕ} {e : Fin L.halfDim ≃ Fin m ⊕ Fin k}
  {ν : V → V [⋀^Fin k]→ₗ[ℂ] ℂ} {X : Set V}

/-- **Oriented data exist**: one neighbourhood and root serve all nearby critical points. -/
theorem MorseCoordinates.exists_orientedDatum [CompleteSpace V] (M : MorseCoordinates c l m)
    (hν : IsOrientingForm L e X ν) (z : c.crit)
    (hz : z.1.1 ∈ M.chart.target) (hzX : ∀ᶠ z' in 𝓝 z, c.critPoint z' ∈ X) :
    ∃ (W : Opens c.base) (r : C(W, ℂ)), z.1 ∈ W ∧ (∀ w ∈ W, w.1 ∈ M.chart.target) ∧
      ∀ z' : c.crit, z'.1 ∈ W →
        ∃ D : OrientedDatum c e ν z', D.coord = M.coord ∧ D.nhd = W ∧ HEq D.root r := by
  obtain ⟨s, hs, hs'⟩ := M.exists_orientedRoot (e := e) hν z hz hzX
  obtain ⟨O, hO, hOo, hzO⟩ := eventually_nhds_iff.1 hs'
  obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hOo
  have htgt : ∀ᶠ w in 𝓝 z.1, w.1 ∈ M.chart.target :=
    continuous_subtype_val.continuousAt.eventually_mem (M.chart.open_target.mem_nhds hz)
  obtain ⟨S, hS, hSo, hzS⟩ :=
    eventually_nhds_iff.1 ((hs.and (hO'.eventually_mem hzO)).and htgt)
  let r : C(↥(⟨S, hSo⟩ : Opens c.base), ℂ) := ⟨fun w => s w.1, continuous_iff_continuousAt.2
    fun w => (hS _ w.2).1.1.1.comp continuous_subtype_val.continuousAt⟩
  refine ⟨⟨S, hSo⟩, r, hzS, fun w hw => (hS w hw).2, fun z' h => ?_⟩
  refine ⟨⟨M.coord, ⟨S, hSo⟩, h, r, fun w hw => M.analyticAt_coord (hS w hw).2, fun w hw => ?_,
    fun z'' h'' => M.coord_eq_zero (hS _ h'').2 z''.2, fun w => (hS _ w.2).1.1.2.2,
    fun w => (hS _ w.2).1.1.2.1, (hO z' (hS _ h).1.2).2⟩, rfl, rfl, HEq.rfl⟩
  exact (congrArg c.gen (M.chart.right_inv (hS w hw).2)).symm.trans
    (M.gen_eq _ (M.chart.map_target (hS w hw).2))

end FarTopology.SkeinFloer

end
