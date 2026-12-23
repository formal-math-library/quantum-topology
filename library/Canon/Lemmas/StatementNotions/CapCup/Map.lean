/-
The map of the cobordism that caps a pair of parallels off and bears it anew.
-/
import Canon.Lemmas.Lasagna.CableBraid.Reduction.BraidFrames
import Canon.Lemmas.Lasagna.DiagramReindex
import Canon.Lemmas.Lasagna.UnitBall.Radial
import Canon.Lemmas.StatementNotions.CapCup

/-!
# The cobordism `⌣ ∘ ⌢` has one map

The points and the framing determine the cobordism `⌣ ∘ ⌢`: each of its parts reaches one of the two
spheres, where the cable gives the orientation.  It consists of annuli, so that it keeps bidegrees.

## Main results

* `StatementNotions.IsCapCup.of_evaluate_eq`: two such cobordisms act in the same way.
* `StatementNotions.IsCapCup.degree_eq`: they keep bidegrees.
-/

open scoped Manifold ContDiff DirectSum RealInnerProductSpace
open Lasagna Metric Set AlgebraicTopology

noncomputable section

namespace StatementNotions

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}

/-- Two surfaces that cross the unit sphere along one link agree in orientation there. -/
theorem agreeAt_of_crosses_standard {K : SphereLink} {S S' : Surface (𝓡 4) E4}
    (hS : S.Crosses Ball.standard K) (hS' : S'.Crosses Ball.standard K)
    {v : TangentBundle (𝓡 3) (sphere (0 : E4) 1)} (hv : v ∈ K.tangents) :
    S.AgreeAt S' (v.proj : E4) := by
  obtain ⟨a, ha, hm⟩ := hS.2.1 v hv
  obtain ⟨a', ha', hm'⟩ := hS'.2.1 v hv
  have hid : ∀ b : E4, mfderiv (𝓡 4) (𝓡 4) Ball.standard.toFun (v.proj : E4) b = b := fun b => by
    rw [show Ball.standard.toFun = id from rfl, mfderiv_id]
    rfl
  rw [hid] at hm hm'
  refine ⟨a, a', (tangentMap (𝓡 3) (𝓡 4) Ball.standard.sphereMap v).2,
    innerSL ℝ (v.proj : E4), hm, hm', inner_sphereVec v, ?_, ?_⟩
  · exact ha.trans_eq (real_inner_comm _ _)
  · exact ha'.trans_eq (real_inner_comm _ _)

/-- A point of a strand lies on the cable, with a vector along it. -/
theorem exists_mem_tangents (T : Knot.Tube L) (a : Strand k) (t : ℝ) :
    ∃ v ∈ (cable T k).tangents, v.proj = T a.1 (t, a.point) := by
  refine ⟨_, ⟨a, a.direction * t, 1, one_pos, rfl⟩, ?_⟩
  show T a.1 (a.direction * (a.direction * t), a.point) = _
  rw [← mul_assoc]
  rcases a.direction_eq with h | h <;> simp [h]

/-- **The orientation of the cobordism is determined** by its points: each of its parts reaches one
of the two spheres, where the cable gives it. -/
theorem IsCapCup.frames_eq
    {E E' : Diagram (fun _ : Unit => cable T (addPair k i)) (cable T (addPair k i))}
    (h : IsCapCup T i E) (h' : IsCapCup T i E') : E.surface.frames = E'.surface.frames := by
  obtain ⟨hb, hc, -⟩ := h
  obtain ⟨hb', hc', -⟩ := h'
  refine Surface.frames_eq_of_carrier_eq (hc.trans hc'.symm) fun x hx => ?_
  have inner : ∀ (a : Strand (addPair k i)) (t : ℝ),
      E.surface.AgreeAt E'.surface ((1 / 2 : ℝ) • (T a.1 (t, a.point) : E4)) := fun a t => by
    obtain ⟨v, hv, e⟩ := exists_mem_tangents T a t
    exact e ▸ agreeAt_of_crosses hb hb' (E.crosses' ()) (E'.crosses' ()) hv
  have outer : ∀ (a : Strand (addPair k i)) (t : ℝ),
      E.surface.AgreeAt E'.surface (T a.1 (t, a.point) : E4) := fun a t => by
    obtain ⟨v, hv, e⟩ := exists_mem_tangents T a t
    exact e ▸ agreeAt_of_crosses_standard E.crosses_standard' E'.crosses_standard' hv
  have arc : ∀ (r : ℝ → ℝ) (t s : ℝ), Continuous r → s ∈ Icc (0 : ℝ) 1 →
      pairAnnulus T k i r ⊆ E.surface.carrier →
      E.surface.AgreeAt E'.surface (r 0 • (T i (t, pairArc k i 0) : E4)) →
      ∃ C ⊆ E.surface.carrier, IsPreconnected C ∧ r s • (T i (t, pairArc k i s) : E4) ∈ C ∧
        ∃ y ∈ C, E.surface.AgreeAt E'.surface y := fun r t s hr hs hsub hy => by
    refine ⟨(fun u : ℝ => r u • (T i (t, pairArc k i u) : E4)) '' Icc 0 1, ?_,
      isPreconnected_Icc.image _ (Continuous.continuousOn ?_), mem_image_of_mem _ hs, _,
      mem_image_of_mem _ (left_mem_Icc.2 zero_le_one), hy⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact hsub ⟨t, u, hu, rfl⟩
    · exact hr.smul (continuous_subtype_val.comp ((T.contMDiff i).continuous.comp
        (continuous_const.prodMk (contDiff_pairArc k i).continuous)))
  rcases hc.subset hx with ⟨a, t, ρ, hρ, rfl⟩ | ⟨t, s, hs, rfl⟩ | ⟨t, s, hs, rfl⟩
  · refine ⟨(fun u : ℝ => u • (T a.1 (t, a.point) : E4)) '' Icc (1 / 2) 1, ?_,
      isPreconnected_Icc.image _ (Continuous.continuousOn (by fun_prop)), mem_image_of_mem _ hρ, _,
      mem_image_of_mem _ (right_mem_Icc.2 (by norm_num)), ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact hc.superset (.inl ⟨a, t, u, hu, rfl⟩)
    · have := outer (Strand.old i a) t
      rw [(Strand.old_spec k i a).2.1, one_smul] at *
      exact this
  · refine arc cappedRadius t s (by unfold cappedRadius; fun_prop) hs
      (fun y hy => hc.superset (.inr (.inl hy))) ?_
    have := inner (Strand.newPos k i) t
    rw [show cappedRadius 0 = 1 / 2 by simp [cappedRadius], (pairArc_ends k i).1]
    exact this
  · refine arc bornRadius t s (by unfold bornRadius; fun_prop) hs
      (fun y hy => hc.superset (.inr (.inr hy))) ?_
    have := outer (Strand.newPos k i) t
    rw [show bornRadius 0 = 1 by simp [bornRadius], one_smul, (pairArc_ends k i).1]
    exact this

/-- **The cobordism has one map**: any two drawings of `⌣ ∘ ⌢` act in the same way. -/
theorem IsCapCup.of_evaluate_eq {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N)
    {E E' : Diagram (fun _ : Unit => cable T (addPair k i)) (cable T (addPair k i))}
    (h : IsCapCup T i E) (h' : IsCapCup T i E') (d : ℤ × ℤ)
    (x : A.space (cable T (addPair k i)) d) :
    DirectSum.of (fun p => A.space (cable T (addPair k i)) p) (E.surface.degree N fun _ => d)
        (A.evaluate E (fun _ => d) fun _ => x) =
      DirectSum.of (fun p => A.space (cable T (addPair k i)) p) (E'.surface.degree N fun _ => d)
        (A.evaluate E' (fun _ => d) fun _ => x) :=
  A.of_evaluate_eq_of_eqOn E' E (fun _ p hp => (h.1 p hp).trans (h'.1 p hp).symm)
    (h'.2.1.trans h.2.1.symm) (h'.frames_eq h) (h'.2.2.trans h.2.2.symm) _ _

/-- The surface of the cobordism consists of annuli, so that it has Euler characteristic `0`. -/
theorem IsCapCup.eulerCharacteristic_eq
    {E : Diagram (fun _ : Unit => cable T (addPair k i)) (cable T (addPair k i))}
    (h : IsCapCup T i E) : eulerCharacteristic E.surface.carrier = 0 := by
  rw [h.2.1, ← tubeSheets_capCup]
  exact (tubeSheets_euler T _ _ _ zero_le_one (fun x => (contDiff_capCupCurve k i x).continuous.fst)
    (fun x => (contDiff_capCupCurve k i x).continuous.snd)
    (fun x u hu => lt_of_lt_of_le one_half_pos (capCupCurve_mem_Icc k i x hu).1)
    fun x y u hu v hv h1 h2 h3 => capCupCurve_injective k i hu hv h2 (Prod.ext h1 h3)).2.2

/-- The cobordism keeps all bidegrees. -/
theorem IsCapCup.degree_eq
    {E : Diagram (fun _ : Unit => cable T (addPair k i)) (cable T (addPair k i))}
    (h : IsCapCup T i E) (N : ℕ) (d : ℤ × ℤ) : (E.surface.degree N fun _ : Unit => d) = d := by
  simp [Surface.degree, h.eulerCharacteristic_eq]

end StatementNotions

end
