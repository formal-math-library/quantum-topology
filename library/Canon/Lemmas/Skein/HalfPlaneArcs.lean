/-
Two arcs leaving one boundary point of the half-plane, and the links they carry.
-/
import Canon.Lemmas.Skein.CrossArcs
import Canon.Lemmas.Skein.EndOrder
import Canon.Skein.MulticurveLink
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Two arcs at a boundary point of the half-plane

In the closed half-plane `{x | 0 ≤ x 0}` the origin and the points `(1, -1)` and `(1, 1)` are
marked, and the two segments from the origin to the other two points are arcs.  At the origin
the segment towards `(1, -1)` is clockwise from the other one.  A choice of the higher one, or
of none, makes them a link.
-/

open Set
open scoped Manifold ContDiff

namespace Skein.HalfPlaneArcs

open HomotopicMulticurves

noncomputable section

/-- The model vector space of the half-plane is a plane. -/
theorem fact_finrank : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_finrank

/-- The end `(1, -1)` (`true`) or `(1, 1)` of a segment. -/
def tip (b : Bool) : EuclideanSpace ℝ (Fin 2) := !₂[1, if b then -1 else 1]

/-- The marked points: the origin and the two tips. -/
def marked : Set (EuclideanHalfSpace 2) :=
  {x | x.val = 0 ∨ x.val = tip true ∨ x.val = tip false}

/-- The segment from the origin to a tip, constant outside `[0, 1]`. -/
def path (b : Bool) (t : ℝ) : EuclideanHalfSpace 2 :=
  ⟨(projIcc (0 : ℝ) 1 zero_le_one t : ℝ) • tip b, by
    simpa [tip] using (projIcc (0 : ℝ) 1 zero_le_one t).2.1⟩

/-- The points of a segment. -/
theorem path_val (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (path b t).val = t • tip b := by
  simp [path, projIcc_of_mem zero_le_one ht]

/-- A tip is not the origin. -/
theorem tip_ne_zero (b : Bool) : tip b ≠ 0 := fun h => by
  have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  simp [tip] at this

/-- The segment is smooth, with the tip as velocity. -/
theorem hasMFDerivWithinAt_path (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ 2) (path b) (Icc 0 1) t
      (ContinuousLinearMap.toSpanSingleton ℝ (tip b)) := by
  refine ⟨(Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_projIcc).smul continuous_const) _).continuousWithinAt,
    ?_⟩
  have h := ((hasDerivAt_id t).smul_const (tip b)).hasFDerivAt.hasFDerivWithinAt (s := Icc 0 1)
  simp only [one_smul] at h
  have h' : HasFDerivWithinAt (fun u => (path b u).val) (ContinuousLinearMap.toSpanSingleton ℝ
      (tip b)) (Icc 0 1) t := HasFDerivWithinAt.congr h (fun u hu => path_val b hu) (path_val b ht)
  exact h'.mono fun u hu => hu.1

/-- The segment is smooth. -/
theorem contMDiffOn_path (b : Bool) : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (path b) (Icc 0 1) := by
  have h : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (fun t : ℝ => t • tip b) (Icc 0 1) :=
    (contDiff_id.smul contDiff_const).contMDiff.contMDiffOn
  refine (((𝓡∂ 2).contMDiffOn_symm).comp h fun t ht => ?_).congr fun t ht => ?_
  · exact ⟨path b t, path_val b ht⟩
  · show path b t = (𝓡∂ 2).symm (t • tip b)
    rw [← path_val b ht]
    exact ((𝓡∂ 2).left_inv (path b t)).symm

/-- The velocity of a segment. -/
theorem mfderivWithin_path (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (path b) (Icc 0 1) t (1 : ℝ) = tip b := by
  rw [(hasMFDerivWithinAt_path b ht).mfderivWithin
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one t ht))]
  exact one_smul ℝ (tip b)

/-- The segment as an arc. -/
def arc (b : Bool) : MarkedCurve (𝓡∂ 2) (EuclideanHalfSpace 2) marked :=
  ⟨(false, path b), by
    refine ⟨fun h => absurd h Bool.false_ne_true, fun _ t => ?_, ?_, ?_, fun _ => ⟨?_, ?_⟩, ?_⟩
    · simp [path, projIcc_val]
    · rw [PlaneMarkedCurve.domain_false]; exact contMDiffOn_path b
    · intro t ht h
      rw [PlaneMarkedCurve.domain_false] at ht h
      exact tip_ne_zero b ((mfderivWithin_path b ht).symm.trans (by rw [h]; rfl))
    · exact Or.inl (by simp [path])
    · cases b
      · exact Or.inr (Or.inr (by simp [path]))
      · exact Or.inr (Or.inl (by simp [path]))
    · rintro t (h | ht) hm
      · exact Bool.false_ne_true h
      · have key : ∀ w : EuclideanSpace ℝ (Fin 2), (path b t).val = w → w 0 = t := fun w h => by
          rw [← h, path_val b (Ioo_subset_Icc_self ht)]; simp [tip]
        rcases hm with h | h | h <;> have := key _ h <;> simp [tip] at this <;>
          linarith [ht.1, ht.2]⟩

/-- The points of an arc. -/
theorem arc_apply (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((arc b).toFun t).val = t • tip b :=
  path_val b ht

/-- The vector along which an arc leaves. -/
theorem outward_arc (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (arc b).outward t = if t = 1 then -tip b else tip b := by
  have key : mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (arc b).toFun (MarkedCurve.domain (arc b).loop) t
      (1 : ℝ) = tip b := by
    rw [show (arc b).loop = false from rfl, PlaneMarkedCurve.domain_false]
    exact mfderivWithin_path b ht
  by_cases h1 : t = 1
  · rw [if_pos h1]
    exact (if_pos h1).trans (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => -v) key)
  · rw [if_neg h1]
    exact (if_neg h1).trans key

/-- The arcs are different. -/
theorem arc_ne : arc true ≠ arc false := fun e => by
  have h := congrArg (fun c : MarkedCurve (𝓡∂ 2) (EuclideanHalfSpace 2) marked =>
    (c.toFun 1).val 1) e
  simp only [arc_apply _ (right_mem_Icc.2 zero_le_one)] at h
  norm_num [tip] at h

/-- The arcs meet only at the origin. -/
theorem eq_zero_of_arc_eq {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (h : (arc true).toFun t = (arc false).toFun u) : t = 0 ∧ u = 0 := by
  have h' := congrArg Subtype.val h
  rw [arc_apply _ ht, arc_apply _ hu] at h'
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h'
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h'
  simp [tip] at h0 h1
  constructor <;> linarith

/-- An arc does not meet itself. -/
theorem injOn_arc (b : Bool) : InjOn (arc b).toFun (Icc 0 1) := by
  intro t ht u hu h
  have h' := congrArg Subtype.val h
  rw [arc_apply _ ht, arc_apply _ hu] at h'
  simpa [tip] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h'

open Classical in
/-- The two arcs form a transverse multicurve. -/
theorem transverse : IsTransverseMulticurve
    ({arc true, arc false} : Multiset (MarkedCurve (𝓡∂ 2) (EuclideanHalfSpace 2) marked)) := by
  intro p
  have hinj := CrossArcs.injOn_strands_pair rfl rfl arc_ne (injOn_arc _) (injOn_arc _) p
  refine ⟨fun s hs s' hs' hne => ?_, fun _ => le_trans (encard_le_encard_of_injOn
    (t := ({arc true, arc false} : Set _)) (fun s _ => CrossArcs.eq_or_eq_of_pair s.1) hinj)
    (le_of_eq (encard_pair arc_ne))⟩
  have key : ∀ {x y : MarkedCurve (𝓡∂ 2) (EuclideanHalfSpace 2) marked} {t u : ℝ}, x = arc true →
      y = arc false → t ∈ MarkedCurve.params x.loop → u ∈ MarkedCurve.params y.loop →
      x.toFun t = p → y.toFun u = p →
      p ∈ marked ∧ x.outward t = tip true ∧ y.outward u = tip false := by
    intro x y t u hx hy ht hu htp hup
    subst hx hy
    obtain ⟨rfl, rfl⟩ := eq_zero_of_arc_eq ht hu (htp.trans hup.symm)
    refine ⟨htp ▸ Or.inl (by simp [arc_apply]), ?_, ?_⟩ <;> simp [outward_arc]
  have hray : ¬SameRay ℝ (tip true) (tip false) := fun h => by
    obtain ⟨r, -, e⟩ := h.exists_pos_left (tip_ne_zero _) (tip_ne_zero _)
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e
    simp [tip] at h0 h1
    linarith
  have hdiff : s.1.1 ≠ s'.1.1 := fun h => hne (hinj hs hs' h)
  rcases CrossArcs.eq_or_eq_of_pair s.1 with e | e <;>
    rcases CrossArcs.eq_or_eq_of_pair s'.1 with e' | e'
  · exact absurd (e.trans e'.symm) hdiff
  · obtain ⟨hp, h1, h2⟩ := key e e' hs.1 hs'.1 hs.2 hs'.2
    exact ⟨fun _ => by rw [h1, h2]; exact hray, fun h => absurd hp h⟩
  · obtain ⟨hp, h1, h2⟩ := key e' e hs'.1 hs.1 hs'.2 hs.2
    exact ⟨fun _ => by rw [h1, h2]; exact fun h => hray h.symm, fun h => absurd hp h⟩
  · exact absurd (e.trans e'.symm) hdiff

open Classical in
/-- The link on the two arcs: with `some b` the arc to `tip b` is above the other one, with
`none` the two are simultaneous. -/
def link (top : Option Bool) : MulticurveLink (𝓡∂ 2) marked where
  curves := {arc true, arc false}
  transverse := transverse
  Over a b := (∃ p, a ∈ multicurveStrands _ p ∧ b ∈ multicurveStrands _ p) ∧
    ∀ c, top = some c → b.1.1 = arc c → a.1.1 = arc c
  mem_of_over _ _ h := h.1
  over_total p a ha b hb := by
    by_cases h : ∀ c, top = some c → b.1.1 = arc c → a.1.1 = arc c
    · exact Or.inl ⟨⟨p, ha, hb⟩, h⟩
    · push Not at h
      obtain ⟨c, hc, hb', -⟩ := h
      refine Or.inr ⟨⟨p, hb, ha⟩, fun c' hc' _ => ?_⟩
      rw [Option.some.inj (hc'.symm.trans hc)]
      exact hb'
  over_trans a b c := by
    rintro ⟨⟨p, ha, hb⟩, h₁⟩ ⟨⟨q, hb', hc⟩, h₂⟩
    exact ⟨⟨p, ha, (hb.2.symm.trans hb'.2 : p = q) ▸ hc⟩, fun d hd h => h₁ d hd (h₂ d hd h)⟩
  over_antisymm p hp a ha b hb _ _ := by
    refine CrossArcs.injOn_strands_pair rfl rfl arc_ne (injOn_arc _) (injOn_arc _) p ha hb ?_
    have key : ∀ {x y : MarkedCurve (𝓡∂ 2) (EuclideanHalfSpace 2) marked} {t u : ℝ},
        x = arc true → y = arc false → t ∈ MarkedCurve.params x.loop →
        u ∈ MarkedCurve.params y.loop → x.toFun t = p → y.toFun u = p → False := by
      intro x y t u hx hy ht hu htp hup
      subst hx hy
      obtain ⟨rfl, rfl⟩ := eq_zero_of_arc_eq ht hu (htp.trans hup.symm)
      exact hp (htp ▸ Or.inl (by simp [arc_apply]))
    rcases CrossArcs.eq_or_eq_of_pair a.1 with e | e <;>
      rcases CrossArcs.eq_or_eq_of_pair b.1 with e' | e'
    · exact e.trans e'.symm
    · exact (key e e' ha.1 hb.1 ha.2 hb.2).elim
    · exact (key e' e hb.1 ha.1 hb.2 ha.2).elim
    · exact e.trans e'.symm

/-- The origin. -/
def origin : EuclideanHalfSpace 2 := (arc true).toFun 0

/-- The origin is marked and on the boundary. -/
theorem origin_mem : origin ∈ marked ∧ origin ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  refine ⟨Or.inl (by simp [origin, arc_apply]), ?_⟩
  show (extChartAt (𝓡∂ 2) origin origin) ∈ frontier (range (𝓡∂ 2))
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  show ((0 : ℝ)) = (origin.val) 0
  simp [origin, arc_apply]

open Classical in
/-- The strands at the origin are the starts of the two arcs. -/
theorem mem_strands_origin {top : Option Bool} {x : (link top).curves × ℝ} :
    x ∈ multicurveStrands (link top).curves origin ↔ x.2 = 0 := by
  have key : ∀ (b : Bool) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → (arc b).toFun t = origin → t = 0 := by
    intro b t ht h
    have h' := congrArg (fun y : EuclideanHalfSpace 2 => y.val 0) h
    simp only [origin, arc_apply _ ht, arc_apply _ (left_mem_Icc.2 zero_le_one)] at h'
    simpa [tip] using h'
  have h0 : ∀ b, (arc b).toFun 0 = origin := fun b => Subtype.ext (by simp [origin, arc_apply])
  rcases CrossArcs.eq_or_eq_of_pair x.1 with e | e <;>
    refine ⟨fun h => key _ x.2 (show x.2 ∈ MarkedCurve.params (arc _).loop from e ▸ h.1) (e ▸ h.2),
      fun h => ⟨?_, ?_⟩⟩
      <;> rw [e, h]
  all_goals first | exact h0 _ | exact left_mem_Icc.2 zero_le_one

end

end Skein.HalfPlaneArcs
