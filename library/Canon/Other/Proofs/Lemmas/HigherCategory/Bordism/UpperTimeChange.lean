import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Kan
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TimePullback
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.UpperFrame
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Framed bordisms pulled back along changes of the upper times

A change of the times from the `i`-th on fixes the earlier times and changes the later ones
through these alone. A family along which the later times are submersive, except where the change
is locally a translation, pulls back along it, and its framing moves along: each vector gets the
earlier part of the shortest lift of the change of its later times. The moving is continuous, is
the identity where the change is a translation, and commutes with reindexing, so changes depending
on the parameter give paths of framed bordisms.

## Main definitions

* `Canon.Bordism.IsUpperTimeChange`: changes of the times from the `i`-th on along which a family
  can be pulled back with its framing.
* `Canon.Bordism.upperFrame`: the moved frame.
* `Canon.Bordism.StructuredFamily.upperPullback`: the framed family pulled back.
-/

open CategoryTheory Set Filter
open scoped ContDiff Topology

namespace Canon.Bordism

variable {n m m' l : ℕ} {k k' k₁ k₁' : Fin n → ℕ}
  {f : (Fin n → ℝ) × TopologicalSimplex l → Fin n → ℝ} {i : Fin n} {I : IntervalGrid k l}
  {J : IntervalGrid k' l} {M : Set (Point n l)}

/-- A change of the times from the `i`-th on along which the family `M` can be pulled back with a
framing: it fixes the earlier times, changes the later ones through these alone, and at each point
of the pullback either the family is submersive onto the later times or the change is a
translation nearby. -/
structure IsUpperTimeChange (f : (Fin n → ℝ) × TopologicalSimplex l → Fin n → ℝ) (i : Fin n)
    (I : IntervalGrid k l) (J : IntervalGrid k' l) (M : Set (Point n l)) : Prop where
  /-- It is smooth in the times, continuously in the parameter. -/
  smooth : IsSmoothAlongFibres f univ
  /-- It carries the box into the old one. -/
  mapsTo : MapsTo (fun x ↦ (f x, x.2)) J.box I.box
  /-- The earlier times are fixed. -/
  apply_of_lt : ∀ x, ∀ j < i, f x j = x.1 j
  /-- The later times only depend on themselves. -/
  congr : ∀ x y, x.2 = y.2 → (∀ j, i ≤ j → x.1 j = y.1 j) → ∀ j, i ≤ j → f x j = f y j
  /-- The family is submersive onto the later times or the change is nearby a translation. -/
  surjects_or_translation : ∀ p ∈ timePullback f J M,
    SurjectsOntoTimesFrom (verticalTangent M (timePoint f p)) i ∨
      ∀ᶠ x in 𝓝 (timeParam p), fibreDeriv f x = ContinuousLinearMap.id ℝ _
  /-- Over the new intervals the family is submersive onto the times from theirs on. -/
  submersive : ∀ p ∈ timePullback f J M, ∀ i' j,
    p.1.2 i' ∈ Icc ((J i').lo j p.2) ((J i').hi j p.2) →
      SurjectsOntoTimesFrom (verticalTangent M (timePoint f p)) i'

namespace IsUpperTimeChange

variable (h : IsUpperTimeChange f i I J M)
include h

/-- The derivative fixes the earlier times. -/
theorem fibreDeriv_of_lt (x : (Fin n → ℝ) × TopologicalSimplex l) (w : Fin n → ℝ) {j : Fin n}
    (hj : j < i) : fibreDeriv f x w j = w j := by
  let π : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have h₁ : HasFDerivAt (fun t ↦ f (t, x.2) j) (π.comp (fibreDeriv f x)) x.1 :=
    π.hasFDerivAt.comp x.1 (h.smooth.hasFDerivAt (mem_univ x))
  have h₂ : HasFDerivAt (fun t ↦ f (t, x.2) j) π x.1 :=
    π.hasFDerivAt.congr_of_eventuallyEq (.of_forall fun t ↦ h.apply_of_lt (t, x.2) j hj)
  exact DFunLike.congr_fun (h₁.unique h₂) w

/-- The derivative of the later times only sees the later times. -/
theorem fibreDeriv_eq_zero (x : (Fin n → ℝ) × TopologicalSimplex l) (w : Fin n → ℝ)
    (hw : ∀ j, i ≤ j → w j = 0) (j : Fin n) (hj : i ≤ j) : fibreDeriv f x w j = 0 := by
  have hγ : HasDerivAt (fun r : ℝ ↦ x.1 + r • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x.1
  have hF : HasFDerivAt (fun t ↦ f (t, x.2)) (fibreDeriv f x) (x.1 + (0 : ℝ) • w) := by
    simpa using h.smooth.hasFDerivAt (mem_univ x)
  have h₁ : HasDerivAt (fun r : ℝ ↦ f (x.1 + r • w, x.2)) (fibreDeriv f x w) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := fun t ↦ f (t, x.2)) (0 : ℝ) hF hγ
  have h₂ : (fun r : ℝ ↦ f (x.1 + r • w, x.2) j) = fun _ ↦ f x j := funext fun r ↦
    h.congr (x.1 + r • w, x.2) x rfl (fun j hj ↦ by simp [hw j hj]) j hj
  exact ((hasDerivAt_pi.1 h₁ j).congr_of_eventuallyEq
    (.of_forall fun r ↦ (congrFun h₂ r).symm)).unique (hasDerivAt_const (0 : ℝ) _)

/-- The later times of the derivative agree on vectors with the same later times. -/
theorem fibreDeriv_congr (x : (Fin n → ℝ) × TopologicalSimplex l) {w w' : Fin n → ℝ}
    (hw : ∀ j, i ≤ j → w j = w' j) {j : Fin n} (hj : i ≤ j) :
    fibreDeriv f x w j = fibreDeriv f x w' j := by
  have := h.fibreDeriv_eq_zero x (w - w') (fun j hj ↦ by simp [hw j hj]) j hj
  rwa [map_sub, Pi.sub_apply, sub_eq_zero] at this

/-- A change of the upper times is a change of times along which the family pulls back. -/
theorem isTimeChange : IsTimeChange f I J M where
  smooth := h.smooth
  mapsTo := h.mapsTo
  transverse p hp w := by
    rcases h.surjects_or_translation p hp with hs | ht
    · obtain ⟨a, ha, haw⟩ := hs w
      set v : Fin n → ℝ := fun j ↦ if i ≤ j then 0 else w j - a.2 j with hv
      refine ⟨a, ha, v, funext fun j ↦ ?_⟩
      by_cases hj : i ≤ j
      · simp [h.fibreDeriv_eq_zero _ v (fun j hj ↦ by simp [hv, hj]) j hj, haw j hj]
      · rw [Pi.add_apply, h.fibreDeriv_of_lt _ v (not_le.1 hj)]
        simp [hv, hj]
    · exact ⟨0, Submodule.zero_mem _, w, by simp [ht.self_of_nhds]⟩
  submersive p hp i' j hij w := by
    have hi' := h.submersive p hp i' j hij
    rcases h.surjects_or_translation p hp with hs | ht
    · set x := timeParam p
      set u : Fin n → ℝ := fun j ↦ if i ≤ j then fibreDeriv f x w j else w j with hu
      obtain ⟨a, ha, hau⟩ : ∃ a ∈ verticalTangent M (timePoint f p),
          (∀ j, i ≤ j → a.2 j = u j) ∧ ∀ j, i' ≤ j → a.2 j = u j := by
        rcases le_total i' i with hle | hle
        · obtain ⟨a, ha, hau⟩ := hi' u
          exact ⟨a, ha, fun j hj ↦ hau j (hle.trans hj), hau⟩
        · obtain ⟨a, ha, hau⟩ := hs u
          exact ⟨a, ha, hau, fun j hj ↦ hau j (hle.trans hj)⟩
      set e : Fin n → ℝ := fun j ↦ if i ≤ j then w j else a.2 j with he
      refine ⟨(a.1, e), ?_, fun j hj ↦ ?_⟩
      · have hde : fibreDeriv f x e = a.2 := funext fun j ↦ by
          by_cases hj : i ≤ j
          · rw [h.fibreDeriv_congr x (w' := w) (fun j hj ↦ by simp [he, hj]) hj, hau.1 j hj]
            simp [hu, hj]
          · rw [h.fibreDeriv_of_lt x e (not_le.1 hj)]
            simp [he, hj]
        show (a.1, fibreDeriv f x e) ∈ verticalTangent M (timePoint f p)
        rw [hde]
        exact ha
      · by_cases hj' : i ≤ j
        · simp [he, hj']
        · simp [he, hj', hau.2 j hj, hu]
    · obtain ⟨a, ha, haw⟩ := hi' w
      exact ⟨a, show (a.1, fibreDeriv f (timeParam p) a.2) ∈ verticalTangent M (timePoint f p) by
        simpa [ht.self_of_nhds] using ha, haw⟩

end IsUpperTimeChange

/-- A frame moved along a change of the times from the `i`-th on, for the times and parameter `x`
of the new point. -/
noncomputable def upperFrame (f : (Fin n → ℝ) × TopologicalSimplex l → Fin n → ℝ) (i : Fin n)
    (v : Fin n → Ambient n) (x : (Fin n → ℝ) × TopologicalSimplex l) : Fin n → Ambient n :=
  fun a ↦ upperMap i v (fibreDeriv f x) (v a)

/-- A frame does not move where the change is a translation. -/
theorem upperFrame_eq_self {v : Fin n → Ambient n} {x : (Fin n → ℝ) × TopologicalSimplex l}
    (h : fibreDeriv f x = ContinuousLinearMap.id ℝ _) : upperFrame f i v x = v := by
  funext a
  simp [upperFrame, h, upperMap_id]

section Framing

variable {a : SimplexCategory} {f : (Fin n → ℝ) × TopologicalSimplex a.len → Fin n → ℝ}
  {J : IntervalGrid k' a.len}

namespace StructuredFamily

variable {σ : StructuredFamily (framingStructure n) m k a}

/-- A point of a pullback is carried into the family. -/
theorem timePoint_mem_total (h : IsTimeChange f σ.family.intervals J σ.family.total)
    {p : Point n a.len} (hp : p ∈ (σ.family.timePullback f J h).total) :
    timePoint f p ∈ σ.family.total :=
  ((σ.family.total_timePullback h).le hp).2

/-- The moved frames of a framing of the family frame the pullback. -/
theorem exists_framing_upperPullback
    (h : IsUpperTimeChange f i σ.family.intervals J σ.family.total) :
    ∃ ψ : Framing (σ.family.timePullback f J h.isTimeChange).total,
      ∀ p : (σ.family.timePullback f J h.isTimeChange).total, ψ.vec p =
        upperFrame f i ((σ.str : Framing σ.family.total).vec
          ⟨timePoint f p, timePoint_mem_total h.isTimeChange p.2⟩) (timeParam p.1) := by
  set φ : Framing σ.family.total := σ.str
  set T := (σ.family.timePullback f J h.isTimeChange).total
  have hT : T = timePullback f J σ.family.total := σ.family.total_timePullback _
  let v : T → Fin n → Ambient n := fun p ↦
    φ.vec ⟨timePoint f p, timePoint_mem_total h.isTimeChange p.2⟩
  let D : T → (Fin n → ℝ) →L[ℝ] Fin n → ℝ := fun p ↦ fibreDeriv f (timeParam p.1)
  have hv : Continuous v := φ.continuous_vec.comp
    (((continuous_timePoint h.smooth).comp continuous_subtype_val).subtype_mk _)
  have hD : Continuous D :=
    (continuousOn_univ.1 (h.smooth.fibreDeriv isOpen_univ).continuousOn).comp
      (continuous_timeParam.comp continuous_subtype_val)
  have hspan : ∀ p : T, Submodule.span ℝ (range (v p)) =
      verticalTangent σ.family.total (timePoint f p) := fun p ↦ φ.span_eq _
  have hinj : ∀ p : T, Function.Injective (upperMap i (v p) (D p)) := fun p ↦
    upperMap_injective (h.fibreDeriv_eq_zero _)
  have hli : ∀ p : T, LinearIndependent ℝ fun b ↦ upperMap i (v p) (D p) (v p b) := fun p ↦
    (φ.linearIndependent _).map' _ (LinearMap.ker_eq_bot.2 (hinj p))
  refine ⟨{
    vec := fun p ↦ upperFrame f i (v p) (timeParam p.1)
    continuous_vec := continuous_pi fun b ↦ continuous_iff_continuousAt.2 fun p ↦ ?_
    linearIndependent := hli
    span_eq := fun p ↦ ?_ }, fun p ↦ rfl⟩
  · rcases h.surjects_or_translation p.1 (hT ▸ p.2) with hs | ht
    · exact continuousAt_upperMap hv.continuousAt hD.continuousAt ((hspan p).symm ▸ hs) b
    · refine ((continuous_apply b).comp hv).continuousAt.congr ?_
      filter_upwards [(continuous_timeParam.comp continuous_subtype_val).continuousAt.eventually ht]
        with q hq
      exact (congrFun (upperFrame_eq_self hq) b).symm
  · have htan : verticalTangent T p.1 = pullTangent f σ.family.total p.1 := by
      rw [hT]
      exact σ.family.isBordismFamily_total.verticalTangent_timePullback h.isTimeChange (hT ▸ p.2)
    obtain ⟨hfin, _⟩ := (σ.family.timePullback f J h.isTimeChange).isBordismFamily_total
      |>.finrank_verticalTangent p.2
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨b, rfl⟩
      rw [htan]
      rcases h.surjects_or_translation p.1 (hT ▸ p.2) with hs | ht
      · show LinearMap.id.prodMap (D p).toLinearMap (upperMap i (v p) (D p) (v p b)) ∈
          verticalTangent σ.family.total (timePoint f p.1)
        rw [prodMap_upperMap ((hspan p).symm ▸ hs) (fun w j hj ↦ h.fibreDeriv_of_lt _ w hj)
          (h.fibreDeriv_eq_zero _), ← hspan p]
        exact Submodule.add_mem _ (Submodule.subset_span (mem_range_self b)) (timesLift_mem _)
      · show LinearMap.id.prodMap (D p).toLinearMap (upperFrame f i (v p) (timeParam p.1) b) ∈
          verticalTangent σ.family.total (timePoint f p.1)
        rw [upperFrame_eq_self ht.self_of_nhds, show D p = _ from ht.self_of_nhds, ← hspan p]
        exact Submodule.subset_span ⟨b, by simp⟩
    · rw [hfin]
      exact (finrank_span_eq_card (hli p)).trans (Fintype.card_fin n)

/-- A framed family pulled back along a change of the times from the `i`-th on, with the moved
framing. -/
noncomputable def upperPullback (σ : StructuredFamily (framingStructure n) m k a)
    (f : (Fin n → ℝ) × TopologicalSimplex a.len → Fin n → ℝ) (i : Fin n)
    (J : IntervalGrid k' a.len)
    (h : IsUpperTimeChange f i σ.family.intervals J σ.family.total) :
    StructuredFamily (framingStructure n) m k' a :=
  ⟨σ.family.timePullback f J h.isTimeChange, (exists_framing_upperPullback h).choose⟩

/-- The union of the parts of a pullback is the pullback of the union. -/
theorem total_upperPullback (h : IsUpperTimeChange f i σ.family.intervals J σ.family.total) :
    (σ.upperPullback f i J h).family.total = timePullback f J σ.family.total :=
  σ.family.total_timePullback h.isTimeChange

/-- The vectors of a pullback are the moved vectors. -/
theorem vec_upperPullback (h : IsUpperTimeChange f i σ.family.intervals J σ.family.total)
    {p : Point n a.len} (hp : p ∈ (σ.upperPullback f i J h).family.total) :
    ((σ.upperPullback f i J h).str : Framing _).vec ⟨p, hp⟩ =
      upperFrame f i ((σ.str : Framing σ.family.total).vec
        ⟨timePoint f p, timePoint_mem_total h.isTimeChange hp⟩) (timeParam p) :=
  (exists_framing_upperPullback h).choose_spec ⟨p, hp⟩

/-- A pullback along the identity change of time is the framed family itself. -/
theorem upperPullback_eq_self {J : IntervalGrid k a.len}
    (h : IsUpperTimeChange f i σ.family.intervals J σ.family.total) (hJ : J = σ.family.intervals)
    (hf : ∀ x, f x = x.1) : σ.upperPullback f i J h = σ := by
  refine eq_of_vec_eq (σ.family.timePullback_eq_self h.isTimeChange hJ hf) fun p hp hp' ↦ ?_
  have hpt : timePoint f p = p := by simp [timePoint, hf, timeParam]
  have hd : fibreDeriv f (timeParam p) = ContinuousLinearMap.id ℝ _ := by
    rw [fibreDeriv, show (fun e ↦ f (e, (timeParam p).2)) = id from funext fun e ↦ hf _]
    exact fderiv_id
  rw [vec_upperPullback, upperFrame_eq_self hd]
  exact congrArg _ (Subtype.ext hpt)

/-- Pulling back along changes of the upper times commutes with reindexing, by changes alike over
corresponding parameters. -/
theorem upperPullback_reindex {b : SimplexCategory}
    (σ : StructuredFamily (framingStructure n) m k b)
    (f : (Fin n → ℝ) × TopologicalSimplex b.len → Fin n → ℝ) (i : Fin n)
    (J : IntervalGrid k' b.len) (h : IsUpperTimeChange f i σ.family.intervals J σ.family.total)
    (φ : Fin m → Option (Fin m')) (g : ∀ i, Fin (k₁ i + 1) →o Fin (k i + 1))
    (g' : ∀ i, Fin (k₁' i + 1) →o Fin (k' i + 1)) (u : a ⟶ b)
    (f' : (Fin n → ℝ) × TopologicalSimplex a.len → Fin n → ℝ) (J' : IntervalGrid k₁' a.len)
    (h' : IsUpperTimeChange f' i (σ.reindex φ g u).family.intervals J'
      (σ.reindex φ g u).family.total)
    (hJ : J' = J.reindex g' u) (hf : ∀ t s, f' (t, s) = f (t, TopologicalSimplex.map u s)) :
    (σ.reindex φ g u).upperPullback f' i J' h' = (σ.upperPullback f i J h).reindex φ g' u := by
  refine eq_of_vec_eq
    (σ.family.timePullback_reindex h.isTimeChange φ g g' u h'.isTimeChange hJ hf) fun p hp hp' ↦ ?_
  have hpt : ((timePoint f' p).1, TopologicalSimplex.map u (timePoint f' p).2) =
      timePoint f (p.1, TopologicalSimplex.map u p.2) := by simp [timePoint, hf, timeParam]
  have hd : fibreDeriv f' (timeParam p) =
      fibreDeriv f (timeParam (p.1, TopologicalSimplex.map u p.2)) := by
    simp [fibreDeriv, timeParam, hf]
  rw [vec_upperPullback]
  refine Eq.trans ?_ (vec_upperPullback h
    (((σ.upperPullback f i J h).family.isOpenPullback_reindex φ g' u) p hp').1).symm
  have hm := ((σ.family.isOpenPullback_reindex φ g u) _ (timePoint_mem_total h'.isTimeChange hp)).1
  have hm' : timePoint f (p.1, TopologicalSimplex.map u p.2) ∈ σ.family.total :=
    timePoint_mem_total h.isTimeChange
      (((σ.upperPullback f i J h).family.isOpenPullback_reindex φ g' u) p hp').1
  refine (congrArg (upperFrame f' i · (timeParam p))
    (congrArg (σ.str : Framing σ.family.total).vec
      (Subtype.ext hpt : (⟨_, hm⟩ : σ.family.total) = ⟨_, hm'⟩))).trans ?_
  funext a
  simp only [upperFrame, hd]

end StructuredFamily

end Framing

end Canon.Bordism
