import Canon.Lemmas.Skein.SLnCut.ModelCurve
import Canon.Lemmas.Skein.SLnCut.Crossings
import Canon.Skein.SLn.Splitting

/-!
# Changing one strand of a web in a short window

A circle or an edge of a web is changed at the times near one time `t₀`, inside a set which the
rest of the web does not meet.  The changed drawing is again a web with the same ends, and
families of changes give families of webs.

## Main definitions

* `Skein.SLnCut.IsStrandWindow`: near `t₀` the web meets `N` only in the strand.
* `Skein.SLnCut.IsStrandPatch`: a framed curve to be put into the window.

## Main results

* `Skein.SLnCut.exists_isStrandWindow`: windows exist at points which are not ends.
* `Skein.SLnCut.IsStrandPatch.isWebParam`: the changed web.
* `Skein.SLnCut.contMDiffOn_spliceCurve`: families of changes.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle

noncomputable section

namespace Skein.SLnCut

section Curves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- At a time inside the set of times the velocity does not depend on the set. -/
theorem curveVelocity_of_mem_nhds {F : ℝ → TangentBundle J M} {s : Set ℝ} {t : ℝ} (hs : s ∈ 𝓝 t) :
    @Eq E (curveVelocity F s t) (curveVelocity F univ t) :=
  congrArg (fun L : ℝ →L[ℝ] E => L 1)
    (show mfderivWithin 𝓘(ℝ, ℝ) J (fun t => (F t).proj) s t =
      mfderivWithin 𝓘(ℝ, ℝ) J (fun t => (F t).proj) univ t by
      rw [mfderivWithin_of_mem_nhds hs, mfderivWithin_univ])

/-- Curves which agree near a time have one velocity there. -/
theorem curveVelocity_congr_nhds {F F' : ℝ → TangentBundle J M} {s : Set ℝ} {t : ℝ}
    (h : F' =ᶠ[𝓝 t] F) : @Eq E (curveVelocity F' s t) (curveVelocity F s t) := by
  have heq : (fun r => (F' r).proj) =ᶠ[𝓝[s] t] fun r => (F r).proj :=
    (h.mono fun r hr => congrArg TotalSpace.proj hr).filter_mono nhdsWithin_le_nhds
  exact congrArg (fun L : ℝ →L[ℝ] E => L 1)
    (heq.mfderivWithin_eq (congrArg TotalSpace.proj h.self_of_nhds))

/-- The curve `F` with the times at which the offset is less than `R` replaced by `G`. -/
def spliceCurve (F G : ℝ → TangentBundle J M) (off : ℝ → ℝ) (R : ℝ) (t : ℝ) : TangentBundle J M :=
  if |off t| < R then G (off t) else F t

end Curves

section Offset

variable {nC nE : ℕ}

/-- The times of a strand: all times for a circle, `[0, 1]` for an edge. -/
def strandTimes : Fin nC ⊕ Fin nE → Set ℝ :=
  Sum.elim (fun _ => univ) fun _ => Icc 0 1

/-- The time from `t₀` to `t` on a strand, taken next to `0` on a circle. -/
def strandOffset : Fin nC ⊕ Fin nE → ℝ → ℝ → ℝ :=
  Sum.elim (fun _ t₀ t => t - t₀ - round (t - t₀)) fun _ t₀ t => t - t₀

variable {κ : Fin nC ⊕ Fin nE} {t₀ t t' : ℝ}

/-- The offset of the base time is zero. -/
theorem strandOffset_self : strandOffset κ t₀ t₀ = 0 := by
  cases κ <;> simp [strandOffset]

/-- The offset changes by at most the change of the time. -/
theorem abs_strandOffset_le : |strandOffset κ t₀ t'| ≤ |strandOffset κ t₀ t| + |t' - t| := by
  rcases κ with i | j <;> simp only [strandOffset, Sum.elim_inl, Sum.elim_inr]
  · refine (round_le (t' - t₀) (round (t - t₀))).trans ?_
    rw [show t' - t₀ - (round (t - t₀) : ℝ) = (t - t₀ - round (t - t₀)) + (t' - t) by ring]
    exact abs_add_le _ _
  · rw [show t' - t₀ = (t - t₀) + (t' - t) by ring]
    exact abs_add_le _ _

/-- A time within one half of the base time has that offset. -/
theorem strandOffset_add {s : ℝ} (h : |s| < 1 / 2) : strandOffset κ t₀ (t₀ + s) = s := by
  rcases κ with i | j <;> simp only [strandOffset, Sum.elim_inl, Sum.elim_inr, add_sub_cancel_left]
  have h0 : round s = 0 := by
    rw [round_eq, Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith [(abs_lt.1 h).1, (abs_lt.1 h).2]
  simp [h0]

/-- Where it is small, the offset is locally a translation. -/
theorem eventually_strandOffset_eq {r : ℝ} (h : |strandOffset κ t₀ t| < r) (hr : r ≤ 1 / 2) :
    ∀ᶠ z in 𝓝 t, strandOffset κ t₀ z = z - (t - strandOffset κ t₀ t) := by
  rcases κ with i | j
  · simp only [strandOffset, Sum.elim_inl] at h ⊢
    have hev : ∀ᶠ z in 𝓝 t, |z - t₀ - round (t - t₀)| < 1 / 2 :=
      (show ContinuousAt (fun z : ℝ => |z - t₀ - (round (t - t₀) : ℝ)|) t by
        fun_prop).eventually_lt_const (h.trans_le hr)
    filter_upwards [hev] with z hz
    have h0 : round (z - t₀) = round (t - t₀) := by
      rw [round_eq (z - t₀), Int.floor_eq_iff]
      constructor <;> linarith [(abs_lt.1 hz).1, (abs_lt.1 hz).2]
    rw [h0]
    ring
  · exact Eventually.of_forall fun z => by simp [strandOffset]

/-- On a circle the offset is periodic of period one. -/
theorem strandOffset_periodic (i : Fin nC) :
    strandOffset (Sum.inl i : Fin nC ⊕ Fin nE) t₀ (t + 1) =
      strandOffset (Sum.inl i : Fin nC ⊕ Fin nE) t₀ t := by
  simp only [strandOffset, Sum.elim_inl, show t + 1 - t₀ = t - t₀ + 1 by ring, round_add_one]
  push_cast
  ring

end Offset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {n nC nE : ℕ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {κ : Fin nC ⊕ Fin nE}
  {t₀ ρ R : ℝ} {N : Set (S × ℝ)}

/-- The curve of a strand. -/
def strandCurve (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) :
    Fin nC ⊕ Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
  Sum.elim c e

/-- The circles with the window at `t₀` of the strand `κ` replaced by `G`. -/
def spliceCircles (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (κ : Fin nC ⊕ Fin nE) (t₀ R : ℝ) (G : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (i : Fin nC) : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
  if Sum.inl i = κ then spliceCurve (c i) G (strandOffset κ t₀) R else c i

/-- The edges with the window at `t₀` of the strand `κ` replaced by `G`. -/
def spliceEdges (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (κ : Fin nC ⊕ Fin nE) (t₀ R : ℝ) (G : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (j : Fin nE) : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
  if Sum.inr j = κ then spliceCurve (e j) G (strandOffset κ t₀) R else e j

/-- Splicing changes the chosen strand only. -/
theorem strandCurve_splice (G : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (κ' : Fin nC ⊕ Fin nE) :
    strandCurve (spliceCircles c κ t₀ R G) (spliceEdges e κ t₀ R G) κ' =
      if κ' = κ then spliceCurve (strandCurve c e κ) G (strandOffset κ t₀) R
      else strandCurve c e κ' := by
  rcases κ' with i | j <;>
    simp only [strandCurve, Sum.elim_inl, Sum.elim_inr, spliceCircles, spliceEdges] <;>
    split_ifs with h <;> subst_vars <;> rfl

/-- The web meets `N` only in the times of the strand `κ` within `ρ` of `t₀`, which are no ends. -/
structure IsStrandWindow (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (κ : Fin nC ⊕ Fin nE)
    (t₀ ρ : ℝ) (N : Set (S × ℝ)) : Prop where
  /-- The window is short. -/
  lt_half : ρ < 1 / 2
  /-- On an edge it is inside. -/
  inside : ∀ j, κ = Sum.inr j → ρ < t₀ ∧ t₀ + ρ < 1
  /-- The set lies over the interior. -/
  interior : ∀ p ∈ N, p.1 ∈ I.interior S
  /-- Only the window meets the set. -/
  only : ∀ κ', ∀ t ∈ strandTimes κ', (strandCurve c e κ' t).proj ∈ N →
    κ' = κ ∧ |strandOffset κ t₀ t| < ρ

namespace IsStrandWindow

/-- Times within the window are inner times of the strand. -/
theorem mem_times (h : IsStrandWindow c e κ t₀ ρ N) {s : ℝ} (hs : |s| < ρ) :
    t₀ + s ∈ strandTimes κ ∧ strandTimes κ ∈ 𝓝 (t₀ + s) := by
  rcases κ with i | j
  · exact ⟨mem_univ _, univ_mem⟩
  · obtain ⟨h1, h2⟩ := h.inside j rfl
    obtain ⟨h3, h4⟩ := abs_lt.1 hs
    exact ⟨⟨by linarith, by linarith⟩, Icc_mem_nhds (by linarith) (by linarith)⟩

/-- The times of the strand form a neighbourhood of each time in the window. -/
theorem mem_nhds_times (h : IsStrandWindow c e κ t₀ ρ N) {t : ℝ}
    (ht : |strandOffset κ t₀ t| < ρ) : strandTimes κ ∈ 𝓝 t := by
  rcases κ with i | j
  · exact univ_mem
  · have := (h.mem_times ht).2
    simpa [strandOffset] using this

/-- The ends of an edge are outside the window. -/
theorem le_abs_offset_endTime (h : IsStrandWindow c e κ t₀ ρ N) {j : Fin nE}
    (hκ : κ = Sum.inr j) (b : Bool) : ρ ≤ |strandOffset κ t₀ (endTime b)| := by
  obtain ⟨h1, h2⟩ := h.inside j hκ
  subst hκ
  cases b <;> simp [strandOffset, endTime] <;> rw [le_abs] <;> left <;> linarith

variable [IsManifold I ∞ S]

/-- A strand is periodic or is met once. -/
theorem curve_eq_add_offset (h : IsWebParam n c e) (t : ℝ) :
    strandCurve c e κ (t₀ + strandOffset κ t₀ t) = strandCurve c e κ t := by
  rcases κ with i | j
  · have hper : Function.Periodic (c i) 1 := (h.1 i).2.1
    have h1 := hper.sub_int_mul_eq (x := t) (round (t - t₀))
    show c i (t₀ + (t - t₀ - round (t - t₀))) = c i t
    rw [← h1]
    congr 1
    ring
  · simp [strandCurve, strandOffset]

end IsStrandWindow

variable [IsManifold I ∞ S]

/-- The framed curve `G` can be put into the window: it agrees with the strand for
`R ≤ |s| < ρ`, for `|s| < R` it stays in `N`, and it is injective. -/
structure IsStrandPatch (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (κ : Fin nC ⊕ Fin nE)
    (t₀ ρ R : ℝ) (N : Set (S × ℝ)) (G : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) : Prop where
  /-- The changed times are inside. -/
  lt : R < ρ
  /-- It is a framed curve. -/
  isFramedCurve : IsFramedCurve G (Ioo (-ρ) ρ)
  /-- Outside it is the strand. -/
  eq_of_le : ∀ s, R ≤ |s| → |s| < ρ → G s = strandCurve c e κ (t₀ + s)
  /-- Inside it stays in the set. -/
  mem : ∀ s, |s| < R → (G s).proj ∈ N
  /-- It is injective. -/
  injOn : InjOn (fun s => (G s).proj) (Ioo (-ρ) ρ)

namespace IsStrandPatch

variable {G : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- In the window the changed strand is the patch. -/
theorem splice_eq_of_lt (hG : IsStrandPatch c e κ t₀ ρ R N G) (hp : IsWebParam n c e) {t : ℝ}
    (ht : |strandOffset κ t₀ t| < ρ) :
    spliceCurve (strandCurve c e κ) G (strandOffset κ t₀) R t = G (strandOffset κ t₀ t) := by
  unfold spliceCurve
  split_ifs with h
  · rfl
  · rw [hG.eq_of_le _ (not_lt.1 h) ht, IsStrandWindow.curve_eq_add_offset hp]

omit [IsManifold I ∞ S] in
/-- Away from the changed times the strand stays. -/
theorem splice_eq_of_le {t : ℝ} (ht : R ≤ |strandOffset κ t₀ t|) :
    spliceCurve (strandCurve c e κ) G (strandOffset κ t₀) R t = strandCurve c e κ t :=
  if_neg (not_lt.2 ht)

/-- Outside the window the spliced strand is locally unchanged. -/
theorem eventually_splice_eq (hG : IsStrandPatch c e κ t₀ ρ R N G) {t : ℝ}
    (ht : ρ ≤ |strandOffset κ t₀ t|) :
    spliceCurve (strandCurve c e κ) G (strandOffset κ t₀) R =ᶠ[𝓝 t] strandCurve c e κ := by
  filter_upwards [Metric.ball_mem_nhds t (sub_pos.2 (hG.lt))] with z hz
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hz
  exact splice_eq_of_le (by linarith [abs_strandOffset_le (κ := κ) (t₀ := t₀) (t := z) (t' := t)])

/-- The changed strand is a framed curve, with the velocities of the patch in the window. -/
theorem isFramedCurve_splice (hW : IsStrandWindow c e κ t₀ ρ N)
    (hG : IsStrandPatch c e κ t₀ ρ R N G) (hp : IsWebParam n c e) :
    IsFramedCurve (spliceCurve (strandCurve c e κ) G (strandOffset κ t₀) R) (strandTimes κ) := by
  set F := strandCurve c e κ
  set T := strandTimes κ
  set F' := spliceCurve F G (strandOffset κ t₀) R
  have hF : IsFramedCurve F T := by
    rcases κ with i | j
    · exact (hp.1 i).1
    · exact (hp.2.1 j).1
  have hloc : ∀ t, |strandOffset κ t₀ t| < ρ → ∃ a : ℝ, t - a ∈ Ioo (-ρ) ρ ∧
      F' =ᶠ[𝓝 t] fun z => G (z - a) := by
    intro t ht
    refine ⟨t - strandOffset κ t₀ t, by simpa using abs_lt.1 ht, ?_⟩
    have h1 := eventually_strandOffset_eq ht hW.lt_half.le
    have h2 : ∀ᶠ z in 𝓝 t, |strandOffset κ t₀ z| < ρ := by
      filter_upwards [h1, (show ContinuousAt (fun z : ℝ => |z - (t - strandOffset κ t₀ t)|) t by
        fun_prop).eventually_lt_const (show |t - (t - strandOffset κ t₀ t)| < ρ by simpa using ht)]
        with z hz hz'
      rwa [hz]
    filter_upwards [h1, h2] with z hz hz'
    exact (hG.splice_eq_of_lt hp hz').trans (congrArg G hz)
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rcases lt_or_ge (|strandOffset κ t₀ t|) ρ with h | h
    · obtain ⟨a, ha, heq⟩ := hloc t h
      refine ((((hG.isFramedCurve.1 _ ha).contMDiffAt (Ioo_mem_nhds ha.1 ha.2)).comp t
        (contMDiff_id.sub contMDiff_const).contMDiffAt).congr_of_eventuallyEq ?_).contMDiffWithinAt
      exact heq.mono fun z hz => congrArg TotalSpace.proj hz
    · have heq := hG.eventually_splice_eq h
      exact (hF.1 t ht).congr_of_eventuallyEq
        ((heq.mono fun z hz => congrArg TotalSpace.proj hz).filter_mono nhdsWithin_le_nhds)
        (congrArg TotalSpace.proj heq.self_of_nhds)
  · rcases lt_or_ge (|strandOffset κ t₀ t|) ρ with h | h
    · obtain ⟨a, ha, heq⟩ := hloc t h
      exact (((hG.isFramedCurve.2.1.continuousAt (Ioo_mem_nhds ha.1 ha.2)).comp
        (f := fun z : ℝ => z - a) (by fun_prop)).congr heq.symm).continuousWithinAt
    · have heq := hG.eventually_splice_eq h
      exact (hF.2.1 t ht).congr_of_eventuallyEq (heq.filter_mono nhdsWithin_le_nhds)
        heq.self_of_nhds
  · rcases lt_or_ge (|strandOffset κ t₀ t|) ρ with h | h
    · obtain ⟨a, ha, heq⟩ := hloc t h
      have hn := hW.mem_nhds_times h
      have hI : Ioo (-ρ) ρ ∈ 𝓝 (t - a) := Ioo_mem_nhds ha.1 ha.2
      have hv : @Eq (E × ℝ) (curveVelocity F' T t) (curveVelocity G (Ioo (-ρ) ρ) (t - a)) := by
        have h1 := curveVelocity_congr_nhds (s := T) heq
        have h2 := curveVelocity_reparam (F := G) (s := Ioo (-ρ) ρ)
          (s' := (fun z => z - a) ⁻¹' Ioo (-ρ) ρ) (τ := fun z => z - a) (τ' := 1) (t := t)
          (((hG.isFramedCurve.1 _ ha)).mdifferentiableWithinAt (by simp))
          ((hasDerivAt_id t).sub_const a).hasDerivWithinAt (mapsTo_preimage _ _)
          ((isOpen_Ioo.preimage (by fun_prop)).uniqueMDiffOn t ha)
        have h3 := curveVelocity_of_mem_nhds (F := fun z => G (z - a)) (s := T) hn
        have h4 := curveVelocity_of_mem_nhds (F := fun z => G (z - a))
          (s := (fun z => z - a) ⁻¹' Ioo (-ρ) ρ)
          ((show ContinuousAt (fun z : ℝ => z - a) t by fun_prop).preimage_mem_nhds hI)
        exact h1.trans (h3.trans (h4.symm.trans (h2.trans (one_smul ℝ _))))
      have hval : @Eq (E × ℝ) (F' t).2 (G (t - a)).2 :=
        congrArg (fun z : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (z.2 : E × ℝ)) heq.self_of_nhds
      have h5 : LinearIndependent ℝ
          ![(curveVelocity G (Ioo (-ρ) ρ) (t - a) : E × ℝ), ((G (t - a)).2 : E × ℝ)] :=
        hG.isFramedCurve.2.2 _ ha
      rw [← hv, ← hval] at h5
      exact h5
    · have heq := hG.eventually_splice_eq h
      have hv : @Eq (E × ℝ) (curveVelocity F' T t) (curveVelocity F T t) :=
        curveVelocity_congr_nhds heq
      have hval : @Eq (E × ℝ) (F' t).2 (F t).2 :=
        congrArg (fun z : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (z.2 : E × ℝ)) heq.self_of_nhds
      have h5 : LinearIndependent ℝ ![(curveVelocity F T t : E × ℝ), ((F t).2 : E × ℝ)] :=
        hF.2.2 t ht
      rw [← hv, ← hval] at h5
      exact h5

/-- The changed drawing has the same ends. -/
theorem endFrame_splice (hW : IsStrandWindow c e κ t₀ ρ N)
    (hG : IsStrandPatch c e κ t₀ ρ R N G) (x : Fin nE × Bool) :
    spliceEdges e κ t₀ R G x.1 =ᶠ[𝓝 (endTime x.2)] e x.1 := by
  unfold spliceEdges
  split_ifs with h
  · subst h
    exact hG.eventually_splice_eq (hW.le_abs_offset_endTime rfl x.2)
  · rfl

/-- **The changed web.**  A web with a patch in a window is a web. -/
theorem isWebParam (hG : IsStrandPatch c e κ t₀ ρ R N G) (hW : IsStrandWindow c e κ t₀ ρ N)
    (hp : IsWebParam n c e) :
    IsWebParam n (spliceCircles c κ t₀ R G) (spliceEdges e κ t₀ R G) := by
  classical
  set c' := spliceCircles c κ t₀ R G
  set e' := spliceEdges e κ t₀ R G
  -- the changed drawing at a time
  have hval : ∀ κ', ∀ t ∈ strandTimes κ',
      (∃ s, |s| < ρ ∧ κ' = κ ∧ strandOffset κ t₀ t = s ∧ strandCurve c' e' κ' t = G s) ∨
      (¬(κ' = κ ∧ |strandOffset κ t₀ t| < ρ) ∧ strandCurve c' e' κ' t = strandCurve c e κ' t ∧
        (strandCurve c e κ' t).proj ∉ N) := by
    intro κ' t ht
    by_cases hw : κ' = κ ∧ |strandOffset κ t₀ t| < ρ
    · obtain ⟨rfl, h⟩ := hw
      exact .inl ⟨_, h, rfl, rfl, by rw [strandCurve_splice, if_pos rfl, hG.splice_eq_of_lt hp h]⟩
    · refine .inr ⟨hw, ?_, fun hN => hw (hW.only κ' t ht hN)⟩
      rw [strandCurve_splice]
      split_ifs with h
      · subst h
        exact splice_eq_of_le (hG.lt.le.trans (not_lt.1 fun h => hw ⟨rfl, h⟩))
      · rfl
  -- two times with one point
  have hsame : ∀ κ₁ κ₂, ∀ t₁ ∈ strandTimes κ₁, ∀ t₂ ∈ strandTimes κ₂,
      (strandCurve c' e' κ₁ t₁).proj = (strandCurve c' e' κ₂ t₂).proj →
      (strandCurve c e κ₁ t₁).proj = (strandCurve c e κ₂ t₂).proj ∨
      (κ₁ = κ ∧ κ₂ = κ ∧ strandOffset κ t₀ t₁ = strandOffset κ t₀ t₂) := by
    intro κ₁ κ₂ t₁ ht₁ t₂ ht₂ heq
    rcases hval κ₁ t₁ ht₁ with ⟨s₁, hs₁, rfl, ho₁, e₁⟩ | ⟨hw₁, e₁, n₁⟩ <;>
      rcases hval κ₂ t₂ ht₂ with ⟨s₂, hs₂, h₂, ho₂, e₂⟩ | ⟨hw₂, e₂, n₂⟩ <;> rw [e₁, e₂] at heq
    · exact .inr ⟨rfl, h₂, by rw [ho₁, ho₂]; exact hG.injOn (abs_lt.1 hs₁) (abs_lt.1 hs₂) heq⟩
    · rcases lt_or_ge |s₁| R with h | h
      · exact absurd (heq ▸ hG.mem s₁ h) n₂
      · left
        rw [← heq, hG.eq_of_le s₁ h hs₁, ← ho₁, IsStrandWindow.curve_eq_add_offset hp]
    · rcases lt_or_ge |s₂| R with h | h
      · exact absurd (heq.symm ▸ hG.mem s₂ h) n₁
      · left
        subst h₂
        rw [heq, hG.eq_of_le s₂ h hs₂, ← ho₂, IsStrandWindow.curve_eq_add_offset hp]
    · exact .inl heq
  have hint : ∀ κ', ∀ t ∈ strandTimes κ', (strandCurve c e κ' t).proj.1 ∈ I.interior S →
      (strandCurve c' e' κ' t).proj.1 ∈ I.interior S := by
    intro κ' t ht hi
    rcases hval κ' t ht with ⟨s, hs, rfl, ho, e₁⟩ | ⟨-, e₁, -⟩
    · rw [e₁]
      rcases lt_or_ge |s| R with h | h
      · exact hW.interior _ (hG.mem s h)
      · rwa [hG.eq_of_le s h hs, ← ho, IsStrandWindow.curve_eq_add_offset hp]
    · rwa [e₁]
  have hframed : ∀ κ', IsFramedCurve (strandCurve c' e' κ') (strandTimes κ') := by
    intro κ'
    rw [strandCurve_splice]
    split_ifs with h
    · subst h
      exact hG.isFramedCurve_splice hW hp
    · rcases κ' with i | j
      exacts [(hp.1 i).1, (hp.2.1 j).1]
  have hend : ∀ x, endFrame e' x = endFrame e x := fun x =>
    (hG.endFrame_splice hW x).self_of_nhds
  have hfr : ∀ x, @Eq (E × ℝ) (endFraming e' x) (endFraming e x) := fun x =>
    congrArg (fun z : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (z.2 : E × ℝ)) (hend x)
  have hvel : ∀ x, endVelocity e' x = endVelocity e x := fun x =>
    curveVelocity_congr_nhds (hG.endFrame_splice hW x)
  refine ⟨fun i => ⟨hframed (.inl i), fun t => ?_, fun t => ?_⟩, fun j => ⟨hframed (.inr j),
    fun t ht => ?_⟩, fun i i' t t' heq => ?_, fun i j t t' ht' heq => ?_,
    fun j j' t ht t' ht' heq => ?_, ?_, ?_, ?_⟩
  · show spliceCircles c κ t₀ R G i (t + 1) = spliceCircles c κ t₀ R G i t
    unfold spliceCircles
    split_ifs with h
    · subst h
      simp only [spliceCurve, strandOffset_periodic, (hp.1 i).2.1 t]
    · exact (hp.1 i).2.1 t
  · exact hint (.inl i) t (mem_univ t) ((hp.1 i).2.2 t)
  · exact hint (.inr j) t (Ioo_subset_Icc_self ht) ((hp.2.1 j).2 t ht)
  · rcases hsame (.inl i) (.inl i') t (mem_univ t) t' (mem_univ t') heq with h | ⟨h1, h2, h3⟩
    · exact hp.2.2.1 i i' t t' h
    · obtain rfl := Sum.inl_injective (h1.trans h2.symm)
      subst h1
      refine ⟨rfl, round (t' - t₀) - round (t - t₀), ?_⟩
      simp only [strandOffset, Sum.elim_inl] at h3
      push_cast
      linarith
  · rcases hsame (.inl i) (.inr j) t (mem_univ t) t' ht' heq with h | ⟨h1, h2, -⟩
    · exact hp.2.2.2.1 i j t t' ht' h
    · exact Sum.inl_ne_inr (h1.trans h2.symm)
  · rcases hsame (.inr j) (.inr j') t ht t' ht' heq with h | ⟨h1, h2, h3⟩
    · rcases hp.2.2.2.2.1 j j' t ht t' ht' h with h' | ⟨h0, h0', hi⟩
      · exact .inl h'
      · exact .inr ⟨h0, h0', hint (.inr j) t ht hi⟩
    · obtain rfl := Sum.inr_injective (h1.trans h2.symm)
      subst h1
      exact .inl ⟨rfl, by simpa [strandOffset] using h3⟩
  · simpa only [hend, hfr] using hp.2.2.2.2.2.1
  · simpa only [hend] using hp.2.2.2.2.2.2.1
  · simpa only [hend, hvel, hfr] using hp.2.2.2.2.2.2.2

end IsStrandPatch

/-- **Windows exist.**  Near a point of a strand which is no end the web consists of short pieces
of the strand only. -/
theorem exists_isStrandWindow [T2Space S] (hI : IsOpen (I.interior S))
    (hp : IsWebParam n c e) (κ : Fin nC ⊕ Fin nE)
    (ht₀ : ∀ j, κ = Sum.inr j → t₀ ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ N, IsOpen N ∧ (strandCurve c e κ t₀).proj ∈ N ∧
      IsStrandWindow c e κ t₀ ρ N := by
  have hev : ∀ᶠ ρ : ℝ in 𝓝 0, ρ < 1 / 2 ∧ ∀ j, κ = Sum.inr j → ρ < t₀ ∧ t₀ + ρ < 1 := by
    refine (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).and ?_
    rcases κ with i | j
    · exact Eventually.of_forall fun ρ j h => absurd h Sum.inl_ne_inr
    · obtain ⟨h1, h2⟩ := ht₀ j rfl
      filter_upwards [eventually_lt_nhds h1, eventually_lt_nhds (sub_pos.2 h2)] with ρ ha hb j' _
      exact ⟨ha, by linarith⟩
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ρ hρ hρ0
  obtain ⟨hρ, hins⟩ := hρ
  replace hρ0 : 0 < ρ := hρ0
  have hoff : Continuous fun t => |strandOffset κ t₀ t| := by
    refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_le_add fun t t' => ?_)
    rw [Real.dist_eq]
    exact abs_strandOffset_le
  -- the other times
  set K : Fin nC ⊕ Fin nE → Set ℝ := fun κ' =>
    if κ' = κ then Icc (0 : ℝ) 1 ∩ {t | ρ ≤ |strandOffset κ t₀ t|} else Icc 0 1
  have hK : ∀ κ', IsCompact (K κ') ∧ K κ' ⊆ Icc 0 1 := fun κ' => by
    simp only [K]
    split_ifs
    · exact ⟨isCompact_Icc.inter_right (isClosed_le continuous_const hoff), inter_subset_left⟩
    · exact ⟨isCompact_Icc, subset_rfl⟩
  set Q : Set (S × ℝ) := ⋃ κ', (fun t => (strandCurve c e κ' t).proj) '' K κ'
  have hQ : IsClosed Q := (isCompact_iUnion fun κ' => (hK κ').1.image_of_continuousOn (by
    rcases κ' with i | j
    · exact (hp.1 i).1.1.continuousOn.mono (subset_univ _)
    · exact (hp.2.1 j).1.1.continuousOn.mono (hK (Sum.inr j)).2)).isClosed
  refine ⟨Qᶜ ∩ (Prod.fst ⁻¹' I.interior S), hQ.isOpen_compl.inter (hI.preimage continuous_fst),
    ⟨fun hQ0 => ?_, ?_⟩, hρ, hins, fun p hp' => hp'.2, fun κ' t ht htN => ?_⟩
  · obtain ⟨κ', t, ht, heq⟩ := mem_iUnion.1 hQ0
    have ht' := (hK κ').2 ht
    rcases κ with i | j <;> rcases κ' with i' | j'
    · obtain ⟨rfl, k, hk⟩ := hp.2.2.1 i' i t t₀ heq
      simp only [K, if_true] at ht
      have h1 := ht.2
      simp only [mem_ofPred_eq, strandOffset, Sum.elim_inl] at h1
      rw [show t - t₀ = ((-k : ℤ) : ℝ) by push_cast; linarith, round_intCast, sub_self, abs_zero]
        at h1
      linarith
    · exact hp.2.2.2.1 i j' t₀ t ht' heq.symm
    · exact hp.2.2.2.1 i' j t t₀ (Ioo_subset_Icc_self (ht₀ j rfl)) heq
    · rcases hp.2.2.2.2.1 j' j t ht' t₀ (Ioo_subset_Icc_self (ht₀ j rfl)) heq with
        ⟨rfl, rfl⟩ | ⟨-, h0, -⟩
      · simp only [K, if_true] at ht
        have h1 := ht.2
        simp only [mem_ofPred_eq, strandOffset_self, abs_zero] at h1
        linarith
      · rcases h0 with h0 | h0
        · exact (ht₀ j rfl).1.ne' h0
        · exact (ht₀ j rfl).2.ne h0
  · rcases κ with i | j
    · exact (hp.1 i).2.2 t₀
    · exact (hp.2.1 j).2 t₀ (ht₀ j rfl)
  · by_contra hcon
    obtain ⟨t', ht', heq, hsame⟩ : ∃ t' ∈ Icc (0 : ℝ) 1,
        (strandCurve c e κ' t').proj = (strandCurve c e κ' t).proj ∧
        (κ' = κ → strandOffset κ t₀ t' = strandOffset κ t₀ t) := by
      rcases κ' with i | j
      · have hper : Function.Periodic (c i) 1 := (hp.1 i).2.1
        refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_, fun h => ?_⟩
        · show (c i (Int.fract t)).proj = (c i t).proj
          have h2 := hper.sub_int_mul_eq (x := t) ⌊t⌋
          rw [mul_one] at h2
          rw [← h2, Int.fract]
        · subst h
          simp only [strandOffset, Sum.elim_inl, Int.fract,
            show t - (⌊t⌋ : ℝ) - t₀ = t - t₀ - ((⌊t⌋ : ℤ) : ℝ) by ring, round_sub_intCast]
          push_cast
          ring
      · exact ⟨t, ht, rfl, fun _ => rfl⟩
    refine htN.1 (mem_iUnion.2 ⟨κ', t', ?_, heq⟩)
    simp only [K]
    split_ifs with h
    · exact ⟨ht', by rw [mem_ofPred_eq, hsame h]; exact not_lt.1 fun hlt => hcon ⟨h, hlt⟩⟩
    · exact ht'

/-- A smooth family of patches which outside agree with the strand gives a smooth family of
changed strands. -/
theorem contMDiffOn_spliceCurve (hp : IsWebParam n c e)
    (hW : IsStrandWindow c e κ t₀ ρ N)
    {G : ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hG : ∀ u, IsStrandPatch c e κ t₀ ρ R N fun s => G (u, s))
    (hGs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun z => (G z).proj)
      (univ ×ˢ Ioo (-ρ) ρ))
    (hGc : ContinuousOn G (univ ×ˢ Ioo (-ρ) ρ)) (κ' : Fin nC ⊕ Fin nE) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun z : ℝ × ℝ => (strandCurve (spliceCircles c κ t₀ R fun s => G (z.1, s))
          (spliceEdges e κ t₀ R fun s => G (z.1, s)) κ' z.2).proj) (univ ×ˢ strandTimes κ') ∧
      ContinuousOn (fun z : ℝ × ℝ => strandCurve (spliceCircles c κ t₀ R fun s => G (z.1, s))
          (spliceEdges e κ t₀ R fun s => G (z.1, s)) κ' z.2) (univ ×ˢ strandTimes κ') := by
  have hold : ∀ κ' : Fin nC ⊕ Fin nE,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun z : ℝ × ℝ => (strandCurve c e κ' z.2).proj) (univ ×ˢ strandTimes κ') ∧
      ContinuousOn (fun z : ℝ × ℝ => strandCurve c e κ' z.2) (univ ×ˢ strandTimes κ') := by
    intro κ'
    have hF : IsFramedCurve (strandCurve c e κ') (strandTimes κ') := by
      rcases κ' with i | j
      exacts [(hp.1 i).1, (hp.2.1 j).1]
    exact ⟨hF.1.comp contDiff_snd.contMDiff.contMDiffOn fun z hz => hz.2,
      hF.2.1.comp continuousOn_snd fun z hz => hz.2⟩
  simp only [strandCurve_splice]
  by_cases h : κ' = κ
  case neg => simpa only [if_neg h] using hold κ'
  subst h
  simp only [if_true]
  set F : ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) := fun z =>
    spliceCurve (strandCurve c e κ') (fun s => G (z.1, s)) (strandOffset κ' t₀) R z.2
  have hwin : ∀ z : ℝ × ℝ, |strandOffset κ' t₀ z.2| < ρ → ∃ a : ℝ,
      (z.1, z.2 - a) ∈ (univ : Set ℝ) ×ˢ Ioo (-ρ) ρ ∧
        F =ᶠ[𝓝 z] fun y => G (y.1, y.2 - a) := by
    intro z hz
    refine ⟨z.2 - strandOffset κ' t₀ z.2, ⟨trivial, by simpa using abs_lt.1 hz⟩, ?_⟩
    filter_upwards [(eventually_strandOffset_eq hz hW.lt_half.le).comap Prod.snd |>.filter_mono
        (tendsto_iff_comap.1 (continuous_snd.tendsto z)),
      (show ContinuousAt (fun y : ℝ × ℝ => |y.2 - (z.2 - strandOffset κ' t₀ z.2)|) z by
        fun_prop).eventually_lt_const (show |z.2 - (z.2 - strandOffset κ' t₀ z.2)| < ρ by
          simpa using hz)] with y hy hy'
    show spliceCurve _ (fun s => G (y.1, s)) _ R y.2 = _
    rw [(hG y.1).splice_eq_of_lt hp (by rw [hy]; exact hy'), hy]
  have hfar : ∀ z : ℝ × ℝ, ρ ≤ |strandOffset κ' t₀ z.2| →
      F =ᶠ[𝓝 z] fun y => strandCurve c e κ' y.2 := by
    intro z hz
    have hR : 0 < ρ - R := sub_pos.2 (hG 0).lt
    filter_upwards [(continuous_snd.tendsto z).eventually (Metric.ball_mem_nhds z.2 hR)] with y hy
    rw [Real.dist_eq, abs_sub_comm] at hy
    exact IsStrandPatch.splice_eq_of_le
      (by linarith [abs_strandOffset_le (κ := κ') (t₀ := t₀) (t := y.2) (t' := z.2)])
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩ <;>
    rcases lt_or_ge (|strandOffset κ' t₀ z.2|) ρ with h | h
  · obtain ⟨a, ha, heq⟩ := hwin z h
    refine ((((hGs _ ha).contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ha)).comp z
      (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contMDiff.contMDiffAt
      ).congr_of_eventuallyEq ?_).contMDiffWithinAt
    exact heq.mono fun y hy => congrArg TotalSpace.proj hy
  · exact ((hold κ').1 z hz).congr_of_eventuallyEq
      (((hfar z h).mono fun y hy => congrArg TotalSpace.proj hy).filter_mono nhdsWithin_le_nhds)
      (congrArg TotalSpace.proj (hfar z h).self_of_nhds)
  · obtain ⟨a, ha, heq⟩ := hwin z h
    exact (((hGc.continuousAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ha)).comp
      (f := fun y : ℝ × ℝ => (y.1, y.2 - a)) (by fun_prop)).congr heq.symm).continuousWithinAt
  · exact ((hold κ').2 z hz).congr_of_eventuallyEq ((hfar z h).filter_mono nhdsWithin_le_nhds)
      (hfar z h).self_of_nhds

end Skein.SLnCut
