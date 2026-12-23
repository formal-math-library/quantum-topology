import Canon.Bridge.Proofs.Skein.Marked.Axis
import Canon.Bridge.Proofs.Skein.Marked.LoopReparam
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.CoreTangle
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkIsotopy

/-!
# The cores of two parametrisations of the same annuli

In the thickening of an oriented surface the cores of embedded annuli have normal fields.  The
velocity across an annulus turns into a normal field, and for two parametrisations of the same
annuli the cores with normal fields are isotopic inside the annuli.

## Main results

* `Published3.Links.Tangles.exists_normal_core`: normal fields along the cores.
* `Published3.Links.Tangles.exists_loopMoves`: the cores are isotopic inside the annuli.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.Tangles

open Canon Canon.Skein Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The core of an annulus, framed by the velocity across it. -/
theorem crossFrame_one {g : ℝ × ℝ → F × ℝ} (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ g)
    (t : ℝ) :
    crossFrame 1 (fun s => g (t, s)) = (⟨g (t, 0), loopAcross g (t, 0)⟩ : FramedPoint F) :=
  (tangentMap_across (hg.mdifferentiableAt (by simp)) 1).symm

variable [IsManifold (𝓡∂ 2) ∞ F] {n n' : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
  {c' : Fin n' → ℝ × ℝ → F × ℝ}

/-- Annuli over an oriented surface have normal fields along their cores. -/
theorem exists_normal_core (o : ManifoldOrientation (𝓡∂ 2) F)
    (hc : Skein.IsBandFamily thickeningModel c) :
    ∃ loop : Fin n → ℝ → FramedPoint F, IsFramedLinkBand loop ∧
      (∀ i t, (loop i t).proj = c i (t, 0)) ∧ ∀ i t, LinearIndependent ℝ
        ![loopVel (c i) (t, 0), loopAcross (c i) (t, 0), (loop i t).vector] := by
  have hb := isFramedLinkBand_core hc.isBandGerm one_ne_zero
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by simp
  choose q hq hqper hqproj hqpos using fun i => exists_positive_normal hE
    (o.prod ManifoldOrientation.real) (hb.smooth i) (hb.periodic i) (hb.independent i)
  have hvel : ∀ i t, (curveVelocity thickeningModel (fun x => c i (x, 0)) t : Vec3) =
      loopVel (c i) (t, 0) := fun i t => by
    have hd := (hasDerivAt_id' t).prodMk (hasDerivAt_const t (0 : ℝ))
    rw [curveVelocity_comp_band (hc.1 i) (γ := fun x => (x, 0)) hd.differentiableAt, hd.deriv]
    simp
    rfl
  have hacr : ∀ i t, (crossFrame 1 fun s => c i (t, s)).vector = loopAcross (c i) (t, 0) :=
    fun i t => congrArg FramedPoint.vector (crossFrame_one (hc.1 i) t)
  have htriple : ∀ i t, LinearIndependent ℝ
      ![loopVel (c i) (t, 0), loopAcross (c i) (t, 0), FramedPoint.vector (F := F) (q i t)] :=
    fun i t => by
      obtain ⟨f, -, -, hf⟩ := hqpos i t
      rw [← hvel, ← hacr]
      refine (linearIndependent_triple_iff hE).1 ?_
      by_contra hdep
      exact hf.ne' (f.map_linearDependent _ hdep)
  refine ⟨q, ⟨hq, hqper, fun i j s t e => hb.injective i j s t
    ((hqproj i s).symm.trans (e.trans (hqproj j t))), fun i t => ?_⟩, hqproj, htriple⟩
  have h := linearIndependent_pair_of_triple (htriple i t)
  rw [← hvel, ← show (fun x => (q i x).proj) = fun x => c i (x, 0) from funext (hqproj i)] at h
  exact h

/-- A normal field along the cores of annuli turns into the velocity across. -/
theorem loopMove_normal (hc : Skein.IsBandFamily thickeningModel c)
    {loop : Fin n → ℝ → FramedPoint F} (hl : IsFramedLinkBand loop)
    (hl0 : ∀ i t, (loop i t).proj = c i (t, 0)) (hli : ∀ i t, LinearIndependent ℝ
      ![loopVel (c i) (t, 0), loopAcross (c i) (t, 0), (loop i t).vector]) :
    LoopMove (Skein.bandSet c) loop fun i t => crossFrame 1 fun s => c i (t, s) := by
  refine loopMove_of_graphs hc rfl (p := fun _ q => (q.2, 0))
    (X := fun i q => (1 - q.1) • (loop i q.2).vector + q.1 • loopAcross (c i) (q.2, 0))
    (fun i => contDiff_snd.prodMk contDiff_const) (fun i => ?_) (fun i u _ t => rfl)
    (fun i u _ t => ?_) (fun i u _ t => by simp) (fun i u _ t => by simp) (fun i u hu t => ?_)
    (fun i t => ⟨hl0 i t, segment_zero _ _⟩) fun i t => ⟨rfl, ?_⟩
  · refine contMDiffOn_combination (y := fun z : ℝ × ℝ => c i (z.2, 0)) ?_ ?_
      (contDiffOn_const.sub contDiffOn_fst) contDiffOn_fst
    · exact ((hl.smooth i).comp contDiff_snd.contMDiff).contMDiffOn.congr fun z _ =>
        Skein.MarkedBridge.framedPoint_ext (hl0 i z.2).symm rfl
    · exact (contMDiff_loopDir (C := fun _ => c i) ((hc.1 i).comp contDiff_snd.contMDiff)
        (q := fun z : ℝ × ℝ => (z.1, z.2, 0))
        (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)) (0, 1)).contMDiffOn
  · show _ • (loop i (t + 1)).vector + _ • loopAcross (c i) (t + 1, 0) = _
    rw [hl.periodic i t]
    exact congrArg (fun w => _ + u • w) (loopAcross_periodic hc i t)
  · simp only [((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0 : ℝ))).deriv]
    have := linearIndependent_plane (hli i t) (v := ((1 : ℝ), (0 : ℝ))) (w := ((0 : ℝ), u))
      (z := 1 - u) (by simp) (by
        by_cases hu0 : u = 0
        · exact Or.inr (by simp [hu0])
        · exact Or.inl (by simpa using hu0))
    simpa [add_comm] using this
  · rw [crossFrame_one (hc.1 i)]
    exact segment_one _ _

/-- A motion of loops, renumbered and with some directions changed. -/
theorem loopMove_reindex {K : Set (F × ℝ)} {L L' : Fin n' → ℝ → FramedPoint F}
    (h : LoopMove K L L') {e : Fin n → Fin n'} (he : Injective e) (r : Fin n → Bool) :
    LoopMove K (fun i t => L (e i) (if r i then -t else t))
      fun i t => L' (e i) (if r i then -t else t) := by
  obtain ⟨Φ, hΦ, hin, h0, h1⟩ := h
  refine ⟨fun i q => Φ (e i) (q.1, if r i then -q.2 else q.2), fun i => ?_,
    fun u hu => ⟨(hin u hu).loops.reindex he r, fun i t => (hin u hu).mem _ _⟩,
    fun i t => h0 _ _, fun i t => h1 _ _⟩
  refine (hΦ (e i)).comp (ContDiff.contMDiff ?_).contMDiffOn fun q hq => ⟨hq.1, mem_univ _⟩
  cases r i
  exacts [contDiff_id, contDiff_fst.prodMk contDiff_snd.neg]

/-- **Two parametrisations of the same annuli have isotopic cores**, up to numbering and
direction. -/
theorem exists_loopMoves [T2Space F] (o : ManifoldOrientation (𝓡∂ 2) F)
    (hc : Skein.IsBandFamily thickeningModel c) (hc' : Skein.IsBandFamily thickeningModel c')
    (he : Skein.bandSet c = Skein.bandSet c') :
    ∃ (e : Fin n ≃ Fin n') (r : Fin n → Bool), Relation.EqvGen (LoopMove (Skein.bandSet c))
      (fun i t => crossFrame 1 fun s => c i (t, s))
      fun i t => crossFrame 1 fun s => c' (e i) (if r i then -t else t, s) := by
  obtain ⟨l, hl, hl0, hli⟩ := exists_normal_core o hc
  obtain ⟨l', hl', hl0', hli'⟩ := exists_normal_core o hc'
  obtain ⟨e, r, h⟩ := exists_loopMoves_of_bandSet_eq hc hc' he hl hl0 hli hl' hl0' hli'
  refine ⟨e, r, ((Relation.EqvGen.rel _ _ (loopMove_normal hc hl hl0 hli)).symm.trans _ _ _ h).trans
    _ _ _ (.rel _ _ ?_)⟩
  rw [he]
  exact loopMove_reindex (loopMove_normal hc' hl' hl0' hli') e.injective r

end Published3.Links.Tangles
