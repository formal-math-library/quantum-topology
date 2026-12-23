import Canon.Bridge.Proofs.Skein.Marked.StatedStep
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.ArcCores
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.LoopCores

/-!
# Isotopies of cores

The core of a tangle of bands which leave the boundary transversally is a framed tangle.  Its
isotopy class does not depend on the parameters of the bands and is kept by smooth families of such
tangles, and the core of a thickening of a framed tangle is isotopic to the tangle.

## Main results

* `Published3.Links.Tangles.isotopyStep_coreTangle_of_eq`: independence of the parameters.
* `Published3.Links.Tangles.isotopyStep_coreTangle_of_family`: families of tangles.
* `Published3.Links.Tangles.isotopyStep_coreTangle_of_isAlong`: the core of a thickening.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.Tangles

open Canon Canon.Skein Skein.MarkedBridge Skein.KRel

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- A smooth family of tangles over `[0, 1]` is a step of isotopy. -/
theorem isotopyStep_of_Icc {α β : Canon.Skein.StatedTangle F} (e : Fin α.numArcs ≃ Fin β.numArcs)
    (r : Fin α.numArcs → Bool) (e' : Fin α.numLoops ≃ Fin β.numLoops)
    (r' : Fin α.numLoops → Bool) {Φ : Fin α.numLoops → ℝ × ℝ → FramedPoint F}
    {Ψ : Fin α.numArcs → ℝ × ℝ → FramedPoint F}
    (hΦ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Φ i) (Icc 0 1 ×ˢ univ))
    (hΨ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Ψ i) (Icc 0 1 ×ˢ Icc 0 1))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleBand (fun i t => Φ i (u, t)) fun i t => Ψ i (u, t))
    (hΦ0 : ∀ i t, Φ i (0, t) = α.loop i t)
    (hΨ0 : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Ψ i (0, t) = α.arc i t)
    (hΦ1 : ∀ i t, Φ i (1, t) = β.loop (e' i) (if r' i then -t else t))
    (hΨ1 : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Ψ i (1, t) = β.arc (e i) (if r i then 1 - t else t))
    (hs : ∀ i b, β.state (e i, r i ^^ b) = α.state (i, b)) : α.IsotopyStep β := by
  let σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun p : ℝ × ℝ => (σ p.1, p.2) :=
    ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff
  refine ⟨e, r, ⟨e', r', fun i p => Φ i (σ p.1, p.2), fun i p => Ψ i (σ p.1, p.2),
    fun i => ?_, fun i => ?_, fun s => h _ (hσ s), fun i t => ?_, fun i t ht => ?_,
    fun i t => ?_, fun i t ht => ?_⟩, hs⟩
  · rw [← contMDiffOn_univ]
    exact (hΦ i).comp hc.contMDiffOn fun p _ => ⟨hσ p.1, mem_univ _⟩
  · exact (hΨ i).comp hc.contMDiffOn fun p hp => ⟨hσ p.1, hp.2⟩
  · simp [σ, hΦ0]
  · simp [σ, hΨ0 i t ht]
  · simp [σ, hΦ1]
  · simp [σ, hΨ1 i t ht]

variable {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
  {c' : Fin n' → ℝ × ℝ → F × ℝ} {a' : Fin m' → ℝ × ℝ → F × ℝ}

/-- Framed loops on the annuli and framed arcs on the rectangles of a tangle form a tangle. -/
theorem isTangleBand_of_mem (h : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (hh : ∀ x ∈ Skein.bandSystemSet c a, x.2 ∈ Ioo (0 : ℝ) 1) {k l : ℕ}
    {loop : Fin k → ℝ → FramedPoint F} {arc : Fin l → ℝ → FramedPoint F}
    (hl : IsLoopsIn (Skein.bandSet c) loop)
    (ha : IsArcsIn ((𝓡∂ 2).boundary F) (Skein.arcBandSet a) arc) : IsTangleBand loop arc where
  loops := hl.loops
  smooth := ha.smooth
  injective := ha.injective
  disjoint i j s t ht := h.1.2.2.2.2.2.ne_of_mem (hl.mem i s) (ha.mem j t ht)
  loop_height i t := hh _ (.inl (hl.mem i t))
  arc_height j t ht := hh _ (.inr (ha.mem j t ht))
  loop_interior i t := by
    obtain ⟨i', s, u, hu, e⟩ := hl.mem i t
    rw [← e]
    exact Skein.Height.mem_interior_prod_real_iff.1 (h.1.1.2.2.2.2 i' s u hu)
  arc_interior := ha.interior
  end_boundary := ha.end_boundary
  transverse := ha.transverse
  independent := ha.independent
  vertical := ha.vertical
  heights_ne p q hpq hs e := by
    have hend : ∀ b : Bool, endTime b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endTime]
    have e1 := h.2.2.2 _ (.inr (ha.mem p.1 _ (hend p.2))) _ (.inr (ha.mem q.1 _ (hend q.2)))
      (Skein.TangleStack.mem_boundary_prod_real_iff.2 (ha.end_boundary p.1 p.2))
      (Skein.TangleStack.mem_boundary_prod_real_iff.2 (ha.end_boundary q.1 q.2))
      (connectedComponentIn_eq hs) e
    obtain ⟨e2, e3⟩ := ha.injective _ _ _ (hend p.2) _ (hend q.2) e1
    refine hpq (Prod.ext e2 ?_)
    cases hp : p.2 <;> cases hq : q.2 <;> simp [hp, hq, endTime] at e3 ⊢

/-- **Motions of the loops on the annuli and of the arcs on the rectangles** of a tangle give an
isotopy. -/
theorem isotopyStep_of_moves (h : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (hh : ∀ x ∈ Skein.bandSystemSet c a, x.2 ∈ Ioo (0 : ℝ) 1) {k l : ℕ}
    {L L' : Fin k → ℝ → FramedPoint F} {A A' : Fin l → ℝ → FramedPoint F}
    (hL : IsLoopsIn (Skein.bandSet c) L)
    (hA : IsArcsIn ((𝓡∂ 2).boundary F) (Skein.arcBandSet a) A)
    (hl : Relation.EqvGen (LoopMove (Skein.bandSet c)) L L')
    (ha : Relation.EqvGen (ArcMove ((𝓡∂ 2).boundary F) (Skein.arcBandSet a)) A A')
    (hb : IsTangleBand L A) (hb' : IsTangleBand L' A') (σ : Fin l × Bool → ℤˣ) :
    Canon.Skein.StatedTangle.IsotopyStep ⟨⟨k, l, L, A, hb⟩, σ⟩ ⟨⟨k, l, L', A', hb'⟩, σ⟩ := by
  have arcs : ∀ A A', Relation.EqvGen (ArcMove ((𝓡∂ 2).boundary F) (Skein.arcBandSet a)) A A' →
      IsArcsIn ((𝓡∂ 2).boundary F) (Skein.arcBandSet a) A → ∀ hb hb',
      Canon.Skein.StatedTangle.IsotopyStep ⟨⟨k, l, L, A, hb⟩, σ⟩ ⟨⟨k, l, L, A', hb'⟩, σ⟩ := by
    intro A A' ha
    induction ha with
    | rel x y hxy =>
      intro _ hb hb'
      obtain ⟨Ψ, hΨ, hin, h0, h1⟩ := hxy
      refine isotopyStep_of_Icc (Equiv.refl _) (fun _ => false) (Equiv.refl _)
        (fun _ => false) (Φ := fun i p => L i p.2) (Ψ := Ψ)
        (fun i => ((hL.loops.smooth i).comp contDiff_snd.contMDiff).contMDiffOn) hΨ
        (fun u hu => isTangleBand_of_mem h hh hL (hin u hu)) (fun i t => rfl) h0
        (fun i t => rfl) (fun i t ht => ?_) fun i b => by simp
      simpa using h1 i t ht
    | refl x => exact fun _ _ _ => statedStep_refl _
    | symm x y hxy ih =>
      exact fun hx hb hb' => statedStep_symm (ih ((isArcsIn_iff_of_moves hxy).2 hx) hb' hb)
    | trans x y z hxy _ ih ih' =>
      exact fun hx hb hb' =>
        let hy := (isArcsIn_iff_of_moves hxy).1 hx
        let hb'' := isTangleBand_of_mem h hh hL hy
        statedStep_trans (ih hx hb hb'') (ih' hy hb'' hb')
  have hA' := (isArcsIn_iff_of_moves ha).1 hA
  have loops : ∀ L L', Relation.EqvGen (LoopMove (Skein.bandSet c)) L L' →
      IsLoopsIn (Skein.bandSet c) L → ∀ hb hb',
      Canon.Skein.StatedTangle.IsotopyStep ⟨⟨k, l, L, A', hb⟩, σ⟩ ⟨⟨k, l, L', A', hb'⟩, σ⟩ := by
    intro L L' hl
    induction hl with
    | rel x y hxy =>
      intro _ hb hb'
      obtain ⟨Φ, hΦ, hin, h0, h1⟩ := hxy
      refine isotopyStep_of_Icc (Equiv.refl _) (fun _ => false) (Equiv.refl _)
        (fun _ => false) (Φ := Φ) (Ψ := fun i p => A' i p.2) hΦ
        (fun i => (hA'.smooth i).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2)
        (fun u hu => isTangleBand_of_mem h hh (hin u hu) hA') h0 (fun i t _ => rfl)
        (fun i t => ?_) (fun i t ht => rfl) fun i b => by simp
      simpa using h1 i t
    | refl x => exact fun _ _ _ => statedStep_refl _
    | symm x y hxy ih =>
      exact fun hx hb hb' => statedStep_symm (ih ((isLoopsIn_iff_of_moves hxy).2 hx) hb' hb)
    | trans x y z hxy _ ih ih' =>
      exact fun hx hb hb' =>
        let hy := (isLoopsIn_iff_of_moves hxy).1 hx
        let hb'' := isTangleBand_of_mem h hh hy hA'
        statedStep_trans (ih hx hb hb'') (ih' hy hb'' hb')
  have hm := isTangleBand_of_mem h hh hL hA'
  exact statedStep_trans (arcs A A' ha hA hb hm) (loops L L' hl hL hm hb')

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The core of annuli lies on them. -/
theorem core_mem_bandSet (c : Fin n → ℝ × ℝ → F × ℝ) (i : Fin n) (t : ℝ) :
    (crossFrame 1 fun s => c i (t, s)).proj ∈ Skein.bandSet c := ⟨i, t, 0, by simp, rfl⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The core of rectangles lies on them. -/
theorem core_mem_arcBandSet (a : Fin m → ℝ × ℝ → F × ℝ) (j : Fin m) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (crossFrame 1 fun s => a j (t, s)).proj ∈ Skein.arcBandSet a :=
  mem_iUnion.2 ⟨j, _, ⟨ht, by norm_num⟩, rfl⟩

/-- **The core of a tangle of bands does not depend on the parameters.** -/
theorem isotopyStep_coreTangle_of_eq [T2Space F] (o : ManifoldOrientation (𝓡∂ 2) F)
    (h : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (h' : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c' a')
    (hset : Skein.bandSystemSet c a = Skein.bandSystemSet c' a') {σ : Fin m → Bool → ℤˣ}
    {σ' : Fin m' → Bool → ℤˣ} (hends : Skein.bandEnds a σ = Skein.bandEnds a' σ')
    (hh : ∀ x ∈ Skein.bandSystemSet c a, x.2 ∈ Ioo (0 : ℝ) 1) (hgood : ∀ j, IsGood (a' j))
    (htr : ∀ j b, (arcVelocity (fun t => a j (t, 0)) (endTime b)).1 0 ≠ 0)
    (htr' : ∀ j b, (arcVelocity (fun t => a' j (t, 0)) (endTime b)).1 0 ≠ 0)
    (hc : ∀ x, ∀ t ∈ coreDom x, (core c a x t).2 ∈ Ioo (0 : ℝ) 1)
    (hc' : ∀ x, ∀ t ∈ coreDom x, (core c' a' x t).2 ∈ Ioo (0 : ℝ) 1) :
    (coreTangle h htr hc one_pos σ).IsotopyStep (coreTangle h' htr' hc' one_pos σ') := by
  obtain ⟨π, ρ, Φ, Ψ, hπ, hρ, hΦ, hΨ, hΦc, hΨa⟩ := h.exists_reparam h' hset
  have hK : Skein.bandSet c = Skein.bandSet c' := by
    rw [← Skein.bandSet_comp_annulusReparam h'.1.1.2.1 hπ.2 hΦ]
    ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s, t, ht, hΦc i s t ht⟩
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s, t, ht, (hΦc i s t ht).symm⟩
  have hK' : Skein.arcBandSet a = Skein.arcBandSet a' := by
    rw [← Skein.arcBandSet_comp_rectReparam a' hρ.2 hΨ]
    exact arcBandSet_congr fun j p hp => (hΨa j p hp).symm
  have hσ : ∀ j b, σ' (ρ j) (Skein.endImage (Ψ j) b) = σ j b := fun j b => by
    have h1 : Skein.bandEnds a (fun j b => σ' (ρ j) (Skein.endImage (Ψ j) b)) =
        Skein.bandEnds a σ := by
      rw [Skein.bandEnds_congr fun j p hp => (hΨa j p hp).symm]
      exact (Skein.bandEnds_comp_rectReparam a' hρ.2 hΨ σ').trans hends.symm
    exact h.label_eq_of_endSegment_eq h1 (e := (j, b)) (e' := (j, b)) rfl
  obtain ⟨e, r', hl⟩ := exists_loopMoves o h.1.1 h'.1.1 hK
  obtain ⟨r, hr, ha⟩ := exists_arcMoves h' hgood hπ hρ hΦ hΨ hΨa
  rw [← hK'] at ha
  have hf := isFramedTangle_core h htr one_pos
  have hL : IsLoopsIn (Skein.bandSet c) fun i t => crossFrame 1 fun s => c i (t, s) :=
    ⟨hf.loops, core_mem_bandSet c⟩
  have hA : IsArcsIn ((𝓡∂ 2).boundary F) (Skein.arcBandSet a)
      fun j t => crossFrame 1 fun s => a j (t, s) :=
    ⟨hf.smooth, hf.injective, fun j t ht => core_mem_arcBandSet a j ht, hf.arc_interior,
      hf.end_boundary, hf.end_mem, hf.transverse, hf.independent, hf.vertical⟩
  have hb := isTangleBand_of_mem h hh ((isLoopsIn_iff_of_moves hl).1 hL)
    ((isArcsIn_iff_of_moves ha).1 hA)
  refine statedStep_trans (isotopyStep_of_moves h hh hL hA hl ha (coreTangle h htr hc one_pos
    σ).isTangleBand hb fun p => σ p.1 p.2) ?_
  refine isotopyStep_of_Icc (Equiv.ofBijective ρ hρ) r e r'
    (Φ := fun i p => crossFrame 1 fun s => c' (e i) (if r' i then -p.2 else p.2, s))
    (Ψ := fun j p => crossFrame 1 fun s => a' (ρ j) (revTime (r j) p.2, s))
    (fun i => ((hb.loops.smooth i).comp contDiff_snd.contMDiff).contMDiffOn)
    (fun j => (hb.smooth j).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2)
    (fun _ _ => hb) (fun i t => rfl) (fun j t _ => rfl) (fun i t => rfl) (fun j t _ => rfl)
    fun j b => (congrArg (σ' (ρ j)) (hr j b).symm).trans (hσ j b)

/-- **The cores of a smooth family of tangles of bands** which leave the boundary transversally are
isotopic. -/
theorem isotopyStep_coreTangle_of_family {C : ℝ → Fin n → ℝ × ℝ → F × ℝ}
    {A : ℝ → Fin m → ℝ × ℝ → F × ℝ} (hd : Skein.IsSmoothBandDeformation thickeningModel C A)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) (C u) (A u))
    (htr : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j b,
      (arcVelocity (fun t => A u j (t, 0)) (endTime b)).1 0 ≠ 0)
    (hh : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, ∀ t ∈ coreDom x, (core (C u) (A u) x t).2 ∈ Ioo (0 : ℝ) 1)
    (σ : Fin m → Bool → ℤˣ) (i₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1) (i₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1) :
    (coreTangle (h 0 i₀) (htr 0 i₀) (hh 0 i₀) one_pos σ).IsotopyStep
      (coreTangle (h 1 i₁) (htr 1 i₁) (hh 1 i₁) one_pos σ) := by
  refine isotopyStep_of_Icc (Equiv.refl _) (fun _ => false) (Equiv.refl _) (fun _ => false)
    (Φ := fun i q => crossFrame 1 fun s => C q.1 i (q.2, s))
    (Ψ := fun j q => crossFrame 1 fun s => A q.1 j (q.2, s)) (fun i => ?_) (fun j => ?_)
    (fun u hu => (coreTangle (h u hu) (htr u hu) (hh u hu) one_pos σ).isTangleBand)
    (fun i t => rfl) (fun j t _ => rfl) (fun i t => by simp; rfl) (fun j t _ => by simp; rfl)
    fun j b => by simp; rfl
  · refine (ContMDiff.contMDiffOn ((contMDiff_loopDir (C := fun u => C u i) (hd.1 i)
      (q := fun z : ℝ × ℝ => (z.1, z.2, 0)) (by fun_prop) (0, 1)).congr fun q => ?_))
    exact crossFrame_one ((hd.1 i).comp (contDiff_prodMk_right q.1).contMDiff) q.2
  · refine (contMDiffOn_bandDir (A := fun u => A u j) (hd.2 j)
      (q := fun z : ℝ × ℝ => (z.1, z.2, 0)) (by fun_prop) (fun q hq => ⟨hq.2, by norm_num⟩)
      (0, 1)).congr fun q hq => ?_
    exact (tangentMapWithin_across hq.2 (((h q.1 hq.1).1.2.1 j (q.2, 0)
      ⟨hq.2, by norm_num⟩).mdifferentiableWithinAt (by simp)) 1).symm

/-- Positive multiples of the framing of a tangle give a tangle. -/
theorem isTangleBand_scale {loop loop' : Fin n → ℝ → FramedPoint F}
    {arc arc' : Fin m → ℝ → FramedPoint F} (h : IsTangleBand loop arc)
    (hls : ∀ i, ContMDiff 𝓘(ℝ) thickeningModel.tangent ∞ (loop' i))
    (hlp : ∀ i, Periodic (loop' i) 1)
    (has : ∀ j, ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (arc' j) (Icc 0 1))
    (hl : ∀ i t, ∃ k : ℝ, 0 < k ∧ loop' i t = scale k (loop i t))
    (ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∃ k : ℝ, 0 < k ∧ arc' j t = scale k (arc j t)) :
    IsTangleBand loop' arc' := by
  have hend : ∀ b : Bool, endTime b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endTime]
  have hlp' : ∀ i t, (loop' i t).proj = (loop i t).proj := fun i t => by
    obtain ⟨k, -, e⟩ := hl i t
    rw [e]
    rfl
  have hap : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (arc' j t).proj = (arc j t).proj := fun j t ht => by
    obtain ⟨k, -, e⟩ := ha j t ht
    rw [e]
    rfl
  have hvel : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, arcVelocity (fun u => (arc' j u).proj) t =
      arcVelocity (fun u => (arc j u).proj) t := fun j t ht =>
    DFunLike.congr_fun (mfderivWithin_congr (I := 𝓘(ℝ)) (I' := thickeningModel)
      (f := fun u => (arc j u).proj) (f₁ := fun u => (arc' j u).proj) (x := t) (s := Icc 0 1)
      (fun x hx => hap j x hx) (hap j t ht)) (1 : ℝ)
  refine ⟨⟨hls, fun i t => hlp i t, fun i j s t e => ?_, fun i t => ?_⟩, has,
    fun i j s hs t ht e => ?_, fun i j s t ht => ?_, fun i t => ?_, fun j t ht => ?_,
    fun i t => ?_, fun j t ht => ?_, fun j b => ?_, fun j b => ?_, fun j t ht => ?_, fun j b => ?_,
    fun p q hpq hs => ?_⟩
  · exact h.loops.injective i j s t (by rw [← hlp', e, hlp'])
  · obtain ⟨k, hk, e⟩ := hl i t
    rw [show (fun u => (loop' i u).proj) = fun u => (loop i u).proj from funext (hlp' i)]
    have e' : (loop' i t).vector = k • (loop i t).vector := congrArg FramedPoint.vector e
    show LinearIndependent ℝ (M := Vec3) ![_, (loop' i t).vector]
    rw [e']
    exact linearIndependent_smul_right (h.loops.independent i t) hk.ne'
  · exact h.injective i j s hs t ht (by rw [← hap i s hs, e, hap j t ht])
  · rw [hlp', hap j t ht]
    exact h.disjoint i j s t ht
  · rw [FramedPoint.height, hlp']
    exact h.loop_height i t
  · rw [FramedPoint.height, hap j t ht]
    exact h.arc_height j t ht
  · rw [hlp']
    exact h.loop_interior i t
  · rw [hap j t (Ioo_subset_Icc_self ht)]
    exact h.arc_interior j t ht
  · rw [hap j _ (hend b)]
    exact h.end_boundary j b
  · rw [hvel j _ (hend b)]
    exact h.transverse j b
  · obtain ⟨k, hk, e⟩ := ha j t ht
    rw [hvel j t ht, e]
    exact linearIndependent_smul_right (h.independent j t ht) hk.ne'
  · obtain ⟨k, hk, e⟩ := ha j _ (hend b)
    obtain ⟨d, hd, e'⟩ := h.vertical j b
    refine ⟨k * d, mul_pos hk hd, ?_⟩
    rw [e]
    show k • (arc j (endTime b)).vector = _
    rw [e']
    simp
  · rw [hap _ _ (hend p.2), hap _ _ (hend q.2)] at hs
    rw [FramedPoint.height, FramedPoint.height, hap _ _ (hend p.2), hap _ _ (hend q.2)]
    exact h.heights_ne p q hpq hs

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Multiples of the velocity of a transversal. -/
theorem crossFrame_eq_scale (κ : ℝ) (f : ℝ → F × ℝ) : crossFrame κ f = scale κ (crossFrame 1 f) :=
  Skein.MarkedBridge.framedPoint_ext rfl <| by
    show _ = κ • (crossFrame 1 f).vector
    rw [vector_crossFrame, vector_crossFrame, one_smul]

/-- **A tangle is the core of its thickenings**, up to isotopy. -/
theorem isotopyStep_coreTangle_of_isAlong {α : Canon.Skein.StatedTangle F}
    {c : Fin α.numLoops → ℝ × ℝ → F × ℝ} {a : Fin α.numArcs → ℝ × ℝ → F × ℝ}
    (h : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) (hal : IsAlong α.loop α.arc c a)
    (htr : ∀ j b, (arcVelocity (fun t => a j (t, 0)) (endTime b)).1 0 ≠ 0)
    (hc : ∀ x, ∀ t ∈ coreDom x, (core c a x t).2 ∈ Ioo (0 : ℝ) 1) :
    α.IsotopyStep (coreTangle h htr hc one_pos fun j b => α.state (j, b)) := by
  have hf := (coreTangle h htr hc one_pos fun j b => α.state (j, b)).isTangleBand
  have hl : ∀ i t, ∃ k : ℝ, 0 < k ∧ α.loop i t = scale k (crossFrame 1 fun s => c i (t, s)) :=
    fun i t => by
      obtain ⟨κ, hκ, e⟩ := hal.loop i t
      refine ⟨κ, hκ, e.symm.trans ?_⟩
      rw [tangentMap_across ((h.1.1.1 i).mdifferentiableAt (by simp)), crossFrame_eq_scale]
  have ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      ∃ k : ℝ, 0 < k ∧ α.arc j t = scale k (crossFrame 1 fun s => a j (t, s)) := fun j t ht => by
    obtain ⟨κ, hκ, e⟩ := hal.arc j t ht
    refine ⟨κ, hκ, e.symm.trans ?_⟩
    rw [tangentMapWithin_across ht ((h.1.2.1 j (t, 0) ⟨ht, by norm_num⟩).mdifferentiableWithinAt
      (by simp)), crossFrame_eq_scale]
  have pos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ k : ℝ, 0 < k → 0 < (1 - u) * k + u := fun u hu k hk => by
    rcases hu.1.eq_or_lt with rfl | h0
    · simpa using hk
    · nlinarith [mul_nonneg (sub_nonneg.2 hu.2) hk.le]
  have hΦ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (fun q : ℝ × ℝ =>
      (⟨c i (q.2, 0), (1 - q.1) • (α.loop i q.2).vector +
        q.1 • (crossFrame 1 fun s => c i (q.2, s)).vector⟩ : FramedPoint F)) (Icc 0 1 ×ˢ univ) :=
    fun i => contMDiffOn_combination (y := fun q : ℝ × ℝ => c i (q.2, 0))
      (((α.isTangleBand.loops.smooth i).comp contDiff_snd.contMDiff).contMDiffOn.congr fun q _ =>
        Skein.MarkedBridge.framedPoint_ext (hal.loop_core i q.2) rfl)
      ((hf.loops.smooth i).comp contDiff_snd.contMDiff).contMDiffOn
      (contDiffOn_const.sub contDiffOn_fst) contDiffOn_fst
  have hΨ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (fun q : ℝ × ℝ =>
      (⟨a j (q.2, 0), (1 - q.1) • (α.arc j q.2).vector +
        q.1 • (crossFrame 1 fun s => a j (q.2, s)).vector⟩ : FramedPoint F)) (Icc 0 1 ×ˢ Icc 0 1) :=
    fun j => contMDiffOn_combination (y := fun q : ℝ × ℝ => a j (q.2, 0))
      (((α.isTangleBand.smooth j).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2).congr
        fun q hq => Skein.MarkedBridge.framedPoint_ext (hal.arc_core j hq.2) rfl)
      ((hf.smooth j).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2)
      (contDiffOn_const.sub contDiffOn_fst) contDiffOn_fst
  refine isotopyStep_of_Icc (Equiv.refl _) (fun _ => false) (Equiv.refl _) (fun _ => false) hΦ hΨ
    (fun u hu => isTangleBand_scale hf (fun i => ?_) (fun i t => ?_) (fun j => ?_) (fun i t => ?_)
      fun j t ht => ?_) (fun i t => ?_) (fun j t ht => ?_) (fun i t => ?_) (fun j t ht => ?_)
    fun j b => by simp; rfl
  · exact contMDiffOn_univ.1 ((hΦ i).comp (contDiff_prodMk_right u).contMDiff.contMDiffOn
      fun t _ => ⟨hu, mem_univ _⟩)
  · refine Skein.MarkedBridge.framedPoint_ext (h.1.1.2.1 i t 0) ?_
    show (1 - u) • (α.loop i (t + 1)).vector + u • (crossFrame 1 fun s => c i (t + 1, s)).vector = _
    rw [α.isTangleBand.loops.periodic i t]
    exact congrArg (fun p : FramedPoint F => _ + u • p.vector) (hf.loops.periodic i t)
  · exact (hΨ j).comp (contDiff_prodMk_right u).contMDiff.contMDiffOn fun t ht => ⟨hu, ht⟩
  · obtain ⟨k, hk, e⟩ := hl i t
    refine ⟨_, pos u hu k hk, Skein.MarkedBridge.framedPoint_ext rfl ?_⟩
    show (1 - u) • (α.loop i t).vector + u • _ = ((1 - u) * k + u) • FramedPoint.vector _
    rw [e, add_smul, mul_smul]
    rfl
  · obtain ⟨k, hk, e⟩ := ha j t ht
    refine ⟨_, pos u hu k hk, Skein.MarkedBridge.framedPoint_ext rfl ?_⟩
    show (1 - u) • (α.arc j t).vector + u • _ = ((1 - u) * k + u) • FramedPoint.vector _
    rw [e, add_smul, mul_smul]
    rfl
  · exact Skein.MarkedBridge.framedPoint_ext (hal.loop_core i t) (segment_zero _ _).symm
  · exact Skein.MarkedBridge.framedPoint_ext (hal.arc_core j ht) (segment_zero _ _).symm
  · exact Skein.MarkedBridge.framedPoint_ext rfl (segment_one _ _).symm
  · exact Skein.MarkedBridge.framedPoint_ext rfl (segment_one _ _).symm

end Published3.Links.Tangles
