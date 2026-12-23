import Canon.Lemmas.Skein.SLnCut.LiftsCrossings
import Canon.Lemmas.Skein.SLnCut.TurnExists
import Canon.Lemmas.Skein.Wall.TransverseGraph

/-!
# The strand through a crossing in the coordinates of a chart

Near a crossing of a web in transverse position, the web is the graph of a smooth curve over the
distance `x` from the wall, and its oriented framed points over a point of the graph have one
direction and one part of the framing in the plane `x = 0`, up to positive factors.

## Main definitions

* `Skein.SLnCut.IsStrand ψ W q₀ N Γ z σ l`.

## Main results

* `Skein.SLnCut.exists_smul_eq_of_mem_webFrames`: the framed points over a point passed once.
* `Skein.SLnCut.exists_isStrand`: strands exist.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle

noncomputable section

namespace Skein.SLnCut

open Fibred KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {n nC nE : ℕ}

/-- In the open set `N` of the chart `ψ` the web `W` lies on the graph `Γ` over the first
coordinate, through `q₀` at `0`; for `|x| ≤ l` the graph is in the web and in `N`, and the framed
points over it have the direction `σ • deriv Γ x` and the part `z x` in the plane, up to
positive factors. -/
structure IsStrand (ψ : Coords → S × ℝ) (W : FramedWeb I S n) (q₀ : Coords) (N : Set Coords)
    (Γ : ℝ → Coords) (z : ℝ → ℝ × ℝ) (σ l : ℝ) : Prop where
  /-- The set is open. -/
  isOpen : IsOpen N
  /-- The length is positive. -/
  pos : 0 < l
  /-- The sign is one. -/
  sign : σ = 1 ∨ σ = -1
  /-- The graph is smooth. -/
  contDiff : ContDiff ℝ ∞ Γ
  /-- It is a graph over the first coordinate. -/
  apply_zero : ∀ x, Γ x 0 = x
  /-- It passes `q₀`. -/
  eq_center : Γ 0 = q₀
  /-- The part in the plane is continuous. -/
  continuous : Continuous z
  /-- The graph is in `N` and in the web. -/
  mem : ∀ x ∈ Icc (-l) l, Γ x ∈ N ∧ ψ (Γ x) ∈ W.carrier
  /-- The web is on the graph. -/
  eq : ∀ q ∈ N, ψ q ∈ W.carrier → Γ (q 0) = q
  /-- The framed points over the graph. -/
  frames : ∀ x ∈ Icc (-l) l, ∀ y ∈ W.frames, y.1 = ψ (Γ x) → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    fibreCoord ψ y.1 y.2.1 = (a * σ) • deriv Γ x ∧
      planePart (fibreCoord ψ y.1 y.2.1) (fibreCoord ψ y.1 y.2.2) = b • z x

variable {o : Manifold.Orientation I S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

omit [FiniteDimensional ℝ E] in
/-- The oriented framed points of a drawing over a point that is no end are the representatives
of the framed point of the curve that passes it. -/
theorem exists_smul_eq_of_mem_webFrames (hp : IsWebParam n c e) {k : Fin nC ⊕ Fin nE} {t : ℝ}
    (ht : t ∈ drawnDomain k) (hend : ∀ x, (endFrame e x).proj ≠ drawnCurve c e k t)
    {y : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} (hy : y ∈ webFrames c e)
    (hyk : y.1 = drawnCurve c e k t) :
    ∃ a b d : ℝ, 0 < a ∧ 0 < b ∧ y = ⟨(Sum.elim c e k t).proj,
      a • curveVelocity (Sum.elim c e k) (drawnDomain k) t,
      b • (Sum.elim c e k t).2 + d • curveVelocity (Sum.elim c e k) (drawnDomain k) t⟩ := by
  rcases hy with hy | hy <;> obtain ⟨i, r, hr, a, b, d, ha, hb, rfl⟩ := mem_iUnion.1 hy <;>
    rcases k with i₀ | j₀
  · obtain ⟨rfl, m, rfl⟩ := hp.2.2.1 i₀ i t r hyk.symm
    refine ⟨a, b, d, ha, hb, ?_⟩
    have hper : Function.Periodic (fun t => (⟨(c i₀ t).proj, curveVelocity (c i₀) univ t,
        (c i₀ t).2⟩ : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))) 1 := fun t => by
      refine tangentPair_ext (congrArg Bundle.TotalSpace.proj ((hp.1 i₀).2.1 t)) ?_ ?_
      · exact curveVelocity_add_one (hp.1 i₀).1 (hp.1 i₀).2.1 t
      · exact congrArg (fun z : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (z.2 : E × ℝ))
          ((hp.1 i₀).2.1 t)
    have h2 := hper.int_mul m t
    rw [mul_one] at h2
    exact congrArg (fun z : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
      (⟨z.1, a • z.2.1, b • z.2.2 + d • z.2.1⟩ : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))) h2
  · exact absurd hyk (hp.2.2.2.1 i j₀ r t ht)
  · exact absurd hyk.symm (hp.2.2.2.1 i₀ i t r hr)
  · rcases hp.2.2.2.2.1 j₀ i t ht r hr hyk.symm with ⟨rfl, rfl⟩ | ⟨h0, -, -⟩
    · exact ⟨a, b, d, ha, hb, rfl⟩
    · rcases h0 with rfl | rfl
      exacts [absurd rfl (hend (j₀, false)), absurd rfl (hend (j₀, true))]

omit [FiniteDimensional ℝ E] in
/-- The representatives of an oriented framed point of a web are oriented framed points. -/
theorem smul_add_mem_frames {W : FramedWeb I S n} {y : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hy : y ∈ W.frames) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (d : ℝ) :
    (⟨y.1, a • y.2.1, b • y.2.2 + d • y.2.1⟩ : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) ∈
      W.frames := by
  obtain ⟨nC, nE, c, e, s, -, hf, -, -⟩ := W.exists_param
  have key : ∀ (F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (D : Set ℝ),
      y ∈ framedPoints F D → (⟨y.1, a • y.2.1, b • y.2.2 + d • y.2.1⟩ :
        TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) ∈ framedPoints F D := by
    rintro F D ⟨t, ht, α, β, γ, hα, hβ, rfl⟩
    refine ⟨t, ht, a * α, b * β, b * γ + d * α, mul_pos ha hα, mul_pos hb hβ,
      tangentPair_ext rfl ?_ ?_⟩
    · exact smul_smul a α _
    · have h : ∀ v f : E × ℝ, b • (β • f + γ • v) + d • α • v = (b * β) • f + (b * γ + d * α) • v :=
        fun v f => by module
      exact h _ _
  rw [hf] at hy ⊢
  exact hy.imp (fun h => (mem_iUnion.1 h).elim fun i hi => mem_iUnion.2 ⟨i, key _ _ hi⟩)
    fun h => (mem_iUnion.1 h).elim fun i hi => mem_iUnion.2 ⟨i, key _ _ hi⟩

/-- **The strand through a crossing.** -/
theorem exists_isStrand [T2Space S] (hψ : IsWallChart o A ch ψ) {W : FramedWeb I S n}
    (hp : IsWebParam n c e) (hf : W.frames = webFrames c e) (hv : W.vertices = webVertices e)
    (hT : IsTransversePosition A c e) {q₀ : Coords} (hq : ψ q₀ ∈ W.carrier) (hA : (ψ q₀).1 ∈ A)
    {N₀ : Set Coords} (hN₀ : IsOpen N₀) (hq₀ : q₀ ∈ N₀) (hvert : ∀ q ∈ N₀, ψ q ∉ W.vertices) :
    ∃ N Γ z σ l, N ⊆ N₀ ∧ IsStrand ψ W q₀ N Γ z σ l := by
  classical
  have hF := hψ.isFibreChart
  have hq00 : q₀ 0 = 0 := by
    have := (hψ.mem_wall_iff _ (hF.proj_mem_source q₀)).1 hA
    rw [hF.chart_proj] at this
    simpa using this
  obtain ⟨k, t₀, hD₀, hk, htr⟩ : ∃ k t₀, drawnDomain k ∈ 𝓝 t₀ ∧ drawnCurve c e k t₀ = ψ q₀ ∧
      IsTransverseAtB I A (fun t => (Sum.elim c e k t).proj.1) t₀ := by
    rcases (FramedWeb.mem_carrier_iff_of_frames_eq hf).1 hq with ⟨i, t, h⟩ | ⟨j, t, ht, h⟩
    · exact ⟨.inl i, t, univ_mem, h, hT.circle i t (h ▸ hA)⟩
    · have h0 : t ≠ 0 := fun h' => hT.end_notMem (j, false) (by
        show (e j 0).proj.1 ∈ A
        rw [← h', h]
        exact hA)
      have h1 : t ≠ 1 := fun h' => hT.end_notMem (j, true) (by
        show (e j 1).proj.1 ∈ A
        rw [← h', h]
        exact hA)
      have hio : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ht.1 h0.symm, lt_of_le_of_ne ht.2 h1⟩
      exact ⟨.inr j, t, Icc_mem_nhds hio.1 hio.2, h, hT.edge j t hio (h ▸ hA)⟩
  set F := Sum.elim c e k with hFdef
  set D := drawnDomain k with hDdef
  have hFC : IsFramedCurve F D := by
    rcases k with i | j
    exacts [(hp.1 i).1, (hp.2.1 j).1]
  have hFk : ∀ t, (F t).proj = drawnCurve c e k t := fun t => by cases k <;> rfl
  have hUD : UniqueDiffOn ℝ D := by
    rcases k with i | j
    exacts [uniqueDiffOn_univ, uniqueDiffOn_Icc zero_lt_one]
  have hF0 : (F t₀).proj = ψ q₀ := (hFk t₀).trans hk
  -- the coordinates of the curve
  set γ : ℝ → Coords := fun t => fibreInv ψ (F t).proj with hγ
  set O₁ : Set ℝ := interior D ∩ (fun t => (F t).proj) ⁻¹' range ψ
  have hO₁ : IsOpen O₁ := (hFC.1.continuousOn.mono interior_subset).isOpen_inter_preimage
    isOpen_interior hF.isOpen_range
  have hγd : ∀ t ∈ O₁, HasDerivAt γ (fibreCoord ψ (F t).proj (curveVelocity F D t)) t :=
    fun t ht => (hasDerivWithinAt_fibreInv hF
      ((hFC.1 t (interior_subset ht.1)).mdifferentiableWithinAt (by simp)) ht.2).hasDerivAt
      (mem_interior_iff_mem_nhds.1 ht.1)
  have hγs : ContDiffOn ℝ ∞ γ O₁ := fun t ht => by
    have h1 := (hF.contMDiffAt_fibreInv ht.2).comp t
      (hFC.1.contMDiffAt (mem_interior_iff_mem_nhds.1 ht.1))
    exact h1.contDiffAt.contDiffWithinAt
  set f : ℝ → ℝ := fun t => γ t 0
  have hfd : ∀ t ∈ O₁, HasDerivAt f (fibreCoord ψ (F t).proj (curveVelocity F D t) 0) t :=
    fun t ht => (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t (hγd t ht)
  have hfs : ContDiffOn ℝ ∞ f O₁ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp_contDiffOn hγs
  have ht₁ : t₀ ∈ O₁ := ⟨mem_interior_iff_mem_nhds.2 hD₀, ⟨q₀, hF0.symm⟩⟩
  have hγ₀ : γ t₀ = q₀ := by
    show fibreInv ψ (F t₀).proj = q₀
    rw [hF0, hF.fibreInv_apply]
  have hne : deriv f t₀ ≠ 0 := by
    rw [(hfd t₀ ht₁).deriv]
    exact fibreCoord_zero_ne_zero hψ hD₀ hFC.1 ⟨q₀, hF0.symm⟩ (by rw [hF0]; exact hA) htr
  set σ : ℝ := if 0 < deriv f t₀ then 1 else -1 with hσ
  have hσ1 : σ = 1 ∨ σ = -1 := by by_cases h : 0 < deriv f t₀ <;> simp [hσ, h]
  have hσpos : 0 < σ * deriv f t₀ := by
    by_cases h : 0 < deriv f t₀ <;> simp only [hσ, h, if_true, if_false]
    · linarith
    · linarith [lt_of_le_of_ne (not_lt.1 h) hne]
  set O : Set ℝ := O₁ ∩ (fun t => σ * deriv f t) ⁻¹' Ioi 0
  have hO : IsOpen O := (continuousOn_const.mul
    (hfs.continuousOn_deriv_of_isOpen hO₁ (by simp))).isOpen_inter_preimage hO₁ isOpen_Ioi
  have hOt : t₀ ∈ O := ⟨ht₁, hσpos⟩
  obtain ⟨δ, ρ, G, hδ, hρ, hG, hwin, -, hsurj, heq⟩ :=
    exists_contDiff_graph_of_deriv_ne_zero (Y := fun t => (γ t, t)) hO hOt
      (hfs.mono inter_subset_left) ((hγs.mono inter_subset_left).prodMk contDiffOn_id) hne
  have hf0 : f t₀ = 0 := by
    show γ t₀ 0 = 0
    rw [hγ₀, hq00]
  rw [hf0] at hsurj heq
  simp only [sub_zero, zero_sub, zero_add] at hsurj heq
  set T : ℝ → ℝ := fun x => (G x).2
  set Γ : ℝ → Coords := fun x => !₂[x, (G x).1 1, (G x).1 2] with hΓ
  have hG1 : ContDiff ℝ ∞ fun x => (G x).1 := contDiff_fst.comp hG
  have hTs : ContDiff ℝ ∞ T := contDiff_snd.comp hG
  have hΓs : ContDiff ℝ ∞ Γ := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact contDiff_id
    · exact (contDiff_euclidean.1 hG1) 1
    · exact (contDiff_euclidean.1 hG1) 2
  have hΓ0 : ∀ x, Γ x 0 = x := fun x => rfl
  have hgraph : ∀ s ∈ Icc (t₀ - δ) (t₀ + δ), |f s| ≤ ρ → T (f s) = s ∧ Γ (f s) = γ s := by
    intro s hs hfs'
    have h := heq s hs hfs'
    refine ⟨(congrArg Prod.snd h).symm, ?_⟩
    have h1 : (G (f s)).1 = γ s := (congrArg Prod.fst h).symm
    show !₂[f s, (G (f s)).1 1, (G (f s)).1 2] = γ s
    rw [h1]
    ext i
    fin_cases i <;> rfl
  have hat : ∀ x, |x| ≤ ρ → T x ∈ Icc (t₀ - δ) (t₀ + δ) ∧ f (T x) = x ∧ Γ x = γ (T x) := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := hsurj x (abs_le.1 hx)
    obtain ⟨h1, h2⟩ := hgraph s hs hx
    rw [h1]
    exact ⟨hs, rfl, h2⟩
  have hΓq : Γ 0 = q₀ := by
    have h := (hgraph t₀ ⟨by linarith, by linarith⟩ (by rw [hf0, abs_zero]; exact hρ.le)).2
    rw [hf0, hγ₀] at h
    exact h
  -- derivatives along the graph
  have hder : ∀ x, |x| < ρ → fibreCoord ψ (F (T x)).proj (curveVelocity F D (T x)) =
      (deriv f (T x)) • deriv Γ x := by
    intro x hx
    obtain ⟨hTx, hfx, -⟩ := hat x hx.le
    have hmem := hwin hTx
    have hev : Γ =ᶠ[𝓝 x] γ ∘ T :=
      Filter.eventuallyEq_of_mem ((isOpen_lt continuous_abs continuous_const).mem_nhds hx)
        fun y (hy : |y| < ρ) => (hat y hy.le).2.2
    have h1 := ((hγd _ hmem.1).scomp x (hTs.differentiable (by simp) x).hasDerivAt
      ).congr_of_eventuallyEq hev
    rw [h1.deriv, (hfd _ hmem.1).deriv]
    have h2 : HasDerivAt (fun y => Γ y 0)
        (deriv T x * fibreCoord ψ (F (T x)).proj (curveVelocity F D (T x)) 0) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt x h1
    have h3 := h2.unique ((hasDerivAt_id x).congr_of_eventuallyEq (Eventually.of_forall hΓ0))
    rw [smul_smul, mul_comm, h3, one_smul]
  -- the open set
  have hendk : ∀ x, (endFrame e x).proj ≠ drawnCurve c e k t₀ := fun x hx =>
    hT.end_notMem x (by rw [hx, hk]; exact hA)
  have htime := hp.eventually_exists_time hf (mem_of_mem_nhds hD₀) hendk hδ
  rw [hk] at htime
  obtain ⟨U, hU, hUo, hqU⟩ := eventually_nhds_iff.1 htime
  set N : Set Coords := N₀ ∩ ψ ⁻¹' U ∩ {q | |q 0| < ρ}
  have hN : IsOpen N := (hN₀.inter (hUo.preimage hF.contMDiff.continuous)).inter
    (isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).abs continuous_const)
  have hqN : q₀ ∈ N := ⟨⟨hq₀, hqU⟩, by show |q₀ 0| < ρ; rw [hq00, abs_zero]; exact hρ⟩
  obtain ⟨η, hη, hηN⟩ := Metric.eventually_nhds_iff.1 (show ∀ᶠ x in 𝓝 (0 : ℝ), Γ x ∈ N from
    hΓs.continuous.continuousAt.preimage_mem_nhds (hN.mem_nhds (by rw [hΓq]; exact hqN)))
  set l : ℝ := min η ρ / 2 with hl
  have hl0 : 0 < l := half_pos (lt_min hη hρ)
  have hlρ : ∀ x ∈ Icc (-l) l, |x| < ρ ∧ Γ x ∈ N := fun x hx => by
    have h := abs_le.2 (show -l ≤ x ∧ x ≤ l from hx)
    have h1 := min_le_left η ρ
    have h2 := min_le_right η ρ
    exact ⟨by linarith, hηN (by rw [Real.dist_eq, sub_zero]; linarith)⟩
  -- the part in the plane
  set w : ℝ → Coords := fun t => fibreCoord ψ (F t).proj (curveVelocity F D t)
  set g : ℝ → Coords := fun t => fibreCoord ψ (F t).proj (F t).2
  have hvel : ContinuousOn (fun t => (⟨(F t).proj, curveVelocity F D t⟩ :
      TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))) D :=
    (hFC.1.continuousOn_tangentMapWithin (by simp) (uniqueMDiffOn_iff_uniqueDiffOn.2 hUD)).comp
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
        (continuous_id.prodMk (continuous_const (y := (1 : ℝ))))).continuousOn fun r hr => hr
  have hpc : ContinuousOn (fun t => planePart (w t) (g t)) O := fun t ht => by
    have hw := (continuousWithinAt_fibreCoord hF (hvel t (interior_subset ht.1.1)) ht.1.2).mono
      (fun r (hr : r ∈ O) => interior_subset hr.1.1)
    have hg := (continuousWithinAt_fibreCoord hF (hFC.2.1 t (interior_subset ht.1.1)) ht.1.2).mono
      (fun r (hr : r ∈ O) => interior_subset hr.1.1)
    have happ : ∀ (i : Fin 3) {u : ℝ → Coords}, ContinuousWithinAt u O t →
        ContinuousWithinAt (fun r => u r i) O t := fun i u hu =>
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).continuousAt.comp_continuousWithinAt hu
    have hv0 : w t 0 ≠ 0 := by
      have h2 : 0 < σ * deriv f t := ht.2
      rw [(hfd t ht.1).deriv] at h2
      exact (mul_ne_zero_iff.1 h2.ne').2
    exact ((happ 1 hg).sub (((happ 0 hg).mul (happ 1 hw)).div (happ 0 hw) hv0)).prodMk
      ((happ 2 hg).sub (((happ 0 hg).mul (happ 2 hw)).div (happ 0 hw) hv0))
  refine ⟨N, Γ, fun x => planePart (w (T (max (-l) (min l x)))) (g (T (max (-l) (min l x)))), σ, l,
    fun q hq => hq.1.1, hN, hl0, hσ1, hΓs, hΓ0, hΓq, ?_, fun x hx => ⟨(hlρ x hx).2, ?_⟩, ?_, ?_⟩
  · refine hpc.comp_continuous (hTs.continuous.comp
      (continuous_const.max (continuous_const.min continuous_id))) fun x => hwin (hat _ ?_).1
    exact (hlρ _ ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩).1.le
  · obtain ⟨hTx, -, hΓx⟩ := hat x (hlρ x hx).1.le
    have hm := hwin hTx
    rw [hΓx, show ψ (γ (T x)) = (F (T x)).proj from hF.apply_fibreInv hm.1.2, hFk]
    refine (FramedWeb.mem_carrier_iff_of_frames_eq hf).2 ?_
    rcases k with i | j
    · exact Or.inl ⟨i, _, rfl⟩
    · exact Or.inr ⟨j, _, interior_subset hm.1.1, rfl⟩
  · intro q hqN hqW
    obtain ⟨r, hr, hrq⟩ := hU (ψ q) hqN.1.2 hqW
    have hrw : r ∈ Icc (t₀ - δ) (t₀ + δ) := by
      rw [abs_lt] at hr
      exact ⟨by linarith, by linarith⟩
    have hγr : γ r = q := by
      show fibreInv ψ (F r).proj = q
      rw [hFk, hrq, hF.fibreInv_apply]
    have h := (hgraph r hrw (by show |γ r 0| ≤ ρ; rw [hγr]; exact hqN.2.le)).2
    rwa [show f r = q 0 by show γ r 0 = _; rw [hγr], hγr] at h
  · intro x hx y hy hyx
    obtain ⟨hTx, -, hΓx⟩ := hat x (hlρ x hx).1.le
    have hm := hwin hTx
    have hpx : ψ (Γ x) = (F (T x)).proj := by rw [hΓx]; exact hF.apply_fibreInv hm.1.2
    have hend : ∀ z, (endFrame e z).proj ≠ drawnCurve c e k (T x) := fun z hz => by
      refine hvert (Γ x) (hlρ x hx).2.1.1 ?_
      rw [hv, hpx, hFk, ← hz]
      refine ⟨?_, z, rfl⟩
      rw [hz, ← hFk, ← hpx]
      exact fst_mem_interior hψ _
    obtain ⟨a, b, d, ha, hb, rfl⟩ := exists_smul_eq_of_mem_webFrames hp (interior_subset hm.1.1)
      hend (hf ▸ hy) (hyx.trans (hpx.trans (hFk _)))
    refine ⟨a * (σ * deriv f (T x)), b, mul_pos ha hm.2, hb, ?_, ?_⟩
    · show fibreCoord ψ (F (T x)).proj (a • curveVelocity F D (T x)) = _
      have h1 : fibreCoord ψ (F (T x)).proj (a • curveVelocity F D (T x)) = a • w (T x) := by
        simp [w, fibreCoord]; rfl
      have h2 : a * (σ * deriv f (T x)) * σ = a * deriv f (T x) := by
        rcases hσ1 with h | h <;> rw [h] <;> ring
      rw [h1, h2, mul_smul]
      exact congrArg (a • ·) (hder x (hlρ x hx).1)
    · have hx' : max (-l) (min l x) = x := by rw [min_eq_right hx.2, max_eq_right hx.1]
      simp only [hx']
      show planePart (fibreCoord ψ (F (T x)).proj (a • curveVelocity F D (T x)))
        (fibreCoord ψ (F (T x)).proj (b • (F (T x)).2 + d • curveVelocity F D (T x))) = _
      have hlin : fibreCoord ψ (F (T x)).proj (b • (F (T x)).2 + d • curveVelocity F D (T x)) =
          b • g (T x) + d • w (T x) := by
        simp [w, g, fibreCoord]; rfl
      have h1 : fibreCoord ψ (F (T x)).proj (a • curveVelocity F D (T x)) = a • w (T x) := by
        simp [w, fibreCoord]; rfl
      have h2 : 0 < σ * deriv f (T x) := hm.2
      rw [(hfd _ hm.1).deriv] at h2
      rw [hlin, h1, planePart_smul_add (mul_ne_zero_iff.1 h2.ne').2 ha.ne']

end Skein.SLnCut
