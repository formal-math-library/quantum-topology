/-
The coloured edges of a family with diagonal values, self-loops included.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Faces.PolarShape
import Canon.Lemmas.StatementNotions.AxelrodSinger.LoopFamily

/-!
# Coloured edges with self-loops

In the coordinates of a piece the edges of any trivalent graph, self-loops included, are smooth
and closed at separated configurations, bounded on the parameters of trees, and converge on the
faces.  A self-loop is there the diagonal part at its place.

## Main results

* `StatementNotions.AxelrodSinger.IsLoopFamily.contDiffAt_pieceColourForms`
* `StatementNotions.AxelrodSinger.IsLoopFamily.pieceColourForms_closed`
* `StatementNotions.AxelrodSinger.IsLoopFamily.isTreeBounded_pieceColourForms`
* `StatementNotions.AxelrodSinger.IsLoopFamily.hasScaledLimit_colourFaceForms`
-/

open Set Filter Manifold Jacobi Jacobi.PointClusters Gauge Gauge.AxelrodSinger
open scoped Manifold ContDiff Topology
open Manifold3.KKT (familyModel familyPull position pieceBox pieceMap pieceMap_ne_of_separated
  BlockMap FamilyExtendsAt HasPairLimit IsTreeBounded)

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.AxelrodSinger

section Angular

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The angular form of the zero direction is zero. -/
theorem angularForm_zero (α : V → V →L[ℝ] EuclideanSpace ℝ (Fin 3)) (q : V) :
    angularForm (fun _ => 0) α q = 0 := by
  have h1 : (fun q : V => ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1)
      ((innerSL ℝ (‖(0 : EuclideanSpace ℝ (Fin 3))‖⁻¹ • (0 : EuclideanSpace ℝ (Fin 3)))).comp
        (α q))) = fun _ => 0 := by
    funext q
    ext v
    simp
  have h2 : _root_.extDeriv (fun _ : V => (0 : V [⋀^Fin 1]→L[ℝ] ℝ)) q = 0 := by
    ext v
    simp [_root_.extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  rw [angularForm, h1, h2, smul_zero, add_zero]
  ext v
  simp

end Angular

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {B : LinearMap.BilinForm ℝ E} {o : Manifold.Orientation (𝓡 3) M}
  {τ : ℝ → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {α : ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
  {Ω : ℝ → P.E → P.E → (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
  {ρ : ℝ × P.E → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
  {U : Set M} {s : M → P.E} {m : ℕ} {ι : Type*} {cl : Option (Fin m) → ι} (f : BlockMap cl)
  {f₀ : E3 → M} {r ε : ℝ} {z : Fin m → M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- On a face a point taken twice carries the diagonal part. -/
theorem colourFaceTwoForm_self (ξ ζ : E) (a : Fin m) (w : ℝ × (Fin m → E3)) :
    colourFaceTwoForm Ω B s f₀ z f τ α ρ ξ ζ a a w = blockDiagonalPart s f₀ z f ρ a ξ ζ w := by
  have h0 : blockDirection f₀ z f τ a a = fun _ => 0 := by
    funext w
    show (τ w.1 _).symm _ = 0
    rw [show f.offsetVector (some a, some a) w.2 = 0 by simp [BlockMap.offsetVector]]
    exact (congrArg (τ w.1 _).symm (ContinuousLinearMap.map_zero _)).trans (map_zero _)
  rw [colourFaceTwoForm, if_pos rfl, h0, angularForm_zero, smul_zero, sub_zero]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The values on a face of the negative family at the negative of a colour. -/
theorem colourFaceTwoForm_neg (ξ ζ : E) (a b : Fin m) :
    colourFaceTwoForm (-Ω) (-B) s f₀ z f τ α (-ρ) (-ξ) ζ a b =
      colourFaceTwoForm Ω B s f₀ z f τ α ρ ξ ζ a b := by
  funext w
  have hρ : blockDiagonalPart s f₀ z f (-ρ) a (-ξ) ζ w = blockDiagonalPart s f₀ z f ρ a ξ ζ w := by
    refine ContinuousAlternatingMap.ext fun v => ?_
    show -ρ _ _ (-ξ) ζ = ρ _ _ ξ ζ
    simp
  rw [colourFaceTwoForm, colourFaceTwoForm, familyComponent_neg, hρ,
    show (-B) (-ξ) ζ = B ξ ζ by simp]

variable [T2Space M] [DecidableEq ι] (h : IsLoopFamily Θ B τ α Ω ρ) (hd : IsFamilyData o τ α)
  (hs : IsParallelSection Θ U s) (he : IsEndParametrisation o f₀) (hr : r ≤ 1)
  (hε : IsRadius f₀ r z ε)
  (hzU : ∀ v, ∀ u ∈ Metric.closedBall (placeCentre f₀ (z v)) ε, placeMap f₀ (z v) u ∈ U)
include h hd hs he hr hε hzU

namespace IsLoopFamily

omit [DecidableEq ι] in
/-- A component extends continuously to the parameters of a tree at every pair, also at a point
taken twice. -/
theorem familyExtendsAt_component (hz : ∀ v, z v ≠ f₀ 0) {S : Tree m} (hS : S.Valid)
    (hiff : ∀ a b, S.root a = S.root b ↔ place f₀ z a = place f₀ z b) (a b : Fin m) (ξ ζ : E)
    (p₀ : Fin m → E3) :
    FamilyExtendsAt (familyComponent Ω s ξ ζ) S f₀ z ε (some a) (some b) p₀ := by
  by_cases hab : a = b
  · subst hab
    refine ⟨univ, univ_mem, _, fun w hw => (?_ : ContinuousAt (familyPull (familyComponent Ω s ξ ζ)
      (placedPoint S f₀ z (some a)) (placedPoint S f₀ z (some a))) w).continuousWithinAt,
      fun _ _ => rfl⟩
    have hp := eventually_contMDiffAt_placedPoint he hr hε hS hw.2.2 (some a)
    have hU := hzU a _ (point_mem_ball hS hw.2.2 (some a))
    exact (h.familyPull_component hd hs ξ ζ (hp.and hp) hU hU (Or.inr rfl)).1.continuousAt
  · have h1 := h.polar.familyExtendsAt_component he hr hε hz hzU hs hS hiff hab (-ξ) ζ p₀
    rwa [familyComponent_neg] at h1

section Piece

variable {κ : Type*} (e : κ → E) (D : Jacobi.Diagram (Fin m) Empty) (c : Fin m × Fin 3 → κ)

omit [DecidableEq ι] in
/-- The coloured edge of a slot is smooth and closed at a separated configuration of the piece. -/
theorem familyPull_piece {x : Fin m → E3} (hx : x ∈ pieceBox f₀ z ε)
    (hsep : x ∈ Manifold3.KKT.separatedSet (place f₀ z)) (t : ℝ) (a : Fin m × Fin 3) :
    ContDiffAt ℝ ∞ (familyPull (familyComponent Ω s (e (c a)) (e (c (D.slotPair a))))
        (fun x => pieceMap f₀ z x a.1) fun x => pieceMap f₀ z x (D.slotPair a).1) (t, x) ∧
      _root_.extDeriv (familyPull (familyComponent Ω s (e (c a)) (e (c (D.slotPair a))))
        (fun x => pieceMap f₀ z x a.1) fun x => pieceMap f₀ z x (D.slotPair a).1) (t, x) = 0 := by
  have hball := Manifold3.KKT.mem_closedBall_of_mem_pieceBox hx
  refine h.familyPull_component (w := ((t, x) : ℝ × (Fin m → E3))) hd hs _ _
    ((eventually_contMDiffAt_piece he hr hε hx a.1).and
      (eventually_contMDiffAt_piece he hr hε hx (D.slotPair a).1))
    (hzU _ _ (hball _)) (hzU _ _ (hball _)) ?_
  by_cases hab : a.1 = (D.slotPair a).1
  · exact Or.inr (by rw [hab])
  · exact Or.inl (pieceMap_ne_of_separated he hr hε (fun _ _ => Iff.rfl) hball hsep hab).1

omit [DecidableEq ι] in
/-- **The coloured edges are smooth at separated configurations**, self-loops included. -/
theorem contDiffAt_pieceColourForms {x : Fin m → E3} (hx : x ∈ pieceBox f₀ z ε)
    (hsep : x ∈ Manifold3.KKT.separatedSet (place f₀ z)) (t : ℝ) (a : Fin m × Fin 3) :
    ContDiffAt ℝ ∞ (pieceColourForms Ω e D s f₀ z c a) (t, x) :=
  (IsBoundedLinearMap.contDiff (𝕜 := ℝ) (E := (ℝ × (Fin m → E3)) [⋀^Fin 2]→L[ℝ] ℝ)
    (F := (ℝ × (Fin m → E3)) →L[ℝ] (ℝ × (Fin m → E3)) →L[ℝ] ℝ)
    Manifold3.KKT.isBoundedLinearMap_twoFormBilin).contDiffAt.comp (t, x)
      (h.familyPull_piece hd hs he hr hε hzU e D c hx hsep t a).1

omit [DecidableEq ι] in
/-- **The coloured edges are closed**, self-loops included. -/
theorem pieceColourForms_closed {x : Fin m → E3} (hx : x ∈ pieceBox f₀ z ε)
    (hsep : x ∈ Manifold3.KKT.separatedSet (place f₀ z)) (t : ℝ) (a : Fin m × Fin 3)
    (u v w : ℝ × (Fin m → E3)) :
    fderiv ℝ (pieceColourForms Ω e D s f₀ z c a) (t, x) u v w +
      fderiv ℝ (pieceColourForms Ω e D s f₀ z c a) (t, x) v w u +
        fderiv ℝ (pieceColourForms Ω e D s f₀ z c a) (t, x) w u v = 0 :=
  have h1 := h.familyPull_piece hd hs he hr hε hzU e D c hx hsep t a
  Manifold3.KKT.cyclic_fderiv_twoFormBilin (h1.1.differentiableAt (by simp)) h1.2 u v w

omit [DecidableEq ι] in
/-- **The coloured edges are bounded on the trees of a piece**, self-loops included. -/
theorem isTreeBounded_pieceColourForms (hz : ∀ v, z v ≠ f₀ 0) {J : Set ℝ} (hJ : IsCompact J)
    {K : Set (Fin m → E3)}
    (hK : ∀ x ∈ K, ∀ v, x v ∈ Metric.closedBall (placeCentre f₀ (z v)) ε) :
    IsTreeBounded (place f₀ z) D.tailSlots (pieceColourForms Ω e D s f₀ z c) J K := by
  intro S hS
  let cmp : Fin m × Fin 3 → (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ :=
    fun a => familyComponent Ω s (e (c a)) (e (c (D.slotPair a)))
  let Gp : Fin m × Fin 3 → ℝ × (Fin m → E3) → (ℝ × (Fin m → E3)) [⋀^Fin 2]→L[ℝ] ℝ := fun a =>
    familyPull (cmp a) (placedPoint S f₀ z (some a.1)) (placedPoint S f₀ z (some (D.slotPair a).1))
  have hbound : ∃ C : ℝ, ∀ t ∈ J, ∀ q ∈ closedParameters S f₀ z ε, S.Pos q →
      ∀ a ∈ D.tailSlots, ‖Gp a (t, q)‖ ≤ C := by
    refine (isCompact_closedParameters S f₀ z ε).induction_on
      (p := fun s => ∃ C : ℝ, ∀ t ∈ J, ∀ q ∈ s, S.Pos q → ∀ a ∈ D.tailSlots, ‖Gp a (t, q)‖ ≤ C)
      ⟨0, fun t _ q hq => absurd hq (notMem_empty q)⟩
      (fun s s' hss ⟨C, hC⟩ => ⟨C, fun t ht q hq => hC t ht q (hss hq)⟩)
      (fun s s' ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', fun t ht q hq hpos a ha =>
        hq.elim (fun h1 => (hC t ht q h1 hpos a ha).trans (le_max_left _ _))
          fun h1 => (hC' t ht q h1 hpos a ha).trans (le_max_right _ _)⟩) fun p₀ _ => ?_
    choose N hN F hF hEq using fun a : Fin m × Fin 3 =>
      h.familyExtendsAt_component hd hs he hr hε hzU hz hS.1 (fun u v => hS.2 u v) a.1
        (D.slotPair a).1 (e (c a)) (e (c (D.slotPair a))) p₀
    obtain ⟨δ, hδ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (iInter_mem.2 fun a : Fin m × Fin 3 => hN a)
    have hc : IsCompact (J ×ˢ (Metric.closedBall p₀ δ ∩ closedParameters S f₀ z ε)) :=
      hJ.prod ((isCompact_closedBall p₀ δ).inter_right isClosed_closure)
    choose C hC using fun a : Fin m × Fin 3 => hc.exists_bound_of_continuousOn
      ((hF a).mono fun w hw => ⟨mem_univ _, mem_iInter.1 (hsub hw.2.1) a, hw.2.2⟩)
    refine ⟨Metric.closedBall p₀ δ ∩ closedParameters S f₀ z ε,
      inter_mem (nhdsWithin_le_nhds (Metric.closedBall_mem_nhds p₀ hδ)) self_mem_nhdsWithin,
      ∑ a, |C a|, fun t ht q hq hpos a _ => ?_⟩
    rw [show Gp a (t, q) = F a (t, q) from
      hEq a ⟨mem_univ _, ⟨mem_iInter.1 (hsub hq.1) a, hq.2⟩, hpos⟩]
    exact ((hC a (t, q) ⟨ht, hq⟩).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun a => |C a|) (fun a _ => abs_nonneg _) (Finset.mem_univ a))
  obtain ⟨C, hC⟩ := hbound
  refine ⟨C, fun t ht q hq a ha u v => ?_⟩
  have hball : ∀ i : Fin m, S.point q (some i) ∈ Metric.closedBall (placeCentre f₀ (z i)) ε :=
    fun i => hK _ hq.2 i
  have hmem : q ∈ closedParameters S f₀ z ε := by
    refine subset_closure ⟨hq.1, ?_⟩
    rintro (_ | i)
    · rw [S.point_none, show place f₀ z none = f₀ 0 from rfl, placeCentre_infinity]
      exact Metric.mem_closedBall_self hε.pos.le
    · exact hball i
  have hdiff : ∀ i : Fin m, MDifferentiableAt 𝓘(ℝ, Fin m → E3) (𝓡 3)
      (fun x : Fin m → E3 => pieceMap f₀ z x i) (Manifold3.KKT.treePoints S q) := fun i =>
    ((contMDiffAt_placeMap he hr hε (a := some i) (hball i)).comp (Manifold3.KKT.treePoints S q)
      (contDiff_apply ℝ E3 i).contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  have hcomp := Manifold3.KKT.familyPull_comp (Ω := cmp a) (t := t) (hdiff a.1)
    (hdiff (D.slotPair a).1) ((Manifold3.KKT.contDiff_treePoints hS.1).differentiable (by simp) q)
  have heq : Manifold3.KKT.treeForms S (pieceColourForms Ω e D s f₀ z c) a (t, q) u v =
      Gp a (t, q) ![u, v] := by
    simp only [Manifold3.KKT.treeForms, Manifold3.KKT.pullForms, pieceColourForms,
      Manifold3.KKT.pieceForms, ContinuousLinearMap.bilinearComp_apply,
      Manifold3.KKT.twoFormBilin_apply]
    refine Eq.trans ?_ (DFunLike.congr_fun hcomp ![u, v]).symm
    exact congrArg _ (funext fun i => by fin_cases i <;> rfl)
  rw [heq, ← Manifold3.KKT.twoFormBilin_apply]
  exact (Manifold3.KKT.abs_twoFormBilin_le _ u v).trans
    (by gcongr; exact hC t ht q hmem hq.1.1 a ha)

end Piece

variable (hz : ∀ v, z v ≠ f₀ 0) (hcl : ∀ a b, cl a = cl b ↔ place f₀ z a = place f₀ z b)
  {N : Set (Fin m → E3)}
  (hN : ∀ x ∈ N, ∀ v, x v ∈ Metric.closedBall (placeCentre f₀ (z v)) ε)
include hz hcl hN

/-- One pair of a piece converges on a face, also a point taken twice. -/
theorem hasPairLimit_colourFaceTwoForm {q₀ : Fin m → E3} (hq₀ : q₀ ∈ f.genericSet N) (a b : Fin m)
    (ξ ζ : E) :
    HasPairLimit (familyComponent Ω s ξ ζ) (f.scaledPoint f₀ z a) (f.scaledPoint f₀ z b)
      (colourFaceTwoForm Ω B s f₀ z f τ α ρ ξ ζ a b) q₀ := by
  by_cases hab : a = b
  swap
  · have h1 := h.polar.hasPairLimit_colourFaceTwoForm f he hr hε hz hzU hcl hN hs hd hq₀ hab
      (-ξ) ζ
    rwa [familyComponent_neg, colourFaceTwoForm_neg] at h1
  subst hab
  have hsm := (f.eventually_contMDiffAt_scaledPoint hε hN hq₀ he hr a).mono fun p hp => hp.2
  have hU : f.scaledPoint f₀ z a (0, q₀) ∈ U := by
    rw [f.scaledPoint_zero]
    exact hzU a _ (f.position_first_mem_ball hε hN hq₀ (some a))
  obtain ⟨h1, -⟩ := h.diagonalPairForm_smooth_closed hd hs ξ ζ
  obtain ⟨V, hV, Γ, hΓ, hpos, hzero⟩ := Manifold3.KKT.hasPairLimit_of_apart
    (Ω := diagonalPairForm ρ s ξ ζ) (hs.1.preimage (continuous_fst.comp continuous_snd))
    (fun p₀ y hy => (contDiffWithinAt_formInChart p₀ hy.1 (h1 _ hy.2)).mono
      (inter_subset_left.trans (extChartAt_target_subset_range p₀))) hsm hsm (fun _ => hU)
    fun _ _ _ _ hxy => hxy
  refine HasPairLimit.congr ⟨V, hV, Γ, hΓ, fun t p hp hp0 => ?_, hzero⟩ ?_
  · rw [h.familyPull_self]
    exact hpos t p hp hp0
  · have hnear := (continuous_const.prodMk continuous_id).tendsto' q₀ ((0 : ℝ), q₀) rfl
      |>.eventually (f.eventually_contMDiffAt_scaledPoint hε hN hq₀ he hr a)
    filter_upwards [hnear] with q hq t
    have hm : MDifferentiableAt 𝓘(ℝ, E3) (𝓡 3) (placeMap f₀ (z a))
        (position (f.first (some a)) q) := by
      have h2 := hq.1.mdifferentiableAt (by simp)
      simpa [BlockMap.scaleMap] using h2
    rw [colourFaceTwoForm_self]
    refine ContinuousAlternatingMap.ext fun v => ?_
    have hv : v = ![v 0, v 1] := funext fun i => by fin_cases i <;> rfl
    rw [hv, familyPull_scaledPoint f hm hm]
    refine (diagonalPairForm_apply ξ ζ _ _).trans ?_
    exact congrArg (fun w => ρ (t, s (blockPlace f₀ z f a q)) w ξ ζ)
      (funext fun i => by fin_cases i <;> rfl)

/-- **The coloured edges converge on the faces of a piece**, self-loops included. -/
theorem hasScaledLimit_colourFaceForms {κ : Type*} (e : κ → E) (D : Jacobi.Diagram (Fin m) Empty)
    (c : Fin m × Fin 3 → κ) {J : Set ℝ} (hJ : IsCompact J) :
    f.HasScaledLimit D.tailSlots (pieceColourForms Ω e D s f₀ z c)
      (colourFaceForms Ω e D B s f₀ z f τ α ρ c) J N := by
  let cmp : Fin m × Fin 3 → (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ :=
    fun k => familyComponent Ω s (e (c k)) (e (c (D.slotPair k)))
  have hlim : ∀ q ∈ f.genericSet N, ∀ k : Fin m × Fin 3,
      HasPairLimit (cmp k) (f.scaledPoint f₀ z k.1) (f.scaledPoint f₀ z (D.slotPair k).1)
        (colourFaceTwoForm Ω B s f₀ z f τ α ρ (e (c k)) (e (c (D.slotPair k))) k.1
          (D.slotPair k).1) q := fun q hq k =>
    h.hasPairLimit_colourFaceTwoForm f hd hs he hr hε hzU hz hcl hN hq _ _ _ _
  refine ⟨fun t _ q hq k _ u v => ?_, fun t _ k _ q hq => ?_, fun Q hQ hQN => ?_⟩
  · have hev : ∀ᶠ σ in 𝓝[>] (0 : ℝ),
        familyPull (cmp k) (fun x => f.scaledPoint f₀ z k.1 (σ, x))
          (fun x => f.scaledPoint f₀ z (D.slotPair k).1 (σ, x)) (t, q) ![u, v] =
        f.scaledForms (pieceColourForms Ω e D s f₀ z c) σ k (t, q) u v :=
      (((continuous_id.prodMk continuous_const).tendsto' (0 : ℝ) ((0 : ℝ), q) rfl).eventually
        (eventually_scaledForms_pieceColourForms f he hr hε hN hq e D c k)).filter_mono
          nhdsWithin_le_nhds |>.mono fun σ hσ => (hσ t u v).symm
    refine Tendsto.congr' hev ?_
    rw [show colourFaceForms Ω e D B s f₀ z f τ α ρ c k (t, q) u v =
      colourFaceTwoForm Ω B s f₀ z f τ α ρ (e (c k)) (e (c (D.slotPair k))) k.1
        (D.slotPair k).1 (t, q) ![u, v] from Manifold3.KKT.twoFormBilin_apply _ u v]
    exact ((continuous_eval_const ![u, v]).tendsto _).comp ((hlim q hq k).tendsto t)
  · have hlin := Manifold3.KKT.isBoundedLinearMap_twoFormBilin (X := ℝ × (Fin m → E3))
    exact ((IsBoundedLinearMap.continuous (𝕜 := ℝ) (E := (ℝ × (Fin m → E3)) [⋀^Fin 2]→L[ℝ] ℝ)
      (F := (ℝ × (Fin m → E3)) →L[ℝ] (ℝ × (Fin m → E3)) →L[ℝ] ℝ) hlin).continuousAt.comp
        ((hlim q hq k).continuousAt t)).continuousWithinAt
  · refine hQ.induction_on
      (p := fun S => ∃ C : ℝ, ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ t ∈ J, ∀ q ∈ S, ∀ k ∈ D.tailSlots, ∀ u v,
        |f.scaledForms (pieceColourForms Ω e D s f₀ z c) σ k (t, q) u v| ≤ C * ‖u‖ * ‖v‖)
      ⟨0, Eventually.of_forall fun _ t _ q hq => absurd hq (notMem_empty q)⟩
      (fun S S' hss ⟨C, hC⟩ => ⟨C, hC.mono fun _ hσ t ht q hq => hσ t ht q (hss hq)⟩)
      (fun S S' ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', (hC.and hC').mono fun _ hσ t ht q hq k hk u v =>
        hq.elim (fun h1 => (hσ.1 t ht q h1 k hk u v).trans (by gcongr; exact le_max_left _ _))
          fun h1 => (hσ.2 t ht q h1 k hk u v).trans (by gcongr; exact le_max_right _ _)⟩)
      fun q₀ hq₀ => ?_
    choose V hV C hC using fun k : Fin m × Fin 3 => (hlim q₀ (hQN hq₀) k).bounded hJ
    have heq := eventually_all.2 fun k : Fin m × Fin 3 =>
      eventually_scaledForms_pieceColourForms (Ω := Ω) (s := s) f he hr hε hN (hQN hq₀) e D c k
    rw [nhds_prod_eq] at heq
    obtain ⟨pa, hpa, pb, hpb, hpab⟩ := eventually_prod_iff.1 heq
    refine ⟨(⋂ k, V k) ∩ {q | pb q}, mem_nhdsWithin_of_mem_nhds (inter_mem (iInter_mem.2 hV) hpb),
      ∑ k, |C k|, ?_⟩
    filter_upwards [eventually_all.2 hC, hpa.filter_mono nhdsWithin_le_nhds] with σ hσ hpas
      t ht q hq k _ u v
    rw [hpab hpas hq.2 k t u v, ← Manifold3.KKT.twoFormBilin_apply]
    refine (Manifold3.KKT.abs_twoFormBilin_le _ u v).trans (by
      gcongr
      exact ((hσ k t ht q (mem_iInter.1 hq.1 k)).trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun k => |C k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k)))

end IsLoopFamily

end StatementNotions.AxelrodSinger

end
