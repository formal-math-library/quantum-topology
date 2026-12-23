/-
Sides below the tube of a knot, read in the manifold and after surgery on the knot.
-/
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.CarriedChains
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.TubeSystems
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.UpperExchange
import Canon.Lemmas.FurtherProofs.FloerNaturality.FacedTowers.Proofs.LensPairs
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.LowerLoops
import Canon.Surface.Basic.Witnesses.Genus

/-!
# Readings of the sides below a tube

A side of a based three-manifold which leaves the closed tube of a knot above it is a side of the
manifold after surgery on the knot.  The boundaries of both are read on based surfaces, and the
identification of the manifolds off the tube identifies these surfaces with their orientations.  The
handlebodies below are the same, and those above differ by an exchange of circles.

## Main results

* `RefinedNotions.isOrientationPreservingOn_of_toBase`: orientations of surfaces off the tube.
* `RefinedNotions.exists_isExchangeSystem_of_toBase`: the circles above a side below the tube.
* `RefinedNotions.exists_isUpperExchange`, `RefinedNotions.exists_isCarriedSide`: the identification of
  the boundaries and the handlebodies.
* `RefinedNotions.exists_isCarriedSide_vertexOver`: readings of all sides below the tube.
-/

open Set Filter Canon FloerAnalysis HeegaardFloer FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality FurtherProofs.ContactClass BasedSurface
open GaugeAnalysis.KnotExterior
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff Topology

noncomputable section

namespace RefinedNotions

variable {X X₀ : BasedThreeManifold} {L : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube L}
  (E : DualTube X X₀ T)

/-- **Orientations of surfaces off the tube.** The surfaces of two diagrams, in the surgered
manifold and in the manifold, are identified with their orientations as boundaries. -/
theorem isOrientationPreservingOn_of_toBase {D₀ : AnalyticDiagram (reversed X₀).orientation}
    {D : AnalyticDiagram (reversed X).orientation}
    (h₁ : ∀ y, E.toBase y ∈ D.lowerBody ↔ y ∈ D₀.lowerBody)
    (h₂ : ∀ y, E.toBase y ∈ D.upperBody ↔ y ∈ D₀.upperBody)
    (hK : ∀ x, D₀.inclusion x ∉ range (E.knot 0))
    {φ : D₀.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface}
    (hφ : ∀ x, D.inclusion (φ x) = E.toBase (D₀.inclusion x)) :
    IsOrientationPreservingOn φ univ := by
  intro x _
  have h := D.isDiagram.complexStructure
  have h₀ := D₀.isDiagram.complexStructure
  obtain ⟨ψ, hψ, hψi, hψo, hψ0, hψK, hψ1, hψ2⟩ := exists_ball_at_surface h₀ x
    ((Knot.Tube.isOpen_compl_range E.knot 0).mem_nhds (hK x))
  obtain ⟨κ, hκ, hκd, hκ0⟩ := MOV.exists_planeLift h₀ hψ hψ1 hψ2
  have hx : κ 0 = x := h₀.isEmbedding.injective ((congrFun hκ 0).trans (by simp [hψ0]))
  have hφd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (κ 0) := φ.mdifferentiable (by simp) _
  have hψE : ∀ v, ψ v ∉ range (E.knot 0) := fun v => hψK (mem_range_self v)
  have hp : (Manifold.Orientation.euclidean 3).Preserves (reversed X).orientation (E.toBase ∘ ψ) :=
    fun v => Manifold.Orientation.PreservesAt.comp (E.preservesAt_toBase _ (hψE v)).neg_neg (hψo v)
      ((E.isLocalDiffeomorphAt_toBase (hψE v)).mdifferentiableAt (by simp))
      ((hψ v).mdifferentiableAt (by simp))
  obtain ⟨c, c', hc, hc', hcc⟩ :=
    MOV.exists_isHeegaardCrossing_of_ball h₀ hψ hψi hψo hψ1 hψ2 hκ hκd
  obtain ⟨b, b', hb, hb', hbb⟩ := MOV.exists_isHeegaardCrossing_of_ball h (ψ := E.toBase ∘ ψ)
    (κ := φ ∘ κ) (fun v => (hψ v).comp _ _ (E.isLocalDiffeomorphAt_toBase (hψE v)))
    (E.toBase.injective.comp hψi) hp (fun v => (h₁ _).trans (hψ1 v))
    (fun v => (h₂ _).trans (hψ2 v))
    (funext fun z => (hφ _).trans (congrArg E.toBase (congrFun hκ z))) (hφd.comp 0 hκd)
  have h3 := h₀.frame c c' 1 1 1 (hc ▸ hκ0 _ one_ne_zero) (hc' ▸ hκ0 _ Complex.I_ne_zero) hcc
  rw [mfderiv_comp 0 hφd hκd] at hb hb'
  have hA := MOV.injective_mfderiv φ (κ 0)
  have h4 := h.frame b b' 1 1 1 (hb ▸ (map_ne_zero_iff _ hA).2 (hκ0 _ one_ne_zero))
    (hb' ▸ (map_ne_zero_iff _ hA).2 (hκ0 _ Complex.I_ne_zero)) hbb
  rw [hc, hc'] at h3
  rw [hb, hb'] at h4
  have h5 := MOV.im_conj_mul_apply (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (κ 0) : ℂ →L[ℝ] ℂ)
    ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ 0 : ℂ →L[ℝ] ℂ) (1 : ℂ))
    ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ 0 : ℂ →L[ℝ] ℂ) Complex.I)
  subst hx
  simp only [Units.val_one, Int.cast_one, one_mul] at h3 h4
  exact pos_of_mul_pos_left (h4.trans_eq h5) h3.le

/-- Loops that die in a set, under a map with an inverse that is continuous there. -/
private theorem map_dyingLoops {F F' : BasedSurface} {M M' : Type*} [TopologicalSpace M]
    [TopologicalSpace M'] {i : C(F, M)} {j : C(F', M')} {A : Set M} {B : Set M'} {p : M ≃ M'}
    (hA : ∀ x, i x ∈ A) (hB : ∀ x, j x ∈ B) (hAB : A = p ⁻¹' B) (hp : ContinuousOn p A)
    (hp' : ContinuousOn p.symm B) {g : Diffeo F F'} (hg : ∀ x, j (g x) = p (i x)) :
    (dyingLoops i hA).map g.loops = dyingLoops j hB := by
  refine le_antisymm (Subgroup.map_le_iff_le_comap.2 (dyingLoops_le_comap hA hB hp
    (fun x hx => hAB.le hx) fun x => (hg x).symm)) fun l hl => ?_
  refine ⟨g.symm.loops l, dyingLoops_le_comap hB hA hp' (fun x hx => hAB.ge (?_ : p _ ∈ B))
    (fun x => ?_) hl, DFunLike.congr_fun g.loops_comp_symm l⟩
  · rwa [p.apply_symm_apply]
  · rw [p.symm_apply_eq, ← hg]
    exact congrArg j (g.toDiffeomorph.apply_symm_apply x).symm

section Sides

variable {h : X.carrier → ℝ} (hh : ∀ x, levelFn T x = 0 → h =ᶠ[𝓝 x] fun y => 1 - levelFn T y)
  (hw : X.basepoint ∉ T.closedTube) {f : Flavour} {s₀ : (reversed X₀).SpinClass}
  {s : (reversed X).SpinClass} {W : BasedSide X}

include hw in
/-- A side below a tube is an open set whose closure misses the tube. -/
theorem isOpen_and_disjoint_of_isBelow (hW : W.IsBelow h T.closedTube) :
    IsOpen W.carrier ∧ Disjoint T.closedTube (closure W.carrier) := by
  obtain ⟨g, -, -, ⟨Z, k, hs, hk⟩, hdis⟩ := id hW
  exact ⟨hk ▸ isOpen_lt hs.cut.contMDiff.continuous continuous_const,
    disjoint_left.2 fun x hx => hdis x hx fun h => hw (h ▸ hx)⟩

include hw in
/-- **The surfaces of a side below a tube**, in the surgered manifold and in the manifold, are
identified with their orientations and basepoints. -/
theorem exists_diffeomorph_of_isBelow {n₀ : FloerVertex (reversed X₀) f s₀}
    {n : FloerVertex (reversed X) f s} (hW : W.IsBelow h T.closedTube)
    (hU₀ : n₀.side.carrier = E.toBase ⁻¹' W.carrier) (hn : n.side = turnedSide W) :
    ∃ φ : n₀.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n.diagram.Surface,
      IsOrientationPreservingOn φ univ ∧ φ n₀.diagram.basepoint = n.diagram.basepoint ∧
        ∀ x, n.diagram.inclusion (φ x) = E.toBase (n₀.diagram.inclusion x) := by
  obtain ⟨hWo, hTW⟩ := isOpen_and_disjoint_of_isBelow hw hW
  have hWn : n.side.carrier = W.carrier := congrArg BasedSide.carrier hn
  have hc := n.diagram.isDiagram.complexStructure
  have hc₀ := n₀.diagram.isDiagram.complexStructure
  have := (FloerTheory.GradingDefect.isOfType_surface n.diagram).compactSpace
  have := (FloerTheory.GradingDefect.isOfType_surface n₀.diagram).compactSpace
  have hr : range n.diagram.inclusion = frontier W.carrier := hWn ▸ range_inclusion_eq_frontier n
  have hr₀ : range n₀.diagram.inclusion = E.toBase ⁻¹' frontier W.carrier := by
    rw [range_inclusion_eq_frontier, ← DualTube.frontier_preimage E hWo hTW, ← hU₀]
  have hK : ∀ x, n₀.diagram.inclusion x ∉ range (E.knot 0) := fun x => DualTube.notMem_core E
    fun h => disjoint_left.1 hTW h (frontier_subset_closure (hr₀.subset (mem_range_self x)))
  have hE : ∀ x, MDifferentiableAt (𝓡 3) (𝓡 3) E.toBase (n₀.diagram.inclusion x) := fun x =>
    (E.contMDiffAt_toBase _ (hK x)).mdifferentiableAt (by simp)
  have hi : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ n.diagram.inclusion :=
    Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) hc.contMDiff hc.isEmbedding.injective
      hc.injective_mfderiv
  have hi₀ : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ (E.toBase ∘ n₀.diagram.inclusion) := by
    refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) (fun x =>
      (E.contMDiffAt_toBase _ (hK x)).comp x (hc₀.contMDiff x))
      (E.toBase.injective.comp hc₀.isEmbedding.injective) fun x => ?_
    rw [mfderiv_comp x (hE x) ((hc₀.contMDiff x).mdifferentiableAt (by simp))]
    exact (E.isLocalDiffeomorphAt_toBase (hK x)).mfderivToContinuousLinearEquiv (by simp)
      |>.injective.comp (hc₀.injective_mfderiv x)
  obtain ⟨φ, hφ⟩ := hi₀.exists_diffeomorph_of_range_eq hi
    (by rw [range_comp, hr₀, hr, image_preimage_eq _ E.toBase.surjective])
  refine ⟨φ, isOrientationPreservingOn_of_toBase E (fun y => ?_) (fun y => ?_) hK hφ, ?_, hφ⟩
  · rw [← closure_side, ← closure_side, hWn, hU₀]
    exact (DualTube.closure_preimage E hTW ▸ Iff.rfl)
  · rw [← compl_side, ← compl_side, hWn, hU₀]
    rfl
  · refine hc.isEmbedding.injective ((hφ _).trans ?_)
    show E.toBase (n₀.diagram.inclusion _) = _
    rw [n₀.inclusion_basepoint, n.inclusion_basepoint]
    exact E.toBase_basepoint

include hw in
/-- **Loops that die below a tube** are those of the surgered manifold. -/
theorem map_dyingLoops_of_isBelow (hW : W.IsBelow h T.closedTube) {U₀ : Set X₀.carrier}
    (hU₀ : U₀ = E.toBase ⁻¹' W.carrier) {F F' : BasedSurface} {i₀ : C(F, X₀.carrier)}
    {i : C(F', X.carrier)} {g : Diffeo F F'} (hi : ∀ x, i (g x) = E.toBase (i₀ x))
    (h₀ : ∀ x, i₀ x ∈ closure U₀) (h' : ∀ x, i x ∈ closure W.carrier) :
    (dyingLoops i₀ h₀).map g.loops = dyingLoops i h' := by
  have hTW := (isOpen_and_disjoint_of_isBelow hw hW).2
  have hcl : closure U₀ = E.toBase ⁻¹' closure W.carrier := by
    rw [hU₀, DualTube.closure_preimage E hTW]
  refine map_dyingLoops h₀ h' hcl (fun y hy => ?_) (fun x hx => ?_) hi
  · exact (E.contMDiffAt_toBase y (DualTube.notMem_core E fun h => disjoint_left.1 hTW h
      (hcl.le hy))).continuousAt.continuousWithinAt
  · exact (DualTube.contMDiffAt_symm E fun h => disjoint_left.1 hTW
      (DualTube.range_subset_closedTube T h) hx).continuousAt.continuousWithinAt

include hh hw in
/-- **The circles above a side below a tube**, on the boundary of the side in the manifold. All but
one of them bound discs after surgery on the knot too. The last one, a meridian of the tube up to a
diffeomorphism that fixes a neighbourhood of the core, is exchanged for a parallel of the core. -/
theorem exists_isExchangeSystem_of_toBase {n₀ : FloerVertex (reversed X₀) f s₀}
    {n : FloerVertex (reversed X) f s} (u : VertexReading n₀) (v : VertexReading n)
    (hW : W.IsBelow h T.closedTube) (hU₀ : n₀.side.carrier = E.toBase ⁻¹' W.carrier)
    (hn : n.side = turnedSide W) {g : Diffeo u.surface v.surface}
    (hg : ∀ x, v.incl (g x) = E.toBase (u.incl x)) :
    ∃ (t : ℕ) (b b' : Fin (t + 1) → SimpleClosedCurve (𝓡 2) v.surface)
      (Φ : X.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ X.carrier) (x y : ℝ),
      IsExchangeSystem ⊤ (u.pair.upper.map g.loops) v.pair.upper b b' ∧
      (∀ j ≠ Fin.last t, (b j).range = (b' j).range) ∧ (∀ y, levelFn T y ≤ -1 / 4 → Φ y = y) ∧
      (∀ s, v.incl (b' (Fin.last t) s) =
        Φ (T 0 (x, (Circle.exp (-(2 * Real.pi * s)) : ℂ)))) ∧
      ∀ s, v.incl (b (Fin.last t) s) = Φ (T 0 (2 * Real.pi * s + y, (Circle.exp y : ℂ))) := by
  obtain ⟨hWo, hTW⟩ := isOpen_and_disjoint_of_isBelow hw hW
  have hWn : n.side.carrier = W.carrier := congrArg BasedSide.carrier hn
  let i : C(v.surface, X.carrier) := v.incl
  have hr : range i = frontier W.carrier := hWn ▸ v.range_incl
  let j : C(u.surface, X₀.carrier) := u.incl
  -- the boundary in the surgered manifold
  let i₀ : C(v.surface, X₀.carrier) := j.comp ⟨g.symm, g.symm.toDiffeomorph.continuous⟩
  have hi₀ : ∀ x, E.toBase (i₀ x) = i x := fun x =>
    (hg _).symm.trans (congrArg i (g.toDiffeomorph.apply_symm_apply x))
  have hi2 : ∀ x, i x ∈ W.carrierᶜ := fun x =>
    (hWo.frontier_eq ▸ hr ▸ mem_range_self x : i x ∈ closure W.carrier \ W.carrier).2
  have hj2 : ∀ x, j x ∈ n₀.side.carrierᶜ := fun x h =>
    hi2 (g x) (hg x ▸ (hU₀.le h : E.toBase (j x) ∈ W.carrier))
  have hg0 : ∀ x, i₀ (g x) = j x := fun x => E.toBase.injective ((hi₀ _).trans (hg x))
  have h0 : ∀ x, i₀ x ∈ (E.toBase ⁻¹' W.carrier)ᶜ := fun x h => hi2 x (hi₀ x ▸ h)
  obtain ⟨t, b, b', Φ, x, y, hb, hbb⟩ := exists_isExchangeSystem_of_isBelow E hh hw hW
    v.isSmoothEmbedding_incl hr hi₀ h0 hi2
  have e := (congrArg (Subgroup.map g.loops) (u.upper_pair hj2)).trans
    (map_dyingLoops (p := Equiv.refl _) hj2 h0 (hU₀ ▸ rfl) continuousOn_id continuousOn_id hg0)
  have e' := (v.upper_pair (fun x => hWn ▸ hi2 x)).trans (dyingLoops_congr (hWn ▸ rfl) _ hi2)
  exact ⟨t, b, b', Φ, x, y, (congrArg₂ (fun P Q => IsExchangeSystem ⊤ P Q b b') e e').mpr hb, hbb⟩

include hh hw in
/-- **The handlebodies above a side below a tube.** The boundaries of the side and of the same side
of the surgered manifold are identified, and the handlebodies above them differ by an exchange. -/
theorem exists_isUpperExchange {n₀ : FloerVertex (reversed X₀) f s₀}
    {n : FloerVertex (reversed X) f s} (u : VertexReading n₀) (v : VertexReading n)
    (hW : W.IsBelow h T.closedTube) (hU₀ : n₀.side.carrier = E.toBase ⁻¹' W.carrier)
    (hn : n.side = turnedSide W) :
    ∃ g : Diffeo u.surface v.surface, (∀ x, v.incl (g x) = E.toBase (u.incl x)) ∧
      IsUpperExchange (BodyPair.move g u.pair) v.pair := by
  have hTW := (isOpen_and_disjoint_of_isBelow hw hW).2
  have hWn : n.side.carrier = W.carrier := congrArg BasedSide.carrier hn
  let i : C(v.surface, X.carrier) := v.incl
  have hr : range i = frontier W.carrier := hWn ▸ v.range_incl
  let j : C(u.surface, X₀.carrier) := u.incl
  obtain ⟨φ, hpos, hb, hφ⟩ := exists_diffeomorph_of_isBelow E hw hW hU₀ hn
  obtain ⟨g, hg⟩ := u.isDiagramPair.isReadOn.exists_diffeo
    ((hb.symm ▸ v.isDiagramPair.isReadOn).comp hpos)
  have hgi : ∀ x, i (g x) = E.toBase (j x) := fun x => by
    obtain ⟨x, rfl⟩ : ∃ y, u.chart y = x := ⟨_, u.chart.apply_symm_apply x⟩
    exact (congrArg i (hg x)).trans ((v.incl_chart _).trans ((hφ x).trans
      (congrArg E.toBase (u.incl_chart x).symm)))
  -- the handlebodies
  have hcl : closure n₀.side.carrier = E.toBase ⁻¹' closure W.carrier := by
    rw [hU₀, DualTube.closure_preimage E hTW]
  have hi1 : ∀ x, i x ∈ closure W.carrier := fun x =>
    frontier_subset_closure (hr ▸ mem_range_self x)
  have hj1 : ∀ x, j x ∈ closure n₀.side.carrier := fun x =>
    hcl ▸ (hgi x ▸ hi1 (g x) : E.toBase (j x) ∈ closure W.carrier)
  refine ⟨g, hgi, ?_, ?_⟩
  · exact ((v.lower_pair (fun x => hWn ▸ hi1 x)).trans (dyingLoops_congr (hWn ▸ rfl) _ hi1)).trans
      ((congrArg (Subgroup.map g.loops) (u.lower_pair hj1)).trans
        (map_dyingLoops_of_isBelow E hw hW hU₀ hgi hj1 hi1)).symm
  · obtain ⟨t, b, b', -, -, -, hb, -⟩ := exists_isExchangeSystem_of_toBase E hh hw u v hW hU₀ hn hgi
    exact ⟨t + 1, b, b', hb⟩

variable {M : ModelTheory bodyPairs (VariableComplex.{0, 0} (ZMod 2))} (R₀ : ComplexReading f s₀ M)
  (R : ComplexReading f s M)
  {hne₀ : ∀ n : FloerVertex (reversed X₀) f s₀, (n.diagram.spinGenerators s₀).Nonempty}
  {hne : ∀ n : FloerVertex (reversed X) f s, (n.diagram.spinGenerators s).Nonempty}

include hh hw in
/-- **Sides below a tube are carried over.** -/
theorem exists_isCarriedSide {n₀ : FloerVertex (reversed X₀) f s₀}
    {n : FloerVertex (reversed X) f s} (u : VertexReading n₀) (v : VertexReading n)
    (hW : W.IsBelow h T.closedTube) (hU₀ : n₀.side.carrier = E.toBase ⁻¹' W.carrier)
    (hn : n.side = turnedSide W) :
    ∃ g : Diffeo u.surface v.surface, IsCarriedSide (i₀ := ⟨n₀, u⟩) (i := ⟨n, v⟩)
      (vertexSteps R₀ hne₀) (vertexSteps R hne) E.toBase (@IsUpperExchange) g := by
  obtain ⟨g, hg, h⟩ := exists_isUpperExchange E hh hw u v hW hU₀ hn
  have hWn : n.side.carrier = W.carrier := congrArg BasedSide.carrier hn
  exact ⟨g, hU₀.trans (hWn ▸ rfl), hg, h⟩

include hw in
/-- The genus of a side below a tube is that of the same side of the surgered manifold. -/
theorem genus_eq_of_isBelow {n₀ : FloerVertex (reversed X₀) f s₀} {n : FloerVertex (reversed X) f s}
    (hW : W.IsBelow h T.closedTube) (hU₀ : n₀.side.carrier = E.toBase ⁻¹' W.carrier)
    (hn : n.side = turnedSide W) : n₀.diagram.genus = n.diagram.genus := by
  obtain ⟨φ, -⟩ := exists_diffeomorph_of_isBelow E hw hW hU₀ hn
  exact Surface.IsOfType.genus_eq
    ((FloerTheory.GradingDefect.isOfType_surface _).of_homeomorph φ.toHomeomorph)
    (FloerTheory.GradingDefect.isOfType_surface n.diagram)

include hh hw in
/-- **Sides below a tube** have vertices that are carried over, when the vertices of one of the two
manifolds have positive genus. -/
theorem exists_isCarriedSide_vertexOver (hg : (∀ n : FloerVertex (reversed X₀) f s₀,
      0 < n.diagram.genus) ∨ ∀ n : FloerVertex (reversed X) f s, 0 < n.diagram.genus)
    (hW : W.IsBelow h T.closedTube) :
    ∃ (k₀ : (vertexSteps R₀ hne₀).Index) (k : (vertexSteps R hne).Index)
      (g : Diffeo ((vertexSteps R₀ hne₀).surface k₀) ((vertexSteps R hne).surface k)),
      (vertexSteps R hne).side k = turnedSide W ∧
        IsCarriedSide (vertexSteps R₀ hne₀) (vertexSteps R hne) E.toBase (@IsUpperExchange) g := by
  obtain ⟨U₀, hU₀⟩ := DualTube.exists_side E hh hw hW
  let n₀ := vertexOver f s₀ (turnedSide U₀)
  let n := vertexOver f s (turnedSide W)
  have hn₀ : n₀.side.carrier = E.toBase ⁻¹' W.carrier :=
    (congrArg BasedSide.carrier (side_vertexOver _)).trans hU₀
  have hn : n.side = turnedSide W := side_vertexOver _
  have he := genus_eq_of_isBelow E hw hW hn₀ hn
  obtain ⟨u⟩ := nonempty_vertexReading (hg.elim (· n₀) fun h => he ▸ h n) (hne₀ _)
  obtain ⟨v⟩ := nonempty_vertexReading (hg.elim (fun h => he ▸ h n₀) (· n)) (hne _)
  obtain ⟨g, hg⟩ := exists_isCarriedSide E hh hw R₀ R u v hW hn₀ hn
  exact ⟨⟨_, u⟩, ⟨_, v⟩, g, hn, hg⟩

end Sides

end RefinedNotions

end
