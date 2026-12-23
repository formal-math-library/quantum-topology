/-
The depth step.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Assembly.Obstruction
import Canon.Lemmas.TopologicalTheories.Rank.Linking.DualClass
import Canon.Lemmas.TopologicalTheories.Rank.Survival.BoundaryCycle
import Canon.Lemmas.TopologicalTheories.Rank.Survival.PieceStep
import Canon.Lemmas.TopologicalTheories.Rank.Survival.Shrink
import Canon.Lemmas.TopologicalTheories.Rank.Survival.System

/-!
# The depth step

In a closed four-manifold let a piece lie in the rational derived term `t`, with the generator of
its boundary outside the next one, and let it have the classes for the step.  Pushed a little
inside it has collapses to both sides; its system is infinite cyclic and induces the degree on
the boundary, where the cyclic root module gives the linking class.  So the generator of that
module stays outside the term `t + 2`.

## Main results

* `FarTopology.Rank.notLoopIn_of_piece`: one step.
* `FarTopology.Rank.hasDepthStep`: the step for all pieces with the families.
-/

open CategoryTheory Simplicial AlgebraicTopology GroupRing SingularSimplex Set
open TopologicalFour TopologicalFour.InfiniteRank
open TopManifold TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant

noncomputable section

namespace FarTopology.Rank

variable {Y M P : Type} [TopologicalSpace Y] [TopologicalSpace M] [TopologicalSpace P]

/-- A change of base point along homotopic maps keeps the image of the fundamental group in a
term. -/
theorem map_mem_of_homotopic {e e' : C(P, Y)} (h : e.Homotopic e') {t : ℕ}
    (hdeep : ∀ p g, FundamentalGroup.map e p g ∈
      rationalDerivedSeries (FundamentalGroup Y (e p)) t) (p : P) (g : FundamentalGroup P p) :
    FundamentalGroup.map e' p g ∈ rationalDerivedSeries (FundamentalGroup Y (e' p)) t := by
  obtain ⟨F⟩ := h
  rw [FundamentalGroup.map_eq_mulEquivOfPath_of_homotopy F,
    fundamentalGroupMulEquivOfPath_mem_iff]
  exact hdeep p g

/-- The system of the piece can be changed so that it restricts to a given one with the same
values on the loops of the boundary. -/
theorem exists_pullCochain_system_eq [PathConnectedSpace M] {e : C(P, Y)} {i : C(M, P)}
    (hi : Topology.IsEmbedding i) {Γ : Type} [Group Γ] {a : singularCochain Y Γ 1}
    {f : Multiplicative ℤ →* Γ} {aP : singularCochain P (Multiplicative ℤ) 1}
    (haP : IsGroupCocycle aP) {uP : P → Γ}
    (huP : Twisted.gauge uP (pullCochain e a) = fun σ => f (aP σ))
    {aM : singularCochain M (Multiplicative ℤ) 1} (haM : IsGroupCocycle aM) {x : M}
    (h : ∀ γ : Path x x, aP (ofPath (γ.map i.continuous)) = aM (ofPath γ)) :
    ∃ (uP' : P → Γ) (aP' : singularCochain P (Multiplicative ℤ) 1),
      Twisted.gauge uP' (pullCochain e a) = (fun σ => f (aP' σ)) ∧ pullCochain i aP' = aM := by
  obtain ⟨g, hg⟩ := (isCocycle_of_isGroupCocycle
      (Rho.isGroupCocycle_pullCochain haP i)).exists_gauge_of_loops_eq
    (isCocycle_of_isGroupCocycle haM) x fun γ => by
    refine Eq.trans (congrArg aP (ext_toMap fun r => ?_)) (h γ)
    rw [toMap_ofPath]
    show i (toMap (ofPath γ) r) = _
    rw [toMap_ofPath]
    rfl
  refine ⟨fun y => uP y * f (Function.extend i g 1 y), Twisted.gauge (Function.extend i g 1) aP,
    funext fun σ => ?_, funext fun σ => ?_⟩
  · have h' := congrFun huP σ
    simp only [Twisted.gauge] at h' ⊢
    rw [map_mul, map_mul, map_inv, ← h']
    group
  · rw [← hg]
    simp only [Twisted.gauge, pullCochain]
    show (Function.extend i g 1 (i _))⁻¹ * _ * Function.extend i g 1 (i _) = _
    rw [hi.injective.extend_apply, hi.injective.extend_apply]
    rfl

variable [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y] [PathConnectedSpace Y]

/-- **The depth step** for one piece. -/
theorem notLoopIn_of_piece
    (hY : ∀ x : Y, ∃ Φ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 4)), x ∈ Φ.source)
    {z : singularChain Y 4} (hz : LTwo.IsLocallyGenerating z) {i : C(M, P)}
    (hi : TopManifold.IsH1Bordism i) {zP : singularChain P 4}
    (hzP : IsRelativeFundamentalCycle zP) {α μ : C(Circle, M)} (hα : HasCyclicRootModule M α)
    (hμ : Generates μ) {e : C(P, Y)} (he : IsPiece e) {s : ℤ} (hs : s ≠ 0)
    (hag : Agrees e s zP z) {t : ℕ}
    (hC : ∀ (y : Y) (a : singularCochain Y
        (FundamentalGroup Y y ⧸ rationalDerivedSeries (FundamentalGroup Y y) (t + 1)) 1),
      IsGroupCocycle a → InducesHom a y (QuotientGroup.mk' _) → HasSupportedFamily e z a)
    (hdeep : ∀ p g, FundamentalGroup.map e p g ∈
      rationalDerivedSeries (FundamentalGroup Y (e p)) t)
    (hout : ¬ LoopIn (t + 1) ((e.comp i).comp μ)) : ¬ LoopIn (t + 2) ((e.comp i).comp α) := by
  obtain ⟨⟨hP, hPc, -, -⟩, hconn, hemb, hrange, hH1⟩ := hi
  have := hμ.1
  have := hP.2.1
  have hcl : IsClosed (boundary 4 P) :=
    isClosed_boundary_of_forall_exists_chart fun x => hP.exists_halfSpace_chart x
  have : T2Space M := hemb.t2Space
  have : CompactSpace M :=
    (show Topology.IsClosedEmbedding i from ⟨hemb, hrange ▸ hcl⟩).compactSpace
  have := hP.1
  have : SecondCountableTopology M := hemb.isInducing.secondCountableTopology
  have : PathConnectedSpace P := hP.pathConnectedSpace
  have hM : IsTopologicalManifold 3 M :=
    isTopologicalManifold_of_forall_exists_euclidean_chart
      (exists_chart_of_range_eq_boundary hemb hrange)
  -- the classes, in the system of a base point
  set y₁ := e (i (α 1)) with hy₁
  set G₁ := FundamentalGroup Y y₁
  obtain ⟨a, hac, hloop⟩ := Twisted.exists_cocycle_of_hom y₁
    (QuotientGroup.mk' (rationalDerivedSeries G₁ (t + 1)))
  have ha := Rho.isGroupCocycle_of_isCocycle hac
  obtain ⟨N, C, K, G, hK, hAG, hGA, hdep⟩ := hC y₁ a ha fun γ => by
    rw [Rho.pathSimplex_eq_ofPath]
    exact hloop γ
  obtain ⟨e', zB, he', hhom, ⟨cA⟩, ⟨cB⟩, hK', hzB, w, hzw⟩ := exists_shrunk_piece hP hemb hrange
    he hzP.1 hag K fun k => ⟨(hK k).1, (hK k).2.2⟩
  have hCsides : ∀ k, C k ∈ equivariantCocycles a (range e') ∨
      C k ∈ equivariantCocycles a (e' '' (boundary 4 P)ᶜ)ᶜ := fun k => by
    obtain ⟨-, ⟨h1, h2⟩, -⟩ := hK k
    exact (hK' k).imp
      (fun h => ⟨mem_vanishingCochains_mono (subset_compl_comm.1 h) h1, h2⟩)
      (fun h => ⟨mem_vanishingCochains_mono (compl_subset_compl.2 h) h1, h2⟩)
  have hdeep' := map_mem_of_homotopic hhom hdeep
  refine mt (loopIn_iff_of_homotopic ((hhom.comp (.refl i)).comp (.refl α)) (t + 2)).1 ?_
  have hout' := mt (loopIn_iff_of_homotopic ((hhom.comp (.refl i)).comp (.refl μ)) (t + 1)).2 hout
  -- the system at the new base point
  set y₀ := e' (i (α 1)) with hy₀
  set N₀ := rationalDerivedSeries (FundamentalGroup Y y₀) (t + 1)
  set φ := Linking.cocycleHom ha y₀
  have hker : φ.ker = N₀ := by
    let δ : Path y₁ y₀ := PathConnectedSpace.somePath _ _
    ext g
    induction g using Path.Homotopic.Quotient.ind with | mk γ =>
    have h1 := hloop ((δ.trans γ).trans δ.symm)
    rw [hac.ofPath_trans, hac.ofPath_trans, hac.ofPath_symm] at h1
    have h2 : FundamentalGroup.fromPath ⟦(δ.trans γ).trans δ.symm⟧ =
        FundamentalGroup.fundamentalGroupMulEquivOfPath δ.symm
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := by
      rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply, Path.symm_symm]
      exact Quotient.sound ⟨Path.Homotopy.transAssoc δ γ δ.symm⟩
    rw [MonoidHom.mem_ker]
    show (a (ofPath γ))⁻¹ = 1 ↔ _
    rw [inv_eq_one, ← fundamentalGroupMulEquivOfPath_mem_iff δ.symm, ← h2,
      ← QuotientGroup.eq_one_iff, ← inv_eq_one (a := (QuotientGroup.mk _ : _ ⧸ _))]
    exact Iff.trans conj_eq_one_iff.symm (Iff.of_eq (congrArg (· = 1) h1))
  -- the boundary and its linking class
  obtain ⟨zM, hzM, hzMb, hgenM⟩ := exists_boundaryCycle hP hemb hrange hzP
  obtain ⟨O, hO, hzO⟩ := exists_orientation_boundaryCycle hemb hrange hzMb hgenM
  obtain ⟨a₀, ha₀, v, ε, hd, -, hε, hv, hlk, hdual, hgen⟩ :=
    Linking.exists_dual_class (exists_chart_of_range_eq_boundary hemb hrange) hO hzO
      ⟨hzMb, fun x => (hgenM x).2⟩ hα
  set d := Linking.cocycleHom ha₀ (α 1)
  -- the degree and its system on the piece
  obtain ⟨f₀, χP, hf₀, hχi, hfχ⟩ :=
    exists_cyclic_system e' i hH1.2 hμ (α 1) d hd hdeep' hout'
  let L := QuotientGroup.lift N₀ φ hker.ge
  have hL : Function.Injective L :=
    (injective_iff_map_eq_one L).2 fun g => QuotientGroup.induction_on g fun g hg =>
      (QuotientGroup.eq_one_iff g).2 (hker.le hg)
  have hφ : ∀ δ : Path y₀ y₀, a (ofPath δ) = (φ (FundamentalGroup.fromPath ⟦δ⟧))⁻¹ :=
    fun δ => (inv_inv (a (ofPath δ))).symm
  obtain ⟨uP, aP, haP, huP, hloopP⟩ := exists_gauge_cyclic_system e' i ha hφ
    (f := L.comp f₀) (χP := χP) fun g => congrArg L (hfχ g)
  obtain ⟨uP', aP', huP', rfl⟩ := exists_pullCochain_system_eq hemb haP huP ha₀
    (x := α 1) fun γ => by
      rw [hloopP]
      exact (congrArg Inv.inv
        (hχi (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))).trans
          (inv_inv (a₀ (ofPath γ)))
  obtain ⟨q, q', hq, hq', hqq, hqbar, hqbar', hp, hpq⟩ := exists_prime_factors
  replace hpq : q * q' = rootElement := hpq
  rw [← hpq] at hv hlk
  have hqc := hlk q hq (dvd_mul_right q q')
  have hqc' := hlk q' hq' (dvd_mul_left q' q)
  have hdual' : (fun ψ => cupValue (pullCochain i aP') 1 2 3 zM ψ ε) -
      (fun ψ => loopValue (FundamentalGroup.circleLoop α) ψ * 1) ∈
        boundaryFunctionals (pullCochain i aP') 1 := by
    simpa only [mul_one] using hdual
  have hS : range e' ∩ (e' '' (boundary 4 P)ᶜ)ᶜ = range (e'.comp i) := by
    rw [inter_comm, inter_range_eq_image_boundary he'.injective, ← hrange,
      ContinuousMap.coe_comp, range_comp]
  have hfinal := notMem_rationalDerivedSeries_of_piece hY hM he'.isEmbedding hemb hS cA cB hzM hs
    hzB hz hzw ha (isPolyTorsionFreeAbelian_quotient_rationalDerivedSeries (t + 1)) hCsides hAG
    hGA hdep hker hφ (hL.comp hf₀) huP' ha₀ hq hq' hqq hqbar hqbar' hp hε hv hqc hqc'
    (FundamentalGroup.circleLoop α)
    hdual' hgen
  intro hin
  refine hfinal ?_
  rw [LoopIn, ← InfectionModule.map_loopClass, loopClass,
    FundamentalGroup.circleClass] at hin
  exact hin

/-- **The depth step** in a closed four-manifold. -/
theorem hasDepthStep
    (hY : ∀ x : Y, ∃ Φ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin 4)), x ∈ Φ.source)
    {z : singularChain Y 4} (hz : LTwo.IsLocallyGenerating z) (n : ℕ) :
    HasDepthStep z n fun e => HasFamilies z n e :=
  fun hi _ hzP _ _ hα hμ _ he _ hs hag t ht hF hdeep hout =>
    notLoopIn_of_piece hY hz hi hzP hα hμ he hs hag (hF t ht) hdeep hout

end FarTopology.Rank

end
