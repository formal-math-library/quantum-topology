/-
Two bounding topological manifolds glued, and the complement of a closed set of the first.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Glue.Cycle
import Canon.Lemmas.TopologicalTheories.Rank.Family.Orientation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Two glued pieces

Two compact topological four-manifolds whose relative fundamental cycles have the same boundary
glue to a closed oriented manifold, in which the first keeps and the second reverses its
orientation.  A compact set in the interior of the first piece leaves a glued manifold: the collar
can be shrunk to avoid it.

## Main results

* `FarTopology.CG.exists_gluedPair`: the closed manifold.
* `FarTopology.CG.exists_glued_complement`: the complement of a compact set of the first piece.
-/

open Set Function Topology AlgebraicTopology
open TopManifold TopManifold.IsRhoInvariant

noncomputable section

namespace FarTopology.CG

variable {N P C : Type} [TopologicalSpace N] [TopologicalSpace P] [TopologicalSpace C]

/-- **The closed manifold of two bounding pieces.** -/
theorem exists_gluedPair [CompactSpace P] [CompactSpace C] (hP : IsTopologicalManifold 4 P)
    (hC : IsTopologicalManifold 4 C) {iP : C(N, P)} {iC : C(N, C)} (hiP : IsEmbedding iP)
    (hiC : IsEmbedding iC) (hbP : range iP = boundary 4 P) (hbC : range iC = boundary 4 C)
    {zN : singularChain N 3} {zP bP : singularChain P 4}
    (hzP : IsRelativeFundamentalCycle zP) (hbP' : bP ∈ singularChainsIn P (boundary 4 P) 4)
    (heP : singularChainBoundary P 4 zP =
      singularChainPush 3 iP zN + singularChainBoundary P 4 bP)
    {zC bC : singularChain C 4} (hzC : IsRelativeFundamentalCycle zC)
    (hbC' : bC ∈ singularChainsIn C (boundary 4 C) 4)
    (heC : singularChainBoundary C 4 zC =
      singularChainPush 3 iC zN + singularChainBoundary C 4 bC) :
    ∃ (X : Type) (_ : TopologicalSpace X), CompactSpace X ∧ T2Space X ∧
      ∃ (G : Rho.Glued iP iC X) (zX : singularChain X 4),
        IsOrientation (fun c x => HomologousRel {x}ᶜ c zX) ∧
          (∀ v ∉ range iP, HomologousRel {G.eA v}ᶜ (singularChainPush 4 G.eA zP) zX) ∧
          ∀ w ∉ range iC, HomologousRel {G.eB w}ᶜ (-singularChainPush 4 G.eB zC) zX := by
  have := hP.t2Space
  have := hC.t2Space
  obtain ⟨X, _, hc, ht, -, ⟨G⟩⟩ := Rho.exists_glued hP hC hiP hiC hbP hbC
  have hgen := G.isLocallyGenerating hP hC hbP hbC hzP hbP' heP hzC hbC' heC
  have hne : ∀ v w, G.eA v = G.eB w → v ∈ range iP ∧ w ∈ range iC := fun v w h => by
    have hmem : G.eA v ∈ range G.seam.mid := by
      rw [← G.seam.inter_eq, ← G.range_eA, ← G.range_eB]
      exact ⟨mem_range_self v, w, h.symm⟩
    obtain ⟨y, hy⟩ := hmem
    exact ⟨⟨y, G.isEmbedding_eA.injective (by rw [← hy, ← G.eA_comp]; rfl)⟩,
      ⟨y, G.isEmbedding_eB.injective (by rw [← h, ← hy, ← G.eB_comp]; rfl)⟩⟩
  refine ⟨X, _, hc, ht, G, _, Rank.isOrientation_of_isLocallyGenerating four_ne_zero hgen
    G.exists_chart, fun v hv => ?_, fun w hw => ?_⟩
  · refine HomologousRel.of_sub (HomologousRel.of_mem ?_)
    rw [map_sub, show ∀ A B D : singularChain X 4, A - B - D - A = -(B + D) from
      fun A B D => by abel]
    exact neg_mem (add_mem (singularChainPush_mem_singularChainsIn (T := {G.eA v}ᶜ) 4 G.eA
      (fun p hp h => hv (hbP ▸ (show p = v from G.isEmbedding_eA.injective h) ▸ hp)) hbP')
      (singularChainPush_mem_singularChainsIn_of_forall (T := {G.eA v}ᶜ) 4 _
        (fun q (h : G.eB q = G.eA v) => hv (hne v q h.symm).1) _))
  · refine HomologousRel.of_sub (HomologousRel.of_mem ?_)
    rw [map_sub _ zC, show ∀ A B D : singularChain X 4, A - (B - D) - -B = A + D from
      fun A B D => by abel]
    exact add_mem (singularChainPush_mem_singularChainsIn_of_forall (T := {G.eB w}ᶜ) 4 _
      (fun q (h : G.eA q = G.eB w) => hw (hne q w h).2) _)
      (singularChainPush_mem_singularChainsIn (T := {G.eB w}ᶜ) 4 G.eB
        (fun p hp h => hw (hbC ▸ (show p = w from G.isEmbedding_eB.injective h) ▸ hp)) hbC')

variable {X : Type} [TopologicalSpace X] [T2Space X] {iP : C(N, P)} {iC : C(N, C)}

/-- **The complement of a compact set in the interior of the first piece is glued from the
complement in this piece and the second piece.** -/
theorem exists_glued_complement [CompactSpace N] (G : Rho.Glued iP iC X) {S : Set P}
    (hS : IsCompact S) (hSd : Disjoint S (range iP)) {iS : C(N, ↥Sᶜ)}
    (hiS : ∀ x, (iS x : P) = iP x) :
    ∃ G' : Rho.Glued iS iC ↥(G.eA '' S)ᶜ,
      (∀ v, (G'.eA v : X) = G.eA v) ∧ ∀ w, (G'.eB w : X) = G.eB w := by
  set U : Set X := (G.eA '' S)ᶜ with hU
  have hUo : IsOpen U := (hS.image G.eA.continuous).isClosed.isOpen_compl
  have hmid : ∀ y, G.seam.mid y ∈ U := fun y ⟨v, hv, h⟩ => by
    rw [← G.eA_comp] at h
    exact disjoint_left.1 hSd hv ⟨y, (G.isEmbedding_eA.injective h).symm⟩
  have hA : ∀ v : ↥Sᶜ, G.eA v ∈ U := fun v ⟨w, hw, h⟩ =>
    v.2 (G.isEmbedding_eA.injective h ▸ hw)
  have hB : ∀ w, G.eB w ∈ U := fun w ⟨v, hv, h⟩ => by
    have hmem : G.eA v ∈ range G.seam.mid := by
      rw [← G.seam.inter_eq, ← G.range_eA, ← G.range_eB]
      exact ⟨mem_range_self v, w, h.symm⟩
    obtain ⟨y, hy⟩ := hmem
    exact hmid y ⟨v, hv, hy.symm⟩
  -- a narrower collar
  obtain ⟨u, v, huo, -, h0u, huv, hsub⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_univ (X := N)) (hUo.preimage G.seam.collar.continuous)
    (show ({(0 : ℝ)} : Set ℝ) ×ˢ (univ : Set N) ⊆ G.seam.collar ⁻¹' U from fun q hq => by
      rw [show q = (0, q.2) from Prod.ext hq.1 rfl]
      exact hmid q.2)
  obtain ⟨ε, hε, hεu⟩ := Metric.isOpen_iff.1 huo 0 (h0u rfl)
  set δ : ℝ := ε / Real.pi with hδ
  have hδ0 : 0 < δ := div_pos hε Real.pi_pos
  let h : ℝ → ℝ := fun s => δ * Real.arctan s
  have hho : IsOpenEmbedding h :=
    (Homeomorph.mulLeft₀ δ hδ0.ne').isOpenEmbedding.comp
      ((OpenPartialHomeomorph.isOpenEmbedding_restrict Real.tanPartialHomeomorph.symm).comp
        (Homeomorph.Set.univ ℝ).symm.isOpenEmbedding)
  have hhε : ∀ s, h s ∈ u := fun s => hεu <| by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_mul, abs_of_pos hδ0]
    have := Real.arctan_lt_pi_div_two s
    have := Real.neg_pi_div_two_lt_arctan s
    have habs : |Real.arctan s| < Real.pi :=
      abs_lt.2 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    calc δ * |Real.arctan s| < δ * Real.pi := mul_lt_mul_of_pos_left habs hδ0
      _ = ε := div_mul_cancel₀ ε Real.pi_ne_zero
  have hcU : ∀ q : ℝ × N, G.seam.collar (h q.1, q.2) ∈ U := fun q =>
    hsub ⟨hhε q.1, huv trivial⟩
  have h00 : h 0 = 0 := by simp [h]
  have hmono : StrictMono h := fun s t hst =>
    mul_lt_mul_of_pos_left (Real.arctan_strictMono hst) hδ0
  have hnn : ∀ s, 0 ≤ h s ↔ 0 ≤ s := fun s => by
    simpa [h00] using hmono.le_iff_le (a := 0) (b := s)
  have hnp : ∀ s, h s ≤ 0 ↔ s ≤ 0 := fun s => by
    simpa [h00] using hmono.le_iff_le (a := s) (b := 0)
  let seam : Rho.Seam U N :=
    { A := Subtype.val ⁻¹' G.seam.A
      B := Subtype.val ⁻¹' G.seam.B
      collar := ⟨fun q => ⟨G.seam.collar (h q.1, q.2), hcU q⟩, by fun_prop⟩
      isOpenEmbedding := .of_comp _ hUo.isOpenEmbedding_subtypeVal
        (G.seam.isOpenEmbedding.comp (hho.prodMap IsOpenEmbedding.id))
      isClosed_A := G.seam.isClosed_A.preimage continuous_subtype_val
      isClosed_B := G.seam.isClosed_B.preimage continuous_subtype_val
      union := by rw [← preimage_union, G.seam.union, preimage_univ]
      inter := fun x hx => by
        obtain ⟨y, hy⟩ := G.seam.inter hx
        exact ⟨y, Subtype.ext (by
          show G.seam.collar (h 0, y) = x.1
          rw [h00]
          exact hy)⟩
      mem_A := fun s y => (G.seam.mem_A _ y).trans (hnn s)
      mem_B := fun s y => (G.seam.mem_B _ y).trans (hnp s) }
  refine ⟨{
    seam := seam
    eA := ⟨fun v => ⟨G.eA v, hA v⟩, by fun_prop⟩
    eB := ⟨fun w => ⟨G.eB w, hB w⟩, by fun_prop⟩
    isEmbedding_eA := IsEmbedding.of_comp (ContinuousMap.continuous _) continuous_subtype_val
      (G.isEmbedding_eA.comp IsEmbedding.subtypeVal)
    isEmbedding_eB := IsEmbedding.of_comp (ContinuousMap.continuous _) continuous_subtype_val
      G.isEmbedding_eB
    range_eA := ?_
    range_eB := ?_
    eA_comp := ContinuousMap.ext fun y => Subtype.ext ?_
    eB_comp := ContinuousMap.ext fun y => Subtype.ext ?_
    exists_chart := fun x => ?_ }, fun _ => rfl, fun _ => rfl⟩
  · ext x
    show x ∈ range _ ↔ x.1 ∈ G.seam.A
    rw [← G.range_eA]
    exact ⟨fun ⟨v, hv⟩ => ⟨v, congrArg Subtype.val hv⟩, fun ⟨v, hv⟩ =>
      ⟨⟨v, fun hvS => x.2 (hv ▸ mem_image_of_mem G.eA hvS)⟩, Subtype.ext hv⟩⟩
  · ext x
    show x ∈ range _ ↔ x.1 ∈ G.seam.B
    rw [← G.range_eB]
    exact ⟨fun ⟨w, hw⟩ => ⟨w, congrArg Subtype.val hw⟩, fun ⟨w, hw⟩ => ⟨w, Subtype.ext hw⟩⟩
  · show G.eA (iS y : P) = G.seam.collar (h 0, y)
    rw [hiS, h00]
    exact DFunLike.congr_fun G.eA_comp y
  · show G.eB (iC y) = G.seam.collar (h 0, y)
    rw [h00]
    exact DFunLike.congr_fun G.eB_comp y
  · obtain ⟨Φ, hΦ⟩ := G.exists_chart x
    exact ⟨Φ.subtypeRestr (s := ⟨U, hUo⟩) ⟨x⟩, by
      rw [OpenPartialHomeomorph.subtypeRestr_source]
      exact hΦ⟩

end FarTopology.CG

end
