/-
Placed triples of a surgered manifold that pass through its basepoint.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SideDiagrams
import Canon.Lemmas.Manifold.DiscPush
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.LinkFrames
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedTriples.Proofs.Moved

/-!
# Placed triples through the basepoint

A triple of families of circles placed at a side of a surgered manifold has a surface that misses
the tube of the dual knot.  The complement of this tube is connected, so an isotopy that fixes the
tube carries a point of the surface to the basepoint.  It carries the triple to one placed at the
moved side and keeps the classes of the generators.  It is an isotopy of the manifold of the knot as
well.

## Main results

* `RefinedNotions.OpenBookClass.exists_isTurnedTriple_image`: the moved triple.
* `RefinedNotions.OpenBookClass.exists_isTurnedTriple_apply_eq`: the classes of its generators.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherProofs.ContactClass
open FloerAnalysis.TurnedTwoHandleTriple (reversed IsDualCore)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.OpenBookClass

/-- A homeomorphism that keeps a knot carries its discs along: the knot stays the core dual to one
of the circles. -/
theorem isDualCore_image {M : Type*} [TopologicalSpace M] {d : ℕ} {A K : Set M}
    {b : Fin d → Circle → M} (h : IsDualCore Aᶜ b K) (ψ : M ≃ₜ M) (hK : ψ '' K = K) :
    IsDualCore (ψ '' A)ᶜ (fun i => ψ ∘ b i) K := by
  obtain ⟨F, G, hF, hG, hGA, h0, h1, i₀, v, hd, hi, c, hc⟩ := h
  have hr {ι : Type} (g : ι → M) : range (fun u => ψ (g u)) = ψ '' range g := range_comp ψ g
  rw [← image_compl_eq ψ.bijective]
  refine ⟨fun i => ψ ∘ F i, ψ ∘ G, fun i => ⟨ψ.isEmbedding.comp (hF i).1, ?_,
    fun z u hz => congrArg ψ ((hF i).2.2 z u hz)⟩, ψ.isEmbedding.comp hG, ?_, ?_, ?_, i₀, v,
    fun i hne => ?_, ?_, ?_⟩
  · exact range_subset_iff.2 fun z => mem_image_of_mem ψ ((hF i).2.1 (mem_range_self z))
  · exact range_subset_iff.2 fun z => mem_image_of_mem ψ (hGA (mem_range_self z))
  · have h := congrArg (image ψ) h0
    rw [← hr, hK] at h
    exact h
  · rw [← ψ.image_frontier]
    exact range_subset_iff.2 fun u => mem_image_of_mem ψ (h1 (mem_range_self u))
  · have h := (disjoint_image_iff ψ.injective).2 (hd i hne)
    rw [← hr, ← hr] at h
    exact h
  · have h := congrArg (image ψ) hi
    rw [image_inter ψ.injective, ← hr, ← hr, ← hr] at h
    exact h
  · have h : ∃ c', Manifold3.IsCrossingChart (ψ '' frontier Aᶜ) (ψ '' range (b i₀))
        (ψ '' range fun u => G (1, u)) (ψ (G (1, v))) c' := ⟨_, hc.imageChart ψ.isEmbedding⟩
    rw [ψ.image_frontier, ← hr, ← hr] at h
    exact h

/-- The structures of tuples of points do not change along an isotopy. -/
theorem isGeneratorSpinClass_isotopy_iff {Y : BasedThreeManifold}
    {H : ℝ → Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y.carrier}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun a : ℝ × Y.carrier => H a.1 a.2)
    (h0 : ∀ y, H 0 y = y) {S : Type*} {d : ℕ} (U : Set Y.carrier) (e : S → Y.carrier)
    (a b : Fin d → Circle → S) (z : S) (p : Fin d → S) (s : Y.SpinClass) :
    IsGeneratorSpinClass (closure (H 1 '' U)) (H 1 '' U)ᶜ (fun i => (H 1 ∘ e) ∘ a i)
        (fun i => (H 1 ∘ e) ∘ b i) ((H 1 ∘ e) z) ((H 1 ∘ e) ∘ p) s ↔
      IsGeneratorSpinClass (closure U) Uᶜ (fun i => e ∘ a i) (fun i => e ∘ b i) (e z) (e ∘ p)
        s := by
  have h := isGeneratorSpinClass_image_iff (H 1) (H₁ := closure U) (H₂ := Uᶜ)
    (α := fun i => e ∘ a i) (β := fun i => e ∘ b i) (z := e z) (x := e ∘ p)
    (isCarriedBy_of_family hH (isCarriedBy_self_of_forall_eq h0 s))
  rwa [show H 1 '' closure U = closure (H 1 '' U) from (H 1).toHomeomorph.image_closure U,
    show H 1 '' Uᶜ = (H 1 '' U)ᶜ from image_compl_eq (H 1).bijective] at h

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {E : DualTube X X₀ T} {D : MultiDiagram 3} {U : Set X₀.carrier} {e : D.Surface → X₀.carrier}

/-- **Placed triples through the basepoint.**  If the basepoint is off the closed tube of the knot,
an isotopy carries a triple placed at a side of the surgered manifold to one whose surface has its
basepoint at that of the manifold.  It is placed at a side of both manifolds, the knot stays the
core dual to one of its circles, and in the manifold of the knot the surface moves by an isotopy. -/
theorem exists_isTurnedTriple_image (hb : X.basepoint ∉ T.closedTube)
    (hD : IsTurnedTriple E D U e) (hU : MOV.IsSide (M := (reversed X₀).toClosed) U)
    (hX : MOV.IsSide (M := (reversed X).toClosed) (E.toBase '' U))
    (hK : IsDualCore (E.toBase '' U)ᶜ (fun i => E.toBase ∘ e ∘ D.curve 2 i) (range (K 0)))
    (x : D.Surface) :
    ∃ H : ℝ → X₀.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X₀.carrier,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun a : ℝ × X₀.carrier => H a.1 a.2) ∧
      (∀ y, H 0 y = y) ∧ IsTurnedTriple E D (H 1 '' U) (H 1 ∘ e) ∧
      MOV.IsSide (M := (reversed X₀).toClosed) (H 1 '' U) ∧
      MOV.IsSide (M := (reversed X).toClosed) (E.toBase '' (H 1 '' U)) ∧
      IsDualCore (E.toBase '' (H 1 '' U))ᶜ (fun i => E.toBase ∘ (H 1 ∘ e) ∘ D.curve 2 i)
        (range (K 0)) ∧
      H 1 (e x) = X₀.basepoint ∧
      ∃ G : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier,
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun a : ℝ × X.carrier => G a.1 a.2) ∧
        (∀ y, G 0 y = y) ∧ (∀ y, E.toBase (H 1 y) = G 1 (E.toBase y)) ∧
        E.toBase '' (H 1 '' U) = G 1 '' (E.toBase '' U) := by
  have hconn := (isPathConnected_compl_closedTube (M := X₀.toClosed) E.tube).isConnected
  have hx : e x ∈ E.tube.closedTubeᶜ := fun h => disjoint_left.1 hD.disjoint h
    (frontier_subset_closure (hD.placed.range_eq.subset (mem_range_self x)))
  obtain ⟨Φ, ⟨H, hs, -, -, h0, h1, C, -, hC, hid⟩, hΦ⟩ :=
    Manifold.exists_isPush_apply_eq X₀.orientation E.tube.isClosed_closedTube.isOpen_compl
      hconn.isPreconnected hx (E.basepoint_notMem hb)
  have hT : ∀ t, ∀ y ∈ E.tube.closedTube, H t y = y := fun t y hy => hid t y fun h => hC h hy
  -- the isotopy in the manifold of the knot
  let G : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier := fun t => baseDiffeo E (H t) (hT t)
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun a : ℝ × X.carrier => G a.1 a.2 :=
    contMDiff_toBase_comp hs (fun t => (H t).injective) hT
  have hG0 : ∀ y, G 0 y = y := fun y =>
    (congrArg E.toBase (h0 _)).trans (E.toBase.apply_symm_apply y)
  have hbase (y : X₀.carrier) : G 1 (E.toBase y) = E.toBase (H 1 y) :=
    congrArg (fun z => E.toBase (H 1 z)) (E.toBase.symm_apply_apply y)
  have hcomp : E.toBase ∘ H 1 ∘ e = G 1 ∘ E.toBase ∘ e := funext fun y => (hbase (e y)).symm
  have himg : E.toBase '' (H 1 '' U) = G 1 '' (E.toBase '' U) := by
    rw [image_image, image_image]
    exact image_congr fun y _ => (hbase y).symm
  have hcore : G 1 '' range (K 0) = range (K 0) := by
    refine (image_congr fun y hy => ?_).trans (image_id' _)
    have hy' : E.toBase.symm y ∈ E.tube.closedTube := by
      obtain ⟨t, rfl⟩ := hy
      refine (E.toBase_mem_closedTube_iff _).1 ?_
      rw [E.toBase.apply_symm_apply, ← T.core 0 t]
      exact T.apply_mem_closedTube_iff.2 (by simp)
    exact (congrArg E.toBase (hT 1 _ hy')).trans (E.toBase.apply_symm_apply y)
  refine ⟨H, hs, h0, (hD.move hs h0 hT).1,
    hU.map (MOV.isOrientationPreserving_of_family (M := (reversed X₀).toClosed) hs h0), ?_, ?_,
    (h1 _).trans hΦ, G, hG, hG0, fun y => (hbase y).symm, himg⟩
  · rw [himg]
    exact hX.map (MOV.isOrientationPreserving_of_family (M := (reversed X).toClosed) hG hG0)
  · rw [himg, show (fun i => E.toBase ∘ (H 1 ∘ e) ∘ D.curve 2 i) =
      fun i => G 1 ∘ E.toBase ∘ e ∘ D.curve 2 i from funext fun i => congrArg (· ∘ _) hcomp]
    exact isDualCore_image hK (G 1).toHomeomorph hcore

/-- **Placed triples through the basepoint**: the classes of the generators do not change. -/
theorem exists_isTurnedTriple_apply_eq (hb : X.basepoint ∉ T.closedTube)
    (hD : IsTurnedTriple E D U e) (hU : MOV.IsSide (M := (reversed X₀).toClosed) U)
    (hX : MOV.IsSide (M := (reversed X).toClosed) (E.toBase '' U))
    (hK : IsDualCore (E.toBase '' U)ᶜ (fun i => E.toBase ∘ e ∘ D.curve 2 i) (range (K 0)))
    (x : D.Surface) :
    ∃ (U' : Set X₀.carrier) (e' : D.Surface → X₀.carrier), IsTurnedTriple E D U' e' ∧
      MOV.IsSide (M := (reversed X₀).toClosed) U' ∧
      MOV.IsSide (M := (reversed X).toClosed) (E.toBase '' U') ∧
      IsDualCore (E.toBase '' U')ᶜ (fun i => E.toBase ∘ e' ∘ D.curve 2 i) (range (K 0)) ∧
      e' x = X₀.basepoint ∧
      (∀ (a b : Fin D.d → Circle → D.Surface) (z : D.Surface) (p : Fin D.d → D.Surface)
        (s : X₀.SpinClass),
        IsGeneratorSpinClass (closure U') U'ᶜ (fun i => e' ∘ a i) (fun i => e' ∘ b i) (e' z)
            (e' ∘ p) s ↔
          IsGeneratorSpinClass (closure U) Uᶜ (fun i => e ∘ a i) (fun i => e ∘ b i) (e z)
            (e ∘ p) s) ∧
      ∃ G : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier,
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun a : ℝ × X.carrier => G a.1 a.2) ∧
        (∀ y, G 0 y = y) ∧ (∀ z, E.toBase (e' z) = G 1 (E.toBase (e z))) ∧
        E.toBase '' U' = G 1 '' (E.toBase '' U) := by
  obtain ⟨H, hs, h0, hD', hU', hX', hK', hx, G, hG, hG0, hbase, himg⟩ :=
    exists_isTurnedTriple_image hb hD hU hX hK x
  exact ⟨H 1 '' U, H 1 ∘ e, hD', hU', hX', hK', hx, isGeneratorSpinClass_isotopy_iff hs h0 U e, G,
    hG, hG0, fun z => hbase (e z), himg⟩

end RefinedNotions.OpenBookClass

end
