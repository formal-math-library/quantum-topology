/-
The wound triple of a book, placed through the basepoint on a surface without spheres.
-/
import Canon.Lemmas.FloerAnalysis.HS.MultiDataExists
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.BasedTriple
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.WoundTriple

/-!
# The wound triple of a book, placed through the basepoint

The surface of a surgery on the binding of an open book is carried to a Riemann surface on which no
sphere passes through the crossings of the wound triple.  There the triple has data with two marked
points, one on each side of the last turn but one, and it can be placed in the surgered manifold
with its basepoint at that of the manifold.  The classes of the generators are those of the book,
and in the manifold of the book the surface is that of the book moved by an isotopy.

## Main results

* `RefinedNotions.OpenBookClass.exists_stage`: the surface, the data and the place.
-/

open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery
  FloerAnalysis.Surgery.WindingFrame FurtherProofs.ContactClass
open FloerAnalysis.TurnedTwoHandleTriple (reversed IsDualCore)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}
  {A : C(B.Surface, Circle)} {n N : ℕ}

/-- **The stage of a book.**  Carried to a Riemann surface without spheres at the crossings, the
wound triple of a frame can be placed with its basepoint at that of the manifold.  In the manifold
of the book the surface is moved by an isotopy. -/
theorem exists_stage (hF : B.IsFrame F) (htip : HasTipsBeside F (Fin.last B.number) N) (hN : 0 < N)
    (hA : IsFrameAngle F (Fin.last B.number) A) (hn : 2 < n) :
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : ChartedSpace ℂ T) (_ : RiemannSurface T)
      (_ : Nonempty T) (φ : B.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T)
      (hφ : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x : ℂ →L[ℝ] ℂ).det)
      (hw : (F.transport φ hφ).bumpPoint n 1 ∉ circleSet (F.transport φ hφ).lower ∪
        circleSet ((F.transport φ hφ).wound (bumpShift n)) ∪ circleSet (F.transport φ hφ).core)
      (U : Set S.result.carrier) (e : T → S.result.carrier),
      IsGeneric ((F.transport φ hφ).bumpTriple n hw) (.refl _) ∧
      (∃ Δ : MultiAnalyticData ((F.transport φ hφ).bumpTriple n hw),
        (F.transport φ hφ).bumpPoint n 0 ∈ Δ.marked) ∧
      IsTurnedTriple B.dual ((F.transport φ hφ).bumpTriple n hw) U e ∧
      MOV.IsSide (M := (reversed S.result).toClosed) U ∧
      MOV.IsSide (M := (reversed X).toClosed) (B.dual.toBase '' U) ∧
      IsDualCore (B.dual.toBase '' U)ᶜ (fun i => B.dual.toBase ∘ e ∘ (F.transport φ hφ).core i)
        (range (K 0)) ∧
      e ((F.transport φ hφ).bumpPoint n 1) = S.result.basepoint ∧
      (∀ (z : B.Surface) (p : Fin (B.number + 1) → B.Surface) (s : S.result.SpinClass),
        IsGeneratorSpinClass (closure U) Uᶜ (fun i => e ∘ (F.transport φ hφ).lower i)
            (fun i => e ∘ (F.transport φ hφ).wound (bumpShift n) i) (e (φ z)) (e ∘ φ ∘ p) s ↔
          IsGeneratorSpinClass B.lowerBody B.upperBody (fun i => B.placed ∘ F.lower i)
            (fun i => B.placed ∘ F.wound (bumpShift n) i) (B.placed z) (B.placed ∘ p) s) ∧
      ∃ G : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier,
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun a : ℝ × X.carrier => G a.1 a.2) ∧
        (∀ y, G 0 y = y) ∧ (∀ x, B.dual.toBase (e (φ x)) = G 1 (B.inclusion x)) ∧
        B.dual.toBase '' U = G 1 '' (B.dual.toBase '' B.upperBodyᶜ) := by
  obtain ⟨T, _, _, _, _, φ, hφ, -, hgen⟩ :=
    exists_isGeneric_transport F (n := n) (by omega) finite_empty
  have hw := (F.transport φ hφ).bumpPoint_notMem (n := n) (j := 1) (by omega)
  have hw₀ := (F.transport φ hφ).bumpPoint_notMem (n := n) (j := 0) (by omega)
  obtain ⟨h₁, h₂, h₃, -, h₅⟩ := (isFrame_carriedBook B φ hφ hF).isTurnedTriple_bump
    (hasTipsBeside_transport htip φ hφ) hN (hA.transport φ hφ) one_pos (by omega) hw
  obtain ⟨U, e, k₁, k₂, k₃, k₅, ke, kc, G, hG, hG0, hGe, hGU⟩ := exists_isTurnedTriple_apply_eq
    S.isTwoHandle.2.1 h₁ h₂ h₃ h₅ ((F.transport φ hφ).bumpPoint n 1)
  have hwd : (F.transport φ hφ).wound (bumpShift n) = fun j => φ ∘ F.wound (bumpShift n) j :=
    wound_transport F φ hφ (isShift_bumpShift n)
  have hι : ∀ x, (carriedBook B φ hφ).placed (φ x) = B.placed x := fun x =>
    congrArg B.placed (φ.symm_apply_apply x)
  refine ⟨T, _, _, _, _, φ, hφ, hw, U, e, hgen _ hw, ?_, k₁, k₂, k₃, k₅, ke, fun z p s => ?_, G, hG,
    hG0, fun x => ?_, hGU⟩
  · obtain ⟨Δ, hΔ⟩ := ((F.transport φ hφ).bumpTriple n hw).exists_multiAnalyticData_subset
      (finite_singleton ((F.transport φ hφ).bumpPoint n 0)) (disjoint_singleton_left.2 fun h => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 h
        fin_cases i
        exacts [hw₀ (Or.inl (Or.inl hi)), hw₀ (Or.inl (Or.inr hi)), hw₀ (Or.inr hi)])
    exact ⟨Δ, hΔ rfl⟩
  · have hsplit := (hF.isComplexHeegaardDiagram (n := n) (w := F.bumpPoint n 1) fun h =>
      F.bumpPoint_notMem (by omega) (Or.inl h)).complexStructure.isHeegaardSplitting
    have hcb : closure B.upperBodyᶜ = B.lowerBody := by
      rw [← MOV.interior_fst_eq hsplit]
      exact (MOV.closure_interior_fst (M := (reversed S.result).toClosed) hsplit).1
    have e₁ : (fun i => (carriedBook B φ hφ).placed ∘ (F.transport φ hφ).lower i) =
        fun i => B.placed ∘ F.lower i := funext fun i => funext fun u => hι _
    have e₂ : (fun i => (carriedBook B φ hφ).placed ∘ (F.transport φ hφ).wound (bumpShift n) i) =
        fun i => B.placed ∘ F.wound (bumpShift n) i := by
      rw [hwd]
      exact funext fun i => funext fun u => hι _
    rw [← compl_compl B.upperBody, ← hcb, ← e₁, ← e₂, ← hι,
      ← show (carriedBook B φ hφ).placed ∘ φ ∘ p = B.placed ∘ p from funext fun u => hι _]
    exact kc _ _ _ _ s
  · exact (hGe (φ x)).trans (congrArg (G 1) ((congrArg B.dual.toBase (hι x)).trans
      (B.dual.toBase.apply_symm_apply _)))

end RefinedNotions.OpenBookClass

end
