/-
The minus complex of a doubly pointed diagram: the published notion and that of the proofs agree.
-/
import Canon.Lemmas.FloerAnalysis.CLS.MultiplicityExistence
import Canon.Lemmas.FloerAnalysis.MINUS.Assembly
import Canon.Lemmas.FloerAnalysis.MINUS.DifferentialLaws
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Published5.MinusComplex

/-!
# The minus complex of a doubly pointed diagram

The published notion describes the minus complex by its data: the gradings, the differential, the
Maslov pieces and the Alexander levels.  The proof of the invariance of the minus complex speaks of
the diagram and of the path only, and asks that the complex be filtered for all gradings.

## Main results

* `Links5.isMinusComplex_iff`: for the data of a knot-filtered complex the notion of the proof is
  the published one together with two conditions on the diagram and the path: only finitely many
  classes of index one have a disk, and there are gradings that are normalised by the symmetry.
-/

open HeegaardFloer FloerAnalysis FloerAnalysis.MinusLaws

open scoped Manifold

namespace Links5

variable {D : SphereDiagram} {z : D.Surface} {J : D.StructurePath}

/-- The gradings change along the classes as the index and the multiplicities say. -/
def IsRelative (D : SphereDiagram) (z : D.Surface) (M : D.Generator → ℤ)
    (A : D.Generator → ℚ) : Prop :=
  ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1 y.1)
    (n n' : ℤ), IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ 1 →
      HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper)
        D.basepoint φ n →
      HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper) z φ
        n' → M x - M y = 1 - 2 * n ∧ A x - A y = n' - n

/-- A complex that is filtered for one pair of gradings is so for every other one with the same
differences. -/
theorem isFilteredComplex_of_relative {M M' : D.Generator → ℤ} {A A' : D.Generator → Fin 1 → ℚ}
    (hz : ∀ k, z ∉ Set.range (D.lower k) ∧ z ∉ Set.range (D.upper k))
    (hc : HasFiniteCounts D J) (hM : IsRelative D z M fun x => A x 0)
    (hM' : IsRelative D z M' fun x => A' x 0)
    (h : Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
      (alexanderLevel id A) (knotDifferential D J)) :
    Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M')
      (alexanderLevel id A') (knotDifferential D J) := by
  have hG : Finite ↥(torus.model SymmetricProductSpace.mk (Set.range ∘ D.lower) ∩
      torus.model SymmetricProductSpace.mk (Set.range ∘ D.upper)) :=
    AnalyticBridge.finite_generator D
  have : Fintype D.Generator := @Fintype.ofFinite _ hG
  have hfin : ∀ x y : D.Generator, Finite (MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk
      (Set.range ∘ D.lower) (Set.range ∘ D.upper) J x.1 y.1) := fun x y => by
    let T := {φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper)) x.1
        y.1 // IsMaslovIndex (Set.range ∘ D.lower) (Set.range ∘ D.upper) φ 1 ∧
        (unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (Set.range ∘ D.lower))
          (torus (Set.range ∘ D.upper)) x.1 y.1 φ).Nonempty}
    have h1 : Finite T := ((hc.2 x).preimage (sigma_mk_injective (i := y)).injOn).to_subtype
    have h2 := fun φ : T => (hc.1 x y φ.1 φ.2.1).to_subtype
    refine Finite.of_injective (β := Σ φ : T, ↥(unparametrizedModuli
      𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (Set.range ∘ D.lower))
        (torus (Set.range ∘ D.upper)) x.1 y.1 φ.1))
      (fun o => ⟨⟨o.1.1, o.1.2, o.2.1, o.2.2⟩, o.2⟩) ?_
    rintro ⟨⟨φ, hφ⟩, o⟩ ⟨⟨φ', hφ'⟩, o'⟩ h
    cases h
    rfl
  have key : ∀ x y : D.Generator, ∀ m ∈ (knotDifferential D J (Finsupp.single x 1) y).support,
      M x - M y = M' x - M' y ∧ A x 0 - A y 0 = A' x 0 - A' y 0 := fun x y m hm => by
    obtain ⟨φ, h1, hw, -⟩ := MinusDifferential.exists_class_of_mem_support (hfin x y) hm
    obtain ⟨n', hn', -⟩ := CLS.existsUnique_hasClassMultiplicity (fun k => (hz k).1)
      (fun k => (hz k).2) φ
    have e1 := hM x y φ _ n' h1 (hw 0) hn'
    have e2 := hM' x y φ _ n' h1 (hw 0) hn'
    exact ⟨e1.1.trans e2.1.symm, e1.2.trans e2.2.symm⟩
  refine MinusLaws.isFilteredComplex M' id A' _ (fun x y m hm => ?_) (fun x y m hm j => ?_)
    h.d_comp_d
  · have h1 := mem_maslovPiece_iff.1 (h.d_mem_grade (M x) _ (single_mem_maslovPiece x)) y m hm
    linarith [(key x y m hm).1]
  · have h1 := mem_alexanderLevel_iff.1 (h.d_mem_level (A x) _ (single_mem_alexanderLevel x)) y m
      hm j
    obtain rfl := Subsingleton.elim j 0
    linarith [(key x y m hm).2]

/-- The second basepoint of a diagram of a knot lies off the curves. -/
theorem notMem_of_isDiagramOf {K} (h : IsKnotFilteredComplex.IsDiagramOf (Set.range ∘ D.lower)
    (Set.range ∘ D.upper) D.basepoint z K) (k) :
    z ∉ Set.range (D.lower k) ∧ z ∉ Set.range (D.upper k) := by
  obtain ⟨H₁, H₂, α, β, ι, hk, -, ha, hb⟩ := h
  have hz := (hk.isPointed.2.basepoint_mem 0).2
  rw [show Set.range (D.lower k) = _ from ha k, show Set.range (D.upper k) = _ from hb k]
  constructor <;> rintro ⟨s, hs⟩
  · exact hz (Or.inl (Manifold3.mem_circleSet.2 ⟨k, s, by rw [hs, Matrix.cons_val_fin_one]⟩))
  · exact hz (Or.inr (Manifold3.mem_circleSet.2 ⟨k, s, by rw [hs, Matrix.cons_val_fin_one]⟩))

/-- **The two notions of a minus complex agree** for the data of a knot-filtered complex, up to two
conditions on the diagram and the path that only the proof asks. -/
theorem isMinusComplex_iff {K M A δ C F} (hK : IsKnotFilteredComplex (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) D.basepoint z J K M A δ C F) :
    IsMinusComplex D z J ↔ Published5.IsMinusComplex (Set.range ∘ D.lower) (Set.range ∘ D.upper)
      D.basepoint z J K M A δ C F ∧ HasFiniteCounts D J ∧ ∃ M' A', IsKnotGrading D z J M' A' := by
  have hz := notMem_of_isDiagramOf hK.diagram
  have hrel : ∀ {M' A'}, IsKnotGrading D z J M' A' → IsRelative D z M' fun x => A' x 0 :=
    fun h x y φ n n' h1 hn hn' => by
      have e1 := h.1 x y φ 1 (fun _ => n) h1 fun _ => hn
      have e2 := h.2.1 x y φ 0 (fun _ => n) (fun _ => n') (fun _ _ => hn) fun _ _ => hn'
      simp [maslovDifference] at e1
      rw [alexanderDifference, Finset.filter_true_of_mem fun i _ => Subsingleton.elim _ _,
        Fin.sum_univ_one] at e2
      exact ⟨e1, e2⟩
  have hKrel : IsRelative D z M fun x => A x := fun x y φ n n' h1 hn hn' =>
    ⟨hK.relative.1 x y φ 1 n h1 hn, by
      have := hK.relative.2 x y φ n n' hn hn'
      dsimp only
      exact_mod_cast this⟩
  have hd := hK.differential_eq
  obtain rfl := funext hK.piece_eq
  constructor
  · rintro ⟨hc, -, ⟨M', A', hg⟩, hf⟩
    exact ⟨⟨hK, hd ▸ isFilteredComplex_of_relative hz hc (hrel hg) hKrel (hf M' A' hg)⟩, hc, M',
      A', hg⟩
  · rintro ⟨⟨-, h⟩, hc, hg⟩
    rw [hd] at h
    exact ⟨hc, h.d_comp_d, hg, fun M' A' hg' =>
      isFilteredComplex_of_relative hz hc hKrel (hrel hg') h⟩

end Links5
