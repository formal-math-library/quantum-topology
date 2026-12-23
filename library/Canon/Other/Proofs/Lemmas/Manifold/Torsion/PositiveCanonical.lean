import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CanonicalOrientationUnique
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.PositiveBasisExists

/-!
# Positive bases for the canonical homology orientation

On a closed connected oriented 3-manifold a basis of the homology of the real cellular complex is
positive for the canonical homology orientation when its classes are those of a point, of loops,
of the surfaces dual to them and of a fundamental cycle.

## Main definitions

* `Canon.CellularChainComplex.RepresentsChain`: a real cellular chain corresponds to the class of
  an integral singular cycle.

## Main results

* `Canon.CellularChainComplex.isPositiveBasis_of_dualCycles`
-/

noncomputable section

open Topology Module
open scoped Manifold ContDiff

namespace Canon.CellularChainComplex

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [CWComplex (Set.univ : Set M)] [RelCWComplex.Finite (Set.univ : Set M)]
  {x : M} {P : MaximalAbelianCover M x} (K : CellularChainComplex P)

/-- The real cellular chain `v` corresponds to the real class of the integral singular cycle
`z`. -/
def RepresentsChain (i : ℕ) (v : K.realComplex.Chains i) (z : singularChains M i) : Prop :=
  ∃ cls, K.Represents i v cls ∧ IsRealClassOf ⟨i, z⟩ (DirectSum.of
    (fun n => (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj
      (ModuleCat.of ℝ ℝ)).obj (TopCat.of M) : Type)) i cls)

variable {K}

/-- A basis whose classes are those of a point, of loops, of their dual surfaces and of a
fundamental cycle is positive for the canonical homology orientation. -/
theorem isPositiveBasis_of_dualCycles {o : ManifoldOrientation (𝓡 3) M}
    {η : HomologyOrientation M} (hη : IsCanonicalHomologyOrientation o η)
    (hb : K.realComplex.HomologyBasis) {b : ℕ} (b₀ : K.realComplex.betti 0 = 1)
    (b₁ : K.realComplex.betti 1 = b) (b₂ : K.realComplex.betti 2 = b)
    (b₃ : K.realComplex.betti 3 = 1) (hlen : K.realComplex.length = 3)
    (p : M) {c : singularChains M 3} (hc : IsFundamentalCycle o c)
    {h : Fin b → singularChains M 1} {f : Fin b → SingularSimplex M 1 → ℤ}
    (hf : IsDualCocycles h f) (z : ∀ i, Fin (K.realComplex.betti i) → K.realComplex.cycles i)
    (hz : ∀ i j, K.realComplex.homologyMk i (z i j) = hb i j)
    (z₀ : ∀ j, K.RepresentsChain 0 (z 0 j) (Hurewicz.pointChain p))
    (z₁ : ∀ j, K.RepresentsChain 1 (z 1 j) (h (j.cast b₁)))
    (z₂ : ∀ j, K.RepresentsChain 2 (z 2 j) (capOne (f (j.cast b₂)) 2 c))
    (z₃ : ∀ j, K.RepresentsChain 3 (z 3 j) c) :
    K.IsPositiveBasis η hb := by
  classical
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨η₀, hη₀⟩ := exists_orientation_isPositiveBasis K hb
  suffices IsCanonicalHomologyOrientation o η₀ from hη.unique this ▸ hη₀
  obtain ⟨hN, B, rfl, hB⟩ := hη₀
  have hsum : 1 + b + b + 1 = ∑ i : Fin (K.realComplex.length + 1), K.realComplex.betti i := by
    rw [Finset.sum_fin_eq_sum_range]
    simp [hlen, Finset.sum_range_succ, b₀, b₁, b₂, b₃]
  have hp : Function.Bijective fun _ : Fin 1 => ConnectedComponents.mk p :=
    ⟨fun i j _ => Subsingleton.elim i j, fun q => ⟨0, Subsingleton.elim _ q⟩⟩
  have hpart : chainPart (Set.univ : Set M) 3 c = c := by
    refine DFunLike.congr_fun (singularChains_addHom_ext
      (f := chainPart (Set.univ : Set M) 3) (g := AddMonoidHom.id _) fun σ => ?_) c
    simp [chainPart]
  refine ⟨1, fun _ => p, c, b, h, f, hsum.trans hN, B, hp, hc, hf, rfl, ?_⟩
  have hreal : ∀ (i : Fin (K.realComplex.length + 1)) (j : Fin (K.realComplex.betti i))
      (w : singularChains M i), K.RepresentsChain i (z i j) w →
        IsRealClassOf ⟨i, w⟩ (B (finCongr hN (finSigmaFinEquiv ⟨i, j⟩))) := by
    intro i j w ⟨cls, hcls, hw⟩
    obtain ⟨z', c', hz', hc', hBij⟩ := hB i j
    rw [hBij, Represents.eq_of_homologyMk_eq (hz'.trans (hz i j).symm) hc' hcls]
    exact hw
  intro k
  have key : ∀ (i : Fin (K.realComplex.length + 1)) (j : Fin (K.realComplex.betti i)),
      (k : ℕ) = (∑ l ∈ Finset.range i, K.realComplex.betti l) + j →
        finCongr (hsum.trans hN) k = finCongr hN (finSigmaFinEquiv ⟨i, j⟩) := fun i j hk => by
    refine Fin.ext ?_
    simp [finSigmaFinEquiv_apply, Fin.sum_univ_eq_sum_range (f := K.realComplex.betti), hk]
  induction k using Fin.addCases with
  | right k =>
    rw [key ⟨3, by omega⟩ (Fin.cast b₃.symm k) (by simp [Finset.sum_range_succ, b₀, b₁, b₂])]
    simpa [dualCycleList, hpart, PreconnectedSpace.connectedComponent_eq_univ] using
      hreal ⟨3, by omega⟩ (k.cast b₃.symm) c (z₃ (k.cast b₃.symm))
  | left k =>
    induction k using Fin.addCases with
    | right k =>
      rw [key ⟨2, by omega⟩ (Fin.cast b₂.symm k) (by simp [Finset.sum_range_succ, b₀, b₁])]
      simpa [dualCycleList] using hreal ⟨2, by omega⟩ (k.cast b₂.symm) _ (z₂ (k.cast b₂.symm))
    | left k =>
      induction k using Fin.addCases with
      | right k =>
        rw [key ⟨1, by omega⟩ (Fin.cast b₁.symm k) (by simp [b₀])]
        simpa [dualCycleList] using hreal ⟨1, by omega⟩ (k.cast b₁.symm) _ (z₁ (k.cast b₁.symm))
      | left k =>
        rw [key ⟨0, by omega⟩ (Fin.cast b₀.symm k) (by simp)]
        simpa [dualCycleList] using hreal ⟨0, by omega⟩ (k.cast b₀.symm) _ (z₀ (k.cast b₀.symm))

end Canon.CellularChainComplex

end
