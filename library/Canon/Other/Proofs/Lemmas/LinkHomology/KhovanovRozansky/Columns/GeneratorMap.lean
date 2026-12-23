import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.Inside
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.InnerGenerator
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.StepParity
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Rule

/-!
# The maps of a column with a generator over the disc

Where the pieces over the disc at the two ends of a column have a generator of characteristic `d`
of the parity by which the resolutions change, the column has a map in degree `d`, and this map
is unique up to a non-zero factor.

## Main results

* `LinkHomology.KhovanovRozansky.resolutionParity_sub_of_cuts`,
  `LinkCobordism.ColumnCut.resolutionParity_sub_eq`: the change of parity;
* `LinkCobordism.ColumnCut.exists_columnRule_of_hasGenerator`;
* `LinkCobordism.ColumnCut.exists_eq_smul_of_columnRule`.
-/

noncomputable section

namespace Canon

/-- Two diagrams cut along one arc diagram into pieces that are the same off the first hole: the
change of the parity of the resolutions is that of the components plus the crossings there. -/
theorem LinkHomology.KhovanovRozansky.resolutionParity_sub_of_cuts {N : ℕ} {k : Fin (1 + N) → ℕ}
    {A : ArcCode k 0} {T T' : ∀ i, VirtualTangleDiagram (k i)} {D D' : LinkDiagram}
    (c : BarNatan.Cut A T (VirtualTangleDiagram.ofLinkDiagram D))
    (c' : BarNatan.Cut A T' (VirtualTangleDiagram.ofLinkDiagram D'))
    (hout : ∀ x, T' (Fin.natAdd 1 x) = T (Fin.natAdd 1 x)) :
    resolutionParity D' - resolutionParity D = ((D.numComponents + D'.numComponents : ℕ) : ZMod 2) +
      (T (Fin.castAdd N 0)).numCrossings + (T' (Fin.castAdd N 0)).numCrossings := by
  have h : D.numCrossings =
      (T (Fin.castAdd N 0)).numCrossings + ∑ x, (T (Fin.natAdd 1 x)).numCrossings := by
    have e := Fintype.card_congr c.crossing
    simp only [Fintype.card_sigma, Fintype.card_fin, Fin.sum_univ_add, Fin.sum_univ_one] at e
    exact e.symm
  have h' : D'.numCrossings =
      (T' (Fin.castAdd N 0)).numCrossings + ∑ x, (T (Fin.natAdd 1 x)).numCrossings := by
    have e := Fintype.card_congr c'.crossing
    simp only [Fintype.card_sigma, Fintype.card_fin, Fin.sum_univ_add, Fin.sum_univ_one, hout] at e
    exact e.symm
  rw [resolutionParity_eq, resolutionParity_eq, h, h']
  push_cast
  linear_combination
    -((T (Fin.castAdd N 0)).numCrossings + D.numComponents : ZMod 2) *
    (CharTwo.two_eq_zero : (2 : ZMod 2) = 0)

end Canon

namespace Canon.LinkCobordism.ColumnCut

open LinkHomology.KhovanovRozansky

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {centre : ℝ × ℝ} {radius a b : ℝ}
  {X Y : DrawnDiagram} (K : T.ColumnCut centre radius a b X.drawing Y.drawing)

/-- The change of the parity of the resolutions is that of the components plus the crossings over
the disc at the two ends. -/
theorem resolutionParity_sub_eq :
    resolutionParity Y.diagram - resolutionParity X.diagram =
      ((X.diagram.numComponents + Y.diagram.numComponents : ℕ) : ZMod 2) +
        (K.tangle K.discHole).numCrossings + (K.tangle' K.discHole).numCrossings :=
  resolutionParity_sub_of_cuts K.cut K.cut' K.tangle_outside

variable {n : ℕ} {d : ℤ} {p : ZMod 2}
  (hG : HasGenerator n (K.tangle K.discHole) (K.tangle' K.discHole) d)
  (hp : p = (d : ZMod 2) + (K.tangle K.discHole).numCrossings + (K.tangle' K.discHole).numCrossings)

include hG hp

/-- Where there is a generator over the disc, a chain map of its parity and degree is not null. -/
theorem exists_isChainMap_not_isNullHomotopic :
    ∃ f, K.replacement.IsChainMap n p ((1 - n) * d) f ∧
      ¬ K.replacement.IsNullHomotopic n p ((1 - n) * d) f := by
  subst hp
  exact K.innerTangle.exists_isChainMap_not_isNullHomotopic hG

/-- Where there is a generator over the disc, two chain maps of its parity and degree, the first
not null, differ by a factor up to null maps. -/
theorem exists_smul_sub_isNullHomotopic
    {f f' : K.replacement.marking.Chain →ₗ[ℚ] K.replacement.marking'.Chain}
    (hf : K.replacement.IsChainMap n p ((1 - n) * d) f)
    (hn : ¬ K.replacement.IsNullHomotopic n p ((1 - n) * d) f)
    (hf' : K.replacement.IsChainMap n p ((1 - n) * d) f') :
    ∃ r : ℚ, K.replacement.IsNullHomotopic n p ((1 - n) * d) (f' - r • f) := by
  subst hp
  exact K.innerTangle.exists_smul_sub_isNullHomotopic hG hf hn hf'

omit hp

/-- Where there is a generator over the disc, the column has a map. -/
theorem exists_columnRule_of_hasGenerator
    (hpar : resolutionParity Y.diagram - resolutionParity X.diagram =
      (d : ZMod 2) + (K.tangle K.discHole).numCrossings + (K.tangle' K.discHole).numCrossings) :
    ∃ φ, columnRule n K d φ := by
  obtain ⟨f, hf, hf0⟩ := K.exists_isChainMap_not_isNullHomotopic hG hpar
  obtain ⟨φ, hφ⟩ := hf.exists_induces (add_sub_cancel _ _)
  exact ⟨φ, hG, f, hf, hf0, hφ⟩

omit hG

/-- Two maps of a column in one degree differ by a non-zero factor, as the pieces over its disc
have a generator. -/
theorem exists_eq_smul_of_columnRule
    (hpar : resolutionParity Y.diagram - resolutionParity X.diagram =
      (d : ZMod 2) + (K.tangle K.discHole).numCrossings + (K.tangle' K.discHole).numCrossings)
    {φ ψ : GradedMap n X.diagram Y.diagram} (hφ : columnRule n K d φ) (hψ : columnRule n K d ψ) :
    ∃ r : ℚ, r ≠ 0 ∧ ψ = r • φ := by
  obtain ⟨hG, f, hf, hf0, hfφ⟩ := hφ
  obtain ⟨-, g, hg, hg0, hgψ⟩ := hψ
  obtain ⟨r, hr⟩ := K.exists_smul_sub_isNullHomotopic hG hpar hf hf0 hg
  have hr0 : r ≠ 0 := fun h => hg0 (by
    rwa [show g - r • f = g from LinearMap.ext fun v => by simp [h]] at hr)
  refine ⟨r, hr0, hgψ.eq ((hfφ.smul r).congr (hf.smul r) hg ?_ (add_sub_cancel _ _))
    hg (add_sub_cancel _ _)⟩
  have hneg := hr.smul (-1)
  rwa [show (-1 : ℚ) • (g - r • f) = r • f - g from LinearMap.ext fun v => by simp] at hneg

end Canon.LinkCobordism.ColumnCut

end
