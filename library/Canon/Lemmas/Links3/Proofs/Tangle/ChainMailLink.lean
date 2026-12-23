import Canon.Bridge.Proofs.ShadowStateSum.RowSurgery.Signature
import Canon.Lemmas.Links2.Proofs.ChainMail.Placement
import Canon.Lemmas.Links3.Proofs.QuantumInvariant.SurgeryFormula
import Canon.Lemmas.Links3.Proofs.Tangle.ChainMail
import Canon.StateSum.ManifoldInvariant.Proofs.Square

/-!
# Chain mails as sliced diagrams and as framed links

The chain mail of a triangulation has two official versions: a coloured sliced diagram
(`Published3.IsChainMail`) and a framed link of `ℝ³` on the surfaces in the embedded dual handlebody
(`Published2.ChainMail.IsChainMail`).  Every oriented singular three-manifold with ordered simplices
has a sliced chain mail that is a diagram of a chain-mail link.  The colours name the components of
this link, so its linking numbers and framings are those of the diagram.

## Main results

* `Published3.Links.ChainMailLink.exists_linkingMatrix_eq`: a diagram that is labelled by the
  components of a framed link has the linking matrix of this link.
* `Published3.Links.ChainMailLink.exists_isChainMail`: a chain mail that draws a chain-mail link.
-/

open Canon.SlicedTangle (NoCoupon)
open Published3.Links.GluedManifold
open scoped Manifold

noncomputable section

namespace Published3.Links.ChainMailLink

/-- Two symmetric integral matrices with the same quadratic form are equal. -/
private theorem eq_of_sum_eq {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℤ}
    (hA : A.IsSymm) (hB : B.IsSymm)
    (h : ∀ x : n → ℝ, ∑ i, ∑ j, x i * (A i j * x j) = ∑ i, ∑ j, x i * (B i j * x j)) : A = B := by
  have h1 (i : n) : (A i i : ℝ) = B i i := by simpa [Pi.single_apply] using h (Pi.single i 1)
  ext i j
  have h2 := h (Pi.single i 1 + Pi.single j 1)
  simp [Pi.single_apply, add_mul, mul_add, Finset.sum_add_distrib, h1, hA.apply i j,
    hB.apply i j] at h2
  have h3 : (A i j : ℝ) = B i j := by linarith
  exact_mod_cast h3

/-- **The linking matrix of a framed link** is that of each of its diagrams that is labelled by the
components of the link. -/
theorem exists_linkingMatrix_eq {m : ℕ} {d : Canon.SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []}
    (hd : d.IsComponentLabelled) {F : Canon.SpatialFramedLink}
    (hF : d.linkDiagram.RepresentsFramed F) : ∃ σ : Fin m ≃ Fin F.numComponents,
      (slicedTangleEquiv d).linkingMatrix = F.linkingMatrix.submatrix σ σ := by
  obtain ⟨σ, hσ⟩ := hd.exists_isNumberedDiagram hF
  refine ⟨σ, eq_of_sum_eq (SurgeryFormula.isSymm_linkingMatrix d)
    (F.isSymm_linkingMatrix.submatrix σ) fun x => ?_⟩
  have h1 := SurgeryFormula.toQuadraticForm_linkingMatrix d x
  have h2 := hσ.realForm_linkingMatrix (x ∘ σ.symm)
  have h3 : Canon.SlicedTangle.wordForm (x ∘ σ.symm) (d.colourStrands σ :
      Canon.SlicedTangle _ (NoCoupon (Fin F.numComponents)) [] []).slices =
        Canon.SlicedTangle.wordForm x d.slices :=
    (Canon.SlicedTangle.wordForm_colourStrands σ _ d.slices).trans
      (by rw [Function.comp_assoc, σ.symm_comp_self, Function.comp_id])
  rw [h3, ← h1, Canon.IntegralForm.realForm_apply, Matrix.toQuadraticForm',
    LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply, ← σ.sum_comp] at h2
  simp only [← σ.sum_comp (fun j => _ * (_ * _))] at h2
  simpa [mul_comm] using h2.symm

variable {V : Type} [DecidableEq V] [Fintype V] [Nontrivial V]
  (T : Canon.OrientedSingularManifold V)

/-- **A chain mail that draws a chain-mail link.**  Let the edges and the triangles of an oriented
singular three-manifold with ordered simplices be numbered by `e`.  Some sliced diagram `d` with
these numbers as colours is an official chain mail of the glued tetrahedra, and it is a diagram of a
framed link `F` of `ℝ³` that is an official chain-mail link `L` of the complex.  The linking matrix
of the diagram consists of the framings and the linking numbers of `L`. -/
theorem exists_isChainMail {m : ℕ} (e : T.Simplex 1 ⊕ T.Simplex 2 ≃ Fin m) :
    ∃ (d : Canon.SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []) (F : Canon.SpatialFramedLink)
      (σ : Fin m ≃ Fin F.numComponents),
      let L := Knot.IntFramedLink.ofPeriodOne F σ
      IsChainMail (triangulation T) (ChainMailWord.edgeColours T (e ∘ Sum.inl))
        (ChainMailWord.faceColours T (e ∘ Sum.inr)) (slicedTangleEquiv d) ∧
      Published2.ChainMail.IsChainMail T.toAbstractSimplicialComplex L ∧
      d.linkDiagram.RepresentsFramed F ∧
      ∀ i j, (slicedTangleEquiv d).linkingMatrix i j =
        if i = j then L.framing i else L.toLink.linkingNumber i j := by
  obtain ⟨F, hF, ⟨P⟩⟩ := Canon.ChainMail.exists_placement e
  obtain ⟨σ, hσ⟩ := exists_linkingMatrix_eq (Canon.ChainMail.isComponentLabelled_word T e) hF
  refine ⟨Canon.ChainMail.word T (e ∘ Sum.inl) (e ∘ Sum.inr), F, σ,
    ChainMailWord.isChainMail_word T _ _, Published2.Links.ChainMail.isChainMail P σ, hF,
    fun i j => ?_⟩
  rw [hσ, Matrix.submatrix_apply, Canon.SpatialFramedLink.linkingMatrix]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (σ.injective h1) h2
  · exact absurd (congrArg σ h2) h1
  · exact (Knot.Link.linkingNumber_ofPeriodOne F.toLink σ h2).symm

end Published3.Links.ChainMailLink
