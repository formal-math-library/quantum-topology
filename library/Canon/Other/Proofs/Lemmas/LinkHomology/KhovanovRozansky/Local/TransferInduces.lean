import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.TransferDegree

/-!
# An extension is the transferred map

An extension to more marks outside is the transferred map on the chains free of the outside, keeps
degrees there, and as a chain map induces what the map it extends induces.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky.DiagramMatching.Refinement

variable {D D' : LinkDiagram} {L M : DiagramMatching D D'} {R : L.Refinement M} {n : ℕ}
  {p h : ZMod 2} {q : ℤ} {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}
  {g : M.marking.Chain →ₗ[ℚ] M.marking'.Chain}

/-- On chains free of the outside an extension is given by the formula of the extension. -/
theorem Extends.apply_eq_extensionMap (hg : M.IsOutsideLinear p h g)
    (hf : L.IsOutsideLinear p h f) (he : R.Extends g f) {v : M.marking.Chain}
    (hv : v ∈ M.outerFree) : g v = R.extensionMap f v := by
  classical
  refine R.eq_of_eq_on_lift
    (fun x => (M.marks x).elim 0 fun x' =>
      DistribSMul.toLinearMap ℚ M.marking'.Chain (MvPolynomial.X x' : M.marking'.Ring))
    (fun x x' hx v _ => ?_) (fun x x' hx v _ => ?_)
    (fun u hu => (he u hu).trans (R.extensionMap_lift hf u).symm) hv
  · rw [show M.marks x = some x' from hx]
    exact hg.1 x x' hx v
  · rw [show M.marks x = some x' from hx]
    exact R.extensionMap_X_smul hx v

/-- On chains free of the outside an extension has the degrees of the map extended. -/
theorem Extends.mem_part {h' : ℤ} (hg : M.IsOutsideLinear p h g) (hf : L.IsOutsideLinear p h f)
    (hfq : L.IsHomogeneous n p h' q f) (he : R.Extends g f) {p₀ : ZMod 2} {i j : ℤ}
    {v : M.marking.Chain} (hv : v ∈ M.outerFree) (hvp : v ∈ M.marking.part n p₀ i j) :
    g v ∈ M.marking'.part n (p₀ + p) (i + h') (j + q) := by
  rw [he.apply_eq_extensionMap hg hf hv]
  exact R.extensionMap_mem_part hfq hvp

/-- An extension that is a chain map induces exactly what the map extended induces. -/
theorem Extends.induces_iff (hgc : M.IsChainMap n p q g) (hfc : L.IsChainMap n p q f)
    (he : R.Extends g f) (hp : resolutionParity D + p = resolutionParity D')
    {φ : GradedMap n D D'} : M.Induces n q g φ ↔ L.Induces n q f φ := by
  have hdown : ∀ {ψ}, M.Induces n q g ψ → L.Induces n q f ψ := fun hψ =>
    he.down_eq hgc.1 hfc.1 ▸ R.induces_down hgc.1 hψ
  refine ⟨hdown, fun hφ => ?_⟩
  obtain ⟨ψ, hψ⟩ := hgc.exists_induces hp
  exact hφ.eq (hdown hψ) hfc hp ▸ hψ

end Canon.LinkHomology.KhovanovRozansky.DiagramMatching.Refinement

end
