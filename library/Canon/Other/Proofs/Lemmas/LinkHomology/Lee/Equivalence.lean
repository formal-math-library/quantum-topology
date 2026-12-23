import Canon.Other.Proofs.Lemmas.LinkHomology.Lee.Filtration

/-!
# Filtered isomorphisms of Lee homology

Two diagrams whose Lee homologies are isomorphic by a map that matches every piece of the quantum
filtrations have the same extreme degrees and the same `s`. Such a map comes from chain maps in
both directions that respect the filtration and are inverse to each other on homology.
-/

namespace Canon.LinkHomology

open KhovanovGenerator

variable {D D' D'' : LinkDiagram}

/-- The Lee homologies of two diagrams are isomorphic as filtered vector spaces. -/
def LeeEquivalent (D D' : LinkDiagram) : Prop :=
  ∃ e : leeHomology D ≃ₗ[ℚ] leeHomology D',
    ∀ a j, e a ∈ leeHomologyFiltration D' j ↔ a ∈ leeHomologyFiltration D j

namespace LeeEquivalent

theorem setOf_degrees_eq (h : LeeEquivalent D D') :
    {j | ∃ a, HasFiltrationDegree D a j} = {j | ∃ a, HasFiltrationDegree D' a j} := by
  obtain ⟨e, he⟩ := h
  refine Set.ext fun j => e.toEquiv.exists_congr fun a => ?_
  show _ ↔ e a ∈ _ ∧ e a ∉ _
  rw [he, he]
  rfl

theorem sMin_eq (h : LeeEquivalent D D') : sMin D = sMin D' :=
  congrArg sInf h.setOf_degrees_eq

theorem rasmussenInvariant_eq (h : LeeEquivalent D D') :
    rasmussenInvariant D = rasmussenInvariant D' := by
  rw [rasmussenInvariant, rasmussenInvariant, h.sMin_eq]

/-- Filtered chain maps `f` and `g`, commuting with the differentials up to non-zero scalars and
inverse to each other on homology, give a filtered isomorphism that is `f` on cycles. -/
theorem exists_equiv_of_chainMaps
    (f : (KhovanovGenerator D.toUnorientedDiagram → ℚ) →ₗ[ℚ]
      (KhovanovGenerator D'.toUnorientedDiagram → ℚ))
    (g : (KhovanovGenerator D'.toUnorientedDiagram → ℚ) →ₗ[ℚ]
      (KhovanovGenerator D.toUnorientedDiagram → ℚ))
    {c c' : ℚ} (hc : c ≠ 0) (hc' : c' ≠ 0)
    (hfd : ∀ v, leeDifferential D' (f v) = c • f (leeDifferential D v))
    (hgd : ∀ v, leeDifferential D (g v) = c' • g (leeDifferential D' v))
    (hf : ∀ j v, v ∈ leeFiltration D j → f v ∈ leeFiltration D' j)
    (hg : ∀ j v, v ∈ leeFiltration D' j → g v ∈ leeFiltration D j)
    (hgf : ∀ z, leeDifferential D z = 0 → ∃ y, z - g (f z) = leeDifferential D y)
    (hfg : ∀ z, leeDifferential D' z = 0 → ∃ y, z - f (g z) = leeDifferential D' y) :
    ∃ e : leeHomology D ≃ₗ[ℚ] leeHomology D',
      (∀ a j, e a ∈ leeHomologyFiltration D' j ↔ a ∈ leeHomologyFiltration D j) ∧
      ∀ z : LinearMap.ker (leeDifferential D), ∃ z' : LinearMap.ker (leeDifferential D'),
        (z' : KhovanovGenerator D'.toUnorientedDiagram → ℚ) = f z.1 ∧
        e (leeClass D z) = leeClass D' z' := by
  let F₀ : LinearMap.ker (leeDifferential D) →ₗ[ℚ] LinearMap.ker (leeDifferential D') :=
    f.restrict fun v hv => by
      rw [LinearMap.mem_ker, hfd, LinearMap.mem_ker.1 hv, map_zero, smul_zero]
  let G₀ : LinearMap.ker (leeDifferential D') →ₗ[ℚ] LinearMap.ker (leeDifferential D) :=
    g.restrict fun v hv => by
      rw [LinearMap.mem_ker, hgd, LinearMap.mem_ker.1 hv, map_zero, smul_zero]
  let F : leeHomology D →ₗ[ℚ] leeHomology D' := Submodule.mapQ _ _ F₀ fun z ⟨w, hw⟩ =>
    ⟨c⁻¹ • f w, by rw [map_smul, hfd, smul_smul, inv_mul_cancel₀ hc, one_smul, hw]; rfl⟩
  let G : leeHomology D' →ₗ[ℚ] leeHomology D := Submodule.mapQ _ _ G₀ fun z ⟨w, hw⟩ =>
    ⟨c'⁻¹ • g w, by rw [map_smul, hgd, smul_smul, inv_mul_cancel₀ hc', one_smul, hw]; rfl⟩
  have hGF : ∀ a, G (F a) = a := fun a => by
    obtain ⟨z, rfl⟩ := leeClass_surjective D a
    obtain ⟨y, hy⟩ := hgf z.1 (LinearMap.mem_ker.1 z.2)
    show leeClass D (G₀ (F₀ z)) = leeClass D z
    refine (Submodule.Quotient.eq _).2 ⟨-y, ?_⟩
    show leeDifferential D (-y) = g (f z.1) - z.1
    rw [map_neg, ← hy, neg_sub]
  have hFG : ∀ a, F (G a) = a := fun a => by
    obtain ⟨z, rfl⟩ := leeClass_surjective D' a
    obtain ⟨y, hy⟩ := hfg z.1 (LinearMap.mem_ker.1 z.2)
    show leeClass D' (F₀ (G₀ z)) = leeClass D' z
    refine (Submodule.Quotient.eq _).2 ⟨-y, ?_⟩
    show leeDifferential D' (-y) = f (g z.1) - z.1
    rw [map_neg, ← hy, neg_sub]
  refine ⟨LinearEquiv.ofLinearMap F G (LinearMap.ext hFG) (LinearMap.ext hGF), fun a j => ?_,
    fun z => ⟨F₀ z, rfl, rfl⟩⟩
  constructor
  · intro h
    obtain ⟨z, hz, he⟩ := mem_leeHomologyFiltration.1 h
    refine mem_leeHomologyFiltration.2 ⟨G₀ z, hg j _ hz, ?_⟩
    exact (congrArg G he).trans (hGF a)
  · intro h
    obtain ⟨z, hz, rfl⟩ := mem_leeHomologyFiltration.1 h
    exact mem_leeHomologyFiltration.2 ⟨F₀ z, hf j _ hz, rfl⟩

end LeeEquivalent

end Canon.LinkHomology
