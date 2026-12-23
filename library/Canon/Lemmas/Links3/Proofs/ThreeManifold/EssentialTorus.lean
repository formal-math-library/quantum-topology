import Canon.Bridge.Proofs.Manifold3.EssentialTorus

/-!
# Essential tori in 3-manifolds

The proofs ask an essential torus of a 3-manifold to be two-sided, injective on fundamental groups,
not parallel to the boundary and not to a cusp. The official notion is read off a collar of the
standard torus, and incompressibility is a condition on discs. The two agree in every 3-manifold,
compact or not.

## Main results

* `Published3.Links.isCuspParallel_iff_of_torus`: a torus is parallel to a cusp exactly when a
  closed product of the standard torus with a half-line starts at it.
* `Published3.Links.isEssentialTorus_iff_isEssentialTorus`
-/

open Set Topology

namespace Published3.Links

variable {M : Type*} [TopologicalSpace M] {T : Set M}

/-- A torus is parallel to a cusp exactly when a closed product of the standard torus with a
half-line starts at it. -/
theorem isCuspParallel_iff_of_torus (φ : T ≃ₜ Canon.Torus) :
    Canon.IsCuspParallel T ↔
      ∃ e : (Circle × Circle) × NNReal → M, IsClosedEmbedding e ∧ e '' {p | p.2 = 0} = T := by
  have level (e : (Circle × Circle) × NNReal → M) :
      e '' {p | p.2 = 0} = range fun x => e (x, 0) := by
    ext y
    exact ⟨fun ⟨p, hp, h⟩ => ⟨p.1, by rw [← h, ← show p.2 = 0 from hp]⟩,
      fun ⟨x, h⟩ => ⟨(x, 0), rfl, h⟩⟩
  constructor
  · rintro ⟨h, hh, h0⟩
    refine ⟨fun p => h (φ.symm p.1, p.2),
      hh.comp (φ.symm.isClosedEmbedding.prodMap .id), ?_⟩
    rw [level]
    exact (congrArg range (funext fun x => h0 (φ.symm x))).trans
      ((range_comp Subtype.val φ.symm).trans (by simp))
  · rintro ⟨e, he, hT⟩
    rw [level] at hT
    have he' : IsEmbedding fun x : Circle × Circle => e (x, 0) :=
      he.isEmbedding.comp (isEmbedding_prodMkLeft (0 : NNReal))
    let ψ : T ≃ₜ Circle × Circle := (Homeomorph.setCongr hT).symm.trans he'.toHomeomorph.symm
    exact ⟨fun p => e (ψ p.1, p.2), he.comp (ψ.isClosedEmbedding.prodMap .id), fun x =>
      congrArg Subtype.val (he'.toHomeomorph.apply_symm_apply ((Homeomorph.setCongr hT).symm x))⟩

/-- In a 3-manifold a torus is essential exactly when it is so officially. -/
theorem isEssentialTorus_iff_isEssentialTorus (hM : TopManifold.IsTopologicalManifold 3 M) :
    Canon.IsEssentialTorus T ↔ Manifold3.IsEssentialTorus T := by
  constructor
  · rintro ⟨⟨⟨φ⟩, hint, hts, hinj⟩, hp, hcusp⟩
    have hc := Manifold3.exists_torusCollar_iff.2 ⟨⟨φ⟩, hts⟩
    exact ⟨hc, Manifold3.TorusBoundary.disjoint_boundary_of_collar hc,
      ((Manifold3.isLoopIncompressible_iff_isPi1Injective_of_torus hM φ hts hint).2
        hinj).isIncompressible_of_torus hM ⟨φ⟩,
      fun h => hp ((Manifold3.isBoundaryParallel_iff_of_torus hM φ hint).1 h),
      fun h => hcusp ((isCuspParallel_iff_of_torus φ).2 h)⟩
  · rintro ⟨hc, hd, hi, hp, hcusp⟩
    obtain ⟨⟨φ⟩, hts⟩ := Manifold3.exists_torusCollar_iff.1 hc
    have hint : T ⊆ Canon.manifoldInterior 3 M := fun x hx =>
      hM.compl_boundary_eq_other ▸ disjoint_left.1 hd hx
    exact ⟨⟨⟨φ⟩, hint, hts, (Manifold3.isLoopIncompressible_iff_isPi1Injective_of_torus hM φ hts
        hint).1 hi.2.2.2.2.2.2.2.2⟩,
      fun h => hp ((Manifold3.isBoundaryParallel_iff_of_torus hM φ hint).2 h),
      fun h => hcusp ((isCuspParallel_iff_of_torus φ).1 h)⟩

end Published3.Links
