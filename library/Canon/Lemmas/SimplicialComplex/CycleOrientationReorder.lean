/-
Orientations of a finite complex do not depend on the order of the vertices.
-/
import Canon.Lemmas.SimplicialComplex.ChainReorder
import Canon.Lemmas.SimplicialComplex.CycleOrientation

/-!
# Orientations and the order of the vertices

Let `K` be a finite simplicial complex with totally ordered vertices, and let `A` be an abstract
simplicial complex with totally ordered vertices together with a bijection `e` from its
vertices to those of `K` which carries the simplices of `A` exactly to those of `K`; the
bijection need not respect the orders.  Then the orientations of `K` in dimension `n`
correspond to the simplicial `n`-cycles of `A` with coefficients `±1`
(`Geometry.SimplicialComplex.CycleOrientation.equivOfEquiv`), and the fundamental class of an
orientation is the image of the class of its cycle under the isomorphism of simplicial homology
of `AbstractSimplicialComplex.chainIsoOfEquiv`.

For `A` the abstract complex of `K` with another order of the vertices, this shows that the
orientations of `K` and their fundamental classes do not depend on the order of the vertices:
`Geometry.SimplicialComplex.CycleOrientation.exists_equiv_forall_fundamentalClass_eq`.
-/

universe u

open AlgebraicTopology CategoryTheory AbstractSimplicialComplex

namespace Geometry.SimplicialComplex

namespace CycleOrientation

section Equiv

variable {E : Type u} [AddCommGroup E] [Module ℝ E] {K : SimplicialComplex ℝ E}
  [LinearOrder K.vertices] {V : Type u} [LinearOrder V] {A : AbstractSimplicialComplex V}
  (e : V ≃ K.vertices) (h : ∀ s : Finset V, s ∈ A ↔ s.map e.toEmbedding ∈ K.abstractComplex)

/-- The orientations of a finite complex `K` in dimension `n` correspond to the simplicial
`n`-cycles with unit coefficients of an abstract complex `A` whose vertices correspond to those
of `K`, simplices to simplices, by a bijection which need not respect the orders. -/
noncomputable def equivOfEquiv (hK : K.faces.Finite) (n : ℕ) :
    K.CycleOrientation n ≃ {c : A.Simplex n →₀ ℤ // (∀ s, IsUnit (c s)) ∧
      ((A.simplicialChainComplex ℤ).d n (n - 1)).hom c = 0} :=
  (chainEquiv hK).trans (Equiv.subtypeEquiv (reorderEquiv e h ℤ n).toEquiv fun c =>
    and_congr (isUnit_reorderMap_apply_iff e h n c).symm
      (d_reorderMap_eq_zero_iff e h ℤ n (n - 1) c).symm).symm

/-- The fundamental class of an orientation of `K` is the image, under the isomorphism of the
simplicial homology of `A` with that of `K`, of the class of the corresponding cycle of `A`. -/
theorem fundamentalClass_eq_homologyMap_chainIsoOfEquiv (hK : K.faces.Finite) (n : ℕ)
    (o : K.CycleOrientation n) :
    o.fundamentalClass = (HomologicalComplex.homologyMap (chainIsoOfEquiv e h ℤ).hom n).hom
      (cycleClass ℤ (A.simplicialChainComplex ℤ) n (equivOfEquiv e h hK n o).1) := by
  rw [o.fundamentalClass_eq_cycleClass, homologyMap_cycleClass ℤ _ n _
    (isCycle_of_d_pred_eq_zero _ n _ (equivOfEquiv e h hK n o).2.2)]
  refine congrArg _ ?_
  rw [chainIsoOfEquiv_hom_f_apply]
  exact ((reorderEquiv e h ℤ n).apply_symm_apply (K.signedSum n o.sign)).symm

end Equiv

section TwoOrders

variable {E : Type u} [AddCommGroup E] [Module ℝ E] (K : SimplicialComplex ℝ E)

/-- The identity of the vertices of `K` carries the simplices of `K` to themselves. -/
theorem mem_abstractComplex_iff_map_refl (s : Finset K.vertices) :
    s ∈ K.abstractComplex ↔ s.map (Equiv.refl K.vertices).toEmbedding ∈ K.abstractComplex := by
  rw [Equiv.refl_toEmbedding, Finset.map_refl]

variable (o₁ o₂ : LinearOrder K.vertices) (n : ℕ)

/-- The orientations of a finite complex for two orders of its vertices correspond: both
correspond to the cycles with unit coefficients for the first order. -/
noncomputable def reorder (hK : K.faces.Finite) :
    @CycleOrientation E _ _ K o₁ n ≃ @CycleOrientation E _ _ K o₂ n :=
  (@chainEquiv E _ _ K o₁ n hK).trans
    (@equivOfEquiv E _ _ K o₂ K.vertices o₁ K.abstractComplex (Equiv.refl _)
      (mem_abstractComplex_iff_map_refl K) hK n).symm

/-- The isomorphism between the simplicial homology groups of `K` for two orders of its
vertices carries the fundamental class of an orientation to the fundamental class of the
corresponding orientation. -/
theorem homologyMap_fundamentalClass (hK : K.faces.Finite)
    (o : @CycleOrientation E _ _ K o₁ n) :
    (HomologicalComplex.homologyMap (@chainIsoOfEquiv K.vertices K.vertices o₁ o₂
      K.abstractComplex K.abstractComplex (Equiv.refl _) (mem_abstractComplex_iff_map_refl K)
        ℤ _).hom n).hom (@fundamentalClass E _ _ K o₁ n o) =
      @fundamentalClass E _ _ K o₂ n (reorder K o₁ o₂ n hK o) := by
  rw [@fundamentalClass_eq_homologyMap_chainIsoOfEquiv E _ _ K o₂ K.vertices o₁ K.abstractComplex
    (Equiv.refl _) (mem_abstractComplex_iff_map_refl K) hK n (reorder K o₁ o₂ n hK o),
    @fundamentalClass_eq_cycleClass E _ _ K o₁ n o]
  refine congrArg _ (congrArg _ ?_)
  exact (congrArg Subtype.val ((@equivOfEquiv E _ _ K o₂ K.vertices o₁ K.abstractComplex
    (Equiv.refl _) (mem_abstractComplex_iff_map_refl K) hK n).apply_symm_apply
      (@chainEquiv E _ _ K o₁ n hK o))).symm

/-- The orientations of a complex and their fundamental classes do not depend on the order of
the vertices: for two orders there are a bijection between the orientations and an isomorphism
between the simplicial homology groups which carries the fundamental class of an orientation to
that of the corresponding orientation. -/
theorem exists_equiv_forall_fundamentalClass_eq :
    ∃ (f : @CycleOrientation E _ _ K o₁ n ≃ @CycleOrientation E _ _ K o₂ n)
      (φ : (@simplicialChainComplex K.vertices o₁ K.abstractComplex ℤ _).homology n ≅
        (@simplicialChainComplex K.vertices o₂ K.abstractComplex ℤ _).homology n),
      ∀ o : @CycleOrientation E _ _ K o₁ n,
        φ.hom.hom (@fundamentalClass E _ _ K o₁ n o) = @fundamentalClass E _ _ K o₂ n (f o) := by
  by_cases hK : K.faces.Finite
  · exact ⟨reorder K o₁ o₂ n hK, (HomologicalComplex.homologyFunctor _ _ n).mapIso
      (@chainIsoOfEquiv K.vertices K.vertices o₁ o₂ K.abstractComplex K.abstractComplex
        (Equiv.refl _) (mem_abstractComplex_iff_map_refl K) ℤ _),
      homologyMap_fundamentalClass K o₁ o₂ n hK⟩
  · have h₁ : IsEmpty (@CycleOrientation E _ _ K o₁ n) :=
      ⟨fun o => hK (@CycleOrientation.finite E _ _ K o₁ n o)⟩
    have h₂ : IsEmpty (@CycleOrientation E _ _ K o₂ n) :=
      ⟨fun o => hK (@CycleOrientation.finite E _ _ K o₂ n o)⟩
    exact ⟨Equiv.equivOfIsEmpty _ _, (HomologicalComplex.homologyFunctor _ _ n).mapIso
      (@chainIsoOfEquiv K.vertices K.vertices o₁ o₂ K.abstractComplex K.abstractComplex
        (Equiv.refl _) (mem_abstractComplex_iff_map_refl K) ℤ _), fun o => isEmptyElim o⟩

/-- A complex has an orientation for one order of its vertices exactly when it has one for
another order. -/
theorem nonempty_iff_of_linearOrder :
    Nonempty (@CycleOrientation E _ _ K o₁ n) ↔ Nonempty (@CycleOrientation E _ _ K o₂ n) := by
  obtain ⟨f, -, -⟩ := exists_equiv_forall_fundamentalClass_eq K o₁ o₂ n
  exact f.nonempty_congr

end TwoOrders

end CycleOrientation

end Geometry.SimplicialComplex
