import Canon.Bridge.Proofs.HigherCat.Duals.Reflect

/-!
# Morphisms with all iterated adjoints

A 1-morphism of a bisimplicial space is *adjointable* when it lies in a set of 1-morphisms each of
which is a left and a right adjoint, with the partner again in the set: then it has iterated
adjoints on both sides.  Maps keep adjointable morphisms, and weak equivalences of Kan complexes
reflect them.

## Main definitions

* `Supplements.HasAdjointsIn Y S`: the 1-morphisms in `S` have adjoints in `S`.
* `Supplements.adjointable Y`: the adjointable 1-morphisms.
* `Supplements.adjointableCells X`: the cells of a 3-uple simplicial space all of whose
  2-morphisms are adjointable.

## Main results

* `Supplements.mem_adjointable_iff_of_isWeakEquivalence`
* `Supplements.mem_adjointableCells_iff_of_isWeakEquivalence`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge

namespace Supplements

section Bisimplicial

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})}

/-- Every component in `S` is that of a left adjoint, and of a right adjoint, with the component of
the partner in `S`. -/
def HasAdjointsIn (Y : SimplicialObject (SimplicialObject SSet.{u}))
    (S : Set (SSet.π₀ ((Y _⦋1⦌) _⦋0⦌))) : Prop :=
  ∀ c ∈ S, (∃ ω, AdmitsAdjoints.IsAdjunctionCell Y ω ∧ SSet.π₀.mk (edgeOf Y ω 1 2) = c ∧
      SSet.π₀.mk (edgeOf Y ω 2 3) ∈ S) ∧
    ∃ ω, AdmitsAdjoints.IsAdjunctionCell Y ω ∧ SSet.π₀.mk (edgeOf Y ω 2 3) = c ∧
      SSet.π₀.mk (edgeOf Y ω 1 2) ∈ S

/-- The components of the adjointable 1-morphisms: those in a set with adjoints in it. -/
def adjointable (Y : SimplicialObject (SimplicialObject SSet.{u})) :
    Set (SSet.π₀ ((Y _⦋1⦌) _⦋0⦌)) :=
  ⋃₀ {S | HasAdjointsIn Y S}

/-- The adjointable 1-morphisms have adjoints among them. -/
theorem hasAdjointsIn_adjointable (Y : SimplicialObject (SimplicialObject SSet.{u})) :
    HasAdjointsIn Y (adjointable Y) := by
  rintro c ⟨S, hS, hc⟩
  obtain ⟨⟨ω, hω, e, h⟩, ω', hω', e', h'⟩ := hS c hc
  exact ⟨⟨ω, hω, e, S, hS, h⟩, ω', hω', e', S, hS, h'⟩

variable (φ : Y ⟶ Y')

/-- Maps keep adjoints in a set. -/
theorem HasAdjointsIn.map {S : Set (SSet.π₀ ((Y _⦋1⦌) _⦋0⦌))} (h : HasAdjointsIn Y S) :
    HasAdjointsIn Y' (SSet.mapπ₀ ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)) '' S) := by
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨⟨ω, hω, e, h⟩, ω', hω', e', h'⟩ := h c hc
  exact ⟨⟨_, UnitCounitCell.map φ hω, (π₀_mk_edgeOf_map φ ω 1 2).trans (congrArg _ e),
      _, h, (π₀_mk_edgeOf_map φ ω 2 3).symm⟩,
    _, UnitCounitCell.map φ hω', (π₀_mk_edgeOf_map φ ω' 2 3).trans (congrArg _ e'),
      _, h', (π₀_mk_edgeOf_map φ ω' 1 2).symm⟩

/-- Maps keep adjointable morphisms. -/
theorem mapπ₀_mem_adjointable {c : SSet.π₀ ((Y _⦋1⦌) _⦋0⦌)} (hc : c ∈ adjointable Y) :
    SSet.mapπ₀ ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)) c ∈ adjointable Y' := by
  obtain ⟨S, hS, hc⟩ := hc
  exact ⟨_, hS.map φ, c, hc, rfl⟩

section Equivalence

variable (hY : ∀ a b, SSet.KanComplex ((Y.obj a).obj b))
  (hY' : ∀ a b, SSet.KanComplex ((Y'.obj a).obj b))
  (hφ : ∀ a b, IsWeakEquivalence ((φ.app a).app b))
include hY hY' hφ

/-- Weak equivalences of Kan complexes reflect adjoints in a set. -/
theorem HasAdjointsIn.of_map {S : Set (SSet.π₀ ((Y' _⦋1⦌) _⦋0⦌))} (h : HasAdjointsIn Y' S) :
    HasAdjointsIn Y (SSet.mapπ₀ ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)) ⁻¹' S) := by
  have lift : ∀ {a b a' b' : Fin 5} {c : SSet.π₀ ((Y _⦋1⦌) _⦋0⦌)},
      (∃ ω, AdmitsAdjoints.IsAdjunctionCell Y' ω ∧ SSet.π₀.mk (edgeOf Y' ω a b) =
        SSet.mapπ₀ ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)) c ∧ SSet.π₀.mk (edgeOf Y' ω a' b') ∈ S) →
      ∃ ω, AdmitsAdjoints.IsAdjunctionCell Y ω ∧ SSet.π₀.mk (edgeOf Y ω a b) = c ∧
        SSet.π₀.mk (edgeOf Y ω a' b') ∈ SSet.mapπ₀ ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)) ⁻¹' S := by
    rintro a b a' b' c ⟨ω', hω', e, h⟩
    obtain ⟨d, hd⟩ := (hφ (op ⦋4⦌) (op ⦋0⦌)).bijective_mapπ₀.2 (SSet.π₀.mk ω')
    obtain ⟨ω, rfl⟩ := SSet.π₀.mk_surjective d
    rw [SSet.mapπ₀_mk] at hd
    have edge (a b : Fin 5) : SSet.mapπ₀ ((φ.app (op ⦋1⦌)).app (op ⦋0⦌))
        (SSet.π₀.mk (edgeOf Y ω a b)) = SSet.π₀.mk (edgeOf Y' ω' a b) := by
      rw [← π₀_mk_edgeOf_map]
      exact (SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀
        ((Y'.map (SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left).op).app (op ⦋0⦌))) hd).trans
          (SSet.mapπ₀_mk _ _))
    exact ⟨ω, AdmitsAdjoints.IsAdjunctionCell.of_map φ hY hY' hφ
        (isAdjunctionCell_of_π₀_eq hY' hd.symm hω'),
      (hφ _ _).bijective_mapπ₀.1 ((edge a b).trans e), Set.mem_preimage.2 (edge a' b' ▸ h)⟩
  exact fun c hc => ⟨lift (h _ hc).1, lift (h _ hc).2⟩

/-- **Weak equivalences of Kan complexes reflect adjointable morphisms.** -/
theorem mem_adjointable_iff_of_isWeakEquivalence {c : SSet.π₀ ((Y _⦋1⦌) _⦋0⦌)} :
    SSet.mapπ₀ ((φ.app (op ⦋1⦌)).app (op ⦋0⦌)) c ∈ adjointable Y' ↔ c ∈ adjointable Y := by
  refine ⟨?_, mapπ₀_mem_adjointable φ⟩
  rintro ⟨S, hS, hc⟩
  exact ⟨_, hS.of_map φ hY hY' hφ, hc⟩

end Equivalence

/-- When all 1-morphisms have adjoints, all are adjointable. -/
theorem mem_adjointable_of_admitsAdjointCells (h : AdmitsAdjointCells Y)
    (c : SSet.π₀ ((Y _⦋1⦌) _⦋0⦌)) : c ∈ adjointable Y := by
  refine ⟨Set.univ, fun c _ => ?_, trivial⟩
  obtain ⟨f, rfl⟩ := SSet.π₀.mk_surjective c
  exact ⟨(h f).1.imp fun _ hω => ⟨hω.1, hω.2, trivial⟩,
    (h f).2.imp fun _ hω => ⟨hω.1, hω.2, trivial⟩⟩

end Bisimplicial

section Cells

variable {X X' : NUpleSimplicialSpace.{u} 3} (F : X ⟶ X') {K : (Fin 3 → SimplexCategory)ᵒᵖ}

/-- The components of the cells all of whose 2-morphisms are adjointable. -/
def adjointableCells (X : NUpleSimplicialSpace.{u} 3) (K : (Fin 3 → SimplexCategory)ᵒᵖ) :
    Set (SSet.π₀ (X.obj K)) :=
  {c | ∀ θ : K ⟶ op ((cellIndexFunctor 2 3).obj (⦋1⦌, ⦋0⦌)),
    SSet.mapπ₀ (X.map θ) c ∈ adjointable (X.cells 2)}

/-- The 2-morphisms of the image of a cell. -/
theorem mapπ₀_map_mapπ₀_app {K' : (Fin 3 → SimplexCategory)ᵒᵖ} (θ : K ⟶ K')
    (c : SSet.π₀ (X.obj K)) : SSet.mapπ₀ (X'.map θ) (SSet.mapπ₀ (F.app K) c) =
      SSet.mapπ₀ (F.app K') (SSet.mapπ₀ (X.map θ) c) := by
  rw [← SSet.mapπ₀_comp_apply, ← F.naturality, SSet.mapπ₀_comp_apply]

/-- Maps keep the cells with adjointable 2-morphisms. -/
theorem mapπ₀_mem_adjointableCells {c : SSet.π₀ (X.obj K)} (hc : c ∈ adjointableCells X K) :
    SSet.mapπ₀ (F.app K) c ∈ adjointableCells X' K := fun θ => by
  rw [mapπ₀_map_mapπ₀_app]
  exact mapπ₀_mem_adjointable (cellsMap 2 F) (hc θ)

/-- **Weak equivalences of Kan complexes reflect the cells with adjointable 2-morphisms.** -/
theorem mem_adjointableCells_iff_of_isWeakEquivalence (hX : ∀ K, SSet.KanComplex (X.obj K))
    (hX' : ∀ K, SSet.KanComplex (X'.obj K)) (hF : ∀ K, IsWeakEquivalence (F.app K))
    {c : SSet.π₀ (X.obj K)} :
    SSet.mapπ₀ (F.app K) c ∈ adjointableCells X' K ↔ c ∈ adjointableCells X K := by
  refine forall_congr' fun θ => ?_
  rw [mapπ₀_map_mapπ₀_app]
  exact mem_adjointable_iff_of_isWeakEquivalence (cellsMap 2 F) (fun _ _ => hX _) (fun _ _ => hX' _)
    fun _ _ => hF _

end Cells

end Supplements
