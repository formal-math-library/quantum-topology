import Canon.Lemmas.Supplements.PresentableMorita.Proofs.DualCells
import Canon.Lemmas.HigherCat.Proofs.ReflectedAdjoints
import Canon.Lemmas.HigherCat.UnderlyingSegalGlobular
import Canon.Lemmas.HigherCat.UnderlyingSegalIdempotent
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.ObjectDuals

/-!
# Duals and adjoints within a set of 1-morphisms, along spans of weak equivalences

Let two symmetric monoidal diagrams be joined by a span of weak equivalences, with a set of
1-morphisms on each side, so that the two sets correspond to each other.  If the cells between the
1-morphisms of one set have adjoints among them, so have those of the other.

## Main results

* `Supplements.isAdjointIn_cellsWithin_of_span`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open StandardForms.AnySize (IsAdjointIn mapCells)

noncomputable section

namespace Supplements

variable {n k : ℕ}

variable {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- The map of the bar constructions of the underlying n-fold Segal spaces. -/
abbrev deloopingSegalMap (θ : A ⟶ B) :
    deloopingSpace (A ⋙ underlyingSegal n) ⟶ deloopingSpace (B ⋙ underlyingSegal n) :=
  (deloopingSpaceFunctor n).map (Functor.whiskerRight θ (underlyingSegal n))

/-- The cells cut out of the image of a morphism are the images of those cut out of it. -/
theorem mapCells_mem_cellsWithin_iff (θ : A ⟶ B) {κ : Fin n → SimplexCategory}
    {P : Set (SSet.π₀ ((B.obj (1 : ℕ)).obj (op κ)))}
    (c : SSet.π₀ ((((deloopingSpace (A ⋙ underlyingSegal n)).cells k) _⦋1⦌) _⦋0⦌)) :
    mapCells (deloopingSegalMap θ) k c ∈ cellsWithin B P k ↔
      c ∈ cellsWithin A (SSet.mapπ₀ ((θ.app (1 : ℕ)).app (op κ)) ⁻¹' P) k := by
  refine forall_congr' fun f => iff_of_eq (congrArg (· ∈ P) ?_)
  obtain ⟨z, rfl⟩ := c.mk_surjective
  have e : deloopingSegalMap θ ≫ deloopingι B =
      deloopingι A ≫ (deloopingSpaceFunctor n).map θ :=
    ((deloopingSpaceFunctor n).map_comp _ _).symm.trans
      ((congrArg (deloopingSpaceFunctor n).map (NatTrans.ext (funext fun _ => by simp))).trans
          ((deloopingSpaceFunctor n).map_comp _ _))
  let K := (cellIndexFunctor k (n + 1)).obj (⦋1⦌, ⦋0⦌)
  have e₁ := congrArg (fun t => (t.app (op K)).app (op ⦋0⦌) z) e
  have e₂ := congrArg (fun t => t.app (op ⦋0⦌) (((deloopingι A).app (op K)).app (op ⦋0⦌) z))
    (((deloopingSpaceFunctor n).map θ).naturality f.op)
  exact congrArg SSet.π₀.mk ((congrArg (((deloopingSpace B).map f.op).app (op ⦋0⦌)) e₁).trans
    e₂.symm)

/-- **Adjoints within a set of 1-morphisms pass along a span of weak equivalences** between
symmetric monoidal diagrams. -/
theorem isAdjointIn_cellsWithin_of_span {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (θ₁ : A ⟶ Y) (θ₂ : A ⟶ B) (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K))
    (kY : ∀ m K, SSet.KanComplex ((Y.obj m).obj K)) (kB : ∀ m K, SSet.KanComplex ((B.obj m).obj K))
    (w₁ : ∀ m K, IsWeakEquivalence ((θ₁.app m).app K))
    (w₂ : ∀ m K, IsWeakEquivalence ((θ₂.app m).app K)) {κ : Fin n → SimplexCategory}
    {R : Set (SSet.π₀ ((Y.obj (1 : ℕ)).obj (op κ)))}
    {P : Set (SSet.π₀ ((B.obj (1 : ℕ)).obj (op κ)))}
    (hRP : ∀ a : ((A.obj (1 : ℕ)).obj (op κ)) _⦋0⦌,
      SSet.π₀.mk (((θ₁.app (1 : ℕ)).app (op κ)).app _ a) ∈ R ↔
        SSet.π₀.mk (((θ₂.app (1 : ℕ)).app (op κ)).app _ a) ∈ P) {p q p' q' : Fin 5}
    (h : ∀ c ∈ cellsWithin B P k, IsAdjointIn (cellsWithin B P) p q p' q' c) :
    ∀ c ∈ cellsWithin Y R k, IsAdjointIn (cellsWithin Y R) p q p' q' c := by
  have hA : SSet.mapπ₀ ((θ₁.app (1 : ℕ)).app (op κ)) ⁻¹' R =
      SSet.mapπ₀ ((θ₂.app (1 : ℕ)).app (op κ)) ⁻¹' P := Set.ext fun c => by
    obtain ⟨a, rfl⟩ := c.mk_surjective
    exact hRP a
  have hw : ∀ {X : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (θ : A ⟶ X)
      (_ : ∀ m K, SSet.KanComplex ((X.obj m).obj K))
      (_ : ∀ m K, IsWeakEquivalence ((θ.app m).app K)) K,
      IsWeakEquivalence ((deloopingSegalMap θ).app K) := fun {X} θ kX w K =>
    isWeakEquivalence_underlyingSegal_map_app _ _ _ _ (kA _) (kX _) (w _) _
  intro c hc
  obtain ⟨c, rfl⟩ := (hw θ₁ kY w₁ _).bijective_mapπ₀.2 c
  have hc' : mapCells (deloopingSegalMap θ₂) k c ∈ cellsWithin B P k :=
    (mapCells_mem_cellsWithin_iff θ₂ c).2 (hA ▸ (mapCells_mem_cellsWithin_iff θ₁ c).1 hc)
  refine isAdjointIn_mono (fun j => ?_) (((h _ hc').of_isWeakEquivalence (deloopingSegalMap θ₂)
    (fun _ => kanComplex_underlyingSegal_obj _ _ (kA _) _)
    (fun _ => kanComplex_underlyingSegal_obj _ _ (kB _) _) (hw θ₂ kB w₂)).map
      (deloopingSegalMap θ₁))
  rintro _ ⟨d, hd, rfl⟩
  exact (mapCells_mem_cellsWithin_iff θ₁ d).2 (hA ▸ (mapCells_mem_cellsWithin_iff θ₂ d).1 hd)

end Supplements

end
