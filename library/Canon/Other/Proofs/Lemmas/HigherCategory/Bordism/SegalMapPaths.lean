import Canon.Other.Proofs.HigherCategory.SegalSpace.SymmetricMonoidal
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.EdgeParam
import Canon.Other.Proofs.Lemmas.HigherCategory.Homotopic

/-!
# Weak equivalences of Segal maps from paths of simplices

An operation on simplices depending on a function to the unit interval, natural in the simplex,
is a homotopy. A Segal map with an inverse up to two such homotopies on the source, one after the
other, and one on each factor of the target is a weak equivalence.

## Main results

* `Canon.GammaSpace.isWeakEquivalence_segalMap_of_paths`
-/

open CategoryTheory Opposite Simplicial MonoidalCategory Limits

namespace Canon.Bordism

variable {X Y : SSet.{0}}

/-- The homotopy given by an operation natural in a simplex and a function to the unit
interval. -/
noncomputable def homotopyOfParam
    (op : ∀ L, X.obj L → C(TopologicalSimplex L.unop.len, unitInterval) → Y.obj L)
    (h : ∀ L L' (f : L ⟶ L') x u,
      op L' (X.map f x) (u.comp (TopologicalSimplex.map f.unop)) = Y.map f (op L x u)) :
    X ⊗ Δ[1] ⟶ Y where
  app L := ↾fun x ↦ op L x.1 (edgeParam x.2)
  naturality L L' f := ConcreteCategory.hom_ext _ _ fun x ↦ by
    show op L' (X.map f x.1) (edgeParam ((Δ[1] : SSet.{0}).map f x.2)) = _
    rw [edgeParam_map]
    exact h L L' f x.1 (edgeParam x.2)

theorem ι₀_homotopyOfParam {op : ∀ L, X.obj L → C(TopologicalSimplex L.unop.len, unitInterval) →
    Y.obj L} {h} (g : X ⟶ Y)
    (hg : ∀ L x u, (∀ s, (u s : ℝ) = 0) → op L x u = g.app L x) :
    SSet.ι₀ ≫ homotopyOfParam op h = g :=
  NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ hg L x _ (edgeParam_ι₀ x))

theorem ι₁_homotopyOfParam {op : ∀ L, X.obj L → C(TopologicalSimplex L.unop.len, unitInterval) →
    Y.obj L} {h} (g : X ⟶ Y)
    (hg : ∀ L x u, (∀ s, (u s : ℝ) = 1) → op L x u = g.app L x) :
    SSet.ι₁ ≫ homotopyOfParam op h = g :=
  NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ hg L x _ (edgeParam_ι₁ x))

end Canon.Bordism

namespace Canon

open Bordism

/-- A Segal map is a weak equivalence when a natural operation `merge` on tuples of simplices
inverts it up to paths: `move` from each entry of a tuple to the component of its merge, and
`gather` followed by `separate` from a simplex to the merge of its components. -/
theorem GammaSpace.isWeakEquivalence_segalMap_of_paths {n : ℕ} (A : GammaSpace.{0} n) (m : ℕ)
    (k : (MultiSimplex n)ᵒᵖ)
    (merge : ∀ L, (Fin m → ((A.level 1).obj k).obj L) → ((A.level m).obj k).obj L)
    (move : ∀ L, (Fin m → ((A.level 1).obj k).obj L) → Fin m →
      C(TopologicalSimplex L.unop.len, unitInterval) → ((A.level 1).obj k).obj L)
    (gather separate : ∀ L, ((A.level m).obj k).obj L →
      C(TopologicalSimplex L.unop.len, unitInterval) → ((A.level m).obj k).obj L)
    (merge_map : ∀ L L' (f : L ⟶ L') x, merge L' (fun β ↦ ((A.level 1).obj k).map f (x β)) =
      ((A.level m).obj k).map f (merge L x))
    (move_map : ∀ L L' (f : L ⟶ L') x β u,
      move L' (fun γ ↦ ((A.level 1).obj k).map f (x γ)) β
          (u.comp (TopologicalSimplex.map f.unop)) =
        ((A.level 1).obj k).map f (move L x β u))
    (gather_map : ∀ L L' (f : L ⟶ L') y u,
      gather L' (((A.level m).obj k).map f y) (u.comp (TopologicalSimplex.map f.unop)) =
        ((A.level m).obj k).map f (gather L y u))
    (separate_map : ∀ L L' (f : L ⟶ L') y u,
      separate L' (((A.level m).obj k).map f y) (u.comp (TopologicalSimplex.map f.unop)) =
        ((A.level m).obj k).map f (separate L y u))
    (move_zero : ∀ L x β u, (∀ s, (u s : ℝ) = 0) → move L x β u = x β)
    (move_one : ∀ L x β u, (∀ s, (u s : ℝ) = 1) →
      move L x β u = ((A.levelMap (SegalGamma.proj m β)).app k).app L (merge L x))
    (gather_zero : ∀ L y u, (∀ s, (u s : ℝ) = 0) → gather L y u = y)
    (gather_one : ∀ L y u v, (∀ s, (u s : ℝ) = 1) → (∀ s, (v s : ℝ) = 0) →
      gather L y u = separate L y v)
    (separate_one : ∀ L y u, (∀ s, (u s : ℝ) = 1) →
      separate L y u =
        merge L fun β ↦ ((A.levelMap (SegalGamma.proj m β)).app k).app L y) :
    IsWeakEquivalence (A.segalMap m k) := by
  let X := (A.level 1).obj k
  let Y := (A.level m).obj k
  let P := ∏ᶜ fun _ : Fin m ↦ X
  let comp : ∀ L, P.obj L → Fin m → X.obj L := fun L x β ↦
    (Pi.π (fun _ : Fin m ↦ X) β).app L x
  have hcomp : ∀ {L L'} (f : L ⟶ L') (x : P.obj L),
      comp L' (P.map f x) = fun β ↦ X.map f (comp L x β) := fun f x ↦
    funext fun β ↦ NatTrans.naturality_apply (Pi.π (fun _ : Fin m ↦ X) β) f x
  let T : P ⟶ Y :=
    { app := fun L ↦ ↾fun x ↦ merge L (comp L x)
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        (congrArg (merge L') (hcomp f x)).trans (merge_map L L' f (comp L x)) }
  let H : ∀ β : Fin m, P ⊗ Δ[1] ⟶ X := fun β ↦
    homotopyOfParam (fun L x u ↦ move L (comp L x) β u) fun L L' f x u ↦
      (congrArg (fun z ↦ move L' z β _) (hcomp f x)).trans (move_map L L' f (comp L x) β u)
  have hsegal : ∀ β, A.segalMap m k ≫ Pi.π _ β = (A.levelMap (SegalGamma.proj m β)).app k :=
    fun β ↦ Pi.lift_π _ β
  have hC₀ : SSet.ι₀ ≫ homotopyOfParam gather gather_map = 𝟙 Y :=
    ι₀_homotopyOfParam _ gather_zero
  have hCD : SSet.ι₁ ≫ homotopyOfParam gather gather_map =
      SSet.ι₀ ≫ homotopyOfParam separate separate_map :=
    ι₁_homotopyOfParam _ fun L y u hu ↦ gather_one L y u _ hu (edgeParam_ι₀ y)
  have hD₁ : SSet.ι₁ ≫ homotopyOfParam separate separate_map = A.segalMap m k ≫ T :=
    ι₁_homotopyOfParam _ fun L y u hu ↦ (separate_one L y u hu).trans
      (congrArg (merge L) (funext fun β ↦
        (ConcreteCategory.congr_hom (NatTrans.congr_app (hsegal β) L) y).symm))
  have hH₀ : SSet.ι₀ ≫ Pi.lift H = 𝟙 P := Pi.hom_ext _ _ fun β ↦ by
    rw [Category.assoc, Pi.lift_π, Category.id_comp]
    exact ι₀_homotopyOfParam _ fun L x u hu ↦ move_zero L _ β u hu
  have hH₁ : SSet.ι₁ ≫ Pi.lift H = T ≫ A.segalMap m k := Pi.hom_ext _ _ fun β ↦ by
    rw [Category.assoc, Pi.lift_π, Category.assoc, hsegal]
    exact ι₁_homotopyOfParam _ fun L x u hu ↦ move_one L _ β u hu
  exact IsWeakEquivalence.of_isHomotopic (g := T)
    ((IsHomotopic.of_homotopy _ hC₀ hCD).trans (IsHomotopic.of_homotopy _ rfl hD₁)).symm
    (IsHomotopic.of_homotopy _ hH₀ hH₁).symm

end Canon
