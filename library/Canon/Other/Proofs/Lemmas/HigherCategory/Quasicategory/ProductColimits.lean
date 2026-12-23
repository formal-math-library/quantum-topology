import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalentMaps

/-!
# Equivalences and colimits in products

For maps `π i : X ⟶ A i` whose simplices in every degree identify those of `X` with the families of
simplices of the `A i`, equivalence edges, initial vertices and colimit cocones are componentwise.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace SSet

/-- The simplices of a product of two are the pairs of simplices of its factors. -/
theorem bijective_boolProj {X Y : SSet.{u}} (m : SimplexCategoryᵒᵖ) : Function.Bijective
    fun (z : (X ⊗ Y).obj m) (i : Bool) ↦
      ((Bool.rec (snd X Y) (fst X Y) i : X ⊗ Y ⟶ Bool.rec Y X i)).app m z := by
  refine ⟨fun a b h ↦ Prod.ext (congrFun h true) (congrFun h false),
    fun f ↦ ⟨(f true, f false), funext fun i ↦ ?_⟩⟩
  cases i <;> rfl

variable {ι : Type} {A : ι → SSet.{u}} {X : SSet.{u}} {π : ∀ i, X ⟶ A i}

/-- The simplices of a product are the families of simplices of its factors. -/
theorem bijective_of_isLimit_fan (h : IsLimit (Fan.mk X π)) (m : SimplexCategoryᵒᵖ) :
    Function.Bijective fun (x : X.obj m) i ↦ (π i).app m x := by
  refine ⟨fun x y e ↦ ?_, fun s ↦ ?_⟩
  · refine yonedaEquiv.symm.injective (Fan.IsLimit.hom_ext h _ _ fun i ↦ ?_)
    show yonedaEquiv.symm x ≫ π i = yonedaEquiv.symm y ≫ π i
    rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp]
    exact congrArg _ (congrFun e i)
  · refine ⟨yonedaEquiv (Fan.IsLimit.lift h fun i ↦ yonedaEquiv.symm (s i)), funext fun i ↦ ?_⟩
    show (π i).app m _ = s i
    rw [← yonedaEquiv_comp]
    exact (congrArg yonedaEquiv (Fan.IsLimit.fac h _ i)).trans (Equiv.apply_symm_apply _ _)

variable (hπ : ∀ m, Function.Bijective fun (x : X.obj m) i ↦ (π i).app m x)

include hπ

/-- Maps into a product agree when their components do. -/
theorem hom_ext_of_bijective {W : SSet.{u}} {f g : W ⟶ X} (h : ∀ i, f ≫ π i = g ≫ π i) :
    f = g :=
  hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun w ↦ (hπ m).1 (funext fun i ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (h i) m) w)

/-- Maps into the factors give one into the product. -/
theorem exists_hom_of_bijective {W : SSet.{u}} (f : ∀ i, W ⟶ A i) :
    ∃ g : W ⟶ X, ∀ i, g ≫ π i = f i := by
  choose g hg using fun m (w : W.obj m) ↦ (hπ m).2 fun i ↦ (f i).app m w
  refine ⟨{ app := fun m ↦ ↾(g m), naturality := fun m m' a ↦ ?_ }, fun i ↦ ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun w ↦ (hπ m').1 (funext fun i ↦ ?_)
    show (π i).app m' (g m' (W.map a w)) = (π i).app m' (X.map a (g m w))
    refine (congrFun (hg m' (W.map a w)) i).trans ((NatTrans.naturality_apply (f i) a w).trans ?_)
    exact (congrArg ((A i).map a) (congrFun (hg m w) i).symm).trans
      (NatTrans.naturality_apply (π i) a _).symm
  · exact hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun w ↦ congrFun (hg m w) i

/-- An edge of a product is an equivalence exactly when all its components are. -/
theorem isEquivalenceEdge_iff_of_bijective (e : X _⦋1⦌) :
    IsEquivalenceEdge_o (Edge.mk' e) ↔
      ∀ i, IsEquivalenceEdge_o (Edge.mk' ((π i).app _ e)) := by
  refine ⟨fun h i ↦ isEquivalenceEdge_mk'_app h _, fun h ↦ ?_⟩
  obtain ⟨f, hf⟩ := exists_hom_of_bijective hπ fun i ↦ Pi.π A i
  let g : X ⟶ ∏ᶜ A := Pi.lift π
  have hgf : g ≫ f = 𝟙 X := hom_ext_of_bijective hπ fun i ↦ by simp [g, hf]
  have hp : IsEquivalenceEdge_o (Edge.mk' (g.app _ e)) := isEquivalenceEdge_pi _ fun i ↦
    isEquivalenceEdge_of_edge_eq (e := Edge.mk' ((π i).app _ e))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Pi.lift_π π i) (op ⦋1⦌)) e).symm (h i)
  exact isEquivalenceEdge_of_edge_eq
    (ConcreteCategory.congr_hom (NatTrans.congr_app hgf (op ⦋1⦌)) e)
    (isEquivalenceEdge_mk'_app hp f)

/-- A vertex of a product is initial exactly when all its components are. -/
theorem isInitialVertex_iff_of_bijective (a : X _⦋0⦌) :
    IsInitialVertex_o a ↔ ∀ i, IsInitialVertex_o ((π i).app _ a) := by
  classical
  constructor
  · intro h i m φ hφ
    obtain ⟨ψ, hψ⟩ := exists_hom_of_bijective hπ
      (Function.update (fun j ↦ const ((π j).app _ a)) i φ :
        ∀ j, (∂Δ[m + 1] : SSet.{u}) ⟶ A j)
    obtain ⟨σ, hσ⟩ := h m ψ ((hπ _).1 (funext fun j ↦ by
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hψ j) (op ⦋0⦌))
        (boundaryVertexZero m)).trans ?_
      by_cases e : j = i
      · subst e; rw [Function.update_self]; exact hφ
      · rw [Function.update_of_ne e]; simp))
    refine ⟨σ ≫ π i, ?_⟩
    rw [← Category.assoc, hσ, hψ, Function.update_self]
  · intro h m φ hφ
    choose σ hσ using fun i ↦ h i m (φ ≫ π i) (congrArg ((π i).app _) hφ)
    obtain ⟨τ, hτ⟩ := exists_hom_of_bijective hπ σ
    exact ⟨τ, hom_ext_of_bijective hπ fun i ↦ by rw [Category.assoc, hτ, hσ]⟩

variable {K : SSet.{u}} {F : K ⟶ X}

/-- Cocones in a product are the families of cocones in the factors. -/
theorem coconeSpace_o.bijective_map_of_bijective (m : SimplexCategoryᵒᵖ) :
    Function.Bijective fun (s : (coconeSpace_o F).obj m) i ↦
      ((coconeSpace_o.map F (π i)).app m s : (coconeSpace_o (F ≫ π i)).obj m) := by
  refine ⟨fun s t e ↦ CoconeSimplex.ext ((hπ m).1 (funext fun i ↦ ?_))
    (hom_ext_of_bijective hπ fun i ↦ ?_), fun s ↦ ?_⟩
  · exact congrArg CoconeSimplex.apex (congrFun e i)
  · exact congrArg CoconeSimplex.hom (congrFun e i)
  obtain ⟨x, hx⟩ := (hπ m).2 fun i ↦ (s i).apex
  obtain ⟨h, hh⟩ := exists_hom_of_bijective hπ fun i ↦ (s i).hom
  refine ⟨⟨x, h, hom_ext_of_bijective hπ fun i ↦ ?_, hom_ext_of_bijective hπ fun i ↦ ?_⟩,
    funext fun i ↦ CoconeSimplex.ext (congrFun hx i) (hh i)⟩
  · rw [Category.assoc, hh, (s i).hom_zero, Category.assoc]
  · rw [Category.assoc, hh, (s i).hom_one, Category.assoc, yonedaEquiv_symm_comp]
    exact congrArg (fun a ↦ snd _ _ ≫ yonedaEquiv.symm a) (congrFun hx i).symm

/-- A cocone in a product is a colimit cocone exactly when all its components are. -/
theorem isColimitCocone_iff_of_bijective (η : (coconeSpace_o F) _⦋0⦌) :
    IsColimitCocone_o η ↔ ∀ i, IsColimitCocone_o ((coconeSpace_o.map F (π i)).app _ η) :=
  isInitialVertex_iff_of_bijective (π := fun i ↦ coconeSpace_o.map F (π i))
    (coconeSpace_o.bijective_map_of_bijective hπ) η

end SSet
