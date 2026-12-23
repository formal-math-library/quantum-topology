import Canon.Other.Proofs.HigherCategory.SegalSpace.NFold
import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.Product
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ProductColimits
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Product

/-!
# Segal spaces which are products up to weak equivalence

A square of Kan complexes which maps, corner by corner up to weak equivalence, onto the product of
a finite family of homotopy pullback squares is a homotopy pullback square. So a simplicial space
with Kan levels which is levelwise, up to weak equivalence, a finite product of Segal spaces is a
Segal space, and likewise in several variables.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

universe u

namespace Canon

variable {I : Type} [Finite I]

/-- A finite product of homotopy pullback squares is a homotopy pullback square, also up to weak
equivalences of its corners. -/
theorem isHomotopyPullback_of_family {W X Y Z : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex Y]
    [SSet.KanComplex Z] {W' X' Y' Z' : I → SSet.{u}} (hX' : ∀ i, SSet.KanComplex (X' i))
    (hY' : ∀ i, SSet.KanComplex (Y' i)) [∀ i, SSet.KanComplex (Z' i)] {f : X ⟶ Z} {g : Y ⟶ Z}
    {p : W ⟶ X} {q : W ⟶ Y} {w : p ≫ f = q ≫ g} {f' : ∀ i, X' i ⟶ Z' i} {g' : ∀ i, Y' i ⟶ Z' i}
    {p' : ∀ i, W' i ⟶ X' i} {q' : ∀ i, W' i ⟶ Y' i} {w' : ∀ i, p' i ≫ f' i = q' i ≫ g' i}
    (h : ∀ i, IsHomotopyPullback (p' i) (q' i) (w' i))
    {d : ∀ i, W ⟶ W' i} {a : ∀ i, X ⟶ X' i} {b : ∀ i, Y ⟶ Y' i} {c : ∀ i, Z ⟶ Z' i}
    (hd : IsWeakEquivalence (Pi.lift d)) (ha : IsWeakEquivalence (Pi.lift a))
    (hb : IsWeakEquivalence (Pi.lift b)) (hc : IsWeakEquivalence (Pi.lift c))
    (wp : ∀ i, p ≫ a i = d i ≫ p' i) (wq : ∀ i, q ≫ b i = d i ≫ q' i)
    (w₁ : ∀ i, f ≫ c i = a i ≫ f' i) (w₂ : ∀ i, g ≫ c i = b i ≫ g' i) :
    IsHomotopyPullback p q w := by
  have := kanComplex_pi hX'
  have := kanComplex_pi hY'
  have : SSet.KanComplex (∏ᶜ Z') := kanComplex_pi fun i ↦ inferInstance
  have wP : Limits.Pi.map p' ≫ Limits.Pi.map f' = Limits.Pi.map q' ≫ Limits.Pi.map g' :=
    Pi.hom_ext _ _ fun i ↦ by simp [w']
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (w' := wP) (Pi.hom_ext _ _ fun i ↦ by
    simp [wp])
    (Pi.hom_ext _ _ fun i ↦ by simp [wq]) (Pi.hom_ext _ _ fun i ↦ by simp [w₁])
    (Pi.hom_ext _ _ fun i ↦ by simp [w₂]) hd ha hb hc).2 ?_
  let π (i : I) : hofib (Limits.Pi.map f') (Limits.Pi.map g') ⟶ hofib (f' i) (g' i) :=
    hofibMap (a := Pi.π X' i) (b := Pi.π Y' i) (c := Pi.π Z' i) (Limits.Pi.map_π f' i)
      (Limits.Pi.map_π g' i)
  have hX := SSet.bijective_of_isLimit_fan (productIsProduct X')
  have hY := SSet.bijective_of_isLimit_fan (productIsProduct Y')
  have hπ : ∀ l, Function.Bijective
      fun (s : (hofib (Limits.Pi.map f') (Limits.Pi.map g')).obj l) i ↦ (π i).app l s := by
    intro l
    have hpath : ∀ s i, ((π i).app l s).path = s.path ≫ Pi.π Z' i :=
      fun s i ↦ hofibMap_path _ _ s
    refine ⟨fun s t e ↦ HomotopyFiberProductSimplex.ext
      ((hX l).1 (funext fun i ↦ congrArg HomotopyFiberProductSimplex.fst (congrFun e i)))
      ((hY l).1 (funext fun i ↦ congrArg HomotopyFiberProductSimplex.snd (congrFun e i)))
      (Pi.hom_ext _ _ fun i ↦ (hpath s i).symm.trans
        ((congrArg HomotopyFiberProductSimplex.path (congrFun e i)).trans (hpath t i))), fun t ↦ ?_⟩
    obtain ⟨x, hx⟩ := (hX l).2 fun i ↦ (t i).fst
    obtain ⟨y, hy⟩ := (hY l).2 fun i ↦ (t i).snd
    let γ : SSet.stdSimplex.obj l.unop ⊗ Δ[1] ⟶ ∏ᶜ Z' := Pi.lift fun i ↦ (t i).path
    refine ⟨⟨x, y, γ, Pi.hom_ext _ _ fun i ↦ ?_, Pi.hom_ext _ _ fun i ↦ ?_⟩, funext fun i ↦
      HomotopyFiberProductSimplex.ext (congrFun hx i) (congrFun hy i)
        ((hpath _ i).trans (Pi.lift_π _ i))⟩
    · rw [Category.assoc, show γ ≫ Pi.π Z' i = (t i).path from Pi.lift_π _ i]
      refine (t i).path_zero.trans ?_
      rw [SSet.yonedaEquiv_symm_comp, ← congrFun hx i]
      exact congrArg SSet.yonedaEquiv.symm
        (ConcreteCategory.congr_hom (NatTrans.congr_app (Limits.Pi.map_π f' i) l) x).symm
    · rw [Category.assoc, show γ ≫ Pi.π Z' i = (t i).path from Pi.lift_π _ i]
      refine (t i).path_one.trans ?_
      rw [SSet.yonedaEquiv_symm_comp, ← congrFun hy i]
      exact congrArg SSet.yonedaEquiv.symm
        (ConcreteCategory.congr_hom (NatTrans.congr_app (Limits.Pi.map_π g' i) l) y).symm
  have : IsIso (Pi.lift π) := by
    obtain ⟨r, hr⟩ := SSet.exists_hom_of_bijective hπ fun i ↦ Pi.π _ i
    exact ⟨r, SSet.hom_ext_of_bijective hπ fun i ↦ by rw [Category.assoc, hr i]; simp,
      Pi.hom_ext _ _ fun i ↦ by simpa using hr i⟩
  refine (IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso (Pi.lift π))).1 ?_
  refine Eq.mp (congrArg IsWeakEquivalence (Pi.hom_ext _ _ fun i ↦ ?_))
    (isWeakEquivalence_piMap (fun i ↦ homotopyFiberProduct.lift (p' i) (q' i) (w' i)) h)
  simp [π, homotopyFiberProduct.lift_hofibMap, homotopyFiberProduct.comp_lift]

/-- A simplicial space with Kan levels which is levelwise, up to weak equivalence, a finite product
of Segal spaces is a Segal space. -/
theorem SimplicialSpace.isSegalSpace_of_family {X : SimplicialSpace.{u}}
    (hX : ∀ a, SSet.KanComplex (X.obj a)) {Y : I → SimplicialSpace.{u}}
    (hY : ∀ i, (Y i).IsSegalSpace) (η : ∀ i, X ⟶ Y i)
    (hη : ∀ a, IsWeakEquivalence (Pi.lift fun i ↦ (η i).app a)) : X.IsSegalSpace := by
  refine ⟨hX, fun m l ↦ ?_⟩
  have := hX (op ⦋0⦌)
  have := hX (op ⦋m⦌)
  have := hX (op ⦋l⦌)
  have : ∀ i, SSet.KanComplex ((Y i).obj (op ⦋0⦌)) := fun i ↦ (hY i).isKan _
  exact isHomotopyPullback_of_family (fun i ↦ (hY i).isKan _) (fun i ↦ (hY i).isKan _)
    (fun i ↦ (hY i).segal m l) (hη _) (hη _) (hη _) (hη _) (fun i ↦ (η i).naturality _)
    (fun i ↦ (η i).naturality _) (fun i ↦ (η i).naturality _) (fun i ↦ (η i).naturality _)

/-- A multi-simplicial space with Kan levels which is levelwise, up to weak equivalence, a finite
product of `n`-uple Segal spaces is an `n`-uple Segal space. -/
theorem MultiSimplicialSpace.isNUpleSegalSpace_of_family {n : ℕ} {X : MultiSimplicialSpace.{u} n}
    (hX : ∀ k, SSet.KanComplex (X.obj k)) {Y : I → MultiSimplicialSpace.{u} n}
    (hY : ∀ i, (Y i).IsNUpleSegalSpace) (η : ∀ i, X ⟶ Y i)
    (hη : ∀ k, IsWeakEquivalence (Pi.lift fun i ↦ (η i).app k)) : X.IsNUpleSegalSpace :=
  ⟨hX, fun d k ↦ SimplicialSpace.isSegalSpace_of_family (fun _ ↦ hX _)
    (fun i ↦ (hY i).isSegal d k) (fun i ↦ Functor.whiskerLeft _ (η i)) fun _ ↦ hη _⟩

end Canon
