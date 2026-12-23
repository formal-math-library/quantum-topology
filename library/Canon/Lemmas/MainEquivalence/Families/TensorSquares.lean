import Canon.Lemmas.InfinityCat.Operators.OperatorMapComp
import Canon.Lemmas.InfinityCat.Operators.TensorOperations

/-!
# Products given by operations of a second category

A map of categories of operators is an equivalence on objects over `{*, 1}`.  Then operations of the
second category out of one object give morphisms `x ⊗ y ⟶ t` of the first.  They commute with maps
of these operations along squares of such maps.

See more: Lurie, *Higher algebra*, Section 2.1.1.

## Main results

* `InfinityCat.Operators.exists_tensor_of_operations`: the morphisms.
* `InfinityCat.Operators.tensor_eq_of_square`: they are natural.
-/

universe w

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace InfinityCat.Operators

section Monoidal

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
  [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory A'] [MonoidalCategory B']
  {S : A ⥤ A'} {S' : B ⥤ B'} {R : A ⥤ B} {R' : A' ⥤ B'} [S.Monoidal] [S'.Monoidal] [R.Monoidal]
  [R'.Monoidal] (θ : S ⋙ R' ≅ R ⋙ S') [NatTrans.IsMonoidal θ.hom]

/-- Morphisms out of tensor products along squares of monoidal functors. -/
theorem comp_eq_of_square [S'.Faithful] {x y t : A} {x' y' t' : B} {u : x ⊗ y ⟶ t}
    {u' : x' ⊗ y' ⟶ t'} {i : x' ⟶ R.obj x} {j : y' ⟶ R.obj y} {k : t' ⟶ R.obj t}
    (h : (μ S' x' y' ≫ S'.map u') ≫ S'.map k ≫ θ.inv.app t =
      (S'.map i ≫ θ.inv.app x ⊗ₘ S'.map j ≫ θ.inv.app y) ≫ μ R' _ _ ≫ R'.map (μ S x y ≫ S.map u)) :
    u' ≫ k = (i ⊗ₘ j) ≫ μ R x y ≫ R.map u := by
  have h₁ := NatTrans.IsMonoidal.tensor (τ := θ.inv) x y
  have h₂ := θ.inv.naturality u
  have h₃ := μ_natural S' i j
  simp only [Functor.comp_obj, Functor.comp_map, Functor.LaxMonoidal.comp_μ] at h₁ h₂
  refine S'.map_injective ((cancel_epi (μ S' x' y')).1 ((cancel_mono (θ.inv.app t)).1 ?_))
  refine Eq.trans (by simp) (h.trans ?_)
  simp only [← tensorHom_comp_tensorHom, Functor.map_comp, Category.assoc]
  have h₁' := congrArg ((S'.map i ⊗ₘ S'.map j) ≫ · ≫ R'.map (S.map u)) h₁
  simp only [Category.assoc] at h₁'
  rw [← h₁', ← h₂, reassoc_of% h₃]

end Monoidal

variable {E E' D D' : Type*} [Category* E] [Category* E'] [Category* D] [Category* D']
  {P : E ⥤ FinPtd.{w}} {P' : E' ⥤ FinPtd.{w}} {Q : D ⥤ FinPtd.{w}} {Q' : D' ⥤ FinPtd.{w}}
  (hP : IsOperatorCategory P) (hP' : IsOperatorCategory P') {S : OperatorMap P P'}
  {x y t : Colours hP} {a : E'} {p : a ⟶ (S.colour x).1} {q : a ⟶ (S.colour y).1}
  {m : a ⟶ (S.colour t).1} {H : Disjoint (selection p) (selection q)}

/-- **Operations of a second category** give morphisms out of tensor products. -/
theorem exists_tensor_of_operations [(colourFunctor hP hP' S).Full]
    (hc : IsUniversalArrow P' (combine hP' p q H))
    (hm : selection m = union (selection p) (selection q)) : ∃ u : x ⊗ y ⟶ t,
      combine hP' p q H ≫ (μ (colourFunctor hP hP' S) x y ≫ (colourFunctor hP hP' S).map u).1 =
        m := by
  let v : (colourFunctor hP hP' S).obj x ⊗ (colourFunctor hP hP' S).obj y ⟶
    (colourFunctor hP hP' S).obj t := desc hc m ((selection_combine hP' p q H).trans hm.symm)
  refine ⟨(colourFunctor hP hP' S).preimage
    ((Functor.Monoidal.μIso (colourFunctor hP hP' S) x y).inv ≫ v), ?_⟩
  rw [Functor.map_preimage]
  exact (congrArg (fun g => combine hP' p q H ≫ Subtype.val g)
    ((Functor.Monoidal.μIso (colourFunctor hP hP' S) x y).hom_inv_id_assoc v)).trans fac_desc

variable (hQ : IsOperatorCategory Q) (hQ' : IsOperatorCategory Q') {S' : OperatorMap Q Q'}
  {R : OperatorMap P Q} {R' : OperatorMap P' Q'}
  (θ : colourFunctor hP hP' S ⋙ colourFunctor hP' hQ' R' ≅
    colourFunctor hP hQ R ⋙ colourFunctor hQ hQ' S') [NatTrans.IsMonoidal θ.hom]
  {x' y' t' : Colours hQ} {a' : D'} {p' : a' ⟶ (S'.colour x').1} {q' : a' ⟶ (S'.colour y').1}
  {m' : a' ⟶ (S'.colour t').1} {H' : Disjoint (selection p') (selection q')}

/-- **Morphisms given by operations of a second category** commute with maps of these. -/
theorem tensor_eq_of_square [(colourFunctor hQ hQ' S').Faithful] {u : x ⊗ y ⟶ t}
    (hu : combine hP' p q H ≫
      (μ (colourFunctor hP hP' S) x y ≫ (colourFunctor hP hP' S).map u).1 = m)
    {u' : x' ⊗ y' ⟶ t'} (hu' : combine hQ' p' q' H' ≫
      (μ (colourFunctor hQ hQ' S') x' y' ≫ (colourFunctor hQ hQ' S').map u').1 = m')
    (hc : IsUniversalArrow Q' (combine hQ' p' q' H')) {g : a' ⟶ R'.functor.obj a}
    {i : x' ⟶ (colourFunctor hP hQ R).obj x} {j : y' ⟶ (colourFunctor hP hQ R).obj y}
    {k : t' ⟶ (colourFunctor hP hQ R).obj t}
    (hp : g ≫ R'.functor.map p = p' ≫ ((colourFunctor hQ hQ' S').map i ≫ θ.inv.app x).1)
    (hq : g ≫ R'.functor.map q = q' ≫ ((colourFunctor hQ hQ' S').map j ≫ θ.inv.app y).1)
    (hm : g ≫ R'.functor.map m = m' ≫ ((colourFunctor hQ hQ' S').map k ≫ θ.inv.app t).1) :
    u' ≫ k = (i ⊗ₘ j) ≫ μ (colourFunctor hP hQ R) x y ≫ (colourFunctor hP hQ R).map u :=
  comp_eq_of_square θ (tensor_eq_of_combine hQ' hc hu' (combine_map_tensor hP' hQ' R' hu) hp hq hm)

end InfinityCat.Operators
