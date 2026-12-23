import Canon.Lemmas.InfinityCat.HoProduct
import Canon.Lemmas.InfinityCat.Operators.TensorRight

/-!
# Tensor products of families in the monoidal homotopy category

For maps `p` and `q` to the underlying infinity-category of a symmetric monoidal infinity-category
with tensor product `T` the functor that `(p, q) ≫ T` induces on homotopy categories is the tensor
product of those of `p` and `q`, naturally in both.

See more: Lurie, *Higher algebra*, Remark 2.1.2.20 and Section 2.0.

## Main results

* `SatakeTheory.nonempty_tensor_families_iso`: families with the same parameters.
* `SatakeTheory.nonempty_hoPair_tensor_iso`: families with two parameters.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.Operators
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace SatakeTheory

/-- A monoidal transformation commutes with the comparison of a tensor product, read through
isomorphisms of the objects. -/
theorem comparison_square {A B : Type*} [Category* A] [MonoidalCategory A] [Category* B]
    [MonoidalCategory B] {F G : A ⥤ B} [F.Monoidal] [G.Monoidal] (τ : F ⟶ G)
    [NatTrans.IsMonoidal τ] {p q r : A} (i : p ⊗ q ≅ r) {x x' y y' w w' : B}
    (a : F.obj p ≅ x) (a' : G.obj p ≅ x') (b : F.obj q ≅ y) (b' : G.obj q ≅ y')
    (c : F.obj r ≅ w) (c' : G.obj r ≅ w') {f : x ⟶ x'} {g : y ⟶ y'} {h : w ⟶ w'}
    (hf : τ.app p = a.hom ≫ f ≫ a'.inv) (hg : τ.app q = b.hom ≫ g ≫ b'.inv)
    (hh : τ.app r = c.hom ≫ h ≫ c'.inv) :
    (f ⊗ₘ g) ≫ ((a'.symm ⊗ᵢ b'.symm) ≪≫ Functor.Monoidal.μIso G p q ≪≫ G.mapIso i ≪≫ c').hom =
      ((a.symm ⊗ᵢ b.symm) ≪≫ Functor.Monoidal.μIso F p q ≪≫ F.mapIso i ≪≫ c).hom ≫ h := by
  have hμ := NatTrans.IsMonoidal.tensor (τ := τ) p q
  have hn := τ.naturality i.hom
  have h₁ : f ≫ a'.inv = a.inv ≫ τ.app p := by simp [hf]
  have h₂ : g ≫ b'.inv = b.inv ≫ τ.app q := by simp [hg]
  have h₃ : c.hom ≫ h = τ.app r ≫ c'.hom := by simp [hh]
  simp only [Iso.trans_hom, MonoidalCategory.tensorIso_hom, Iso.symm_hom, Functor.mapIso_hom,
    Functor.Monoidal.μIso_hom, Category.assoc, h₃, reassoc_of% hn, reassoc_of% hμ,
    tensorHom_comp_tensorHom_assoc, h₁, h₂]

variable {C : SymmetricMonoidalInfinityCategory.{u}}
  {T : underlyingSSet C ⊗ underlyingSSet C ⟶ underlyingSSet C} (hT : C.IsTensorProduct T)

include hT

/-- **The tensor product of two families** in the monoidal homotopy category. -/
theorem nonempty_tensor_families_iso {K : SSet.{u}} (p q : K ⟶ underlyingSSet C) :
    Nonempty ((mapHomotopyCategory ((truncation 2).map p) ⋙ underlyingToColours C).prod'
        (mapHomotopyCategory ((truncation 2).map q) ⋙ underlyingToColours C) ⋙ tensor _ ≅
      mapHomotopyCategory ((truncation 2).map (lift p q ≫ T)) ⋙ underlyingToColours C) := by
  obtain ⟨i⟩ := nonempty_diagramColour_tensor_iso (C := C) hT p q
  let Ψ (z : K _⦋0⦌) := colourFunctor (isOperatorCategory_homotopyIndex (pointwise C K))
    (isOperatorCategory_homotopyIndex C) (pointwiseEval C K z)
  have hP (z : K _⦋0⦌) (p : K ⟶ underlyingSSet C) :
      (Ψ z).obj (diagramColour p) = objColour (p.app _ z) :=
    pointwiseEval_colour_diagramColour p z
  refine ⟨HomotopyCategory.mkNatIso (fun z =>
    ((eqToIso (hP z p)).symm ⊗ᵢ (eqToIso (hP z q)).symm) ≪≫
      Functor.Monoidal.μIso (Ψ z) (diagramColour p) (diagramColour q) ≪≫
        (Ψ z).mapIso i ≪≫ eqToIso (hP z _)) fun z z' e => ?_⟩
  let e' : Edge (X := K) z z' := Edge.ofTruncated e
  exact comparison_square (evalTransport C e') i _ _ _ _ _ _
    (evalTransport_app_diagramColour e' p (hP z _) (hP z' _).symm)
    (evalTransport_app_diagramColour e' q (hP z _) (hP z' _).symm)
    (evalTransport_app_diagramColour e' _ (hP z _) (hP z' _).symm)

/-- **The tensor product of two families with different parameters.** -/
theorem nonempty_hoPair_tensor_iso {X Y : SSet.{u}} (p : X ⟶ underlyingSSet C)
    (q : Y ⟶ underlyingSSet C) :
    Nonempty ((mapHomotopyCategory ((truncation 2).map p) ⋙ underlyingToColours C).prod
        (mapHomotopyCategory ((truncation 2).map q) ⋙ underlyingToColours C) ⋙ tensor _ ≅
      hoPair X Y ⋙ mapHomotopyCategory ((truncation 2).map
        (lift (fst X Y ≫ p) (snd X Y ≫ q) ≫ T)) ⋙ underlyingToColours C) := by
  obtain ⟨i⟩ := nonempty_tensor_families_iso hT (fst X Y ≫ p) (snd X Y ≫ q)
  let U := underlyingToColours C
  let V := (mapHomotopyCategory ((truncation 2).map p) ⋙ U).prod
    (mapHomotopyCategory ((truncation 2).map q) ⋙ U)
  let J := (mapHomotopyCategory ((truncation 2).map (fst X Y))).prod'
    (mapHomotopyCategory ((truncation 2).map (snd X Y)))
  have h : (mapHomotopyCategory ((truncation 2).map (fst X Y ≫ p)) ⋙ U).prod'
      (mapHomotopyCategory ((truncation 2).map (snd X Y ≫ q)) ⋙ U) = J ⋙ V := by
    refine HomotopyCategory.functor_ext (fun _ => rfl) fun x y f => ?_
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hJ : hoPair X Y ⋙ J = 𝟭 _ := HomotopyCategory.BinaryProduct.inverse_comp_functor _ _
  have h' : hoPair X Y ⋙ J ⋙ V = V := by rw [← Functor.assoc, hJ, Functor.id_comp]
  rw [h] at i
  exact ⟨eqToIso (congrArg (· ⋙ tensor _) h'.symm) ≪≫ Functor.isoWhiskerLeft (hoPair X Y) i⟩

end SatakeTheory
