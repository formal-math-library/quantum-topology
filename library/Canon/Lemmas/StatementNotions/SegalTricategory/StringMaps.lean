/-
Maps of strings of arrows in a tricategory.
-/
import Canon.Lemmas.Bicategory.PushTransformation
import Canon.Lemmas.StatementNotions.SegalTricategory.ArrowString

/-!
# Maps of strings of arrows in a tricategory

A map of strings takes the cells over one string to cells over the other. So a cell of the
tricategory that lies over one string with given arrows lies over all of them.

* `StatementNotions.SegalTricategory.ArrowString.Map`: maps of strings.
* `StatementNotions.SegalTricategory.ArrowString.Map.pentagon`,
  `StatementNotions.SegalTricategory.ArrowString.Map.middle`,
  `StatementNotions.SegalTricategory.ArrowString.Map.left`,
  `StatementNotions.SegalTricategory.ArrowString.Map.right`: the cells of a tricategory.
-/

universe w v u u₀

noncomputable section

open CategoryTheory Bicategory AlgebraicTricategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.SegalTricategory

variable {Obj : Type u₀} {Hom : Obj → Obj → Type u} [∀ a b, Bicategory.{w, v} (Hom a b)]
  {comp : ∀ a b c : Obj, Hom a b × Hom b c ⥤ᵖ Hom a c}
  {id : ∀ a : Obj, LocallyDiscrete (Discrete PUnit.{1}) ⥤ᵖ Hom a a}

/-- The comparison of a composite of ends with its image. -/
def foldIso {a b c : Obj} {f f' : Hom a b} {g g' : Hom b c} {h h' : Hom a c}
    {χ : compObj comp f g ⟶ h} {χ' : compObj comp f' g' ⟶ h'} {p : f ⟶ f'} {q : g ⟶ g'} {r : h ⟶ h'}
    (X : compHom comp p q ≫ χ' ≅ χ ≫ r) {A : Hom a b} {B : Hom b c} {x : A ⟶ f} {x' : A ⟶ f'}
    {y : B ⟶ g} {y' : B ⟶ g'} (i : x ≫ p ≅ x') (j : y ≫ q ≅ y') :
    (compHom comp x y ≫ χ) ≫ r ≅ compHom comp x' y' ≫ χ' :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ X.symm ≪≫ tensorTri χ' i j

/-- The image of the triangle of a composite. -/
theorem tensorTri_isPush {a b c : Obj} {f f' : Hom a b} {g g' : Hom b c} {h h' : Hom a c}
    {χ : compObj comp f g ⟶ h} {χ' : compObj comp f' g' ⟶ h'} {p : f ⟶ f'} {q : g ⟶ g'} {r : h ⟶ h'}
    (X : compHom comp p q ≫ χ' ≅ χ ≫ r) {A A' : Hom a b} {B B' : Hom b c} {x : A ⟶ f} {x' : A ⟶ f'}
    {y : B ⟶ g} {y' : B ⟶ g'} {x₁ : A' ⟶ f} {x₁' : A' ⟶ f'} {y₁ : B' ⟶ g} {y₁' : B' ⟶ g'}
    {i : x ≫ p ≅ x'} {j : y ≫ q ≅ y'} {i₁ : x₁ ≫ p ≅ x₁'} {j₁ : y₁ ≫ q ≅ y₁'}
    {u : A ⟶ A'} {v : B ⟶ B'} {n : u ≫ x₁ ≅ x} {n' : u ≫ x₁' ≅ x'} {m : v ≫ y₁ ≅ y}
    {m' : v ≫ y₁' ≅ y'} (hn : IsPush p n n' i i₁) (hm : IsPush q m m' j j₁) :
    IsPush r (tensorTri χ n m) (tensorTri χ' n' m') (foldIso X i j) (foldIso X i₁ j₁) :=
  (comp a b c).mapTri_isPush (o := (f, g)) (o' := (f', g')) (k := (p ×ₘ q)) X (x := (x ×ₘ y))
    (x' := (x' ×ₘ y')) (y := (x₁ ×ₘ y₁)) (y' := (x₁' ×ₘ y₁')) (u := (u ×ₘ v)) (i := Iso.prod i j)
    (j := Iso.prod i₁ j₁) (n := Iso.prod n m) (n' := Iso.prod n' m') (Prod.ext hn hm)

section Associator

variable (associator : ∀ a b c d : Obj,
    Bicategory.Equivalence (assocSource comp a b c d) (assocTarget comp a b c d))
  {a b c d : Obj} {f₀₁ g₀₁ : Hom a b} {f₁₂ g₁₂ : Hom b c} {f₂₃ g₂₃ : Hom c d} {f₀₂ g₀₂ : Hom a c}
  {f₁₃ g₁₃ : Hom b d} {f₀₃ g₀₃ : Hom a d}
  {χ₀₁₂ : compObj comp f₀₁ f₁₂ ⟶ f₀₂} {χ₀₂₃ : compObj comp f₀₂ f₂₃ ⟶ f₀₃}
  {χ₁₂₃ : compObj comp f₁₂ f₂₃ ⟶ f₁₃} {χ₀₁₃ : compObj comp f₀₁ f₁₃ ⟶ f₀₃}
  {ξ₀₁₂ : compObj comp g₀₁ g₁₂ ⟶ g₀₂} {ξ₀₂₃ : compObj comp g₀₂ g₂₃ ⟶ g₀₃}
  {ξ₁₂₃ : compObj comp g₁₂ g₂₃ ⟶ g₁₃} {ξ₀₁₃ : compObj comp g₀₁ g₁₃ ⟶ g₀₃}
  (ω : assocApp associator f₀₁ f₁₂ f₂₃ ≫ compHom comp (𝟙 f₀₁) χ₁₂₃ ≫ χ₀₁₃ ≅
    compHom comp χ₀₁₂ (𝟙 f₂₃) ≫ χ₀₂₃)
  (ω' : assocApp associator g₀₁ g₁₂ g₂₃ ≫ compHom comp (𝟙 g₀₁) ξ₁₂₃ ≫ ξ₀₁₃ ≅
    compHom comp ξ₀₁₂ (𝟙 g₂₃) ≫ ξ₀₂₃)
  {p₀₁ : f₀₁ ⟶ g₀₁} {p₁₂ : f₁₂ ⟶ g₁₂} {p₂₃ : f₂₃ ⟶ g₂₃} {p₀₂ : f₀₂ ⟶ g₀₂} {p₁₃ : f₁₃ ⟶ g₁₃}
  {p₀₃ : f₀₃ ⟶ g₀₃} (X₀₁₂ : compHom comp p₀₁ p₁₂ ≫ ξ₀₁₂ ≅ χ₀₁₂ ≫ p₀₂)
  (X₀₂₃ : compHom comp p₀₂ p₂₃ ≫ ξ₀₂₃ ≅ χ₀₂₃ ≫ p₀₃)
  (X₁₂₃ : compHom comp p₁₂ p₂₃ ≫ ξ₁₂₃ ≅ χ₁₂₃ ≫ p₁₃)
  (X₀₁₃ : compHom comp p₀₁ p₁₃ ≫ ξ₀₁₃ ≅ χ₀₁₃ ≫ p₀₃)

/-- The image of the triangle of the associator. -/
theorem assocTri_isPush
    (h : compHom comp (compHom comp p₀₁ p₁₂) p₂₃ ◁ ω'.hom ≫
        (pasteNat (compNat comp X₀₁₂ (idNat p₂₃)) X₀₂₃).hom =
      (pasteNat (assocNat associator p₀₁ p₁₂ p₂₃)
        (pasteNat (compNat comp (idNat p₀₁) X₁₂₃) X₀₁₃)).hom ≫ ω.hom ▷ p₀₃)
    {A : Hom a b} {B : Hom b c} {C : Hom c d} {x : A ⟶ f₀₁} {y : B ⟶ f₁₂} {z : C ⟶ f₂₃}
    {x' : A ⟶ g₀₁} {y' : B ⟶ g₁₂} {z' : C ⟶ g₂₃} (i : x ≫ p₀₁ ≅ x') (j : y ≫ p₁₂ ≅ y')
    (k : z ≫ p₂₃ ≅ z') :
    IsPush p₀₃ (assocTri associator ω x y z) (assocTri associator ω' x' y' z')
      (foldIso X₀₂₃ (foldIso X₀₁₂ i j) k) (foldIso X₀₁₃ i (foldIso X₁₂₃ j k)) := by
  refine IsPush.conj (Pseudofunctor.StrongTrans.appTri_isPush (associator a b c d).hom
    (o := ((f₀₁, f₁₂), f₂₃)) (o' := ((g₀₁, g₁₂), g₂₃)) (k := (p₀₁ ×ₘ p₁₂) ×ₘ p₂₃)
    (a := ((A, B), C)) ω ω' (pasteNat (compNat comp X₀₁₂ (idNat p₂₃)) X₀₂₃)
    (pasteNat (compNat comp (idNat p₀₁) X₁₂₃) X₀₁₃) h (x := (x ×ₘ y) ×ₘ z)
    (x' := (x' ×ₘ y') ×ₘ z') (Iso.prod (Iso.prod i j) k)) (Eq.symm ?_) (Eq.symm ?_)
  · refine Eq.trans ?_ (congrArg (fun t => Iso.hom t ≫
      (tensorTri ξ₀₂₃ (Iso.refl (compHom comp x' y' ≫ ξ₀₁₂)) (ρ_ z')).hom)
      (Pseudofunctor.pushIso_comp (prodMap (comp a b c) (Pseudofunctor.id (Hom c d))) (comp a c d)
        (a := ((A, B), C)) (o := ((f₀₁, f₁₂), f₂₃)) (o' := ((g₀₁, g₁₂), g₂₃))
        (k := (p₀₁ ×ₘ p₁₂) ×ₘ p₂₃) (pasteNat (compNat comp X₀₁₂ (idNat p₂₃)) X₀₂₃)
        (x := (x ×ₘ y) ×ₘ z) (x' := (x' ×ₘ y') ×ₘ z') (Iso.prod (Iso.prod i j) k)).symm)
    refine Pseudofunctor.mapTri_pushIso (comp a c d) (o := (compObj comp f₀₁ f₁₂, f₂₃))
      (o' := (compObj comp g₀₁ g₁₂, g₂₃)) (a := (compObj comp A B, C)) (b := (f₀₂, f₂₃))
      (b' := (g₀₂, g₂₃)) (k := compHom comp p₀₁ p₁₂ ×ₘ p₂₃)
      (c := χ₀₁₂ ×ₘ 𝟙 f₂₃) (c' := ξ₀₁₂ ×ₘ 𝟙 g₂₃) (l := p₀₂ ×ₘ p₂₃) (Iso.prod X₀₁₂ (idNat p₂₃))
      X₀₂₃ (x := compHom comp x y ×ₘ z) (x' := compHom comp x' y' ×ₘ z') _
      (Iso.prod (Iso.refl (compHom comp x y ≫ χ₀₁₂)) (ρ_ z))
      (Iso.prod (Iso.refl (compHom comp x' y' ≫ ξ₀₁₂)) (ρ_ z'))
      (Iso.prod (foldIso X₀₁₂ i j) k) (Prod.ext ?_ ?_)
    · change 𝟙 _ ▷ p₀₂ ≫ (foldIso X₀₁₂ i j).hom = (α_ _ _ _).hom ≫ compHom comp x y ◁ X₀₁₂.inv ≫
        (α_ _ _ _).inv ≫ ((compTensorator comp x p₀₁ y p₁₂).hom ≫ (compHomIso comp i j).hom) ▷
          ξ₀₁₂ ≫ 𝟙 _
      rw [id_whiskerRight, Category.id_comp, Category.comp_id]
      rfl
    · change (ρ_ z).hom ▷ p₂₃ ≫ k.hom = (α_ z (𝟙 _) p₂₃).hom ≫ z ◁ (idNat p₂₃).inv ≫
        (α_ z p₂₃ (𝟙 _)).inv ≫ (𝟙 _ ≫ k.hom) ▷ 𝟙 _ ≫ (ρ_ z').hom
      simp [idNat]
  · refine Eq.trans ?_ (congrArg (fun t => Iso.hom t ≫
      (tensorTri ξ₀₁₃ (ρ_ x') (Iso.refl (compHom comp y' z' ≫ ξ₁₂₃))).hom)
      ((Pseudofunctor.pushIso_comp (prodAssoc (Hom a b) (Hom b c) (Hom c d))
        ((prodMap (Pseudofunctor.id (Hom a b)) (comp b c d)).comp (comp a b d))
        (a := ((A, B), C)) (o := ((f₀₁, f₁₂), f₂₃)) (o' := ((g₀₁, g₁₂), g₂₃))
        (k := (p₀₁ ×ₘ p₁₂) ×ₘ p₂₃) (pasteNat (compNat comp (idNat p₀₁) X₁₂₃) X₀₁₃)
        (x := (x ×ₘ y) ×ₘ z) (x' := (x' ×ₘ y') ×ₘ z') (Iso.prod (Iso.prod i j) k)).trans
      (Pseudofunctor.pushIso_comp (prodMap (Pseudofunctor.id (Hom a b)) (comp b c d)) (comp a b d)
        (a := (A, (B, C))) (o := (f₀₁, (f₁₂, f₂₃))) (o' := (g₀₁, (g₁₂, g₂₃)))
        (k := p₀₁ ×ₘ (p₁₂ ×ₘ p₂₃)) (pasteNat (compNat comp (idNat p₀₁) X₁₂₃) X₀₁₃)
        (x := x ×ₘ (y ×ₘ z)) (x' := x' ×ₘ (y' ×ₘ z')) _)).symm)
    refine Pseudofunctor.mapTri_pushIso (comp a b d) (o := (f₀₁, compObj comp f₁₂ f₂₃))
      (o' := (g₀₁, compObj comp g₁₂ g₂₃)) (a := (A, compObj comp B C)) (b := (f₀₁, f₁₃))
      (b' := (g₀₁, g₁₃)) (k := p₀₁ ×ₘ compHom comp p₁₂ p₂₃)
      (c := 𝟙 f₀₁ ×ₘ χ₁₂₃) (c' := 𝟙 g₀₁ ×ₘ ξ₁₂₃) (l := p₀₁ ×ₘ p₁₃) (Iso.prod (idNat p₀₁) X₁₂₃)
      X₀₁₃ (x := x ×ₘ compHom comp y z) (x' := x' ×ₘ compHom comp y' z') _
      (Iso.prod (ρ_ x) (Iso.refl (compHom comp y z ≫ χ₁₂₃)))
      (Iso.prod (ρ_ x') (Iso.refl (compHom comp y' z' ≫ ξ₁₂₃)))
      (Iso.prod i (foldIso X₁₂₃ j k)) (Prod.ext ?_ ?_)
    · change (ρ_ x).hom ▷ p₀₁ ≫ i.hom = (α_ x (𝟙 _) p₀₁).hom ≫ x ◁ (idNat p₀₁).inv ≫
        (α_ x p₀₁ (𝟙 _)).inv ≫ (𝟙 _ ≫ 𝟙 _ ≫ i.hom) ▷ 𝟙 _ ≫ (ρ_ x').hom
      simp [idNat]
    · change 𝟙 _ ▷ p₁₃ ≫ (foldIso X₁₂₃ j k).hom = (α_ _ _ _).hom ≫ compHom comp y z ◁ X₁₂₃.inv ≫
        (α_ _ _ _).inv ≫ ((compTensorator comp y p₁₂ z p₂₃).hom ≫
          (compHomIso comp (Iso.refl _ ≪≫ j) (Iso.refl _ ≪≫ k)).hom) ▷ ξ₁₂₃ ≫ 𝟙 _
      rw [id_whiskerRight, Category.id_comp, Category.comp_id, Iso.refl_trans, Iso.refl_trans]
      rfl

end Associator

/-- The comparison of the end of an identity with its image. -/
def unitIso {a : Obj} {i i' : Hom a a} {ι : idObj id a ⟶ i} {ι' : idObj id a ⟶ i'} {p : i ⟶ i'}
    (Y : idHom id a ≫ ι' ≅ ι ≫ p) : ι ≫ p ≅ ι' :=
  Y.symm ≪≫ unitTri ι'

section Unitors

variable (leftUnitor : ∀ a b : Obj,
    Bicategory.Equivalence (idComp comp id a b) (Pseudofunctor.id (Hom a b)))
  (rightUnitor : ∀ a b : Obj,
    Bicategory.Equivalence (compId comp id a b) (Pseudofunctor.id (Hom a b)))

/-- The end of an identity and its image along a square. -/
theorem unitTri_unitIso {a : Obj} {i i' : Hom a a} {ι : idObj id a ⟶ i} {ι' : idObj id a ⟶ i'}
    {q : i ⟶ i'} (Y : idHom id a ≫ ι' ≅ ι ≫ q) (t : 𝟙 pt ≫ 𝟙 pt ⟶ 𝟙 pt) :
    (unitTri ι).hom ▷ q ≫ (unitIso Y).hom = (α_ _ _ _).hom ≫ idHom id a ◁ Y.inv ≫
      (α_ _ _ _).inv ≫ (((id a).mapComp (𝟙 pt) (𝟙 pt)).inv ≫ (id a).map₂ t) ▷ ι' ≫
        (unitTri ι').hom := by
  obtain rfl : t = (λ_ (𝟙 pt)).hom := Subsingleton.elim _ _
  rw [(id a).map₂_left_unitor, Iso.inv_hom_id_assoc]
  trans (α_ _ _ _).hom ≫ (((id a).mapId pt).hom ▷ (ι ≫ q) ≫ 𝟙 _ ◁ Y.inv) ≫ (λ_ _).hom ≫
    (unitTri ι').hom
  · simp [unitTri, unitIso]
  · rw [← whisker_exchange]
    simp

/-- The end of a 1-cell and its image along the square of a 1-cell. -/
theorem rightUnitor_idNat {a b : Obj} {A f f' : Hom a b} {x : A ⟶ f} {x' : A ⟶ f'} {p : f ⟶ f'}
    (j : x ≫ p ≅ x') {t : x ≫ p ⟶ x'} (ht : t = j.hom) :
    (ρ_ x).hom ▷ p ≫ j.hom = (α_ _ _ _).hom ≫ x ◁ (idNat p).inv ≫ (α_ _ _ _).inv ≫ t ▷ 𝟙 _ ≫
      (ρ_ x').hom := by
  simp [idNat, ht]

/-- The image of the triangle of the left unitor. -/
theorem leftTri_isPush {a b : Obj} {i i' : Hom a a} {f f' : Hom a b} {ι : idObj id a ⟶ i}
    {ι' : idObj id a ⟶ i'} {χ : compObj comp i f ⟶ f} {χ' : compObj comp i' f' ⟶ f'}
    (γ : compHom comp ι (𝟙 f) ≫ χ ≅ lApp leftUnitor f)
    (γ' : compHom comp ι' (𝟙 f') ≫ χ' ≅ lApp leftUnitor f') {q : i ⟶ i'} {p : f ⟶ f'}
    (X : compHom comp q p ≫ χ' ≅ χ ≫ p) (Y : idHom id a ≫ ι' ≅ ι ≫ q)
    (h : compHom comp (idHom id a) p ◁ γ'.hom ≫ (lNat leftUnitor p).hom =
      (pasteNat (compNat comp Y (idNat p)) X).hom ≫ γ.hom ▷ p) {A : Hom a b} {x : A ⟶ f}
    {x' : A ⟶ f'} (j : x ≫ p ≅ x') :
    IsPush p (leftTri leftUnitor γ x) (leftTri leftUnitor γ' x') (foldIso X (unitIso Y) j) j := by
  refine IsPush.conj (Pseudofunctor.StrongTrans.appTri_isPush (leftUnitor a b).hom (o := f)
    (o' := f') (k := p) (r := p) (a := A) (ρ_ _ ≪≫ γ.symm) (ρ_ _ ≪≫ γ'.symm)
    (pasteNat (compNat comp Y (idNat p)) X) (idNat p) ?_ (x := x) (x' := x') j) ?_ ?_
  · change compHom comp (idHom id a) p ◁ ((ρ_ _).hom ≫ γ'.inv) ≫
      (pasteNat (compNat comp Y (idNat p)) X).hom = ((α_ _ _ _).inv ≫
        (lNat leftUnitor p).hom ▷ 𝟙 _ ≫ (α_ _ _ _).hom ≫ lApp leftUnitor f ◁ ((ρ_ p).hom ≫
          (λ_ p).inv) ≫ (α_ _ _ _).inv) ≫ ((ρ_ _).hom ≫ γ.inv) ▷ p
    have h' : (pasteNat (compNat comp Y (idNat p)) X).hom = compHom comp (idHom id a) p ◁ γ'.hom ≫
        (lNat leftUnitor p).hom ≫ γ.inv ▷ p := by
      rw [reassoc_of% h, hom_inv_whiskerRight, Category.comp_id]
    rw [h']
    simp
  · refine Eq.symm <| Eq.trans ?_ (congrArg (fun t => Iso.hom t ≫
        (tensorTri χ' (unitTri ι') (ρ_ x')).hom)
      ((Pseudofunctor.pushIso_comp (Bicategory.Prod.sectR pt (Hom a b)).toPseudofunctor
        ((prodMap (id a) (Pseudofunctor.id (Hom a b))).comp (comp a a b)) (a := A) (o := f)
        (o' := f') (k := p) (pasteNat (compNat comp Y (idNat p)) X) (x := x) (x' := x') j).trans
      (Pseudofunctor.pushIso_comp (prodMap (id a) (Pseudofunctor.id (Hom a b))) (comp a a b)
        (a := (pt, A)) (o := (pt, f)) (o' := (pt, f')) (k := 𝟙 pt ×ₘ p)
        (pasteNat (compNat comp Y (idNat p)) X) (x := 𝟙 pt ×ₘ x) (x' := 𝟙 pt ×ₘ x') _)).symm)
    exact Pseudofunctor.mapTri_pushIso (comp a a b) (o := (idObj id a, f)) (o' := (idObj id a, f'))
      (a := (idObj id a, A)) (b := (i, f)) (b' := (i', f')) (k := idHom id a ×ₘ p) (c := ι ×ₘ 𝟙 f)
      (c' := ι' ×ₘ 𝟙 f') (l := q ×ₘ p) (Iso.prod Y (idNat p)) X (x := idHom id a ×ₘ x)
      (x' := idHom id a ×ₘ x') _ (Iso.prod (unitTri ι) (ρ_ x)) (Iso.prod (unitTri ι') (ρ_ x'))
      (Iso.prod (unitIso Y) j) (Prod.ext (unitTri_unitIso Y _)
        (rightUnitor_idNat j ((Category.id_comp _).trans (Category.id_comp _))))
  · change ((α_ _ _ _).hom ≫ x ◁ (idNat p).inv ≫ (α_ _ _ _).inv ≫ (𝟙 _ ≫ j.hom) ▷ 𝟙 _) ≫
      (ρ_ x').hom = (ρ_ x).hom ▷ p ≫ j.hom
    simp [idNat]

/-- The image of the triangle of the right unitor. -/
theorem rightTri_isPush {a b : Obj} {i i' : Hom b b} {f f' : Hom a b} {ι : idObj id b ⟶ i}
    {ι' : idObj id b ⟶ i'} {χ : compObj comp f i ⟶ f} {χ' : compObj comp f' i' ⟶ f'}
    (δ : compHom comp (𝟙 f) ι ≫ χ ≅ rApp rightUnitor f)
    (δ' : compHom comp (𝟙 f') ι' ≫ χ' ≅ rApp rightUnitor f') {q : i ⟶ i'} {p : f ⟶ f'}
    (X : compHom comp p q ≫ χ' ≅ χ ≫ p) (Y : idHom id b ≫ ι' ≅ ι ≫ q)
    (h : compHom comp p (idHom id b) ◁ δ'.hom ≫ (rNat rightUnitor p).hom =
      (pasteNat (compNat comp (idNat p) Y) X).hom ≫ δ.hom ▷ p) {A : Hom a b} {x : A ⟶ f}
    {x' : A ⟶ f'} (j : x ≫ p ≅ x') :
    IsPush p (rightTri rightUnitor δ x) (rightTri rightUnitor δ' x') (foldIso X j (unitIso Y))
      j := by
  refine IsPush.conj (Pseudofunctor.StrongTrans.appTri_isPush (rightUnitor a b).hom (o := f)
    (o' := f') (k := p) (r := p) (a := A) (ρ_ _ ≪≫ δ.symm) (ρ_ _ ≪≫ δ'.symm)
    (pasteNat (compNat comp (idNat p) Y) X) (idNat p) ?_ (x := x) (x' := x') j) ?_ ?_
  · change compHom comp p (idHom id b) ◁ ((ρ_ _).hom ≫ δ'.inv) ≫
      (pasteNat (compNat comp (idNat p) Y) X).hom = ((α_ _ _ _).inv ≫
        (rNat rightUnitor p).hom ▷ 𝟙 _ ≫ (α_ _ _ _).hom ≫ rApp rightUnitor f ◁ ((ρ_ p).hom ≫
          (λ_ p).inv) ≫ (α_ _ _ _).inv) ≫ ((ρ_ _).hom ≫ δ.inv) ▷ p
    have h' : (pasteNat (compNat comp (idNat p) Y) X).hom = compHom comp p (idHom id b) ◁ δ'.hom ≫
        (rNat rightUnitor p).hom ≫ δ.inv ▷ p := by
      rw [reassoc_of% h, hom_inv_whiskerRight, Category.comp_id]
    rw [h']
    simp
  · refine Eq.symm <| Eq.trans ?_ (congrArg (fun t => Iso.hom t ≫
        (tensorTri χ' (ρ_ x') (unitTri ι')).hom)
      ((Pseudofunctor.pushIso_comp (Bicategory.Prod.sectL (Hom a b) pt).toPseudofunctor
        ((prodMap (Pseudofunctor.id (Hom a b)) (id b)).comp (comp a b b)) (a := A) (o := f)
        (o' := f') (k := p) (pasteNat (compNat comp (idNat p) Y) X) (x := x) (x' := x') j).trans
      (Pseudofunctor.pushIso_comp (prodMap (Pseudofunctor.id (Hom a b)) (id b)) (comp a b b)
        (a := (A, pt)) (o := (f, pt)) (o' := (f', pt)) (k := p ×ₘ 𝟙 pt)
        (pasteNat (compNat comp (idNat p) Y) X) (x := x ×ₘ 𝟙 pt) (x' := x' ×ₘ 𝟙 pt) _)).symm)
    exact Pseudofunctor.mapTri_pushIso (comp a b b) (o := (f, idObj id b)) (o' := (f', idObj id b))
      (a := (A, idObj id b)) (b := (f, i)) (b' := (f', i')) (k := p ×ₘ idHom id b) (c := 𝟙 f ×ₘ ι)
      (c' := 𝟙 f' ×ₘ ι') (l := p ×ₘ q) (Iso.prod (idNat p) Y) X (x := x ×ₘ idHom id b)
      (x' := x' ×ₘ idHom id b) _ (Iso.prod (ρ_ x) (unitTri ι)) (Iso.prod (ρ_ x') (unitTri ι'))
      (Iso.prod j (unitIso Y)) (Prod.ext (rightUnitor_idNat j
        ((Category.id_comp _).trans (Category.id_comp _))) (unitTri_unitIso Y _))
  · change ((α_ _ _ _).hom ≫ x ◁ (idNat p).inv ≫ (α_ _ _ _).inv ≫ (𝟙 _ ≫ j.hom) ▷ 𝟙 _) ≫
      (ρ_ x').hom = (ρ_ x).hom ▷ p ≫ j.hom
    simp [idNat]

end Unitors

namespace ArrowString

variable {associator : ∀ a b c d : Obj,
    Bicategory.Equivalence (assocSource comp a b c d) (assocTarget comp a b c d)}
  {leftUnitor : ∀ a b : Obj,
    Bicategory.Equivalence (idComp comp id a b) (Pseudofunctor.id (Hom a b))}
  {rightUnitor : ∀ a b : Obj,
    Bicategory.Equivalence (compId comp id a b) (Pseudofunctor.id (Hom a b))}
  {n : ℕ} {v : Fin (n + 1) → Obj}

/-- A map of strings of arrows. -/
structure Map (S S' : ArrowString associator leftUnitor rightUnitor v) where
  /-- Its 2-morphisms. -/
  app {i j : Fin (n + 1)} (ij : i ≤ j) : S.arr i j ij ⟶ S'.arr i j ij
  /-- Its comparisons of composites. -/
  χ {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    compHom comp (app ij) (app jk) ≫ S'.χ ij jk ≅ S.χ ij jk ≫ app (ij.trans jk)
  /-- Its comparisons of identities. -/
  ι (i : Fin (n + 1)) : idHom id (v i) ≫ S'.ι i ≅ S.ι i ≫ app le_rfl
  ω_comm {i j k l : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l) :
    compHom comp (compHom comp (app ij) (app jk)) (app kl) ◁ (S'.ω ij jk kl).hom ≫
        (pasteNat (compNat comp (χ ij jk) (idNat (app kl))) (χ (ij.trans jk) kl)).hom =
      (pasteNat (assocNat associator (app ij) (app jk) (app kl))
        (pasteNat (compNat comp (idNat (app ij)) (χ jk kl)) (χ ij (jk.trans kl)))).hom ≫
        (S.ω ij jk kl).hom ▷ app (ij.trans (jk.trans kl))
  γ_comm {i j : Fin (n + 1)} (ij : i ≤ j) :
    compHom comp (idHom id (v i)) (app ij) ◁ (S'.γ ij).hom ≫ (lNat leftUnitor (app ij)).hom =
      (pasteNat (compNat comp (ι i) (idNat (app ij))) (χ le_rfl ij)).hom ≫ (S.γ ij).hom ▷ app ij
  δ_comm {i j : Fin (n + 1)} (ij : i ≤ j) :
    compHom comp (app ij) (idHom id (v j)) ◁ (S'.δ ij).hom ≫ (rNat rightUnitor (app ij)).hom =
      (pasteNat (compNat comp (idNat (app ij)) (ι j)) (χ ij le_rfl)).hom ≫ (S.δ ij).hom ▷ app ij

namespace Map

variable {S S' : ArrowString associator leftUnitor rightUnitor v} (M : Map S S')
  {i j k l m : Fin (n + 1)} {ij : i ≤ j} {jk : j ≤ k} {kl : k ≤ l} {lm : l ≤ m}
  {A : Hom (v i) (v j)} {B : Hom (v j) (v k)} {C : Hom (v k) (v l)} {D : Hom (v l) (v m)}
  {x : A ⟶ S.arr i j ij} {y : B ⟶ S.arr j k jk} {z : C ⟶ S.arr k l kl} {w : D ⟶ S.arr l m lm}
  {x' : A ⟶ S'.arr i j ij} {y' : B ⟶ S'.arr j k jk} {z' : C ⟶ S'.arr k l kl}
  {w' : D ⟶ S'.arr l m lm} (ix : x ≫ M.app ij ≅ x') (iy : y ≫ M.app jk ≅ y')
  (iz : z ≫ M.app kl ≅ z') (iw : w ≫ M.app lm ≅ w')

/-- The triangles of the associator. -/
theorem assoc_isPush : IsPush (M.app (ij.trans (jk.trans kl))) (S.assoc ij jk kl x y z)
    (S'.assoc ij jk kl x' y' z') (foldIso (M.χ (ij.trans jk) kl) (foldIso (M.χ ij jk) ix iy) iz)
    (foldIso (M.χ ij (jk.trans kl)) ix (foldIso (M.χ jk kl) iy iz)) :=
  assocTri_isPush associator _ _ _ _ _ _ (M.ω_comm ij jk kl) ix iy iz

include ix iy iz iw in
/-- Pentagons of strings. -/
theorem pentagon {t : compHom comp (assocApp associator A B C) (𝟙 D) ≫
      assocApp associator A (compObj comp B C) D ≫ compHom comp (𝟙 A) (assocApp associator B C D) ⟶
        assocApp associator (compObj comp A B) C D ≫ assocApp associator A B (compObj comp C D)}
    (h : TriangleComm (S.leftPath ij jk kl lm x y z w) (S.rightPath ij jk kl lm x y z w) t) :
    TriangleComm (S'.leftPath ij jk kl lm x' y' z' w') (S'.rightPath ij jk kl lm x' y' z' w') t :=
  IsPush.triangleComm
    ((tensorTri_isPush (M.χ (ij.trans (jk.trans kl)) lm) (M.assoc_isPush ix iy iz)
        (IsPush.refl iw)).comp
      ((M.assoc_isPush ix (foldIso (M.χ jk kl) iy iz) iw).comp
        (tensorTri_isPush (M.χ ij (jk.trans (kl.trans lm))) (IsPush.refl ix)
          (M.assoc_isPush iy iz iw))))
    ((M.assoc_isPush (foldIso (M.χ ij jk) ix iy) iz iw).comp
      (M.assoc_isPush ix iy (foldIso (M.χ kl lm) iz iw))) h

/-- The triangles of the left unitor. -/
theorem left_isPush : IsPush (M.app ij) (leftTri leftUnitor (S.γ ij) x)
    (leftTri leftUnitor (S'.γ ij) x') (foldIso (M.χ le_rfl ij) (unitIso (M.ι i)) ix) ix :=
  leftTri_isPush leftUnitor _ _ _ _ (M.γ_comm ij) ix

/-- The triangles of the right unitor. -/
theorem right_isPush : IsPush (M.app ij) (rightTri rightUnitor (S.δ ij) x)
    (rightTri rightUnitor (S'.δ ij) x') (foldIso (M.χ ij le_rfl) ix (unitIso (M.ι j))) ix :=
  rightTri_isPush rightUnitor _ _ _ _ (M.δ_comm ij) ix

include ix iy in
/-- Middle unit cells of strings. -/
theorem middle {t : assocApp associator A (idObj id (v j)) B ≫ compHom comp (𝟙 A)
      (lApp leftUnitor B) ⟶ compHom comp (rApp rightUnitor A) (𝟙 B)}
    (h : TriangleComm (S.middleSource ij jk x y) (S.middleTarget ij jk x y) t) :
    TriangleComm (S'.middleSource ij jk x' y') (S'.middleTarget ij jk x' y') t :=
  IsPush.triangleComm
    ((M.assoc_isPush ix (unitIso (M.ι j)) iy).comp
      (tensorTri_isPush (M.χ ij jk) (IsPush.refl ix) (M.left_isPush iy)))
    (tensorTri_isPush (M.χ ij jk) (M.right_isPush ix) (IsPush.refl iy)) h

include ix iy in
/-- Left unit cells of strings. -/
theorem left {t : assocApp associator (idObj id (v i)) A B ≫ lApp leftUnitor (compObj comp A B) ⟶
      compHom comp (lApp leftUnitor A) (𝟙 B)}
    (h : TriangleComm (S.leftSource ij jk x y) (S.leftTarget ij jk x y) t) :
    TriangleComm (S'.leftSource ij jk x' y') (S'.leftTarget ij jk x' y') t :=
  IsPush.triangleComm
    ((M.assoc_isPush (unitIso (M.ι i)) ix iy).comp (M.left_isPush (foldIso (M.χ ij jk) ix iy)))
    (tensorTri_isPush (M.χ ij jk) (M.left_isPush ix) (IsPush.refl iy)) h

include ix iy in
/-- Right unit cells of strings. -/
theorem right {t : assocApp associator A B (idObj id (v k)) ≫ compHom comp (𝟙 A)
      (rApp rightUnitor B) ⟶ rApp rightUnitor (compObj comp A B)}
    (h : TriangleComm (S.rightSource ij jk x y) (S.rightTarget ij jk x y) t) :
    TriangleComm (S'.rightSource ij jk x' y') (S'.rightTarget ij jk x' y') t :=
  IsPush.triangleComm
    ((M.assoc_isPush ix iy (unitIso (M.ι k))).comp
      (tensorTri_isPush (M.χ ij jk) (IsPush.refl ix) (M.right_isPush iy)))
    (M.right_isPush (foldIso (M.χ ij jk) ix iy)) h

end Map

end ArrowString

end StatementNotions.SegalTricategory
