/-
Maps of strings of objects and their images.
-/
import Canon.Lemmas.StatementNotions.HomomorphismStrings.Axioms

/-!
# Maps of strings of objects and their images

A map of strings takes the cells over one string to cells over the other. So a cell of a monoidal
homomorphism that lies over one string with given objects lies over all of them.

* `StatementNotions.HomomorphismStrings.ImageString.Map`: maps of strings.
* `StatementNotions.HomomorphismStrings.ImageString.Map.assoc`,
  `StatementNotions.HomomorphismStrings.ImageString.Map.left`,
  `StatementNotions.HomomorphismStrings.ImageString.Map.right`: the cells of a homomorphism.
-/

universe w₁ v₁ u₁ w v u

noncomputable section

open CategoryTheory Bicategory TensorComparison
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Pseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u} [Bicategory.{w, v} B] (F : A ⥤ᵖ B)

/-- A pseudofunctor takes the image of a triangle to the image of its image. -/
theorem tri_isPush {o o' a b : A} {k : o ⟶ o'} {x : a ⟶ o} {y : b ⟶ o} {x' : a ⟶ o'} {y' : b ⟶ o'}
    {i : x ≫ k ≅ x'} {j : y ≫ k ≅ y'} {u : a ⟶ b} {n : u ≫ y ≅ x} {n' : u ≫ y' ≅ x'}
    (h : IsPush k n n' i j) : IsPush (F.map k) (F.tri n) (F.tri n') (F.tri i) (F.tri j) := by
  have h' := congrArg F.map₂ h
  unfold IsPush
  simp only [PrelaxFunctor.map₂_comp, F.map₂_whisker_left, F.map₂_whisker_right,
    Whitehead.map₂_associator_inv' F, Category.assoc, Iso.cancel_iso_hom_left,
    Iso.inv_hom_id_assoc] at h'
  simp only [tri, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, comp_whiskerRight,
    Bicategory.whiskerLeft_comp, Category.assoc]
  rw [h']
  simp

/-- The comparison of the image of an end that is followed by another 1-cell. -/
theorem tri_pushIso {a o o' b b' : A} {k : o ⟶ o'} {c : o ⟶ b} {c' : o' ⟶ b'} {l : b ⟶ b'}
    (X : k ≫ c' ≅ c ≫ l) {x : a ⟶ o} {x' : a ⟶ o'} (i : x ≫ k ≅ x') :
    (F.pushIso (F.mapSquare X) i).hom ≫ (F.mapComp x' c').inv =
      (F.mapComp x c).inv ▷ F.map l ≫
        (F.tri (α_ _ _ _ ≪≫ whiskerLeftIso x X.symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso i c')).hom := by
  simp only [pushIso, mapTri, tri, mapSquare, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp,
    PrelaxFunctor.map₂Iso_inv, Iso.trans_inv, Iso.symm_inv, F.map₂_associator,
    Whitehead.map₂_associator_inv' F, F.map₂_whisker_left, F.map₂_whisker_right]
  simp

end CategoryTheory.Pseudofunctor

namespace CategoryTheory.Bicategory.TensorAssociator

open StatementNotions

variable {B : Type u} [Bicategory.{w, v} B] (M : TensorAssociator B) {a a' b b' c c' : B}
  {i : M.tensorObj a b ⟶ c} {i' : M.tensorObj a' b' ⟶ c'} {p : a ⟶ a'} {q : b ⟶ b'} {r : c ⟶ c'}
  (P : M.tensorHom p q ≫ i' ≅ i ≫ r) {X Y : B} {x : X ⟶ a} {x' : X ⟶ a'} {y : Y ⟶ b} {y' : Y ⟶ b'}

/-- The comparison of a product of ends with its image. -/
def foldIso (f : x ≫ p ≅ x') (g : y ≫ q ≅ y') :
    (M.tensorHom x y ≫ i) ≫ r ≅ M.tensorHom x' y' ≫ i' :=
  SegalTricategory.foldIso (Hom := fun _ _ : Unit => B) (comp := fun _ _ _ => M.tensor)
    (a := ⟨⟩) (b := ⟨⟩) (c := ⟨⟩) P f g

end CategoryTheory.Bicategory.TensorAssociator

namespace StatementNotions.HomomorphismStrings

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u} [Bicategory.{w, v} B]
  {S : TensorAssociator A} {M : TensorAssociator B} {F : A ⥤ᵖ B}
  (χ : (F.prod F).comp M.tensor ⟶ S.tensor.comp F) {a a' b b' c c' : A}
  {s : S.tensorObj a b ⟶ c} {s' : S.tensorObj a' b' ⟶ c'}
  {m : M.tensorObj (F.obj a) (F.obj b) ⟶ F.obj c}
  {m' : M.tensorObj (F.obj a') (F.obj b') ⟶ F.obj c'} (ξ : χApp χ a b ≫ F.map s ≅ m)
  (ξ' : χApp χ a' b' ≫ F.map s' ≅ m') {p : a ⟶ a'} {q : b ⟶ b'} {r : c ⟶ c'}
  (P : S.tensorHom p q ≫ s' ≅ s ≫ r) (Q : M.tensorHom (F.map p) (F.map q) ≫ m' ≅ m ≫ F.map r)

/-- The image of the triangle of the comparison of tensor products. -/
theorem χTri_isPush
    (h : M.tensorHom (F.map p) (F.map q) ◁ ξ'.hom ≫ Q.hom =
      (pasteNat (χNat χ p q) (F.mapSquare P)).hom ≫ ξ.hom ▷ F.map r)
    {X Y : A} {x : X ⟶ a} {x' : X ⟶ a'} {y : Y ⟶ b} {y' : Y ⟶ b'} (f : x ≫ p ≅ x')
    (g : y ≫ q ≅ y') :
    IsPush (F.map r) (χTri χ ξ x y) (χTri χ ξ' x' y') (M.foldIso Q (F.tri f) (F.tri g))
      (F.tri (S.foldIso P f g)) := by
  rw [χTri_eq, χTri_eq]
  refine IsPush.conj (χ.appTri_isPush (o := (a, b)) (o' := (a', b')) (k := p ×ₘ q) (a := (X, Y))
    ξ ξ' Q (F.mapSquare P) h (x := x ×ₘ y) (x' := x' ×ₘ y') (Iso.prod f g)) ?_ ?_
  · refine (Category.comp_id _).trans (.trans ?_ ((Bicategory.id_whiskerRight _ _ =≫ _).trans
      (Category.id_comp _)).symm)
    exact congrArg Iso.hom (Pseudofunctor.pushIso_comp (F.prod F) M.tensor (a := (X, Y))
      (o := (a, b)) (o' := (a', b')) (k := p ×ₘ q) Q (x := x ×ₘ y) (x' := x' ×ₘ y') (Iso.prod f g))
  · refine (congrArg (fun t => Iso.hom t ≫ _) (Pseudofunctor.pushIso_comp S.tensor F (a := (X, Y))
      (o := (a, b)) (o' := (a', b')) (k := p ×ₘ q) (F.mapSquare P) (x := x ×ₘ y) (x' := x' ×ₘ y')
      (Iso.prod f g))).trans ?_
    exact F.tri_pushIso P _

/-- The image of the triangle of the comparison of units. -/
theorem unit_isPush {U : TensorUnit S} {V : TensorUnit M} {ι : V.unit ⟶ F.obj U.unit} {a a' : A}
    {e : U.unit ⟶ a} {e' : U.unit ⟶ a'} {u : V.unit ⟶ F.obj a} {u' : V.unit ⟶ F.obj a'}
    (κ : ι ≫ F.map e ≅ u) (κ' : ι ≫ F.map e' ≅ u') {p : a ⟶ a'} (P : 𝟙 _ ≫ e' ≅ e ≫ p)
    (Q : 𝟙 _ ≫ u' ≅ u ≫ F.map p)
    (h : 𝟙 V.unit ◁ κ'.hom ≫ Q.hom = (pasteNat (λ_ ι ≪≫ (ρ_ ι).symm ≪≫
      whiskerLeftIso ι (F.mapId U.unit).symm) (F.mapSquare P)).hom ≫ κ.hom ▷ F.map p) :
    IsPush (F.map p) κ κ' (Q.symm ≪≫ λ_ u') (F.tri (P.symm ≪≫ λ_ e')) := by
  have h' : κ.hom ▷ F.map p ≫ Q.inv = (pasteNat (λ_ ι ≪≫ (ρ_ ι).symm ≪≫
      whiskerLeftIso ι (F.mapId U.unit).symm) (F.mapSquare P)).inv ≫ 𝟙 V.unit ◁ κ'.hom := by
    rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  unfold IsPush
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [reassoc_of% h']
  simp only [pasteNat, Pseudofunctor.tri, Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, F.map₂_left_unitor, Iso.trans_inv,
    Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_inv]
  simp

end StatementNotions.HomomorphismStrings

namespace CategoryTheory.Bicategory.TensorAssociator

open StatementNotions

variable {B : Type u} [Bicategory.{w, v} B] (M : TensorAssociator B)

/-- The image of a product of triangles. -/
theorem tri_isPush {a a' b b' c c' : B} {i : M.tensorObj a b ⟶ c} {i' : M.tensorObj a' b' ⟶ c'}
    {p : a ⟶ a'} {q : b ⟶ b'} {r : c ⟶ c'} (P : M.tensorHom p q ≫ i' ≅ i ≫ r) {X X' Y Y' : B}
    {x : X ⟶ a} {x' : X ⟶ a'} {y : Y ⟶ b} {y' : Y ⟶ b'} {x₁ : X' ⟶ a} {x₁' : X' ⟶ a'} {y₁ : Y' ⟶ b}
    {y₁' : Y' ⟶ b'} {f : x ≫ p ≅ x'} {g : y ≫ q ≅ y'} {f₁ : x₁ ≫ p ≅ x₁'} {g₁ : y₁ ≫ q ≅ y₁'}
    {u : X ⟶ X'} {v : Y ⟶ Y'} {n : u ≫ x₁ ≅ x} {n' : u ≫ x₁' ≅ x'} {m : v ≫ y₁ ≅ y}
    {m' : v ≫ y₁' ≅ y'} (hn : IsPush p n n' f f₁) (hm : IsPush q m m' g g₁) :
    IsPush r (M.tri i n m) (M.tri i' n' m') (M.foldIso P f g) (M.foldIso P f₁ g₁) :=
  SegalTricategory.tensorTri_isPush (Hom := fun _ _ : Unit => B) (comp := fun _ _ _ => M.tensor)
    (a := ⟨⟩) (b := ⟨⟩) (c := ⟨⟩) P hn hm

section Associator

variable {a b c ab bc abc a' b' c' ab' bc' abc' : B} {i₀₁₂ : M.tensorObj a b ⟶ ab}
  {i₀₂₃ : M.tensorObj ab c ⟶ abc} {i₁₂₃ : M.tensorObj b c ⟶ bc} {i₀₁₃ : M.tensorObj a bc ⟶ abc}
  (ω : M.assocApp a b c ≫ M.tensorHom (𝟙 a) i₁₂₃ ≫ i₀₁₃ ≅ M.tensorHom i₀₁₂ (𝟙 c) ≫ i₀₂₃)
  {j₀₁₂ : M.tensorObj a' b' ⟶ ab'} {j₀₂₃ : M.tensorObj ab' c' ⟶ abc'}
  {j₁₂₃ : M.tensorObj b' c' ⟶ bc'} {j₀₁₃ : M.tensorObj a' bc' ⟶ abc'}
  (ω' : M.assocApp a' b' c' ≫ M.tensorHom (𝟙 a') j₁₂₃ ≫ j₀₁₃ ≅ M.tensorHom j₀₁₂ (𝟙 c') ≫ j₀₂₃)
  {p₀₁ : a ⟶ a'} {p₁₂ : b ⟶ b'} {p₂₃ : c ⟶ c'} {p₀₂ : ab ⟶ ab'} {p₁₃ : bc ⟶ bc'}
  {p₀₃ : abc ⟶ abc'} (P₀₁₂ : M.tensorHom p₀₁ p₁₂ ≫ j₀₁₂ ≅ i₀₁₂ ≫ p₀₂)
  (P₀₂₃ : M.tensorHom p₀₂ p₂₃ ≫ j₀₂₃ ≅ i₀₂₃ ≫ p₀₃)
  (P₁₂₃ : M.tensorHom p₁₂ p₂₃ ≫ j₁₂₃ ≅ i₁₂₃ ≫ p₁₃)
  (P₀₁₃ : M.tensorHom p₀₁ p₁₃ ≫ j₀₁₃ ≅ i₀₁₃ ≫ p₀₃)

/-- The image of the triangle of the associator. -/
theorem assocTri_isPush
    (h : M.tensorHom (M.tensorHom p₀₁ p₁₂) p₂₃ ◁ ω'.hom ≫
        (pasteNat (M.tensorNat P₀₁₂ (idNat p₂₃)) P₀₂₃).hom =
      (pasteNat (M.assocNat p₀₁ p₁₂ p₂₃) (pasteNat (M.tensorNat (idNat p₀₁) P₁₂₃) P₀₁₃)).hom ≫
        ω.hom ▷ p₀₃)
    {X Y Z : B} {x : X ⟶ a} {y : Y ⟶ b} {z : Z ⟶ c} {x' : X ⟶ a'} {y' : Y ⟶ b'} {z' : Z ⟶ c'}
    (f : x ≫ p₀₁ ≅ x') (g : y ≫ p₁₂ ≅ y') (k : z ≫ p₂₃ ≅ z') :
    IsPush p₀₃ (M.assocTri ω x y z) (M.assocTri ω' x' y' z')
      (M.foldIso P₀₂₃ (M.foldIso P₀₁₂ f g) k) (M.foldIso P₀₁₃ f (M.foldIso P₁₂₃ g k)) :=
  SegalTricategory.assocTri_isPush (Hom := fun _ _ : Unit => B) (comp := fun _ _ _ => M.tensor)
    (a := ⟨⟩) (b := ⟨⟩) (c := ⟨⟩) (d := ⟨⟩) (fun _ _ _ _ => M.associator) ω ω' P₀₁₂ P₀₂₃ P₁₂₃ P₀₁₃
      h f g k

end Associator

end CategoryTheory.Bicategory.TensorAssociator

namespace CategoryTheory.TensorUnit

open StatementNotions

variable {B : Type u} [Bicategory.{w, v} B] {M : TensorAssociator B} (U : TensorUnit M)
  {a a' i i' : B} {ι : U.unit ⟶ i} {ι' : U.unit ⟶ i'} {q : i ⟶ i'} {p : a ⟶ a'}
  (Q : 𝟙 U.unit ≫ ι' ≅ ι ≫ q) {X : B} {x : X ⟶ a} {x' : X ⟶ a'} (f : x ≫ p ≅ x')

/-- The image of the triangle of the left unitor. -/
theorem lTri_isPush {χ : M.tensorObj i a ⟶ a} {χ' : M.tensorObj i' a' ⟶ a'}
    (γ : M.tensorHom ι (𝟙 a) ≫ χ ≅ U.lApp a) (γ' : M.tensorHom ι' (𝟙 a') ≫ χ' ≅ U.lApp a')
    (P : M.tensorHom q p ≫ χ' ≅ χ ≫ p)
    (h : M.tensorHom (𝟙 U.unit) p ◁ γ'.hom ≫ (U.lNat p).hom =
      (pasteNat (M.tensorNat Q (idNat p)) P).hom ≫ γ.hom ▷ p) :
    IsPush p (U.lTri γ x) (U.lTri γ' x') (M.foldIso P (Q.symm ≪≫ λ_ ι') f) f := by
  rw [← unitTri_eq]
  exact SegalTricategory.leftTri_isPush (Hom := fun _ _ : Unit => B)
    (comp := fun _ _ _ => M.tensor) (id := fun _ => Pseudofunctor.constPt U.unit) (a := ⟨⟩)
    (b := ⟨⟩) (fun _ _ => constantLeft U.leftUnitor) γ γ' P Q h f

/-- The image of the triangle of the right unitor. -/
theorem rTri_isPush {χ : M.tensorObj a i ⟶ a} {χ' : M.tensorObj a' i' ⟶ a'}
    (δ : M.tensorHom (𝟙 a) ι ≫ χ ≅ U.rApp a) (δ' : M.tensorHom (𝟙 a') ι' ≫ χ' ≅ U.rApp a')
    (P : M.tensorHom p q ≫ χ' ≅ χ ≫ p)
    (h : M.tensorHom p (𝟙 U.unit) ◁ δ'.hom ≫ (U.rNat p).hom =
      (pasteNat (M.tensorNat (idNat p) Q) P).hom ≫ δ.hom ▷ p) :
    IsPush p (U.rTri δ x) (U.rTri δ' x') (M.foldIso P f (Q.symm ≪≫ λ_ ι')) f := by
  rw [← unitTri_eq]
  exact SegalTricategory.rightTri_isPush (Hom := fun _ _ : Unit => B)
    (comp := fun _ _ _ => M.tensor) (id := fun _ => Pseudofunctor.constPt U.unit) (a := ⟨⟩)
    (b := ⟨⟩) (fun _ _ => constantRight U.rightUnitor) δ δ' P Q h f

end CategoryTheory.TensorUnit

namespace StatementNotions.HomomorphismStrings

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u} [Bicategory.{w, v} B]
  {S : TensorAssociator A} {M : TensorAssociator B} {F : A ⥤ᵖ B}
  {χ : (F.prod F).comp M.tensor ⟶ S.tensor.comp F} {U : TensorUnit S} {V : TensorUnit M}
  {ι : V.unit ⟶ F.obj U.unit} {n : ℕ}

namespace ImageString

/-- A map of strings of objects and their images: 1-cells between the objects, with 2-cells for the
composites and units of both strings, which agree with all cells of the strings. -/
structure Map (σ σ' : ImageString χ U V ι n) where
  /-- The 1-cells. -/
  app {i j : Fin (n + 1)} (ij : i ≤ j) : σ.obj i j ij ⟶ σ'.obj i j ij
  /-- The 2-cells of the composites. -/
  s {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    S.tensorHom (app ij) (app jk) ≫ σ'.s ij jk ≅ σ.s ij jk ≫ app (ij.trans jk)
  /-- The 2-cells of the units. -/
  e (i : Fin (n + 1)) : 𝟙 U.unit ≫ σ'.e i ≅ σ.e i ≫ app le_rfl
  /-- The 2-cells of the composites of the images. -/
  m {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    M.tensorHom (F.map (app ij)) (F.map (app jk)) ≫ σ'.m ij jk ≅
      σ.m ij jk ≫ F.map (app (ij.trans jk))
  /-- The 2-cells of the units of the images. -/
  u (i : Fin (n + 1)) : 𝟙 V.unit ≫ σ'.u i ≅ σ.u i ≫ F.map (app le_rfl)
  χ_comm {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    M.tensorHom (F.map (app ij)) (F.map (app jk)) ◁ (σ'.χ ij jk).hom ≫ (m ij jk).hom =
      (pasteNat (χNat χ (app ij) (app jk)) (F.mapSquare (s ij jk))).hom ≫
        (σ.χ ij jk).hom ▷ F.map (app (ij.trans jk))
  ι_comm (i : Fin (n + 1)) : 𝟙 V.unit ◁ (σ'.ι i).hom ≫ (u i).hom =
    (pasteNat (λ_ ι ≪≫ (ρ_ ι).symm ≪≫ whiskerLeftIso ι (F.mapId U.unit).symm)
      (F.mapSquare (e i))).hom ≫ (σ.ι i).hom ▷ F.map (app le_rfl)
  ωS_comm {i j k l : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l) :
    S.tensorHom (S.tensorHom (app ij) (app jk)) (app kl) ◁ (σ'.ωS ij jk kl).hom ≫
        (pasteNat (S.tensorNat (s ij jk) (idNat (app kl))) (s (ij.trans jk) kl)).hom =
      (pasteNat (S.assocNat (app ij) (app jk) (app kl))
        (pasteNat (S.tensorNat (idNat (app ij)) (s jk kl)) (s ij (jk.trans kl)))).hom ≫
        (σ.ωS ij jk kl).hom ▷ app (ij.trans (jk.trans kl))
  γS_comm {i j : Fin (n + 1)} (ij : i ≤ j) :
    S.tensorHom (𝟙 U.unit) (app ij) ◁ (σ'.γS ij).hom ≫ (U.lNat (app ij)).hom =
      (pasteNat (S.tensorNat (e i) (idNat (app ij))) (s le_rfl ij)).hom ≫ (σ.γS ij).hom ▷ app ij
  δS_comm {i j : Fin (n + 1)} (ij : i ≤ j) :
    S.tensorHom (app ij) (𝟙 U.unit) ◁ (σ'.δS ij).hom ≫ (U.rNat (app ij)).hom =
      (pasteNat (S.tensorNat (idNat (app ij)) (e j)) (s ij le_rfl)).hom ≫ (σ.δS ij).hom ▷ app ij
  ωM_comm {i j k l : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) (kl : k ≤ l) :
    M.tensorHom (M.tensorHom (F.map (app ij)) (F.map (app jk))) (F.map (app kl)) ◁
          (σ'.ωM ij jk kl).hom ≫
        (pasteNat (M.tensorNat (m ij jk) (idNat (F.map (app kl)))) (m (ij.trans jk) kl)).hom =
      (pasteNat (M.assocNat (F.map (app ij)) (F.map (app jk)) (F.map (app kl)))
        (pasteNat (M.tensorNat (idNat (F.map (app ij))) (m jk kl)) (m ij (jk.trans kl)))).hom ≫
        (σ.ωM ij jk kl).hom ▷ F.map (app (ij.trans (jk.trans kl)))
  γM_comm {i j : Fin (n + 1)} (ij : i ≤ j) :
    M.tensorHom (𝟙 V.unit) (F.map (app ij)) ◁ (σ'.γM ij).hom ≫ (V.lNat (F.map (app ij))).hom =
      (pasteNat (M.tensorNat (u i) (idNat (F.map (app ij)))) (m le_rfl ij)).hom ≫
        (σ.γM ij).hom ▷ F.map (app ij)
  δM_comm {i j : Fin (n + 1)} (ij : i ≤ j) :
    M.tensorHom (F.map (app ij)) (𝟙 V.unit) ◁ (σ'.δM ij).hom ≫ (V.rNat (F.map (app ij))).hom =
      (pasteNat (M.tensorNat (idNat (F.map (app ij))) (u j)) (m ij le_rfl)).hom ≫
        (σ.δM ij).hom ▷ F.map (app ij)

namespace Map

variable {σ σ' : ImageString χ U V ι n} (f : Map σ σ') {i j k l : Fin (n + 1)} {ij : i ≤ j}
  {jk : j ≤ k} {kl : k ≤ l} {X Y Z : A} {x : X ⟶ σ.obj i j ij} {y : Y ⟶ σ.obj j k jk}
  {z : Z ⟶ σ.obj k l kl} {x' : X ⟶ σ'.obj i j ij} {y' : Y ⟶ σ'.obj j k jk}
  {z' : Z ⟶ σ'.obj k l kl} (p : x ≫ f.app ij ≅ x') (q : y ≫ f.app jk ≅ y')
  (r : z ≫ f.app kl ≅ z')

/-- The triangles of the comparison of tensor products. -/
theorem χ_isPush : IsPush (F.map (f.app (ij.trans jk))) (χTri χ (σ.χ ij jk) x y)
    (χTri χ (σ'.χ ij jk) x' y') (M.foldIso (f.m ij jk) (F.tri p) (F.tri q))
      (F.tri (S.foldIso (f.s ij jk) p q)) :=
  χTri_isPush χ _ _ _ _ (f.χ_comm ij jk) p q

/-- The triangles of the comparison of units. -/
theorem ι_isPush (i : Fin (n + 1)) : IsPush (F.map (f.app le_rfl)) (σ.ι i) (σ'.ι i)
    ((f.u i).symm ≪≫ λ_ (σ'.u i)) (F.tri ((f.e i).symm ≪≫ λ_ (σ'.e i))) :=
  unit_isPush _ _ _ _ (f.ι_comm i)

include p q r in
/-- Associativity cells over strings. -/
theorem assoc {t : M.assocApp (F.obj X) (F.obj Y) (F.obj Z) ≫
      M.tensorHom (𝟙 (F.obj X)) (χApp χ Y Z) ≫ χApp χ X (S.tensorObj Y Z) ⟶
        M.tensorHom (χApp χ X Y) (𝟙 (F.obj Z)) ≫ χApp χ (S.tensorObj X Y) Z ≫
          F.map (S.assocApp X Y Z)}
    (h : TriangleComm (σ.assocStart ij jk kl x y z) (σ.assocEnd ij jk kl x y z) t) :
    TriangleComm (σ'.assocStart ij jk kl x' y' z') (σ'.assocEnd ij jk kl x' y' z') t :=
  IsPush.triangleComm
    ((M.assocTri_isPush _ _ _ _ _ _ (f.ωM_comm ij jk kl) (F.tri p) (F.tri q) (F.tri r)).comp
      ((M.tri_isPush (f.m ij (jk.trans kl)) (IsPush.refl (F.tri p)) (f.χ_isPush q r)).comp
        (f.χ_isPush p (S.foldIso (f.s jk kl) q r))))
    ((M.tri_isPush (f.m (ij.trans jk) kl) (f.χ_isPush p q) (IsPush.refl (F.tri r))).comp
      ((f.χ_isPush (S.foldIso (f.s ij jk) p q) r).comp
        (F.tri_isPush (S.assocTri_isPush _ _ _ _ _ _ (f.ωS_comm ij jk kl) p q r)))) h

include p in
/-- Left unit cells over strings. -/
theorem left {t : M.tensorHom ι (𝟙 (F.obj X)) ≫ χApp χ U.unit X ≫ F.map (U.lApp X) ⟶
      V.lApp (F.obj X)}
    (h : TriangleComm (σ.leftStart ij x) (V.lTri (σ.γM ij) (F.map x)) t) :
    TriangleComm (σ'.leftStart ij x') (V.lTri (σ'.γM ij) (F.map x')) t :=
  IsPush.triangleComm
    ((M.tri_isPush (f.m le_rfl ij) (f.ι_isPush i) (IsPush.refl (F.tri p))).comp
      ((f.χ_isPush ((f.e i).symm ≪≫ λ_ (σ'.e i)) p).comp
        (F.tri_isPush (U.lTri_isPush _ p _ _ _ (f.γS_comm ij)))))
    (V.lTri_isPush _ (F.tri p) _ _ _ (f.γM_comm ij)) h

include p in
/-- Right unit cells over strings. -/
theorem right {t : M.tensorHom (𝟙 (F.obj X)) ι ≫ χApp χ X U.unit ≫ F.map (U.rApp X) ⟶
      V.rApp (F.obj X)}
    (h : TriangleComm (σ.rightStart ij x) (V.rTri (σ.δM ij) (F.map x)) t) :
    TriangleComm (σ'.rightStart ij x') (V.rTri (σ'.δM ij) (F.map x')) t :=
  IsPush.triangleComm
    ((M.tri_isPush (f.m ij le_rfl) (IsPush.refl (F.tri p)) (f.ι_isPush j)).comp
      ((f.χ_isPush p ((f.e j).symm ≪≫ λ_ (σ'.e j))).comp
        (F.tri_isPush (U.rTri_isPush _ p _ _ _ (f.δS_comm ij)))))
    (V.rTri_isPush _ (F.tri p) _ _ _ (f.δM_comm ij)) h

end Map

end ImageString

end StatementNotions.HomomorphismStrings
