import Canon.Lemmas.BraidedDualizability.MopDual.RightLineator
import Canon.Lemmas.TensorCat.Dual.BalancedData
import Canon.Lemmas.TensorCat.Dual.ComparisonInverse

/-!
# Linear functors from generators

Let `U : X ⥤ W` and `V : Y ⥤ P` be dense for cocontinuous functors, where `W` acts on `P` and
`V` commutes with an action of `X` on `Y` through `U`. A cocontinuous functor `Φ : P ⥤ P'`
commutes with the actions of `W` as soon as `V ⋙ Φ` commutes with those of `X`.

* `Published3.Links.TensDuals.exists_leftLinearOver`: left actions.
* `Published3.Links.TensDuals.exists_rightLinearOver`: right actions.
* `Published3.Links.TensDuals.isBilinearOver_of_generators`: the two are compatible if they are so
  on the generators.
-/

open CategoryTheory MonoidalCategory TensorCat BraidedDualizability.TensDual
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.OplaxMonoidal

namespace Published3.Links.TensDuals

universe u

variable {k : Type u} [Field k]
  {X : Type (u + 1)} [Category.{u} X] [MonoidalCategory X]
  {W : Type (u + 1)} [Category.{u} W] [MonoidalCategory W] [Preadditive W] [Linear k W]
  {Y : Type (u + 1)} [Category.{u} Y]
  {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  {P' : Type (u + 1)} [Category.{u} P'] [Preadditive P'] [Linear k P'] [IsLocallyPresentable.{u} P']
  {U : X ⥤ W} [U.Monoidal] {V : Y ⥤ P} {Φ : P ⥤ P'}

section Left

variable [MonoidalLeftAction X Y] [MonoidalLeftAction W P] [MonoidalLeftAction W P']

/-- A cocontinuous functor commutes with left actions if it does so on dense generators. -/
theorem exists_leftLinearOver
    (hW : PrTensor.IsCocontinuousBilinear k (curriedTensor W))
    (hP : PrTensor.IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction W P))
    (hP' : PrTensor.IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction W P'))
    (hU : IsCocontDense k U) (hV : IsCocontDense k V) (hΦ : PrTensor.IsCocontinuousLinear k Φ)
    (l : LeftLinearOver U V) (l' : LeftLinearOver U (V ⋙ Φ)) :
    ∃ L : LeftLinearOver (𝟭 W) Φ, ∀ x y,
      Φ.map (l.iso x y).hom ≫ (L.iso (U.obj x) (V.obj y)).hom = (l'.iso x y).hom := by
  -- the source and the target of the lineator, as functors of two variables
  let S : W ⥤ P ⥤ P' := MonoidalLeftAction.curriedAction W P ⋙
    (Functor.whiskeringRight P P P').obj Φ
  let T : W ⥤ P ⥤ P' := MonoidalLeftAction.curriedAction W P' ⋙
    (Functor.whiskeringLeft P P' P').obj Φ
  have hS : PrTensor.IsCocontinuousBilinear k S :=
    ⟨fun w => (hP.1 w).comp k hΦ, fun p => (hP.2 p).comp k hΦ⟩
  have hT : PrTensor.IsCocontinuousBilinear k T :=
    ⟨fun w => hΦ.comp k (hP'.1 w), fun p => hP'.2 (Φ.obj p)⟩
  -- the lineator of the composite, with its laws stated for `Φ`
  obtain ⟨σ, σl, σr, σa, σu, hσ⟩ : ∃ σ : ∀ (x : X) (y : Y),
      Φ.obj (V.obj (x ⊙ₗ y)) ≅ U.obj x ⊙ₗ Φ.obj (V.obj y),
      (∀ {x x' : X} (f : x ⟶ x') (y : Y),
        Φ.map (V.map (f ⊵ₗ y)) ≫ (σ x' y).hom = (σ x y).hom ≫ U.map f ⊵ₗ Φ.obj (V.obj y)) ∧
      (∀ (x : X) {y y' : Y} (g : y ⟶ y'),
        Φ.map (V.map (x ⊴ₗ g)) ≫ (σ x y').hom = (σ x y).hom ≫ U.obj x ⊴ₗ Φ.map (V.map g)) ∧
      (∀ (x x' : X) (y : Y),
        (σ (x ⊗ x') y).hom ≫ δ U x x' ⊵ₗ Φ.obj (V.obj y) ≫
            (αₗ (U.obj x) (U.obj x') (Φ.obj (V.obj y))).hom =
          Φ.map (V.map (αₗ x x' y).hom) ≫ (σ x (x' ⊙ₗ y)).hom ≫ U.obj x ⊴ₗ (σ x' y).hom) ∧
      (∀ y : Y, (σ (𝟙_ X) y).hom ≫ η U ⊵ₗ Φ.obj (V.obj y) ≫ (λₗ (Φ.obj (V.obj y))).hom =
        Φ.map (V.map (λₗ y).hom)) ∧
      ∀ x y, l'.iso x y = σ x y :=
    ⟨l'.iso, l'.naturality_left, l'.naturality_right, l'.associativity, l'.unitality,
      fun _ _ => rfl⟩
  obtain ⟨θ, hθ⟩ := hU.exists_natIso₂ hV hS hT (fun x y => Φ.mapIso (l.iso x y).symm ≪≫ σ x y)
    (fun {x x'} f y => by
      change Φ.map (U.map f ⊵ₗ V.obj y) ≫ Φ.map (l.iso x' y).inv ≫ (σ x' y).hom =
        (Φ.map (l.iso x y).inv ≫ (σ x y).hom) ≫ U.map f ⊵ₗ Φ.obj (V.obj y)
      rw [← Φ.map_comp_assoc, comp_inv_eq_inv_comp _ _ (l.naturality_left f y),
        Φ.map_comp_assoc, σl, Category.assoc])
    (fun x {y y'} g => by
      change Φ.map (U.obj x ⊴ₗ V.map g) ≫ Φ.map (l.iso x y').inv ≫ (σ x y').hom =
        (Φ.map (l.iso x y).inv ≫ (σ x y).hom) ≫ U.obj x ⊴ₗ Φ.map (V.map g)
      rw [← Φ.map_comp_assoc, comp_inv_eq_inv_comp _ _ (l.naturality_right x g),
        Φ.map_comp_assoc, σr, Category.assoc])
  obtain ⟨γ, nl, nr, hγ⟩ : ∃ γ : ∀ (w : W) (p : P), Φ.obj (w ⊙ₗ p) ≅ w ⊙ₗ Φ.obj p,
      (∀ {w w' : W} (f : w ⟶ w') (p : P),
        Φ.map (f ⊵ₗ p) ≫ (γ w' p).hom = (γ w p).hom ≫ f ⊵ₗ Φ.obj p) ∧
      (∀ (w : W) {p p' : P} (g : p ⟶ p'),
        Φ.map (w ⊴ₗ g) ≫ (γ w p').hom = (γ w p).hom ≫ w ⊴ₗ Φ.map g) ∧
      ∀ x y, Φ.map (l.iso x y).hom ≫ (γ (U.obj x) (V.obj y)).hom = (σ x y).hom :=
    ⟨fun w p => (θ.app w).app p, fun f p => congr_app (θ.hom.naturality f) p,
      fun w _ _ g => (θ.hom.app w).naturality g, fun x y => by
        refine (congrArg (Φ.map (l.iso x y).hom ≫ ·) (hθ x y)).trans ?_
        change Φ.map (l.iso x y).hom ≫ Φ.map (l.iso x y).inv ≫ (σ x y).hom = _
        rw [← Φ.map_comp_assoc, Iso.hom_inv_id, Φ.map_id, Category.id_comp]⟩
  -- the laws, on generators
  have assoc₀ (x x' : X) (y : Y) :
      (γ (U.obj x ⊗ U.obj x') (V.obj y)).hom ≫
          (αₗ (U.obj x) (U.obj x') (Φ.obj (V.obj y))).hom =
        Φ.map (αₗ (U.obj x) (U.obj x') (V.obj y)).hom ≫
          (γ (U.obj x) (U.obj x' ⊙ₗ V.obj y)).hom ≫ U.obj x ⊴ₗ (γ (U.obj x') (V.obj y)).hom := by
    rw [← cancel_epi (Φ.map (δ U x x' ⊵ₗ V.obj y)), ← cancel_epi (Φ.map (l.iso (x ⊗ x') y).hom),
      reassoc_of% nl, reassoc_of% hγ, σa, ← Φ.map_comp_assoc, ← Φ.map_comp_assoc, Category.assoc,
      l.associativity, Φ.map_comp_assoc, Φ.map_comp_assoc, reassoc_of% nr, reassoc_of% hγ,
      ← MonoidalLeftAction.actionHomRight_comp, hγ]
  have unit₀ (y : Y) : (γ (𝟙_ W) (V.obj y)).hom ≫ (λₗ (Φ.obj (V.obj y))).hom =
      Φ.map (λₗ (V.obj y)).hom := by
    rw [← cancel_epi (Φ.map (η U ⊵ₗ V.obj y)), ← cancel_epi (Φ.map (l.iso (𝟙_ X) y).hom),
      reassoc_of% nl, reassoc_of% hγ, σu, ← Φ.map_comp, ← Φ.map_comp, l.unitality]
  -- both sides of the associativity law are natural
  have a₁ {w₁ w₂ : W} (f : w₁ ⟶ w₂) (w' : W) (p : P) :
      Φ.map ((f ▷ w') ⊵ₗ p) ≫ (γ (w₂ ⊗ w') p).hom ≫ (αₗ w₂ w' (Φ.obj p)).hom =
        ((γ (w₁ ⊗ w') p).hom ≫ (αₗ w₁ w' (Φ.obj p)).hom) ≫ f ⊵ₗ (w' ⊙ₗ Φ.obj p) := by
    rw [reassoc_of% nl]
    simp
  have a₂ (w : W) {w₁ w₂ : W} (f : w₁ ⟶ w₂) (p : P) :
      Φ.map ((w ◁ f) ⊵ₗ p) ≫ (γ (w ⊗ w₂) p).hom ≫ (αₗ w w₂ (Φ.obj p)).hom =
        ((γ (w ⊗ w₁) p).hom ≫ (αₗ w w₁ (Φ.obj p)).hom) ≫ w ⊴ₗ (f ⊵ₗ Φ.obj p) := by
    rw [reassoc_of% nl]
    simp
  have a₃ (w w' : W) {p p' : P} (g : p ⟶ p') :
      Φ.map ((w ⊗ w') ⊴ₗ g) ≫ (γ (w ⊗ w') p').hom ≫ (αₗ w w' (Φ.obj p')).hom =
        ((γ (w ⊗ w') p).hom ≫ (αₗ w w' (Φ.obj p)).hom) ≫ w ⊴ₗ (w' ⊴ₗ Φ.map g) := by
    rw [reassoc_of% nr]
    simp
  have b₁ {w₁ w₂ : W} (f : w₁ ⟶ w₂) (w' : W) (p : P) :
      Φ.map ((f ▷ w') ⊵ₗ p) ≫ Φ.map (αₗ w₂ w' p).hom ≫ (γ w₂ (w' ⊙ₗ p)).hom ≫
          w₂ ⊴ₗ (γ w' p).hom =
        (Φ.map (αₗ w₁ w' p).hom ≫ (γ w₁ (w' ⊙ₗ p)).hom ≫ w₁ ⊴ₗ (γ w' p).hom) ≫
          f ⊵ₗ (w' ⊙ₗ Φ.obj p) := by
    have e : (f ▷ w') ⊵ₗ p ≫ (αₗ w₂ w' p).hom = (αₗ w₁ w' p).hom ≫ f ⊵ₗ (w' ⊙ₗ p) := by simp
    rw [← Φ.map_comp_assoc, e, Φ.map_comp_assoc, reassoc_of% nl,
      ← MonoidalLeftAction.action_exchange]
    simp only [Category.assoc]
  have b₂ (w : W) {w₁ w₂ : W} (f : w₁ ⟶ w₂) (p : P) :
      Φ.map ((w ◁ f) ⊵ₗ p) ≫ Φ.map (αₗ w w₂ p).hom ≫ (γ w (w₂ ⊙ₗ p)).hom ≫
          w ⊴ₗ (γ w₂ p).hom =
        (Φ.map (αₗ w w₁ p).hom ≫ (γ w (w₁ ⊙ₗ p)).hom ≫ w ⊴ₗ (γ w₁ p).hom) ≫
          w ⊴ₗ (f ⊵ₗ Φ.obj p) := by
    have e : (w ◁ f) ⊵ₗ p ≫ (αₗ w w₂ p).hom = (αₗ w w₁ p).hom ≫ w ⊴ₗ (f ⊵ₗ p) := by simp
    rw [← Φ.map_comp_assoc, e, Φ.map_comp_assoc, reassoc_of% nr,
      ← MonoidalLeftAction.actionHomRight_comp, nl, MonoidalLeftAction.actionHomRight_comp]
    simp only [Category.assoc]
  have b₃ (w w' : W) {p p' : P} (g : p ⟶ p') :
      Φ.map ((w ⊗ w') ⊴ₗ g) ≫ Φ.map (αₗ w w' p').hom ≫ (γ w (w' ⊙ₗ p')).hom ≫
          w ⊴ₗ (γ w' p').hom =
        (Φ.map (αₗ w w' p).hom ≫ (γ w (w' ⊙ₗ p)).hom ≫ w ⊴ₗ (γ w' p).hom) ≫
          w ⊴ₗ (w' ⊴ₗ Φ.map g) := by
    have e : (w ⊗ w') ⊴ₗ g ≫ (αₗ w w' p').hom = (αₗ w w' p).hom ≫ w ⊴ₗ (w' ⊴ₗ g) := by simp
    rw [← Φ.map_comp_assoc, e, Φ.map_comp_assoc, reassoc_of% nr,
      ← MonoidalLeftAction.actionHomRight_comp, nr, MonoidalLeftAction.actionHomRight_comp]
    simp only [Category.assoc]
  -- the laws, everywhere
  have assoc₁ (x : X) (w' : W) (p : P) :
      (γ (U.obj x ⊗ w') p).hom ≫ (αₗ (U.obj x) w' (Φ.obj p)).hom =
        Φ.map (αₗ (U.obj x) w' p).hom ≫ (γ (U.obj x) (w' ⊙ₗ p)).hom ≫
          U.obj x ⊴ₗ (γ w' p).hom :=
    hU.hom_ext₂ hV (F := tensorLeft (U.obj x) ⋙ S)
      (G := T ⋙ (Functor.whiskeringRight P P' P').obj
        ((MonoidalLeftAction.curriedAction W P').obj (U.obj x)))
      ⟨fun w' => hS.1 _, fun p => (hW.1 _).comp k (hS.2 p)⟩
      ⟨fun w' => (hT.1 w').comp k (hP'.1 _), fun p => (hT.2 p).comp k (hP'.1 _)⟩
      (a₂ _) (a₃ _) (b₂ _) (b₃ _) (fun x' y => assoc₀ x x' y) w' p
  have assoc (w w' : W) (p : P) :
      (γ (w ⊗ w') p).hom ≫ (αₗ w w' (Φ.obj p)).hom =
        Φ.map (αₗ w w' p).hom ≫ (γ w (w' ⊙ₗ p)).hom ≫ w ⊴ₗ (γ w' p).hom := by
    let F : W ⥤ P' := tensorRight w' ⋙ S.flip.obj p
    let G : W ⥤ P' := (MonoidalLeftAction.curriedAction W P').flip.obj (w' ⊙ₗ Φ.obj p)
    let a : F ⟶ G := { app := fun w => _, naturality := fun _ _ f => a₁ f w' p }
    let b : F ⟶ G := { app := fun w => _, naturality := fun _ _ f => b₁ f w' p }
    exact congr_app (hU.natTrans_ext ((hW.2 w').comp k (hS.2 p)) (hP'.2 _)
      (γ := a) (γ' := b) fun x => assoc₁ x w' p) w
  have unit (p : P) : (γ (𝟙_ W) p).hom ≫ (λₗ (Φ.obj p)).hom = Φ.map (λₗ p).hom := by
    have c₁ {p p' : P} (g : p ⟶ p') :
        Φ.map (𝟙_ W ⊴ₗ g) ≫ (γ (𝟙_ W) p').hom ≫ (λₗ (Φ.obj p')).hom =
          ((γ (𝟙_ W) p).hom ≫ (λₗ (Φ.obj p)).hom) ≫ Φ.map g := by
      rw [reassoc_of% nr]
      simp
    have c₂ {p p' : P} (g : p ⟶ p') :
        Φ.map (𝟙_ W ⊴ₗ g) ≫ Φ.map (λₗ p').hom = Φ.map (λₗ p).hom ≫ Φ.map g := by
      rw [← Φ.map_comp, ← Φ.map_comp]
      simp
    let a : S.obj (𝟙_ W) ⟶ Φ := { app := fun p => _, naturality := fun _ _ g => c₁ g }
    let b : S.obj (𝟙_ W) ⟶ Φ := { app := fun p => _, naturality := fun _ _ g => c₂ g }
    exact congr_app (hV.natTrans_ext (hS.1 _) hΦ (γ := a) (γ' := b) unit₀) p
  exact ⟨{ iso := γ
           naturality_left := nl
           naturality_right := nr
           associativity := fun w w' p => by simpa using assoc w w' p
           unitality := fun p => by simpa using unit p },
    fun x y => (hγ x y).trans (congrArg Iso.hom (hσ x y)).symm⟩

end Left

section Right

variable [MonoidalRightAction X Y] [MonoidalRightAction W P] [MonoidalRightAction W P']

/-- A cocontinuous functor commutes with right actions if it does so on dense generators. -/
theorem exists_rightLinearOver
    (hW : PrTensor.IsCocontinuousBilinear k (curriedTensor W))
    (hP : PrTensor.IsCocontinuousBilinear k (MonoidalRightAction.curriedAction W P))
    (hP' : PrTensor.IsCocontinuousBilinear k (MonoidalRightAction.curriedAction W P'))
    (hU : IsCocontDense k U) (hV : IsCocontDense k V) (hΦ : PrTensor.IsCocontinuousLinear k Φ)
    (r : RightLinearOver U V) (r' : RightLinearOver U (V ⋙ Φ)) :
    ∃ R : RightLinearOver (𝟭 W) Φ, ∀ y x,
      Φ.map (r.iso y x).hom ≫ (R.iso (V.obj y) (U.obj x)).hom = (r'.iso y x).hom := by
  -- the source and the target of the lineator, as functors of two variables
  let S : W ⥤ P ⥤ P' := MonoidalRightAction.curriedAction W P ⋙
    (Functor.whiskeringRight P P P').obj Φ
  let T : W ⥤ P ⥤ P' := MonoidalRightAction.curriedAction W P' ⋙
    (Functor.whiskeringLeft P P' P').obj Φ
  have hS : PrTensor.IsCocontinuousBilinear k S :=
    ⟨fun w => (hP.1 w).comp k hΦ, fun p => (hP.2 p).comp k hΦ⟩
  have hT : PrTensor.IsCocontinuousBilinear k T :=
    ⟨fun w => hΦ.comp k (hP'.1 w), fun p => hP'.2 (Φ.obj p)⟩
  -- the lineator of the composite, with its laws stated for `Φ`
  obtain ⟨σ, σl, σr, σa, σu, hσ⟩ : ∃ σ : ∀ (y : Y) (x : X),
      Φ.obj (V.obj (y ⊙ᵣ x)) ≅ Φ.obj (V.obj y) ⊙ᵣ U.obj x,
      (∀ {y y' : Y} (g : y ⟶ y') (x : X),
        Φ.map (V.map (g ⊵ᵣ x)) ≫ (σ y' x).hom = (σ y x).hom ≫ Φ.map (V.map g) ⊵ᵣ U.obj x) ∧
      (∀ (y : Y) {x x' : X} (f : x ⟶ x'),
        Φ.map (V.map (y ⊴ᵣ f)) ≫ (σ y x').hom = (σ y x).hom ≫ Φ.obj (V.obj y) ⊴ᵣ U.map f) ∧
      (∀ (y : Y) (x x' : X),
        (σ y (x ⊗ x')).hom ≫ Φ.obj (V.obj y) ⊴ᵣ δ U x x' ≫
            (αᵣ (Φ.obj (V.obj y)) (U.obj x) (U.obj x')).hom =
          Φ.map (V.map (αᵣ y x x').hom) ≫ (σ (y ⊙ᵣ x) x').hom ≫ (σ y x).hom ⊵ᵣ U.obj x') ∧
      (∀ y : Y, (σ y (𝟙_ X)).hom ≫ Φ.obj (V.obj y) ⊴ᵣ η U ≫ (ρᵣ (Φ.obj (V.obj y))).hom =
        Φ.map (V.map (ρᵣ y).hom)) ∧
      ∀ y x, r'.iso y x = σ y x :=
    ⟨r'.iso, r'.naturality_left, r'.naturality_right, r'.associativity, r'.unitality,
      fun _ _ => rfl⟩
  obtain ⟨θ, hθ⟩ := hU.exists_natIso₂ hV hS hT (fun x y => Φ.mapIso (r.iso y x).symm ≪≫ σ y x)
    (fun {x x'} f y => by
      change Φ.map (V.obj y ⊴ᵣ U.map f) ≫ Φ.map (r.iso y x').inv ≫ (σ y x').hom =
        (Φ.map (r.iso y x).inv ≫ (σ y x).hom) ≫ Φ.obj (V.obj y) ⊴ᵣ U.map f
      rw [← Φ.map_comp_assoc, comp_inv_eq_inv_comp _ _ (r.naturality_right y f),
        Φ.map_comp_assoc, σr, Category.assoc])
    (fun x {y y'} g => by
      change Φ.map (V.map g ⊵ᵣ U.obj x) ≫ Φ.map (r.iso y' x).inv ≫ (σ y' x).hom =
        (Φ.map (r.iso y x).inv ≫ (σ y x).hom) ≫ Φ.map (V.map g) ⊵ᵣ U.obj x
      rw [← Φ.map_comp_assoc, comp_inv_eq_inv_comp _ _ (r.naturality_left g x),
        Φ.map_comp_assoc, σl, Category.assoc])
  obtain ⟨γ, nr, nl, hγ⟩ : ∃ γ : ∀ (p : P) (w : W), Φ.obj (p ⊙ᵣ w) ≅ Φ.obj p ⊙ᵣ w,
      (∀ (p : P) {w w' : W} (f : w ⟶ w'),
        Φ.map (p ⊴ᵣ f) ≫ (γ p w').hom = (γ p w).hom ≫ Φ.obj p ⊴ᵣ f) ∧
      (∀ {p p' : P} (g : p ⟶ p') (w : W),
        Φ.map (g ⊵ᵣ w) ≫ (γ p' w).hom = (γ p w).hom ≫ Φ.map g ⊵ᵣ w) ∧
      ∀ y x, Φ.map (r.iso y x).hom ≫ (γ (V.obj y) (U.obj x)).hom = (σ y x).hom :=
    ⟨fun p w => (θ.app w).app p, fun p _ _ f => congr_app (θ.hom.naturality f) p,
      fun g w => (θ.hom.app w).naturality g, fun y x => by
        refine (congrArg (Φ.map (r.iso y x).hom ≫ ·) (hθ x y)).trans ?_
        change Φ.map (r.iso y x).hom ≫ Φ.map (r.iso y x).inv ≫ (σ y x).hom = _
        rw [← Φ.map_comp_assoc, Iso.hom_inv_id, Φ.map_id, Category.id_comp]⟩
  -- the laws, on generators
  have assoc₀ (y : Y) (x x' : X) :
      (γ (V.obj y) (U.obj x ⊗ U.obj x')).hom ≫
          (αᵣ (Φ.obj (V.obj y)) (U.obj x) (U.obj x')).hom =
        Φ.map (αᵣ (V.obj y) (U.obj x) (U.obj x')).hom ≫
          (γ (V.obj y ⊙ᵣ U.obj x) (U.obj x')).hom ≫ (γ (V.obj y) (U.obj x)).hom ⊵ᵣ U.obj x' := by
    rw [← cancel_epi (Φ.map (V.obj y ⊴ᵣ δ U x x')), ← cancel_epi (Φ.map (r.iso y (x ⊗ x')).hom),
      reassoc_of% nr, reassoc_of% hγ, σa, ← Φ.map_comp_assoc, ← Φ.map_comp_assoc, Category.assoc,
      r.associativity, Φ.map_comp_assoc, Φ.map_comp_assoc, reassoc_of% nl, reassoc_of% hγ,
      ← MonoidalRightAction.comp_actionHomLeft, hγ]
  have unit₀ (y : Y) : (γ (V.obj y) (𝟙_ W)).hom ≫ (ρᵣ (Φ.obj (V.obj y))).hom =
      Φ.map (ρᵣ (V.obj y)).hom := by
    rw [← cancel_epi (Φ.map (V.obj y ⊴ᵣ η U)), ← cancel_epi (Φ.map (r.iso y (𝟙_ X)).hom),
      reassoc_of% nr, reassoc_of% hγ, σu, ← Φ.map_comp, ← Φ.map_comp, r.unitality]
  -- both sides of the associativity law are natural
  have a₁ (p : P) (w : W) {w₁ w₂ : W} (f : w₁ ⟶ w₂) :
      Φ.map (p ⊴ᵣ (w ◁ f)) ≫ (γ p (w ⊗ w₂)).hom ≫ (αᵣ (Φ.obj p) w w₂).hom =
        ((γ p (w ⊗ w₁)).hom ≫ (αᵣ (Φ.obj p) w w₁).hom) ≫ (Φ.obj p ⊙ᵣ w) ⊴ᵣ f := by
    rw [reassoc_of% nr]
    simp
  have a₂ (p : P) {w₁ w₂ : W} (f : w₁ ⟶ w₂) (w' : W) :
      Φ.map (p ⊴ᵣ (f ▷ w')) ≫ (γ p (w₂ ⊗ w')).hom ≫ (αᵣ (Φ.obj p) w₂ w').hom =
        ((γ p (w₁ ⊗ w')).hom ≫ (αᵣ (Φ.obj p) w₁ w').hom) ≫ (Φ.obj p ⊴ᵣ f) ⊵ᵣ w' := by
    rw [reassoc_of% nr]
    simp
  have a₃ {p p' : P} (g : p ⟶ p') (w w' : W) :
      Φ.map (g ⊵ᵣ (w ⊗ w')) ≫ (γ p' (w ⊗ w')).hom ≫ (αᵣ (Φ.obj p') w w').hom =
        ((γ p (w ⊗ w')).hom ≫ (αᵣ (Φ.obj p) w w').hom) ≫ (Φ.map g ⊵ᵣ w) ⊵ᵣ w' := by
    rw [reassoc_of% nl]
    simp
  have b₁ (p : P) (w : W) {w₁ w₂ : W} (f : w₁ ⟶ w₂) :
      Φ.map (p ⊴ᵣ (w ◁ f)) ≫ Φ.map (αᵣ p w w₂).hom ≫ (γ (p ⊙ᵣ w) w₂).hom ≫
          (γ p w).hom ⊵ᵣ w₂ =
        (Φ.map (αᵣ p w w₁).hom ≫ (γ (p ⊙ᵣ w) w₁).hom ≫ (γ p w).hom ⊵ᵣ w₁) ≫
          (Φ.obj p ⊙ᵣ w) ⊴ᵣ f := by
    have e : p ⊴ᵣ (w ◁ f) ≫ (αᵣ p w w₂).hom = (αᵣ p w w₁).hom ≫ (p ⊙ᵣ w) ⊴ᵣ f := by simp
    rw [← Φ.map_comp_assoc, e, Φ.map_comp_assoc, reassoc_of% nr,
      MonoidalRightAction.action_exchange]
    simp only [Category.assoc]
  have b₂ (p : P) {w₁ w₂ : W} (f : w₁ ⟶ w₂) (w' : W) :
      Φ.map (p ⊴ᵣ (f ▷ w')) ≫ Φ.map (αᵣ p w₂ w').hom ≫ (γ (p ⊙ᵣ w₂) w').hom ≫
          (γ p w₂).hom ⊵ᵣ w' =
        (Φ.map (αᵣ p w₁ w').hom ≫ (γ (p ⊙ᵣ w₁) w').hom ≫ (γ p w₁).hom ⊵ᵣ w') ≫
          (Φ.obj p ⊴ᵣ f) ⊵ᵣ w' := by
    have e : p ⊴ᵣ (f ▷ w') ≫ (αᵣ p w₂ w').hom = (αᵣ p w₁ w').hom ≫ (p ⊴ᵣ f) ⊵ᵣ w' := by simp
    rw [← Φ.map_comp_assoc, e, Φ.map_comp_assoc, reassoc_of% nl,
      ← MonoidalRightAction.comp_actionHomLeft, nr, MonoidalRightAction.comp_actionHomLeft]
    simp only [Category.assoc]
  have b₃ {p p' : P} (g : p ⟶ p') (w w' : W) :
      Φ.map (g ⊵ᵣ (w ⊗ w')) ≫ Φ.map (αᵣ p' w w').hom ≫ (γ (p' ⊙ᵣ w) w').hom ≫
          (γ p' w).hom ⊵ᵣ w' =
        (Φ.map (αᵣ p w w').hom ≫ (γ (p ⊙ᵣ w) w').hom ≫ (γ p w).hom ⊵ᵣ w') ≫
          (Φ.map g ⊵ᵣ w) ⊵ᵣ w' := by
    have e : g ⊵ᵣ (w ⊗ w') ≫ (αᵣ p' w w').hom = (αᵣ p w w').hom ≫ (g ⊵ᵣ w) ⊵ᵣ w' := by simp
    rw [← Φ.map_comp_assoc, e, Φ.map_comp_assoc, reassoc_of% nl,
      ← MonoidalRightAction.comp_actionHomLeft, nl, MonoidalRightAction.comp_actionHomLeft]
    simp only [Category.assoc]
  -- the laws, everywhere
  have assoc₁ (p : P) (w : W) (x : X) :
      (γ p (w ⊗ U.obj x)).hom ≫ (αᵣ (Φ.obj p) w (U.obj x)).hom =
        Φ.map (αᵣ p w (U.obj x)).hom ≫ (γ (p ⊙ᵣ w) (U.obj x)).hom ≫
          (γ p w).hom ⊵ᵣ U.obj x :=
    hU.hom_ext₂ hV (F := tensorRight (U.obj x) ⋙ S)
      (G := T ⋙ (Functor.whiskeringRight P P' P').obj
        ((MonoidalRightAction.curriedAction W P').obj (U.obj x)))
      ⟨fun w => hS.1 _, fun p => (hW.2 _).comp k (hS.2 p)⟩
      ⟨fun w => (hT.1 w).comp k (hP'.1 _), fun p => (hT.2 p).comp k (hP'.1 _)⟩
      (γ := fun w p => (γ p (w ⊗ U.obj x)).hom ≫ (αᵣ (Φ.obj p) w (U.obj x)).hom)
      (γ' := fun w p => Φ.map (αᵣ p w (U.obj x)).hom ≫ (γ (p ⊙ᵣ w) (U.obj x)).hom ≫
        (γ p w).hom ⊵ᵣ U.obj x)
      (fun f p => a₂ p f _) (fun w _ _ g => a₃ g w _) (fun f p => b₂ p f _)
      (fun w _ _ g => b₃ g w _) (fun x' y => assoc₀ y x' x) w p
  have assoc (p : P) (w w' : W) :
      (γ p (w ⊗ w')).hom ≫ (αᵣ (Φ.obj p) w w').hom =
        Φ.map (αᵣ p w w').hom ≫ (γ (p ⊙ᵣ w) w').hom ≫ (γ p w).hom ⊵ᵣ w' := by
    let F : W ⥤ P' := tensorLeft w ⋙ S.flip.obj p
    let G : W ⥤ P' := (MonoidalRightAction.curriedAction W P').flip.obj (Φ.obj p ⊙ᵣ w)
    let a : F ⟶ G := { app := fun w' => _, naturality := fun _ _ f => a₁ p w f }
    let b : F ⟶ G := { app := fun w' => _, naturality := fun _ _ f => b₁ p w f }
    exact congr_app (hU.natTrans_ext ((hW.1 w).comp k (hS.2 p)) (hP'.2 _)
      (γ := a) (γ' := b) fun x => assoc₁ p w x) w'
  have unit (p : P) : (γ p (𝟙_ W)).hom ≫ (ρᵣ (Φ.obj p)).hom = Φ.map (ρᵣ p).hom := by
    have c₁ {p p' : P} (g : p ⟶ p') :
        Φ.map (g ⊵ᵣ 𝟙_ W) ≫ (γ p' (𝟙_ W)).hom ≫ (ρᵣ (Φ.obj p')).hom =
          ((γ p (𝟙_ W)).hom ≫ (ρᵣ (Φ.obj p)).hom) ≫ Φ.map g := by
      rw [reassoc_of% nl]
      simp
    have c₂ {p p' : P} (g : p ⟶ p') :
        Φ.map (g ⊵ᵣ 𝟙_ W) ≫ Φ.map (ρᵣ p').hom = Φ.map (ρᵣ p).hom ≫ Φ.map g := by
      rw [← Φ.map_comp, ← Φ.map_comp]
      simp
    let a : S.obj (𝟙_ W) ⟶ Φ := { app := fun p => _, naturality := fun _ _ g => c₁ g }
    let b : S.obj (𝟙_ W) ⟶ Φ := { app := fun p => _, naturality := fun _ _ g => c₂ g }
    exact congr_app (hV.natTrans_ext (hS.1 _) hΦ (γ := a) (γ' := b) unit₀) p
  exact ⟨{ iso := γ
           naturality_left := nl
           naturality_right := nr
           associativity := fun p w w' => by simpa using assoc p w w'
           unitality := fun p => by simpa using unit p },
    fun y x => (hγ y x).trans (congrArg Iso.hom (hσ y x)).symm⟩

end Right

section Middle

variable {A B M : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Category.{u} B]
  [MonoidalCategory B] [Category.{u} M] [MonoidalLeftAction A M] [MonoidalRightAction B M]
  [BimoduleCategory A B M]

private theorem middle_left {a a' : A} (f : a ⟶ a') (m : M) (b : B) :
    (f ⊵ₗ m) ⊵ᵣ b ≫ (BimoduleCategory.middleAssocIso a' m b).hom =
      (BimoduleCategory.middleAssocIso a m b).hom ≫ f ⊵ₗ (m ⊙ᵣ b) := by
  simpa using BimoduleCategory.middleAssocIso_hom_naturality f (𝟙 m) (𝟙 b)

private theorem middle_middle (a : A) {m m' : M} (g : m ⟶ m') (b : B) :
    (a ⊴ₗ g) ⊵ᵣ b ≫ (BimoduleCategory.middleAssocIso a m' b).hom =
      (BimoduleCategory.middleAssocIso a m b).hom ≫ a ⊴ₗ (g ⊵ᵣ b) := by
  simpa using BimoduleCategory.middleAssocIso_hom_naturality (𝟙 a) g (𝟙 b)

private theorem middle_right (a : A) (m : M) {b b' : B} (h : b ⟶ b') :
    (a ⊙ₗ m) ⊴ᵣ h ≫ (BimoduleCategory.middleAssocIso a m b').hom =
      (BimoduleCategory.middleAssocIso a m b).hom ≫ a ⊴ₗ (m ⊴ᵣ h) := by
  simpa using BimoduleCategory.middleAssocIso_hom_naturality (𝟙 a) (𝟙 m) h

end Middle

section Bilinear

variable {X' : Type (u + 1)} [Category.{u} X'] [MonoidalCategory X']
  {W' : Type (u + 1)} [Category.{u} W'] [MonoidalCategory W'] [Preadditive W'] [Linear k W']
  {U' : X' ⥤ W'} [U'.Monoidal]
  [MonoidalLeftAction X Y] [MonoidalRightAction X' Y] [BimoduleCategory X X' Y]
  [MonoidalLeftAction W P] [MonoidalRightAction W' P] [BimoduleCategory W W' P]
  [MonoidalLeftAction W P'] [MonoidalRightAction W' P'] [BimoduleCategory W W' P']

/-- The left and right structures from dense generators are compatible if they are so on the
generators. -/
theorem isBilinearOver_of_generators
    (hP : PrTensor.IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction W P))
    (hP' : PrTensor.IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction W P'))
    (hP₂ : PrTensor.IsCocontinuousBilinear k (MonoidalRightAction.curriedAction W' P))
    (hP₂' : PrTensor.IsCocontinuousBilinear k (MonoidalRightAction.curriedAction W' P'))
    (hU : IsCocontDense k U) (hU' : IsCocontDense k U') (hV : IsCocontDense k V)
    (hΦ : PrTensor.IsCocontinuousLinear k Φ) {l : LeftLinearOver U V} {r : RightLinearOver U' V}
    (h : IsBilinearOver l r) {l' : LeftLinearOver U (V ⋙ Φ)} {r' : RightLinearOver U' (V ⋙ Φ)}
    (h' : IsBilinearOver l' r') {L : LeftLinearOver (𝟭 W) Φ} {R : RightLinearOver (𝟭 W') Φ}
    (hL : ∀ x y, Φ.map (l.iso x y).hom ≫ (L.iso (U.obj x) (V.obj y)).hom = (l'.iso x y).hom)
    (hR : ∀ y x, Φ.map (r.iso y x).hom ≫ (R.iso (V.obj y) (U'.obj x)).hom = (r'.iso y x).hom) :
    IsBilinearOver L R := by
  obtain ⟨γ, nl, nr, hγ, hγ'⟩ : ∃ γ : ∀ (w : W) (p : P), Φ.obj (w ⊙ₗ p) ≅ w ⊙ₗ Φ.obj p,
      (∀ {w w' : W} (f : w ⟶ w') (p : P),
        Φ.map (f ⊵ₗ p) ≫ (γ w' p).hom = (γ w p).hom ≫ f ⊵ₗ Φ.obj p) ∧
      (∀ (w : W) {p p' : P} (g : p ⟶ p'),
        Φ.map (w ⊴ₗ g) ≫ (γ w p').hom = (γ w p).hom ≫ w ⊴ₗ Φ.map g) ∧
      (∀ x y, Φ.map (l.iso x y).hom ≫ (γ (U.obj x) (V.obj y)).hom = (l'.iso x y).hom) ∧
      ∀ w p, L.iso w p = γ w p :=
    ⟨L.iso, L.naturality_left, L.naturality_right, hL, fun _ _ => rfl⟩
  obtain ⟨ρ, mr, ml, hρ, hρ'⟩ : ∃ ρ : ∀ (p : P) (w : W'), Φ.obj (p ⊙ᵣ w) ≅ Φ.obj p ⊙ᵣ w,
      (∀ (p : P) {w w' : W'} (f : w ⟶ w'),
        Φ.map (p ⊴ᵣ f) ≫ (ρ p w').hom = (ρ p w).hom ≫ Φ.obj p ⊴ᵣ f) ∧
      (∀ {p p' : P} (g : p ⟶ p') (w : W'),
        Φ.map (g ⊵ᵣ w) ≫ (ρ p' w).hom = (ρ p w).hom ≫ Φ.map g ⊵ᵣ w) ∧
      (∀ y x, Φ.map (r.iso y x).hom ≫ (ρ (V.obj y) (U'.obj x)).hom = (r'.iso y x).hom) ∧
      ∀ p w, R.iso p w = ρ p w :=
    ⟨R.iso, R.naturality_right, R.naturality_left, hR, fun _ _ => rfl⟩
  -- on generators
  have base (x : X) (y : Y) (x' : X') :
      Φ.map (BimoduleCategory.middleAssocIso (U.obj x) (V.obj y) (U'.obj x')).hom ≫
          (γ (U.obj x) (V.obj y ⊙ᵣ U'.obj x')).hom ≫ U.obj x ⊴ₗ (ρ (V.obj y) (U'.obj x')).hom =
        (ρ (U.obj x ⊙ₗ V.obj y) (U'.obj x')).hom ≫ (γ (U.obj x) (V.obj y)).hom ⊵ᵣ U'.obj x' ≫
          (BimoduleCategory.middleAssocIso (U.obj x) (Φ.obj (V.obj y)) (U'.obj x')).hom := by
    have e : Φ.map (V.map (BimoduleCategory.middleAssocIso x y x').hom) ≫
          Φ.map (l.iso x (y ⊙ᵣ x')).hom ≫ (γ (U.obj x) (V.obj (y ⊙ᵣ x'))).hom ≫
            U.obj x ⊴ₗ (Φ.map (r.iso y x').hom ≫ (ρ (V.obj y) (U'.obj x')).hom) =
        Φ.map (r.iso (x ⊙ₗ y) x').hom ≫ (ρ (V.obj (x ⊙ₗ y)) (U'.obj x')).hom ≫
          (Φ.map (l.iso x y).hom ≫ (γ (U.obj x) (V.obj y)).hom) ⊵ᵣ U'.obj x' ≫
            (BimoduleCategory.middleAssocIso (U.obj x) (Φ.obj (V.obj y)) (U'.obj x')).hom := by
      rw [reassoc_of% hγ, reassoc_of% hρ, hγ, hρ]
      exact h' x y x'
    rw [← cancel_epi (Φ.map ((l.iso x y).hom ⊵ᵣ U'.obj x')),
      ← cancel_epi (Φ.map (r.iso (x ⊙ₗ y) x').hom), reassoc_of% ml,
      ← MonoidalRightAction.comp_actionHomLeft_assoc, ← e, ← Φ.map_comp_assoc,
      ← Φ.map_comp_assoc, Category.assoc, ← h x y x', Φ.map_comp_assoc, Φ.map_comp_assoc,
      reassoc_of% nr, MonoidalLeftAction.actionHomRight_comp]
  -- both sides are natural
  have a₁ {w₁ w₂ : W} (f : w₁ ⟶ w₂) (p : P) (w' : W') :
      Φ.map ((f ⊵ₗ p) ⊵ᵣ w') ≫ Φ.map (BimoduleCategory.middleAssocIso w₂ p w').hom ≫
          (γ w₂ (p ⊙ᵣ w')).hom ≫ w₂ ⊴ₗ (ρ p w').hom =
        (Φ.map (BimoduleCategory.middleAssocIso w₁ p w').hom ≫ (γ w₁ (p ⊙ᵣ w')).hom ≫
          w₁ ⊴ₗ (ρ p w').hom) ≫ f ⊵ₗ (Φ.obj p ⊙ᵣ w') := by
    rw [← Φ.map_comp_assoc, middle_left, Φ.map_comp_assoc, reassoc_of% nl,
      ← MonoidalLeftAction.action_exchange]
    simp only [Category.assoc]
  have a₂ (w : W) {p₁ p₂ : P} (g : p₁ ⟶ p₂) (w' : W') :
      Φ.map ((w ⊴ₗ g) ⊵ᵣ w') ≫ Φ.map (BimoduleCategory.middleAssocIso w p₂ w').hom ≫
          (γ w (p₂ ⊙ᵣ w')).hom ≫ w ⊴ₗ (ρ p₂ w').hom =
        (Φ.map (BimoduleCategory.middleAssocIso w p₁ w').hom ≫ (γ w (p₁ ⊙ᵣ w')).hom ≫
          w ⊴ₗ (ρ p₁ w').hom) ≫ w ⊴ₗ (Φ.map g ⊵ᵣ w') := by
    rw [← Φ.map_comp_assoc, middle_middle, Φ.map_comp_assoc, reassoc_of% nr,
      ← MonoidalLeftAction.actionHomRight_comp, ml, MonoidalLeftAction.actionHomRight_comp]
    simp only [Category.assoc]
  have a₃ (w : W) (p : P) {w₁ w₂ : W'} (f : w₁ ⟶ w₂) :
      Φ.map ((w ⊙ₗ p) ⊴ᵣ f) ≫ Φ.map (BimoduleCategory.middleAssocIso w p w₂).hom ≫
          (γ w (p ⊙ᵣ w₂)).hom ≫ w ⊴ₗ (ρ p w₂).hom =
        (Φ.map (BimoduleCategory.middleAssocIso w p w₁).hom ≫ (γ w (p ⊙ᵣ w₁)).hom ≫
          w ⊴ₗ (ρ p w₁).hom) ≫ w ⊴ₗ (Φ.obj p ⊴ᵣ f) := by
    rw [← Φ.map_comp_assoc, middle_right, Φ.map_comp_assoc, reassoc_of% nr,
      ← MonoidalLeftAction.actionHomRight_comp, mr, MonoidalLeftAction.actionHomRight_comp]
    simp only [Category.assoc]
  have b₁ {w₁ w₂ : W} (f : w₁ ⟶ w₂) (p : P) (w' : W') :
      Φ.map ((f ⊵ₗ p) ⊵ᵣ w') ≫ (ρ (w₂ ⊙ₗ p) w').hom ≫ (γ w₂ p).hom ⊵ᵣ w' ≫
          (BimoduleCategory.middleAssocIso w₂ (Φ.obj p) w').hom =
        ((ρ (w₁ ⊙ₗ p) w').hom ≫ (γ w₁ p).hom ⊵ᵣ w' ≫
          (BimoduleCategory.middleAssocIso w₁ (Φ.obj p) w').hom) ≫ f ⊵ₗ (Φ.obj p ⊙ᵣ w') := by
    rw [reassoc_of% ml, ← MonoidalRightAction.comp_actionHomLeft_assoc, nl,
      MonoidalRightAction.comp_actionHomLeft_assoc, middle_left]
    simp only [Category.assoc]
  have b₂ (w : W) {p₁ p₂ : P} (g : p₁ ⟶ p₂) (w' : W') :
      Φ.map ((w ⊴ₗ g) ⊵ᵣ w') ≫ (ρ (w ⊙ₗ p₂) w').hom ≫ (γ w p₂).hom ⊵ᵣ w' ≫
          (BimoduleCategory.middleAssocIso w (Φ.obj p₂) w').hom =
        ((ρ (w ⊙ₗ p₁) w').hom ≫ (γ w p₁).hom ⊵ᵣ w' ≫
          (BimoduleCategory.middleAssocIso w (Φ.obj p₁) w').hom) ≫ w ⊴ₗ (Φ.map g ⊵ᵣ w') := by
    rw [reassoc_of% ml, ← MonoidalRightAction.comp_actionHomLeft_assoc, nr,
      MonoidalRightAction.comp_actionHomLeft_assoc, middle_middle]
    simp only [Category.assoc]
  have b₃ (w : W) (p : P) {w₁ w₂ : W'} (f : w₁ ⟶ w₂) :
      Φ.map ((w ⊙ₗ p) ⊴ᵣ f) ≫ (ρ (w ⊙ₗ p) w₂).hom ≫ (γ w p).hom ⊵ᵣ w₂ ≫
          (BimoduleCategory.middleAssocIso w (Φ.obj p) w₂).hom =
        ((ρ (w ⊙ₗ p) w₁).hom ≫ (γ w p).hom ⊵ᵣ w₁ ≫
          (BimoduleCategory.middleAssocIso w (Φ.obj p) w₁).hom) ≫ w ⊴ₗ (Φ.obj p ⊴ᵣ f) := by
    rw [reassoc_of% mr, MonoidalRightAction.action_exchange_assoc, middle_right]
    simp only [Category.assoc]
  -- everywhere
  have step (x' : X') (w : W) (p : P) :
      Φ.map (BimoduleCategory.middleAssocIso w p (U'.obj x')).hom ≫
          (γ w (p ⊙ᵣ U'.obj x')).hom ≫ w ⊴ₗ (ρ p (U'.obj x')).hom =
        (ρ (w ⊙ₗ p) (U'.obj x')).hom ≫ (γ w p).hom ⊵ᵣ U'.obj x' ≫
          (BimoduleCategory.middleAssocIso w (Φ.obj p) (U'.obj x')).hom :=
    hU.hom_ext₂ hV
      (F := MonoidalLeftAction.curriedAction W P ⋙ (Functor.whiskeringRight P P P').obj
        ((MonoidalRightAction.curriedAction W' P).obj (U'.obj x') ⋙ Φ))
      (G := MonoidalLeftAction.curriedAction W P' ⋙ (Functor.whiskeringLeft P P' P').obj
        (Φ ⋙ (MonoidalRightAction.curriedAction W' P').obj (U'.obj x')))
      ⟨fun w => (hP.1 w).comp k ((hP₂.1 _).comp k hΦ),
        fun p => (hP.2 p).comp k ((hP₂.1 _).comp k hΦ)⟩
      ⟨fun w => (hΦ.comp k (hP₂'.1 _)).comp k (hP'.1 w), fun p => hP'.2 _⟩
      (fun f p => a₁ f p _) (fun w _ _ g => a₂ w g _) (fun f p => b₁ f p _)
      (fun w _ _ g => b₂ w g _) (fun x y => base x y x') w p
  intro w p w'
  rw [hγ', hγ', hρ', hρ']
  let F : W' ⥤ P' := (MonoidalRightAction.curriedAction W' P).flip.obj (w ⊙ₗ p) ⋙ Φ
  let G : W' ⥤ P' := (MonoidalRightAction.curriedAction W' P').flip.obj (Φ.obj p) ⋙
    (MonoidalLeftAction.curriedAction W P').obj w
  let a : F ⟶ G := { app := fun w' => _, naturality := fun _ _ f => a₃ w p f }
  let b : F ⟶ G := { app := fun w' => _, naturality := fun _ _ f => b₃ w p f }
  exact congr_app (hU'.natTrans_ext ((hP₂.2 _).comp k hΦ) ((hP₂'.2 _).comp k (hP'.1 w))
    (γ := a) (γ' := b) fun x' => step x' w p) w'

end Bilinear

end Published3.Links.TensDuals
