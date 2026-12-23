/-
Natural families of morphisms between iterated actions on a Deligne–Kelly product are
determined by their values at the objects `a₁ ⊠ a₂` and `m ⊠ n`.
-/
import Canon.Lemmas.PrTensor.DeligneKellyGenerators
import Canon.Lemmas.PrTensor.Tensor
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# Associators of actions on a Deligne–Kelly product, detected on generators

Let monoidal categories `A` and `B`, presented as Deligne–Kelly products of `A₁`, `A₂` and of
`B₁`, `B₂`, act on a category `P`, presented as a Deligne–Kelly product of `M` and `N`, from
the left and from the right, cocontinuously and linearly in each variable. A family of
morphisms of the shape of an associator of the actions, natural in its three variables, is
determined by its values at the objects `a₁ ⊠ a₂`, `b₁ ⊠ b₂` and `m ⊠ n`.

* `PrTensor.IsDeligneKellyProduct.eq_of_eq_app`: two natural families of morphisms between
  the values of two cocontinuous linear functors are equal when they agree at the objects
  `m ⊠ n`.
* `PrTensorLemmas.leftActionAssoc_ext`: families `(x ⊗ y) ⊙ₗ p ⟶ x ⊙ₗ (y ⊙ₗ p)`.
* `PrTensorLemmas.rightActionAssoc_ext`: families `p ⊙ᵣ (y ⊗ z) ⟶ (p ⊙ᵣ y) ⊙ᵣ z`.
* `PrTensorLemmas.middleAssoc_ext`: families `(x ⊙ₗ p) ⊙ᵣ y ⟶ x ⊙ₗ (p ⊙ᵣ y)`.
-/

namespace PrTensor

open CategoryTheory CategoryTheory.Limits

universe u

variable {k : Type u} [Field k]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
variable {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
  [IsLocallyPresentable.{u} L]

/-- Two families of morphisms between the values of two cocontinuous linear functors out of
a Deligne–Kelly product, both natural, are equal as soon as they agree at the objects
`m ⊠ n`. -/
theorem IsDeligneKellyProduct.eq_of_eq_app {T : M ⥤ N ⥤ P} (hT : IsDeligneKellyProduct k T)
    {G G' : P ⥤ L} (hG : IsCocontinuousLinear k G) (hG' : IsCocontinuousLinear k G')
    (a b : ∀ x : P, G.obj x ⟶ G'.obj x)
    (ha : ∀ {x y : P} (f : x ⟶ y), G.map f ≫ a y = a x ≫ G'.map f)
    (hb : ∀ {x y : P} (f : x ⟶ y), G.map f ≫ b y = b x ≫ G'.map f)
    (h : ∀ (m : M) (n : N), a ((T.obj m).obj n) = b ((T.obj m).obj n)) (x : P) : a x = b x :=
  congrArg (fun σ => NatTrans.app σ x) (hT.natTrans_ext hG hG'
    (γ := ⟨a, fun _ _ f => ha f⟩) (γ' := ⟨b, fun _ _ f => hb f⟩) h)

end PrTensor

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]
variable {A₁ : Type (u + 1)} [Category.{u} A₁] [Preadditive A₁] [Linear k A₁]
variable {A₂ : Type (u + 1)} [Category.{u} A₂] [Preadditive A₂] [Linear k A₂]
variable {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
variable {B₁ : Type (u + 1)} [Category.{u} B₁] [Preadditive B₁] [Linear k B₁]
variable {B₂ : Type (u + 1)} [Category.{u} B₂] [Preadditive B₂] [Linear k B₂]
variable {B : Type (u + 1)} [Category.{u} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  [IsLocallyPresentable.{u} P]

/-- Two families of morphisms `(x ⊗ y) ⊙ₗ p ⟶ x ⊙ₗ (y ⊙ₗ p)`, natural in the three
variables, are equal as soon as they agree at the objects `a₁ ⊠ a₂` of the acting category
and `m ⊠ n` of the category acted on. -/
theorem leftActionAssoc_ext [MonoidalLeftAction A P] {TA : A₁ ⥤ A₂ ⥤ A}
    (hTA : IsDeligneKellyProduct k TA) {T : M ⥤ N ⥤ P} (hT : IsDeligneKellyProduct k T)
    (hA : IsCocontinuousBilinear k (curriedTensor A))
    (hl : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction A P))
    (ν ν' : ∀ (x y : A) (p : P), (x ⊗ y) ⊙ₗ p ⟶ x ⊙ₗ y ⊙ₗ p)
    (hν₁ : ∀ {x x' : A} (f : x ⟶ x') (y : A) (p : P),
      ((f ▷ y) ⊵ₗ p) ≫ ν x' y p = ν x y p ≫ (f ⊵ₗ (y ⊙ₗ p)))
    (hν₂ : ∀ (x : A) {y y' : A} (g : y ⟶ y') (p : P),
      ((x ◁ g) ⊵ₗ p) ≫ ν x y' p = ν x y p ≫ (x ⊴ₗ (g ⊵ₗ p)))
    (hν₃ : ∀ (x y : A) {p p' : P} (h : p ⟶ p'),
      ((x ⊗ y) ⊴ₗ h) ≫ ν x y p' = ν x y p ≫ (x ⊴ₗ (y ⊴ₗ h)))
    (hν'₁ : ∀ {x x' : A} (f : x ⟶ x') (y : A) (p : P),
      ((f ▷ y) ⊵ₗ p) ≫ ν' x' y p = ν' x y p ≫ (f ⊵ₗ (y ⊙ₗ p)))
    (hν'₂ : ∀ (x : A) {y y' : A} (g : y ⟶ y') (p : P),
      ((x ◁ g) ⊵ₗ p) ≫ ν' x y' p = ν' x y p ≫ (x ⊴ₗ (g ⊵ₗ p)))
    (hν'₃ : ∀ (x y : A) {p p' : P} (h : p ⟶ p'),
      ((x ⊗ y) ⊴ₗ h) ≫ ν' x y p' = ν' x y p ≫ (x ⊴ₗ (y ⊴ₗ h)))
    (h : ∀ (a₁ : A₁) (a₂ : A₂) (a₁' : A₁) (a₂' : A₂) (m : M) (n : N),
      ν ((TA.obj a₁).obj a₂) ((TA.obj a₁').obj a₂') ((T.obj m).obj n) =
        ν' ((TA.obj a₁).obj a₂) ((TA.obj a₁').obj a₂') ((T.obj m).obj n))
    (x y : A) (p : P) : ν x y p = ν' x y p := by
  have h₃ : ∀ (a₁ : A₁) (a₂ : A₂) (a₁' : A₁) (a₂' : A₂) (p : P),
      ν ((TA.obj a₁).obj a₂) ((TA.obj a₁').obj a₂') p =
        ν' ((TA.obj a₁).obj a₂) ((TA.obj a₁').obj a₂') p := fun a₁ a₂ a₁' a₂' =>
    hT.eq_of_eq_app
      (G := MonoidalLeftAction.actionLeft P ((TA.obj a₁).obj a₂ ⊗ (TA.obj a₁').obj a₂'))
      (G' := MonoidalLeftAction.actionLeft P ((TA.obj a₁').obj a₂') ⋙
        MonoidalLeftAction.actionLeft P ((TA.obj a₁).obj a₂))
      (hl.1 _) ((hl.1 _).comp k (hl.1 _)) _ _ (fun f => hν₃ _ _ f) (fun f => hν'₃ _ _ f)
      (fun m n => h a₁ a₂ a₁' a₂' m n)
  have h₂ : ∀ (a₁ : A₁) (a₂ : A₂) (y : A) (p : P),
      ν ((TA.obj a₁).obj a₂) y p = ν' ((TA.obj a₁).obj a₂) y p := fun a₁ a₂ y p =>
    hTA.eq_of_eq_app
      (G := tensorLeft ((TA.obj a₁).obj a₂) ⋙ (MonoidalLeftAction.curriedAction A P).flip.obj p)
      (G' := (MonoidalLeftAction.curriedAction A P).flip.obj p ⋙
        MonoidalLeftAction.actionLeft P ((TA.obj a₁).obj a₂))
      ((hA.1 _).comp k (hl.2 p)) ((hl.2 p).comp k (hl.1 _))
      (fun y => ν ((TA.obj a₁).obj a₂) y p) (fun y => ν' ((TA.obj a₁).obj a₂) y p)
      (fun g => hν₂ _ g p) (fun g => hν'₂ _ g p) (fun a₁' a₂' => h₃ a₁ a₂ a₁' a₂' p) y
  exact hTA.eq_of_eq_app
    (G := tensorRight y ⋙ (MonoidalLeftAction.curriedAction A P).flip.obj p)
    (G' := (MonoidalLeftAction.curriedAction A P).flip.obj (y ⊙ₗ p))
    ((hA.2 y).comp k (hl.2 p)) (hl.2 _)
    (fun x => ν x y p) (fun x => ν' x y p)
    (fun f => hν₁ f y p) (fun f => hν'₁ f y p) (fun a₁ a₂ => h₂ a₁ a₂ y p) x

/-- Two families of morphisms `p ⊙ᵣ (y ⊗ z) ⟶ (p ⊙ᵣ y) ⊙ᵣ z`, natural in the three
variables, are equal as soon as they agree at the objects `b₁ ⊠ b₂` of the acting category
and `m ⊠ n` of the category acted on. -/
theorem rightActionAssoc_ext [MonoidalRightAction B P] {TB : B₁ ⥤ B₂ ⥤ B}
    (hTB : IsDeligneKellyProduct k TB) {T : M ⥤ N ⥤ P} (hT : IsDeligneKellyProduct k T)
    (hB : IsCocontinuousBilinear k (curriedTensor B))
    (hr : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction B P))
    (ν ν' : ∀ (p : P) (y z : B), p ⊙ᵣ (y ⊗ z) ⟶ (p ⊙ᵣ y) ⊙ᵣ z)
    (hν₁ : ∀ {p p' : P} (h : p ⟶ p') (y z : B),
      (h ⊵ᵣ (y ⊗ z)) ≫ ν p' y z = ν p y z ≫ ((h ⊵ᵣ y) ⊵ᵣ z))
    (hν₂ : ∀ (p : P) {y y' : B} (g : y ⟶ y') (z : B),
      (p ⊴ᵣ (g ▷ z)) ≫ ν p y' z = ν p y z ≫ ((p ⊴ᵣ g) ⊵ᵣ z))
    (hν₃ : ∀ (p : P) (y : B) {z z' : B} (f : z ⟶ z'),
      (p ⊴ᵣ (y ◁ f)) ≫ ν p y z' = ν p y z ≫ ((p ⊙ᵣ y) ⊴ᵣ f))
    (hν'₁ : ∀ {p p' : P} (h : p ⟶ p') (y z : B),
      (h ⊵ᵣ (y ⊗ z)) ≫ ν' p' y z = ν' p y z ≫ ((h ⊵ᵣ y) ⊵ᵣ z))
    (hν'₂ : ∀ (p : P) {y y' : B} (g : y ⟶ y') (z : B),
      (p ⊴ᵣ (g ▷ z)) ≫ ν' p y' z = ν' p y z ≫ ((p ⊴ᵣ g) ⊵ᵣ z))
    (hν'₃ : ∀ (p : P) (y : B) {z z' : B} (f : z ⟶ z'),
      (p ⊴ᵣ (y ◁ f)) ≫ ν' p y z' = ν' p y z ≫ ((p ⊙ᵣ y) ⊴ᵣ f))
    (h : ∀ (m : M) (n : N) (b₁ : B₁) (b₂ : B₂) (b₁' : B₁) (b₂' : B₂),
      ν ((T.obj m).obj n) ((TB.obj b₁).obj b₂) ((TB.obj b₁').obj b₂') =
        ν' ((T.obj m).obj n) ((TB.obj b₁).obj b₂) ((TB.obj b₁').obj b₂'))
    (p : P) (y z : B) : ν p y z = ν' p y z := by
  have h₃ : ∀ (b₁ : B₁) (b₂ : B₂) (b₁' : B₁) (b₂' : B₂) (p : P),
      ν p ((TB.obj b₁).obj b₂) ((TB.obj b₁').obj b₂') =
        ν' p ((TB.obj b₁).obj b₂) ((TB.obj b₁').obj b₂') := fun b₁ b₂ b₁' b₂' =>
    hT.eq_of_eq_app
      (G := MonoidalRightAction.actionRight P ((TB.obj b₁).obj b₂ ⊗ (TB.obj b₁').obj b₂'))
      (G' := MonoidalRightAction.actionRight P ((TB.obj b₁).obj b₂) ⋙
        MonoidalRightAction.actionRight P ((TB.obj b₁').obj b₂'))
      (hr.1 _) ((hr.1 _).comp k (hr.1 _)) _ _ (fun f => hν₁ f _ _) (fun f => hν'₁ f _ _)
      (fun m n => h m n b₁ b₂ b₁' b₂')
  have h₂ : ∀ (b₁' : B₁) (b₂' : B₂) (p : P) (y : B),
      ν p y ((TB.obj b₁').obj b₂') = ν' p y ((TB.obj b₁').obj b₂') := fun b₁' b₂' p y =>
    hTB.eq_of_eq_app
      (G := tensorRight ((TB.obj b₁').obj b₂') ⋙
        (MonoidalRightAction.curriedAction B P).flip.obj p)
      (G' := (MonoidalRightAction.curriedAction B P).flip.obj p ⋙
        MonoidalRightAction.actionRight P ((TB.obj b₁').obj b₂'))
      ((hB.2 _).comp k (hr.2 p)) ((hr.2 p).comp k (hr.1 _))
      (fun y => ν p y ((TB.obj b₁').obj b₂')) (fun y => ν' p y ((TB.obj b₁').obj b₂'))
      (fun g => hν₂ p g _) (fun g => hν'₂ p g _) (fun b₁ b₂ => h₃ b₁ b₂ b₁' b₂' p) y
  exact hTB.eq_of_eq_app
    (G := tensorLeft y ⋙ (MonoidalRightAction.curriedAction B P).flip.obj p)
    (G' := (MonoidalRightAction.curriedAction B P).flip.obj (p ⊙ᵣ y))
    ((hB.1 y).comp k (hr.2 p)) (hr.2 _)
    (fun z => ν p y z) (fun z => ν' p y z)
    (fun f => hν₃ p y f) (fun f => hν'₃ p y f) (fun b₁' b₂' => h₂ b₁' b₂' p y) z

/-- Two families of morphisms `(x ⊙ₗ p) ⊙ᵣ y ⟶ x ⊙ₗ (p ⊙ᵣ y)`, natural in the three
variables, are equal as soon as they agree at the objects `a₁ ⊠ a₂` and `b₁ ⊠ b₂` of the
acting categories and `m ⊠ n` of the category acted on. -/
theorem middleAssoc_ext [MonoidalLeftAction A P] [MonoidalRightAction B P]
    {TA : A₁ ⥤ A₂ ⥤ A} (hTA : IsDeligneKellyProduct k TA) {TB : B₁ ⥤ B₂ ⥤ B}
    (hTB : IsDeligneKellyProduct k TB) {T : M ⥤ N ⥤ P} (hT : IsDeligneKellyProduct k T)
    (hl : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction A P))
    (hr : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction B P))
    (μ μ' : ∀ (x : A) (p : P) (y : B), (x ⊙ₗ p) ⊙ᵣ y ⟶ x ⊙ₗ (p ⊙ᵣ y))
    (hμ₁ : ∀ {x x' : A} (f : x ⟶ x') (p : P) (y : B),
      ((f ⊵ₗ p) ⊵ᵣ y) ≫ μ x' p y = μ x p y ≫ (f ⊵ₗ (p ⊙ᵣ y)))
    (hμ₂ : ∀ (x : A) {p p' : P} (g : p ⟶ p') (y : B),
      ((x ⊴ₗ g) ⊵ᵣ y) ≫ μ x p' y = μ x p y ≫ (x ⊴ₗ (g ⊵ᵣ y)))
    (hμ₃ : ∀ (x : A) (p : P) {y y' : B} (h : y ⟶ y'),
      ((x ⊙ₗ p) ⊴ᵣ h) ≫ μ x p y' = μ x p y ≫ (x ⊴ₗ (p ⊴ᵣ h)))
    (hμ'₁ : ∀ {x x' : A} (f : x ⟶ x') (p : P) (y : B),
      ((f ⊵ₗ p) ⊵ᵣ y) ≫ μ' x' p y = μ' x p y ≫ (f ⊵ₗ (p ⊙ᵣ y)))
    (hμ'₂ : ∀ (x : A) {p p' : P} (g : p ⟶ p') (y : B),
      ((x ⊴ₗ g) ⊵ᵣ y) ≫ μ' x p' y = μ' x p y ≫ (x ⊴ₗ (g ⊵ᵣ y)))
    (hμ'₃ : ∀ (x : A) (p : P) {y y' : B} (h : y ⟶ y'),
      ((x ⊙ₗ p) ⊴ᵣ h) ≫ μ' x p y' = μ' x p y ≫ (x ⊴ₗ (p ⊴ᵣ h)))
    (h : ∀ (a₁ : A₁) (a₂ : A₂) (m : M) (n : N) (b₁ : B₁) (b₂ : B₂),
      μ ((TA.obj a₁).obj a₂) ((T.obj m).obj n) ((TB.obj b₁).obj b₂) =
        μ' ((TA.obj a₁).obj a₂) ((T.obj m).obj n) ((TB.obj b₁).obj b₂))
    (x : A) (p : P) (y : B) : μ x p y = μ' x p y := by
  have h₃ : ∀ (a₁ : A₁) (a₂ : A₂) (m : M) (n : N) (y : B),
      μ ((TA.obj a₁).obj a₂) ((T.obj m).obj n) y =
        μ' ((TA.obj a₁).obj a₂) ((T.obj m).obj n) y := fun a₁ a₂ m n =>
    hTB.eq_of_eq_app
      (G := (MonoidalRightAction.curriedAction B P).flip.obj
        ((TA.obj a₁).obj a₂ ⊙ₗ (T.obj m).obj n))
      (G' := (MonoidalRightAction.curriedAction B P).flip.obj ((T.obj m).obj n) ⋙
        MonoidalLeftAction.actionLeft P ((TA.obj a₁).obj a₂))
      (hr.2 _) ((hr.2 _).comp k (hl.1 _)) _ _ (fun f => hμ₃ _ _ f) (fun f => hμ'₃ _ _ f)
      (fun b₁ b₂ => h a₁ a₂ m n b₁ b₂)
  have h₂ : ∀ (a₁ : A₁) (a₂ : A₂) (p : P) (y : B),
      μ ((TA.obj a₁).obj a₂) p y = μ' ((TA.obj a₁).obj a₂) p y := fun a₁ a₂ p y =>
    hT.eq_of_eq_app
      (G := MonoidalLeftAction.actionLeft P ((TA.obj a₁).obj a₂) ⋙
        MonoidalRightAction.actionRight P y)
      (G' := MonoidalRightAction.actionRight P y ⋙
        MonoidalLeftAction.actionLeft P ((TA.obj a₁).obj a₂))
      ((hl.1 _).comp k (hr.1 y)) ((hr.1 y).comp k (hl.1 _))
      (fun p => μ ((TA.obj a₁).obj a₂) p y) (fun p => μ' ((TA.obj a₁).obj a₂) p y)
      (fun g => hμ₂ _ g y) (fun g => hμ'₂ _ g y) (fun m n => h₃ a₁ a₂ m n y) p
  exact hTA.eq_of_eq_app
    (G := (MonoidalLeftAction.curriedAction A P).flip.obj p ⋙
      MonoidalRightAction.actionRight P y)
    (G' := (MonoidalLeftAction.curriedAction A P).flip.obj (p ⊙ᵣ y))
    ((hl.2 p).comp k (hr.1 y)) (hl.2 _)
    (fun x => μ x p y) (fun x => μ' x p y)
    (fun f => hμ₁ f p y) (fun f => hμ'₁ f p y) (fun a₁ a₂ => h₂ a₁ a₂ p y) x

end PrTensorLemmas
