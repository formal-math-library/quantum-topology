/-
The central structure on the relative Deligne–Kelly tensor product of two central algebras.
-/
import Canon.Lemmas.CategoryTheory.CenterLift
import Canon.Lemmas.PrTensor.CompositeTensor

/-!
# The central structure of a composite of central algebras

Let `E` be a tensor category with a balanced functor `b : C × D → E` that is universal and
monoidal, compatibly with the balancing. Then `E` has the central structure
`(a₁, a₃) ↦ F_C (a₁ ⊠ 𝟙) ⊠ F_D (𝟙 ⊠ a₃)`, with the half-braidings of the two factors, and is
a composite of `C` and `D` (`PrTensor.CentralAlg.MonoidalPresentation.toCentralAlg`,
`toComposite`).
-/

universe u

namespace PrTensor

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Prod MonoidalLeftAction MonoidalRightAction

/-- A morphism cancels against a left inverse in the middle of a composite. -/
private theorem comp_cancel_middle {M : Type*} [Category M] {x₀ x₁ x₂ x₃ x₄ : M} {m : x₀ ⟶ x₁}
    {u : x₁ ⟶ x₂} {d : x₂ ⟶ x₃} {m' : x₃ ⟶ x₂} {v : x₂ ⟶ x₄} (h : d ≫ m' = 𝟙 x₂) :
    (m ≫ u ≫ d) ≫ m' ≫ v = m ≫ u ≫ v := by
  simp [reassoc_of% h]

section Hexagon

variable {M : Type*} [Category M] [MonoidalCategory M] {z : M} {ψ : ∀ q, z ⊗ q ⟶ q ⊗ z}
  (hψ : ∀ {q q' : M} (f : q ⟶ q'), z ◁ f ≫ ψ q' = ψ q ≫ f ▷ z)

include hψ

/-- The composite side of the hexagon is natural in the second object. -/
private theorem hexagon_naturality_right (q : M) {q' q'' : M} (f : q' ⟶ q'') :
    z ◁ (q ◁ f) ≫ (α_ z q q'').inv ≫ ψ q ▷ q'' ≫ (α_ q z q'').hom ≫ q ◁ ψ q'' ≫
        (α_ q q'' z).inv =
      ((α_ z q q').inv ≫ ψ q ▷ q' ≫ (α_ q z q').hom ≫ q ◁ ψ q' ≫ (α_ q q' z).inv) ≫
        (q ◁ f) ▷ z := by
  simp only [Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hψ,
    MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle]

/-- The composite side of the hexagon is natural in the first object. -/
private theorem hexagon_naturality_left {q₁ q₂ : M} (f : q₁ ⟶ q₂) (q' : M) :
    z ◁ (f ▷ q') ≫ (α_ z q₂ q').inv ≫ ψ q₂ ▷ q' ≫ (α_ q₂ z q').hom ≫ q₂ ◁ ψ q' ≫
        (α_ q₂ q' z).inv =
      ((α_ z q₁ q').inv ≫ ψ q₁ ▷ q' ≫ (α_ q₁ z q').hom ≫ q₁ ◁ ψ q' ≫ (α_ q₁ q' z).inv) ≫
        (f ▷ q') ▷ z := by
  simp only [Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, hψ,
    comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left]

end Hexagon

namespace TensorCat

variable {M N : Type*} [Category M] [MonoidalCategory M] [Category N] [MonoidalCategory N]

/-- The pair of two half-braidings. -/
noncomputable def prodHalfBraiding {z : M} {w : N} (h : HalfBraiding z) (h' : HalfBraiding w) :
    HalfBraiding (z, w) where
  β X :=
    { hom := (h.β X.1).hom ×ₘ (h'.β X.2).hom
      inv := (h.β X.1).inv ×ₘ (h'.β X.2).inv
      hom_inv_id := Prod.hom_ext (h.β X.1).hom_inv_id (h'.β X.2).hom_inv_id
      inv_hom_id := Prod.hom_ext (h.β X.1).inv_hom_id (h'.β X.2).inv_hom_id }
  monoidal X Y := Prod.hom_ext (h.monoidal X.1 Y.1) (h'.monoidal X.2 Y.2)
  naturality f := Prod.hom_ext (h.naturality f.1) (h'.naturality f.2)

variable (U : M ⥤ N) [U.Monoidal]

/-- The image of a half-braiding under a monoidal functor, at the values of the functor. -/
noncomputable def imageHalfBraiding {z : M} (h : HalfBraiding z) (X : M) :
    U.obj z ⊗ U.obj X ≅ U.obj X ⊗ U.obj z where
  hom := μ U z X ≫ U.map (h.β X).hom ≫ δ U X z
  inv := μ U X z ≫ U.map (h.β X).inv ≫ δ U z X
  hom_inv_id := by simp
  inv_hom_id := by simp

/-- The image of a half-braiding is natural. -/
theorem imageHalfBraiding_naturality {z : M} (h : HalfBraiding z) {X Y : M} (f : X ⟶ Y) :
    U.obj z ◁ U.map f ≫ (imageHalfBraiding U h Y).hom =
      (imageHalfBraiding U h X).hom ≫ U.map f ▷ U.obj z := by
  change U.obj z ◁ U.map f ≫ μ U z Y ≫ U.map (h.β Y).hom ≫ δ U Y z =
    (μ U z X ≫ U.map (h.β X).hom ≫ δ U X z) ≫ U.map f ▷ U.obj z
  rw [Functor.LaxMonoidal.μ_natural_right_assoc, Category.assoc, Category.assoc,
    Functor.OplaxMonoidal.δ_natural_left, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    h.naturality]

/-- The image of a morphism that commutes with half-braidings commutes with their images. -/
theorem imageHalfBraiding_comm {z z' : M} (h : HalfBraiding z) (h' : HalfBraiding z')
    (f : z ⟶ z') (hf : ∀ X, f ▷ X ≫ (h'.β X).hom = (h.β X).hom ≫ X ◁ f) (X : M) :
    U.map f ▷ U.obj X ≫ (imageHalfBraiding U h' X).hom =
      (imageHalfBraiding U h X).hom ≫ U.obj X ◁ U.map f := by
  change U.map f ▷ U.obj X ≫ μ U z' X ≫ U.map (h'.β X).hom ≫ δ U X z' =
    (μ U z X ≫ U.map (h.β X).hom ≫ δ U X z) ≫ U.obj X ◁ U.map f
  rw [Functor.LaxMonoidal.μ_natural_left_assoc, Category.assoc, Category.assoc,
    Functor.OplaxMonoidal.δ_natural_right, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    hf]

/-- The hexagon for the image of a half-braiding. -/
theorem imageHalfBraiding_tensor {z : M} (h : HalfBraiding z) (X Y : M) :
    U.obj z ◁ μ U X Y ≫ (imageHalfBraiding U h (X ⊗ Y)).hom ≫ δ U X Y ▷ U.obj z =
      (α_ (U.obj z) (U.obj X) (U.obj Y)).inv ≫ (imageHalfBraiding U h X).hom ▷ U.obj Y ≫
        (α_ (U.obj X) (U.obj z) (U.obj Y)).hom ≫ U.obj X ◁ (imageHalfBraiding U h Y).hom ≫
          (α_ (U.obj X) (U.obj Y) (U.obj z)).inv := by
  have hh : ∀ Y, (imageHalfBraiding U h Y).hom = μ U z Y ≫ U.map (h.β Y).hom ≫ δ U Y z :=
    fun _ => rfl
  simp only [hh, HalfBraiding.monoidal, Functor.map_comp, Functor.Monoidal.map_associator,
    Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_whiskerRight, Category.assoc, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.μ_δ_assoc,
    Functor.Monoidal.whiskerLeft_μ_δ_assoc, Functor.Monoidal.whiskerRight_μ_δ,
    Category.comp_id]

/-- The image of the half-braiding of a product in the centre. -/
theorem imageHalfBraiding_tensor' (Z Z' : Center M) (X : M) :
    μ U Z.1 Z'.1 ▷ U.obj X ≫ (imageHalfBraiding U (Z ⊗ Z').2 X).hom =
      ((α_ (U.obj Z.1) (U.obj Z'.1) (U.obj X)).hom ≫
        U.obj Z.1 ◁ (imageHalfBraiding U Z'.2 X).hom ≫
          (α_ (U.obj Z.1) (U.obj X) (U.obj Z'.1)).inv ≫
            (imageHalfBraiding U Z.2 X).hom ▷ U.obj Z'.1 ≫
              (α_ (U.obj X) (U.obj Z.1) (U.obj Z'.1)).hom) ≫
        U.obj X ◁ μ U Z.1 Z'.1 := by
  change μ U Z.1 Z'.1 ▷ U.obj X ≫ μ U (Z.1 ⊗ Z'.1) X ≫
      U.map ((α_ Z.1 Z'.1 X).hom ≫ Z.1 ◁ (Z'.2.β X).hom ≫ (α_ Z.1 X Z'.1).inv ≫
        (Z.2.β X).hom ▷ Z'.1 ≫ (α_ X Z.1 Z'.1).hom) ≫ δ U X (Z.1 ⊗ Z'.1) =
    ((α_ (U.obj Z.1) (U.obj Z'.1) (U.obj X)).hom ≫
      U.obj Z.1 ◁ (μ U Z'.1 X ≫ U.map (Z'.2.β X).hom ≫ δ U X Z'.1) ≫
        (α_ (U.obj Z.1) (U.obj X) (U.obj Z'.1)).inv ≫
          (μ U Z.1 X ≫ U.map (Z.2.β X).hom ≫ δ U X Z.1) ▷ U.obj Z'.1 ≫
            (α_ (U.obj X) (U.obj Z.1) (U.obj Z'.1)).hom) ≫
      U.obj X ◁ μ U Z.1 Z'.1
  simp only [Functor.map_comp, Functor.Monoidal.map_associator,
    Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_whiskerRight, Category.assoc, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.μ_δ, Functor.Monoidal.μ_δ_assoc,
    Functor.Monoidal.whiskerRight_μ_δ_assoc, Category.comp_id]

/-- The image of the half-braiding of the unit of the centre. -/
theorem imageHalfBraiding_unit (X : M) :
    ε U ▷ U.obj X ≫ (imageHalfBraiding U (𝟙_ (Center M)).2 X).hom =
      ((λ_ (U.obj X)).hom ≫ (ρ_ (U.obj X)).inv) ≫ U.obj X ◁ ε U := by
  change ε U ▷ U.obj X ≫ μ U (𝟙_ M) X ≫ U.map ((λ_ X).hom ≫ (ρ_ X).inv) ≫ δ U X (𝟙_ M) =
    ((λ_ (U.obj X)).hom ≫ (ρ_ (U.obj X)).inv) ≫ U.obj X ◁ ε U
  rw [Functor.map_comp, Functor.LaxMonoidal.left_unitality,
    ← Functor.LaxMonoidal.right_unitality_inv]
  simp only [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]

end TensorCat

namespace CentralAlg

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal
attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction

variable {k : Type u} [Field k] {A₁ A₂ A₃ : BrTensCat k} {C : CentralAlg A₁ A₂}
  {D : CentralAlg A₂ A₃} {E : TensCat k}
variable (b : TensorCat.BalancedFunctor k A₂.carrier C.carrier D.carrier E.carrier)
  [(Functor.uncurry.obj b.functor).Monoidal]

/-- A universal balanced functor to a tensor category that is monoidal, compatibly with the
balancing. -/
structure MonoidalPresentation : Prop where
  /-- The balanced functor is universal. -/
  isUniversal : IsRelativeDeligneKellyProduct k b
  /-- The balancing in the first pair passes the half-braiding of `C`. -/
  balancing_left (a : A₂.carrier) (c : C.carrier) (d : D.carrier)
    (Y : C.carrier × D.carrier) :
    balancingHom b a c d ▷ (Functor.uncurry.obj b.functor).obj Y ≫
        μ (Functor.uncurry.obj b.functor) (c, (D.left.obj a).1 ⊗ d) Y =
      μ (Functor.uncurry.obj b.functor) (c ⊗ (C.right.obj a).1, d) Y ≫
        Transport.word (Functor.uncurry.obj b.functor) (balancingHom b a)
          ((α_ c (C.right.obj a).1 Y.1).hom ≫ c ◁ ((C.right.obj a).2.β Y.1).hom ≫
            (α_ c Y.1 (C.right.obj a).1).inv)
          (α_ (D.left.obj a).1 d Y.2).inv
  /-- The balancing in the second pair passes the half-braiding of `D`. -/
  balancing_right (X : C.carrier × D.carrier) (a : A₂.carrier) (c : C.carrier)
    (d : D.carrier) :
    (Functor.uncurry.obj b.functor).obj X ◁ balancingHom b a c d ≫
        μ (Functor.uncurry.obj b.functor) X (c, (D.left.obj a).1 ⊗ d) =
      μ (Functor.uncurry.obj b.functor) X (c ⊗ (C.right.obj a).1, d) ≫
        Transport.word (Functor.uncurry.obj b.functor) (balancingHom b a)
          (α_ X.1 c (C.right.obj a).1).inv
          ((α_ (D.left.obj a).1 X.2 d).inv ≫ ((D.left.obj a).2.β X.2).hom ▷ d ≫
            (α_ X.2 (D.left.obj a).1 d).hom)

/-- In a central algebra the half-braidings of `F (a ⊠ 𝟙)` and of `F (𝟙 ⊠ b)` with each other
are mutually inverse. -/
theorem halfBraiding_left_comp_right {A B : BrTensCat k} (C : CentralAlg A B) (a : A.carrier)
    (b : B.carrier) :
    ((C.left.obj a).2.β (C.right.obj b).1).hom ≫ ((C.right.obj b).2.β (C.left.obj a).1).hom =
      𝟙 _ :=
  congrArg Center.Hom.f (PrTensorLemmas.centralize_sectL_sectR C.isProdBraided a b)

namespace MonoidalPresentation

variable {b} (S : MonoidalPresentation b)

/-- The functor `(a₁, a₃) ↦ F_C (a₁ ⊠ 𝟙) ⊠ F_D (𝟙 ⊠ a₃)`. -/
noncomputable abbrev centralObjFunctor
    (b : TensorCat.BalancedFunctor k A₂.carrier C.carrier D.carrier E.carrier) :
    A₁.carrier × A₃.bop.carrier ⥤ E.carrier :=
  ((C.left ⋙ Center.forget C.carrier).prod (D.right ⋙ Center.forget D.carrier)) ⋙
    Functor.uncurry.obj b.functor

/-- The pair `(F_C (a₁ ⊠ 𝟙), F_D (𝟙 ⊠ a₃))` in the centre of `C × D`. -/
noncomputable abbrev pairCenter (p : A₁.carrier × A₃.bop.carrier) :
    Center (C.carrier × D.carrier) :=
  ⟨((C.left.obj p.1).1, (D.right.obj p.2).1),
    TensorCat.prodHalfBraiding (C.left.obj p.1).2 (D.right.obj p.2).2⟩

include S

/-- Natural families that agree at the objects `c ⊠ d` agree. -/
theorem ext_app {G G' : E.carrier ⥤ E.carrier} (hG : IsCocontinuousLinear k G)
    (hG' : IsCocontinuousLinear k G') (θ θ' : ∀ q, G.obj q ⟶ G'.obj q)
    (hθ : ∀ {q q' : E.carrier} (f : q ⟶ q'), G.map f ≫ θ q' = θ q ≫ G'.map f)
    (hθ' : ∀ {q q' : E.carrier} (f : q ⟶ q'), G.map f ≫ θ' q' = θ' q ≫ G'.map f)
    (h : ∀ X, θ ((Functor.uncurry.obj b.functor).obj X) =
      θ' ((Functor.uncurry.obj b.functor).obj X)) (q : E.carrier) : θ q = θ' q := by
  have := S.isUniversal.isLocallyPresentable
  exact S.isUniversal.hom_ext_app hG hG' (θ := { app := θ, naturality := fun _ _ => hθ })
    (θ' := { app := θ', naturality := fun _ _ => hθ' }) (fun m n => h (m, n)) q

/-- A morphism commutes with two half-braidings as soon as it does at the objects `c ⊠ d`. -/
theorem comm_of_app {z z' : E.carrier} (h : HalfBraiding z) (h' : HalfBraiding z') (f : z ⟶ z')
    (hf : ∀ X, f ▷ (Functor.uncurry.obj b.functor).obj X ≫
        (h'.β ((Functor.uncurry.obj b.functor).obj X)).hom =
      (h.β ((Functor.uncurry.obj b.functor).obj X)).hom ≫
        (Functor.uncurry.obj b.functor).obj X ◁ f) (q : E.carrier) :
    f ▷ q ≫ (h'.β q).hom = (h.β q).hom ≫ q ◁ f := by
  have hT := E.isPrTensor.isCocontinuousBilinear_curriedTensor
  refine S.ext_app (hT.1 z) (hT.2 z') (fun q => f ▷ q ≫ (h'.β q).hom)
    (fun q => (h.β q).hom ≫ q ◁ f) (fun {q q'} g => ?_) (fun {q q'} g => ?_) hf q
  · change z ◁ g ≫ f ▷ q' ≫ _ = (f ▷ q ≫ _) ≫ g ▷ z'
    rw [whisker_exchange_assoc, HalfBraiding.naturality, Category.assoc]
  · change z ◁ g ≫ _ ≫ q' ◁ f = (_ ≫ q ◁ f) ≫ g ▷ z'
    rw [HalfBraiding.naturality_assoc, ← whisker_exchange, Category.assoc]

/-- The half-braidings of the two factors extend to a half-braiding of their product. -/
theorem exists_halfBraiding (p : A₁.carrier × A₃.bop.carrier) :
    ∃ h : HalfBraiding ((centralObjFunctor b).obj p), ∀ X,
      (h.β ((Functor.uncurry.obj b.functor).obj X)).hom =
        (TensorCat.imageHalfBraiding (Functor.uncurry.obj b.functor) (pairCenter p).2 X).hom := by
  have := S.isUniversal.isLocallyPresentable
  let U := Functor.uncurry.obj b.functor
  let Z := pairCenter (C := C) (D := D) p
  have hT := E.isPrTensor.isCocontinuousBilinear_curriedTensor
  obtain ⟨φ, hφ⟩ := PrTensorLemmas.exists_natIso_balanced S.isUniversal
    (hT.1 (U.obj Z.1)) (hT.2 (U.obj Z.1))
    (fun c d => TensorCat.imageHalfBraiding U Z.2 (c, d))
    (fun c {d d'} g => by
      have h := TensorCat.imageHalfBraiding_naturality U Z.2 (𝟙 c ×ₘ g)
      rw [uncurry_map_snd] at h
      exact h)
    (fun {c c'} f d => by
      have h := TensorCat.imageHalfBraiding_naturality U Z.2 (f ×ₘ 𝟙 d)
      rw [uncurry_map_fst] at h
      exact h)
    (fun c a d => by
      let x := C.right.obj a
      let y := D.left.obj a
      have h := Transport.square_comp_inv (L := μ U Z.1 (c ⊗ x.1, d) ≫ U.map (Z.2.β _).hom)
        (L' := μ U Z.1 (c, y.1 ⊗ d) ≫ U.map (Z.2.β _).hom)
        (R := Functor.Monoidal.μIso U (c ⊗ x.1, d) Z.1)
        (R' := Functor.Monoidal.μIso U (c, y.1 ⊗ d) Z.1)
        (Transport.square₂ (S.balancing_right Z.1 a c d) ?_)
        (S.balancing_left a c d Z.1)
      · exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
          (h.trans (congrArg (· ≫ _) (Category.assoc _ _ _)))
      · refine (Transport.word_comp_map U (balancingHom b a) (map_comp_balancingHom b a)
          _ _ _ _).trans ((Transport.map_comp_word U (balancingHom b a)
            (map_comp_balancingHom b a) _ _ _ _).trans ?_).symm
        have hC := halfBraiding_left_comp_right C p.1 a
        have hD := halfBraiding_left_comp_right D a p.2
        congr 1
        · simp only [Z, x, pairCenter, HalfBraiding.monoidal, Category.assoc,
            Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
          rw [hC]
          simp
        · simp only [Z, y, pairCenter, HalfBraiding.monoidal, Category.assoc,
            Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc]
          rw [hD]
          simp)
  refine ⟨{ β := fun q => φ.app q, monoidal := ?_, naturality := fun f => φ.hom.naturality f },
    fun X => hφ X.1 X.2⟩
  intro q q'
  let z := U.obj Z.1
  let r (q q' : E.carrier) := (α_ z q q').inv ≫ φ.hom.app q ▷ q' ≫ (α_ q z q').hom ≫
    q ◁ φ.hom.app q' ≫ (α_ q q' z).inv
  have hnat : ∀ {q q' : E.carrier} (f : q ⟶ q'),
      z ◁ f ≫ φ.hom.app q' = φ.hom.app q ≫ f ▷ z := fun f => φ.hom.naturality f
  have hφ' : ∀ X, φ.hom.app (U.obj X) = (TensorCat.imageHalfBraiding U Z.2 X).hom := fun X =>
    hφ X.1 X.2
  have h₀ : ∀ X Y, φ.hom.app (U.obj X ⊗ U.obj Y) = r (U.obj X) (U.obj Y) := fun X Y => by
    calc
      φ.hom.app (U.obj X ⊗ U.obj Y) =
          (φ.hom.app (U.obj X ⊗ U.obj Y) ≫ μ U X Y ▷ z) ≫ δ U X Y ▷ z :=
        ((Category.assoc _ _ _).trans ((congrArg (φ.hom.app _ ≫ ·)
          (Functor.Monoidal.whiskerRight_μ_δ U X Y z)).trans (Category.comp_id _))).symm
      _ = z ◁ μ U X Y ≫ (TensorCat.imageHalfBraiding U Z.2 (X ⊗ Y)).hom ≫ δ U X Y ▷ z := by
        rw [← hnat, Category.assoc, ← hφ']
      _ = r (U.obj X) (U.obj Y) := by
        rw [TensorCat.imageHalfBraiding_tensor U Z.2 X Y, ← hφ', ← hφ']
  have h₁ : ∀ X q', φ.hom.app (U.obj X ⊗ q') = r (U.obj X) q' := fun X =>
    S.ext_app ((hT.1 _).comp k (hT.1 z)) ((hT.1 _).comp k (hT.2 z)) _ _
      (fun f => hnat _)
      (fun f => hexagon_naturality_right hnat (U.obj X) f)
      (fun Y => h₀ X Y)
  exact S.ext_app ((hT.2 q').comp k (hT.1 z)) ((hT.2 q').comp k (hT.2 z))
    (fun q => φ.hom.app (q ⊗ q')) (fun q => r q q') (fun f => hnat _)
    (fun f => hexagon_naturality_left hnat f q')
    (fun X => h₁ X q') q

/-- The half-braiding of `F_C (a₁ ⊠ 𝟙) ⊠ F_D (𝟙 ⊠ a₃)`. -/
noncomputable def halfBraiding (p : A₁.carrier × A₃.bop.carrier) :
    HalfBraiding ((centralObjFunctor b).obj p) :=
  (S.exists_halfBraiding p).choose

/-- At the objects `c ⊠ d` it is the pair of the half-braidings. -/
theorem halfBraiding_app (p : A₁.carrier × A₃.bop.carrier) (X : C.carrier × D.carrier) :
    ((S.halfBraiding p).β ((Functor.uncurry.obj b.functor).obj X)).hom =
      (TensorCat.imageHalfBraiding (Functor.uncurry.obj b.functor) (pairCenter p).2 X).hom :=
  (S.exists_halfBraiding p).choose_spec X

omit S in
/-- The comparison morphisms of products in the centre of `C × D`. -/
noncomputable def pairCenterμ (p p' : A₁.carrier × A₃.bop.carrier) :
    pairCenter (C := C) (D := D) p ⊗ pairCenter p' ⟶ pairCenter (p ⊗ p') where
  f := (μ C.left p.1 p'.1).f ×ₘ (μ D.right p.2 p'.2).f
  comm X := Prod.hom_ext ((μ C.left p.1 p'.1).comm X.1) ((μ D.right p.2 p'.2).comm X.2)

omit S in
/-- The comparison morphism of units in the centre of `C × D`. -/
noncomputable def pairCenterε :
    𝟙_ (Center (C.carrier × D.carrier)) ⟶ pairCenter (C := C) (D := D) (𝟙_ _) where
  f := (ε C.left).f ×ₘ (ε D.right).f
  comm X := Prod.hom_ext ((ε C.left).comm X.1) ((ε D.right).comm X.2)

omit S in
/-- Morphisms of `A₁ × A₃` give morphisms in the centre of `C × D`. -/
noncomputable def pairCenterMap {p p' : A₁.carrier × A₃.bop.carrier} (g : p ⟶ p') :
    pairCenter (C := C) (D := D) p ⟶ pairCenter p' where
  f := (C.left.map g.1).f ×ₘ (D.right.map g.2).f
  comm X := Prod.hom_ext ((C.left.map g.1).comm X.1) ((D.right.map g.2).comm X.2)

omit S in
/-- The comparison morphisms of products of the pair functor. -/
theorem pairCenterμ_f (p p' : A₁.carrier × A₃.bop.carrier) :
    (pairCenterμ (C := C) (D := D) p p').f =
      μ ((C.left ⋙ Center.forget C.carrier).prod (D.right ⋙ Center.forget D.carrier)) p p' :=
  Prod.hom_ext (Category.id_comp _).symm (Category.id_comp _).symm

omit S in
/-- The comparison morphism of units of the pair functor. -/
theorem pairCenterε_f :
    (pairCenterε (C := C) (D := D)).f =
      ε ((C.left ⋙ Center.forget C.carrier).prod (D.right ⋙ Center.forget D.carrier)) :=
  Prod.hom_ext (Category.id_comp _).symm (Category.id_comp _).symm

/-- A morphism between values commutes with the half-braidings when it is the image of a
morphism of the centre of `C × D`. -/
theorem comm_map {p p' : A₁.carrier × A₃.bop.carrier}
    (f : pairCenter (C := C) (D := D) p ⟶ pairCenter p') (q : E.carrier) :
    (Functor.uncurry.obj b.functor).map f.f ▷ q ≫ ((S.halfBraiding p').β q).hom =
      ((S.halfBraiding p).β q).hom ≫ q ◁ (Functor.uncurry.obj b.functor).map f.f := by
  refine S.comm_of_app (S.halfBraiding p) (S.halfBraiding p') _ (fun X => ?_) q
  rw [S.halfBraiding_app, S.halfBraiding_app]
  exact TensorCat.imageHalfBraiding_comm _ _ _ f.f f.comm X

/-- The comparison of products commutes with the half-braidings. -/
theorem comm_μ (p p' : A₁.carrier × A₃.bop.carrier) (q : E.carrier) :
    μ (centralObjFunctor b) p p' ▷ q ≫ ((S.halfBraiding (p ⊗ p')).β q).hom =
      ((α_ ((centralObjFunctor b).obj p) ((centralObjFunctor b).obj p') q).hom ≫
        (centralObjFunctor b).obj p ◁ ((S.halfBraiding p').β q).hom ≫
          (α_ ((centralObjFunctor b).obj p) q ((centralObjFunctor b).obj p')).inv ≫
            ((S.halfBraiding p).β q).hom ▷ (centralObjFunctor b).obj p' ≫
              (α_ q ((centralObjFunctor b).obj p) ((centralObjFunctor b).obj p')).hom) ≫
        q ◁ μ (centralObjFunctor b) p p' := by
  refine S.comm_of_app (Center.tensorObj ⟨_, S.halfBraiding p⟩ ⟨_, S.halfBraiding p'⟩).2
    (S.halfBraiding (p ⊗ p')) _ (fun X => ?_) q
  let U := Functor.uncurry.obj b.functor
  let Z := pairCenter (C := C) (D := D) p
  let Z' := pairCenter (C := C) (D := D) p'
  let Φ := (C.left ⋙ Center.forget C.carrier).prod (D.right ⋙ Center.forget D.carrier)
  change (μ U (Φ.obj p) (Φ.obj p') ≫ U.map (μ Φ p p')) ▷ U.obj X ≫
      ((S.halfBraiding (p ⊗ p')).β (U.obj X)).hom =
    ((α_ _ _ _).hom ≫ _ ◁ ((S.halfBraiding p').β (U.obj X)).hom ≫ (α_ _ _ _).inv ≫
      ((S.halfBraiding p).β (U.obj X)).hom ▷ _ ≫ (α_ _ _ _).hom) ≫
        U.obj X ◁ (μ U (Φ.obj p) (Φ.obj p') ≫ U.map (μ Φ p p'))
  rw [S.halfBraiding_app, S.halfBraiding_app, S.halfBraiding_app, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, ← pairCenterμ_f]
  exact (Transport.square₂ (TensorCat.imageHalfBraiding_tensor' U Z Z' X).symm
    (TensorCat.imageHalfBraiding_comm U (Z ⊗ Z').2 (pairCenter (p ⊗ p')).2
      (pairCenterμ p p').f (pairCenterμ p p').comm X).symm).symm

/-- The comparison of units commutes with the half-braidings. -/
theorem comm_ε (q : E.carrier) :
    ε (centralObjFunctor b) ▷ q ≫ ((S.halfBraiding (𝟙_ _)).β q).hom =
      ((𝟙_ (Center E.carrier)).2.β q).hom ≫ q ◁ ε (centralObjFunctor b) := by
  refine S.comm_of_app (𝟙_ (Center E.carrier)).2 (S.halfBraiding (𝟙_ _)) _ (fun X => ?_) q
  let U := Functor.uncurry.obj b.functor
  let Φ := (C.left ⋙ Center.forget C.carrier).prod (D.right ⋙ Center.forget D.carrier)
  change (ε U ≫ U.map (ε Φ)) ▷ U.obj X ≫ ((S.halfBraiding (𝟙_ _)).β (U.obj X)).hom =
    ((λ_ (U.obj X)).hom ≫ (ρ_ (U.obj X)).inv) ≫ U.obj X ◁ (ε U ≫ U.map (ε Φ))
  rw [S.halfBraiding_app, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, ← pairCenterε_f]
  exact (Transport.square₂ (TensorCat.imageHalfBraiding_unit U X).symm
    (TensorCat.imageHalfBraiding_comm U (𝟙_ (Center _)).2 (pairCenter (𝟙_ _)).2
      (pairCenterε (C := C) (D := D)).f (pairCenterε (C := C) (D := D)).comm X).symm).symm

/-- The central functor of the composite. -/
noncomputable abbrev centralFunctor : A₁.carrier × A₃.bop.carrier ⥤ Center E.carrier :=
  Center.liftFunctor (centralObjFunctor b) S.halfBraiding
    (fun g q => S.comm_map (pairCenterMap g) q)

/-- The central functor is monoidal. -/
@[instance_reducible]
noncomputable def centralFunctorMonoidal : S.centralFunctor.Monoidal :=
  Center.liftFunctorMonoidal (centralObjFunctor b) S.halfBraiding
    (fun g q => S.comm_map (pairCenterMap g) q) S.comm_ε S.comm_μ

/-- The central functor is braided for the reversed braiding on the second factor. -/
theorem isProdBraided_centralFunctor :
    letI := S.centralFunctorMonoidal
    TensorCat.IsProdBraided S.centralFunctor := by
  let := S.centralFunctorMonoidal
  intro X X' Y Y'
  apply Center.ext
  let U := Functor.uncurry.obj b.functor
  let Φ := (C.left ⋙ Center.forget C.carrier).prod (D.right ⋙ Center.forget D.carrier)
  change (μ U (Φ.obj (X, Y)) (Φ.obj (X', Y')) ≫ U.map (μ Φ (X, Y) (X', Y'))) ≫
      U.map (Φ.map ((β_ X X').hom ×ₘ (β_ Y Y').hom)) =
    ((S.halfBraiding (X, Y)).β (U.obj (Φ.obj (X', Y')))).hom ≫
      μ U (Φ.obj (X', Y')) (Φ.obj (X, Y)) ≫ U.map (μ Φ (X', Y') (X, Y))
  have hC : (μ C.left X X').f ≫ (C.left.map (β_ X X').hom).f =
      ((C.left.obj X).2.β (C.left.obj X').1).hom ≫ (μ C.left X' X).f :=
    congrArg Center.Hom.f (PrTensorLemmas.braided_sectL C.isProdBraided X X')
  have hD : (μ D.right Y Y').f ≫ (D.right.map (β_ Y Y').hom).f =
      ((D.right.obj Y).2.β (D.right.obj Y').1).hom ≫ (μ D.right Y' Y).f :=
    congrArg Center.Hom.f (PrTensorLemmas.braided_sectR D.isProdBraided Y Y')
  rw [← pairCenterμ_f, ← pairCenterμ_f, S.halfBraiding_app]
  refine ((Category.assoc _ _ _).trans (congrArg (μ U _ _ ≫ ·) ?_)).trans
    (comp_cancel_middle (Functor.Monoidal.δ_μ U _ _)).symm
  refine (U.map_comp _ _).symm.trans ((congrArg U.map ?_).trans (U.map_comp _ _))
  exact Prod.hom_ext hC hD

/-- The central functor is cocontinuous and linear in each variable. -/
theorem isCocontinuousBilinear_centralFunctor :
    IsCocontinuousBilinear k
      (Functor.curry.obj (S.centralFunctor ⋙ Center.forget E.carrier)) := by
  have hb := S.isUniversal.isCocontinuousBilinear
  constructor
  · intro a
    let F := (Functor.curry.obj (D.functor ⋙ Center.forget D.carrier)).obj (𝟙_ _) ⋙
      b.functor.obj (C.left.obj a).1
    have hF : IsCocontinuousLinear k F :=
      (D.isCocontinuousBilinear.1 (𝟙_ _)).comp k (hb.1 (C.left.obj a).1)
    refine IsCocontinuousLinear.of_iso (F := F) (NatIso.ofComponents (fun _ => Iso.refl _)
      fun {Y Y'} g => (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)) hF
    exact (((congrArg (fun t => (Functor.uncurry.obj b.functor).map (t ×ₘ _))
      (congrArg Center.Hom.f (C.left.map_id a))).trans (uncurry_map_snd b _ _))).symm
  · intro a₃
    let F := (Functor.curry.obj (C.functor ⋙ Center.forget C.carrier)).flip.obj (𝟙_ _) ⋙
      b.functor.flip.obj (D.right.obj a₃).1
    have hF : IsCocontinuousLinear k F :=
      (C.isCocontinuousBilinear.2 (𝟙_ _)).comp k (hb.2 (D.right.obj a₃).1)
    refine IsCocontinuousLinear.of_iso (F := F) (NatIso.ofComponents (fun _ => Iso.refl _)
      fun {X X'} g => (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)) hF
    exact (((congrArg (fun t => (Functor.uncurry.obj b.functor).map (_ ×ₘ t))
      (congrArg Center.Hom.f (D.right.map_id a₃))).trans (uncurry_map_fst b _ _))).symm

/-- The central algebra of a monoidal presentation. -/
noncomputable def toCentralAlg : CentralAlg A₁ A₃ where
  toTensCat := E
  functor := S.centralFunctor
  monoidal := S.centralFunctorMonoidal
  isProdBraided := S.isProdBraided_centralFunctor
  isCocontinuousBilinear := S.isCocontinuousBilinear_centralFunctor

/-- The identity is monoidal from the pair of central functors followed by `b` to the central
functor followed by the forgetful functor. -/
theorem isMonoidal_refl :
    letI := S.centralFunctorMonoidal
    NatTrans.IsMonoidal (F₁ := centralObjFunctor b)
      (F₂ := S.centralFunctor ⋙ Center.forget E.carrier)
      (Iso.refl (centralObjFunctor b)).hom := by
  let := S.centralFunctorMonoidal
  constructor
  · change ε (centralObjFunctor b) ≫ 𝟙 _ = 𝟙 _ ≫ ε (centralObjFunctor b)
    rw [Category.comp_id, Category.id_comp]
  · intro p p'
    change μ (centralObjFunctor b) p p' ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ μ (centralObjFunctor b) p p'
    rw [Category.comp_id, Category.id_comp, id_tensorHom_id, Category.id_comp]

/-- It is a composite of the two central algebras. -/
noncomputable def toComposite : Composite C D S.toCentralAlg where
  balanced := b
  isRelativeDeligneKellyProduct := S.isUniversal
  monoidal := inferInstanceAs (Functor.uncurry.obj b.functor).Monoidal
  balancing_tensor_left c₁ c₂ a d₁ d₂ := S.balancing_left a c₁ d₁ (c₂, d₂)
  balancing_tensor_right c₁ c₂ a d₁ d₂ := S.balancing_right (c₁, d₁) a c₂ d₂
  centralIso := Iso.refl _
  centralIso_isMonoidal := S.isMonoidal_refl
  centralIso_halfBraiding p c d :=
    (congrArg₂ (· ≫ ·) (id_whiskerRight _ _) (S.halfBraiding_app p (c, d))).trans
      ((Category.id_comp _).trans ((congrArg (μ _ _ _ ≫ ·) (congrArg
        ((Functor.uncurry.obj b.functor).map _ ≫ ·)
          ((congrArg (δ _ _ _ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _)).trans
            (Category.comp_id _)))).symm))

end MonoidalPresentation

end CentralAlg

end PrTensor
