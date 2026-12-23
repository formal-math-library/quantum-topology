/-
The functor from the Drinfeld centre of a factor to the Drinfeld centre of a product of finite
tensor categories.
-/
import Canon.Lemmas.TensorCat.Dual.Evaluation
import Canon.Lemmas.TensorCat.TCSep.CenterDense
import Canon.TensorCat.DrinfeldCenter

/-!
# The centre of a factor inside the centre of a product

Let `T` present the finite tensor category `E` as the product `C ⊠ D`. An object `X` of the
Drinfeld centre of `C` gives the object `X ⊠ 𝟙` of the Drinfeld centre of `E`: its
half-braiding is the one that at the objects `c ⊠ d` is the half-braiding of `X` at `c` in the
first factor and the unit constraints of `d` in the second; it exists because the objects
`c ⊠ d` generate `E`.

* `TensorCat.FinTensorCat.Product.centerLiftBraiding`, with its value on the objects `c ⊠ d`
  (`centerLiftBraiding_β_hom`): the half-braiding of `X ⊠ 𝟙`.
* `TensorCat.FinTensorCat.Product.centerLift`: the functor `X ↦ X ⊠ 𝟙` from the Drinfeld
  centre of `C` to the Drinfeld centre of `E`.
* `TensorCat.FinTensorCat.Product.IsRightUnit.nonempty_centerLift_iso`: for a presentation of
  `C` as `C ⊠ Vect` given by the right unit constraint, the functor is isomorphic to the
  identity.
* `TensorCat.FinTensorCat.Product.IsAssociative.nonempty_centerLift_iso`: for presentations of
  `W` as `C₁ ⊠ (C₂ ⊠ C₃)` and as `(C₁ ⊠ C₂) ⊠ C₃` identified by the associativity constraint,
  the functor to the centre of `W` is isomorphic to the composite of the functors through the
  centre of `C₁ ⊠ C₂`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w

namespace FinTensorCat.Product

variable {k : Type w} [Field k] {C D E : FinTensorCat.{w, w, w + 1} k}

/-- The half-braiding of the pair `(X, 𝟙)` in `C × D`, for an object `X` of the Drinfeld
centre of `C`: the half-braiding of `X` in the first factor, the unit constraints in the
second. -/
noncomputable def pairHalfBraiding (X : DrinfeldCenter C.carrier) :
    HalfBraiding (((DrinfeldCenter.forget C.carrier).obj X, 𝟙_ D.carrier) :
      C.carrier × D.carrier) :=
  prodHalfBraiding (Sigma.snd (show Center C.carrier from X)) (Sigma.snd (𝟙_ (Center D.carrier)))

/-- For a presentation `T` of `E` as the product `C ⊠ D` and an object `X` of the Drinfeld
centre of `C`, the object `X ⊠ 𝟙` of `E` has a half-braiding whose value at `c ⊠ d` is the
image of the half-braiding of `X` at `c` in the first factor and of the unit constraints of
`d` in the second. -/
theorem exists_halfBraiding_centerLift (T : Product C D E) (X : DrinfeldCenter C.carrier) :
    ∃ b : HalfBraiding (T.functor.obj ((DrinfeldCenter.forget C.carrier).obj X, 𝟙_ D.carrier)),
      ∀ x : C.carrier × D.carrier,
        b.β (T.functor.obj x) = imageHalfBraiding T.functor (pairHalfBraiding X) x :=
  T.isRexDense.exists_halfBraiding E.isFiniteAbelian.abelian E.tensor_bilinear
    (pairHalfBraiding X)

/-- The half-braiding of the object `X ⊠ 𝟙` of a product `E` of `C` and `D` presented by `T`,
for an object `X` of the Drinfeld centre of `C`: the one whose value at `c ⊠ d` is the image
of the half-braiding of `X` at `c` in the first factor and of the unit constraints of `d` in
the second. -/
noncomputable def centerLiftBraiding (T : Product C D E) (X : DrinfeldCenter C.carrier) :
    HalfBraiding (T.functor.obj ((DrinfeldCenter.forget C.carrier).obj X, 𝟙_ D.carrier)) :=
  (T.exists_halfBraiding_centerLift X).choose

/-- The half-braiding of `X ⊠ 𝟙` at the objects `c ⊠ d` is the image of the half-braiding
of the pair `(X, 𝟙)`. -/
theorem centerLiftBraiding_β (T : Product C D E) (X : DrinfeldCenter C.carrier)
    (x : C.carrier × D.carrier) :
    (T.centerLiftBraiding X).β (T.functor.obj x) =
      imageHalfBraiding T.functor (pairHalfBraiding X) x :=
  (T.exists_halfBraiding_centerLift X).choose_spec x

/-- The half-braiding of `X ⊠ 𝟙` at `c ⊠ d`: the tensorator, the half-braiding of `X` at `c`
in the first factor and the unit constraints of `d` in the second, and the inverse
tensorator. -/
theorem centerLiftBraiding_β_hom (T : Product C D E) (X : DrinfeldCenter C.carrier)
    (c : C.carrier) (d : D.carrier) :
    ((T.centerLiftBraiding X).β (T.functor.obj (c, d))).hom =
      μ T.functor ((DrinfeldCenter.forget C.carrier).obj X, 𝟙_ D.carrier) (c, d) ≫
        T.functor.map (Prod.mkHom (DrinfeldCenter.halfBraiding X c).hom
          ((λ_ d).hom ≫ (ρ_ d).inv)) ≫
          δ T.functor (c, d) ((DrinfeldCenter.forget C.carrier).obj X, 𝟙_ D.carrier) := by
  rw [centerLiftBraiding_β]
  rfl

/-- The morphism `f ⊠ 𝟙` of `E`, for a morphism `f` of the Drinfeld centre of `C`, commutes
with the half-braidings of `X ⊠ 𝟙` and `X' ⊠ 𝟙`. -/
theorem centerLiftBraiding_comm (T : Product C D E) {X X' : DrinfeldCenter C.carrier}
    (f : X ⟶ X') (e : E.carrier) :
    T.functor.map (Prod.mkHom ((DrinfeldCenter.forget C.carrier).map f) (𝟙 (𝟙_ D.carrier))) ▷ e ≫
        ((T.centerLiftBraiding X').β e).hom =
      ((T.centerLiftBraiding X).β e).hom ≫ e ◁
        T.functor.map
          (Prod.mkHom ((DrinfeldCenter.forget C.carrier).map f) (𝟙 (𝟙_ D.carrier))) := by
  refine T.isRexDense.halfBraiding_comm E.tensor_bilinear _ _ _ (fun x => ?_) e
  rw [centerLiftBraiding_β, centerLiftBraiding_β]
  refine imageHalfBraiding_comm T.functor (pairHalfBraiding X) (pairHalfBraiding X')
    (Prod.mkHom ((DrinfeldCenter.forget C.carrier).map f) (𝟙 (𝟙_ D.carrier))) (fun y => ?_) x
  ext
  · exact DrinfeldCenter.halfBraiding_comm f y.1
  · simp [pairHalfBraiding, prodHalfBraiding]

/-- The functor from the Drinfeld centre of `C` to the Drinfeld centre of a product `E` of
`C` and `D` presented by `T`: it sends `X` to `X ⊠ 𝟙`, with the half-braiding that at `c ⊠ d`
is the half-braiding of `X` at `c` in the first factor and the unit constraints of `d` in
the second, and a morphism `f` to `f ⊠ 𝟙`. -/
noncomputable def centerLift (T : Product C D E) :
    DrinfeldCenter C.carrier ⥤ DrinfeldCenter E.carrier where
  obj X := DrinfeldCenter.mk _ (T.centerLiftBraiding X)
  map {X X'} f := DrinfeldCenter.homMk (X := DrinfeldCenter.mk _ (T.centerLiftBraiding X))
    (Y := DrinfeldCenter.mk _ (T.centerLiftBraiding X'))
    (T.functor.map (Prod.mkHom ((DrinfeldCenter.forget C.carrier).map f) (𝟙 (𝟙_ D.carrier))))
    (T.centerLiftBraiding_comm f)
  map_id X := DrinfeldCenter.hom_ext <| by
    change T.functor.map (Prod.mkHom ((DrinfeldCenter.forget C.carrier).map (𝟙 X))
      (𝟙 (𝟙_ D.carrier))) = 𝟙 _
    rw [CategoryTheory.Functor.map_id]
    exact T.functor.map_id _
  map_comp f g := DrinfeldCenter.hom_ext <| by
    change T.functor.map (Prod.mkHom ((DrinfeldCenter.forget C.carrier).map (f ≫ g))
      (𝟙 (𝟙_ D.carrier))) =
      T.functor.map (Prod.mkHom ((DrinfeldCenter.forget C.carrier).map f) (𝟙 (𝟙_ D.carrier))) ≫
        T.functor.map (Prod.mkHom ((DrinfeldCenter.forget C.carrier).map g) (𝟙 (𝟙_ D.carrier)))
    rw [CategoryTheory.Functor.map_comp, ← T.functor.map_comp]
    simp

/-- For a presentation `U` of `C` as the product `C ⊠ Vect` given by the right unit
constraint, the functor `X ↦ X ⊠ 𝟙` of the Drinfeld centre of `C` is isomorphic to the
identity. -/
theorem IsRightUnit.nonempty_centerLift_iso {C : FinTensorCat.{w, w, w + 1} k}
    {U : Product C (FinTensorCat.vect k) C} (h : U.IsRightUnit) :
    Nonempty (U.centerLift ≅ 𝟭 (DrinfeldCenter C.carrier)) := by
  obtain ⟨ψ, hψ, hμ, -⟩ := h
  have hgen : ∀ (X : DrinfeldCenter C.carrier) (c : C.carrier),
      (ψ ((DrinfeldCenter.forget C.carrier).obj X)).hom ▷
          U.functor.obj (c, 𝟙_ (FinTensorCat.vect k).carrier) ≫
        (DrinfeldCenter.halfBraiding X
          (U.functor.obj (c, 𝟙_ (FinTensorCat.vect k).carrier))).hom =
      ((U.centerLiftBraiding X).β (U.functor.obj (c, 𝟙_ (FinTensorCat.vect k).carrier))).hom ≫
        U.functor.obj (c, 𝟙_ (FinTensorCat.vect k).carrier) ◁
          (ψ ((DrinfeldCenter.forget C.carrier).obj X)).hom := by
    intro X c
    rw [← cancel_mono ((ψ c).hom ▷ (DrinfeldCenter.forget C.carrier).obj X), Category.assoc,
      Category.assoc, ← DrinfeldCenter.halfBraiding_naturality X (ψ c).hom, ← tensorHom_def_assoc,
      ← tensorHom_def', ← hμ, ← hμ, centerLiftBraiding_β_hom]
    simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc]
    rw [← hψ, ← U.functor.map_comp_assoc, ← U.functor.map_comp_assoc]
    simp [unitors_equal]
  have hcomm : ∀ (X : DrinfeldCenter C.carrier) (e : C.carrier),
      (ψ ((DrinfeldCenter.forget C.carrier).obj X)).hom ▷ e ≫
        (DrinfeldCenter.halfBraiding X e).hom =
      ((U.centerLiftBraiding X).β e).hom ≫ e ◁
        (ψ ((DrinfeldCenter.forget C.carrier).obj X)).hom := by
    intro X e
    exact halfBraiding_comm_of_epi (fun f => (U.centerLiftBraiding X).naturality f)
      (fun f => DrinfeldCenter.halfBraiding_naturality X f) _ (ψ e).hom (hgen X e)
  let g : ∀ X : DrinfeldCenter C.carrier, U.centerLift.obj X ⟶ X := fun X =>
    DrinfeldCenter.homMk (X := U.centerLift.obj X)
      (ψ ((DrinfeldCenter.forget C.carrier).obj X)).hom (hcomm X)
  have hg : ∀ X, IsIso (g X) := fun X =>
    have : IsIso ((DrinfeldCenter.forget C.carrier).map (g X)) :=
      inferInstanceAs (IsIso (ψ ((DrinfeldCenter.forget C.carrier).obj X)).hom)
    isIso_of_reflects_iso _ (DrinfeldCenter.forget C.carrier)
  exact ⟨NatIso.ofComponents (fun X => @asIso _ _ _ _ (g X) (hg X)) fun {X X'} f =>
    DrinfeldCenter.hom_ext (hψ ((DrinfeldCenter.forget C.carrier).map f))⟩

section Associative

variable {C₁ C₂ C₃ E₁₂ E₂₃ W : FinTensorCat.{w, w, w + 1} k}
variable {T₁₂ : Product C₁ C₂ E₁₂} {T₂₃ : Product C₂ C₃ E₂₃} {T : Product C₁ E₂₃ W}
  {T' : Product E₁₂ C₃ W}

/-- The computation behind `IsAssociative.nonempty_centerLift_iso`: for an associativity
constraint `φ` between presentations of `W` as `C₁ ⊠ (C₂ ⊠ C₃)` and as `(C₁ ⊠ C₂) ⊠ C₃`, the
morphism `x ⊠ 𝟙 ⟶ (x ⊠ 𝟙) ⊠ 𝟙` given by `φ` commutes, at the objects `c₁ ⊠ (c₂ ⊠ c₃)`, with
half-braidings of the two objects that are given on the generators by one family
`β₀ c₁ : x ⊗ c₁ ⟶ c₁ ⊗ x` and the unit constraints. -/
theorem comm_generators_of_isAssociative
    (φ : ∀ (c₁ : C₁.carrier) (c₂ : C₂.carrier) (c₃ : C₃.carrier),
      T.functor.obj (c₁, T₂₃.functor.obj (c₂, c₃)) ≅
        T'.functor.obj (T₁₂.functor.obj (c₁, c₂), c₃))
    (hφ : ∀ {c₁ c₁' : C₁.carrier} {c₂ c₂' : C₂.carrier} {c₃ c₃' : C₃.carrier}
        (f₁ : c₁ ⟶ c₁') (f₂ : c₂ ⟶ c₂') (f₃ : c₃ ⟶ c₃'),
        T.functor.map (Prod.mkHom f₁ (T₂₃.functor.map (Prod.mkHom f₂ f₃))) ≫
            (φ c₁' c₂' c₃').hom =
          (φ c₁ c₂ c₃).hom ≫
            T'.functor.map (Prod.mkHom (T₁₂.functor.map (Prod.mkHom f₁ f₂)) f₃))
    (hμ : ∀ (c₁ c₁' : C₁.carrier) (c₂ c₂' : C₂.carrier) (c₃ c₃' : C₃.carrier),
        μ T.functor (c₁, T₂₃.functor.obj (c₂, c₃)) (c₁', T₂₃.functor.obj (c₂', c₃')) ≫
            T.functor.map (Prod.mkHom (𝟙 (c₁ ⊗ c₁')) (μ T₂₃.functor (c₂, c₃) (c₂', c₃'))) ≫
              (φ (c₁ ⊗ c₁') (c₂ ⊗ c₂') (c₃ ⊗ c₃')).hom =
          ((φ c₁ c₂ c₃).hom ⊗ₘ (φ c₁' c₂' c₃').hom) ≫
            μ T'.functor (T₁₂.functor.obj (c₁, c₂), c₃) (T₁₂.functor.obj (c₁', c₂'), c₃') ≫
              T'.functor.map (Prod.mkHom (μ T₁₂.functor (c₁, c₂) (c₁', c₂')) (𝟙 (c₃ ⊗ c₃'))))
    {x : C₁.carrier} (β₀ : ∀ c₁ : C₁.carrier, x ⊗ c₁ ⟶ c₁ ⊗ x)
    (b₁₂ : HalfBraiding (T₁₂.functor.obj (x, 𝟙_ C₂.carrier)))
    (h₁₂ : ∀ (c₁ : C₁.carrier) (c₂ : C₂.carrier), (b₁₂.β (T₁₂.functor.obj (c₁, c₂))).hom =
      μ T₁₂.functor (x, 𝟙_ C₂.carrier) (c₁, c₂) ≫
        T₁₂.functor.map (Prod.mkHom (β₀ c₁) ((λ_ c₂).hom ≫ (ρ_ c₂).inv)) ≫
          δ T₁₂.functor (c₁, c₂) (x, 𝟙_ C₂.carrier))
    (bL : HalfBraiding (T.functor.obj (x, 𝟙_ E₂₃.carrier)))
    (hL : ∀ (c₁ : C₁.carrier) (e : E₂₃.carrier), (bL.β (T.functor.obj (c₁, e))).hom =
      μ T.functor (x, 𝟙_ E₂₃.carrier) (c₁, e) ≫
        T.functor.map (Prod.mkHom (β₀ c₁) ((λ_ e).hom ≫ (ρ_ e).inv)) ≫
          δ T.functor (c₁, e) (x, 𝟙_ E₂₃.carrier))
    (bR : HalfBraiding (T'.functor.obj (T₁₂.functor.obj (x, 𝟙_ C₂.carrier), 𝟙_ C₃.carrier)))
    (hR : ∀ (e : E₁₂.carrier) (c₃ : C₃.carrier), (bR.β (T'.functor.obj (e, c₃))).hom =
      μ T'.functor (T₁₂.functor.obj (x, 𝟙_ C₂.carrier), 𝟙_ C₃.carrier) (e, c₃) ≫
        T'.functor.map (Prod.mkHom (b₁₂.β e).hom ((λ_ c₃).hom ≫ (ρ_ c₃).inv)) ≫
          δ T'.functor (e, c₃) (T₁₂.functor.obj (x, 𝟙_ C₂.carrier), 𝟙_ C₃.carrier))
    (c₁ : C₁.carrier) (c₂ : C₂.carrier) (c₃ : C₃.carrier) :
    (T.functor.map (Prod.mkHom (𝟙 x) (ε T₂₃.functor)) ≫
          (φ x (𝟙_ C₂.carrier) (𝟙_ C₃.carrier)).hom) ▷
        T.functor.obj (c₁, T₂₃.functor.obj (c₂, c₃)) ≫
        (bR.β (T.functor.obj (c₁, T₂₃.functor.obj (c₂, c₃)))).hom =
      (bL.β (T.functor.obj (c₁, T₂₃.functor.obj (c₂, c₃)))).hom ≫
        T.functor.obj (c₁, T₂₃.functor.obj (c₂, c₃)) ◁
          (T.functor.map (Prod.mkHom (𝟙 x) (ε T₂₃.functor)) ≫
            (φ x (𝟙_ C₂.carrier) (𝟙_ C₃.carrier)).hom) := by
  rw [← cancel_mono ((φ c₁ c₂ c₃).hom ▷ _), Category.assoc, Category.assoc, ← bR.naturality,
    ← tensorHom_def_assoc, ← tensorHom_def']
  have key₂ : (φ (c₁ ⊗ x) (c₂ ⊗ 𝟙_ C₂.carrier) (c₃ ⊗ 𝟙_ C₃.carrier)).hom ≫
      T'.functor.map (Prod.mkHom (δ T₁₂.functor (c₁, c₂) (x, 𝟙_ C₂.carrier))
        (𝟙 (c₃ ⊗ 𝟙_ C₃.carrier))) ≫
      δ T'.functor (T₁₂.functor.obj (c₁, c₂), c₃)
        (T₁₂.functor.obj (x, 𝟙_ C₂.carrier), 𝟙_ C₃.carrier) =
      T.functor.map (Prod.mkHom (𝟙 (c₁ ⊗ x))
        (δ T₂₃.functor (c₂, c₃) (𝟙_ C₂.carrier, 𝟙_ C₃.carrier))) ≫
      δ T.functor (c₁, T₂₃.functor.obj (c₂, c₃))
        (x, T₂₃.functor.obj (𝟙_ C₂.carrier, 𝟙_ C₃.carrier)) ≫
      ((φ c₁ c₂ c₃).hom ⊗ₘ (φ x (𝟙_ C₂.carrier) (𝟙_ C₃.carrier)).hom) := by
    have h := hμ c₁ x c₂ (𝟙_ C₂.carrier) c₃ (𝟙_ C₃.carrier)
    have h₁ : T.functor.map (Prod.mkHom (𝟙 (c₁ ⊗ x))
          (δ T₂₃.functor (c₂, c₃) (𝟙_ C₂.carrier, 𝟙_ C₃.carrier))) ≫
        T.functor.map (Prod.mkHom (𝟙 (c₁ ⊗ x))
          (μ T₂₃.functor (c₂, c₃) (𝟙_ C₂.carrier, 𝟙_ C₃.carrier))) = 𝟙 _ := by
      rw [← T.functor.map_comp]
      simp only [prod_comp, Category.comp_id, Functor.Monoidal.δ_μ]
      exact T.functor.map_id _
    have h₂ : T'.functor.map (Prod.mkHom (μ T₁₂.functor (c₁, c₂) (x, 𝟙_ C₂.carrier))
          (𝟙 (c₃ ⊗ 𝟙_ C₃.carrier))) ≫
        T'.functor.map (Prod.mkHom (δ T₁₂.functor (c₁, c₂) (x, 𝟙_ C₂.carrier))
          (𝟙 (c₃ ⊗ 𝟙_ C₃.carrier))) = 𝟙 _ := by
      rw [← T'.functor.map_comp]
      simp only [prod_comp, Category.comp_id, Functor.Monoidal.μ_δ]
      exact T'.functor.map_id _
    calc (φ (c₁ ⊗ x) (c₂ ⊗ 𝟙_ C₂.carrier) (c₃ ⊗ 𝟙_ C₃.carrier)).hom ≫
          T'.functor.map (Prod.mkHom (δ T₁₂.functor (c₁, c₂) (x, 𝟙_ C₂.carrier))
            (𝟙 (c₃ ⊗ 𝟙_ C₃.carrier))) ≫
          δ T'.functor (T₁₂.functor.obj (c₁, c₂), c₃)
            (T₁₂.functor.obj (x, 𝟙_ C₂.carrier), 𝟙_ C₃.carrier)
        = T.functor.map (Prod.mkHom (𝟙 (c₁ ⊗ x))
              (δ T₂₃.functor (c₂, c₃) (𝟙_ C₂.carrier, 𝟙_ C₃.carrier))) ≫
            δ T.functor (c₁, T₂₃.functor.obj (c₂, c₃))
              (x, T₂₃.functor.obj (𝟙_ C₂.carrier, 𝟙_ C₃.carrier)) ≫
            (μ T.functor (c₁, T₂₃.functor.obj (c₂, c₃))
                (x, T₂₃.functor.obj (𝟙_ C₂.carrier, 𝟙_ C₃.carrier)) ≫
              T.functor.map (Prod.mkHom (𝟙 (c₁ ⊗ x))
                (μ T₂₃.functor (c₂, c₃) (𝟙_ C₂.carrier, 𝟙_ C₃.carrier))) ≫
              (φ (c₁ ⊗ x) (c₂ ⊗ 𝟙_ C₂.carrier) (c₃ ⊗ 𝟙_ C₃.carrier)).hom) ≫
            T'.functor.map (Prod.mkHom (δ T₁₂.functor (c₁, c₂) (x, 𝟙_ C₂.carrier))
              (𝟙 (c₃ ⊗ 𝟙_ C₃.carrier))) ≫
            δ T'.functor (T₁₂.functor.obj (c₁, c₂), c₃)
              (T₁₂.functor.obj (x, 𝟙_ C₂.carrier), 𝟙_ C₃.carrier) := by
          simp only [Category.assoc]
          rw [Functor.Monoidal.δ_μ_assoc, reassoc_of% h₁]
      _ = _ := by
          rw [h]
          simp only [Category.assoc]
          rw [reassoc_of% h₂, Functor.Monoidal.μ_δ, Category.comp_id]
  rw [hR, h₁₂, hL]
  have e₁ : T'.functor.map (Prod.mkHom (μ T₁₂.functor (x, 𝟙_ C₂.carrier) (c₁, c₂) ≫
        T₁₂.functor.map (Prod.mkHom (β₀ c₁) ((λ_ c₂).hom ≫ (ρ_ c₂).inv)) ≫
          δ T₁₂.functor (c₁, c₂) (x, 𝟙_ C₂.carrier)) ((λ_ c₃).hom ≫ (ρ_ c₃).inv)) =
      T'.functor.map (Prod.mkHom (μ T₁₂.functor (x, 𝟙_ C₂.carrier) (c₁, c₂))
        (𝟙 (𝟙_ C₃.carrier ⊗ c₃))) ≫
      T'.functor.map (Prod.mkHom (T₁₂.functor.map (Prod.mkHom (β₀ c₁)
        ((λ_ c₂).hom ≫ (ρ_ c₂).inv))) ((λ_ c₃).hom ≫ (ρ_ c₃).inv)) ≫
      T'.functor.map (Prod.mkHom (δ T₁₂.functor (c₁, c₂) (x, 𝟙_ C₂.carrier))
        (𝟙 (c₃ ⊗ 𝟙_ C₃.carrier))) := by
    rw [← T'.functor.map_comp, ← T'.functor.map_comp]
    congr 1
    simp
  have core : T.functor.map (Prod.mkHom (𝟙 x) (ε T₂₃.functor)) ▷
        T.functor.obj (c₁, T₂₃.functor.obj (c₂, c₃)) ≫
      μ T.functor (x, T₂₃.functor.obj (𝟙_ C₂.carrier, 𝟙_ C₃.carrier))
        (c₁, T₂₃.functor.obj (c₂, c₃)) ≫
      T.functor.map (Prod.mkHom (𝟙 (x ⊗ c₁))
        (μ T₂₃.functor (𝟙_ C₂.carrier, 𝟙_ C₃.carrier) (c₂, c₃))) ≫
      T.functor.map (Prod.mkHom (β₀ c₁) (T₂₃.functor.map
        (Prod.mkHom ((λ_ c₂).hom ≫ (ρ_ c₂).inv) ((λ_ c₃).hom ≫ (ρ_ c₃).inv)))) ≫
      T.functor.map (Prod.mkHom (𝟙 (c₁ ⊗ x))
        (δ T₂₃.functor (c₂, c₃) (𝟙_ C₂.carrier, 𝟙_ C₃.carrier))) ≫
      δ T.functor (c₁, T₂₃.functor.obj (c₂, c₃))
        (x, T₂₃.functor.obj (𝟙_ C₂.carrier, 𝟙_ C₃.carrier)) =
      μ T.functor (x, 𝟙_ E₂₃.carrier) (c₁, T₂₃.functor.obj (c₂, c₃)) ≫
        T.functor.map (Prod.mkHom (β₀ c₁) ((λ_ (T₂₃.functor.obj (c₂, c₃))).hom ≫
          (ρ_ (T₂₃.functor.obj (c₂, c₃))).inv)) ≫
          δ T.functor (c₁, T₂₃.functor.obj (c₂, c₃)) (x, 𝟙_ E₂₃.carrier) ≫
            T.functor.obj (c₁, T₂₃.functor.obj (c₂, c₃)) ◁
              T.functor.map (Prod.mkHom (𝟙 x) (ε T₂₃.functor)) := by
    have hu : T₂₃.functor.map
          (Prod.mkHom ((λ_ c₂).hom ≫ (ρ_ c₂).inv) ((λ_ c₃).hom ≫ (ρ_ c₃).inv)) =
        T₂₃.functor.map (Prod.mkHom (λ_ c₂).hom (λ_ c₃).hom) ≫
          T₂₃.functor.map (Prod.mkHom (ρ_ c₂).inv (ρ_ c₃).inv) := by
      rw [← T₂₃.functor.map_comp]
      rfl
    have n₁ : T.functor.map (Prod.mkHom (𝟙 x) (ε T₂₃.functor)) ▷
          T.functor.obj (c₁, T₂₃.functor.obj (c₂, c₃)) ≫
        μ T.functor (x, T₂₃.functor.obj (𝟙_ C₂.carrier, 𝟙_ C₃.carrier))
          (c₁, T₂₃.functor.obj (c₂, c₃)) =
        μ T.functor (x, 𝟙_ E₂₃.carrier) (c₁, T₂₃.functor.obj (c₂, c₃)) ≫
          T.functor.map (Prod.mkHom (𝟙 x ▷ c₁) (ε T₂₃.functor ▷ T₂₃.functor.obj (c₂, c₃))) :=
      μ_natural_left T.functor (Prod.mkHom (𝟙 x) (ε T₂₃.functor))
        ((c₁, T₂₃.functor.obj (c₂, c₃)) : C₁.carrier × E₂₃.carrier)
    have n₂ : δ T.functor (c₁, T₂₃.functor.obj (c₂, c₃)) (x, 𝟙_ E₂₃.carrier) ≫
          T.functor.obj (c₁, T₂₃.functor.obj (c₂, c₃)) ◁
            T.functor.map (Prod.mkHom (𝟙 x) (ε T₂₃.functor)) =
        T.functor.map (Prod.mkHom (c₁ ◁ 𝟙 x) (T₂₃.functor.obj (c₂, c₃) ◁ ε T₂₃.functor)) ≫
          δ T.functor (c₁, T₂₃.functor.obj (c₂, c₃))
            (x, T₂₃.functor.obj (𝟙_ C₂.carrier, 𝟙_ C₃.carrier)) :=
      δ_natural_right T.functor ((c₁, T₂₃.functor.obj (c₂, c₃)) : C₁.carrier × E₂₃.carrier)
        (Prod.mkHom (𝟙 x) (ε T₂₃.functor))
    rw [reassoc_of% n₁, n₂]
    simp only [← Functor.map_comp_assoc]
    congr 2
    refine congrArg _ (CategoryTheory.Prod.hom_ext ?_ ?_)
    · simp
    · simp [hu]
  rw [e₁, ← whiskerRight_comp_tensorHom_assoc, ← whiskerLeft_comp_tensorHom]
  simp only [Category.assoc]
  rw [← reassoc_of% (hμ x c₁ (𝟙_ C₂.carrier) c₂ (𝟙_ C₃.carrier) c₃),
    ← reassoc_of% (hφ (β₀ c₁) ((λ_ c₂).hom ≫ (ρ_ c₂).inv) ((λ_ c₃).hom ≫ (ρ_ c₃).inv)), key₂,
    ← reassoc_of% core]

/-- For presentations of `W` as `C₁ ⊠ (C₂ ⊠ C₃)` and as `(C₁ ⊠ C₂) ⊠ C₃` identified by the
associativity constraint, the functor `X ↦ X ⊠ 𝟙` from the Drinfeld centre of `C₁` to that of
`W` is isomorphic to the composite of the functors `X ↦ X ⊠ 𝟙` to the Drinfeld centre of
`C₁ ⊠ C₂` and `Y ↦ Y ⊠ 𝟙` from there to that of `W`. -/
theorem IsAssociative.nonempty_centerLift_iso (h : IsAssociative T₁₂ T₂₃ T T') :
    Nonempty (T.centerLift ≅ T₁₂.centerLift ⋙ T'.centerLift) := by
  obtain ⟨φ, hφ, hμ, -⟩ := h
  let g : ∀ X : DrinfeldCenter C₁.carrier,
      T.functor.obj ((DrinfeldCenter.forget C₁.carrier).obj X, 𝟙_ E₂₃.carrier) ≅
        T'.functor.obj (T₁₂.functor.obj ((DrinfeldCenter.forget C₁.carrier).obj X,
          𝟙_ C₂.carrier), 𝟙_ C₃.carrier) := fun X =>
    T.functor.mapIso (Iso.prod (Iso.refl _) (Functor.Monoidal.εIso T₂₃.functor)) ≪≫
      φ _ (𝟙_ C₂.carrier) (𝟙_ C₃.carrier)
  have hcomm : ∀ (X : DrinfeldCenter C₁.carrier) (w : W.carrier),
      (g X).hom ▷ w ≫ ((T'.centerLiftBraiding (T₁₂.centerLift.obj X)).β w).hom =
        ((T.centerLiftBraiding X).β w).hom ≫ w ◁ (g X).hom := by
    intro X w
    refine T.isRexDense.halfBraiding_comm W.tensor_bilinear (T.centerLiftBraiding X)
      (T'.centerLiftBraiding (T₁₂.centerLift.obj X)) (g X).hom (fun ⟨c₁, e⟩ => ?_) w
    obtain ⟨⟨c₂, c₃⟩, π, hπ⟩ := T₂₃.isRexDense.1 e
    have := (T.isDeligneTensorProduct.isRightExactBilinear.1 c₁).preservesEpimorphisms
    have h₁ : Epi (T.functor.map (Prod.mkHom (𝟙 c₁) π)) :=
      inferInstanceAs (Epi (((Functor.curry.obj T.functor).obj c₁).map π))
    have := (W.tensor_bilinear.1 (T.functor.obj
      ((DrinfeldCenter.forget C₁.carrier).obj X, 𝟙_ E₂₃.carrier))).preservesEpimorphisms
    have : Epi (T.functor.obj ((DrinfeldCenter.forget C₁.carrier).obj X, 𝟙_ E₂₃.carrier) ◁
        T.functor.map (Prod.mkHom (𝟙 c₁) π)) :=
      inferInstanceAs (Epi ((tensorLeft _).map (T.functor.map (Prod.mkHom (𝟙 c₁) π))))
    exact halfBraiding_comm_of_epi (fun f => (T.centerLiftBraiding X).naturality f)
      (fun f => (T'.centerLiftBraiding (T₁₂.centerLift.obj X)).naturality f) (g X).hom
      (T.functor.map (Prod.mkHom (𝟙 c₁) π))
      (comm_generators_of_isAssociative φ hφ hμ (fun c => (DrinfeldCenter.halfBraiding X c).hom)
        (T₁₂.centerLiftBraiding X) (T₁₂.centerLiftBraiding_β_hom X) (T.centerLiftBraiding X)
        (T.centerLiftBraiding_β_hom X) (T'.centerLiftBraiding (T₁₂.centerLift.obj X))
        (fun e c₃ => T'.centerLiftBraiding_β_hom (T₁₂.centerLift.obj X) e c₃) c₁ c₂ c₃)
  let γ : ∀ X : DrinfeldCenter C₁.carrier,
      T.centerLift.obj X ⟶ (T₁₂.centerLift ⋙ T'.centerLift).obj X := fun X =>
    DrinfeldCenter.homMk (X := T.centerLift.obj X)
      (Y := T'.centerLift.obj (T₁₂.centerLift.obj X)) (g X).hom (hcomm X)
  have hγ : ∀ X, IsIso (γ X) := fun X =>
    have : IsIso ((DrinfeldCenter.forget W.carrier).map (γ X)) :=
      inferInstanceAs (IsIso (g X).hom)
    isIso_of_reflects_iso _ (DrinfeldCenter.forget W.carrier)
  refine ⟨NatIso.ofComponents (fun X => @asIso _ _ _ _ (γ X) (hγ X)) fun {X X'} f =>
    DrinfeldCenter.hom_ext ?_⟩
  change T.functor.map (Prod.mkHom ((DrinfeldCenter.forget C₁.carrier).map f)
      (𝟙 (𝟙_ E₂₃.carrier))) ≫ (g X').hom =
    (g X).hom ≫ T'.functor.map (Prod.mkHom (T₁₂.functor.map
      (Prod.mkHom ((DrinfeldCenter.forget C₁.carrier).map f) (𝟙 (𝟙_ C₂.carrier))))
        (𝟙 (𝟙_ C₃.carrier)))
  have h₁ := hφ ((DrinfeldCenter.forget C₁.carrier).map f) (𝟙 (𝟙_ C₂.carrier))
    (𝟙 (𝟙_ C₃.carrier))
  have h₂ : T₂₃.functor.map (Prod.mkHom (𝟙 (𝟙_ C₂.carrier)) (𝟙 (𝟙_ C₃.carrier))) = 𝟙 _ :=
    T₂₃.functor.map_id _
  rw [h₂] at h₁
  dsimp only [g, Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom,
    Functor.Monoidal.εIso_hom]
  rw [Category.assoc, ← h₁, ← T.functor.map_comp_assoc, ← T.functor.map_comp_assoc]
  simp

end Associative

end FinTensorCat.Product

end TensorCat
