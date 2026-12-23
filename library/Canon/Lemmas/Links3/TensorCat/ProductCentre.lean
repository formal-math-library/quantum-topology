import Canon.Lemmas.PrTensor.DeligneKellyGenerators
import Canon.Lemmas.TensorCat.TCSep.CenterDense
import Canon.PrTensor.Cells

/-!
# Half-braidings in a Deligne–Kelly product of tensor categories

Let `T` present the tensor category `E` as the Deligne–Kelly product of `C` and `D`.  A
half-braiding of an object `x` of `C × D` gives isomorphisms of `T x` with the objects `T y`; by
the universal property they extend to a half-braiding of `T x` in `E`.

* `PrTensor.TensCat.Product.exists_halfBraiding`: the extension.
* `PrTensor.TensCat.Product.comm_of_app`: a morphism of `E` commutes with two half-braidings as
  soon as it does at the objects `T y`.
-/

universe u

namespace PrTensor.TensCat.Product

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {k : Type u} [Field k] {C D E : TensCat k} (T : TensCat.Product C D E)

/-- Natural families of morphisms between cocontinuous linear functors that agree at the objects
`T y` agree. -/
theorem ext_app {G G' : E.carrier ⥤ E.carrier} (hG : IsCocontinuousLinear k G)
    (hG' : IsCocontinuousLinear k G') (θ θ' : ∀ q, G.obj q ⟶ G'.obj q)
    (hθ : ∀ {q q' : E.carrier} (f : q ⟶ q'), G.map f ≫ θ q' = θ q ≫ G'.map f)
    (hθ' : ∀ {q q' : E.carrier} (f : q ⟶ q'), G.map f ≫ θ' q' = θ' q ≫ G'.map f)
    (h : ∀ y, θ (T.functor.obj y) = θ' (T.functor.obj y)) (q : E.carrier) : θ q = θ' q := by
  have := T.isDeligneKellyProduct.isLocallyPresentable
  exact congrArg (fun t => NatTrans.app t q) (T.isDeligneKellyProduct.natTrans_ext hG hG'
    (γ := { app := θ, naturality := fun _ _ => hθ })
    (γ' := { app := θ', naturality := fun _ _ => hθ' }) fun m n => h (m, n))

/-- A morphism commutes with two half-braidings as soon as it does at the objects `T y`. -/
theorem comm_of_app {z z' : E.carrier} (h : HalfBraiding z) (h' : HalfBraiding z') (f : z ⟶ z')
    (hf : ∀ y, f ▷ T.functor.obj y ≫ (h'.β (T.functor.obj y)).hom =
      (h.β (T.functor.obj y)).hom ≫ T.functor.obj y ◁ f) (q : E.carrier) :
    f ▷ q ≫ (h'.β q).hom = (h.β q).hom ≫ q ◁ f := by
  have hT := E.isPrTensor.isCocontinuousBilinear_curriedTensor
  refine T.ext_app (hT.1 z) (hT.2 z') (fun q => f ▷ q ≫ (h'.β q).hom)
    (fun q => (h.β q).hom ≫ q ◁ f) (fun {q q'} g => ?_) (fun {q q'} g => ?_) hf q
  · change z ◁ g ≫ f ▷ q' ≫ _ = (f ▷ q ≫ _) ≫ g ▷ z'
    rw [whisker_exchange_assoc, HalfBraiding.naturality, Category.assoc]
  · change z ◁ g ≫ _ ≫ q' ◁ f = (_ ≫ q ◁ f) ≫ g ▷ z'
    rw [HalfBraiding.naturality_assoc, ← whisker_exchange, Category.assoc]

section Hexagon

variable {M : Type*} [Category M] [MonoidalCategory M] {z : M} {ψ : ∀ q, z ⊗ q ⟶ q ⊗ z}
  (hψ : ∀ {q q' : M} (f : q ⟶ q'), z ◁ f ≫ ψ q' = ψ q ≫ f ▷ z)

include hψ

/-- The composite side of the hexagon is natural in the second object. -/
private theorem hexagon_right (q : M) {q' q'' : M} (f : q' ⟶ q'') :
    z ◁ (q ◁ f) ≫ (α_ z q q'').inv ≫ ψ q ▷ q'' ≫ (α_ q z q'').hom ≫ q ◁ ψ q'' ≫
        (α_ q q'' z).inv =
      ((α_ z q q').inv ≫ ψ q ▷ q' ≫ (α_ q z q').hom ≫ q ◁ ψ q' ≫ (α_ q q' z).inv) ≫
        (q ◁ f) ▷ z := by
  simp only [Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hψ,
    MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle]

/-- The composite side of the hexagon is natural in the first object. -/
private theorem hexagon_left {q₁ q₂ : M} (f : q₁ ⟶ q₂) (q' : M) :
    z ◁ (f ▷ q') ≫ (α_ z q₂ q').inv ≫ ψ q₂ ▷ q' ≫ (α_ q₂ z q').hom ≫ q₂ ◁ ψ q' ≫
        (α_ q₂ q' z).inv =
      ((α_ z q₁ q').inv ≫ ψ q₁ ▷ q' ≫ (α_ q₁ z q').hom ≫ q₁ ◁ ψ q' ≫ (α_ q₁ q' z).inv) ≫
        (f ▷ q') ▷ z := by
  simp only [Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, hψ,
    comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left]

end Hexagon

/-- A half-braiding of an object `x` of `C × D` extends to a half-braiding of `T x`. -/
theorem exists_halfBraiding {x : C.carrier × D.carrier} (b : HalfBraiding x) :
    ∃ h : HalfBraiding (T.functor.obj x),
      ∀ y, h.β (T.functor.obj y) = TensorCat.imageHalfBraiding T.functor b y := by
  have := T.isDeligneKellyProduct.isLocallyPresentable
  have hT := E.isPrTensor.isCocontinuousBilinear_curriedTensor
  obtain ⟨φ, hφ⟩ := T.isDeligneKellyProduct.exists_iso_app (hT.1 (T.functor.obj x))
    (hT.2 (T.functor.obj x)) (fun c d => TensorCat.imageHalfBraiding T.functor b (c, d))
    (fun {m m' n n'} f g => by
      have h := TensorCat.imageHalfBraiding_naturality T.functor b (Prod.mkHom f g)
      have e : T.functor.map (Prod.mkHom f g) =
          ((Functor.curry.obj T.functor).map f).app n ≫
            ((Functor.curry.obj T.functor).obj m').map g := by
        change _ = T.functor.map (Prod.mkHom f (𝟙 n)) ≫ T.functor.map (Prod.mkHom (𝟙 m') g)
        rw [← T.functor.map_comp]
        congr 1
        exact Prod.hom_ext (Category.comp_id f).symm (Category.id_comp g).symm
      rw [e] at h
      exact h)
  have hφ' : ∀ y, φ.hom.app (T.functor.obj y) = (TensorCat.imageHalfBraiding T.functor b y).hom :=
    fun y => hφ y.1 y.2
  let z := T.functor.obj x
  have hnat : ∀ {q q' : E.carrier} (f : q ⟶ q'),
      z ◁ f ≫ φ.hom.app q' = φ.hom.app q ≫ f ▷ z := fun f => φ.hom.naturality f
  refine ⟨{ β := fun q => φ.app q, monoidal := fun q q' => ?_, naturality := fun f => hnat f },
    fun y => Iso.ext (hφ' y)⟩
  let r (q q' : E.carrier) := (α_ z q q').inv ≫ φ.hom.app q ▷ q' ≫ (α_ q z q').hom ≫
    q ◁ φ.hom.app q' ≫ (α_ q q' z).inv
  have h₀ : ∀ y y', φ.hom.app (T.functor.obj y ⊗ T.functor.obj y') =
      r (T.functor.obj y) (T.functor.obj y') := fun y y' => by
    calc
      φ.hom.app (T.functor.obj y ⊗ T.functor.obj y') =
          (φ.hom.app (T.functor.obj y ⊗ T.functor.obj y') ≫ μ T.functor y y' ▷ z) ≫
            δ T.functor y y' ▷ z :=
        ((Category.assoc _ _ _).trans ((congrArg (φ.hom.app _ ≫ ·)
          (Functor.Monoidal.whiskerRight_μ_δ T.functor y y' z)).trans (Category.comp_id _))).symm
      _ = z ◁ μ T.functor y y' ≫ (TensorCat.imageHalfBraiding T.functor b (y ⊗ y')).hom ≫
            δ T.functor y y' ▷ z := by
        rw [← hnat, Category.assoc, ← hφ']
      _ = r (T.functor.obj y) (T.functor.obj y') := by
        rw [TensorCat.imageHalfBraiding_tensor T.functor b y y', ← hφ', ← hφ']
  have h₁ : ∀ y q', φ.hom.app (T.functor.obj y ⊗ q') = r (T.functor.obj y) q' := fun y =>
    T.ext_app ((hT.1 _).comp k (hT.1 z)) ((hT.1 _).comp k (hT.2 z)) _ _
      (fun f => hnat _) (fun f => hexagon_right hnat (T.functor.obj y) f) (fun y' => h₀ y y')
  exact T.ext_app ((hT.2 q').comp k (hT.1 z)) ((hT.2 q').comp k (hT.2 z))
    (fun q => φ.hom.app (q ⊗ q')) (fun q => r q q') (fun f => hnat _)
    (fun f => hexagon_left hnat f q') (fun y => h₁ y q') q

end PrTensor.TensCat.Product
