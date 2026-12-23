/-
The tensor category on the relative Deligne–Kelly tensor product of two central algebras.
-/
import Canon.Lemmas.PrTensor.BalancedMultiTransformations
import Canon.Lemmas.PrTensor.CompositeBalancedProduct
import Canon.Lemmas.PrTensor.Tensor
import Canon.Lemmas.PrTensor.TensorTransport

/-!
# The tensor product of a composite of central algebras

Let `C` be an `A₁`–`A₂`-central algebra, `D` an `A₂`–`A₃`-central algebra and `b : C × D → P`
a relative Deligne–Kelly tensor product over `A₂`.

* `PrTensor.CentralAlg.ProductTensor b`: a functor of two variables on `P`, cocontinuous and
  linear in each, with `(c₁ ⊠ d₁, c₂ ⊠ d₂) ↦ (c₁ ⊗ c₂) ⊠ (d₁ ⊗ d₂)`, compatibly with the
  balancings; one exists (`ProductTensor.ofUniversal`).
* `PrTensor.CentralAlg.ProductTensor.toTensCat`: it makes `P` a tensor category in which
  `(c, d) ↦ c ⊠ d` is monoidal.
-/

universe u

namespace PrTensor

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Prod MonoidalLeftAction MonoidalRightAction

namespace CentralAlg

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal
attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction

variable {k : Type u} [Field k] {A₁ A₂ A₃ : BrTensCat k} {C : CentralAlg A₁ A₂}
  {D : CentralAlg A₂ A₃}
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
variable (b : TensorCat.BalancedFunctor k A₂.carrier C.carrier D.carrier P)

/-- The balancing at `a` as a family of morphisms of the objects `c ⊠ d`. -/
noncomputable abbrev balancingHom (a : A₂.carrier) (c : C.carrier) (d : D.carrier) :
    (Functor.uncurry.obj b.functor).obj (c ⊗ (C.right.obj a).1, d) ⟶
      (Functor.uncurry.obj b.functor).obj (c, (D.left.obj a).1 ⊗ d) :=
  (b.balancing c a d).hom

/-- A morphism of pairs with identity second component. -/
theorem uncurry_map_fst {c c' : C.carrier} (f : c ⟶ c') (d : D.carrier) :
    (Functor.uncurry.obj b.functor).map (f ×ₘ 𝟙 d) = (b.functor.map f).app d :=
  (congrArg ((b.functor.map f).app d ≫ ·) ((b.functor.obj c').map_id d)).trans
    (Category.comp_id _)

/-- A morphism of pairs with identity first component. -/
theorem uncurry_map_snd (c : C.carrier) {d d' : D.carrier} (g : d ⟶ d') :
    (Functor.uncurry.obj b.functor).map (𝟙 c ×ₘ g) = (b.functor.obj c).map g :=
  (congrArg (fun t => NatTrans.app t d ≫ (b.functor.obj c).map g) (b.functor.map_id c)).trans
    (Category.id_comp _)

/-- The balancing commutes with morphisms of pairs. -/
theorem map_comp_balancingHom (a : A₂.carrier) {c c' : C.carrier} {d d' : D.carrier}
    (f : c ⟶ c') (g : d ⟶ d') :
    (Functor.uncurry.obj b.functor).map (f ▷ (C.right.obj a).1 ×ₘ g) ≫ balancingHom b a c' d' =
      balancingHom b a c d ≫
        (Functor.uncurry.obj b.functor).map (f ×ₘ (D.left.obj a).1 ◁ g) :=
  (Transport.square₂ (balancing_hom_comp_map b f a d)
    (balancing_hom_comp_map' b c' a g).symm).symm

/-- A tensor product for the objects `c ⊠ d`: a functor of two variables on `P`, cocontinuous
and linear in each, whose values at pairs of such objects are their componentwise products,
compatibly with morphisms and with the balancing in either variable. -/
structure ProductTensor where
  /-- The functor of two variables. -/
  tensor : P ⥤ P ⥤ P
  /-- It is cocontinuous and linear in each variable. -/
  isCocontinuousBilinear : IsCocontinuousBilinear k tensor
  /-- Its values at pairs of objects `c ⊠ d`. -/
  iso (X Y : C.carrier × D.carrier) :
    (tensor.obj ((Functor.uncurry.obj b.functor).obj X)).obj
        ((Functor.uncurry.obj b.functor).obj Y) ≅
      (Functor.uncurry.obj b.functor).obj (X ⊗ Y)
  /-- The values are natural in the first variable. -/
  naturality {X X' : C.carrier × D.carrier} (f : X ⟶ X') (Y : C.carrier × D.carrier) :
    (tensor.map ((Functor.uncurry.obj b.functor).map f)).app
        ((Functor.uncurry.obj b.functor).obj Y) ≫ (iso X' Y).hom =
      (iso X Y).hom ≫ (Functor.uncurry.obj b.functor).map (f ▷ Y)
  /-- The values are natural in the second variable. -/
  naturality' (X : C.carrier × D.carrier) {Y Y' : C.carrier × D.carrier} (g : Y ⟶ Y') :
    (tensor.obj ((Functor.uncurry.obj b.functor).obj X)).map
        ((Functor.uncurry.obj b.functor).map g) ≫ (iso X Y').hom =
      (iso X Y).hom ≫ (Functor.uncurry.obj b.functor).map (X ◁ g)
  /-- The balancing in the first variable passes the second through the half-braiding of
  `C`. -/
  balancing (a : A₂.carrier) (c : C.carrier) (d : D.carrier) (Y : C.carrier × D.carrier) :
    (tensor.map (balancingHom b a c d)).app ((Functor.uncurry.obj b.functor).obj Y) ≫
        (iso (c, (D.left.obj a).1 ⊗ d) Y).hom =
      (iso (c ⊗ (C.right.obj a).1, d) Y).hom ≫
        Transport.word (Functor.uncurry.obj b.functor) (balancingHom b a)
          ((α_ c (C.right.obj a).1 Y.1).hom ≫ c ◁ ((C.right.obj a).2.β Y.1).hom ≫
            (α_ c Y.1 (C.right.obj a).1).inv)
          (α_ (D.left.obj a).1 d Y.2).inv
  /-- The balancing in the second variable passes the first through the half-braiding of
  `D`. -/
  balancing' (X : C.carrier × D.carrier) (a : A₂.carrier) (c : C.carrier) (d : D.carrier) :
    (tensor.obj ((Functor.uncurry.obj b.functor).obj X)).map (balancingHom b a c d) ≫
        (iso X (c, (D.left.obj a).1 ⊗ d)).hom =
      (iso X (c ⊗ (C.right.obj a).1, d)).hom ≫
        Transport.word (Functor.uncurry.obj b.functor) (balancingHom b a)
          (α_ X.1 c (C.right.obj a).1).inv
          ((α_ (D.left.obj a).1 X.2 d).inv ≫ ((D.left.obj a).2.β X.2).hom ▷ d ≫
            (α_ X.2 (D.left.obj a).1 d).hom)

/-- A word at the balancing, unfolded. -/
theorem word_balancingHom {X c : C.carrier} {d Y : D.carrier} (a : A₂.carrier)
    (f : X ⟶ c ⊗ (C.right.obj a).1) (g : (D.left.obj a).1 ⊗ d ⟶ Y) :
    Transport.word (Functor.uncurry.obj b.functor) (balancingHom b a) f g =
      (b.functor.map f).app d ≫ (b.balancing c a d).hom ≫ (b.functor.obj c).map g :=
  congr_arg₂ (fun s t => s ≫ (b.balancing c a d).hom ≫ t) (uncurry_map_fst b f d)
    (uncurry_map_snd b c g)

/-- A relative Deligne–Kelly tensor product carries a tensor product for the objects
`c ⊠ d`. -/
noncomputable def ProductTensor.ofUniversal (hb : IsRelativeDeligneKellyProduct k b) :
    ProductTensor b :=
  haveI := hb.isLocallyPresentable
  let R := doublyBalancedProduct b hb.isCocontinuousBilinear
  { tensor := R.extend₂ hb hb
    isCocontinuousBilinear := R.isCocontinuousBilinear_extend₂ hb hb
    iso := fun X Y => R.extend₂Iso hb hb X.1 X.2 Y.1 Y.2
    naturality := fun {X X'} f Y =>
      (congrArg (fun t => NatTrans.app t _ ≫ _) ((R.extend₂ hb hb).map_comp _ _)).trans
        (Transport.square₂ (R.extend₂Iso_naturality_fst hb hb f.1 X.2 Y.1 Y.2).symm
          (R.extend₂Iso_naturality_snd hb hb X'.1 f.2 Y.1 Y.2).symm).symm
    naturality' := fun X {Y Y'} g =>
      (congrArg (· ≫ _) (((R.extend₂ hb hb).obj _).map_comp _ _)).trans
        (Transport.square₂ (R.extend₂Iso_naturality_fst' hb hb X.1 X.2 g.1 Y.2).symm
          (R.extend₂Iso_naturality_snd' hb hb X.1 X.2 Y'.1 g.2).symm).symm
    balancing := fun a c d Y => by
      rw [word_balancingHom]
      exact R.extend₂Iso_balancing hb hb c a d Y.1 Y.2
    balancing' := fun X a c d => by
      rw [word_balancingHom]
      exact (R.extend₂Iso_balancing' hb hb X.1 X.2 c a d).trans
        (congrArg (_ ≫ ·) (productBalancing'_hom b X.1 X.2 c a d)) }

namespace ProductTensor

variable {b} (R : ProductTensor b) (hb : IsRelativeDeligneKellyProduct k b)

include hb

/-- The tensor product is associative, compatibly with the associators of `C` and `D`. -/
theorem exists_associator :
    ∃ φ : bifunctorComp₁₂ R.tensor R.tensor ≅ bifunctorComp₂₃ R.tensor R.tensor,
      ∀ X Y Z, (Transport.assocApp R.tensor φ ((Functor.uncurry.obj b.functor).obj X)
          ((Functor.uncurry.obj b.functor).obj Y) ((Functor.uncurry.obj b.functor).obj Z)).hom =
        (Transport.assocIso R.tensor (Functor.uncurry.obj b.functor) R.iso X Y Z).hom := by
  have := hb.isLocallyPresentable
  have hT := R.isCocontinuousBilinear
  let T := R.tensor
  obtain ⟨φ, hφ⟩ := exists_iso₃ hb hb hb (F₁ := bifunctorComp₁₂ T T)
    (F₂ := bifunctorComp₂₃ T T)
    (fun z => ⟨fun x => (hT.1 x).comp k (hT.2 z), fun y => (hT.2 y).comp k (hT.2 z)⟩)
    (fun x y => hT.1 _)
    (fun z => ⟨fun x => (hT.2 z).comp k (hT.1 x), fun y => hT.2 _⟩)
    (fun x y => (hT.1 y).comp k (hT.1 x))
    (fun m n m' n' m'' n'' =>
      Transport.assocIso T (Functor.uncurry.obj b.functor) R.iso (m, n) (m', n') (m'', n''))
    (fun {m₁ m₂} f n m' n' m'' n'' => by
      have h := Transport.assocIso_naturality₁ T (Functor.uncurry.obj b.functor) R.iso
        R.naturality (f ×ₘ 𝟙 n) (m', n') (m'', n'')
      rw [uncurry_map_fst] at h
      exact h)
    (fun m {n₁ n₂} g m' n' m'' n'' => by
      have h := Transport.assocIso_naturality₁ T (Functor.uncurry.obj b.functor) R.iso
        R.naturality (𝟙 m ×ₘ g) (m', n') (m'', n'')
      rw [uncurry_map_snd] at h
      exact h)
    (fun m a n m' n' m'' n'' => Transport.assoc_word₁ T _ R.iso (balancingHom b a)
      (map_comp_balancingHom b a) R.naturality (R.balancing a) m n (m', n') (m'', n''))
    (fun m n {m₁ m₂} f n' m'' n'' => by
      have h := Transport.assocIso_naturality₂ T (Functor.uncurry.obj b.functor) R.iso
        R.naturality R.naturality' (m, n) (f ×ₘ 𝟙 n') (m'', n'')
      rw [uncurry_map_fst] at h
      exact h)
    (fun m n m' {n₁ n₂} g m'' n'' => by
      have h := Transport.assocIso_naturality₂ T (Functor.uncurry.obj b.functor) R.iso
        R.naturality R.naturality' (m, n) (𝟙 m' ×ₘ g) (m'', n'')
      rw [uncurry_map_snd] at h
      exact h)
    (fun m n m' a n' m'' n'' => Transport.assoc_word₂ T _ R.iso (balancingHom b a)
      (map_comp_balancingHom b a) R.naturality R.naturality' (R.balancing a)
      (fun X => R.balancing' X a) (m, n) m' n' (m'', n''))
    (fun m n m' n' {m₁ m₂} f n'' => by
      have h := Transport.assocIso_naturality₃ T (Functor.uncurry.obj b.functor) R.iso
        R.naturality' (m, n) (m', n') (f ×ₘ 𝟙 n'')
      rw [uncurry_map_fst] at h
      exact h)
    (fun m n m' n' m'' {n₁ n₂} g => by
      have h := Transport.assocIso_naturality₃ T (Functor.uncurry.obj b.functor) R.iso
        R.naturality' (m, n) (m', n') (𝟙 m'' ×ₘ g)
      rw [uncurry_map_snd] at h
      exact h)
    (fun m n m' n' m'' a n'' => Transport.assoc_word₃ T _ R.iso (balancingHom b a)
      (map_comp_balancingHom b a) R.naturality' (fun X => R.balancing' X a) (m, n) (m', n')
      m'' n'')
  exact ⟨φ, fun X Y Z => hφ X.1 X.2 Y.1 Y.2 Z.1 Z.2⟩

/-- The object `𝟙 ⊠ 𝟙` is a left unit. -/
theorem exists_leftUnitor :
    ∃ e : R.tensor.obj ((Functor.uncurry.obj b.functor).obj (𝟙_ _)) ≅ 𝟭 P,
      ∀ X, e.hom.app ((Functor.uncurry.obj b.functor).obj X) =
        (R.iso (𝟙_ _) X).hom ≫ (Functor.uncurry.obj b.functor).map (λ_ X).hom := by
  have := hb.isLocallyPresentable
  have nat : ∀ {Y Y' : C.carrier × D.carrier} (g : Y ⟶ Y'),
      (R.tensor.obj _).map ((Functor.uncurry.obj b.functor).map g) ≫
          (R.iso (𝟙_ _) Y').hom ≫ (Functor.uncurry.obj b.functor).map (λ_ Y').hom =
        ((R.iso (𝟙_ _) Y).hom ≫ (Functor.uncurry.obj b.functor).map (λ_ Y).hom) ≫
          (Functor.uncurry.obj b.functor).map g := fun g =>
    Transport.square₂ (R.naturality' (𝟙_ _) g)
      (by simp only [← Functor.map_comp, leftUnitor_naturality])
  obtain ⟨e, he⟩ := PrTensorLemmas.exists_natIso_balanced hb (R.isCocontinuousBilinear.1 _)
    (isCocontinuousLinear_id k)
    (fun m n => R.iso (𝟙_ _) (m, n) ≪≫ (Functor.uncurry.obj b.functor).mapIso (λ_ (m, n)))
    (fun m {n n'} g => by
      have h := nat (𝟙 m ×ₘ g)
      rw [uncurry_map_snd] at h
      exact h)
    (fun {m m'} f n => by
      have h := nat (f ×ₘ 𝟙 n)
      rw [uncurry_map_fst] at h
      exact h)
    (fun m a n => Transport.leftUnit_word R.tensor _ R.iso (balancingHom b a)
      (map_comp_balancingHom b a) (fun X => R.balancing' X a) m n)
  exact ⟨e, fun X => he X.1 X.2⟩

/-- The object `𝟙 ⊠ 𝟙` is a right unit. -/
theorem exists_rightUnitor :
    ∃ e : R.tensor.flip.obj ((Functor.uncurry.obj b.functor).obj (𝟙_ _)) ≅ 𝟭 P,
      ∀ X, e.hom.app ((Functor.uncurry.obj b.functor).obj X) =
        (R.iso X (𝟙_ _)).hom ≫ (Functor.uncurry.obj b.functor).map (ρ_ X).hom := by
  have := hb.isLocallyPresentable
  have nat : ∀ {Y Y' : C.carrier × D.carrier} (g : Y ⟶ Y'),
      (R.tensor.map ((Functor.uncurry.obj b.functor).map g)).app _ ≫
          (R.iso Y' (𝟙_ _)).hom ≫ (Functor.uncurry.obj b.functor).map (ρ_ Y').hom =
        ((R.iso Y (𝟙_ _)).hom ≫ (Functor.uncurry.obj b.functor).map (ρ_ Y).hom) ≫
          (Functor.uncurry.obj b.functor).map g := fun g =>
    Transport.square₂ (R.naturality g (𝟙_ _))
      (by simp only [← Functor.map_comp, rightUnitor_naturality])
  obtain ⟨e, he⟩ := PrTensorLemmas.exists_natIso_balanced hb (R.isCocontinuousBilinear.2 _)
    (isCocontinuousLinear_id k)
    (fun m n => R.iso (m, n) (𝟙_ _) ≪≫ (Functor.uncurry.obj b.functor).mapIso (ρ_ (m, n)))
    (fun m {n n'} g => by
      have h := nat (𝟙 m ×ₘ g)
      rw [uncurry_map_snd] at h
      exact h)
    (fun {m m'} f n => by
      have h := nat (f ×ₘ 𝟙 n)
      rw [uncurry_map_fst] at h
      exact h)
    (fun m a n => Transport.rightUnit_word R.tensor _ R.iso (balancingHom b a)
      (map_comp_balancingHom b a) (R.balancing a) m n)
  exact ⟨e, fun X => he X.1 X.2⟩

/-- The associativity isomorphism of the tensor product. -/
noncomputable def associator :
    bifunctorComp₁₂ R.tensor R.tensor ≅ bifunctorComp₂₃ R.tensor R.tensor :=
  (R.exists_associator hb).choose

/-- The associativity isomorphism at the objects `c ⊠ d` is that of `C × D`. -/
theorem associator_app (X Y Z : C.carrier × D.carrier) :
    (Transport.assocApp R.tensor (R.associator hb) ((Functor.uncurry.obj b.functor).obj X)
        ((Functor.uncurry.obj b.functor).obj Y) ((Functor.uncurry.obj b.functor).obj Z)).hom =
      (Transport.assocIso R.tensor (Functor.uncurry.obj b.functor) R.iso X Y Z).hom :=
  (R.exists_associator hb).choose_spec X Y Z

/-- The left unit isomorphism of the tensor product. -/
noncomputable def leftUnitor :
    R.tensor.obj ((Functor.uncurry.obj b.functor).obj (𝟙_ _)) ≅ 𝟭 P :=
  (R.exists_leftUnitor hb).choose

/-- The left unit isomorphism at the objects `c ⊠ d` is that of `C × D`. -/
theorem leftUnitor_app (X : C.carrier × D.carrier) :
    (R.leftUnitor hb).hom.app ((Functor.uncurry.obj b.functor).obj X) =
      (R.iso (𝟙_ _) X).hom ≫ (Functor.uncurry.obj b.functor).map (λ_ X).hom :=
  (R.exists_leftUnitor hb).choose_spec X

/-- The right unit isomorphism of the tensor product. -/
noncomputable def rightUnitor :
    R.tensor.flip.obj ((Functor.uncurry.obj b.functor).obj (𝟙_ _)) ≅ 𝟭 P :=
  (R.exists_rightUnitor hb).choose

/-- The right unit isomorphism at the objects `c ⊠ d` is that of `C × D`. -/
theorem rightUnitor_app (X : C.carrier × D.carrier) :
    (R.rightUnitor hb).hom.app ((Functor.uncurry.obj b.functor).obj X) =
      (R.iso X (𝟙_ _)).hom ≫ (Functor.uncurry.obj b.functor).map (ρ_ X).hom :=
  (R.exists_rightUnitor hb).choose_spec X

/-- The associativity isomorphism satisfies the pentagon. -/
theorem pentagon (w x y z : P) :
    let T := R.tensor
    let α := Transport.assocApp T (R.associator hb)
    (T.map (α w x y).hom).app z ≫ (α w ((T.obj x).obj y) z).hom ≫ (T.obj w).map (α x y z).hom =
      (α ((T.obj w).obj x) y z).hom ≫ (α w x ((T.obj y).obj z)).hom := by
  intro T α
  have := hb.isLocallyPresentable
  have hT : IsCocontinuousBilinear k T := R.isCocontinuousBilinear
  have n₁ : ∀ {x₁ x₂ : P} (f : x₁ ⟶ x₂) (y z : P),
      (T.map ((T.map f).app y)).app z ≫ (α x₂ y z).hom =
        (α x₁ y z).hom ≫ (T.map f).app ((T.obj y).obj z) :=
    Transport.assocApp_naturality₁ (R.associator hb)
  have n₂ : ∀ (x : P) {y₁ y₂ : P} (g : y₁ ⟶ y₂) (z : P),
      (T.map ((T.obj x).map g)).app z ≫ (α x y₂ z).hom =
        (α x y₁ z).hom ≫ (T.obj x).map ((T.map g).app z) :=
    Transport.assocApp_naturality₂ (R.associator hb)
  have n₃ : ∀ (x y : P) {z₁ z₂ : P} (h : z₁ ⟶ z₂),
      (T.obj ((T.obj x).obj y)).map h ≫ (α x y z₂).hom =
        (α x y z₁).hom ≫ (T.obj x).map ((T.obj y).map h) :=
    Transport.assocApp_naturality₃ (R.associator hb)
  let l (w x y z : P) := (T.map (α w x y).hom).app z ≫ (α w ((T.obj x).obj y) z).hom ≫
    (T.obj w).map (α x y z).hom
  let r (w x y z : P) := (α ((T.obj w).obj x) y z).hom ≫ (α w x ((T.obj y).obj z)).hom
  let U := Functor.uncurry.obj b.functor
  have h₀ : ∀ A B X Y, l (U.obj A) (U.obj B) (U.obj X) (U.obj Y) =
      r (U.obj A) (U.obj B) (U.obj X) (U.obj Y) :=
    Transport.pentagon T U R.iso R.naturality R.naturality' (R.associator hb)
      (R.associator_app hb)
  have h₁ : ∀ A B X z, l (U.obj A) (U.obj B) (U.obj X) z =
      r (U.obj A) (U.obj B) (U.obj X) z := fun A B X =>
    hb.hom_ext_app (hT.1 _) (((hT.1 _).comp k (hT.1 _)).comp k (hT.1 _))
      (θ := { app := fun z => l (U.obj A) (U.obj B) (U.obj X) z
              naturality := fun z z' f => by
                dsimp [l]
                simp [reassoc_of% n₃, ← Functor.map_comp, n₃, NatTrans.naturality_assoc] })
      (θ' := { app := fun z => r (U.obj A) (U.obj B) (U.obj X) z
               naturality := fun z z' f => by
                dsimp [r]
                simp [reassoc_of% n₃, n₃] })
      (fun m n => h₀ A B X (m, n))
  have h₂ : ∀ A B y z, l (U.obj A) (U.obj B) y z = r (U.obj A) (U.obj B) y z := fun A B y z =>
    hb.hom_ext_app ((hT.1 _).comp k (hT.2 z)) (((hT.2 z).comp k (hT.1 _)).comp k (hT.1 _))
      (θ := { app := fun y => l (U.obj A) (U.obj B) y z
              naturality := fun y y' f => by
                dsimp [l]
                rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, n₃, Functor.map_comp,
                  NatTrans.comp_app, Category.assoc, reassoc_of% n₂, ← Functor.map_comp, n₂,
                  Functor.map_comp]
                simp only [Category.assoc] })
      (θ' := { app := fun y => r (U.obj A) (U.obj B) y z
               naturality := fun y y' f => by
                dsimp [r]
                simp [reassoc_of% n₂, n₃] })
      (fun m n => h₁ A B (m, n) z) y
  have h₃ : ∀ A x y z, l (U.obj A) x y z = r (U.obj A) x y z := fun A x y z =>
    hb.hom_ext_app (((hT.1 _).comp k (hT.2 y)).comp k (hT.2 z)) ((hT.2 _).comp k (hT.1 _))
      (θ := { app := fun x => l (U.obj A) x y z
              naturality := fun x x' f => by
                dsimp [l]
                rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, n₂, Functor.map_comp,
                  NatTrans.comp_app, Category.assoc, reassoc_of% n₂, ← Functor.map_comp, n₁,
                  Functor.map_comp]
                simp only [Category.assoc] })
      (θ' := { app := fun x => r (U.obj A) x y z
               naturality := fun x x' f => by
                dsimp [r]
                simp [reassoc_of% n₁, n₂] })
      (fun m n => h₂ A (m, n) y z) x
  exact hb.hom_ext_app (((hT.2 x).comp k (hT.2 y)).comp k (hT.2 z)) (hT.2 _)
    (θ := { app := fun w => l w x y z
            naturality := fun w w' f => by
              dsimp [l]
              rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, n₁, Functor.map_comp,
                NatTrans.comp_app, Category.assoc, reassoc_of% n₁, ← NatTrans.naturality]
              simp only [Category.assoc] })
    (θ' := { app := fun w => r w x y z
             naturality := fun w w' f => by
              dsimp [r]
              simp [reassoc_of% n₁, n₁] })
    (fun m n => h₃ (m, n) x y z) w

/-- The unit isomorphisms satisfy the triangle. -/
theorem triangle (x y : P) :
    let T := R.tensor
    let o := (Functor.uncurry.obj b.functor).obj (𝟙_ (C.carrier × D.carrier))
    (Transport.assocApp T (R.associator hb) x o y).hom ≫
        (T.obj x).map ((R.leftUnitor hb).hom.app y) =
      (T.map ((R.rightUnitor hb).hom.app x)).app y := by
  intro T o
  have := hb.isLocallyPresentable
  have hT : IsCocontinuousBilinear k T := R.isCocontinuousBilinear
  let U := Functor.uncurry.obj b.functor
  let l (x y : P) := (Transport.assocApp T (R.associator hb) x o y).hom ≫
    (T.obj x).map ((R.leftUnitor hb).hom.app y)
  let r (x y : P) := (T.map ((R.rightUnitor hb).hom.app x)).app y
  have h₀ : ∀ X Y, l (U.obj X) (U.obj Y) = r (U.obj X) (U.obj Y) := fun X Y =>
    Transport.triangle T U R.iso R.naturality R.naturality' (R.associator hb)
      (R.associator_app hb) (fun q => (R.leftUnitor hb).app q)
      (fun q => (R.rightUnitor hb).app q) (R.leftUnitor_app hb) (R.rightUnitor_app hb) X Y
  have h₁ : ∀ X y, l (U.obj X) y = r (U.obj X) y := fun X =>
    hb.hom_ext_app (hT.1 _) (hT.1 _)
      (θ := { app := fun y => l (U.obj X) y
              naturality := fun y y' f =>
                Transport.square₂ (Transport.assocApp_naturality₃ (R.associator hb) _ _ f)
                  (((T.obj _).map_comp _ _).symm.trans
                    ((congrArg (T.obj _).map ((R.leftUnitor hb).hom.naturality f)).trans
                      ((T.obj _).map_comp _ _))) })
      (θ' := T.map ((R.rightUnitor hb).hom.app (U.obj X)))
      (fun m n => h₀ X (m, n))
  exact hb.hom_ext_app ((hT.2 o).comp k (hT.2 y)) (hT.2 y)
    (θ := { app := fun x => l x y
            naturality := fun x x' f =>
              Transport.square₂ (Transport.assocApp_naturality₁ (R.associator hb) f _ _)
                ((T.map f).naturality _).symm })
    (θ' := { app := fun x => r x y
             naturality := fun x x' f =>
              congrArg (fun t => NatTrans.app t y) ((T.map_comp _ _).symm.trans
                ((congrArg T.map ((R.rightUnitor hb).hom.naturality f)).trans
                  (T.map_comp _ _))) })
    (fun m n => h₁ (m, n) y) x

/-- The monoidal structure on the relative tensor product, with unit `𝟙 ⊠ 𝟙`. -/
@[instance_reducible]
noncomputable def monoidalCategory : MonoidalCategory P :=
  letI : MonoidalCategoryStruct P :=
    { tensorObj := fun x y => (R.tensor.obj x).obj y
      whiskerLeft := fun x _ _ g => (R.tensor.obj x).map g
      whiskerRight := fun f y => (R.tensor.map f).app y
      tensorHom := fun f g => (R.tensor.map f).app _ ≫ (R.tensor.obj _).map g
      tensorUnit := (Functor.uncurry.obj b.functor).obj (𝟙_ _)
      associator := fun x y z => Transport.assocApp R.tensor (R.associator hb) x y z
      leftUnitor := fun x => (R.leftUnitor hb).app x
      rightUnitor := fun x => (R.rightUnitor hb).app x }
  { tensorHom_def := fun f g => rfl
    id_tensorHom_id := fun X Y => by
      change (R.tensor.map (𝟙 X)).app Y ≫ (R.tensor.obj X).map (𝟙 Y) = 𝟙 _
      simp
    tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => by
      change ((R.tensor.map f₁).app _ ≫ (R.tensor.obj _).map f₂) ≫
          (R.tensor.map g₁).app _ ≫ (R.tensor.obj _).map g₂ =
        (R.tensor.map (f₁ ≫ g₁)).app _ ≫ (R.tensor.obj _).map (f₂ ≫ g₂)
      simp
    whiskerLeft_id := fun X Y => (R.tensor.obj X).map_id Y
    id_whiskerRight := fun X Y =>
      (congrArg (fun t => NatTrans.app t Y) (R.tensor.map_id X)).trans (NatTrans.id_app _ _)
    associator_naturality := fun f₁ f₂ f₃ => by
      change ((R.tensor.map ((R.tensor.map f₁).app _ ≫ (R.tensor.obj _).map f₂)).app _ ≫
          (R.tensor.obj _).map f₃) ≫ (Transport.assocApp R.tensor (R.associator hb) _ _ _).hom =
        (Transport.assocApp R.tensor (R.associator hb) _ _ _).hom ≫
          (R.tensor.map f₁).app _ ≫
            (R.tensor.obj _).map ((R.tensor.map f₂).app _ ≫ (R.tensor.obj _).map f₃)
      rw [Functor.map_comp, NatTrans.comp_app, Category.assoc, Category.assoc,
        Transport.assocApp_naturality₃, Transport.assocApp_naturality₂_assoc,
        Transport.assocApp_naturality₁_assoc, Functor.map_comp]
    leftUnitor_naturality := fun f => (R.leftUnitor hb).hom.naturality f
    rightUnitor_naturality := fun f => (R.rightUnitor hb).hom.naturality f
    pentagon := R.pentagon hb
    triangle := R.triangle hb }

/-- The monoidal structure is that of a tensor category in the presentable setting. -/
theorem isPrTensor :
    letI := R.monoidalCategory hb
    IsPrTensor k P := by
  let := R.monoidalCategory hb
  have h₁ := R.isCocontinuousBilinear.1
  have h₂ := R.isCocontinuousBilinear.2
  have hp : MonoidalPreadditive P :=
    { whiskerLeft_zero := fun {X Y Z} => by
        have := (h₁ X).1
        exact (R.tensor.obj X).map_zero _ _
      zero_whiskerRight := fun {X Y Z} => by
        have := (h₂ X).1
        exact (R.tensor.flip.obj X).map_zero _ _
      whiskerLeft_add := fun {X Y Z} f g => (h₁ X).1.map_add
      add_whiskerRight := fun {X Y Z} f g => (h₂ X).1.map_add }
  exact
    { locallyPresentable := hb.isLocallyPresentable
      monoidalPreadditiveB := hp
      monoidalLinear :=
        { whiskerLeft_smul := fun X _ _ r f => (h₁ X).2.1.map_smul f r
          smul_whiskerRight := fun r _ _ f X => (h₂ X).2.1.map_smul f r }
      preservesColimits_tensorLeft := fun x => (h₁ x).2.2
      preservesColimits_tensorRight := fun x => (h₂ x).2.2 }

/-- The tensor category on the relative tensor product. -/
noncomputable def toTensCat : TensCat k where
  carrier := P
  monoidal := R.monoidalCategory hb
  isPrTensor := R.isPrTensor hb

/-- The functor `(c, d) ↦ c ⊠ d` is monoidal, its multiplication being the isomorphism of
the tensor product. -/
@[instance_reducible]
noncomputable def monoidalUncurry :
    letI := R.monoidalCategory hb
    (Functor.uncurry.obj b.functor).Monoidal :=
  letI := R.monoidalCategory hb
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := R.iso
      μIso_hom_natural_left := fun f Y => R.naturality f Y
      μIso_hom_natural_right := fun X g => R.naturality' X g
      associativity := fun X Y Z =>
        (Transport.assocApp_comp_rightWay R.tensor (Functor.uncurry.obj b.functor) R.iso
          (R.associator hb) (R.associator_app hb) X Y Z).symm
      left_unitality := fun X => by
        refine (R.leftUnitor_app hb X).trans ?_
        rw [Iso.refl_hom, id_whiskerRight, Category.id_comp]
      right_unitality := fun X => by
        refine (R.rightUnitor_app hb X).trans ?_
        rw [Iso.refl_hom, whiskerLeft_id, Category.id_comp] }

end ProductTensor

end CentralAlg

end PrTensor
