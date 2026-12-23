import Canon.RepresentationTheory.QuantumGroup.LusztigForm.FrobeniusBialgebra
import Canon.CategoryTheory.Monoidal.Fusion.Braided
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

noncomputable section

namespace KleinTwistedModel

open CategoryTheory MonoidalCategory BialgebraRep
open scoped TensorProduct

/-- The Klein four-group `ℤ/2 × ℤ/2`, written multiplicatively.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1, pdf p. 91.
-/
abbrev Klein : Type := Multiplicative (ZMod 2 × ZMod 2)

/-- The group algebra `ℚ[K]` of the Klein four-group, a cocommutative bialgebra.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, pdf p. 109.
-/
abbrev UK : Type := MonoidAlgebra ℚ Klein

/-- The generator `a = (1, 0)` of the Klein four-group.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1, pdf p. 91.
-/
def ga : Klein := Multiplicative.ofAdd (1, 0)

/-- The generator `b = (0, 1)` of the Klein four-group.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1, pdf p. 91.
-/
def gb : Klein := Multiplicative.ofAdd (0, 1)

/-- `a² = 1`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1, pdf p. 91.
-/
theorem ga_mul_self : ga * ga = 1 := rfl

/-- `b² = 1`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1, pdf p. 91.
-/
theorem gb_mul_self : gb * gb = 1 := rfl

/-- The action of a group element `g` on a representation `X` of `ℚ[K]`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, pdf p. 109.
-/
abbrev act (X : BialgebraRep ℚ UK) (g : Klein) : Module.End ℚ X :=
  X.ρ (MonoidAlgebra.single g 1)

/-- An involution acts as an involution.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, pdf p. 109.
-/
theorem act_act (X : BialgebraRep ℚ UK) {g : Klein} (hg : g * g = 1) (x : X) :
    act X g (act X g x) = x := by
  rw [← Module.End.mul_apply, ← map_mul, MonoidAlgebra.single_mul_single, hg, one_mul,
    ← MonoidAlgebra.one_def, map_one, Module.End.one_apply]

/-- A group element acts by an operator commuting with the whole action (`ℚ[K]` is commutative).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, pdf p. 109.
-/
theorem act_ρ (X : BialgebraRep ℚ UK) (g : Klein) (u : UK) (x : X) :
    act X g (X.ρ u x) = X.ρ u (act X g x) := by
  rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]

/-- A morphism of representations commutes with the action of a group element.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, pdf p. 109.
-/
theorem hom_act {X Y : BialgebraRep ℚ UK} (f : X ⟶ Y) (g : Klein) (x : X) :
    f.toLinearMap (act X g x) = act Y g (f.toLinearMap x) :=
  LinearMap.congr_fun (f.comm (MonoidAlgebra.single g 1)) x

/-- On `X ⊗ Y` a group element acts diagonally (it is grouplike).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, pdf p. 109.
-/
theorem act_tmul (X Y : BialgebraRep ℚ UK) (g : Klein) (x : X) (y : Y) :
    act (X ⊗ Y) g (x ⊗ₜ[ℚ] y) = act X g x ⊗ₜ[ℚ] act Y g y := by
  simp only [act, tensorObj_ρ]
  simp
  rfl

/-- The projection `Q_g = (1 - g) / 2` onto the `g`-odd part.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1, pdf p. 91.
-/
def proj (X : BialgebraRep ℚ UK) (g : Klein) : Module.End ℚ X :=
  (2⁻¹ : ℚ) • (1 - act X g)

/-- `Q_g x = (x - g x) / 2`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1, pdf p. 91.
-/
theorem proj_apply (X : BialgebraRep ℚ UK) (g : Klein) (x : X) :
    proj X g x = (2⁻¹ : ℚ) • (x - act X g x) := rfl

/-- The twisted flip `x ⊗ y ↦ y ⊗ x - 2 Q_b y ⊗ Q_a x`, as a linear map.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1 (ii), pdf p. 91.
-/
def twist (X Y : BialgebraRep ℚ UK) : X ⊗[ℚ] Y →ₗ[ℚ] X ⊗[ℚ] Y :=
  LinearMap.id - (2 : ℚ) • TensorProduct.map (proj X ga) (proj Y gb)

/-- The twist on a pure tensor.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1 (ii), pdf p. 91.
-/
theorem twist_tmul (X Y : BialgebraRep ℚ UK) (x : X) (y : Y) :
    twist X Y (x ⊗ₜ[ℚ] y) = x ⊗ₜ[ℚ] y - (2 : ℚ) • (proj X ga x ⊗ₜ[ℚ] proj Y gb y) := rfl

/-- The twist is an involution (`Q_a`, `Q_b` are idempotent).
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1 (ii), pdf p. 91.
-/
theorem twist_involutive (X Y : BialgebraRep ℚ UK) : Function.Involutive (twist X Y) := by
  have h : twist X Y ∘ₗ twist X Y = LinearMap.id := by
    refine TensorProduct.ext' fun x y => ?_
    simp only [LinearMap.comp_apply, twist_tmul, map_sub, map_smul, LinearMap.id_apply,
      proj_apply, TensorProduct.tmul_sub, TensorProduct.sub_tmul, TensorProduct.tmul_smul,
      ← TensorProduct.smul_tmul', act_act X ga_mul_self, act_act Y gb_mul_self]
    module
  exact fun t => LinearMap.congr_fun h t

/-- The twist commutes with the action of `ℚ[K]` on `X ⊗ Y`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1 (ii), pdf p. 91.
-/
theorem twist_comm (X Y : BialgebraRep ℚ UK) (u : UK) (t : X ⊗[ℚ] Y) :
    twist X Y ((X ⊗ Y).ρ u t) = (X ⊗ Y).ρ u (twist X Y t) := by
  have key (s : UK ⊗[ℚ] UK) : twist X Y ∘ₗ
      Module.endTensorEndAlgHom (S := ℚ) (Algebra.TensorProduct.map X.ρ Y.ρ s) =
      Module.endTensorEndAlgHom (S := ℚ) (Algebra.TensorProduct.map X.ρ Y.ρ s) ∘ₗ
        twist X Y := by
    induction s using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
    | add s t hs ht => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]
    | tmul b c =>
      refine TensorProduct.ext' (R := ℚ) fun (x : X) (y : Y) => ?_
      simp only [Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
        LinearMap.coe_comp, Function.comp_apply, TensorProduct.AlgebraTensorModule.map_tmul,
        twist_tmul, map_sub, map_smul, proj_apply, act_ρ]
  exact LinearMap.congr_fun (key (Coalgebra.comul u)) t

/-- The twisted braiding `c_{X,Y} : X ⊗ Y ≅ Y ⊗ X`, `x ⊗ y ↦ y ⊗ x - 2 Q_b y ⊗ Q_a x`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1 (ii), pdf p. 91.
-/
def twistedFlip (X Y : BialgebraRep ℚ UK) : X ⊗ Y ≅ Y ⊗ X :=
  isoMk (X := X.tensor Y) (Y := Y.tensor X)
    ((LinearEquiv.ofInvolutive (twist X Y) (twist_involutive X Y)).trans
      (TensorProduct.comm ℚ X Y)) fun u => by
    refine LinearMap.ext fun t => ?_
    have h2 := LinearMap.congr_fun ((flipIso X Y).hom.comm u) (twist X Y t)
    change TensorProduct.comm ℚ X Y (twist X Y ((X ⊗ Y).ρ u t)) =
      (Y ⊗ X).ρ u (TensorProduct.comm ℚ X Y (twist X Y t))
    exact (congrArg (TensorProduct.comm ℚ X Y) (twist_comm X Y u t)).trans h2

/-- The twisted braiding on a pure tensor.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1 (ii), pdf p. 91.
-/
theorem twistedFlip_hom_tmul (X Y : BialgebraRep ℚ UK) (x : X) (y : Y) :
    (twistedFlip X Y).hom.toLinearMap (x ⊗ₜ[ℚ] y) =
      y ⊗ₜ[ℚ] x - (2 : ℚ) • (proj Y gb y ⊗ₜ[ℚ] proj X ga x) := by
  change TensorProduct.comm ℚ X Y (twist X Y (x ⊗ₜ[ℚ] y)) = _
  simp [twist_tmul]

/-- On `X ⊗ Y`, `Q_g (x ⊗ y) = (x ⊗ y - g x ⊗ g y) / 2`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1, pdf p. 91.
-/
theorem proj_tmul (X Y : BialgebraRep ℚ UK) (g : Klein) (x : X) (y : Y) :
    proj (X ⊗ Y) g (x ⊗ₜ[ℚ] y) =
      (2⁻¹ : ℚ) • (x ⊗ₜ[ℚ] y - act X g x ⊗ₜ[ℚ] act Y g y) :=
  congrArg (fun t => (2⁻¹ : ℚ) • (x ⊗ₜ[ℚ] y - t)) (act_tmul X Y g x y)

/-- A morphism of representations commutes with `Q_g`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1, pdf p. 91.
-/
theorem hom_proj {X Y : BialgebraRep ℚ UK} (f : X ⟶ Y) (g : Klein) (x : X) :
    f.toLinearMap (proj X g x) = proj Y g (f.toLinearMap x) := by
  rw [proj_apply, proj_apply, map_smul, map_sub, hom_act]

/-- Composition of morphisms, on vectors.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, pdf p. 109.
-/
theorem comp_apply' {X Y Z : BialgebraRep ℚ UK} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g).toLinearMap x = g.toLinearMap (f.toLinearMap x) := rfl

/-- The left whiskering `X ◁ f` on a pure tensor.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, pdf p. 109.
-/
theorem whiskerLeft_tmul (X : BialgebraRep ℚ UK) {Y Z : BialgebraRep ℚ UK} (f : Y ⟶ Z) (x : X)
    (y : Y) : (X ◁ f).toLinearMap (x ⊗ₜ[ℚ] y) = x ⊗ₜ[ℚ] f.toLinearMap y := rfl

/-- The right whiskering `f ▷ Z` on a pure tensor.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, pdf p. 109.
-/
theorem whiskerRight_tmul {X Y : BialgebraRep ℚ UK} (f : X ⟶ Y) (Z : BialgebraRep ℚ UK) (x : X)
    (z : Z) : (f ▷ Z).toLinearMap (x ⊗ₜ[ℚ] z) = f.toLinearMap x ⊗ₜ[ℚ] z := rfl

/-- The inverse associator on a pure tensor.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, pdf p. 109.
-/
theorem associator_inv_tmul (X Y Z : BialgebraRep ℚ UK) (x : X) (y : Y) (z : Z) :
    (α_ X Y Z).inv.toLinearMap (x ⊗ₜ[ℚ] (y ⊗ₜ[ℚ] z)) = (x ⊗ₜ[ℚ] y) ⊗ₜ[ℚ] z := rfl

/-- Naturality of the twisted braiding in its second variable.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1, pdf pp. 90–91.
-/
theorem twistedFlip_naturality_right (X : BialgebraRep ℚ UK) {Y Z : BialgebraRep ℚ UK}
    (f : Y ⟶ Z) : X ◁ f ≫ (twistedFlip X Z).hom = (twistedFlip X Y).hom ≫ f ▷ X :=
  Hom.ext <| TensorProduct.ext' fun x y => by
    change TensorProduct.comm ℚ X Z (twist X Z (x ⊗ₜ[ℚ] f.toLinearMap y)) =
      TensorProduct.map f.toLinearMap LinearMap.id
        (TensorProduct.comm ℚ X Y (twist X Y (x ⊗ₜ[ℚ] y)))
    simp only [twist_tmul, map_sub, map_smul, TensorProduct.comm_tmul, TensorProduct.map_tmul,
      LinearMap.id_apply, hom_proj]

/-- Naturality of the twisted braiding in its first variable.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1, pdf pp. 90–91.
-/
theorem twistedFlip_naturality_left {X Y : BialgebraRep ℚ UK} (f : X ⟶ Y)
    (Z : BialgebraRep ℚ UK) : f ▷ Z ≫ (twistedFlip Y Z).hom = (twistedFlip X Z).hom ≫ Z ◁ f :=
  Hom.ext <| TensorProduct.ext' fun x z => by
    change TensorProduct.comm ℚ Y Z (twist Y Z (f.toLinearMap x ⊗ₜ[ℚ] z)) =
      TensorProduct.map LinearMap.id f.toLinearMap
        (TensorProduct.comm ℚ X Z (twist X Z (x ⊗ₜ[ℚ] z)))
    simp only [twist_tmul, map_sub, map_smul, TensorProduct.comm_tmul, TensorProduct.map_tmul,
      LinearMap.id_apply, hom_proj]

/-- The first hexagon of the twisted braiding (the bicharacter is multiplicative in its second
variable).
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1, pdf pp. 90–91.
-/
theorem twistedFlip_hexagon_forward (X Y Z : BialgebraRep ℚ UK) :
    (α_ X Y Z).hom ≫ (twistedFlip X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      (twistedFlip X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (twistedFlip X Z).hom :=
  Hom.ext <| TensorProduct.ext_threefold fun x y z => by
    change TensorProduct.assoc ℚ Y Z X (TensorProduct.comm ℚ X (Y.carrier ⊗[ℚ] Z.carrier)
        (x ⊗ₜ[ℚ] (y ⊗ₜ[ℚ] z) - (2 : ℚ) • @TensorProduct.tmul ℚ _ X.carrier
          (Y.carrier ⊗[ℚ] Z.carrier) _ _ _ _ (proj X ga x) (proj (Y ⊗ Z) gb (y ⊗ₜ[ℚ] z)))) =
      TensorProduct.map LinearMap.id ((TensorProduct.comm ℚ X Z).toLinearMap ∘ₗ twist X Z)
        (TensorProduct.assoc ℚ Y X Z (TensorProduct.map
          ((TensorProduct.comm ℚ X Y).toLinearMap ∘ₗ twist X Y) LinearMap.id
          ((x ⊗ₜ[ℚ] y) ⊗ₜ[ℚ] z)))
    erw [proj_tmul Y Z gb y z]
    simp only [twist_tmul, TensorProduct.map_tmul, LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply, LinearMap.id_apply, map_sub, map_smul,
      TensorProduct.comm_tmul, TensorProduct.assoc_tmul, TensorProduct.tmul_sub,
      TensorProduct.sub_tmul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', proj_apply,
      act_act X ga_mul_self]
    module

/-- The second hexagon of the twisted braiding (the bicharacter is multiplicative in its first
variable).
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1, pdf pp. 90–91.
-/
theorem twistedFlip_hexagon_reverse (X Y Z : BialgebraRep ℚ UK) :
    (α_ X Y Z).inv ≫ (twistedFlip (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      X ◁ (twistedFlip Y Z).hom ≫ (α_ X Z Y).inv ≫ (twistedFlip X Z).hom ▷ Y :=
  Hom.ext <| TensorProduct.ext_threefold' fun x y z => by
    change (TensorProduct.assoc ℚ Z X Y).symm (TensorProduct.comm ℚ (X.carrier ⊗[ℚ] Y.carrier) Z
        ((x ⊗ₜ[ℚ] y) ⊗ₜ[ℚ] z - (2 : ℚ) • @TensorProduct.tmul ℚ _ (X.carrier ⊗[ℚ] Y.carrier)
          Z.carrier _ _ _ _ (proj (X ⊗ Y) ga (x ⊗ₜ[ℚ] y)) (proj Z gb z))) =
      TensorProduct.map ((TensorProduct.comm ℚ X Z).toLinearMap ∘ₗ twist X Z) LinearMap.id
        ((TensorProduct.assoc ℚ X Z Y).symm (TensorProduct.map LinearMap.id
          ((TensorProduct.comm ℚ Y Z).toLinearMap ∘ₗ twist Y Z)
          (x ⊗ₜ[ℚ] (y ⊗ₜ[ℚ] z))))
    erw [proj_tmul X Y ga x y]
    simp only [twist_tmul, TensorProduct.map_tmul, LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply, LinearMap.id_apply, map_sub, map_smul,
      TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul, TensorProduct.tmul_sub,
      TensorProduct.sub_tmul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', proj_apply,
      act_act Z gb_mul_self]
    module

/-- The representations of `ℚ[K]` with the twisted braiding: a type synonym of
`BialgebraRep ℚ ℚ[K]`, whose own braiding is the flip.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1, pdf pp. 90–91.
-/
def KleinRep : Type 1 := BialgebraRep ℚ UK

/-- The category structure of `KleinRep`, that of `BialgebraRep ℚ ℚ[K]`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, pdf p. 109.
-/
instance : Category KleinRep := inferInstanceAs (Category (BialgebraRep ℚ UK))

/-- `KleinRep` is preadditive.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, pdf p. 109.
-/
instance : Preadditive KleinRep := inferInstanceAs (Preadditive (BialgebraRep ℚ UK))

/-- `KleinRep` is `ℚ`-linear.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, pdf p. 109.
-/
instance : Linear ℚ KleinRep := inferInstanceAs (Linear ℚ (BialgebraRep ℚ UK))

/-- The monoidal structure of `KleinRep`, that of `BialgebraRep ℚ ℚ[K]`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, pdf p. 109.
-/
instance : MonoidalCategory KleinRep := inferInstanceAs (MonoidalCategory (BialgebraRep ℚ UK))

/-- The twisted braiding on `KleinRep`: `x ⊗ y ↦ y ⊗ x - 2 Q_b y ⊗ Q_a x`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1, pdf pp. 90–91.
-/
instance kleinBraided : BraidedCategory KleinRep where
  braiding X Y := twistedFlip X Y
  braiding_naturality_right X _ _ f := twistedFlip_naturality_right X f
  braiding_naturality_left f Z := twistedFlip_naturality_left f Z
  hexagon_forward X Y Z := twistedFlip_hexagon_forward X Y Z
  hexagon_reverse X Y Z := twistedFlip_hexagon_reverse X Y Z

/-- `KleinRep` as an object of `Pr ℚ` (locally presentable, `ℚ`-linear).
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.7,
pdf p. 21.
-/
abbrev kleinPr : Pr.{0, 0, 1} ℚ :=
  haveI : IsLocallyPresentable.{0} KleinRep := BialgebraRep.isLocallyPresentable UK ℚ
  ⟨KleinRep⟩

/-- `KleinRep` is a tensor category in `Pr ℚ`.
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.18,
pdf p. 24.
-/
instance kleinPr_isTensorCategory : Pr.IsTensorCategory ℚ kleinPr :=
  inferInstanceAs (Pr.IsTensorCategory ℚ (BialgebraRep.toPr UK ℚ))

/-- The group algebra `ℚ[ℤ/2]`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, pdf p. 109.
-/
abbrev UA : Type := MonoidAlgebra ℚ (Multiplicative (ZMod 2))

/-- `Rep(ℤ/2)` over `ℚ`, all representations, with the flip: a symmetric tensor category in
`Pr ℚ`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, pdf p. 109.
-/
abbrev repPr : Pr.{0, 0, 1} ℚ := BialgebraRep.toPr UA ℚ

/-- The projection `K → ℤ/2` onto the first factor (`a ↦ a`, `b ↦ 1`).
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1, pdf p. 91.
-/
def fstHom : Klein →* Multiplicative (ZMod 2) :=
  AddMonoidHom.toMultiplicative (AddMonoidHom.fst (ZMod 2) (ZMod 2))

/-- The projection `K → ℤ/2` onto the second factor (`a ↦ 1`, `b ↦ b`).
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1, pdf p. 91.
-/
def sndHom : Klein →* Multiplicative (ZMod 2) :=
  AddMonoidHom.toMultiplicative (AddMonoidHom.snd (ZMod 2) (ZMod 2))

/-- The bialgebra map `ℚ[K] → ℚ[ℤ/2]` of the first projection.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, pdf p. 109.
-/
abbrev pK : UK →ₐc[ℚ] UA := MonoidAlgebra.mapDomainBialgHom ℚ fstHom

/-- Restriction along `ℚ[K] → ℚ[ℤ/2]`: a representation of `ℤ/2` becomes one of `K` on which `b`
acts trivially.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, pdf p. 109.
-/
def inclF : (repPr : Type 1) ⥤ (kleinPr : Type 1) :=
  BialgebraRep.restrict (pK : UK →ₐ[ℚ] UA)

/-- `inclF` is monoidal (restriction along a bialgebra map).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, pdf p. 109.
-/
instance inclF_monoidal : inclF.Monoidal := BialgebraRep.restrictMonoidal pK

/-- On a restricted representation `b` acts trivially, so `Q_b = 0`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1, pdf p. 91.
-/
theorem proj_inclF_gb (X : BialgebraRep ℚ UA)
    (x : (BialgebraRep.restrict (pK : UK →ₐ[ℚ] UA)).obj X) :
    proj ((BialgebraRep.restrict (pK : UK →ₐ[ℚ] UA)).obj X) gb x = 0 := by
  have h : act ((BialgebraRep.restrict (pK : UK →ₐ[ℚ] UA)).obj X) gb = 1 := by
    change X.ρ (pK (MonoidAlgebra.single gb 1)) = 1
    rw [MonoidAlgebra.mapDomainBialgHom_single]
    have : fstHom gb = 1 := rfl
    rw [this, ← MonoidAlgebra.one_def, map_one]
  rw [proj_apply, h, Module.End.one_apply, sub_self, smul_zero]

/-- On two restricted representations the twist is the identity (`Q_b = 0` there).
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1, pdf p. 91.
-/
theorem twist_restrict (X Y : BialgebraRep ℚ UA) :
    twist ((BialgebraRep.restrict (pK : UK →ₐ[ℚ] UA)).obj X)
      ((BialgebraRep.restrict (pK : UK →ₐ[ℚ] UA)).obj Y) = LinearMap.id :=
  TensorProduct.ext' fun x y => by
    rw [twist_tmul, proj_inclF_gb, TensorProduct.tmul_zero, smul_zero, sub_zero,
      LinearMap.id_apply]

/-- `inclF` is braided: on its image the twisted braiding is the flip.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1, pdf p. 91.
-/
instance inclF_braided : inclF.Braided where
  braided X Y := by
    have h : Functor.LaxMonoidal.μ (BialgebraRep.restrict (pK : UK →ₐ[ℚ] UA)) X Y ≫
        (BialgebraRep.restrict (pK : UK →ₐ[ℚ] UA)).map (β_ X Y).hom =
        (twistedFlip ((BialgebraRep.restrict (pK : UK →ₐ[ℚ] UA)).obj X)
          ((BialgebraRep.restrict (pK : UK →ₐ[ℚ] UA)).obj Y)).hom ≫
          Functor.LaxMonoidal.μ (BialgebraRep.restrict (pK : UK →ₐ[ℚ] UA)) Y X :=
      Hom.ext <| TensorProduct.ext' fun x y => by
        change y ⊗ₜ[ℚ] x = TensorProduct.comm ℚ X.carrier Y.carrier
          (twist ((BialgebraRep.restrict (pK : UK →ₐ[ℚ] UA)).obj X)
            ((BialgebraRep.restrict (pK : UK →ₐ[ℚ] UA)).obj Y) (x ⊗ₜ[ℚ] y))
        rw [twist_restrict]
        rfl
    exact h

/-- `inclF` is additive.
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.7,
pdf p. 21.
-/
instance inclF_additive : inclF.Additive := BialgebraRep.restrict_additive _

/-- `inclF` is `ℚ`-linear.
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.7,
pdf p. 21.
-/
instance inclF_linear : inclF.Linear ℚ := BialgebraRep.restrict_linear _

/-- `inclF` preserves small colimits: it is a 1-morphism of `Pr ℚ`.
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.7,
pdf p. 21.
-/
instance inclF_preservesColimits : Limits.PreservesColimitsOfSize.{0, 0} inclF :=
  BialgebraRep.restrict_preservesColimits _

/-- The sign character of `ℤ/2`, `0 ↦ 1`, `1 ↦ -1`, as operators on `ℚ`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1, pdf p. 91.
-/
def signHom : Multiplicative (ZMod 2) →* Module.End ℚ ℚ where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else -1
  map_one' := rfl
  map_mul' g h := by
    have key : ∀ a b : ZMod 2, (if a + b = 0 then (1 : Module.End ℚ ℚ) else -1) =
        (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by
      intro a b
      fin_cases a <;> fin_cases b
      · rfl
      · rfl
      · rfl
      · show (1 : Module.End ℚ ℚ) = (-1) * (-1)
        rw [neg_mul_neg, one_mul]
    simp only [toAdd_mul]
    exact key _ _

/-- The sign representation of `ℤ/2` on `ℚ`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1, pdf p. 91.
-/
abbrev sgnA : BialgebraRep ℚ UA :=
  ⟨ℚ, MonoidAlgebra.lift ℚ (Module.End ℚ ℚ) (Multiplicative (ZMod 2)) signHom⟩

/-- The sign representation of `a` restricted to `K` (`a ↦ -1`, `b ↦ 1`): the image of `sgnA`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1, pdf p. 91.
-/
def sgnFA : BialgebraRep ℚ UK :=
  ⟨ℚ, (MonoidAlgebra.lift ℚ (Module.End ℚ ℚ) (Multiplicative (ZMod 2)) signHom).comp
    (pK : UK →ₐ[ℚ] UA)⟩

/-- The sign representation of `b` (`a ↦ 1`, `b ↦ -1`) on `ℚ`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1, pdf p. 91.
-/
def sgnB : BialgebraRep ℚ UK :=
  ⟨ℚ, MonoidAlgebra.lift ℚ (Module.End ℚ ℚ) Klein (signHom.comp sndHom)⟩

/-- `Q_a = 1` on `sgnFA`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1, pdf p. 91.
-/
theorem proj_sgnFA_ga (x : sgnFA) : proj sgnFA ga x = x := by
  have h : act sgnFA ga x = -x := by
    change (MonoidAlgebra.lift ℚ (Module.End ℚ ℚ) (Multiplicative (ZMod 2)) signHom)
      (pK (MonoidAlgebra.single ga 1)) x = -x
    rw [MonoidAlgebra.mapDomainBialgHom_single, MonoidAlgebra.lift_single, one_smul]
    rfl
  rw [proj_apply, h]
  module

/-- `Q_b = 0` on `sgnFA`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1, pdf p. 91.
-/
theorem proj_sgnFA_gb (x : sgnFA) : proj sgnFA gb x = 0 := by
  have h : act sgnFA gb x = x := by
    change (MonoidAlgebra.lift ℚ (Module.End ℚ ℚ) (Multiplicative (ZMod 2)) signHom)
      (pK (MonoidAlgebra.single gb 1)) x = x
    rw [MonoidAlgebra.mapDomainBialgHom_single, MonoidAlgebra.lift_single, one_smul]
    rfl
  rw [proj_apply, h, sub_self, smul_zero]

/-- `Q_b = 1` on `sgnB`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1, pdf p. 91.
-/
theorem proj_sgnB_gb (x : sgnB) : proj sgnB gb x = x := by
  have h : act sgnB gb x = -x := by
    change (MonoidAlgebra.lift ℚ (Module.End ℚ ℚ) Klein (signHom.comp sndHom))
      (MonoidAlgebra.single gb 1) x = -x
    rw [MonoidAlgebra.lift_single, one_smul]
    rfl
  rw [proj_apply, h]
  module

/-- `Q_a = 0` on `sgnB`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1, pdf p. 91.
-/
theorem proj_sgnB_ga (x : sgnB) : proj sgnB ga x = 0 := by
  have h : act sgnB ga x = x := by
    change (MonoidAlgebra.lift ℚ (Module.End ℚ ℚ) Klein (signHom.comp sndHom))
      (MonoidAlgebra.single ga 1) x = x
    rw [MonoidAlgebra.lift_single, one_smul]
    rfl
  rw [proj_apply, h, sub_self, smul_zero]

/-- The double braiding of `sgnFA` with `sgnB` is `-1` on `1 ⊗ 1`: `c_{B,A} ∘ c_{A,B} ≠ 1`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1, pdf p. 91; §2.11.
-/
theorem double_twistedFlip_apply (x : sgnFA) (y : sgnB) :
    TensorProduct.comm ℚ sgnB sgnFA (twist sgnB sgnFA
        (TensorProduct.comm ℚ sgnFA sgnB (twist sgnFA sgnB (x ⊗ₜ[ℚ] y)))) =
      -(x ⊗ₜ[ℚ] y) := by
  simp only [twist_tmul, proj_sgnB_gb, proj_sgnFA_ga, proj_sgnFA_gb, proj_sgnB_ga, map_sub,
    map_smul, TensorProduct.comm_tmul, TensorProduct.tmul_zero,
    smul_zero, sub_zero]
  module

/-- The double braiding `c_{B,A} ∘ c_{A,B}` of `sgnFA` with `sgnB` is not the identity.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §D.1, pdf p. 91.
-/
theorem twistedFlip_comp_ne_id :
    (twistedFlip sgnFA sgnB).hom ≫ (twistedFlip sgnB sgnFA).hom ≠ 𝟙 (sgnFA ⊗ sgnB) := by
  intro h
  have h2 := congrArg (fun f => BialgebraRep.Hom.toLinearMap f) h
  let x₀ : sgnFA := (1 : ℚ)
  let y₀ : sgnB := (1 : ℚ)
  have h3 : TensorProduct.comm ℚ sgnB sgnFA (twist sgnB sgnFA
      (TensorProduct.comm ℚ sgnFA sgnB (twist sgnFA sgnB (x₀ ⊗ₜ[ℚ] y₀)))) = x₀ ⊗ₜ[ℚ] y₀ := by
    have := LinearMap.congr_fun h2 (x₀ ⊗ₜ[ℚ] y₀)
    exact this
  rw [double_twistedFlip_apply] at h3
  have h4 : -TensorProduct.lid ℚ ℚ ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) =
      TensorProduct.lid ℚ ℚ ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) :=
    ((TensorProduct.lid ℚ ℚ).map_neg _).symm.trans (congrArg (TensorProduct.lid ℚ ℚ) h3)
  rw [TensorProduct.lid_tmul, one_smul] at h4
  norm_num at h4

/-- The image of the sign representation of `ℤ/2` under `inclF` is not transparent in
`KleinRep`: `inclF` does not map into the Müger centre.
See more: Ganev–Jordan–Safronov, The quantum Frobenius for character varieties and multiplicative
quiver varieties, §1.4, pdf p. 7; Rowell–Wang, Mathematics of topological quantum computing,
§2.4.2, p. 12.
-/
theorem not_isTransparent_inclF_sgnA : ¬ BraidedCategory.IsTransparent (inclF.obj sgnA) :=
  fun h => twistedFlip_comp_ne_id (h (sgnB : KleinRep))

end KleinTwistedModel

end
