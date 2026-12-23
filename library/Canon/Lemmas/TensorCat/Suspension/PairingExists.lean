/-
Universal pairings of module categories over a braided multifusion category exist.
-/
import Canon.Lemmas.TensorCat.Dual.CompositeLeftAction
import Canon.Lemmas.TensorCat.Dual.RelativeProductExistence
import Canon.Lemmas.TensorCat.KongZheng.Composites.Semisimple
import Canon.Lemmas.TensorCat.Suspension.BalancedUniversal
import Canon.Lemmas.TensorCat.Suspension.LineatorPairing

/-!
# Products of module categories over a braided multifusion category

Two finite semisimple module categories over a braided multifusion category `B` have a relative
Deligne product; it is finite semisimple, `B` acts on it through the first factor, and with the
second lineator it is a universal pairing. So `Products k Bᴹᵒᵖ` is inhabited, and for any choice
the balanced functor of every chosen pairing is a relative Deligne product.

## Main results

* `TensorCat.Suspension.nonempty_products`: a choice of universal pairings exists.
* `TensorCat.Suspension.Products.isRelativeDeligneProduct_balanced`: the chosen pairings are
  relative Deligne products.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalRightAction

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.OplaxLeftLinear Functor.OplaxRightLinear

noncomputable section

namespace TensorCat.Suspension

open CategoryTheory.SemisimpleModuleCat

attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear
  mopLeftAction

section Transport

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [BraidedCategory B] [MonoidalPreadditive B] [MonoidalLinear k B]
  {X Y P T : CategoryTheory.SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ}

/-- The balanced functors of isomorphic pairings are isomorphic. -/
def balancedIsoOfIso {q q' : Pairing X Y T} (hq : q.Crossed) (hq' : q'.Crossed) (i : q ≅ q') :
    letI := braidedRightAction B X.carrier
    balancedOfPairing q hq ≅ balancedOfPairing q' hq' :=
  letI := braidedRightAction B X.carrier
  BalancedFunctor.isoMk
    (Functor.curry.mapIso (NatIso.ofComponents (fun xy => Multi.appIso i xy)
      fun f => i.hom.nat.naturality f)) fun x b y => by
    change (balIso q x (mop b) y).hom ≫ i.hom.nat.app (x, y ⊙ᵣ mop b) =
      i.hom.nat.app (x ⊙ᵣ mop b, y) ≫ (balIso q' x (mop b) y).hom
    have hl : i.hom.nat.app (x ⊙ᵣ mop b, y) ≫ (q'.lin (.inl ()) (x, y) (mop b)).hom =
        (q.lin (.inl ()) (x, y) (mop b)).hom ≫ i.hom.nat.app (x, y) ⊵ᵣ mop b :=
      i.hom.comm (.inl ()) (x, y) (mop b)
    have hr : i.hom.nat.app (x, y ⊙ᵣ mop b) ≫ (q'.lin (.inr ()) (x, y) (mop b)).hom =
        (q.lin (.inr ()) (x, y) (mop b)).hom ≫ i.hom.nat.app (x, y) ⊵ᵣ mop b :=
      i.hom.comm (.inr ()) (x, y) (mop b)
    rw [← cancel_mono (q'.lin (.inr ()) (x, y) (mop b)).hom, balIso_hom, balIso_hom]
    simp [hr, hl]

/-- Transport of a pairing along a module functor is postcomposition of the balanced functor. -/
def balancedPushIso {p : Pairing X Y P} (hp : p.Crossed) (F : P ⟶ T) :
    letI := braidedRightAction B X.carrier
    (balancedOfPairing p hp).postcomp F.functor (isRightExactLinear_hom F) ≅
      balancedOfPairing (Multi.pushObj F p) (hp.pushObj F) :=
  letI := braidedRightAction B X.carrier
  BalancedFunctor.isoMk
    (NatIso.ofComponents (fun x => NatIso.ofComponents (fun y => Iso.refl _) fun g =>
      (Category.comp_id _).trans (Category.id_comp _).symm) fun f => by
        ext y
        exact (Category.comp_id _).trans (Category.id_comp _).symm) fun x b y => by
    change F.functor.map ((p.lin (.inl ()) (x, y) (mop b)).hom ≫
          (p.lin (.inr ()) (x, y) (mop b)).inv) ≫ 𝟙 _ =
      𝟙 _ ≫ (F.functor.map (p.lin (.inl ()) (x, y) (mop b)).hom ≫
          (lineator F (p.functor.obj (x, y)) (mop b)).hom) ≫
        (lineator F (p.functor.obj (x, y)) (mop b)).inv ≫
          F.functor.map (p.lin (.inr ()) (x, y) (mop b)).inv
    simp

/-- A universal pairing whose balanced functor can be compared with a relative Deligne product
is one itself. -/
theorem isRelativeDeligneProduct_of_isUniversal {p : Pairing X Y P} (hp : p.IsUniversal)
    {p₀ : Pairing X Y T} (hp₀ : p₀.Crossed)
    (h₀ : letI := braidedRightAction B X.carrier
      IsRelativeDeligneProduct k (balancedOfPairing p₀ hp₀)) :
    letI := braidedRightAction B X.carrier
    IsRelativeDeligneProduct k (balancedOfPairing p hp.crossed) := by
  let act := braidedRightAction B X.carrier
  have hu := isUniversal_of_isRelativeDeligneProduct hp₀ h₀
  obtain ⟨F, ⟨iF⟩⟩ := hu.lifts p hp.crossed
  obtain ⟨G, ⟨iG⟩⟩ := hp.lifts p₀ hp₀
  let e₁ : F ≫ G ≅ 𝟙 T := hu.dense.liftIso
    (Multi.pushComp F G p₀ ≪≫ (Multi.push G).mapIso iF ≪≫ iG ≪≫ (Multi.pushId p₀).symm)
  let e₂ : G ≫ F ≅ 𝟙 P := hp.dense.liftIso
    (Multi.pushComp G F p ≪≫ (Multi.push F).mapIso iG ≪≫ iF ≪≫ (Multi.pushId p).symm)
  have hF : F.functor.IsEquivalence :=
    (CategoryTheory.Equivalence.mk F.functor G.functor
      ⟨e₁.inv.1, e₁.hom.1, congrArg Subtype.val e₁.inv_hom_id,
        congrArg Subtype.val e₁.hom_inv_id⟩
      ⟨e₂.hom.1, e₂.inv.1, congrArg Subtype.val e₂.hom_inv_id,
        congrArg Subtype.val e₂.inv_hom_id⟩).isEquivalence_functor
  exact (h₀.postcomp_of_isEquivalence F.functor (isRightExactLinear_hom F)).of_iso
    (balancedPushIso hp₀ F ≪≫ balancedIsoOfIso _ _ iF)

end Transport

variable {k : Type w} [Field k] {B : Type (max u v)} [Category.{v} B] [Preadditive B]
  [Linear k B] [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear k B]

/-- The left action on a module category is right exact in each variable. -/
theorem isRightExactBilinear_leftAction [TensorCat.IsMultifusion k B]
    (X : CategoryTheory.SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ) :
    IsRightExactBilinear k (MonoidalLeftAction.curriedAction B X.carrier) := by
  refine ⟨fun b => ?_, fun x => ?_⟩
  · exact isRightExactLinear_actionRight X (mop b)
  · have h₁ : ((MonoidalLeftAction.curriedAction B X.carrier).flip.obj x).Additive :=
      ⟨fun {_ _} {f g} => IsLinearRightAction.actionHomRight_add (k := k) x f.mop g.mop⟩
    exact ⟨h₁, ⟨fun {_ _} f r => IsLinearRightAction.actionHomRight_smul r x f.mop⟩,
      preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k _⟩

variable [BraidedCategory B]

/-- The right action through the braiding is right exact in each variable. -/
theorem isRightExactBilinear_rightAction [TensorCat.IsMultifusion k B]
    (X : CategoryTheory.SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ) :
    letI := braidedRightAction B X.carrier
    IsRightExactBilinear k (MonoidalRightAction.curriedAction B X.carrier) :=
  letI := braidedRightAction B X.carrier
  have h := isRightExactBilinear_leftAction X
  ⟨fun b => (h.1 b).of_iso (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm),
    fun x => (h.2 x).of_iso (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm)⟩

/-- **Two module categories have a relative Deligne product that is a crossed pairing.** -/
theorem exists_pairing [IsAlgClosed k] [CharZero k] [TensorCat.IsMultifusion k B]
    (X Y : CategoryTheory.SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ) :
    ∃ (P : CategoryTheory.SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ) (p : Pairing X Y P)
      (hp : p.Crossed), letI := braidedRightAction B X.carrier
        IsRelativeDeligneProduct k (balancedOfPairing p hp) := by
  let act := braidedRightAction B X.carrier
  let bim := braidedBimoduleCategory B X.carrier
  have hM := isRightExactBilinear_rightAction X
  have hN := isRightExactBilinear_leftAction Y
  obtain ⟨P₀, iC, iP, iL, T, hfin, hT, hgen⟩ :=
    TensorCat.exists_isRelativeDeligneProduct.{w, v, u} (k := k) (B := B)
      (IsMultitensor.rigid (k := k)) hM hN
  obtain ⟨iLA, lL, hbil, h₁, h₂⟩ := hT.exists_leftAction (A := B) hgen
    (IsLocallyFinite.abelian (k := k) (C := B)) (isRightExactBilinear_leftAction X)
  have hss : IsSemisimple P₀ :=
    IsRelativeDeligneProduct.isSemisimple_of_isMultifusion.{w, v, u} hM hN hT
  let actP : MonoidalRightAction Bᴹᵒᵖ P₀ :=
    MonoidalRightAction.monoidalOppositeRightAction B P₀
  have hlin : IsLinearRightAction k Bᴹᵒᵖ P₀ :=
    { add_actionHomLeft := fun f g c => by
        obtain ⟨_, _, _⟩ := hbil.1 (unmop c)
        exact ((MonoidalLeftAction.curriedAction B P₀).obj (unmop c)).map_add
      smul_actionHomLeft := fun r _ _ f c => by
        obtain ⟨_, _, _⟩ := hbil.1 (unmop c)
        exact ((MonoidalLeftAction.curriedAction B P₀).obj (unmop c)).map_smul r f
      actionHomRight_add := fun t _ _ f g => by
        obtain ⟨_, _, _⟩ := hbil.2 t
        exact ((MonoidalLeftAction.curriedAction B P₀).flip.obj t).map_add
      actionHomRight_smul := fun r t _ _ f => by
        obtain ⟨_, _, _⟩ := hbil.2 t
        exact ((MonoidalLeftAction.curriedAction B P₀).flip.obj t).map_smul r f.unmop }
  let P : CategoryTheory.SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ := { carrier := P₀ }
  let lin : ∀ (x : X.carrier) (y : Y.carrier) (c : Bᴹᵒᵖ),
      (T.functor.obj (x ⊙ᵣ c)).obj y ≅ (show P.carrier from (T.functor.obj x).obj y) ⊙ᵣ c :=
    fun x y c => (Functor.LeftLinear.μₗIso (T.functor.flip.obj y) (unmop c) x).symm
  let S : BalancedLineators X Y P :=
    { functor := T.functor
      isRightExactBilinear := T.isRightExactBilinear
      bal := fun x c y => T.balancing x (unmop c) y
      bal_natural := fun {x x' y y'} f g c => by
        have h := T.balancing_naturality f (𝟙 (unmop c)) g
        change (T.functor.map (f ⊵ᵣ c ≫ x' ⊴ᵣ 𝟙 c)).app y ≫
            (T.functor.obj (x' ⊙ᵣ c)).map g ≫ (T.balancing x' (unmop c) y').hom =
          (T.balancing x (unmop c) y).hom ≫ (T.functor.map f).app (y ⊙ᵣ c) ≫
            (T.functor.obj x').map (g ⊙ᵣₘ 𝟙 c) at h
        simp only [actionHomRight_id, actionHom_id, Category.comp_id] at h
        exact h
      bal_naturalA := fun x y {c c'} g => by
        have h := T.balancing_naturality (m := x) (m' := x) (𝟙 x) g.unmop (𝟙 y)
        change (T.functor.map (𝟙 x ⊵ᵣ c ≫ x ⊴ᵣ g)).app y ≫
            (T.functor.obj (x ⊙ᵣ c')).map (𝟙 y) ≫ (T.balancing x (unmop c') y).hom =
          (T.balancing x (unmop c) y).hom ≫ (T.functor.map (𝟙 x)).app (y ⊙ᵣ c) ≫
            (T.functor.obj x).map (𝟙 y ⊙ᵣₘ g) at h
        simp only [MonoidalRightAction.id_actionHomLeft, MonoidalRightAction.id_actionHom,
          Category.id_comp, CategoryTheory.Functor.map_id, NatTrans.id_app] at h
        erw [Category.id_comp, Category.id_comp] at h
        exact h
      bal_pentagon := fun x y c c' => T.pentagon x (unmop c') (unmop c) y
      bal_unit := fun x y => T.triangle x y
      lin := lin
      lin_natural := fun f y c => δₗ_naturality_right (T.functor.flip.obj y) (unmop c) f
      lin_natural_snd := fun x {_ _} g c => h₁ (unmop c) x g
      lin_naturalA := fun x y {_ _} g => δₗ_naturality_left (T.functor.flip.obj y) g.unmop x
      lin_assoc := fun x y c c' =>
        δₗ_associativity (T.functor.flip.obj y) (unmop c') (unmop c) x
      lin_unit := fun x y => δₗ_unitality_hom (T.functor.flip.obj y) x
      bal_lin := fun x c d y => h₂ (unmop c) x (unmop d) y }
  refine ⟨P, S.toPairing, S.toPairing_crossed, hT.of_iso ?_⟩
  refine BalancedFunctor.isoMk (NatIso.ofComponents (fun x => NatIso.ofComponents
      (fun y => Iso.refl _) fun {y y'} g => ?_) fun {x x'} f => ?_) fun x b y => ?_
  · change (T.functor.obj x).map g ≫ 𝟙 _ =
      𝟙 _ ≫ (T.functor.map (𝟙 x)).app y ≫ (T.functor.obj x).map g
    simp
  · ext y
    change (T.functor.map f).app y ≫ 𝟙 _ =
      𝟙 _ ≫ (T.functor.map f).app y ≫ (T.functor.obj x').map (𝟙 y)
    simp
  · change (T.balancing x b y).hom ≫ 𝟙 _ = 𝟙 _ ≫ (balIso S.toPairing x (mop b) y).hom
    rw [BalancedLineators.balIso_toPairing, Category.comp_id]
    exact (Category.id_comp _).symm

variable (k B) in
/-- **A choice of universal pairings exists.** -/
theorem nonempty_products [IsAlgClosed k] [CharZero k] [TensorCat.IsMultifusion k B] :
    Nonempty (Products.{w, v, max u v} k Bᴹᵒᵖ) := by
  choose P p hp h using fun X Y : CategoryTheory.SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ =>
    exists_pairing X Y
  exact ⟨⟨P, p, fun X Y => isUniversal_of_isRelativeDeligneProduct (hp X Y) (h X Y)⟩⟩

/-- **The chosen pairings are relative Deligne products.** -/
theorem Products.isRelativeDeligneProduct_balanced [IsAlgClosed k] [CharZero k]
    [TensorCat.IsMultifusion k B] (P : Products.{w, v, max u v} k Bᴹᵒᵖ)
    (X Y : CategoryTheory.SemisimpleModuleCat.{v, max u v} k Bᴹᵒᵖ) :
    letI := braidedRightAction B X.carrier
    IsRelativeDeligneProduct k (P.balanced X Y) := by
  obtain ⟨T, p₀, hp₀, h₀⟩ := exists_pairing X Y
  exact isRelativeDeligneProduct_of_isUniversal (P.isUniversal X Y) hp₀ h₀

end TensorCat.Suspension

end
