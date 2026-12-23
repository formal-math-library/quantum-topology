/-
The twist of an extension with a given lift by a normalised cocycle.
-/
import Canon.Lemmas.TensorCat.GCentre.FusionAnchor
import Canon.Lemmas.TensorCat.GradedExtension.CocycleTwist
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.LiftedToCentral
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.LiftedTwistEquiv

/-!
# The twist of an extension with lift `L` by a normalised cocycle

Multiplying the associativity constraint by a cocycle that is `1` at units leaves alone every
constraint with an object of degree one among its arguments, so it keeps central structures and
their compatibility with a lift.

* `TensorCat.GradedExtension.CentralStructure.twist`, `LiftCompat.twist`: the same isomorphisms in
  the twisted extension.
* `TensorCat.LiftedExtension.exists_twistEquiv_of_unital`: every extension has a twist by every
  normalised cocycle.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory groupCohomology

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
  [DecidableEq G] {ω : G → G → G → kˣ}

namespace GradedExtension

variable (E : GradedExtension C G) (hω : IsUnitalCocycle ω)

/-- The twisted associativity constraint is the given one when the parts of some degree are
multiplied by `1`. -/
theorem twist_associator_eq_of_eq_one (x y z : E.total.carrier)
    (h : ∀ a b c, ((E.grading.proj a x ⊗ₘ E.grading.proj b y) ⊗ₘ E.grading.proj c z) = 0 ∨
      ω a b c = 1) :
    E.grading.twistAssociator ω x y z = α_ x y z := by
  refine Iso.ext ?_
  change E.grading.scale₃ (fun a b c => (ω a b c : k)) x y z ≫ (α_ x y z).hom = _
  suffices e : Twist.endo E.grading.proj E.grading.degrees (fun a b c => (ω a b c : k)) x y z =
      𝟙 _ by
    change Twist.endo E.grading.proj E.grading.degrees _ x y z ≫ _ = _
    rw [e, Category.id_comp]
  refine Twist.hom_ext₃ E.grading.proj E.grading.degrees (Grading.sum_degrees_proj E.grading)
    fun a b c => ?_
  rw [Twist.tensorHom_comp_endo E.grading.proj E.grading.degrees
    (Grading.proj_comp_proj E.grading) (Grading.sum_degrees_proj E.grading) _
    (Twist.proj_comp_proj_self _ (Grading.proj_comp_proj E.grading) a x)
    (Twist.proj_comp_proj_self _ (Grading.proj_comp_proj E.grading) b y)
    (Twist.proj_comp_proj_self _ (Grading.proj_comp_proj E.grading) c z), Category.comp_id]
  rcases h a b c with h | h
  · rw [h, smul_zero]
  · rw [h, Units.val_one, one_smul]

include hω in
/-- The constraint is unchanged when the first object has degree one. -/
theorem twist_associator_eq_left {u : E.total.carrier} (hu : E.grading.component 1 u)
    (y z : E.total.carrier) : E.grading.twistAssociator ω u y z = α_ u y z :=
  E.twist_associator_eq_of_eq_one u y z fun a b c => by
    by_cases h : a = 1
    · exact .inr (by rw [h, hω.map_one_left])
    · exact .inl (by rw [Grading.proj_of_mem E.grading hu, if_neg h,
        MonoidalPreadditive.zero_tensor, MonoidalPreadditive.zero_tensor])

include hω in
/-- The constraint is unchanged when the middle object has degree one. -/
theorem twist_associator_eq_mid {u : E.total.carrier} (hu : E.grading.component 1 u)
    (x z : E.total.carrier) : E.grading.twistAssociator ω x u z = α_ x u z :=
  E.twist_associator_eq_of_eq_one x u z fun a b c => by
    by_cases h : b = 1
    · exact .inr (by rw [h, hω.map_one_mid])
    · exact .inl (by rw [Grading.proj_of_mem E.grading hu, if_neg h,
        MonoidalPreadditive.tensor_zero, MonoidalPreadditive.zero_tensor])

include hω in
/-- The constraint is unchanged when the last object has degree one. -/
theorem twist_associator_eq_right {u : E.total.carrier} (hu : E.grading.component 1 u)
    (x y : E.total.carrier) : E.grading.twistAssociator ω x y u = α_ x y u :=
  E.twist_associator_eq_of_eq_one x y u fun a b c => by
    by_cases h : c = 1
    · exact .inr (by rw [h, hω.map_one_right])
    · exact .inl (by rw [Grading.proj_of_mem E.grading hu, if_neg h,
        MonoidalPreadditive.tensor_zero])

namespace CentralStructure

variable [BraidedCategory C.carrier] {E} (κ : E.CentralStructure)

include hω in
theorem twist_σ_monoidal (X U V : E.total.carrier) (hU : E.grading.component 1 U)
    (hV : E.grading.component 1 V) (h : E.grading.component 1 (U ⊗ V)) :
    ((κ.σ X).β (U ⊗ V) h).hom = (E.grading.twistAssociator ω X U V).inv ≫
      ((κ.σ X).β U hU).hom ▷ V ≫ (E.grading.twistAssociator ω U X V).hom ≫
        U ◁ ((κ.σ X).β V hV).hom ≫ (E.grading.twistAssociator ω U V X).inv := by
  rw [E.twist_associator_eq_mid hω hU, E.twist_associator_eq_left hω hU,
    E.twist_associator_eq_left hω hU]
  exact (κ.σ X).monoidal U V hU hV h

include hω in
theorem twist_σ_tensor (X Y U : E.total.carrier) (hU : E.grading.component 1 U) :
    ((κ.σ (X ⊗ Y)).β U hU).hom = (E.grading.twistAssociator ω X Y U).hom ≫
      X ◁ ((κ.σ Y).β U hU).hom ≫ (E.grading.twistAssociator ω X U Y).inv ≫
        ((κ.σ X).β U hU).hom ▷ Y ≫ (E.grading.twistAssociator ω U X Y).hom := by
  rw [E.twist_associator_eq_right hω hU, E.twist_associator_eq_mid hω hU,
    E.twist_associator_eq_left hω hU]
  exact κ.tensor X Y U hU

/-- A central structure, on the twisted extension. -/
def twist : (E.twist hω).CentralStructure where
  σ X :=
    { β := fun U hU => (κ.σ X).β U hU
      monoidal := fun U V hU hV h => κ.twist_σ_monoidal hω X U V hU hV h
      naturality := fun hU hV f => (κ.σ X).naturality hU hV f }
  naturality f U hU := κ.naturality f U hU
  tensor X Y U hU := κ.twist_σ_tensor hω X Y U hU
  braiding a b := κ.braiding a b

variable {κ} {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}
  (Θ : κ.LiftCompat L)

include hω in
theorem LiftCompat.twist_tensor_right (g : G) (b : C.carrier) (X U : E.total.carrier)
    (hX : E.grading.component g X) (hU : E.grading.component 1 U)
    (h : E.grading.component g (X ⊗ U)) :
    (Θ.iso g b (X ⊗ U) h).hom = (E.grading.twistAssociator ω X U (E.incl.obj b)).hom ≫
      X ◁ ((κ.σ (E.incl.obj b)).β U hU).inv ≫
        (E.grading.twistAssociator ω X (E.incl.obj b) U).inv ≫ (Θ.iso g b X hX).hom ▷ U ≫
          (E.grading.twistAssociator ω (E.incl.obj ((autFunctor L g).obj b)) X U).hom := by
  rw [E.twist_associator_eq_mid hω hU, E.twist_associator_eq_right hω hU,
    E.twist_associator_eq_right hω hU]
  exact Θ.tensor_right g b X U hX hU h

include hω in
theorem LiftCompat.twist_tensor_left (g : G) (b : C.carrier) (U X : E.total.carrier)
    (hU : E.grading.component 1 U) (hX : E.grading.component g X)
    (h : E.grading.component g (U ⊗ X)) :
    (Θ.iso g b (U ⊗ X) h).hom = (E.grading.twistAssociator ω U X (E.incl.obj b)).hom ≫
      U ◁ (Θ.iso g b X hX).hom ≫
        (E.grading.twistAssociator ω U (E.incl.obj ((autFunctor L g).obj b)) X).inv ≫
          ((κ.σ (E.incl.obj ((autFunctor L g).obj b))).β U hU).inv ▷ X ≫
            (E.grading.twistAssociator ω (E.incl.obj ((autFunctor L g).obj b)) U X).hom := by
  rw [E.twist_associator_eq_left hω hU, E.twist_associator_eq_left hω hU,
    E.twist_associator_eq_mid hω hU]
  exact Θ.tensor_left g b U X hU hX h

include hω in
theorem LiftCompat.twist_monoidal (g : G) (b b' : C.carrier) (X : E.total.carrier)
    (hX : E.grading.component g X) :
    ((E.grading.twistAssociator ω X (E.incl.obj b) (E.incl.obj b')).symm ≪≫
        whiskerRightIso (Θ.iso g b X hX) (E.incl.obj b') ≪≫
        E.grading.twistAssociator ω (E.incl.obj ((autFunctor L g).obj b)) X (E.incl.obj b') ≪≫
        whiskerLeftIso (E.incl.obj ((autFunctor L g).obj b)) (Θ.iso g b' X hX) ≪≫
        (E.grading.twistAssociator ω (E.incl.obj ((autFunctor L g).obj b))
          (E.incl.obj ((autFunctor L g).obj b')) X).symm).hom ≫ inclAutμ L g b b' ▷ X =
      X ◁ μ E.incl b b' ≫ (Θ.iso g (b ⊗ b') X hX).hom := by
  have hι : ∀ c, E.grading.component 1 (E.incl.obj c) := fun c => (E.ι.obj c).property
  rw [E.twist_associator_eq_mid hω (hι b), E.twist_associator_eq_left hω (hι _),
    E.twist_associator_eq_left hω (hι _)]
  exact Θ.monoidal g b b' X hX

include hω in
theorem LiftCompat.twist_multiplicative (g h : G) (b : C.carrier) (X Y : E.total.carrier)
    (hX : E.grading.component g X) (hY : E.grading.component h Y)
    (hXY : E.grading.component (g * h) (X ⊗ Y)) :
    (E.grading.twistAssociator ω X Y (E.incl.obj b)).hom ≫ X ◁ (Θ.iso h b Y hY).hom ≫
        (E.grading.twistAssociator ω X (E.incl.obj ((autFunctor L h).obj b)) Y).inv ≫
          (Θ.iso g ((autFunctor L h).obj b) X hX).hom ▷ Y ≫
            (E.grading.twistAssociator ω
              (E.incl.obj ((autFunctor L g).obj ((autFunctor L h).obj b))) X Y).hom ≫
              E.incl.map (autTensorator L (rfl : g * h = g * h) b) ▷ (X ⊗ Y) =
      (Θ.iso (g * h) b (X ⊗ Y) hXY).hom := by
  have hι : ∀ c, E.grading.component 1 (E.incl.obj c) := fun c => (E.ι.obj c).property
  rw [E.twist_associator_eq_right hω (hι b), E.twist_associator_eq_mid hω (hι _),
    E.twist_associator_eq_left hω (hι _)]
  exact Θ.multiplicative g h b X Y hX hY hXY

/-- A compatibility with a lift, on the twisted extension. -/
def LiftCompat.twist : (κ.twist hω).LiftCompat L where
  iso := Θ.iso
  natural g b {_ _} hX hX' f := Θ.natural g b hX hX' f
  natural_obj g {_ _} f X hX := Θ.natural_obj g f X hX
  tensor_right g b X U hX hU h := Θ.twist_tensor_right hω g b X U hX hU h
  tensor_left g b U X hU hX h := Θ.twist_tensor_left hω g b U X hU hX h
  monoidal g b b' X hX := Θ.twist_monoidal hω g b b' X hX
  multiplicative g h b X Y hX hY hXY := Θ.twist_multiplicative hω g h b X Y hX hY hXY

end CentralStructure

end GradedExtension

namespace LiftedExtension

variable [BraidedCategory C.carrier]
  {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}
  (E : LiftedExtension L) (hω : IsUnitalCocycle ω)

/-- The twisted extension without its action. -/
abbrev twistGraded : GradedExtension C G :=
  E.extension.gradedExtension.twist hω

variable (a : ∀ g, Grading.Anchor k (E.twistGraded hω).grading g)
  [IsIdempotentComplete (E.twistGraded hω).total.carrier]

/-- The twist of an extension with lift `L`. -/
def twistExtension : LiftedExtension L :=
  (E.liftCompat.twist hω).liftedExtension a

/-- The identity functor, as a tensorator to the twist. -/
def twistTensorator :
    BraidedGCrossed.Tensorator ω E.extension.total.crossed
      (E.twistExtension hω a).extension.total.crossed where
  functor := 𝟭 E.extension.total.carrier
  additive := inferInstanceAs (𝟭 E.extension.total.carrier).Additive
  linear := inferInstanceAs ((𝟭 E.extension.total.carrier).Linear k)
  isEquivalence := inferInstanceAs (𝟭 E.extension.total.carrier).IsEquivalence
  map_component _ _ h := h
  tensorIso X Y := Iso.refl (X ⊗ Y : E.extension.total.carrier)
  tensorIso_naturality _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  tensorIso_assoc {g h l X Y Z} hX hY hZ := by
    have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E.extension.total.carrier)
    have := IsMultitensor.monoidalLinear (k := k) (C := E.extension.total.carrier)
    change 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 ((X ⊗ Y) ⊗ Z) ≫ ((ω g h l : k) • (α_ X Y Z).hom) =
      (E.extension.gradedExtension.grading.twistAssociator ω X Y Z).hom ≫
        X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 (X ⊗ (Y ⊗ Z))
    rw [Grading.twistAssociator_hom_of_mem _ _ hX hY hZ]
    simp

theorem twistTensorator_carriesTrivialBraiding :
    (E.twistTensorator hω a).CarriesTrivialBraiding := fun U hU X => by
  have h := GradedExtension.CentralStructure.crossed_trivialBraiding
    (E.extension.centralStructure.twist hω) a U hU X
  refine Eq.trans (Category.comp_id _) (Eq.trans ?_ (Category.id_comp _).symm)
  exact h.symm

/-- The identity functor is a twisted equivalence to the twist. -/
def twistEquiv [IsAlgClosed k] : TwistEquiv ω E (E.twistExtension hω a) :=
  haveI :=
    IsMultitensor.monoidalPreadditiveB (k := k)
      (C := (E.twistExtension hω a).extension.total.carrier)
  haveI :=
    IsMultitensor.monoidalLinear (k := k) (C := (E.twistExtension hω a).extension.total.carrier)
  TwistEquiv.ofTensorator (E.twistTensorator hω a)
    ((E.twistTensorator hω a).mapsBraiding_η a
      (fun g h => ⟨hω.map_one_mid g h, hω.map_one_right g h⟩)
      (E.twistTensorator_carriesTrivialBraiding hω a))
    (Functor.rightUnitor _)
    (fun b b' => (Category.id_comp _).trans ((Category.comp_id _).trans
      ((congrArg (· ≫ μ E.incl b b')
        (id_tensorHom_id (E.incl.obj b) (E.incl.obj b'))).trans (Category.id_comp _)).symm))
    (fun g b => (E.twistExtension hω a).lift_of_crossing (E := E) (E.twistTensorator hω a)
      ((E.twistTensorator hω a).mapsBraiding_η a
        (fun g h => ⟨hω.map_one_mid g h, hω.map_one_right g h⟩)
        (E.twistTensorator_carriesTrivialBraiding hω a))
      a (Functor.rightUnitor _) g b fun X hX => by
        have h := (E.liftCompat.twist hω).isOver_crossingIso a g b X hX
        refine ((congrArg ((E.crossedLiftIso g b X hX).hom ≫ ·) (Category.id_comp _)).trans ?_)
        refine ((congrArg ((E.crossedLiftIso g b X hX).hom ≫ ·)
          (id_whiskerRight (E.incl.obj ((autFunctor L g).obj b)) X)).trans
            (Category.comp_id _)).trans ?_
        refine Eq.trans ?_ ((Category.id_comp _).trans ((congrArg (· ≫ _)
          (MonoidalCategory.whiskerLeft_id X (E.incl.obj b))).trans (Category.id_comp _))).symm
        refine Eq.trans ?_ h.symm
        exact ((congrArg (· ≫ (E.crossedLiftIso g b X hX).hom)
          (MonoidalCategory.whiskerLeft_id X (E.incl.obj b))).trans (Category.id_comp _)).symm)

end LiftedExtension

omit [DecidableEq G] in
/-- **Every extension with lift `L` has a twist by every normalised cocycle.** -/
theorem LiftedExtension.exists_twistEquiv_of_unital [IsAlgClosed k] [CharZero k]
    [BraidedCategory C.carrier]
    {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)} (E : LiftedExtension L)
    (hω : IsUnitalCocycle ω) : ∃ E' : LiftedExtension L, Nonempty (TwistEquiv ω E E') := by
  classical
  let E' := E.twistGraded hω
  have := E'.isFusion
  have := IsFusion.isIdempotentComplete (k := k) (C := E'.total.carrier)
  obtain ⟨a⟩ := Grading.nonempty_anchor_of_isFaithful (k := k) E'.grading E'.isFaithful
  exact ⟨E.twistExtension hω a, ⟨E.twistEquiv hω a⟩⟩

end TensorCat

end
