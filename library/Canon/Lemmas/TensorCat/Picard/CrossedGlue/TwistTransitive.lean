/-
Any two extensions with a given lift differ by a twist.
-/
import Canon.Lemmas.GroupCohomology.NormalisedThreeCocycle
import Canon.Lemmas.TensorCat.GradedExtension.CocycleTwist
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.TwistedCrossed
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.TwistFree
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ExtensionRealisation
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.LiftedTwistEquiv
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.PicardClosed
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.Transport
import Canon.Lemmas.TensorCat.Picard.InvertibleModuleBimodule

/-!
# Transitivity of the twists of extensions with a given lift

Over a non-degenerate braided fusion category the realisations of two extensions with lift `L`
compare; the two associators then differ by a scalar cocycle, which can be made unital, and the
models of the two gluing data are related by an equivalence twisted by it.

* `TensorCat.BimodClass.exists_unital_change_scalar`: comparisons through which two exact
  families of associativity isomorphisms differ by a unital cocycle.
* `TensorCat.LiftedExtension.nonempty_twistEquiv_of_twistedEquiv`: a twisted equivalence of the
  graded extensions that carries the central structures and the double braidings to each other.
* `TensorCat.LiftedExtension.exists_twistEquiv`: any two extensions with lift `L` differ by a
  twist.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear Functor.LaxMonoidal Functor.OplaxMonoidal

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

/-- An isomorphism multiplied by a nonzero scalar. -/
private def smulIso {D : Type*} [Category D] [Preadditive D] [Linear k D] {X Y : D} (r : kˣ)
    (e : X ≅ Y) : X ≅ Y where
  hom := (r : k) • e.hom
  inv := ((r⁻¹ : kˣ) : k) • e.inv

/-- Induced isomorphisms stay induced when multiplied by a nonzero scalar. -/
private theorem isInducedIso_smulIso {M N P M' N' P' : FinBimodCat k C C}
    {c : FinBimodCat.Composite M N P} {c' : FinBimodCat.Composite M' N' P'} {F : M ⟶ M'}
    {F' : N ⟶ N'} {H : P ⟶ P'}
    {e : ∀ (m : M.carrier) (n : N.carrier),
      H.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
        (c'.functor.functor.obj (F.toFunctor.obj m)).obj (F'.toFunctor.obj n)}
    (he : c.IsInducedIso c' F F' H e) (r : kˣ) :
    c.IsInducedIso c' F F' H (fun m n => smulIso r (e m n)) := by
  obtain ⟨hn, hb, hl, hr⟩ := he
  refine ⟨fun f g => ?_, fun m β n => ?_, fun d m n => ?_, fun m n d => ?_⟩
  · simp only [smulIso, Linear.comp_smul, Linear.smul_comp]
    exact congrArg ((r : k) • ·) (hn f g)
  · simp only [smulIso, Linear.comp_smul, Linear.smul_comp]
    exact congrArg ((r : k) • ·) (hb m β n)
  · have h : (d ⊴ₗ ((r : k) • (e m n).hom)) = (r : k) • (d ⊴ₗ (e m n).hom) :=
      (MonoidalLeftAction.actionLeft P'.carrier d).map_smul (r : k) (e m n).hom
    simp only [smulIso, h, Linear.comp_smul, Linear.smul_comp]
    exact congrArg ((r : k) • ·) (hl d m n)
  · have h : ((r : k) • (e m n).hom) ⊵ᵣ d = (r : k) • ((e m n).hom ⊵ᵣ d) :=
      (MonoidalRightAction.actionRight P'.carrier d).map_smul (r : k) (e m n).hom
    simp only [smulIso, h, Linear.comp_smul, Linear.smul_comp]
    exact congrArg ((r : k) • ·) (hr m n d)

variable {G : Type t} [Group G]

namespace BimodClass

variable [IsAlgClosed k] [Simple (𝟙_ C.carrier)] {M M' : G → FinBimodCat k C C}
  {c : ∀ {g h m : G}, g * h = m → FinBimodCat.Composite (M g) (M h) (M m)}
  {c' : ∀ {g h m : G}, g * h = m → FinBimodCat.Composite (M' g) (M' h) (M' m)}
  {a : ∀ {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
    (q' : g * hl = m), AssocIso (c p) (c p') (c q) (c q')}
  {a' : ∀ {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
    (q' : g * hl = m), AssocIso (c' p) (c' p') (c' q) (c' q')}

/-- Over invertible bimodule categories, associativity isomorphisms that satisfy the pentagon
differ, through suitable induced isomorphisms along given equivalences, by a unital cocycle. -/
theorem exists_unital_change_scalar (hM : ∀ g, (M g).IsInvertible)
    (ha : IsPentagonScalar c a fun _ _ _ _ => 1) (ha' : IsPentagonScalar c' a' fun _ _ _ _ => 1)
    (Φ : ∀ g, M g ⟶ M' g) (hΦ : ∀ g, (Φ g).toFunctor.IsEquivalence)
    (hi : ∀ {g h m : G} (p : g * h = m), (c p).IsInduced (c' p) (Φ g) (Φ h) (Φ m)) :
    ∃ (ω : G → G → G → kˣ)
      (θ : ∀ {g h m : G} (p : g * h = m) (u : (M g).carrier) (v : (M h).carrier),
        (Φ m).toFunctor.obj (((c p).functor.functor.obj u).obj v) ≅
          ((c' p).functor.functor.obj ((Φ g).toFunctor.obj u)).obj ((Φ h).toFunctor.obj v)),
      IsUnitalCocycle ω ∧
        (∀ {g h m : G} (p : g * h = m),
          (c p).IsInducedIso (c' p) (Φ g) (Φ h) (Φ m) (θ p)) ∧
        ∀ {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
          (q' : g * hl = m) (u : (M g).carrier) (v : (M h).carrier) (x : (M l).carrier),
          (θ p' _ x).hom ≫ ((c' p').functor.functor.map (θ p u v).hom).app _ ≫
              ((a' p q p' q').iso ((Φ g).toFunctor.obj u) ((Φ h).toFunctor.obj v)
                ((Φ l).toFunctor.obj x)).hom =
            (ω g h l : k) • ((Φ m).toFunctor.map ((a p q p' q').iso u v x).hom ≫
              (θ q' u _).hom ≫
                ((c' q').functor.functor.obj ((Φ g).toFunctor.obj u)).map (θ q v x).hom) := by
  have hi' : ∀ {g h m : G} (p : g * h = m), ∃ θ,
      (c p).IsInducedIso (c' p) (Φ g) (Φ h) (Φ m) θ := hi
  choose θ hθ using @hi'
  obtain ⟨β, hβ⟩ := exists_change_scalar_family (a := a) (a' := a') hM Φ hΦ @θ @hθ
  have hc : groupCohomology.IsMulCocycle₃B fun g h l => (β g h l)⁻¹ := fun g h l n => by
    have e := ha.eq_mul_differential hM ha' Φ hΦ @θ @hθ β @hβ g h l n
    simp only [one_mul] at e
    rw [← mul_inv, ← mul_inv, ← mul_inv]
    refine congrArg (·⁻¹) ?_
    calc β (g * h) l n * β g h (l * n) = β g h (l * n) * β (g * h) l n := mul_comm _ _
      _ = β h l n * β g (h * l) n * β g h l := e
      _ = β g h l * β g (h * l) n * β h l n := by ac_rfl
  obtain ⟨ψ, ω, hω, he, h₁, h₂, h₃⟩ := hc.exists_mul_coboundary_unital
  refine ⟨ω, fun {g h m} p u v => smulIso (ψ g h) (θ p u v), ⟨hω, h₁, h₂, h₃⟩,
    fun {g h m} p => isInducedIso_smulIso (hθ p) _, fun {g h l gh hl m} p q p' q' u v x => ?_⟩
  have e := hβ p q p' q' u v x
  simp only [smulIso, FinBimodCat.Composite.map_smul_left, FinBimodCat.Composite.map_smul_right,
    Linear.smul_comp, Linear.comp_smul, smul_smul, e]
  congr 1
  subst p q
  rw [he]
  simp only [← Units.val_mul]
  congr 1
  refine Additive.ofMul.injective ?_
  simp only [ofMul_mul, ofMul_inv]
  abel

end BimodClass

variable [BraidedCategory C.carrier]

namespace LiftedExtension

variable {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}
  {E E' : LiftedExtension L} [IsAlgClosed k] {ω : G → G → G → kˣ}

/-- A twisted equivalence of the graded extensions that carries the central structures to each
other and the double braidings, read through `L`, to each other is one of extensions with lift
`L`. -/
theorem nonempty_twistEquiv_of_twistedEquiv
    (e : GradedExtension.TwistedEquiv ω E.graded E'.graded)
    (hω : ∀ g h, ω g 1 h = 1 ∧ ω g h 1 = 1) (hc : e.CarriesCentral E.central E'.central)
    (hd : ∀ (g : G) (b : C.carrier) (X : E.extension.total.carrier)
      (hX : E.crossed.grading.component g X),
      e.functor.map (E.twistHom g b X hX).hom ≫
          (e.tensorIso (E.graded.incl.obj ((autFunctor L g).obj b)) X).inv ≫
            e.inclIso.hom.app ((autFunctor L g).obj b) ▷ e.functor.obj X =
        (e.tensorIso (E.graded.incl.obj b) X).inv ≫ e.inclIso.hom.app b ▷ e.functor.obj X ≫
          (E'.twistHom g b (e.functor.obj X) (e.map_component g X hX)).hom) :
    Nonempty (TwistEquiv ω E E') := by
  have := E'.graded.isFusion
  have := IsFusion.isIdempotentComplete k (C := E'.graded.total.carrier)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E'.extension.total.carrier)
  have := IsMultitensor.monoidalLinear (k := k) (C := E'.extension.total.carrier)
  let a' := (Grading.nonempty_anchor_of_isFaithful k E'.graded.grading E'.graded.isFaithful).some
  let t := e.crossedTensorator
  have hc' : t.CarriesTrivialBraiding :=
    GradedExtension.TwistedEquiv.crossedTensorator_carriesTrivialBraiding hc
  have he := t.mapsBraiding_η a' hω hc'
  refine ⟨TwistEquiv.ofTensorator t he e.inclIso e.inclIso_tensor fun g b =>
    lift_of_crossing t he a' e.inclIso g b fun X hX => ?_⟩
  have hU := E.graded.incl_obj_mem b
  have hn := E'.crossed.trivialBraiding_naturality_left (t.map_component 1 _ hU)
    (E'.graded.incl_obj_mem b) (e.inclIso.hom.app b) (e.functor.obj X)
  have h := hd g b X hX
  have h' := hc' _ hU X
  rw [← cancel_epi (e.functor.map (E.crossed.trivialBraiding _ hU X).hom)]
  simp only [twistHom, BraidedGCrossed.doubleBraidingOne, Iso.trans_hom, whiskerRightIso_hom,
    Functor.map_comp, Category.assoc] at h ⊢
  refine (congrArg (_ ≫ ·) ((congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans
    (Category.assoc _ _ _))).trans (h.trans ?_)
  erw [reassoc_of% hn, reassoc_of% h']
  rfl

variable [CharZero k] [IsFusion k C.carrier] [Finite G]

/-- **Any two extensions with lift `L` differ by a twist**, when `C` is non-degenerate. -/
theorem exists_twistEquiv (hC : HasTrivialMugerCenter C.carrier) (E E₂ : LiftedExtension L) :
    ∃ ω : G → G → G → kˣ, IsUnitalCocycle ω ∧ Nonempty (TwistEquiv ω E E₂) := by
  have : Simple (𝟙_ C.carrier) := IsFusion.simple_unit k C.carrier
  let hN : IsFusion k C.carrier ∧ HasTrivialMugerCenter C.carrier := ⟨inferInstance, hC⟩
  obtain ⟨Φ⟩ := LiftRealisation.nonempty_comparison hC (E.realisation hN) (E₂.realisation hN)
  have hM : ∀ g, ((E.realisation hN).module g).revBimod.IsInvertible := fun g =>
    @SemisimpleModuleCat.IsInvertible.toBimod k _ _ _ C (reverseBraiding C.carrier) _
      ((E.realisation hN).module g) (hasTrivialMugerCenter_reverseBraiding hC)
      ((E.realisation hN).isInvertible g)
  obtain ⟨ω, θ, hω, hθ, ha⟩ := BimodClass.exists_unital_change_scalar hM
    (c := fun p => (E.realisation hN).product p) (c' := fun p => (E₂.realisation hN).product p)
    (a := fun p q p' q' => E.assoc hN p q p' q') (a' := fun p q p' q' => E₂.assoc hN p q p' q')
    (fun p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ u v r s => by
      rw [Units.val_one, one_smul]
      exact E.central.gluingData.pentagon p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ u v r s)
    (fun p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ u v r s => by
      rw [Units.val_one, one_smul]
      exact E₂.central.gluingData.pentagon p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ u v r s)
    Φ.functor Φ.isEquivalence Φ.isInduced
  obtain ⟨e, η, hc, hl, -⟩ := ModuleGluingData.Model.exists_twistedEquiv E.central.model
    E₂.central.model (Φ := Φ.functor) Φ.isEquivalence Φ.isModuleFunctor @θ @hθ hω.map_one_left
    hω.map_one_mid ha
  have hc' : GradedExtension.TwistedEquiv.CarriesCentral (E := E.graded) (E' := E₂.graded) e
      E.central E₂.central := fun X U hU => by
    have h := hc X U hU
    erw [E₂.central.model_central_β, E.central.model_central_β] at h
    exact h
  refine ⟨ω, hω, nonempty_twistEquiv_of_twistedEquiv (E := E) (E' := E₂) e
    (fun g h => ⟨hω.map_one_mid g h, hω.map_one_right g h⟩) hc' fun g b X hX => ?_⟩
  let m : (E.graded.componentModule g).carrier := ⟨X, hX⟩
  let n := (Φ.functor g).toFunctor.obj m
  have h₁ : ∀ b : C.carrier,
      (e.tensorIso (E.graded.incl.obj b) X).inv ≫ (e.inclIso.hom.app b ⊗ₘ (η g).hom.app m) =
        (η g).hom.app (b ⊙ₗ m) ≫ (δₗ (Φ.functor g).toFunctor b m).hom := fun b => by
    have h := hl g b m
    unfold GradedExtension.Tensorator.CarriesLeft at h
    erw [E.central.leftLineator_comp, e.functor.map_id, Category.id_comp,
      GradedExtension.leftLineator_comp, E₂.central.leftLineator_comp, Category.comp_id] at h
    exact h.symm
  have ht : (δₗ (Φ.functor g).toFunctor b m).hom ≫ (E₂.twistHom g b n.obj n.property).hom =
      ((Φ.functor g).toFunctor.map ((E.realisation hN).twist g b m).hom).hom ≫
        (δₗ (Φ.functor g).toFunctor ((autFunctor L g).obj b) m).hom :=
    congrArg (fun f => f.hom) (Φ.map_twist g b m)
  have hη : e.functor.map (E.twistHom g b X hX).hom ≫
      (η g).hom.app ((autFunctor L g).obj b ⊙ₗ m) = (η g).hom.app (b ⊙ₗ m) ≫
        ((Φ.functor g).toFunctor.map ((E.realisation hN).twist g b m).hom).hom :=
    (η g).hom.naturality ((E.realisation hN).twist g b m).hom
  have hn : E₂.graded.incl.obj b ◁ (η g).hom.app m ≫
      (E₂.twistHom g b n.obj n.property).hom =
        (E₂.twistHom g b (e.functor.obj X) (e.map_component g X hX)).hom ≫
          E₂.graded.incl.obj ((autFunctor L g).obj b) ◁ (η g).hom.app m := by
    simp only [twistHom, Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
    erw [E₂.crossed.doubleBraidingOne_naturality_right_assoc g _ (E₂.graded.incl_obj_mem b)
      (e.map_component g X hX) n.property ((η g).hom.app m), whisker_exchange]
    rfl
  let i : e.functor.obj X ≅ n.obj := (η g).app m
  let j := @whiskerLeftIso E₂.extension.total.carrier _ _
    (E₂.graded.incl.obj ((autFunctor L g).obj b)) _ _ i
  refine (cancel_mono j.hom).1 ?_
  simp only [Category.assoc]
  erw [← MonoidalCategory.tensorHom_def, h₁, ← hn]
  refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hη).trans
    (Category.assoc _ _ _))).trans ((congrArg (_ ≫ ·) ht.symm).trans ?_)
  refine Eq.trans ?_ (congrArg (_ ≫ ·)
    ((congrArg (· ≫ _) (MonoidalCategory.tensorHom_def _ _)).trans (Category.assoc _ _ _)))
  exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (h₁ b)).trans
    (Category.assoc _ _ _))).symm

end LiftedExtension

end TensorCat

end
