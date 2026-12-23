import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.LocalRetract
import Canon.Other.Proofs.Lemmas.Category.Modular.FermionOddTwist
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.FreeFactor

/-!
# The local modules between two minimal modular extensions

In the setting of the charge ratio of two extensions `M'`, `M` of a super-modular category `B`, the
only simple local modules over the gluing algebra centralizing the common fermion are the unit and
the fermion. Hence a simple local module on a pair of odd objects has a sixteenth root of unity as
its twist, and is a boson when that twist is one.
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents Limits MonoidalCategory
open scoped MonObj

namespace Canon

universe v u v₁ u₁

open CentralAlgebra (centralOf)
open FreeModule

/-- A retract with scalar endomorphisms of the image of an object of a semisimple category is a
retract of the image of a simple one. -/
theorem exists_simple_retract_obj {k : Type*} [Field k] {E : Type*} [Category* E] [Preadditive E]
    [HasFiniteBiproducts E] [IsSemisimpleCategory E] {D : Type*} [Category* D] [Preadditive D]
    [Linear k D] (F : E ⥤ D) [F.Additive] {P : D} [HasScalarEnd_o k P] {X : E}
    (r : Retract P (F.obj X)) : ∃ S, Simple S ∧ Nonempty (Retract P (F.obj S)) := by
  obtain ⟨n, T, p, i, hT, -, htot⟩ := (IsSemisimpleCategory.isSemisimpleObject X).exists_total
  have hne : (𝟙 P : P ⟶ P) ≠ 0 := fun h => zero_ne_one
    ((HasScalarEnd_o.bijective_smul_id (k := k) (X := P)).1 (by simp [h]) : (0 : k) = 1)
  obtain ⟨a, ha⟩ : ∃ a, r.i ≫ F.map (p a) ≫ F.map (i a) ≫ r.r ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    refine hne ?_
    rw [← r.retract, ← Category.id_comp r.r, ← F.map_id, ← htot, Functor.map_sum,
      Preadditive.sum_comp, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun a _ => by rw [F.map_comp, Category.assoc, hall a]
  set c := endScalar k (r.i ≫ F.map (p a) ≫ F.map (i a) ≫ r.r) with hc
  have h := endScalar_smul_id (k := k) (r.i ≫ F.map (p a) ≫ F.map (i a) ≫ r.r)
  rw [← hc] at h
  have hc0 : c ≠ 0 := fun h0 => ha (by rw [← h, h0, zero_smul])
  exact ⟨T a, hT a, ⟨⟨r.i ≫ F.map (p a), c⁻¹ • (F.map (i a) ≫ r.r), by
    rw [Linear.comp_smul, Category.assoc, ← h, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩⟩⟩

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B] [BraidedCategory B]
  [IsFusionCategory ℂ B]
  (M' M : MinimalModularExtension B) {Q : Type u₁} [Category.{v₁} Q] [Abelian Q]
  [Linear ℂ Q] [MonoidalCategory Q] [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [RigidCategory Q]
  [BraidedCategory Q] [RibbonCategory Q] [IsFusionCategory ℂ Q]
  (J' : M'.carrier ⥤ Q) [J'.Monoidal] [J'.Additive] (J : M.carrier ⥤ Q) [J.Monoidal] [J.Additive]
  (eqv : SimpleClass M'.carrier × SimpleClass M.carrier ≃ SimpleClass Q)
  (heqv : ∀ p, Nonempty ((eqv p).rep ≅ J'.obj p.1.rep ⊗ J.obj p.2.rep))
  (L : Q) [MonObj L] [IsCommMonObj L] {f : B}
  (hsupp : ∀ p, multiplicity ℂ L (eqv p) ≠ 0 →
    p.1 = unitClass ℂ M'.carrier → p.2 = unitClass ℂ M.carrier)
  (hconn : Module.finrank ℂ (𝟙_ Q ⟶ L) = 1)

include heqv hsupp hconn

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

variable (hf : IsFermion f)
  (hall : ∀ X : B, Simple X → muegerCentre B X → Nonempty (X ≅ 𝟙_ B) ∨ Nonempty (X ≅ f))
  (hfL : Centralizes (J.obj (M.incl.obj f)) L)
  (hfL' : Centralizes (J'.obj (M'.incl.obj f)) L)
  (hodd : ∀ p, ¬ M.incl.essImage p.2.rep →
    (β_ (eqv p).rep (J.obj (M.incl.obj f))).hom ≫ (β_ (J.obj (M.incl.obj f)) (eqv p).rep).hom =
      -𝟙 _)
  (hodd' : ∀ p, ¬ M'.incl.essImage p.1.rep →
    (β_ (eqv p).rep (J'.obj (M'.incl.obj f))).hom ≫
      (β_ (J'.obj (M'.incl.obj f)) (eqv p).rep).hom = -𝟙 _)
  (hglue : ∀ b : B, Nonempty ((⟨J'.obj (M'.incl.obj b)⟩ : FreeModule (centralOf L)) ≅
    ⟨J.obj (M.incl.obj b)⟩))
  (hcentr : ∀ d : B, Simple d → Centralizes (J.obj (M.incl.obj d)) L → muegerCentre B d)

include hf hall hfL hfL' hodd hodd' hglue hcentr

omit [RibbonCategory Q] in
/-- Only the unit and the fermion among the simple local modules centralize the fermion. -/
theorem MinimalModularExtension.nonempty_iso_of_centralizes_fermion (P : LocalModules L)
    [HasScalarEnd_o ℂ P] (hP : 𝟙 P ≠ 0)
    (hc : Centralizes P (LocalModules.ofCentralizes _ hfL)) :
    Nonempty (P ≅ 𝟙_ (LocalModules L)) ∨ Nonempty (P ≅ LocalModules.ofCentralizes _ hfL) := by
  classical
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := Q)
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := B)
  have : HasScalarEnd_o ℂ P.obj := by
    let e := InducedCategory.homLinearEquiv (R := ℂ)
      (F := (ObjectProperty.FullSubcategory.obj : LocalModules L → _)) (X := P) (Y := P)
    exact ⟨⟨fun a b h => (HasScalarEnd_o.bijective_smul_id (k := ℂ) (X := P)).1
      (ObjectProperty.hom_ext _ h),
      fun g => ⟨endScalar ℂ (ObjectProperty.homMk g : P ⟶ P), by
        exact congrArg (·.hom) (endScalar_smul_id (k := ℂ) (ObjectProperty.homMk g : P ⟶ P))⟩⟩⟩
  obtain ⟨S, hS, ⟨r⟩⟩ := exists_simple_retract_obj (k := ℂ)
    (ModuleCompletion.free (centralOf L)) (ModuleCompletion.retractFree P.obj)
  obtain ⟨e⟩ := SimpleClass.rep_mk S
  obtain ⟨p, hp⟩ := eqv.surjective (SimpleClass.mk S)
  let F := ModuleCompletion.free (centralOf L)
  let r₁ : Retract P.obj (F.obj (eqv p).rep) :=
    r.trans (Retract.ofIso (F.mapIso (e.symm ≪≫ eqToIso (congrArg SimpleClass.rep hp.symm))))
  obtain ⟨jf⟩ := hf.tensor_self
  -- both components lie in the image of `B`
  have h2 : M.incl.essImage p.2.rep := by_contra fun h =>
    LocalModules.not_centralizes_of_monodromy_eq_neg (k := ℂ) two_ne_zero hP r₁ hfL
      (Functor.Monoidal.μIso (M.incl ⋙ J) f f ≪≫ (M.incl ⋙ J).mapIso jf ≪≫
        (Functor.Monoidal.εIso (M.incl ⋙ J)).symm) (hodd p h) hc
  have h1 : M'.incl.essImage p.1.rep := by_contra fun h =>
    LocalModules.not_centralizes_of_monodromy_eq_neg (k := ℂ) two_ne_zero hP r₁ hfL'
      (Functor.Monoidal.μIso (M'.incl ⋙ J') f f ≪≫ (M'.incl ⋙ J').mapIso jf ≪≫
        (Functor.Monoidal.εIso (M'.incl ⋙ J')).symm) (hodd' p h)
      (hc.of_iso_right (LocalModules.ofCentralizesIso hfL' hfL (hglue f).some).symm)
  obtain ⟨a, ⟨ia⟩⟩ := h1
  obtain ⟨c, ⟨ic⟩⟩ := h2
  let j : F.obj (eqv p).rep ≅ (M.incl ⋙ J ⋙ F).obj (a ⊗ c) :=
    F.mapIso ((heqv p).some ≪≫ (J'.mapIso ia.symm ⊗ᵢ J.mapIso ic.symm)) ≪≫
      (Functor.Monoidal.μIso F _ _).symm ≪≫
      ((toKaroubi _).mapIso (hglue a).some ⊗ᵢ Iso.refl _) ≪≫
      Functor.Monoidal.μIso F _ _ ≪≫
      F.mapIso (Functor.Monoidal.μIso J _ _ ≪≫ J.mapIso (Functor.Monoidal.μIso M.incl a c))
  obtain ⟨d, hd, ⟨r₂⟩⟩ := exists_simple_retract_obj (k := ℂ) (M.incl ⋙ J ⋙ F)
    (r₁.trans (Retract.ofIso j))
  have := M.simple_obj_incl d
  obtain ⟨id'⟩ := SimpleClass.rep_mk (M.incl.obj d)
  have hfin : Module.finrank ℂ
      ((⟨J.obj (SimpleClass.mk (M.incl.obj d)).rep⟩ : FreeModule (centralOf L)) ⟶
        ⟨J.obj (SimpleClass.mk (M.incl.obj d)).rep⟩) = 1 :=
    (FreeModule.homLinearEquiv ℂ _ _).finrank_eq.trans
      ((M'.finrank_hom_obj_tensor M J' J eqv heqv L hsupp hconn _ _).trans
        (finrank_endomorphism_simple_eq_one ℂ _))
  let ζ : (⟨J.obj (M.incl.obj d)⟩ : FreeModule (centralOf L)) ≅
      ⟨J.obj (SimpleClass.mk (M.incl.obj d)).rep⟩ :=
    (FreeModule.free (centralOf L)).mapIso (J.mapIso id'.symm)
  have : HasScalarEnd_o ℂ (⟨J.obj (M.incl.obj d)⟩ : FreeModule (centralOf L)) :=
    HasScalarEnd_o.of_finrank ℂ ((HomFinrank.finrank_hom_congr ζ ζ).trans hfin)
  -- the idempotent of `P` in the free module on `d` is the identity
  obtain ⟨e₀, he₀, hl₀, ⟨iP⟩⟩ :=
      LocalModules.exists_iso_of_retract (P := P) (Z := J.obj (M.incl.obj d)) r₂
  have he1 : e₀ = 𝟙 _ := by
    have hs := endScalar_smul_id (k := ℂ) e₀
    have hc1 : endScalar ℂ e₀ * endScalar ℂ e₀ = endScalar ℂ e₀ := by rw [← endScalar_comp, he₀]
    rcases mul_left_eq_self₀.1 hc1 with h | h
    · rw [← hs, h, one_smul]
    · refine absurd ?_ hP
      rw [← cancel_mono iP.hom, zero_comp, Category.id_comp]
      refine ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ ?_)
      rw [← Karoubi.comp_p iP.hom.hom]
      exact (congrArg (iP.hom.hom.f ≫ ·) (show e₀ = 0 by rw [← hs, h, zero_smul])).trans comp_zero
  subst he1
  have hdL : Centralizes (J.obj (M.incl.obj d)) L :=
    LocalModules.centralizes_of_absorbsMonodromy_id hl₀
  have iP' : P ≅ LocalModules.ofCentralizes _ hdL := iP
  refine (hall d hd (hcentr d hd hdL)).imp (fun ⟨i⟩ => ?_) (fun ⟨i⟩ => ?_)
  · exact ⟨iP' ≪≫ (isLocalModule L).isoMk
      ((M.incl ⋙ J ⋙ F).mapIso i ≪≫ (Functor.Monoidal.εIso (M.incl ⋙ J ⋙ F)).symm)⟩
  · exact ⟨iP' ≪≫ (isLocalModule L).isoMk ((M.incl ⋙ J ⋙ F).mapIso i)⟩

/-- A local module on a pair of odd objects has a sixteenth root of unity as twist, and gives a
boson when the twist is one. -/
theorem MinimalModularExtension.exists_local_twist_pow_sixteen
    (hfβ : (β_ (J.obj (M.incl.obj f)) (J.obj (M.incl.obj f))).hom = -𝟙 _)
    (hA : CentralAlgebra.IsSeparable (centralOf L)) (hθ : (RibbonCategory.twist L).hom = 𝟙 L)
    (hpos : HasPositiveDimensions Q) (p : SimpleClass M'.carrier × SimpleClass M.carrier)
    (hp : ¬ M.incl.essImage p.2.rep)
    (he : ∃ e : (⟨(eqv p).rep⟩ : FreeModule (centralOf L)) ⟶ ⟨(eqv p).rep⟩,
      e ≫ e = e ∧ AbsorbsMonodromy e ∧ e.map ≠ 0) :
    twistScalar ℂ (eqv p).rep ^ 16 = 1 ∧ (twistScalar ℂ (eqv p).rep = 1 →
      ∃ b : BosonData (LocalModules L),
        Nonempty (Retract b.obj.obj ((ModuleCompletion.free (centralOf L)).obj (eqv p).rep))) := by
  classical
  let := LocalModules.abelian (k := ℂ) hA
  let := LocalModules.ribbonCategory hθ
  have := LocalModules.isFusionCategory (k := ℂ) hA hconn
  have hposL := LocalModules.hasPositiveDimensions hA hconn hθ hpos
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := LocalModules L)
  have : Finite (SimpleClass (LocalModules L)) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  have := simple_unit ℂ (C := LocalModules L)
  obtain ⟨e, hee, hea, he0⟩ := he
  -- a simple summand of the local module
  let P : LocalModules L := ⟨⟨⟨(eqv p).rep⟩, e, hee⟩, hea⟩
  have hP : 𝟙 P ≠ 0 := fun h => he0
    (congrArg (fun g : P ⟶ P => g.hom.f.map) h)
  obtain ⟨N, hN, r, hr⟩ := exists_simple_retract_comp_ne_zero hP
  let r' : Retract N.obj ((ModuleCompletion.free (centralOf L)).obj (eqv p).rep) :=
    (r.map (isLocalModule L).ι).trans (ModuleCompletion.retractFree P.obj)
  -- the fermion
  obtain ⟨jf⟩ := hf.tensor_self
  let F := ModuleCompletion.free (centralOf L)
  let f' := LocalModules.ofCentralizes _ hfL
  let tf : f' ⊗ f' ≅ 𝟙_ (LocalModules L) := (isLocalModule L).isoMk
    (Functor.Monoidal.μIso (M.incl ⋙ J ⋙ F) f f ≪≫ (M.incl ⋙ J ⋙ F).mapIso jf ≪≫
      (Functor.Monoidal.εIso (M.incl ⋙ J ⋙ F)).symm)
  have hfinv : IsInvertibleObject f' := ⟨f', ⟨tf⟩, ⟨tf⟩⟩
  have := hfinv.simple_tensor (𝟙_ (LocalModules L))
  have : Simple f' := Simple.of_iso (ρ_ f').symm
  have hff : IsFermion f' := ⟨this, ⟨tf⟩, LocalModules.braiding_self_ofCentralizes hfβ hfL⟩
  have hid : 𝟙 N ≠ 0 := id_nonzero N
  have hnc : ¬ Centralizes N f' :=
    LocalModules.not_centralizes_of_monodromy_eq_neg (k := ℂ) two_ne_zero hid r' hfL
      (Functor.Monoidal.μIso (M.incl ⋙ J) f f ≪≫ (M.incl ⋙ J).mapIso jf ≪≫
        (Functor.Monoidal.εIso (M.incl ⋙ J)).symm) (hodd p hp)
  have hcent : ∀ X : LocalModules L, Simple X → Centralizes X f' →
      Nonempty (X ≅ 𝟙_ (LocalModules L)) ∨ Nonempty (X ≅ f') := fun X hX hc =>
    M'.nonempty_iso_of_centralizes_fermion M J' J eqv heqv L hsupp hconn hf hall hfL hfL' hodd
      hodd' hglue hcentr X (id_nonzero X) hc
  have h1 : ¬ Nonempty (N ≅ 𝟙_ (LocalModules L)) := fun ⟨i⟩ =>
    hnc ((Centralizes.unit_right f').symm.of_iso_left i.symm)
  have h2 : ¬ Nonempty (N ≅ f') := fun ⟨i⟩ => hnc (Centralizes.of_iso_left i.symm (by
    rw [Centralizes, hff.braiding_self]; simp))
  have ht : twistScalar ℂ N = twistScalar ℂ (eqv p).rep :=
    LocalModules.twistScalar_eq_of_retract hθ r'
  rw [← ht]
  refine ⟨hff.twistScalar_pow_sixteen hcent N h1 h2 hposL, fun h => ?_⟩
  obtain ⟨b, rfl⟩ := hff.exists_bosonData hcent N h1 h2 hposL h
  exact ⟨b, ⟨r'⟩⟩

end Canon
