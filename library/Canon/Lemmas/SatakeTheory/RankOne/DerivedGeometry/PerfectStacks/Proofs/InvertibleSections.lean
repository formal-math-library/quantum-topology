import Canon.Lemmas.DerivedGeometry.PerfectStacks.UnitPowers
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.LineBundleTrivialisation

/-!
# Where a section of a power of a connective invertible module is invertible

Over a semifree algebra the endomorphisms of the unit are the functions, and on a connective
module with a connective inverse a function acts as tensoring with it, since near each prime the
module has a section and a cosection pairing to a function outside the prime.  So near each prime
a section of a power is, after inverting a function, a function times an invertible one: base
change inverts the section exactly when it makes that function a unit.

See more: Ben-Zvi–Francis–Nadler, Corollary 3.22.

## Main results

* `DerivedGeometry.PerfectStacks.exists_forall_isIso_baseChange_iff`: the functions.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet MonoidalCategory InfinityCat
  InfinityCat.Operators

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

open _root_.DerivedGeometry _root_.DerivedGeometry.PerfectStacks

section Powers

universe v w

variable {C : Type w} [Category.{v} C] [MonoidalCategory C]

/-- Powers of invertible objects are invertible. -/
theorem exists_linePower_inverse {M N : C} (e : M ⊗ N ≅ 𝟙_ C) :
    ∀ n, ∃ N' : C, Nonempty (linePower M n ⊗ N' ≅ 𝟙_ C) := by
  intro n
  induction n with
  | zero => exact ⟨𝟙_ C, ⟨λ_ _⟩⟩
  | succ n ih =>
    obtain ⟨_, ⟨e'⟩⟩ := ih
    exact ⟨_, ⟨tensorIsoUnitTensor e e'⟩⟩

/-- An endomorphism of the unit, on any object. -/
def rightAct (a : 𝟙_ C ⟶ 𝟙_ C) (X : C) : X ⟶ X :=
  (ρ_ X).inv ≫ X ◁ a ≫ (ρ_ X).hom

/-- The action is natural. -/
lemma comp_rightAct (a : 𝟙_ C ⟶ 𝟙_ C) {X Y : C} (f : X ⟶ Y) :
    f ≫ rightAct a Y = rightAct a X ≫ f := by
  simp only [rightAct, Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]

/-- On the unit the action is the endomorphism. -/
lemma rightAct_unit (a : 𝟙_ C ⟶ 𝟙_ C) : rightAct a (𝟙_ C) = a := by
  rw [rightAct, ← unitors_inv_equal, ← unitors_equal, leftUnitor_naturality,
    Iso.inv_hom_id_assoc]

/-- Every endomorphism of an invertible object is the action of one of the unit. -/
lemma exists_rightAct_eq [BraidedCategory C] {M N : C} (e : M ⊗ N ≅ 𝟙_ C) (f : M ⟶ M) :
    ∃ a, f = rightAct a M := by
  have := isEquivalence_tensorLeft_of_tensorIso e (β_ N M ≪≫ e)
  obtain ⟨a, ha⟩ := (tensorLeft M).map_surjective ((ρ_ M).hom ≫ f ≫ (ρ_ M).inv)
  refine ⟨a, ?_⟩
  rw [rightAct, show M ◁ a = _ from ha]
  simp

end Powers

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The functions are the endomorphisms of the unit of the monoidal homotopy category of
modules, with the module of the unit as comparison. -/
theorem exists_unitScalar :
    haveI := isEquivalence_underlyingToColours (modTensorCategory R)
    ∃ s : R.1.zeroHomology ≃* End (𝟙_ (HomotopyMod R)), ∀ t,
      (underlyingToColours (modTensorCategory R)).inv.map (s t) = scalarEnd t _ := by
  have hst : IsStableCategory (moduleCategory R) := isStableCategory_moduleCategory R
  have := hst.quasicategory
  let : Preadditive (hoFunctor.obj (moduleCategory R)) := hoPreadditive hst
  have := hasFiniteBiproducts_hoFunctor hst
  have : HasBinaryBiproducts (hoFunctor.obj (moduleCategory R)) :=
    hasBinaryBiproducts_of_finite_biproducts _
  let LD := underlyingToColours (modTensorCategory R)
  have : LD.IsEquivalence := isEquivalence_underlyingToColours _
  obtain ⟨i⟩ := nonempty_objColour_iso_unit (C := modTensorCategory R) (x := unitObject R)
    (isUnitObject_unitObject R (isSymmetricMonoidal_modProj R))
  let K : HomotopyMod R ⥤ hoFunctor.obj (moduleCategory R) := LD.inv
  have : K.Full := inferInstanceAs LD.inv.Full
  have : K.Faithful := inferInstanceAs LD.inv.Faithful
  let u : K.obj (𝟙_ (HomotopyMod R)) ≅ hoObj (unitObject R) :=
    K.mapIso i.symm ≪≫ (LD.asEquivalence.unitIso.app _).symm
  let one := 𝟙_ (HomotopyMod R)
  let s₀ : R.1.zeroHomology →* End (K.obj one) :=
    { toFun := fun t => scalarEnd t _
      map_one' := congrArg (fun z : CatCenter _ => z.app (K.obj one)) (map_one (scalarCenter R))
      map_mul' := fun t t' => congrArg (fun z : CatCenter _ => z.app (K.obj one))
        (map_mul (scalarCenter R) t t') }
  have hs₀ : Function.Bijective s₀ := by
    have h := (Iso.homCongr u.symm u.symm).bijective.comp
      (bijective_scalarEnd_unitObject (R := R))
    refine (congrArg Function.Bijective (funext fun t => ?_)).mp h
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ u.inv)
      (scalarEnd_naturality t u.hom)).trans (by simp; rfl))
  refine ⟨(MulEquiv.ofBijective s₀ hs₀).trans
    ((Functor.FullyFaithful.ofFullyFaithful K).mulEquivEnd one).symm, fun t => ?_⟩
  exact (Functor.FullyFaithful.ofFullyFaithful K).map_preimage _

/-- **On a connective invertible module functions act by tensoring.**  The hypothesis `hgen`
gives near each prime a map out of the unit and one into it that compose to a function outside
the prime. -/
theorem inv_map_rightAct
    {s : R.1.zeroHomology ≃* End (𝟙_ (HomotopyMod R))}
    (hs : haveI := isEquivalence_underlyingToColours (modTensorCategory R)
      ∀ t, (underlyingToColours (modTensorCategory R)).inv.map (s t) = scalarEnd t _)
    {M N : HomotopyMod R} (e : M ⊗ N ≅ 𝟙_ _)
    (hgen : ∀ p : Ideal R.1.zeroHomology, p.IsPrime →
      ∃ (c : R.1.zeroHomology) (u : 𝟙_ _ ⟶ M) (r : M ⟶ 𝟙_ _), c ∉ p ∧ u ≫ r = s c)
    (t : R.1.zeroHomology) :
    haveI := isEquivalence_underlyingToColours (modTensorCategory R)
    (underlyingToColours (modTensorCategory R)).inv.map (rightAct (s t) M) = scalarEnd t _ := by
  have hst : IsStableCategory (moduleCategory R) := isStableCategory_moduleCategory R
  have := hst.quasicategory
  let : Preadditive (hoFunctor.obj (moduleCategory R)) := hoPreadditive hst
  have := hasFiniteBiproducts_hoFunctor hst
  have : HasBinaryBiproducts (hoFunctor.obj (moduleCategory R)) :=
    hasBinaryBiproducts_of_finite_biproducts _
  have := isEquivalence_underlyingToColours (modTensorCategory R)
  let K : HomotopyMod R ⥤ hoFunctor.obj (moduleCategory R) :=
    (underlyingToColours (modTensorCategory R)).inv
  have : K.Full := inferInstanceAs (underlyingToColours (modTensorCategory R)).inv.Full
  have : K.Faithful := inferInstanceAs (underlyingToColours (modTensorCategory R)).inv.Faithful
  obtain ⟨a, ha⟩ := exists_rightAct_eq e
    ((Functor.FullyFaithful.ofFullyFaithful K).preimage (scalarEnd t (K.obj M)))
  obtain ⟨τ, rfl⟩ := s.surjective a
  have hK : K.map (rightAct (s τ) M) = scalarEnd t (K.obj M) := by
    rw [← ha, Functor.FullyFaithful.map_preimage]
  have hkill : ∀ p : Ideal R.1.zeroHomology, p.IsPrime → ∃ c, c ∉ p ∧ c * τ = c * t := by
    intro p hp
    obtain ⟨c, u, r, hc, hur⟩ := hgen p hp
    have h₁ : u ≫ rightAct (s τ) M = (s t : 𝟙_ _ ⟶ 𝟙_ _) ≫ u := by
      refine K.map_injective ?_
      rw [K.map_comp, hK, K.map_comp, hs]
      exact scalarEnd_naturality t (K.map u)
    rw [comp_rightAct, rightAct_unit] at h₁
    have h₂ := congrArg (· ≫ r) h₁
    simp only [Category.assoc, hur] at h₂
    exact ⟨c, hc, s.injective (by rw [map_mul, map_mul]; exact h₂)⟩
  obtain rfl : τ = t := by
    by_contra hne
    let I : Ideal R.1.zeroHomology :=
      { carrier := {c | c * τ = c * t}
        add_mem' := fun {a b} (ha : a * τ = a * t) (hb : b * τ = b * t) => by
          change (a + b) * τ = (a + b) * t
          rw [add_mul, add_mul, ha, hb]
        zero_mem' := (zero_mul τ).trans (zero_mul t).symm
        smul_mem' := fun r a (ha : a * τ = a * t) => by
          change r * a * τ = r * a * t
          rw [mul_assoc, mul_assoc, ha] }
    obtain ⟨p, hp, hIp⟩ := Ideal.exists_le_maximal I fun h => hne (by
      have h1 : (1 : R.1.zeroHomology) * τ = 1 * t := ((Ideal.eq_top_iff_one I).1 h :)
      rwa [one_mul, one_mul] at h1)
    obtain ⟨c, hc, hcI⟩ := hkill p hp.isPrime
    exact hc (hIp hcI)
  exact hK

/-- **Where a section of a power of a connective invertible module is invertible.**  Near each
prime there are functions `c` outside it and `a` so that base change along a map making `c` a
unit inverts the section exactly when it makes `a` one. -/
theorem exists_forall_isIso_baseChange_iff {A A' W : HomotopyMod R}
    {M M' : SemifreeModule R.1.obj}
    (hM : ∀ m < 0, M.toDGModule.HomologyVanishes m)
    (hM' : ∀ m < 0, M'.toDGModule.HomologyVanishes m) (e : A ≅ moduleColour R M)
    (e' : A' ≅ moduleColour R M') (φ₀ : A ⊗ A' ≅ 𝟙_ _) (n : ℕ) (w : W ≅ linePower A n)
    (σ : 𝟙_ _ ⟶ W) (p : Ideal R.1.zeroHomology) [p.IsPrime] :
    haveI := isEquivalence_underlyingToColours (modTensorCategory R)
    ∃ c a : R.1.zeroHomology, c ∉ p ∧
      ∀ {S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1),
        Nonempty ((hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.obj
            ((underlyingToColours (modTensorCategory R)).inv.obj (𝟙_ _)) ≅
          hoObj (unitObject S)) →
        IsUnit (CommDGAlgCat.zeroHomologyMap φ c) →
          (IsIso ((hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor.map
              ((underlyingToColours (modTensorCategory R)).inv.map σ)) ↔
            IsUnit (CommDGAlgCat.zeroHomologyMap φ a)) := by
  have hst : IsStableCategory (moduleCategory R) := isStableCategory_moduleCategory R
  have := hst.quasicategory
  let : Preadditive (hoFunctor.obj (moduleCategory R)) := hoPreadditive hst
  have := hasFiniteBiproducts_hoFunctor hst
  have : HasBinaryBiproducts (hoFunctor.obj (moduleCategory R)) :=
    hasBinaryBiproducts_of_finite_biproducts _
  have := isEquivalence_underlyingToColours (modTensorCategory R)
  let K : HomotopyMod R ⥤ hoFunctor.obj (moduleCategory R) :=
    (underlyingToColours (modTensorCategory R)).inv
  have : K.Full := inferInstanceAs (underlyingToColours (modTensorCategory R)).inv.Full
  have : K.Faithful := inferInstanceAs (underlyingToColours (modTensorCategory R)).inv.Faithful
  obtain ⟨s, hs⟩ := exists_unitScalar (R := R)
  -- sections and cosections of the power near each prime
  let J : linePower (𝟙_ (HomotopyMod R)) n ≅ 𝟙_ _ :=
    (asIso (unitPower (𝟙 (𝟙_ (HomotopyMod R))) n)).symm
  have hgen : ∀ q : Ideal R.1.zeroHomology, q.IsPrime →
      ∃ (c : R.1.zeroHomology) (u : 𝟙_ _ ⟶ W) (r : W ⟶ 𝟙_ _), c ∉ q ∧ u ≫ r = s c := by
    intro q hq
    obtain ⟨c₀, hc₀, u, v, e₁, e₂, hcomp⟩ := exists_pairing_scalar hM hM' e e' φ₀ q
    have hcomp' : e₁.hom ≫ (u ⊗ₘ v) ≫ e₂.hom = s c₀ :=
      K.map_injective (hcomp.trans (hs c₀).symm)
    obtain ⟨ε, hε⟩ := s.surjective ((λ_ (𝟙_ (HomotopyMod R))).inv ≫ e₁.inv)
    have hεu : IsUnit ε := by
      refine (MulEquiv.isUnit_map s).1 ((isUnit_iff_isIso _).2 ?_)
      rw [hε]
      infer_instance
    let r₁ : A ⟶ 𝟙_ _ := (ρ_ A).inv ≫ A ◁ v ≫ e₂.hom
    have hur : u ≫ r₁ = s (c₀ * ε) := by
      simp only [r₁, map_mul, End.mul_def, hε]
      rw [← hcomp', rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc, ← unitors_inv_equal]
      simp
    refine ⟨(c₀ * ε) ^ n, unitPower u n ≫ w.inv, w.hom ≫ linePowerMap r₁ n ≫ J.hom,
      fun h => ?_, ?_⟩
    · rcases hq.mem_or_mem (hq.mem_of_pow_mem n h) with h' | h'
      exacts [hc₀ h', hq.ne_top (Ideal.eq_top_of_isUnit_mem _ h' hεu)]
    rw [map_pow, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, ← unitPower_comp, hur,
      ← Category.comp_id (s (c₀ * ε) : 𝟙_ _ ⟶ 𝟙_ _), unitPower_smul, Category.assoc]
    simp [J]
  obtain ⟨N, ⟨eN⟩⟩ := exists_linePower_inverse φ₀ n
  have hact := inv_map_rightAct hs (tensorIsoUnitOfIso w eN) hgen
  obtain ⟨c, u, r, hc, hur⟩ := hgen p inferInstance
  obtain ⟨δ, hδ⟩ : ∃ δ, r ≫ u = rightAct (s δ) W := by
    obtain ⟨a, ha⟩ := exists_rightAct_eq (tensorIsoUnitOfIso w eN) (r ≫ u)
    obtain ⟨δ, rfl⟩ := s.surjective a
    exact ⟨δ, ha⟩
  have hcc : c * c = δ * c := by
    refine s.injective ?_
    have h₁ : (u ≫ r) ≫ u = u ≫ rightAct (s δ) W := by rw [Category.assoc, hδ]
    rw [comp_rightAct, rightAct_unit, hur] at h₁
    have h₂ := congrArg (· ≫ r) h₁
    simp only [Category.assoc, hur] at h₂
    rw [mul_comm δ c, map_mul, map_mul]
    exact h₂
  -- with a cosection multiplied by the function both composites are the scalar of its square
  let r' : W ⟶ 𝟙_ _ := r ≫ s c
  have hur' : K.map u ≫ K.map r' = scalarEnd (c * c) _ := by
    rw [← K.map_comp, ← hs, map_mul, End.mul_def, ← Category.assoc, hur]
  have hru' : K.map r' ≫ K.map u = scalarEnd (c * c) _ := by
    rw [← K.map_comp, ← hact, hcc]
    refine congrArg K.map ?_
    rw [Category.assoc, show (s c : 𝟙_ _ ⟶ 𝟙_ _) ≫ u = u ≫ rightAct (s c) W by
      rw [comp_rightAct, rightAct_unit], ← Category.assoc, hδ]
    simp only [rightAct, Category.assoc, Iso.hom_inv_id_assoc, map_mul, End.mul_def]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc]
    refine congrArg (fun x => (ρ_ W).inv ≫ W ◁ x ≫ (ρ_ W).hom) ?_
    rw [← End.mul_def, ← End.mul_def, ← map_mul, ← map_mul, mul_comm]
  obtain ⟨a, ha⟩ := s.surjective (σ ≫ r')
  refine ⟨c * c, a, fun h => (‹p.IsPrime›.mem_or_mem h).elim hc hc, fun {S} φ ⟨iS⟩ hu => ?_⟩
  have hstS : IsStableCategory (moduleCategory S) := isStableCategory_moduleCategory S
  have := hstS.quasicategory
  let : Preadditive (hoFunctor.obj (moduleCategory S)) := hoPreadditive hstS
  have := hasFiniteBiproducts_hoFunctor hstS
  have : HasBinaryBiproducts (hoFunctor.obj (moduleCategory S)) :=
    hasBinaryBiproducts_of_finite_biproducts _
  let F := (hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor
  have hr : IsIso (F.map (K.map r')) := by
    have h₁ : IsIso (F.map (K.map u) ≫ F.map (K.map r')) := by
      rw [← F.map_comp, hur', map_baseChange_scalarEnd]
      exact isIso_scalarEnd hu _
    have h₂ : IsIso (F.map (K.map r') ≫ F.map (K.map u)) := by
      rw [← F.map_comp, hru', map_baseChange_scalarEnd]
      exact isIso_scalarEnd hu _
    have : IsSplitMono (F.map (K.map r')) :=
      ⟨⟨⟨F.map (K.map u) ≫ inv (F.map (K.map r') ≫ F.map (K.map u)), by
        rw [← Category.assoc, IsIso.hom_inv_id]⟩⟩⟩
    have : IsSplitEpi (F.map (K.map r')) :=
      ⟨⟨⟨inv (F.map (K.map u) ≫ F.map (K.map r')) ≫ F.map (K.map u), by
        rw [Category.assoc, IsIso.inv_hom_id]⟩⟩⟩
    exact isIso_of_mono_of_isSplitEpi _
  have hσ : F.map (K.map σ) ≫ F.map (K.map r') =
      scalarEnd (CommDGAlgCat.zeroHomologyMap φ a) _ := by
    rw [← F.map_comp, ← K.map_comp, ← ha, hs, map_baseChange_scalarEnd]
  refine (isIso_comp_right_iff (F.map (K.map σ)) (F.map (K.map r'))).symm.trans ?_
  rw [hσ]
  refine ⟨fun h => ?_, fun h => isIso_scalarEnd h _⟩
  -- an invertible scalar on the algebra is a unit
  let X₀ : hoFunctor.obj (moduleCategory S) := hoObj (unitObject S)
  have hX : IsIso (scalarEnd (CommDGAlgCat.zeroHomologyMap φ a) X₀) := by
    have h' : scalarEnd (CommDGAlgCat.zeroHomologyMap φ a) X₀ =
        iS.inv ≫ scalarEnd (CommDGAlgCat.zeroHomologyMap φ a) _ ≫ iS.hom := by
      rw [← scalarEnd_naturality _ iS.hom, Iso.inv_hom_id_assoc]
    rw [h']
    infer_instance
  obtain ⟨b, hb⟩ := bijective_scalarEnd_unitObject.2
    (inv (scalarEnd (CommDGAlgCat.zeroHomologyMap φ a) X₀))
  refine IsUnit.of_mul_eq_one b (bijective_scalarEnd_unitObject.1 ?_)
  change scalarEnd (CommDGAlgCat.zeroHomologyMap φ a * b) X₀ = scalarEnd 1 X₀
  refine ((congrArg (fun z : CatCenter _ => z.app X₀)
    (map_mul (scalarCenter S) (CommDGAlgCat.zeroHomologyMap φ a) b)).trans ?_).trans
      (congrArg (fun z : CatCenter _ => z.app X₀) (map_one (scalarCenter S))).symm
  change scalarEnd b X₀ ≫ scalarEnd (CommDGAlgCat.zeroHomologyMap φ a) X₀ = 𝟙 _
  rw [show scalarEnd b X₀ = _ from hb, IsIso.inv_hom_id]

end SatakeTheory.RankOne.DerivedGeometry.PerfectStacks

end
