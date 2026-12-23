import Canon.Other.Proofs.Category.Center.Abelian
import Canon.Other.Proofs.Category.Center.Dual
import Canon.Other.Proofs.Lemmas.Category.Center.DoubleHom
import Canon.Other.Proofs.Lemmas.Category.Center.SectionCharZero
import Canon.Other.Proofs.Lemmas.Category.HomFinrank
import Canon.Other.Proofs.Lemmas.Category.Modular.SplitFamily
import Canon.Other.Proofs.Lemmas.Category.Splitting.Natural

/-!
# The pairing of a braided fusion category with trivial Müger centre

In the centre of a braided category let `I` be the direct sum, over the simple objects `s`, of
`sᘁ` crossed by the braiding tensor `s` crossed by the inverse braiding, with the sum of the
evaluations as `ε : I ⟶ 𝟙`. With split simple objects and trivial Müger centre, if the
monomorphisms into `I` split, moving `ε` past each object identifies the morphisms `m ⟶ I` of the
category with the natural transformations `m ⊗ - ⟶ id`. In characteristic zero they split.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits

namespace Canon.DrinfeldCenter

universe w v u

attribute [local instance] Abelian.hasFiniteBiproducts

section Crossing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism from an object of the centre to the unit, moved past each object by the
half-braiding. -/
noncomputable def crossing (Z : DrinfeldCenter C) (φ : Z.1 ⟶ 𝟙_ C) : tensorLeft Z.1 ⟶ 𝟭 C where
  app x := (Z.2.β x).hom ≫ x ◁ φ ≫ (ρ_ x).hom
  naturality x y f := by
    change Z.1 ◁ f ≫ (Z.2.β y).hom ≫ y ◁ φ ≫ (ρ_ y).hom =
      ((Z.2.β x).hom ≫ x ◁ φ ≫ (ρ_ x).hom) ≫ f
    simp only [Category.assoc]
    rw [← Category.assoc (Z.1 ◁ f), Z.2.naturality, Category.assoc, ← whisker_exchange_assoc,
      rightUnitor_naturality]

theorem crossing_app (Z : DrinfeldCenter C) (φ : Z.1 ⟶ 𝟙_ C) (x : C) :
    (crossing Z φ).app x = (Z.2.β x).hom ≫ x ◁ φ ≫ (ρ_ x).hom :=
  rfl

theorem crossing_app_unit (Z : DrinfeldCenter C) (φ : Z.1 ⟶ 𝟙_ C) :
    (crossing Z φ).app (𝟙_ C) = (ρ_ Z.1).hom ≫ φ := by
  rw [crossing_app, halfBraiding_unit]
  monoidal

/-- A morphism of the centre before the crossing goes into the morphism to the unit. -/
theorem whiskerRight_comp_crossing {Z Z' : DrinfeldCenter C} (g : Z' ⟶ Z) (φ : Z.1 ⟶ 𝟙_ C)
    (x : C) : g.f ▷ x ≫ (crossing Z φ).app x = (crossing Z' (g.f ≫ φ)).app x := by
  rw [crossing_app, crossing_app, reassoc_of% (g.comm x), MonoidalCategory.whiskerLeft_comp,
    Category.assoc]

theorem crossing_app_tensor (Z : DrinfeldCenter C) (φ : Z.1 ⟶ 𝟙_ C) (U x : C) :
    (crossing Z φ).app (U ⊗ x) = (α_ _ _ _).inv ≫ (Z.2.β U).hom ▷ x ≫ (α_ _ _ _).hom ≫
      U ◁ (crossing Z φ).app x := by
  rw [crossing_app, Z.2.monoidal, crossing_app]
  monoidal

end Crossing

section Retraction

variable (k : Type w) [Field k] {C : Type u} [Category.{w} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [CharZero k] [IsMultifusionCategory k C]

include k in
/-- In characteristic zero a morphism of the centre of a multifusion category with a retraction
in the category has a retraction in the centre. -/
theorem exists_retraction {X Y : DrinfeldCenter C} (i : X ⟶ Y) (r : Y.1 ⟶ X.1)
    (hr : i.f ≫ r = 𝟙 X.1) : ∃ t : Y ⟶ X, i ≫ t = 𝟙 X := by
  have : IsSemisimpleCategory C := IsMultifusionCategory.toIsSemisimpleCategory k
  have : IsSplitMono i.f := ⟨⟨⟨r, hr⟩⟩⟩
  have : Mono ((forget C).map i) := inferInstanceAs (Mono i.f)
  have : Mono i := (forget C).mono_of_mono_map this
  have := epi_f (cokernel.π i)
  obtain ⟨r', hr'⟩ := exists_retract_of_epi (cokernel.π i).f
  obtain ⟨t, ht⟩ := exists_section (k := k) (cokernel.π i) r'.i (by rw [← hr']; exact r'.retract)
  have h : (𝟙 Y - cokernel.π i ≫ t) ≫ cokernel.π i = 0 := by
    simp [Preadditive.sub_comp, ht]
  refine ⟨Abelian.monoLift i _ h, (cancel_mono i).1 ?_⟩
  rw [Category.assoc, Abelian.monoLift_comp, Preadditive.comp_sub, ← Category.assoc,
    cokernel.condition]
  simp

include k in
/-- In characteristic zero the monomorphisms of the centre of a multifusion category split. -/
theorem isSplitMono_of_charZero {X Y : DrinfeldCenter C} (i : X ⟶ Y) [Mono i] : IsSplitMono i := by
  have : IsSemisimpleCategory C := IsMultifusionCategory.toIsSemisimpleCategory k
  have := mono_f i
  obtain ⟨r, hr⟩ := exists_retract_of_mono i.f
  obtain ⟨t, ht⟩ := exists_retraction k i r.r (by rw [← hr]; exact r.retract)
  exact ⟨⟨⟨t, ht⟩⟩⟩

end Retraction

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

variable (C) [BraidedCategory C] [Finite (SimpleClass C)]

/-- The product of `sᘁ` crossed by the braiding with `s` crossed by the inverse braiding. -/
noncomputable abbrev pairingSummand (s : SimpleClass C) : DrinfeldCenter C :=
  (ofBraided C).obj (s.repᘁ : C) ⊗ (ofBraidedInv C).obj s.rep

/-- The sum of the `pairingSummand`s over the simple objects. -/
noncomputable def pairingObj : DrinfeldCenter C :=
  ⨁ pairingSummand C

/-- The sum of the evaluations of the simple objects, on `pairingObj`. -/
noncomputable def pairingCounit : (pairingObj C).1 ⟶ 𝟙_ C :=
  haveI := Fintype.ofFinite (SimpleClass C)
  ∑ s : SimpleClass C, (biproduct.π (pairingSummand C) s).f ≫ ε_ s.rep (s.repᘁ : C)

variable {C} [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [IsFusionCategory k C]
  (hC : HasTrivialMuegerCentre C)
include k hC

/-- An endomorphism of `pairingObj` in the centre vanishes if it kills the evaluations. -/
theorem eq_zero_of_comp_pairingCounit (e : pairingObj C ⟶ pairingObj C)
    (he : e.f ≫ pairingCounit C = 0) : e = 0 := by
  classical
  let := Fintype.ofFinite (SimpleClass C)
  have : IsSemisimpleCategory C := IsMultifusionCategory.toIsSemisimpleCategory k
  have hs := isSplittingFamily_simpleRep k (C := C)
  let c := fun s t : SimpleClass C =>
    biproduct.ι (pairingSummand C) s ≫ e ≫ biproduct.π (pairingSummand C) t
  have off : ∀ s t, s ≠ t → c s t = 0 := fun s t hst => hom_ext <| by
    refine Submodule.span_le (p := ⊥).2 ?_ (mem_span_tensorHom k hC (c s t))
    rintro _ ⟨ψ, ψ', rfl⟩
    have h0 : ψ ⊗ₘ (0 : s.rep ⟶ t.rep) = 0 := by simp
    exact (congrArg (ψ ⊗ₘ ·) (hs.eq_zero s t hst ψ')).trans h0
  have diag : ∀ s, ∃ G : (s.repᘁ : C) ⟶ (s.repᘁ : C), (c s s).f = G ▷ s.rep := fun s => by
    have hmem := mem_span_tensorHom k hC (c s s)
    generalize (c s s).f = g₀ at hmem ⊢
    induction hmem using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨ψ, ψ', rfl⟩ := hg
      obtain ⟨r, rfl⟩ := hs.exists_smul s ψ'
      have h : ψ ⊗ₘ (r • 𝟙 s.rep) = (r • ψ) ▷ s.rep := by simp [tensorHom_def]
      exact ⟨r • ψ, h⟩
    | zero => exact ⟨0, ((tensorRight s.rep).map_zero _ _).symm⟩
    | add a b _ _ ha hb =>
      obtain ⟨G, rfl⟩ := ha
      obtain ⟨G', rfl⟩ := hb
      exact ⟨G + G', (MonoidalPreadditive.add_whiskerRight ..).symm⟩
    | smul r a _ ha =>
      obtain ⟨G, rfl⟩ := ha
      exact ⟨r • G, (MonoidalLinear.smul_whiskerRight ..).symm⟩
  have hz : ∀ s t, c s t = 0 := fun s t => ?_
  · refine biproduct.hom_ext' _ _ fun s => biproduct.hom_ext _ _ fun t =>
      ((Category.assoc _ _ _).trans (hz s t)).trans ?_
    exact ((congrArg (· ≫ _) comp_zero).trans zero_comp).symm
  by_cases hst : s = t
  · subst hst
    obtain ⟨G, hG⟩ := diag s
    have h0 : ∑ t, (c s t).f ≫ ε_ t.rep (t.repᘁ : C) = 0 := by
      have h := congrArg ((biproduct.ι (pairingSummand C) s).f ≫ ·) he
      simp only [pairingCounit, Preadditive.comp_sum] at h
      refine Eq.trans (Eq.trans (Finset.sum_congr rfl fun t _ => ?_)
        (Preadditive.comp_sum _ _ _).symm) (h.trans comp_zero)
      exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))
    rw [Finset.sum_eq_single s (fun t _ ht => by rw [off s t ht.symm]; exact zero_comp) (by simp),
      hG] at h0
    have h1 : (tensorRightHomEquiv (s.repᘁ : C) s.rep (s.repᘁ : C) (𝟙_ C)).symm
        (G ≫ (λ_ _).inv) = 0 := by
      rw [tensorRightHomEquiv_symm_naturality]
      refine Eq.trans ?_ h0
      congr 1
      simp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
      monoidal
    have hG0 : G = 0 := by
      rw [← cancel_mono (λ_ (s.repᘁ : C)).inv, (Equiv.symm_apply_eq _).1 h1, zero_comp]
      simp [tensorRightHomEquiv]
    refine hom_ext ?_
    rw [hG, hG0]
    exact (tensorRight s.rep).map_zero _ _
  · exact off s t hst

variable (hI : ∀ ⦃J : DrinfeldCenter C⦄ (i : J ⟶ pairingObj C) [Mono i], IsSplitMono i)
include hI

/-- A morphism into `pairingObj` that the evaluations kill past every object is zero. -/
theorem eq_zero_of_crossing_pairingCounit {m : C} (f : m ⟶ (pairingObj C).1)
    (hf : ∀ x, f ▷ x ≫ (crossing _ (pairingCounit C)).app x = 0) : f = 0 := by
  have : IsSemisimpleCategory C := IsMultifusionCategory.toIsSemisimpleCategory k
  have hs := isSplittingFamily_simpleRep k (C := C)
  let I : DrinfeldCenter C := pairingObj C
  let θ : tensorLeft I.1 ⟶ 𝟭 C := crossing I (pairingCounit C)
  let P : I.1 ⟶ ⨁ fun s : SimpleClass C => s.rep ⊗ (s.repᘁ : C) :=
    biproduct.lift fun s => tensorRightHomEquiv I.1 s.rep (s.repᘁ : C) s.rep (θ.app s.rep)
  let ι := kernel.ι P
  have hπ : ∀ s, P ≫ biproduct.π _ s =
      tensorRightHomEquiv I.1 s.rep (s.repᘁ : C) s.rep (θ.app s.rep) := fun s =>
    biproduct.lift_π _ _
  have hι : ∀ x, ι ▷ x ≫ θ.app x = 0 := fun x => hs.natural_ext (F := tensorLeft (kernel P))
    (G := 𝟭 C) (η := fun x => ι ▷ x ≫ θ.app x) (η' := fun x => 0)
    (fun {x y} g => by
      change kernel P ◁ g ≫ ι ▷ y ≫ _ = (ι ▷ x ≫ _) ≫ g
      rw [whisker_exchange_assoc, Category.assoc]
      exact congrArg (ι ▷ x ≫ ·) (θ.naturality g))
    (fun g => by simp) (fun s => by
      have h : ι ≫ tensorRightHomEquiv I.1 s.rep (s.repᘁ : C) s.rep (θ.app s.rep) = 0 := by
        rw [← hπ, ← Category.assoc, kernel.condition, zero_comp]
      have h' := congrArg (tensorRightHomEquiv (kernel P) s.rep (s.repᘁ : C) s.rep).symm h
      rw [tensorRightHomEquiv_symm_naturality, Equiv.symm_apply_apply] at h'
      exact h'.trans (by simp [tensorRightHomEquiv])) x
  have hg : ∀ U, (ι ▷ U ≫ (I.2.β U).hom) ≫ U ◁ P = 0 := fun U => by
    have hπ' : ∀ s, (ι ▷ U ≫ (I.2.β U).hom) ≫ U ◁ (P ≫ biproduct.π _ s) = 0 := fun s => by
      rw [hπ, ← cancel_mono (α_ U s.rep (s.repᘁ : C)).inv, zero_comp]
      refine (tensorRightHomEquiv _ s.rep (s.repᘁ : C) _).symm.injective ?_
      rw [Category.assoc, tensorRightHomEquiv_symm_naturality]
      have h : (tensorRightHomEquiv (U ⊗ I.1) s.rep (s.repᘁ : C) (U ⊗ s.rep)).symm
          (U ◁ tensorRightHomEquiv I.1 s.rep (s.repᘁ : C) s.rep (θ.app s.rep) ≫
            (α_ _ _ _).inv) = (α_ _ _ _).hom ≫ U ◁ θ.app s.rep := by
        conv_rhs => rw [← Equiv.symm_apply_apply
          (tensorRightHomEquiv I.1 s.rep (s.repᘁ : C) s.rep) (θ.app s.rep)]
        generalize tensorRightHomEquiv I.1 s.rep (s.repᘁ : C) s.rep (θ.app s.rep) = p
        simp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
        monoidal
      rw [h, comp_whiskerRight, Category.assoc]
      refine Eq.trans ?_ (Eq.trans (congrArg ((α_ _ _ _).hom ≫ ·) (hι (U ⊗ s.rep)))
        (by simp [tensorRightHomEquiv]))
      rw [crossing_app_tensor]
      simp [θ]
    let := Fintype.ofFinite (SimpleClass C)
    have hP : U ◁ P = U ◁ ∑ s : SimpleClass C,
        (P ≫ biproduct.π (fun s : SimpleClass C => s.rep ⊗ (s.repᘁ : C)) s) ≫
          biproduct.ι (fun s : SimpleClass C => s.rep ⊗ (s.repᘁ : C)) s := by
      simp only [Category.assoc, ← Preadditive.comp_sum]
      exact congrArg (U ◁ ·) ((congrArg (P ≫ ·)
        (IsBilimit.total (biproduct.isBilimit _))).trans (Category.comp_id P)).symm
    refine (congrArg ((ι ▷ U ≫ (I.2.β U).hom) ≫ ·) hP).trans ?_
    simp only [whiskerLeft_sum, MonoidalCategory.whiskerLeft_comp, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [← Category.assoc, ← Category.assoc, Category.assoc _ (U ◁ P),
      ← MonoidalCategory.whiskerLeft_comp, hπ' s, zero_comp]
  have : ∀ U, Mono (U ◁ ι) := fun U => (tensorLeft U).map_mono ι
  let hom : ∀ U, kernel P ⊗ U ⟶ U ⊗ kernel P := fun U =>
    (isLimitOfHasKernelOfPreservesLimit (tensorLeft U) P).lift (KernelFork.ofι _ (hg U))
  have hhom : ∀ U, hom U ≫ U ◁ ι = ι ▷ U ≫ (I.2.β U).hom := fun U =>
    Fork.IsLimit.lift_ι (isLimitOfHasKernelOfPreservesLimit (tensorLeft U) P)
  have hiso : ∀ U, IsIso (hom U) := fun U => by
    have : Mono (ι ▷ U) := (tensorRight U).map_mono ι
    have : Mono (hom U ≫ U ◁ ι) := by rw [hhom]; infer_instance
    have : Mono (hom U) := mono_of_mono (hom U) (U ◁ ι)
    have hinj : Function.Injective
        (Linear.rightComp k (kernel P ⊗ U) (hom U ≫ (β_ U (kernel P)).hom)) :=
      fun a b h => (cancel_mono _).1 h
    obtain ⟨a, ha⟩ := LinearMap.injective_iff_surjective.1 hinj (𝟙 _)
    replace ha : a ≫ hom U ≫ (β_ U (kernel P)).hom = 𝟙 _ := ha
    have : IsSplitEpi (hom U) := ⟨⟨⟨(β_ U (kernel P)).hom ≫ a, by
      rw [← cancel_mono (β_ U (kernel P)).hom, Category.assoc, Category.assoc, ha]
      simp⟩⟩⟩
    exact isIso_of_mono_of_isSplitEpi _
  let J : DrinfeldCenter C :=
    ⟨kernel P, halfBraidingOfMono I.2 (fun U => @asIso _ _ _ _ (hom U) (hiso U)) ι hhom⟩
  let i : J ⟶ I := ⟨ι, fun U => (hhom U).symm⟩
  have : Mono ((forget C).map i) := inferInstanceAs (Mono ι)
  have : Mono i := (forget C).mono_of_mono_map this
  have := hI i
  obtain ⟨t, ht⟩ : ∃ t, i ≫ t = 𝟙 J := ⟨retraction i, IsSplitMono.id i⟩
  have he : t ≫ i = 0 := eq_zero_of_comp_pairingCounit k hC _ (by
    have h1 := hι (𝟙_ C)
    rw [show θ.app (𝟙_ C) = _ from crossing_app_unit I (pairingCounit C),
      rightUnitor_naturality_assoc, ← cancel_epi (ρ_ (kernel P)).inv] at h1
    rw [comp_f, Category.assoc]
    simp only [Iso.inv_hom_id_assoc, comp_zero] at h1
    rw [show i.f ≫ pairingCounit C = 0 from h1, comp_zero])
  have hι0 : ι = 0 := by
    have : i = 0 := by rw [← Category.id_comp i, ← ht, Category.assoc, he, comp_zero]
    exact congrArg (fun g => g.f) this
  have hfP : f ≫ P = 0 := biproduct.hom_ext _ _ fun s => by
    rw [Category.assoc, hπ, zero_comp]
    refine (tensorRightHomEquiv m s.rep (s.repᘁ : C) s.rep).symm.injective ?_
    rw [tensorRightHomEquiv_symm_naturality, Equiv.symm_apply_apply, hf]
    simp [tensorRightHomEquiv]
  rw [← kernel.lift_ι P f hfP]
  exact (congrArg (kernel.lift P f hfP ≫ ·) hι0).trans comp_zero

/-- Moving the evaluations past each object identifies the morphisms `m ⟶ pairingObj` with the
natural transformations `m ⊗ - ⟶ id`. -/
theorem bijective_crossing_pairingCounit (m : C) :
    Function.Bijective fun f : m ⟶ (pairingObj C).1 =>
      (tensoringLeft C).map f ≫ crossing _ (pairingCounit C) := by
  let := Fintype.ofFinite (SimpleClass C)
  have : IsSemisimpleCategory C := IsMultifusionCategory.toIsSemisimpleCategory k
  have hs := isSplittingFamily_simpleRep k (C := C)
  let L : (m ⟶ (pairingObj C).1) →ₗ[k] ∀ s : SimpleClass C, m ⊗ s.rep ⟶ s.rep :=
    { toFun := fun f s => f ▷ s.rep ≫ (crossing _ (pairingCounit C)).app s.rep
      map_add' := fun f g => by ext s; simp
      map_smul' := fun c f => by ext s; simp }
  have hL : Function.Injective L := (injective_iff_map_eq_zero L).2 fun f hf =>
    eq_zero_of_crossing_pairingCounit k hC hI f fun x =>
      hs.natural_ext (F := tensorLeft m) (G := 𝟭 C)
        (η := fun x => f ▷ x ≫ (crossing _ (pairingCounit C)).app x) (η' := fun x => 0)
        (fun {x y} g => by
          change m ◁ g ≫ f ▷ y ≫ _ = (f ▷ x ≫ _) ≫ g
          rw [whisker_exchange_assoc, Category.assoc]
          exact congrArg (f ▷ x ≫ ·) ((crossing _ _).naturality g))
        (fun g => by simp) (fun s => congrFun hf s) x
  let e : (m ⟶ (pairingObj C).1) ≃ₗ[k] ∀ s : SimpleClass C, m ⊗ s.rep ⟶ s.rep :=
    LinearEquiv.ofBijective L ⟨hL, by
      refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hL
      have inj : ∀ {P : C} (Q : SimpleClass C → C) (i : ∀ s, Q s ⟶ P) (p : ∀ s, P ⟶ Q s),
          (∀ s, i s ≫ p s = 𝟙 (Q s)) → (∀ s t, s ≠ t → i s ≫ p t = 0) →
          ∀ g : ∀ s, m ⟶ Q s, ∑ s, g s ≫ i s = 0 → g = 0 := fun Q i p hi hne g hg =>
        funext fun s => by
          have h := congrArg (· ≫ p s) hg
          simp only [Preadditive.sum_comp, Category.assoc, zero_comp] at h
          rwa [Finset.sum_eq_single s (fun t _ ht => by rw [hne t s ht, comp_zero]) (by simp),
            hi, Category.comp_id] at h
      let ι' : ∀ s : SimpleClass C, (s.repᘁ : C) ⊗ s.rep ⟶ (pairingObj C).1 := fun s =>
        (biproduct.ι (pairingSummand C) s).f
      let R : (∀ s : SimpleClass C, m ⊗ s.rep ⟶ s.rep) →ₗ[k] (m ⟶ (pairingObj C).1) :=
        (∑ s : SimpleClass C, ((Linear.rightComp k m ((β_ (s.repᘁ : C) s.rep).inv ≫ ι' s)).comp
          (HomFinrank.tensorRightLinearEquiv k m s.rep (s.repᘁ : C) s.rep).toLinearMap).comp
            (LinearMap.proj s))
      have hR : Function.Injective R := (injective_iff_map_eq_zero R).2 fun g hg => by
        have h := inj (fun s => (s.repᘁ : C) ⊗ s.rep) ι'
          (fun s => (biproduct.π (pairingSummand C) s).f)
          (fun s => congrArg (fun u => u.f) (biproduct.ι_π_self (pairingSummand C) s))
          (fun s t hst => congrArg (fun u => u.f) (biproduct.ι_π_ne (pairingSummand C) hst))
          (fun s => HomFinrank.tensorRightLinearEquiv k m s.rep (s.repᘁ : C) s.rep (g s) ≫
            (β_ (s.repᘁ : C) s.rep).inv) (by
            rw [← hg, LinearMap.sum_apply]
            exact Finset.sum_congr rfl fun s _ => Category.assoc _ _ _)
        funext s
        refine (HomFinrank.tensorRightLinearEquiv k m s.rep (s.repᘁ : C) s.rep).injective ?_
        rw [← cancel_mono (β_ (s.repᘁ : C) s.rep).inv, congrFun h s, Pi.zero_apply, Pi.zero_apply,
          map_zero, zero_comp]
      exact (LinearMap.finrank_le_finrank_of_injective hL).antisymm
        (LinearMap.finrank_le_finrank_of_injective hR)⟩
  refine ⟨fun f g h => e.injective (funext fun s => ?_), fun η => ?_⟩
  · exact congrArg (fun u : tensorLeft m ⟶ 𝟭 C => u.app s.rep) h
  · obtain ⟨f, hf⟩ := e.surjective fun s => η.app s.rep
    exact ⟨f, hs.natTrans_ext fun s => congrFun hf s⟩

end Canon.DrinfeldCenter
