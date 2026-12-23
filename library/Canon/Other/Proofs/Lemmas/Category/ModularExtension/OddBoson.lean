import Canon.Other.Proofs.Lemmas.Category.ModularExtension.BosonEquivalence
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.FreeFactor
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.GluingSectors

/-!
# An odd boson over the gluing algebra makes two extensions equivalent

In the setting of the charge ratio of two extensions `M'`, `M` of a super-modular category `B`, a
local boson over the gluing algebra which is a summand of the free module on a pair of odd objects
identifies the odd sectors: after condensing it the images of `M'` and `M` agree, so the extensions
are equivalent.
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory Limits
open Functor.LaxMonoidal (μ)

namespace Canon

universe v u v₁ u₁ v₂ u₂ v₃ u₃

open CentralAlgebra (centralOf)

/-- An object which is a retract of a value of a fully faithful functor out of an idempotent
complete category is a value of it. -/
theorem mem_essImage_of_retract {C : Type u₁} [Category.{v₁} C] [IsIdempotentComplete C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) [F.Full] [F.Faithful] {X : C} {Z : D}
    (r : Retract Z (F.obj X)) : F.essImage Z := by
  obtain ⟨Y, i, π, hiπ, hπi⟩ := IsIdempotentComplete.idempotents_split X (F.preimage (r.r ≫ r.i))
    (F.map_injective (by simp [r.retract_assoc]))
  have h : F.map π ≫ F.map i = r.r ≫ r.i := by rw [← F.map_comp, hπi, F.map_preimage]
  exact ⟨Y, ⟨{ hom := F.map i ≫ r.r
               inv := r.i ≫ F.map π
               hom_inv_id := by
                 rw [Category.assoc, ← reassoc_of% h, ← F.map_comp, ← F.map_comp, ← F.map_comp,
                   hiπ, Category.comp_id, hiπ, F.map_id]
               inv_hom_id := by simp [reassoc_of% h] }⟩⟩

/-- Additive functors out of a semisimple category whose values on simple objects lie in the image
of an additive functor out of a category with finite sums have all values there. -/
theorem mem_essImage_of_simple {C : Type u₁} [Category.{v₁} C] [Abelian C]
    [IsSemisimpleCategory C] {D : Type u₂} [Category.{v₂} D] [Preadditive D]
    [HasFiniteBiproducts D] {T : Type u₃} [Category.{v₃} T] [Preadditive T] (F : C ⥤ T)
    [F.Additive] (G : D ⥤ T) [G.Additive] (h : ∀ S : C, Simple S → G.essImage (F.obj S)) (X : C) :
    G.essImage (F.obj X) := by
  obtain ⟨n, g, hg, b, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimpleCategory.isSemisimpleObject X
  choose y hy using fun a => h (g a) (hg a)
  refine Functor.essImage.ofIso (F.mapIso e).symm ⟨⨁ y, ⟨?_⟩⟩
  exact ((isBilimitOfPreserves G (biproduct.isBilimit y)).isLimit).conePointsIsoOfNatIso
    (isBilimitOfPreserves F hb).isLimit (Discrete.natIso fun a => (hy a.as).some)

namespace ModuleCompletion

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] {A : Center C} [MonObj A] [IsCommMonObj A]

/-- No non-zero map joins two free modules across a retract of a free module when none does in
`C`. -/
theorem eq_zero_of_retract {X Y Z : C} {P : ModuleCompletion A} (r : Retract P ((free A).obj Z))
    (h : ∀ g : X ⟶ (Y ⊗ Z) ⊗ A.1, g = 0) (g : (free A).obj X ⟶ (free A).obj Y ⊗ P) : g = 0 := by
  let g' : (free A).obj X ⟶ (free A).obj (Y ⊗ Z) :=
    g ≫ (free A).obj Y ◁ r.i ≫ μ (free A) Y Z
  have h0 : g' = 0 := Karoubi.hom_ext _ _ <| by
    apply (FreeModule.homEquiv _ _).injective
    refine (h _).trans (Eq.trans ?_ (h _).symm)
    rfl
  calc g = g' ≫ Functor.OplaxMonoidal.δ (free A) Y Z ≫ (free A).obj Y ◁ r.r := by
        simp [g', ← MonoidalCategory.whiskerLeft_comp]
    _ = 0 := by rw [h0, zero_comp]

end ModuleCompletion

namespace MinimalModularExtension

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B] [BraidedCategory B]
  [IsFusionCategory ℂ B] {f : B}
  (M' M : MinimalModularExtension B) {Q : Type u₁} [Category.{v₁} Q] [Abelian Q]
  [MonoidalCategory Q] [MonoidalPreadditive Q] [BraidedCategory Q]
  (J : M.carrier ⥤ Q) [J.Monoidal] [J.Additive]
  (L : Q) [MonObj L] [IsCommMonObj L]

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

/-- After condensing a local boson on a pair of odd objects, the values of the first extension are
values of the second. -/
theorem mem_essImage_condense (J' : M'.carrier ⥤ Q) [J'.Monoidal] [J'.Additive]
    (eqv : SimpleClass M'.carrier × SimpleClass M.carrier ≃ SimpleClass Q)
    (heqv : ∀ p, Nonempty ((eqv p).rep ≅ J'.obj p.1.rep ⊗ J.obj p.2.rep)) (hf : IsFermion f)
    (hfc : muegerCentre B f)
    (hall : ∀ X : B, Simple X → muegerCentre B X → Nonempty (X ≅ 𝟙_ B) ∨ Nonempty (X ≅ f))
    (hpos : letI := M'.ribbon; HasPositiveDimensions M'.carrier)
    (hglue : ∀ a : B, Nonempty ((ModuleCompletion.free (centralOf L)).obj (J'.obj (M'.incl.obj a)) ≅
      (ModuleCompletion.free (centralOf L)).obj (J.obj (M.incl.obj a))))
    (p : SimpleClass M'.carrier × SimpleClass M.carrier) (hp : ¬ M'.incl.essImage p.1.rep)
    (b : BosonData (LocalModules L))
    (r : Retract b.obj.obj ((ModuleCompletion.free (centralOf L)).obj (eqv p).rep))
    [(J ⋙ b.condenseFree).Full] [(J ⋙ b.condenseFree).Faithful] (X : M'.carrier) :
    (J ⋙ b.condenseFree).essImage ((J' ⋙ b.condenseFree).obj X) := by
  let := M'.ribbon
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := M'.carrier)
  let F := ModuleCompletion.free (centralOf L)
  let G := ModuleCompletion.free b.centralAlgebra
  refine mem_essImage_of_simple (J' ⋙ b.condenseFree) (J ⋙ b.condenseFree) (fun S hS => ?_) X
  by_cases h : M'.incl.essImage S
  · obtain ⟨a, ⟨ia⟩⟩ := h
    exact ⟨M.incl.obj a, ⟨G.mapIso (hglue a).some.symm ≪≫ (J' ⋙ b.condenseFree).mapIso ia⟩⟩
  · have hswap : ∀ {W : M'.carrier},
        (β_ W (M'.incl.obj f)).hom ≫ (β_ (M'.incl.obj f) W).hom = -𝟙 _ →
        (β_ (M'.incl.obj f) W).hom ≫ (β_ W (M'.incl.obj f)).hom = -𝟙 _ := fun {W} h => by
      rw [← cancel_mono (β_ (M'.incl.obj f) W).hom, Category.assoc, h]
      simp
    rw [M'.essImage_iff_centralizes hfc hall] at h hp
    obtain ⟨a, ⟨ia⟩⟩ : M'.incl.essImage (S ⊗ p.1.rep) :=
      (M'.essImage_iff_centralizes hfc hall _).2 (Centralizes.tensor_of_neg
        (hswap (M'.monodromy_eq_neg_of_not_centralizes hf hpos h))
        (hswap (M'.monodromy_eq_neg_of_not_centralizes hf hpos hp))).symm
    let X₀ := F.obj (J'.obj S)
    let e₁ : G.obj X₀ ≅ G.obj (X₀ ⊗ b.obj.obj) :=
      (ρ_ _).symm ≪≫ whiskerLeftIso _ (Functor.Monoidal.εIso G ≪≫
        b.nonempty_free_obj_iso_unit.some.symm) ≪≫ Functor.Monoidal.μIso G _ _
    let e₂ : X₀ ⊗ F.obj (eqv p).rep ≅ F.obj (J.obj (M.incl.obj a ⊗ p.2.rep)) :=
      Functor.Monoidal.μIso F _ _ ≪≫
      F.mapIso (whiskerLeftIso _ (heqv p).some ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (Functor.Monoidal.μIso J' _ _ ≪≫ J'.mapIso ia.symm) _) ≪≫
      (Functor.Monoidal.μIso F _ _).symm ≪≫ whiskerRightIso (hglue a).some _ ≪≫
      Functor.Monoidal.μIso F _ _ ≪≫ F.mapIso (Functor.Monoidal.μIso J _ _)
    exact mem_essImage_of_retract (J ⋙ b.condenseFree) (X := M.incl.obj a ⊗ p.2.rep)
      (((Retract.ofIso e₁).trans ((r.map (tensorLeft X₀)).map G)).trans
        (Retract.ofIso (G.mapIso e₂)))

variable [Linear ℂ Q] [MonoidalLinear ℂ Q] [RigidCategory Q] [IsFusionCategory ℂ Q]

/-- Two extensions are equivalent when the gluing algebra between them has a local boson on a pair
of odd objects. -/
theorem isEquivalent_of_boson (J' : M'.carrier ⥤ Q) [J'.Braided] [J'.Additive] [J'.Linear ℂ]
    [J'.Full] [J'.Faithful] [J.Linear ℂ] [J.Full] [J.Faithful]
    (eqv : SimpleClass M'.carrier × SimpleClass M.carrier ≃ SimpleClass Q)
    (heqv : ∀ p, Nonempty ((eqv p).rep ≅ J'.obj p.1.rep ⊗ J.obj p.2.rep))
    (hrev : ∀ n m, μ J n m ≫ J.map (β_ m n).inv =
      (β_ (J.obj n) (J.obj m)).hom ≫ μ J m n)
    (hcomm : ∀ x m, Centralizes (J'.obj x) (J.obj m))
    (hf : IsFermion f) (hfc : muegerCentre B f)
    (hall : ∀ X : B, Simple X → muegerCentre B X → Nonempty (X ≅ 𝟙_ B) ∨ Nonempty (X ≅ f))
    (hM' : letI := M'.ribbon; HasPositiveDimensions M'.carrier)
    (hM : letI := M.ribbon; HasPositiveDimensions M.carrier)
    (hsupp : ∀ p, multiplicity ℂ L (eqv p) ≠ 0 →
      M'.incl.essImage p.1.rep ∧ M.incl.essImage p.2.rep)
    (hunit : ∀ p, multiplicity ℂ L (eqv p) ≠ 0 →
      (p.1 = unitClass ℂ M'.carrier ↔ p.2 = unitClass ℂ M.carrier))
    (hconn : Module.finrank ℂ (𝟙_ Q ⟶ L) = 1)
    (θ : M'.incl ⋙ J' ⋙ FreeModule.free (centralOf L) ≅
      M.incl ⋙ J ⋙ FreeModule.free (centralOf L))
    [NatTrans.IsMonoidal θ.hom]
    (p : SimpleClass M'.carrier × SimpleClass M.carrier) (hp' : ¬ M'.incl.essImage p.1.rep)
    (hp : ¬ M.incl.essImage p.2.rep) (b : BosonData (LocalModules L))
    (r : Retract b.obj.obj ((ModuleCompletion.free (centralOf L)).obj (eqv p).rep)) :
    M'.IsEquivalent M := by
  let F := ModuleCompletion.free (centralOf L)
  let eqv' : SimpleClass M.carrier × SimpleClass M'.carrier ≃ SimpleClass Q :=
    (Equiv.prodComm _ _).trans eqv
  have heqv' : ∀ q, Nonempty ((eqv' q).rep ≅ J.obj q.1.rep ⊗ J'.obj q.2.rep) := fun q =>
    ⟨(heqv q.swap).some ≪≫ β_ _ _⟩
  obtain ⟨hJ₁, hJ₂⟩ := M'.full_and_faithful_free M J' J eqv heqv L
    (fun q hq => (hunit q hq).1) hconn
  obtain ⟨hJ'₁, hJ'₂⟩ := M.full_and_faithful_free M' J J' eqv' heqv' L
    (fun q hq => (hunit q.swap hq).2) hconn
  have h : ∀ x y (g : F.obj (J'.obj x) ⟶ F.obj (J'.obj y) ⊗ b.obj.obj), g = 0 := fun x y g =>
    ModuleCompletion.eq_zero_of_retract r (fun g => M.eq_zero_of_odd M' J J' eqv' heqv' L hf hfc
      hall hM (fun q hq => (hsupp q.swap hq).2) p.swap hp g) g
  have h' : ∀ x y (g : F.obj (J.obj x) ⟶ F.obj (J.obj y) ⊗ b.obj.obj), g = 0 := fun x y g =>
    ModuleCompletion.eq_zero_of_retract r (fun g => M'.eq_zero_of_odd M J' J eqv heqv L hf hfc
      hall hM' (fun q hq => (hsupp q hq).1) p hp' g) g
  obtain ⟨h₁, h₂⟩ := b.full_and_faithful_comp_free (J' ⋙ F) h
  obtain ⟨h₃, h₄⟩ := b.full_and_faithful_comp_free (J ⋙ F) h'
  have : (J' ⋙ b.condenseFree).Full := h₁
  have : (J' ⋙ b.condenseFree).Faithful := h₂
  have : (J ⋙ b.condenseFree).Full := h₃
  have : (J ⋙ b.condenseFree).Faithful := h₄
  have hglue : ∀ a, Nonempty (F.obj (J'.obj (M'.incl.obj a)) ≅ F.obj (J.obj (M.incl.obj a))) :=
    fun a => ⟨(toKaroubi _).mapIso (θ.app a)⟩
  have himage : (J' ⋙ b.condenseFree).essImage = (J ⋙ b.condenseFree).essImage := by
    refine le_antisymm ?_ ?_ <;> rintro Z ⟨X, ⟨e⟩⟩
    · exact (J ⋙ b.condenseFree).essImage.prop_of_iso e
        (M'.mem_essImage_condense M J L J' eqv heqv hf hfc hall hM' hglue p hp' b r X)
    · exact (J' ⋙ b.condenseFree).essImage.prop_of_iso e
        (M.mem_essImage_condense M' J' L J eqv' heqv' hf hfc hall hM
          (fun a => ⟨(hglue a).some.symm⟩) p.swap hp b r X)
  let θ' : M'.incl ⋙ J' ⋙ F ≅ M.incl ⋙ J ⋙ F :=
    Functor.isoWhiskerLeft _ (Functor.associator _ _ _).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight θ (toKaroubi _) ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ _ _)
  have : NatTrans.IsMonoidal θ'.hom := by
    simp only [θ', Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_hom]
    repeat' refine @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_
    all_goals infer_instance
  exact b.exists_braidedEquivalenceUnder J' J hrev hcomm h h' himage M'.incl M.incl θ'

end MinimalModularExtension

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B] [BraidedCategory B]
  [IsFusionCategory ℂ B] {M' M : MinimalModularExtension B}
  {Q : Type u₁} [Category.{v₁} Q] [Abelian Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [RigidCategory Q] [BraidedCategory Q]
  [RibbonCategory Q] [IsFusionCategory ℂ Q]
  {J' : M'.carrier ⥤ Q} [J'.Braided] [J'.Additive] [J'.Linear ℂ] [J'.Full] [J'.Faithful]
  {J : M.carrier ⥤ Q} [J.Monoidal] [J.Additive] [J.Linear ℂ] [J.Full] [J.Faithful]
  {e : SimpleClass M'.carrier × SimpleClass M.carrier ≃ SimpleClass Q}
  {L : Q} [MonObj L] [IsCommMonObj L] [ExactPairing L L] {t : L ⟶ 𝟙_ Q}

/-- In gluing data of two extensions a local boson on a pair of odd objects makes the extensions
equivalent. -/
theorem IsGluing.isEquivalent_of_boson
    (h : letI := M'.ribbon; letI := M.ribbon; IsGluing M'.incl M.incl J' J e L t)
    {f : B} (hf : IsFermion f) (hfc : muegerCentre B f)
    (hall : ∀ X : B, Simple X → muegerCentre B X → Nonempty (X ≅ 𝟙_ B) ∨ Nonempty (X ≅ f))
    (hM' : letI := M'.ribbon; HasPositiveDimensions M'.carrier)
    (hM : letI := M.ribbon; HasPositiveDimensions M.carrier)
    (p : SimpleClass M'.carrier × SimpleClass M.carrier) (hp' : ¬ M'.incl.essImage p.1.rep)
    (hp : ¬ M.incl.essImage p.2.rep) (b : BosonData (LocalModules L))
    (r : Retract b.obj.obj ((ModuleCompletion.free (centralOf L)).obj (e p).rep)) :
    M'.IsEquivalent M := by
  let := M'.ribbon
  let := M.ribbon
  obtain ⟨θ, _⟩ := h.exists_free_natIso
  exact M'.isEquivalent_of_boson M J L J' e h.rep_iso h.map_braiding_inv h.centralizes hf hfc hall
    hM' hM h.essImage_of_multiplicity_ne_zero h.eq_unitClass_iff h.finrank_hom_unit θ p hp' hp b r

end Canon
