/-
Invariant blocks of the functors over the centre realise a functor of centres.
-/
import Canon.Lemmas.TensorCat.DoubleCentralizer.Multifusion
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.Realization
import Canon.Lemmas.TensorCat.MoritaCentre.ModFunctor.BlockCenter
import Canon.Lemmas.TensorCat.MoritaCentre.ModFunctor.Limits
import Canon.Lemmas.TensorCat.MoritaCentre.RetractGenerator.Fusion

/-!
# Invariant blocks

An idempotent of the identity module endofunctor of the functors over the centre is *invariant*
when it commutes with all precompositions. A minimal one cuts out a module category on which
precomposition realises the given functor of centres, by an equivalence with the dual category.

* `TensorCat.KongZheng.IsInvariant`, `TensorCat.KongZheng.IsInvariantBlock`: these idempotents;
* `TensorCat.KongZheng.exists_isInvariantBlock`: minimal ones exist;
* `TensorCat.KongZheng.blockRealization`: precomposition on a block is a realisation;
* `TensorCat.KongZheng.isEquivalence_restrictFixed`: it is an equivalence.
-/

universe w v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace TensorCat.KongZheng

open DrinfeldCenter (forget halfBraiding)
open ModuleEnd (fixedBy restrictFixed unitApp)
open ModFunctor (precomp precompMap dualFunctor toCenter)

variable (k : Type w) [Field k] [IsAlgClosed k] {A : Type u₁} [Category.{v₁} A] [Preadditive A]
  [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D]
  {Ψ : DrinfeldCenter D ⥤ DrinfeldCenter A} [Ψ.Braided]

variable {k} in
/-- An endomorphism of the identity module endofunctor of the functors over the centre commutes
with all precompositions. -/
def IsInvariant (z : 𝟙_ (ModuleEnd k A (ModFunctor k Ψ)) ⟶ 𝟙_ _) : Prop :=
  ∀ (d : D) (G : ModFunctor k Ψ),
    unitApp z ((precomp d).obj G) = (precomp d).map (unitApp z G)

variable {k} in
/-- A minimal nonzero invariant idempotent of the identity module endofunctor. -/
structure IsInvariantBlock (z : 𝟙_ (ModuleEnd k A (ModFunctor k Ψ)) ⟶ 𝟙_ _) : Prop where
  idem : z ≫ z = z
  invariant : IsInvariant z
  ne_zero : z ≠ 0
  minimal : ∀ e, e ≫ e = e → z ≫ e = e → IsInvariant e → e = 0 ∨ e = z

omit [IsAlgClosed k] in
/-- Some minimal invariant idempotent exists when the endomorphisms of the identity are finite
dimensional and some functor is not zero. -/
theorem exists_isInvariantBlock
    [Module.Finite k (End (𝟙_ (ModuleEnd k A (ModFunctor k Ψ))))]
    {G : ModFunctor k Ψ} (hG : ¬ IsZero G) :
    ∃ z : 𝟙_ (ModuleEnd k A (ModFunctor k Ψ)) ⟶ 𝟙_ _, IsInvariantBlock z := by
  classical
  let E := End (𝟙_ (ModuleEnd k A (ModFunctor k Ψ)))
  let r : E → ℕ := fun z => Module.finrank k (LinearMap.range (LinearMap.mulLeft k z))
  have hcomm : ∀ a b : E, a * b = b * a := fun a b => ModuleEnd.hom_ext fun x =>
    (ModuleEnd.natTrans a).naturality ((ModuleEnd.natTrans b).app x)
  have h1 : (1 : E) ≠ 0 := fun h => hG ((IsZero.iff_id_eq_zero G).2
    (congrArg (fun ν : E => unitApp ν G) h))
  have hex : ∃ n, ∃ z : E, z * z = z ∧ IsInvariant z ∧ z ≠ 0 ∧ r z = n :=
    ⟨_, 1, one_mul 1, fun d G => ((precomp d).map_id G).symm, h1, rfl⟩
  obtain ⟨z, hzz, hzi, hz0, hr⟩ := Nat.find_spec hex
  refine ⟨z, hzz, hzi, hz0, fun e₀ he hze hei => or_iff_not_imp_left.2 fun he0 => ?_⟩
  let e : E := e₀
  have hze' : e * z = e := hze
  have hze'' : z * e = e := (hcomm z e).trans hze'
  have hle : LinearMap.range (LinearMap.mulLeft k e) ≤
      LinearMap.range (LinearMap.mulLeft k z) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨e * x, by simp [← mul_assoc, hze'']⟩
  have hmin : r z ≤ r e := by
    rw [hr]
    exact Nat.find_min' hex ⟨e, he, hei, he0, rfl⟩
  have heq := Submodule.eq_of_le_of_finrank_le hle hmin
  have hz : z ∈ LinearMap.range (LinearMap.mulLeft k e) := heq ▸ ⟨1, by simp⟩
  obtain ⟨x, hx⟩ := hz
  rw [LinearMap.mulLeft_apply] at hx
  have hez : e * z = z := by
    rw [← hx, ← mul_assoc, show e * e = e from he]
  exact hze'.symm.trans hez

variable {k}
variable {z : 𝟙_ (ModuleEnd k A (ModFunctor k Ψ)) ⟶ 𝟙_ _}

omit [IsAlgClosed k] in
/-- A block is stable under precomposition. -/
theorem IsInvariantBlock.fixedBy_precomp (hz : IsInvariantBlock z) (d : D) (G : ModFunctor k Ψ)
    (hG : fixedBy z G) : fixedBy z ((precomp d).obj G) := by
  rw [ModuleEnd.fixedBy_iff] at hG ⊢
  rw [hz.invariant d G, hG, CategoryTheory.Functor.map_id]

variable [∀ d : D, PreservesFiniteColimits (precomp d : ModFunctor k Ψ ⥤ ModFunctor k Ψ)]
  [∀ X : A, PreservesFiniteColimits (actionLeft (ModFunctor k Ψ) X)]
  [IsLocallyFinite k (fixedBy z).FullSubcategory] [IsSemisimple (fixedBy z).FullSubcategory]
  [∀ X : A, PreservesFiniteColimits (actionLeft (fixedBy z).FullSubcategory X)]
  (hF : ∀ d G, fixedBy z G → fixedBy z (((dualFunctor k Ψ).obj d).unmop.toFunctor.obj G))

/-- The isomorphism of the action of the values of `Ψ` with precomposition on a block. -/
def blockIso : Ψ ⋙ centreAct k A (fixedBy z).FullSubcategory ≅
    forget D ⋙ restrictFixed z (dualFunctor k Ψ) hF :=
  NatIso.ofComponents (fun Y => (MoritaCentre.restrictCenterIso z hF Y).mop)
    fun {_ _} f => Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun n =>
      (fixedBy z).hom_ext (ModFunctor.hom_ext fun x => n.obj.iso_naturality_left f x))

set_option backward.isDefEq.respectTransparency false in
/-- Precomposition on a block realises `Ψ`. -/
def blockRealization : Realization k Ψ (restrictFixed z (dualFunctor k Ψ) hF) where
  iso := blockIso hF
  isMonoidal :=
    { unit := Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun n =>
        (fixedBy z).hom_ext (ModFunctor.hom_ext fun x => by
          have hl : ((ModuleEnd.natTrans
              (ε (Ψ ⋙ centreAct k A (fixedBy z).FullSubcategory)).unmop).app n).hom =
              (λₗ[A] n.obj).inv ≫ (forget A).map (ε Ψ) ⊵ₗ n.obj :=
            congrArg (fun t => t.hom) (natTrans_ε_act_app k Ψ n)
          change ModFunctor.app (((ModuleEnd.natTrans
              (ε (Ψ ⋙ centreAct k A (fixedBy z).FullSubcategory)).unmop).app n).hom) x ≫
              (n.obj.iso (𝟙_ (DrinfeldCenter D)) x).hom = _
          rw [hl]
          change ((λ_ (n.obj.toFunctor.obj x)).inv ≫
              (forget A).map (ε Ψ) ▷ n.obj.toFunctor.obj x) ≫
              (n.obj.iso (𝟙_ (DrinfeldCenter D)) x).hom = _
          have hr : ε (forget D ⋙ restrictFixed z (dualFunctor k Ψ) hF) =
              ε (restrictFixed z (dualFunctor k Ψ) hF) := by
            rw [Functor.LaxMonoidal.comp_ε, show ε (forget D) = 𝟙 (𝟙_ D) from rfl]
            erw [CategoryTheory.Functor.map_id, Category.comp_id]
          rw [hr]
          change _ = n.obj.toFunctor.map (λ_ x).inv
          have h := n.obj.iso_unit x
          rw [ModFunctor.ε_value] at h
          rw [Category.assoc, Iso.inv_comp_eq, ← h, Category.assoc, Category.assoc,
            ← n.obj.toFunctor.map_comp]
          rw [show (ModFunctor.forgetUnitor x).hom ≫ (λ_ x).inv = 𝟙 _ from
            (λ_ x).hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]))
      tensor := fun Y Y' => Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun n =>
        (fixedBy z).hom_ext (ModFunctor.hom_ext fun x => by
          have hl : ((ModuleEnd.natTrans
              (μ (Ψ ⋙ centreAct k A (fixedBy z).FullSubcategory) Y Y').unmop).app n).hom =
              (αₗ ((forget A).obj (Ψ.obj Y')) ((forget A).obj (Ψ.obj Y)) n.obj).inv ≫
                (halfBraiding (Ψ.obj Y') ((forget A).obj (Ψ.obj Y))).hom ⊵ₗ n.obj ≫
                  (forget A).map (μ Ψ Y Y') ⊵ₗ n.obj :=
            congrArg (fun t => t.hom) (natTrans_μ_act_app k Ψ Y Y' n)
          have hr : μ (forget D ⋙ restrictFixed z (dualFunctor k Ψ) hF) Y Y' =
              μ (restrictFixed z (dualFunctor k Ψ) hF) ((forget D).obj Y)
                ((forget D).obj Y') := by
            rw [Functor.LaxMonoidal.comp_μ, show μ (forget D) Y Y' = 𝟙 _ from rfl]
            erw [CategoryTheory.Functor.map_id, Category.comp_id]
          rw [hr]
          change ModFunctor.app (((ModuleEnd.natTrans
              (μ (Ψ ⋙ centreAct k A (fixedBy z).FullSubcategory) Y Y').unmop).app n).hom) x ≫
              (n.obj.iso (Y ⊗ Y') x).hom = _
          rw [hl]
          change ((α_ _ _ _).inv ≫
              (ModFunctor.swap Ψ Y' ((forget A).obj (Ψ.obj Y))).hom ▷ n.obj.toFunctor.obj x ≫
                (forget A).map (μ Ψ Y Y') ▷ n.obj.toFunctor.obj x) ≫
              (n.obj.iso (Y ⊗ Y') x).hom =
            (((α_ _ _ _).inv ≫ (ModFunctor.swap Ψ Y' _).hom ▷ n.obj.toFunctor.obj x ≫
                (α_ _ _ _).hom ≫ (ModFunctor.value Ψ).obj Y ◁ (n.obj.iso Y' x).hom) ≫
              (n.obj.iso Y ((forget D).obj Y' ⊗ x)).hom) ≫
                n.obj.toFunctor.map (α_ ((forget D).obj Y) ((forget D).obj Y') x).inv
          have h := n.obj.iso_assoc Y Y' x
          rw [ModFunctor.μ_value] at h
          simp only [Category.assoc]
          rw [← reassoc_of% h, ← n.obj.toFunctor.map_comp,
            show (ModFunctor.forgetAssoc Y Y' x).hom ≫
              (α_ ((forget D).obj Y) ((forget D).obj Y') x).inv = 𝟙 _ from
              (α_ ((forget D).obj Y) ((forget D).obj Y') x).hom_inv_id,
            CategoryTheory.Functor.map_id, Category.comp_id]
          rfl)) }
  comp_halfBraiding Y d := Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun n =>
    (fixedBy z).hom_ext (ModFunctor.hom_ext fun x => by
      change (n.obj.iso Y (d ⊗ x)).hom ≫
          n.obj.toFunctor.map (α_ ((forget D).obj Y) d x).inv ≫
            n.obj.toFunctor.map ((halfBraiding Y d).hom ▷ x) =
        𝟙 _ ≫ ((n.obj.iso Y (d ⊗ x)).hom ≫
            n.obj.toFunctor.map (ModFunctor.crossIso Y d x).hom) ≫
          n.obj.toFunctor.map (α_ d ((forget D).obj Y) x).inv
      rw [Category.id_comp, Category.assoc, ← n.obj.toFunctor.map_comp,
        ← n.obj.toFunctor.map_comp, ModFunctor.crossIso_hom]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]))

omit [∀ d : D, PreservesFiniteColimits (precomp d : ModFunctor k Ψ ⥤ ModFunctor k Ψ)]
  [∀ X : A, PreservesFiniteColimits (actionLeft (ModFunctor k Ψ) X)]
  [IsLocallyFinite k (fixedBy z).FullSubcategory] [IsSemisimple (fixedBy z).FullSubcategory]
  [∀ X : A, PreservesFiniteColimits (actionLeft (fixedBy z).FullSubcategory X)] [IsAlgClosed k] in
/-- A block is a nonzero finite semisimple category with a retraction generator. -/
theorem IsInvariantBlock.exists_retractGenerator [IsFiniteAbelian k A] [IsSemisimple A]
    [HasFiniteBiproducts (ModFunctor k Ψ)] [IsIdempotentComplete (ModFunctor k Ψ)]
    (R : RetractGenerator k A (ModFunctor k Ψ)) (hz : IsInvariantBlock z) :
    Nonempty (RetractGenerator k A (fixedBy z).FullSubcategory) ∧
      IsFiniteAbelian k (fixedBy z).FullSubcategory ∧ IsSemisimple (fixedBy z).FullSubcategory ∧
      ∃ n : (fixedBy z).FullSubcategory, ¬ IsZero n := by
  have hidem : ∀ x, unitApp z x ≫ unitApp z x = unitApp z x := fun x =>
    congrArg (fun ν : 𝟙_ (ModuleEnd k A (ModFunctor k Ψ)) ⟶ 𝟙_ _ =>
      (ModuleEnd.natTrans ν).app x) hz.idem
  obtain ⟨Y, i, q, hiq, hqi⟩ := IsIdempotentComplete.idempotents_split R.p _ (hidem R.p)
  have hY : fixedBy z Y := by
    rw [ModuleEnd.fixedBy_iff, ← Category.comp_id (unitApp z Y), ← hiq, ← Category.assoc,
      ← ModuleEnd.unitApp_naturality, ← hqi, Category.assoc, Category.assoc, hiq,
      Category.comp_id, hiq]
  let R₁ := R.restrictFixedBy z ⟨Y, hY⟩ i q hqi
  have : HasFiniteBiproducts (fixedBy z).FullSubcategory :=
    HasFiniteBiproducts.of_hasFiniteProducts
  have hY0 : 𝟙 Y ≠ 0 := fun h => hz.ne_zero <| R.hom_ext_moduleEnd <| by
    change unitApp z R.p = 0
    rw [← hqi, ← Category.id_comp i, h, zero_comp, comp_zero]
  exact ⟨⟨R₁⟩, R₁.isFiniteAbelian, R₁.isSemisimple, ⟨Y, hY⟩,
    fun h => hY0 (congrArg InducedCategory.Hom.hom ((IsZero.iff_id_eq_zero _).1 h))⟩

omit [∀ d : D, PreservesFiniteColimits (precomp d : ModFunctor k Ψ ⥤ ModFunctor k Ψ)]
  [∀ X : A, PreservesFiniteColimits (actionLeft (ModFunctor k Ψ) X)] in
/-- Some object of a nonzero finite semisimple module category over a connected multifusion
category is acted on faithfully by the endomorphisms of the unit object. -/
theorem exists_faithful_object [IsMultifusion k A]
    (hA : ∀ f : 𝟙_ (DrinfeldCenter A) ⟶ 𝟙_ (DrinfeldCenter A), ∃ t : k, f = t • 𝟙 _)
    {M : Type u₃} [Category.{v₃} M] [Preadditive M] [Linear k M] [MonoidalLeftAction A M]
    [ActionLinear k A M] [IsFiniteAbelian k M] [IsSemisimple M] (hM : ∃ n : M, ¬ IsZero n) :
    ∃ m : M, ∀ e : 𝟙_ A ⟶ 𝟙_ A, e ⊵ₗ m = 0 → e = 0 := by
  classical
  have := IsLocallyFinite.hasFiniteBiproducts k M
  obtain ⟨N, S, -, hall⟩ := IsFiniteAbelian.finite_simples (k := k) (C := M)
  refine ⟨⨁ S, fun e he => eq_zero_of_actionHomLeft_eq_zero k hA hM fun n => ?_⟩
  obtain ⟨t, T, ι, π, hT, hsum⟩ := SemisimpleAbelian.exists_cover_of_forall_bicone
    (fun Z : M => Simple Z) (exists_bicone_simple k) n
  have hl : e ⊵ₗ n = e ⊵ₗ n ≫ 𝟙_ A ⊴ₗ ∑ a, π a ≫ ι a := by
    rw [hsum, actionHomRight_id, Category.comp_id]
  have : (actionLeft M (𝟙_ A)).Additive :=
    ⟨fun {_ _} {f g} => ActionLinear.actionHomRight_add (k := k) (𝟙_ A) f g⟩
  have hs : 𝟙_ A ⊴ₗ (∑ a, π a ≫ ι a) = ∑ a, 𝟙_ A ⊴ₗ (π a ≫ ι a) :=
    (actionLeft M (𝟙_ A)).map_sum _ _
  rw [hl, hs, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  obtain ⟨j, ⟨φ⟩⟩ := hall (T a) (hT a)
  have h0 : e ⊵ₗ (T a) = 0 := by
    have hTa : 𝟙 (T a) = φ.hom ≫ biproduct.ι S j ≫ biproduct.π S j ≫ φ.inv := by simp
    rw [← Category.comp_id (e ⊵ₗ T a), ← actionHomRight_id (C := A), hTa, actionHomRight_comp,
      actionHomRight_comp, ← action_exchange_assoc, ← action_exchange_assoc, he]
    simp
  rw [actionHomRight_comp, ← action_exchange_assoc, h0, zero_comp, comp_zero]

omit [IsAlgClosed k] [∀ X : A, PreservesFiniteColimits (actionLeft (ModFunctor k Ψ) X)]
  [∀ X : A, PreservesFiniteColimits (actionLeft (fixedBy z).FullSubcategory X)] in
set_option backward.isDefEq.respectTransparency false in
/-- On a block no idempotent of the unit of the dual category other than `0` and `1` commutes
with the precompositions. -/
theorem IsInvariantBlock.eq_zero_or_eq_id [IsFiniteAbelian k A] [IsSemisimple A]
    [IsIdempotentComplete (ModFunctor k Ψ)]
    (R : RetractGenerator k A (ModFunctor k Ψ)) (hz : IsInvariantBlock z)
    (q : 𝟙_ (ModuleEnd k A (fixedBy z).FullSubcategory)ᴹᵒᵖ ⟶ 𝟙_ _) (hqq : q ≫ q = q)
    (hq : ∀ d, unitLeftMul q ((restrictFixed z (dualFunctor k Ψ) hF).obj d) =
      unitRightMul q ((restrictFixed z (dualFunctor k Ψ) hF).obj d)) :
    q = 0 ∨ q = 𝟙 _ := by
  classical
  let ν : 𝟙_ (ModuleEnd k A (fixedBy z).FullSubcategory) ⟶ 𝟙_ _ := q.unmop
  let qn : ∀ n : (fixedBy z).FullSubcategory, n.obj ⟶ n.obj := fun n => (unitApp ν n).hom
  have hcomm : ∀ (d : D) (n : (fixedBy z).FullSubcategory),
      (precomp d).map (qn n) =
        qn ⟨(precomp d).obj n.obj, hz.fixedBy_precomp d n.obj n.property⟩ := by
    intro d n
    have h := congrArg (fun g => ((ModuleEnd.natTrans (Quiver.Hom.unmop g)).app n).hom) (hq d)
    let n' : (fixedBy z).FullSubcategory :=
      ⟨(precomp d).obj n.obj, hz.fixedBy_precomp d n.obj n.property⟩
    change 𝟙 n'.obj ≫ (precomp d).map (qn n) ≫ 𝟙 n'.obj =
      𝟙 n'.obj ≫ qn n' ≫ 𝟙 n'.obj at h
    rw [Category.id_comp, Category.id_comp] at h
    exact ((Category.comp_id _).symm.trans h).trans (Category.comp_id _)
  have hidem : ∀ x, unitApp z x ≫ unitApp z x = unitApp z x := fun x =>
    congrArg (fun μ : 𝟙_ (ModuleEnd k A (ModFunctor k Ψ)) ⟶ 𝟙_ _ =>
      (ModuleEnd.natTrans μ).app x) hz.idem
  have hsplit : ∀ G : ModFunctor k Ψ, ∃ (n : (fixedBy z).FullSubcategory) (i : n.obj ⟶ G)
      (r : G ⟶ n.obj), i ≫ r = 𝟙 _ ∧ r ≫ i = unitApp z G := by
    intro G
    obtain ⟨Y, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split G _ (hidem G)
    refine ⟨⟨Y, ?_⟩, i, r, hir, hri⟩
    rw [ModuleEnd.fixedBy_iff, ← Category.comp_id (unitApp z Y), ← hir, ← Category.assoc,
      ← ModuleEnd.unitApp_naturality, ← hri, Category.assoc, Category.assoc, hir,
      Category.comp_id, hir]
  obtain ⟨p₁, i₀, r₀, hir₀, hri₀⟩ := hsplit R.p
  let R₁ := R.restrictFixedBy z p₁ i₀ r₀ hri₀
  let a' : R.p ⟶ R.p := r₀ ≫ qn p₁ ≫ i₀
  let a₀ := R.extend (𝟙_ (ModuleEnd k A (ModFunctor k Ψ))) (𝟙_ _) a'
  have h0 : ∀ n : (fixedBy z).FullSubcategory, unitApp a₀ n.obj = qn n := by
    intro n
    refine Eq.symm ?_
    refine (congrArg (fun μ : 𝟙_ (ModuleEnd k A (fixedBy z).FullSubcategory) ⟶ 𝟙_ _ =>
      (unitApp μ n).hom) (R₁.extend_natTrans_app ν)).symm.trans ?_
    refine (congrArg InducedCategory.Hom.hom (R₁.extend_app _ _ _ n)).trans ?_
    refine Eq.trans ?_ (R.extend_app (𝟙_ _) (𝟙_ _) a' n.obj).symm
    change (R.incl n.obj ≫ R.coord.obj n.obj ⊴ₗ r₀) ≫ 𝟙 _ ≫
        R.coord.obj n.obj ⊴ₗ qn p₁ ≫ 𝟙 _ ≫
          R.coord.obj n.obj ⊴ₗ i₀ ≫ R.proj n.obj =
      R.incl n.obj ≫ 𝟙 _ ≫ R.coord.obj n.obj ⊴ₗ a' ≫ 𝟙 _ ≫ R.proj n.obj
    simp [a']
  let a : 𝟙_ (ModuleEnd k A (ModFunctor k Ψ)) ⟶ 𝟙_ _ := a₀ ≫ z
  have key : ∀ (G : ModFunctor k Ψ) (n : (fixedBy z).FullSubcategory) (i : n.obj ⟶ G)
      (r : G ⟶ n.obj), r ≫ i = unitApp z G → unitApp a G = r ≫ qn n ≫ i := by
    intro G n i r hri
    change unitApp a₀ G ≫ unitApp z G = _
    rw [← hri, ← Category.assoc, ← ModuleEnd.unitApp_naturality, h0 n, Category.assoc]
  have ha : ∀ n : (fixedBy z).FullSubcategory, unitApp a n.obj = qn n := fun n => by
    rw [key n.obj n (𝟙 _) (𝟙 _) ((Category.id_comp _).trans n.property.symm)]
    simp
  have haa : a ≫ a = a := ModuleEnd.hom_ext fun G => by
    obtain ⟨n, i, r, hir, hri⟩ := hsplit G
    change unitApp a G ≫ unitApp a G = unitApp a G
    have hqn : qn n ≫ qn n = qn n :=
      congrArg (fun μ : 𝟙_ (ModuleEnd k A (fixedBy z).FullSubcategory) ⟶ 𝟙_ _ =>
        (unitApp μ n).hom) (congrArg Quiver.Hom.unmop hqq)
    rw [key G n i r hri]
    simp only [Category.assoc, reassoc_of% hir]
    rw [reassoc_of% hqn]
  have hza : z ≫ a = a := by
    refine ModuleEnd.hom_ext fun G => ?_
    change unitApp z G ≫ unitApp a₀ G ≫ unitApp z G = unitApp a₀ G ≫ unitApp z G
    rw [ModuleEnd.unitApp_naturality_assoc a₀ (unitApp z G), hidem]
  have hai : IsInvariant a := by
    intro d G
    obtain ⟨n, i, r, -, hri⟩ := hsplit G
    rw [key G n i r hri, key ((precomp d).obj G)
      ⟨(precomp d).obj n.obj, hz.fixedBy_precomp d n.obj n.property⟩
      ((precomp d).map i) ((precomp d).map r)
      (by rw [hz.invariant d G, ← hri, Functor.map_comp]), ← hcomm d n, Functor.map_comp,
      Functor.map_comp]
  rcases hz.minimal a haa hza hai with h | h
  · refine Or.inl (Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun n => (fixedBy z).hom_ext ?_))
    refine (ha n).symm.trans ?_
    rw [h]
    rfl
  · refine Or.inr (Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun n => (fixedBy z).hom_ext ?_))
    refine (ha n).symm.trans ?_
    rw [h]
    exact n.property

/-- **Precomposition on a block is an equivalence with the dual category.** -/
theorem isEquivalence_restrictFixed [CharZero k] [IsMultifusion k A] [IsMultifusion k D]
    [Ψ.EssSurj] [Ψ.Additive] [Ψ.Linear k]
    [HasFiniteBiproducts (ModFunctor k Ψ)] [IsIdempotentComplete (ModFunctor k Ψ)]
    (hA : ∀ f : 𝟙_ (DrinfeldCenter A) ⟶ 𝟙_ (DrinfeldCenter A), ∃ t : k, f = t • 𝟙 _)
    (hD : ∀ f : 𝟙_ (DrinfeldCenter D) ⟶ 𝟙_ (DrinfeldCenter D), ∃ t : k, f = t • 𝟙 _)
    (R : RetractGenerator k A (ModFunctor k Ψ)) (hz : IsInvariantBlock z) :
    (restrictFixed z (dualFunctor k Ψ) hF).IsEquivalence := by
  obtain ⟨⟨R₁⟩, hfin, hss, hne⟩ := hz.exists_retractGenerator R
  have := R₁.isMultifusion_moduleEnd
  let E := (ModuleEnd k A (fixedBy z).FullSubcategory)ᴹᵒᵖ
  have : (unmopFunctor (ModuleEnd k A (fixedBy z).FullSubcategory)).Additive :=
    ⟨fun {_ _ _ _} => rfl⟩
  have : (unmopFunctor (ModuleEnd k A (fixedBy z).FullSubcategory)).Linear k :=
    ⟨fun {_ _} _ _ => rfl⟩
  have : IsMultifusion k E := IsMultifusion.mop k
  have := DoubleCentralizer.monoidalPreadditive_moduleEnd_mop k A (fixedBy z).FullSubcategory
  have := DoubleCentralizer.monoidalLinear_moduleEnd_mop k A (fixedBy z).FullSubcategory
  let _ : RigidCategory A := IsMultitensor.rigidCategory k A
  have : IsIdempotentComplete A := SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k
  obtain ⟨m, hm⟩ := exists_faithful_object hA hne
  have ih : ∀ p, InternalHom A m p := fun p => (nonempty_internalHom k m p).some
  obtain ⟨u', hu⟩ := DoubleCentralizer.exists_retraction_unit_of_faithful k hm ih
  have : (DoubleCentralizer.centerFunctor k A (fixedBy z).FullSubcategory).IsEquivalence :=
    DoubleCentralizer.isEquivalence_centerFunctor k ih hu
  refine isEquivalence_of_isCentreCompatible k hD ?_ (hz.eq_zero_or_eq_id hF R)
    (blockRealization hF).isCentreCompatible
  intro h
  obtain ⟨n, hn⟩ := hne
  exact hn ((IsZero.iff_id_eq_zero n).2
    (congrArg (fun ν : 𝟙_ E ⟶ 𝟙_ E => (ModuleEnd.natTrans ν.unmop).app n) h))

end TensorCat.KongZheng
