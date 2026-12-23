import Canon.Lemmas.TensorCat.CentralMod.Fusion
import Canon.Lemmas.TensorCat.FreeMod.CentralFull
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.TensorCat.Condensable

/-!
# Free modules over a connected central algebra

Let `L` be a commutative algebra of the Drinfeld centre of a monoidal category `M` with
underlying algebra `L₀`.

* `TensorCat.CentralMod.forget_isSeparableAlgebra`: `L₀` is separable when `L` is.
* `TensorCat.CentralMod.freeHomEquiv`: the morphisms from a free module to the unit module are
  the morphisms to `L₀`.
* `TensorCat.CentralMod.exists_finrank_free_out_ne_zero`: every module that is not zero
  receives a non-zero morphism from the free module on a simple object.
* `TensorCat.CentralMod.eq_zero_or_eq_id_of_central`: if `L` is connected, no idempotent of the
  unit module other than zero and the identity acts in the same way from the left and from
  the right on all free modules.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents MonoidalCategory MonObj
  Module CategoryTheory.Semisimple
open scoped CategoryTheory.Obj

universe w v u

noncomputable section

namespace TensorCat

namespace CentralMod

open DrinfeldCenter
open FreeMod (inc)

variable {M : Type u} [Category.{v} M] [MonoidalCategory M] (L : DrinfeldCenter M) [MonObj L]

/-- The underlying algebra of a separable algebra of the centre is separable. -/
theorem forget_isSeparableAlgebra (h : IsSeparableAlgebra L) :
    IsSeparableAlgebra ((forget M).obj L) := by
  obtain ⟨s, h1, h2, h3⟩ := h
  have e : μ[(forget M).obj L] = (forget M).map μ[L] := Category.id_comp _
  have k2 := congrArg (forget M).map h2
  have k3 := congrArg (forget M).map h3
  have w1 : ∀ {Y Z : DrinfeldCenter M} (f : Y ⟶ Z),
      (forget M).map (L ◁ f) = (forget M).obj L ◁ (forget M).map f := fun _ => rfl
  have w2 : ∀ {Y Z : DrinfeldCenter M} (f : Y ⟶ Z),
      (forget M).map (f ▷ L) = (forget M).map f ▷ (forget M).obj L := fun _ => rfl
  have w3 : (forget M).map (α_ L L L).hom =
      (α_ ((forget M).obj L) ((forget M).obj L) ((forget M).obj L)).hom := rfl
  have w4 : (forget M).map (α_ L L L).inv =
      (α_ ((forget M).obj L) ((forget M).obj L) ((forget M).obj L)).inv :=
    congrArg Iso.inv (Iso.ext (α := (forget M).mapIso (α_ L L L)) w3)
  simp only [Functor.map_comp, w1, w2, w3, w4] at k2 k3
  refine ⟨(forget M).map s, ?_, ?_, ?_⟩
  · rw [e]
    exact congrArg (forget M).map h1
  · rw [e]
    exact k2
  · rw [e]
    exact k3

variable [IsCommMonObj L] [Preadditive M] [MonoidalPreadditive M] (k : Type w) [Field k]
  [Linear k M] [MonoidalLinear k M]

/-- The morphisms of retracts between two free modules are those of free modules. -/
def freeHomEquiv (x : M) :
    ((free L).obj x ⟶ 𝟙_ (ProjMod ((forget M).obj L))) ≃ₗ[k] (x ⟶ (forget M).obj L) where
  toFun f := f.f.hom ≫ (λ_ ((forget M).obj L)).hom
  invFun g := (toKaroubi (FreeMod ((forget M).obj L))).map
    (⟨g ≫ (λ_ ((forget M).obj L)).inv⟩ :
      (FreeMod.of x : FreeMod ((forget M).obj L)) ⟶ FreeMod.of (𝟙_ M))
  map_add' f g := Preadditive.add_comp _ _ _ _ _ _
  map_smul' c f := Linear.smul_comp _ _ _ _ _ _
  left_inv f := Karoubi.Hom.ext (FreeMod.hom_ext (by
    change (f.f.hom ≫ _) ≫ _ = f.f.hom
    rw [Category.assoc, Iso.hom_inv_id]
    exact Category.comp_id _))
  right_inv g := by
    change (g ≫ _) ≫ _ = g
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable [IsFusion k M]

omit [IsCommMonObj L] in
/-- A module that is not zero receives a non-zero morphism from the free module on some simple
object. -/
theorem exists_finrank_free_out_ne_zero [IsAlgClosed k] {P : ProjMod ((forget M).obj L)}
    (hP : ¬ IsZero P) : ∃ a : SimpleClass M, finrank k ((free L).obj a.out ⟶ P) ≠ 0 := by
  have := IsLocallyFinite.hasKernels k M
  have : ∀ Q : ProjMod ((forget M).obj L), Module.Finite k (Q ⟶ P) := fun Q =>
    haveI : Module.Finite k (Q.X.obj ⟶ P.X.obj ⊗ (forget M).obj L) :=
      IsLocallyFinite.finite_hom _ _
    ProjMod.finite_hom k Q P
  obtain ⟨E⟩ := nonempty_decomposition_out k P.X.obj
  let f : ∀ j, (free L).obj (E.idx j).out ⟶ P := fun j =>
    ⟨(inc (E.ι j) : FreeMod.of (E.idx j).out ⟶ P.X) ≫ P.p, by
      change 𝟙 _ ≫ (_ ≫ P.p) ≫ P.p = _ ≫ P.p
      exact (Category.id_comp _).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) P.idem))⟩
  obtain ⟨j, hj⟩ : ∃ j, f j ≠ 0 := by
    by_contra hno
    simp only [not_exists, not_not] at hno
    apply hP
    have h1 : P.p.hom = 0 := by
      rw [← Category.id_comp P.p.hom, ← E.total, Preadditive.sum_comp]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h2 : ((inc (E.ι j) : FreeMod.of (E.idx j).out ⟶ P.X) ≫ P.p).hom = 0 :=
        congrArg (fun g : (free L).obj (E.idx j).out ⟶ P => g.f.hom) (hno j)
      rw [FreeMod.inc_comp_hom] at h2
      rw [Category.assoc, h2, comp_zero]
    exact (IsZero.iff_id_eq_zero P).2 (Karoubi.Hom.ext (FreeMod.hom_ext h1))
  have : Nontrivial ((free L).obj (E.idx j).out ⟶ P) := ⟨⟨_, 0, hj⟩⟩
  exact ⟨E.idx j, Module.finrank_pos.ne'⟩

omit [IsFusion k M] [Preadditive M] [MonoidalPreadditive M] in
/-- An endomorphism of the unit module that acts in the same way from the left and from the
right on the free module on `x` gives a morphism to `L₀` that commutes with the half-braiding
at `x`. -/
theorem comm_halfBraiding_of_central (f : 𝟙_ (ProjMod ((forget M).obj L)) ⟶ 𝟙_ _) (x : M)
    (hf : (λ_ ((free L).obj x)).inv ≫ f ▷ (free L).obj x ≫ (λ_ ((free L).obj x)).hom =
      (ρ_ ((free L).obj x)).inv ≫ (free L).obj x ◁ f ≫ (ρ_ ((free L).obj x)).hom) :
    (f.f.hom ≫ (λ_ ((forget M).obj L)).hom) ▷ x ≫ (halfBraiding L x).hom =
      ((λ_ x).hom ≫ (ρ_ x).inv) ≫ x ◁ (f.f.hom ≫ (λ_ ((forget M).obj L)).hom) := by
  have key : ∀ (F : (FreeMod.of (𝟙_ M) : FreeMod ((forget M).obj L)) ⟶ FreeMod.of (𝟙_ M)),
      ((λ_ (FreeMod.of x : FreeMod ((forget M).obj L))).inv ≫ F ▷ FreeMod.of x ≫
          (λ_ (FreeMod.of x : FreeMod ((forget M).obj L))).hom).hom =
        (λ_ x).inv ≫ (F.hom ≫ (λ_ ((forget M).obj L)).hom) ▷ x ≫ (halfBraiding L x).hom ∧
      ((ρ_ (FreeMod.of x : FreeMod ((forget M).obj L))).inv ≫ FreeMod.of x ◁ F ≫
          (ρ_ (FreeMod.of x : FreeMod ((forget M).obj L))).hom).hom =
        (ρ_ x).inv ≫ x ◁ (F.hom ≫ (λ_ ((forget M).obj L)).hom) := by
    intro F
    constructor
    · rw [leftUnitor_eq, FreeMod.incIso_inv, FreeMod.incIso_hom, FreeMod.inc_comp_hom,
        FreeMod.comp_inc_hom, whiskerRight_hom]
      simp only [slide]
      monoidal
    · rw [rightUnitor_eq, FreeMod.incIso_inv, FreeMod.incIso_hom, FreeMod.inc_comp_hom,
        FreeMod.comp_inc_hom, whiskerLeft_hom]
      monoidal
  have h := congrArg (fun g : (free L).obj x ⟶ (free L).obj x => g.f) hf
  change (𝟙 (FreeMod.of x : FreeMod ((forget M).obj L)) ≫
        (λ_ (FreeMod.of x : FreeMod ((forget M).obj L))).inv) ≫ (f.f ⊗ₘ 𝟙 (FreeMod.of x)) ≫
        (𝟙_ (FreeMod ((forget M).obj L)) ◁ 𝟙 (FreeMod.of x)) ≫
          (λ_ (FreeMod.of x : FreeMod ((forget M).obj L))).hom =
      (𝟙 (FreeMod.of x : FreeMod ((forget M).obj L)) ≫
        (ρ_ (FreeMod.of x : FreeMod ((forget M).obj L))).inv) ≫ (𝟙 (FreeMod.of x) ⊗ₘ f.f) ≫
        (𝟙 (FreeMod.of x) ▷ 𝟙_ (FreeMod ((forget M).obj L))) ≫
          (ρ_ (FreeMod.of x : FreeMod ((forget M).obj L))).hom at h
  have h' : (λ_ (FreeMod.of x : FreeMod ((forget M).obj L))).inv ≫ f.f ▷ FreeMod.of x ≫
          (λ_ (FreeMod.of x : FreeMod ((forget M).obj L))).hom =
      (ρ_ (FreeMod.of x : FreeMod ((forget M).obj L))).inv ≫ FreeMod.of x ◁ f.f ≫
          (ρ_ (FreeMod.of x : FreeMod ((forget M).obj L))).hom := by
    rw [tensorHom_id, id_tensorHom, MonoidalCategory.whiskerLeft_id,
      MonoidalCategory.id_whiskerRight, Category.id_comp, Category.id_comp] at h
    erw [Category.id_comp, Category.id_comp] at h
    exact h
  obtain ⟨k1, k2⟩ := key f.f
  have h'' := congrArg FreeMod.Hom.hom h'
  rw [k1, k2] at h''
  rw [← cancel_epi (λ_ x).inv, h'', Category.assoc, Iso.inv_hom_id_assoc]

omit [IsFusion k M] in
/-- Over a connected central algebra, an idempotent of the unit module that acts in the same
way from the left and from the right on all free modules is zero or the identity. -/
theorem eq_zero_or_eq_id_of_central (hL : finrank k (𝟙_ (DrinfeldCenter M) ⟶ L) = 1)
    (f : 𝟙_ (ProjMod ((forget M).obj L)) ⟶ 𝟙_ _) (hff : f ≫ f = f)
    (hf : ∀ x : M, (λ_ ((free L).obj x)).inv ≫ f ▷ (free L).obj x ≫ (λ_ ((free L).obj x)).hom =
      (ρ_ ((free L).obj x)).inv ≫ (free L).obj x ◁ f ≫ (ρ_ ((free L).obj x)).hom) :
    f = 0 ∨ f = 𝟙 _ := by
  let g : 𝟙_ (DrinfeldCenter M) ⟶ L :=
    homMk (X := 𝟙_ (DrinfeldCenter M)) (f.f.hom ≫ (λ_ ((forget M).obj L)).hom)
      fun x => comm_halfBraiding_of_central L f x (hf x)
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_finrank_eq_one k hL g
  have hg : f.f.hom ≫ (λ_ ((forget M).obj L)).hom = c • η[(forget M).obj L] := by
    have e : η[(forget M).obj L] = (forget M).map η[L] := Category.id_comp _
    rw [e]
    have h2 := congrArg (forget M).map hc
    rw [Functor.map_smul] at h2
    exact h2
  have hfc : f = c • 𝟙 _ := by
    refine Karoubi.Hom.ext (FreeMod.hom_ext ?_)
    change f.f.hom = c • FreeMod.unit ((forget M).obj L) (𝟙_ M)
    rw [← cancel_mono (λ_ ((forget M).obj L)).hom, hg, Linear.smul_comp, FreeMod.unit]
    congr 1
    monoidal
  by_cases hc1 : c = 1
  · exact Or.inr (by rw [hfc, hc1, one_smul])
  · left
    rw [hfc, Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul] at hff
    have h0 : (c * c - c) • 𝟙 (𝟙_ (ProjMod ((forget M).obj L))) = 0 := by
      rw [sub_smul, hff, sub_self]
    rcases smul_eq_zero.1 h0 with h | h
    · have : c * (c - 1) = 0 := by rw [← h]; ring
      rcases mul_eq_zero.1 this with h2 | h2
      · rw [hfc, h2, zero_smul]
      · exact absurd (sub_eq_zero.1 h2) hc1
    · rw [hfc, h, smul_zero]

end CentralMod

end TensorCat

end
