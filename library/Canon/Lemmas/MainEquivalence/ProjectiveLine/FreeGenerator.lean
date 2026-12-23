import Canon.Lemmas.MainEquivalence.ProjectiveLine.ActionHom
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# Generators that represent functors to modules

An object of a triangulated category with a functor to modules is a free generator if an element of
its value represents the functor and is a basis. An example is the free crystal on a smooth affine
scheme, with the functor that sends a crystal to the module of its global sections over the
differential operators.

## Main definitions

* `CategoryTheory.IsFreeGenerator`: generators of this kind.
* `CategoryTheory.IsFreeGenerator.action`: the right action of the scalars on a generator.
* `CategoryTheory.IsFreeGenerator.actionHomEquiv`: the maps from a generator.

## Main result

* `CategoryTheory.IsFreeGenerator.exists_triangle`: cones of scalars on a generator.
-/

noncomputable section

open scoped TensorProduct

namespace CategoryTheory

open Category Limits Pretriangulated

universe w

/-- **A free generator** of a category with respect to a functor to modules: an object with an
element that represents the functor, is a basis of the value, and whose translates detect zero
objects. -/
structure IsFreeGenerator {C D : Type*} [Category* C] [Ring D] [HasShift C ℤ]
    (H : C ⥤ ModuleCat.{w} D) {V : C} (e : H.obj V) : Prop where
  existsUnique {Y : C} (y : H.obj Y) : ∃! x : V ⟶ Y, (H.map x).hom e = y
  bijective : Function.Bijective fun P : D => P • e
  subsingleton (n : ℤ) (hn : n ≠ 0) : Subsingleton (H.obj (V⟦n⟧))
  isZero {Y : C} (hY : ∀ n : ℤ, Subsingleton (H.obj (Y⟦n⟧))) : IsZero Y

namespace IsFreeGenerator

variable {C D : Type*} [Category* C] [Ring D] [HasShift C ℤ] {H : C ⥤ ModuleCat.{w} D} {V : C}
  {e : H.obj V} (h : IsFreeGenerator H e) {Y Z : C}

/-- The map from a generator with a given value. -/
def lift (y : H.obj Y) : V ⟶ Y :=
  (h.existsUnique y).choose

@[simp]
theorem map_lift (y : H.obj Y) : (H.map (h.lift y)).hom e = y :=
  (h.existsUnique y).choose_spec.1

include h in
/-- Maps from a generator are determined by their value. -/
theorem hom_ext {x y : V ⟶ Y} (hxy : (H.map x).hom e = (H.map y).hom e) : x = y :=
  (h.existsUnique _).unique hxy rfl

variable [Preadditive C]

include h in
/-- There are no maps from a translate of a generator to an object without values in that
degree. -/
theorem eq_zero_of_subsingleton (hZ : Subsingleton (H.obj (Z⟦(-1 : ℤ)⟧))) (f : V⟦(1 : ℤ)⟧ ⟶ Z) :
    f = 0 := by
  refine (shiftFunctor C (-1 : ℤ)).map_injective ((cancel_epi (shiftShiftNeg V (1 : ℤ)).inv).1 ?_)
  exact h.hom_ext (Subsingleton.elim _ _)

section Triangulated

variable [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [H.IsHomological]

include h in
/-- Maps that are bijective on the values in all degrees are isomorphisms. -/
theorem isIso_of_bijective (f : Y ⟶ Z) (hf : ∀ n : ℤ, Function.Bijective (H.map (f⟦n⟧' )).hom) :
    IsIso f := by
  let := Functor.ShiftSequence.tautological H ℤ
  obtain ⟨W, g, δ, hT, hW⟩ := (H.mem_homologicalKernel_trW_iff f).2 fun n =>
    (ConcreteCategory.isIso_iff_bijective _).2 (hf n)
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).1
    (h.isZero fun n => ModuleCat.isZero_iff_subsingleton.1 (hW n))

include h in
/-- A map of objects with values in degree zero alone is an isomorphism if it is bijective on these
values. -/
theorem isIso_of_subsingleton (f : Y ⟶ Z) (hY : ∀ n : ℤ, n ≠ 0 → Subsingleton (H.obj (Y⟦n⟧)))
    (hZ : ∀ n : ℤ, n ≠ 0 → Subsingleton (H.obj (Z⟦n⟧))) (hf : Function.Bijective (H.map f).hom) :
    IsIso f := by
  refine h.isIso_of_bijective f fun n => ?_
  by_cases hn : n = 0
  · subst hn
    exact (ConcreteCategory.isIso_iff_bijective _).1 ((NatIso.isIso_map_iff
      (Functor.isoWhiskerRight (shiftFunctorZero C ℤ) H) f).2
        ((ConcreteCategory.isIso_iff_bijective _).2 hf))
  · have := hY n hn
    have := hZ n hn
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩

/-- **Cones of scalars**: an object whose value is the quotient of the algebra by the left ideal of
a scalar is the cone of the scalar on the generator. -/
theorem exists_triangle {d : D} {z : H.obj Z} (hz : ∀ y, ∃ P : D, P • z = y)
    (hd : ∀ P : D, P • z = 0 ↔ ∃ Q, P = Q * d) (hd' : ∀ Q : D, Q * d = 0 → Q = 0)
    (hZ : ∀ n : ℤ, n ≠ 0 → Subsingleton (H.obj (Z⟦n⟧))) :
    ∃ δ, Triangle.mk (h.lift (d • e)) (h.lift z) δ ∈ distTriang C := by
  let := Functor.ShiftSequence.tautological H ℤ
  let a : V ⟶ V := h.lift (d • e)
  have ha (P : D) : (H.map a).hom (P • e) = (P * d) • e := by rw [map_smul, h.map_lift, mul_smul]
  obtain ⟨W, g, δ, hT⟩ := distinguished_cocone_triangle a
  have haz : a ≫ h.lift z = 0 := h.hom_ext (by
    have h0 := (hd d).2 ⟨1, (one_mul d).symm⟩
    rw [H.map_comp, Functor.map_zero]
    change (H.map (h.lift z)).hom ((H.map a).hom e) = 0
    rw [h.map_lift, map_smul, h.map_lift, h0])
  obtain ⟨c, hc⟩ : ∃ c : W ⟶ Z, h.lift z = g ≫ c := Triangle.yoneda_exact₂ _ hT _ haz
  have hW (n : ℤ) (hn : n ≠ 0) : Subsingleton (H.obj (W⟦n⟧)) := by
    have h1 := H.homologySequence_exact₃ _ hT n _ rfl
    refine ModuleCat.isZero_iff_subsingleton.1 (h1.isZero_of_both_zeros ?_ ?_)
    · have := h.subsingleton n hn
      exact (ModuleCat.isZero_iff_subsingleton.2 this).eq_of_src _ _
    · refine (H.homologySequence_mono_shift_map_mor₁_iff _ hT n _ rfl).1 ?_
      by_cases hn' : n + 1 = 0
      · have : Mono (H.map a) := (ModuleCat.mono_iff_injective _).2 <|
          (injective_iff_map_eq_zero _).2 fun y hy => by
            obtain ⟨P, rfl⟩ := h.bijective.2 y
            have h0 : (P * d) • e = (0 : D) • e := (ha P).symm.trans (hy.trans (zero_smul D e).symm)
            change P • e = 0
            rw [hd' P (h.bijective.1 h0), zero_smul]
        rw [hn']
        change Mono ((shiftFunctor C (0 : ℤ) ⋙ H).map a)
        rw [← NatIso.naturality_2 (Functor.isoWhiskerRight (shiftFunctorZero C ℤ) H) a]
        change Mono (_ ≫ H.map a ≫ _)
        infer_instance
      · exact (ModuleCat.mono_iff_injective _).2 fun x y _ => (h.subsingleton _ hn').elim x y
  have hg (w : H.obj W) : ∃ P : D, (H.map g).hom (P • e) = w := by
    have h1 := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (H.map_distinguished_exact _ (rot_of_distTriang _ hT))
    obtain ⟨y, hy⟩ := (h1 w).1 ((h.subsingleton 1 one_ne_zero).elim _ _)
    obtain ⟨P, rfl⟩ := h.bijective.2 y
    exact ⟨P, hy⟩
  have hcg (P : D) : (H.map c).hom ((H.map g).hom (P • e)) = P • z := by
    rw [← ConcreteCategory.comp_apply, ← H.map_comp, ← hc, map_smul, h.map_lift]
  have hc' : Function.Bijective (H.map c).hom := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun w hw => ?_, fun y => ?_⟩
    · obtain ⟨P, rfl⟩ := hg w
      rw [hcg, hd] at hw
      obtain ⟨Q, rfl⟩ := hw
      have h0 : a ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
      rw [← ha, ← ConcreteCategory.comp_apply, ← H.map_comp, h0, Functor.map_zero]
      rfl
    · obtain ⟨P, rfl⟩ := hz y
      exact ⟨_, hcg P⟩
  have := h.isIso_of_subsingleton c hW hZ hc'
  have h2 : h.lift z ≫ inv c = g := by rw [hc, assoc, IsIso.hom_inv_id, comp_id]
  refine ⟨inv c ≫ δ, isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (asIso c).symm
      ((comp_id a).trans (id_comp a).symm) (h2.trans (id_comp g).symm) ?_)⟩
  exact (congrArg ((inv c ≫ δ) ≫ ·) ((shiftFunctor C (1 : ℤ)).map_id V)).trans (comp_id _)

end Triangulated

variable {k : Type*} [Field k] [Linear k C] [Algebra k D] [H.Additive] [H.Linear k]

/-- **The right action** of the scalars on a generator. -/
def action : D →ₐ[k] (End V)ᵐᵒᵖ where
  toFun P := .op (h.lift (P • e))
  map_one' := congrArg MulOpposite.op (h.hom_ext (by simp [End.one_def]))
  map_mul' P Q := congrArg MulOpposite.op (h.hom_ext (by simp [End.mul_def, mul_smul]))
  map_zero' := congrArg MulOpposite.op (h.hom_ext (by simp))
  map_add' P Q := congrArg MulOpposite.op (h.hom_ext (by
    have h' := H.map_add (f := h.lift (P • e)) (g := h.lift (Q • e))
    refine Eq.trans ?_ (congrArg (fun f => f.hom e) h').symm
    simp [add_smul]))
  commutes' a := congrArg MulOpposite.op (h.hom_ext (by
    have h' := H.map_smul a (𝟙 V)
    refine Eq.trans ?_ (congrArg (fun f => f.hom e) h').symm
    rw [map_lift, H.map_id]
    rfl))

@[simp]
theorem map_action (P : D) : (H.map (h.action (k := k) P).unop).hom e = P • e :=
  h.map_lift _

variable {A : Type*} [Ring A] [Algebra k A] {β : A →ₐ[k] End Y} [Module (A ⊗[k] D) (H.obj Y)]
  (hβ : ∀ a P (y : H.obj Y), (a ⊗ₜ[k] P : A ⊗[k] D) • y = P • (H.map (β a)).hom y)

include hβ in
theorem map_action_apply (r : A ⊗[k] D) (x : V ⟶ Y) :
    (H.map (ActionHom.action (h.action (k := k)) β r x)).hom e = r • (H.map x).hom e := by
  induction r with
  | zero =>
    rw [map_zero, zero_smul, LinearMap.zero_apply, H.map_zero]
    rfl
  | add r s hr hs =>
    rw [map_add, add_smul, LinearMap.add_apply, H.map_add, ← hr, ← hs]
    rfl
  | tmul a P =>
    rw [ActionHom.action_tmul, H.map_comp, H.map_comp, hβ]
    change (H.map (β a)).hom ((H.map x).hom ((H.map _).hom e)) = _
    rw [h.map_action, map_smul, map_smul]

/-- **Maps from a generator** to an object on which an algebra acts are its value. -/
def actionHomEquiv : ActionHom (h.action (k := k)) β ≃ₗ[A ⊗[k] D] H.obj Y where
  toFun (x : V ⟶ Y) := (H.map x).hom e
  invFun y := h.lift y
  left_inv _ := h.hom_ext (h.map_lift _)
  right_inv y := h.map_lift y
  map_add' x y := congrArg (fun f => f.hom e) (H.map_add (f := (x : V ⟶ Y)) (g := y))
  map_smul' r x := h.map_action_apply hβ r x

end IsFreeGenerator

end CategoryTheory

end
