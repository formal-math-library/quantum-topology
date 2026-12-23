import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Arrows
import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Triangles
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Idempotents.Biproducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
import Mathlib.CategoryTheory.MorphismProperty.Retract
import Mathlib.CategoryTheory.Preadditive.LeftExact

/-!
# The extension of scalars of an abelian category

Let `C` be an abelian category that is linear over a ring `R`, and `A` a field of characteristic
zero that is algebraic over `R`. The idempotent completion of the extension of scalars of `C` to `A`
is abelian, and the functor from `C` is exact.

## Main definitions

* `WebsterWilliamson.ScalarExtension.ofKaroubi R A C`: the functor from `C`.

## Main results

* `WebsterWilliamson.ScalarExtension.exists_retractArrow_map`: each map of the completion is a
  direct summand of a map of `C`.
* `WebsterWilliamson.ScalarExtension.mono_map_of_exact`: a functor on the completion preserves
  monomorphisms, if its restriction to `C` is exact.
-/

open CategoryTheory Idempotents Limits

noncomputable section

namespace WebsterWilliamson

section

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [IsIdempotentComplete C]
  {X Y X' Y' : C} {f : X ⟶ Y} {g : X' ⟶ Y'}

/-- A direct summand of a map with a kernel has a kernel. -/
theorem hasKernel_of_retractArrow (r : RetractArrow f g) [HasKernel g] : HasKernel f := by
  let a : X ⟶ X' := r.i.left
  let b : X' ⟶ X := r.r.left
  have ha : a ≫ g = f ≫ r.i.right := r.i_w
  have hb : b ≫ f = g ≫ r.r.right := r.r_w
  have h₁ : a ≫ b = 𝟙 X := r.retract_left
  let e := kernel.lift g (kernel.ι g ≫ b ≫ a) (by
    rw [Category.assoc, Category.assoc, ha, reassoc_of% hb, kernel.condition_assoc, zero_comp])
  have he : e ≫ kernel.ι g = kernel.ι g ≫ b ≫ a := kernel.lift_ι _ _ _
  obtain ⟨Z, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split _ e (by
    rw [← cancel_mono (kernel.ι g), Category.assoc, he, reassoc_of% he, reassoc_of% h₁])
  have hi' : i ≫ e = i := by rw [← hpi, reassoc_of% hip]
  have : Mono (i ≫ kernel.ι g ≫ b) := ⟨fun {T} s t h ↦ by
    have : (s ≫ i) ≫ e = (t ≫ i) ≫ e := by
      rw [← cancel_mono (kernel.ι g)]
      simpa [he] using congr($h ≫ a)
    rw [Category.assoc, Category.assoc, hi'] at this
    simpa [hip] using congr($this ≫ p)⟩
  refine ⟨⟨⟨KernelFork.ofι (i ≫ kernel.ι g ≫ b) ?_, KernelFork.IsLimit.ofι' _ _
    fun {T} t ht ↦ ⟨kernel.lift g (t ≫ a) ?_ ≫ p, ?_⟩⟩⟩⟩
  · rw [Category.assoc, Category.assoc, hb, kernel.condition_assoc, zero_comp, comp_zero]
  · rw [Category.assoc, ha, reassoc_of% ht, zero_comp]
  · rw [Category.assoc, reassoc_of% hpi, reassoc_of% he, kernel.lift_ι_assoc, Category.assoc,
      reassoc_of% h₁, h₁, Category.comp_id]

/-- A direct summand of a map with a cokernel has a cokernel. -/
theorem hasCokernel_of_retractArrow (r : RetractArrow f g) [HasCokernel g] : HasCokernel f := by
  let a : Y ⟶ Y' := r.i.right
  let b : Y' ⟶ Y := r.r.right
  have ha : r.i.left ≫ g = f ≫ a := r.i_w
  have hb : r.r.left ≫ f = g ≫ b := r.r_w
  have h₁ : a ≫ b = 𝟙 Y := r.retract_right
  let e := cokernel.desc g (b ≫ a ≫ cokernel.π g) (by
    rw [← reassoc_of% hb, ← reassoc_of% ha, cokernel.condition, comp_zero, comp_zero])
  have he : cokernel.π g ≫ e = b ≫ a ≫ cokernel.π g := cokernel.π_desc _ _ _
  obtain ⟨Z, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split _ e (by
    rw [← cancel_epi (cokernel.π g), reassoc_of% he, he, reassoc_of% h₁])
  have hp' : e ≫ p = p := by rw [← hpi, Category.assoc, hip, Category.comp_id]
  have : Epi (a ≫ cokernel.π g ≫ p) := ⟨fun {T} s t h ↦ by
    have : e ≫ p ≫ s = e ≫ p ≫ t := by
      rw [← cancel_epi (cokernel.π g)]
      simpa [reassoc_of% he] using congr(b ≫ $h)
    rw [reassoc_of% hp', reassoc_of% hp'] at this
    simpa [reassoc_of% hip] using congr(i ≫ $this)⟩
  refine ⟨⟨⟨CokernelCofork.ofπ (a ≫ cokernel.π g ≫ p) ?_, CokernelCofork.IsColimit.ofπ' _ _
    fun {T} t ht ↦ ⟨i ≫ cokernel.desc g (b ≫ t) ?_, ?_⟩⟩⟩⟩
  · rw [← reassoc_of% ha, cokernel.condition_assoc, zero_comp, comp_zero]
  · rw [← reassoc_of% hb, ht, comp_zero]
  · rw [Category.assoc, Category.assoc, reassoc_of% hpi, reassoc_of% he, cokernel.π_desc,
      reassoc_of% h₁, reassoc_of% h₁]

end

namespace ScalarExtension

variable {R A C : Type*} [CommRing R] [CommRing A] [Algebra R A] [Category* C] [Preadditive C]
  [Linear R C]

variable (R A C) in
/-- The functor from a category to the idempotent completion of its extension of scalars. -/
abbrev ofKaroubi : C ⥤ Karoubi (ScalarExtension R A C) :=
  of R A C ⋙ toKaroubi _

instance [Module.Flat R A] {X Y : C} (g : X ⟶ Y) :
    PreservesLimit (parallelPair g 0) (ofKaroubi R A C) where
  preserves {c} hc := ⟨by
    let i : c.pt ⟶ X := Fork.ι c
    have hi : i ≫ g = 0 := KernelFork.condition c
    have hi' : Mono i := Fork.IsLimit.mono hc
    have h₁ (W : C) : Function.Injective (Linear.rightComp R W i) := fun a b h ↦
      (cancel_mono i).1 h
    have h₂ (W : C) : Function.Exact (Linear.rightComp R W i) (Linear.rightComp R W g) :=
      fun a ↦ ⟨fun h ↦ ⟨(KernelFork.IsLimit.lift' hc a h).1, (KernelFork.IsLimit.lift' hc a h).2⟩,
        by
          rintro ⟨b, rfl⟩
          exact (Category.assoc _ _ _).trans ((congrArg _ hi).trans comp_zero)⟩
    have : Mono ((ofKaroubi R A C).map i) := ⟨fun {T} a b h ↦ by
      have h := congrArg Karoubi.Hom.f h
      refine Karoubi.hom_ext _ _ (Module.Flat.lTensor_preserves_injective_linearMap (M := A) _
        (h₁ T.X.obj) ?_)
      exact (comp_of_map a.f i).symm.trans (h.trans (comp_of_map b.f i))⟩
    have hi'' : (ofKaroubi R A C).map i ≫ (ofKaroubi R A C).map g = 0 := by
      rw [← Functor.map_comp, hi, Functor.map_zero]
    refine (KernelFork.isLimitMapConeEquiv c _).symm
      (KernelFork.IsLimit.ofι' _ hi'' fun {T} t ht ↦ ?_)
    have ht : t.f ≫ (of R A C).map g = 0 := congrArg Karoubi.Hom.f ht
    have h := (Module.Flat.lTensor_exact A (h₂ T.X.obj) t.f).1 ((comp_of_map t.f g).symm.trans ht)
    refine ⟨T.decompId_i ≫ (toKaroubi _).map h.choose, ?_⟩
    have := (comp_of_map (Y := c.pt) h.choose i).trans h.choose_spec
    ext
    exact (Category.assoc _ _ _).trans ((congrArg _ this).trans (Karoubi.p_comp t))⟩

instance [Module.Flat R A] {X Y : C} (g : X ⟶ Y) :
    PreservesColimit (parallelPair g 0) (ofKaroubi R A C) where
  preserves {c} hc := ⟨by
    let p : Y ⟶ c.pt := Cofork.π c
    have hp : g ≫ p = 0 := CokernelCofork.condition c
    have hp' : Epi p := Cofork.IsColimit.epi hc
    have h₁ (W : C) : Function.Injective (Linear.leftComp R W p) := fun a b h ↦
      (cancel_epi p).1 h
    have h₂ (W : C) : Function.Exact (Linear.leftComp R W p) (Linear.leftComp R W g) :=
      fun a ↦ ⟨fun h ↦ ⟨(CokernelCofork.IsColimit.desc' hc a h).1,
        (CokernelCofork.IsColimit.desc' hc a h).2⟩, by
          rintro ⟨b, rfl⟩
          exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b) hp).trans zero_comp)⟩
    have : Epi ((ofKaroubi R A C).map p) := ⟨fun {T} a b h ↦ by
      have h := congrArg Karoubi.Hom.f h
      refine Karoubi.hom_ext _ _ (Module.Flat.lTensor_preserves_injective_linearMap (M := A) _
        (h₁ T.X.obj) ?_)
      exact (of_map_comp p a.f).symm.trans (h.trans (of_map_comp p b.f))⟩
    have hp'' : (ofKaroubi R A C).map g ≫ (ofKaroubi R A C).map p = 0 := by
      rw [← Functor.map_comp, hp, Functor.map_zero]
    refine (CokernelCofork.isColimitMapCoconeEquiv c _).symm
      (CokernelCofork.IsColimit.ofπ' _ hp'' fun {T} t ht ↦ ?_)
    have ht : (of R A C).map g ≫ t.f = 0 := congrArg Karoubi.Hom.f ht
    have h := (Module.Flat.lTensor_exact A (h₂ T.X.obj) t.f).1 ((of_map_comp g t.f).symm.trans ht)
    refine ⟨(toKaroubi _).map h.choose ≫ T.decompId_p, ?_⟩
    have := (of_map_comp (Y := c.pt) p h.choose).trans h.choose_spec
    ext
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T.p) this).trans (Karoubi.comp_p t))⟩

variable [Fact (IsField A)] [CharZero A] [FaithfulSMul R A] [Algebra.IsAlgebraic R A]
  [HasFiniteBiproducts C]

/-- Each map of the idempotent completion is a direct summand of a map of the category. -/
theorem exists_retractArrow_map {P Q : Karoubi (ScalarExtension R A C)} (f : P ⟶ Q) :
    ∃ (X Y : C) (g : X ⟶ Y), Nonempty (RetractArrow f ((ofKaroubi R A C).map g)) := by
  let : Field A := (Fact.out : IsField A).toField
  obtain ⟨X, Y, g, ⟨r⟩⟩ := exists_retractArrow (R := R) f.f
  exact ⟨X, Y, g, ⟨(Karoubi.retractArrow f).trans (Retract.map r (toKaroubi _).mapArrow)⟩⟩

/-- A functor on the idempotent completion preserves monomorphisms, if its restriction to the
category is exact. -/
theorem mono_map_of_exact [HasKernels C] {B : Type*} [Category* B] [Abelian B]
    (G : Karoubi (ScalarExtension R A C) ⥤ B) [G.Additive]
    (hG : ∀ {X Y : C} (g : X ⟶ Y), ((ShortComplex.mk (kernel.ι g) g (kernel.condition g)).map
      (ofKaroubi R A C ⋙ G)).Exact)
    {V W : Karoubi (ScalarExtension R A C)} (i : V ⟶ W) [Mono i] : Mono (G.map i) := by
  obtain ⟨X, Y, g, ⟨r⟩⟩ := exists_retractArrow_map i
  let a : V ⟶ (ofKaroubi R A C).obj X := r.i.left
  let b : (ofKaroubi R A C).obj X ⟶ V := r.r.left
  have hab : a ≫ b = 𝟙 V := r.retract_left
  have h₁ : a ≫ (ofKaroubi R A C).map g = i ≫ r.i.right := r.i_w
  have h₂ : b ≫ i = (ofKaroubi R A C).map g ≫ r.r.right := r.r_w
  have h₃ : (ofKaroubi R A C).map (kernel.ι g) ≫ b = 0 := by
    rw [← cancel_mono i, Category.assoc, h₂, ← Functor.map_comp_assoc, kernel.condition,
      Functor.map_zero, zero_comp, zero_comp]
  refine Preadditive.mono_of_cancel_zero _ fun {T} t ht ↦ ?_
  have h₀ : (t ≫ G.map a) ≫ G.map ((ofKaroubi R A C).map g) = 0 := by
    rw [Category.assoc, ← G.map_comp, h₁, G.map_comp, reassoc_of% ht, zero_comp]
  obtain ⟨T', π, _, x, hx⟩ := (hG g).exact_up_to_refinements _ h₀
  have h₄ : G.map ((ofKaroubi R A C).map (kernel.ι g)) ≫ G.map b = 0 := by
    rw [← G.map_comp, h₃, G.map_zero]
  have h₅ : G.map a ≫ G.map b = 𝟙 _ := by rw [← G.map_comp, hab, G.map_id]
  have h₆ := congr($hx ≫ G.map b)
  rw [← cancel_epi π, comp_zero, ← Category.comp_id t, ← h₅, ← Category.assoc, ← Category.assoc,
    Category.assoc π]
  exact h₆.trans ((Category.assoc _ _ _).trans ((congrArg _ h₄).trans comp_zero))

end ScalarExtension

end WebsterWilliamson

namespace WebsterWilliamson.ScalarExtension

variable {R A C : Type*} [CommRing R] [CommRing A] [Fact (IsField A)] [Algebra R A] [CharZero A]
  [FaithfulSMul R A] [Algebra.IsAlgebraic R A] [Category* C] [Abelian C] [Linear R C]

omit [CharZero A] [Algebra.IsAlgebraic R A] in
variable (R A) in
/-- A field that contains a ring is flat over it. -/
theorem flat_of_isField : Module.Flat R A :=
  let : Field A := (Fact.out : IsField A).toField
  Module.Flat.of_faithfulSMul R A

attribute [local instance] Abelian.hasFiniteBiproducts

instance : HasFiniteBiproducts (ScalarExtension R A C) :=
  ⟨fun _ ↦ ⟨fun X ↦ Functor.hasBiproduct_of_preserves (of R A C) fun j ↦ (X j).obj⟩⟩

instance : HasKernels (Karoubi (ScalarExtension R A C)) := ⟨fun f ↦ by
  have := flat_of_isField R A
  obtain ⟨X, Y, g, ⟨r⟩⟩ := exists_retractArrow_map f
  have : HasKernel ((ofKaroubi R A C).map g) := inferInstance
  exact hasKernel_of_retractArrow r⟩

instance : HasCokernels (Karoubi (ScalarExtension R A C)) := ⟨fun f ↦ by
  have := flat_of_isField R A
  obtain ⟨X, Y, g, ⟨r⟩⟩ := exists_retractArrow_map f
  have : HasCokernel ((ofKaroubi R A C).map g) := inferInstance
  exact hasCokernel_of_retractArrow r⟩

/-- The idempotent completion of the extension of scalars of an abelian category is abelian. -/
instance : Abelian (Karoubi (ScalarExtension R A C)) := by
  have := flat_of_isField R A
  have {P Q : Karoubi (ScalarExtension R A C)} (f : P ⟶ Q) :
      IsIso (Abelian.coimageImageComparison f) := by
    obtain ⟨X, Y, g, ⟨r⟩⟩ := exists_retractArrow_map f
    have h : IsIso (Abelian.coimageImageComparison ((ofKaroubi R A C).map g)) :=
      ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
        (Abelian.PreservesCoimageImageComparison.iso (ofKaroubi R A C) g)).1
          (inferInstanceAs (IsIso ((ofKaroubi R A C).map _)))
    exact MorphismProperty.of_retract (P := MorphismProperty.isomorphisms _)
      (Retract.map r Abelian.coimageImageComparisonFunctor) h
  exact Abelian.ofCoimageImageComparisonIsIso

instance : PreservesFiniteLimits (ofKaroubi R A C) :=
  have := flat_of_isField R A
  (ofKaroubi R A C).preservesFiniteLimits_of_preservesKernels

instance : PreservesFiniteColimits (ofKaroubi R A C) :=
  have := flat_of_isField R A
  (ofKaroubi R A C).preservesFiniteColimits_of_preservesCokernels

end WebsterWilliamson.ScalarExtension
