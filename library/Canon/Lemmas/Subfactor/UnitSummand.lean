import Canon.Lemmas.Subfactor.BimoduleClasses
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Direct summands of the unit object, and objects with the unit object as a direct summand

Two classes of objects of a monoidal category, both of which contain the unit object and are
closed under tensor products, and their instances for the bimodules over an algebra.

The retracts of the unit object, that is its direct summands, are closed under retracts. The
endomorphisms of the unit object commute with each other, so in a preadditive monoidal category
whose unit object is not zero the direct sum of two copies of the unit object is not a retract of
the unit object: the class is not closed under finite direct sums.

The objects that are zero or have the unit object as a retract are closed under finite direct
sums, in a preadditive monoidal category with finite direct sums whose tensor product is additive.

For bimodules over a subalgebra `N` of an algebra `M`: the bimodule `M` is a retract of the unit
bimodule when `N` is all of `M`; it has the unit bimodule as a direct summand when it is
semisimple; and a simple bimodule with the unit bimodule as a direct summand is isomorphic to
the unit bimodule.
-/

namespace Subfactor

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct MulOpposite
  ModuleCat.Algebra

universe w v u

section RetractOfUnit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An object is a retract of the unit when it is a retract, that is a direct summand, of the
unit object. -/
def RetractOfUnit : ObjectProperty C := fun X => Nonempty (Retract X (𝟙_ C))

/-- The retracts of the unit contain the unit and are closed under tensor products. -/
theorem retractOfUnit_isMonoidal : (RetractOfUnit (C := C)).IsMonoidal where
  prop_unit := ⟨Retract.refl _⟩
  prop_tensor X Y := by
    rintro ⟨r⟩ ⟨s⟩
    exact ⟨{ i := (r.i ⊗ₘ s.i) ≫ (λ_ _).hom
             r := (λ_ _).inv ≫ (r.r ⊗ₘ s.r)
             retract := by simp [tensorHom_comp_tensorHom] }⟩

/-- The retracts of the unit are closed under retracts. -/
theorem retractOfUnit_isStableUnderRetracts :
    (RetractOfUnit (C := C)).IsStableUnderRetracts where
  of_retract r := fun ⟨s⟩ => ⟨r.trans s⟩

/-- The endomorphisms of the unit object of a monoidal category commute. -/
theorem unit_end_comm (f g : 𝟙_ C ⟶ 𝟙_ C) : f ≫ g = g ≫ f := by
  have hf : f = (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ f) ≫ (λ_ (𝟙_ C)).hom := by
    rw [leftUnitor_naturality, Iso.inv_hom_id_assoc]
  have hg : g = (λ_ (𝟙_ C)).inv ≫ (g ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom := by
    rw [unitors_equal, rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]
  calc f ≫ g = (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ f ≫ g ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom := by
        conv_lhs => rw [hf, hg]
        simp
    _ = (λ_ (𝟙_ C)).inv ≫ (g ▷ 𝟙_ C ≫ 𝟙_ C ◁ f) ≫ (λ_ (𝟙_ C)).hom := by
        rw [whisker_exchange]
    _ = g ≫ f := by
        conv_rhs => rw [hf, hg]
        simp

/-- In a preadditive monoidal category whose unit object is not zero, the direct sum of two
copies of the unit object is not a retract of the unit object. -/
theorem not_retractOfUnit_biprod [Preadditive C] [HasBinaryBiproducts C]
    (h : 𝟙 (𝟙_ C) ≠ 0) : ¬ RetractOfUnit (𝟙_ C ⊞ 𝟙_ C) := by
  rintro ⟨r⟩
  have h1 : (biprod.inl ≫ r.i) ≫ (r.r ≫ biprod.fst) = 𝟙 (𝟙_ C) := by simp
  have h2 : (biprod.inl ≫ r.i) ≫ (r.r ≫ biprod.snd) = 0 := by simp
  have h3 : (biprod.inr ≫ r.i) ≫ (r.r ≫ biprod.snd) = 𝟙 (𝟙_ C) := by simp
  have h4 : r.r ≫ biprod.snd = 0 := by
    calc r.r ≫ biprod.snd
        = ((r.r ≫ biprod.fst) ≫ (biprod.inl ≫ r.i)) ≫ (r.r ≫ biprod.snd) := by
          rw [unit_end_comm (r.r ≫ biprod.fst) (biprod.inl ≫ r.i), h1, Category.id_comp]
      _ = 0 := by rw [Category.assoc, h2, comp_zero]
  rw [h4, comp_zero] at h3
  exact h h3.symm

end RetractOfUnit

section UnitSummand

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An object is zero or has a unit summand: it is a zero object, or the unit object is a
retract, that is a direct summand, of it. -/
def ZeroOrUnitSummand : ObjectProperty C := fun X => IsZero X ∨ Nonempty (Retract (𝟙_ C) X)

variable [Preadditive C]

/-- The objects that are zero or have a unit summand are closed under finite products. -/
theorem zeroOrUnitSummand_isClosedUnderFiniteProducts [HasFiniteBiproducts C] :
    (ZeroOrUnitSummand (C := C)).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ :=
    { limitsOfShape_le := by
        rintro X ⟨p⟩
        have hj : ∀ j : J, ZeroOrUnitSummand (p.diag.obj ⟨j⟩) := fun j => p.prop_diag_obj ⟨j⟩
        cases nonempty_fintype J
        let e₁ : X ≅ ⨁ fun j => p.diag.obj ⟨j⟩ :=
          IsLimit.conePointsIsoOfNatIso p.isLimit (biproduct.isLimit _) Discrete.natIsoFunctor
        by_cases h : ∃ j, Nonempty (Retract (𝟙_ C) (p.diag.obj ⟨j⟩))
        · obtain ⟨j, ⟨r⟩⟩ := h
          exact Or.inr ⟨{ i := r.i ≫ biproduct.ι (fun j => p.diag.obj ⟨j⟩) j ≫ e₁.inv
                          r := e₁.hom ≫ biproduct.π (fun j => p.diag.obj ⟨j⟩) j ≫ r.r
                          retract := by simp }⟩
        · have hz : ∀ j, IsZero (p.diag.obj ⟨j⟩) := fun j =>
            (hj j).resolve_right fun hr => h ⟨j, hr⟩
          refine Or.inl (IsZero.of_iso ?_ e₁)
          rw [IsZero.iff_id_eq_zero]
          exact biproduct.hom_ext _ _ fun j => (hz j).eq_of_tgt _ _ }

variable [MonoidalPreadditive C]

/-- The objects that are zero or have a unit summand contain the unit and are closed under
tensor products. -/
theorem zeroOrUnitSummand_isMonoidal : (ZeroOrUnitSummand (C := C)).IsMonoidal where
  prop_unit := Or.inr ⟨Retract.refl _⟩
  prop_tensor X Y := by
    rintro (hX | ⟨⟨r⟩⟩) hY
    · refine Or.inl ?_
      rw [IsZero.iff_id_eq_zero, ← id_tensorHom_id, hX.eq_of_src (𝟙 X) 0,
        MonoidalPreadditive.zero_tensor]
    · rcases hY with hY | ⟨⟨s⟩⟩
      · refine Or.inl ?_
        rw [IsZero.iff_id_eq_zero, ← id_tensorHom_id, hY.eq_of_src (𝟙 Y) 0,
          MonoidalPreadditive.tensor_zero]
      · exact Or.inr ⟨{ i := (λ_ _).inv ≫ (r.i ⊗ₘ s.i)
                        r := (r.r ⊗ₘ s.r) ≫ (λ_ _).hom
                        retract := by simp [tensorHom_comp_tensorHom_assoc] }⟩

end UnitSummand

section Bimodule

variable {k : Type w} [CommRing k]

/-- The identity of the unit bimodule of a nontrivial algebra is not zero. -/
theorem id_unit_bimodCat_ne_zero {A : Type u} [Ring A] [Algebra k A] [Nontrivial A] :
    𝟙 (𝟙_ (BimodCatB k A)) ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : 𝟙_ (BimodCatB k A) ⟶ 𝟙_ (BimodCatB k A) =>
    (show (regularBimod k A : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)) ⟶ regularBimod k A from f).hom
      (regularBimod.equiv k A 1)) h
  exact one_ne_zero ((regularBimod.equiv k A).injective (h1.trans (map_zero _).symm))

/-- A simple bimodule that has the unit bimodule of a nontrivial algebra as a direct summand is
isomorphic to the unit bimodule. -/
theorem nonempty_iso_unit_of_zeroOrUnitSummand {A : Type u} [Ring A] [Algebra k A]
    [Nontrivial A] {X : BimodCatB k A} (hX : IsSimpleModule (A ⊗[k] Aᵐᵒᵖ) X.toModuleCat)
    (h : ZeroOrUnitSummand X) : Nonempty (X ≅ 𝟙_ (BimodCatB k A)) := by
  rcases h with hz | ⟨⟨r⟩⟩
  · have hid : 𝟙 X = 0 := hz.eq_of_src _ _
    have h0 : ∀ z : X.toModuleCat, z = 0 := fun z =>
      congrArg (fun f : X ⟶ X => (show X.toModuleCat ⟶ X.toModuleCat from f).hom z) hid
    have := IsSimpleModule.nontrivial (A ⊗[k] Aᵐᵒᵖ) X.toModuleCat
    obtain ⟨x, hx0⟩ := exists_ne (0 : X.toModuleCat)
    exact (hx0 (h0 x)).elim
  · let i : (regularBimod k A : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)) ⟶ X.toModuleCat := r.i
    have hinj : Function.Injective i.hom :=
      (ModuleCat.mono_iff_injective i).1 (inferInstanceAs (Mono r.i))
    have hsurj : Function.Surjective i.hom := by
      rcases eq_bot_or_eq_top (LinearMap.range i.hom) with h | h
      · exfalso
        have h1 : i.hom (regularBimod.equiv k A 1) = 0 :=
          (Submodule.mem_bot _).1 (h ▸ LinearMap.mem_range_self _ _)
        exact one_ne_zero ((regularBimod.equiv k A).injective
          ((hinj (h1.trans (map_zero _).symm)).trans (map_zero _).symm))
      · exact LinearMap.range_eq_top.1 h
    exact ⟨(LinearEquiv.ofBijective i.hom ⟨hinj, hsurj⟩).toModuleIso.symm⟩

variable {M : Type u} [Ring M] [Algebra k M]

/-- If the algebra `M` is semisimple as a bimodule over its subalgebra `N`, the unit bimodule `N`
is a direct summand of it: the inclusion of `N` in `M` is an injective map of bimodules. -/
theorem zeroOrUnitSummand_restrictBimod (N : Subalgebra k M)
    (hss : IsSemisimpleModule (N ⊗[k] Nᵐᵒᵖ)
      ((restrictBimod N.val N.val).obj (regularBimod k M) : ModuleCat.{u} (N ⊗[k] Nᵐᵒᵖ))) :
    ZeroOrUnitSummand (C := BimodCatB k N) ((restrictBimod N.val N.val).obj (regularBimod k M)) := by
  let G : ModuleCat.{u} (N ⊗[k] Nᵐᵒᵖ) := (restrictBimod N.val N.val).obj (regularBimod k M)
  let x₀ : G := regularBimod.equiv k M 1
  have hx : ∀ a : N, (a ⊗ₜ[k] (1 : Nᵐᵒᵖ)) • x₀ = ((1 : N) ⊗ₜ[k] op a) • x₀ := by
    intro a
    have e1 := regularBimod.smul_equiv (k := k) (a : M) (op (1 : M)) 1
    have e2 := regularBimod.smul_equiv (k := k) (1 : M) (op (a : M)) 1
    rw [MulOpposite.unop_op, mul_one, mul_one] at e1
    rw [MulOpposite.unop_op, one_mul, one_mul] at e2
    exact e1.trans e2.symm
  let g : regularBimod k N ⟶ G := centralHom x₀ hx
  have hga : ∀ a : N, g.hom (regularBimod.equiv k N a) = regularBimod.equiv k M a := by
    intro a
    show ((regularBimod.equiv k N).symm (regularBimod.equiv k N a) ⊗ₜ[k] (1 : Nᵐᵒᵖ)) • x₀ = _
    rw [AddEquiv.symm_apply_apply]
    have e1 := regularBimod.smul_equiv (k := k) (a : M) (op (1 : M)) 1
    rw [MulOpposite.unop_op, mul_one, mul_one] at e1
    exact e1
  have hginj : Function.Injective g.hom := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := (regularBimod.equiv k N).surjective x
    obtain ⟨b, rfl⟩ := (regularBimod.equiv k N).surjective y
    rw [hga, hga] at hxy
    rw [Subtype.ext ((regularBimod.equiv k M).injective hxy)]
  have hgmono : Mono g := (ModuleCat.mono_iff_injective g).2 hginj
  obtain ⟨⟨s⟩⟩ := @isSplitMono_of_isSemisimpleModule _ _ _ _ hss g hgmono
  exact Or.inr ⟨⟨g, s.retraction, s.id⟩⟩

/-- The algebra `M`, as a bimodule over the subalgebra that is all of `M`, is a retract of the
unit bimodule. -/
theorem retractOfUnit_restrictBimod_top :
    RetractOfUnit (C := BimodCatB k (⊤ : Subalgebra k M))
      ((restrictBimod (⊤ : Subalgebra k M).val (⊤ : Subalgebra k M).val).obj
        (regularBimod k M)) := by
  obtain ⟨e⟩ := nonempty_iso_restrictBimod_top (k := k) (M := M)
  exact ⟨Retract.ofIso e.symm⟩

end Bimodule

end Subfactor
