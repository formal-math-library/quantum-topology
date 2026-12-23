/-
The expansion of a morphism of a ribbon fusion category along the simple objects.
-/
import Canon.Lemmas.CraneYetter.Splitting
import Canon.Lemmas.CraneYetter.TracePairing

/-!
# The expansion of a morphism along the simple objects

Let `S a` be the simple objects of a ribbon fusion category, one in each class, with the scalars as
endomorphisms.  Bases of the spaces of morphisms from `X` and from `Y` to the objects `S a` give a
family of morphisms `X ⟶ Y`, a basis vector for `X` followed by the splitting of one for `Y`.  Up to
the dimensions of the objects `S a`, the family of the morphisms `Y ⟶ X` made in the same way is
dual to it for the pairing by the trace, and a morphism `X ⟶ Y` is the combination of the family by
its traces against the dual family.

* `SharedLemmasB.sum_comp_splitting`: the identity of `X` is the sum of the basis vectors followed by
  their splittings.
* `SharedLemmasB.sum_trace_smul_comp_splitting`: the expansion.
-/

open CategoryTheory MonoidalCategory TensorCat CraneYetter CraneYetter.fifteenJ

universe w v u

namespace SharedLemmasB

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

section Semisimple

variable {S : SimpleClass C → C} (hS : ∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a)

include hS

/-- There is no morphism but zero between the simple objects of two classes. -/
theorem simple_hom_eq_zero [Limits.HasKernels C] {a a' : SimpleClass C} (h : a ≠ a')
    (f : S a ⟶ S a') : f = 0 := by
  obtain ⟨hs, ha⟩ := hS a
  obtain ⟨hs', ha'⟩ := hS a'
  by_contra hf
  have := isIso_of_hom_simple hf
  exact h (ha.symm.trans (((SimpleClass.mk_eq_mk_iff _ _).2 ⟨asIso f⟩).trans ha'))

variable [IsLocallyFinite k C] [IsSemisimple C]

variable (k) in
include k in
/-- A morphism that is zero before every morphism to a simple object is zero. -/
theorem eq_zero_of_forall_comp_simple {X Y : C} (g : X ⟶ Y) (hg : ∀ a (f : Y ⟶ S a), g ≫ f = 0) :
    g = 0 := by
  obtain ⟨n, T, c, hT, ⟨hc⟩, ⟨e⟩⟩ := exists_bicone_simple k Y
  have h : ∀ m, g ≫ e.hom ≫ c.π m = 0 := fun m => by
    have := hT m
    obtain ⟨hs, ha⟩ := hS (SimpleClass.mk (T m))
    obtain ⟨i⟩ := (SimpleClass.mk_eq_mk_iff _ _).1 ha
    rw [← cancel_mono i.inv, Limits.zero_comp]
    simpa using hg _ (e.hom ≫ c.π m ≫ i.inv)
  calc g = (g ≫ e.hom) ≫ (∑ m, c.π m ≫ c.ι m) ≫ e.inv := by
        rw [Limits.IsBilimit.total hc, Category.id_comp, Category.assoc, e.hom_inv_id,
          Category.comp_id]
    _ = 0 := by
        rw [Preadditive.sum_comp, Preadditive.comp_sum]
        exact Finset.sum_eq_zero fun m _ => by
          rw [← Category.assoc, ← Category.assoc, Category.assoc g, h, Limits.zero_comp,
            Limits.zero_comp]

variable (hend : ∀ a, Module.finrank k (S a ⟶ S a) = 1)

include hend

open Classical in
/-- The splittings of a basis of the morphisms to a simple object are dual to it. -/
theorem splitting_comp_basis {a : SimpleClass C} {X : C} {ι : Type*}
    (b : Module.Basis ι k (X ⟶ S a)) (i j : ι) :
    splitting k b i ≫ b j = if j = i then 𝟙 (S a) else 0 := by
  obtain ⟨hs, -⟩ := hS a
  have := IsLocallyFinite.hasKernels k C
  obtain ⟨n, T, c, hT, ⟨hc⟩, ⟨e⟩⟩ := exists_bicone_simple k X
  have h := existsUnique_comp_basis k (hend a) c hT hc e b i
  unfold splitting
  rw [dif_pos h]
  exact h.choose_spec.1 j

/-- The identity of an object is the sum of the basis vectors of the morphisms to the simple objects
followed by their splittings. -/
theorem sum_comp_splitting [Fintype (SimpleClass C)] {X : C} {ι : SimpleClass C → Type*}
    [∀ a, Fintype (ι a)] (b : ∀ a, Module.Basis (ι a) k (X ⟶ S a)) :
    ∑ a, ∑ i, b a i ≫ splitting k (b a) i = 𝟙 X := by
  classical
  have := IsLocallyFinite.hasKernels k C
  refine sub_eq_zero.1 (eq_zero_of_forall_comp_simple k hS _ fun a f => ?_)
  have h : Linear.leftComp k (S a) (∑ a, ∑ i, b a i ≫ splitting k (b a) i - 𝟙 X) = 0 := by
    refine (b a).ext fun j => ?_
    rw [Linear.leftComp_apply, LinearMap.zero_apply, Preadditive.sub_comp, Category.id_comp,
      Preadditive.sum_comp, sub_eq_zero, Fintype.sum_eq_single a fun a' ha => ?_,
      Preadditive.sum_comp, Fintype.sum_eq_single j fun i hi => ?_, Category.assoc,
      splitting_comp_basis hS hend, if_pos rfl, Category.comp_id]
    · rw [Category.assoc, splitting_comp_basis hS hend, if_neg hi.symm, Limits.comp_zero]
    · rw [Preadditive.sum_comp]
      exact Finset.sum_eq_zero fun i _ => by
        rw [Category.assoc, simple_hom_eq_zero hS ha (_ ≫ _), Limits.comp_zero]
  exact LinearMap.congr_fun h f

end Semisimple

section Trace

variable {S : SimpleClass C → C} (hS : ∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a)
  (hend : ∀ a, Module.finrank k (S a ⟶ S a) = 1)

include hS hend

/-- Every simple object has the scalars as endomorphisms when the chosen ones do. -/
theorem finrank_end_eq_one_of_simple (X : C) [Simple X] : Module.finrank k (X ⟶ X) = 1 := by
  obtain ⟨hs, ha⟩ := hS (SimpleClass.mk X)
  obtain ⟨e⟩ := (SimpleClass.mk_eq_mk_iff _ _).1 ha
  rw [← (Linear.homCongr k e e).finrank_eq]
  exact hend _

variable [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : IsPremodular k θ)

include hθ

/-- The dimensions of the simple objects are not zero. -/
theorem ribbonScalarDim_simple_ne_zero (a : SimpleClass C) : ribbonScalarDim k θ (S a) ≠ 0 := by
  classical
  have hF : IsFusion k C := hθ.1
  have := hF.monoidalPreadditiveB
  have := hF.monoidalLinear
  have : Module.Finite k (S a ⟶ S a) := hF.finite_hom _ _
  have : Nonempty (Fin (Module.finrank k (S a ⟶ S a))) := by
    rw [hend]
    infer_instance
  let i := Classical.arbitrary (Fin (Module.finrank k (S a ⟶ S a)))
  obtain ⟨g, hg, -⟩ := existsUnique_trace_comp_eq hθ
    (fun X _ => finrank_end_eq_one_of_simple hS hend X) (Module.finBasis k (S a ⟶ S a)) i
  exact fun h => endScalar_ribbonTrace_comp_ne_one_of_dim_eq_zero hF.unit_end θ
    ((bijective_algebraMap_end_iff_finrank _).2 (hend a)) h _ g ((hg i).trans (if_pos rfl))

/-- The coefficient of a morphism at a basis vector followed by a splitting is its trace against the
basis vector in the other direction. -/
theorem trace_smul_comp_splitting {X Y : C} {a : SimpleClass C} {ι ι' : Type*}
    (b : Module.Basis ι k (X ⟶ S a)) (b' : Module.Basis ι' k (Y ⟶ S a)) (f : X ⟶ Y) (i : ι)
    (j : ι') :
    endScalar k (ribbonTrace θ (f ≫ ((ribbonScalarDim k θ (S a))⁻¹ •
        (b' j ≫ splitting k b i)))) • (b i ≫ splitting k b' j) =
      (b i ≫ splitting k b i) ≫ f ≫ b' j ≫ splitting k b' j := by
  have hF : IsFusion k C := hθ.1
  have := hF.monoidalPreadditiveB
  have := hF.monoidalLinear
  obtain ⟨c, hc⟩ := exists_smul_id_eq ((bijective_algebraMap_end_iff_finrank _).2 (hend a))
    (splitting k b i ≫ f ≫ b' j)
  have h : endScalar k (ribbonTrace θ (f ≫ ((ribbonScalarDim k θ (S a))⁻¹ •
      (b' j ≫ splitting k b i)))) = c := by
    rw [Linear.comp_smul, endScalar_ribbonTrace_smul hF.unit_end, ← Category.assoc,
      ribbonTrace_comm, ← hc, endScalar_ribbonTrace_smul hF.unit_end]
    rw [mul_comm c]
    exact inv_mul_cancel_left₀ (ribbonScalarDim_simple_ne_zero hS hend hθ a) c
  rw [h]
  calc c • (b i ≫ splitting k b' j) = b i ≫ (c • 𝟙 (S a)) ≫ splitting k b' j := by
        rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul]
    _ = _ := by rw [hc]; simp only [Category.assoc]

/-- A morphism is the combination of the basis vectors followed by splittings by its traces against
those in the other direction, divided by the dimensions of the simple objects. -/
theorem sum_trace_smul_comp_splitting [Fintype (SimpleClass C)] {X Y : C}
    {ι ι' : SimpleClass C → Type*} [∀ a, Fintype (ι a)] [∀ a, Fintype (ι' a)]
    (b : ∀ a, Module.Basis (ι a) k (X ⟶ S a)) (b' : ∀ a, Module.Basis (ι' a) k (Y ⟶ S a))
    (f : X ⟶ Y) :
    ∑ a, ∑ i, ∑ j, endScalar k (ribbonTrace θ (f ≫ ((ribbonScalarDim k θ (S a))⁻¹ •
        (b' a j ≫ splitting k (b a) i)))) • (b a i ≫ splitting k (b' a) j) = f := by
  have hF : IsFusion k C := hθ.1
  have := IsLocallyFinite.hasKernels k C
  simp only [trace_smul_comp_splitting hS hend hθ]
  conv_rhs => rw [← Category.id_comp f, ← Category.comp_id f, ← sum_comp_splitting hS hend b,
    ← sum_comp_splitting hS hend b']
  rw [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.comp_sum, Preadditive.comp_sum, Fintype.sum_eq_single a fun a' ha => ?_,
    Preadditive.comp_sum, Preadditive.comp_sum]
  rw [Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h := simple_hom_eq_zero hS ha.symm (splitting k (b a) i ≫ f ≫ b' a' j)
  calc _ = b a i ≫ (splitting k (b a) i ≫ f ≫ b' a' j) ≫ splitting k (b' a') j := by
        simp only [Category.assoc]
    _ = 0 := by rw [h, Limits.zero_comp, Limits.comp_zero]

end Trace

end SharedLemmasB
