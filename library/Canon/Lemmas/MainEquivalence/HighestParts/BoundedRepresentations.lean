import Canon.Lemmas.Comodule.Retract
import Canon.Lemmas.MainEquivalence.HighestParts.Twists
import Canon.Lemmas.TensorCat.SubcategoryLift
import Mathlib.CategoryTheory.Monoidal.Discrete

/-!
# Graded representations with bounded weights

A representation of `G × 𝔾ₘ` is a graded representation of `G`. It is the sum of its parts, which
are representations of `G` in one degree. Let `ψ` be a one-parameter group of `G`, and let the
weights of the part of degree `w` be at most `w`. If each non-zero representation of `G` has a
weight that is at least zero, the degrees are natural numbers.

## Main definitions

* `MainEquivalence.ofDegrees`: the representations in one degree, as a monoidal functor.
* `MainEquivalence.ofBounded`: those with bounded weights.

## Main results

* `MainEquivalence.exists_sum_ofBounded`: graded representations with bounded weights are sums of
  representations in one degree.
* `MainEquivalence.eq_zero_or_exists_ofBounded_map`: the maps between these.
-/

universe u

open CategoryTheory MonoidalCategory HopfAlgebra FDComod WithConv
open scoped TensorProduct

noncomputable section

namespace MainEquivalence

variable (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]

/-- The representations in one degree, as graded representations. -/
def ofDegrees : Discrete ℕ × FDComod.{u, u} k H ⥤
    FDComod.{u, u} k (H ⊗[k] AddMonoidAlgebra k ℤ) where
  obj p := corestrictObj (ofDegree k H p.1.as) p.2
  map {p q} f := ofHom (M := corestrictObj (ofDegree k H p.1.as) p.2)
    (N := corestrictObj (ofDegree k H q.1.as) q.2) (Hom.toLinearMap (M := p.2) (N := q.2) f.2) (by
      rw [← Discrete.eq_of_hom f.1]
      exact Hom.comm ((corestrict (ofDegree k H p.1.as)).map f.2))

variable {k H}

/-- The coaction on a tensor product of representations in one degree. -/
theorem tensorCoact_ofDegree (V W : FDComod.{u, u} k H) (v w : ℤ) :
    tensorCoact (corestrictObj (ofDegree k H v) V) (corestrictObj (ofDegree k H w) W) =
      (ofDegree k H (v + w)).toLinearMap.lTensor (V ⊗[k] W) ∘ₗ tensorCoact V W := by
  refine TensorProduct.ext' fun x y => ?_
  rw [LinearMap.comp_apply, tensorCoact_tmul, tensorCoact_tmul, LinearMap.comp_apply,
    LinearMap.comp_apply]
  induction V.coact x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, TensorProduct.add_tmul, ha, hb]
  | tmul x a =>
    induction W.coact y using TensorProduct.induction_on with
    | zero => simp
    | add b c hb hc => simp only [map_add, TensorProduct.tmul_add, hb, hc]
    | tmul y b =>
      simp only [LinearMap.lTensor_tmul, mulTensor_tmul]
      refine congrArg ((x ⊗ₜ[k] y) ⊗ₜ[k] ·) ?_
      change (a ⊗ₜ[k] AddMonoidAlgebra.single v (1 : k)) *
        (b ⊗ₜ[k] AddMonoidAlgebra.single w (1 : k)) =
          (a * b) ⊗ₜ[k] AddMonoidAlgebra.single (v + w) (1 : k)
      rw [Algebra.TensorProduct.tmul_mul_tmul, AddMonoidAlgebra.single_mul_single, one_mul]

variable (k H) in
/-- The unit in degree zero. -/
def ofDegreesεIso : 𝟙_ (FDComod k (H ⊗[k] AddMonoidAlgebra k ℤ)) ≅ (ofDegrees k H).obj (𝟙_ _) :=
  isoOfLinearEquiv (M := 𝟙_ (FDComod k (H ⊗[k] AddMonoidAlgebra k ℤ)))
    (N := (ofDegrees k H).obj (𝟙_ _)) (LinearEquiv.refl k k) (LinearMap.ext fun _ =>
      (LinearMap.congr_fun (LinearMap.rTensor_id (R := k) (M := _) (N := k)) _).symm)

/-- The tensor product of representations in one degree. -/
def ofDegreesμIso (p q : Discrete ℕ × FDComod.{u, u} k H) :
    (ofDegrees k H).obj p ⊗ (ofDegrees k H).obj q ≅ (ofDegrees k H).obj (p ⊗ q) :=
  isoOfLinearEquiv (M := (ofDegrees k H).obj p ⊗ (ofDegrees k H).obj q)
    (N := (ofDegrees k H).obj (p ⊗ q)) (LinearEquiv.refl k (p.2 ⊗[k] q.2)) (by
      refine LinearMap.ext fun x => Eq.trans ?_ (LinearMap.congr_fun
        (LinearMap.rTensor_id (R := k) (M := _) (N := p.2 ⊗[k] q.2)) _).symm
      have h := LinearMap.congr_fun (tensorCoact_ofDegree p.2 q.2 p.1.as q.1.as) x
      rw [← Nat.cast_add] at h
      exact h.symm)

/-- The representations in one degree are a monoidal functor. -/
instance : (ofDegrees k H).Monoidal := Functor.CoreMonoidal.toMonoidal
  { εIso := ofDegreesεIso k H
    μIso := ofDegreesμIso
    μIso_hom_natural_left := fun _ _ => hom_ext (TensorProduct.ext' fun _ _ => rfl)
    μIso_hom_natural_right := fun _ _ => hom_ext (TensorProduct.ext' fun _ _ => rfl)
    associativity := fun _ _ _ => hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
    left_unitality := fun _ => hom_ext (TensorProduct.ext' fun _ _ => rfl)
    right_unitality := fun _ => hom_ext (TensorProduct.ext' fun x c => by
      exact (TensorProduct.rid_tmul x c).trans (TensorProduct.rid_tmul x c).symm) }

variable (k H) in
/-- The one-parameter group whose weights are the degrees of the graded representations. -/
def degreeCocharacter : H ⊗[k] AddMonoidAlgebra k ℤ →ₐc[k] AddMonoidAlgebra k ℤ :=
  (Bialgebra.TensorProduct.lid k (AddMonoidAlgebra k ℤ) : _ →ₐc[k] _).comp
    (Bialgebra.TensorProduct.map (Bialgebra.counitBialgHom k H) (BialgHom.id k _))

theorem weightFunctional_degreeCocharacter (w n : ℤ) :
    weightFunctional (degreeCocharacter k H) w ∘ₗ (ofDegree k H n).toLinearMap =
      if n = w then Coalgebra.counit else 0 := by
  refine LinearMap.ext fun a => ?_
  change (Coalgebra.counit (R := k) a • AddMonoidAlgebra.single n (1 : k)).coeff w = _
  split_ifs with h <;> simp [h]

/-- Linear maps that agree in all degrees are equal. -/
theorem ext_ofDegree {M : Type*} [AddCommMonoid M] [Module k M]
    {f g : H ⊗[k] AddMonoidAlgebra k ℤ →ₗ[k] M}
    (h : ∀ n, f ∘ₗ (ofDegree k H n).toLinearMap = g ∘ₗ (ofDegree k H n).toLinearMap) : f = g :=
  TensorProduct.ext (LinearMap.ext fun a => AddMonoidAlgebra.lhom_ext' fun n =>
    LinearMap.ext_ring (LinearMap.congr_fun (h n) a))

/-- The functional of the part of degree `w` commutes with all functionals, and the products depend
only on their values in degree `w`. -/
theorem convMul_degreeCocharacter {φ φ' : H ⊗[k] AddMonoidAlgebra k ℤ →ₗ[k] k} {w : ℤ}
    (h : φ ∘ₗ (ofDegree k H w).toLinearMap = φ' ∘ₗ (ofDegree k H w).toLinearMap) :
    toConv φ * toConv (weightFunctional (degreeCocharacter k H) w) =
      toConv (weightFunctional (degreeCocharacter k H) w) * toConv φ' := by
  refine WithConv.ext (ext_ofDegree fun n => ?_)
  rw [LinearMap.convMul_comp_coalgHom_distrib, LinearMap.convMul_comp_coalgHom_distrib]
  simp only [weightFunctional_degreeCocharacter]
  split_ifs with hn
  · subst hn
    exact congrArg ofConv ((mul_one (toConv _)).trans ((congrArg toConv h).trans
      (one_mul (toConv _)).symm))
  · exact congrArg ofConv ((mul_zero (toConv _)).trans (zero_mul (toConv _)).symm)

/-- The parts of a graded representation are direct summands. -/
theorem exists_ofDegree_retract (V : FDComod.{u, u} k (H ⊗[k] AddMonoidAlgebra k ℤ)) (w : ℤ) :
    ∃ (U : FDComod.{u, u} k H) (i : corestrictObj (ofDegree k H w) U ⟶ V)
      (r : V ⟶ corestrictObj (ofDegree k H w) U), i ≫ r = 𝟙 _ ∧
        Hom.toLinearMap (r ≫ i) = act (weightFunctional (degreeCocharacter k H) w) V := by
  let δ := weightFunctional (degreeCocharacter k H) w
  let e : V ⟶ V := ofHom (act δ V) (mem_homSubmodule_of_forall_act_comm _ fun φ => by
    rw [act_comp_act, act_comp_act]
    exact congrArg (fun φ => act (ofConv φ) V) (convMul_degreeCocharacter (φ := φ) rfl).symm)
  have he : e ≫ e = e := hom_ext (LinearMap.ext fun v =>
    (act_weightFunctional_eq _ V (act_weightFunctional_mem _ V w v) w).trans (if_pos rfl))
  let q : H ⊗[k] AddMonoidAlgebra k ℤ →ₗc[k] H := (graphHom (BialgHom.id k H) 1).toCoalgHom
  have h (x : image e he) : act δ (image e he) x = x := Subtype.ext
    ((LinearMap.congr_fun (act_comm δ (imageι e he)) x).trans
      (LinearMap.congr_fun (congrArg Hom.toLinearMap (imageι_comp e he)) x))
  let i : corestrictObj (ofDegree k H w) (corestrictObj q (image e he)) ≅ image e he :=
    isoOfLinearEquiv (M := corestrictObj (ofDegree k H w) (corestrictObj q (image e he)))
      (N := image e he) (LinearEquiv.refl k (image e he))
      (mem_homSubmodule_of_forall_act_comm _ fun φ => LinearMap.ext fun x => by
        let φ' := (φ ∘ₗ (ofDegree k H w).toLinearMap) ∘ₗ q.toLinearMap
        have h1 : φ ∘ₗ (ofDegree k H w).toLinearMap = φ' ∘ₗ (ofDegree k H w).toLinearMap :=
          LinearMap.ext fun a => congrArg (fun b => φ (ofDegree k H w b))
            (graphHom_one_ofDegree (j := BialgHom.id k H) a).symm
        have h2 := LinearMap.congr_fun (congrArg (fun φ => act (ofConv φ) (image e he))
          (convMul_degreeCocharacter h1)) x
        have h3 := LinearMap.congr_fun (act_comp_act φ δ (image e he)) x
        have h4 := LinearMap.congr_fun (act_comp_act δ φ' (image e he)) x
        have h5 := h3.trans (h2.trans h4.symm)
        rw [LinearMap.comp_apply, LinearMap.comp_apply, h, h] at h5
        refine Eq.trans ?_ h5.symm
        change act φ (corestrictObj (ofDegree k H w) (corestrictObj q (image e he))) x = _
        rw [act_corestrictObj, act_corestrictObj])
  refine ⟨corestrictObj q (image e he), i.hom ≫ imageι e he, imageπ e he ≫ i.inv, ?_, ?_⟩
  · rw [Category.assoc, reassoc_of% imageι_π, i.hom_inv_id]
  · rw [Category.assoc, i.inv_hom_id_assoc, imageπ_ι]
    rfl

section Bounded

variable (ψ : H →ₐc[k] AddMonoidAlgebra k ℤ)

/-- The representations with a degree `w` whose weights under `ψ` are at most `w`. -/
abbrev boundedRepresentations : ObjectProperty (Discrete ℕ × FDComod.{u, u} k H) :=
  (levelRepresentations ψ).inverseImage (ofDegrees k H)

variable {ψ} in
/-- Subrepresentations of graded representations with bounded weights. -/
theorem levelRepresentations_of_injective {V W : FDComod k (H ⊗[k] AddMonoidAlgebra k ℤ)}
    (f : V ⟶ W) (hf : Function.Injective (Hom.toLinearMap f)) (hW : levelRepresentations ψ W) :
    levelRepresentations ψ V := fun n hn => (Submodule.eq_bot_iff _).2 fun _ hv =>
  hf (((Submodule.eq_bot_iff _).1 (hW n hn) _
    (SatakeCategory.map_mem_weightSpace _ f hv)).trans (map_zero _).symm)

instance : (boundedRepresentations ψ).IsMonoidal where
  prop_unit := levelRepresentations_of_injective (ofDegreesεIso k H).inv (fun _ _ h => h)
    (levelRepresentations ψ).prop_unit
  prop_tensor p q hp hq := levelRepresentations_of_injective (ofDegreesμIso p q).inv
    (fun _ _ h => h) ((levelRepresentations ψ).prop_tensor hp hq)

/-- The representations in one degree, as graded representations with bounded weights. -/
def ofBounded : (boundedRepresentations ψ).FullSubcategory ⥤
    (levelRepresentations ψ).FullSubcategory :=
  (levelRepresentations ψ).lift ((boundedRepresentations ψ).ι ⋙ ofDegrees k H) fun p => p.property

instance : (ofBounded ψ).Monoidal := TensorCat.SubcategoryLift.monoidal _ _ _

/-- **Graded representations with bounded weights** are sums of representations in one degree. -/
theorem exists_sum_ofBounded
    (hψ : ∀ V : FDComod.{u, u} k H, (∀ n, 0 ≤ n → weightSpace ψ V n = ⊥) → Subsingleton V)
    (V : (levelRepresentations ψ).FullSubcategory) :
    ∃ (n : ℕ) (p : Fin n → (boundedRepresentations ψ).FullSubcategory)
      (i : ∀ j, (ofBounded ψ).obj (p j) ⟶ V) (r : ∀ j, V ⟶ (ofBounded ψ).obj (p j)),
      ∑ j, r j ≫ i j = 𝟙 V := by
  classical
  choose U i r hir hri using exists_ofDegree_retract V.obj
  have hi (w : ℤ) : Function.Injective (Hom.toLinearMap (i w)) :=
    Function.LeftInverse.injective fun x => LinearMap.congr_fun (congrArg Hom.toLinearMap (hir w)) x
  have hU (w : ℤ) := levelRepresentations_of_injective (i w) (hi w) V.property
  have h0 (w : ℤ) (hw : w < 0) : Subsingleton (U w) := hψ _ fun n hn =>
    (Submodule.eq_bot_iff _).2 fun v hv => (Submodule.eq_bot_iff _).1 (hU w (n - w) (by omega)) v
      (mem_weightSpace_levelCocharacter.2 (by rwa [sub_add_cancel]))
  obtain ⟨N, hN⟩ := (finite_setOf_weightSpace_ne_bot (degreeCocharacter k H) V.obj).bddAbove
  refine ⟨N.toNat + 1, fun j => ⟨(⟨j⟩, U j), hU j⟩, fun j => ObjectProperty.homMk (i j),
    fun j => ObjectProperty.homMk (r j), ?_⟩
  have key (x : V.obj) : ∑ j : Fin (N.toNat + 1),
      act (weightFunctional (degreeCocharacter k H) (j : ℤ)) V.obj x = x := by
    obtain ⟨g, hg, rfl⟩ := exists_finsupp_weight (degreeCocharacter k H) V.obj x
    simp only [Finsupp.sum, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [act_weightFunctional_eq _ _ (hg m)]
    have hm0 : g m ≠ 0 := Finsupp.mem_support_iff.1 hm
    have h1 : m ≤ N := hN ((Submodule.ne_bot_iff _).2 ⟨_, hg m, hm0⟩)
    have h2 : 0 ≤ m := by
      by_contra! h
      have := h0 m h
      have h3 := LinearMap.congr_fun (hri m) (g m)
      rw [act_weightFunctional_eq _ _ (hg m), if_pos rfl] at h3
      refine hm0 (h3.symm.trans ?_)
      exact (congrArg (Hom.toLinearMap (i m)) (Subsingleton.elim (α := U m) _ 0)).trans (map_zero _)
    refine (Finset.sum_eq_single ⟨m.toNat, by omega⟩ (fun j _ hj => if_neg fun h => hj ?_)
      fun h => absurd (Finset.mem_univ _) h).trans (if_pos ?_)
    · exact Fin.ext (by simp [h])
    · exact (Int.toNat_of_nonneg h2).symm
  refine ObjectProperty.hom_ext _ (hom_ext (LinearMap.ext fun x => Eq.trans ?_ (key x)))
  have h1 := (levelRepresentations ψ).ι.map_sum
    (fun j : Fin (N.toNat + 1) => (ObjectProperty.homMk (r j) : V ⟶ ⟨_, hU j⟩) ≫
      (ObjectProperty.homMk (i j) : (⟨_, hU j⟩ : (levelRepresentations ψ).FullSubcategory) ⟶ V))
    Finset.univ
  refine (LinearMap.congr_fun (congrArg Hom.toLinearMap h1) x).trans ?_
  rw [toLinearMap_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => LinearMap.congr_fun (hri j) x

/-- Maps of representations in one degree are zero or maps of representations. -/
theorem eq_zero_or_exists_ofBounded_map {p q : (boundedRepresentations ψ).FullSubcategory}
    (f : (ofBounded ψ).obj p ⟶ (ofBounded ψ).obj q) : f = 0 ∨ ∃ g, (ofBounded ψ).map g = f := by
  obtain ⟨⟨⟨v⟩, V⟩, hV⟩ := p
  obtain ⟨⟨⟨w⟩, W⟩, hW⟩ := q
  let g : corestrictObj (ofDegree k H v) V ⟶ corestrictObj (ofDegree k H w) W := f.hom
  rcases eq_or_ne v w with rfl | h
  · right
    let l : V →ₗ[k] W := Hom.toLinearMap (M := corestrictObj (ofDegree k H v) V)
      (N := corestrictObj (ofDegree k H v) W) g
    let g' : V ⟶ W := ofHom l (mem_homSubmodule_of_forall_act_comm _ fun φ => by
      have h : φ = (φ ∘ₗ (graphHom (BialgHom.id k H) 1).toCoalgHom.toLinearMap) ∘ₗ
          (ofDegree k H v).toLinearMap := LinearMap.ext fun a =>
        congrArg φ (graphHom_one_ofDegree (j := BialgHom.id k H) a).symm
      rw [h, ← act_corestrictObj _ _ V, ← act_corestrictObj _ _ W]
      exact act_comm _ g)
    let a : ((⟨v⟩, V) : Discrete ℕ × FDComod.{u, u} k H) ⟶ (⟨v⟩, W) := (𝟙 _, g')
    have h1 : (ofDegrees k H).map a = g := hom_ext rfl
    exact ⟨ObjectProperty.homMk a, ObjectProperty.hom_ext _ h1⟩
  · left
    have h1 := act_comm (weightFunctional (degreeCocharacter k H) v) g
    rw [act_corestrictObj, act_corestrictObj, weightFunctional_degreeCocharacter,
      weightFunctional_degreeCocharacter, if_pos rfl, if_neg (by simpa using h.symm), act_counit,
      act_zero] at h1
    exact ObjectProperty.hom_ext _ (hom_ext h1)

end Bounded

end MainEquivalence

end
