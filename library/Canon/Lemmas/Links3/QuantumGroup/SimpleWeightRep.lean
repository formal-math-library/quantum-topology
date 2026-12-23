/-
Simple weight representations of a quantum group.
-/
import Canon.Lemmas.Links3.QuantumGroup.WeightRepExample
import Canon.Published3.QuantumGroup.SubWeightRep
import Canon.Published3.QuantumGroup.WeightRepTensor
import Mathlib.CategoryTheory.Simple

/-!
# Simple weight representations

A weight representation is a simple object of the category of weight representations exactly when
it is not zero and has no subrepresentations but zero and itself.

* `WeightRep.kerSub f`, `WeightRep.rangeSub f`: the kernel and the image of a morphism.
* `WeightRep.simple_iff`: the characterisation of simple weight representations.
* `WeightRep.simple_vectorRep`: the vector representation of quantum `sl₂` is simple.
-/

universe u

open CategoryTheory

namespace Published3.QuantumGroup.WeightRep

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ} {M N : WeightRep D k q}

/-- The kernel of a morphism of weight representations. -/
def kerSub (f : M ⟶ N) : M.Subrepresentation where
  toSubmodule := LinearMap.ker f.1
  le_iSup v hv := by
    obtain ⟨c, hc, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp M.weight v).1
      (M.iSup_weight ▸ Submodule.mem_top)
    have h0 : ∑ x ∈ c.support, f.1 (c x) = 0 := by
      rw [← map_sum]
      exact hv
    refine Submodule.sum_mem _ fun x hx => Submodule.mem_iSup_of_mem x ⟨?_, hc x⟩
    exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 N.iSupIndep_weight c.support _
      (fun y _ => f.2.2.2 y _ (hc y)) h0 x hx
  E_mem i v hv := by
    rw [LinearMap.mem_ker] at hv ⊢
    have h1 := LinearMap.congr_fun (f.2.1 i) v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hv, map_zero] at h1
    exact h1
  F_mem i v hv := by
    rw [LinearMap.mem_ker] at hv ⊢
    have h1 := LinearMap.congr_fun (f.2.2.1 i) v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hv, map_zero] at h1
    exact h1

/-- The image of a morphism of weight representations. -/
def rangeSub (f : M ⟶ N) : N.Subrepresentation where
  toSubmodule := LinearMap.range f.1
  le_iSup := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨c, hc, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp M.weight v).1
      (M.iSup_weight ▸ Submodule.mem_top)
    rw [Finsupp.sum, map_sum]
    exact Submodule.sum_mem _ fun x _ =>
      Submodule.mem_iSup_of_mem x ⟨⟨_, rfl⟩, f.2.2.2 x _ (hc x)⟩
  E_mem i := by
    rintro _ ⟨v, rfl⟩
    exact ⟨M.E i v, LinearMap.congr_fun (f.2.1 i) v⟩
  F_mem i := by
    rintro _ ⟨v, rfl⟩
    exact ⟨M.F i v, LinearMap.congr_fun (f.2.2.1 i) v⟩

/-- The monomorphisms of weight representations are the injective morphisms. -/
theorem mono_iff (f : M ⟶ N) : Mono f ↔ Function.Injective f.1 := by
  refine ⟨fun hf => ?_, fun hf => ⟨fun g g' hg => hom_ext (LinearMap.ext fun v => hf ?_)⟩⟩
  · have h0 : (kerSub f).incl = 0 := by
      rw [← cancel_mono f, Limits.zero_comp]
      exact hom_ext (LinearMap.ext fun v => v.2)
    refine (injective_iff_map_eq_zero f.1).2 fun v hv => ?_
    exact LinearMap.congr_fun (congrArg Subtype.val h0) ⟨v, hv⟩
  · exact LinearMap.congr_fun (congrArg Subtype.val hg) v

/-- A vector that an injective morphism sends to a vector of weight `x` has weight `x`. -/
theorem mem_weight_of_injective {f : M ⟶ N} (hf : Function.Injective f.1) {x : X} {v : M.V}
    (hv : f.1 v ∈ N.weight x) : v ∈ M.weight x := by
  classical
  obtain ⟨c, hc, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp M.weight v).1
    (M.iSup_weight ▸ Submodule.mem_top)
  have h1 := (iSupIndep_iff_finsetSum_eq_imp_eq _).1 N.iSupIndep_weight (insert x c.support)
    (fun y => f.1 (c y)) (fun y => if y = x then f.1 (c.sum fun _ z => z) else 0)
    (fun y _ => ⟨f.2.2.2 y _ (hc y), by
      by_cases hy : y = x
      · rw [if_pos hy, hy]
        exact hv
      · rw [if_neg hy]
        exact zero_mem _⟩) <| by
      rw [Finset.sum_ite_eq' _ x, if_pos (Finset.mem_insert_self x _), ← map_sum]
      exact congrArg f.1 (Finsupp.sum_of_support_subset c (Finset.subset_insert x _)
        (fun _ z => z) fun _ _ => rfl).symm
  have h2 := hf ((h1 x (Finset.mem_insert_self x _)).trans (if_pos rfl))
  exact h2 ▸ hc x

/-- The isomorphisms of weight representations are the bijective morphisms. -/
theorem isIso_iff (f : M ⟶ N) : IsIso f ↔ Function.Bijective f.1 := by
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · refine Function.bijective_iff_has_inverse.2 ⟨(inv f).1, fun v => ?_, fun w => ?_⟩
    · exact LinearMap.congr_fun (congrArg Subtype.val (IsIso.hom_inv_id f)) v
    · exact LinearMap.congr_fun (congrArg Subtype.val (IsIso.inv_hom_id f)) w
  · exact (isoOfLinearEquiv (M := M) (N := N) (LinearEquiv.ofBijective f.1 hf) f.2.1 f.2.2.1
      f.2.2.2 fun x w hw => mem_weight_of_injective hf.1 <| by
        rwa [← LinearEquiv.ofBijective_apply f.1 (hf := hf),
          LinearEquiv.apply_symm_apply]).isIso_hom

/-- A weight representation is simple exactly when it is not zero and has no subrepresentations but
zero and itself. -/
theorem simple_iff : Simple M ↔ Nontrivial M.V ∧
    ∀ N : M.Subrepresentation, N.toSubmodule = ⊥ ∨ N.toSubmodule = ⊤ := by
  refine ⟨fun hM => ⟨?_, fun N => ?_⟩, fun hM => ⟨fun {Y} f hf => ?_⟩⟩
  · by_contra h1
    rw [not_nontrivial_iff_subsingleton] at h1
    exact id_nonzero M (hom_ext (LinearMap.ext fun v => Subsingleton.elim _ _))
  · have hi : Mono N.incl := (mono_iff _).2 Subtype.val_injective
    by_cases h0 : N.incl = 0
    · refine Or.inl ((Submodule.eq_bot_iff _).2 fun v hv => ?_)
      exact LinearMap.congr_fun (congrArg Subtype.val h0) ⟨v, hv⟩
    · have h1 := ((isIso_iff N.incl).1 (isIso_of_mono_of_nonzero h0)).2
      refine Or.inr (Submodule.eq_top_iff'.2 fun v => ?_)
      obtain ⟨w, rfl⟩ := h1 v
      exact w.2
  · rw [isIso_iff]
    refine ⟨fun h1 h0 => ?_, fun h0 => ⟨(mono_iff f).1 hf, LinearMap.range_eq_top.1 ?_⟩⟩
    · have := hM.1
      obtain ⟨v, hv⟩ := exists_ne (0 : M.V)
      obtain ⟨w, rfl⟩ := h1.2 v
      exact hv (LinearMap.congr_fun (congrArg Subtype.val h0) w)
    · refine (hM.2 (rangeSub f)).resolve_left fun h1 => h0 (hom_ext ?_)
      exact LinearMap.range_eq_bot.1 h1

/-- The vector representation of quantum `sl₂` over a field is simple. -/
theorem simple_vectorRep (k : Type u) [Field k] (q : kˣ) : Simple (vectorRep k q) := by
  refine simple_iff.2 ⟨inferInstanceAs (Nontrivial (Fin 2 → k)), fun N => ?_⟩
  refine or_iff_not_imp_left.2 fun hN => Submodule.eq_top_iff'.2 fun (u : Fin 2 → k) => ?_
  have he : ∀ a b : Fin 2 → k, a ∈ N.toSubmodule → b 0 = a 0 → b 1 = a 1 → b ∈ N.toSubmodule :=
    fun a b ha h0 h1 => (funext (Fin.forall_fin_two.2 ⟨h0, h1⟩) : b = a) ▸ ha
  obtain ⟨(w : Fin 2 → k), hw, hw0⟩ := N.toSubmodule.exists_mem_ne_zero_of_ne_bot hN
  have h0 : (![1, 0] : Fin 2 → k) ∈ N.toSubmodule := by
    by_cases h1 : w 1 = 0
    · have h2 : w 0 ≠ 0 := fun h2 => hw0 (funext (Fin.forall_fin_two.2 ⟨h2, h1⟩))
      refine he _ _ (N.toSubmodule.smul_mem (w 0)⁻¹ hw) (inv_mul_cancel₀ h2).symm ?_
      exact (mul_eq_zero_of_right _ h1).symm
    · refine he _ _ (N.toSubmodule.smul_mem (w 1)⁻¹ (N.E_mem () w hw)) ?_ ?_
      · exact ((congrArg ((w 1)⁻¹ * ·) (congrFun (vectorRep_E k q () w) 0)).trans
          (inv_mul_cancel₀ h1)).symm
      · exact ((congrArg ((w 1)⁻¹ * ·) (congrFun (vectorRep_E k q () w) 1)).trans
          (mul_zero _)).symm
  have h1 : (![0, 1] : Fin 2 → k) ∈ N.toSubmodule :=
    he _ _ (N.F_mem () _ h0) (congrFun (vectorRep_F k q () ![1, 0]) 0).symm
      (congrFun (vectorRep_F k q () ![1, 0]) 1).symm
  refine he _ _ (N.toSubmodule.add_mem (N.toSubmodule.smul_mem (u 0) h0)
    (N.toSubmodule.smul_mem (u 1) h1)) ?_ ?_
  · change u 0 = u 0 * 1 + u 1 * 0
    rw [mul_one, mul_zero, add_zero]
  · change u 1 = u 0 * 0 + u 1 * 1
    rw [mul_one, mul_zero, zero_add]

end Published3.QuantumGroup.WeightRep
