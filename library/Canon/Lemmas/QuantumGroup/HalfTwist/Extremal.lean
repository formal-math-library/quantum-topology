/-
Lusztig's operators along a reduced word on the tensor products with a highest weight vector.
-/
import Canon.Lemmas.FurtherNotions.QuantumWeylWords

/-!
# Extremal vectors in tensor products

Let `T_i = T''_{i,1}` be Lusztig's operators on the finite-dimensional modules of the quantum group
of a Cartan datum of finite type, `T_b` their product along a reduced word `b` and `v` a weight
vector that every `E_j` kills.

* `QuantumGroup.Uq.prod_lusztigT_smul`: the product `T_b` conjugates the quantum group as the
  product of the automorphisms `T''_{i,1}`.
* `QuantumGroup.Uq.E_smul_prod_lusztigT_apply`: `E_i T_b v = 0` if `[i] ++ b` is reduced.
* `QuantumGroup.Uq.prod_map_tmul_of_forall_E_smul`: `T_b (v ⊗ w) = T_b v ⊗ T_b w`, since
  `T_i (u ⊗ w) = T_i u ⊗ T_i w` if `E_i u = 0`.
-/

open scoped TensorProduct

open Finsupp FurtherNotions.QuantumWeylWords

namespace QuantumGroup.Uq

variable {I : Type*} [Fintype I] {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ} {M : Type*}
  [AddCommGroup M] [Module k M] [Module (Uq k q (RootDatum.rootLattice C)) M]
  [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) M]

/-- If every `E_j` kills a vector `v` of weight `λ`, the submodule that it generates has no vector
of weight `λ + β` for `β > 0`. -/
theorem eq_zero_of_mem_span_of_mem_weightSpace (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {x : I → ℤ} {v : M}
    (hv : v ∈ weightSpace q (RootDatum.rootLattice C) M (C.weight x))
    (hE : ∀ j, E k q (RootDatum.rootLattice C) j • v = 0) {β : I →₀ ℤ} (hβ : 0 ≤ β) (hβ0 : β ≠ 0)
    {z : M} (hz : z ∈ Submodule.span (Uq k q (RootDatum.rootLattice C)) {v})
    (hzβ : z ∈ weightSpace q (RootDatum.rootLattice C) M (C.weight x + C.latticeForm β)) :
    z = 0 := by
  classical
  set N := Submodule.span (Uq k q (RootDatum.rootLattice C)) {v}
  let v' : N := ⟨v, Submodule.mem_span_singleton_self v⟩
  have hspan : Submodule.span (Uq k q (RootDatum.rootLattice C)) {v'} = ⊤ := by
    refine eq_top_iff.mpr fun y _ => ?_
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp y.2
    exact Submodule.mem_span_singleton.mpr ⟨a, Subtype.ext ha⟩
  by_contra h0
  rw [latticeForm_eq_weight_toWeight, ← CartanDatum.weight_add] at hzβ
  have hz' := (mem_weightSpace_submodule N ⟨z, hz⟩).mpr hzβ
  obtain ⟨ν, hν⟩ := Uq.exists_of_weightSpace_ne_bot hq
    ((mem_weightSpace_submodule N v').mpr hv) (fun j => Subtype.ext (hE j)) hspan fun h => by
      rw [h, Submodule.mem_bot] at hz'
      exact h0 (congrArg Subtype.val hz')
  have h1 : C.toWeight (⇑β + fun i => (ν.count i : ℤ)) = C.toWeight 0 := by
    rw [C.toWeight_zero, C.toWeight_add]
    linear_combination hν
  have h2 := hC.toWeight_injective h1
  refine hβ0 (Finsupp.ext fun i => ?_)
  have h3 := congrFun h2 i
  have h4 := Finsupp.le_def.mp hβ i
  simp only [Pi.add_apply, Pi.zero_apply, Finsupp.coe_zero] at h3 h4 ⊢
  omega

variable [FiniteDimensional k M]

/-- The product `T_(i_1) ⋯ T_(i_r)` of the operators `T''_{i,1}` along a word conjugates the quantum
group as the product of the automorphisms `T''_{i,1}`. -/
theorem prod_lusztigT_smul [DecidableEq I] (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤) (w : List I)
    (x : Uq k q (RootDatum.rootLattice C)) (v : M) :
    (w.map (lusztigT q (RootDatum.rootLattice C) M)).prod (x • v) =
      braidWord k q hC hq w x • (w.map (lusztigT q (RootDatum.rootLattice C) M)).prod v := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    obtain ⟨P, hP⟩ := exists_isSl2WeightModule (C := C) (M := M) hq hsup i
    have h := LinearMap.congr_fun (braidElt_mul_map_eq_map_braid (ρ := Algebra.lsmul k k M) hC hq i
      (P := fun _ => P) hP (braidWord k q hC hq w x))
        ((w.map (lusztigT q (RootDatum.rootLattice C) M)).prod v)
    rw [← lusztigT_eq_braidElt hq hsup i hP] at h
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, braidWord_cons]
    exact h

/-- `T_w` maps the vectors of the weight `x` to vectors of the weight `w x`. -/
theorem prod_lusztigT_mem_weightSpace (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤) (w : List I) {x : I → ℤ}
    {v : M} (hv : v ∈ weightSpace q (RootDatum.rootLattice C) M (C.weight x)) :
    (w.map (lusztigT q (RootDatum.rootLattice C) M)).prod v ∈
      weightSpace q (RootDatum.rootLattice C) M (C.weight (C.weightWord w x)) := by
  classical
  intro ν
  have h := prod_lusztigT_smul hC hq hsup w (K k q _ (C.wordProd w.reverse ν)) v
  rw [braidWord_K, C.wordProd_apply_reverse, hv, map_smul, ← C.weight_weightWord] at h
  exact h.symm

omit [Fintype I] in
/-- The products of the operators `T''_{i,1}` are injective. -/
theorem prod_lusztigT_injective (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤) (w : List I) :
    Function.Injective (w.map (lusztigT q (RootDatum.rootLattice C) M)).prod := by
  refine ((Module.End.isUnit_iff _).mp (List.prod_isUnit fun T hT => ?_)).1
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hT
  obtain ⟨P, hP⟩ := exists_isSl2WeightModule (C := C) (M := M) hq hsup i
  exact lusztigT_eq_braidElt hq hsup i hP ▸ hP.isUnit_braidElt

/-- **Extremal vectors.** If `[i, i_1, …, i_r]` is a reduced word and every `E_j` kills the weight
vector `v`, then `E_i` kills the vector `T_(i_1) ⋯ T_(i_r) v`. -/
theorem E_smul_prod_lusztigT_apply (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤) {x : I → ℤ} {v : M}
    (hv : v ∈ weightSpace q (RootDatum.rootLattice C) M (C.weight x))
    (hE : ∀ j, E k q (RootDatum.rootLattice C) j • v = 0) {i : I} {u : List I}
    (hu : C.IsReducedWord (i :: u)) :
    E k q (RootDatum.rootLattice C) i •
      (u.map (lusztigT q (RootDatum.rootLattice C) M)).prod v = 0 := by
  classical
  obtain ⟨a, ha⟩ := (braidWord k q hC hq u).surjective (E k q (RootDatum.rootLattice C) i)
  rw [← ha, ← prod_lusztigT_smul hC hq hsup]
  have hr := CartanDatum.IsReducedWord.reverse C hu
  rw [List.reverse_cons] at hr
  rw [eq_zero_of_mem_span_of_mem_weightSpace hC hq hv hE
    (CartanDatum.IsReducedWord.wordProd_single_nonneg_of_append C (b := []) hr)
    (C.wordProd_single_ne_zero _ _) (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self v))
    fun ν => prod_lusztigT_injective hq hsup u ?_, map_zero]
  have h := E_smul_mem_weightSpace (prod_lusztigT_mem_weightSpace hC hq hsup u hv) i
    (C.wordProd u ν)
  rw [prod_lusztigT_smul hC hq hsup, braidWord_K, LinearMap.map_smul,
    prod_lusztigT_smul hC hq hsup, ha, h, pairing_eq_latticeForm, AddMonoidHom.add_apply,
    AddMonoidHom.add_apply, C.weight_weightWord, C.wordProd_reverse_apply,
    ← C.latticeForm_wordProd u (C.wordProd u.reverse _) ν, C.wordProd_apply_reverse]

variable {W : Type*} [AddCommGroup W] [Module k W]

/-- Let the operators `S_i` on `M ⊗ W` and `T_i` on `W` satisfy `S_i (u ⊗ w) = T_i u ⊗ T_i w` for
the weight vectors `u` that `E_i` kills.  Then their products along a reduced word satisfy
`S_b (v ⊗ w) = T_b v ⊗ T_b w` for the weight vectors `v` that every `E_j` kills. -/
theorem prod_map_tmul_of_forall_E_smul (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hsup : ⨆ wt, weightSpace q (RootDatum.rootLattice C) M wt = ⊤)
    {S : I → Module.End k (M ⊗[k] W)} {T : I → Module.End k W}
    (h : ∀ i x, ∀ u ∈ weightSpace q (RootDatum.rootLattice C) M (C.weight x), ∀ w,
      E k q (RootDatum.rootLattice C) i • u = 0 →
        S i (u ⊗ₜ w) = lusztigT q (RootDatum.rootLattice C) M i u ⊗ₜ T i w) {x : I → ℤ} {v : M}
    (hv : v ∈ weightSpace q (RootDatum.rootLattice C) M (C.weight x))
    (hE : ∀ j, E k q (RootDatum.rootLattice C) j • v = 0) {b : List I} (hb : C.IsReducedWord b)
    (w : W) :
    (b.map S).prod (v ⊗ₜ w) =
      (b.map (lusztigT q (RootDatum.rootLattice C) M)).prod v ⊗ₜ (b.map T).prod w := by
  induction b with
  | nil => rfl
  | cons i b ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply,
      ih (CartanDatum.IsReducedWord.of_append_right (u := [i]) C hb),
      h i _ _ (prod_lusztigT_mem_weightSpace hC hq hsup b hv) _
        (E_smul_prod_lusztigT_apply hC hq hsup hv hE hb)]
    rfl

end QuantumGroup.Uq
