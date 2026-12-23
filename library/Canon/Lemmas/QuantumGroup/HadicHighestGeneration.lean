/-
Generation of the weight representations of the h-adic quantum group by highest weight vectors.
-/
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Nakayama
import Canon.Lemmas.Lie.WeightTriples
import Canon.Lemmas.QuantumGroup.HadicRankOne

/-!
# Generation by highest weight vectors

Every weight representation of finite rank of the h-adic quantum group of a symmetrizable Cartan
matrix is spanned by the vectors `F_{j₁} ⋯ F_{jₙ} v` with `v` a weight vector killed by all the
`E i`, whatever the type of the matrix.

Modulo `ħ` the representation is a finite family of `sl₂`-triples with finitely many weights,
which is completely reducible (`WeightTriples.exists_eq_of_mem`). Applied to the lattice
`ħ ^ k S + ∑ F_w y`, where `S` is the span of the strings from highest weight vectors and `y` a
vector of weight `l` with `E i y` divisible by `ħ ^ k`, this shows that the family `(E i x)` of
every `x` of weight `l` comes from a vector of `S`, by Nakayama's lemma.

## Main results

* `QuantumGroup.HadicWeightRep.highestSpan_eq_top`: generation by highest weight vectors.
-/

open PowerSeries Pointwise

noncomputable section

namespace QuantumGroup

namespace HadicWeightRep

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)] (M : HadicWeightRep Λ B α)

variable (B α) in
/-- The linear form `l ↦ 2 (l, α_i) / (α_i, α_i)`. -/
def corootForm (i : ι) : Module.Dual ℂ (Module.Dual ℂ 𝔥) :=
  (2 / B (α i) (α i)) • B (α i)

omit [DecidableEq ι] in
include Λ in
omit [Fact (∀ i, α i ∈ Λ)] in
theorem corootForm_apply (i : ι) (l : Module.Dual ℂ 𝔥) :
    corootForm B α i l = 2 * pairing B l (α i) / B (α i) (α i) := by
  have hs : B (α i) l = B l (α i) := (IsCartanForm.isSymm (α := α)).eq _ _
  simp only [corootForm, LinearMap.smul_apply, smul_eq_mul, pairing, hs]
  ring

omit [DecidableEq ι] in
include Λ in
theorem corootForm_root (i : ι) : corootForm B α i (α i) = 2 := by
  rw [corootForm_apply (Λ := Λ), pairing_self, mul_div_assoc,
    div_self (IsCartanForm.root_self_ne_zero (B := B) i), mul_one]

/-- At a weight of a representation the number `2 (l, α_i) / (α_i, α_i)` is an integer `z`, and
`l - z α_i` is a weight too. -/
theorem exists_int_reflect (i : ι) {l : Module.Dual ℂ 𝔥} (hl : weightSpace M.H l ≠ ⊥) :
    ∃ z : ℤ, corootForm B α i l = z ∧ weightSpace M.H (l - (z : ℂ) • α i) ≠ ⊥ := by
  obtain ⟨u, ⟨v, k, hv, hE, rfl⟩, hne⟩ : ∃ u, u ∈ {u | ∃ (v : M.M) (k : ℕ),
      v ∈ weightSpace M.H (l + k • α i) ∧ M.E i v = 0 ∧ u = (M.F i ^ k) v} ∧ u ≠ 0 := by
    by_contra hc
    push Not at hc
    refine hl (eq_bot_iff.mpr fun x hx => ?_)
    have h := mem_stringSpan M i hx
    rwa [stringSpan, Submodule.span_eq_bot.mpr hc] at h
  have hv0 : v ≠ 0 := fun h => hne (by simp [h])
  obtain ⟨n, hn, hFn, hkill⟩ := exists_natCast_of_F_E M i hv (by rw [hE, map_zero]) hv0
  have hkn : k ≤ n := by
    by_contra hc
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt (Nat.lt_of_not_le hc))
    exact hne (by rw [add_comm, pow_add, Module.End.mul_apply, hkill, map_zero])
  refine ⟨(n : ℤ) - 2 * k, ?_, fun hbot => ?_⟩
  · have h1 : corootForm B α i (l + k • α i) = n := by
      rw [corootForm_apply (Λ := Λ), hn,
        mul_div_assoc, div_self (IsCartanForm.root_self_ne_zero (B := B) i), mul_one]
    rw [map_add, map_nsmul, corootForm_root (Λ := Λ), nsmul_eq_mul] at h1
    push_cast
    linear_combination h1
  · have hw := pow_F_mem_weightSpace M i hv (n - k)
    rw [show l + k • α i - (n - k) • α i = l - (((n : ℤ) - 2 * k : ℤ) : ℂ) • α i by
      push_cast
      rw [← Nat.cast_smul_eq_nsmul ℂ k, ← Nat.cast_smul_eq_nsmul ℂ (n - k), Nat.cast_sub hkn]
      module, hbot, Submodule.mem_bot] at hw
    refine hFn ?_
    rw [← Nat.add_sub_cancel' hkn, pow_add, Module.End.mul_apply, hw, map_zero]

/-- On a vector of weight `l` with `2 (l, α_i) / (α_i, α_i) = z` the commutator of `E i` and
`F i` is the quantum integer `[z]_{q_i}`. -/
theorem E_F_sub_F_E_apply (i : ι) {l : Module.Dual ℂ 𝔥} {x : M.M} (hx : x ∈ weightSpace M.H l)
    {z : ℤ} (hz : corootForm B α i l = z) :
    M.E i (M.F i x) - M.F i (M.E i x) = qInt (hadicPow (B (α i) (α i) / 2)) z • x := by
  refine smul_right_injective M.M (qDiff_ne_zero (Λ := Λ) (B := B) (α := α) i) ?_
  change qDiff B α i • _ = qDiff B α i • _
  rw [smul_smul, smul_sub]
  have hd := IsCartanForm.root_self_ne_zero (B := B) (α := α) i
  have hp : pairing B l (α i) = z * (B (α i) (α i) / 2) := by
    rw [corootForm_apply (Λ := Λ) (α := α), div_eq_iff hd] at hz
    linear_combination hz / 2
  have h : qDiff B α i * qInt (hadicPow (B (α i) (α i) / 2)) z = cartanScalar B α i l := by
    rw [qDiff, hadicPow_neg, sub_inv_mul_qInt, ← hadicPow_int_mul, ← hadicPow_int_mul, cartanScalar,
      hp, Int.cast_neg, neg_mul]
  rw [h]
  simp only [qDiff]
  rw [smul_E_F_apply M i hx, add_sub_cancel_left]

/-- `E i` and `F j` commute for `i ≠ j`. -/
theorem E_F_comm_apply {i j : ι} (hij : i ≠ j) (x : M.M) : M.E i (M.F j x) = M.F j (M.E i x) := by
  refine sub_eq_zero.mp (smul_right_injective M.M (qDiff_ne_zero (Λ := Λ) (B := B) (α := α) i) ?_)
  change qDiff B α i • _ = qDiff B α i • _
  have h := LinearMap.congr_fun (M.lie_E_F i j) x
  rw [if_neg hij] at h
  rw [smul_zero]
  exact h

/-- The values of a product of `F`s on a weight vector have the weight lowered by the roots. -/
theorem prod_F_mem_weightSpace (js : List ι)
    {l : Module.Dual ℂ 𝔥} {v : M.M} (hv : v ∈ weightSpace M.H l) :
    (js.map M.F).prod v ∈ weightSpace M.H (l - (js.map α).sum) := by
  induction js with
  | nil => simpa using hv
  | cons j js ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Module.End.mul_apply]
    rw [add_comm, ← sub_sub]
    exact F_mem_weightSpace M j ih

/-- The span of the vectors obtained by products of the `F i` from weight vectors killed by every
`E i`. -/
def highestSpan : Submodule ℂ⟦X⟧ M.M :=
  Submodule.span ℂ⟦X⟧ {u | ∃ (l : Module.Dual ℂ 𝔥) (v : M.M) (js : List ι),
    v ∈ weightSpace M.H l ∧ (∀ i, M.E i v = 0) ∧ u = (js.map M.F).prod v}

/-- For a weight vector `y` and a subspace containing all `E i y` and stable under the operators,
the span of the products of the `F i` applied to `y` is carried by the `E i` into the sum of the
two. -/
theorem E_prod_F_mem {l : Module.Dual ℂ 𝔥} {y : M.M} (hy : y ∈ weightSpace M.H l)
    (T : Submodule ℂ⟦X⟧ M.M) (hT : ∀ i, M.E i y ∈ T) (hF : ∀ i, ∀ v ∈ T, M.F i v ∈ T)
    (i : ι) (js : List ι) :
    M.E i ((js.map M.F).prod y) ∈
      T ⊔ Submodule.span ℂ⟦X⟧ (Set.range fun js : List ι => (js.map M.F).prod y) := by
  induction js generalizing i with
  | nil => exact Submodule.mem_sup_left (by simpa using hT i)
  | cons j js ih =>
    set P := T ⊔ Submodule.span ℂ⟦X⟧ (Set.range fun js : List ι => (js.map M.F).prod y)
    have hFP : ∀ x ∈ P, M.F j x ∈ P := by
      intro x hx
      obtain ⟨t, ht, n, hn, rfl⟩ := Submodule.mem_sup.mp hx
      rw [map_add]
      refine add_mem (Submodule.mem_sup_left (hF j t ht)) (Submodule.mem_sup_right ?_)
      clear hx
      induction hn using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨ks, rfl⟩ := hu
        exact Submodule.subset_span ⟨j :: ks, by simp⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
    set u := (js.map M.F).prod y with hu
    by_cases hij : i = j
    · subst hij
      by_cases hu0 : u = 0
      · rw [hu0, map_zero, map_zero]
        exact zero_mem _
      have hw := prod_F_mem_weightSpace M js hy
      obtain ⟨z, hz, -⟩ := exists_int_reflect M i
        (fun h => hu0 (by rw [← hu, h, Submodule.mem_bot] at hw; exact hw))
      rw [← sub_add_cancel (M.E i (M.F i u)) (M.F i (M.E i u)), E_F_sub_F_E_apply M i hw hz]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.mem_sup_right
        (Submodule.subset_span ⟨js, rfl⟩))) (hFP _ (ih i))
    · rw [E_F_comm_apply M hij]
      exact hFP _ (ih i)

theorem F_mem_highestSpan (i : ι) {x : M.M} (hx : x ∈ highestSpan M) :
    M.F i x ∈ highestSpan M := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨l, v, js, hv, hE, rfl⟩ := hu
    exact Submodule.subset_span ⟨l, v, i :: js, hv, hE, by simp⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

theorem E_mem_highestSpan (i : ι) {x : M.M} (hx : x ∈ highestSpan M) :
    M.E i x ∈ highestSpan M := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨l, v, js, hv, hE, rfl⟩ := hu
    refine (sup_le le_rfl ?_ : _ ≤ highestSpan M) (E_prod_F_mem M hv (highestSpan M)
      (fun j => by rw [hE j]; exact zero_mem _) (fun j v hv => F_mem_highestSpan M j hv) i js)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨ks, rfl⟩
    exact Submodule.subset_span ⟨l, v, ks, hv, hE, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- The component of weight `l`. -/
def weightProj (l : Module.Dual ℂ 𝔥) : Module.End ℂ⟦X⟧ M.M :=
  letI := Classical.decEq (Module.Dual ℂ 𝔥)
  weightExtend M fun m => if m = l then (weightSpace M.H m).subtype else 0

theorem weightProj_apply_same {l : Module.Dual ℂ 𝔥} {v : M.M} (hv : v ∈ weightSpace M.H l) :
    weightProj M l v = v := by
  rw [weightProj, weightExtend_apply M _ hv, if_pos rfl]
  rfl

theorem weightProj_apply_of_ne {l m : Module.Dual ℂ 𝔥} {v : M.M} (hv : v ∈ weightSpace M.H m)
    (h : m ≠ l) : weightProj M l v = 0 := by
  rw [weightProj, weightExtend_apply M _ hv, if_neg h, LinearMap.zero_apply]

theorem weightProj_mem (l : Module.Dual ℂ 𝔥) (x : M.M) :
    weightProj M l x ∈ weightSpace M.H l := by
  have hle : (⨆ m, weightSpace M.H m) ≤ (weightSpace M.H l).comap (weightProj M l) :=
    iSup_le fun m v hv => by
      rw [Submodule.mem_comap]
      by_cases h : m = l
      · subst h
        rwa [weightProj_apply_same M hv]
      · rw [weightProj_apply_of_ne M hv h]
        exact zero_mem _
  rw [M.iSup_weightSpace] at hle
  exact hle Submodule.mem_top

/-- A subspace spanned by weight vectors contains their components. -/
theorem weightProj_mem_of_span {S : Set M.M} (hS : ∀ u ∈ S, ∃ m, u ∈ weightSpace M.H m)
    (l : Module.Dual ℂ 𝔥) {x : M.M} (hx : x ∈ Submodule.span ℂ⟦X⟧ S) :
    weightProj M l x ∈ Submodule.span ℂ⟦X⟧ S := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨m, hm⟩ := hS u hu
    by_cases h : m = l
    · subst h
      rw [weightProj_apply_same M hm]
      exact Submodule.subset_span hu
    · rw [weightProj_apply_of_ne M hm h]
      exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

theorem weightProj_mem_highestSpan (l : Module.Dual ℂ 𝔥) {x : M.M} (hx : x ∈ highestSpan M) :
    weightProj M l x ∈ highestSpan M :=
  weightProj_mem_of_span M
    (by rintro _ ⟨_, _, js, hv, _, rfl⟩; exact ⟨_, prod_F_mem_weightSpace M js hv⟩) l hx

theorem E_weightProj (i : ι) (l : Module.Dual ℂ 𝔥) (x : M.M) :
    M.E i (weightProj M l x) = weightProj M (l + α i) (M.E i x) := by
  refine LinearMap.congr_fun (f := M.E i ∘ₗ weightProj M l)
    (g := weightProj M (l + α i) ∘ₗ M.E i)
    (ext_of_iSup_weightSpace M.iSup_weightSpace fun m v hv => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  by_cases h : m = l
  · subst h
    rw [weightProj_apply_same M hv, weightProj_apply_same M (E_mem_weightSpace M i hv)]
  · rw [weightProj_apply_of_ne M hv h, map_zero,
      weightProj_apply_of_ne M (E_mem_weightSpace M i hv) fun h' => h (add_right_cancel h')]

/-- The indices whose operators are not zero on a representation. -/
def active : Set ι := {i | M.E i ≠ 0 ∨ M.F i ≠ 0}

theorem finite_active : (active M).Finite := by
  classical
  let W := (finite_weights M).toFinset
  refine Set.Finite.of_finite_image (f := α) (Set.Finite.subset
    ((W ×ˢ W).image fun p => p.2 - p.1).finite_toSet ?_)
    (IsCartanForm.linearIndependent (B := B)).injective.injOn
  rintro _ ⟨i, hi, rfl⟩
  rw [Finset.mem_coe, Finset.mem_image]
  rcases hi with hi | hi
  · obtain ⟨l, v, hv, hne⟩ : ∃ l v, v ∈ weightSpace M.H l ∧ M.E i v ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hi (ext_of_iSup_weightSpace M.iSup_weightSpace fun l v hv => hc l v hv)
    refine ⟨(l, l + α i), Finset.mem_product.mpr ⟨?_, ?_⟩, add_sub_cancel_left _ _⟩ <;>
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Submodule.ne_bot_iff]
    · exact ⟨v, hv, fun h => hne (by simp [h])⟩
    · exact ⟨_, E_mem_weightSpace M i hv, hne⟩
  · obtain ⟨l, v, hv, hne⟩ : ∃ l v, v ∈ weightSpace M.H l ∧ M.F i v ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hi (ext_of_iSup_weightSpace M.iSup_weightSpace fun l v hv => hc l v hv)
    refine ⟨(l - α i, l), Finset.mem_product.mpr ⟨?_, ?_⟩, sub_sub_cancel _ _⟩ <;>
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Submodule.ne_bot_iff]
    · exact ⟨_, F_mem_weightSpace M i hv, hne⟩
    · exact ⟨v, hv, fun h => hne (by simp [h])⟩

theorem exists_corootForm_ne_zero {i : ι} (hi : i ∈ active M) :
    ∃ l, weightSpace M.H l ≠ ⊥ ∧ corootForm B α i l ≠ 0 := by
  by_contra hc
  push Not at hc
  have key : ∀ l, weightSpace M.H l ≠ ⊥ → weightSpace M.H (l + α i) ≠ ⊥ → False := fun l h1 h2 => by
    have h := hc _ h2
    rw [map_add, hc l h1, corootForm_root (Λ := Λ), zero_add] at h
    exact two_ne_zero h
  rcases hi with hi | hi <;> refine hi (ext_of_iSup_weightSpace M.iSup_weightSpace fun l v hv => ?_)
  · by_contra hne
    exact key l ((Submodule.ne_bot_iff _).mpr ⟨v, hv, fun h => hne (by simp [h])⟩)
      ((Submodule.ne_bot_iff _).mpr ⟨_, E_mem_weightSpace M i hv, hne⟩)
  · by_contra hne
    exact key (l - α i) ((Submodule.ne_bot_iff _).mpr ⟨_, F_mem_weightSpace M i hv, hne⟩)
      ((Submodule.ne_bot_iff _).mpr
        ⟨v, by rwa [sub_add_cancel], fun h => hne (by simp [h])⟩)

section Reduction

variable (P : Submodule ℂ⟦X⟧ M.M) (hPE : ∀ i, ∀ v ∈ P, M.E i v ∈ P)
  (hPF : ∀ i, ∀ v ∈ P, M.F i v ∈ P) (hPw : ∀ l, ∀ v ∈ P, weightProj M l v ∈ P)

include hPw in
theorem iSup_comap_weightSpace :
    ⨆ l, (weightSpace M.H l).comap P.subtype = (⊤ : Submodule ℂ⟦X⟧ P) := by
  classical
  rw [eq_top_iff]
  intro p _
  obtain ⟨s, hs, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp
    (M.iSup_weightSpace ▸ Submodule.mem_top : (p : M.M) ∈ ⨆ l, weightSpace M.H l)
  rw [Finsupp.sum] at hsum
  have hcomp : ∀ m, weightProj M m p = s m := by
    intro m
    rw [← hsum, map_sum, Finset.sum_eq_single m]
    · exact weightProj_apply_same M (hs m)
    · exact fun b _ hb => weightProj_apply_of_ne M (hs b) hb
    · intro hm
      rw [Finsupp.notMem_support_iff.mp hm, map_zero]
  have hp : p = ∑ m ∈ s.support, (⟨weightProj M m p, hPw m p p.2⟩ : P) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    simp only [hcomp]
    exact hsum.symm
  rw [hp]
  exact Submodule.sum_mem _ fun m _ => Submodule.mem_iSup_of_mem m (weightProj_mem M m p)

include hPE hPF hPw in
/-- Complete reducibility modulo `ħ`: in a stable lattice `P` with a stable subspace `T`, every
vector `y` of `P` with all `E i y` in `T` has, modulo `ħ P`, the same images under the `E i` as
some vector of `T`. -/
theorem exists_eq_mod {T : Submodule ℂ⟦X⟧ M.M}
    (hTE : ∀ i, ∀ v ∈ T, M.E i v ∈ T) (hTF : ∀ i, ∀ v ∈ T, M.F i v ∈ T) {y : M.M} (hy : y ∈ P)
    (hyT : ∀ i, M.E i y ∈ T) :
    ∃ t ∈ T, ∀ i ∈ active M, M.E i t - M.E i y ∈ (X : ℂ⟦X⟧) • P := by
  classical
  let _ : Module ℂ M.M := Module.compHom M.M (algebraMap ℂ ℂ⟦X⟧)
  have : IsScalarTower ℂ ℂ⟦X⟧ M.M := ⟨fun c r v => by
    rw [Algebra.smul_def, mul_smul]; rfl⟩
  let I : Submodule ℂ⟦X⟧ P := (X : ℂ⟦X⟧) • ⊤
  have hI : ∀ {v : P}, v ∈ I ↔ ∃ w : P, v = (X : ℂ⟦X⟧) • w := fun {v} => by
    rw [Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨fun ⟨w, _, h⟩ => ⟨w, h.symm⟩, fun ⟨w, h⟩ => ⟨w, Submodule.mem_top, h.symm⟩⟩
  let op (f : Module.End ℂ⟦X⟧ M.M) (hf : ∀ v ∈ P, f v ∈ P) : Module.End ℂ (P ⧸ I) :=
    (I.mapQ I (f.restrict hf) fun v hv => by
      obtain ⟨w, rfl⟩ := hI.mp hv
      exact hI.mpr ⟨f.restrict hf w, map_smul _ _ _⟩).restrictScalars ℂ
  let wt : Module.Dual ℂ 𝔥 → Submodule ℂ (P ⧸ I) := fun l =>
    (((weightSpace M.H l).comap P.subtype).map I.mkQ).restrictScalars ℂ
  have mkX : ∀ (r : ℂ⟦X⟧) (v : P), I.mkQ (r • v) = constantCoeff r • I.mkQ v := fun r v => by
    have h : r - C (constantCoeff r) ∈ Ideal.span {(X : ℂ⟦X⟧)} := by
      rw [Ideal.mem_span_singleton, X_dvd_iff]
      simp
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp h
    conv_lhs => rw [show r = C (constantCoeff r) + s * X by rw [hs]; ring]
    rw [add_smul, map_add, mul_comm s, mul_smul, show I.mkQ ((X : ℂ⟦X⟧) • s • v) = 0 from
        (Submodule.Quotient.mk_eq_zero I).mpr (hI.mpr ⟨_, rfl⟩), add_zero, map_smul]
    exact algebraMap_smul ℂ⟦X⟧ (constantCoeff r) (I.mkQ v)
  have hfin : Module.Finite ℂ (P ⧸ I) := by
    have : IsNoetherian ℂ⟦X⟧ M.M := isNoetherian_of_isNoetherianRing_of_finite ℂ⟦X⟧ M.M
    obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := ℂ⟦X⟧) (M := P)
    refine Module.Finite.of_fg_top ⟨Finset.univ.image fun j => I.mkQ (g j), eq_top_iff.mpr ?_⟩
    intro q _
    obtain ⟨p, rfl⟩ := I.mkQ_surjective q
    have hp : p ∈ Submodule.span ℂ⟦X⟧ (Set.range g) := hg ▸ Submodule.mem_top
    induction hp using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨j, rfl⟩ := hu
      exact Submodule.subset_span (by simp)
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem (ha trivial) (hb trivial)
    | smul r a _ ha => rw [mkX]; exact Submodule.smul_mem _ _ (ha trivial)
  let R := (finite_weights M).toFinset
  have hR : ∀ l, l ∈ R ↔ weightSpace M.H l ≠ ⊥ := fun l => by simp [R]
  have hne : ∀ l, wt l ≠ ⊥ → weightSpace M.H l ≠ ⊥ := fun l hl hbot => hl <| by
    rw [eq_bot_iff]
    rintro _ ⟨p, hp, rfl⟩
    have h0 : (p : M.M) = 0 := by simpa [hbot] using hp
    rw [show p = 0 from Subtype.ext h0, map_zero]
    exact zero_mem _
  have := (finite_active M).fintype
  let D : WeightTriples (active M) (Module.Dual ℂ 𝔥) (P ⧸ I) :=
    { wt := wt
      R := R
      α := fun i => α i.1
      χ := fun i => corootForm B α i.1
      e := fun i => op (M.E i.1) (hPE i.1)
      f := fun i => op (M.F i.1) (hPF i.1)
      iSup_wt := by
        rw [eq_top_iff]
        intro q _
        obtain ⟨p, rfl⟩ := I.mkQ_surjective q
        have hp : p ∈ ⨆ l, (weightSpace M.H l).comap P.subtype := by
          rw [iSup_comap_weightSpace M P hPw]; trivial
        induction hp using Submodule.iSup_induction' with
        | mem l v hv => exact Submodule.mem_iSup_of_mem l ⟨v, hv, rfl⟩
        | zero => rw [map_zero]; exact zero_mem _
        | add a b _ _ ha hb => rw [map_add]; exact add_mem (ha trivial) (hb trivial)
      indep := by
        rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
        intro s v hv hsum
        choose p hp hpv using hv
        intro l hl
        let p' : Module.Dual ℂ 𝔥 → P := fun m => if h : m ∈ s then p m h else 0
        have hp' : ∀ m ∈ s, (p' m : M.M) ∈ weightSpace M.H m := fun m hm => by
          simpa [p', hm] using hp m hm
        have h1 : ∑ m ∈ s, p' m ∈ I := (Submodule.Quotient.mk_eq_zero I).mp <| by
          change I.mkQ _ = 0
          rw [map_sum, ← hsum]
          exact Finset.sum_congr rfl fun m hm => by simp [p', hm, hpv]
        obtain ⟨w, hw⟩ := hI.mp h1
        have h2 : (p' l : M.M) = (X : ℂ⟦X⟧) • weightProj M l w := by
          have h3 := congrArg (fun u : P => weightProj M l u) hw
          simp only [AddSubmonoidClass.coe_finsetSum, map_sum, SetLike.val_smul, map_smul] at h3
          rwa [Finset.sum_eq_single l (fun b hb hbl => weightProj_apply_of_ne M (hp' b hb) hbl)
            (fun h => absurd hl h), weightProj_apply_same M (hp' l hl)] at h3
        rw [← hpv l hl]
        refine (Submodule.Quotient.mk_eq_zero I).mpr
          (hI.mpr ⟨⟨weightProj M l w, hPw l w w.2⟩, Subtype.ext ?_⟩)
        simpa [p', hl] using h2
      mem_R := fun l hl => (hR l).mpr (hne l hl)
      linearIndependent :=
        (IsCartanForm.linearIndependent (B := B)).comp _ Subtype.val_injective
      χ_root := fun i => corootForm_root (Λ := Λ) i.1
      real := fun i r hr => by
        obtain ⟨z, hz, -⟩ := exists_int_reflect M i.1 ((hR r).mp hr)
        simp [hz]
      reflect := fun i r hr => by
        obtain ⟨z, hz, hz'⟩ := exists_int_reflect M i.1 ((hR r).mp hr)
        rw [hz]
        exact (hR _).mpr hz'
      exists_χ_ne_zero := fun i => by
        obtain ⟨l, hl, hl'⟩ := exists_corootForm_ne_zero M i.2
        exact ⟨l, (hR l).mpr hl, hl'⟩
      e_mem := by
        rintro i l _ ⟨p, hp, rfl⟩
        exact ⟨⟨M.E i.1 p, hPE i.1 p p.2⟩, E_mem_weightSpace M i.1 hp, rfl⟩
      f_mem := by
        rintro i l _ ⟨p, hp, rfl⟩
        exact ⟨⟨M.F i.1 p, hPF i.1 p p.2⟩, F_mem_weightSpace M i.1 hp, rfl⟩
      comm_self := by
        rintro i l _ ⟨p, hp, rfl⟩
        by_cases hp0 : (p : M.M) = 0
        · rw [show p = 0 from Subtype.ext hp0]
          simp
        obtain ⟨z, hz, -⟩ := exists_int_reflect M i.1
          ((Submodule.ne_bot_iff (weightSpace M.H l)).mpr ⟨p, hp, hp0⟩)
        have h1 : constantCoeff (qInt (hadicPow (B (α i.1) (α i.1) / 2)) z) = (z : ℂ) := by
          rw [map_qInt]
          have hu : Units.map (constantCoeff : ℂ⟦X⟧ →+* ℂ).toMonoidHom
              (hadicPow (B (α i.1) (α i.1) / 2)) = 1 :=
            Units.ext (constantCoeff_coe_hadicPow _)
          exact (congrArg (fun u => qInt u z) hu).trans (qInt_one_unit z)
        rw [hz, ← h1, ← mkX]
        change I.mkQ _ - I.mkQ _ = _
        rw [← map_sub]
        congr 1
        exact Subtype.ext (E_F_sub_F_E_apply M i.1 hp hz)
      comm_ne := fun i j hij => LinearMap.ext fun q => by
        obtain ⟨p, rfl⟩ := I.mkQ_surjective q
        exact congrArg I.mkQ
          (Subtype.ext (E_F_comm_apply M (fun h => hij (Subtype.ext h)) p.1)) }
  obtain ⟨t, ht, htE⟩ := D.exists_eq_of_mem
    (((T.comap P.subtype).map I.mkQ).restrictScalars ℂ)
    (fun i => by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨⟨_, hPE i.1 p p.2⟩, hTE i.1 p hp, rfl⟩)
    (fun i => by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨⟨_, hPF i.1 p p.2⟩, hTF i.1 p hp, rfl⟩)
    (y := I.mkQ ⟨y, hy⟩) (fun i => ⟨⟨_, hPE i.1 y hy⟩, hyT i.1, rfl⟩)
  obtain ⟨p, hp, rfl⟩ := ht
  refine ⟨p, hp, fun i hi => ?_⟩
  have h1 : (⟨M.E i p, hPE i p p.2⟩ : P) - ⟨M.E i y, hPE i y hy⟩ ∈ I :=
    (Submodule.Quotient.eq I).mp (htE ⟨i, hi⟩)
  obtain ⟨w, hw⟩ := hI.mp h1
  rw [Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨w, w.2, (congrArg Subtype.val hw).symm⟩

end Reduction

/-- Every weight vector lies in the span of the strings from highest weight vectors, once those
of the weights raised by a simple root do. -/
theorem mem_highestSpan_of_higher {l : Module.Dual ℂ 𝔥}
    (h : ∀ i, weightSpace M.H (l + α i) ≤ highestSpan M)
    (hlow : ∀ (i : ι) (js : List ι), l - (js.map α).sum ≠ l + α i)
    {x : M.M} (hx : x ∈ weightSpace M.H l) : x ∈ highestSpan M := by
  classical
  have := (finite_active M).fintype
  have : IsNoetherian ℂ⟦X⟧ M.M := isNoetherian_of_isNoetherianRing_of_finite ℂ⟦X⟧ M.M
  let EE : M.M →ₗ[ℂ⟦X⟧] (active M → M.M) := LinearMap.pi fun i => M.E i.1
  let A : Submodule ℂ⟦X⟧ (active M → M.M) :=
    { carrier := {z | (∀ i, z i ∈ weightSpace M.H (l + α i.1)) ∧
        ∃ k : ℕ, ∃ y ∈ weightSpace M.H l, EE y = ((X : ℂ⟦X⟧) ^ k) • z}
      add_mem' := by
        rintro a b ⟨ha, k, y, hy, hk⟩ ⟨hb, k', y', hy', hk'⟩
        refine ⟨fun i => add_mem (ha i) (hb i), k + k',
          ((X : ℂ⟦X⟧) ^ k') • y + ((X : ℂ⟦X⟧) ^ k) • y',
          add_mem (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _ hy'), ?_⟩
        rw [map_add, map_smul, map_smul, hk, hk', smul_smul, smul_smul, smul_add, pow_add,
          mul_comm ((X : ℂ⟦X⟧) ^ k')]
      zero_mem' := ⟨fun _ => zero_mem _, 0, 0, zero_mem _, by rw [map_zero, smul_zero]⟩
      smul_mem' := by
        rintro r a ⟨ha, k, y, hy, hk⟩
        refine ⟨fun i => Submodule.smul_mem _ r (ha i), k, r • y, Submodule.smul_mem _ r hy, ?_⟩
        rw [map_smul, hk, smul_comm] }
  let Bs : Submodule ℂ⟦X⟧ (active M → M.M) := (highestSpan M ⊓ weightSpace M.H l).map EE
  have hBA : Bs ≤ A := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨fun i => E_mem_weightSpace M i.1 hs.2, 0, s, hs.2, by simp⟩
  have key : A ≤ Bs ⊔ Ideal.span {(X : ℂ⟦X⟧)} • A := by
    rintro z ⟨hz, k, y, hy, hk⟩
    let T := (highestSpan M).map (((X : ℂ⟦X⟧) ^ k) • LinearMap.id)
    let N := Submodule.span ℂ⟦X⟧ (Set.range fun js : List ι => (js.map M.F).prod y)
    have hTE : ∀ i, ∀ v ∈ T, M.E i v ∈ T := by
      rintro i _ ⟨s, hs, rfl⟩
      exact ⟨M.E i s, E_mem_highestSpan M i hs, by simp⟩
    have hTF : ∀ i, ∀ v ∈ T, M.F i v ∈ T := by
      rintro i _ ⟨s, hs, rfl⟩
      exact ⟨M.F i s, F_mem_highestSpan M i hs, by simp⟩
    have hyT : ∀ i, M.E i y ∈ T := by
      intro i
      by_cases hi : i ∈ active M
      · exact ⟨z ⟨i, hi⟩, h i (hz ⟨i, hi⟩), (congrFun hk ⟨i, hi⟩).symm⟩
      · have h0 : M.E i = 0 := by
          by_contra h0
          exact hi (Or.inl h0)
        rw [h0, LinearMap.zero_apply]
        exact zero_mem _
    have hNE : ∀ i, ∀ v ∈ N, M.E i v ∈ T ⊔ N := by
      intro i v hv
      induction hv using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨js, rfl⟩ := hu
        exact E_prod_F_mem M hy T hyT hTF i js
      | zero => rw [map_zero]; exact zero_mem _
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
    have hNF : ∀ i, ∀ v ∈ N, M.F i v ∈ N := by
      intro i v hv
      induction hv using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨js, rfl⟩ := hu
        exact Submodule.subset_span ⟨i :: js, by simp⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
    have hTw : ∀ m, ∀ v ∈ T, weightProj M m v ∈ T := by
      rintro m _ ⟨s, hs, rfl⟩
      exact ⟨weightProj M m s, weightProj_mem_highestSpan M m hs, by simp⟩
    have hNw : ∀ m, ∀ v ∈ N, weightProj M m v ∈ N := fun m v hv =>
      weightProj_mem_of_span M (by rintro _ ⟨js, rfl⟩; exact ⟨_, prod_F_mem_weightSpace M js hy⟩)
        m hv
    obtain ⟨t, ht, htE⟩ := exists_eq_mod M (T ⊔ N)
      (fun i v hv => by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
        rw [map_add]
        exact add_mem (Submodule.mem_sup_left (hTE i a ha)) (hNE i b hb))
      (fun i v hv => by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
        rw [map_add]
        exact add_mem (Submodule.mem_sup_left (hTF i a ha)) (Submodule.mem_sup_right (hNF i b hb)))
      (fun m v hv => by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
        rw [map_add]
        exact add_mem (Submodule.mem_sup_left (hTw m a ha)) (Submodule.mem_sup_right (hNw m b hb)))
      hTE hTF
      (Submodule.mem_sup_right (Submodule.subset_span ⟨[], by simp⟩)) hyT
    obtain ⟨s, hs, rfl⟩ := ht
    let s₀ := weightProj M l s
    have hw : ∀ i : active M, ∃ w ∈ weightSpace M.H (l + α i.1),
        z i - M.E i.1 s₀ = (X : ℂ⟦X⟧) • w := by
      intro i
      obtain ⟨p, hp, hpe⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (htE i.1 i.2)
      obtain ⟨a, ⟨s', hs', rfl⟩, b, hb, rfl⟩ := Submodule.mem_sup.mp hp
      have hb0 : weightProj M (l + α i.1) b = 0 := by
        clear hp hpe
        induction hb using Submodule.span_induction with
        | mem u hu =>
          obtain ⟨js, rfl⟩ := hu
          exact weightProj_apply_of_ne M (prod_F_mem_weightSpace M js hy) (hlow i.1 js)
        | zero => exact map_zero _
        | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
        | smul r a _ ha => rw [map_smul, ha, smul_zero]
      refine ⟨-weightProj M (l + α i.1) s', neg_mem (weightProj_mem M _ _), ?_⟩
      have h3 := congrArg (weightProj M (l + α i.1)) hpe
      rw [show M.E i.1 y = ((X : ℂ⟦X⟧) ^ k) • z i from congrFun hk i] at h3
      simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, map_sub, map_add, hb0,
        add_zero, weightProj_apply_same M (hz i), ← E_weightProj] at h3
      rw [smul_comm (X : ℂ⟦X⟧), ← smul_sub] at h3
      rw [smul_neg, smul_right_injective M.M (pow_ne_zero k X_ne_zero) h3, neg_sub]
    choose w hwm hwe using hw
    have hz' : z = EE s₀ + (X : ℂ⟦X⟧) • w := funext fun i => by
      simp only [Pi.add_apply, Pi.smul_apply, EE, LinearMap.pi_apply, ← hwe i, add_sub_cancel]
    rw [hz']
    refine Submodule.add_mem_sup
      ⟨s₀, ⟨weightProj_mem_highestSpan M l hs, weightProj_mem M l s⟩, rfl⟩
      (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self X) ⟨hwm, k + 1,
        y - ((X : ℂ⟦X⟧) ^ k) • s₀, sub_mem hy (Submodule.smul_mem _ _ (weightProj_mem M l s)), ?_⟩)
    rw [map_sub, map_smul, hk, hz', ← smul_sub, add_sub_cancel_left, smul_smul, ← pow_succ]
  have hle : A ≤ Bs := Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian A)
    (show Ideal.span {(X : ℂ⟦X⟧)} ≤ Ideal.jacobson ⊥ from (Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.mem_jacobson_bot.mpr fun r => by simp [isUnit_iff_constantCoeff])) key
  obtain ⟨s, hs, hsx⟩ := hle (⟨fun i => E_mem_weightSpace M i.1 hx, 0, x, hx, by simp⟩ : EE x ∈ A)
  have hkill : ∀ i, M.E i (x - s) = 0 := by
    intro i
    by_cases hi : i ∈ active M
    · rw [map_sub, sub_eq_zero]
      exact (congrFun hsx ⟨i, hi⟩).symm
    · have h0 : M.E i = 0 := by
        by_contra h0
        exact hi (Or.inl h0)
      rw [h0, LinearMap.zero_apply]
  have hxs : x - s ∈ highestSpan M :=
    Submodule.subset_span ⟨l, x - s, [], sub_mem hx hs.2, hkill, by simp⟩
  simpa using add_mem hxs hs.1

/-- **Generation by highest weight vectors**: every weight representation of finite rank is
spanned by the products of the `F i` applied to weight vectors killed by all the `E i`. -/
theorem highestSpan_eq_top : highestSpan M = ⊤ := by
  classical
  have hli := IsCartanForm.linearIndependent (B := B) (α := α)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ (Module.Dual ℂ 𝔥), ∀ i, φ (α i) = 1 := by
    obtain ⟨φ, hφ⟩ := LinearMap.exists_extend
      ((Finsupp.linearCombination ℂ fun _ : ι => (1 : ℂ)) ∘ₗ hli.repr)
    refine ⟨φ, fun i => ?_⟩
    have h := LinearMap.congr_fun hφ ⟨α i, Submodule.subset_span ⟨i, rfl⟩⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hli.repr_eq_single i _ rfl,
      Finsupp.linearCombination_single, one_smul] at h
    simpa using h
  let W := (finite_weights M).toFinset
  suffices h : ∀ (n : ℕ) (l : Module.Dual ℂ 𝔥),
      (W.filter fun m => (φ l).re < (φ m).re).card < n → weightSpace M.H l ≤ highestSpan M by
    rw [eq_top_iff, ← M.iSup_weightSpace]
    exact iSup_le fun l => h _ l (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun l hl => absurd hl (Nat.not_lt_zero _)
  | succ n ih =>
    intro l hl x hx
    refine mem_highestSpan_of_higher M (fun i => ?_) (fun i js he => ?_) hx
    · by_cases hi : weightSpace M.H (l + α i) = ⊥
      · rw [hi]
        exact bot_le
      refine ih _ (lt_of_lt_of_le (Finset.card_lt_card ?_) (Nat.lt_succ_iff.mp hl))
      refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨l + α i, ?_, ?_⟩
      · intro m hm
        simp only [Finset.mem_filter, map_add, hφ, Complex.add_re, Complex.one_re] at hm ⊢
        exact ⟨hm.1, by linarith [hm.2]⟩
      · simp [W, hi, hφ]
      · simp
    · have h1 := congrArg (fun m => (φ m).re) he
      have h2 : φ (js.map α).sum = (js.length : ℂ) := by
        clear he h1
        induction js with
        | nil => simp
        | cons j js ih => simp [hφ, ih, add_comm]
      simp only [map_sub, map_add, h2, hφ, Complex.sub_re, Complex.add_re, Complex.one_re,
        Complex.natCast_re] at h1
      linarith [(Nat.cast_nonneg js.length : (0 : ℝ) ≤ js.length)]

end HadicWeightRep

end QuantumGroup
