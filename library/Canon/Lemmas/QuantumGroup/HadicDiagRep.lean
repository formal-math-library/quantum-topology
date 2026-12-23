/-
Diagonal weight representations of the h-adic quantum group, and operators carried along a
linear map.
-/
import Canon.Lemmas.QuantumGroup.HadicWeightRep

/-!
# Diagonal weight representations of the h-adic quantum group

* `QuantumGroup.apply_pow_of_comp`, `QuantumGroup.apply_qSerre_of_comp`: a linear map that
  carries two operators to two operators carries their powers and their quantum Serre elements.
* `QuantumGroup.HadicWeightRep.apply_mem_weightSpace_of_comp`, `mem_weightSpace_of_apply_mem`:
  such a map sends weight vectors to weight vectors of the same weight, and only those when it
  is injective.
* `QuantumGroup.HadicWeightRep.diagRep w hw hα`: for a finite family `w` of weights in `Λ` that
  are orthogonal to the simple roots, the weight representation on the functions `σ → ℂ⟦X⟧` on
  which `x` in `𝔥` multiplies the coordinate `s` by `w s x` and the `E i`, `F i` vanish: the
  direct sum of the characters `w s`.  For the empty family it is the zero representation.
-/

open PowerSeries

noncomputable section

namespace QuantumGroup

section Carry

variable {k : Type*} [CommRing k] {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
  [Module k N]

/-- A linear map that carries the operator `a` to the operator `a'` carries the powers of `a`
to the powers of `a'`. -/
theorem apply_pow_of_comp (j : M →ₗ[k] N) {a : Module.End k M} {a' : Module.End k N}
    (ha : j ∘ₗ a = a' ∘ₗ j) (m : ℕ) (w : M) : j ((a ^ m) w) = (a' ^ m) (j w) := by
  induction m generalizing w with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
    exact congrArg (a' ^ m) (LinearMap.congr_fun ha w)

/-- A linear map that carries the operators `a`, `b` to the operators `a'`, `b'` carries the
quantum Serre element of `a`, `b` to that of `a'`, `b'`. -/
theorem apply_qSerre_of_comp (j : M →ₗ[k] N) {a b : Module.End k M} {a' b' : Module.End k N}
    (ha : j ∘ₗ a = a' ∘ₗ j) (hb : j ∘ₗ b = b' ∘ₗ j) (v : kˣ) (n : ℕ) (w : M) :
    j (qSerre k v n a b w) = qSerre k v n a' b' (j w) := by
  simp only [qSerre, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, map_sum,
    map_smul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [apply_pow_of_comp j ha, ← apply_pow_of_comp j ha l w]
  exact congrArg _ (congrArg _ (LinearMap.congr_fun hb _))

/-- A linear map that carries the operators `H x` to the operators `H' x` sends the weight
vectors of weight `l` of the `H x` to weight vectors of weight `l` of the `H' x`. -/
theorem HadicWeightRep.apply_mem_weightSpace_of_comp {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥]
    {M N : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M] [AddCommGroup N] [Module ℂ⟦X⟧ N]
    (j : M →ₗ[ℂ⟦X⟧] N) {H : 𝔥 → Module.End ℂ⟦X⟧ M} {H' : 𝔥 → Module.End ℂ⟦X⟧ N}
    (hH : ∀ x, j ∘ₗ H x = H' x ∘ₗ j) {l : Module.Dual ℂ 𝔥} {w : M}
    (hw : w ∈ HadicWeightRep.weightSpace H l) : j w ∈ HadicWeightRep.weightSpace H' l := by
  refine HadicWeightRep.mem_weightSpace.mpr fun x => ?_
  rw [← LinearMap.comp_apply, ← hH x, LinearMap.comp_apply,
    HadicWeightRep.mem_weightSpace.mp hw x, map_smul]

/-- An injective linear map that carries the operators `H x` to the operators `H' x` sends only
weight vectors of weight `l` of the `H x` to weight vectors of weight `l` of the `H' x`. -/
theorem HadicWeightRep.mem_weightSpace_of_apply_mem {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥]
    {M N : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M] [AddCommGroup N] [Module ℂ⟦X⟧ N]
    (j : M →ₗ[ℂ⟦X⟧] N) (hj : Function.Injective j) {H : 𝔥 → Module.End ℂ⟦X⟧ M}
    {H' : 𝔥 → Module.End ℂ⟦X⟧ N} (hH : ∀ x, j ∘ₗ H x = H' x ∘ₗ j) {l : Module.Dual ℂ 𝔥} {w : M}
    (hw : j w ∈ HadicWeightRep.weightSpace H' l) : w ∈ HadicWeightRep.weightSpace H l := by
  refine HadicWeightRep.mem_weightSpace.mpr fun x => hj ?_
  rw [← LinearMap.comp_apply, hH x, LinearMap.comp_apply,
    HadicWeightRep.mem_weightSpace.mp hw x, map_smul]

end Carry

namespace HadicWeightRep

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥}

/-- The diagonal operator on the functions `σ → ℂ⟦X⟧` that multiplies the coordinate `s` by
`c s`. -/
def diagEnd {σ : Type*} (c : σ → ℂ⟦X⟧) : Module.End ℂ⟦X⟧ (σ → ℂ⟦X⟧) :=
  LinearMap.pi fun s => c s • LinearMap.proj s

/-- The diagonal operator `diagEnd c` multiplies the coordinate `s` of a function by `c s`. -/
theorem diagEnd_apply {σ : Type*} (c : σ → ℂ⟦X⟧) (f : σ → ℂ⟦X⟧) (s : σ) :
    diagEnd c f s = c s * f s :=
  rfl

/-- A function with a single non-zero coordinate `s` is a weight vector of weight `w s` for
the diagonal operators with entries `w s x`. -/
theorem single_mem_weightSpace_diagEnd {σ : Type*} [DecidableEq σ] (w : σ → Module.Dual ℂ 𝔥)
    (s : σ) (c : ℂ⟦X⟧) :
    Pi.single s c ∈ weightSpace (fun x : 𝔥 => diagEnd fun s => C (w s x)) (w s) := by
  refine mem_weightSpace.mpr fun x => funext fun t => ?_
  by_cases h : t = s
  · subst h
    simp [diagEnd_apply]
  · simp [diagEnd_apply, h]

/-- A weight of the diagonal operators with entries `w s x` that has a non-zero weight vector is
one of the `w s`. -/
theorem exists_eq_of_mem_weightSpace_diagEnd {σ : Type*} (w : σ → Module.Dual ℂ 𝔥)
    {l : Module.Dual ℂ 𝔥} {f : σ → ℂ⟦X⟧}
    (hf : f ∈ weightSpace (fun x : 𝔥 => diagEnd fun s => C (w s x)) l) {s : σ} (hs : f s ≠ 0) :
    w s = l := by
  refine LinearMap.ext fun x => ?_
  have h := congrFun (mem_weightSpace.mp hf x) s
  simp only [diagEnd_apply, Pi.smul_apply, smul_eq_mul] at h
  exact PowerSeries.C_injective (mul_right_cancel₀ hs h)

/-- The **diagonal weight representation** of a finite family `w` of weights in `Λ` that are
orthogonal to the simple roots: the module of the functions `σ → ℂ⟦X⟧`, on which `x` in `𝔥`
multiplies the coordinate `s` by `w s x`, the `E i` and `F i` act by zero and `K μ` multiplies
the coordinate `s` by `q ^ (w s, μ)`.  It is the direct sum of the characters of the weights
`w s`; for the empty family it is the zero representation, and for a datum without simple roots
(a torus) every family of weights in `Λ` qualifies. -/
def diagRep {σ : Type} [Finite σ] (w : σ → Module.Dual ℂ 𝔥) (hw : ∀ s, w s ∈ Λ)
    (hα : ∀ s i, pairing B (w s) (α i) = 0) [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)] : HadicWeightRep Λ B α where
  M := σ → ℂ⟦X⟧
  H :=
    { toFun := fun x => diagEnd fun s => C (w s x)
      map_add' := fun x y => LinearMap.ext fun f => funext fun s => by
        simp [diagEnd_apply, add_mul]
      map_smul' := fun c x => LinearMap.ext fun f => funext fun s => by
        simp [diagEnd_apply, mul_assoc] }
  E := fun _ => 0
  F := fun _ => 0
  K := fun μ => diagEnd fun s => (hadicPow (pairing B (w s) μ) : ℂ⟦X⟧)
  iSup_weightSpace := by
    classical
    cases nonempty_fintype σ
    refine eq_top_iff.mpr fun f _ => ?_
    rw [← Finset.univ_sum_single f]
    exact Submodule.sum_mem _ fun s _ =>
      Submodule.mem_iSup_of_mem (w s) (single_mem_weightSpace_diagEnd w s (f s))
  mem_of_weightSpace_ne_bot := fun l h => by
    obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).mp h
    obtain ⟨s, hs⟩ : ∃ s, f s ≠ 0 := by
      by_contra hcon
      exact hf0 (funext fun s => not_not.mp fun hs => hcon ⟨s, hs⟩)
    rw [← exists_eq_of_mem_weightSpace_diagEnd w hf hs]
    exact hw s
  K_apply := fun μ l f hf => funext fun s => by
    by_cases hs : f s = 0
    · simp [diagEnd_apply, hs]
    · rw [diagEnd_apply, exists_eq_of_mem_weightSpace_diagEnd w hf hs]
      rfl
  lie_H_E := fun _ _ => by simp
  lie_H_F := fun _ _ => by simp
  lie_E_F := fun i j => by
    have hK : (diagEnd fun s => (hadicPow (pairing B (w s) (α i)) : ℂ⟦X⟧)) =
        diagEnd fun s => (hadicPow (pairing B (w s) (-α i)) : ℂ⟦X⟧) := by
      congr 1
      funext s
      rw [pairing_neg_right, hα s i, neg_zero]
    rw [hK]
    simp
  serre_E := fun _ _ _ _ _ => by simp [qSerre]
  serre_F := fun _ _ _ _ _ => by simp [qSerre]

/-- In the diagonal representation of the weights `w s`, the operator `H x` multiplies the
coordinate `s` by the constant `w s x`. -/
theorem diagRep_H_apply {σ : Type} [Finite σ] (w : σ → Module.Dual ℂ 𝔥) (hw : ∀ s, w s ∈ Λ)
    (hα : ∀ s i, pairing B (w s) (α i) = 0) [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)] (x : 𝔥) (f : σ → ℂ⟦X⟧) (s : σ) :
    (diagRep w hw hα : HadicWeightRep Λ B α).H x f s = C (w s x) * f s :=
  rfl

/-- In the diagonal representation of the weights `w s`, every operator `E i` is zero. -/
theorem diagRep_E {σ : Type} [Finite σ] (w : σ → Module.Dual ℂ 𝔥) (hw : ∀ s, w s ∈ Λ)
    (hα : ∀ s i, pairing B (w s) (α i) = 0) [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)] (i : ι) :
    (diagRep w hw hα : HadicWeightRep Λ B α).E i = 0 :=
  rfl

/-- In the diagonal representation of the weights `w s`, every operator `F i` is zero. -/
theorem diagRep_F {σ : Type} [Finite σ] (w : σ → Module.Dual ℂ 𝔥) (hw : ∀ s, w s ∈ Λ)
    (hα : ∀ s i, pairing B (w s) (α i) = 0) [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)] (i : ι) :
    (diagRep w hw hα : HadicWeightRep Λ B α).F i = 0 :=
  rfl

end HadicWeightRep

end QuantumGroup
