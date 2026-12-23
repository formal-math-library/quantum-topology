import Canon.Lemmas.WFoam.Weight.Values
import Canon.Lemmas.WFoam.Weight.AffineLie
import Mathlib.Tactic.LinearCombination

/-!
# Weight systems detect trees and cyclic words

A combination `∑ j, trees_j (a_j) + wheels (f)` vanishes in `𝒜ˢʷ(↑ₙ)` only when every `a_j`
vanishes and, in each degree `≥ 2`, the sums of the coefficients of `f` over the rotations of
every word vanish. The trees are read from a path in the matrix algebra `gl_N`, the wheels from
a cycle in the semidirect product of `gl_d` with the column vectors of `gl_d ⊕ K`.

## Main results

* `WFoamB.ArrowAlgebra.eq_zero_of_sum_treeMap_add_wheelMap_eq_zero`: the trees.
* `WFoamB.ArrowAlgebra.sum_rotate_eq_zero_of_wheelMap_eq_zero`: the wheels.
* `WFoamB.ArrowAlgebra.eq_of_upper_add_wheelSum_eq`: `u` and `ι` are jointly injective.
-/

namespace WFoamB

attribute [local instance] LieRing.ofAssociativeRing

namespace WeightSystem

open MvPolynomial StrandWords

variable {n : ℕ} {K : Type*} [Field K]

/-- Evaluating the coordinates turns the generic matrices into the matrices of given
elements. -/
theorem map_lift_genericMatrix {g : Type*} [LieRing g] [LieAlgebra K g] {κ : Type*} [Fintype κ]
    (bg : Module.Basis κ K g) {m : Type*} [Fintype m] [DecidableEq m]
    (ρ : g →ₗ[K] Matrix m m K) (x : Fin n → g) (p : FreeAlgebra K (Fin n)) :
    (MvPolynomial.aeval fun ia : Fin n × κ => bg.repr (x ia.1) ia.2).mapMatrix
        (FreeAlgebra.lift K (genericMatrix bg ρ) p) =
      FreeAlgebra.lift K (fun i => ρ (x i)) p := by
  refine AlgHom.congr_fun (φ₁ := ((MvPolynomial.aeval fun ia : Fin n × κ =>
    bg.repr (x ia.1) ia.2).mapMatrix).comp (FreeAlgebra.lift K (genericMatrix bg ρ)))
    (FreeAlgebra.hom_ext (funext fun i => ?_)) p
  simp only [Function.comp_apply, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply]
  conv_rhs => rw [← bg.sum_repr (x i), map_sum]
  ext r s
  simp [genericMatrix, constMatrix, Matrix.sum_apply]

/-- The next element of a cycle of `d` points. -/
def cycleSucc (d : ℕ) (p : Fin d) : Fin d := ⟨((p : ℕ) + 1) % d, Nat.mod_lt _ p.pos⟩

theorem iterate_cycleSucc (d k : ℕ) (p : Fin d) :
    (((cycleSucc d)^[k]) p : ℕ) = ((p : ℕ) + k) % d := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt p.2]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change ((((cycleSucc d)^[k]) p : ℕ) + 1) % d = _
    rw [ih, Nat.mod_add_mod, Nat.add_assoc]

variable (K) in
/-- The matrix units on the edges with a given letter of a labelled cycle. -/
def cycleMatrix {d : ℕ} (c : Fin d → Option (Fin n)) (i : Fin n) : Matrix (Fin d) (Fin d) K :=
  Matrix.of fun p q => if cycleSucc d p = q ∧ c p = some i then 1 else 0

/-- A product of these matrices reads the labels along the cycle. -/
theorem lift_cycleMatrix_basis {d : ℕ} (c : Fin d → Option (Fin n)) (v : List (Fin n))
    (p q : Fin d) :
    FreeAlgebra.lift K (cycleMatrix K c)
        (FreeAlgebra.basisFreeMonoid K (Fin n) (FreeMonoid.ofList v)) p q =
      if ((cycleSucc d)^[v.length]) p = q ∧
          ((List.range v.length).map fun k => c (((cycleSucc d)^[k]) p)) = v.map some
        then 1 else 0 := by
  induction v generalizing p with
  | nil => simp [FreeAlgebra.basisFreeMonoid_apply, Matrix.one_apply]
  | cons i v ih =>
    rw [FreeMonoid.ofList_cons, ← FreeAlgebra.basisFreeMonoid_mul, map_mul, Matrix.mul_apply,
      Finset.sum_eq_single (cycleSucc d p)]
    · rw [ih, FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_eval_of,
        FreeAlgebra.lift_ι_apply, cycleMatrix, Matrix.of_apply]
      simp only [mul_ite, mul_one, mul_zero, ← ite_and]
      simp only [List.length_cons, Function.iterate_succ_apply, List.range_succ_eq_map,
        List.map_cons, List.map_map, Function.comp_def, Function.iterate_zero_apply,
        List.cons.injEq, true_and]
      congr 1
      exact propext ⟨fun ⟨⟨b, e⟩, a⟩ => ⟨b, a, e⟩, fun ⟨b, a, e⟩ => ⟨⟨b, e⟩, a⟩⟩
    · intro x _ hx
      rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_eval_of, FreeAlgebra.lift_ι_apply,
        cycleMatrix, Matrix.of_apply, if_neg fun h => hx h.1.symm, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h

/-- A polynomial that vanishes at all these matrices is zero. -/
theorem eq_zero_of_lift_cycleMatrix_eq_zero {p : FreeAlgebra K (Fin n)}
    (h : ∀ (d : ℕ) (c : Fin (d + 1) → Option (Fin n)),
      FreeAlgebra.lift K (cycleMatrix K c) p = 0) : p = 0 := by
  classical
  refine (FreeAlgebra.basisFreeMonoid K (Fin n)).ext_elem fun v => ?_
  obtain ⟨w, rfl⟩ := FreeMonoid.ofList.surjective v
  rw [map_zero, Finsupp.zero_apply]
  let c : Fin (w.length + 1) → Option (Fin n) := fun p => w[(p : ℕ)]?
  have e' := congrFun (congrFun (h w.length c) (0 : Fin (w.length + 1))) (Fin.last w.length)
  rw [Matrix.zero_apply, ← (FreeAlgebra.basisFreeMonoid K (Fin n)).linearCombination_repr p,
    Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Matrix.sum_apply] at e'
  refine Eq.trans (Eq.symm ?_) e'
  rw [Finset.sum_eq_single (FreeMonoid.ofList w)]
  · rw [map_smul, Matrix.smul_apply, lift_cycleMatrix_basis (K := K), if_pos, smul_eq_mul, mul_one]
    refine ⟨Fin.ext ?_, List.ext_getElem (by simp) fun k hk _ => ?_⟩
    · rw [iterate_cycleSucc]; simp [Nat.mod_eq_of_lt]
    · simp only [List.length_map, List.length_range] at hk
      simp [c, iterate_cycleSucc, Nat.mod_eq_of_lt (hk.trans (Nat.lt_succ_self _))]
  · intro v _ hv
    obtain ⟨v, rfl⟩ := FreeMonoid.ofList.surjective v
    rw [map_smul, Matrix.smul_apply, lift_cycleMatrix_basis (K := K), if_neg, smul_zero]
    rintro ⟨he, hl⟩
    have hget : ∀ k (hk : k < v.length), w[k % (w.length + 1)]? = some v[k] := fun k hk => by
      have := congrArg (·[k]?) hl
      simpa [c, iterate_cycleSucc, hk] using this
    have hlen : v.length ≤ w.length := by
      by_contra hc
      have := hget w.length (not_le.1 hc)
      rw [Nat.mod_eq_of_lt (Nat.lt_succ_self _), List.getElem?_eq_none le_rfl] at this
      exact absurd this (by simp)
    have he' := congrArg Fin.val he
    rw [iterate_cycleSucc, Fin.val_zero, zero_add, Fin.val_last,
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le hlen)] at he'
    refine hv (congrArg FreeMonoid.ofList (List.ext_getElem he' fun k hk hk' => ?_))
    have := hget k hk
    rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_lt hk'), List.getElem?_eq_getElem hk'] at this
    exact (Option.some.inj this).symm
  · intro hnot
    rw [Finsupp.notMem_support_iff.1 hnot, zero_smul, map_zero, Matrix.zero_apply]


end WeightSystem

namespace ArrowAlgebra

open MvPolynomial StrandWords WeightSystem

variable {n : ℕ} {K : Type*} [Field K]

/-- Trees of polynomials without constant term, together with wheels, vanish only when the
polynomials do. -/
theorem eq_zero_of_sum_treeMap_add_wheelMap_eq_zero {a : Fin n → FreeAlgebra K (Fin n)}
    (ha : ∀ j, (FreeAlgebra.basisFreeMonoid K (Fin n)).repr (a j) 1 = 0)
    {f : FreeAlgebra K (Fin n)} (hf : (FreeAlgebra.basisFreeMonoid K (Fin n)).repr f 1 = 0)
    (h : ∑ j, treeMap K j (a j) + wheelMap K f = 0) (j : Fin n) : a j = 0 := by
  classical
  refine eq_zero_of_lift_cycleMatrix_eq_zero fun d c => ?_
  let bg := Matrix.stdBasis K (Fin (d + 1)) (Fin (d + 1))
  let N := Fin (d + 1)
  have hρ : ∀ x y : Matrix N N K, (LinearMap.id : Matrix N N K →ₗ[K] Matrix N N K) ⁅x, y⁆ =
      x * y - y * x :=
    fun x y => LieRing.of_associative_ring_bracket x y
  have value : ∀ r : Option (Fin n),
      (∑ k, if r = some k then FreeAlgebra.lift K (genericMatrix bg LinearMap.id) (a k) else 0) +
        Matrix.trace (FreeAlgebra.lift K (genericMatrix bg (adRep bg)) f) • 1 = 0 := by
    intro r
    have e := congrArg (fun x => weight (isRep_polynomial bg hρ trace_ad_matrix r) x 1) h
    simpa only [map_add, map_sum, map_zero, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.zero_apply, weight_treeMap_apply_one bg hρ trace_ad_matrix r _ (ha _),
      weight_wheelMap_apply_one bg hρ trace_ad_matrix r hf] using e
  have h0 := value none
  have hj := value (some j)
  simp only [reduceCtorEq, if_false, Finset.sum_const_zero, zero_add] at h0
  simp only [Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, if_true, h0, add_zero] at hj
  have e : (MvPolynomial.aeval fun ia : Fin n × _ =>
        bg.repr (cycleMatrix K c ia.1) ia.2).mapMatrix
        (FreeAlgebra.lift K (genericMatrix bg LinearMap.id) (a j)) =
      FreeAlgebra.lift K (cycleMatrix K c) (a j) :=
    map_lift_genericMatrix bg LinearMap.id (cycleMatrix K c) (a j)
  rw [hj, map_zero] at e
  exact e.symm

/-- The trace of the value in the adjoint representation of a unimodular Lie algebra vanishes
for wheels that every functional killing the heads at the top of a strand kills. -/
theorem trace_lift_ad_eq_zero {f : FreeAlgebra K (Fin n)}
    (hf : (FreeAlgebra.basisFreeMonoid K (Fin n)).repr f 1 = 0)
    (h : ∀ L : ArrowAlgebra K n →ₗ[K] K,
      (∀ (D : StrandDiagram n) (j : Fin n) (u : List (ℕ ⊕ ℕ)) (a : ℕ),
        D.1 j = u ++ [Sum.inr a] → L (ArrowAlgebra.of K D) = 0) → L (wheelMap K f) = 0)
    {g : Type*} [LieRing g] [LieAlgebra K g] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (bg : Module.Basis κ K g) (hg : ∀ x : g, LinearMap.trace K g (LieAlgebra.ad K g x) = 0)
    (x : Fin n → g) :
    LinearMap.trace K g (FreeAlgebra.lift K (fun i => LieAlgebra.ad K g (x i)) f) = 0 := by
  have hρ : ∀ y z : g, (0 : g →ₗ[K] Matrix Unit Unit K) ⁅y, z⁆ =
      (0 : g →ₗ[K] Matrix Unit Unit K) y * (0 : g →ₗ[K] Matrix Unit Unit K) z -
        (0 : g →ₗ[K] Matrix Unit Unit K) z * (0 : g →ₗ[K] Matrix Unit Unit K) y := by simp
  let L : ArrowAlgebra K n →ₗ[K] K :=
    { toFun := fun z => MvPolynomial.aeval (fun ia : Fin n × κ => bg.repr (x ia.1) ia.2)
        (weight (isRep_polynomial bg hρ hg (none : Option (Fin n))) z 1 () ())
      map_add' := fun y z => by simp
      map_smul' := fun c z => by simp }
  have e' : MvPolynomial.aeval (fun ia : Fin n × κ => bg.repr (x ia.1) ia.2)
      (weight (isRep_polynomial bg hρ hg (none : Option (Fin n))) (wheelMap K f) 1 () ()) = 0 :=
    h L fun D j u a hD => by simp [L, weight_of_apply_one_eq_zero bg hρ hg hD]
  rw [weight_wheelMap_apply_one bg hρ hg none hf, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at e'
  rw [AddMonoidHom.map_trace, ← AlgHom.mapMatrix_apply, map_lift_genericMatrix] at e'
  rw [LinearMap.trace_eq_matrix_trace K bg, ← e']
  refine congrArg Matrix.trace ?_
  refine AlgHom.congr_fun (φ₁ := (LinearMap.toMatrixAlgEquiv bg).toAlgHom.comp
    (FreeAlgebra.lift K fun i => LieAlgebra.ad K g (x i)))
    (FreeAlgebra.hom_ext (funext fun i => ?_)) f
  simp [adRep, LinearMap.toMatrixAlgEquiv]

/-- Wheels of degree `d ≥ 2` that every functional killing the heads at the top of a strand
kills have vanishing sums of the coefficients over the rotations of every word. -/
theorem sum_rotate_eq_zero_of_wheelMap_killed {d : ℕ} (hd : 2 ≤ d) {f : FreeAlgebra K (Fin n)}
    (hf : f ∈ FreeAlgebra.gradedPart K (Fin n) d)
    (h : ∀ L : ArrowAlgebra K n →ₗ[K] K,
      (∀ (D : StrandDiagram n) (j : Fin n) (u : List (ℕ ⊕ ℕ)) (a : ℕ),
        D.1 j = u ++ [Sum.inr a] → L (ArrowAlgebra.of K D) = 0) → L (wheelMap K f) = 0)
    (w : Fin d → Fin n) :
    ∑ r ∈ Finset.range d, (FreeAlgebra.basisFreeMonoid K (Fin n)).repr f
      (FreeMonoid.ofList ((List.ofFn w).rotate r)) = 0 := by
  classical
  let σ : (Matrix (Fin d) (Fin d) K) →ₗ[K] Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) K :=
    { toFun := fun X => Matrix.fromBlocks X 0 0 (-X.trace • 1)
      map_add' := fun X Y => by
        rw [Matrix.fromBlocks_add, Matrix.trace_add, neg_add, add_smul, add_zero, add_zero]
      map_smul' := fun c X => by
        rw [Matrix.trace_smul, Matrix.fromBlocks_smul, smul_zero, smul_zero, smul_eq_mul,
          neg_mul_eq_mul_neg, mul_smul]
        rfl }
  have hσ : ∀ X Y : Matrix (Fin d) (Fin d) K, σ (X * Y - Y * X) = σ X * σ Y - σ Y * σ X :=
    fun X Y => by
    simp [σ, Matrix.fromBlocks_multiply, sub_eq_add_neg, Matrix.fromBlocks_neg,
      Matrix.fromBlocks_add, Matrix.trace_add, Matrix.trace_neg, Matrix.trace_mul_comm Y X,
      smul_smul, mul_comm Y.trace]
  have hz : ∀ X : Matrix (Fin d) (Fin d) K, (σ X).trace = 0 := fun X => by
    simp [σ, Matrix.trace, Fintype.sum_sum_type]
  let c : Fin d → Option (Fin n) := fun p => some (w p)
  let M : Fin n → (Matrix (Fin d) (Fin d) K) := cycleMatrix K c
  have hM : ∀ i, σ (M i) = Matrix.fromBlocks (M i) 0 0 0 := fun i => by
    have ht : (M i).trace = 0 := Finset.sum_eq_zero fun p _ => if_neg fun hp => by
      have := congrArg Fin.val hp.1
      simp only [cycleSucc] at this
      rcases Nat.lt_or_ge ((p : ℕ) + 1) d with h' | h'
      · rw [Nat.mod_eq_of_lt h'] at this; omega
      · rw [show (p : ℕ) + 1 = d by omega, Nat.mod_self] at this; omega
    simp [σ, ht]
  have hf₀ : (FreeAlgebra.basisFreeMonoid K (Fin n)).repr f 1 = 0 :=
    FreeAlgebra.repr_eq_zero_of_mem_gradedPart hf (by simp; omega)
  let bg := Matrix.stdBasis K (Fin d) (Fin d)
  let bg' := ((bg.prod (Matrix.stdBasis K (Fin d ⊕ Unit) Unit)).map (affineEquiv σ hσ))
  have h₁ := trace_lift_ad_eq_zero hf₀ h bg' (trace_ad_affineLie σ hσ hz)
    fun i => affineEquiv σ hσ (M i, 0)
  have h₂ := trace_lift_ad_eq_zero hf₀ h bg trace_ad_matrix M
  have hprod : ∀ l : List (Fin n), FreeAlgebra.lift K
      (fun i => LieAlgebra.ad K (affineLie σ hσ) (affineEquiv σ hσ (M i, 0)))
        (FreeAlgebra.basisFreeMonoid K (Fin n) (FreeMonoid.ofList l)) =
      ((l.map M).map fun X => LieAlgebra.ad K (affineLie σ hσ) (affineEquiv σ hσ (X, 0))).prod :=
    fun l => by
      simp [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_apply, map_list_prod,
        List.map_map, Function.comp_def]
  have hcorner : ∀ l : List (Fin n), l ≠ [] →
      ((l.map M).map σ).prod = Matrix.fromBlocks (l.map M).prod 0 0 0 := by
    intro l hl
    induction l with
    | nil => exact absurd rfl hl
    | cons i l ih =>
      rcases l.eq_nil_or_concat with rfl | ⟨_, _, rfl⟩
      · simp [hM]
      · simp only [List.map_cons, List.prod_cons] at ih ⊢
        rw [ih (by simp), hM, Matrix.fromBlocks_multiply]
        simp
  have hψ : Matrix.trace (FreeAlgebra.lift K M f) = 0 := by
    have e₁ := map_eq_sum_repr (LinearMap.trace K _ ∘ₗ (FreeAlgebra.lift K fun i =>
      LieAlgebra.ad K (affineLie σ hσ) (affineEquiv σ hσ (M i, 0))).toLinearMap) hf
    have e₂ := map_eq_sum_repr (LinearMap.trace K _ ∘ₗ (FreeAlgebra.lift K fun i =>
      LieAlgebra.ad K (Matrix (Fin d) (Fin d) K) (M i)).toLinearMap) hf
    have e₃ := map_eq_sum_repr
      (Matrix.traceLinearMap (Fin d) K K ∘ₗ (FreeAlgebra.lift K M).toLinearMap) hf
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, h₁] at e₁
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, h₂] at e₂
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Matrix.traceLinearMap_apply] at e₃
    rw [e₃]
    refine (Eq.trans ?_ (e₁.symm)).trans rfl
    rw [← zero_add (∑ v, _ • Matrix.trace _), e₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← smul_add, hprod, trace_prod_ad_affineLie,
      hcorner _ (fun e => by simpa [show d ≠ 0 by omega] using congrArg List.length e)]
    simp [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_apply, map_list_prod,
      Function.comp_def, Matrix.trace, Fintype.sum_sum_type, add_comm]
  rw [← hψ, show Matrix.trace (FreeAlgebra.lift K M f) =
      (Matrix.traceLinearMap (Fin d) K K ∘ₗ (FreeAlgebra.lift K M).toLinearMap) f from rfl,
    map_eq_sum_repr _ hf]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Matrix.traceLinearMap_apply,
    Matrix.trace, Matrix.diag_apply, M, lift_cycleMatrix_basis, List.length_ofFn, Finset.smul_sum]
  rw [Finset.sum_comm, Finset.sum_range]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single (rotateWord (p : ℕ) w)]
  · rw [ofFn_rotateWord, if_pos, smul_eq_mul, mul_one]
    refine ⟨Fin.ext ?_, List.ext_getElem (by simp) fun k hk _ => ?_⟩
    · rw [iterate_cycleSucc]; simp [Nat.mod_eq_of_lt p.2]
    · simp [c, List.getElem_rotate, Nat.add_comm k]
      exact congrArg w (Fin.ext (iterate_cycleSucc d k p))
  · intro v _ hv
    rw [if_neg, smul_zero]
    rintro ⟨-, hl⟩
    refine hv (funext fun k => ?_)
    have := congrArg (·[(k : ℕ)]?) hl
    simp [c, k.2] at this
    rw [← this, rotateWord]
    exact congrArg w (Fin.ext (by rw [iterate_cycleSucc, Nat.add_comm]))
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Wheels of degree `d ≥ 2` vanish only when the sums of the coefficients over the rotations
of every word vanish. -/
theorem sum_rotate_eq_zero_of_wheelMap_eq_zero {d : ℕ} (hd : 2 ≤ d) {f : FreeAlgebra K (Fin n)}
    (hf : f ∈ FreeAlgebra.gradedPart K (Fin n) d) (h : wheelMap K f = 0) (w : Fin d → Fin n) :
    ∑ r ∈ Finset.range d, (FreeAlgebra.basisFreeMonoid K (Fin n)).repr f
      (FreeMonoid.ofList ((List.ofFn w).rotate r)) = 0 :=
  sum_rotate_eq_zero_of_wheelMap_killed hd hf (fun L _ => by rw [h, map_zero]) w

variable [CharZero K]

/-- `u(D, α) + ι(f)` vanishes only for `D = 0`, `α = 0` and cyclic words zero in the degrees
`≥ 2`. -/
theorem eq_zero_of_upper_add_wheelSum_eq_zero {D : KV.tder K n} {α : Fin n → K}
    {f : KV.Ass K (Fin n)} (h : upper D α + wheelsOfTr (KV.tr.mk f) = 0) :
    D = 0 ∧ α = 0 ∧ ∀ w : List (Fin n), 2 ≤ w.length →
      ∑ r ∈ Finset.range w.length, KV.Ass.coeff (w.rotate r) f = 0 := by
  have hcomp : ∀ d, ∑ j, treeMap K j (GradedCompletion.component (FreeAlgebra.gradedPart K (Fin n))
      d ((D : Fin n → KV.Ass K (Fin n)) j + α j • KV.Ass.gen j)) +
      wheelMap K (GradedCompletion.component (FreeAlgebra.gradedPart K (Fin n)) d f) = 0 := by
    intro d
    rw [← component_upper, ← component_wheelSum, ← map_add, h, map_zero]
  have hd₀ : ∀ {d : ℕ}, d ≠ 0 → ∀ x : KV.Ass K (Fin n),
      (FreeAlgebra.basisFreeMonoid K (Fin n)).repr
      (GradedCompletion.component (FreeAlgebra.gradedPart K (Fin n)) d x) 1 = 0 := fun hd x =>
    FreeAlgebra.repr_eq_zero_of_mem_gradedPart (KV.Ass.component_mem _ x) (by simpa using hd.symm)
  have hzero : ∀ j, (D : Fin n → KV.Ass K (Fin n)) j + α j • KV.Ass.gen j = 0 := by
    intro j
    refine GradedCompletion.ext fun d => ?_
    rw [map_zero]
    rcases eq_or_ne d 0 with rfl | hd
    · exact KV.Ass.component_zero_eq_zero_iff.2
        (KV.coeff_nil_of_mem_lie (upper_series_mem_lie D α j))
    · exact eq_zero_of_sum_treeMap_add_wheelMap_eq_zero (fun k => hd₀ hd _) (hd₀ hd f) (hcomp d) j
  have hα : α = 0 := funext fun j => by
    have e := congrArg (KV.Ass.coeff [j]) (hzero j)
    rw [map_add, map_smul, (mem_tder_iff.1 D.2 j).2, zero_add, KV.Ass.coeff_gen, if_pos rfl,
      smul_eq_mul, mul_one, map_zero] at e
    exact e
  refine ⟨Subtype.ext (funext fun j => ?_), hα, fun w hw => ?_⟩
  · have e := hzero j
    rwa [hα, Pi.zero_apply, zero_smul, add_zero] at e
  have e := hcomp w.length
  simp only [hzero, map_zero, Finset.sum_const_zero, zero_add] at e
  have e' := sum_rotate_eq_zero_of_wheelMap_eq_zero hw (KV.Ass.component_mem _ f) e w.get
  rw [List.ofFn_get] at e'
  refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) e'
  rw [KV.Ass.coeff_eq_repr_component, List.length_rotate]

/-- The maps `u` and `ι` are jointly injective, up to the cyclic words of degree at most one. -/
theorem eq_of_upper_add_wheelSum_eq {D D' : KV.tder K n} {α α' : Fin n → K}
    {f f' : KV.Ass K (Fin n)}
    (h : upper D α + wheelsOfTr (KV.tr.mk f) = upper D' α' + wheelsOfTr (KV.tr.mk f')) :
    D = D' ∧ α = α' ∧ ∀ w : List (Fin n), 2 ≤ w.length →
      ∑ r ∈ Finset.range w.length, KV.Ass.coeff (w.rotate r) f =
        ∑ r ∈ Finset.range w.length, KV.Ass.coeff (w.rotate r) f' := by
  have e : upper (D - D') (α - α') + wheelsOfTr (KV.tr.mk (f - f')) = 0 :=
    GradedCompletion.ext fun d => by
      have hd := congrArg (GradedCompletion.component (degreePart K n) d) h
      simp only [map_add, component_upper, component_wheelSum, map_smul] at hd
      rw [map_add, component_upper, component_wheelSum, map_zero]
      simp only [AddSubgroupClass.coe_sub, Pi.sub_apply, map_add, map_sub, map_smul, sub_smul,
        Finset.sum_add_distrib, Finset.sum_sub_distrib] at hd ⊢
      linear_combination (norm := abel) hd
  obtain ⟨hD, hα, hf⟩ := eq_zero_of_upper_add_wheelSum_eq_zero e
  refine ⟨sub_eq_zero.1 hD, sub_eq_zero.1 hα, fun w hw => sub_eq_zero.1 ?_⟩
  simpa only [map_sub, Finset.sum_sub_distrib] using hf w hw

end ArrowAlgebra

end WFoamB
