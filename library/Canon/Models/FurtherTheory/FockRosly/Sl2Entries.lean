/-
The entries of holonomies in the fundamental representation of quantum `sl₂`.
-/
import Canon.FockRosly.GraphAlgebra
import Canon.Lemmas.FurtherTheory.FockRosly.UniversalBraiding
import Canon.Lemmas.FockRosly.ModelEval
import Canon.Lemmas.FockRosly.ModelHom
import Canon.QuantumGroup.HadicWeightRepBraiding.Sanity

/-!
# Holonomies in the fundamental representation of quantum `sl₂`

The four entries of the holonomy of an edge in the fundamental representation of the h-adic quantum
group of `sl₂`, in the graph algebra of a ciliated graph: their relations in coordinates.
They do not commute.

## Main results

* `sl2Entries_segment`: the entries of an edge between two vertices form a quantum matrix, with
  scalar quantum determinant;
* `sl2Entries_loop`: those of a loop satisfy the reflection equation, and their trace is central
  among them;
* `sl2Entries_linked`: exchange relations of two linked loops.

Non-commutativity is seen by evaluation at the identity, `exists_linearForm_entry`: a linear form
on the graph algebra, for any quantum group, which is multiplicative after the legs are sorted.
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep Combinatorics Combinatorics.CiliatedGraph FockRoslyModel FurtherNotions

noncomputable section

namespace FurtherTheory.FockRosly

section Algebra

/-- The relations of quantum matrices, from the values of the invariant vector and form. -/
theorem segment_algebra {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {s t : k}
    (hst : s * t = 1) {u : Fin 2 → Fin 2 → A}
    (h00 : (s * s) • (s • (u 0 0 * u 0 1)) - s • (u 0 1 * u 0 0) = 0)
    (h11 : (s * s) • (s • (u 1 0 * u 1 1)) - s • (u 1 1 * u 1 0) = 0)
    (h01 : (s * s) • (t • (u 0 0 * u 1 1)) - t • (u 0 1 * u 1 0) = (s * s) • (1 : A))
    (h10 : (s * s) • (t • (u 1 0 * u 0 1 + (s * s - t * t) • (u 0 0 * u 1 1))) -
      t • (u 1 1 * u 0 0 + (s * s - t * t) • (u 0 1 * u 1 0)) = (-1 : k) • (1 : A))
    (b00 : t • (u 0 0 * u 1 0) -
      (t * t) • (t • (u 1 0 * u 0 0 + (s * s - t * t) • (u 0 0 * u 1 0))) = 0)
    (b11 : t • (u 0 1 * u 1 1) -
      (t * t) • (t • (u 1 1 * u 0 1 + (s * s - t * t) • (u 0 1 * u 1 1))) = 0)
    (b10 : t • (u 0 1 * u 1 0) -
      (t * t) • (t • (u 1 1 * u 0 0 + (s * s - t * t) • (u 0 1 * u 1 0))) =
        (-(t * t)) • (1 : A)) :
    u 0 1 * u 0 0 = (s * s) • (u 0 0 * u 0 1) ∧ u 1 1 * u 1 0 = (s * s) • (u 1 0 * u 1 1) ∧
      u 0 0 * u 1 0 = (s * s) • (u 1 0 * u 0 0) ∧ u 0 1 * u 1 1 = (s * s) • (u 1 1 * u 0 1) ∧
      u 0 0 * u 1 1 = u 1 1 * u 0 0 ∧
      u 0 1 * u 1 0 = u 1 0 * u 0 1 + (s * s - t * t) • (u 0 0 * u 1 1) ∧
      (s * s) • (u 0 0 * u 1 1) - u 0 1 * u 1 0 = (s * s * s) • (1 : A) := by
  have h5 : u 0 0 * u 1 1 = u 1 1 * u 0 0 := by
    linear_combination (norm := (match_scalars <;> grind)) t • h01 + (s ^ 3) • b10
  have h7 : (s * s) • (u 0 0 * u 1 1) - u 0 1 * u 1 0 = (s * s * s) • (1 : A) := by
    linear_combination (norm := (match_scalars <;> grind)) s • h01
  refine ⟨?_, ?_, ?_, ?_, h5, ?_, h7⟩
  · linear_combination (norm := (match_scalars <;> grind)) (-t) • h00
  · linear_combination (norm := (match_scalars <;> grind)) (-t) • h11
  · linear_combination (norm := (match_scalars <;> grind)) (s ^ 5) • b00
  · linear_combination (norm := (match_scalars <;> grind)) (s ^ 5) • b11
  · linear_combination (norm := (match_scalars <;> grind))
      (-t) • h10 - (t ^ 4) • h7 + (t ^ 2) • h5

/-- The relations of the reflection equation, from the values of the invariant vector and form. -/
theorem loop_algebra {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {s t : k}
    (hst : s * t = 1) {u : Fin 2 → Fin 2 → A}
    (h00 : (s * s) • (s • s • (u 0 0 * u 0 1)) - s • t • (u 0 1 * u 0 0) = 0)
    (h11 : (s * s) • (s • t • (u 1 0 * u 1 1 + (-((s * s - t * t) * (t * t))) • (u 0 0 * u 1 0))) -
      s • s • (u 1 1 * u 1 0) = 0)
    (h01 : (s * s) • (t • s • (u 0 0 * u 1 1)) - t • t • (u 0 1 * u 1 0) = (s * s) • (1 : A))
    (h10 : (s * s) • (t • (t • (u 1 0 * u 0 1 + (-((s * s - t * t) * (t * t))) • (u 0 0 * u 0 0)) +
        (s * s - t * t) • s • (u 0 0 * u 1 1))) -
      t • (s • (u 1 1 * u 0 0) + (s * s - t * t) • t • (u 0 1 * u 1 0)) = (-1 : k) • (1 : A))
    (b00 : t • t • (u 0 0 * u 1 0) -
      (t * t) • (t • (s • (u 1 0 * u 0 0) + (s * s - t * t) • t • (u 0 0 * u 1 0))) = 0)
    (b11 : t • s • (u 0 1 * u 1 1) -
      (t * t) • (t • (t • (u 1 1 * u 0 1 + (-((s * s - t * t) * (t * t))) • (u 0 1 * u 0 0)) +
        (s * s - t * t) • s • (u 0 1 * u 1 1))) = 0)
    (b10 : t • t • (u 0 1 * u 1 0) -
      (t * t) • (t • (s • (u 1 1 * u 0 0) + (s * s - t * t) • t • (u 0 1 * u 1 0))) =
        (-(t * t)) • (1 : A)) :
    u 0 1 * u 0 0 = (s ^ 4) • (u 0 0 * u 0 1) ∧ u 0 0 * u 1 0 = (s ^ 4) • (u 1 0 * u 0 0) ∧
      (∀ i j, (u 0 0 + u 1 1) * u i j = u i j * (u 0 0 + u 1 1)) ∧
      u 0 1 * u 1 0 = u 1 0 * u 0 1 + (s ^ 4 - 1) • (u 0 0 * u 1 1) -
        (1 - t ^ 4) • (u 0 0 * u 0 0) ∧
      (s ^ 4) • (u 0 0 * u 1 1) - u 0 1 * u 1 0 = (s ^ 4) • (1 : A) := by
  have h1 : u 0 1 * u 0 0 = (s ^ 4) • (u 0 0 * u 0 1) := by
    linear_combination (norm := (match_scalars <;> grind)) (-1 : k) • h00
  have h2 : u 0 0 * u 1 0 = (s ^ 4) • (u 1 0 * u 0 0) := by
    linear_combination (norm := (match_scalars <;> grind)) (s ^ 6) • b00
  have h7 : (s ^ 4) • (u 0 0 * u 1 1) - u 0 1 * u 1 0 = (s ^ 4) • (1 : A) := by
    linear_combination (norm := (match_scalars <;> grind)) (s * s) • h01
  have h3 : u 0 0 * u 1 1 = u 1 1 * u 0 0 := by
    linear_combination (norm := (match_scalars <;> grind)) (t ^ 4) • h7 + (s * s) • b10
  have h4 : u 1 1 * u 0 1 = u 0 1 * u 1 1 + (s ^ 4 - 1) • (u 0 0 * u 0 1) := by
    linear_combination (norm := (match_scalars <;> grind)) (-(s ^ 4)) • b11 + (1 - t ^ 4) • h1
  have h5 : u 1 0 * u 1 1 = u 1 1 * u 1 0 + (s ^ 4 - 1) • (u 1 0 * u 0 0) := by
    linear_combination (norm := (match_scalars <;> grind)) (t * t) • h11 + (1 - t ^ 4) • h2
  have h6 : u 0 1 * u 1 0 = u 1 0 * u 0 1 + (s ^ 4 - 1) • (u 0 0 * u 1 1) -
      (1 - t ^ 4) • (u 0 0 * u 0 0) := by
    linear_combination (norm := (match_scalars <;> grind)) (-1 : k) • h10 - (t ^ 4) • h7 + h3
  refine ⟨h1, h2, fun i j => ?_, h6, h7⟩
  rw [add_mul, mul_add]
  match i, j with
  | 0, 0 => rw [h3]
  | 0, 1 => rw [h4, h1, sub_smul, one_smul]; abel
  | 1, 0 => rw [h5, h2, sub_smul, one_smul]; abel
  | 1, 1 => rw [h3]

/-- The exchange relations of two linked loops, without their scalars. -/
theorem linked_algebra {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {s t : k}
    (hst : s * t = 1) {x y : Fin 2 → Fin 2 → A}
    (h1 : t • (x 0 0 * y 0 0) = s • s • t • (y 0 0 * x 0 0))
    (h2 : s • (x 0 1 * y 0 1) = s • s • s • (y 0 1 * x 0 1))
    (h3 : s • (x 0 0 * y 0 1) = s • t • t • (y 0 1 * x 0 0))
    (h4 : s • (x 1 0 * y 0 0) = t • s • t • (y 0 0 * x 1 0))
    (h5 : t • (x 0 1 * y 0 0) =
      s • t • (s • (y 0 0 * x 0 1) + (s * s - t * t) • t • (y 0 1 * x 0 0)))
    (h6 : t • (x 1 0 * y 0 1 + (-((s * s - t * t) * (t * t))) • (x 0 0 * y 0 0)) =
      t • t • t • (y 0 1 * x 1 0)) :
    x 0 0 * y 0 0 = (s * s) • (y 0 0 * x 0 0) ∧ x 0 1 * y 0 1 = (s * s) • (y 0 1 * x 0 1) ∧
      y 0 1 * x 0 0 = (s * s) • (x 0 0 * y 0 1) ∧ y 0 0 * x 1 0 = (s * s) • (x 1 0 * y 0 0) ∧
      x 0 1 * y 0 0 = (s * s) • (y 0 0 * x 0 1) + (s * s - t * t) • (y 0 1 * x 0 0) ∧
      y 0 1 * x 1 0 = (s * s) • (x 1 0 * y 0 1) - (s * s - t * t) • (x 0 0 * y 0 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (norm := (match_scalars <;> grind)) s • h1
  · linear_combination (norm := (match_scalars <;> grind)) t • h2
  · linear_combination (norm := (match_scalars <;> grind)) (-s) • h3
  · linear_combination (norm := (match_scalars <;> grind)) (-s) • h4
  · linear_combination (norm := (match_scalars <;> grind)) s • h5
  · linear_combination (norm := (match_scalars <;> grind)) (-(s ^ 3)) • h6

theorem eq_zero_of_loop {k : Type*} [CommRing k] [IsDomain k] {s t x y : k} (hst : s * t = 1)
    (h : (s ^ 4 - 1) * x - (1 - t ^ 4) * y = 0) (hx : t * (s * x) = 1) (hy : s * (t * y) = 1) :
    s * s - t * t = 0 := by
  have h2 : (s * s - t * t) ^ 2 = 0 := by grind
  exact eq_zero_of_pow_eq_zero h2

end Algebra

section Functional

variable {V H : Type} [Finite V] [Finite H] {Γ : CiliatedGraph V H} {S : Set H}
  {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  [BraidedCategory (HadicWeightRep Λ B α)]

/-- The product of the values of an entry is the value of its form at its vector. -/
theorem edgesValue_entryLegs {S : Type} [Fintype S] [DecidableEq S] {e : S}
    {x : S → HadicWeightRep Λ B α} (hx : SingleAt x e) (φ : Module.Dual ℂ⟦X⟧ (x e).M)
    (v : (x e).M) :
    edgesValue ℂ⟦X⟧ (fun _ _ => LinearMap.id) x (entryLegs x e φ v) = φ v := by
  rw [edgesValue, Finset.prod_eq_single e]
  · exact congrArg₂ (fun a b => pairValue ℂ⟦X⟧ LinearMap.id a b)
      (entryLegs_tgt e φ v) (entryLegs_src e φ v)
  · intro e' _ he
    refine (congrArg₂ (fun a b => pairValue ℂ⟦X⟧ LinearMap.id a b)
      (entryLegs_unit_tgt he (hx e' he) φ v) (entryLegs_unit_src he (hx e' he) φ v)).trans ?_
    have key : ∀ {U : HadicWeightRep Λ B α} (h : U = 𝟙_ (HadicWeightRep Λ B α)),
        pairValue ℂ⟦X⟧ (LinearMap.id (M := U.M)) (unitTgt h) (unitSrc h) = 1 := fun {U} h => by
      subst h
      exact one_mul (1 : ℂ⟦X⟧)
    exact key (hx e' he)
  · exact fun h => absurd (Finset.mem_univ e) h

/-- **Evaluation at the identity**: there is a linear form on the graph algebra whose value at the
entry of `φ` and `v` is `φ v`, for every edge and every representation, and which is multiplicative
on the products of two entries after their legs are sorted. -/
theorem exists_linearForm_entry (hS : Γ.IsOrientation S) :
    ∃ ε : RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S →ₗ[ℂ⟦X⟧] ℂ⟦X⟧,
      (∀ (e : S) (W : HadicWeightRep Λ B α) (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M),
        ε (RelationAlgebra.mk Γ S (freeEntry S e W (φ ⊗ₜ[ℂ⟦X⟧] v))) = φ v) ∧
      ∀ (e f : S) (W W' : HadicWeightRep Λ B α) (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M)
        (ψ : Module.Dual ℂ⟦X⟧ W'.M) (w : W'.M),
        ε (RelationAlgebra.mk Γ S (freeProduct S e f W W' (Γ.reorder e.1 f.1 W W'
          ((φ ⊗ₜ[ℂ⟦X⟧] v) ⊗ₜ[ℂ⟦X⟧] (ψ ⊗ₜ[ℂ⟦X⟧] w))))) = φ v * ψ w := by
  classical
  have := Fintype.ofFinite S
  have hη : IsNatural (Λ := Λ) (B := B) (α := α) (S := S) ℂ⟦X⟧ fun _ _ => LinearMap.id :=
    fun _ _ _ _ _ _ => rfl
  have hLL := covers_vertexList hS
  refine ⟨evalModel hLL hη ∘ₗ (modelHom hS).toLinearMap, fun e W φ v => ?_,
    fun e f W W' φ v ψ w => ?_⟩
  · change evalModel hLL hη (modelHom hS _) = _
    rw [modelHom_freeEntry]
    obtain ⟨x, hx, rfl⟩ : ∃ x, SingleAt x e ∧ x e = W :=
      ⟨_, singleAt_singleFam e W, singleFam_self e W⟩
    rw [entry_eq_entryAt _ hx]
    exact (evalModel_cls hLL hη x _).trans (edgesValue_entryLegs hx φ v)
  · have h : modelHom hS (RelationAlgebra.mk Γ S (freeProduct S e f W W'
        (Γ.reorder e.1 f.1 W W' ((φ ⊗ₜ[ℂ⟦X⟧] v) ⊗ₜ[ℂ⟦X⟧] (ψ ⊗ₜ[ℂ⟦X⟧] w))))) =
        entryMul hLL e f W W' (Γ.reorder e.1 f.1 W W'
          ((φ ⊗ₜ[ℂ⟦X⟧] v) ⊗ₜ[ℂ⟦X⟧] (ψ ⊗ₜ[ℂ⟦X⟧] w))) :=
      (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (freeModelHom_freeProduct hS e f W W' _)
    refine (congrArg (evalModel hLL hη) h).trans ?_
    rw [← crossingsOp_vertexList W W' hS e f]
    obtain ⟨x, hx, rfl⟩ : ∃ x, SingleAt x e ∧ x e = W :=
      ⟨_, singleAt_singleFam e W, singleFam_self e W⟩
    obtain ⟨y, hy, rfl⟩ : ∃ y, SingleAt y f ∧ y f = W' :=
      ⟨_, singleAt_singleFam f W', singleFam_self f W'⟩
    rw [entryMul_crossings hLL hx hy φ v ψ w, evalModel_cls,
      ← edgesValue_entryLegs hx φ v, ← edgesValue_entryLegs hy ψ w]
    simp only [edgesValue, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun e' _ => TensorProduct.dualDistrib_apply _ _ _ _

end Functional

section Sl2

/-- The weight representations of the quantum group of `sl₂`. -/
abbrev Sl2Rep : Type 1 := HadicWeightRep sl2Lattice sl2Form sl2Root

/-- The vector `j` of the standard basis of the fundamental representation. -/
def fundVec (j : Fin 2) : sl2Fund.M := (Pi.single j 1 : Fin 2 → ℂ⟦X⟧)

/-- The coordinate `i` on the fundamental representation. -/
def fundForm (i : Fin 2) : (dual sl2Fund).M := (LinearMap.proj i : (Fin 2 → ℂ⟦X⟧) →ₗ[ℂ⟦X⟧] ℂ⟦X⟧)

theorem fundVec_zero_mem : fundVec 0 ∈ weightSpace sl2Fund.H LinearMap.id :=
  mem_weightSpace_fundH.2 ⟨Or.inr rfl, Or.inl rfl⟩

theorem fundVec_one_mem : fundVec 1 ∈ weightSpace sl2Fund.H (-LinearMap.id) :=
  mem_weightSpace_fundH.2 ⟨Or.inl rfl, Or.inr rfl⟩

theorem fund_E_zero (i : Unit) : sl2Fund.E i (fundVec 0) = 0 :=
  (sl2Fund_E_apply _).trans (funext fun k => by fin_cases k <;> rfl)

theorem fund_F_zero : sl2Fund.F () (fundVec 0) = fundVec 1 :=
  (sl2Fund_F_apply _).trans (funext fun k => by fin_cases k <;> rfl)

theorem fund_F_one : sl2Fund.F () (fundVec 1) = 0 :=
  (sl2Fund_F_apply _).trans (funext fun k => by fin_cases k <;> rfl)

theorem fundForm_one_mem : fundForm 1 ∈ weightSpace (dual sl2Fund).H LinearMap.id :=
  mem_weightSpace_iff.2 fun x => LinearMap.ext fun v =>
    (congrArg Neg.neg (congrFun (sl2Fund_H_apply x v) 1)).trans (neg_neg _)

theorem fundForm_zero_mem : fundForm 0 ∈ weightSpace (dual sl2Fund).H (-LinearMap.id) :=
  mem_weightSpace_iff.2 fun x => LinearMap.ext fun v =>
    (congrArg Neg.neg (congrFun (sl2Fund_H_apply x v) 0)).trans
      ((neg_mul _ _).symm.trans (congrArg (· * (show Fin 2 → ℂ⟦X⟧ from v) 0) (map_neg C x).symm))

theorem dual_E_one (i : Unit) : (dual sl2Fund).E i (fundForm 1) = 0 :=
  LinearMap.ext fun v =>
    (congrArg Neg.neg (congrFun (sl2Fund_E_apply (sl2Fund.K (-sl2Root i) v)) 1)).trans neg_zero

theorem dual_F_one :
    (dual sl2Fund).F () (fundForm 1) = -((hadicPow (-1) : ℂ⟦X⟧) • fundForm 0) :=
  LinearMap.ext fun v => congrArg Neg.neg
    ((congrFun (sl2Fund_K_root_apply (sl2Fund.F () v)) 1).trans
      (congrArg ((hadicPow (-1) : ℂ⟦X⟧) * ·) (congrFun (sl2Fund_F_apply v) 1)))

theorem dual_F_zero : (dual sl2Fund).F () (fundForm 0) = 0 :=
  LinearMap.ext fun v => (congrArg Neg.neg
    ((congrFun (sl2Fund_K_root_apply (sl2Fund.F () v)) 0).trans
      (congrArg ((hadicPow 1 : ℂ⟦X⟧) * ·) (congrFun (sl2Fund_F_apply v) 0)))).trans
        ((congrArg Neg.neg (mul_zero _)).trans neg_zero)

attribute [local instance] rMatrixBraided

theorem isRMatrixBraiding_sl2 (X Y : Sl2Rep) : IsRMatrixBraiding (β_ X Y).hom :=
  isRMatrixBraiding_braiding sl2Lattice sl2Form sl2Root X Y

section Crossing

variable {X Y : Sl2Rep} {x : X.M} {y : Y.M} (hx : x ∈ weightSpace X.H LinearMap.id)
  (hE : ∀ i, X.E i x = 0)

include hx hE

theorem crossingOp_top_top (hy : y ∈ weightSpace Y.H LinearMap.id) :
    crossingOp X Y (y ⊗ₜ[ℂ⟦X⟧] x) = qHalf • (y ⊗ₜ[ℂ⟦X⟧] x) := by
  refine ((isRMatrixBraiding_sl2 X Y).1 _ _ x y hx hE hy).trans ?_
  rw [pairing_sl2Form, LinearMap.id_apply, one_mul, qHalf]

theorem crossingOp_top_low (hy : y ∈ weightSpace Y.H (-LinearMap.id)) :
    crossingOp X Y (y ⊗ₜ[ℂ⟦X⟧] x) = qHalfInv • (y ⊗ₜ[ℂ⟦X⟧] x) := by
  refine ((isRMatrixBraiding_sl2 X Y).1 _ _ x y hx hE hy).trans ?_
  rw [pairing_sl2Form, LinearMap.id_apply, LinearMap.neg_apply, LinearMap.id_apply, one_mul,
    neg_div, qHalfInv]

theorem crossingOp_low_top (hy : y ∈ weightSpace Y.H LinearMap.id) :
    crossingOp X Y (y ⊗ₜ[ℂ⟦X⟧] X.F () x) = qHalfInv • (y ⊗ₜ[ℂ⟦X⟧] X.F () x +
      ((hadicPow 1 : ℂ⟦X⟧) - (hadicPow (-1) : ℂ⟦X⟧)) • (Y.F () y ⊗ₜ[ℂ⟦X⟧] x)) := by
  refine ((isRMatrixBraiding_sl2 X Y).apply_F_tmul () hx hE hy).trans ?_
  have h1 : pairing sl2Form (LinearMap.id - sl2Root ()) LinearMap.id = -(1 / 2) := by
    rw [pairing_sl2Form, LinearMap.sub_apply, sl2Root_apply, LinearMap.id_apply]
    norm_num
  have h2 : pairing sl2Form LinearMap.id (sl2Root ()) = 1 := by
    rw [pairing_sl2Form, sl2Root_apply, LinearMap.id_apply]
    norm_num
  have h3 : pairing sl2Form LinearMap.id (LinearMap.id - sl2Root ()) = -(1 / 2) := by
    rw [pairing_sl2Form, LinearMap.sub_apply, sl2Root_apply, LinearMap.id_apply]
    norm_num
  rw [h1, h2, h3, smul_add, smul_smul, mul_comm, qHalfInv]

theorem crossingOp_low_low (hy : y ∈ weightSpace Y.H (-LinearMap.id)) (hF : Y.F () y = 0) :
    crossingOp X Y (y ⊗ₜ[ℂ⟦X⟧] X.F () x) = qHalf • (y ⊗ₜ[ℂ⟦X⟧] X.F () x) := by
  refine ((isRMatrixBraiding_sl2 X Y).apply_F_tmul () hx hE hy).trans ?_
  have h1 : pairing sl2Form (LinearMap.id - sl2Root ()) (-LinearMap.id) = 1 / 2 := by
    rw [pairing_sl2Form, LinearMap.sub_apply, sl2Root_apply, LinearMap.neg_apply,
      LinearMap.id_apply]
    norm_num
  rw [h1, hF, TensorProduct.zero_tmul, smul_zero, add_zero, qHalf]

end Crossing

theorem hadicPow_one_mul_neg_one : (hadicPow 1 : ℂ⟦X⟧) * (hadicPow (-1) : ℂ⟦X⟧) = 1 := by
  rw [← Units.val_mul, ← hadicPow_add, add_neg_cancel, hadicPow_zero, Units.val_one]

theorem fundForm_zero_eq :
    fundForm 0 = (-(hadicPow 1 : ℂ⟦X⟧)) • (dual sl2Fund).F () (fundForm 1) := by
  rw [dual_F_one, neg_smul, smul_neg, neg_neg, smul_smul, hadicPow_one_mul_neg_one, one_smul]

/-- The products of two entries of the fundamental representation. -/
def pairBasis (i j k l : Fin 2) : EntrySpace sl2Fund ⊗[ℂ⟦X⟧] EntrySpace sl2Fund :=
  (fundForm i ⊗ₜ[ℂ⟦X⟧] fundVec j) ⊗ₜ[ℂ⟦X⟧] (fundForm k ⊗ₜ[ℂ⟦X⟧] fundVec l)

theorem form_form_same (i : Fin 2) :
    crossingOp (dual sl2Fund) (dual sl2Fund) (fundForm i ⊗ₜ[ℂ⟦X⟧] fundForm i) =
      qHalf • (fundForm i ⊗ₜ[ℂ⟦X⟧] fundForm i) := by
  match i with
  | 0 =>
    have h := congrArg ((-(hadicPow 1 : ℂ⟦X⟧)) • ·)
      (crossingOp_low_low fundForm_one_mem dual_E_one fundForm_zero_mem dual_F_zero)
    have h0 : fundForm 0 ⊗ₜ[ℂ⟦X⟧] fundForm 0 = (-(hadicPow 1 : ℂ⟦X⟧)) •
        (fundForm 0 ⊗ₜ[ℂ⟦X⟧] (dual sl2Fund).F () (fundForm 1)) := by
      rw [← TensorProduct.tmul_smul, ← fundForm_zero_eq]
    rw [h0, map_smul]
    exact h.trans (smul_comm _ _ _)
  | 1 => exact crossingOp_top_top fundForm_one_mem dual_E_one fundForm_one_mem

theorem form_form_one_zero :
    crossingOp (dual sl2Fund) (dual sl2Fund) (fundForm 1 ⊗ₜ[ℂ⟦X⟧] fundForm 0) =
      qHalfInv • (fundForm 1 ⊗ₜ[ℂ⟦X⟧] fundForm 0 +
        ((hadicPow 1 : ℂ⟦X⟧) - (hadicPow (-1) : ℂ⟦X⟧)) •
          (fundForm 0 ⊗ₜ[ℂ⟦X⟧] fundForm 1)) := by
  have h := congrArg ((-(hadicPow 1 : ℂ⟦X⟧)) • ·)
    (crossingOp_low_top fundForm_one_mem dual_E_one fundForm_one_mem)
  have h0 : fundForm 1 ⊗ₜ[ℂ⟦X⟧] fundForm 0 = (-(hadicPow 1 : ℂ⟦X⟧)) •
      (fundForm 1 ⊗ₜ[ℂ⟦X⟧] (dual sl2Fund).F () (fundForm 1)) := by
    rw [← TensorProduct.tmul_smul, ← fundForm_zero_eq]
  have h1 : fundForm 0 ⊗ₜ[ℂ⟦X⟧] fundForm 1 = (-(hadicPow 1 : ℂ⟦X⟧)) •
      ((dual sl2Fund).F () (fundForm 1) ⊗ₜ[ℂ⟦X⟧] fundForm 1) := by
    rw [TensorProduct.smul_tmul', ← fundForm_zero_eq]
  rw [h0, h1, map_smul]
  refine h.trans ?_
  rw [smul_comm, smul_add, smul_comm (-(hadicPow 1 : ℂ⟦X⟧)) (_ - _)]

theorem form_vec_one_one :
    crossingOp sl2Fund (dual sl2Fund) (fundForm 1 ⊗ₜ[ℂ⟦X⟧] fundVec 1) =
      qHalfInv • (fundForm 1 ⊗ₜ[ℂ⟦X⟧] fundVec 1 +
        (-(((hadicPow 1 : ℂ⟦X⟧) - (hadicPow (-1) : ℂ⟦X⟧)) * (hadicPow (-1) : ℂ⟦X⟧))) •
          (fundForm 0 ⊗ₜ[ℂ⟦X⟧] fundVec 0)) := by
  have h := crossingOp_low_top fundVec_zero_mem fund_E_zero fundForm_one_mem
  rw [fund_F_zero, dual_F_one, TensorProduct.neg_tmul, smul_neg,
    ← TensorProduct.smul_tmul', smul_smul, ← neg_smul] at h
  exact h

theorem vec_vec_zero_one :
    crossingOp sl2Fund sl2Fund (fundVec 0 ⊗ₜ[ℂ⟦X⟧] fundVec 1) =
      qHalfInv • (fundVec 0 ⊗ₜ[ℂ⟦X⟧] fundVec 1 +
        ((hadicPow 1 : ℂ⟦X⟧) - (hadicPow (-1) : ℂ⟦X⟧)) •
          (fundVec 1 ⊗ₜ[ℂ⟦X⟧] fundVec 0)) := by
  have h := crossingOp_low_top fundVec_zero_mem fund_E_zero fundVec_zero_mem
  rw [fund_F_zero] at h
  exact h

theorem targetTarget_same (i j l : Fin 2) :
    legCrossing sl2Fund sl2Fund true true (pairBasis i j i l) = qHalf • pairBasis i j i l := by
  simp [legCrossing, pairBasis, form_form_same i, TensorProduct.smul_tmul']

theorem targetTarget_zero_one (j l : Fin 2) :
    legCrossing sl2Fund sl2Fund true true (pairBasis 0 j 1 l) = qHalfInv • pairBasis 0 j 1 l := by
  simp [legCrossing, pairBasis,
    crossingOp_top_low fundForm_one_mem dual_E_one fundForm_zero_mem,
    TensorProduct.smul_tmul']

theorem targetTarget_one_zero (j l : Fin 2) :
    legCrossing sl2Fund sl2Fund true true (pairBasis 1 j 0 l) =
      qHalfInv • (pairBasis 1 j 0 l +
        ((hadicPow 1 : ℂ⟦X⟧) - (hadicPow (-1) : ℂ⟦X⟧)) • pairBasis 0 j 1 l) := by
  simp [legCrossing, pairBasis, form_form_one_zero, TensorProduct.smul_tmul',
    TensorProduct.add_tmul]

theorem targetSource_one_zero (j k : Fin 2) :
    legCrossing sl2Fund sl2Fund true false (pairBasis 1 j k 0) = qHalf • pairBasis 1 j k 0 := by
  simp [legCrossing, pairBasis,
    crossingOp_top_top fundVec_zero_mem fund_E_zero fundForm_one_mem,
    TensorProduct.smul_tmul']

theorem targetSource_zero_zero (j k : Fin 2) :
    legCrossing sl2Fund sl2Fund true false (pairBasis 0 j k 0) =
      qHalfInv • pairBasis 0 j k 0 := by
  simp [legCrossing, pairBasis,
    crossingOp_top_low fundVec_zero_mem fund_E_zero fundForm_zero_mem,
    TensorProduct.smul_tmul']

theorem targetSource_zero_one (j k : Fin 2) :
    legCrossing sl2Fund sl2Fund true false (pairBasis 0 j k 1) = qHalf • pairBasis 0 j k 1 := by
  have h := crossingOp_low_low fundVec_zero_mem fund_E_zero fundForm_zero_mem dual_F_zero
  rw [fund_F_zero] at h
  simp [legCrossing, pairBasis, h, TensorProduct.smul_tmul']

theorem targetSource_one_one (j k : Fin 2) :
    legCrossing sl2Fund sl2Fund true false (pairBasis 1 j k 1) =
      qHalfInv • (pairBasis 1 j k 1 +
        (-(((hadicPow 1 : ℂ⟦X⟧) - (hadicPow (-1) : ℂ⟦X⟧)) * (hadicPow (-1) : ℂ⟦X⟧))) •
          pairBasis 0 j k 0) := by
  simp [legCrossing, pairBasis, form_vec_one_one, TensorProduct.smul_tmul',
    TensorProduct.add_tmul, -neg_smul]

theorem sourceSource_zero_zero (i k : Fin 2) :
    legCrossing sl2Fund sl2Fund false false (pairBasis i 0 k 0) = qHalf • pairBasis i 0 k 0 := by
  simp [legCrossing, pairBasis,
    crossingOp_top_top fundVec_zero_mem fund_E_zero fundVec_zero_mem]

theorem sourceSource_one_zero (i k : Fin 2) :
    legCrossing sl2Fund sl2Fund false false (pairBasis i 1 k 0) =
      qHalfInv • pairBasis i 1 k 0 := by
  simp [legCrossing, pairBasis,
    crossingOp_top_low fundVec_zero_mem fund_E_zero fundVec_one_mem]

theorem sourceSource_one_one (i k : Fin 2) :
    legCrossing sl2Fund sl2Fund false false (pairBasis i 1 k 1) = qHalf • pairBasis i 1 k 1 := by
  have h := crossingOp_low_low fundVec_zero_mem fund_E_zero fundVec_one_mem fund_F_one
  rw [fund_F_zero] at h
  simp [legCrossing, pairBasis, h]

theorem sourceSource_zero_one (i k : Fin 2) :
    legCrossing sl2Fund sl2Fund false false (pairBasis i 0 k 1) =
      qHalfInv • (pairBasis i 0 k 1 +
        ((hadicPow 1 : ℂ⟦X⟧) - (hadicPow (-1) : ℂ⟦X⟧)) • pairBasis i 1 k 0) := by
  simp [legCrossing, pairBasis, vec_vec_zero_one, TensorProduct.tmul_add]

/-- The invariant vector `q v₀ ⊗ v₁ - v₁ ⊗ v₀` of the tensor square. -/
def invariantVec : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧) :=
  (hadicPow 1 : ℂ⟦X⟧) • (Pi.single 0 1 ⊗ₜ[ℂ⟦X⟧] Pi.single 1 1) -
    Pi.single 1 1 ⊗ₜ[ℂ⟦X⟧] Pi.single 0 1

theorem tensorH_invariantVec (x : ℂ) :
    (TensorProduct.map (fundH x) 1 + TensorProduct.map 1 (fundH x) :
      Module.End ℂ⟦X⟧ ((Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧))) invariantVec = 0 := by
  refine fundCoord_ext ?_ ?_ ?_ ?_ <;> simp [invariantVec, fundCoord_tmul, fundH_apply]

theorem tensorE_invariantVec :
    (TensorProduct.map fundE (fundK (sl2Root ())) + TensorProduct.map 1 fundE :
      Module.End ℂ⟦X⟧ ((Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧))) invariantVec = 0 := by
  refine fundCoord_ext ?_ ?_ ?_ ?_ <;>
  simp [invariantVec, fundCoord_tmul, fundE_apply, fundK_root_apply, hadicPow_one_eq]

theorem tensorF_invariantVec :
    (TensorProduct.map fundF 1 + TensorProduct.map (fundK (-sl2Root ())) fundF :
      Module.End ℂ⟦X⟧ ((Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧))) invariantVec = 0 := by
  refine fundCoord_ext ?_ ?_ ?_ ?_ <;>
  simp [invariantVec, fundCoord_tmul, fundF_apply, fundK_neg_root_apply, hadicPow_one_eq]

/-- The invariant vector as a map from the trivial representation. -/
def singlet : trivial sl2Lattice sl2Form sl2Root ⟶ sl2Fund ⊗ sl2Fund where
  hom := LinearMap.toSpanSingleton ℂ⟦X⟧ ((Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) invariantVec
  comm_H x := LinearMap.ext_ring <|
    (map_zero (LinearMap.toSpanSingleton ℂ⟦X⟧ _ invariantVec)).trans <| Eq.symm <|
      (congrArg _ (one_smul ℂ⟦X⟧ invariantVec)).trans (tensorH_invariantVec x)
  comm_E _ := LinearMap.ext_ring <|
    (map_zero (LinearMap.toSpanSingleton ℂ⟦X⟧ _ invariantVec)).trans <| Eq.symm <|
      (congrArg _ (one_smul ℂ⟦X⟧ invariantVec)).trans tensorE_invariantVec
  comm_F _ := LinearMap.ext_ring <|
    (map_zero (LinearMap.toSpanSingleton ℂ⟦X⟧ _ invariantVec)).trans <| Eq.symm <|
      (congrArg _ (one_smul ℂ⟦X⟧ invariantVec)).trans tensorF_invariantVec

/-- The invariant form `v ⊗ w ↦ v 0 * w 1 - q⁻¹ * v 1 * w 0` on the tensor square. -/
def invariantForm : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧) →ₗ[ℂ⟦X⟧] ℂ⟦X⟧ :=
  fundCoord 0 1 - (hadicPow (-1) : ℂ⟦X⟧) • fundCoord 1 0

theorem invariantForm_comp_H (x : ℂ) :
    invariantForm ∘ₗ (TensorProduct.map (fundH x) 1 + TensorProduct.map 1 (fundH x) :
      Module.End ℂ⟦X⟧ ((Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧))) = 0 := by
  refine TensorProduct.ext' fun v w => ?_
  simp [invariantForm, fundCoord_tmul, fundH_apply]
  ring

theorem invariantForm_comp_E :
    invariantForm ∘ₗ (TensorProduct.map fundE (fundK (sl2Root ())) + TensorProduct.map 1 fundE :
      Module.End ℂ⟦X⟧ ((Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧))) = 0 := by
  refine TensorProduct.ext' fun v w => ?_
  simp [invariantForm, fundCoord_tmul, fundE_apply, fundK_root_apply, hadicPow_neg_one_eq]
  ring

theorem invariantForm_comp_F :
    invariantForm ∘ₗ (TensorProduct.map fundF 1 + TensorProduct.map (fundK (-sl2Root ())) fundF :
      Module.End ℂ⟦X⟧ ((Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧))) = 0 := by
  refine TensorProduct.ext' fun v w => ?_
  simp [invariantForm, fundCoord_tmul, fundF_apply, fundK_neg_root_apply, hadicPow_neg_one_eq]
  ring

/-- The invariant form as a map to the trivial representation. -/
def cosinglet : sl2Fund ⊗ sl2Fund ⟶ trivial sl2Lattice sl2Form sl2Root where
  hom := invariantForm
  comm_H := invariantForm_comp_H
  comm_E _ := invariantForm_comp_E
  comm_F _ := invariantForm_comp_F

section Relations

variable {V H : Type} [Finite V] [Finite H] {Γ : CiliatedGraph V H} {S : Set H}
  {hS : Γ.IsOrientation S} {e f : S}

variable (hS e f) in
/-- The products of an entry of `e` and one of `f` in the fundamental representation. -/
def pairProduct : EntrySpace sl2Fund ⊗[ℂ⟦X⟧] EntrySpace sl2Fund →ₗ[ℂ⟦X⟧]
    graphAlgebra Γ hS sl2Lattice sl2Form sl2Root :=
  (RelationAlgebra.mk Γ S).toLinearMap ∘ₗ freeProduct S e f sl2Fund sl2Fund

variable (hS e) in
/-- The entries of the holonomy in the tensor square of the fundamental representation. -/
def squareEntry : Module.Dual ℂ⟦X⟧ (sl2Fund.M ⊗[ℂ⟦X⟧] sl2Fund.M) →ₗ[ℂ⟦X⟧]
    sl2Fund.M ⊗[ℂ⟦X⟧] sl2Fund.M →ₗ[ℂ⟦X⟧] graphAlgebra Γ hS sl2Lattice sl2Form sl2Root :=
  Γ.holonomyEntry hS e (sl2Fund ⊗ sl2Fund)

theorem pairProduct_pairBasis {x y : Fin 2 → Fin 2 → graphAlgebra Γ hS sl2Lattice sl2Form sl2Root}
    (hx : ∀ i j, Γ.holonomyEntry hS e sl2Fund (fundForm i) (fundVec j) = x i j)
    (hy : ∀ i j, Γ.holonomyEntry hS f sl2Fund (fundForm i) (fundVec j) = y i j)
    (i j k l : Fin 2) : pairProduct hS e f (pairBasis i j k l) = x i j * y k l := by
  rw [← hx, ← hy]
  exact map_mul (RelationAlgebra.mk Γ S) _ _

theorem pairProduct_reorder (i j k l : Fin 2) :
    pairProduct hS e e (Γ.reorder e.1 e.1 sl2Fund sl2Fund (pairBasis i j k l)) =
      squareEntry hS e (TensorProduct.dualDistrib ℂ⟦X⟧ sl2Fund.M sl2Fund.M
        (fundForm i ⊗ₜ[ℂ⟦X⟧] fundForm k)) (fundVec j ⊗ₜ[ℂ⟦X⟧] fundVec l) :=
  RingQuot.mkAlgHom_rel ℂ⟦X⟧ (Or.inr (Or.inr (Or.inl
    ⟨e, sl2Fund, sl2Fund, fundForm i, fundVec j, fundForm k, fundVec l, rfl, rfl⟩)))

/-- The exchange relation of two edges. -/
theorem pairProduct_exchange (hef : e ≠ f) (i j k l : Fin 2) :
    pairProduct hS e f (Γ.reorder e.1 f.1 sl2Fund sl2Fund (pairBasis i j k l)) =
      pairProduct hS f e (Γ.reorder f.1 e.1 sl2Fund sl2Fund (pairBasis k l i j)) :=
  RingQuot.mkAlgHom_rel ℂ⟦X⟧ (Or.inr (Or.inr (Or.inr
    ⟨e, f, hef, sl2Fund, sl2Fund, _, _, rfl, rfl⟩)))

theorem holonomyEntry_natural {W W' : Sl2Rep} (g : W ⟶ W') (φ : Module.Dual ℂ⟦X⟧ W'.M)
    (v : W.M) :
    Γ.holonomyEntry hS e W (LinearMap.dualMap g.hom φ) v = Γ.holonomyEntry hS e W' φ (g.hom v) :=
  RingQuot.mkAlgHom_rel ℂ⟦X⟧ (Or.inl ⟨e, W, W', g, φ, v, rfl, rfl⟩)

theorem holonomyEntry_trivial (φ : Module.Dual ℂ⟦X⟧ ℂ⟦X⟧) (v : ℂ⟦X⟧) :
    Γ.holonomyEntry hS e (trivial sl2Lattice sl2Form sl2Root) φ v = algebraMap ℂ⟦X⟧ _ (φ v) :=
  have h : RelationAlgebra.mk Γ S (freeEntry S e (trivial sl2Lattice sl2Form sl2Root)
      (φ ⊗ₜ[ℂ⟦X⟧] v)) = RelationAlgebra.mk Γ S (algebraMap ℂ⟦X⟧ _ (φ v)) :=
    RingQuot.mkAlgHom_rel ℂ⟦X⟧ (Or.inr (Or.inl ⟨e, φ, v, rfl, rfl⟩))
  h.trans (AlgHom.commutes _ _)

/-- The entries at the invariant vector are scalars. -/
theorem squareEntry_invariantVec (φ : Module.Dual ℂ⟦X⟧ (sl2Fund.M ⊗[ℂ⟦X⟧] sl2Fund.M)) :
    squareEntry hS e φ invariantVec = algebraMap ℂ⟦X⟧ _ (φ invariantVec) := by
  have h1 : singlet.hom (1 : ℂ⟦X⟧) = invariantVec := one_smul ℂ⟦X⟧ invariantVec
  rw [← h1]
  exact (holonomyEntry_natural singlet φ _).symm.trans (holonomyEntry_trivial _ _)

/-- The entries at the invariant form are scalars. -/
theorem squareEntry_invariantForm (v : sl2Fund.M ⊗[ℂ⟦X⟧] sl2Fund.M) :
    squareEntry hS e invariantForm v = algebraMap ℂ⟦X⟧ _ (invariantForm v) :=
  (holonomyEntry_natural cosinglet LinearMap.id v).trans (holonomyEntry_trivial _ _)

/-- The relations of the invariant vector. -/
theorem singlet_relation (i k : Fin 2) :
    (hadicPow 1 : ℂ⟦X⟧) •
        pairProduct hS e e (Γ.reorder e.1 e.1 sl2Fund sl2Fund (pairBasis i 0 k 1)) -
      pairProduct hS e e (Γ.reorder e.1 e.1 sl2Fund sl2Fund (pairBasis i 1 k 0)) =
        algebraMap ℂ⟦X⟧ _ (fundCoord i k invariantVec) := by
  rw [pairProduct_reorder, pairProduct_reorder, ← map_smul, ← map_sub]
  refine (squareEntry_invariantVec _).trans (congrArg _ ?_)
  exact LinearMap.congr_fun (g := fundCoord i k)
    (TensorProduct.ext' fun v w => (fundCoord_tmul i k v w).symm) invariantVec

/-- The relations of the invariant form. -/
theorem cosinglet_relation (j l : Fin 2) :
    pairProduct hS e e (Γ.reorder e.1 e.1 sl2Fund sl2Fund (pairBasis 0 j 1 l)) -
      (hadicPow (-1) : ℂ⟦X⟧) •
        pairProduct hS e e (Γ.reorder e.1 e.1 sl2Fund sl2Fund (pairBasis 1 j 0 l)) =
      algebraMap ℂ⟦X⟧ _ (invariantForm (fundVec j ⊗ₜ[ℂ⟦X⟧] fundVec l)) := by
  let L := (squareEntry hS e).flip (fundVec j ⊗ₜ[ℂ⟦X⟧] fundVec l)
  let a : Module.Dual ℂ⟦X⟧ (sl2Fund.M ⊗[ℂ⟦X⟧] sl2Fund.M) :=
    TensorProduct.dualDistrib ℂ⟦X⟧ sl2Fund.M sl2Fund.M (fundForm 0 ⊗ₜ[ℂ⟦X⟧] fundForm 1)
  let b : Module.Dual ℂ⟦X⟧ (sl2Fund.M ⊗[ℂ⟦X⟧] sl2Fund.M) :=
    TensorProduct.dualDistrib ℂ⟦X⟧ sl2Fund.M sl2Fund.M (fundForm 1 ⊗ₜ[ℂ⟦X⟧] fundForm 0)
  have hab : a - (hadicPow (-1) : ℂ⟦X⟧) • b = invariantForm := TensorProduct.ext' fun v w =>
    congrArg₂ (fun x y => x - (hadicPow (-1) : ℂ⟦X⟧) * y) (fundCoord_tmul 0 1 v w).symm
      (fundCoord_tmul 1 0 v w).symm
  have h : L (a - (hadicPow (-1) : ℂ⟦X⟧) • b) = L a - (hadicPow (-1) : ℂ⟦X⟧) • L b := by
    rw [map_sub, map_smul]
  rw [pairProduct_reorder, pairProduct_reorder]
  exact h.symm.trans ((congrArg L hab).trans (squareEntry_invariantForm _))

/-- There is a linear form that vanishes where the products of two entries do and is `1` on the
sorted products of diagonal entries. -/
theorem exists_pairForm (hS : Γ.IsOrientation S) (e f : S) :
    ∃ ε : EntrySpace sl2Fund ⊗[ℂ⟦X⟧] EntrySpace sl2Fund →ₗ[ℂ⟦X⟧] ℂ⟦X⟧,
      (∀ z, pairProduct hS e f z = 0 → ε z = 0) ∧
      ∀ i k, ε (Γ.reorder e.1 f.1 sl2Fund sl2Fund (pairBasis i i k k)) = 1 := by
  obtain ⟨ε, -, h⟩ := exists_linearForm_entry (Λ := sl2Lattice) (B := sl2Form) (α := sl2Root) hS
  have h1 : ∀ i : Fin 2, (LinearMap.proj i : (Fin 2 → ℂ⟦X⟧) →ₗ[ℂ⟦X⟧] ℂ⟦X⟧) (Pi.single i 1) = 1 :=
    fun i => Pi.single_eq_same i 1
  exact ⟨ε ∘ₗ (RelationAlgebra.mk Γ S).toLinearMap ∘ₗ freeProduct S e f sl2Fund sl2Fund,
    fun z hz => (congrArg ε hz).trans (map_zero ε),
    fun i k => (h e f sl2Fund sl2Fund (fundForm i) (fundVec i) (fundForm k)
      (fundVec k)).trans ((congrArg₂ (· * ·) (h1 i) (h1 k)).trans (one_mul 1))⟩

theorem fundCoord_invariantVec :
    fundCoord 0 0 invariantVec = 0 ∧ fundCoord 0 1 invariantVec = (hadicPow 1 : ℂ⟦X⟧) ∧
      fundCoord 1 0 invariantVec = -1 ∧ fundCoord 1 1 invariantVec = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [invariantVec, fundCoord_tmul]

theorem invariantForm_fundVec :
    invariantForm (fundVec 0 ⊗ₜ[ℂ⟦X⟧] fundVec 0) = 0 ∧
      invariantForm (fundVec 0 ⊗ₜ[ℂ⟦X⟧] fundVec 1) = 1 ∧
      invariantForm (fundVec 1 ⊗ₜ[ℂ⟦X⟧] fundVec 0) = -(hadicPow (-1) : ℂ⟦X⟧) ∧
      invariantForm (fundVec 1 ⊗ₜ[ℂ⟦X⟧] fundVec 1) = 0 := by
  have h : ∀ v w : Fin 2 → ℂ⟦X⟧, invariantForm (v ⊗ₜ[ℂ⟦X⟧] w) =
      v 0 * w 1 - (hadicPow (-1) : ℂ⟦X⟧) * (v 1 * w 0) := fun v w => by
    simp [invariantForm, fundCoord_tmul]
  refine ⟨(h _ _).trans ?_, (h _ _).trans ?_, (h _ _).trans ?_, (h _ _).trans ?_⟩ <;>
  simp [fundVec]

theorem qHalf_sq_sub_ne_zero : qHalf * qHalf - qHalfInv * qHalfInv ≠ 0 := fun h => by
  rw [← hadicPow_one_eq, ← hadicPow_neg_one_eq] at h
  exact absurd (hadicPow_coe_injective (sub_eq_zero.1 h)) (by norm_num)

/-- **Quantum matrices**: the entries of the holonomy of an edge between two vertices in the
fundamental representation of quantum `sl₂`. -/
theorem sl2Entries_segment (hl : Γ.crossingList e.1 e.1 = [(true, true)])
    {u : Fin 2 → Fin 2 → graphAlgebra Γ hS sl2Lattice sl2Form sl2Root}
    (hu : ∀ i j, Γ.holonomyEntry hS e sl2Fund (fundForm i) (fundVec j) = u i j) :
    u 0 1 * u 0 0 = (hadicPow 1 : ℂ⟦X⟧) • (u 0 0 * u 0 1) ∧
      u 1 1 * u 1 0 = (hadicPow 1 : ℂ⟦X⟧) • (u 1 0 * u 1 1) ∧
      u 0 0 * u 1 0 = (hadicPow 1 : ℂ⟦X⟧) • (u 1 0 * u 0 0) ∧
      u 0 1 * u 1 1 = (hadicPow 1 : ℂ⟦X⟧) • (u 1 1 * u 0 1) ∧
      u 0 0 * u 1 1 = u 1 1 * u 0 0 ∧
      u 0 1 * u 1 0 = u 1 0 * u 0 1 +
        ((hadicPow 1 : ℂ⟦X⟧) - (hadicPow (-1) : ℂ⟦X⟧)) • (u 0 0 * u 1 1) ∧
      (hadicPow 1 : ℂ⟦X⟧) • (u 0 0 * u 1 1) - u 0 1 * u 1 0 =
        (hadicPow (3 / 2) : ℂ⟦X⟧) • (1 : graphAlgebra Γ hS sl2Lattice sl2Form sl2Root) ∧
      u 0 1 * u 1 0 ≠ u 1 0 * u 0 1 := by
  have hr : Γ.reorder e.1 e.1 sl2Fund sl2Fund = legCrossing sl2Fund sl2Fund true true := by
    simp [reorder, hl]
  have hs := singlet_relation (hS := hS) (e := e)
  have hc := cosinglet_relation (hS := hS) (e := e)
  obtain ⟨v00, v01, v10, v11⟩ := fundCoord_invariantVec
  obtain ⟨w00, w01, w10, w11⟩ := invariantForm_fundVec
  rw [hr] at hs hc
  have h00 := hs 0 0
  have h11 := hs 1 1
  have h01 := hs 0 1
  have h10 := hs 1 0
  have b00 := hc 0 0
  have b11 := hc 1 1
  have b10 := hc 1 0
  have hp := pairProduct_pairBasis hu hu
  simp only [targetTarget_same, targetTarget_zero_one, targetTarget_one_zero, map_smul,
    map_add, hp, v00, v01, v10, v11, w00, w10, w11, map_zero,
    Algebra.algebraMap_eq_smul_one, hadicPow_one_eq, hadicPow_neg_one_eq]
    at h00 h11 h01 h10 b00 b11 b10
  have h8 : (hadicPow (3 / 2) : ℂ⟦X⟧) = qHalf * qHalf * qHalf := by
    rw [qHalf, ← hadicPow_add_coe, ← hadicPow_add_coe]
    norm_num
  rw [hadicPow_one_eq, hadicPow_neg_one_eq, h8]
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ :=
    segment_algebra qHalf_mul_qHalfInv h00 h11 h01 h10 b00 b11 b10
  refine ⟨r1, r2, r3, r4, r5, r6, r7, fun h => ?_⟩
  obtain ⟨ε, hε, h1⟩ := exists_pairForm hS e e
  have h2 := hε ((qHalf * qHalf - qHalfInv * qHalfInv) • pairBasis 0 0 1 1) (by
    rw [map_smul, hp]
    exact add_eq_left.1 (r6.symm.trans h))
  have h3 := h1 0 1
  rw [hr, targetTarget_zero_one, map_smul] at h3
  rw [map_smul, smul_eq_mul, mul_eq_zero] at h2
  rcases h2 with h2 | h2
  · exact qHalf_sq_sub_ne_zero h2
  · rw [h2, smul_zero] at h3
    exact zero_ne_one h3

/-- **Reflection equation**: the entries of the holonomy of a loop that leaves before it arrives,
in the fundamental representation of quantum `sl₂`. Their trace is central. -/
theorem sl2Entries_loop (hl : Γ.crossingList e.1 e.1 = [(true, true), (true, false)])
    {u : Fin 2 → Fin 2 → graphAlgebra Γ hS sl2Lattice sl2Form sl2Root}
    (hu : ∀ i j, Γ.holonomyEntry hS e sl2Fund (fundForm i) (fundVec j) = u i j) :
    u 0 1 * u 0 0 = (hadicPow 2 : ℂ⟦X⟧) • (u 0 0 * u 0 1) ∧
      u 0 0 * u 1 0 = (hadicPow 2 : ℂ⟦X⟧) • (u 1 0 * u 0 0) ∧
      (∀ i j, (u 0 0 + u 1 1) * u i j = u i j * (u 0 0 + u 1 1)) ∧
      u 0 1 * u 1 0 = u 1 0 * u 0 1 + ((hadicPow 2 : ℂ⟦X⟧) - 1) • (u 0 0 * u 1 1) -
        (1 - (hadicPow (-2) : ℂ⟦X⟧)) • (u 0 0 * u 0 0) ∧
      (hadicPow 2 : ℂ⟦X⟧) • (u 0 0 * u 1 1) - u 0 1 * u 1 0 =
        (hadicPow 2 : ℂ⟦X⟧) • (1 : graphAlgebra Γ hS sl2Lattice sl2Form sl2Root) ∧
      u 0 1 * u 1 0 ≠ u 1 0 * u 0 1 := by
  have hr : ∀ z, Γ.reorder e.1 e.1 sl2Fund sl2Fund z = legCrossing sl2Fund sl2Fund true false
      (legCrossing sl2Fund sl2Fund true true z) := fun z => by
    simp [reorder, hl]
  have hs := singlet_relation (hS := hS) (e := e)
  have hc := cosinglet_relation (hS := hS) (e := e)
  obtain ⟨v00, v01, v10, v11⟩ := fundCoord_invariantVec
  obtain ⟨w00, w01, w10, w11⟩ := invariantForm_fundVec
  simp only [hr] at hs hc
  have h00 := hs 0 0
  have h11 := hs 1 1
  have h01 := hs 0 1
  have h10 := hs 1 0
  have b00 := hc 0 0
  have b11 := hc 1 1
  have b10 := hc 1 0
  have hp := pairProduct_pairBasis hu hu
  simp only [targetTarget_same, targetTarget_zero_one, targetTarget_one_zero, map_smul,
    map_add, targetSource_one_zero, targetSource_zero_zero, targetSource_zero_one,
    targetSource_one_one, hp, v00, v01, v10, v11, w00, w10, w11, map_zero,
    Algebra.algebraMap_eq_smul_one, hadicPow_one_eq, hadicPow_neg_one_eq]
    at h00 h11 h01 h10 b00 b11 b10
  obtain ⟨r1, r2, r3, r6, r7⟩ := loop_algebra qHalf_mul_qHalfInv h00 h11 h01 h10 b00 b11 b10
  have h8 : (hadicPow 2 : ℂ⟦X⟧) = qHalf ^ 4 := by
    rw [qHalf, ← Units.val_pow_eq_pow_val, pow_succ, pow_succ, pow_two, ← hadicPow_add,
      ← hadicPow_add, ← hadicPow_add]
    norm_num
  have h9 : (hadicPow (-2) : ℂ⟦X⟧) = qHalfInv ^ 4 := by
    rw [qHalfInv, ← Units.val_pow_eq_pow_val, pow_succ, pow_succ, pow_two, ← hadicPow_add,
      ← hadicPow_add, ← hadicPow_add]
    norm_num
  rw [h8, h9]
  refine ⟨r1, r2, r3, r6, r7, fun h => ?_⟩
  obtain ⟨ε, hε, h1⟩ := exists_pairForm hS e e
  have h2 := hε ((qHalf ^ 4 - 1) • pairBasis 0 0 1 1 - (1 - qHalfInv ^ 4) • pairBasis 0 0 0 0) (by
    rw [map_sub, map_smul, map_smul, hp, hp]
    rw [add_sub_assoc] at r6
    exact add_eq_left.1 (r6.symm.trans h))
  have h3 := h1 0 1
  have h4 := h1 0 0
  rw [hr, targetTarget_zero_one, map_smul, targetSource_zero_one, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul] at h3
  rw [hr, targetTarget_same, map_smul, targetSource_zero_zero, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul] at h4
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h2
  exact qHalf_sq_sub_ne_zero (eq_zero_of_loop qHalf_mul_qHalfInv h2 h3 h4)

/-- **Linked loops**: entries of the holonomies of two linked loops that leave before they arrive,
in the fundamental representation of quantum `sl₂`. -/
theorem sl2Entries_linked (hef : e ≠ f) (hl : Γ.crossingList e.1 f.1 = [(true, false)])
    (hl' : Γ.crossingList f.1 e.1 = [(true, true), (false, false), (true, false)])
    {x y : Fin 2 → Fin 2 → graphAlgebra Γ hS sl2Lattice sl2Form sl2Root}
    (hx : ∀ i j, Γ.holonomyEntry hS e sl2Fund (fundForm i) (fundVec j) = x i j)
    (hy : ∀ i j, Γ.holonomyEntry hS f sl2Fund (fundForm i) (fundVec j) = y i j) :
    x 0 0 * y 0 0 = (hadicPow 1 : ℂ⟦X⟧) • (y 0 0 * x 0 0) ∧
      x 0 1 * y 0 1 = (hadicPow 1 : ℂ⟦X⟧) • (y 0 1 * x 0 1) ∧
      y 0 1 * x 0 0 = (hadicPow 1 : ℂ⟦X⟧) • (x 0 0 * y 0 1) ∧
      y 0 0 * x 1 0 = (hadicPow 1 : ℂ⟦X⟧) • (x 1 0 * y 0 0) ∧
      x 0 1 * y 0 0 = (hadicPow 1 : ℂ⟦X⟧) • (y 0 0 * x 0 1) +
        ((hadicPow 1 : ℂ⟦X⟧) - (hadicPow (-1) : ℂ⟦X⟧)) • (y 0 1 * x 0 0) ∧
      y 0 1 * x 1 0 = (hadicPow 1 : ℂ⟦X⟧) • (x 1 0 * y 0 1) -
        ((hadicPow 1 : ℂ⟦X⟧) - (hadicPow (-1) : ℂ⟦X⟧)) • (x 0 0 * y 0 0) ∧
      x 0 0 * y 0 0 ≠ y 0 0 * x 0 0 := by
  have hr : ∀ z, Γ.reorder e.1 f.1 sl2Fund sl2Fund z = legCrossing sl2Fund sl2Fund true false z :=
    fun z => by simp [reorder, hl]
  have hr' : ∀ z, Γ.reorder f.1 e.1 sl2Fund sl2Fund z = legCrossing sl2Fund sl2Fund true false
      (legCrossing sl2Fund sl2Fund false false (legCrossing sl2Fund sl2Fund true true z)) :=
    fun z => by simp [reorder, hl']
  have h := pairProduct_exchange (hS := hS) hef
  simp only [hr, hr'] at h
  have h1 := h 0 0 0 0
  have h2 := h 0 1 0 1
  have h3 := h 0 0 0 1
  have h4 := h 1 0 0 0
  have h5 := h 0 1 0 0
  have h6 := h 1 0 0 1
  have hp := pairProduct_pairBasis hx hy
  have hp' := pairProduct_pairBasis hy hx
  simp only [targetTarget_same, targetTarget_zero_one, map_smul, map_add,
    targetSource_one_zero, targetSource_zero_zero, targetSource_zero_one,
    targetSource_one_one, sourceSource_zero_zero, sourceSource_one_zero,
    sourceSource_one_one, sourceSource_zero_one, hp, hp',
    hadicPow_one_eq, hadicPow_neg_one_eq] at h1 h2 h3 h4 h5 h6
  rw [hadicPow_one_eq, hadicPow_neg_one_eq]
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := linked_algebra qHalf_mul_qHalfInv h1 h2 h3 h4 h5 h6
  refine ⟨r1, r2, r3, r4, r5, r6, fun h => ?_⟩
  obtain ⟨ε, hε, h1⟩ := exists_pairForm hS e f
  have h2 := hε ((qHalf * qHalf - 1) • pairBasis 0 0 0 0) (by
    rw [map_smul, hp, sub_smul, one_smul, sub_eq_zero]
    exact (congrArg _ h).trans r1.symm)
  have h3 := h1 0 0
  rw [hr, targetSource_zero_zero, map_smul, smul_eq_mul] at h3
  rw [map_smul, smul_eq_mul] at h2
  have h5 := qHalf_mul_qHalfInv
  exact qHalf_sq_sub_ne_zero (by grind)

end Relations
end Sl2
end FurtherTheory.FockRosly
