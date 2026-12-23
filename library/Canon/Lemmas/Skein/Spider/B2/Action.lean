/-
The action of U_q(sp_4) on tensor words of its two fundamental modules, in coordinates.
-/
import Canon.Lemmas.Skein.Spider.B2.Monomial
import Canon.Lemmas.WebCategory.StrandRealization
import Canon.Skein.Spider.B2Functor

/-!
# The action on tensor words in coordinates

The labels `0, 1, 2, 3` stand for the weight basis of `V₁` and `4, ..., 8` for that of `V₂`.
A state of a word is a list of labels, and the generators of `U_q(sp_4)` act on states by lists
of monomials in `q` and `[2]`, through the coproduct `Δ E = E ⊗ K + 1 ⊗ E`,
`Δ F = F ⊗ 1 + K⁻¹ ⊗ F`.

* `Skein.B2.Label`, `Skein.B2.Allowed`: labels and the labels allowed on a strand.
* `Skein.B2.Gen`: the generators, `Skein.B2.Gen.act` their action on states.
* `Skein.B2.actOp`: the action on combinations of states.
* `Skein.B2.strandModelRealization`: the coordinates of the two modules.
* `Skein.B2.wordCoord_rho`: the generators act by `actOp` in coordinates.
* `Skein.B2.exists_hom_of_commutes`: an operator that commutes with all generators is a morphism.
-/

open CategoryTheory MonoidalCategory QuantumGroup PresentedBicategory TensorProduct

namespace Skein.B2

open PlanarWebSignature

/-- A label of a strand. -/
abbrev Label := Fin 9

/-- A label allowed on a strand: below `4` on a single strand, from `4` on a double one. -/
def Allowed : Strand → Label → Prop
  | .single, a => a.val < 4
  | .double, a => 4 ≤ a.val

instance : ∀ c, DecidablePred (Allowed c)
  | .single => fun a => inferInstanceAs (Decidable (a.val < 4))
  | .double => fun a => inferInstanceAs (Decidable (4 ≤ a.val))

/-- The weight of a label in fundamental weights, the short one first. -/
def labelWeight : Label → Fin 2 → ℤ :=
  ![![1, 0], ![-1, 1], ![1, -1], ![-1, 0],
    ![0, 1], ![2, -1], ![0, 0], ![-2, 1], ![0, -1]]

/-- The exponent of `q` by which `K_i` acts on a label. -/
def torusExponent (i : Fin 2) (a : Label) : ℤ :=
  (![1, 2] i : ℤ) * labelWeight a i

/-- The raising operators on one label. -/
def raise : Fin 2 → Label → List (Mono × Label)
  | 0, 1 => [(1, 0)]
  | 0, 3 => [(1, 2)]
  | 1, 2 => [(1, 1)]
  | 0, 6 => [(⟨1, 0, 1⟩, 5)]
  | 0, 7 => [(1, 6)]
  | 1, 5 => [(1, 4)]
  | 1, 8 => [(1, 7)]
  | _, _ => []

/-- The lowering operators on one label. -/
def lower : Fin 2 → Label → List (Mono × Label)
  | 0, 0 => [(1, 1)]
  | 0, 2 => [(1, 3)]
  | 1, 1 => [(1, 2)]
  | 0, 5 => [(1, 6)]
  | 0, 6 => [(⟨1, 0, 1⟩, 7)]
  | 1, 4 => [(1, 5)]
  | 1, 7 => [(1, 8)]
  | _, _ => []

/-- A generator of `U_q(sp_4)`. -/
inductive Gen where
  /-- A generator `E_i`. -/
  | raising (i : Fin 2)
  /-- A generator `F_i`. -/
  | lowering (i : Fin 2)
  /-- A generator `K_i`. -/
  | torus (i : Fin 2)
  deriving DecidableEq

namespace Gen

/-- All generators. -/
def all : List Gen :=
  [raising 0, raising 1, lowering 0, lowering 1, torus 0, torus 1]

/-- Every generator is listed. -/
theorem mem_all (g : Gen) : g ∈ all := by
  rcases g with i | i | i <;> fin_cases i <;> simp [all]

/-- The exponent of `q` by which `K_i` acts on a state. -/
def stateExponent (i : Fin 2) (s : List Label) : ℤ :=
  (s.map (torusExponent i)).sum

/-- The action of a generator on a state. -/
def act : Gen → List Label → List (Mono × List Label)
  | torus i, s => [(⟨1, stateExponent i s, 0⟩, s)]
  | raising _, [] => []
  | lowering _, [] => []
  | raising i, a :: s =>
      ((raise i a).map fun p => (⟨1, stateExponent i s, 0⟩ * p.1, p.2 :: s)) ++
        (act (raising i) s).map fun p => (p.1, a :: p.2)
  | lowering i, a :: s =>
      ((lower i a).map fun p => (p.1, p.2 :: s)) ++
        (act (lowering i) s).map fun p => (⟨1, -torusExponent i a, 0⟩ * p.1, a :: p.2)

/-- The element of `U_q(sp_4)` of a generator. -/
noncomputable def elt {K : Type} [Field K] (q : Kˣ) :
    Gen → Uq K q (RootDatum.rootLattice CartanDatum.typeB2)
  | raising i => Uq.E K q _ i
  | lowering i => Uq.F K q _ i
  | torus i => Uq.K K q _ (Finsupp.single i 1)

end Gen

noncomputable section

variable {K : Type} [Field K] (q : Kˣ)

/-- The action of a generator on combinations of states. -/
def actOp (g : Gen) : (List Label →₀ K) →ₗ[K] (List Label →₀ K) :=
  Finsupp.linearCombination K fun s => Mono.vec q (g.act s)

/-- The action on one state. -/
@[simp] theorem actOp_single (g : Gen) (s : List Label) :
    actOp q g (Finsupp.single s 1) = Mono.vec q (g.act s) := by
  simp [actOp]

/-- The action of a generator on one label. -/
def labelOpOf (g : Gen) : (Label →₀ K) →ₗ[K] (Label →₀ K) :=
  Finsupp.linearCombination K fun a =>
    match g with
    | .raising i => ((raise i a).map fun p => Finsupp.single p.2 (Mono.eval q p.1)).sum
    | .lowering i => ((lower i a).map fun p => Finsupp.single p.2 (Mono.eval q p.1)).sum
    | .torus i => Finsupp.single a ((q ^ torusExponent i a : Kˣ) : K)

variable [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- At a parameter that is not a root of unity `[2]` is not zero. -/
theorem qInt_two_ne_zero : qInt q 2 ≠ 0 := by
  intro h
  rw [qInt_two_eq] at h
  refine hq.out 4 (by omega) (Units.ext ?_)
  have h' := congrArg (fun z => (q : K) * z) h
  simp only [mul_add, mul_zero, Units.mul_inv] at h'
  push_cast
  linear_combination ((q : K) ^ 2 - 1) * h'

/-- The inclusion of the coordinates of a strand into the combinations of labels. -/
def strandCoord : ∀ c : Strand, (strandRep q c).V →ₗ[K] (Label →₀ K)
  | .single => Finsupp.lmapDomain K K (Fin.castLE (by omega) : Fin 4 → Label) ∘ₗ
      (Finsupp.linearEquivFunOnFinite K K (Fin 4)).symm.toLinearMap
  | .double => Finsupp.lmapDomain K K (fun j : Fin 5 => (⟨4 + j.val, by omega⟩ : Label)) ∘ₗ
      (Finsupp.linearEquivFunOnFinite K K (Fin 5)).symm.toLinearMap

omit hq in
/-- The combinations of the labels in the range of an injective map. -/
theorem range_lmapDomain_eq {n : ℕ} {f : Fin n → Label} {s : Set Label} (hs : Set.range f = s) :
    LinearMap.range (Finsupp.lmapDomain K K f) = Finsupp.supported K K s := by
  rw [← hs, ← Set.image_univ, ← Finsupp.lmapDomain_supported, Finsupp.supported_univ,
    Submodule.map_top]

/-- The coordinates of a strand determine a vector. -/
theorem strandCoord_injective : ∀ c, Function.Injective (strandCoord q c)
  | .single => (Finsupp.mapDomain_injective (Fin.castLE_injective _)).comp
      (Finsupp.linearEquivFunOnFinite K K (Fin 4)).symm.injective
  | .double => (Finsupp.mapDomain_injective fun i j h => by
      simpa [Fin.ext_iff] using h).comp
      (Finsupp.linearEquivFunOnFinite K K (Fin 5)).symm.injective

/-- The coordinates of a strand are the combinations of its labels. -/
theorem range_strandCoord :
    ∀ c, LinearMap.range (strandCoord q c) = Finsupp.supported K K {a | Allowed c a}
  | .single => by
    refine (LinearMap.range_comp_of_range_eq_top _ ?_).trans (range_lmapDomain_eq ?_)
    · exact LinearEquiv.range _
    · ext a
      exact ⟨fun ⟨b, h⟩ => h ▸ b.isLt, fun h => ⟨⟨a.val, h⟩, rfl⟩⟩
  | .double => by
    refine (LinearMap.range_comp_of_range_eq_top _ ?_).trans (range_lmapDomain_eq ?_)
    · exact LinearEquiv.range _
    · ext a
      refine ⟨fun ⟨b, h⟩ => h ▸ Nat.le_add_right 4 b.val, fun h => ⟨⟨a.val - 4, by omega⟩, ?_⟩⟩
      simp only [Set.mem_ofPred_eq, Allowed] at h
      exact Fin.ext (by simp; omega)

/-- The matrix of a generator in the four-dimensional module. -/
theorem spin_rho (g : Gen) (a : Fin 4 → K) : (B2Fundamental.V₁ q).ρ (g.elt q) a =
    Matrix.mulVec (match g with
      | .raising i => B2Spin.E i
      | .lowering i => B2Spin.F i
      | .torus i => B2Spin.K q i) a := by
  rcases g with i | i | i
  · exact LinearMap.congr_fun (congrArg (Matrix.toLinAlgEquiv' (R := K) (n := Fin 4))
      (B2Spin.rep_E q _ i)) a
  · exact LinearMap.congr_fun (congrArg (Matrix.toLinAlgEquiv' (R := K) (n := Fin 4))
      (B2Spin.rep_F q _ i)) a
  · exact LinearMap.congr_fun (congrArg (Matrix.toLinAlgEquiv' (R := K) (n := Fin 4))
      (B2Spin.rep_K q _ i)) a

/-- The matrix of a generator in the five-dimensional module. -/
theorem fundamental_rho (g : Gen) (a : Fin 5 → K) : (B2Fundamental.V₂ q).ρ (g.elt q) a =
    Matrix.mulVec (match g with
      | .raising i => B2Fundamental.e q i
      | .lowering i => B2Fundamental.f q i
      | .torus i => weightTorus CartanDatum.typeB2 q B2Fundamental.weight i) a := by
  rcases g with i | i | i
  · exact LinearMap.congr_fun (congrArg (Matrix.toLinAlgEquiv' (R := K) (n := Fin 5))
      (Uq.liftRootLattice_E _ _ _ _ _ _ _ _ _ _ i)) a
  · exact LinearMap.congr_fun (congrArg (Matrix.toLinAlgEquiv' (R := K) (n := Fin 5))
      (Uq.liftRootLattice_F _ _ _ _ _ _ _ _ _ _ i)) a
  · exact LinearMap.congr_fun (congrArg (Matrix.toLinAlgEquiv' (R := K) (n := Fin 5))
      (Uq.liftRootLattice_K_single _ _ _ _ _ _ _ _ _ _ i)) a

/-- The coordinates of a vector of the four-dimensional module. -/
theorem strandCoord_single (a : Fin 4 → K) :
    strandCoord q .single a = ∑ b, Finsupp.single ⟨b.val, by omega⟩ (a b) := by
  change Finsupp.lmapDomain K K (Fin.castLE (by omega))
    ((Finsupp.linearEquivFunOnFinite K K (Fin 4)).symm a) = _
  conv_lhs =>
    rw [← Finsupp.univ_sum_single ((Finsupp.linearEquivFunOnFinite K K (Fin 4)).symm a)]
  rw [map_sum]
  simp [Fin.castLE]

/-- The coordinates of a vector of the five-dimensional module. -/
theorem strandCoord_double (a : Fin 5 → K) :
    strandCoord q .double a = ∑ b, Finsupp.single ⟨4 + b.val, by omega⟩ (a b) := by
  change Finsupp.lmapDomain K K (fun j : Fin 5 => (⟨4 + j.val, by omega⟩ : Label))
    ((Finsupp.linearEquivFunOnFinite K K (Fin 5)).symm a) = _
  conv_lhs =>
    rw [← Finsupp.univ_sum_single ((Finsupp.linearEquivFunOnFinite K K (Fin 5)).symm a)]
  rw [map_sum]
  simp

/-- The generators act on the coordinates of a strand by their operators on labels. -/
theorem strandCoord_rho (g : Gen) (c : Strand) (a : (strandRep q c).V) :
    strandCoord q c ((strandRep q c).ρ (g.elt q) a) = labelOpOf q g (strandCoord q c a) := by
  suffices h : strandCoord q c ∘ₗ ((strandRep q c).ρ (g.elt q)) =
      labelOpOf q g ∘ₗ strandCoord q c from LinearMap.congr_fun h a
  cases c
  · refine (Pi.basisFun K (Fin 4)).ext fun j => ?_
    change strandCoord q .single ((B2Fundamental.V₁ q).ρ (g.elt q) (Pi.basisFun K (Fin 4) j)) =
      labelOpOf q g (strandCoord q .single (Pi.basisFun K (Fin 4) j))
    rw [spin_rho]
    simp only [Pi.basisFun_apply, Matrix.mulVec_single_one]
    rw [strandCoord_single, strandCoord_single, map_sum]
    rcases g with i | i | i <;> fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_four, labelOpOf, raise, lower, torusExponent, labelWeight, B2Spin.E,
        B2Spin.F, B2Spin.K, Matrix.col]
  · refine (Pi.basisFun K (Fin 5)).ext fun j => ?_
    change strandCoord q .double ((B2Fundamental.V₂ q).ρ (g.elt q) (Pi.basisFun K (Fin 5) j)) =
      labelOpOf q g (strandCoord q .double (Pi.basisFun K (Fin 5) j))
    rw [fundamental_rho]
    simp only [Pi.basisFun_apply, Matrix.mulVec_single_one]
    rw [strandCoord_double, strandCoord_double, map_sum]
    rcases g with i | i | i <;> fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_five, labelOpOf, raise, lower, torusExponent, labelWeight,
        B2Fundamental.weight, B2Fundamental.e, B2Fundamental.f, weightTorus, CartanDatum.typeB2,
        Matrix.col, Mono.eval_mk]

/-- A list of weighted labels in front of a weighted state. -/
theorem vec_map_cons_state (l : List (Mono × Label)) (m : Mono) (s : List Label) :
    Mono.vec q (l.map fun p => (m * p.1, p.2 :: s)) = StrandRealization.consLists K Label
      ((l.map fun p => Finsupp.single p.2 (Mono.eval q p.1)).sum ⊗ₜ[K]
        Finsupp.single s (Mono.eval q m)) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, add_tmul, map_add, Mono.vec_cons, ih,
      StrandRealization.consLists_single, Mono.eval_mul q (qInt_two_ne_zero q), mul_comm]

/-- A weighted label in front of a list of weighted states. -/
theorem vec_map_cons_label (m : Mono) (a : Label) (l : List (Mono × List Label)) :
    Mono.vec q (l.map fun p => (m * p.1, a :: p.2)) = StrandRealization.consLists K Label
      (Finsupp.single a (Mono.eval q m) ⊗ₜ[K] Mono.vec q l) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨n, t⟩ := p
    simp only [List.map_cons, Mono.vec_cons, tmul_add, map_add, ih,
      StrandRealization.consLists_single, Mono.eval_mul q (qInt_two_ne_zero q)]

omit hq in
/-- A label in front of a list of weighted states. -/
theorem vec_map_cons (a : Label) (l : List (Mono × List Label)) :
    Mono.vec q (l.map fun p => (p.1, a :: p.2)) = StrandRealization.consLists K Label
      (Finsupp.single a 1 ⊗ₜ[K] Mono.vec q l) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨n, t⟩ := p
    simp only [List.map_cons, Mono.vec_cons, tmul_add, map_add, ih,
      StrandRealization.consLists_single, one_mul]

omit hq in
/-- A list of weighted labels in front of a state. -/
theorem vec_map_state (l : List (Mono × Label)) (s : List Label) :
    Mono.vec q (l.map fun p => (p.1, p.2 :: s)) = StrandRealization.consLists K Label
      ((l.map fun p => Finsupp.single p.2 (Mono.eval q p.1)).sum ⊗ₜ[K]
        Finsupp.single s 1) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, add_tmul, map_add, Mono.vec_cons, ih,
      StrandRealization.consLists_single, mul_one]

/-- The operators of the generators on a label in front of states. -/
theorem actOp_consLists_raising (i : Fin 2) (u : Label →₀ K) (w : List Label →₀ K) :
    actOp q (.raising i) (StrandRealization.consLists K Label (u ⊗ₜ[K] w)) =
      StrandRealization.consLists K Label (labelOpOf q (.raising i) u ⊗ₜ[K] actOp q (.torus i) w +
        u ⊗ₜ[K] actOp q (.raising i) w) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add f f' hf hf' => simp only [add_tmul, map_add] at hf hf' ⊢; rw [hf, hf']; abel
  | single a r =>
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add f f' hf hf' => simp only [tmul_add, map_add] at hf hf' ⊢; rw [hf, hf']; abel
    | single s t =>
      rw [← Finsupp.smul_single_one a r, ← Finsupp.smul_single_one s t]
      simp only [map_smul, smul_tmul, tmul_smul, ← smul_add, StrandRealization.consLists_single,
        one_mul, actOp_single, map_add]
      simp [Gen.act, Mono.vec_append, Mono.vec_singleton, vec_map_cons_state, vec_map_cons,
        labelOpOf]

/-- The inverse torus operator on one label. -/
def torusInv (i : Fin 2) : (Label →₀ K) →ₗ[K] (Label →₀ K) :=
  Finsupp.linearCombination K fun a => Finsupp.single a ((q ^ (-torusExponent i a) : Kˣ) : K)

/-- The lowering operators on a label in front of states. -/
theorem actOp_consLists_lowering (i : Fin 2) (u : Label →₀ K) (w : List Label →₀ K) :
    actOp q (.lowering i) (StrandRealization.consLists K Label (u ⊗ₜ[K] w)) =
      StrandRealization.consLists K Label (labelOpOf q (.lowering i) u ⊗ₜ[K] w +
        torusInv q i u ⊗ₜ[K] actOp q (.lowering i) w) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add f f' hf hf' => simp only [add_tmul, map_add] at hf hf' ⊢; rw [hf, hf']; abel
  | single a r =>
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add f f' hf hf' => simp only [tmul_add, map_add] at hf hf' ⊢; rw [hf, hf']; abel
    | single s t =>
      rw [← Finsupp.smul_single_one a r, ← Finsupp.smul_single_one s t]
      simp only [map_smul, smul_tmul, tmul_smul, ← smul_add, StrandRealization.consLists_single,
        one_mul, actOp_single, map_add]
      simp [Gen.act, Mono.vec_append, vec_map_cons_label, vec_map_state, labelOpOf, torusInv,
        Mono.eval_mk]

omit hq in
/-- The torus operators on a label in front of states. -/
theorem actOp_consLists_torus (i : Fin 2) (u : Label →₀ K) (w : List Label →₀ K) :
    actOp q (.torus i) (StrandRealization.consLists K Label (u ⊗ₜ[K] w)) =
      StrandRealization.consLists K Label
        (labelOpOf q (.torus i) u ⊗ₜ[K] actOp q (.torus i) w) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add f f' hf hf' => simp only [add_tmul, map_add] at hf hf' ⊢; rw [hf, hf']
  | single a r =>
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add f f' hf hf' => simp only [tmul_add, map_add] at hf hf' ⊢; rw [hf, hf']
    | single s t =>
      rw [← Finsupp.smul_single_one a r, ← Finsupp.smul_single_one s t]
      simp only [map_smul, smul_tmul, tmul_smul, StrandRealization.consLists_single,
        one_mul, actOp_single]
      simp [Gen.act, Mono.vec_singleton, labelOpOf, Mono.eval_mk, Gen.stateExponent, zpow_add]

/-- The model underlying coordinates: any strand model with the allowed labels. -/
def strandModelRealization (M : StrandModel K (Piece.dom (S := signature))
    (Piece.cod (S := signature)) Label) (h : M.ok = Allowed) :
    StrandRealization M (Uq K q (RootDatum.rootLattice CartanDatum.typeB2)) where
  obj := strandRep q
  coord := strandCoord q
  coord_injective := strandCoord_injective q
  range_coord c := by rw [h]; exact range_strandCoord q c

variable {M : StrandModel K (Piece.dom (S := signature)) (Piece.cod (S := signature)) Label}
  (hM : M.ok = Allowed)

/-- The generators act on a tensor word by their operators on states. -/
theorem wordCoord_rho (g : Gen) : ∀ (x : List Strand)
    (a : (tensorWord (strandRep q) x).V),
    (strandModelRealization q M hM).wordCoord x ((tensorWord (strandRep q) x).ρ (g.elt q) a) =
      actOp q g ((strandModelRealization q M hM).wordCoord x a)
  | [], (a : K) => by
    obtain ⟨hK, hEF⟩ := (Uq.uniqueHopfAlgebra K q
      (RootDatum.rootLattice CartanDatum.typeB2)).default.2.2
    change Finsupp.single ([] : List Label) (Hopf.trivialRep K _ (g.elt q) a) =
      actOp q g (Finsupp.single [] a)
    rw [← Finsupp.smul_single_one ([] : List Label) a, map_smul, actOp_single]
    rcases g with i | i | i
    · simp [Gen.elt, Gen.act, Hopf.trivialRep, (hEF i).2.2.1]
    · simp [Gen.elt, Gen.act, Hopf.trivialRep, (hEF i).2.2.2.1]
    · simp [Gen.elt, Gen.act, Hopf.trivialRep, (hK (Finsupp.single i 1)).2.1, Mono.vec_singleton,
        Gen.stateExponent, Mono.eval]
  | c :: x, a => by
    obtain ⟨hK, hEF⟩ := (Uq.uniqueHopfAlgebra K q
      (RootDatum.rootLattice CartanDatum.typeB2)).default.2.2
    suffices h : (strandModelRealization q M hM).wordCoord (c :: x) ∘ₗ
        (tensorWord (strandRep q) (c :: x)).ρ (g.elt q) =
          actOp q g ∘ₗ (strandModelRealization q M hM).wordCoord (c :: x) from
      LinearMap.congr_fun h a
    refine TensorProduct.ext' fun u w => ?_
    · change StrandRealization.consLists K Label (TensorProduct.map _ _
          (Hopf.tensorRep (strandRep q c).ρ (tensorWord (strandRep q) x).ρ (g.elt q)
            (u ⊗ₜ[K] w))) =
        actOp q g (StrandRealization.consLists K Label (strandCoord q c u ⊗ₜ[K]
          (strandModelRealization q M hM).wordCoord x w))
      rcases g with i | i | i
      · rw [Gen.elt, Hopf.tensorRep_of_comul_eq _ _ (hEF i).1, actOp_consLists_raising]
        simp only [LinearMap.add_apply, TensorProduct.map_tmul, map_add]
        congr 2
        · exact congrArg₂ (· ⊗ₜ[K] ·) (strandCoord_rho q (.raising i) c u)
            (wordCoord_rho (.torus i) x w)
        · exact congrArg (_ ⊗ₜ[K] ·) (wordCoord_rho (.raising i) x w)
      · have hF : Hopf.tensorRep (strandRep q c).ρ (tensorWord (strandRep q) x).ρ
            (Uq.F K q _ i) = TensorProduct.map ((strandRep q c).ρ (Uq.F K q _ i)) LinearMap.id +
              TensorProduct.map ((strandRep q c).ρ (Uq.K K q _ (-Finsupp.single i 1)))
                ((tensorWord (strandRep q) x).ρ (Uq.F K q _ i)) := by
          rw [Hopf.tensorRep_apply, (hEF i).2.1]
          simp only [map_add, Algebra.TensorProduct.map_tmul, map_one,
            Module.endTensorEndAlgHom_apply]
          rfl
        rw [Gen.elt, hF, actOp_consLists_lowering]
        simp only [LinearMap.add_apply, TensorProduct.map_tmul, map_add]
        congr 2
        · exact congrArg (· ⊗ₜ[K] _) (strandCoord_rho q (.lowering i) c u)
        · refine congrArg₂ (· ⊗ₜ[K] ·) ?_ (wordCoord_rho (.lowering i) x w)
          have hinv : ((strandRep q c).ρ (Uq.K K q _ (Finsupp.single i 1)))
              ((strandRep q c).ρ (Uq.K K q _ (-Finsupp.single i 1)) u) = u := by
            rw [← Module.End.mul_apply, ← map_mul, Uq.K_mul_K, add_neg_cancel, Uq.K_zero, map_one,
              Module.End.one_apply]
          conv_rhs => rw [← hinv]
          change strandCoord q c _ = _
          rw [show strandCoord q c ((strandRep q c).ρ (Uq.K K q _ (Finsupp.single i 1)) _) = _ from
            strandCoord_rho q (.torus i) c _]
          generalize strandCoord q c _ = v
          induction v using Finsupp.induction_linear with
          | zero => simp
          | add f f' hf hf' => rw [map_add, map_add, ← hf, ← hf']
          | single b r => simp [labelOpOf, torusInv, zpow_neg, zpow_ne_zero]
      · rw [Gen.elt, Hopf.tensorRep_of_isGroupLikeElem _ _ ⟨(hK _).2.1, (hK _).1⟩,
          actOp_consLists_torus]
        simp only [TensorProduct.map_tmul]
        exact congrArg (StrandRealization.consLists K Label)
          (congrArg₂ (· ⊗ₜ[K] ·) (strandCoord_rho q (.torus i) c u) (wordCoord_rho (.torus i) x w))

/-- An operator on states that commutes with all generators is a morphism of tensor words. -/
theorem exists_hom_of_commutes {x y : List Strand} (L : (List Label →₀ K) →ₗ[K] (List Label →₀ K))
    (hL : ∀ w ∈ Finsupp.supported K K (M.states x), L w ∈ Finsupp.supported K K (M.states y))
    (hc : ∀ g : Gen, ∀ s ∈ M.states x,
      actOp q g (L (Finsupp.single s 1)) = L (actOp q g (Finsupp.single s 1))) :
    ∃ φ : tensorWord (strandRep q) x ⟶ tensorWord (strandRep q) y,
      ∀ a, (strandModelRealization q M hM).wordCoord y (φ.1 a) =
        L ((strandModelRealization q M hM).wordCoord x a) := by
  set R := strandModelRealization q M hM with hR
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective (R.wordCoord y)
    (LinearMap.ker_eq_bot.2 (R.wordCoord_injective y))
  have hf : ∀ a, R.wordCoord y (p (L (R.wordCoord x a))) = L (R.wordCoord x a) := fun a => by
    obtain ⟨b, hb⟩ : L (R.wordCoord x a) ∈ LinearMap.range (R.wordCoord y) := by
      rw [R.range_wordCoord y]
      exact hL _ (R.wordCoord_mem x a)
    rw [← hb]
    exact congrArg _ (LinearMap.congr_fun hp b)
  let f : (tensorWord (strandRep q) x).V →ₗ[K] (tensorWord (strandRep q) y).V :=
    p ∘ₗ L ∘ₗ R.wordCoord x
  have hgen : ∀ g : Gen, ∀ a, f ((tensorWord (strandRep q) x).ρ (g.elt q) a) =
      (tensorWord (strandRep q) y).ρ (g.elt q) (f a) := fun g a => by
    refine R.wordCoord_injective y ((hf _).trans ?_)
    refine Eq.trans ?_ ((wordCoord_rho q hM g y (f a)).trans
      (congrArg (actOp q g) (hf a))).symm
    refine (congrArg L (wordCoord_rho q hM g x a)).trans ?_
    exact (map_eq_of_forall_single (actOp q g ∘ₗ L) (L ∘ₗ actOp q g) (fun s hs => hc g s hs)
      (R.wordCoord_mem x a)).symm
  refine ⟨⟨f, Hopf.FDRep.mem_intertwiners (fun u => LinearMap.ext fun a => ?_)⟩, hf⟩
  change f ((tensorWord (strandRep q) x).ρ u a) = (tensorWord (strandRep q) y).ρ u (f a)
  induction u using Uq.induction_on generalizing a with
  | algebraMap r => simp
  | E i => exact hgen (.raising i) a
  | F i => exact hgen (.lowering i) a
  | K μ =>
    have hμ : μ ∈ AddSubgroup.closure
        (Set.range fun i : Fin 2 => Finsupp.single i (1 : ℤ)) := by
      rw [addSubgroup_closure_range_single_one]; trivial
    induction hμ using AddSubgroup.closure_induction generalizing a with
    | mem _ h => obtain ⟨i, rfl⟩ := h; exact hgen (.torus i) a
    | zero => simp [Uq.K_zero]
    | add μ ν _ _ h h' => simp [← Uq.K_mul_K, h, h']
    | neg μ _ h =>
      have h' := congrArg ((tensorWord (strandRep q) y).ρ (Uq.K K q _ (-μ)))
        (h ((tensorWord (strandRep q) x).ρ (Uq.K K q _ (-μ)) a))
      simp only [← Module.End.mul_apply, ← map_mul, Uq.K_mul_K, neg_add_cancel, add_neg_cancel,
        Uq.K_zero, map_one, Module.End.one_apply] at h'
      exact h'.symm
  | add u v hu hv => simp [hu, hv]
  | mul u v hu hv => simp [hu, hv]

end

end Skein.B2
