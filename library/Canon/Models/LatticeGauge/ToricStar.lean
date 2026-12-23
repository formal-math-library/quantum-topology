/-
The lattice algebra of two links into one vertex, over the group algebra of ℤ/2 × ℤ/2.
-/
import Canon.Models.LatticeGauge.ZModTwoLoop

/-!
# A lattice algebra that is not commutative

The ciliated graph has the links `0`, `1` into one vertex and their reversals `2`, `3`.  The gauge
algebra is the group algebra of `ℤ/2 × ℤ/2` with the R-matrix of the toric code, the link `0`
carries the character of `(1, 0)` and the link `1` that of `(0, 1)`.  The algebra acts on the four
dimensional space spanned by the words `A ^ a B ^ b` in two anticommuting involutions: the links by
left multiplication and the gauge algebra diagonally.

## Main definitions

* `ToricStarLattice.rep`: the representation of the lattice algebra.
-/

noncomputable section

open TensorProduct Coalgebra

namespace ToricStarLattice

open ZModTwoLoopGauge (sgn sgn_mul sgn_sq)

/-- The group `ℤ/2 × ℤ/2`. -/
abbrev P := ZMod 2 × ZMod 2

/-- The gauge algebra, the group algebra of `ℤ/2 × ℤ/2`. -/
abbrev G := AddMonoidAlgebra ℂ P

/-- The links `0`, `1` point to the vertex `0`; their reversals `2`, `3` to the vertices `1`, `2`.
The cilium at `0` stands before the link `0`. -/
def graph : CiliatedGraph (Fin 3) (Fin 4) where
  reverse i := i + 2
  reverse_reverse := by decide
  reverse_ne := by decide
  target := ![0, 0, 1, 2]
  next := Equiv.swap 0 1
  target_next := by decide
  sameCycle := by decide
  finite_links := inferInstance
  finite_vertices := inferInstance
  marked := ∅
  marked_face _ := Iff.rfl
  markedVertices := ∅
  target_ne_markedVertices _ _ := False.elim
  marked_eq_empty := rfl
  markedVertices_eq_empty := rfl
  cilium := {c | c ≠ 1}
  exists_cilium := by decide
  cilium_unique := by decide

/-- The character of `u`. -/
def chi (u : P) : G →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ P
    { toFun := fun x => sgn (u.1 * (Multiplicative.toAdd x).1 + u.2 * (Multiplicative.toAdd x).2)
      map_one' := by simp [sgn]
      map_mul' := fun x y => by rw [sgn_mul]; congr 1; simp only [toAdd_mul, Prod.fst_add, Prod.snd_add]; ring }

theorem chi_single (u x : P) :
    chi u (AddMonoidAlgebra.single x 1) = sgn (u.1 * x.1 + u.2 * x.2) := by
  simp [chi]

/-- The degree of a link. -/
def degree (i : Fin 4) (I : ZMod 2) : P := if i = 0 ∨ i = 2 then (I, 0) else (0, I)

/-- The representation at a link and a label. -/
def rep₁ (i : Fin 4) (I : ZMod 2) : G →ₐ[ℂ] Matrix (Unit × Unit) (Unit × Unit) ℂ :=
  (Algebra.ofId ℂ _).comp (chi (degree i I))

theorem rep₁_apply (i : Fin 4) (I : ZMod 2) (p q : Unit × Unit) (a : G) :
    rep₁ i I a p q = chi (degree i I) a := by
  obtain rfl : p = q := Subsingleton.elim p q
  simp [rep₁, Algebra.ofId_apply, Matrix.algebraMap_matrix_apply]

/-- The R-matrix of the toric code, `½ (1 ⊗ 1 + g ⊗ 1 + 1 ⊗ h - g ⊗ h)`. -/
def R : G ⊗[ℂ] G :=
  (1 / 2 : ℂ) • (1 ⊗ₜ 1 + AddMonoidAlgebra.single (1, 0) 1 ⊗ₜ 1 +
    1 ⊗ₜ AddMonoidAlgebra.single (0, 1) 1 -
      AddMonoidAlgebra.single (1, 0) 1 ⊗ₜ AddMonoidAlgebra.single (0, 1) 1)

/-- The fusion rules `χ_I ⊗ χ_J = χ_{I+J}`. -/
def fusion (I J : ZMod 2) : ZMod 2 →₀ ℕ := Finsupp.single (I + J) 1

/-- The Clebsch–Gordan maps, all `1`. -/
def cg : Fin 3 → ∀ I J K, Fin (fusion I J K) → Matrix Unit (Unit × Unit) ℂ :=
  fun _ _ _ _ _ => Matrix.of fun _ _ => 1

/-- The lattice algebra. -/
abbrev B := graph.LatticeAlgebra ℂ (fun _ : ZMod 2 => Unit) R rep₁ fusion cg

/-- The link generators. -/
abbrev U (I : ZMod 2) (i : Fin 4) : B :=
  graph.latticeLink ℂ (fun _ : ZMod 2 => Unit) R rep₁ fusion cg I i () ()

/-- The gauge map. -/
abbrev gauge : G →ₐ[ℂ] B := graph.latticeGauge ℂ (fun _ : ZMod 2 => Unit) R rep₁ fusion cg

/-- Left multiplication by `A` on the words `A ^ a B ^ b`. -/
def opA : Matrix P P ℂ := Matrix.of fun p q => if p = (q.1 + 1, q.2) then 1 else 0

/-- Left multiplication by `B` on the words `A ^ a B ^ b`. -/
def opB : Matrix P P ℂ := Matrix.of fun p q => if p = (q.1, q.2 + 1) then sgn q.1 else 0

/-- The operator of a link and a label. -/
def op (i : Fin 4) (I : ZMod 2) : Matrix P P ℂ :=
  if I = 0 then 1 else if i = 0 ∨ i = 2 then opA else opB

/-- The gauge algebra acts diagonally. -/
def diag : G →ₐ[ℂ] Matrix P P ℂ := (Matrix.diagonalAlgHom ℂ).comp (AlgHom.pi chi)

theorem repCoeff_single (i : Fin 4) (I : ZMod 2) (p q : Unit × Unit) (x : P) :
    Bialgebra.repCoeffComul (rep₁ i I) p q (AddMonoidAlgebra.single x 1) =
      sgn ((degree i I).1 * x.1 + (degree i I).2 * x.2) • AddMonoidAlgebra.single x 1 := by
  simp [Bialgebra.repCoeffComul, rep₁_apply, chi_single]

theorem coeff_R (i j : Fin 4) (I J : ZMod 2) (p q p' q' : Unit × Unit) :
    LinearMap.mul' ℂ ℂ (TensorProduct.map (Matrix.entryLinearMap ℂ ℂ p q ∘ₗ (rep₁ i I).toLinearMap)
      (Matrix.entryLinearMap ℂ ℂ p' q' ∘ₗ (rep₁ j J).toLinearMap) R) =
      sgn ((degree i I).1 * (degree j J).2) := by
  rcases ZModTwoLoopGauge.zmod2_cases (degree i I).1 with h | h <;>
    rcases ZModTwoLoopGauge.zmod2_cases (degree j J).2 with h' | h' <;>
    simp +decide [R, rep₁_apply, chi_single, h, h', sgn, Subsingleton.elim p q, Subsingleton.elim p' q'] <;> norm_num

theorem not_disjoint : ∀ i j : Fin 4,
    ¬(graph.target i ≠ graph.target j ∧ graph.target i ≠ graph.toLinkGraph.source j ∧
      graph.toLinkGraph.source i ≠ graph.target j ∧
      graph.toLinkGraph.source i ≠ graph.toLinkGraph.source j) := by
  unfold LinkGraph.source
  decide

theorem linkLE_zero_one : graph.linkLE 0 1 :=
  ⟨0, by simp [graph], 0, 1, zero_le_one, rfl, by decide, fun k hk h0 => by
    obtain rfl : k = 1 := le_antisymm hk h0
    decide⟩

theorem linkLE_cases (i j : Fin 4) (h : graph.linkLE i j) : i = j ∨ i = 0 ∧ j = 1 := by
  obtain ⟨c, hc, m, n, hmn, rfl, rfl, hk⟩ := h
  replace hc : c ≠ 1 := hc
  have hn : n ≤ 1 := by
    by_contra hn
    exact hk 2 (by omega) two_pos (by fin_cases c <;> decide)
  interval_cases n <;> interval_cases m
  · exact Or.inl rfl
  · fin_cases c <;> first | exact absurd rfl hc | exact Or.inr ⟨by decide, by decide⟩ |
      exact Or.inl (by decide)
  · exact Or.inl rfl

theorem op_zero (i : Fin 4) : op i 0 = 1 := by simp [op]

theorem opA_sq : opA * opA = 1 := by
  ext p q
  rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp +decide [opA, Matrix.mul_apply]

theorem opB_sq : opB * opB = 1 := by
  ext p q
  rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp +decide [opB, sgn, Matrix.mul_apply]

theorem opA_mul_opB : opA * opB = -(opB * opA) := by
  ext p q
  rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp +decide [opA, opB, sgn, Matrix.mul_apply]

theorem diag_single (x : P) :
    diag (AddMonoidAlgebra.single x 1) =
      Matrix.diagonal fun q : P => sgn (q.1 * x.1 + q.2 * x.2) := by
  ext p q
  simp [diag, Matrix.diagonal_apply, chi_single]

theorem diag_mul_op (x : P) (i : Fin 4) (I : ZMod 2) :
    diag (AddMonoidAlgebra.single x 1) * op (i) I =
      sgn ((degree i I).1 * x.1 + (degree i I).2 * x.2) •
        (op i I * diag (AddMonoidAlgebra.single x 1)) := by
  rw [diag_single]
  rcases ZModTwoLoopGauge.zmod2_cases I with rfl | rfl
  · simp [op, degree, sgn]
  · rcases x with ⟨u, v⟩
    ext a b
    rcases a with ⟨a, a'⟩; rcases b with ⟨b, b'⟩
    fin_cases i <;> fin_cases u <;> fin_cases v <;> fin_cases a <;> fin_cases a' <;>
      fin_cases b <;> fin_cases b' <;>
      simp +decide [op, opA, opB, sgn, Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem op_add (i : Fin 4) (I J : ZMod 2) :
    op i I * op i J = op i (I + J) := by
  rcases ZModTwoLoopGauge.zmod2_cases I with rfl | rfl
  · simp [op_zero]
  rcases ZModTwoLoopGauge.zmod2_cases J with rfl | rfl
  · simp [op_zero]
  simp only [op, show (1 : ZMod 2) + 1 = 0 from rfl, one_ne_zero, ↓reduceIte]
  split_ifs <;> simp [opA_sq, opB_sq]

/-- The representation of the lattice algebra on the words `A ^ a B ^ b`. -/
def rep : B →ₐ[ℂ] Matrix P P ℂ :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ (Sum.elim (fun x => op x.1 x.2.1) diag), by
    intro x y h
    rcases h with ⟨rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ | ⟨r, a, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ |
      ⟨i, I, ξ, α, rfl, rfl⟩ | ⟨i, I, J, p, q, rfl, rfl⟩ | ⟨i, I, a, b, hx | hx, rfl⟩ |
      ⟨i, j, I, J, α, β, hij, rfl, rfl⟩
    · simp
    · simp
    · simp [-AddMonoidAlgebra.coe_algebraMap, Algebra.smul_def]
    · simp
    · simp only [map_mul, map_sum, Matrix.of_apply, Prod.mk.eta, FreeAlgebra.lift_ι_apply,
        Sum.elim_inl, Sum.elim_inr]
      rw [show (Finset.univ : Finset (Unit × Unit)) = {((), ())} from rfl, Finset.sum_singleton]
      induction ξ using AddMonoidAlgebra.induction_on with
      | of x =>
        simp only [AddMonoidAlgebra.of_apply, toAdd_ofAdd]
        rw [repCoeff_single, map_smul, mul_smul_comm]
        exact diag_mul_op x i I
      | add f g hf hg => simp only [map_add, add_mul, mul_add, hf, hg]
      | smul r f hf => simp only [map_smul, smul_mul_assoc, mul_smul_comm, hf]
    · simp only [cg, Finset.sum_const, Finset.card_fin]
      simp only [fusion, Finsupp.support_single _ one_ne_zero, Finset.sum_singleton,
        Finsupp.single_eq_same, one_smul]
      simp only [Matrix.kroneckerMap_apply, Matrix.of_apply, map_mul, FreeAlgebra.lift_ι_apply,
        Sum.elim_inl, Matrix.mul_apply, Finset.univ_unique, PUnit.default_eq_unit,
        Matrix.map_apply, Matrix.transpose_apply, map_one, one_mul, Finset.sum_singleton,
        mul_one, star_one]
      exact op_add i I J
    · subst hx
      have hd : op (i + 2) I = op i I := by
        fin_cases i <;> simp [op]
      simp only [graph, map_mul, Matrix.of_apply, FreeAlgebra.lift_ι_apply, Sum.elim_inl,
        Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Matrix.one_apply_eq,
        map_one]
      rw [hd, op_add, show I + I = 0 from CharTwo.add_self_eq_zero I, op_zero]
    · subst hx
      have hd : op (i + 2) I = op i I := by
        fin_cases i <;> simp [op]
      simp only [graph, map_mul, Matrix.of_apply, FreeAlgebra.lift_ι_apply, Sum.elim_inl,
        Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, Matrix.one_apply_eq,
        map_one]
      rw [hd, op_add, show I + I = 0 from CharTwo.add_self_eq_zero I, op_zero]
    · simp only [map_mul, map_sum, Matrix.of_apply, Prod.mk.eta, FreeAlgebra.lift_ι_apply,
        Sum.elim_inl, AlgHom.commutes]
      rw [show (Finset.univ : Finset (Unit × Unit)) = {((), ())} from rfl, Finset.sum_singleton,
        Finset.sum_singleton, coeff_R, ← Algebra.commutes, ← Algebra.smul_def]
      rcases ZModTwoLoopGauge.zmod2_cases I with rfl | rfl
      · simp [op_zero, degree, sgn]
      rcases ZModTwoLoopGauge.zmod2_cases J with rfl | rfl
      · simp [op_zero, degree, sgn]
      rcases (hij.resolve_right (not_disjoint i j)) |> linkLE_cases i j with rfl | ⟨rfl, rfl⟩
      · by_cases h : i = 0 ∨ i = 2 <;> simp [degree, h, sgn]
      · simp [op, degree, sgn, opA_mul_opB]⟩

theorem rep_U (I : ZMod 2) (i : Fin 4) : rep (U I i) = op i I := by
  simp [rep, U, CiliatedGraph.latticeLink]

theorem rep_gauge (x : G) : rep (gauge x) = diag x := by
  simp [rep, gauge, CiliatedGraph.latticeGauge]

theorem gauge_injective : Function.Injective gauge := by
  refine fun a b h => ?_
  have hd : diag a = diag b := by rw [← rep_gauge, ← rep_gauge, h]
  have hc : ∀ u, chi u a = chi u b := fun u => by
    simpa [diag] using congrFun (congrFun hd u) u
  -- the coefficient at `x` is the average of the four characters against the sign of `x`
  have key : ∀ (c : G) (x : P),
      c.coeff x = (1 / 4 : ℂ) * ∑ u : P, sgn (u.1 * x.1 + u.2 * x.2) * chi u c := by
    intro c x
    induction c using AddMonoidAlgebra.induction_on with
    | of y =>
      simp only [AddMonoidAlgebra.of_apply, toAdd_ofAdd, chi_single, Fintype.sum_prod_type]
      rcases x with ⟨a, a'⟩; rcases y with ⟨b, b'⟩
      fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
        simp +decide [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl, sgn] <;> norm_num
    | add f g hf hg => simp [hf, hg, mul_add, Finset.sum_add_distrib]
    | smul r f hf => simp [hf, Finset.mul_sum, mul_left_comm]
  refine AddMonoidAlgebra.ext (Finsupp.ext fun x => ?_)
  simp only [key, hc]

end ToricStarLattice
