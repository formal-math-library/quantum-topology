import Canon.Lemmas.Quantum.KitaevMap

/-!
# The terms of the quantum double Hamiltonian

The group elements read once around a face from different starts are conjugate, so that one start
decides whether a labelling of the edges survives the face term. Up to the constant number of
vertices and faces, the Hamiltonian of the quantum double model is the sum of the projections
`1 - A_v` and `1 - B_f`.

## Main results

* `CombinatorialMapB.isConj_faceHolonomy`: the start on the face does not matter.
* `CombinatorialMapB.quantumDoubleFaceTerm_apply_of_face_eq`: the face term from one start.
* `CombinatorialMapB.quantumDoubleHamiltonian_add_card`: the Hamiltonian as a sum of projections.
-/

namespace CombinatorialMapB

variable {D V E F : Type*} [Finite D] [DecidableEq D] {G : Type*} [Group G]
  (M : CombinatorialMapB D V E F) (o : {dir : E → D // ∀ e, M.edge (dir e) = e})

/-- The group elements read around a face from two of its darts are conjugate. -/
theorem isConj_faceHolonomy (x : E → G) {d d' : D} (h : M.face d = M.face d') :
    IsConj (M.faceHolonomy o x d) (M.faceHolonomy o x d') := by
  set φ := M.rot⁻¹ * M.flip with hφ
  have hstep : ∀ c, IsConj (M.faceHolonomy o x c) (M.faceHolonomy o x (φ c)) := by
    intro c
    have hn : Function.minimalPeriod φ (φ c) = Function.minimalPeriod φ c :=
      Function.minimalPeriod_apply (φ.injective.mem_periodicPts c)
    have hend : (φ ^ Function.minimalPeriod φ c) c = c := by
      rw [← Equiv.Perm.iterate_eq_pow]
      exact Function.iterate_minimalPeriod
    refine isConj_iff.2 ⟨(M.dartValue o x c)⁻¹, ?_⟩
    rw [inv_inv, mul_assoc, inv_mul_eq_iff_eq_mul, faceHolonomy, faceHolonomy, ← hφ, hn]
    have h1 := congrArg (fun l : List ℕ => (l.map fun k => M.dartValue o x ((φ ^ k) c)).prod)
      ((List.range_succ (n := Function.minimalPeriod φ c)).symm.trans List.range_succ_eq_map)
    simpa [hend, pow_succ, Function.comp_def] using h1
  obtain ⟨i, -, hi⟩ := ((M.face_eq_iff d d').1 h).exists_pow_eq'
  rw [← hi]
  clear hi
  induction i with
  | zero => exact IsConj.refl _
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.trans (hstep _)

variable [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G]

/-- The face term keeps the labellings of the edges whose ordered product around the face, read
from any one of its darts, is the identity, and it sends the others to zero. -/
theorem quantumDoubleFaceTerm_apply_of_face_eq {f : F} {d : D} (hd : M.face d = f)
    (ψ : EuclideanSpace ℂ (E → G)) (x : E → G) :
    (M.quantumDoubleFaceTerm o G f ψ).ofLp x =
      if M.faceHolonomy o x d = 1 then ψ.ofLp x else 0 := by
  have h : (∀ d', M.face d' = f → M.faceHolonomy o x d' = 1) ↔ M.faceHolonomy o x d = 1 :=
    ⟨fun h => h d hd, fun h d' hd' =>
      isConj_one_right.1 (h ▸ M.isConj_faceHolonomy o x (hd.trans hd'.symm))⟩
  classical
  rw [quantumDoubleFaceTerm_apply, ite_mul, one_mul, zero_mul]
  exact if_congr h rfl rfl

/-- The Hamiltonian of the quantum double model is `∑_v (1 - A_v) + ∑_f (1 - B_f)`, up to the
constant number of vertices and faces. -/
theorem quantumDoubleHamiltonian_add_card [Fintype V] [DecidableEq V] [Fintype F] :
    M.quantumDoubleHamiltonian o G + ((Fintype.card V + Fintype.card F : ℕ) : ℂ) • 1 =
      ∑ v, (1 - M.quantumDoubleVertexTerm o G v) + ∑ f, (1 - M.quantumDoubleFaceTerm o G f) := by
  simp only [quantumDoubleHamiltonian, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ]
  push_cast
  module

end CombinatorialMapB
