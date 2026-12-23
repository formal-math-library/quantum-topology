import Canon.Lemmas.Supergeometry.Line.FermionConstant
import Canon.Lemmas.Supergeometry.Line.FermionPointAlgebra

/-!
# The algebra of a point in the twists of free fermions

## Main results

* `Supermanifold.FreeFermions.exists_cliffordAlgebra_pointObject`: the twist of degree `n` gives the
  point zero of the line the Clifford algebra of the form `∓ (x₁² + … + x_{|n|}²)`.
-/

open TopologicalSpace Set Module FurtherTheory
open scoped Manifold

noncomputable section

namespace Supermanifold

open LineFamily LineBordism LineBordism.Over

variable {n : ℤ} {T : LineTwist 𝓘(ℝ, PUnit.{1}) PUnit.{1}}
  {p : Fin n.natAbs → (refl pointObject.overPoint).MovingFrame n.natAbs ⊤}

/-- The coefficients in frames of the copies of the point are a basis of the functionals on the
spinors. -/
theorem exists_basis_coeff_pointObject (hp : ∀ i, (p i).1 = i)
    (s : (⊤ : Opens (superDomain 0 0 ⊤).space)) :
    ∃ b : Basis (Fin n.natAbs) ℝ (Dual ℝ (pointObject.refl.fibreSpinors n.natAbs s.1)),
      ∀ i, b i = (p i).coeff s := by
  have hc : Subsingleton pointObject.refl.core := ⟨fun x y => by
    obtain ⟨y, e⟩ := (core_refl pointObject).subset y.2
    obtain ⟨x, e'⟩ := (core_refl pointObject).subset x.2
    exact Subtype.ext (e'.symm.trans ((congrArg _ (Subsingleton.elim x y)).trans e))⟩
  have key {i j : Fin n.natAbs}
      {a b : pointObject.refl.family.spinProj pointObject.refl.core ⁻¹' {s.1}}
      (e : (⟨i, .mk a⟩ : pointObject.refl.Pieces n s.1) = ⟨j, .mk b⟩) : i = j ∧ a.1 = b.1 :=
    ⟨congrArg Sigma.fst e, congrArg Subtype.val
      (LineFamily.eq_of_mk_eq (eq_of_heq (Sigma.mk.inj e).2))⟩
  refine MovingFrame.exists_basis_coeff ⟨?_, fun ⟨i, x⟩ => ?_⟩
  · rintro (i | i) (j | j) e <;> dsimp only [Sum.elim_inl, Sum.elim_inr] at e <;>
      obtain rfl : i = j := (hp i).symm.trans ((key e).1.trans (hp j))
    · rfl
    · exact (Spin.neg_ne_self _ (key e).2.symm).elim
    · exact (Spin.neg_ne_self _ (key e).2).elim
    · rfl
  · obtain ⟨b, hb, rfl⟩ := exists_fibreComponent_eq
      (x : pointObject.refl.family.SpinComponents pointObject.refl.core s)
    refine (Spin.point_eq_iff.1 (Subsingleton.elim b.point ((p i).2.1 s).toSpin.point)).elim
      (fun h => ⟨.inl i, Eq.symm (Sigma.ext (hp i).symm (heq_of_eq ?_))⟩)
      fun h => ⟨.inr i, Eq.symm (Sigma.ext (hp i).symm (heq_of_eq ?_))⟩
    · exact congrArg ConnectedComponents.mk (Subtype.ext h)
    · exact congrArg ConnectedComponents.mk (Subtype.ext h)

namespace FreeFermions

/-- The products of the insertions at the point of the line are a basis. -/
theorem isBasis_insert_pointObject (F : FreeFermions n T) (hp : ∀ i, (p i).1 = i) :
    (T.obj (refl pointObject.overPoint)).IsBasis fun t : Finset (Fin n.natAbs) =>
      F.insert _ (t.sort.map p) :=
  F.isBasis_insert (refl pointObject.overPoint) _ fun s =>
    MovingFrame.exists_basis_product (fun _ hf => Subtype.ext (funext fun a => hf a.1 a.2
      (mem_frontier_core_iff.2 (.inr (surjective_outgoing_refl pointObject _)))))
        (exists_basis_coeff_pointObject hp s)

theorem glue_insert_pointObject (F : FreeFermions n T) (hp : ∀ i, (p i).1 = i)
    {l l' : List (Fin n.natAbs)} (h : (l ++ l').Nodup) :
    (T.glue (.reflRight (refl pointObject.overPoint))).app ⊤ (F.insert _ (l.map p))
      (F.insert _ (l'.map p)) = F.insert _ ((l ++ l').map p) := by
  have e : (l ++ l').map p = l.map p ++ l'.map p := List.map_append
  exact (F.glue_insert_left (refl pointObject.overPoint) (List.forall₂_same.2 fun q _ =>
    q.isImage_self (outgoing_refl_comp pointObject)) _ fun s => e ▸
      MovingFrame.linearIndependent_map (exists_basis_coeff_pointObject hp s) h).trans
        (congrArg (F.insert _) e.symm)

/-- The twist of degree `n` gives the point zero of the line the Clifford algebra with `|n|` odd
generators that anticommute and have the square `-1` if `n` is positive and `1` if `n` is
negative. -/
theorem exists_cliffordAlgebra_pointObject (F : FreeFermions n T) :
    ∃ φ : CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n.natAbs =>
        -(n.sign : ℝ)) ≃ₗ[ℝ] (T.obj (refl pointObject.overPoint)).sections ⊤,
      φ 1 = T.one _ ∧ (∀ x y, φ (x * y) =
        (T.glue (.reflRight (refl pointObject.overPoint))).app ⊤ (φ x) (φ y)) ∧
          ∀ v, (T.obj (refl pointObject.overPoint)).HasDegree (φ (CliffordAlgebra.ι _ v)) 1 := by
  have hS := isPoint_superDomain
  choose q hq using fun i => LineObject.exists_frames hS pointObject (k := n.natAbs) i
  let p i : (refl pointObject.overPoint).MovingFrame n.natAbs ⊤ := (i, (q i default).2)
  have hp i : (p i).1 = i := rfl
  clear_value p
  have h₁ (x) : (T.glue (.reflRight (refl pointObject.overPoint))).app ⊤ x (T.one _) = x :=
    (congrArg _ ((T.obj (refl pointObject.overPoint)).restrict_refl _ _).symm).trans
      (T.glue_one (.reflRight (refl pointObject.overPoint)) (outgoing_refl_comp pointObject) ⊤ x)
  have h₂ (a b x : (T.obj (refl pointObject.overPoint)).sections ⊤) :=
    (T.glue_reflRight_assoc (refl pointObject.overPoint) a b x).symm
  have h₃ (i) := F.glue_insert_self_pointObject (p i)
  have h₄ := (F.isBasis_insert_pointObject hp).bijective_real hS
  have h₅ {l l'} := F.glue_insert_pointObject hp (l := l) (l' := l')
  have h₆ (i k) := F.insert_pair_add_swap _ (p i) (p k)
  have h₇ (i) := F.hasDegree_insert _ [p i]
  obtain ⟨φ, h₁, h₂, hφ⟩ := CliffordAlgebra.exists_linearEquiv_of_lists h₁ h₂ h₄ (fun _ _ => h₅)
    (ε := fun _ => -(n.sign : ℝ)) (fun i => (h₃ i).trans (by
      rw [← Int.cast_neg, Int.cast_smul_eq_zsmul, List.map_nil])) (fun i k _ => h₆ i k)
    (LinearEquiv.refl ℝ _) (Q := QuadraticMap.weightedSumSquares ℝ fun _ => -(n.sign : ℝ))
    fun v => by simp [sq]
  refine ⟨φ, h₁, h₂, fun v => ?_⟩
  rw [hφ, ModuleSheaf.HasDegree, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => (map_smul _ _ _).trans ?_
  exact (congrArg (v i • ·) (h₇ i)).trans (smul_comm _ _ _)

/-- In degree `n` the algebra of the point zero of the line has dimension `2 ^ |n|`. -/
theorem finrank_pointObject (F : FreeFermions n T) :
    finrank ℝ ((T.obj (refl pointObject.overPoint)).sections ⊤) = 2 ^ n.natAbs := by
  choose q hq using fun i =>
    LineObject.exists_frames isPoint_superDomain pointObject (k := n.natAbs) i
  have h := (F.isBasis_insert_pointObject (p := fun i => (i, (q i default).2))
    fun _ => rfl).bijective_real isPoint_superDomain
  rw [← (LinearEquiv.ofBijective _ h).finrank_eq, finrank_fintype_fun_eq_card, Fintype.card_finset,
    Fintype.card_fin]

/-- The dimension of the algebra of the point zero of the line determines the degree up to sign. -/
theorem natAbs_eq (F : FreeFermions n T) {k : ℤ} (φ : CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ fun _ : Fin k.natAbs => -(k.sign : ℝ)) ≃ₗ[ℝ]
      (T.obj (refl pointObject.overPoint)).sections ⊤) : k.natAbs = n.natAbs := by
  obtain ⟨T', ⟨F'⟩⟩ := exists_freeFermions k
  obtain ⟨φ', -⟩ := F'.exists_cliffordAlgebra_pointObject
  exact Nat.pow_right_injective le_rfl (F'.finrank_pointObject.symm.trans
    ((φ'.symm.trans φ).finrank_eq.trans F.finrank_pointObject))

/-- An odd vector in the plane of an even one and an odd one is a multiple of the latter. -/
private theorem eq_smul_of_odd {V : Type*} [AddCommGroup V] [Module ℝ V] {P : V →ₗ[ℝ] V}
    {u e x : V} {a b : ℝ} (h₀ : u ≠ 0) (hu : P u = u) (he : P e = -e) (hx : P x = -x)
    (h : a • u + b • e = x) : x = b • e := by
  have h₁ : (2 * a) • u = 0 := by
    rw [← h, map_add, map_smul, map_smul, hu, he] at hx
    linear_combination (norm := module) hx
  have ha : a = 0 := by simpa [h₀] using h₁
  rw [← h, ha, zero_smul, zero_add]

private theorem apply_smul_self {V : Type*} [AddCommGroup V] [Module ℝ V]
    {m : V →ₗ[ℝ] V →ₗ[ℝ] V} {u e : V} {z : ℤ} (h : m e e = -z • u) (b : ℝ) :
    m (b • e) (b • e) = (-(z : ℝ) * b ^ 2) • u := by
  rw [map_smul, map_smul, LinearMap.smul_apply, h, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_neg]
  module

/-- In degree `1` and `-1` the odd elements of the algebra of the point zero of the line have the
squares `-r²` and `r²`. -/
theorem exists_glue_self_eq (F : FreeFermions n T) (hn : n.natAbs = 1)
    {x : (T.obj (refl pointObject.overPoint)).sections ⊤} (hx : (T.obj _).HasDegree x 1) :
    ∃ r : ℝ, (T.glue (.reflRight (refl pointObject.overPoint))).app ⊤ x x =
      (-(n.sign : ℝ) * r ^ 2) • T.one _ := by
  let i : Fin n.natAbs := ⟨0, hn ▸ one_pos⟩
  obtain ⟨q, -⟩ := LineObject.exists_frames isPoint_superDomain pointObject i
  have hi (j : Fin n.natAbs) : j = i := by ext; omega
  let p := q default
  have h := (F.isBasis_insert_pointObject (p := fun _ => p) fun j =>
    (hi _).trans (hi j).symm).bijective_real isPoint_superDomain
  obtain ⟨c, hc⟩ := h.surjective x
  have hu : (Finset.univ : Finset (Finset (Fin n.natAbs))) = {∅, {i}} := by
    have h : (Finset.univ : Finset (Fin n.natAbs)) = {i} := by ext j; simp [hi]
    rw [← Finset.powerset_univ, h]
    rfl
  rw [Fintype.linearCombination_apply, hu, Finset.sum_pair (Finset.singleton_ne_empty _).symm,
    Finset.sort_singleton, Finset.sort_empty] at hc
  have h₁ := F.glue_insert_self_pointObject p
  have hx := eq_smul_of_odd (P := (T.obj (refl pointObject.overPoint)).parity ⊤)
    (F.insert_nil_ne_zero (U := ⊤) pointObject.overPoint
      (s := isPoint_superDomain.2.2.some.default) trivial)
    ((F.hasDegree_insert _ []).trans (one_zsmul _))
    ((F.hasDegree_insert _ [p]).trans (neg_one_zsmul _)) (hx.trans (neg_one_zsmul _)) hc
  refine ⟨c {i}, hx ▸ (apply_smul_self h₁ _).trans (congrArg _ ?_)⟩
  exact (F.insert_nil _ _).trans ((T.obj _).restrict_refl _ _)

private theorem sign_eq_of_mul_sq {k n : ℤ} {r : ℝ} (hk : k ≠ 0) (hn : n.natAbs = 1)
    (h : (k.sign : ℝ) = n.sign * r ^ 2) : k.sign = n.sign := by
  obtain rfl | rfl := Int.natAbs_eq_natAbs_iff.1 (hn.trans Int.natAbs_one.symm) <;>
    rcases hk.lt_or_gt with hk | hk
  · norm_num [Int.sign_eq_neg_one_of_neg hk] at h
    nlinarith [sq_nonneg r]
  · exact Int.sign_eq_one_of_pos hk
  · exact Int.sign_eq_neg_one_of_neg hk
  · norm_num [Int.sign_eq_one_of_pos hk] at h
    nlinarith [sq_nonneg r]

/-- The sign of the squares in the algebra of the point zero of the line determines the sign of the
degree. -/
theorem sign_eq (F : FreeFermions n T) (hn : n.natAbs = 1) {k : ℤ} (hk : k ≠ 0)
    (h : ∃ φ : CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ fun _ : Fin k.natAbs =>
        -(k.sign : ℝ)) ≃ₗ[ℝ] (T.obj (refl pointObject.overPoint)).sections ⊤,
      φ 1 = T.one _ ∧ (∀ x y, φ (x * y) =
        (T.glue (.reflRight (refl pointObject.overPoint))).app ⊤ (φ x) (φ y)) ∧
          ∀ v, (T.obj (refl pointObject.overPoint)).HasDegree (φ (CliffordAlgebra.ι _ v)) 1) :
    k.sign = n.sign := by
  obtain ⟨φ, h₁, h₂, h₃⟩ := h
  obtain ⟨r, hr⟩ := F.exists_glue_self_eq hn (h₃ (Pi.single ⟨0, Int.natAbs_pos.2 hk⟩ 1))
  rw [← h₂, CliffordAlgebra.ι_sq_scalar, Algebra.algebraMap_eq_smul_one, map_smul, h₁] at hr
  have h₀ : T.one pointObject.overPoint ≠ 0 := fun h => F.insert_nil_ne_zero (U := ⊤)
    pointObject.overPoint (s := isPoint_superDomain.2.2.some.default) trivial
      ((F.insert_nil _ _).trans ((congrArg _ h).trans (map_zero _)))
  have hr := smul_left_injective ℝ h₀ hr
  exact sign_eq_of_mul_sq hk hn (r := r) (by simpa [Pi.single_apply] using hr)

end FreeFermions

end Supermanifold

end
