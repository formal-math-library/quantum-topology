import Canon.Other.Proofs.FiniteType.LieWeightSystem
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Space
import Canon.Other.Proofs.Lemmas.FiniteType.LieWeight.EvaluationIHX
import Mathlib.Data.FinEnum

/-!
# Evaluations of closed Jacobi diagrams and the STU relation

The new vertex of the merged diagram contracts with the Casimir tensor to the bracket, which the
supertrace of a product in a representation turns into the supercommutator of two neighbours.
-/

namespace Canon.FiniteType

open Module

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] {g : LieSuperalgebra K L}
  {B : LinearMap.BilinForm K L}

/-- Replacing two neighbouring factors by their twisted commutator. -/
theorem prod_ofFn_merge {A : Type*} [Ring A] [Algebra K A] (c : K) :
    ∀ (p m : ℕ) (hp : p < m) (y : Fin (m + 1) → A),
      (List.ofFn fun q : Fin m =>
        if (q : ℕ) < p then y q.castSucc
        else if (q : ℕ) = p then
          y ⟨p, by omega⟩ * y ⟨p + 1, by omega⟩ - c • (y ⟨p + 1, by omega⟩ * y ⟨p, by omega⟩)
        else y q.succ).prod =
      (List.ofFn y).prod -
        c • (List.ofFn (y ∘ Equiv.swap ⟨p, by omega⟩ ⟨p + 1, by omega⟩)).prod
  | p, 0, hp, _ => absurd hp (Nat.not_lt_zero p)
  | 0, m + 1, _, y => by
    simp only [List.ofFn_succ, List.prod_cons, Function.comp_apply]
    simp [Equiv.swap_apply_def, Fin.ext_iff, sub_mul, mul_assoc]
  | p + 1, m + 1, hp, y => by
    rw [List.ofFn_succ, List.ofFn_succ (f := y), List.ofFn_succ (f := y ∘ Equiv.swap _ _)]
    simp only [List.prod_cons, Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, if_true,
      Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
    have h := prod_ofFn_merge c p m (by omega) fun q => y q.succ
    simp only [Fin.succ_castSucc] at h
    have hsw : (fun q : Fin (m + 1) => (y ∘ Equiv.swap (⟨p + 1, by omega⟩ : Fin (m + 2))
        ⟨p + 1 + 1, by omega⟩) q.succ) = (fun q : Fin (m + 1) => y q.succ) ∘
          Equiv.swap ⟨p, by omega⟩ ⟨p + 1, by omega⟩ := by
      funext q
      simp only [Function.comp_apply, Equiv.swap_apply_def, Fin.ext_iff, Fin.val_succ]
      congr 1
      split_ifs <;> first | (exfalso; omega) | (ext; simp)
    have h0 : Equiv.swap (⟨p + 1, by omega⟩ : Fin (m + 2)) ⟨p + 1 + 1, by omega⟩ 0 = 0 :=
      Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    rw [hsw, Function.comp_apply, h0]
    refine (congrArg (y 0 * ·) h).trans ?_
    rw [mul_sub, mul_smul_comm]

namespace LieSuperalgebra.Representation

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {G : SuperGrading K V}

omit [FiniteDimensional K V] in
/-- A functional of a product sees the bracket of two neighbours as their supercommutator. -/
theorem coefficientForm_merge (ρ : g.Representation G) (φ : Module.End K V →ₗ[K] K) {m p : ℕ}
    (hp : p < m) (x : Fin (m + 1) → L) (t : Fin (m + 1) → ZMod 2) (hx : ∀ q, x q ∈ g.part (t q)) :
    ρ.coefficientForm φ m (fun q : Fin m =>
        if (q : ℕ) < p then x q.castSucc
        else if (q : ℕ) = p then g.bracket (x ⟨p, by omega⟩) (x ⟨p + 1, by omega⟩)
        else x q.succ) =
      ρ.coefficientForm φ (m + 1) x - koszulSign K (t ⟨p, by omega⟩) (t ⟨p + 1, by omega⟩) *
        ρ.coefficientForm φ (m + 1) (x ∘ Equiv.swap ⟨p, by omega⟩ ⟨p + 1, by omega⟩) := by
  rw [coefficientForm_apply, coefficientForm_apply, coefficientForm_apply, ← smul_eq_mul,
    ← map_smul, ← map_sub]
  refine congrArg _ (Eq.trans ?_ (prod_ofFn_merge _ p m hp fun q => ρ.toLinearMap (x q)))
  congr 1
  refine congrArg _ (funext fun q => ?_)
  split_ifs
  · rfl
  · exact ρ.map_bracket _ (hx _) _ (hx _)
  · rfl

/-- Cyclic rotations of the arguments of the supertrace of a product cost their Koszul sign. -/
theorem isRenumberedForm_finRotate_pow (ρ : g.Representation G) (k r : ℕ) :
    IsRenumberedForm g (finRotate k ^ r) (ρ.supertraceForm k) (ρ.supertraceForm k) := by
  have comp : ∀ {π₁ π₂ : Equiv.Perm (Fin k)},
      IsRenumberedForm g π₁ (ρ.supertraceForm k) (ρ.supertraceForm k) →
      IsRenumberedForm g π₂ (ρ.supertraceForm k) (ρ.supertraceForm k) →
      IsRenumberedForm g (π₂ * π₁) (ρ.supertraceForm k) (ρ.supertraceForm k) := by
    intro π₁ π₂ h₁ h₂ x t hx ht
    have e₂ := h₂ (x ∘ π₁.symm) (t ∘ π₁.symm) (fun q => hx _)
      ((Equiv.sum_comp π₁.symm t).trans ht)
    have hc : orderSign K (id : Fin k → Fin k) π₂ (t ∘ π₁.symm) =
        orderSign K π₁ (π₂ ∘ π₁) t := by
      rw [← orderSign_comp π₁ (id : Fin k → Fin k) π₂ (t ∘ π₁.symm)]
      congr 1
      funext q
      simp
    have hx' : x ∘ (π₂ * π₁).symm = (x ∘ π₁.symm) ∘ π₂.symm := rfl
    rw [hx', e₂, h₁ x t hx ht, hc, ← mul_assoc, mul_comm (orderSign K π₁ _ t),
      orderSign_mul (π := (id : Fin k → Fin k)) (π' := π₁) (π'' := ⇑π₂ ∘ ⇑π₁)
        Function.injective_id π₁.injective (π₂.injective.comp π₁.injective)]
    rfl
  have inv : ∀ {π : Equiv.Perm (Fin k)},
      IsRenumberedForm g π.symm (ρ.supertraceForm k) (ρ.supertraceForm k) →
      IsRenumberedForm g π (ρ.supertraceForm k) (ρ.supertraceForm k) := by
    intro π h x t hx ht
    have e := h (x ∘ π.symm) (t ∘ π.symm) (fun q => hx _) ((Equiv.sum_comp π.symm t).trans ht)
    have hc : orderSign K (id : Fin k → Fin k) π.symm (t ∘ π.symm) =
        orderSign K (id : Fin k → Fin k) π t := by
      rw [orderSign_comm (id : Fin k → Fin k) π t,
        ← orderSign_comp π (id : Fin k → Fin k) π.symm (t ∘ π.symm)]
      congr 1
      · funext q; simp
      · funext q; simp
    have hx' : (x ∘ π.symm) ∘ π.symm.symm = x := by funext q; simp
    rw [hx', hc] at e
    rw [e, ← mul_assoc, orderSign_mul_self, one_mul]
  have one : IsRenumberedForm g (1 : Equiv.Perm (Fin k)) (ρ.supertraceForm k)
      (ρ.supertraceForm k) := fun x t _ _ => by
    rw [Equiv.Perm.one_def, Equiv.refl_symm, Equiv.coe_refl, Function.comp_id, orderSign_self,
      one_mul]
  have single : IsRenumberedForm g (finRotate k) (ρ.supertraceForm k) (ρ.supertraceForm k) := by
    cases k with
    | zero =>
      rwa [show finRotate 0 = 1 from Subsingleton.elim _ _]
    | succ m =>
      refine inv fun x t hx ht => ?_
      rw [Equiv.symm_symm, ρ.supertraceForm_rotate x (hx 0)]
      congr 1
      have hval : ∀ q : Fin (m + 1), q ≠ 0 →
          ((finRotate (m + 1)).symm q : ℕ) + 1 = q := fun q hq => val_finRotate_symm_of_ne_zero hq
      have hlast : ((finRotate (m + 1)).symm 0 : ℕ) = m := by
        rw [(finRotate_symm_eq_last_iff (k := (0 : Fin (m + 1)))).2 rfl, Fin.val_last]
      have hrest : ∑ y ∈ Finset.univ.erase (0 : Fin (m + 1)), t y = t 0 := by
        have h := (Finset.add_sum_erase Finset.univ t (Finset.mem_univ 0)).trans ht
        exact ((neg_eq_of_add_eq_zero_right h).symm).trans (CharTwo.neg_eq (t 0))
      rw [orderSign, Finset.prod_eq_single (0 : Fin (m + 1)),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin (m + 1))),
        if_neg (fun h => lt_irrefl _ h.1), one_mul]
      · have hk : koszulSign K (t 0) (t 0) =
            ∏ y ∈ Finset.univ.erase (0 : Fin (m + 1)), koszulSign K (t 0) (t y) := by
          rw [← koszulSign_sum_right, hrest]
        rw [hk]
        refine Finset.prod_congr rfl fun y hy => (if_pos ?_).symm
        have hy0 := Finset.ne_of_mem_erase hy
        refine ⟨Fin.pos_iff_ne_zero.2 hy0, ?_⟩
        rw [Fin.lt_def, hlast]
        have := hval y hy0
        omega
      · intro z _ hz
        refine Finset.prod_eq_one fun y _ => if_neg fun h => ?_
        rcases eq_or_ne y 0 with rfl | hy
        · exact absurd h.1 (by simp)
        · have h₁ := hval y hy
          have h₂ := hval z hz
          simp only [id_eq, Fin.lt_def] at h
          omega
      · simp
  induction r with
  | zero => rwa [pow_zero]
  | succ r ih =>
    rw [pow_succ]
    exact comp single ih

end LieSuperalgebra.Representation

namespace JacobiDiagram

variable [FiniteDimensional K L]

/-- The value of a diagram whose ends are named by `α`. -/
theorem lieValue_eq_sum_of_equiv {X : Skeleton} {C : Type*} {D : JacobiDiagram X C} {k : ℕ}
    (o : Fin k ≃ (Σ x, Fin (D.numPoints x)) ⊕ Fin D.numLegs) {I : Type*} [Fintype I]
    [DecidableEq I] {b : Basis I K L} {p : I → ZMod 2}
    (hb : IsHomogeneousBasis g.toSuperGrading b p) (hB : g.IsMetric B) {α : Type*} [Fintype α]
    [DecidableEq α] (E : α ≃ D.Ends) {μ : α → α} (hμ : ∀ a, E (μ a) = D.mate (E a))
    {β : Type*} [LinearOrder β] {Q : α → β} (hQ : IsAdjacentRanking μ Q)
    (Ψ : MultilinearMap K (fun _ : Fin k => L) K) :
    D.lieValue g B o Ψ = ∑ i : α → I, orderSign K (D.rowRank o ∘ E) Q (p ∘ i) *
      (∏ a with Q a < Q (μ a), (LinearMap.BilinForm.toMatrix b B)⁻¹ (i a) (i (μ a))) *
        D.labelForm o b g B Ψ (i ∘ E.symm) := by
  have hμ' : ∀ a, μ a = E.symm (D.mate (E a)) := fun a => E.eq_symm_apply.2 (hμ a)
  rw [lieValue, ← contractInBasis_eq_contract hb hB.nondegenerate (D.isChordWord_row o),
    contractInBasis_eq_sum_pairing hb hB.nondegenerate hB.even hB.supersymm
      (μ := μ) (fun a => by simp [hμ']) (fun a h => D.mate_ne (E a) (by rw [← hμ, h]))
      ((D.rowEquiv o).trans E.symm) (fun x y => ?_) hQ]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hF : blockForm (g.vertexForm B) D.numVertices Ψ (b ∘ i ∘ (D.rowEquiv o).trans E.symm) =
        D.labelForm o b g B Ψ (i ∘ E.symm) := D.blockForm_rowEquiv o b Ψ (i ∘ E.symm)
    rw [orderSign_congr (π := ⇑((D.rowEquiv o).trans E.symm).symm) (π' := Q)
      (π₁ := D.rowRank o ∘ E) (π₁' := Q) (fun _ _ => Fin.lt_def) (fun _ _ => Iff.rfl), hF]
  · simp only [Sym2.eq_iff, Equiv.trans_apply, EmbeddingLike.apply_eq_iff_eq, hμ',
      E.apply_symm_apply]
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact .inl h
      · exact .inr ((D.rowEquiv o).symm_apply_eq.1 h)
    · rintro (rfl | h)
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨by rw [← h, mate_mate, Equiv.symm_apply_apply],
          by rw [h, Equiv.symm_apply_apply]⟩

variable (T : JacobiDiagram Skeleton.circle Empty)

/-- The part of an end in the comparison of a merged diagram with the diagram it comes from: the two
new ends, the old vertices, the points before the merged ones, these two, and the points after. -/
def mergeBlock (p : ℕ) : T.Ends ⊕ Fin 2 → Fin 7
  | .inr i => if i = 0 then 0 else 1
  | .inl (.inl _) => 2
  | .inl (.inr (.inl ⟨_, q⟩)) =>
    if (q : ℕ) < p then 3 else if (q : ℕ) = p then 4 else if (q : ℕ) = p + 1 then 5 else 6
  | .inl (.inr (.inr _)) => 6

omit [FiniteDimensional K L] in
theorem points_cases (z : (Σ x, Fin (T.numPoints x)) ⊕ Fin T.numLegs) :
    ∃ q, z = .inl ⟨.inl 0, q⟩ :=
  ⟨T.pointsEquiv.symm z, (T.pointsEquiv.apply_symm_apply z).symm⟩

/-- The ends of the merged diagram, named by those of the diagram and two new ones. -/
noncomputable def mergeEquiv (p : ℕ) (hp : p + 1 < T.numPoints (.inl 0)) :
    T.Ends ⊕ Fin 2 ≃ (T.mergePoints (.inl 0) p hp).Ends :=
  Equiv.ofBijective _ (T.mergeEnd_bijective (.inl 0) p hp)

omit [FiniteDimensional K L] in
theorem mergeEquiv_apply (p : ℕ) (hp : p + 1 < T.numPoints (.inl 0)) (z : T.Ends ⊕ Fin 2) :
    T.mergeEquiv p hp z = T.mergeEnd (.inl 0) p hp z := rfl

omit [FiniteDimensional K L] in
theorem numPoints_mergePoints (p : ℕ) (hp : p + 1 < T.numPoints (.inl 0)) :
    (T.mergePoints (.inl 0) p hp).numPoints (.inl 0) = T.numPoints (.inl 0) - 1 := by
  show (if (Sum.inl 0 : Skeleton.circle.Component) = .inl 0 then T.numPoints (.inl 0) - 1
    else T.numPoints (.inl 0)) = _
  rw [if_pos rfl]

omit [FiniteDimensional K L] in
theorem mergeEnd_first (p : ℕ) (hp : p + 1 < T.numPoints (.inl 0)) :
    T.mergeEnd (.inl 0) p hp (.inl (pointEnd (.inl 0) ⟨p, by omega⟩)) =
      vertexEnd (Fin.last T.numVertices) 2 := by
  simp [mergeEnd]

omit [FiniteDimensional K L] in
theorem mergeEnd_second (p : ℕ) (hp : p + 1 < T.numPoints (.inl 0)) :
    T.mergeEnd (.inl 0) p hp (.inl (pointEnd (.inl 0) ⟨p + 1, hp⟩)) =
      vertexEnd (Fin.last T.numVertices) 1 := by
  simp [mergeEnd]

omit [FiniteDimensional K L] in
theorem mergeEnd_other (p : ℕ) (hp : p + 1 < T.numPoints (.inl 0))
    (q : Fin (T.numPoints (.inl 0))) (h₁ : (q : ℕ) ≠ p) (h₂ : (q : ℕ) ≠ p + 1) :
    ∃ r : Fin ((T.mergePoints (.inl 0) p hp).numPoints (.inl 0)),
      T.mergeEnd (.inl 0) p hp (.inl (pointEnd (.inl 0) q)) = pointEnd (.inl 0) r ∧
      (r : ℕ) = if p + 1 < (q : ℕ) then (q : ℕ) - 1 else (q : ℕ) := by
  refine ⟨⟨if p + 1 < (q : ℕ) then (q : ℕ) - 1 else (q : ℕ), ?_⟩, ?_, rfl⟩
  · have := q.2
    have := T.numPoints_mergePoints p hp
    show _ < (if (Sum.inl 0 : Skeleton.circle.Component) = .inl 0 then T.numPoints (.inl 0) - 1
      else T.numPoints (.inl 0))
    rw [if_pos rfl]
    split_ifs <;> omega
  · simp [mergeEnd, h₁, h₂]
    rfl

omit [FiniteDimensional K L] in
/-- Where the ends of a merged diagram stand in its row, and in the row in which the two new ends
come first and the ends of the original diagram follow. -/
theorem merge_cases (p : ℕ) (hp : p + 1 < T.numPoints (.inl 0)) (z : T.Ends ⊕ Fin 2) :
    let R := fun z => (T.mergePoints (.inl 0) p hp).rowRank
      (T.mergePoints (.inl 0) p hp).pointsEquiv (T.mergeEquiv p hp z)
    let O := Sum.elim (fun a => T.rowRank T.pointsEquiv a + 2) fun i : Fin 2 => (i : ℕ)
    (z = .inr 0 ∧ T.mergeBlock p z = 0 ∧ R z = 3 * T.numVertices ∧ O z = 0) ∨
    (z = .inr 1 ∧ T.mergeBlock p z = 1 ∧ R z = 3 * T.numVertices + 3 + p ∧ O z = 1) ∨
    (∃ w j, z = .inl (vertexEnd w j) ∧ T.mergeBlock p z = 2 ∧ R z = 3 * w + j ∧
      O z = 3 * w + j + 2) ∨
    (∃ q : Fin (T.numPoints (.inl 0)), (q : ℕ) < p ∧ z = .inl (pointEnd (.inl 0) q) ∧
      T.mergeBlock p z = 3 ∧ R z = 3 * T.numVertices + 3 + q ∧
      O z = 3 * T.numVertices + q + 2) ∨
    (z = .inl (pointEnd (.inl 0) ⟨p, by omega⟩) ∧ T.mergeBlock p z = 4 ∧
      R z = 3 * T.numVertices + 2 ∧ O z = 3 * T.numVertices + p + 2) ∨
    (z = .inl (pointEnd (.inl 0) ⟨p + 1, hp⟩) ∧ T.mergeBlock p z = 5 ∧
      R z = 3 * T.numVertices + 1 ∧ O z = 3 * T.numVertices + p + 3) ∨
    (∃ q : Fin (T.numPoints (.inl 0)), p + 1 < (q : ℕ) ∧ z = .inl (pointEnd (.inl 0) q) ∧
      T.mergeBlock p z = 6 ∧ R z + 1 = 3 * T.numVertices + 3 + q ∧
      O z = 3 * T.numVertices + q + 2) := by
  intro R O
  set S := T.mergePoints (.inl 0) p hp
  have hv : ∀ (w : Fin S.numVertices) j, S.rowRank S.pointsEquiv (vertexEnd w j) =
      3 * (w : ℕ) + j :=
    S.rowRank_vertexEnd _
  have hq : ∀ q, S.rowRank S.pointsEquiv (pointEnd (.inl 0) q) = S.numVertices * 3 + q :=
    S.rowRank_outer _
  have hS : S.numVertices = T.numVertices + 1 := rfl
  have hTv : ∀ w j, T.rowRank T.pointsEquiv (vertexEnd w j) = 3 * w + j := T.rowRank_vertexEnd _
  have hTq : ∀ q, T.rowRank T.pointsEquiv (pointEnd (.inl 0) q) = T.numVertices * 3 + q :=
    T.rowRank_outer _
  rcases z with (⟨w, j⟩ | z) | j
  · exact .inr (.inr (.inl ⟨w, j, rfl, rfl, hv w.castSucc j, by simp [O, hTv w j]⟩))
  · obtain ⟨q, rfl⟩ := T.points_cases z
    have key : ∀ e, T.mergeEnd (.inl 0) p hp (.inl (pointEnd (.inl 0) q)) = e →
        R (.inl (pointEnd (.inl 0) q)) = S.rowRank S.pointsEquiv e := fun e h => h ▸ rfl
    have hO : O (.inl (pointEnd (.inl 0) q)) = 3 * T.numVertices + q + 2 := by
      simp [O, hTq q, mul_comm]
    by_cases h₀ : (q : ℕ) = p
    · obtain ⟨q, hq'⟩ := q
      obtain rfl : q = p := h₀
      exact .inr (.inr (.inr (.inr (.inl ⟨rfl, by simp [mergeBlock],
        (key _ (T.mergeEnd_first q hp)).trans (hv (Fin.last T.numVertices) 2), hO⟩))))
    by_cases h₁ : (q : ℕ) = p + 1
    · obtain ⟨q, hq'⟩ := q
      obtain rfl : q = p + 1 := h₁
      exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, by simp [mergeBlock],
        (key _ (T.mergeEnd_second p hp)).trans (hv (Fin.last T.numVertices) 1), hO⟩)))))
    obtain ⟨r, hr, hr'⟩ := T.mergeEnd_other p hp q h₀ h₁
    have hR : R (.inl (pointEnd (.inl 0) q)) = (T.numVertices + 1) * 3 + r :=
      (key _ hr).trans (hq r)
    simp only [pointEnd] at hR hO
    by_cases h : (q : ℕ) < p
    · rw [if_neg (by omega)] at hr'
      exact .inr (.inr (.inr (.inl ⟨q, h, rfl, by simp [mergeBlock, h],
        by omega, hO⟩)))
    · rw [if_pos (by omega)] at hr'
      exact .inr (.inr (.inr (.inr (.inr (.inr ⟨q, by omega, rfl,
        by simp [mergeBlock, h, h₀, h₁], by omega, hO⟩)))))
  · fin_cases j
    · exact .inl ⟨rfl, rfl, hv (Fin.last _) 0, rfl⟩
    · have h : ∀ r, T.mergeEnd (.inl 0) p hp (.inr 1) = pointEnd (.inl 0) r →
          R (.inr 1) = (T.numVertices + 1) * 3 + r := fun r h =>
        (congrArg (S.rowRank S.pointsEquiv) h).trans (hq r)
      refine .inr (.inl ⟨rfl, rfl, (h _ rfl).trans ?_, rfl⟩)
      simp only
      omega

omit [FiniteDimensional K L] in
/-- The blocks of a merged diagram in their two orders. -/
theorem orderSign_mergeBlocks (S : Fin 7 → ZMod 2) (h : S 2 = 0) :
    orderSign K (![1, 5, 0, 4, 3, 2, 6] : Fin 7 → Fin 7) (id : Fin 7 → Fin 7) S =
      koszulSign K (S 3) (S 1 + S 5 + S 4) * koszulSign K (S 1) (S 5 + S 4) *
        koszulSign K (S 5) (S 4) := by
  simp only [orderSign, Fin.prod_univ_succ, Fin.prod_univ_zero]
  simp [h, koszulSign_add_right]
  rw [koszulSign_comm (S 4) (S 1), koszulSign_comm (S 4) (S 3), koszulSign_comm (S 5) (S 1),
    koszulSign_comm (S 5) (S 3), koszulSign_comm (S 3) (S 1)]
  ring

omit [FiniteDimensional K L] in
/-- The sign of moving the two new ends of a merged diagram to the front. -/
theorem orderSign_merge (p : ℕ) (hp : p + 1 < T.numPoints (.inl 0))
    (s : T.Ends ⊕ Fin 2 → ZMod 2) (hv : ∀ w, ∑ j, s (.inl (vertexEnd w j)) = 0) :
    orderSign K (fun z => (T.mergePoints (.inl 0) p hp).rowRank
        (T.mergePoints (.inl 0) p hp).pointsEquiv (T.mergeEquiv p hp z))
      (Sum.elim (fun a => T.rowRank T.pointsEquiv a + 2) fun i : Fin 2 => (i : ℕ)) s =
    koszulSign K (∑ z with T.mergeBlock p z = 3, s z)
        (s (.inr 1) + s (.inl (pointEnd (.inl 0) ⟨p + 1, hp⟩)) +
          s (.inl (pointEnd (.inl 0) ⟨p, by omega⟩))) *
      koszulSign K (s (.inr 1)) (s (.inl (pointEnd (.inl 0) ⟨p + 1, hp⟩)) +
          s (.inl (pointEnd (.inl 0) ⟨p, by omega⟩))) *
      koszulSign K (s (.inl (pointEnd (.inl 0) ⟨p + 1, hp⟩)))
        (s (.inl (pointEnd (.inl 0) ⟨p, by omega⟩))) := by
  set A := (pointEnd (.inl 0) ⟨p + 1, hp⟩ : T.Ends) with hA
  set Bd := (pointEnd (.inl 0) ⟨p, by omega⟩ : T.Ends) with hBd
  rw [orderSign_blocks_of_agree (T.mergeBlock p) (![1, 5, 0, 4, 3, 2, 6] : Fin 7 → Fin 7)
    (id : Fin 7 → Fin 7)]
  · have hone : ∀ (n : Fin 7) (e : T.Ends ⊕ Fin 2), T.mergeBlock p e = n →
        (∀ z, T.mergeBlock p z = n → z = e) → (∑ z with T.mergeBlock p z = n, s z) = s e :=
      fun n e h h' => by
        rw [show Finset.univ.filter (fun z => T.mergeBlock p z = n) = {e} from
          Finset.ext fun z => by
            rw [Finset.mem_filter_univ, Finset.mem_singleton]
            exact ⟨h' z, fun e' => e'.symm ▸ h⟩, Finset.sum_singleton]
    have only' : ∀ z, (T.mergeBlock p z = 0 → z = .inr 0) ∧ (T.mergeBlock p z = 1 → z = .inr 1) ∧
        (T.mergeBlock p z = 2 → ∃ x, .inl (.inl x) = z) ∧
        (T.mergeBlock p z = 4 → z = .inl Bd) ∧ (T.mergeBlock p z = 5 → z = .inl A) := by
      intro z
      rcases T.merge_cases p hp z with ⟨hz, e, -⟩ | ⟨hz, e, -⟩ | ⟨w, j, hz, e, -⟩ |
          ⟨q, -, hz, e, -⟩ | ⟨hz, e, -⟩ | ⟨hz, e, -⟩ | ⟨q, -, hz, e, -⟩ <;>
        rw [e] <;> refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
        first
        | exact absurd h (by decide)
        | exact hz
        | exact ⟨(w, j), hz.symm⟩
    rw [orderSign_mergeBlocks _ ?_, hone 1 (.inr 1) rfl fun z => (only' z).2.1,
      hone 4 (.inl Bd) (by simp [mergeBlock, hBd]) fun z => (only' z).2.2.2.1,
      hone 5 (.inl A) (by simp [mergeBlock, hA]) fun z => (only' z).2.2.2.2]
    rw [show Finset.univ.filter (fun z => T.mergeBlock p z = 2) =
        Finset.univ.image (fun wj : Fin T.numVertices × Fin 3 => .inl (.inl wj)) from
      Finset.ext fun z => by
        rw [Finset.mem_filter_univ, Finset.mem_image]
        exact ⟨fun h => ⟨((only' z).2.2.1 h).choose, Finset.mem_univ _,
          ((only' z).2.2.1 h).choose_spec⟩, fun ⟨x, _, hx⟩ => hx ▸ rfl⟩,
      Finset.sum_image fun x _ y _ h => Sum.inl_injective (Sum.inl_injective h),
      Fintype.sum_prod_type]
    exact Finset.sum_eq_zero fun w _ => hv w
  all_goals intro x y
  all_goals
    rcases T.merge_cases p hp x with ⟨hx, e, a, a'⟩ | ⟨hx, e, a, a'⟩ | ⟨w, j, hx, e, a, a'⟩ |
        ⟨q, hq, hx, e, a, a'⟩ | ⟨hx, e, a, a'⟩ | ⟨hx, e, a, a'⟩ | ⟨q, hq, hx, e, a, a'⟩ <;>
      rcases T.merge_cases p hp y with ⟨hy, f, c, c'⟩ | ⟨hy, f, c, c'⟩ | ⟨w', j', hy, f, c, c'⟩ |
        ⟨q', hq', hy, f, c, c'⟩ | ⟨hy, f, c, c'⟩ | ⟨hy, f, c, c'⟩ | ⟨q', hq', hy, f, c, c'⟩ <;>
      dsimp only at a a' c c' ⊢ <;> rw [e, f] <;> intro hne <;> simp at hne ⊢ <;> omega

omit [FiniteDimensional K L] in
/-- The forms of a merged diagram on a labelling, with the new vertex singled out. -/
theorem labelForm_merge {I : Type*} (b : Basis I K L) (p : ℕ) (hp : p + 1 < T.numPoints (.inl 0))
    (Ψ : MultilinearMap K
      (fun _ : Fin ((T.mergePoints (.inl 0) p hp).numPoints (.inl 0)) => L) K)
    (J : T.Ends ⊕ Fin 2 → I) :
    (T.mergePoints (.inl 0) p hp).labelForm (T.mergePoints (.inl 0) p hp).pointsEquiv b g B Ψ
        (J ∘ (T.mergeEquiv p hp).symm) =
      -B (g.bracket (b (J (.inr 0))) (b (J (.inl (pointEnd (.inl 0) ⟨p + 1, hp⟩)))))
          (b (J (.inl (pointEnd (.inl 0) ⟨p, by omega⟩)))) *
        ((∏ w, g.vertexForm B fun j => b (J (.inl (vertexEnd w j)))) *
          Ψ fun q => if h : (q : ℕ) < p then b (J (.inl (pointEnd (.inl 0) ⟨q, by omega⟩)))
            else if _ : (q : ℕ) = p then b (J (.inr 1))
            else b (J (.inl (pointEnd (.inl 0) ⟨q + 1, by
              have := q.2
              have := T.numPoints_mergePoints p hp
              omega⟩)))) := by
  set S := T.mergePoints (.inl 0) p hp
  have hsymm : ∀ z e, T.mergeEnd (.inl 0) p hp z = e → (J ∘ (T.mergeEquiv p hp).symm) e = J z :=
    fun z e h => by rw [← h, ← mergeEquiv_apply, Function.comp_apply, Equiv.symm_apply_apply]
  have hV : ∀ w j, (J ∘ (T.mergeEquiv p hp).symm) (vertexEnd (Fin.castSucc w) j) =
      J (.inl (vertexEnd w j)) := fun w j => hsymm (.inl (vertexEnd w j)) _ rfl
  have h0 := hsymm (.inr 0) (vertexEnd (Fin.last T.numVertices) 0) rfl
  have h1 := hsymm (.inl (pointEnd (.inl 0) ⟨p + 1, hp⟩)) (vertexEnd (Fin.last T.numVertices) 1)
    (T.mergeEnd_second p hp)
  have h2 := hsymm (.inl (pointEnd (.inl 0) ⟨p, by omega⟩)) (vertexEnd (Fin.last T.numVertices) 2)
    (T.mergeEnd_first p hp)
  have hΨ : (fun q => b ((J ∘ (T.mergeEquiv p hp).symm) (.inr (S.pointsEquiv q)))) =
      fun q : Fin (S.numPoints (.inl 0)) =>
        if h : (q : ℕ) < p then b (J (.inl (pointEnd (.inl 0) ⟨q, by omega⟩)))
        else if h' : (q : ℕ) = p then b (J (.inr 1))
        else b (J (.inl (pointEnd (.inl 0) ⟨q + 1, by
          have := q.2
          have hm : S.numPoints (.inl 0) = T.numPoints (.inl 0) - 1 := T.numPoints_mergePoints p hp
          omega⟩))) := by
    funext q
    have hm : S.numPoints (.inl 0) = T.numPoints (.inl 0) - 1 := T.numPoints_mergePoints p hp
    have := q.2
    rcases lt_trichotomy (q : ℕ) p with h | h | h
    · rw [dif_pos h]
      obtain ⟨r, hr, hr'⟩ := T.mergeEnd_other p hp ⟨q, by omega⟩ (show (q : ℕ) ≠ p by omega)
        (show (q : ℕ) ≠ p + 1 by omega)
      refine congrArg b (hsymm _ _ (hr.trans (congrArg (pointEnd (Sum.inl 0)) (Fin.ext ?_))))
      rw [hr']
      exact if_neg (show ¬p + 1 < (q : ℕ) by omega)
    · obtain ⟨q, hq'⟩ := q
      obtain rfl : q = p := h
      rw [dif_neg (lt_irrefl q), dif_pos rfl]
      exact congrArg b (hsymm (.inr 1) _ rfl)
    · rw [dif_neg h.not_gt, dif_neg h.ne']
      obtain ⟨r, hr, hr'⟩ := T.mergeEnd_other p hp ⟨q + 1, by omega⟩
        (show (q : ℕ) + 1 ≠ p by omega) (show (q : ℕ) + 1 ≠ p + 1 by omega)
      refine congrArg b (hsymm _ _ (hr.trans (congrArg (pointEnd (Sum.inl 0)) (Fin.ext ?_))))
      rw [hr']
      exact (if_pos (show p + 1 < (q : ℕ) + 1 by omega)).trans (Nat.add_sub_cancel _ _)
  rw [labelForm, hΨ]
  refine Eq.trans (congrArg (· * _) (Fin.prod_univ_castSucc (n := T.numVertices) _)) ?_
  simp only [hV]
  rw [LieSuperalgebra.vertexForm_apply]
  erw [h0, h1, h2]
  ring!

/-- The STU relation for values in a metrised Lie superalgebra. -/
theorem lieValue_mergePoints {V : Type*} [AddCommGroup V] [Module K V]
    {G : SuperGrading K V} (hB : g.IsMetric B) (ρ : g.Representation G)
    (η : Module.End K V →ₗ[K] K) (p : ℕ)
    (hp : p + 1 < T.numPoints (.inl 0)) :
    (T.mergePoints (.inl 0) p hp).lieValue g B (T.mergePoints (.inl 0) p hp).pointsEquiv
        (ρ.coefficientForm η _) =
      T.lieValue g B T.pointsEquiv (ρ.coefficientForm η _) -
        (T.swapPoints (.inl 0) p hp).lieValue g B T.pointsEquiv (ρ.coefficientForm η _) := by
  set b := g.toSuperGrading.homogeneousBasis
  set π := g.toSuperGrading.homogeneousParity
  have hb : IsHomogeneousBasis g.toSuperGrading b π :=
    g.toSuperGrading.isHomogeneousBasis_homogeneousBasis
  set E := T.mergeEquiv p hp with hEdef
  let μ : T.Ends ⊕ Fin 2 → T.Ends ⊕ Fin 2 := Sum.map T.mate Fin.rev
  have hμ : ∀ a, E (μ a) = (T.mergePoints (.inl 0) p hp).mate (E a) := fun a =>
    (T.mate_mergePoints (.inl 0) p hp a).symm
  obtain ⟨Q₀, hQ₀⟩ := T.exists_ranking
  let Q : T.Ends ⊕ Fin 2 → ℕ := Sum.elim (fun a => Q₀ a + 2) fun i => (i : ℕ)
  have hQ : IsAdjacentRanking μ Q := by
    constructor
    · rintro (a | i) (a' | i') h <;> simp only [Q, Sum.elim_inl, Sum.elim_inr] at h
      · exact congrArg Sum.inl (hQ₀.1 (by omega))
      · omega
      · omega
      · exact congrArg Sum.inr (Fin.ext h)
    · rintro (a | i) (a' | i') h₁ h₂ <;> simp only [Q, μ, Sum.map_inl, Sum.map_inr, Sum.elim_inl,
        Sum.elim_inr]
      · have := hQ₀.2 a a' (fun e => h₁ (by rw [e])) fun e => h₂ (by simp [μ, e])
        omega
      · omega
      · omega
      · fin_cases i <;> fin_cases i' <;> simp [μ] at h₁ h₂ ⊢
  set A := (pointEnd (.inl 0) ⟨p + 1, hp⟩ : T.Ends) with hA
  set Bd := (pointEnd (.inl 0) ⟨p, by omega⟩ : T.Ends) with hBd
  have hU : (T.swapPoints (.inl 0) p hp).lieValue g B T.pointsEquiv (ρ.coefficientForm η _) = _ :=
    T.lieValue_rewire T.pointsEquiv hb hB (Equiv.swap Bd A) hQ₀ (ρ.coefficientForm η _)
  rw [lieValue_eq_sum_of_equiv (T.mergePoints (.inl 0) p hp).pointsEquiv hb hB E hμ hQ,
    T.lieValue_eq_sum T.pointsEquiv hb hB hQ₀, hU, ← Finset.sum_sub_distrib,
    ← ((Equiv.sumArrowEquivProdArrow T.Ends (Fin 2) _).trans
      ((Equiv.refl _).prodCongr (finTwoArrowEquiv _))).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  set J := fun a c => ((Equiv.sumArrowEquivProdArrow T.Ends (Fin 2) _).trans
    ((Equiv.refl _).prodCongr (finTwoArrowEquiv _))).symm (i, (a, c)) with hJdef
  set P := T.rowRank T.pointsEquiv
  let O : T.Ends ⊕ Fin 2 → ℕ := Sum.elim (fun a => P a + 2) fun i => (i : ℕ)
  set R := (T.mergePoints (.inl 0) p hp).rowRank (T.mergePoints (.inl 0) p hp).pointsEquiv ∘ E
  change ∑ a, ∑ c, orderSign K R Q (π ∘ J a c) *
    (∏ z with Q z < Q (μ z), (LinearMap.BilinForm.toMatrix b B)⁻¹ (J a c z) (J a c (μ z))) *
      (T.mergePoints (.inl 0) p hp).labelForm _ b g B (ρ.coefficientForm η _) (J a c ∘ E.symm) = _
  have hR : Function.Injective R := (rowRank_injective _ _).comp E.injective
  have hO : Function.Injective O := by
    rintro (z | j) (z' | j') h <;> simp only [O, Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (T.rowRank_injective T.pointsEquiv (Nat.add_right_cancel h))
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext h)
  have hOQ : ∀ a c, orderSign K O Q (π ∘ J a c) = orderSign K P Q₀ (π ∘ i) := by
    intro a c
    simp only [orderSign, Fintype.prod_sum_type, Fin.prod_univ_two, Function.comp_apply,
      show ∀ z, J a c (.inl z) = i z from fun z => rfl, O, Q, Sum.elim_inl, Sum.elim_inr,
      add_lt_add_iff_right]
    simp
  have hedge : ∀ a c,
      (∏ z with Q z < Q (μ z), (LinearMap.BilinForm.toMatrix b B)⁻¹ (J a c z) (J a c (μ z))) =
        (LinearMap.BilinForm.toMatrix b B)⁻¹ a c * T.edgeWeight b B Q₀ i := by
    intro a c
    rw [edgeWeight, Finset.prod_filter, Finset.prod_filter, Fintype.prod_sum_type,
      Fin.prod_univ_two]
    simp only [μ, Sum.map_inl, Sum.map_inr, Q, Sum.elim_inl, Sum.elim_inr,
      show ∀ z, J a c (.inl z) = i z from fun z => rfl, add_lt_add_iff_right]
    simp [show J a c (.inr 0) = a from rfl, show J a c (.inr 1) = c from rfl]
    exact mul_comm _ _
  have hm := T.numPoints_mergePoints p hp
  let y : Fin (T.numPoints (.inl 0)) → L := fun q => b (i (pointEnd (.inl 0) q))
  let u : Fin ((T.mergePoints (.inl 0) p hp).numPoints (.inl 0)) → L := fun q =>
    if h : (q : ℕ) < p then y ⟨q, by omega⟩
    else if h' : (q : ℕ) = p then 0 else y ⟨q + 1, by have := q.2; omega⟩
  let φ : L →ₗ[K] K := (ρ.coefficientForm η _).toLinearMap u ⟨p, by omega⟩
  set qA := π (i A)
  set qB := π (i Bd)
  set c₀ := koszulSign K qA qB
  set N := ∏ w, g.vertexForm B fun j => b (i (vertexEnd w j))
  by_cases hv : ∀ w, ∑ j, π (i (vertexEnd w j)) = 0
  swap
  · obtain ⟨w, hw⟩ := not_forall.1 hv
    have hN : N = 0 := Finset.prod_eq_zero (Finset.mem_univ w)
      (hB.vertexForm_eq_zero (fun _ => hb _) hw)
    rw [T.labelForm_eq_zero T.pointsEquiv hb hB _ hw,
      T.labelForm_eq_zero T.pointsEquiv hb hB _ (w := w) ?_, mul_zero, mul_zero, mul_zero, sub_zero]
    · refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => ?_
      rw [labelForm_merge]
      exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (mul_eq_zero_of_left hN _))
    refine (Finset.sum_congr rfl fun j _ => ?_).trans_ne hw
    rw [Function.comp_apply, Equiv.symm_swap,
      Equiv.swap_apply_of_ne_of_ne (by simp [hBd]) (by simp [hA])]
  have hterm : ∀ a c, orderSign K R Q (π ∘ J a c) *
      (∏ z with Q z < Q (μ z), (LinearMap.BilinForm.toMatrix b B)⁻¹ (J a c z) (J a c (μ z))) *
        (T.mergePoints (.inl 0) p hp).labelForm (T.mergePoints (.inl 0) p hp).pointsEquiv b g B
          (ρ.coefficientForm η _) (J a c ∘ E.symm) =
      orderSign K P Q₀ (π ∘ i) * T.edgeWeight b B Q₀ i * N *
        (-(koszulSign K (qA + qB) (qA + qB) * c₀)) *
        ((LinearMap.BilinForm.toMatrix b B)⁻¹ a c * B (b a) (g.bracket (b (i A)) (b (i Bd))) *
          φ (b c)) := by
    intro a c
    have hsign := T.orderSign_merge (K := K) p hp (π ∘ J a c) hv
    rw [← orderSign_mul (π' := O) hR hO hQ.1, show orderSign K R O (π ∘ J a c) = _ from hsign,
      hOQ, hedge, labelForm_merge]
    rw [show J a c (.inr 0) = a from rfl, hB.invariant (b a) _ _]
    have hφ : φ (b c) =
        ρ.coefficientForm η ((T.mergePoints (.inl 0) p hp).numPoints (.inl 0)) fun q =>
        if h : (q : ℕ) < p then b (J a c (.inl (pointEnd (.inl 0) ⟨q, by omega⟩)))
        else if h' : (q : ℕ) = p then b (J a c (.inr 1))
        else b (J a c (.inl (pointEnd (.inl 0) ⟨q + 1, by have := q.2; omega⟩))) := by
      show ρ.coefficientForm η _ (Function.update u _ _) = _
      congr 1
      funext q
      by_cases hq : (q : ℕ) = p
      · obtain ⟨q', hq'⟩ := q
        obtain rfl : p = q' := hq.symm
        rw [Function.update_self, dif_neg (lt_irrefl p), dif_pos rfl]
        rfl
      · rw [Function.update_of_ne (fun e => hq (by rw [e]))]
        simp only [u, hq, dite_false]
        split_ifs <;> rfl
    rw [← hφ]
    show _ * (_ * T.edgeWeight b B Q₀ i) * (-(B (b a) (g.bracket (b (i A)) (b (i Bd)))) *
      (N * φ (b c))) = _
    simp only [Function.comp_apply, show J a c (.inr 1) = c from rfl,
      show ∀ z, J a c (.inl z) = i z from fun z => rfl]
    by_cases hac : π a = π c
    · by_cases hγ : π a = qA + qB
      · rw [show π c + qA + qB = 0 by rw [add_assoc, ← hac, hγ, CharTwo.add_self_eq_zero],
          koszulSign_zero_right, ← hac, hγ]
        ring
      · rw [hB.even (i := π a) (j := qA + qB) hγ _ (hb a) _
          (g.bracket_mem _ (hb (i A)) _ (hb (i Bd)))]
        ring
    · rw [hb.inv_toMatrix_eq_zero hB.nondegenerate hB.even hac]
      ring
  simp only [hterm, ← Finset.mul_sum]
  rw [hB.sum_inv_toMatrix_apply hb (g.bracket_mem _ (hb (i A)) _ (hb (i Bd))) φ]
  have hmerge : φ (g.bracket (b (i Bd)) (b (i A))) =
      ρ.coefficientForm η _ y - c₀ *
        ρ.coefficientForm η _ (y ∘ Equiv.swap ⟨p, by omega⟩ ⟨p + 1, hp⟩) := by
    have gen : ∀ (m n : ℕ) (he : m + 1 = n) (y : Fin n → L) (t : Fin n → ZMod 2)
        (_ : ∀ q, y q ∈ g.part (t q)) (hp : p + 1 < n),
        ρ.coefficientForm η m (fun q => if (q : ℕ) < p then y ⟨q, by omega⟩
          else if (q : ℕ) = p then g.bracket (y ⟨p, by omega⟩) (y ⟨p + 1, hp⟩)
          else y ⟨q + 1, by omega⟩) =
        ρ.coefficientForm η n y - koszulSign K (t ⟨p, by omega⟩) (t ⟨p + 1, hp⟩) *
          ρ.coefficientForm η n (y ∘ Equiv.swap ⟨p, by omega⟩ ⟨p + 1, hp⟩) := by
      rintro m n rfl y t ht hp
      exact ρ.coefficientForm_merge η (by omega) y t ht
    have key := gen ((T.mergePoints (.inl 0) p hp).numPoints (.inl 0)) _ (by omega) y
      (fun q => π (i (pointEnd (.inl 0) q))) (fun q => hb _) hp
    rw [koszulSign_comm] at key
    refine Eq.trans ?_ key
    show ρ.coefficientForm η _ (Function.update u ⟨p, by omega⟩ _) = _
    congr 1
    funext q
    by_cases hq : (q : ℕ) = p
    · obtain ⟨q', hq'⟩ := q
      obtain rfl : p = q' := hq.symm
      simp [y, hA, hBd]
    · rw [Function.update_of_ne (fun e => hq (by rw [e]))]
      simp only [u, hq, dite_false, if_false]
      split_ifs <;> rfl
  have hswap : orderSign K P (P ∘ Equiv.swap Bd A) (π ∘ i) = c₀ := by
    have hPq : ∀ q, P (pointEnd (.inl 0) q) = T.numVertices * 3 + q :=
      T.rowRank_outer T.pointsEquiv
    rw [orderSign_swap (by rw [hBd, hA, hPq, hPq]; simp)
      (fun z => by rw [hBd, hA, hPq, hPq]; simp; omega), koszulSign_comm]
    rfl
  have hrhs : T.labelForm T.pointsEquiv b g B (ρ.coefficientForm η _) (i ∘ (Equiv.swap Bd A).symm) =
      N * ρ.coefficientForm η _ (y ∘ Equiv.swap ⟨p, by omega⟩ ⟨p + 1, hp⟩) := by
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun w _ => ?_)
      (congrArg _ (funext fun q => ?_))
    · congr 1
    · simp only [Function.comp_apply, Equiv.symm_swap, y]
      congr 2
      exact ((Sum.inr_injective.comp (Sum.inl_injective.comp (sigma_mk_injective
        (β := fun x => Fin (T.numPoints x)) (i := (Sum.inl 0 : Skeleton.circle.Component))))
        ).swap_apply ⟨p, by omega⟩ ⟨p + 1, hp⟩ q)
  rw [hswap, hrhs]
  rw [show T.labelForm T.pointsEquiv b g B (ρ.coefficientForm η _) i =
    N * ρ.coefficientForm η _ y from rfl]
  rw [g.skew _ (hb (i A)) _ (hb (i Bd)), map_neg, map_smul, smul_eq_mul, hmerge]
  linear_combination (orderSign K P Q₀ (π ∘ i) * T.edgeWeight b B Q₀ i * N *
    (ρ.coefficientForm η _ y - c₀ *
      ρ.coefficientForm η _ (y ∘ Equiv.swap ⟨p, by omega⟩ ⟨p + 1, hp⟩))) *
    (c₀ * c₀ * koszulSign_mul_self (R := K) (qA + qB) (qA + qB) +
      koszulSign_mul_self (R := K) qA qB)

end JacobiDiagram

end Canon.FiniteType
