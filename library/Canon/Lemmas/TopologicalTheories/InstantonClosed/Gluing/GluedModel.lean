/-
Solution operators of glued bordered equations on bounded paths.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.BorderedOpen
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingOrientation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedEnd

/-!
# Glued solution operators

Two bordered equations on bounded paths with solution operators are put at the times `-ℓ` and
`0`.  For a long neck an equation near each of them on its side has, with both borders, a solution
operator whose bound depends only on those of the pieces, and its solution for data of one piece
is near that of the piece, moved.  The principal parts may move in time; those of the pieces are
that of the glued equation on their sides.

## Main definitions

* `FarTopology.InstantonClosed.IsSolutionOperator`: the one solution for all bounded data.
* `FarTopology.InstantonClosed.IsGluable`: pieces that are far enough apart.

## Main results

* `FarTopology.InstantonClosed.exists_gluedOperator`: the glued solution operator.
* `FarTopology.InstantonClosed.exists_gluedOperator_near_left`,
  `FarTopology.InstantonClosed.exists_gluedOperator_near_right`: near the pieces.
-/

open Set Filter Topology
open scoped RealInnerProductSpace BoundedContinuousFunction
open FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

variable {S H P P' Y Y' : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P']
  [NormedSpace ℝ P'] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y']
  [NormedSpace ℝ Y']

/-- The operator `R` gives the one solution of `v' + A(t) v + B(t) v = f - Ψ p`, `Q v + M p = y`
for all bounded data. -/
def IsSolutionOperator (i : S →ₗ[ℝ] H) (A : ℝ → S →ₗ[ℝ] H) (B : ℝ → H →L[ℝ] H)
    (Ψ : P →L[ℝ] (ℝ →ᵇ H))
    (Q : (ℝ →ᵇ H) →L[ℝ] Y) (M : P →L[ℝ] Y) (R : (ℝ →ᵇ H) × Y →L[ℝ] (ℝ →ᵇ H) × P) : Prop :=
  ∀ w x, (IsWeakPath i A B ⇑(w.1 - Ψ x.2) x.1 ∧ Q x.1 + M x.2 = w.2) ↔ x = R w

variable {i : S →ₗ[ℝ] H} {A A₀ A₁ : ℝ → S →ₗ[ℝ] H} {Ψ : P →L[ℝ] (ℝ →ᵇ H)} {Ψ' : P' →L[ℝ] (ℝ →ᵇ H)}
  {Q : (ℝ →ᵇ H) →L[ℝ] Y} {Q' : (ℝ →ᵇ H) →L[ℝ] Y'} {M : P →L[ℝ] Y} {M' : P' →L[ℝ] Y'}
  {R R₀ : (ℝ →ᵇ H) × Y →L[ℝ] (ℝ →ᵇ H) × P} {R₁ : (ℝ →ᵇ H) × Y' →L[ℝ] (ℝ →ᵇ H) × P'}

/-- A bordered equation with one solution for all data has a solution operator. -/
theorem exists_isSolutionOperator [CompleteSpace H] [CompleteSpace P] [CompleteSpace Y]
    {B : ℝ →ᵇ (H →L[ℝ] H)}
    (hA : ∀ φ, Continuous fun t => A t φ)
    (h : ∀ w : (ℝ →ᵇ H) × Y, ∃! x : (ℝ →ᵇ H) × P,
      IsWeakPath i A B ⇑(w.1 - Ψ x.2) x.1 ∧ Q x.1 + M x.2 = w.2) :
    ∃ R, IsSolutionOperator i A B Ψ Q M R := by
  choose g hg using fun w => (h w).exists
  have huniq : ∀ w x, IsWeakPath i A B ⇑(w.1 - Ψ x.2) x.1 → Q x.1 + M x.2 = w.2 → x = g w :=
    fun w x hx hy => (h w).unique ⟨hx, hy⟩ (hg w)
  let gl : (ℝ →ᵇ H) × Y →ₗ[ℝ] (ℝ →ᵇ H) × P :=
    { toFun := g
      map_add' := fun w w' => Eq.symm <| huniq _ _ (by
          convert (hg w).1.add (hg w').1 using 1 <;> funext t <;> simp
          abel) (by
          simp only [Prod.fst_add, Prod.snd_add, map_add]
          rw [add_add_add_comm, (hg w).2, (hg w').2])
      map_smul' := fun c w => Eq.symm <| huniq _ _ (by
          convert (hg w).1.smul c using 1 <;> funext t <;> simp [smul_sub]) (by
          simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, map_smul, ← smul_add,
            (hg w).2]) }
  have hcont : Continuous gl := gl.continuous_of_seq_closed_graph fun u x y hu hgu =>
    huniq x y (mem_weakGraph.1 ((isClosed_weakGraph hA B).mem_of_tendsto
      ((((continuous_fst.tendsto x).comp hu).sub
        (((Ψ.continuous.comp continuous_snd).tendsto y).comp hgu)).prodMk_nhds
      ((continuous_fst.tendsto y).comp hgu))
      (Eventually.of_forall fun n => mem_weakGraph.2 (hg (u n)).1)))
      (tendsto_nhds_unique
        ((((Q.continuous.comp continuous_fst).add
          (M.continuous.comp continuous_snd)).tendsto y).comp hgu)
        (((continuous_snd.tendsto x).comp hu).congr fun n => (hg (u n)).2.symm))
  exact ⟨⟨gl, hcont⟩, fun w x => ⟨fun hx => huniq w x hx.1 hx.2, fun hx => hx ▸ hg w⟩⟩

namespace IsSolutionOperator

variable {B : ℝ → H →L[ℝ] H}

/-- The solution operator solves. -/
theorem apply (h : IsSolutionOperator i A B Ψ Q M R) (w : (ℝ →ᵇ H) × Y) :
    IsWeakPath i A B ⇑(w.1 - Ψ (R w).2) (R w).1 ∧ Q (R w).1 + M (R w).2 = w.2 :=
  (h w _).2 rfl

/-- Each solution is bounded by its data with twice the norm of the operator. -/
theorem norm_add_norm_le (h : IsSolutionOperator i A B Ψ Q M R) {c : ℝ} (hR : ‖R‖ ≤ c)
    {f v : ℝ →ᵇ H} {p : P} (hv : IsWeakPath i A B ⇑(f - Ψ p) v) :
    ‖v‖ + ‖p‖ ≤ 2 * c * (‖f‖ + ‖Q v + M p‖) := by
  have hx : (v, p) = R (f, Q v + M p) := (h _ _).1 ⟨hv, rfl⟩
  have hb : ∀ z : (ℝ →ᵇ H) × Y, ‖R z‖ ≤ c * (‖z.1‖ + ‖z.2‖) := fun z =>
    (R.le_of_opNorm_le hR z).trans (mul_le_mul_of_nonneg_left
      (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)) ((norm_nonneg R).trans hR))
  have h' := hb (f, Q v + M p)
  rw [← hx] at h'
  linarith [norm_fst_le (v, p), norm_snd_le (v, p)]

/-- Other coordinates on the unknowns and on the equations of the border. -/
theorem congr {P₂ Y₂ : Type*} [NormedAddCommGroup P₂] [NormedSpace ℝ P₂] [NormedAddCommGroup Y₂]
    [NormedSpace ℝ Y₂] (h : IsSolutionOperator i A B Ψ Q M R) (eP : P₂ ≃L[ℝ] P) (eY : Y ≃L[ℝ] Y₂) :
    IsSolutionOperator i A B (Ψ.comp (eP : P₂ →L[ℝ] P)) ((eY : Y →L[ℝ] Y₂).comp Q)
      ((eY : Y →L[ℝ] Y₂).comp (M.comp (eP : P₂ →L[ℝ] P)))
      (((ContinuousLinearMap.id ℝ (ℝ →ᵇ H)).prodMap (eP.symm : P →L[ℝ] P₂)).comp
        (R.comp ((ContinuousLinearMap.id ℝ (ℝ →ᵇ H)).prodMap (eY.symm : Y₂ →L[ℝ] Y)))) := by
  rintro ⟨f, y⟩ ⟨v, p⟩
  have h' := h (f, eY.symm y) (v, eP p)
  simp only [ContinuousLinearEquiv.eq_symm_apply, map_add] at h'
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ← map_add,
    ContinuousLinearMap.coe_prodMap', Prod.map_apply, ContinuousLinearMap.coe_id', id_eq,
    Prod.ext_iff] at h' ⊢
  rw [h', Prod.map_fst, Prod.map_snd, id_eq, ContinuousLinearEquiv.eq_symm_apply]

/-- The translated equation. -/
theorem translate (h : IsSolutionOperator i A B Ψ Q M R) (c : ℝ) :
    ∃ R', IsSolutionOperator i (fun t => A (t + c)) (fun t => B (t + c)) ((shiftPath c).comp Ψ)
      (Q.comp (shiftPath (-c))) M R' ∧ ‖R'‖ ≤ ‖R‖ ∧
      ∀ f y, R' (shiftPath c f, y) = (shiftPath c (R (f, y)).1, (R (f, y)).2) := by
  refine ⟨((shiftPath c).prodMap (ContinuousLinearMap.id ℝ P)).comp
    (R.comp ((shiftPath (-c)).prodMap (ContinuousLinearMap.id ℝ Y))), ?_, ?_, fun f y => ?_⟩
  · rintro ⟨f, y⟩ ⟨v, p⟩
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_prodMap', Prod.map_apply,
      Prod.map_fst, Prod.map_snd, ContinuousLinearMap.coe_id', id_eq, Prod.ext_iff]
    constructor
    · rintro ⟨hw, hy⟩
      have hx : (shiftPath (-c) v, p) = R (shiftPath (-c) f, y) := (h _ _).1 ⟨by
        convert hw.comp_add_time (-c) using 1 <;> funext t <;>
          simp [neg_add_cancel_right], hy⟩
      rw [← hx]
      exact ⟨(shiftPath_shiftPath_of_add_eq_zero (add_neg_cancel c) v).symm, rfl⟩
    · rintro ⟨rfl, rfl⟩
      obtain ⟨hw, hy⟩ := h.apply (shiftPath (-c) f, y)
      refine ⟨?_, ?_⟩
      · convert hw.comp_add_time c using 1 <;> funext t <;> simp [add_neg_cancel_right]
      · rw [shiftPath_shiftPath_of_add_eq_zero (neg_add_cancel c)]
        exact hy
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg R) fun w => ?_
    simp only [ContinuousLinearMap.comp_apply]
    refine (max_le_max (norm_shiftPath_le _ _) le_rfl).trans ((R.le_opNorm _).trans ?_)
    exact mul_le_mul_of_nonneg_left (max_le_max (norm_shiftPath_le _ _) le_rfl) (norm_nonneg R)
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_prodMap', Prod.map_apply,
      ContinuousLinearMap.coe_id', id_eq, shiftPath_shiftPath_of_add_eq_zero (neg_add_cancel c)]
    rfl

end IsSolutionOperator

/-- The pieces with the terms `B₀`, `B₁` can be glued at the times `-ℓ` and `0` to an equation
with the principal part `A` and the term `B`: on its side of the neck each has `A` and is near
`B` up to `L` past the middle, their
vectors are small there and their functions look only at their own sides. -/
structure IsGluable (L ε η ℓ : ℝ) (A A₀ A₁ : ℝ → S →ₗ[ℝ] H) (B B₀ B₁ : ℝ → H →L[ℝ] H)
    (Ψ : P →L[ℝ] (ℝ →ᵇ H)) (Ψ' : P' →L[ℝ] (ℝ →ᵇ H)) (Q : (ℝ →ᵇ H) →L[ℝ] Y)
    (Q' : (ℝ →ᵇ H) →L[ℝ] Y') : Prop where
  /-- The principal part of the early piece. -/
  eq_left : ∀ t, t ≤ ℓ / 2 + L → A (t - ℓ) = A₀ t
  /-- The principal part of the late piece. -/
  eq_right : ∀ t, -(ℓ / 2) - L ≤ t → A t = A₁ t
  /-- The early piece. -/
  near_left : ∀ t, t ≤ ℓ / 2 + L → ‖B (t - ℓ) - B₀ t‖ ≤ ε
  /-- The late piece. -/
  near_right : ∀ t, -(ℓ / 2) - L ≤ t → ‖B t - B₁ t‖ ≤ ε
  /-- The vectors of the early piece. -/
  small_left : ∀ p t, ℓ / 2 - L ≤ t → ‖Ψ p t‖ ≤ η * ‖p‖
  /-- The vectors of the late piece. -/
  small_right : ∀ p t, t ≤ L - ℓ / 2 → ‖Ψ' p t‖ ≤ η * ‖p‖
  /-- The functions of the early piece. -/
  local_left : ∀ v w : ℝ →ᵇ H, (∀ t, t ≤ ℓ / 2 - L → v t = w t) → Q v = Q w
  /-- The functions of the late piece. -/
  local_right : ∀ v w : ℝ →ᵇ H, (∀ t, L - ℓ / 2 ≤ t → v t = w t) → Q' v = Q' w

/-- A shorter margin and larger differences. -/
theorem IsGluable.mono {L L' ε ε' η η' ℓ : ℝ} {B B₀ B₁ : ℝ → H →L[ℝ] H}
    (h : IsGluable L ε η ℓ A A₀ A₁ B B₀ B₁ Ψ Ψ' Q Q') (hL : L' ≤ L) (hε : ε ≤ ε') (hη : η ≤ η') :
    IsGluable L' ε' η' ℓ A A₀ A₁ B B₀ B₁ Ψ Ψ' Q Q' :=
  ⟨fun t ht => h.eq_left t (by linarith), fun t ht => h.eq_right t (by linarith),
    fun t ht => (h.near_left t (by linarith)).trans hε,
    fun t ht => (h.near_right t (by linarith)).trans hε,
    fun p t ht => (h.small_left p t (by linarith)).trans
      (mul_le_mul_of_nonneg_right hη (norm_nonneg p)),
    fun p t ht => (h.small_right p t (by linarith)).trans
      (mul_le_mul_of_nonneg_right hη (norm_nonneg p)),
    fun v w hvw => h.local_left v w fun t ht => hvw t (by linarith),
    fun v w hvw => h.local_right v w fun t ht => hvw t (by linarith)⟩

/-- In the time centred at the middle of the neck. -/
theorem IsGluable.centred {L ε η ℓ : ℝ} {B B₀ B₁ : ℝ → H →L[ℝ] H}
    (h : IsGluable L ε η ℓ A A₀ A₁ B B₀ B₁ Ψ Ψ' Q Q') :
    IsGluable L ε η 0 (fun t => A (t + -(ℓ / 2))) (fun t => A₀ (t + ℓ / 2))
      (fun t => A₁ (t + -(ℓ / 2))) (fun t => B (t + -(ℓ / 2))) (fun t => B₀ (t + ℓ / 2))
      (fun t => B₁ (t + -(ℓ / 2))) ((shiftPath (ℓ / 2)).comp Ψ)
      ((shiftPath (-(ℓ / 2))).comp Ψ') (Q.comp (shiftPath (-(ℓ / 2))))
      (Q'.comp (shiftPath (ℓ / 2))) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
    fun p t ht => h.small_left p (t + ℓ / 2) (by linarith),
    fun p t ht => h.small_right p (t + -(ℓ / 2)) (by linarith), fun v w hvw => ?_,
    fun v w hvw => ?_⟩
  · convert h.eq_left (t + ℓ / 2) (by linarith) using 2
    ring
  · exact h.eq_right (t + -(ℓ / 2)) (by linarith)
  · convert h.near_left (t + ℓ / 2) (by linarith) using 4
    ring
  · exact h.near_right (t + -(ℓ / 2)) (by linarith)
  · exact h.local_left _ _ fun t ht => hvw (t + -(ℓ / 2)) (by linarith)
  · exact h.local_right _ _ fun t ht => hvw (t + ℓ / 2) (by linarith)

/-- A glued solution is bounded by its data, with the constants of the pieces alone. -/
theorem exists_gluedBound {c : ℝ} (hc : 0 ≤ c) :
    ∃ L ε η : ℝ, 0 < L ∧ 0 < ε ∧ 0 < η ∧
      ∀ (A A₀ A₁ : ℝ → S →ₗ[ℝ] H) (B B₀ B₁ : ℝ →ᵇ (H →L[ℝ] H))
      (Ψ : P →L[ℝ] (ℝ →ᵇ H)) (Ψ' : P' →L[ℝ] (ℝ →ᵇ H)) (Q : (ℝ →ᵇ H) →L[ℝ] Y)
      (Q' : (ℝ →ᵇ H) →L[ℝ] Y') (M : P →L[ℝ] Y) (M' : P' →L[ℝ] Y') R₀ R₁,
      IsSolutionOperator i A₀ B₀ Ψ Q M R₀ → IsSolutionOperator i A₁ B₁ Ψ' Q' M' R₁ →
      ‖R₀‖ ≤ c → ‖R₁‖ ≤ c → IsGluable L ε η 0 A A₀ A₁ B B₀ B₁ Ψ Ψ' Q Q' →
      ∀ (f v : ℝ →ᵇ H) p p', IsWeakPath i A B ⇑(f - Ψ p - Ψ' p') v →
        ‖v‖ + ‖p‖ + ‖p'‖ ≤ 8 * c * (‖f‖ + ‖Q v + M p‖ + ‖Q' v + M' p'‖) := by
  obtain ⟨L, ε, η, hL, hε, hη, h⟩ := exists_norm_le_of_gluedBorder (i := i) (S := S) (P := P)
    (P' := P') (Y := Y) (Y' := Y') (show (0 : ℝ) ≤ 2 * c by linarith)
  refine ⟨L, ε, η, hL, hε, hη,
    fun A A₀ A₁ B B₀ B₁ Ψ Ψ' Q Q' M M' R₀ R₁ h₀ h₁ hR₀ hR₁ hg f v p p' hv => ?_⟩
  have hb := h A A₀ A₁ B B₀ B₁ Ψ Ψ' Q Q' M M'
    (fun f v p => h₀.norm_add_norm_le hR₀) (fun f v p => h₁.norm_add_norm_le hR₁)
    (fun t ht => by simpa using hg.eq_left t (by linarith))
    (fun t ht => hg.eq_right t (by linarith))
    (fun t ht => by simpa using hg.near_left t (by linarith))
    (fun t ht => hg.near_right t (by linarith))
    (fun p t ht => hg.small_left p t (by linarith))
    (fun p t ht => hg.small_right p t (by linarith))
    (fun v w hvw => hg.local_left v w fun t ht => hvw t (by linarith))
    (fun v w hvw => hg.local_right v w fun t ht => hvw t (by linarith)) f v p p' hv
  linarith

variable [CompleteSpace H]

section Complete

variable [CompleteSpace P] [CompleteSpace P'] [CompleteSpace Y] [CompleteSpace Y']

/-- The glued operator in the time centred at the middle of the neck. -/
theorem exists_centredOperator {c : ℝ} (hc : 0 ≤ c) :
    ∃ L ε η : ℝ, 0 < L ∧ 0 < ε ∧ 0 < η ∧
      ∀ (A A₀ A₁ : ℝ → S →ₗ[ℝ] H) (B B₀ B₁ : ℝ →ᵇ (H →L[ℝ] H))
      (Ψ : P →L[ℝ] (ℝ →ᵇ H)) (Ψ' : P' →L[ℝ] (ℝ →ᵇ H)) (Q : (ℝ →ᵇ H) →L[ℝ] Y)
      (Q' : (ℝ →ᵇ H) →L[ℝ] Y') (M : P →L[ℝ] Y) (M' : P' →L[ℝ] Y') R₀ R₁,
      IsSolutionOperator i A₀ B₀ Ψ Q M R₀ → IsSolutionOperator i A₁ B₁ Ψ' Q' M' R₁ →
      (∀ φ, Continuous fun t => A t φ) →
      ‖R₀‖ ≤ c → ‖R₁‖ ≤ c → IsGluable L ε η 0 A A₀ A₁ B B₀ B₁ Ψ Ψ' Q Q' →
      ∃ R, IsSolutionOperator i A B (Ψ.coprod Ψ') (Q.prod Q') (M.prodMap M') R ∧
        ‖R‖ ≤ 24 * c := by
  obtain ⟨L, ε, η, hL, hε, hη, hlow⟩ := exists_gluedBound (i := i) (S := S) (P := P) (P' := P')
    (Y := Y) (Y' := Y') hc
  obtain ⟨L', ε', η', hL', hε', hη', hex⟩ := exists_solution_of_gluedBorder (i := i) (S := S)
    (P := P) (P' := P') (Y := Y) (Y' := Y') hc
  refine ⟨max L L', min ε ε', min η η', lt_max_of_lt_left hL, lt_min hε hε', lt_min hη hη',
    fun A A₀ A₁ B B₀ B₁ Ψ Ψ' Q Q' M M' R₀ R₁ h₀ h₁ hA hR₀ hR₁ hg => ?_⟩
  have hg' := hg.mono (le_max_right L L') (min_le_right ε ε') (min_le_right η η')
  have hb := hlow A A₀ A₁ B B₀ B₁ Ψ Ψ' Q Q' M M' R₀ R₁ h₀ h₁ hR₀ hR₁
    (hg.mono (le_max_left L L') (min_le_left ε ε') (min_le_left η η'))
  have hsol : ∀ w : (ℝ →ᵇ H) × Y × Y', ∃ x : (ℝ →ᵇ H) × P × P',
      IsWeakPath i A B ⇑(w.1 - Ψ.coprod Ψ' x.2) x.1 ∧
        Q.prod Q' x.1 + M.prodMap M' x.2 = w.2 := by
    rintro ⟨f, y, y'⟩
    obtain ⟨v, p, p', hv, hy, hy'⟩ := hex A A₀ A₁ B B₀ B₁ Ψ Ψ'
      Q Q' M M' R₀ R₁ h₀.apply h₁.apply hR₀ hR₁
      (fun t ht => by simpa using hg'.eq_left t (by linarith))
      (fun t ht => hg'.eq_right t (by linarith))
      (fun t ht => by simpa using hg'.near_left t (by linarith))
      (fun t ht => hg'.near_right t (by linarith))
      (fun p t ht => hg'.small_left p t (by linarith))
      (fun p t ht => hg'.small_right p t (by linarith))
      (fun v w hvw => hg'.local_left v w fun t ht => hvw t (by linarith))
      (fun v w hvw => hg'.local_right v w fun t ht => hvw t (by linarith)) f y y'
    refine ⟨(v, p, p'), ?_, by simp [hy, hy']⟩
    rwa [ContinuousLinearMap.coprod_apply, sub_add_eq_sub_sub]
  have hzero : ∀ x : (ℝ →ᵇ H) × P × P', IsWeakPath i A B ⇑(-Ψ.coprod Ψ' x.2) x.1 →
      Q.prod Q' x.1 + M.prodMap M' x.2 = 0 → x = 0 := by
    rintro ⟨v, p, p'⟩ hv hy
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 hy
    have h4 := hb 0 v p p' (by
      convert hv using 1
      funext t
      simp
      abel)
    simp only [Prod.fst_add, Prod.snd_add, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_prodMap', Prod.map_apply, Prod.fst_zero, Prod.snd_zero] at h2 h3
    rw [h2, h3, norm_zero, norm_zero, norm_zero] at h4
    have n1 := norm_nonneg v
    have n2 := norm_nonneg p
    have n3 := norm_nonneg p'
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> refine norm_le_zero_iff.1 ?_ <;> linarith
  obtain ⟨R, hR⟩ := exists_isSolutionOperator (i := i) (A := A) (B := B)
    (Ψ := Ψ.coprod Ψ') (Q := Q.prod Q') (M := M.prodMap M') hA fun w => by
      obtain ⟨x, hx⟩ := hsol w
      refine ⟨x, hx, fun x' hx' => sub_eq_zero.1 (hzero _ ?_ ?_)⟩
      · convert hx'.1.sub hx.1 using 1
        · funext t
          simp
          abel
        · funext t
          simp
      · simp only [Prod.fst_sub, Prod.snd_sub, map_sub]
        rw [sub_add_sub_comm, hx'.2, hx.2, sub_self]
  refine ⟨R, hR, ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun w => ?_⟩
  obtain ⟨f, y, y'⟩ := w
  obtain ⟨h1, hy⟩ := hR.apply (f, y, y')
  rw [ContinuousLinearMap.coprod_apply, sub_add_eq_sub_sub] at h1
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 hy
  simp only [Prod.fst_add, Prod.snd_add, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_prodMap', Prod.map_fst, Prod.map_snd] at h2 h3
  have h4 := hb _ _ _ _ h1
  rw [h2, h3] at h4
  have h5 : ‖f‖ + ‖y‖ + ‖y'‖ ≤ 3 * ‖(f, y, y')‖ := by
    have a1 := norm_fst_le (f, y, y')
    have a2 := norm_snd_le (f, y, y')
    linarith [norm_fst_le (y, y'), norm_snd_le (y, y')]
  have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 8 * c by linarith)
  have n1 := norm_nonneg (R (f, y, y')).1
  have n2 := norm_nonneg (R (f, y, y')).2.1
  have n3 := norm_nonneg (R (f, y, y')).2.2
  rw [Prod.norm_def, Prod.norm_def]
  exact max_le (by linarith) (max_le (by linarith) (by linarith))

/-- **The glued solution operator.**  For a long neck and small differences the glued bordered
equation has a solution operator, bounded by the pieces alone. -/
theorem exists_gluedOperator {c : ℝ} (hc : 0 ≤ c) :
    ∃ L ε η : ℝ, 0 < L ∧ 0 < ε ∧ 0 < η ∧
      ∀ (A A₀ A₁ : ℝ → S →ₗ[ℝ] H) (B B₀ B₁ : ℝ →ᵇ (H →L[ℝ] H))
      (Ψ : P →L[ℝ] (ℝ →ᵇ H)) (Ψ' : P' →L[ℝ] (ℝ →ᵇ H)) (Q : (ℝ →ᵇ H) →L[ℝ] Y)
      (Q' : (ℝ →ᵇ H) →L[ℝ] Y') (M : P →L[ℝ] Y) (M' : P' →L[ℝ] Y') R₀ R₁ ℓ,
      IsSolutionOperator i A₀ B₀ Ψ Q M R₀ → IsSolutionOperator i A₁ B₁ Ψ' Q' M' R₁ →
      (∀ φ, Continuous fun t => A t φ) →
      ‖R₀‖ ≤ c → ‖R₁‖ ≤ c → IsGluable L ε η ℓ A A₀ A₁ B B₀ B₁ Ψ Ψ' Q Q' →
      ∃ R, IsSolutionOperator i A B (((shiftPath ℓ).comp Ψ).coprod Ψ')
        ((Q.comp (shiftPath (-ℓ))).prod Q') (M.prodMap M') R ∧ ‖R‖ ≤ 24 * c := by
  obtain ⟨L, ε, η, hL, hε, hη, h⟩ := exists_centredOperator (i := i) (S := S) (P := P) (P' := P')
    (Y := Y) (Y' := Y') hc
  refine ⟨L, ε, η, hL, hε, hη, fun A A₀ A₁ B B₀ B₁ Ψ Ψ' Q Q' M M'
    R₀ R₁ ℓ h₀ h₁ hA hR₀ hR₁ hg => ?_⟩
  obtain ⟨R₀', h₀', hn₀, -⟩ := h₀.translate (ℓ / 2)
  obtain ⟨R₁', h₁', hn₁, -⟩ := h₁.translate (-(ℓ / 2))
  rw [neg_neg] at h₁'
  obtain ⟨R, hR, hn⟩ := h _ _ _ (B.compContinuous (ContinuousMap.addRight (-(ℓ / 2))))
    (B₀.compContinuous (ContinuousMap.addRight (ℓ / 2)))
    (B₁.compContinuous (ContinuousMap.addRight (-(ℓ / 2)))) _ _ _ _ M M' R₀' R₁' h₀' h₁'
    (fun φ => (hA φ).comp (continuous_id.add continuous_const)) (hn₀.trans hR₀) (hn₁.trans hR₁)
    hg.centred
  obtain ⟨R', hR', hn', -⟩ := hR.translate (ℓ / 2)
  refine ⟨R', ?_, hn'.trans hn⟩
  convert hR' using 1
  · funext t
    simp
  · funext t
    simp
  · refine ContinuousLinearMap.ext fun p => BoundedContinuousFunction.ext fun t => ?_
    simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply, shiftPath_apply,
      BoundedContinuousFunction.coe_add, Pi.add_apply]
    rw [show t + ℓ / 2 + ℓ / 2 = t + ℓ by ring, add_neg_cancel_right]
  · refine ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_ <;>
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply]
    · rw [shiftPath_shiftPath, show -(ℓ / 2) + -(ℓ / 2) = -ℓ by ring]
    · rw [shiftPath_shiftPath_of_add_eq_zero (add_neg_cancel (ℓ / 2))]

end Complete

omit [CompleteSpace H] in
/-- A glued solution for the data of one piece, on the side of that piece. -/
theorem norm_sub_le_of_step {B B₀ : ℝ →ᵇ (H →L[ℝ] H)} {χ d : ℝ → ℝ} {c θ : ℝ} (hc : 0 ≤ c)
    (hθ : 0 ≤ θ)
    (hglued : ∀ (f v : ℝ →ᵇ H) p p', IsWeakPath i A B ⇑(f - Ψ p - Ψ' p') v →
      ‖v‖ + ‖p‖ + ‖p'‖ ≤ 8 * c * (‖f‖ + ‖Q v + M p‖ + ‖Q' v + M' p'‖))
    (h₀ : IsSolutionOperator i A₀ B₀ Ψ Q M R₀) (hR₀ : ‖R₀‖ ≤ c)
    (hχ : ∀ t, HasDerivAt χ (d t) t) (hdc : Continuous d) (hI : ∀ t, χ t ∈ Icc (0 : ℝ) 1)
    (hd : ∀ t, |d t| ≤ θ) (hA : ∀ t, χ t ≠ 0 → A t = A₀ t) (hB : ∀ t, χ t ≠ 0 → ‖B t - B₀ t‖ ≤ θ)
    (hΨ : ∀ p t, χ t ≠ 1 → ‖Ψ p t‖ ≤ θ * ‖p‖)
    (hQ : ∀ v w : ℝ →ᵇ H, (∀ t, χ t = 1 → v t = w t) → Q v = Q w)
    (hQ' : ∀ v w : ℝ →ᵇ H, (∀ t, χ t = 0 → v t = w t) → Q' v = Q' w)
    {f v : ℝ →ᵇ H} {y : Y} {p : P} {p' : P'} (hf : ∀ t, χ t ≠ 1 → ‖f t‖ ≤ θ * (‖f‖ + ‖y‖))
    (hv : IsWeakPath i A B ⇑(f - Ψ p - Ψ' p') v) (hp : Q v + M p = y) (hp' : Q' v + M' p' = 0) :
    ‖p - (R₀ (f, y)).2‖ ≤ 8 * c * (1 + 3 * c) * θ * (‖f‖ + ‖y‖) ∧
      ∀ t, χ t = 1 → ‖v t - (R₀ (f, y)).1 t‖ ≤ 8 * c * (1 + 3 * c) * θ * (‖f‖ + ‖y‖) := by
  obtain ⟨hw₀, hy₀⟩ := h₀.apply (f, y)
  set s := ‖f‖ + ‖y‖
  have hs : 0 ≤ s := by positivity
  obtain ⟨w, hw, -, hle⟩ := norm_sub_step_le (A := A) (A₀ := A₀) (κ := 2 * θ)
    (η := θ) (ζ := θ * s) (show 0 ≤ 8 * c by linarith) hglued hχ hdc hI hA
    (fun t => by
      rw [two_mul]
      refine add_le_add (hd t) ?_
      rcases eq_or_ne (χ t) 0 with h | h
      · rw [h, zero_mul]
        exact hθ
      · exact (mul_le_of_le_one_left (norm_nonneg _) (hI t).2).trans (hB t h))
    hθ (by positivity) hΨ hQ (fun u hu => (hQ' u 0 hu).trans (map_zero Q')) hf hw₀ hv
    (hp.trans hy₀.symm) hp'
  have hR : ‖R₀ (f, y)‖ ≤ c * s := (R₀.le_of_opNorm_le hR₀ _).trans
    (mul_le_mul_of_nonneg_left (max_le_add_of_nonneg (norm_nonneg f) (norm_nonneg y)) hc)
  have e1 := mul_le_mul_of_nonneg_left ((norm_fst_le _).trans hR) (show 0 ≤ 2 * θ by linarith)
  have e2 := mul_le_mul_of_nonneg_left ((norm_snd_le _).trans hR) hθ
  have hb : θ * s + θ * ‖(R₀ (f, y)).2‖ + 2 * θ * ‖(R₀ (f, y)).1‖ ≤ (1 + 3 * c) * θ * s := by
    linarith
  have hb' := hle.trans ((mul_le_mul_of_nonneg_left hb (show 0 ≤ 8 * c by linarith)).trans_eq
    (show _ = 8 * c * (1 + 3 * c) * θ * s by ring))
  refine ⟨?_, fun t ht => ?_⟩
  · linarith [norm_nonneg (v - w), norm_nonneg p']
  · have h' := (v - w).norm_coe_le_norm t
    rw [BoundedContinuousFunction.sub_apply, hw, ht, one_smul] at h'
    linarith [norm_nonneg (p - (R₀ (f, y)).2), norm_nonneg p']

omit [CompleteSpace H] in
/-- In the centred time the glued solutions for the data of each piece are near those of the
piece. -/
theorem exists_centred_near {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) :
    ∃ L ε η : ℝ, 0 < L ∧ 0 < ε ∧ 0 < η ∧
      ∀ (A A₀ A₁ : ℝ → S →ₗ[ℝ] H) (B B₀ B₁ : ℝ →ᵇ (H →L[ℝ] H))
      (Ψ : P →L[ℝ] (ℝ →ᵇ H)) (Ψ' : P' →L[ℝ] (ℝ →ᵇ H)) (Q : (ℝ →ᵇ H) →L[ℝ] Y)
      (Q' : (ℝ →ᵇ H) →L[ℝ] Y') (M : P →L[ℝ] Y) (M' : P' →L[ℝ] Y') R₀ R₁,
      IsSolutionOperator i A₀ B₀ Ψ Q M R₀ → IsSolutionOperator i A₁ B₁ Ψ' Q' M' R₁ →
      ‖R₀‖ ≤ c → ‖R₁‖ ≤ c → IsGluable L ε η 0 A A₀ A₁ B B₀ B₁ Ψ Ψ' Q Q' →
      (∀ (f v : ℝ →ᵇ H) y p p', (∀ t, -L ≤ t → ‖f t‖ ≤ η * (‖f‖ + ‖y‖)) →
        IsWeakPath i A B ⇑(f - Ψ p - Ψ' p') v → Q v + M p = y → Q' v + M' p' = 0 →
        ‖p - (R₀ (f, y)).2‖ ≤ δ * (‖f‖ + ‖y‖) ∧
          ∀ t, t ≤ -L → ‖v t - (R₀ (f, y)).1 t‖ ≤ δ * (‖f‖ + ‖y‖)) ∧
      ∀ (f v : ℝ →ᵇ H) y p p', (∀ t, t ≤ L → ‖f t‖ ≤ η * (‖f‖ + ‖y‖)) →
        IsWeakPath i A B ⇑(f - Ψ p - Ψ' p') v → Q v + M p = 0 → Q' v + M' p' = y →
        ‖p' - (R₁ (f, y)).2‖ ≤ δ * (‖f‖ + ‖y‖) ∧
          ∀ t, L ≤ t → ‖v t - (R₁ (f, y)).1 t‖ ≤ δ * (‖f‖ + ‖y‖) := by
  obtain ⟨L, ε, η, hL, hε, hη, hlow⟩ := exists_gluedBound (i := i) (S := S) (P := P) (P' := P')
    (Y := Y) (Y' := Y') hc
  obtain ⟨C, hC, hsteps⟩ := exists_slowSteps
  set θ := δ / (8 * c * (1 + 3 * c) + 1) with hθ
  have hθ0 : 0 < θ := by positivity
  have hkθ : 8 * c * (1 + 3 * c) * θ ≤ δ := by
    rw [hθ, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  set L₀ := C / θ + 1
  have hL₀ : 0 < L₀ := by positivity
  have hCθ : C / L₀ ≤ θ := by
    rw [div_le_iff₀ hL₀, mul_add, mul_one, mul_div_cancel₀ _ hθ0.ne']
    linarith
  refine ⟨max L (L₀ + 1), min ε θ, min η θ, lt_max_of_lt_left hL, lt_min hε hθ0, lt_min hη hθ0,
    fun A A₀ A₁ B B₀ B₁ Ψ Ψ' Q Q' M M' R₀ R₁ h₀ h₁ hR₀ hR₁ hg => ?_⟩
  have hb := hlow A A₀ A₁ B B₀ B₁ Ψ Ψ' Q Q' M M' R₀ R₁ h₀ h₁ hR₀ hR₁
    (hg.mono (le_max_left _ _) (min_le_left _ _) (min_le_left _ _))
  have hg' := hg.mono (le_max_right L (L₀ + 1)) (min_le_right ε θ) (min_le_right η θ)
  obtain ⟨χ, d, hχ, hdc, hI, hd, hone₀, hzero₀, hone₁, hzero₁⟩ := hsteps L₀ hL₀
  have hmax := le_max_right L (L₀ + 1)
  have hscale : ∀ {f : ℝ →ᵇ H} {r : ℝ}, 0 ≤ r →
      8 * c * (1 + 3 * c) * θ * r ≤ δ * r := fun hr => mul_le_mul_of_nonneg_right hkθ hr
  constructor
  · intro f v y p p' hf hv hp hp'
    obtain ⟨e1, e2⟩ := norm_sub_le_of_step (R₀ := R₀) hc hθ0.le hb h₀ hR₀ (hχ 0) (hdc 0) (hI 0)
      (fun t => (hd 0 t).trans hCθ)
      (fun t ht => by
        simpa using hg'.eq_left t (by linarith [not_le.1 fun hle => ht (hzero₀ t hle)]))
      (fun t ht => by
        simpa using hg'.near_left t (by linarith [not_le.1 fun hle => ht (hzero₀ t hle)]))
      (fun q t ht => hg'.small_left q t (by linarith [not_le.1 fun hle => ht (hone₀ t hle)]))
      (fun u w h => hg'.local_left u w fun t ht => h t (hone₀ t (by linarith)))
      (fun u w h => hg'.local_right u w fun t ht => h t (hzero₀ t (by linarith)))
      (fun t ht => (hf t (by linarith [not_le.1 fun hle => ht (hone₀ t hle)])).trans
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))) hv hp hp'
    exact ⟨e1.trans (hscale (f := f) (by positivity)), fun t ht =>
      (e2 t (hone₀ t (by linarith))).trans (hscale (f := f) (by positivity))⟩
  · intro f v y p p' hf hv hp hp'
    have hb' : ∀ (f v : ℝ →ᵇ H) p p', IsWeakPath i A B ⇑(f - Ψ' p - Ψ p') v →
        ‖v‖ + ‖p‖ + ‖p'‖ ≤ 8 * c * (‖f‖ + ‖Q' v + M' p‖ + ‖Q v + M p'‖) := fun f v p p' h => by
      rw [sub_right_comm] at h
      linarith [hb f v p' p h]
    obtain ⟨e1, e2⟩ := norm_sub_le_of_step (R₀ := R₁) hc hθ0.le hb' h₁ hR₁ (hχ 1) (hdc 1) (hI 1)
      (fun t => (hd 1 t).trans hCθ)
      (fun t ht => hg'.eq_right t (by linarith [not_le.1 fun hle => ht (hzero₁ t hle)]))
      (fun t ht => hg'.near_right t (by linarith [not_le.1 fun hle => ht (hzero₁ t hle)]))
      (fun q t ht => hg'.small_right q t (by linarith [not_le.1 fun hle => ht (hone₁ t hle)]))
      (fun u w h => hg'.local_right u w fun t ht => h t (hone₁ t (by linarith)))
      (fun u w h => hg'.local_left u w fun t ht => h t (hzero₁ t (by linarith)))
      (fun t ht => (hf t (by linarith [not_le.1 fun hle => ht (hone₁ t hle)])).trans
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)))
      (by rwa [sub_right_comm] at hv) hp' hp
    exact ⟨e1.trans (hscale (f := f) (by positivity)), fun t ht =>
      (e2 t (hone₁ t (by linarith))).trans (hscale (f := f) (by positivity))⟩

omit [CompleteSpace H] in
/-- **Near the early piece.**  For its data, moved to `-ℓ`, the glued solution is near its
solution, moved, on its side of the neck. -/
theorem exists_gluedOperator_near_left {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) :
    ∃ L ε η : ℝ, 0 < L ∧ 0 < ε ∧ 0 < η ∧
      ∀ (A A₀ A₁ : ℝ → S →ₗ[ℝ] H) (B B₀ B₁ : ℝ →ᵇ (H →L[ℝ] H))
      (Ψ : P →L[ℝ] (ℝ →ᵇ H)) (Ψ' : P' →L[ℝ] (ℝ →ᵇ H)) (Q : (ℝ →ᵇ H) →L[ℝ] Y)
      (Q' : (ℝ →ᵇ H) →L[ℝ] Y') (M : P →L[ℝ] Y) (M' : P' →L[ℝ] Y') R₀ R₁ R ℓ,
      IsSolutionOperator i A₀ B₀ Ψ Q M R₀ → IsSolutionOperator i A₁ B₁ Ψ' Q' M' R₁ →
      IsSolutionOperator i A B (((shiftPath ℓ).comp Ψ).coprod Ψ')
        ((Q.comp (shiftPath (-ℓ))).prod Q') (M.prodMap M') R →
      ‖R₀‖ ≤ c → ‖R₁‖ ≤ c → IsGluable L ε η ℓ A A₀ A₁ B B₀ B₁ Ψ Ψ' Q Q' →
      ∀ f y, (∀ t, ℓ / 2 - L ≤ t → ‖f t‖ ≤ η * (‖f‖ + ‖y‖)) →
        ‖(R (shiftPath ℓ f, (y, 0))).2.1 - (R₀ (f, y)).2‖ ≤ δ * (‖f‖ + ‖y‖) ∧
          ∀ t, t ≤ ℓ / 2 - L →
            ‖(R (shiftPath ℓ f, (y, 0))).1 (t - ℓ) - (R₀ (f, y)).1 t‖ ≤ δ * (‖f‖ + ‖y‖) := by
  obtain ⟨L, ε, η, hL, hε, hη, h⟩ := exists_centred_near (i := i) (S := S) (P := P) (P' := P')
    (Y := Y) (Y' := Y') hc hδ
  refine ⟨L, ε, η, hL, hε, hη,
    fun A A₀ A₁ B B₀ B₁ Ψ Ψ' Q Q' M M' R₀ R₁ R ℓ h₀ h₁ hR hn₀ hn₁ hg f y hf => ?_⟩
  obtain ⟨R₀', h₀', hn₀', hv₀⟩ := h₀.translate (ℓ / 2)
  obtain ⟨R₁', h₁', hn₁', -⟩ := h₁.translate (-(ℓ / 2))
  rw [neg_neg] at h₁'
  have hnorm : ‖shiftPath (ℓ / 2) f‖ = ‖f‖ := le_antisymm (norm_shiftPath_le _ _) (by
    conv_lhs => rw [← shiftPath_shiftPath_of_add_eq_zero (neg_add_cancel (ℓ / 2)) f]
    exact norm_shiftPath_le _ _)
  set x := R (shiftPath ℓ f, (y, 0))
  obtain ⟨hw, hy⟩ := hR.apply (shiftPath ℓ f, (y, 0))
  obtain ⟨hy₁, hy₂⟩ := Prod.ext_iff.1 hy
  obtain ⟨e1, e2⟩ := (h _ _ _ (B.compContinuous (ContinuousMap.addRight (-(ℓ / 2))))
    (B₀.compContinuous (ContinuousMap.addRight (ℓ / 2)))
    (B₁.compContinuous (ContinuousMap.addRight (-(ℓ / 2)))) _ _ _ _ M M' R₀' R₁' h₀' h₁'
    (hn₀'.trans hn₀) (hn₁'.trans hn₁) hg.centred).1 (shiftPath (ℓ / 2) f)
      (shiftPath (-(ℓ / 2)) x.1) y x.2.1 x.2.2
    (fun t ht => by
      rw [hnorm]
      exact hf (t + ℓ / 2) (by linarith))
    (by
      convert hw.comp_add_time (-(ℓ / 2)) using 1 <;> funext t <;>
        simp [x, sub_add_eq_sub_sub, show t + -(ℓ / 2) + ℓ = t + ℓ / 2 by ring])
    (by
      simp only [ContinuousLinearMap.comp_apply]
      rw [shiftPath_shiftPath, show -(ℓ / 2) + -(ℓ / 2) = -ℓ by ring]
      exact hy₁)
    (by
      simp only [ContinuousLinearMap.comp_apply]
      rw [shiftPath_shiftPath_of_add_eq_zero (add_neg_cancel (ℓ / 2))]
      exact hy₂)
  rw [hv₀, hnorm] at e1 e2
  refine ⟨e1, fun t ht => ?_⟩
  have h' := e2 (t - ℓ / 2) (by linarith)
  rwa [shiftPath_apply, shiftPath_apply, show t - ℓ / 2 + -(ℓ / 2) = t - ℓ by ring,
    sub_add_cancel] at h'

omit [CompleteSpace H] in
/-- **Near the late piece.**  For its data the glued solution is near its solution on its side of
the neck. -/
theorem exists_gluedOperator_near_right {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) :
    ∃ L ε η : ℝ, 0 < L ∧ 0 < ε ∧ 0 < η ∧
      ∀ (A A₀ A₁ : ℝ → S →ₗ[ℝ] H) (B B₀ B₁ : ℝ →ᵇ (H →L[ℝ] H))
      (Ψ : P →L[ℝ] (ℝ →ᵇ H)) (Ψ' : P' →L[ℝ] (ℝ →ᵇ H)) (Q : (ℝ →ᵇ H) →L[ℝ] Y)
      (Q' : (ℝ →ᵇ H) →L[ℝ] Y') (M : P →L[ℝ] Y) (M' : P' →L[ℝ] Y') R₀ R₁ R ℓ,
      IsSolutionOperator i A₀ B₀ Ψ Q M R₀ → IsSolutionOperator i A₁ B₁ Ψ' Q' M' R₁ →
      IsSolutionOperator i A B (((shiftPath ℓ).comp Ψ).coprod Ψ')
        ((Q.comp (shiftPath (-ℓ))).prod Q') (M.prodMap M') R →
      ‖R₀‖ ≤ c → ‖R₁‖ ≤ c → IsGluable L ε η ℓ A A₀ A₁ B B₀ B₁ Ψ Ψ' Q Q' →
      ∀ f y, (∀ t, t ≤ L - ℓ / 2 → ‖f t‖ ≤ η * (‖f‖ + ‖y‖)) →
        ‖(R (f, (0, y))).2.2 - (R₁ (f, y)).2‖ ≤ δ * (‖f‖ + ‖y‖) ∧
          ∀ t, L - ℓ / 2 ≤ t →
            ‖(R (f, (0, y))).1 t - (R₁ (f, y)).1 t‖ ≤ δ * (‖f‖ + ‖y‖) := by
  obtain ⟨L, ε, η, hL, hε, hη, h⟩ := exists_centred_near (i := i) (S := S) (P := P) (P' := P')
    (Y := Y) (Y' := Y') hc hδ
  refine ⟨L, ε, η, hL, hε, hη,
    fun A A₀ A₁ B B₀ B₁ Ψ Ψ' Q Q' M M' R₀ R₁ R ℓ h₀ h₁ hR hn₀ hn₁ hg f y hf => ?_⟩
  obtain ⟨R₀', h₀', hn₀', -⟩ := h₀.translate (ℓ / 2)
  obtain ⟨R₁', h₁', hn₁', hv₁⟩ := h₁.translate (-(ℓ / 2))
  rw [neg_neg] at h₁'
  have hnorm : ‖shiftPath (-(ℓ / 2)) f‖ = ‖f‖ := le_antisymm (norm_shiftPath_le _ _) (by
    conv_lhs => rw [← shiftPath_shiftPath_of_add_eq_zero (add_neg_cancel (ℓ / 2)) f]
    exact norm_shiftPath_le _ _)
  set x := R (f, (0, y))
  obtain ⟨hw, hy⟩ := hR.apply (f, (0, y))
  obtain ⟨hy₁, hy₂⟩ := Prod.ext_iff.1 hy
  obtain ⟨e1, e2⟩ := (h _ _ _ (B.compContinuous (ContinuousMap.addRight (-(ℓ / 2))))
    (B₀.compContinuous (ContinuousMap.addRight (ℓ / 2)))
    (B₁.compContinuous (ContinuousMap.addRight (-(ℓ / 2)))) _ _ _ _ M M' R₀' R₁' h₀' h₁'
    (hn₀'.trans hn₀) (hn₁'.trans hn₁) hg.centred).2 (shiftPath (-(ℓ / 2)) f)
      (shiftPath (-(ℓ / 2)) x.1) y x.2.1 x.2.2
    (fun t ht => by
      rw [hnorm]
      exact hf (t + -(ℓ / 2)) (by linarith))
    (by
      convert hw.comp_add_time (-(ℓ / 2)) using 1 <;> funext t <;>
        simp [x, sub_add_eq_sub_sub, show t + -(ℓ / 2) + ℓ = t + ℓ / 2 by ring])
    (by
      simp only [ContinuousLinearMap.comp_apply]
      rw [shiftPath_shiftPath, show -(ℓ / 2) + -(ℓ / 2) = -ℓ by ring]
      exact hy₁)
    (by
      simp only [ContinuousLinearMap.comp_apply]
      rw [shiftPath_shiftPath_of_add_eq_zero (add_neg_cancel (ℓ / 2))]
      exact hy₂)
  rw [hv₁, hnorm] at e1 e2
  refine ⟨e1, fun t ht => ?_⟩
  have h' := e2 (t + ℓ / 2) (by linarith)
  rwa [shiftPath_apply, shiftPath_apply, add_neg_cancel_right] at h'

end FarTopology.InstantonClosed

end
