/-
The Rozansky–Witten form of a disjoint union of diagrams.
-/
import Canon.RozanskyWitten.WeightSystem
import Canon.Lemmas.Manifold.Dolbeault.Ring

/-!
# The form of a disjoint union

The orderings of two closed diagrams give orderings of their union; the sign of the shuffle is
then multiplicative and the contraction factors, so the form of the union is the wedge product.

* `RozanskyWitten.weightForm_apply`: the values of the form of a diagram.
* `RozanskyWitten.exists_choices_closedSum`: the form of a union.
* `RozanskyWitten.weightForm_of_isEmpty`: the form of the empty diagram is `1`.
-/

open scoped Manifold ContDiff
open Equiv

set_option maxSynthPendingDepth 3

noncomputable section

namespace RozanskyWitten

open Manifold

variable {m : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℂ (Fin m)) Y]
  [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) ω Y]
  (σ : (x : Y) → TangentSpace 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) x [⋀^Fin 2]→L[ℂ] ℂ)
  (Φ : (x : Y) → TangentSpace 𝓘(ℝ, EuclideanSpace ℂ (Fin m)) x [⋀^Fin 1]→L[ℝ]
    CovariantTensor (EuclideanSpace ℂ (Fin m)) 3) {k l : ℕ}

omit [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) ω Y] in
/-- The value of the form of a diagram. -/
theorem weightForm_apply {D : Jacobi.Diagram (Fin (2 * k)) Empty} (c : Choices D) (x : Y)
    (v : Fin (2 * k) → EuclideanSpace ℂ (Fin m)) :
    weightForm σ Φ D c x v = ((Perm.sign c.shuffle : ℤ) : ℂ) *
      ∑ τ : Perm (Fin (2 * k)), ((Perm.sign τ : ℤ) : ℂ) *
        ∑ a : Fin (2 * k) × Fin 3 → Fin m,
          (∏ j : Fin (3 * k), poissonBivector σ x (a (c.edge (j, 0))) (a (c.edge (j, 1)))) *
            ∏ i : Fin (2 * k), (show EuclideanSpace ℂ (Fin m) [⋀^Fin 1]→L[ℝ]
              CovariantTensor (EuclideanSpace ℂ (Fin m)) 3 from Φ x) (fun _ => v (τ i))
              (fun s => EuclideanSpace.single (a (c.vertexSlot (i, s))) (1 : ℂ)) := by
  show ((Perm.sign c.shuffle : ℤ) : ℂ) •
    (ContinuousMultilinearMap.alternatization (M := EuclideanSpace ℂ (Fin m)) (R := ℝ) (N := ℂ)
      (ι := Fin (2 * k)) _) v = _
  rw [smul_eq_mul, ContinuousMultilinearMap.alternatization_apply_apply]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, sum_apply]
  congr 1

omit [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) ω Y] in
/-- The form of the empty diagram is `1`. -/
theorem weightForm_of_isEmpty {D : Jacobi.Diagram (Fin (2 * 0)) Empty} (c : Choices D) (x : Y) :
    weightForm σ Φ D c x =
      ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℂ (Fin m)) (Fin 0) 1 := by
  ext v
  refine (weightForm_apply σ Φ c x v).trans ?_
  have h : c.shuffle = 1 := Equiv.ext fun y => absurd y.1.isLt (by omega)
  simp [h]
  rfl

/-- The sign of a permutation of a sum carried to a bijective copy. -/
theorem sign_eq_mul_of_apply {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α]
    [DecidableEq β] [DecidableEq γ] (P : α ⊕ β ≃ γ) (f : Perm α) (g : Perm β) (h : Perm γ)
    (hh : ∀ z, h (P z) = P (Sum.map f g z)) : Perm.sign h = Perm.sign f * Perm.sign g := by
  have e : h = P.permCongr (sumCongr f g) := Equiv.ext fun y => by
    rw [← P.apply_symm_apply y, hh]
    simp [Sum.map]
  rw [e, Perm.sign_permCongr, Perm.sign_sumCongr]

/-- A union of diagrams of degrees `k` and `l` has the vertices of degree `k + l`. -/
theorem closedSum_card (k l : ℕ) : 2 * k + 2 * l = 2 * (k + l) := by omega

/-- The orderings of a disjoint union built from orderings of the parts: the half-edges listed by
vertices and by edges are those of the parts, and the sign of the shuffle is multiplicative. -/
theorem exists_choices_of_closedSum {D : Jacobi.Diagram (Fin (2 * k)) Empty}
    {D' : Jacobi.Diagram (Fin (2 * l)) Empty} (c : Choices D) (c' : Choices D') :
    ∃ c'' : Choices
        ((D.closedSum D').relabel (finSumFinEquiv.trans (finCongr (closedSum_card k l)))),
    ∃ P : (Fin (2 * k) × Fin 3) ⊕ (Fin (2 * l) × Fin 3) ≃ Fin (2 * (k + l)) × Fin 3,
      Perm.sign c''.shuffle = Perm.sign c.shuffle * Perm.sign c'.shuffle ∧
      (∀ i s, c''.vertexSlot (finCongr (closedSum_card k l) (Fin.castAdd (2 * l) i), s) =
        P (Sum.inl (c.vertexSlot (i, s)))) ∧
      (∀ i s, c''.vertexSlot (finCongr (closedSum_card k l) (Fin.natAdd (2 * k) i), s) =
        P (Sum.inr (c'.vertexSlot (i, s)))) ∧
      (∀ j t, c''.edge (finCongr (Nat.mul_add 3 k l).symm (Fin.castAdd (3 * l) j), t) =
        P (Sum.inl (c.edge (j, t)))) ∧
      ∀ j t, c''.edge (finCongr (Nat.mul_add 3 k l).symm (Fin.natAdd (3 * k) j), t) =
        P (Sum.inr (c'.edge (j, t))) := by
  set ι : Fin (2 * k) ⊕ Fin (2 * l) ≃ Fin (2 * (k + l)) :=
    finSumFinEquiv.trans (finCongr (closedSum_card k l))
  let P : (Fin (2 * k) × Fin 3) ⊕ (Fin (2 * l) × Fin 3) ≃ Fin (2 * (k + l)) × Fin 3 :=
    (Equiv.sumProdDistrib _ _ _).symm.trans (ι.prodCongr (Equiv.refl _))
  let j₀ : Fin (3 * k) ⊕ Fin (3 * l) ≃ Fin (3 * (k + l)) :=
    finSumFinEquiv.trans (finCongr (Nat.mul_add 3 k l).symm)
  let Q : Fin (3 * (k + l)) × Fin 2 ≃ (Fin (3 * k) × Fin 2) ⊕ (Fin (3 * l) × Fin 2) :=
    (j₀.symm.prodCongr (Equiv.refl _)).trans (Equiv.sumProdDistrib _ _ _)
  let c'' : Choices ((D.closedSum D').relabel ι) :=
    { vertex := ι.symm.trans ((sumCongr c.vertex c'.vertex).trans ι)
      start := Sum.elim c.start c'.start ∘ ι.symm
      edge := Q.trans ((sumCongr c.edge c'.edge).trans P)
      pair_edge := fun j => by
        obtain ⟨z, rfl⟩ := j₀.surjective j
        rcases z with j | j
        · have e : ∀ t, (Q.trans ((sumCongr c.edge c'.edge).trans P)) (j₀ (Sum.inl j), t) =
              (ι (Sum.inl (c.edge (j, t)).1), (c.edge (j, t)).2) := fun t => by simp [Q, P]
          rw [e, e, Jacobi.Diagram.relabel_pair_inl, Jacobi.Diagram.closedSum_pair_inl,
            c.pair_edge]
          rfl
        · have e : ∀ t, (Q.trans ((sumCongr c.edge c'.edge).trans P)) (j₀ (Sum.inr j), t) =
              (ι (Sum.inr (c'.edge (j, t)).1), (c'.edge (j, t)).2) := fun t => by simp [Q, P]
          rw [e, e, Jacobi.Diagram.relabel_pair_inl, Jacobi.Diagram.closedSum_pair_inr,
            c'.pair_edge]
          rfl }
  have hvs : ∀ z, c''.vertexSlot (P z) = P (Sum.map c.vertexSlot c'.vertexSlot z) := by
    rintro (⟨i, s⟩ | ⟨i, s⟩) <;> simp [c'', P, Choices.vertexSlot]
  have hsh : Perm.sign c''.shuffle = Perm.sign c.shuffle * Perm.sign c'.shuffle := by
    refine sign_eq_mul_of_apply P _ _ _ fun z => ?_
    obtain ⟨w, rfl⟩ := (sumCongr c.vertexSlot c'.vertexSlot).surjective z
    have hw : c''.vertexSlot.symm (P (sumCongr c.vertexSlot c'.vertexSlot w)) = P w := by
      rw [Equiv.symm_apply_eq, hvs]
      rfl
    rcases w with ⟨i, s⟩ | ⟨i, s⟩
    · have hG : (finProdFinEquiv.symm ((finCongr (by omega : 2 * (k + l) * 3 = 3 * (k + l) * 2))
          (finProdFinEquiv (ι (Sum.inl i), s)))) =
          Q.symm (Sum.inl (finProdFinEquiv.symm ((finCongr (by omega : 2 * k * 3 = 3 * k * 2))
            (finProdFinEquiv (i, s))))) := by
        rw [Equiv.symm_apply_eq]
        ext
        simp [Q, j₀, ι, finProdFinEquiv, Fin.divNat, Fin.modNat]
        omega
      simp only [Choices.shuffle, Equiv.trans_apply, hw]
      simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.trans_apply,
        Equiv.symm_apply_apply]
      change c''.edge (finProdFinEquiv.symm (finCongr _ (finProdFinEquiv (ι (Sum.inl i), s)))) = _
      rw [hG]
      simp [c'']
    · have hG : (finProdFinEquiv.symm ((finCongr (by omega : 2 * (k + l) * 3 = 3 * (k + l) * 2))
          (finProdFinEquiv (ι (Sum.inr i), s)))) =
          Q.symm (Sum.inr (finProdFinEquiv.symm ((finCongr (by omega : 2 * l * 3 = 3 * l * 2))
            (finProdFinEquiv (i, s))))) := by
        rw [Equiv.symm_apply_eq]
        ext
        simp [Q, j₀, ι, finProdFinEquiv, Fin.divNat, Fin.modNat]
        omega
      simp only [Choices.shuffle, Equiv.trans_apply, hw]
      simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.trans_apply,
        Equiv.symm_apply_apply]
      change c''.edge (finProdFinEquiv.symm (finCongr _ (finProdFinEquiv (ι (Sum.inr i), s)))) = _
      rw [hG]
      simp [c'']
  refine ⟨c'', P, hsh, fun i s => ?_, fun i s => ?_, fun j t => ?_, fun j t => ?_⟩
  · exact hvs (Sum.inl (i, s))
  · exact hvs (Sum.inr (i, s))
  · simp [c'', Q, j₀]
  · simp [c'', Q, j₀]

omit [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin m)) ω Y] in
/-- **The form of a disjoint union** of two diagrams is, for orderings built from theirs, the
wedge product of their forms. -/
theorem exists_choices_closedSum {D : Jacobi.Diagram (Fin (2 * k)) Empty}
    {D' : Jacobi.Diagram (Fin (2 * l)) Empty} (c : Choices D) (c' : Choices D') :
    ∃ c'' : Choices
        ((D.closedSum D').relabel (finSumFinEquiv.trans (finCongr (closedSum_card k l)))),
      weightForm σ Φ _ c'' =
        castDegree (closedSum_card k l)
          (wedgeForms (weightForm σ Φ D c) (weightForm σ Φ D' c')) := by
  obtain ⟨c'', P, hsh, hvl, hvr, hel, her⟩ := exists_choices_of_closedSum c c'
  refine ⟨c'', funext fun x => ?_⟩
  ext v
  refine Eq.trans ?_ (castDegree_apply (E := EuclideanSpace ℂ (Fin m)) _ _ x v).symm
  refine (weightForm_apply σ Φ c'' x v).trans ?_
  set φ : EuclideanSpace ℂ (Fin m) [⋀^Fin 1]→L[ℝ]
    CovariantTensor (EuclideanSpace ℂ (Fin m)) 3 := Φ x
  let A : (Fin (2 * k) → EuclideanSpace ℂ (Fin m)) → ℂ := fun u =>
    ∑ a : Fin (2 * k) × Fin 3 → Fin m,
      (∏ j : Fin (3 * k), poissonBivector σ x (a (c.edge (j, 0))) (a (c.edge (j, 1)))) *
        ∏ i : Fin (2 * k), φ (fun _ => u i)
          (fun s => EuclideanSpace.single (a (c.vertexSlot (i, s))) (1 : ℂ))
  let B : (Fin (2 * l) → EuclideanSpace ℂ (Fin m)) → ℂ := fun u =>
    ∑ a : Fin (2 * l) × Fin 3 → Fin m,
      (∏ j : Fin (3 * l), poissonBivector σ x (a (c'.edge (j, 0))) (a (c'.edge (j, 1)))) *
        ∏ i : Fin (2 * l), φ (fun _ => u i)
          (fun s => EuclideanSpace.single (a (c'.vertexSlot (i, s))) (1 : ℂ))
  refine Eq.trans ?_ (wedgeAt_eq_sum_of_eq_sum (E := EuclideanSpace ℂ (Fin m)) (A := A) (B := B)
    (weightForm_apply σ Φ c x) (weightForm_apply σ Φ c' x) _).symm
  rw [hsh, Units.val_mul, Int.cast_mul]
  congr 1
  have h := sum_sign_mul_comp_equiv (finCongr (closedSum_card k l))
    (fun u : Fin (2 * k + 2 * l) → EuclideanSpace ℂ (Fin m) =>
      A (u ∘ Fin.castAdd (2 * l)) * B (u ∘ Fin.natAdd (2 * k))) v
  refine Eq.trans ?_ h.symm
  refine Finset.sum_congr rfl fun τ _ => ?_
  congr 1
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    ((P.arrowCongr (Equiv.refl _)).symm.trans (Equiv.sumArrowEquivProdArrow _ _ _)) _ _ fun a => ?_
  rw [← (finSumFinEquiv.trans (finCongr (Nat.mul_add 3 k l).symm)).prod_comp,
    Fintype.prod_sum_type,
    ← (finSumFinEquiv.trans (finCongr (closedSum_card k l))).prod_comp, Fintype.prod_sum_type,
    mul_mul_mul_comm]
  simp only [Equiv.trans_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, hvl, hvr,
    hel, her]
  rfl

end RozanskyWitten

end
