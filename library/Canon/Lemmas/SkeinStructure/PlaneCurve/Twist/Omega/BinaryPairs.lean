/-
Graded nilpotent pairs up to graded conjugation.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.NormalForm
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Sweep.FixedFlag

/-!
# Finitely many graded pairs

In the homogeneous basis of the normal form a graded nilpotent pair sends every vector to a
vector of the basis or to zero, and the covector takes the values `0` and `1`.  As the basis has
as many vectors of each degree as there are coordinates, there are only finitely many such pairs
up to graded conjugation.

## Main results

* `SkeinStructure.PlaneCurve.exists_finite_graded_pairs`.
-/

open Module

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] {D : ℕ}

omit [Fintype ι] [DecidableEq ι] in
/-- A homogeneous basis spans each graded piece by its vectors of that degree. -/
theorem finrank_gradePiece [Fintype κ] (deg : ι → ZMod D) (b : Basis κ ℂ (ι → ℂ)) {d : κ → ZMod D}
    (hb : ∀ q, b q ∈ gradePiece deg (d q)) (r : ZMod D) :
    finrank ℂ (gradePiece deg r) = Fintype.card {q // d q = r} := by
  classical
  have hspan : gradePiece deg r = Submodule.span ℂ (Set.range fun q : {q // d q = r} => b q.1) := by
    refine le_antisymm (fun v hv => ?_) (Submodule.span_le.2 ?_)
    · rw [← b.sum_repr v]
      refine Submodule.sum_mem _ fun q _ => ?_
      by_cases hq : d q = r
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨q, hq⟩, rfl⟩)
      · simp [repr_eq_zero_of_mem_gradePiece b hb hv hq]
    · rintro _ ⟨⟨q, rfl⟩, rfl⟩
      exact hb q
  rw [hspan]
  exact finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective)

/-- **Finitely many graded pairs.** The nilpotent pairs shifting a grading by `e`, with the
covector in degree zero, fall into finitely many classes up to graded conjugation. -/
theorem exists_finite_graded_pairs (deg : ι → ZMod D) (e : ZMod D) :
    ∃ T : Finset (End ℂ (ι → ℂ) × Dual ℂ (ι → ℂ)), ∀ a η, IsNilpotent a →
      (∀ r, (gradePiece deg r).map a ≤ gradePiece deg (r + e)) →
      (∀ r ≠ 0, gradePiece deg r ≤ LinearMap.ker η) →
      ∃ g : (ι → ℂ) ≃ₗ[ℂ] ι → ℂ, (∀ r, (gradePiece deg r).map g.toLinearMap = gradePiece deg r) ∧
        ∃ t ∈ T, a = g.toLinearMap ∘ₗ t.1 ∘ₗ g.symm.toLinearMap ∧
          η = t.2 ∘ₗ g.symm.toLinearMap := by
  classical
  refine ⟨(Finset.univ : Finset ((ι → Option ι) × (ι → Bool))).image fun m =>
    ((Pi.basisFun ℂ ι).constr ℂ fun i => (m.1 i).elim 0 fun j => Pi.basisFun ℂ ι j,
      (Pi.basisFun ℂ ι).constr ℂ fun i => if m.2 i then (1 : ℂ) else 0),
    fun a η hnil ha hη => ?_⟩
  obtain ⟨ν, p, k, d, b, hl, hr⟩ := exists_normalForm deg e a η hnil ha hη
  let dd : ν.cells ⊕ (Σ i : Fin p, Fin (k i)) → ZMod D :=
    Sum.elim (fun c => -(content c.1 : ZMod D) * e) fun q => d q.1 + (q.2 : ℕ) • e
  have hdd : ∀ q, b q ∈ gradePiece deg (dd q) := by
    rintro (c | q)
    exacts [(hl c).2.2, (hr q).2.2]
  have hval : ∀ q, (a (b q) = 0 ∨ ∃ q', a (b q) = b q') ∧ (η (b q) = 0 ∨ η (b q) = 1) := by
    rintro (c | q)
    · obtain ⟨h₁, h₂, -⟩ := hl c
      refine ⟨?_, ?_⟩
      · rw [h₁, goodNext]
        split
        exacts [Or.inr ⟨_, rfl⟩, Or.inl rfl]
      · rw [h₂, diagValue]
        split <;> simp
    · obtain ⟨h₁, h₂, -⟩ := hr q
      refine ⟨?_, Or.inl h₂⟩
      rw [h₁]
      split
      exacts [Or.inr ⟨_, rfl⟩, Or.inl rfl]
  have hstd : ∀ i, Pi.basisFun ℂ ι i ∈ gradePiece deg (deg i) := fun i =>
    mem_gradePiece_iff.2 fun j hj => by
      simp [Pi.basisFun_apply, show j ≠ i from fun h => hj (h ▸ rfl)]
  let ε : (ν.cells ⊕ Σ i : Fin p, Fin (k i)) ≃ ι := Equiv.ofFiberEquiv (f := dd) (g := deg)
    fun r => Fintype.equivOfCardEq
      ((finrank_gradePiece deg b hdd r).symm.trans (finrank_gradePiece deg _ hstd r))
  let b' : Basis ι ℂ (ι → ℂ) := b.reindex ε
  have hb' : ∀ q, b' (ε q) = b q := fun q => by simp [b']
  have hb'deg : ∀ i, b' i ∈ gradePiece deg (deg i) := fun i => by
    obtain ⟨q, rfl⟩ := ε.surjective i
    rw [hb', show deg (ε q) = dd q from Equiv.ofFiberEquiv_map _ q]
    exact hdd q
  let g : (ι → ℂ) ≃ₗ[ℂ] ι → ℂ := (Pi.basisFun ℂ ι).equiv b' (Equiv.refl ι)
  have hg : ∀ i, g (Pi.basisFun ℂ ι i) = b' i := fun i =>
    (Basis.equiv_apply _ _ _ _).trans (congrArg b' (Equiv.refl_apply i))
  have hle : ∀ r, (gradePiece deg r).map g.toLinearMap ≤ gradePiece deg r := by
    rintro r _ ⟨v, hv, rfl⟩
    rw [← (Pi.basisFun ℂ ι).sum_repr v, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, LinearEquiv.coe_coe, hg]
    by_cases hi : deg i = r
    · exact Submodule.smul_mem _ _ (hi ▸ hb'deg i)
    · simp [mem_gradePiece_iff.1 hv i hi]
  refine ⟨g, fun r => Submodule.eq_of_le_of_finrank_eq (hle r) (g.finrank_map_eq _), ?_⟩
  have hA : ∀ i, ∃ o : Option ι, a (b' i) = o.elim 0 fun j => b' j := fun i => by
    obtain ⟨q, rfl⟩ := ε.surjective i
    rw [hb']
    rcases (hval q).1 with h | ⟨q', h⟩
    · exact ⟨none, h⟩
    · exact ⟨some (ε q'), by simp [h, hb']⟩
  have hE : ∀ i, ∃ s : Bool, η (b' i) = if s then 1 else 0 := fun i => by
    obtain ⟨q, rfl⟩ := ε.surjective i
    rw [hb']
    rcases (hval q).2 with h | h
    exacts [⟨false, by simp [h]⟩, ⟨true, by simp [h]⟩]
  choose o ho using hA
  choose s hs using hE
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (o, s)), b'.ext fun i => ?_,
    b'.ext fun i => ?_⟩
  all_goals
    have hsymm : g.symm (b' i) = Pi.basisFun ℂ ι i := g.symm_apply_eq.2 (hg i).symm
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hsymm, Basis.constr_basis]
  · rw [ho]
    cases o i
    · simp
    · exact (hg _).symm
  · exact hs i

end SkeinStructure.PlaneCurve

end
