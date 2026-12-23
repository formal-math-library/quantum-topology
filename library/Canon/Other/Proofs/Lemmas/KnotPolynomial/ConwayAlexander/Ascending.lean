import Canon.Other.Proofs.Lemmas.KnotPolynomial.ConwayAlexander.Matrix
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The cut determinant of an ascending state

Cut at the base point, the colouring matrix of an ascending state of one component is upper
triangular with ones on the diagonal. If there are more components, the last one lies over all
the others and its rows make a singular block.
-/

noncomputable section

namespace Canon

namespace SkeinState

variable {X : Type*} {R : Type*} [CommRing R] {σ : Equiv.Perm (X × Bool)} {S : Finset X}
  {o : X → Bool} {v₀ : X × Bool}

/-- Some traversal starts at a given visit. -/
lemma exists_isTraversal_cons [Finite X] (σ : Equiv.Perm (X × Bool)) (v₀ : X × Bool) :
    ∃ r ts, IsTraversal σ ((v₀ :: r) :: ts) := by
  obtain ⟨r, hb, hnd⟩ := exists_block_extending (σ := σ) (v := v₀) (l := [v₀]) (w := σ v₀)
    ⟨rfl, rfl⟩ (by simp) (by simp)
  obtain ⟨ts, hts, hnd', hc⟩ := exists_blocks (σ := σ) ([v₀] ++ r) hnd
    fun _ => hb.apply_mem_iff
  exact ⟨r, ts, List.forall_mem_cons.2 ⟨hb, hts⟩, by simpa using hnd', by simpa using hc⟩

variable [DecidableEq X]

/-- Along an ascending list a lower visit comes before the upper one at its crossing. -/
lemma IsAscending.idxOf_lt {l : List (X × Bool)} (h : IsAscending S o l) (hl : ∀ v, v ∈ l)
    {v : X × Bool} (hS : v.1 ∈ S) (hv : v.2 ≠ o v.1) : l.idxOf v < l.idxOf (v.1, !v.2) := by
  rcases lt_trichotomy (l.idxOf v) (l.idxOf (v.1, !v.2)) with hlt | heq | hgt
  · exact hlt
  · exact absurd (congrArg Prod.snd ((List.idxOf_inj (hl v)).1 heq)) (by simp)
  · have h' := List.pairwise_iff_getElem.1 h _ _ (List.idxOf_lt_length_of_mem (hl _))
      (List.idxOf_lt_length_of_mem (hl v)) hgt
    simp only [List.getElem_idxOf] at h'
    exact absurd (h' trivial hS).symm hv

variable [Fintype X] (t : Rˣ)

/-- An ascending state of one component has cut determinant one. -/
theorem det_cutMatrix_eq_one {r : List (X × Bool)} (hts : IsTraversal σ [v₀ :: r])
    (hasc : IsAscending S o (v₀ :: r)) : (cutMatrix t v₀ σ S o).det = 1 := by
  set l := v₀ :: r with hl
  have hnd : l.Nodup := by simpa using hts.nodup
  have hmem : ∀ v, v ∈ l := by simpa using hts.complete
  obtain ⟨v', hv'⟩ := (hts.isBlock l (by simp)).2
  obtain rfl : v' = v₀ := hv'.1.symm
  have hget : ∀ k (hk : k < l.length), l[k] = σ^[k] v' := fun k hk => by
    simp [List.getElem_of_eq hv'.eq_iterate.1]
  -- the position of the next visit
  have hstep : ∀ a, σ a ≠ v' → l.idxOf (σ a) = l.idxOf a + 1 := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (hmem a)
    have hk1 : k + 1 < l.length := by
      by_contra hc
      have hlen : k + 1 = l.length := by omega
      exact ha (by rw [hget, ← Function.iterate_succ_apply' σ, Nat.succ_eq_add_one, hlen,
        ← hv'.eq_iterate.2])
    rw [hget k hk, ← Function.iterate_succ_apply' σ, ← hget _ hk1, hnd.idxOf_getElem,
      ← hget k hk, hnd.idxOf_getElem]
  have hzero : ∀ v e, l.idxOf e ≤ l.idxOf v →
      Function.update (colourMix t σ S o v) v' 0 e = (0 : R) := by
    intro v e hev
    rcases eq_or_ne e v' with rfl | he
    · simp
    rw [Function.update_of_ne he]
    have h₁ : e ≠ σ v := fun h => by
      have := hstep v (h ▸ he)
      rw [← h] at this
      omega
    unfold colourMix
    split_ifs with hc
    · have h₂ : e ≠ σ (v.1, !v.2) := fun h => by
        have := hstep (v.1, !v.2) (h ▸ he)
        rw [← h] at this
        have := hasc.idxOf_lt hmem hc.1 hc.2
        omega
      simp [h₁, h₂]
    · simp [h₁]
  let e : Fin l.length ≃ X × Bool := hnd.getEquivOfForallMemList l hmem
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_of_isUpperTriangular ?_]
  · refine Finset.prod_eq_one fun i _ => ?_
    simp [cutMatrix_row, hzero _ _ le_rfl]
  · intro i j hji
    have hij : l.idxOf (e j) ≤ l.idxOf (e i) := by
      simp [e, hnd.idxOf_getElem, Nat.le_of_lt (show (j : ℕ) < i from hji)]
    have hne : e j ≠ e i := fun h => (ne_of_lt hji) (e.injective h)
    simp [cutMatrix_row, hzero _ _ hij, hne]

/-- An ascending state of several components has cut determinant zero. -/
theorem det_cutMatrix_eq_zero {r b : List (X × Bool)} {ts : List (List (X × Bool))}
    (hts : IsTraversal σ ((v₀ :: r) :: (ts ++ [b])))
    (hasc : IsAscending S o ((v₀ :: r) :: (ts ++ [b])).flatten) :
    (cutMatrix t v₀ σ S o).det = 0 := by
  set all := ((v₀ :: r) :: (ts ++ [b])).flatten with hall
  have hb : IsBlock σ b := hts.isBlock b (by simp)
  have hflat : all = ((v₀ :: r) :: ts).flatten ++ b := by simp [hall]
  have hnd : (((v₀ :: r) :: ts).flatten ++ b).Nodup := hflat ▸ hts.nodup
  have hdisj := (List.nodup_append.1 hnd).2.2
  have hv₀ : v₀ ∉ b := fun h => hdisj v₀ (by simp) v₀ h rfl
  have hclosed : ∀ v ∈ b, v.1 ∈ S → v.2 ≠ o v.1 → (v.1, !v.2) ∈ b := by
    intro v hv hS hlow
    have hlt := hasc.idxOf_lt hts.complete hS hlow
    rw [hflat, List.idxOf_append_of_notMem fun h => hdisj v h v hv rfl] at hlt
    by_contra hc
    rcases List.mem_append.1 (show (v.1, !v.2) ∈ ((v₀ :: r) :: ts).flatten ++ b by
      rw [← hflat]; exact hts.complete _) with hm | hm
    · rw [List.idxOf_append_of_mem hm] at hlt
      have := List.idxOf_lt_length_of_mem hm
      omega
    · exact hc hm
  -- the rows of the last component
  have hmix : ∀ v ∈ b, (∀ e, e ∉ b → colourMix t σ S o v e = (0 : R)) ∧
      ∑ e, colourMix t σ S o v e = (1 : R) := by
    intro v hv
    have h₁ : σ v ∈ b := hb.apply_mem_iff.2 hv
    unfold colourMix
    split_ifs with hc
    · have h₂ : σ (v.1, !v.2) ∈ b := hb.apply_mem_iff.2 (hclosed v hv hc.1 hc.2)
      refine ⟨fun e he => ?_, ?_⟩
      · simp [show e ≠ σ v from fun h => he (h ▸ h₁),
          show e ≠ σ (v.1, !v.2) from fun h => he (h ▸ h₂)]
      · simp [Finset.sum_add_distrib, ← Finset.mul_sum]
    · exact ⟨fun e he => by simp [show e ≠ σ v from fun h => he (h ▸ h₁)], by simp⟩
  set p : X × Bool → Prop := fun v => v ∈ b
  rw [Matrix.twoBlockTriangular_det' _ p fun v (hv : v ∈ b) e (he : e ∉ b) => ?_]
  swap
  · rw [cutMatrix_row, Pi.sub_apply, Pi.single_eq_of_ne (fun h : e = v => he (h ▸ hv))]
    rcases eq_or_ne e v₀ with rfl | he₀
    · simp
    · simp [he₀, (hmix v hv).1 e he]
  convert zero_mul _ using 2
  set M := Matrix.toSquareBlockProp (cutMatrix t v₀ σ S o) p
  have hrow : M.mulVec 1 = 0 := by
    funext ⟨v, hv⟩
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply]
    show ∑ e : {e // p e}, cutMatrix t v₀ σ S o v e = 0
    have key : ∀ e : {e // p e}, cutMatrix t v₀ σ S o v e =
        (Pi.single v 1 : X × Bool → R) e - colourMix t σ S o v e := fun ⟨e, (he : e ∈ b)⟩ => by
      rw [cutMatrix_row, Pi.sub_apply, Function.update_of_ne fun h : e = v₀ => hv₀ (h ▸ he)]
    rw [Finset.sum_congr rfl fun e _ => key e,
      ← Finset.sum_subtype (Finset.univ.filter p) (by simp [p])
        (fun e => (Pi.single v 1 : X × Bool → R) e - colourMix t σ S o v e),
      Finset.sum_filter_of_ne (fun e _ hne => ?_), Finset.sum_sub_distrib, (hmix v hv).2]
    · simp
    · by_contra he
      exact hne (by
        simp [show e ≠ v from fun h => he (h ▸ hv), (hmix v hv).1 e he])
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil b hb.1
  have h := congrArg (M.adjugate.mulVec) hrow
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h
  have h' := congrFun h ⟨a, ha⟩
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Pi.zero_apply] at h'
  convert h' using 3

end SkeinState

end Canon
