import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoreDegree

/-!
# Classes off a subcomplex detected at its circles

On the faces off a subcomplex a function on all faces restricts to a chain, and the boundary of
the restriction is that of the function. When the first homology off a subcomplex has a basis of
arcs that meet its circles with degree one each, a cycle is, up to a boundary, the combination of
the arcs by its sums over the vertices of the circles.

## Main definitions

* `Canon.BasedChainComplex.offChain`

## Main results

* `Canon.BasedChainComplex.weighted_mulVec_offChain`
* `Canon.BasedChainComplex.offChain_sub_smul_mem_boundaries`
* `Canon.BasedChainComplex.offChain_sub_sum_coreSum_mem_boundaries`
-/

noncomputable section

open Finset Module Matrix

namespace Canon.BasedChainComplex

variable {σ : Type*} [Fintype σ] {deg : σ → ℕ} {d : σ → σ → ℤ} {off : σ → Prop} [DecidablePred off]

/-- The based complex of the faces satisfying a predicate, over the reals. -/
abbrev offComplex (h : IsSquareZero (fun s : Subtype off => deg s) fun r s => (d r s : ℝ)) :
    BasedChainComplex ℝ :=
  ofFaces (fun s : Subtype off => deg s) _ h

variable (h : IsSquareZero (fun s : Subtype off => deg s) fun r s => (d r s : ℝ))

/-- The restriction of a function on the faces to those satisfying a predicate, in one degree. -/
def offChain (i : ℕ) : (σ → ℝ) →ₗ[ℝ] (offComplex h).Chains i where
  toFun z k := z (faceEquiv (fun s : Subtype off => deg s) i k).1.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem offChain_eq_of_forall {i : ℕ} {z z' : σ → ℝ}
    (hz : ∀ s, off s → deg s = i → z s = z' s) : offChain h i z = offChain h i z' :=
  funext fun k => hz _ (faceEquiv (fun s : Subtype off => deg s) i k).1.2
    (faceEquiv (fun s : Subtype off => deg s) i k).2

theorem eq_of_offChain_eq {i : ℕ} {z z' : σ → ℝ} (hz : offChain h i z = offChain h i z') {s : σ}
    (hs : off s) (hi : deg s = i) : z s = z' s := by
  simpa [offChain] using
    congrFun hz ((faceEquiv (fun s : Subtype off => deg s) i).symm ⟨⟨s, hs⟩, hi⟩)

theorem exists_offChain_eq {i : ℕ} (x : (offComplex h).Chains i) :
    ∃ z : σ → ℝ, (∀ s, z s ≠ 0 → deg s = i) ∧ offChain h i z = x := by
  classical
  refine ⟨fun s => if hs : off s ∧ deg s = i then
    x ((faceEquiv (fun s : Subtype off => deg s) i).symm ⟨⟨s, hs.1⟩, hs.2⟩) else 0,
    fun s hs => by_contra fun hi => hs (dif_neg fun e => hi e.2), funext fun k => ?_⟩
  exact (dif_pos ⟨(faceEquiv (fun s : Subtype off => deg s) i k).1.2,
    (faceEquiv (fun s : Subtype off => deg s) i k).2⟩).trans
        (congrArg x (Equiv.symm_apply_apply _ k))

variable (hdeg : ∀ r s, d r s ≠ 0 → deg s = deg r + 1) (hup : ∀ r s, off r → d r s ≠ 0 → off s)

include hdeg hup

/-- The faces round a face off the subcomplex are off it, so restriction commutes with the
weighted boundaries. -/
theorem weighted_mulVec_offChain (g : σ → σ → ℝ) (i : ℕ) (z : σ → ℝ) :
    (Matrix.of fun k j => weighted d g (faceEquiv (fun s : Subtype off => deg s) i k).1.1
        (faceEquiv (fun s : Subtype off => deg s) (i + 1) j).1.1) *ᵥ offChain h (i + 1) z =
      offChain h i (weightedChain d g z) := by
  funext k
  set r := (faceEquiv (fun s : Subtype off => deg s) i k).1
  have hr : deg r.1 = i := (faceEquiv (fun s : Subtype off => deg s) i k).2
  show ∑ j : Fin ((offComplex h).rank (i + 1)), _ = weightedChain d g z r.1
  rw [weightedChain, ← Finset.sum_filter_of_ne (p := fun s => off s ∧ deg s = i + 1)
    fun s _ hs => ?_, Finset.sum_subtype _ (p := fun s => off s ∧ deg s = i + 1) (by simp)]
  · let e : {s : σ // off s ∧ deg s = i + 1} ≃ {s : Subtype off // deg s = i + 1} :=
      (Equiv.subtypeSubtypeEquivSubtypeInter off fun s => deg s = i + 1).symm
    rw [← Equiv.sum_comp ((faceEquiv (fun s : Subtype off => deg s) (i + 1)).trans e.symm)]
    rfl
  · have := left_ne_zero_of_mul (left_ne_zero_of_mul hs)
    rw [Int.cast_ne_zero] at this
    exact ⟨hup _ s r.2 this, by rw [hdeg _ s this, hr]⟩

/-- Restriction commutes with the boundary. -/
theorem d_offChain (i : ℕ) (z : σ → ℝ) :
    (offComplex h).d i (offChain h (i + 1) z) = offChain h i (weightedChain d 1 z) := by
  rw [← weighted_mulVec_offChain h hdeg hup]
  refine congrArg (· *ᵥ offChain h (i + 1) z) (Matrix.ext fun k j => ?_)
  simp [weighted, ofFaces_differential]
  rfl

theorem offChain_mem_cycles {i : ℕ} {z : σ → ℝ}
    (hz : ∀ r, off r → deg r = i → weightedChain d 1 z r = 0) :
    offChain h (i + 1) z ∈ (offComplex h).cycles (i + 1) := by
  show (offComplex h).d i _ = 0
  rw [d_offChain h hdeg hup, ← map_zero (offChain h i)]
  exact offChain_eq_of_forall h hz

/-- The sums over the vertices of the circles decide the class of a cycle of degree one. -/
theorem offChain_sub_sum_coreSum_mem_boundaries (hd : IsSquareZero deg d) {n : ℕ}
    (V : Fin n → Finset σ) (hV : ∀ b, ∀ x ∈ V b, deg x = 0)
    (hA : ∀ b t, deg t = 1 → ¬off t → ∑ x ∈ V b, d x t = 0)
    (hb : Basis (Fin n) ℝ ((offComplex h).Homology 1)) (arc : Fin n → σ → ℝ)
    (harc : ∀ a, ∀ r, off r → deg r = 0 → weightedChain d 1 (arc a) r = 0)
    (hbasis : ∀ a, (offComplex h).homologyMk 1 ⟨_, offChain_mem_cycles h hdeg hup (harc a)⟩ = hb a)
    (hone : ∀ a b, coreSum deg d (V b) (arc a) = if a = b then 1 else 0) (z : σ → ℝ)
    (hz : ∀ r, off r → deg r = 0 → weightedChain d 1 z r = 0) :
    offChain h 1 z - ∑ b, coreSum deg d (V b) z • offChain h 1 (arc b) ∈
      (offComplex h).boundaries 1 := by
  classical
  set c := hb.repr ((offComplex h).homologyMk 1 ⟨_, offChain_mem_cycles h hdeg hup hz⟩)
  have hker : (offComplex h).homologyMk 1 (⟨_, offChain_mem_cycles h hdeg hup hz⟩ -
      ∑ a, c a • ⟨_, offChain_mem_cycles h hdeg hup (harc a)⟩) = 0 := by
    rw [map_sub, map_sum, sub_eq_zero]
    simp only [map_smul, hbasis]
    exact (hb.sum_repr _).symm
  have hmem := (Submodule.Quotient.mk_eq_zero
    (((offComplex h).boundaries 1).comap ((offComplex h).cycles 1).subtype)).1 hker
  rw [Submodule.mem_comap] at hmem
  simp only [Submodule.coe_subtype, AddSubgroupClass.coe_sub, Submodule.coe_sum,
    SetLike.val_smul] at hmem
  suffices hc : ∀ b, coreSum deg d (V b) z = c b by simpa only [hc] using hmem
  intro b
  obtain ⟨x, hx⟩ := hmem
  obtain ⟨w, -, rfl⟩ := exists_offChain_eq h x
  rw [d_offChain h hdeg hup, eq_sub_iff_add_eq] at hx
  have e : offChain h 1 (fun t => weightedChain d 1 w t + ∑ a, c a * arc a t) = offChain h 1 z := by
    rw [← hx, show (fun t => weightedChain d 1 w t + ∑ a, c a * arc a t) =
      weightedChain d 1 w + ∑ a, c a • arc a from funext fun t => by simp [Finset.sum_apply],
      map_add, map_sum]
    simp only [map_smul]
  rw [coreSum_congr (T' := fun t => weightedChain d 1 w t + ∑ a, c a * arc a t) fun t ht => ?_,
    coreSum_add, hd.coreSum_boundary hdeg (hV b), zero_add]
  · have hsum : coreSum deg d (V b) (fun t => ∑ a, c a * arc a t) =
        ∑ a, c a * coreSum deg d (V b) (arc a) := by
      simp only [coreSum, mul_sum]
      rw [sum_comm (s := (univ : Finset (Fin n)))]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm (s := (univ : Finset (Fin n)))]
      exact sum_congr rfl fun t _ => sum_congr rfl fun a _ => by ring
    simp [hsum, hone]
  · by_cases ho : off t
    · exact .inr (eq_of_offChain_eq h e.symm ho ht)
    · exact .inl (hA b t ht ho)

/-- A cycle of degree one that meets the circle of the arc `a` with degree `c` and the others
with degree zero is `c` times that arc up to a boundary. -/
theorem offChain_sub_smul_mem_boundaries (hd : IsSquareZero deg d) {n : ℕ}
    (V : Fin n → Finset σ) (hV : ∀ b, ∀ x ∈ V b, deg x = 0)
    (hA : ∀ b t, deg t = 1 → ¬off t → ∑ x ∈ V b, d x t = 0)
    (hb : Basis (Fin n) ℝ ((offComplex h).Homology 1)) (arc : Fin n → σ → ℝ)
    (harc : ∀ a, ∀ r, off r → deg r = 0 → weightedChain d 1 (arc a) r = 0)
    (hbasis : ∀ a, (offComplex h).homologyMk 1 ⟨_, offChain_mem_cycles h hdeg hup (harc a)⟩ = hb a)
    (hone : ∀ a b, coreSum deg d (V b) (arc a) = if a = b then 1 else 0) (z : σ → ℝ)
    (hz : ∀ r, off r → deg r = 0 → weightedChain d 1 z r = 0) (a : Fin n) (c : ℝ)
    (hzc : ∀ b, coreSum deg d (V b) z = if a = b then c else 0) :
    offChain h 1 z - c • offChain h 1 (arc a) ∈ (offComplex h).boundaries 1 := by
  have := offChain_sub_sum_coreSum_mem_boundaries h hdeg hup hd V hV hA hb arc harc hbasis hone z hz
  simpa [hzc, ite_smul] using this

omit [DecidablePred off] in
/-- To first order the twisted boundary of a cycle is a cycle off the subcomplex. -/
theorem weightedChain_one_weightedChain (hd : IsSquareZero deg d) {g : σ → σ → ℝ}
    (hg : ∀ r t t' s, off r → d r t ≠ 0 → d t s ≠ 0 → d r t' ≠ 0 → d t' s ≠ 0 →
      g r t + g t s = g r t' + g t' s) {i : ℕ} {S : σ → ℝ}
    (hS : ∀ r, off r → deg r = i + 1 → weightedChain d 1 S r = 0) {r : σ} (hr : off r)
    (hi : deg r = i) : weightedChain d 1 (weightedChain d g S) r = 0 := by
  have h0 : weightedChain d g (weightedChain d 1 S) r = 0 := by
    refine sum_eq_zero fun t _ => ?_
    by_cases ht : d r t = 0
    · simp [weighted, ht]
    · rw [hS t (hup r t hr ht) (by rw [hdeg r t ht, hi]), mul_zero]
  suffices H : weightedChain d 1 (weightedChain d g S) r + weightedChain d g (weightedChain d 1 S) r
      = 0 by rwa [h0, add_zero] at H
  simp only [weightedChain_weightedChain, ← sum_add_distrib, ← add_mul]
  refine sum_eq_zero fun s _ => ?_
  by_cases hs : deg s = deg r + 2
  · refine mul_eq_zero_of_left (Eq.trans ?_
      (hd.sum_mul_eq_zero hs (fun t => g r t + g t s) fun t t' => hg r t t' s hr)) _
    rw [Finset.sum_filter]
    refine sum_congr rfl fun t _ => ?_
    split_ifs with ht
    · simp only [weighted, Pi.one_apply]
      ring
    · have hz : d r t = 0 := by_contra fun hz => ht (hdeg r t hz)
      simp [weighted, hz]
  · have hz : ∀ t, d r t = 0 ∨ d t s = 0 := fun t => by
      by_contra hne
      rw [not_or] at hne
      exact hs (by rw [hdeg t s hne.2, hdeg r t hne.1])
    refine mul_eq_zero_of_left (sum_eq_zero fun t _ => ?_) _
    rcases hz t with e | e <;> simp [weighted, e]

end Canon.BasedChainComplex

end
