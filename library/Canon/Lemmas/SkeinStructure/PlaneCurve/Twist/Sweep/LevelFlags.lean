/-
Level flags form a constructible set.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.LinearSection
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.SubspaceSets
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Sweep.FixedFlag

/-!
# The set of level flags

A product of subspaces is a level flag when some basis lies in its factors by levels, in the
given graded pieces, and satisfies the relations of the pattern: affine equations in the basis
with coefficients rational in the projector, and a non-vanishing determinant.

## Main results

* `SkeinStructure.PlaneCurve.isConstructible_levelFlags`.
-/

open Set Module Matrix
open SkeinStructure.Constructible

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {ι : Type} {μ : YoungDiagram} {σ : ℤ}

/-- A vector in the factor `q` of a product. -/
def slot {β : Type} [DecidableEq β] (q : β) (v : ι → ℂ) : β × ι → ℂ :=
  fun z => if z.1 = q then v z.2 else 0

/-- A vector in one factor lies in a product exactly when it lies in that factor's subspace. -/
theorem slot_mem_tupleSubspace {β : Type} [DecidableEq β] {F : β → Submodule ℂ (ι → ℂ)} {q : β}
    {v : ι → ℂ} : slot q v ∈ tupleSubspace F ↔ v ∈ F q := by
  rw [mem_tupleSubspace]
  refine ⟨fun h => by simpa [slot] using h q, fun h q' => ?_⟩
  by_cases hq : q' = q
  · subst hq
    simpa [slot] using h
  · simp only [slot, if_neg hq]
    exact zero_mem _

/-- The span above a bound is that of the first level met, or zero. -/
theorem exists_level (μ : YoungDiagram) (σ m : ℤ) :
    (∀ p : μ.cells, σ * content p.1 < m) ∨ ∃ r : μ.cells, m ≤ σ * content r.1 ∧
      ∀ p : μ.cells, m ≤ σ * content p.1 → σ * content r.1 ≤ σ * content p.1 := by
  classical
  by_cases h : ∃ p : μ.cells, m ≤ σ * content p.1
  · obtain ⟨p, hp⟩ := h
    obtain ⟨r, hr, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun p : μ.cells => m ≤ σ * content p.1) (fun p => σ * content p.1)
      ⟨p, by simpa using hp⟩
    exact Or.inr ⟨r, (Finset.mem_filter.1 hr).2, fun p hp => hmin p (by simpa using hp)⟩
  · exact Or.inl fun p => not_le.1 fun hp => h ⟨p, hp⟩

variable [Fintype ι]

/-- The dimension of a product of subspaces is the sum of the dimensions. -/
theorem finrank_tupleSubspace {β : Type} [Fintype β] (F : β → Submodule ℂ (ι → ℂ)) :
    finrank ℂ (tupleSubspace F) = ∑ q, finrank ℂ (F q) := by
  let e : tupleSubspace F ≃ₗ[ℂ] (∀ q, F q) :=
    { toFun := fun v q => ⟨fun i => v.1 (q, i), mem_tupleSubspace.1 v.2 q⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun w => ⟨fun z => (w z.1).1 z.2, mem_tupleSubspace.2 fun q => (w q).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, finrank_pi_fintype]

/-- The dimension of a level is the number of the cells at or above it. -/
theorem finrank_levelSpan (b : Basis μ.cells ℂ (ι → ℂ)) (c : ℤ) :
    finrank ℂ (levelSpan μ σ b c) =
      ((Finset.univ : Finset μ.cells).filter fun p => c ≤ σ * content p.1).card := by
  classical
  rw [levelSpan, show (b '' {p : μ.cells | c ≤ σ * content p.1}) =
    ↑(((Finset.univ : Finset μ.cells).filter fun p => c ≤ σ * content p.1).image b) by simp,
    finrank_span_finset_eq_card, Finset.card_image_of_injective _ b.injective]
  rw [Finset.coe_image]
  exact (linearIndepOn_id_range_iff b.injective).2 b.linearIndependent |>.mono
    (Set.image_subset_range _ _)

variable [DecidableEq ι]

/-- **Level flags.**  For graded pieces given by a function of the content the level flags form
a constructible set. -/
theorem isConstructible_levelFlags {D : ℕ} (deg : ι → ZMod D) (d : ℤ → ZMod D)
    (a : End ℂ (ι → ℂ)) (η : Dual ℂ (ι → ℂ)) :
    IsConstructible
      (subspaceCoord '' levelFlags μ σ (fun c => gradePiece deg (d c)) a η) := by
  classical
  by_cases hcard : Nonempty (μ.cells ≃ ι)
  swap
  · have h : levelFlags μ σ (fun c => gradePiece deg (d c)) a η = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun P ⟨b, _⟩ =>
        hcard ⟨b.indexEquiv (Pi.basisFun ℂ ι)⟩
    rw [h, image_empty]
    exact isConstructible_empty
  obtain ⟨e⟩ := hcard
  choose N hN using fun q : μ.cells => (⟨_, rfl⟩ :
    ∃ k, k = ((Finset.univ : Finset μ.cells).filter
      fun p => σ * content q.1 ≤ σ * content p.1).card)
  set X₀ := subspaceCoord '' {W : Submodule ℂ (μ.cells × ι → ℂ) | finrank ℂ W = ∑ q, N q}
    with hX₀
  -- the first level at or above each relation
  set m : μ.cells → ℤ := fun p => σ * (content p.1 - 1) + 1
  -- the matrix of the unknown vectors
  let vec : μ.cells → ((μ.cells × ι) → ℂ) →ₗ[ℂ] ι → ℂ := fun p =>
    LinearMap.funLeft ℂ ℂ (Prod.mk p)
  let slotMap : μ.cells → (ι → ℂ) →ₗ[ℂ] μ.cells × ι → ℂ := fun q =>
    { toFun := slot q
      map_add' := fun u v => funext fun z => by by_cases hz : z.1 = q <;> simp [slot, hz]
      map_smul' := fun c u => funext fun z => by by_cases hz : z.1 = q <;> simp [slot, hz] }
  let rel : μ.cells → ((μ.cells × ι) → ℂ) →ₗ[ℂ] ι → ℂ := fun p => a ∘ₗ vec p -
    if h : nextCell p.1 ∈ μ.cells then vec ⟨_, h⟩ else 0
  let K := ((μ.cells × μ.cells) × (μ.cells × ι)) ⊕ (μ.cells × (μ.cells × ι)) ⊕ (μ.cells × ι) ⊕
    μ.cells
  let L : ((μ.cells × ι) × (μ.cells × ι) × Bool → ℝ) → ((μ.cells × ι) → ℂ) →ₗ[ℂ] K → ℂ := fun x =>
    let Q : (μ.cells × ι → ℂ) →ₗ[ℂ] μ.cells × ι → ℂ := LinearMap.id - (toMatrix x).mulVecLin
    LinearMap.pi fun k => Sum.elim
      (fun t => if σ * content t.1.1.1 ≤ σ * content t.1.2.1 then
        LinearMap.proj t.2 ∘ₗ Q ∘ₗ slotMap t.1.1 ∘ₗ vec t.1.2 else 0)
      (Sum.elim
        (fun t => if h : ∃ r : μ.cells, m t.1 ≤ σ * content r.1 ∧
            ∀ p : μ.cells, m t.1 ≤ σ * content p.1 → σ * content r.1 ≤ σ * content p.1 then
          LinearMap.proj t.2 ∘ₗ Q ∘ₗ slotMap h.choose ∘ₗ rel t.1
          else LinearMap.proj t.2 ∘ₗ slotMap t.1 ∘ₗ rel t.1)
        (Sum.elim
          (fun z => if deg z.2 = d (content z.1.1) then 0 else LinearMap.proj z)
          (fun p => if 0 ≤ σ * content p.1 then η ∘ₗ vec p else 0))) k
  let rhs : K → ℂ := Sum.elim 0 (Sum.elim 0 (Sum.elim 0
    fun p => if 0 ≤ σ * content p.1 then diagValue p.1 else 0))
  let P : MvPolynomial (μ.cells × ι) ℂ :=
    (Matrix.of fun i k : ι => MvPolynomial.X (e.symm k, i)).det
  have hevalP : ∀ g : μ.cells × ι → ℂ,
      MvPolynomial.eval g P = (Matrix.of fun i k : ι => g (e.symm k, i)).det := fun g => by
    rw [RingHom.map_det]
    congr 1
    ext i k
    simp
  have hrat : ∀ k z, IsRationalOn (fun x => LinearMap.toMatrix' (L x) k z) X₀ := by
    intro k z
    have hQ : ∀ (q : μ.cells) (v : ι → ℂ) (w : μ.cells × ι), IsRationalOn
        (fun x => (LinearMap.id - (toMatrix x).mulVecLin : _ →ₗ[ℂ] μ.cells × ι → ℂ)
          (slot q v) w) X₀ := fun q v w => by
      simp only [LinearMap.sub_apply, LinearMap.id_apply, Matrix.mulVecLin_apply, Pi.sub_apply,
        Matrix.mulVec, dotProduct]
      exact (IsRationalOn.const _ _).sub (IsRationalOn.sum _ fun j _ =>
        (isRationalOn_toMatrix id X₀ w j).mul (IsRationalOn.const _ _))
    rcases k with t | t | t | p
    · simp only [LinearMap.toMatrix'_apply, L, LinearMap.pi_apply, Sum.elim_inl]
      split_ifs
      · exact hQ _ _ _
      · exact IsRationalOn.const _ _
    · simp only [LinearMap.toMatrix'_apply, L, LinearMap.pi_apply, Sum.elim_inl, Sum.elim_inr]
      split_ifs
      · exact hQ _ _ _
      · exact IsRationalOn.const _ _
    · simp only [LinearMap.toMatrix'_apply, L, LinearMap.pi_apply, Sum.elim_inl, Sum.elim_inr]
      exact IsRationalOn.const _ _
    · simp only [LinearMap.toMatrix'_apply, L, LinearMap.pi_apply, Sum.elim_inr]
      exact IsRationalOn.const _ _
  convert isConstructible_setOf_exists_solution
    (isAlgebraic_image_setOf_finrank_eq (ι := μ.cells × ι) (∑ q, N q)).isConstructible
    (fun x => LinearMap.toMatrix' (L x)) (fun _ => rhs) hrat (fun _ => IsRationalOn.const _ _) P
    using 1
  ext x
  constructor
  · rintro ⟨W, ⟨b, hG, hrel, hη, rfl⟩, rfl⟩
    refine ⟨⟨_, ?_, rfl⟩, fun z => b z.1 z.2, ?_, ?_⟩
    · simp only [mem_ofPred_eq, finrank_tupleSubspace, finrank_levelSpan, hN]
    · rw [LinearMap.toMatrix'_mulVec]
      have hQ : ∀ q v, v ∈ levelSpan μ σ b (σ * content q.1) →
          (LinearMap.id - (toMatrix (subspaceCoord (tupleSubspace fun q : μ.cells =>
            levelSpan μ σ b (σ * content q.1)))).mulVecLin : _ →ₗ[ℂ] μ.cells × ι → ℂ)
            (slot q v) = 0 := fun q v hv => by
        simp only [LinearMap.sub_apply, LinearMap.id_apply, Matrix.mulVecLin_apply, sub_eq_zero]
        exact ((toMatrix_subspaceCoord_mulVec_eq_self_iff _ _).2
          ((slot_mem_tupleSubspace
            (F := fun q : μ.cells => levelSpan μ σ b (σ * content q.1))).2 hv)).symm
      have hrel' : ∀ p : μ.cells, rel p (fun z => b z.1 z.2) = a (b p) - goodNext μ b p :=
        fun p => by
          simp only [rel, LinearMap.sub_apply, LinearMap.comp_apply, vec, goodNext]
          split <;> rfl
      funext k
      rcases k with t | t | t | p <;>
        simp only [L, rhs, LinearMap.pi_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
      · split_ifs with h
        · exact congrFun (hQ _ _ (mem_levelSpan_self b h)) t.2
        · rfl
      · split_ifs with h
        · show _ = (0 : ℂ)
          simp only [LinearMap.comp_apply, hrel']
          refine congrFun (hQ _ _ (?_ : a (b t.1) - goodNext μ b t.1 ∈ _)) t.2
          refine (Submodule.span_mono (image_mono fun p hp => ?_)) (hrel t.1)
          exact h.choose_spec.2 p hp
        · show _ = (0 : ℂ)
          simp only [LinearMap.comp_apply, hrel']
          have hz : a (b t.1) - goodNext μ b t.1 = 0 := by
            rcases exists_level μ σ (m t.1) with hlt | hex
            · refine b.repr.map_eq_zero_iff.1 (Finsupp.ext fun p => ?_)
              by_contra hp
              exact absurd ((mem_levelSpan_iff b).1 (hrel t.1) p hp) (not_le.2 (hlt p))
            · exact absurd hex h
          rw [hz, map_zero]
          rfl
      · split_ifs with h
        · rfl
        · exact mem_gradePiece_iff.1 (hG t.1) t.2 h
      · split_ifs with h
        · exact hη p h
        · rfl
    · rw [hevalP]
      have hu : IsUnit ((Pi.basisFun ℂ ι).toMatrix (b.reindex e)) := by
        have := (Pi.basisFun ℂ ι).invertibleToMatrix (b.reindex e)
        exact isUnit_of_invertible _
      refine ((Matrix.isUnit_iff_isUnit_det _).1 ?_).ne_zero
      convert hu using 1
      ext i k
      simp [Basis.toMatrix_apply]
  · rintro ⟨⟨W, hW, rfl⟩, g, hg, hP⟩
    rw [hevalP] at hP
    rw [LinearMap.toMatrix'_mulVec] at hg
    set v : μ.cells → ι → ℂ := fun p i => g (p, i)
    have hli : LinearIndependent ℂ v := by
      have h := (Matrix.linearIndependent_cols_iff_isUnit.2
        ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit hP))).comp e e.injective
      have hv : v = (Matrix.of fun i k : ι => g (e.symm k, i)).col ∘ e :=
        funext fun p => funext fun i => by
          show g (p, i) = g (e.symm (e p), i)
          rw [e.symm_apply_apply]
      rw [hv]
      exact h
    let b : Basis μ.cells ℂ (ι → ℂ) := basisOfLinearIndependentOfCardEqFinrank' v hli
      (by rw [Fintype.card_congr e, Module.finrank_fintype_fun_eq_card])
    have hb : ∀ p, b p = v p := fun p => by
      simp [b, coe_basisOfLinearIndependentOfCardEqFinrank']
    have hk : ∀ k, L (subspaceCoord W) g k = rhs k := fun k => congrFun hg k
    have hslot : ∀ q p : μ.cells, σ * content q.1 ≤ σ * content p.1 → slot q (v p) ∈ W := by
      intro q p h
      rw [← toMatrix_subspaceCoord_mulVec_eq_self_iff]
      funext w
      have := hk (Sum.inl ((q, p), w))
      simp only [L, rhs, LinearMap.pi_apply, Sum.elim_inl, if_pos h, Pi.zero_apply] at this
      exact (sub_eq_zero.1 this).symm
    have hle : tupleSubspace (fun q : μ.cells => levelSpan μ σ b (σ * content q.1)) ≤ W := by
      intro z hz
      have : z = ∑ q, slot q (fun i => z (q, i)) := funext fun w => by
        simp [slot, Finset.sum_apply]
      rw [this]
      refine W.sum_mem fun q _ => ?_
      suffices hs : levelSpan μ σ b (σ * content q.1) ≤ W.comap (slotMap q) from
        hs (mem_tupleSubspace.1 hz q)
      refine Submodule.span_le.2 ?_
      rintro _ ⟨p, hp, rfl⟩
      show slot q (b p) ∈ W
      rw [hb]
      exact hslot q p hp
    have hWeq : tupleSubspace (fun q : μ.cells => levelSpan μ σ b (σ * content q.1)) = W :=
      Submodule.eq_of_le_of_finrank_eq hle (by
        rw [hW, finrank_tupleSubspace]
        exact Finset.sum_congr rfl fun q _ => by rw [finrank_levelSpan, hN])
    refine ⟨W, ⟨b, fun p => ?_, fun p => ?_, fun p hp => ?_, hWeq.symm⟩, rfl⟩
    · rw [hb, mem_gradePiece_iff]
      intro i hi
      have := hk (Sum.inr (Sum.inr (Sum.inl (p, i))))
      simpa [L, rhs, hi] using this
    · have hr : rel p g = a (b p) - goodNext μ b p := by
        simp only [rel, LinearMap.sub_apply, LinearMap.comp_apply, vec, goodNext]
        split <;> simp [hb] <;> rfl
      rw [← hr]
      rcases exists_level μ σ (m p) with hlt | hex
      · suffices hz : rel p g = 0 by rw [hz]; exact zero_mem _
        funext i
        have hnex : ¬∃ r : μ.cells, m p ≤ σ * content r.1 ∧
            ∀ q : μ.cells, m p ≤ σ * content q.1 → σ * content r.1 ≤ σ * content q.1 :=
          fun ⟨r, hr, _⟩ => absurd hr (not_le.2 (hlt r))
        have := hk (Sum.inr (Sum.inl (p, (p, i))))
        simp only [L, rhs, LinearMap.pi_apply, Sum.elim_inl, Sum.elim_inr, dif_neg hnex,
          Pi.zero_apply] at this
        simpa [slotMap, slot] using this
      · refine levelSpan_anti b hex.choose_spec.1 ?_
        refine (slot_mem_tupleSubspace (q := hex.choose)
          (F := fun q : μ.cells => levelSpan μ σ b (σ * content q.1))).1 ?_
        rw [hWeq, ← toMatrix_subspaceCoord_mulVec_eq_self_iff]
        funext w
        have := hk (Sum.inr (Sum.inl (p, w)))
        simp only [L, rhs, LinearMap.pi_apply, Sum.elim_inl, Sum.elim_inr, dif_pos hex,
          Pi.zero_apply] at this
        exact (sub_eq_zero.1 this).symm
    · have := hk (Sum.inr (Sum.inr (Sum.inr p)))
      rw [hb]
      simp only [L, rhs, LinearMap.pi_apply, Sum.elim_inr, if_pos hp] at this
      exact this

end SkeinStructure.PlaneCurve

end
