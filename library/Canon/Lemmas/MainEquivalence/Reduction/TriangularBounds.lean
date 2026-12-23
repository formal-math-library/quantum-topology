import Canon.Lemmas.MainEquivalence.Reduction.TriangularCohomology
import Canon.MainEquivalence.CohomologyBound

/-!
# The dimension of the first cohomology of a triangular bundle

The sections of a triangular bundle are filtered by degrees, and their leading parts are sections of
the diagonal blocks. So the first cohomology of a triangular bundle has at most the dimension of
that of the diagonal blocks.

## Main results

* `Submodule.rank_quotient_le_of_parts`: quotients of filtered vector spaces.
* `LanglandsSpectral.IsTriangular.cohomologyLE_of_field`: triangular bundles.
-/

noncomputable section

universe u

open HopfAlgebra ClassicalLanglands.BunG RightComodule.IsAlgebraCoaction
open ClassicalLanglands.Picard (TwoChartCurve)
open scoped TensorProduct

/-- **Quotients of filtered vector spaces.** Let `M` and `N` be spaces of vectors with coordinates
of given degrees. If `N` has the leading parts of the elements of `M` and the parts of its own
elements, and these are leading parts of elements of `M`, then quotients of `M` are bounded by those
of `N`. -/
theorem Submodule.rank_quotient_le_of_parts {K M N Ω J : Type*} [Field K] [AddCommGroup M]
    [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup Ω] [Module K Ω] [Finite J]
    {iM : M →ₗ[K] J → Ω} (hM : Function.Injective iM) {iN : N →ₗ[K] J → Ω}
    (hN : Function.Injective iN) {P : Submodule K M} {Q : Submodule K N} (deg : J → ℕ)
    (hpart : ∀ n (x : N), ∃ x', ∀ j, iN x' j = if deg j = n then iN x j else 0)
    (h₁ : ∀ n (w : M), (∀ j, deg j < n → iM w j = 0) →
      ∃ x, ∀ j, iN x j = if deg j = n then iM w j else 0)
    (h₂ : ∀ n (x : N), ∃ y, ∀ j, deg j ≤ n → iM y j = if deg j = n then iN x j else 0)
    (h₃ : ∀ n, ∀ x ∈ Q, ∃ y ∈ P, ∀ j, deg j ≤ n → iM y j = if deg j = n then iN x j else 0)
    {q : ℕ} (hq : Module.rank K (N ⧸ Q) ≤ q) : Module.rank K (M ⧸ P) ≤ q := by
  classical
  have := Fintype.ofFinite J
  -- a basis of the quotient of `N` by classes of homogeneous elements
  let S : Set N := {x | ∃ n, ∀ j, deg j ≠ n → iN x j = 0}
  have hS : span K S = ⊤ := by
    refine top_unique fun x _ ↦ ?_
    choose p hp using fun n ↦ hpart n x
    have h : x = ∑ n ∈ Finset.univ.image deg, p n := hN (funext fun j ↦ by
      rw [map_sum, Finset.sum_apply]
      simp [hp])
    rw [h]
    exact sum_mem fun n _ ↦ subset_span ⟨n, fun j hj ↦ (hp n j).trans (if_neg hj)⟩
  have hS' : span K (Q.mkQ '' S) = ⊤ := by
    rw [← map_span, hS, map_top, range_mkQ]
  obtain ⟨b, hb, htop, hlin⟩ := exists_linearIndependent K (Q.mkQ '' S)
  rw [hS'] at htop
  have hcard := hlin.cardinal_le_rank.trans hq
  obtain ⟨b, rfl⟩ := (Cardinal.lt_aleph0_iff_set_finite.1
    (hcard.trans_lt (Cardinal.natCast_lt_aleph0 (n := q)))).exists_finset_coe
  have hb' (v : N ⧸ Q) (hv : v ∈ b) : ∃ x ∈ S, Q.mkQ x = v := hb hv
  choose! x hx hxv using hb'
  choose! n hn using hx
  choose y hy using fun v ↦ h₂ (n v) (x v)
  have hQ : span K (b.image x : Set N) ⊔ Q = ⊤ := by
    rw [sup_comm, ← map_mkQ_eq_top, map_span, ← htop, Finset.coe_image, Set.image_image]
    exact congrArg _ ((Set.image_congr hxv).trans (Set.image_id _))
  -- elements of `M` with these leading parts generate the quotient of `M`
  let G : Submodule K M := span K (b.image y) ⊔ P
  have key (m : ℕ) (z : N) :
      ∃ w ∈ G, ∀ j, deg j ≤ m → iM w j = if deg j = m then iN z j else 0 := by
    let T : Submodule K N :=
      { carrier := {z | ∃ w ∈ G, ∀ j, deg j ≤ m → iM w j = if deg j = m then iN z j else 0}
        add_mem' := by
          rintro z z' ⟨w, hw, h⟩ ⟨w', hw', h'⟩
          refine ⟨w + w', add_mem hw hw', fun j hj ↦ ?_⟩
          rw [map_add, Pi.add_apply, h j hj, h' j hj, map_add, Pi.add_apply]
          split_ifs <;> simp
        zero_mem' := ⟨0, zero_mem _, by simp⟩
        smul_mem' := by
          rintro r z ⟨w, hw, h⟩
          refine ⟨r • w, smul_mem _ r hw, fun j hj ↦ ?_⟩
          rw [map_smul, Pi.smul_apply, h j hj, map_smul, Pi.smul_apply]
          split_ifs <;> simp }
    suffices h : T = ⊤ from h.ge trivial
    rw [eq_top_iff, ← hQ, sup_le_iff, span_le]
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      by_cases hm : n v = m
      · exact ⟨y v, mem_sup_left (subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hv))),
          fun j hj ↦ hm ▸ hy v j (hm ▸ hj)⟩
      · refine ⟨0, zero_mem _, fun j hj ↦ ?_⟩
        split_ifs with h
        · rw [hn v hv j (h ▸ Ne.symm hm)]
          simp
        · simp
    · obtain ⟨w, hw, h⟩ := h₃ m z hz
      exact ⟨w, mem_sup_right hw, h⟩
  have main : ∀ t m, (∀ j, deg j < m + t) → ∀ w : M, (∀ j, deg j < m → iM w j = 0) → w ∈ G := by
    intro t
    induction t with
    | zero =>
      intro m hm w hw
      have h : w = 0 := hM (funext fun j ↦ by
        rw [hw j (hm j), map_zero]
        rfl)
      exact h ▸ zero_mem _
    | succ t ih =>
      intro m hm w hw
      obtain ⟨z, hz⟩ := h₁ m w hw
      obtain ⟨w', hw', h⟩ := key m z
      refine (sub_mem_iff_left _ hw').1
        (ih (m + 1) (fun j ↦ by have := hm j; omega) _ fun j hj ↦ ?_)
      rw [map_sub, Pi.sub_apply, h j (by omega), hz]
      rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with h' | h'
      · simp [h'.ne, hw j h']
      · simp [h']
  have hG : G = ⊤ := top_unique fun w _ ↦
    main (Finset.univ.sup deg + 1) 0
      (fun a ↦ by have := Finset.le_sup (f := deg) (Finset.mem_univ a); omega) w (by simp)
  have hP : span K ((b.image fun v ↦ P.mkQ (y v) : Finset (M ⧸ P)) : Set (M ⧸ P)) = ⊤ := by
    rw [Finset.coe_image, ← Set.image_image, ← Finset.coe_image, ← map_span, map_mkQ_eq_top,
      sup_comm]
    exact hG
  rw [← rank_top K, ← hP]
  exact (rank_span_finset_le _).trans
    (Nat.cast_le.2 (Finset.card_image_le.trans (by simpa using hcard)))

namespace LanglandsSpectral

attribute [local instance] AffineTorsor.rowsModule

variable {k K L : Type u} [Field k] [CommRing K] [HopfAlgebra k K] [CommRing L] [HopfAlgebra k L]
  {i : K →ₐc[k] L} {m : ℕ} {deg : Fin m → ℕ} {d e : Fin m → Fin m → K}
  (h : IsTriangular i deg d e)
include h

/-- The leading part of a section of a triangular bundle is a section of the diagonal blocks. -/
theorem IsTriangular.leading_mem_rows {B : Type u} [CommRing B] [Algebra k B]
    (E : AffineTorsor k K B) {w : Fin m → E.A} (hw : w ∈ E.rows d) {n : ℕ}
    (hn : ∀ j, deg j < n → w j = 0) : (fun j ↦ if deg j = n then w j else 0) ∈ E.rows e := by
  refine (mem_equivariantRows _ _).2 fun j ↦ ?_
  by_cases hj : deg j = n
  · rw [if_pos hj, (mem_equivariantRows _ _).1 hw]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs with ha
    · rw [h.eq_of_eq (ha.trans hj.symm)]
    · rcases Ne.lt_or_gt ha with ha | ha
      · rw [hn a ha, TensorProduct.zero_tmul, TensorProduct.zero_tmul]
      · rw [h.eq_zero_of_lt (hj.trans_lt ha), TensorProduct.tmul_zero, TensorProduct.zero_tmul]
  · rw [if_neg hj, map_zero]
    refine (Finset.sum_eq_zero fun a _ ↦ ?_).symm
    split_ifs with ha
    · rw [h.eq_zero_of_ne fun h' ↦ hj (h'.symm.trans ha), TensorProduct.tmul_zero]
    · rw [TensorProduct.zero_tmul]

/-- **The first cohomology of a triangular bundle** over a field has at most the dimension of that
of the diagonal blocks. -/
theorem IsTriangular.cohomologyLE_of_field {C : TwoChartCurve k} {R : Type u} [Field R]
    [Algebra k R] {E : TwoChartTorsor K C R} {W₀ : AffineTorsor k L (R ⊗[k] C.A₀)}
    {W₁ : AffineTorsor k L (R ⊗[k] C.A₁)} {W : AffineTorsor k L (R ⊗[k] C.A)}
    (σ₀ : HomAlong i (AlgHom.id k _) E.P₀ W₀) (σ₁ : HomAlong i (AlgHom.id k _) E.P₁ W₁)
    (σ : HomAlong i (AlgHom.id k _) E.P W) {r : ℤ} {q : ℕ} (hs : E.CohomologyLE e r q) :
    E.CohomologyLE d r q := by
  let _ : Module R E.P.A := Module.compHom _ (algebraMap R (R ⊗[k] C.A))
  let ι (c : Fin m → Fin m → K) : E.P.rows c →ₗ[R] Fin m → E.P.A :=
    { toFun v := v.1
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hc {c : Fin m → Fin m → K} (x : E.P₀.rows c × E.P₁.rows c) (j : Fin m) :
      ι c (E.cechBase c r x) j = E.ι₀.toAlgHom ((x.1 : Fin m → E.P₀.A) j) -
        (↑(C.coord R ^ r) : R ⊗[k] C.A) • E.ι₁.toAlgHom ((x.2 : Fin m → E.P₁.A) j) := by
    rw [E.cechBase_apply]
    rfl
  have hrank (c : Fin m → Fin m → K) : E.CohomologyLE c r q ↔
      Module.rank R (E.P.rows c ⧸ LinearMap.range (E.cechBase c r)) ≤ q := by
    simp only [TwoChartTorsor.CohomologyLE, Module.rank_baseChange, Cardinal.lift_id]
    exact ⟨fun h ↦ h ⊥, fun h _ ↦ h⟩
  rw [hrank] at hs ⊢
  refine Submodule.rank_quotient_le_of_parts (iM := ι d) Subtype.val_injective (iN := ι e)
    Subtype.val_injective deg (fun n x ↦ ⟨⟨_, h.part_mem_rows E.P x.2 n⟩, fun j ↦ rfl⟩)
    (fun n w hw ↦ ⟨⟨_, h.leading_mem_rows E.P w.2 hw⟩, fun j ↦ rfl⟩) (fun n x ↦ ?_) ?_ hs
  · obtain ⟨v, hv, h₀⟩ := h.exists_mem_rows σ (h.part_mem_rows _ x.2 n) (n := n)
      fun j hj ↦ if_neg hj
    exact ⟨⟨v, hv⟩, h₀⟩
  · rintro n _ ⟨u, rfl⟩
    obtain ⟨v₀, hv₀, h₀⟩ := h.exists_mem_rows σ₀ (h.part_mem_rows _ u.1.2 n) (n := n)
      fun j hj ↦ if_neg hj
    obtain ⟨v₁, hv₁, h₁⟩ := h.exists_mem_rows σ₁ (h.part_mem_rows _ u.2.2 n) (n := n)
      fun j hj ↦ if_neg hj
    refine ⟨_, ⟨(⟨v₀, hv₀⟩, ⟨v₁, hv₁⟩), rfl⟩, fun j hj ↦ ?_⟩
    rw [hc, hc]
    show E.ι₀.toAlgHom (v₀ j) - _ • E.ι₁.toAlgHom (v₁ j) = _
    rw [h₀ j hj, h₁ j hj]
    split_ifs <;> simp

end LanglandsSpectral

end
