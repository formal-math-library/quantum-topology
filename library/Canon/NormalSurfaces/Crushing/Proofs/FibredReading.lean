/-
Intervals between balls read along the time.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.Basic
import Canon.Lemmas.NormalSurfaces.Crushing.Filling
import Canon.Lemmas.NormalSurfaces.Crushing.PeriodicQuotient
import Canon.NormalSurfaces.Crushing.Proofs.Filling

/-!
# Intervals between balls read along the time

A space is made of finitely many disjoint balls and of intervals with both ends on their spheres,
one from each point of the spheres.  The ball at a sphere, the intervals from it and the ball at
their other ends are read as a product of the sphere with the line, collapsed at the far times.

## Main results

* `NormalSurfaces.isConeOn_of_isBallPair`: a ball is a cone on its sphere.
* `NormalSurfaces.exists_fibredReading`: the reading.
-/

open Set Metric Topology Function
open scoped unitInterval

namespace NormalSurfaces

variable {X : Type*} [TopologicalSpace X] {A T : Set X}

/-- The sphere of a ball is a sphere. -/
theorem nonempty_homeomorph_sphere_of_rim (h : BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) A T) :
    Nonempty (↥(A ∩ T) ≃ₜ sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨{
    toFun := fun r => ⟨a ⟨r, r.2.1⟩, mem_sphere_zero_iff_norm.2 ((ha _).1 r.2.2)⟩
    invFun := fun v => ⟨a.symm ⟨v, sphere_subset_closedBall v.2⟩, (a.symm _).2, (ha _).2 <| by
      rw [a.apply_symm_apply]
      exact mem_sphere_zero_iff_norm.1 v.2⟩
    left_inv := fun r => by simp
    right_inv := fun v => by simp }⟩

/-- A ball is a cone on its sphere. -/
theorem isConeOn_of_isBallPair (h : BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) A T) :
    IsConeOn A (A ∩ T) := by
  obtain ⟨a, ha⟩ := h
  have hn : ∀ r : ↥(A ∩ T), ‖(a ⟨r, r.2.1⟩ : (EuclideanSpace ℝ (Fin 3)))‖ = 1 := fun r =>
      (ha _).1 r.2.2
  let P : ↥(A ∩ T) × I → closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1 := fun p =>
    ⟨(1 - (p.2 : ℝ)) • (a ⟨p.1, p.1.2.1⟩ : (EuclideanSpace ℝ (Fin 3))), by
      rw [mem_closedBall_zero_iff, norm_smul, hn, mul_one,
        Real.norm_of_nonneg (sub_nonneg.2 p.2.2.2)]
      linarith [p.2.2.1]⟩
  have hP : Continuous P := by fun_prop
  refine ⟨fun p => a.symm (P p), continuous_subtype_val.comp (a.symm.continuous.comp hP), ?_,
    fun r => by simp [P], fun r r' => by simp [P], fun p p' e => ?_⟩
  · refine Subset.antisymm (range_subset_iff.2 fun p => (a.symm _).2) fun y hy => ?_
    obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : (EuclideanSpace ℝ (Fin 3))))
        (r := 1)).2 zero_le_one
    by_cases h0 : (a ⟨y, hy⟩ : (EuclideanSpace ℝ (Fin 3))) = 0
    · refine ⟨(⟨a.symm ⟨v, sphere_subset_closedBall hv⟩, (a.symm _).2, (ha _).2 ?_⟩, 1), ?_⟩
      · rw [a.apply_symm_apply]
        exact mem_sphere_zero_iff_norm.1 hv
      · have : P (⟨a.symm ⟨v, sphere_subset_closedBall hv⟩, (a.symm _).2, (ha _).2 (by
            rw [a.apply_symm_apply]; exact mem_sphere_zero_iff_norm.1 hv)⟩, 1) = a ⟨y, hy⟩ :=
          Subtype.ext (by simp [P, h0])
        simp [this]
    · have hpos : 0 < ‖(a ⟨y, hy⟩ : (EuclideanSpace ℝ (Fin 3)))‖ := norm_pos_iff.2 h0
      have hle : ‖(a ⟨y, hy⟩ : (EuclideanSpace ℝ (Fin 3)))‖ ≤ 1 := mem_closedBall_zero_iff.1
          (a ⟨y, hy⟩).2
      let u : closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 1 :=
        ⟨‖(a ⟨y, hy⟩ : (EuclideanSpace ℝ (Fin 3)))‖⁻¹ • (a ⟨y, hy⟩ : (EuclideanSpace ℝ (Fin 3))),
            by simp [norm_smul, hpos.ne']⟩
      have hu : ‖(a (a.symm u) : (EuclideanSpace ℝ (Fin 3)))‖ = 1 := by
        rw [a.apply_symm_apply]
        simp [u, norm_smul, hpos.ne']
      refine ⟨(⟨a.symm u, (a.symm u).2, (ha _).2 hu⟩,
        ⟨1 - ‖(a ⟨y, hy⟩ : (EuclideanSpace ℝ (Fin 3)))‖, by linarith, by linarith⟩), ?_⟩
      have : P (⟨a.symm u, (a.symm u).2, (ha _).2 hu⟩,
          ⟨1 - ‖(a ⟨y, hy⟩ : (EuclideanSpace ℝ (Fin 3)))‖, by linarith, by linarith⟩) = a ⟨y, hy⟩ :=
        Subtype.ext (by simp [P, u, smul_smul, hpos.ne'])
      simp [this]
  · obtain ⟨r, t⟩ := p
    obtain ⟨r', t'⟩ := p'
    have h1 : (1 - (t : ℝ)) • (a ⟨r, r.2.1⟩ : (EuclideanSpace ℝ (Fin 3))) = (1 - (t' : ℝ))
        • (a ⟨r', r'.2.1⟩ : (EuclideanSpace ℝ (Fin 3))) :=
      congrArg Subtype.val (a.symm.injective (Subtype.ext e))
    have h2 := congrArg norm h1
    rw [norm_smul, norm_smul, hn, hn, mul_one, mul_one,
      Real.norm_of_nonneg (sub_nonneg.2 t.2.2), Real.norm_of_nonneg (sub_nonneg.2 t'.2.2)] at h2
    obtain rfl : t = t' := Subtype.ext (by linarith)
    by_cases ht : t = 1
    · exact .inr ⟨ht, ht⟩
    · have hne : (1 - (t : ℝ)) ≠ 0 := sub_ne_zero.2 fun h' => ht (Subtype.ext h'.symm)
      exact .inl (Prod.ext (Subtype.ext (congrArg Subtype.val
        (a.injective (Subtype.ext (smul_right_injective _ hne h1))) :)) rfl)

variable [T2Space X] {κ : Type*} {P : κ → Set X} {S : Set X} {Q : S × I → X} {ι : S → S}

omit [T2Space X] in
/-- The other end is continuous. -/
theorem continuous_otherEnd (hQ : Continuous Q) (h0 : ∀ r, Q (r, 0) = r)
    (hι : ∀ r s, Q (ι r, s) = Q (r, σ s)) : Continuous ι := by
  refine continuous_induced_rng.2 ?_
  convert hQ.comp (continuous_id.prodMk continuous_const : Continuous fun r : S => (r, (1 : I)))
    using 1
  funext r
  simpa [h0] using hι r 0

/-- The other end carries a sphere onto a sphere. -/
theorem exists_otherSphere [Finite κ] (hP : ∀ k, BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3))
    (P k) S)
    (hd : Pairwise fun k l => Disjoint (P k) (P l)) (hS : S ⊆ ⋃ k, P k) (hιc : Continuous ι)
    (hinv : ∀ r, ι (ι r) = r) (k : κ) :
    ∃ l, ∀ r : S, (r : X) ∈ P k ↔ (ι r : X) ∈ P l := by
  have key : ∀ k, ∃ l, ∀ r : S, (r : X) ∈ P k → (ι r : X) ∈ P l := fun k => by
    obtain ⟨e⟩ := nonempty_homeomorph_sphere_of_rim (hP k)
    have : ConnectedSpace (sphere (0 : (EuclideanSpace ℝ (Fin 3))) 1) :=
        isConnected_iff_connectedSpace.1
      (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
    have : ConnectedSpace ↥(P k ∩ S) := e.symm.surjective.connectedSpace e.symm.continuous
    let f : ↥(P k ∩ S) → X := fun r => ι ⟨r, r.2.2⟩
    have hf : Continuous f :=
      continuous_subtype_val.comp (hιc.comp (continuous_subtype_val.subtype_mk _))
    obtain ⟨l, hl⟩ := exists_subset_of_isClosed (isConnected_range hf) (fun m => (hP m).isClosed)
      hd (range_subset_iff.2 fun x => hS (ι ⟨x, x.2.2⟩).2)
    exact ⟨l, fun r hr => hl ⟨⟨r, hr, r.2⟩, rfl⟩⟩
  obtain ⟨l, hl⟩ := key k
  obtain ⟨m, hm⟩ := key l
  obtain ⟨e⟩ := nonempty_homeomorph_sphere_of_rim (hP k)
  obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : (EuclideanSpace ℝ (Fin 3)))) (r := 1)).2
      zero_le_one
  have h1 := hm _ (hl ⟨e.symm ⟨v, hv⟩, (e.symm _).2.2⟩ (e.symm _).2.1)
  rw [hinv] at h1
  obtain rfl : m = k := by
    by_contra hne
    exact Set.disjoint_left.1 (hd hne) h1 (e.symm ⟨v, hv⟩).2.1
  exact ⟨l, fun r => ⟨hl r, fun h => hinv r ▸ hm _ h⟩⟩

section Reading

variable {k l : κ} (hkl : ∀ r : S, (r : X) ∈ P k ↔ (ι r : X) ∈ P l)

/-- The other end, as a map from one sphere to the other. -/
private abbrev otherEnd (r : ↥(P k ∩ S)) : ↥(P l ∩ S) :=
  ⟨ι ⟨r, r.2.2⟩, (hkl _).1 r.2.1, (ι ⟨r, r.2.2⟩).2⟩

variable (hd : Pairwise fun k l => Disjoint (P k) (P l)) (h0 : ∀ r, Q (r, 0) = r)
  (hinv : ∀ r, ι (ι r) = r)
  (hQeq : ∀ p p', Q p = Q p' → p' = p ∨ p' = (ι p.1, σ p.2))
  {K : ∀ m, ↥(P m ∩ S) × I → X} (hKP : ∀ m p, K m p ∈ P m)
  (hKQ : ∀ m r s p, K m (r, s) = Q p → s = 0 ∧ K m (r, s) = r)
  {c : ↥(P k ∩ S) × ℝ → X}
include hd h0 hinv hQeq hKP hKQ

omit [TopologicalSpace X] [T2Space X] in
/-- Two times read as one point are one time, or opposite times when the other end is kept. -/
private theorem eq_cases_of_reading
    (hKi : ∀ m p p', K m p = K m p' → p = p' ∨ p.2 = 1 ∧ p'.2 = 1)
    (hK' : ∀ r (s : I), c (r, -(s : ℝ)) = K k (r, s))
    (hQ' : ∀ r (s : I), c (r, (s : ℝ)) = Q (⟨r, r.2.2⟩, s))
    (hL' : ∀ r (s : I), c (r, 1 + (s : ℝ)) = K l (otherEnd hkl r, s))
    {r r' : ↥(P k ∩ S)} {t t' : ℝ} (ht : t ∈ Icc (-1 : ℝ) 2) (ht' : t' ∈ Icc (-1 : ℝ) 2)
    (hle : t ≤ t') (h : c (r, t) = c (r', t')) :
    (t' = t ∧ (r' = r ∨ t = -1 ∨ t = 2)) ∨
      (k = l ∧ t' = 1 - t ∧ (t = -1 ∨ t = 2 ∨ (r' : X) = ι ⟨r, r.2.2⟩)) := by
  have hklo : ∀ {m : κ} {x : X}, x ∈ P k → x ∈ P m → k = m := fun {m x} h h' => by
    by_contra hne
    exact Set.disjoint_left.1 (hd hne) h h'
  rcases le_or_gt t 0 with ht0 | ht0
  · obtain ⟨s, rfl⟩ : ∃ s : I, t = -(s : ℝ) :=
      ⟨⟨-t, by linarith, by linarith [ht.1]⟩, by simp⟩
    rw [hK'] at h
    rcases le_or_gt t' 0 with h0' | h0'
    · obtain ⟨s', rfl⟩ : ∃ s' : I, t' = -(s' : ℝ) :=
        ⟨⟨-t', by linarith, by linarith [ht'.1]⟩, by simp⟩
      rw [hK'] at h
      rcases hKi k _ _ h with e | ⟨rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
        exact .inl ⟨rfl, .inl rfl⟩
      · exact .inl ⟨rfl, .inr (.inl (by simp))⟩
    rcases le_or_gt t' 1 with h1' | h1'
    · obtain ⟨s', rfl⟩ : ∃ s' : I, t' = s' := ⟨⟨t', h0'.le, h1'⟩, rfl⟩
      rw [hQ'] at h
      obtain ⟨rfl, hr⟩ := hKQ _ _ _ _ h
      rw [hr, ← h0 ⟨r, r.2.2⟩] at h
      rcases hQeq _ _ h with e | e <;> obtain ⟨e₁, rfl⟩ := Prod.ext_iff.1 e
      · exact .inl ⟨by simp, .inl (Subtype.ext (congrArg Subtype.val e₁ :))⟩
      · exact .inr ⟨hklo r'.2.1 ((congrArg Subtype.val e₁ :) ▸ (hkl _).1 r.2.1), by simp,
          .inr (.inr (congrArg Subtype.val e₁ :))⟩
    · obtain ⟨s', rfl⟩ : ∃ s' : I, t' = 1 + (s' : ℝ) :=
        ⟨⟨t' - 1, by linarith, by linarith [ht'.2]⟩, by simp⟩
      rw [hL'] at h
      obtain rfl := hklo (hKP k (r, s)) (h ▸ hKP l _)
      rcases hKi k _ _ h with e | ⟨rfl, rfl⟩
      · obtain ⟨e₁, rfl⟩ := Prod.ext_iff.1 e
        refine .inr ⟨rfl, by ring, .inr (.inr ?_)⟩
        have h2 : (⟨r, r.2.2⟩ : S) = ι ⟨r', r'.2.2⟩ :=
          Subtype.ext (congrArg Subtype.val e₁ :)
        rw [h2, hinv]
      · exact .inr ⟨rfl, by norm_num, .inl (by simp)⟩
  rcases le_or_gt t 1 with ht1 | ht1
  · obtain ⟨s, rfl⟩ : ∃ s : I, t = s := ⟨⟨t, ht0.le, ht1⟩, rfl⟩
    rw [hQ'] at h
    rcases le_or_gt t' 1 with h1' | h1'
    · obtain ⟨s', rfl⟩ : ∃ s' : I, t' = s' := ⟨⟨t', ht0.le.trans hle, h1'⟩, rfl⟩
      rw [hQ'] at h
      rcases hQeq _ _ h with e | e <;> obtain ⟨e₁, rfl⟩ := Prod.ext_iff.1 e
      · exact .inl ⟨rfl, .inl (Subtype.ext (congrArg Subtype.val e₁ :))⟩
      · exact .inr ⟨hklo r'.2.1 ((congrArg Subtype.val e₁ :) ▸ (hkl _).1 r.2.1),
          by simp [unitInterval.coe_symm_eq], .inr (.inr (congrArg Subtype.val e₁ :))⟩
    · obtain ⟨s', rfl⟩ : ∃ s' : I, t' = 1 + (s' : ℝ) :=
        ⟨⟨t' - 1, by linarith, by linarith [ht'.2]⟩, by simp⟩
      rw [hL'] at h
      obtain ⟨rfl, hr⟩ := hKQ _ _ _ _ h.symm
      rw [hr, ← h0 ⟨otherEnd hkl r', (otherEnd hkl r').2.2⟩] at h
      rcases hQeq _ _ h with e | e <;> obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      · simp only at e₁ e₂
        subst e₂
        exact absurd rfl ht0.ne
      · simp only at e₁ e₂
        obtain rfl : s = 1 := by simpa using (congrArg σ e₂).symm
        refine .inl ⟨by simp, .inl (Subtype.ext ?_)⟩
        have h2 : ι ⟨r', r'.2.2⟩ = ι ⟨r, r.2.2⟩ := Subtype.ext (congrArg Subtype.val e₁ :)
        have h3 := congrArg ι h2
        rw [hinv, hinv] at h3
        exact (congrArg Subtype.val h3 :)
  · obtain ⟨s, rfl⟩ : ∃ s : I, t = 1 + (s : ℝ) :=
      ⟨⟨t - 1, by linarith, by linarith [ht.2]⟩, by simp⟩
    obtain ⟨s', rfl⟩ : ∃ s' : I, t' = 1 + (s' : ℝ) :=
      ⟨⟨t' - 1, by linarith, by linarith [ht'.2]⟩, by simp⟩
    rw [hL', hL'] at h
    rcases hKi l _ _ h with e | ⟨rfl, rfl⟩
    · obtain ⟨e₁, rfl⟩ := Prod.ext_iff.1 e
      refine .inl ⟨rfl, .inl (Subtype.ext ?_)⟩
      have h2 := congrArg ι (Subtype.ext (congrArg Subtype.val e₁ :) :
        ι ⟨r, r.2.2⟩ = ι ⟨r', r'.2.2⟩)
      rw [hinv, hinv] at h2
      exact (congrArg Subtype.val h2 :).symm
    · exact .inl ⟨rfl, .inr (.inr (by norm_num))⟩

omit [TopologicalSpace X] [T2Space X] in
/-- Two times read as one point, in either order, are one time, or opposite times when the other
end is kept. -/
private theorem eq_cases_of_reading_mem
    (hKi : ∀ m p p', K m p = K m p' → p = p' ∨ p.2 = 1 ∧ p'.2 = 1)
    (hK' : ∀ r (s : I), c (r, -(s : ℝ)) = K k (r, s))
    (hQ' : ∀ r (s : I), c (r, (s : ℝ)) = Q (⟨r, r.2.2⟩, s))
    (hL' : ∀ r (s : I), c (r, 1 + (s : ℝ)) = K l (otherEnd hkl r, s))
    {r r' : ↥(P k ∩ S)} {t t' : ℝ} (ht : t ∈ Icc (-1 : ℝ) 2) (ht' : t' ∈ Icc (-1 : ℝ) 2)
    (h : c (r, t) = c (r', t')) :
    (t' = t ∧ (r' = r ∨ t = -1 ∨ t = 2)) ∨
      (k = l ∧ t' = 1 - t ∧ (t = -1 ∨ t = 2 ∨ (r' : X) = ι ⟨r, r.2.2⟩)) := by
  rcases le_total t t' with hle | hle
  · exact eq_cases_of_reading hkl hd h0 hinv hQeq hKP hKQ hKi hK' hQ' hL' ht ht' hle h
  · rcases eq_cases_of_reading hkl hd h0 hinv hQeq hKP hKQ hKi hK' hQ' hL' ht' ht hle
      h.symm with ⟨rfl, h'⟩ | ⟨e, rfl, h'⟩
    · exact .inl ⟨rfl, h'.imp_left Eq.symm⟩
    · refine .inr ⟨e, by ring, ?_⟩
      rcases h' with rfl | rfl | h'
      · exact .inr (.inl (by norm_num))
      · exact .inl (by norm_num)
      · refine .inr (.inr ?_)
        have h2 : (⟨r, r.2.2⟩ : S) = ι ⟨r', r'.2.2⟩ := Subtype.ext h'
        rw [h2, hinv]

/-- The intervals from a sphere and the balls at both ends form an open set. -/
private theorem isOpen_range_reading [Finite κ]
    (hP : ∀ k, BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3)) (P k) S) (hS : S ⊆ ⋃ k, P k)
    (hQ : Continuous Q) (hι : ∀ r s, Q (ι r, s) = Q (r, σ s)) (hPQ : ∀ k, P k ∩ range Q ⊆ S)
    (hcover : range Q ∪ ⋃ k, P k = univ)
    (hos : Surjective (otherEnd hkl))
    (hcl : ∀ r t, t ≤ 0 → c (r, t) = K k (r, projIcc 0 1 zero_le_one (-t)))
    (hcm : ∀ r t, 0 ≤ t → t ≤ 1 → c (r, t) = Q (⟨r, r.2.2⟩, projIcc 0 1 zero_le_one t))
    (hcr : ∀ r t, 1 ≤ t → c (r, t) = K l (otherEnd hkl r, projIcc 0 1 zero_le_one (t - 1)))
    (hPk : P k ⊆ range c) (hPl : P l ⊆ range c)
    (hQk : ∀ r : S, (r : X) ∈ P k → ∀ s, Q (r, s) ∈ range c) : IsOpen (range c) := by
  let O : Set X := ⋃ m : {m // m ≠ k ∧ m ≠ l},
    P m.1 ∪ (fun p : ↥(P m.1 ∩ S) × I => Q (⟨p.1, p.1.2.2⟩, p.2)) '' univ
  have hO : IsClosed O := isClosed_iUnion_of_finite fun m => (hP m.1).isClosed.union <| by
    have : CompactSpace ↥(P m.1 ∩ S) :=
      (nonempty_homeomorph_sphere_of_rim (hP m.1)).some.symm.compactSpace
    exact (isCompact_univ.image (hQ.comp
      ((continuous_subtype_val.comp continuous_fst).subtype_mk _ |>.prodMk
        continuous_snd))).isClosed
  suffices range c = Oᶜ by rw [this]; exact hO.isOpen_compl
  refine Subset.antisymm (range_subset_iff.2 fun ⟨r, t⟩ hx => ?_) fun x hx => ?_
  · obtain ⟨⟨m, hmk, hml⟩, hm⟩ := mem_iUnion.1 hx
    change c (r, t) ∈ P m ∪ (fun p : ↥(P m ∩ S) × I => Q (⟨p.1, p.1.2.2⟩, p.2)) '' univ at hm
    have hout : ∀ x, x ∈ P k ∨ x ∈ P l → x ∉ P m := fun x hx hm =>
      hx.elim (fun h => Set.disjoint_left.1 (hd hmk) hm h)
        fun h => Set.disjoint_left.1 (hd hml) hm h
    have hout' : ∀ r : S, (r : X) ∈ P k → (r : X) ∉ P m ∧ (ι r : X) ∉ P m := fun r hr =>
      ⟨hout _ (.inl hr), hout _ (.inr ((hkl r).1 hr))⟩
    have hKm : ∀ j p, j = k ∨ j = l → K j p ∈ P m ∪
        (fun p : ↥(P m ∩ S) × I => Q (⟨p.1, p.1.2.2⟩, p.2)) '' univ → False := fun j p hj h => by
      have hjm : j ≠ m := by rintro rfl; exact hj.elim hmk hml
      rcases h with h | ⟨q, -, hq⟩
      · exact Set.disjoint_left.1 (hd hjm) (hKP j p) h
      · obtain ⟨hs, hr⟩ := hKQ j p.1 p.2 _ hq.symm
        rw [← h0 ⟨p.1, p.1.2.2⟩] at hr
        rcases hQeq _ _ (hr.symm.trans hq.symm) with e | e <;> obtain ⟨e₁, -⟩ := Prod.ext_iff.1 e
        · exact Set.disjoint_left.1 (hd hjm) p.1.2.1 ((congrArg Subtype.val e₁ :) ▸ q.1.2.1)
        · rcases hj with rfl | rfl
          · exact (hout' ⟨p.1, p.1.2.2⟩ p.1.2.1).2 ((congrArg Subtype.val e₁ :) ▸ q.1.2.1)
          · obtain ⟨r', hr'⟩ := hos p.1
            refine (hout' ⟨r', r'.2.2⟩ r'.2.1).1 ?_
            have h2 : (⟨r', r'.2.2⟩ : S) = ι ⟨p.1, p.1.2.2⟩ := by
              rw [← hr', hinv]
            rw [h2]
            exact (congrArg Subtype.val e₁ :) ▸ q.1.2.1
    rcases le_or_gt t 0 with ht | ht
    · exact hKm k _ (.inl rfl) (hcl r t ht ▸ hm)
    rcases le_or_gt t 1 with ht' | ht'
    · rw [hcm r t ht.le ht'] at hm
      rcases hm with hm | ⟨q, -, hq⟩
      · have hxS := hPQ m ⟨hm, mem_range_self _⟩
        have e := hQeq _ (⟨_, hxS⟩, 0) (h0 ⟨_, hxS⟩).symm
        rcases e with e | e <;> have e₁ := congrArg Subtype.val (congrArg Prod.fst e) <;>
          simp only at e₁ <;> rw [e₁] at hm
        exacts [(hout' ⟨r, r.2.2⟩ r.2.1).1 hm, (hout' ⟨r, r.2.2⟩ r.2.1).2 hm]
      · rcases hQeq _ _ hq.symm with e | e <;>
          have e₁ := congrArg Subtype.val (congrArg Prod.fst e) <;> simp only at e₁
        exacts [(hout' ⟨r, r.2.2⟩ r.2.1).1 (e₁ ▸ q.1.2.1),
          (hout' ⟨r, r.2.2⟩ r.2.1).2 (e₁ ▸ q.1.2.1)]
    · exact hKm l _ (.inr rfl) (hcr r t ht'.le ▸ hm)
  · by_contra hxU
    have hball : ∀ m, x ∈ P m → False := fun m hm => hx (mem_iUnion.2 ⟨⟨m,
      fun e => hxU (hPk (e ▸ hm)), fun e => hxU (hPl (e ▸ hm))⟩, .inl hm⟩)
    rcases hcover.symm.subset (mem_univ x) with ⟨⟨r, s⟩, rfl⟩ | hP'
    · obtain ⟨m, hm⟩ := mem_iUnion.1 (hS r.2)
      refine hx (mem_iUnion.2 ⟨⟨m, fun e => hxU (hQk r (e ▸ hm) s), fun e => hxU ?_⟩,
        .inr ⟨(⟨r, hm, r.2⟩, s), trivial, rfl⟩⟩)
      have := hQk (ι r) ((hkl _).2 (by rw [hinv]; exact e ▸ hm)) (σ s)
      rwa [hι, unitInterval.symm_symm] at this
    · obtain ⟨m, hm⟩ := mem_iUnion.1 hP'
      exact hball m hm

end Reading

omit [TopologicalSpace X] [T2Space X] in
/-- When the other end keeps the sphere, it reverses the reading. -/
private theorem reading_flip {k : κ} (hkk : ∀ r : S, (r : X) ∈ P k ↔ (ι r : X) ∈ P k)
    (hinv : ∀ r, ι (ι r) = r) (hι : ∀ r s, Q (ι r, s) = Q (r, σ s))
    {K : ∀ m, ↥(P m ∩ S) × I → X} {c : ↥(P k ∩ S) × ℝ → X}
    (hcl : ∀ r t, t ≤ 0 → c (r, t) = K k (r, projIcc 0 1 zero_le_one (-t)))
    (hcm : ∀ r t, 0 ≤ t → t ≤ 1 → c (r, t) = Q (⟨r, r.2.2⟩, projIcc 0 1 zero_le_one t))
    (hcr : ∀ r t, 1 ≤ t → c (r, t) = K k (otherEnd hkk r, projIcc 0 1 zero_le_one (t - 1)))
    {r r' : ↥(P k ∩ S)} (hr : (r' : X) = ι ⟨r, r.2.2⟩) (t : ℝ) : c (r', 1 - t) = c (r, t) := by
  have h1 : otherEnd hkk r = r' := Subtype.ext hr.symm
  have h2 : otherEnd hkk r' = r := by
    refine Subtype.ext ?_
    show (ι ⟨r', r'.2.2⟩ : X) = r
    rw [show (⟨r', r'.2.2⟩ : S) = ι ⟨r, r.2.2⟩ from Subtype.ext hr, hinv]
  rcases le_total t 0 with ht | ht
  · rw [hcl r t ht, hcr r' (1 - t) (by linarith), h2]
    ring_nf
  rcases le_total t 1 with ht' | ht'
  · rw [hcm r t ht ht', hcm r' (1 - t) (by linarith) (by linarith),
      show (⟨r', r'.2.2⟩ : S) = ι ⟨r, r.2.2⟩ from Subtype.ext hr, hι]
    congr 2
    refine Subtype.ext ?_
    rw [unitInterval.coe_symm_eq,
      show projIcc 0 1 zero_le_one (1 - t) = ⟨1 - t, by linarith, by linarith⟩ from
        projIcc_of_mem _ _, show projIcc 0 1 zero_le_one t = ⟨t, ht, ht'⟩ from projIcc_of_mem _ _]
    ring
  · rw [hcr r t ht', hcl r' (1 - t) (by linarith), h1, neg_sub]

omit [T2Space X] [TopologicalSpace X] in
/-- A point of a ball which is on an interval is the bottom of its cone. -/
private theorem eq_zero_of_cone_eq {A : Set X} {K : ↥(A ∩ S) × I → X} (hKr : range K = A)
    (hK0 : ∀ r, K (r, 0) = r) (hKi : ∀ p p', K p = K p' → p = p' ∨ p.2 = 1 ∧ p'.2 = 1)
    (hAQ : A ∩ range Q ⊆ S) {r : ↥(A ∩ S)} {s : I} {p : S × I} (h : K (r, s) = Q p) :
    s = 0 ∧ K (r, s) = r := by
  have hA : K (r, s) ∈ A := hKr.subset (mem_range_self _)
  have hx : K (r, s) ∈ A ∩ S := ⟨hA, hAQ ⟨hA, p, h.symm⟩⟩
  rcases hKi (⟨_, hx⟩, 0) (r, s) (hK0 _) with e | ⟨e, -⟩
  · exact ⟨(congrArg Prod.snd e).symm, congrArg Subtype.val (congrArg Prod.fst e)⟩
  · exact absurd e zero_ne_one

/-- A space made of balls and of intervals with both ends on their spheres: the ball at a sphere,
the intervals from it and the ball at their other ends, read along the time. -/
theorem exists_fibredReading [Finite κ] (hP : ∀ k, BallCut.IsBallPair (EuclideanSpace ℝ (Fin 3))
    (P k) S)
    (hd : Pairwise fun k l => Disjoint (P k) (P l)) (hS : S ⊆ ⋃ k, P k) (hQ : Continuous Q)
    (h0 : ∀ r, Q (r, 0) = r) (hinv : ∀ r, ι (ι r) = r) (hι : ∀ r s, Q (ι r, s) = Q (r, σ s))
    (hQeq : ∀ p p', Q p = Q p' → p' = p ∨ p' = (ι p.1, σ p.2))
    (hPQ : ∀ k, P k ∩ range Q ⊆ S) (hcover : range Q ∪ ⋃ k, P k = univ) {k l : κ}
    (hkl : ∀ r : S, (r : X) ∈ P k ↔ (ι r : X) ∈ P l) :
    ∃ c : ↥(P k ∩ S) × ℝ → X, Continuous c ∧ IsClopen (range c) ∧ P k ⊆ range c ∧
      (∀ r : S, (r : X) ∈ P k → ∀ s, Q (r, s) ∈ range c) ∧ (∀ r, c (r, 0) = r) ∧
      (∀ r r' t, t ≤ -1 → c (r, t) = c (r', -1)) ∧ (∀ r r' t, 2 ≤ t → c (r, t) = c (r', 2)) ∧
      (∀ r r' t t', t ∈ Icc (-1 : ℝ) 2 → t' ∈ Icc (-1 : ℝ) 2 → c (r, t) = c (r', t') →
        (t' = t ∧ (r' = r ∨ t = -1 ∨ t = 2)) ∨
          (k = l ∧ t' = 1 - t ∧ (t = -1 ∨ t = 2 ∨ (r' : X) = ι ⟨r, r.2.2⟩))) ∧
      (k = l → ∀ r r' : ↥(P k ∩ S), (r' : X) = ι ⟨r, r.2.2⟩ → ∀ t, c (r', 1 - t) = c (r, t)) := by
  classical
  choose K hK hKr hK0 hK1 hKi using fun k => isConeOn_of_isBallPair (hP k)
  have hιc := continuous_otherEnd hQ h0 hι
  let o : ↥(P k ∩ S) → ↥(P l ∩ S) := otherEnd hkl
  have ho : Continuous o := (continuous_subtype_val.comp
    (hιc.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
  have hos : Surjective o := fun r' => ⟨⟨ι ⟨r', r'.2.2⟩, (hkl _).2 (by rw [hinv]; exact r'.2.1),
    (ι ⟨r', r'.2.2⟩).2⟩, Subtype.ext (by simp [o, hinv])⟩
  let pj : ℝ → I := projIcc 0 1 zero_le_one
  let c : ↥(P k ∩ S) × ℝ → X := fun p =>
    if p.2 ≤ 0 then K k (p.1, pj (-p.2))
    else if p.2 ≤ 1 then Q (⟨p.1, p.1.2.2⟩, pj p.2) else K l (o p.1, pj (p.2 - 1))
  have hpj0 : pj 0 = 0 := projIcc_left _
  have hpj1 : pj 1 = 1 := projIcc_right _
  have hQ1 : ∀ r, Q (r, 1) = ι r := fun r => by simpa [h0] using (hι r 0).symm
  have hcl : ∀ r t, t ≤ 0 → c (r, t) = K k (r, pj (-t)) := fun r t ht => if_pos ht
  have hcm : ∀ r t, 0 ≤ t → t ≤ 1 → c (r, t) = Q (⟨r, r.2.2⟩, pj t) := fun r t ht ht' => by
    by_cases h : t ≤ 0
    · obtain rfl := le_antisymm h ht
      rw [hcl _ _ le_rfl, neg_zero, hpj0, hK0, h0]
    · simp [c, h, ht']
  have hcr : ∀ r t, 1 ≤ t → c (r, t) = K l (o r, pj (t - 1)) := fun r t ht => by
    by_cases h : t ≤ 1
    · obtain rfl := le_antisymm h ht
      rw [hcm _ _ zero_le_one le_rfl, sub_self, hpj0, hpj1, hK0, hQ1]
    · simp [c, h, not_le.2 (lt_of_lt_of_le one_pos ht)]
  have hc : Continuous c := by
    refine Continuous.if_le ?_ ?_ continuous_snd continuous_const fun p hp => ?_
    · exact (hK k).comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd.neg))
    · refine Continuous.if_le ?_ ?_ continuous_snd continuous_const fun p hp => ?_
      · exact hQ.comp (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
          (continuous_projIcc.comp continuous_snd))
      · exact (hK l).comp ((ho.comp continuous_fst).prodMk
          (continuous_projIcc.comp (continuous_snd.sub continuous_const)))
      · show Q (_, pj p.2) = K l (_, pj (p.2 - 1))
        rw [hp, sub_self, hpj0, hpj1, hK0, hQ1]
    · show K k (p.1, pj (-p.2)) = if p.2 ≤ 1 then _ else _
      rw [hp, neg_zero, hpj0, hK0, if_pos zero_le_one]
      exact (h0 ⟨p.1, p.1.2.2⟩).symm
  have hpjI : ∀ s : I, pj s = s := fun s => projIcc_val _ s
  have hK' : ∀ r (s : I), c (r, -(s : ℝ)) = K k (r, s) := fun r s => by
    rw [hcl _ _ (neg_nonpos.2 s.2.1), neg_neg, hpjI]
  have hQ' : ∀ r (s : I), c (r, (s : ℝ)) = Q (⟨r, r.2.2⟩, s) := fun r s => by
    rw [hcm _ _ s.2.1 s.2.2, hpjI]
  have hL' : ∀ r (s : I), c (r, 1 + (s : ℝ)) = K l (o r, s) := fun r s => by
    rw [hcr _ _ (le_add_of_nonneg_right s.2.1), add_sub_cancel_left, hpjI]
  have hKP : ∀ m p, K m p ∈ P m := fun m p => (hKr m).subset (mem_range_self p)
  have hKQ := fun m r s p => eq_zero_of_cone_eq (hKr m) (hK0 m) (hKi m) (hPQ m)
    (r := r) (s := s) (p := p)
  have hUc : IsCompact (c '' (univ ×ˢ Icc (-1) 2)) := by
    have : CompactSpace ↥(P k ∩ S) :=
      (nonempty_homeomorph_sphere_of_rim (hP k)).some.symm.compactSpace
    exact (isCompact_univ.prod isCompact_Icc).image hc
  have hlo : ∀ r r' t, t ≤ -1 → c (r, t) = c (r', -1) := fun r r' t ht => by
    rw [hcl r t (by linarith), hcl r' (-1) (by norm_num), neg_neg, hpj1,
      show pj (-t) = 1 from projIcc_of_right_le _ (by linarith)]
    exact hK1 k r r'
  have hhi : ∀ r r' t, 2 ≤ t → c (r, t) = c (r', 2) := fun r r' t ht => by
    rw [hcr r t (by linarith), hcr r' 2 (by norm_num), show pj (2 - 1) = 1 by norm_num [hpj1],
      show pj (t - 1) = 1 from projIcc_of_right_le _ (by linarith)]
    exact hK1 l _ _
  have hrng : range c = c '' (univ ×ˢ Icc (-1) 2) := by
    refine Subset.antisymm (range_subset_iff.2 fun ⟨r, t⟩ => ?_) (image_subset_range _ _)
    rcases lt_or_ge t (-1) with h | h
    · exact ⟨(r, -1), ⟨trivial, le_rfl, by norm_num⟩, (hlo r r t h.le).symm⟩
    rcases le_or_gt t 2 with h' | h'
    · exact ⟨(r, t), ⟨trivial, h, h'⟩, rfl⟩
    · exact ⟨(r, 2), ⟨trivial, by norm_num, le_rfl⟩, (hhi r r t h'.le).symm⟩
  have hPk : P k ⊆ range c := fun x hx => by
    obtain ⟨⟨r, s⟩, rfl⟩ := (hKr k).symm.subset hx
    exact ⟨_, hK' r s⟩
  have hPl : P l ⊆ range c := fun x hx => by
    obtain ⟨⟨r', s⟩, rfl⟩ := (hKr l).symm.subset hx
    obtain ⟨r, rfl⟩ := hos r'
    exact ⟨_, hL' r s⟩
  have hQk : ∀ r : S, (r : X) ∈ P k → ∀ s, Q (r, s) ∈ range c := fun r hr s =>
    ⟨_, hQ' ⟨r, hr, r.2⟩ s⟩
  refine ⟨c, hc, ⟨hrng ▸ hUc.isClosed, ?_⟩, hPk, hQk,
    fun r => by rw [hcl _ _ le_rfl, neg_zero, hpj0, hK0], hlo, hhi, ?_, ?_⟩
  · exact isOpen_range_reading hkl hd h0 hinv hQeq hKP hKQ hP hS hQ hι hPQ hcover hos hcl hcm hcr
      hPk hPl hQk
  · exact fun r r' t t' ht ht' h =>
      eq_cases_of_reading_mem hkl hd h0 hinv hQeq hKP hKQ hKi hK' hQ' hL' ht ht' h
  · rintro rfl r r' hr t
    exact reading_flip hkl hinv hι hcl hcm hcr hr t

end NormalSurfaces
