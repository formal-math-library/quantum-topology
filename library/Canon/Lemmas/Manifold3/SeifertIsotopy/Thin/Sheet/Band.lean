/-
Arcs of one level of the band with ends at shared points of the knot form a chain of sheets.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Sheet.Chain
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Sheet.Corner
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Transition.Component

/-!
# Chains of arcs of the band

Finitely many arcs of one level of the band cutting off stretches of the knot with disjoint
interiors, from different sheets where they meet on the knot, are a chain of sheets for a flow
which raises the height and has suitable velocities at the ends.

## Main definitions

* `Manifold3.SeifertIsotopy.Thin.IsArcChain`

## Main results

* `Manifold3.SeifertIsotopy.Thin.IsArcChain.exists_isSheetChain`
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {ι : Type*} {h : M → ℝ} {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M} {t u₀ : ℝ} {A B e μ : ι → ℝ}
  {w : ι → ℝ → ℝ × ℝ}

/-- Arcs of the level `t` of the band from the knot at `A i` to the knot at `B i`, from different
sheets at shared ends, through regular points of the height. -/
structure IsArcChain (h : M → ℝ) (γ : ℝ → M) (α : ℕ) (a : ℝ × ℝ → M) (t u₀ : ℝ) (A B e μ : ι → ℝ)
    (w : ι → ℝ → ℝ × ℝ) : Prop where
  edge : ∀ i (u : ℝ), a (e i, (α : ℝ)⁻¹ * u + μ i) = γ u
  arc : ∀ i, IsBandArc (h ∘ a) t (w i)
  left : ∀ i, w i (-1) = (e i, (α : ℝ)⁻¹ * A i + μ i)
  right : ∀ i, w i 1 = (e i, (α : ℝ)⁻¹ * B i + μ i)
  lt : ∀ i, A i < B i
  window : ∀ i, u₀ ≤ A i ∧ B i ≤ u₀ + 1
  order : ∀ i j, i ≠ j → B i ≤ A j ∨ B j ≤ A i
  apart : ∀ i j, i ≠ j → ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ y' ∈ Ioo (-1 : ℝ) 1, ∀ k : ℤ,
    w i y ≠ w j y' + (0, (k : ℝ))
  distinct : ∀ i j, (∃ k : ℤ, B i = A j + k) → ∀ n : ℤ, w j (-1) ≠ w i 1 + (0, (n : ℝ))
  slope : ∀ i, deriv (h ∘ γ) (A i) ≠ 0 ∧ deriv (h ∘ γ) (B i) ≠ 0
  regular : ∀ i, ∀ y ∈ Icc (-1 : ℝ) 1, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (a (w i y)) ≠ 0

/-- The derivative of the height along a curve is the differential on its velocity. -/
theorem mfderiv_curveVelocity (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {c : ℝ → M} {s : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c s) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (c s) (curveVelocity c s) = deriv (h ∘ c) s := by
  have h2 := (hh.mdifferentiableAt (by simp)).hasMFDerivAt.comp s hc.hasMFDerivAt
  rw [hasMFDerivAt_iff_hasFDerivAt] at h2
  set L : ℝ →L[ℝ] ℝ := (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (c s)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c s)
  have h3 : HasFDerivAt (h ∘ c) L s := h2
  exact h3.hasDerivAt.deriv.symm

/-- The differential of the height on the band. -/
theorem mfderiv_sheetDifferential (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (ha : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ a) (z v : ℝ × ℝ) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (a z) (sheetDifferential a z v) = fderiv ℝ (h ∘ a) z v := by
  rw [← mfderiv_eq_fderiv]
  exact (mfderiv_comp_apply z (hh.mdifferentiableAt (by simp)) (ha.mdifferentiableAt (by simp))
    v).symm

variable (C : IsArcChain h γ α a t u₀ A B e μ w)
include C

/-- The segment of each arc is on an edge. -/
theorem IsArcChain.abs_edge (i : ι) : |e i| = 1 := by
  simpa [C.left i] using (C.arc i).start

/-- Arcs which begin, or end, at one point of the knot are one. -/
theorem IsArcChain.eq_of_end {i j : ι} {k : ℤ} (h : A i = A j + k ∨ B i = B j + k) : i = j := by
  by_contra hne
  have := C.lt i
  have := C.lt j
  have := C.window i
  have := C.window j
  rcases h with h | h
  · have h' := eq_of_eq_add_int h (by linarith) (by linarith)
    rcases C.order i j hne with h1 | h1 <;> linarith
  · have h' := eq_of_eq_add_int h (by linarith) (by linarith)
    rcases C.order i j hne with h1 | h1 <;> linarith

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [Finite ι]

/-- **Arcs of one level form a chain of sheets.** -/
theorem IsArcChain.exists_isSheetChain (Bd : IsBandMap γ α a)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) :
    ∃ Θ V δ, IsSheetChain h γ t Θ V δ u₀ A B fun i => arcSheet a (α : ℝ)⁻¹ (w i) := by
  classical
  set lam := (α : ℝ)⁻¹
  have hlam : 0 < lam := inv_pos.2 (Nat.cast_pos.2 (by have := Bd.two_le; omega))
  set S : ι → ℝ × ℝ → M := fun i => arcSheet a lam (w i)
  have hS0 : ∀ i y, S i (y, 0) = a (w i y) := fun i y => by simp [S, arcSheet, Prod.mk_zero_zero]
  have hw := fun i => (C.arc i).smooth
  have hg : ContDiff ℝ ∞ (h ∘ a) := (hh.comp Bd.smooth).contDiff
  have hd₀ : ∀ i y (v : ℝ × ℝ), sheetDifferential (S i) (y, 0) v =
      sheetDifferential a (w i y) (v.1 • deriv (w i) y + (0, lam * v.2)) := fun i y v => by
    rw [sheetDifferential_arcSheet Bd.smooth lam (hw i)]
    simp [Prod.mk_zero_zero]
  have hvert : ∀ i y, sheetDifferential (S i) (y, 0) (0, 1) =
      lam • sheetDifferential a (w i y) (0, 1) := fun i y => by
    rw [hd₀, ← map_smul]
    simp
  have hhor : ∀ i y, sheetDifferential (S i) (y, 0) (1, 0) =
      sheetDifferential a (w i y) (deriv (w i) y) := fun i y => by
    rw [hd₀]
    simp [Prod.mk_zero_zero]
  have hne : ∀ i, ∀ y ∈ Icc (-1 : ℝ) 1, sheetDifferential (S i) (y, 0) (1, 0) ≠ 0 := by
    intro i y hy h0
    rw [hhor] at h0
    refine (C.arc i).velocity y hy (Bd.immersed _ ((C.arc i).abs_fst_le hy) ?_)
    exact h0.trans (map_zero _).symm
  have htan : ∀ i, ∀ y ∈ Icc (-1 : ℝ) 1,
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (a (w i y)) (sheetDifferential (S i) (y, 0) (1, 0)) = (0 : ℝ) :=
    fun i y hy => by
      rw [hhor, mfderiv_sheetDifferential hh Bd.smooth]
      exact (C.arc i).fderiv_deriv_eq_zero hg hy
  have hvelL : ∀ i, sheetDifferential (S i) (-1, 0) (0, 1) = curveVelocity γ (A i) := fun i => by
    rw [hvert, C.left]
    exact Bd.smul_sheetDifferential_edge (C.edge i) (A i)
  have hvelR : ∀ i, sheetDifferential (S i) (1, 0) (0, 1) = curveVelocity γ (B i) := fun i => by
    rw [hvert, C.right]
    exact Bd.smul_sheetDifferential_edge (C.edge i) (B i)
  have hptL : ∀ i, a (w i (-1)) = γ (A i) := fun i => by rw [C.left]; exact C.edge i _
  have hptR : ∀ i, a (w i 1) = γ (B i) := fun i => by rw [C.right]; exact C.edge i _
  have hrise : ∀ s, deriv (h ∘ γ) s ≠ 0 →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (γ s) (curveVelocity γ s) ≠ (0 : ℝ) := fun s hs => by
    rw [mfderiv_curveVelocity hh (Bd.knot_smooth.mdifferentiableAt (by simp))]
    exact hs
  have hsgnL : ∀ i, e i * (deriv (w i) (-1)).1 < 0 := fun i => by
    have h1 := (C.arc i).start_mul_deriv_neg hg (fun h0 => ?_)
    · rwa [C.left] at h1
    refine (C.slope i).1 ?_
    rw [← mfderiv_curveVelocity hh (Bd.knot_smooth.mdifferentiableAt (by simp)), ← hvelL i,
      hvert, ← map_smul, ← hptL i, mfderiv_sheetDifferential hh Bd.smooth, map_smul, h0,
      smul_zero]
  have hsgnR : ∀ i, e i * (-deriv (w i) 1).1 < 0 := fun i => by
    have h1 := (C.arc i).reverse.start_mul_deriv_neg hg (fun h0 => ?_)
    · simp only [neg_neg, C.right] at h1
      rwa [deriv_comp_neg (f := w i) (x := (-1 : ℝ)), neg_neg] at h1
    refine (C.slope i).2 ?_
    simp only [neg_neg] at h0
    rw [← mfderiv_curveVelocity hh (Bd.knot_smooth.mdifferentiableAt (by simp)), ← hvelR i,
      hvert, ← map_smul, ← hptR i, mfderiv_sheetDifferential hh Bd.smooth, map_smul, h0,
      smul_zero]
  -- a good velocity at each end
  set Good : M → EuclideanSpace ℝ (Fin 3) → Prop := fun x X =>
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x X = (1 : ℝ) ∧
    (∀ i, x = γ (A i) → LinearIndependent ℝ ![sheetDifferential (S i) (-1, 0) (1, 0),
      sheetDifferential (S i) (-1, 0) (0, 1), X]) ∧
    (∀ i, x = γ (B i) → LinearIndependent ℝ ![sheetDifferential (S i) (1, 0) (1, 0),
      sheetDifferential (S i) (1, 0) (0, 1), X]) ∧
    ∀ i j, (∃ k : ℤ, B i = A j + k) → x = γ (B i) → ∃ P θ R : ℝ,
      sheetDifferential (S j) (-1, 0) (1, 0) = sheetDifferential (S i) (1, 0) (-P, θ) + R • X ∧
        (0 < θ ∨ θ = 0 ∧ P < 0)
  have hneg : ∀ {d u X : EuclideanSpace ℝ (Fin 3)},
      LinearIndependent ℝ ![-d, u, X] → LinearIndependent ℝ ![d, u, X] := by
    intro d u X hli
    refine Fintype.linearIndependent_iff.2 fun g hg l => ?_
    have := Fintype.linearIndependent_iff.1 hli ![-g 0, g 1, g 2]
      (by simpa [Fin.sum_univ_three] using hg)
    fin_cases l
    · exact neg_eq_zero.1 (this 0)
    · exact this 1
    · exact this 2
  have huniqA : ∀ {i j}, γ (A i) = γ (A j) → i = j := fun {i j} h => by
    obtain ⟨k, hk⟩ := Bd.knot_injective _ _ h
    exact (C.eq_of_end (Or.inl hk : A j = A i + k ∨ B j = B i + k)).symm
  have huniqB : ∀ {i j}, γ (B i) = γ (B j) → i = j := fun {i j} h => by
    obtain ⟨k, hk⟩ := Bd.knot_injective _ _ h
    exact (C.eq_of_end (Or.inr hk : A j = A i + k ∨ B j = B i + k)).symm
  have hgood : ∀ x ∈ range (γ ∘ A) ∪ range (γ ∘ B), ∃ X, Good x X := by
    intro x hx
    by_cases hA : ∃ j, x = γ (A j)
    · obtain ⟨j, rfl⟩ := hA
      set D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (γ (A j))
      set u := curveVelocity γ (A j)
      set d₂ := sheetDifferential (S j) (-1, 0) (1, 0)
      have hD₂ : D d₂ = 0 := by
        have := htan j (-1) (by simp)
        rw [hptL] at this
        exact this
      by_cases hB : ∃ i, γ (A j) = γ (B i)
      · obtain ⟨i, hi⟩ := hB
        obtain ⟨k, hk⟩ := Bd.knot_injective _ _ hi
        set d₁ := -sheetDifferential (S i) (1, 0) (1, 0)
        have hμ' : ∀ r, a (e i, lam * r + (μ i + lam * k)) = γ r := fun r => by
          rw [show lam * r + (μ i + lam * k) = lam * (r + k) + μ i by ring, C.edge]
          simpa using (Bd.knot_period.int_mul k) r
        have hpt : w i 1 = (e i, lam * A j + (μ i + lam * k)) := by
          rw [C.right, hk]
          simp only [lam]
          ring_nf
        have hu : sheetDifferential (S i) (1, 0) (0, 1) = u := by
          rw [hvert, hpt]
          exact Bd.smul_sheetDifferential_edge hμ' (A j)
        have hD₁ : D d₁ = 0 := by
          have := htan i 1 (by simp)
          rw [hptR, ← hi] at this
          show D (-_) = 0
          rw [map_neg, neg_eq_zero]
          exact this
        obtain ⟨X, hX⟩ := exists_corner_velocity (D := D) (u := u) (hrise _ (C.slope j).1) hD₁ hD₂
          (neg_ne_zero.2 (hne i 1 (by simp))) (hne j (-1) (by simp)) fun P hP => by
          have := Bd.sheet_directions_ne hlam.ne' (C.abs_edge i) (C.abs_edge j) hμ' (C.edge j)
            (fun n hn => C.distinct i j ⟨k, hk⟩ n (by rw [C.left, hn, hpt]))
            (hsgnR i) (hsgnL j) hP
          show sheetDifferential (S j) (-1, 0) (1, 0) ≠ P • -sheetDifferential (S i) (1, 0) (1, 0)
          rwa [← hpt, ← C.left, map_neg, ← hhor, ← hhor] at this
        refine ⟨X, hX.speed, fun j' hj => ?_, fun i' hi' => ?_, fun i' j' hk' hi' => ?_⟩
        · obtain rfl := huniqA hj
          rw [hvelL]
          exact hX.indep_snd
        · obtain rfl := huniqB (hi.symm.trans hi')
          rw [hu]
          exact hneg hX.indep_fst
        · obtain rfl := huniqB (hi.symm.trans hi')
          obtain ⟨k', hk'⟩ := hk'
          obtain rfl : j = j' := huniqA (hi'.trans (by
            rw [hk']
            simpa using (Bd.knot_period.int_mul k') (A j')))
          obtain ⟨P, θ, R, hd, hs⟩ := hX.turn
          refine ⟨P, θ, R, hd.trans ?_, hs⟩
          rw [show ((-P, θ) : ℝ × ℝ) = (-P) • ((1, 0) : ℝ × ℝ) + θ • ((0, 1) : ℝ × ℝ) by simp,
            map_add, map_smul, map_smul, hu, neg_smul, smul_neg]
      · obtain ⟨X, hX⟩ := exists_corner_velocity (D := D) (u := u) (hrise _ (C.slope j).1)
          (d₁ := -d₂) (by rw [map_neg, hD₂, neg_zero]) hD₂ (neg_ne_zero.2 (hne j (-1) (by simp)))
          (hne j (-1) (by simp)) fun P hP h0 => by
          have h1 : (1 + P) • d₂ = 0 := by
            rw [add_smul, one_smul]
            nth_rewrite 1 [h0]
            simp
          exact hne j (-1) (by simp) ((smul_eq_zero.1 h1).resolve_left (by linarith))
        refine ⟨X, hX.speed, fun j' hj => ?_, fun i hi => absurd ⟨i, hi⟩ hB,
          fun i j' _ hi => absurd ⟨i, hi⟩ hB⟩
        obtain rfl := huniqA hj
        rw [hvelL]
        exact hX.indep_snd
    · obtain ⟨i, rfl⟩ : ∃ i, x = γ (B i) := by
        rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · exact absurd ⟨i, rfl⟩ hA
        · exact ⟨i, rfl⟩
      set d := sheetDifferential (S i) (1, 0) (1, 0)
      have hD : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (γ (B i)) d = (0 : ℝ) := by
        have := htan i 1 (by simp)
        rwa [hptR] at this
      set D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (γ (B i))
      have hD' : D d = 0 := hD
      obtain ⟨X, hX⟩ := exists_corner_velocity (D := D) (u := curveVelocity γ (B i))
        (hrise _ (C.slope i).2) (d₁ := -d) (d₂ := d) (by rw [map_neg, hD', neg_zero]) hD'
        (neg_ne_zero.2 (hne i 1 (by simp))) (hne i 1 (by simp)) fun P hP h0 => by
        have h1 : (1 + P) • d = 0 := by
          rw [add_smul, one_smul]
          nth_rewrite 1 [h0]
          simp
        exact hne i 1 (by simp) ((smul_eq_zero.1 h1).resolve_left (by linarith))
      refine ⟨X, hX.speed, fun j hj => absurd ⟨j, hj⟩ hA, fun i' hi' => ?_,
        fun i' j hk _ => ?_⟩
      · obtain rfl := huniqB hi'
        rw [hvelR]
        exact hX.indep_snd
      · obtain ⟨k, hk⟩ := hk
        rename_i hi'
        exact absurd ⟨j, hi'.trans (by rw [hk]; simpa using (Bd.knot_period.int_mul k) (A j))⟩ hA
  have hfin : (range (γ ∘ A) ∪ range (γ ∘ B)).Finite := (finite_range _).union (finite_range _)
  choose X hX using hgood
  set v : M → EuclideanSpace ℝ (Fin 3) := fun x =>
    if hx : x ∈ range (γ ∘ A) ∪ range (γ ∘ B) then X x hx else 0
  have hv : ∀ x ∈ range (γ ∘ A) ∪ range (γ ∘ B), Good x (v x) := fun x hx => by
    simp only [v, dif_pos hx]
    exact hX x hx
  set K : Set M := ⋃ i, (fun y => a (w i y)) '' Icc (-1) 1
  have hK : IsCompact K := isCompact_iUnion fun i =>
    isCompact_Icc.image (Bd.smooth.continuous.comp (hw i).continuous)
  obtain ⟨Θ, V, δ, F, hKV, hvel⟩ := exists_flow_velocity hh hK (fun x hx => by
    obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hx
    exact C.regular i y hy) hfin.toFinset v (fun p hp => (hv p (hfin.mem_toFinset.1 hp)).1)
  have hmemA : ∀ i, γ (A i) ∈ range (γ ∘ A) ∪ range (γ ∘ B) := fun i => Or.inl ⟨i, rfl⟩
  have hmemB : ∀ i, γ (B i) ∈ range (γ ∘ A) ∪ range (γ ∘ B) := fun i => Or.inr ⟨i, rfl⟩
  refine ⟨Θ, V, δ, ⟨Bd.knot_period, Bd.knot_injective, fun i => ?_, C.window, C.order,
    fun i j hij y hy y' hy' he => ?_, F,
    fun i y hy => hKV (mem_iUnion.2 ⟨i, y, hy, (hS0 i y).symm⟩),
    fun i y hy => ?_, fun i j hk => ?_⟩⟩
  · refine ⟨C.lt i, contMDiff_arcSheet Bd.smooth lam (hw i), fun τ => ?_, fun τ => ?_,
      fun y hy => ?_, fun y hy v => ?_, fun y hy y' hy' he => ?_, hne i⟩
    · show a (w i (-1) + (0, lam * τ)) = _
      rw [C.left, Prod.mk_add_mk, add_zero, ← C.edge i]
      simp only [lam]
      ring_nf
    · show a (w i 1 + (0, lam * τ)) = _
      rw [C.right, Prod.mk_add_mk, add_zero, ← C.edge i]
      simp only [lam]
      ring_nf
    · show h (S i (y, 0)) = t
      rw [hS0]
      exact (C.arc i).level y hy
    · show S i (y, 0) ≠ γ v
      rw [hS0]
      exact fun he => Bd.interior_off _ ((C.arc i).inside y hy) ⟨v, he.symm⟩
    · change S i (y, 0) = S i (y', 0) at he
      rw [hS0, hS0] at he
      obtain ⟨k, hk⟩ :=
        Bd.interior_injective _ _ ((C.arc i).inside y hy) ((C.arc i).inside y' hy') he
      exact ((C.arc i).injOn y' (Ioo_subset_Icc_self hy') y (Ioo_subset_Icc_self hy) k hk).1.symm
  · change S i (y, 0) = S j (y', 0) at he
    rw [hS0, hS0] at he
    obtain ⟨k, hk⟩ :=
      Bd.interior_injective _ _ ((C.arc i).inside y hy) ((C.arc j).inside y' hy') he
    exact C.apart j i hij.symm y' hy' y hy k hk
  · rcases hy with rfl | rfl
    · show LinearIndependent ℝ ![sheetDifferential (S i) (-1, 0) (1, 0),
        sheetDifferential (S i) (-1, 0) (0, 1), curveVelocity (fun s => Θ s (S i (-1, 0))) 0]
      rw [hS0, hptL, hvel _ (hfin.mem_toFinset.2 (hmemA i))]
      exact (hv _ (hmemA i)).2.1 i rfl
    · show LinearIndependent ℝ ![sheetDifferential (S i) (1, 0) (1, 0),
        sheetDifferential (S i) (1, 0) (0, 1), curveVelocity (fun s => Θ s (S i (1, 0))) 0]
      rw [hS0, hptR, hvel _ (hfin.mem_toFinset.2 (hmemB i))]
      exact (hv _ (hmemB i)).2.2.1 i rfl
  · show ∃ P θ R : ℝ, sheetDifferential (S j) (-1, 0) (1, 0) =
      sheetDifferential (S i) (1, 0) (-P, θ) + R • curveVelocity (fun s => Θ s (S i (1, 0))) 0 ∧
        (0 < θ ∨ θ = 0 ∧ P < 0)
    rw [hS0, hptR, hvel _ (hfin.mem_toFinset.2 (hmemB i))]
    exact (hv _ (hmemB i)).2.2.2 i j hk rfl

end Manifold3.SeifertIsotopy.Thin
