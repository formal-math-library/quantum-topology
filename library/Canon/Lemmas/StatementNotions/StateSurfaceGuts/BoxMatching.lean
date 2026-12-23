/-
The crossing boxes of a plane diagram are unique up to a homeomorphism of the plane.
-/
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.FloerTheory.BorderedSides.CrossGerm
import Canon.Lemmas.StatementNotions.StateSurfaceGuts.PlaneBox
import Canon.Lemmas.Topology.ProductEnd

/-!
# Uniqueness of the crossing boxes

Two families of disjoint crossing boxes of one plane diagram differ by a homeomorphism of the plane
that keeps the diagram.  The over- and undercrossing branches are seen in the heights of the link,
so both boxes about a crossing have the same axes, and by the orientation they agree near the
crossing up to a half turn.  Each box is pressed into such a neighbourhood of its crossing.

## Main result

* `StatementNotions.StateSurfaceGuts.exists_homeomorph_crossingBox`
-/

open Set Metric Topology Filter Diagram Diagram.PlaneDiagram
open scoped Manifold

namespace StatementNotions.StateSurfaceGuts

variable {n : ℕ} {D : PlaneDiagram n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}

private theorem zero_mem : (0 : ℝ × ℝ) ∈ square := by simp [square, Prod.le_def]

private theorem square_mem_nhds : square ∈ 𝓝 (0 : ℝ × ℝ) :=
  prod_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num))
    (Icc_mem_nhds (by norm_num) (by norm_num))

private theorem vertProj_lift (q : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : vertProj (lift q z) = q := by
  ext i
  fin_cases i <;> simp [vertProj, lift]

private theorem lift_two (q : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : lift q z 2 = z := by
  simp [lift]

/-- Over an axis of a crossing box the link has one height, except at the crossing. -/
private theorem height_eq {x : EuclideanSpace ℝ (Fin 2)} {a b : ℝ → ℝ}
    (hφ : IsCrossingBox L.carrier x φ a b) {i : Fin n} {t : ℝ} {p : ℝ × ℝ} (hp : p ∈ square)
    (h : vertProj (L i t) = φ p) : p.2 = 0 ∧ L i t 2 = a p.1 ∨ p.1 = 0 ∧ L i t 2 = b p.2 := by
  obtain ⟨-, -, hinj, -, -, -, -, -, -, -, -, hL⟩ := hφ
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have : L i t ∈ L.carrier ∩ vertProj ⁻¹' (φ '' square) :=
    ⟨mem_iUnion.2 ⟨i, t, rfl⟩, p, hp, h.symm⟩
  rw [hL] at this
  rcases this with ⟨s, hs, he⟩ | ⟨s, hs, he⟩
  · have := hinj (show ((s, 0) : ℝ × ℝ) ∈ square from ⟨hs, h0⟩) hp (by
      rw [← h, ← he, vertProj_lift])
    subst this
    exact .inl ⟨rfl, by rw [← he]; exact lift_two _ _⟩
  · have := hinj (show ((0, s) : ℝ × ℝ) ∈ square from ⟨h0, hs⟩) hp (by
      rw [← h, ← he, vertProj_lift])
    subst this
    exact .inr ⟨rfl, by rw [← he]; exact lift_two _ _⟩

private theorem isPlaneBox (hD : D.IsProjectionOf L) {x : EuclideanSpace ℝ (Fin 2)} {a b : ℝ → ℝ}
    (hφ : IsCrossingBox L.carrier x φ a b) : IsPlaneBox D φ := by
  have hφ' := hφ
  obtain ⟨hx, hc, hinj, hdet, -, -, -, -, -, -, hpos, hL⟩ := hφ'
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  refine ⟨hc, hinj, hdet, fun p hp => ⟨fun h => ?_, fun h => ?_⟩, fun p hp hne => ?_⟩
  · obtain ⟨i, t, ht⟩ := mem_iUnion.1 h
    rw [hD.1] at ht
    exact (height_eq hφ hp ht).symm.imp And.left And.left
  · obtain ⟨q, hq, hqp⟩ : ∃ q ∈ L.carrier, vertProj q = φ p := by
      rcases h with h | h
      · have : lift (φ (0, p.2)) (b p.2) ∈ L.carrier ∩ vertProj ⁻¹' (φ '' square) :=
          hL ▸ .inr ⟨p.2, hp.2, rfl⟩
        exact ⟨_, this.1, by rw [vertProj_lift, ← h]⟩
      · have : lift (φ (p.1, 0)) (a p.1) ∈ L.carrier ∩ vertProj ⁻¹' (φ '' square) :=
          hL ▸ .inl ⟨p.1, hp.1, rfl⟩
        exact ⟨_, this.1, by rw [vertProj_lift, ← h]⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
    exact mem_iUnion.2 ⟨i, t, by rw [hD.1, hqp]⟩
  · rintro ⟨i, j, s, t, hs, ht, hst⟩
    have h1 := hD.2 i j s t (hs.trans ht.symm) hst
    have h2 := hD.2 j i t s (ht.trans hs.symm) fun h => hst h.symm
    have h3 := D.isOver_xor (hs.trans ht.symm) hst
    rw [hD.1] at hs ht
    have h4 : L i s 2 = L j t 2 := by
      rcases height_eq hφ hp hs with h | h <;> rcases height_eq hφ hp ht with h' | h'
      · rw [h.2, h'.2]
      · exact absurd (Prod.ext h'.1 h.1) hne
      · exact absurd (Prod.ext h.1 h'.1) hne
      · rw [h.2, h'.2]
    rw [h4] at h1 h2
    tauto

/-- At its crossing, the overcrossing branch is above the plane and the other one below. -/
private theorem height_of_over (hD : D.IsProjectionOf L) {x : EuclideanSpace ℝ (Fin 2)}
    {a b : ℝ → ℝ} (hφ : IsCrossingBox L.carrier x φ a b) {i j : Fin n} {t u : ℝ} (ht : D i t = x)
    (hu : D j u = x) (hne : ¬ SameParam i j t u) (ho : D.IsOver i t) :
    0 < L i t 2 ∧ L j u 2 < 0 := by
  have hpos := hφ.2.2.2.2.2.2.2.2.2.2.1 0 (by norm_num)
  have hlt := (hD.2 i j t u (ht.trans hu.symm) hne).1 ho
  rw [hD.1, ← hφ.1] at ht hu
  rcases height_eq hφ zero_mem ht with h | h <;> rcases height_eq hφ zero_mem hu with h' | h' <;>
    simp only [h.2, h'.2] at hlt ⊢
  · exact absurd hlt (lt_irrefl _)
  · exact hpos
  · exact absurd (hlt.trans (hpos.2.trans hpos.1)) (lt_irrefl _)
  · exact absurd hlt (lt_irrefl _)

/-- In the square the overcrossing arc is not below the plane and the other one not above it. -/
private theorem height_weak {x : EuclideanSpace ℝ (Fin 2)} {a b : ℝ → ℝ}
    (hφ : IsCrossingBox L.carrier x φ a b) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    0 ≤ a s ∧ b s ≤ 0 := by
  obtain ⟨-, -, -, -, -, -, ha, ha', hb, hb', hpos, -⟩ := hφ
  rcases hs.1.eq_or_lt with h | h
  · subst h
    exact ⟨ha.ge, hb.le⟩
  rcases hs.2.eq_or_lt with h' | h'
  · subst h'
    exact ⟨ha'.ge, hb'.le⟩
  · exact (hpos s ⟨h, h'⟩).imp le_of_lt le_of_lt

/-- Near the crossing the two axes of a crossing box are the axes of every other one. -/
private theorem eventually_axis {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3)) n} (hD : D.IsProjectionOf L) (hD' : D.IsProjectionOf L')
    {φ' : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {x : D.crossings} {a b a' b' : ℝ → ℝ}
    (hφ : IsCrossingBox L.carrier x φ a b) (hφ' : IsCrossingBox L'.carrier x φ' a' b') :
    ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), ∀ p' ∈ square, φ' p' = φ p →
      (p.1 = 0 → p'.1 = 0) ∧ (p.2 = 0 → p'.2 = 0) := by
  let P : Fin n → ℝ → Prop := fun i t => 0 < L i t 2 ∧ 0 < L' i t 2 ∨ L i t 2 < 0 ∧ L' i t 2 < 0
  have hP : ∀ᶠ z in 𝓝 (φ 0), ∀ i t, D i t = z → P i t := by
    refine eventually_param D (fun i k t h => ?_) fun i t ht => ?_
    · simpa only [P, (L.periodic i).int_mul k t, (L'.periodic i).int_mul k t] using h
    obtain ⟨j, k, u, v, hu, hv, hne, ho, -⟩ := D.exists_over_of_mem_crossings x.2
    have h1 := height_of_over hD hφ hu hv hne ho
    have h2 := height_of_over hD' hφ' hu hv hne ho
    have hPt : P i t := by
      rcases D.sameParam_or_sameParam (hu.trans hv.symm) (ht.trans (hφ.1.trans hu.symm)) hne with
        ⟨rfl, m, hm⟩ | ⟨rfl, m, hm⟩ <;> obtain rfl := eq_add_of_sub_eq' hm
      · simp only [P, (L.periodic i).int_mul m u, (L'.periodic i).int_mul m u]
        exact .inl ⟨h1.1, h2.1⟩
      · simp only [P, (L.periodic i).int_mul m v, (L'.periodic i).int_mul m v]
        exact .inr ⟨h1.2, h2.2⟩
    have hc : ∀ M : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
        Continuous fun t => M i t 2 := fun M =>
      (PiLp.continuous_apply 2 (fun _ => ℝ) 2).comp (M.contMDiff i).continuous
    rcases hPt with h | h
    · filter_upwards [(hc L).continuousAt.eventually_const_lt h.1,
        (hc L').continuousAt.eventually_const_lt h.2] with s h h' using .inl ⟨h, h'⟩
    · filter_upwards [(hc L).continuousAt.eventually_lt_const h.1,
        (hc L').continuousAt.eventually_lt_const h.2] with s h h' using .inr ⟨h, h'⟩
  have hI : Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ × ℝ) :=
    prod_mem_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
      (Ioo_mem_nhds (by norm_num) (by norm_num))
  filter_upwards [hφ.2.1.continuous.continuousAt.eventually hP, hI] with p hp hpI p' hp' he
  by_cases h : p = 0
  · have := hφ'.2.2.1 hp' zero_mem (by rw [he, h]; exact hφ.1.trans hφ'.1.symm)
    simp [this]
  have hps : p ∈ square := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hpI
  have key : p.1 = 0 ∨ p.2 = 0 → ∃ i t, D i t = φ p := fun h =>
    mem_iUnion.1 (((isPlaneBox hD hφ).mem_iff p hps).2 h)
  have hpos := hφ.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨fun h1 => ?_, fun h2 => ?_⟩
  · obtain ⟨i, t, ht⟩ := key (.inl h1)
    have hPt := hp i t ht
    have e := (height_eq hφ hps (by rw [← hD.1, ht])).resolve_left fun h2 => h (Prod.ext h1 h2.1)
    have hb := (hpos _ hpI.2).2
    rcases height_eq hφ' hp' (by rw [← hD'.1, ht, he]) with e' | e'
    · have := (height_weak hφ' hp'.1).1
      simp only [P, e, e'] at hPt
      rcases hPt with h | h <;> linarith
    · exact e'.1
  · obtain ⟨i, t, ht⟩ := key (.inr h2)
    have hPt := hp i t ht
    have e := (height_eq hφ hps (by rw [← hD.1, ht])).resolve_right fun h1 => h (Prod.ext h1.1 h2)
    have ha := (hpos _ hpI.1).1
    rcases height_eq hφ' hp' (by rw [← hD'.1, ht, he]) with e' | e'
    · exact e'.1
    · have := (height_weak hφ' hp'.2).2
      simp only [P, e, e'] at hPt
      rcases hPt with h | h <;> linarith

/-- A function with positive derivative along the first axis that vanishes on the second one has
the sign of the first coordinate. -/
private theorem eventually_sign {f : ℝ × ℝ → ℝ} {f' : ℝ × ℝ →L[ℝ] ℝ}
    (hf : HasStrictFDerivAt f f' 0) (h0 : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), p.1 = 0 → f p = 0)
    (hpos : 0 < f' (1, 0)) :
    ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), SignType.sign (f p) = SignType.sign p.1 := by
  have hc : Tendsto (fun p : ℝ × ℝ => (p, ((0 : ℝ), p.2))) (𝓝 0) (𝓝 (0, 0)) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  have hc' : Tendsto (fun p : ℝ × ℝ => ((0 : ℝ), p.2)) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  filter_upwards [hc.eventually (hf.isLittleO.def (half_pos hpos)), hc'.eventually h0] with p h h0
  have h1 : f' (p.1, 0) = p.1 * f' (1, 0) := by
    rw [← smul_eq_mul, ← map_smul]
    simp
  simp only [h0, Prod.sub_def, sub_zero, sub_self, h1, Real.norm_eq_abs, Prod.norm_def,
    abs_zero, abs_nonneg, sup_of_le_left] at h
  rw [abs_le] at h
  rcases lt_trichotomy p.1 0 with hp | hp | hp
  · rw [abs_of_neg hp] at h
    rw [sign_neg hp, sign_neg (by nlinarith)]
  · rw [hp] at h ⊢
    rw [sign_zero, sign_eq_zero_iff]
    simp at h
    linarith
  · rw [abs_of_pos hp] at h
    rw [sign_pos hp, sign_pos (by nlinarith)]

/-- Two boxes about one crossing with the same axes agree near the crossing in the signs of the
coordinates, after a half turn perhaps. -/
private theorem exists_sign {φ' : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} (hφ : IsPlaneBox D φ)
    (hφ' : IsPlaneBox D φ') (h0 : φ' 0 = φ 0)
    (hax : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), ∀ p' ∈ square, φ' p' = φ p →
      (p.1 = 0 → p'.1 = 0) ∧ (p.2 = 0 → p'.2 = 0)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), ∃ p' ∈ square, φ' p' = φ p ∧
      SignType.sign (σ * p'.1) = SignType.sign p.1 ∧
      SignType.sign (σ * p'.2) = SignType.sign p.2 := by
  obtain ⟨A, hA, hdet⟩ := hφ.exists_equiv zero_mem
  obtain ⟨A', hA', hdet'⟩ := hφ'.exists_equiv zero_mem
  set θ : ℝ × ℝ → ℝ × ℝ := hA'.localInverse φ' A' 0 ∘ φ with hθ
  have hθ' : HasStrictFDerivAt θ (((A'.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ)).comp
      (A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))) 0 :=
    HasStrictFDerivAt.comp 0 (h0 ▸ hA'.to_localInverse) hA
  have hθ0 : θ 0 = 0 := by
    rw [hθ, Function.comp_apply, ← h0]
    exact hA'.localInverse_apply_image
  have hr : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), φ' (θ p) = φ p :=
    hA.continuousAt.eventually (h0 ▸ hA'.eventually_right_inverse)
  have hs : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), θ p ∈ square :=
    hθ'.continuousAt.eventually_mem (hθ0.symm ▸ square_mem_nhds)
  have hz : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), (p.1 = 0 → (θ p).1 = 0) ∧ (p.2 = 0 → (θ p).2 = 0) := by
    filter_upwards [hr, hs, hax] with p h1 h2 h3 using h3 _ h2 h1
  set C := ((A'.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ)).comp
      (A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) with hC
  have line : ∀ {f : ℝ × ℝ → ℝ} {f' : ℝ × ℝ →L[ℝ] ℝ} (v : ℝ × ℝ), HasFDerivAt f f' 0 →
      (∀ᶠ s in 𝓝 (0 : ℝ), f (s • v) = 0) → f' v = 0 := fun {f f'} v hf hz => by
    have h := hf.hasLineDerivAt v
    simp only [HasLineDerivAt, zero_add] at h
    exact h.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hz)
  have hv : ∀ v : ℝ × ℝ, Tendsto (fun s : ℝ => s • v) (𝓝 0) (𝓝 0) := fun v =>
    Continuous.tendsto' (by fun_prop) _ _ (zero_smul ℝ v)
  have hC1 : (C (1, 0)).2 = 0 :=
    line (1, 0) hθ'.hasFDerivAt.snd (((hv (1, 0)).eventually hz).mono fun s h => h.2 (by simp))
  have hC2 : (C (0, 1)).1 = 0 :=
    line (0, 1) hθ'.hasFDerivAt.fst (((hv (0, 1)).eventually hz).mono fun s h => h.1 (by simp))
  have hAC : ∀ v, A v = A' (C v) := fun v => by simp [hC]
  have hprod : 0 < (C (1, 0)).1 * (C (0, 1)).2 := by
    have h1 : A (1, 0) = (C (1, 0)).1 • A' (1, 0) := by
      rw [hAC, ← map_smul]
      congr 1
      exact Prod.ext (by simp) (by simp [hC1])
    have h2 : A (0, 1) = (C (0, 1)).2 • A' (0, 1) := by
      rw [hAC, ← map_smul]
      congr 1
      exact Prod.ext (by simp [hC2]) (by simp)
    rw [h1, h2] at hdet
    refine (pos_iff_pos_of_mul_pos (?_ : 0 < _ * planeDet (A' (1, 0)) (A' (0, 1)))).2 hdet'
    convert hdet using 1
    simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
    ring
  obtain ⟨σ, hσ, hσ1, hσ2⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * (C (1, 0)).1 ∧
      0 < σ * (C (0, 1)).2 := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hprod with h | h
    · exact ⟨1, .inl rfl, by simpa using h⟩
    · exact ⟨-1, .inr rfl, by simpa using h⟩
  refine ⟨σ, hσ, ?_⟩
  have h1 := eventually_sign (f := fun p => σ * (θ p).1) (hθ'.fst.const_mul σ)
    (hz.mono fun p h hp => by simp [h.1 hp]) hσ1
  have hsw : Tendsto (Prod.swap : ℝ × ℝ → ℝ × ℝ) (𝓝 0) (𝓝 0) := continuous_swap.tendsto' _ _ rfl
  have h2 := eventually_sign (f := fun p => σ * (θ p.swap).2)
    ((HasStrictFDerivAt.comp (0 : ℝ × ℝ) (f := Prod.swap) (hθ'.snd.const_mul σ)
      (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).hasStrictFDerivAt))
    ((hsw.eventually hz).mono fun p h hp => by simp [h.2 hp]) hσ2
  filter_upwards [hr, hs, h1, hsw.eventually h2] with p h3 h4 h5 h6 using ⟨θ p, h4, h3, h5, h6⟩

/-- A homeomorphism of the plane that is the identity far away and keeps the cross of the axes. -/
private def IsCrossMove (m : ℂ ≃ₜ ℂ) : Prop :=
  (∃ R : ℝ, ∀ z, R ≤ ‖z‖ → m z = z) ∧
    ∀ z, ((m z).re = 0 ∨ (m z).im = 0) ↔ (z.re = 0 ∨ z.im = 0)

/-- Moves in disjoint charts are made at the same time by a homeomorphism of the plane. -/
private theorem exists_move {ι : Type*} [Finite ι] {κ : ι → ℂ → EuclideanSpace ℝ (Fin 2)}
    (hκ : ∀ x, IsOpenEmbedding (κ x))
    (hd : Pairwise fun x y => Disjoint (range (κ x)) (range (κ y)))
    {G : Set (EuclideanSpace ℝ (Fin 2))} (hG : ∀ x z, κ x z ∈ G ↔ z.re = 0 ∨ z.im = 0)
    {m : ι → ℂ ≃ₜ ℂ} (hm : ∀ x, IsCrossMove (m x)) :
    ∃ h : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      (∀ x z, h (κ x z) = κ x (m x z)) ∧ ∀ y, h y ∈ G ↔ y ∈ G := by
  let g : (Σ _ : ι, ℂ) → EuclideanSpace ℝ (Fin 2) := fun p => κ p.1 p.2
  have hg : IsOpenEmbedding g := by
    refine .of_continuous_injective_isOpenMap (continuous_sigma fun x => (hκ x).continuous) ?_
      (isOpenMap_sigma.2 fun x => (hκ x).isOpenMap)
    rintro ⟨x, z⟩ ⟨y, w⟩ h
    obtain rfl : x = y := by
      by_contra hne
      exact disjoint_left.1 (hd hne) ⟨z, rfl⟩ ⟨w, h.symm⟩
    exact congrArg (Sigma.mk x) ((hκ x).injective h)
  let k : (Σ _ : ι, ℂ) ≃ₜ (Σ _ : ι, ℂ) :=
    { toEquiv := Equiv.sigmaCongrRight fun x => (m x).toEquiv
      continuous_toFun := continuous_sigma fun x => continuous_sigmaMk.comp (m x).continuous
      continuous_invFun :=
        continuous_sigma fun x => continuous_sigmaMk.comp (m x).symm.continuous }
  choose R hR using fun x => (hm x).1
  obtain ⟨h, hh, hh'⟩ := ProductEnd.exists_conjugate hg k
    (S := ⋃ x, Sigma.mk x '' closedBall 0 (R x))
    (isCompact_iUnion fun x => (isCompact_closedBall 0 (R x)).image continuous_sigmaMk)
    (by
      rintro ⟨x, z⟩ hz
      have : R x ≤ ‖z‖ := le_of_not_ge fun h => hz (mem_iUnion.2 ⟨x, z, by simpa using h, rfl⟩)
      exact congrArg (Sigma.mk x) (hR x z this))
  refine ⟨h, fun x z => hh ⟨x, z⟩, fun y => ?_⟩
  by_cases hy : y ∈ range g
  · obtain ⟨⟨x, z⟩, rfl⟩ := hy
    rw [hh]
    exact (hG x _).trans (((hm x).2 z).trans (hG x z).symm)
  · rw [hh' y hy]

/-- Two charts that agree near the origin in the signs of the coordinates, after a half turn
perhaps, agree on a large disc after moves of both. -/
private theorem exists_moves {κ κ' : ℂ → EuclideanSpace ℝ (Fin 2)} (hκ : IsOpenEmbedding κ)
    (hκ' : IsOpenEmbedding κ') {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h : ∀ᶠ z in 𝓝 (0 : ℂ), ∃ w, κ' w = κ z ∧ SignType.sign (σ * w.re) = SignType.sign z.re ∧
      SignType.sign (σ * w.im) = SignType.sign z.im) :
    ∃ m m' : ℂ ≃ₜ ℂ, IsCrossMove m ∧ IsCrossMove m' ∧
      ∀ z ∈ closedBall (0 : ℂ) 2, κ' (m' (σ * z)) = κ (m z) := by
  obtain ⟨δ, hδ, hball⟩ := nhds_basis_ball.eventually_iff.1 h
  obtain ⟨τ, hτ, hτ1, hτδ⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ τ * 2 < δ :=
    ⟨min 1 (δ / 3), lt_min one_pos (by linarith), min_le_left _ _, by
      linarith [min_le_right 1 (δ / 3)]⟩
  have hτz : ∀ z ∈ closedBall (0 : ℂ) 2, (τ : ℂ) * z ∈ ball (0 : ℂ) δ := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le]
    nlinarith
  have hτre : ∀ z : ℂ, SignType.sign ((τ : ℂ) * z).re = SignType.sign z.re := fun z => by
    rw [Complex.re_ofReal_mul, sign_mul, sign_pos hτ, one_mul]
  have hτim : ∀ z : ℂ, SignType.sign ((τ : ℂ) * z).im = SignType.sign z.im := fun z => by
    rw [Complex.im_ofReal_mul, sign_mul, sign_pos hτ, one_mul]
  have cross : ∀ {Φ : ℂ ≃ₜ ℂ} {z : ℂ}, SignType.sign (Φ z).re = SignType.sign z.re →
      SignType.sign (Φ z).im = SignType.sign z.im →
      (((Φ z).re = 0 ∨ (Φ z).im = 0) ↔ (z.re = 0 ∨ z.im = 0)) := fun {Φ z} h1 h2 => by
    rw [← sign_eq_zero_iff, h1, ← sign_eq_zero_iff (a := (Φ z).im), h2, sign_eq_zero_iff,
      sign_eq_zero_iff]
  have hτ0 : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hτ.ne'
  obtain ⟨m, hm, hmfix, hmre, hmim⟩ := Jordan.exists_homeomorph_extend_crossGerm
    (G := fun z => (τ : ℂ) * z) (r := 2) (R := 3) two_pos (by norm_num) (by fun_prop)
    (mul_right_injective₀ hτ0).injOn (fun z _ => hτre z) (fun z _ => hτim z) (fun z hz => by
      rw [mem_closedBall_zero_iff] at hz
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le]
      nlinarith)
  -- the second chart, read in the first one
  choose! θ hθ hθre hθim using fun z hz => hball (hτz z hz)
  have hθc : ContinuousOn θ (closedBall 0 2) := hκ'.isInducing.continuousOn_iff.2
    ((hκ.continuous.comp (continuous_const.mul continuous_id)).continuousOn.congr hθ)
  have hθi : InjOn θ (closedBall 0 2) := fun z hz w hw hzw =>
    mul_right_injective₀ hτ0 (hκ.injective (by rw [← hθ z hz, ← hθ w hw, hzw]))
  have hσ0 : (σ : ℂ) ≠ 0 := by rcases hσ with rfl | rfl <;> simp
  have hσσ : ∀ z : ℂ, (σ : ℂ) * (σ * z) = z := fun z => by rcases hσ with rfl | rfl <;> simp
  have hσn : ∀ z : ℂ, ‖(σ : ℂ) * z‖ = ‖z‖ := fun z => by rcases hσ with rfl | rfl <;> simp
  have hG : ContinuousOn (fun z => (σ : ℂ) * θ z) (closedBall 0 2) := continuousOn_const.mul hθc
  obtain ⟨R, hR, hRG⟩ :=
    ((isCompact_closedBall (0 : ℂ) 2).image_of_continuousOn hG).isBounded.subset_ball_lt 2 0
  obtain ⟨Φ, hΦ, hΦfix, hΦre, hΦim⟩ := Jordan.exists_homeomorph_extend_crossGerm two_pos hR hG
    ((mul_right_injective₀ hσ0).injOn.comp hθi (mapsTo_univ _ _))
    (fun z hz => by rw [Complex.re_ofReal_mul, hθre z hz, hτre])
    (fun z hz => by rw [Complex.im_ofReal_mul, hθim z hz, hτim]) (mapsTo_iff_image_subset.2 hRG)
  let s : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (σ : ℂ) hσ0
  have hs : ∀ z : ℂ, ((s z).re = 0 ∨ (s z).im = 0) ↔ (z.re = 0 ∨ z.im = 0) := fun z => by
    rcases hσ with rfl | rfl <;> simp [s]
  refine ⟨m, (s.trans Φ).trans s, ⟨⟨3, hmfix⟩, fun z => cross (hmre z) (hmim z)⟩,
    ⟨⟨R, fun z hz => ?_⟩, fun z => ?_⟩, fun z hz => ?_⟩
  · simp only [s, Homeomorph.trans_apply, Homeomorph.coe_mulLeft₀]
    rw [hΦfix _ (by rwa [hσn]), hσσ]
  · exact (hs _).trans ((cross (hΦre _) (hΦim _)).trans (hs z))
  · simp only [s, Homeomorph.trans_apply, Homeomorph.coe_mulLeft₀]
    rw [hσσ, hΦ hz, hσσ, hθ z hz, hm hz]

/-- Disjoint boxes are the restrictions of open embeddings of the plane with disjoint images. -/
private theorem exists_charts {ι : Type*} [Finite ι] {φ : ι → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hφ : ∀ x, IsPlaneBox D (φ x))
    (hd : Pairwise fun x y => Disjoint (φ x '' square) (φ y '' square)) :
    ∃ κ : ι → ℂ → EuclideanSpace ℝ (Fin 2), (∀ x, IsOpenEmbedding (κ x)) ∧
      (∀ x, ∀ p ∈ square, κ x ⟨p.1, p.2⟩ = φ x p) ∧
      (Pairwise fun x y => Disjoint (range (κ x)) (range (κ y))) ∧
      ∀ x z, κ x z ∈ (⋃ i, range (D i)) ↔ z.re = 0 ∨ z.im = 0 := by
  have hK : ∀ x, IsCompact (φ x '' square) := fun x =>
    (isCompact_Icc.prod isCompact_Icc).image (hφ x).contDiff.continuous
  obtain ⟨W, hW, hWd⟩ := Pairwise.exists_mem_filter_of_disjoint
    (l := fun x => 𝓝ˢ (φ x '' square)) fun x y hxy =>
      (SeparatedNhds.of_isCompact_isCompact (hK x) (hK y) (hd hxy)).disjoint_nhdsSet
  choose κ hκ hκφ hκW hκG using fun x => (hφ x).exists_chart (hW x)
  exact ⟨κ, hκ, hκφ, fun x y hxy => (hWd hxy).mono (hκW x) (hκW y), hκG⟩

/-- **Uniqueness of the crossing boxes.** Two families of disjoint crossing boxes of one diagram,
for two links over it, differ by a homeomorphism of the plane that keeps the picture and the
crossings, and by half turns of some of the boxes. -/
theorem exists_homeomorph_crossingBox
    {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hD : D.IsProjectionOf L) (hD' : D.IsProjectionOf L')
    {φ φ' : D.crossings → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {a b a' b' : D.crossings → ℝ → ℝ}
    (hφ : ∀ x : D.crossings, IsCrossingBox L.carrier x (φ x) (a x) (b x))
    (hφ' : ∀ x : D.crossings, IsCrossingBox L'.carrier x (φ' x) (a' x) (b' x))
    (hd : Pairwise fun x y => Disjoint (φ x '' square) (φ y '' square))
    (hd' : Pairwise fun x y => Disjoint (φ' x '' square) (φ' y '' square)) :
    ∃ h : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      h '' (⋃ i, range (D i)) = (⋃ i, range (D i)) ∧ (∀ x ∈ D.crossings, h x = x) ∧
      ∀ x, (∀ p ∈ square, h (φ x p) = φ' x p) ∨ ∀ p ∈ square, h (φ x p) = φ' x (-p) := by
  have : Finite D.crossings := D.finite_crossings.to_subtype
  have hb := fun x => isPlaneBox hD (hφ x)
  have hb' := fun x => isPlaneBox hD' (hφ' x)
  obtain ⟨κ, hκ, hκφ, hκd, hκG⟩ := exists_charts hb hd
  obtain ⟨κ', hκ', hκφ', hκd', hκG'⟩ := exists_charts hb' hd'
  have key : ∀ x, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ m m' : ℂ ≃ₜ ℂ, IsCrossMove m ∧ IsCrossMove m' ∧
      ∀ z ∈ closedBall (0 : ℂ) 2, κ' x (m' (σ * z)) = κ x (m z) := fun x => by
    obtain ⟨σ, hσ, hs⟩ := exists_sign (hb x) (hb' x) ((hφ' x).1.trans (hφ x).1.symm)
      (eventually_axis hD hD' (hφ x) (hφ' x))
    have hz : Tendsto (fun z : ℂ => (z.re, z.im)) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ rfl
    refine ⟨σ, hσ, exists_moves (hκ x) (hκ' x) hσ ?_⟩
    filter_upwards [hz.eventually hs, hz square_mem_nhds] with z ⟨p, hp, h1, h2, h3⟩ hz
    exact ⟨⟨p.1, p.2⟩, by rw [hκφ' x p hp, h1, ← hκφ x _ hz], h2, h3⟩
  choose σ hσ m m' hm hm' hmm using key
  obtain ⟨h, hh, hhG⟩ := exists_move hκ hκd hκG hm
  obtain ⟨h', hh', hhG'⟩ := exists_move hκ' hκd' hκG' hm'
  have hbox : ∀ x, ∀ p ∈ square, h'.symm (h (φ x p)) = φ' x (σ x • p) := fun x p hp => by
    have h1 : (⟨p.1, p.2⟩ : ℂ) ∈ closedBall (0 : ℂ) 2 := by
      rw [mem_closedBall_zero_iff]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      linarith [abs_le.2 hp.1, abs_le.2 hp.2]
    have h2 : σ x • p ∈ square := by
      rcases hσ x with h | h <;> rw [h]
      · rwa [one_smul]
      · rw [neg_smul, one_smul]
        exact ⟨⟨neg_le_neg hp.1.2, neg_le.1 hp.1.1⟩, ⟨neg_le_neg hp.2.2, neg_le.1 hp.2.1⟩⟩
    rw [← hκφ x p hp, hh, ← hmm x _ h1, ← hh', h'.symm_apply_apply, ← hκφ' x _ h2]
    congr 1
    exact Complex.ext (by simp) (by simp)
  refine ⟨h.trans h'.symm, ?_, fun x hx => ?_, fun x => ?_⟩
  · rw [Homeomorph.image_eq_preimage_symm]
    ext y
    change h.symm (h' y) ∈ (⋃ i, range (D i)) ↔ y ∈ ⋃ i, range (D i)
    rw [← hhG, h.apply_symm_apply, hhG']
  · have h1 := hbox ⟨x, hx⟩ 0 zero_mem
    rw [smul_zero] at h1
    rwa [show φ ⟨x, hx⟩ 0 = x from (hφ ⟨x, hx⟩).1, show φ' ⟨x, hx⟩ 0 = x from (hφ' ⟨x, hx⟩).1]
      at h1
  · rcases hσ x with h1 | h1
    · exact .inl fun p hp => by simpa [h1] using hbox x p hp
    · exact .inr fun p hp => by simpa [h1] using hbox x p hp

end StatementNotions.StateSurfaceGuts
