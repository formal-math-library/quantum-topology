/-
Essential product discs are the product discs that are not boundary-parallel.
-/
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Parallel
import Canon.Lemmas.TopManifold.CollarEqOn
import Canon.Manifold3.BoundaryParallel

/-!
# Essential product discs and boundary-parallel discs

An essential product disc of a pair `(M, P)` is not parallel into the boundary by a region whose
side faces respect `P`.  The condition on the side faces does not matter: when a product disc is
parallel into the boundary at all, the region may be changed so that its side faces stay next to
the disc, where they respect `P`.

Route: the region is one-sided, by invariance of domain, so its start is changed to the product
neighbourhood of the disc, by the uniqueness of collars; and a homeomorphism of the cube that fixes
the bottom carries the side faces next to it, a linear map with the norms corrected.

## Main results

* `Manifold3.isEssentialProductDisc_iff_not_isBoundaryParallel`
-/

open Set Topology TopManifold
open scoped unitInterval

noncomputable section

namespace Manifold3

open ProductDiscWitness (Cube boundary_cube)

/-- A linear map, corrected by factors so that it keeps the norm, is continuous and injective. -/
theorem continuous_injective_normCorrection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E →L[ℝ] E} (hL : Function.Injective L) :
    (∀ v, ‖(‖v‖ / ‖L v‖) • L v‖ = ‖v‖) ∧ Continuous (fun v => (‖v‖ / ‖L v‖) • L v) ∧
      Function.Injective fun v => (‖v‖ / ‖L v‖) • L v := by
  have h0 : ∀ v, v ≠ 0 → ‖L v‖ ≠ 0 := fun v hv => norm_ne_zero_iff.2 ((map_ne_zero_iff L hL).2 hv)
  have hn : ∀ v, ‖(‖v‖ / ‖L v‖) • L v‖ = ‖v‖ := fun v => by
    by_cases hv : v = 0
    · simp [hv]
    · rw [norm_smul, norm_div, norm_norm, norm_norm, div_mul_cancel₀ _ (h0 v hv)]
  refine ⟨hn, continuous_iff_continuousAt.2 fun v => ?_, fun v w h => ?_⟩
  · by_cases hv : v = 0
    · subst hv
      have h1 : Filter.Tendsto (fun v => (‖v‖ / ‖L v‖) • L v) (𝓝 0) (𝓝 0) :=
        squeeze_zero_norm (fun v => (hn v).le) (by simpa using continuous_norm.tendsto (0 : E))
      simpa [ContinuousAt] using h1
    · exact (continuous_norm.continuousAt.div L.continuous.norm.continuousAt (h0 v hv)).smul
        L.continuous.continuousAt
  · have h1 : ‖v‖ = ‖w‖ := by
      rw [← hn v, ← hn w]
      exact congrArg norm h
    by_cases hv : v = 0
    · rw [hv, norm_zero, eq_comm, norm_eq_zero] at h1
      rw [hv, h1]
    · have hw : w ≠ 0 := norm_ne_zero_iff.1 (h1 ▸ norm_ne_zero_iff.2 hv)
      have h2 : (‖v‖ / ‖L v‖) • v = (‖w‖ / ‖L w‖) • w := hL (by simpa using h)
      have h3 := congrArg norm h2
      rw [norm_smul, norm_smul, ← h1, norm_div, norm_div, norm_norm, norm_norm, norm_norm] at h3
      have h4 := mul_right_cancel₀ (norm_ne_zero_iff.2 hv) h3
      rw [← h1, ← h4] at h2
      exact smul_right_injective E (div_ne_zero (norm_ne_zero_iff.2 hv) (h0 v hv)) h2

/-- **The cube is squeezed**: an injective map of the cube that fixes the bottom lowers the side
faces, so that the top covers the rest of the boundary. -/
theorem exists_squeeze {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ Ψ : Cube → Cube, Continuous Ψ ∧ Function.Injective Ψ ∧ (∀ p, Ψ (p, 0) = (p, 0)) ∧
      (∀ p t, (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1) →
        (Ψ (p, t)).1 = p ∧ ((Ψ (p, t)).2 : ℝ) = δ * t) ∧
      ∀ p, Ψ (p, 1) ∈ boundary 3 Cube := by
  let L : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) × ℝ := .prodMap (.id ℝ _) (δ • .id ℝ ℝ)
  have hLv : ∀ v, L v = (v.1, δ * v.2) := fun v => rfl
  have hL : Function.Injective L := fun v w h => by
    rw [hLv, hLv, Prod.ext_iff] at h
    exact Prod.ext h.1 (mul_left_cancel₀ hδ.ne' h.2)
  obtain ⟨hn, hc, hi⟩ := continuous_injective_normCorrection hL
  set F : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun v => (‖v‖ / ‖L v‖) • L v
  -- the cube as the upper half of a unit ball
  let m : Cube → (ℝ × ℝ) × ℝ := fun q => ((2 * q.1.1 - 1, 2 * q.1.2 - 1), q.2)
  let k : (ℝ × ℝ) × ℝ → Cube := fun v => ((projIcc 0 1 zero_le_one ((v.1.1 + 1) / 2),
    projIcc 0 1 zero_le_one ((v.1.2 + 1) / 2)), projIcc 0 1 zero_le_one v.2)
  have hkm : ∀ q, k (m q) = q := fun q => by
    simp [k, m, projIcc_val]
  have hm : ∀ q, ‖m q‖ ≤ 1 := fun q => by
    have h1 := q.1.1.2
    have h2 := q.1.2.2
    have h3 := q.2.2
    simp only [m, Prod.norm_def, Real.norm_eq_abs, sup_le_iff, abs_le]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have hmk : ∀ v, ‖v‖ ≤ 1 → 0 ≤ v.2 → m (k v) = v := fun v hv h0 => by
    simp only [Prod.norm_def, Real.norm_eq_abs, sup_le_iff, abs_le] at hv
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hv
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp only [m, k]
      rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩]
      ring
    · simp only [m, k]
      rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩]
      ring
    · simp only [m, k]
      rw [projIcc_of_mem _ ⟨h0, h6⟩]
  have hF : ∀ q, m (k (F (m q))) = F (m q) := fun q => hmk _ ((hn _).trans_le (hm q)) <|
    mul_nonneg (by positivity) (mul_nonneg hδ.le q.2.2.1)
  have hFL : ∀ v, ‖L v‖ = ‖v‖ → F v = L v := fun v h => by
    simp only [F, h]
    by_cases hv : v = 0
    · simp [hv]
    · rw [div_self (norm_ne_zero_iff.2 hv), one_smul]
  have hside : ∀ p : I × I, (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1) → ∀ s ∈ Icc (0 : ℝ) 1,
      ‖(((2 * p.1 - 1, 2 * p.2 - 1), s) : (ℝ × ℝ) × ℝ)‖ = 1 := fun p hp s hs => by
    refine le_antisymm (hm (p, ⟨s, hs⟩)) ?_
    simp only [Prod.norm_def, Real.norm_eq_abs, le_sup_iff]
    rcases hp with h | h | h | h <;> rw [h] <;> norm_num
  refine ⟨fun q => k (F (m q)), ?_, fun q q' h => ?_, fun p => ?_, fun p t hp => ?_, fun p => ?_⟩
  · have hm' : Continuous m := by fun_prop
    have hk' : Continuous k := ((continuous_projIcc.comp (by fun_prop)).prodMk
      (continuous_projIcc.comp (by fun_prop))).prodMk (continuous_projIcc.comp (by fun_prop))
    exact hk'.comp (hc.comp hm')
  · have h1 := congrArg m h
    simp only [hF] at h1
    rw [← hkm q, ← hkm q', hi h1]
  · have h : L (m (p, 0)) = m (p, 0) := Prod.ext rfl (by simp [m, hLv])
    exact (congrArg k ((hFL _ (by rw [h])).trans h)).trans (hkm _)
  · have ht : δ * t ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hδ.le t.2.1, mul_le_one₀ hδ1 t.2.1 t.2.2⟩
    have h : F (m (p, t)) = m (p, ⟨_, ht⟩) :=
      hFL _ ((hside p hp _ ht).trans (hside p hp _ t.2).symm)
    simp only [h, hkm, and_self]
  · have h1 : ‖m (k (F (m (p, 1))))‖ = 1 := by
      rw [hF, hn]
      refine le_antisymm (hm _) ?_
      simp [Prod.norm_def, m]
    rw [boundary_cube]
    by_contra h
    set q := k (F (m (p, 1)))
    simp only [mem_ofPred_eq, not_or, ← ne_eq, ← unitInterval.pos_iff_ne_zero,
      ← unitInterval.lt_one_iff_ne_one, ← Subtype.coe_lt_coe, Icc.coe_zero, Icc.coe_one] at h
    refine h1.not_lt ?_
    simp only [m, Prod.norm_def, Real.norm_eq_abs, sup_lt_iff, abs_lt]
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> linarith [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      h.2.2.2.2.2]

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P Q : Set X}
  {c : (I × I) × ℝ → X}

omit [T2Space X] in
/-- The boundary points of a product neighbourhood of a square. -/
theorem apply_mem_boundary_iff (hc : IsOpenEmbedding c) (p : I × I) (s : ℝ) :
    c (p, s) ∈ boundary 3 X ↔ p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1 := by
  refine (mem_boundary_iff_of_isOpenEmbedding hc (p, s)).trans ((mem_boundary_prod_iff (k := 2)
    (m := 1) (isTopologicalManifold_square.exists_halfSpace_chart p)
      ⟨((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
        (Homeomorph.funUnique (Fin 1) ℝ)).symm.toOpenPartialHomeomorph, mem_univ _⟩).trans ?_)
  rw [isTopologicalManifold_unitInterval.boundary_prod_unitInterval, boundary_unitInterval]
  simp [or_assoc]

/-- **The side faces of a parallel region may respect `P`.** -/
theorem exists_parallel_of_isBoundaryParallel (hX : IsTopologicalManifold 3 X)
    (hc : IsOpenEmbedding c)
    (hcP : ∀ p s, c (p, s) ∈ P ↔ p.2 = 0 ∨ p.2 = 1)
    (h : IsBoundaryParallel (range fun p => c (p, 0))) :
    ∃ g : Cube → X, IsEmbedding g ∧ (∀ p, g (p, 0) = c (p, 0)) ∧
      (∀ p s, (p.2 = 0 ∨ p.2 = 1) → g (p, s) ∈ P) ∧
      (∀ p s, (p.1 = 0 ∨ p.1 = 1) → g (p, s) ∈ closure (boundary 3 X \ P)) ∧
      ∀ p, g (p, 1) ∈ boundary 3 X := by
  have hcb := apply_mem_boundary_iff hc
  obtain ⟨h, hh, h0, h1, hs⟩ := h
  let H : Cube → X := fun q => h (⟨c (q.1, 0), q.1, rfl⟩, q.2)
  have hHc : Continuous H := hh.continuous.comp (by
    have := hc.continuous
    fun_prop)
  have hHi : Function.Injective H := fun q q' e => by
    have e1 := Prod.ext_iff.1 (hh.injective e)
    exact Prod.ext (Prod.ext_iff.1 (hc.injective (congrArg Subtype.val e1.1))).1 e1.2
  have hHe : IsEmbedding H := (hHc.isClosedEmbedding hHi).isEmbedding
  have hH0 : ∀ p, H (p, 0) = c (p, 0) := fun p => h0 _
  have hbd : ∀ q : Cube, q.2 ≠ 0 →
      (q.1.1 = 0 ∨ q.1.1 = 1 ∨ q.1.2 = 0 ∨ q.1.2 = 1 ∨ q.2 = 1) → H q ∈ boundary 3 X := by
    rintro ⟨p, t⟩ - hq
    by_cases ht : t = 1
    · exact ht ▸ h1 _
    · exact hs _ ((hcb p 0).2 (by simpa [ht] using hq)) t
  obtain ⟨τ, hτ, hside⟩ := SkeinStructure.Guts.exists_side_of_parallel hX hc hHe hH0 hbd
  have hττ : ∀ u, τ * (τ * u) = u := fun u => by rcases hτ with rfl | rfl <;> ring
  -- next to the disc the region is changed to its product neighbourhood
  obtain ⟨H', δ, hδ, hδ1, hH'c, hH'i, hr, hH'0, hH'k⟩ := exists_collar_eqOn (c := H) hHc hHi
    isCompact_univ isOpen_univ subset_rfl isCompact_univ subset_rfl
    (k := fun q => c (q.1, τ * q.2)) (hc.continuous.comp (by fun_prop)).continuousOn
    (fun q _ q' _ e => by
      have e1 := hc.injective e
      rw [Prod.mk.injEq] at e1
      exact Prod.ext e1.1 (by rw [← hττ q.2, e1.2, hττ])) (fun y _ => by simp [hH0])
    (fun y _ r hr => by
      obtain ⟨q, hq⟩ := (hside y (τ * r)).2 (by rw [hττ]; exact hr.1)
      refine ⟨q, hq, fun hq0 => ?_⟩
      have e1 : c (q.1, 0) = c (y, τ * r) := by rw [← hq, ← hH0, ← hq0]
      have e2 : (0 : ℝ) = τ * r := congrArg Prod.snd (hc.injective e1)
      rw [← hττ r, ← e2, mul_zero])
    (hc.isOpenMap _ (isOpen_univ.prod (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)))) (fun q => by
      constructor
      · rintro ⟨⟨p, u⟩, ⟨-, hu⟩, e⟩
        refine ⟨p, trivial, τ * u, ⟨(hside p u).1 ⟨q, e.symm⟩, ?_⟩, by simp only [hττ, e]⟩
        rcases hτ with rfl | rfl <;> linarith [hu.1, hu.2]
      · rintro ⟨p, -, r, hr, e⟩
        refine ⟨(p, τ * r), ⟨trivial, ?_⟩, e⟩
        rcases hτ with rfl | rfl <;> constructor <;> linarith [hr.1, hr.2])
  have hH'e : IsEmbedding H' := (hH'c.isClosedEmbedding hH'i).isEmbedding
  have hrim : ∀ q ∈ boundary 3 Cube, q.2 ≠ 0 → H' q ∈ boundary 3 X := fun q hq hq0 => by
    let e : Cube ≃ₜ Cube :=
      (hH'e.toHomeomorph.trans (Homeomorph.setCongr hr)).trans hHe.toHomeomorph.symm
    have he : H (e q) = H' q :=
      congrArg Subtype.val (hHe.toHomeomorph.apply_symm_apply ⟨H' q, hr ▸ mem_range_self q⟩)
    have h2 : (e q).2 ≠ 0 := fun h2 => hq0 <| by
      have h3 : H' q = H' ((e q).1, 0) := by rw [← he, hH'0, ← h2]
      exact congrArg Prod.snd (hH'i h3)
    have h3 := (mem_boundary_iff_of_isOpenEmbedding e.isOpenEmbedding q).2 hq
    rw [boundary_cube] at h3
    rw [← he]
    exact hbd _ h2 (by simpa [h2] using h3)
  obtain ⟨Ψ, hΨc, hΨi, hΨ0, hΨs, hΨ1⟩ := exists_squeeze hδ hδ1
  have hg : ∀ p s, (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1) →
      H' (Ψ (p, s)) = c (p, τ * (δ * s)) := fun p s hp => by
    obtain ⟨e1, e2⟩ := hΨs p s hp
    rw [show Ψ (p, s) = (p, (Ψ (p, s)).2) from Prod.ext e1 rfl,
      hH'k p trivial _ (e2 ▸ mul_le_of_le_one_right hδ.le s.2.2), e2]
  refine ⟨H' ∘ Ψ, ((hH'c.comp hΨc).isClosedEmbedding (hH'i.comp hΨi)).isEmbedding, fun p => ?_,
    fun p s hp => ?_, fun p s hp => ?_, fun p => hrim _ (hΨ1 p) fun h2 => ?_⟩
  · rw [Function.comp_apply, hΨ0, hH'0, hH0]
  · rw [Function.comp_apply, hg p s (.inr (.inr hp)), hcP]
    exact hp
  · rw [Function.comp_apply, hg p s (by tauto)]
    have h2 : p.2 ∈ closure (Ioo (0 : I) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact ⟨unitInterval.nonneg', unitInterval.le_one'⟩
    refine map_mem_closure (f := fun y : I => c ((p.1, y), τ * (δ * s)))
      (hc.continuous.comp (by fun_prop)) h2 fun y hy => ⟨(hcb _ _).2 (by tauto), fun h3 => ?_⟩
    exact ((hcP _ _).1 h3).elim hy.1.ne' hy.2.ne
  · have h3 : Ψ (p, 1) = Ψ ((Ψ (p, 1)).1, 0) := by rw [hΨ0, ← h2]
    exact one_ne_zero (congrArg Prod.snd (hΨi h3))

/-- **A product disc is essential if and only if it is not boundary-parallel.**  Here `c` is a
product neighbourhood of the disc `Q` that respects the part `P` of the boundary. -/
theorem isEssentialProductDisc_iff_not_isBoundaryParallel (hX : IsTopologicalManifold 3 X)
    (hP : P ⊆ boundary 3 X) (hc : IsOpenEmbedding c) (hQ : range (fun p => c (p, 0)) = Q)
    (hcP : ∀ p s, c (p, s) ∈ P ↔ p.2 = 0 ∨ p.2 = 1) :
    IsEssentialProductDisc P Q ↔ ¬ IsBoundaryParallel Q := by
  have hce : IsEmbedding fun p => c (p, 0) := hc.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  constructor
  · rintro ⟨c', hc', hQ', hcP', hg⟩ h
    have hce' : IsEmbedding fun p => c' (p, 0) := hc'.isEmbedding.comp (isEmbedding_prodMkLeft 0)
    -- the square in the other parametrisation
    let φ : I × I ≃ₜ I × I := (hce'.toHomeomorph.trans
      (Homeomorph.setCongr (hQ'.trans hQ.symm))).trans hce.toHomeomorph.symm
    have hφ : ∀ p, c (φ p, 0) = c' (p, 0) := fun p => congrArg Subtype.val
      (hce.toHomeomorph.apply_symm_apply ⟨c' (p, 0), hQ.symm ▸ hQ' ▸ mem_range_self p⟩)
    obtain ⟨g, h1, h2, h3⟩ := exists_parallel_of_isBoundaryParallel (c := fun q => c (φ q.1, q.2))
      hX (hc.comp (φ.isOpenEmbedding.prodMap .id))
      (fun p s => by rw [hcP, ← hcP (φ p) 0, hφ, hcP']) (by simpa only [hφ, hQ'] using h)
    exact hg ⟨g, h1, fun p => (h2 p).trans (hφ p), h3⟩
  · intro h
    refine ⟨c, hc, hQ, fun p => hcP p 0, ?_⟩
    rintro ⟨g, hg, h0, hs, hv, h1⟩
    subst hQ
    have hψ : ∀ s, c (hce.toHomeomorph.symm s, 0) = s := fun s =>
      congrArg Subtype.val (hce.toHomeomorph.apply_symm_apply s)
    refine h ⟨fun q => g (hce.toHomeomorph.symm q.1, q.2),
      hg.comp (hce.toHomeomorph.symm.isEmbedding.prodMap .id), fun s => (h0 _).trans (hψ s),
      fun s => h1 _, fun s hsb t => ?_⟩
    rw [← hψ, apply_mem_boundary_iff hc, ← or_assoc] at hsb
    exact hsb.elim (fun e => closure_minimal sdiff_subset (isClosed_boundary_of_forall_exists_chart
      fun x => hX.exists_halfSpace_chart x) (hv _ t e)) fun e => hP (hs _ t e)

end Manifold3
