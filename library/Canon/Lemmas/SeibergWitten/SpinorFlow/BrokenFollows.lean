/-
Sections that follow the levels of a broken limit of curves.
-/
import Canon.Lemmas.EmbeddedContact.Index.IntersectionFrame
import Canon.Lemmas.EmbeddedContact.WeightedCurve.SimplePoints
import Canon.Lemmas.SeibergWitten.SpinorFlow.Window

/-!
# Sections along the levels of a broken limit

If the zeros of sections have a broken limit, the parts of the sections near one level follow the
surfaces of this level.

## Main definition

* `SeibergWitten.SpinorFlow.CountsZeros v n s Z c`: the zeros of the section `s` and their number.

## Main results

* `EmbeddedContact.Parametrisation.IsEnd.mem_closure_image`: the orbit of an end is in the closure.
* `SeibergWitten.SpinorFlow.follows_of_tendstoCurve`: sections whose zeros tend to a current.
* `SeibergWitten.SpinorFlow.follows_of_isBrokenLimit`: the parts of the sections follow the levels.
-/

open EmbeddedContact Filter Manifold3 Metric Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **The orbit of an end** lies in the closure of the surface in `[-∞, ∞] × M`. -/
theorem Parametrisation.IsEnd.mem_closure_image [T1Space M] {u : Parametrisation M}
    [T1Space u.Domain] {z : u.Domain} {σ : ℤˣ} {C : Set M} {k : ℕ} (h : u.IsEnd α z σ C k) {y : M}
    (hy : y ∈ C) : ((if σ = 1 then ⊤ else ⊥ : EReal), y) ∈
      closure (Prod.map Real.toEReal id '' u.image) := by
  obtain ⟨hk, γ, T, c, hγ, rfl, h1, h2⟩ := h
  obtain ⟨τ, rfl⟩ := hy
  have hT : (k : ℝ) * T ≠ 0 := mul_ne_zero (by exact_mod_cast hk.ne') hγ.1.ne'
  let t := (τ - c) / (k * T)
  have ht : c + k * T * t = τ := by
    rw [mul_div_cancel₀ _ hT, add_sub_cancel]
  have h3 : Tendsto (fun r => Prod.map Real.toEReal id (u.map (u.endPoint z σ (r, t)))) (𝓝[>] 0)
      (𝓝 ((if σ = 1 then ⊤ else ⊥ : EReal), γ τ)) := by
    refine Tendsto.prodMk_nhds ?_ fun N hN => ?_
    · have h4 : Tendsto (fun r => ((σ : ℤ) : ℝ) * (u.map (u.endPoint z σ (r, t))).1) (𝓝[>] 0)
          atTop := h1.comp (tendsto_id.prodMk tendsto_top)
      rcases Int.units_eq_one_or σ with rfl | rfl
      · rw [if_pos rfl]
        refine EReal.tendsto_nhds_top_iff_real.2 fun R => ?_
        exact (h4.eventually_gt_atTop R).mono fun r hr => EReal.coe_lt_coe_iff.2 (by simpa using hr)
      · rw [if_neg (by decide)]
        refine EReal.tendsto_nhds_bot_iff_real.2 fun R => ?_
        refine (h4.eventually_gt_atTop (-R)).mono fun r hr => EReal.coe_lt_coe_iff.2 ?_
        simpa using hr
    · obtain ⟨O, hON, hO, hOτ⟩ := mem_nhds_iff.1 hN
      have h4 : IsOpen {q : M × M | q.2 ≠ γ τ ∨ q.1 ∈ O} :=
        (isOpen_ne.preimage continuous_snd).union (hO.preimage continuous_fst)
      have h5 := h2 _ (h4.mem_nhdsSet.2 fun q hq => by
        by_cases h : q.2 = γ τ
        · exact Or.inr ((show q.1 = q.2 from hq).trans h ▸ hOτ)
        · exact Or.inl h)
      exact h5.mono fun r hr => hON ((hr t).resolve_left (by rw [ht]; simp))
  refine mem_closure_of_tendsto h3 ?_
  have h4 := Parametrisation.eventually_endPoint (u := u) σ
    (nhdsNE_le_cofinite z u.punctures.finite_toSet.compl_mem_cofinite)
  exact h4.mono fun r hr => mem_image_of_mem _ ⟨_, hr t, rfl⟩

/-- The orbits at the ends of a family of surfaces. -/
theorem HasFamilyEnds.exists_isEnd {K : Type*} [Fintype K] {u : K → Parametrisation M} {d : K → ℕ}
    {p m : Set M →₀ ℕ} (h : HasFamilyEnds α u d p m) (σ : ℤˣ) {C : Set M}
    (hC : C ∈ (if σ = 1 then p else m).support) :
    ∃ k, ∃ z ∈ (u k).punctures, ∃ l, (u k).IsEnd α z σ C l := by
  classical
  obtain ⟨P, N, h1, rfl, rfl⟩ := h
  have h2 : ∃ k, C ∈ (if σ = 1 then P k else N k).support := by
    rcases Int.units_eq_one_or σ with rfl | rfl
    · obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hC)
      exact ⟨k, Finsupp.support_smul hk⟩
    · obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hC)
      exact ⟨k, Finsupp.support_smul hk⟩
  obtain ⟨k, hk⟩ := h2
  obtain ⟨s, D, l, h3, h4, h5⟩ := h1 k
  have h6 : (if σ = 1 then P k else N k) =
      ∑ z ∈ (u k).punctures with s z = σ, Finsupp.single (D z) (l z) := by
    rcases Int.units_eq_one_or σ with rfl | rfl
    · exact h4
    · exact h5
  rw [h6] at hk
  obtain ⟨z, hz, hzC⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hk)
  obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hzC)
  obtain ⟨hz', rfl⟩ := Finset.mem_filter.1 hz
  exact ⟨k, z, hz', l z, h3 z hz'⟩

/-- The ends of a family of surfaces lie at its orbits. -/
theorem HasFamilyEnds.exists_isEnd_mem {K : Type*} [Fintype K] {u : K → Parametrisation M}
    {d : K → ℕ} {p m : Set M →₀ ℕ} (h : HasFamilyEnds α u d p m) {k : K} (hk : d k ≠ 0)
    {z : (u k).Domain} (hz : z ∈ (u k).punctures) :
    ∃ σ, ∃ C ∈ p.support ∪ m.support, ∃ l, (u k).IsEnd α z σ C l := by
  classical
  obtain ⟨P, N, hPN, rfl, rfl⟩ := h
  obtain ⟨σ, C, l, h1, h2, h3⟩ := hPN k
  have h4 := mem_support_union (σ := σ) (C := C) hz (h1 z hz).1
  rw [← h2, ← h3] at h4
  have key {Q : K → Set M →₀ ℕ} (hQ : C z ∈ (Q k).support) : C z ∈ (∑ k, d k • Q k).support := by
    rw [Finsupp.mem_support_iff, Finsupp.finsetSum_apply] at *
    intro h5
    have h6 := Finset.sum_eq_zero_iff.1 h5 k (Finset.mem_univ k)
    exact hQ ((Nat.mul_eq_zero.1 h6).resolve_left hk)
  exact ⟨σ z, C z, Finset.mem_union.2 ((Finset.mem_union.1 h4).imp key key), l z, h1 z hz⟩

end EmbeddedContact

namespace SeibergWitten.SpinorFlow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × FarFloer.Taubes.Space →L[ℝ] ℝ × FarFloer.Taubes.Space}
  {o : Manifold.Orientation (𝓡 3) M}

/-- The zeros of the section `s` of the line bundle `v s = s n` lie in the set `Z`, and `c` counts
them on discs. -/
structure CountsZeros (v n : M → Fin 3 → ℝ) (s : ℝ × M → ℍ[ℝ]) (Z : Set (ℝ × M))
    (c : (ℂ → ℝ × M) → ℤ) : Prop where
  continuous : Continuous s
  imQ_mul (q : ℝ × M) : imQ (v q.2) * s q = s q * imQ (n q.2)
  mem_of_eq_zero (q : ℝ × M) : s q = 0 → q ∈ Z
  hasWinding (D : ℂ → ℝ × M) (φ₀ : ℍ[ℝ]) : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D →
    (∀ ζ, ‖ζ‖ = 1 → D ζ ∉ Z) →
    (∀ ζ, ‖ζ‖ ≤ 1 → LargeField.alphaPart (v (D ζ).2) (n (D ζ).2) φ₀ ≠ 0) →
      Ends.HasWinding (fun t => spinorInner (n (D (Complex.exp (2 * Real.pi * t * Complex.I))).2)
        (s (D (Complex.exp (2 * Real.pi * t * Complex.I)))) φ₀) 1 (c D)

/-- **Sections whose zeros tend to a current** follow its surfaces. -/
theorem follows_of_tendstoCurve [T2Space M] [CompactSpace M] (hα : IsContactForm o α)
    {p m : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ} {w : ↥𝒞.support → Parametrisation M}
    (hw : IsResolution α X p m 𝒞 w) {ψ : (x : M) → TangentSpace (𝓡 3) x}
    (hψ : ∀ k, IsFramedSurface α ψ (w k)) {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ}
    {b : ℕ → ℝ} (h : TendstoCurve α X univ Z c b (currentWeight 𝒞))
    -- the sections
    {v n : M → Fin 3 → ℝ} {s : ℕ → ℝ × M → ℍ[ℝ]} (hs : ∀ j, CountsZeros v n (s j) (Z j) (c j))
    -- the times
    {t t' : ℕ → ℝ} (ht : Tendsto (fun j => b j - t j) atTop atTop)
    (ht' : Tendsto (fun j => t' j - b j) atTop atTop)
    (hm : ∀ (θ : ℕ → ℕ) (b' : ℕ → ℝ), StrictMono θ → (∀ j, t (θ j) ≤ b' j) →
      Tendsto (fun j => b (θ j) - b' j) atTop atTop →
        TendstoCurve α X univ (Z ∘ θ) (c ∘ θ) b' (cylinderWeight m))
    (hp : ∀ (θ : ℕ → ℕ) (b' : ℕ → ℝ), StrictMono θ → (∀ᶠ j in atTop, b' j ≤ t' (θ j)) →
      Tendsto (fun j => b' j - b (θ j)) atTop atTop →
        TendstoCurve α X univ (Z ∘ θ) (c ∘ θ) b' (cylinderWeight p)) :
    Follows α v n (fun k : ↥𝒞.support => 𝒞 (k : Set (ℝ × M))) w atTop fun j =>
      window (s j) (t j) (t' j) (b j) := by
  refine ⟨fun j => continuous_window (hs j).continuous _ _ _, fun j q =>
    (hs j).imQ_mul (max (t j) (min (b j + q.1) (t' j)), q.2), fun W hW => ?_,
    fun f φ₀ x hf hφ₀ hx hx' hsx => ?_⟩
  · by_contra hne
    obtain ⟨φ, hφ, h2⟩ := extraction_of_frequently_atTop (not_eventually.1 hne)
    push Not at h2
    choose q hqW hq using h2
    obtain ⟨x, χ, hχ, hx⟩ := CompactSpace.tendsto_subseq fun j => ((q j).1 : EReal)
    let θ := φ ∘ χ
    have hθ : StrictMono θ := hφ.comp hχ
    let b' (j : ℕ) : ℝ := max (t (θ j)) (min (b (θ j) + (q (χ j)).1) (t' (θ j)))
    have hb (j : ℕ) : (b' j, (q (χ j)).2) ∈ Z (θ j) :=
      (hs _).mem_of_eq_zero _ (hq (χ j))
    have h0' := ht.comp hθ.tendsto_atTop
    have h1' := ht'.comp hθ.tendsto_atTop
    have hWi := subset_interior_iff_mem_nhdsSet.2 hW
    -- at infinity
    have key (σ : ℤˣ) (r : Set M →₀ ℕ) (hr : ∀ C ∈ r.support,
        ∃ k, ∃ z ∈ (w k).punctures, ∃ l, (w k).IsEnd α z σ C l)
        (hx' : x = if σ = 1 then ⊤ else ⊥)
        (h2 : TendstoCurve α X univ (Z ∘ θ) (c ∘ θ) b' (cylinderWeight r)) : False := by
      have h3 : ({x} : Set EReal) ×ˢ (⋃ C ∈ r.support, C) ⊆ interior W := by
        rintro ⟨x', y⟩ ⟨h3, hy⟩
        obtain rfl : x' = x := h3
        obtain ⟨C, hC, hyC⟩ := mem_iUnion₂.1 hy
        obtain ⟨k, z, hz, l, h4⟩ := hr C hC
        have := (hw.isTamedCurve k).2.1
        exact hWi (closure_mono (subset_iUnion _ k) (hx' ▸ h4.mem_closure_image hyC))
      obtain ⟨U, V, hU, hV, hxU, hpV, hUV⟩ := generalized_tube_lemma isCompact_singleton
        (r.support.isCompact_biUnion fun C hC => by
          obtain ⟨k, z, hz, l, -, γ, T, -, hγ, rfl, -⟩ := hr C hC
          exact isCompact_of_mem_reebOrbits hα ⟨γ, T, hγ, rfl⟩) isOpen_interior h3
      have h4 := h2.eventually_notMem ({0} ×ˢ Vᶜ)
        (isCompact_singleton.prod hV.isClosed_compl.isCompact) (subset_univ _) fun y hy => by
          classical
          rw [cylinderWeight, Finset.sum_eq_zero]
          intro C hC
          obtain ⟨hC, hyC⟩ := Finset.mem_filter.1 hC
          exact (hy.2 (hpV (mem_iUnion₂.2 ⟨C, hC, hyC⟩))).elim
      obtain ⟨j, hj, hj'⟩ := (h4.and (hx.eventually (hU.mem_nhds (hxU rfl)))).exists
      by_cases h5 : (q (χ j)).2 ∈ V
      · exact hqW (χ j) (interior_subset (hUV ⟨hj', h5⟩))
      · exact hj (0, (q (χ j)).2) ⟨rfl, h5⟩ (by simpa [raise] using hb j)
    induction x with
    | bot =>
      refine key (-1) m (fun C hC => hw.hasFamilyEnds.exists_isEnd (-1)
        (by rwa [if_neg (by decide)])) (if_neg (by decide)).symm (hm θ b' hθ
          (fun j => le_max_left _ _) (tendsto_atTop.2 fun R => ?_))
      filter_upwards [(EReal.tendsto_coe_nhds_bot_iff.1 hx).eventually_le_atBot (-R),
        h0'.eventually_ge_atTop R] with j hj hj'
      have h4 : b' j ≤ b (θ j) - R := max_le (le_sub_comm.1 hj')
        ((min_le_left _ _).trans (add_le_add_right (show (q (χ j)).1 ≤ -R from hj) _))
      linarith
    | coe x =>
      have hx := EReal.tendsto_coe.1 hx
      let K := (Icc (x - 1) (x + 1) ×ˢ univ) ∩ {p : ℝ × M | ((p.1 : EReal), p.2) ∈ (interior W)ᶜ}
      have hK : IsCompact K := (isCompact_Icc.prod isCompact_univ).inter_right
        (isOpen_interior.isClosed_compl.preimage
          ((continuous_coe_real_ereal.comp continuous_fst).prodMk continuous_snd))
      have h3 : ∀ p ∈ K, currentWeight 𝒞 p = 0 := fun p hp => by
        by_contra h3
        obtain ⟨⟨k, z⟩, hz, rfl⟩ := hw.currentWeight_ne_zero_iff.1 h3
        exact hp.2 (hWi (subset_closure (mem_iUnion.2 ⟨k, _, ⟨z, hz, rfl⟩, rfl⟩)))
      obtain ⟨j, h4, h5, h6, h7⟩ := ((hθ.tendsto_atTop.eventually
        (h.eventually_notMem K hK (subset_univ _) h3)).and
        ((hx.eventually (Icc_mem_nhds (sub_one_lt x) (lt_add_one x))).and
        ((h0'.eventually_ge_atTop (|x| + 1)).and (h1'.eventually_ge_atTop (|x| + 1))))).exists
      have h8 : t (θ j) ≤ b (θ j) + (q (χ j)).1 := by
        have := le_sub_comm.1 h6
        have := neg_abs_le x
        have := h5.1
        simp only [Function.comp_apply] at *
        linarith
      have h9 : b (θ j) + (q (χ j)).1 ≤ t' (θ j) := by
        have := le_sub_iff_add_le'.1 h7
        have := le_abs_self x
        have := h5.2
        simp only [Function.comp_apply] at *
        linarith
      refine h4 (q (χ j)) ⟨⟨h5, trivial⟩, fun h => hqW _ (interior_subset h)⟩ ?_
      have h10 := hb j
      simp only [b', min_eq_left h9, max_eq_right h8] at h10
      rwa [raise, add_comm]
    | top =>
      refine key 1 p (fun C hC => hw.hasFamilyEnds.exists_isEnd 1 (by rwa [if_pos rfl]))
        (if_pos rfl).symm (hp θ b' hθ ?_ (tendsto_atTop.2 fun R => ?_))
      · filter_upwards [h0'.eventually_ge_atTop 0, h1'.eventually_ge_atTop 0] with j hj hj'
        exact max_le ((sub_nonneg.1 hj).trans (sub_nonneg.1 hj')) (min_le_right _ _)
      · filter_upwards [(EReal.tendsto_coe_nhds_top_iff.1 hx).eventually_ge_atTop R,
          h1'.eventually_ge_atTop R] with j hj hj'
        have h4 : b (θ j) + R ≤ b' j := le_max_of_le_right (le_min (add_le_add_right hj _)
          (le_sub_iff_add_le'.1 hj'))
        linarith
  · -- the disc lies in the window
    obtain ⟨R, hR⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hf.continuous.fst.continuousOn
    have h2 : ∀ p ∈ f '' sphere 0 1, currentWeight 𝒞 p = 0 := by
      rintro _ ⟨z, hz, rfl⟩
      by_contra h2
      obtain ⟨x', h3⟩ := hw.currentWeight_ne_zero_iff.1 h2
      have h4 := (hx' z (mem_sphere_zero_iff_norm.1 hz).le x' h3).1
      simp [h4] at hz
    have h3 (b : ℝ) : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun z => raise b (f z) :=
      ((contMDiff_fst.comp hf).add contMDiff_const).prodMk (contMDiff_snd.comp hf)
    filter_upwards [hw.eventually_eq hα hψ h hf hx hx' hsx,
      h.eventually_notMem _ ((isCompact_sphere 0 1).image hf.continuous)
        (subset_univ _) h2, ht.eventually_ge_atTop R, ht'.eventually_ge_atTop R] with j hj hj' h4 h5
    have h6 := (hs j).hasWinding (fun z => raise (b j) (f z)) φ₀ (h3 _)
      (fun z hz => hj' _ ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩) hφ₀
    rw [hj] at h6
    convert h6 using 2 with τ
    have h7 := abs_le.1 (hR (Complex.exp (2 * Real.pi * τ * Complex.I)) (by
      rw [mem_closedBall_zero_iff, ← Complex.norm_exp_ofReal_mul_I (2 * Real.pi * τ)]
      push_cast
      exact le_rfl))
    rw [window_of_mem (by linarith [h7.1]) (by linarith [h7.2]), add_comm]
    rfl

/-- **The parts of sections near the levels** of a broken limit of their zeros follow the surfaces
of these levels. -/
theorem follows_of_isBrokenLimit [T2Space M] [CompactSpace M] (hα : IsContactForm o α)
    {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ} {L : ℕ} {a : ℕ → Fin L → ℝ}
    {𝒞 : Fin L → Set (ℝ × M) →₀ ℕ} {r : Fin (L + 1) → Set M →₀ ℕ}
    (h : IsBrokenLimit α X Z c a 𝒞 r) {w : ∀ i, ↥(𝒞 i).support → Parametrisation M}
    (hw : ∀ i, IsResolution α X (r i.succ) (r i.castSucc) (𝒞 i) (w i))
    {ψ : (x : M) → TangentSpace (𝓡 3) x} (hψ : ∀ i k, IsFramedSurface α ψ (w i k))
    -- the sections
    {v n : M → Fin 3 → ℝ} {s : ℕ → ℝ × M → ℍ[ℝ]} (hs : ∀ j, CountsZeros v n (s j) (Z j) (c j))
    -- the joints
    {t : ℕ → Fin (L + 1) → ℝ}
    (ht : ∀ (i : Fin L) j, (i.castSucc < j → Tendsto (fun n => t n j - a n i) atTop atTop) ∧
      (j ≤ i.castSucc → Tendsto (fun n => a n i - t n j) atTop atTop)) (i : Fin L) :
    Follows α v n (fun k : ↥(𝒞 i).support => 𝒞 i (k : Set (ℝ × M))) (w i) atTop fun j =>
      window (s j) (t j i.castSucc) (t j i.succ) (a j i) := by
  refine follows_of_tendstoCurve hα (hw i) (hψ i) (h.tendstoCurve i) hs
    ((ht i i.castSucc).2 le_rfl) ((ht i i.succ).1 i.castSucc_lt_succ) (fun θ b hθ hb h3 => ?_)
    fun θ b hθ hb h3 => ?_
  · refine h.tendstoCurve_between θ b i.castSucc hθ (fun i' hi' => ?_) fun i' hi' => ?_
    · exact tendsto_atTop_mono (fun j => sub_le_sub_right (hb j) _)
        (((ht i' i.castSucc).1 hi').comp hθ.tendsto_atTop)
    · rcases (Fin.castSucc_le_castSucc_iff.1 hi').eq_or_lt with rfl | hlt
      · exact h3
      · exact (((h.tendsto_sub i i' hlt).comp hθ.tendsto_atTop).atTop_add_atTop h3).congr
          fun j => sub_add_sub_cancel _ _ _
  · refine h.tendstoCurve_between θ b i.succ hθ (fun i' hi' => ?_) fun i' hi' => ?_
    · rcases (Fin.castSucc_lt_succ_iff.1 hi').eq_or_lt with rfl | hlt
      · exact h3
      · exact (h3.atTop_add_atTop ((h.tendsto_sub i' i hlt).comp hθ.tendsto_atTop)).congr
          fun j => sub_add_sub_cancel _ _ _
    · exact tendsto_atTop_mono' _ (hb.mono fun j hj => sub_le_sub_left hj _)
        (((ht i' i.succ).2 hi').comp hθ.tendsto_atTop)

end SeibergWitten.SpinorFlow
