/-
Maps to the circle from integers on the edges of a complex.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.SidePeriods.Basic

/-!
# Maps to the circle from integers on the edges

Integers on the pairs of vertices of the simplices that add up on each simplex give a map to the
circle: in a simplex with base `a` a point goes to the turn by the weighted sum of the integers at
the pairs from `a`.  Every map to the circle differs from one of these by a map with a lift, and
along a torus chart their periods are bounded by the integers and the numbers of pieces and of
simplices.

## Main results

* `LowDimensionalTopology.Tower.exists_cocycleMap`: the map.
* `LowDimensionalTopology.Tower.exists_cocycle_of_map`: the integers of a map.
* `LowDimensionalTopology.Tower.abs_periods_le_of_cocycle`: the periods are bounded.
-/

open Set Complex

noncomputable section

namespace LowDimensionalTopology.Tower

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Finset (Finset V)}
  {lam : V → V → ℝ}
  (hcont : ∀ v, ContinuousOn (fun x => lam x v) (⋃ s ∈ K, convexHull ℝ (s : Set V)))
  (hlam : ∀ s ∈ K, ∀ x ∈ convexHull ℝ (s : Set V), (∀ v, 0 ≤ lam x v) ∧ (∀ v ∉ s, lam x v = 0) ∧
    ∑ v ∈ s, lam x v = 1)

include hlam in
/-- Some vertex with a positive weight is in every simplex that holds the point. -/
theorem exists_support_vertex {s : Finset V} (hs : s ∈ K) {x : V}
    (hx : x ∈ convexHull ℝ (s : Set V)) :
    ∃ e ∈ s, lam x e ≠ 0 ∧ ∀ u ∈ K, x ∈ convexHull ℝ (u : Set V) → e ∈ u := by
  obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((hlam s hs x hx).2.2.trans_ne one_ne_zero)
  exact ⟨e, he, hne, fun u hu hxu => by_contra fun h => hne ((hlam u hu x hxu).2.1 e h)⟩

include hlam in
/-- Two simplices give a weighted sum over the vertices of either. -/
theorem sum_lam_eq {s u : Finset V} (hs : s ∈ K) (hu : u ∈ K) {x : V}
    (hxs : x ∈ convexHull ℝ (s : Set V)) (hxu : x ∈ convexHull ℝ (u : Set V)) (F : V → ℝ) :
    ∑ b ∈ s, lam x b * F b = ∑ b ∈ u, lam x b * F b := by
  classical
  rw [← Finset.sum_subset (s₁ := s ∩ u) Finset.inter_subset_left fun b hb hb' => by
      rw [(hlam u hu x hxu).2.1 b fun h => hb' (Finset.mem_inter.2 ⟨hb, h⟩), zero_mul],
    ← Finset.sum_subset (s₁ := s ∩ u) (s₂ := u) Finset.inter_subset_right fun b hb hb' => by
      rw [(hlam s hs x hxs).2.1 b fun h => hb' (Finset.mem_inter.2 ⟨h, hb⟩), zero_mul]]

include hcont hlam in
/-- **The map of integers on the edges that add up on each simplex.** -/
theorem exists_cocycleMap {w : V → V → ℤ}
    (hw : ∀ s ∈ K, ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, w a c = w a b + w b c) :
    ∃ h : V → Circle, ContinuousOn h (⋃ s ∈ K, convexHull ℝ (s : Set V)) ∧
      ∀ s ∈ K, ∀ a ∈ s, ∀ x ∈ convexHull ℝ (s : Set V),
        h x = Circle.exp (2 * Real.pi * ∑ b ∈ s, lam x b * (w a b : ℝ)) := by
  classical
  let val : Finset V → V → V → Circle := fun s a x =>
    Circle.exp (2 * Real.pi * ∑ b ∈ s, lam x b * (w a b : ℝ))
  have hchange : ∀ s ∈ K, ∀ a ∈ s, ∀ a' ∈ s, ∀ x ∈ convexHull ℝ (s : Set V),
      val s a x = val s a' x := by
    intro s hs a ha a' ha' x hx
    refine exp_turn_eq.2 ⟨w a a', ?_⟩
    calc ∑ b ∈ s, lam x b * (w a b : ℝ)
        = ∑ b ∈ s, (lam x b * (w a' b : ℝ) + lam x b * (w a a' : ℝ)) :=
          Finset.sum_congr rfl fun b hb => by
            rw [hw s hs a ha a' ha' b hb]
            push_cast
            ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, (hlam s hs x hx).2.2, one_mul]
  have hindep : ∀ s ∈ K, ∀ u ∈ K, ∀ a ∈ s, ∀ a' ∈ u, ∀ x ∈ convexHull ℝ (s : Set V),
      x ∈ convexHull ℝ (u : Set V) → val s a x = val u a' x := by
    intro s hs u hu a ha a' ha' x hxs hxu
    obtain ⟨e, he, -, hev⟩ := exists_support_vertex hlam hs hxs
    rw [hchange s hs a ha e he x hxs, hchange u hu a' ha' e (hev u hu hxu) x hxu]
    show Circle.exp _ = Circle.exp _
    rw [sum_lam_eq hlam hs hu hxs hxu fun b => (w e b : ℝ)]
  let h : V → Circle := fun x =>
    if hx : ∃ q : Finset V × V, q.1 ∈ K ∧ q.2 ∈ q.1 ∧ x ∈ convexHull ℝ (q.1 : Set V) then
      val hx.choose.1 hx.choose.2 x else 1
  have hspec : ∀ s ∈ K, ∀ a ∈ s, ∀ x ∈ convexHull ℝ (s : Set V), h x = val s a x := by
    intro s hs a ha x hx
    have he : ∃ q : Finset V × V, q.1 ∈ K ∧ q.2 ∈ q.1 ∧ x ∈ convexHull ℝ (q.1 : Set V) :=
      ⟨(s, a), hs, ha, hx⟩
    simp only [h, dif_pos he]
    exact hindep _ he.choose_spec.1 s hs _ he.choose_spec.2.1 a ha x he.choose_spec.2.2 hx
  refine ⟨h, ?_, hspec⟩
  rw [show (⋃ s ∈ K, convexHull ℝ (s : Set V)) =
    ⋃ s : K, convexHull ℝ ((s : Finset V) : Set V) by ext; simp]
  refine LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _)
    (fun s => ((s : Finset V).finite_toSet.isCompact_convexHull ℝ).isClosed) fun s => ?_
  rcases (s : Finset V).eq_empty_or_nonempty with h0 | ⟨a, ha⟩
  · simp [h0]
  refine ContinuousOn.congr ?_ fun x hx => hspec s s.2 a ha x hx
  exact Circle.exp.continuous.comp_continuousOn (continuousOn_const.mul
    (continuousOn_finsetSum _ fun b _ => ((hcont b).mono
      (subset_biUnion_of_mem (u := fun s : Finset V => convexHull ℝ (s : Set V)) s.2)).mul
        continuousOn_const))

include hcont hlam in
/-- **The integers of a map**: the map differs from theirs by one with a lift. -/
theorem exists_cocycle_of_map
    (hint : ∀ s ∈ K, ∀ u ∈ K, convexHull ℝ (s : Set V) ∩ convexHull ℝ (u : Set V) ⊆
      convexHull ℝ ((s : Set V) ∩ u))
    {f : V → Circle} (hf : ContinuousOn f (⋃ s ∈ K, convexHull ℝ (s : Set V))) :
    ∃ w : V → V → ℤ, (∀ s ∈ K, ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, w a c = w a b + w b c) ∧
      ∀ h : V → Circle, (∀ s ∈ K, ∀ a ∈ s, ∀ x ∈ convexHull ℝ (s : Set V),
        h x = Circle.exp (2 * Real.pi * ∑ b ∈ s, lam x b * (w a b : ℝ))) →
        ∃ ψ : V → ℝ, ContinuousOn ψ (⋃ s ∈ K, convexHull ℝ (s : Set V)) ∧
          ∀ x ∈ ⋃ s ∈ K, convexHull ℝ (s : Set V),
            Circle.exp (2 * Real.pi * ψ x) * h x = f x := by
  classical
  have hmono : ∀ s ∈ K, convexHull ℝ (s : Set V) ⊆ ⋃ s ∈ K, convexHull ℝ (s : Set V) :=
    fun s hs => subset_biUnion_of_mem (u := fun s : Finset V => convexHull ℝ (s : Set V)) hs
  choose! L hL hLexp using fun s (hs : s ∈ K) => exists_circleLift_of_isCompact_convex
    (s.finite_toSet.isCompact_convexHull ℝ) (convex_convexHull ℝ _) (hf.mono (hmono s hs))
  obtain ⟨φ, hφ⟩ : ∃ φ : V → ℝ, ∀ v, Circle.exp (2 * Real.pi * φ v) = f v := by
    choose θ hθ using fun v => Circle.exp_surjective (f v)
    exact ⟨fun v => θ v / (2 * Real.pi), fun v => by
      rw [show 2 * Real.pi * (θ v / (2 * Real.pi)) = θ v by field_simp, hθ]⟩
  set D : Finset V → V → ℝ := fun s v => L s v - φ v with hD
  have hDint : ∀ s ∈ K, ∀ v ∈ s, ∃ m : ℤ, D s v = m := fun s hs v hv => by
    obtain ⟨m, hm⟩ :=
      exp_turn_eq.1 ((hLexp s hs v (subset_convexHull ℝ _ hv)).trans (hφ v).symm)
    exact ⟨m, by rw [hD]; linarith⟩
  -- two lifts differ by a constant on the common face
  have hconst : ∀ s ∈ K, ∀ u ∈ K, ∀ x ∈ convexHull ℝ ((s : Set V) ∩ u),
      ∀ y ∈ convexHull ℝ ((s : Set V) ∩ u), L s x - L u x = L s y - L u y := by
    intro s hs u hu x hx y hy
    have hsub₁ : convexHull ℝ ((s : Set V) ∩ u) ⊆ convexHull ℝ (s : Set V) :=
      convexHull_mono inter_subset_left
    have hsub₂ : convexHull ℝ ((s : Set V) ∩ u) ⊆ convexHull ℝ (u : Set V) :=
      convexHull_mono inter_subset_right
    have := isPreconnected_iff_preconnectedSpace.1
      (convex_convexHull ℝ ((s : Set V) ∩ u)).isPreconnected
    exact eq_of_intValued (Y := convexHull ℝ ((s : Set V) ∩ u)) (H := fun z => L s z - L u z)
      (((hL s hs).mono hsub₁).sub ((hL u hu).mono hsub₂)).domRestrict (fun z => by
        obtain ⟨m, hm⟩ := exp_turn_eq.1
          ((hLexp s hs z (hsub₁ z.2)).trans (hLexp u hu z (hsub₂ z.2)).symm)
        exact ⟨m, by linarith⟩) ⟨x, hx⟩ ⟨y, hy⟩
  let w : V → V → ℤ := fun a b =>
    if h : ∃ s ∈ K, a ∈ s ∧ b ∈ s then round (D h.choose b - D h.choose a) else 0
  have hw : ∀ s ∈ K, ∀ a ∈ s, ∀ b ∈ s, (w a b : ℝ) = D s b - D s a := by
    intro s hs a ha b hb
    have h : ∃ s ∈ K, a ∈ s ∧ b ∈ s := ⟨s, hs, ha, hb⟩
    obtain ⟨hu, hua, hub⟩ := h.choose_spec
    simp only [w, dif_pos h]
    obtain ⟨m, hm⟩ := hDint _ hu b hub
    obtain ⟨n, hn⟩ := hDint _ hu a hua
    rw [show D h.choose b - D h.choose a = ((m - n : ℤ) : ℝ) by rw [hm, hn]; push_cast; ring,
      round_intCast]
    have := hconst _ hu s hs a (subset_convexHull ℝ _ ⟨hua, ha⟩) b
      (subset_convexHull ℝ _ ⟨hub, hb⟩)
    push_cast
    rw [← hm, ← hn, hD]
    linarith
  refine ⟨w, fun s hs a ha b hb c hc => ?_, fun h hh => ?_⟩
  · have : (w a c : ℝ) = w a b + w b c := by
      rw [hw s hs a ha c hc, hw s hs a ha b hb, hw s hs b hb c hc]
      ring
    exact_mod_cast this
  -- the lift of the difference
  let val : Finset V → V → ℝ := fun s x => L s x - ∑ b ∈ s, lam x b * D s b
  have hindep : ∀ s ∈ K, ∀ u ∈ K, ∀ x ∈ convexHull ℝ (s : Set V),
      x ∈ convexHull ℝ (u : Set V) → val s x = val u x := by
    intro s hs u hu x hxs hxu
    have hsum : ∑ b ∈ s, lam x b * D s b = ∑ b ∈ s, lam x b * (D u b + (L s x - L u x)) := by
      refine Finset.sum_congr rfl fun b hb => ?_
      by_cases h0 : lam x b = 0
      · simp [h0]
      have hbu : b ∈ u := by_contra fun e => h0 ((hlam u hu x hxu).2.1 b e)
      have := hconst s hs u hu x (hint s hs u hu ⟨hxs, hxu⟩) b (subset_convexHull ℝ _ ⟨hb, hbu⟩)
      rw [hD]
      linear_combination (-(lam x b)) * this
    simp only [val]
    rw [hsum]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (hlam s hs x hxs).2.2, one_mul]
    rw [sum_lam_eq hlam hs hu hxs hxu (D u)]
    ring
  let ψ : V → ℝ := fun x =>
    if hx : ∃ s ∈ K, x ∈ convexHull ℝ (s : Set V) then val hx.choose x else 0
  have hψ : ∀ s ∈ K, ∀ x ∈ convexHull ℝ (s : Set V), ψ x = val s x := fun s hs x hx => by
    have he : ∃ s ∈ K, x ∈ convexHull ℝ (s : Set V) := ⟨s, hs, hx⟩
    simp only [ψ, dif_pos he]
    exact hindep _ he.choose_spec.1 s hs x he.choose_spec.2 hx
  refine ⟨ψ, ?_, fun x hx => ?_⟩
  · rw [show (⋃ s ∈ K, convexHull ℝ (s : Set V)) =
      ⋃ s : K, convexHull ℝ ((s : Finset V) : Set V) by ext; simp]
    refine LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _)
      (fun s => ((s : Finset V).finite_toSet.isCompact_convexHull ℝ).isClosed) fun s => ?_
    refine ContinuousOn.congr ?_ fun x hx => hψ s s.2 x hx
    exact (hL s s.2).sub (continuousOn_finsetSum _ fun b _ =>
      ((hcont b).mono (hmono s s.2)).mul continuousOn_const)
  · obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
    obtain ⟨a, ha, -⟩ := exists_support_vertex hlam hs hxs
    obtain ⟨n, hn⟩ := hDint s hs a ha
    rw [hh s hs a ha x hxs, hψ s hs x hxs, ← Circle.exp_add, ← mul_add, ← hLexp s hs x hxs]
    refine exp_turn_eq.2 ⟨-n, ?_⟩
    rw [Finset.sum_congr rfl fun b hb => show lam x b * (w a b : ℝ) =
        lam x b * D s b - lam x b * D s a by rw [hw s hs a ha b hb]; ring,
      Finset.sum_sub_distrib, ← Finset.sum_mul, (hlam s hs x hxs).2.2, hn]
    simp only [val]
    push_cast
    ring

variable [FiniteDimensional ℝ V] {N : ℕ} {T : Set V} {c : ℂ → V} {d : V → ℂ}

include hcont hlam in
/-- **The periods are bounded** by the integers and the numbers of pieces and of simplices. -/
theorem abs_periods_le_of_cocycle (hc : IsTorusChart N T c d) {c' : C(ℂ, T)}
    (hcc : ∀ z, (c' z : V) = c z) (hcov : T ⊆ ⋃ s ∈ K, convexHull ℝ (s : Set V))
    {w : V → V → ℤ} {M : ℕ} (hM : ∀ a b, |w a b| ≤ (M : ℤ))
    {h : V → Circle} (hh : ∀ s ∈ K, ∀ a ∈ s, ∀ x ∈ convexHull ℝ (s : Set V),
      h x = Circle.exp (2 * Real.pi * ∑ b ∈ s, lam x b * (w a b : ℝ)))
    {g : C(T, Circle)} (hg : ∀ x : T, g x = h x) :
    |(periods c' g).1| ≤ (2 * (3 ^ (Module.finrank ℝ V * N ^ 2) * K.card) * (2 * M + 1) : ℕ) ∧
      |(periods c' g).2| ≤ (2 * (3 ^ (Module.finrank ℝ V * N ^ 2) * K.card) * (2 * M + 1) : ℕ) := by
  classical
  have hcover : IsLatticeCover c' := ⟨fun x => ⟨d x, Subtype.ext (by
    rw [hcc]; exact (hc.section_spec x x.2).1)⟩, fun z z' => by
      rw [← hc.eq_iff, Subtype.ext_iff, hcc, hcc]⟩
  obtain ⟨G, hG, hG'⟩ := hcover.exists_lift_periods g
  have hQ : Convex ℝ (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) :=
    ((convex_Icc 0 1).linear_preimage reCLM.toLinearMap).inter
      ((convex_Icc 0 1).linear_preimage imCLM.toLinearMap)
  obtain ⟨C, hC, hCcov⟩ := exists_cells hc.piecesMap hQ hc.continuous.continuousOn
  have := isPreconnected_iff_preconnectedSpace.1 hQ.isPreconnected
  let ι := (Fin (Module.finrank ℝ V * N ^ 2) → SignType) × K
  let S : ι → Set (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) :=
    fun p => {y | (y : ℂ) ∈ C p.1 ∧ c y ∈ convexHull ℝ ((p.2 : Finset V) : Set V)}
  have hM0 : (0 : ℝ) < 2 * M + 1 := by positivity
  have key : ∀ z z' : (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 : Set ℂ),
      |G z - G z'| ≤ (2 * (3 ^ (Module.finrank ℝ V * N ^ 2) * K.card) * (2 * M + 1) : ℕ) := by
    intro z z'
    have h' := abs_sub_le_of_cover
      (F := fun y : (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 : Set ℂ) => G y / (2 * M + 1)) (by fun_prop) S
      (fun y => ?_) ?_ z z'
    · have hcard : Fintype.card ι = 3 ^ (Module.finrank ℝ V * N ^ 2) * K.card := by
        simp [ι, show Fintype.card SignType = 3 from rfl]
      rw [hcard, ← sub_div, abs_div, abs_of_pos hM0, div_le_iff₀ hM0] at h'
      push_cast at h' ⊢
      linarith
    · obtain ⟨σ, hσ⟩ := hCcov y y.2
      obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 (hcov (hc.apply_mem y))
      exact ⟨(σ, ⟨s, hs⟩), hσ, hys⟩
    rintro ⟨σ, s, hs⟩ y ⟨hy, hys⟩ y' ⟨hy', hys'⟩
    obtain ⟨A, hA⟩ := (hC σ).2.2
    obtain ⟨a, ha, -⟩ := exists_support_vertex hlam hs hys
    -- the lift differs by an integer from the weighted sum on the connected part of the cell
    let Z : Set ℂ := C σ ∩ A ⁻¹' convexHull ℝ (s : Set V)
    have hZ : Convex ℝ Z := (hC σ).1.inter ((convex_convexHull ℝ _).affine_preimage A)
    have := isPreconnected_iff_preconnectedSpace.1 hZ.isPreconnected
    set Φ : V → ℝ := fun x => ∑ b ∈ s, lam x b * (w a b : ℝ) with hΦ
    have hΦc : ContinuousOn Φ (convexHull ℝ (s : Set V)) := continuousOn_finsetSum _ fun b _ =>
      ((hcont b).mono (subset_biUnion_of_mem
        (u := fun s : Finset V => convexHull ℝ (s : Set V)) hs)).mul continuousOn_const
    have hmem : ∀ u ∈ Z, c u ∈ convexHull ℝ (s : Set V) := fun u hu => by
      rw [hA hu.1]
      exact hu.2
    have hint : ∀ u : Z, ∃ m : ℤ, G u - Φ (c u) = m := fun u => by
      obtain ⟨m, hm⟩ := exp_turn_eq.1 ((hG u).trans (by
        rw [hg, hcc, hh s hs a ha _ (hmem u u.2)] :
          g (c' u) = Circle.exp (2 * Real.pi * Φ (c u))))
      exact ⟨m, by linarith⟩
    have hcc' : Continuous fun u : Z => G u - Φ (c u) :=
      (G.continuous.comp continuous_subtype_val).sub
        (hΦc.comp_continuous (hc.continuous.comp continuous_subtype_val) fun u => hmem u u.2)
    have heq := eq_of_intValued hcc' hint ⟨y, hy, by rw [mem_preimage, ← hA hy]; exact hys⟩
      ⟨y', hy', by rw [mem_preimage, ← hA hy']; exact hys'⟩
    dsimp only at heq
    have hbd : ∀ x ∈ convexHull ℝ (s : Set V), |Φ x| ≤ M := fun x hx => by
      obtain ⟨h0, -, h1⟩ := hlam s hs x hx
      calc |Φ x| ≤ ∑ b ∈ s, |lam x b * (w a b : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ b ∈ s, lam x b * M := Finset.sum_le_sum fun b _ => by
            rw [abs_mul, abs_of_nonneg (h0 b)]
            refine mul_le_mul_of_nonneg_left ?_ (h0 b)
            rw [← Int.cast_abs]
            exact_mod_cast hM a b
        _ = M := by rw [← Finset.sum_mul, h1, one_mul]
    have h1 := hbd _ hys
    have h2 := hbd _ hys'
    rw [← sub_div, abs_div, abs_of_pos hM0, div_le_one hM0,
      show G y - G y' = Φ (c y) - Φ (c y') by linarith]
    linarith [abs_sub (Φ (c y)) (Φ (c y'))]
  have hmem : ∀ a b : ℤ, a ∈ Icc (0 : ℤ) 1 → b ∈ Icc (0 : ℤ) 1 →
      ((0 : ℂ) + ((a : ℂ) + b * I)) ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 := fun a b ha hb => by
    simp only [mem_reProdIm, mem_Icc] at ha hb ⊢
    simp only [zero_add, add_re, intCast_re, mul_re, I_re, mul_zero, intCast_im, I_im, add_im,
      mul_im, sub_zero, add_zero, mul_one]
    exact ⟨⟨Int.cast_nonneg ha.1, by exact_mod_cast ha.2⟩,
      Int.cast_nonneg hb.1, by exact_mod_cast hb.2⟩
  have h00 : (0 : ℂ) ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 := by simp [mem_reProdIm]
  refine ⟨?_, ?_⟩
  · have h := key ⟨_, hmem 1 0 (by simp) (by simp)⟩ ⟨0, h00⟩
    rw [hG'] at h
    simp only [Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero, add_sub_cancel_left,
      ← Int.cast_abs] at h
    exact_mod_cast h
  · have h := key ⟨_, hmem 0 1 (by simp) (by simp)⟩ ⟨0, h00⟩
    rw [hG'] at h
    simp only [Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero, add_sub_cancel_left,
      ← Int.cast_abs] at h
    exact_mod_cast h

end LowDimensionalTopology.Tower
