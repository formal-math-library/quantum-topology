/-
The disorientation of a manifold with two ends glued.
-/
import Canon.ClarkMorrisonWalker.Surface.Witnesses.Stripes
import Canon.Lemmas.FurtherTheory.Disorientation.Descent
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.SelfGluing.Orientation

/-!
# Disorientations from gluing two ends

Let two ends of an oriented manifold be glued along collars which both preserve orientation.  Then
the orientation is reversed across the seam, so it is a disorientation of the glued manifold, with
the fringe into the collar `c true`.

## Main result

* `Manifold.SelfGluing.exists_disorientation`.
-/

open Set Function Topology Filter Module FurtherTheory.Disorientation
open ClarkMorrisonWalker.SmoothSurface
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.SelfGluing

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} {N : Type} [TopologicalSpace N]
  [ChartedSpace G N] {V : Type}

variable (N V) in
/-- The height over the core of the band, constant off the band. -/
def height : band N ⊕ V → ℝ := Sum.elim (fun p => halfLineCoord p.1.1 - 1) fun _ => 1 / 2

omit [ChartedSpace G N] in
theorem height_eq_intCast_iff (p : band N ⊕ V) (n : ℤ) :
    height N V p = n ↔ n = 0 ∧ ∃ q : band N, p = .inl q ∧ halfLineCoord q.1.1 = 1 := by
  rcases p with p | v
  · show halfLineCoord p.1.1 - 1 = n ↔ _
    have h1 := p.2.1
    have h2 := p.2.2
    constructor
    · intro h
      have h3 : (n : ℝ) < 1 := by
        rw [← h]
        linarith
      have h4 : (-1 : ℝ) < n := by
        rw [← h]
        linarith
      have h5 : n < 1 := by exact_mod_cast h3
      have h6 : -1 < n := by exact_mod_cast h4
      obtain rfl : n = 0 := by omega
      refine ⟨rfl, p, rfl, ?_⟩
      rw [Int.cast_zero] at h
      linarith
    · rintro ⟨rfl, q, hq, h⟩
      obtain rfl := Sum.inl_injective hq
      rw [h]
      norm_num
  · refine iff_of_false (fun h => ?_) (by simp)
    have h1 : (1 / 2 : ℝ) = n := h
    have h2 : (1 : ℝ) = 2 * n := by linarith
    have h3 : (1 : ℤ) = 2 * n := by exact_mod_cast h2
    omega

variable (J) in
/-- The differential of the height over the core. -/
theorem hasMFDerivAt_coord (p : band N) :
    HasMFDerivAt ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ) (fun q : band N => halfLineCoord q.1.1 - 1) p
      ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) F)) := by
  have h1 : HasMFDerivAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J)
      (Subtype.val : band N → EuclideanHalfSpace 1 × N) p
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1) × F)) := by
    rw [← mfderiv_opens_subtype_val (I := (𝓡∂ 1).prod J) (band N) p]
    exact ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have h2 := (hasMFDerivAt_halfLineCoord p.1.1).comp p ((hasMFDerivAt_fst p.1).comp p h1)
  exact (h2.sub (hasMFDerivAt_const (1 : ℝ) p)).congr_mfderiv (sub_zero _)

variable [TopologicalSpace V] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) G) V]

theorem contMDiff_height : ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ) ∞ (height N V) := by
  refine ContMDiff.sumElim ?_ contMDiff_const
  have h : ContMDiff ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ) ∞ fun q : band N => halfLineCoord q.1.1 :=
    contMDiff_halfLineCoord.comp (contMDiff_fst.comp contMDiff_subtype_val)
  exact (contDiff_id.sub contDiff_const).contMDiff.comp h

/-- The height has no critical point on the core and takes larger and smaller values near each of
its points. -/
theorem height_regular (p : band N ⊕ V) (n : ℤ) (h : height N V p = n) :
    mfderiv ((𝓡∂ 1).prod J) 𝓘(ℝ, ℝ) (height N V) p ≠ 0 ∧
      p ∈ closure {q | height N V p < height N V q} ∧
      p ∈ closure {q | height N V q < height N V p} := by
  obtain ⟨rfl, q, rfl, hq⟩ := (height_eq_intCast_iff p n).1 h
  have hnhds : 𝓝 q.1 = map Subtype.val (𝓝 q) :=
    ((band N).isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq q).symm
  have ht : Tendsto (fun t : ℝ => (halfLineMk t, q.1.2)) (𝓝 1) (𝓝 q.1) := by
    have h1 := (continuous_halfLineMk.prodMk (continuous_const (y := q.1.2))).tendsto 1
    rwa [← hq, halfLineMk_coord, hq] at h1
  have key : ∀ A : Set ℝ, (∃ᶠ t in 𝓝 (1 : ℝ), 0 ≤ t ∧ t - 1 ∈ A) →
      (Sum.inl q : band N ⊕ V) ∈ closure (height N V ⁻¹' A) := by
    intro A hA
    rw [mem_closure_iff_frequently, nhds_inl, frequently_map]
    have h1 : ∃ᶠ y in 𝓝 q.1, halfLineCoord y.1 - 1 ∈ A := ht.frequently (hA.mono fun t ht => by
      rw [halfLineCoord_mk_of_nonneg ht.1]
      exact ht.2)
    rw [hnhds, frequently_map] at h1
    exact h1
  refine ⟨fun h => ?_, ?_, ?_⟩
  · rw [← mfderiv_comp_inl] at h
    have h1 := DFunLike.congr_fun ((hasMFDerivAt_coord J q).mfderiv.symm.trans h)
      ((EuclideanSpace.single (0 : Fin 1) (1 : ℝ), 0) : EuclideanSpace ℝ (Fin 1) × F)
    replace h1 : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) 0 = 0 := h1
    simp at h1
  · rw [h]
    refine key (Ioi _) (Frequently.filter_mono (f := 𝓝[>] 1) ?_ nhdsWithin_le_nhds)
    refine Eventually.frequently ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (1 : ℝ) < t := ht
    exact ⟨by linarith, by rw [mem_Ioi]; push_cast; linarith⟩
  · rw [h]
    refine key (Iio _) (Frequently.filter_mono (f := 𝓝[<] 1) ?_ nhdsWithin_le_nhds)
    refine Eventually.frequently ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with t ht
    exact ⟨ht.1.le, by rw [mem_Iio]; push_cast; linarith [ht.2]⟩

section Gluing

variable [FiniteDimensional ℝ F] [IsManifold J ∞ N] {W : Type} [TopologicalSpace W]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) G) W] [IsManifold ((𝓡∂ 1).prod J) ∞ W]
  {c : Bool → EuclideanHalfSpace 1 × N → W} {V : TopologicalSpace.Opens W}
  {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {j : band N → M} {k : V → M} {oN : Orientation J N} {o : Orientation ((𝓡∂ 1).prod J) W}

/-- The gluing identifies a band point off the core with a point of the rest, and the orientations
on the two sides of the core are those of the rest. -/
theorem congr_stripesOrientation_height_eq
    (hc : ∀ b, IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ (c b))
    (ho : ∀ b, (BordismB.halfLine.prod oN).Preserves o (c b))
    (hj : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ j) (hk : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ k)
    (hjk : ∀ p w, j p = k w ↔ halfLineCoord p.1.1 ≠ 1 ∧ side c p = w)
    (hπ : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ (Sum.elim j k)) {p : band N} {w : V}
    (h : j p = k w) :
    Orientation.congr (V := EuclideanSpace ℝ (Fin 1) × F) (W := E)
        (diffEquiv hπ (.inl p)).toLinearEquiv
        (stripesOrientation (((BordismB.halfLine.prod oN).restrictOpens (band N)).sum
          (o.restrictOpens V)) (height N V) (.inl p)) =
      Orientation.congr (V := EuclideanSpace ℝ (Fin 1) × F) (W := E)
        (diffEquiv hπ (.inr w)).toLinearEquiv
        (stripesOrientation (((BordismB.halfLine.prod oN).restrictOpens (band N)).sum
          (o.restrictOpens V)) (height N V) (.inr w)) := by
  obtain ⟨hp, hpw⟩ := (hjk p w).1 h
  obtain ⟨Φ, h0, hΦ0, hright, -⟩ := exists_section hk w
  rw [← h] at h0 hΦ0
  let oB := (BordismB.halfLine.prod oN).restrictOpens (band N)
  let oP := oB.sum (o.restrictOpens V)
  let τ : band N ⊕ V → band N ⊕ V := Sum.elim (Sum.inr ∘ Φ ∘ j) Sum.inr
  have hΦj : MDifferentiableAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) (Φ ∘ j) p :=
    (Φ.mdifferentiableAt (by simp) h0).comp p ((hj p).mdifferentiableAt (by simp))
  have hnear : ∀ᶠ q in 𝓝 p, k (Φ (j q)) = j q := by
    filter_upwards [hj.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (Φ.open_source.mem_nhds h0)] with q hq
    exact hright _ hq
  have hτd : MDifferentiableAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) τ (.inl p) := by
    refine (mdifferentiableAt_comp_inl _ p).1 ?_
    exact (mdifferentiableAt_inr_comp (M := band N) (Φ ∘ j) p).2 hΦj
  have hτ : ∀ᶠ z in 𝓝 (Sum.inl p), Sum.elim j k (τ z) = Sum.elim j k z := by
    rw [nhds_inl, eventually_map]
    exact hnear
  let o' : Orientation ((𝓡∂ 1).prod J) W := if 1 < halfLineCoord p.1.1 then o else -o
  have ho' : o'.restrictOpens V =
      if 1 < halfLineCoord p.1.1 then o.restrictOpens V else -o.restrictOpens V := by
    simp only [o']
    split_ifs
    · rfl
    · rfl
  have h3 : oB.PreservesAt o' (fun q : band N => (Φ (j q) : W)) p := by
    refine (Orientation.PreservesAt.comp (g := side c) (preservesAt_side hc ho hp)
      ((BordismB.halfLine.prod oN).restrictOpens_preserves (band N) p)
      ((isLocalDiffeomorphAt_side hc p.2.1 hp).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)).congr_of_eventuallyEq ?_
    filter_upwards [hnear] with q hq
    exact ((hjk q _).1 hq.symm).2
  have h4 : oB.PreservesAt (o'.restrictOpens V) (Φ ∘ j) p :=
    Orientation.PreservesAt.of_comp_left (g := Subtype.val) (o'.restrictOpens_preserves V _) h3
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero) hΦj
  have hr : ⌊height N V (.inr w)⌋ = 0 :=
    Int.floor_eq_iff.2 (by show _ ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < _; norm_num)
  have hτp : τ (.inl p) = .inr w := congrArg Sum.inr hΦ0
  have h1 := p.2.1
  have h2 := p.2.2
  rw [← hτp] at hr ⊢
  rw [stripesOrientation, stripesOrientation, hr, if_pos Even.zero]
  by_cases h5 : 1 < halfLineCoord p.1.1
  · have hl : ⌊height N V (.inl p)⌋ = 0 := Int.floor_eq_iff.2 (by
      show _ ≤ halfLineCoord p.1.1 - 1 ∧ halfLineCoord p.1.1 - 1 < _
      constructor <;> push_cast <;> linarith)
    rw [ho', if_pos h5] at h4
    rw [hl, if_pos Even.zero]
    exact congr_diffEquiv_eq hπ ((Orientation.preservesAt_comp_inl_iff _ _ oP τ p).1
      ((Orientation.preservesAt_inr_comp_iff _ _ _ (Φ ∘ j) p).2 h4)) hτd hτ
  · have hl : ⌊height N V (.inl p)⌋ = -1 := Int.floor_eq_iff.2 (by
      have h6 := lt_of_le_of_ne (not_lt.1 h5) hp
      show _ ≤ halfLineCoord p.1.1 - 1 ∧ halfLineCoord p.1.1 - 1 < _
      constructor <;> push_cast <;> linarith)
    rw [ho', if_neg h5] at h4
    rw [hl, if_neg (by decide)]
    exact congr_diffEquiv_eq hπ
      ((Orientation.preservesAt_comp_inl_iff _ (o.restrictOpens V) oP τ p).1
        ((Orientation.preservesAt_inr_comp_iff _ _ _ (Φ ∘ j) p).2
          (Orientation.preservesAt_neg_left_iff.2 h4))) hτd hτ

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- **The disorientation of a manifold with two ends glued**, along collars which preserve
orientation: the seam is the core of the band, the orientation off the seam is the given one, and
the fringe points to the larger heights. -/
theorem exists_disorientation
    (hc : ∀ b, IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ (c b))
    (ho : ∀ b, (BordismB.halfLine.prod oN).Preserves o (c b))
    (hj : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ j) (hk : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ k)
    (hji : Injective j) (hki : Injective k) (hcov : ∀ m, m ∈ range j ∨ m ∈ range k)
    (hjk : ∀ p w, j p = k w ↔ halfLineCoord p.1.1 ≠ 1 ∧ side c p = w) :
    ∃ d : Khovanov.DisorientedManifold I M, (∀ p, j p ∈ d.seam ↔ halfLineCoord p.1.1 = 1) ∧
      (∀ w, k w ∉ d.seam) ∧
      (∀ w h, d.orient (k w) h = Orientation.congr (V := EuclideanSpace ℝ (Fin 1) × F) (W := E)
        (diffEquiv hk w).toLinearEquiv (o.toFun w)) ∧
      ∀ p (h : j p ∈ d.seam), ∃ φ : M → ℝ, MDifferentiableAt I 𝓘(ℝ, ℝ) φ (j p) ∧
        d.fringe (j p) h = {v | @LT.lt ℝ _ 0 (mfderiv I 𝓘(ℝ, ℝ) φ (j p) v)} ∧
        ∀ᶠ q in 𝓝 p, φ (j q) = halfLineCoord q.1.1 - 1 := by
  let π : band N ⊕ V → M := Sum.elim j k
  have hπ : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ π := isLocalDiffeomorph_sum_iff.2 ⟨hj, hk⟩
  have hsurj : Surjective π := fun m => by
    rcases hcov m with ⟨p, rfl⟩ | ⟨w, rfl⟩
    · exact ⟨.inl p, rfl⟩
    · exact ⟨.inr w, rfl⟩
  let oP := ((BordismB.halfLine.prod oN).restrictOpens (band N)).sum (o.restrictOpens V)
  let s := stripes oP (height N V) contMDiff_height height_regular
  -- the points of the core are not glued
  have heq : ∀ p q, π p = π q → p ∈ s.seam → p = q := by
    rintro p q h ⟨n, hn⟩
    obtain ⟨-, p, rfl, hp⟩ := (height_eq_intCast_iff p n).1 hn
    rcases q with q | w
    · exact congrArg _ (hji h)
    · exact absurd hp ((hjk p w).1 h).1
  have hor : ∀ p q, π p = π q →
      Orientation.congr (V := EuclideanSpace ℝ (Fin 1) × F) (W := E) (diffEquiv hπ p).toLinearEquiv
        (stripesOrientation oP (height N V) p) =
      Orientation.congr (V := EuclideanSpace ℝ (Fin 1) × F) (W := E) (diffEquiv hπ q).toLinearEquiv
        (stripesOrientation oP (height N V) q) := by
    rintro (p | w) (q | w') h
    · rw [hji h]
    · exact congr_stripesOrientation_height_eq hc ho hj hk hjk hπ h
    · exact (congr_stripesOrientation_height_eq hc ho hj hk hjk hπ h.symm).symm
    · rw [hki h]
  refine ⟨descend s hπ hsurj (fun p q h hp => heq p q h hp ▸ hp) (fun p q h _ _ => hor p q h)
    (fun p q h hp _ => by
      obtain rfl := heq p q h hp
      rfl), fun p => ?_, fun w => ?_, fun w h => ?_, fun p h => ?_⟩
  · refine (mem_seam_descend_iff (π := π) (.inl p)).trans ?_
    constructor
    · rintro ⟨n, hn⟩
      obtain ⟨-, q, hq, h⟩ := (height_eq_intCast_iff _ n).1 hn
      rwa [Sum.inl_injective hq]
    · exact fun h => ⟨0, (height_eq_intCast_iff _ 0).2 ⟨rfl, p, rfl, h⟩⟩
  · refine (mem_seam_descend_iff (π := π) (.inr w)).not.2 ?_
    rintro ⟨n, hn⟩
    obtain ⟨-, q, hq, -⟩ := (height_eq_intCast_iff _ n).1 hn
    exact Sum.inr_ne_inl hq
  · have hw : Sum.inr w ∉ s.seam := fun ⟨n, hn⟩ => by
      obtain ⟨-, q, hq, -⟩ := (height_eq_intCast_iff _ n).1 hn
      exact Sum.inr_ne_inl hq
    refine (orient_descend (π := π) (.inr w) hw h).trans ?_
    have h1 : s.orient (.inr w) hw = o.toFun w := by
      show stripesOrientation oP (height N V) (.inr w) = _
      have hr : ⌊height N V (.inr w)⌋ = 0 :=
        Int.floor_eq_iff.2 (by show _ ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < _; norm_num)
      rw [stripesOrientation, hr, if_pos Even.zero]
      rfl
    have h2 : diffEquiv hπ (.inr w) = diffEquiv hk w :=
      ContinuousLinearEquiv.ext (funext fun v =>
        (DFunLike.congr_fun (mfderiv_comp_inr (M := band N) π w) v).symm)
    rw [h1, h2]
  · obtain ⟨ψ, h1, h2, h3⟩ := exists_function_descend hπ (.inl p)
      ((contMDiff_height (J := J) (N := N) (V := V)).mdifferentiable (by simp) (.inl p))
    refine ⟨ψ, h1, ?_, ?_⟩
    · refine (fringe_descend (π := π) (.inl p) ((mem_seam_descend_iff _).1 h) h).trans ?_
      ext v
      exact (iff_of_eq (congrArg (fun t : ℝ => 0 < t) (h3 v))).symm
    · rw [nhds_inl, eventually_map] at h2
      exact h2

end Gluing

end Manifold.SelfGluing
