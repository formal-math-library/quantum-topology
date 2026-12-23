import Canon.Other.Proofs.Lemmas.Manifold.ConstrainedBand

/-!
# A moving family of constraints is followed by a motion

Over a parameter in the unit interval let sets be cut out in a manifold by functions whose
differentials are independent wherever the sets meet. Then diffeomorphisms that fix everything
outside a neighbourhood of the sets carry the sets of time zero to those of every time.

## Main results

* `Canon.exists_motion_of_family`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] {ι : Type*} [Fintype ι]

omit [SigmaCompactSpace M] in
/-- Two points at which all smooth functions agree are equal. -/
private theorem eq_of_forall_smooth {y z : M}
    (h : ∀ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f → f z = f y) : z = y := by
  by_contra hne
  obtain ⟨f, hf⟩ := (SmoothBumpFunction.nhds_basis_support (I := 𝓘(ℝ, E))
    (isOpen_compl_singleton.mem_nhds (show y ∈ ({z}ᶜ : Set M) from Ne.symm hne))).ex_mem
  refine one_ne_zero (α := ℝ) ?_
  rw [← f.eq_one, ← h f f.contMDiff]
  exact image_eq_zero_of_notMem_tsupport fun hz => hf hz rfl

/-- If the differentials of functions are independent at each time at the points of the closed
sets attached to them, diffeomorphisms supported in a given neighbourhood of these sets follow
them. -/
theorem exists_motion_of_family {σ : ι → ℝ × M → ℝ} {Z : ι → Set (ℝ × M)} {L W : Set M}
    (hσ : ∀ i, ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (σ i)) (hZ : ∀ i, IsClosed (Z i))
    (hL : IsCompact L) (hW : IsOpen W) (hLW : L ⊆ W)
    (hZL : ∀ i, ∀ p ∈ Z i, p.1 ∈ Icc (0 : ℝ) 1 → p.2 ∈ L)
    (hZ0 : ∀ i, ∀ p ∈ Z i, p.1 ∈ Icc (0 : ℝ) 1 → σ i p = 0)
    (hind : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ L, ∀ v : ι → ℝ, ∃ w : TangentSpace 𝓘(ℝ, E) x,
      ∀ i, (s, x) ∈ Z i → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => σ i (s, y)) x w = v i)
    (hZloc : ∀ i, ∀ p ∈ Z i, p.1 ∈ Icc (0 : ℝ) 1 →
      ∀ᶠ q in 𝓝 p, (∀ k, p ∈ Z k → σ k q = 0) → q ∈ Z i) :
    ∃ e : ℝ → (M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M), Continuous (fun p : ℝ × M => e p.1 p.2) ∧
      Continuous (fun p : ℝ × M => (e p.1).symm p.2) ∧
      (∀ x, e 0 x = x) ∧ (∀ t, ∀ x ∉ W, e t x = x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ i x, (t, e t x) ∈ Z i ↔ (0, x) ∈ Z i := by
  classical
  let : ChartedSpace (ℝ × E) (ℝ × M) := prodChartedSpace ℝ ℝ E M
  have : IsManifold 𝓘(ℝ, ℝ × E) ∞ (ℝ × M) := by
    rw [modelWithCornersSelf_prod]; exact IsManifold.prod _ _
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have hfst : ContMDiff 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × M → ℝ) := by
    rw [modelWithCornersSelf_prod]; exact contMDiff_fst
  have hsnd : ContMDiff 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞ (Prod.snd : ℝ × M → M) := by
    rw [modelWithCornersSelf_prod]; exact contMDiff_snd
  have hσ' : ∀ i, ContMDiff 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) ∞ (σ i) := fun i => by
    rw [modelWithCornersSelf_prod]; exact hσ i
  have hat : ∀ s : ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) ∞ (fun y : M => (s, y)) := fun s => by
    rw [modelWithCornersSelf_prod]; exact contMDiff_const.prodMk contMDiff_id
  -- the sets at all times
  set K := ⋃ i, Z i
  set C := K ∩ Prod.fst ⁻¹' Icc (0 : ℝ) 1
  have hC : IsCompact C := (isCompact_Icc.prod hL).of_isClosed_subset
    ((isClosed_iUnion_of_finite hZ).inter (isClosed_Icc.preimage continuous_fst)) fun p hp => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hp.1
      exact ⟨hp.2, hZL i p hi hp.2⟩
  have hind' : ∀ p ∈ C, ∀ (c : ℝ) (v : ι → ℝ), ∃ w,
      mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) Prod.fst p w = c ∧
        ∀ i, p ∈ Z i → mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) (σ i) p w = v i := by
    rintro ⟨s, x⟩ hp c v
    have hx : x ∈ L := by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hp.1
      exact hZL i _ hi hp.2
    have hd1 : mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) Prod.fst (s, x) = ContinuousLinearMap.fst ℝ ℝ E := by
      have := mfderiv_fst (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, E)) (x := ((s, x) : ℝ × M))
      rw [← modelWithCornersSelf_prod] at this
      exact this
    let D : ι → ℝ × E →L[ℝ] ℝ := fun i => mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) (σ i) (s, x)
    have hD : ∀ i (w : E),
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => σ i (s, y)) x w = D i (0, w) := fun i w => by
      have h1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × E) (fun y : M => (s, y)) x
          (ContinuousLinearMap.inr ℝ ℝ E) := by
        rw [modelWithCornersSelf_prod]
        exact (hasMFDerivAt_const s x).prodMk (hasMFDerivAt_id x)
      exact DFunLike.congr_fun
        ((((hσ' i) (s, x)).mdifferentiableAt (by simp)).hasMFDerivAt.comp x h1).mfderiv w
    obtain ⟨w, hw⟩ := hind s hp.2 x hx fun i => v i - D i (c, 0)
    let w' : E := w
    refine ⟨(c, w'), DFunLike.congr_fun hd1 (c, w'), fun i hi => ?_⟩
    show D i (c, w') = v i
    have h2 : D i (0, w') = v i - D i (c, 0) := (hD i w').symm.trans (hw i hi)
    have h3 : D i (c, w') = D i (c, 0) + D i (0, w') := by rw [← map_add]; simp
    rw [h3, h2, add_sub_cancel]
  obtain ⟨X₀, -, V, O, hX₀, -, -, hV, hCV, hX₀u, hO⟩ :=
    exists_constrained_field hfst hσ' hC hZ hind'
  -- a field along the time alone
  let t : ∀ q : ℝ × M, Set (TangentSpace 𝓘(ℝ, ℝ × E) q) := fun q =>
    {v | mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) Prod.fst q v = (1 : ℝ) ∧
      mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) Prod.snd q v = (0 : E)}
  have ht : ∀ q, Convex ℝ (t q) := fun q v hv w hw a b _ _ hab => by
    refine ⟨?_, ?_⟩
    · rw [map_add, map_smul, map_smul, hv.1, hw.1]
      exact ((add_smul a b (1 : ℝ)).symm.trans (by rw [hab, one_smul]) :)
    · rw [map_add, map_smul, map_smul, hv.2, hw.2]
      exact ((add_smul a b (0 : E)).symm.trans (smul_zero _) :)
  obtain ⟨S, hS⟩ := exists_contMDiffSection_forall_mem_convex_of_local 𝓘(ℝ, ℝ × E)
    (n := (⊤ : ℕ∞)) (TangentSpace 𝓘(ℝ, ℝ × E) : ℝ × M → Type _) t ht fun p => by
    set φ := extChartAt 𝓘(ℝ, E) p.2
    set U₀ : Set (ℝ × M) := Prod.snd ⁻¹' φ.source
    have hU₀ : IsOpen U₀ := (isOpen_extChartAt_source p.2).preimage continuous_snd
    set G : ℝ × M → ℝ × E := fun q => (q.1, φ q.2)
    have hφ : ∀ q ∈ U₀, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ q.2 := fun q hq =>
      (contMDiffOn_extChartAt (n := ∞)).contMDiffAt
        ((chartAt E p.2).open_source.mem_nhds (by rwa [← extChartAt_source 𝓘(ℝ, E)]))
    have hG : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E) ∞ G U₀ := fun q hq =>
      (hfst.contMDiffAt.prodMk_space
        ((hφ q hq).comp q hsnd.contMDiffAt)).contMDiffWithinAt
    have hdG : ∀ q ∈ U₀, ∀ v, mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E) G q v =
        (mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) Prod.fst q v,
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ q.2 (mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) Prod.snd q v)) := by
      intro q hq v
      have h1 := ((hfst q).mdifferentiableAt (by simp)).hasMFDerivAt
      have h2 := ((hφ q hq).mdifferentiableAt (by simp)).hasMFDerivAt.comp q
        ((hsnd q).mdifferentiableAt (by simp)).hasMFDerivAt
      exact DFunLike.congr_fun (HasMFDerivAt.mfderiv
        (⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩ :
          HasMFDerivAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E) G q _)) v
    have hbij : ∀ q ∈ U₀, Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ q.2) := fun q hq =>
      (isInvertible_mfderiv_extChartAt hq).bijective
    have hsur : Surjective (mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E) G p) := by
      rintro ⟨a, b⟩
      obtain ⟨w, hw⟩ := (hbij p (mem_extChartAt_source p.2)).2 b
      have hd1 := mfderiv_fst (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, E)) (x := p)
      have hd2 := mfderiv_snd (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, E)) (x := p)
      rw [← modelWithCornersSelf_prod] at hd1 hd2
      let w' : E := w
      exact ⟨(a, w'), (hdG p (mem_extChartAt_source p.2) (a, w')).trans (Prod.ext
        (DFunLike.congr_fun hd1 (a, w'))
        ((congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ p.2) (DFunLike.congr_fun hd2 (a, w'))).trans hw))⟩
    obtain ⟨U, Y, hU, hpU, hUU, hY, hYG⟩ := exists_local_field_mfderiv_eq hU₀ hG
      (mem_extChartAt_source p.2) hsur ((1 : ℝ), (0 : E))
    refine ⟨U, hU.mem_nhds hpU, Y, hY, fun q hq => ?_⟩
    have h := (hdG q (hUU hq) (Y q)).symm.trans (hYG q hq)
    exact ⟨congrArg Prod.fst h, (hbij q (hUU hq)).1
      ((congrArg Prod.snd h).trans (map_zero (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ q.2)).symm)⟩
  -- the field
  obtain ⟨Kx, hKx, hLK, hKW⟩ := exists_compact_between hL hW hLW
  have hCV' : C ⊆ V ∩ Prod.snd ⁻¹' interior Kx := fun p hp => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp.1
    exact ⟨hCV hp, hLK (hZL i p hi hp.2)⟩
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I := 𝓘(ℝ, ℝ × E)) (n := ⊤) hC.isClosed (t := V ∩ Prod.snd ⁻¹' interior Kx)
    (by rwa [(hV.inter (isOpen_interior.preimage continuous_snd)).interior_eq])
  obtain ⟨KK, hKK, hKKs⟩ := exists_compact_superset
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 2)).prod hKx)
  obtain ⟨c, hc1, hc0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (I := 𝓘(ℝ, ℝ × E)) (n := ⊤) ((isCompact_Icc (a := (-1 : ℝ)) (b := 2)).prod hKx).isClosed hKKs
  let X : (q : ℝ × M) → TangentSpace 𝓘(ℝ, ℝ × E) q := fun q =>
    c q • (χ q • X₀ q + (1 - χ q) • S q)
  have hX : CMDiff ∞ (fun q ↦ (⟨q, X q⟩ : TangentBundle 𝓘(ℝ, ℝ × E) (ℝ × M))) :=
    c.contMDiff.smul_section ((χ.contMDiff.smul_section hX₀).add_section
      ((contMDiff_const.sub χ.contMDiff).smul_section S.contMDiff))
  have hX0 : ∀ q ∉ KK, X q = 0 := fun q hq => by simp [X, hc0 q hq]
  obtain ⟨Φ, hΦ0, hadd, hint, -⟩ := exists_flow_of_eq_zero hX hKK hX0
  have hΦ := contMDiff_flow_of_eq_zero hX hΦ0 hint hKK hX0
  have hΦc : Continuous fun p : ℝ × (ℝ × M) => Φ p.1 p.2 := hΦ.continuous
  -- off `Kx` nothing moves but the time
  have hoff : ∀ p : ℝ × M, p.2 ∉ Kx → ∀ r, (Φ r p).2 = p.2 := by
    intro p hp r
    set T := {r | (Φ r p).2 = p.2}
    have hγ : Continuous fun r => (Φ r p).2 :=
      (continuous_snd.comp (hΦc.comp (continuous_id.prodMk continuous_const)))
    have hop : IsOpen T := by
      refine isOpen_iff_mem_nhds.2 fun r hr => ?_
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
        (hγ.continuousAt.preimage_mem_nhds (hKx.isClosed.isOpen_compl.mem_nhds
          (show (Φ r p).2 ∈ Kxᶜ by rw [show (Φ r p).2 = p.2 from hr]; exact hp)))
      refine mem_of_superset (Metric.ball_mem_nhds r hδ) fun r' hr' => ?_
      refine Eq.trans ?_ hr
      refine eq_of_forall_smooth (E := E) fun f hf => ?_
      have hd : ∀ u ∈ Metric.ball r δ,
          HasDerivWithinAt (fun u => f (Φ u p).2) 0 (Metric.ball r δ) u := fun u hu => by
        refine (hasDerivAt_map_curve (hint p) (t := u) (G := fun q : ℝ × M => f q.2)
          (((hf.comp hsnd) (Φ u p)).mdifferentiableAt (by simp)) ?_).hasDerivWithinAt
        have hsplit := DFunLike.congr_fun (((hf _).mdifferentiableAt (by simp)).hasMFDerivAt.comp
          (Φ u p) ((hsnd _).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv (X (Φ u p))
        have hz : χ (Φ u p) = 0 := hχ0 _ fun h => hball hu (interior_subset h.2)
        refine hsplit.trans ((congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (Φ u p).2) ?_).trans
          (map_zero _))
        simp only [X, hz, zero_smul, zero_add, sub_zero, one_smul]
        refine (map_smul _ _ _).trans ?_
        exact (congrArg (HSMul.hSMul (α := ℝ) (β := E) (c (Φ u p))) (hS (Φ u p)).2).trans
          (smul_zero _)
      have h := (convex_ball r δ).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
        (fun u _ => by simp) (Metric.mem_ball_self hδ) hr'
      simpa [norm_le_zero_iff, sub_eq_zero] using h
    exact ((IsClopen.eq_univ ⟨isClosed_eq hγ continuous_const, hop⟩
      ⟨0, show (Φ 0 p).2 = p.2 by rw [hΦ0]⟩).ge (mem_univ r) :)
  have hin : ∀ p : ℝ × M, p.2 ∈ Kx → ∀ r, (Φ r p).2 ∈ Kx := fun p hp r => by
    by_contra h
    have := hoff _ h (-r)
    rw [← hadd, neg_add_cancel, hΦ0] at this
    exact h (this ▸ hp)
  -- on `Kx` time runs at unit speed
  have htime : ∀ p : ℝ × M, p.2 ∈ Kx → p.1 ∈ Icc (0 : ℝ) 1 → ∀ r, p.1 + r ∈ Icc (0 : ℝ) 1 →
      (Φ r p).1 = p.1 + r := by
    intro p hp hp1 r hr
    have hXt : ∀ q, mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) Prod.fst q (X q) = (c q : ℝ) := fun q => by
      simp only [X]
      rw [map_smul, map_add, map_smul, map_smul, (hS q).1]
      by_cases h : q ∈ V
      · rw [hX₀u q h]
        exact (show ∀ a b : ℝ, a * (b * 1 + (1 - b) * 1) = a from fun a b => by ring) _ _
      · rw [hχ0 q fun h' => h h'.1]
        simp only [zero_smul, zero_add, sub_zero]
        exact (show ∀ a : ℝ, a • (1 : ℝ) • (1 : ℝ) = a from fun a => by simp) _
    obtain ⟨Oc, hOc, hKOc, hc1'⟩ := mem_nhdsSet_iff_exists.1 hc1
    have h := map_curve_eq_add_smul (hint p) continuous_fst hOc
      (fun q hq => ⟨(hfst q).mdifferentiableAt (by simp), (hXt q).trans (hc1' hq)⟩)
      (a := -p.1) (b := 1 - p.1) (t₀ := 0) ⟨by linarith [hp1.1], by linarith [hp1.2]⟩
      (fun t ht he => hKOc ⟨?_, hin p hp t⟩) r ⟨by linarith [hr.1], by linarith [hr.2]⟩
    · simpa [hΦ0] using h
    · simp only [hΦ0, sub_zero, smul_eq_mul, mul_one] at he
      rw [mem_Icc, he]
      constructor <;> linarith [ht.1, ht.2]
  -- the curves keep the sets
  obtain ⟨O₁, hO₁, hCO₁, hO₁1⟩ := mem_nhdsSet_iff_exists.1 hχ1
  obtain ⟨O₂, hO₂, hCO₂, hO₂1⟩ := mem_nhdsSet_iff_exists.1 hc1
  have hCO : C ⊆ O₁ ∩ O₂ := fun p hp => ⟨hCO₁ hp,
    hCO₂ ⟨⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩, interior_subset (hCV' hp).2⟩⟩
  have hXO : ∀ q ∈ O₁ ∩ O₂, X q = X₀ q := fun q hq => by
    simp [X, show χ q = 1 from hO₁1 hq.1, show c q = 1 from hO₂1 hq.2]
  have hband : ∀ p ∈ C, ∀ r ∈ Icc (-p.1) (1 - p.1), ∀ i, Φ r p ∈ Z i ↔ p ∈ Z i := fun p hp r hr => by
    have h := mem_band_of_curve (J := (∅ : Set ι)) hfst hσ' hC hZ
      (fun i q hq hqi => hZ0 i q hqi hq.2) (fun q _ j hj => absurd hj (notMem_empty j))
      (fun q hq => ?_) (fun i q hq hqi => (hZloc i q hqi hq.2).mono fun y hy _ h => hy h)
      (V := V ∩ (O₁ ∩ O₂)) (W := fun i => O i ∩ (O₁ ∩ O₂)) (hV.inter (hO₁.inter hO₂))
      (subset_inter hCV hCO) (fun q hq => by rw [hXO q hq.2]; exact hX₀u q hq.1)
      (fun i => ⟨(hO i).1.inter (hO₁.inter hO₂),
        subset_inter (hO i).2.1 (inter_subset_left.trans hCO),
        fun q hq => by rw [hXO q hq.2]; exact (hO i).2.2 q hq.1⟩)
      (hint p) (by simpa only [hΦ0] using hp) r (by simpa only [hΦ0, zero_sub] using hr)
    · simpa only [hΦ0] using h.2.2
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hq.1
      exact (hZloc i q hi hq.2).mono fun y hy _ _ h => mem_iUnion.2 ⟨i, hy h⟩
  -- the diffeomorphisms
  let τ : ℝ → ℝ := fun t => max 0 (min 1 t)
  have hτ : ∀ t, τ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hΦt : ∀ t, ContMDiff 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E) ∞ (Φ t) := fun t =>
    hΦ.comp (contMDiff_const.prodMk contMDiff_id)
  let e : ℝ → (M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) := fun t =>
    { toFun := fun x => (Φ (τ t) (0, x)).2
      invFun := fun y => (Φ (-τ t) (τ t, y)).2
      left_inv := fun x => by
        by_cases hx : x ∈ Kx
        · have h1 : (Φ (τ t) (0, x)) = (τ t, (Φ (τ t) (0, x)).2) := Prod.ext
            ((htime (0, x) hx ⟨le_rfl, zero_le_one⟩ _ (by simpa using hτ t)).trans (zero_add _)) rfl
          simp only
          rw [← h1, ← hadd, neg_add_cancel, hΦ0]
        · simp only
          rw [hoff (0, x) hx, hoff (τ t, x) hx]
      right_inv := fun y => by
        by_cases hy : y ∈ Kx
        · have h1 : (Φ (-τ t) (τ t, y)) = (0, (Φ (-τ t) (τ t, y)).2) := Prod.ext
            ((htime (τ t, y) hy (hτ t) _ (by simp)).trans (add_neg_cancel _)) rfl
          simp only
          rw [← h1, ← hadd, add_neg_cancel, hΦ0]
        · simp only
          rw [hoff (τ t, y) hy, hoff (0, y) hy]
      contMDiff_toFun := hsnd.comp ((hΦt _).comp (hat 0))
      contMDiff_invFun := hsnd.comp ((hΦt _).comp (hat (τ t))) }
  refine ⟨e, continuous_snd.comp (hΦc.comp (Continuous.prodMk
      ((by fun_prop : Continuous τ).comp continuous_fst)
      (continuous_const.prodMk continuous_snd))),
    continuous_snd.comp (hΦc.comp (Continuous.prodMk
      ((by fun_prop : Continuous fun t => -τ t).comp continuous_fst)
      (((by fun_prop : Continuous τ).comp continuous_fst).prodMk continuous_snd))), fun x => ?_, fun t x hx => ?_,
    fun t ht i x => ?_⟩
  · show (Φ (τ 0) (0, x)).2 = x
    simp [τ, hΦ0]
  · exact hoff (0, x) (fun h => hx (hKW h)) _
  have hτt : τ t = t := by simp [τ, ht.1, ht.2]
  have he : e t x = (Φ t (0, x)).2 := by show (Φ (τ t) (0, x)).2 = _; rw [hτt]
  by_cases hx : x ∈ Kx
  · have h1 : Φ t (0, x) = (t, e t x) := Prod.ext
      ((htime (0, x) hx ⟨le_rfl, zero_le_one⟩ t (by simpa using ht)).trans (zero_add _)) he.symm
    constructor <;> intro h
    · have := hband (t, e t x) ⟨mem_iUnion.2 ⟨i, h⟩, ht⟩ (-t)
        ⟨le_rfl, by linarith⟩ i
      rw [← h1, ← hadd, neg_add_cancel, hΦ0] at this
      exact this.2 (h1 ▸ h)
    · have := hband (0, x) ⟨mem_iUnion.2 ⟨i, h⟩, le_rfl, zero_le_one⟩ t
        ⟨by linarith [ht.1], by linarith [ht.2]⟩ i
      rw [h1] at this
      exact this.2 h
  · rw [he, hoff (0, x) hx]
    refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      exact absurd (interior_subset (hLK (hZL i _ h (by first | exact ht | exact ⟨le_rfl, zero_le_one⟩)))) hx

end Canon

end
