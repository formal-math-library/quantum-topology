/-
A family of germs at the centre made the identity by a family of compactly supported
diffeomorphisms.
-/
import Canon.Lemmas.Manifold.GermExtension

/-!
# Families of germs

Let `g s`, `s ∈ ℝ`, be a family of germs at the origin of a finite-dimensional space which are
the identity for `s` near and beyond the ends of `[0, 1]` and have differentials that can be
joined straight to the identity through invertible maps.  Then a family of compactly
supported diffeomorphisms agrees with `g s` on a fixed ball for every `s` in `[0, 1]`.

Route: extend the straight homotopy from the identity to `(s, z) ↦ (s, g s z)` along
`[0, 1] × {0}` by `Manifold.exists_supportedFamily_extending`, which keeps every level of `s`.

## Main results

* `StableMappingClass.bijective_fderiv_prodMk_fst_iff`.
* `StableMappingClass.exists_family_eq_germ`.
-/

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The differential of a map preserving the first coordinate is bijective exactly when that of
its slice is injective. -/
theorem bijective_fderiv_prodMk_fst_iff {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {φ : P × E → E} {q : P × E} (hφ : DifferentiableAt ℝ φ q) :
    Bijective (fderiv ℝ (fun q' => (q'.1, φ q')) q) ↔
      Injective (fderiv ℝ (fun z => φ (q.1, z)) q.2) := by
  have hd : HasFDerivAt (fun q' => (q'.1, φ q'))
      ((ContinuousLinearMap.fst ℝ P E).prod (fderiv ℝ φ q)) q :=
    hasFDerivAt_fst.prodMk hφ.hasFDerivAt
  have hs : HasFDerivAt (fun z => φ (q.1, z))
      ((fderiv ℝ φ q).comp (ContinuousLinearMap.inr ℝ P E)) q.2 :=
    HasFDerivAt.comp (g := φ) (f := fun z => (q.1, z)) q.2 hφ.hasFDerivAt
      (hasFDerivAt_prodMk_right q.1 q.2)
  rw [hd.fderiv, hs.fderiv]
  set L := fderiv ℝ φ q
  have hiff : Injective ((ContinuousLinearMap.fst ℝ P E).prod L) ↔
      Injective (L.comp (ContinuousLinearMap.inr ℝ P E)) := by
    rw [injective_iff_map_eq_zero, injective_iff_map_eq_zero]
    constructor
    · intro h v hv
      exact congrArg Prod.snd (h (0, v) (Prod.ext rfl hv))
    · rintro h ⟨a, v⟩ hv
      have ha : a = 0 := congrArg Prod.fst hv
      subst ha
      rw [h v (congrArg Prod.snd hv)]
      rfl
  exact ⟨fun h => hiff.1 h.1, fun h => ⟨hiff.2 h,
    (LinearMap.injective_iff_surjective
      (f := ((ContinuousLinearMap.fst ℝ P E).prod L).toLinearMap)).1 (hiff.2 h)⟩⟩

/-- **A family of germs as a family of compactly supported diffeomorphisms.** -/
theorem exists_family_eq_germ {g : ℝ × E → E} {W : Set (ℝ × E)} (hW : IsOpen W)
    (hg : ContDiffOn ℝ ∞ g W) (h0W : ∀ s ∈ Icc (0 : ℝ) 1, (s, 0) ∈ W) {a b r : ℝ} (ha : 0 < a)
    (hb : b < 1) (hr : 0 < r)
    (hfix : ∀ s z, s ≤ a ∨ b ≤ s → ‖z‖ < r → (s, z) ∈ W → g (s, z) = z)
    (hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      Injective (fun v : E => (1 - u) • v + u • fderiv ℝ (fun z => g (s, z)) 0 v)) :
    ∃ (Θ Θ' : ℝ → E → E) (δ : ℝ) (C : Set E), 0 < δ ∧ δ ≤ r ∧ IsCompact C ∧
      ContDiff ℝ ∞ (uncurry Θ) ∧ ContDiff ℝ ∞ (uncurry Θ') ∧
      (∀ s z, Θ' s (Θ s z) = z ∧ Θ s (Θ' s z) = z) ∧
      (∀ s, ∀ z ∉ C, Θ s z = z ∧ Θ' s z = z) ∧ (∀ s, s ∉ Ioo (0 : ℝ) 1 → ∀ z, Θ s z = z) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, ‖z‖ < δ → Θ s z = g (s, z) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  -- the homotopy, with its parameter as a coordinate
  set φ : (ℝ × ℝ) × E → E := fun q => (1 - q.1.1) • q.2 + q.1.1 • g (q.1.2, q.2) with hφdef
  set W' : Set ((ℝ × ℝ) × E) := {q | (q.1.2, q.2) ∈ W} with hW'def
  have hW' : IsOpen W' :=
    hW.preimage ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hφ : ContDiffOn ℝ ∞ φ W' :=
    ((contDiff_const.sub (contDiff_fst.comp contDiff_fst)).contDiffOn.smul
      contDiff_snd.contDiffOn).add ((contDiff_fst.comp contDiff_fst).contDiffOn.smul
        (hg.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd).contDiffOn fun _ h => h))
  set Φ : (ℝ × ℝ) × E → (ℝ × ℝ) × E := fun q => (q.1, φ q) with hΦdef
  have hΦ : ∀ q ∈ W', ContDiffAt ℝ ∞ Φ q := fun q hq =>
    contDiffAt_fst.prodMk (hφ.contDiffAt (hW'.mem_nhds hq))
  have hφd : ∀ q ∈ W', DifferentiableAt ℝ φ q := fun q hq =>
    (hφ.contDiffAt (hW'.mem_nhds hq)).differentiableAt (by simp)
  set K₀ : Set ((ℝ × ℝ) × E) := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ {(0 : E)} with hK₀def
  have hK₀ : IsCompact K₀ := (isCompact_Icc.prod isCompact_Icc).prod isCompact_singleton
  have hK₀W : K₀ ⊆ W' := by
    rintro ⟨⟨u, s⟩, z⟩ ⟨⟨-, hs⟩, hz⟩
    rw [mem_singleton_iff] at hz
    subst hz
    exact h0W s hs
  have hbij₀ : ∀ q ∈ K₀, Bijective (fderiv ℝ Φ q) := by
    rintro ⟨⟨u, s⟩, z⟩ ⟨⟨hu, hs⟩, hz⟩
    rw [mem_singleton_iff] at hz
    subst hz
    refine (bijective_fderiv_prodMk_fst_iff (hφd ((u, s), 0) (h0W s hs))).2 ?_
    have hgd : HasFDerivAt (fun z => g (s, z)) (fderiv ℝ (fun z => g (s, z)) 0) 0 :=
      (DifferentiableAt.comp (0 : E) (f := fun z => (s, z)) (g := g)
        ((hg.contDiffAt (hW.mem_nhds (h0W s hs))).differentiableAt (by simp))
        (differentiableAt_const s |>.prodMk differentiableAt_id)).hasFDerivAt
    have hd : HasFDerivAt (fun z => φ ((u, s), z))
        ((1 - u) • ContinuousLinearMap.id ℝ E + u • fderiv ℝ (fun z => g (s, z)) 0) 0 :=
      ((hasFDerivAt_id (0 : E)).const_smul (1 - u)).add (hgd.const_smul u)
    rw [hd.fderiv]
    exact hder s hs u hu
  have hloc : ∀ q ∈ W', Bijective (fderiv ℝ Φ q) →
      IsLocalDiffeomorphAt 𝓘(ℝ, (ℝ × ℝ) × E) 𝓘(ℝ, (ℝ × ℝ) × E) ∞ Φ q := fun q hq h => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ (by rw [mfderiv_eq_fderiv]; exact h)
    filter_upwards [hW'.mem_nhds hq] with z hz using (hΦ z hz).contMDiffAt
  obtain ⟨T, hT, hTinj⟩ := InjOn.exists_mem_nhdsSet (f := Φ) (s := K₀) (by
      rintro ⟨p, z⟩ ⟨-, hz⟩ ⟨p', z'⟩ ⟨-, hz'⟩ h
      rw [mem_singleton_iff] at hz hz'
      subst hz hz'
      obtain rfl : p = p' := congrArg Prod.fst h
      rfl) hK₀ (fun q hq => (hΦ q (hK₀W hq)).continuousAt) fun q hq => by
    obtain ⟨e, hqe, he⟩ := hloc q (hK₀W hq) (hbij₀ q hq)
    exact ⟨e.source, e.open_source.mem_nhds hqe,
      fun x hx y hy h => e.injOn hx hy (by rwa [← he hx, ← he hy])⟩
  set W₁ : Set ((ℝ × ℝ) × E) := {q | q ∈ W' ∧
    IsLocalDiffeomorphAt 𝓘(ℝ, (ℝ × ℝ) × E) 𝓘(ℝ, (ℝ × ℝ) × E) ∞ Φ q} with hW₁def
  have hW₁ : IsOpen W₁ := hW'.inter (isOpen_iff_mem_nhds.2 fun y hy => by
    obtain ⟨e, hye, he⟩ := hy
    exact mem_of_superset (e.open_source.mem_nhds hye) fun z hz => ⟨e, hz, he⟩)
  obtain ⟨A, B, -, hB, hA, hB0, hAB⟩ := generalized_tube_lemma
    (isCompact_Icc.prod isCompact_Icc) isCompact_singleton (isOpen_interior.inter hW₁)
    (show K₀ ⊆ interior T ∩ W₁ from fun q hq =>
      ⟨subset_interior_iff_mem_nhdsSet.2 hT hq, hK₀W hq, hloc q (hK₀W hq) (hbij₀ q hq)⟩)
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhds_iff.1 (hB.mem_nhds (hB0 rfl))
  set δ₀ : ℝ := min δ₁ r / 2 with hδ₀def
  have hδ₀ : 0 < δ₀ := half_pos (lt_min hδ₁ hr)
  have htube : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : E, ‖z‖ ≤ δ₀ →
      ((u, s), z) ∈ interior T ∧ ((u, s), z) ∈ W₁ := fun u hu s hs z hz =>
    hAB ⟨hA ⟨hu, hs⟩, hball (mem_ball_zero_iff.2 (by
      have := min_le_left δ₁ r
      linarith))⟩
  -- the extension
  set f : ℝ → ℝ × E → ℝ × E := fun u q => (q.1, φ ((u, q.1), q.2)) with hfdef
  have hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ W) :=
    (contDiff_fst.comp contDiff_snd).contDiffOn.prodMk (hφ.comp
      ((contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk
        (contDiff_snd.comp contDiff_snd)).contDiffOn fun q hq => hq.2)
  set K : Set (ℝ × E) := Icc (0 : ℝ) 1 ×ˢ closedBall (0 : E) δ₀ with hKdef
  have hKW : K ⊆ W := fun q hq =>
    (htube 0 (left_mem_Icc.2 zero_le_one) q.1 hq.1 q.2 (mem_closedBall_zero_iff.1 hq.2)).2.1
  set V : Set (ℝ × E) := (Iio a ∪ Ioi b) ×ˢ ball (0 : E) r with hVdef
  obtain ⟨Θ, τ, hΘ, hsides, -, -, hτ1, -, hag⟩ :=
    Manifold.exists_supportedFamily_extending (isCompact_Icc.prod (isCompact_closedBall _ _))
      hW hKW hf (fun q _ => by simp [f, φ]) (isOpen_Ioo.prod isOpen_univ)
      ((isOpen_Iio.union isOpen_Ioi).prod isOpen_ball) (V := V) (O := Ioo (0 : ℝ) 1 ×ˢ univ)
      (fun u q hq => by
        obtain ⟨⟨hs, hz⟩, hqW⟩ := hq
        have h := hfix q.1 q.2 (hs.imp le_of_lt le_of_lt) (mem_ball_zero_iff.1 hz) hqW
        refine Prod.ext rfl ?_
        show (1 - u) • q.2 + u • g (q.1, q.2) = q.2
        rw [h, ← add_smul, sub_add_cancel, one_smul])
      (fun u hu q hq q' hq' h => by
        have h' := hTinj (interior_subset (htube u hu q.1 hq.1 q.2
            (mem_closedBall_zero_iff.1 hq.2)).1)
          (interior_subset (htube u hu q'.1 hq'.1 q'.2 (mem_closedBall_zero_iff.1 hq'.2)).1)
          (Prod.ext (Prod.ext rfl (congrArg Prod.fst h :)) (congrArg Prod.snd h :))
        exact Prod.ext (congrArg (fun x => x.1.2) h') (congrArg (fun x => x.2) h'))
      (fun u hu q hq => by
        obtain ⟨hqW, hd⟩ := (htube u hu q.1 hq.1 q.2 (mem_closedBall_zero_iff.1 hq.2)).2
        have h1 : Bijective (fderiv ℝ Φ ((u, q.1), q.2)) := by
          have := (hd.mfderivToContinuousLinearEquiv (by simp)).bijective
          rwa [show ⇑(hd.mfderivToContinuousLinearEquiv (by simp)) = ⇑(fderiv ℝ Φ ((u, q.1), q.2))
            from by rw [← mfderiv_eq_fderiv]; rfl] at this
        have h2 := (bijective_fderiv_prodMk_fst_iff (hφd _ hqW)).1 h1
        exact (bijective_fderiv_prodMk_fst_iff (φ := fun q' : ℝ × E => φ ((u, q'.1), q'.2))
          (DifferentiableAt.comp q (f := fun q' : ℝ × E => ((u, q'.1), q'.2)) (g := φ)
            (hφd ((u, q.1), q.2) hqW)
            (((differentiableAt_const u).prodMk differentiableAt_fst).prodMk
              differentiableAt_snd))).2 h2)
      (fun u _ q hq => by
        by_cases h : q.1 ∈ Ioo (0 : ℝ) 1
        · exact Or.inl ⟨h, mem_univ _⟩
        · refine Or.inr ⟨?_, mem_ball_zero_iff.2 (by
            have := min_le_right δ₁ r
            have := mem_closedBall_zero_iff.1 hq.2
            linarith)⟩
          rcases not_and_or.1 h with h | h
          · exact Or.inl (lt_of_le_of_lt (not_lt.1 h) ha)
          · exact Or.inr (lt_of_lt_of_le hb (not_lt.1 h)))
  -- the levels are kept
  have hlev : ∀ q : ℝ × E, (Θ 1 q).1 = q.1 := fun q => by
    have h := hsides (ContinuousLinearMap.fst ℝ ℝ E) q.1 (1, 0) rfl
      (by
        refine mul_le_one₀ (ContinuousLinearMap.norm_fst_le ℝ ℝ E) (norm_nonneg _) ?_
        simp) (fun _ _ _ _ => Iff.rfl) 1 q
    rw [ContinuousLinearMap.coe_fst', sub_self, sign_zero, sign_eq_zero_iff, sub_eq_zero] at h
    exact h
  obtain ⟨-, -, ⟨Θi, hΘi, hinv⟩, C, hC, hCO, hid⟩ := id hΘ
  obtain ⟨δ₂, hδ₂, hδΘ⟩ : ∃ δ₂ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : E, ‖z‖ < δ₂ →
      Θ 1 (s, z) = f 1 (s, z) := by
    obtain ⟨A', B', -, hB', hA', hB0', hAB'⟩ := generalized_tube_lemma
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (isCompact_singleton (x := (0 : E)))
      (isOpen_interior (s := {q : ℝ × E | Θ 1 q = f 1 q})) (by
        rintro ⟨s, z⟩ ⟨hs, hz⟩
        rw [mem_singleton_iff] at hz
        subst hz
        have h1 : ∀ᶠ q in 𝓝 ((s, 0) : ℝ × E), ∀ t, Θ t q = f (τ t) q :=
          eventually_nhdsSet_iff_forall.1 hag _ ⟨hs, mem_closedBall_self hδ₀.le⟩
        refine mem_interior_iff_mem_nhds.2 ?_
        filter_upwards [h1] with q hq
        show Θ 1 q = f 1 q
        rw [hq 1, hτ1])
    obtain ⟨δ₂, hδ₂, h⟩ := Metric.mem_nhds_iff.1 (hB'.mem_nhds (hB0' rfl))
    exact ⟨δ₂, hδ₂, fun s hs z hz => show (s, z) ∈ {q | Θ 1 q = f 1 q} from
      interior_subset (hAB' ⟨hA' hs, h (mem_ball_zero_iff.2 hz)⟩)⟩
  refine ⟨fun s z => (Θ 1 (s, z)).2, fun s z => (Θi 1 (s, z)).2, min δ₂ r, Prod.snd '' C,
    lt_min hδ₂ hr, min_le_right _ _, hC.image continuous_snd,
    contDiff_snd.comp ((hΘ.contDiff 1).comp (contDiff_fst.prodMk contDiff_snd)),
    contDiff_snd.comp (hΘi.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd))),
    fun s z => ?_, fun s z hz => ?_, fun s hs z => ?_, fun s hs z hz => ?_⟩
  · have hlev' : ∀ q : ℝ × E, (Θi 1 q).1 = q.1 := fun q => by
      have := hlev (Θi 1 q)
      rw [(hinv 1 q).2] at this
      exact this.symm
    constructor
    · show (Θi 1 (s, (Θ 1 (s, z)).2)).2 = z
      rw [show (s, (Θ 1 (s, z)).2) = Θ 1 (s, z) from Prod.ext (hlev (s, z)).symm rfl,
        (hinv 1 _).1]
    · show (Θ 1 (s, (Θi 1 (s, z)).2)).2 = z
      rw [show (s, (Θi 1 (s, z)).2) = Θi 1 (s, z) from Prod.ext (hlev' (s, z)).symm rfl,
        (hinv 1 _).2]
  · have h1 : Θ 1 (s, z) = (s, z) := hid 1 _ fun h => hz ⟨_, h, rfl⟩
    refine ⟨congrArg Prod.snd h1, ?_⟩
    show (Θi 1 (s, z)).2 = z
    rw [← h1, (hinv 1 _).1]
  · exact congrArg Prod.snd (hΘ.eq_of_notMem 1 fun h => hs h.1)
  · have h := hδΘ s hs z (hz.trans_le (min_le_left _ _))
    simp only [h, f, φ, sub_self, zero_smul, zero_add, one_smul]

end StableMappingClass
