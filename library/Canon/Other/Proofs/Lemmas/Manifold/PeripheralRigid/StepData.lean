import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SurfaceSlab
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.PullbackLabels
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.Collar

/-!
# The prescribed trace of a surface step

A map of the boundaries that is smooth near the boundary pulls the slab of a surface of the second
manifold back to a strip along curves in the boundary of the first, thickened along a collar, with
a smooth height, and pulls labels on the two sides back to labels of the boundary off the curves
and of the strip, as the construction of a surface with prescribed trace takes them.

## Main results

* `Canon.exists_traceData`
-/

noncomputable section

open Set Filter Metric Topology
open scoped Manifold ContDiff
open Path.Homotopic (Quotient)

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {M' : Type*} [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace 3) M'] {A A' V : Type*} [TopologicalSpace A]
  [TopologicalSpace A']

/-- A surface with its slab and labels of its two sides give, along a boundary correspondence
that is smooth near the boundary, a strip, height and labels prescribing a trace in the first
manifold: on the boundary they are the ones of the surface read through the correspondence. -/
theorem exists_traceData [CompactSpace M] [T2Space M] [T2Space M'] {S' : Set M'}
    (D : CutFrame S') (hS' : IsCompact S') {i : C(A, M)} (hi : IsEmbedding i)
    (hrange : range i = manifoldBoundary 3 M) {i' : C(A', M')} (hi' : IsEmbedding i')
    (hrange' : range i' = manifoldBoundary 3 M') (b : A ≃ₜ A') {bM : M → M'} {O : Set M}
    (hbdO : manifoldBoundary 3 M ⊆ O)
    (hbs : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ bM O) (hbM : ∀ a, bM (i a) = i' (b a))
    (Θ : BoundaryPathIso i i' (b : C(A, A'))) (a₀ : A)
    {act : FundamentalGroup M' (i' (b a₀)) → V → V} (La' Lb' : Labelling act (range D.slab))
    (L₀' : Labelling act (manifoldBoundary 3 M' \ {y ∈ range D.slab | D.level y = 0}))
    (hLa' : ∀ y hy₀ (hy : y ∈ range D.slab), D.level y < 0 →
      ∀ q, L₀'.toFun y hy₀ q = La'.toFun y hy q)
    (hLb' : ∀ y hy₀ (hy : y ∈ range D.slab), 0 < D.level y →
      ∀ q, L₀'.toFun y hy₀ q = Lb'.toFun y hy q)
    {P : V → V → Prop} (hab' : ∀ y hy q, P (La'.toFun y hy q) (Lb'.toFun y hy q)) :
    ∃ (U : Set M) (σ : M → ℝ) (δ : ℝ), IsOpen U ∧ ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ σ U ∧
      (∀ x ∈ U, σ x ∈ Ioo (-1) 1) ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧
      IsCompact {x ∈ U ∩ manifoldBoundary 3 M | |σ x| ≤ δ} ∧
      (∀ x ∈ U ∩ manifoldBoundary 3 M, |σ x| < δ → ∀ W : Set M, IsOpen W → x ∈ W →
        ∃ u ∈ W ∩ manifoldBoundary 3 M, ∃ v ∈ W ∩ manifoldBoundary 3 M, σ u < σ x ∧ σ x < σ v) ∧
      (∀ a, i a ∈ U ↔ i' (b a) ∈ range D.slab) ∧ (∀ a, σ (i a) = D.level (i' (b a)) / 3) ∧
      ∃ (La Lb : Labelling (fun g v => act (Θ.groupEquiv a₀ g) v) U)
        (L₀ : Labelling (fun g v => act (Θ.groupEquiv a₀ g) v)
          (manifoldBoundary 3 M \ {x ∈ U | σ x = 0})),
        (∀ x hx p, P (La.toFun x hx p) (Lb.toFun x hx p)) ∧
        (∀ x hx₀ (hx : x ∈ U), σ x < 0 → ∀ p, L₀.toFun x hx₀ p = La.toFun x hx p) ∧
        (∀ x hx₀ (hx : x ∈ U), 0 < σ x → ∀ p, L₀.toFun x hx₀ p = Lb.toFun x hx p) ∧
        (∀ a (ha : i a ∈ U) (ha' : i' (b a) ∈ range D.slab) (p : Quotient (i a₀) (i a)),
          La.toFun (i a) ha p = La'.toFun (i' (b a)) ha' (Θ.toEquiv a₀ a p) ∧
            Lb.toFun (i a) ha p = Lb'.toFun (i' (b a)) ha' (Θ.toEquiv a₀ a p)) ∧
        ∀ a (ha : i a ∈ manifoldBoundary 3 M \ {x ∈ U | σ x = 0})
          (ha' : i' (b a) ∈ manifoldBoundary 3 M' \ {y ∈ range D.slab | D.level y = 0})
          (p : Quotient (i a₀) (i a)),
          L₀.toFun (i a) ha p = L₀'.toFun (i' (b a)) ha' (Θ.toEquiv a₀ a p) := by
  classical
  have hiT : ∀ a, i a ∈ manifoldBoundary 3 M := fun a => hrange ▸ mem_range_self a
  obtain ⟨c, ρ, τ, -, hc, hTc, -⟩ := IsSmoothTwoSidedSurface.exists_boundaryCollar
    (M := M) (S := ∅) (U := ∅) (f := fun _ => (0 : ℝ)) isClosed_empty isOpen_empty
    contMDiffOn_const (by simp) (fun x hx => hx.elim)
  have hρT : MapsTo ρ (range c) (manifoldBoundary 3 M) := by
    rintro _ ⟨q, rfl⟩
    rw [hc.proj_apply]
    exact q.1.2
  have hρc : ContinuousOn ρ (range c) := hc.smooth_proj.continuousOn
  have hρi : ∀ a, ρ (i a) = i a := fun a => by
    exact (congrArg ρ (hc.apply_zero ⟨i a, hiT a⟩).symm).trans (hc.proj_apply _)
  have hcomp : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ (fun x => bM (ρ x)) (range c) :=
    hbs.comp hc.smooth_proj fun x hx => hbdO (hρT hx)
  set U : Set M := range c ∩ (fun x => bM (ρ x)) ⁻¹' range D.slab with hUdef
  have hU : IsOpen U := hcomp.continuousOn.isOpen_inter_preimage hc.isOpenEmbedding.isOpen_range
    D.isOpenEmbedding.isOpen_range
  set σ : M → ℝ := fun x => D.level (bM (ρ x)) / 3 with hσdef
  have hmemU : ∀ a, i a ∈ U ↔ i' (b a) ∈ range D.slab := fun a => by
    show i a ∈ range c ∧ bM (ρ (i a)) ∈ range D.slab ↔ _
    rw [hρi, hbM]
    exact and_iff_right (hTc (hiT a))
  have hσi : ∀ a, σ (i a) = D.level (i' (b a)) / 3 := fun a => by
    show D.level (bM (ρ (i a))) / 3 = _
    rw [hρi, hbM]
  have hlev : ∀ y ∈ range D.slab, D.level y ∈ Ioo (-3 : ℝ) 3 := by
    rintro _ ⟨q, rfl⟩
    rw [D.level_slab]
    exact q.2.2
  refine ⟨U, σ, 1 / 2, hU, ?_, fun x hx => ?_, one_half_pos, le_rfl, ?_, ?_, hmemU, hσi, ?_⟩
  · exact ((D.smooth_level.comp (hcomp.mono inter_subset_left) fun x hx => hx.2).div_const 3)
  · have := hlev _ hx.2
    exact ⟨by simp only [hσdef]; linarith [this.1], by simp only [hσdef]; linarith [this.2]⟩
  · -- the closed strip is compact
    have : CompactSpace S' := isCompact_iff_compactSpace.1 hS'
    let e : S' × Icc (-(3 / 2) : ℝ) (3 / 2) → M' := fun q =>
      D.slab (q.1, ⟨q.2, by constructor <;> linarith [q.2.2.1, q.2.2.2]⟩)
    have hK : IsCompact (range e) :=
      isCompact_range (D.isOpenEmbedding.continuous.comp (continuous_fst.prodMk
        ((continuous_subtype_val.comp continuous_snd).subtype_mk _)))
    have hA : IsCompact {a | i' (b a) ∈ range e} := by
      have : CompactSpace A := by
        have h := hrange ▸ (isClosed_manifoldBoundary (n := 3) (M := M)).isCompact
        exact ⟨hi.isCompact_iff.2 (by simpa [image_univ] using h)⟩
      exact (hK.isClosed.preimage (i'.continuous.comp b.continuous)).isCompact
    convert hA.image i.continuous using 1
    ext x
    constructor
    · rintro ⟨⟨hxU, hxT⟩, hx⟩
      obtain ⟨a, rfl⟩ := hrange.ge hxT
      obtain ⟨q, hq⟩ := (hmemU a).1 hxU
      rw [hσi, ← hq, D.level_slab, abs_le] at hx
      exact ⟨a, ⟨(q.1, ⟨q.2, by constructor <;> linarith [hx.1, hx.2]⟩), hq⟩, rfl⟩
    · rintro ⟨a, ⟨q, hq⟩, rfl⟩
      have hm : i' (b a) ∈ range D.slab := ⟨_, hq⟩
      refine ⟨⟨(hmemU a).2 hm, hiT a⟩, ?_⟩
      rw [hσi, ← hq, D.level_slab, abs_le]
      constructor <;> linarith [q.2.2.1, q.2.2.2]
  · -- the height takes smaller and larger values near each point of the strip
    rintro x ⟨hxU, hxT⟩ hx W hW hxW
    obtain ⟨a, rfl⟩ := hrange.ge hxT
    obtain ⟨⟨s, t⟩, hst⟩ := (hmemU a).1 hxU
    have hsT : (s : M') ∈ manifoldBoundary 3 M' :=
      (D.slab_mem_boundary (s, t)).1 (hst ▸ hrange' ▸ mem_range_self (b a))
    obtain ⟨W', hW', hWW'⟩ := hi'.isInducing.isOpen_iff.1
      (b.isOpenMap _ (hW.preimage i.continuous))
    have hmem : i' (b a) ∈ W' := by
      rw [← mem_preimage, hWW']
      exact mem_image_of_mem b hxW
    have hev : ∀ᶠ r in 𝓝 t, D.slab (s, r) ∈ W' :=
      (D.isOpenEmbedding.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
        (hW'.mem_nhds (show D.slab (s, t) ∈ W' by rw [hst]; exact hmem))
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hnear : ∀ r : ℝ, |r - t| < η → r ∈ Ioo (-3 : ℝ) 3 →
        ∃ u ∈ W ∩ manifoldBoundary 3 M, σ u = r / 3 := by
      intro r hr hr3
      have hW'r : D.slab (s, ⟨r, hr3⟩) ∈ W' := hball hr
      obtain ⟨a', ha'⟩ := hrange'.ge ((D.slab_mem_boundary (s, ⟨r, hr3⟩)).2 hsT)
      obtain ⟨u, hu, hua⟩ := hWW'.le (show i' a' ∈ W' from ha' ▸ hW'r)
      refine ⟨i u, ⟨hu, hiT u⟩, ?_⟩
      rw [hσi, hua, ha', D.level_slab]
    have ht : |(t : ℝ) / 3| < 1 / 2 := by
      rw [← D.level_slab (s, t), hst, ← hσi]
      exact hx
    rw [abs_lt] at ht
    obtain ⟨u, hu, hσu⟩ := hnear (t - min (η / 2) 1)
      (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos (lt_min (half_pos hη) one_pos)]
          exact (min_le_left _ _).trans_lt (half_lt_self hη))
      ⟨by linarith [min_le_right (η / 2) 1, ht.1],
        by linarith [lt_min (half_pos hη) one_pos, t.2.2]⟩
    obtain ⟨v, hv, hσv⟩ := hnear (t + min (η / 2) 1)
      (by rw [add_sub_cancel_left, abs_of_pos (lt_min (half_pos hη) one_pos)]
          exact (min_le_left _ _).trans_lt (half_lt_self hη))
      ⟨by linarith [lt_min (half_pos hη) one_pos, t.2.1],
        by linarith [min_le_right (η / 2) 1, ht.2]⟩
    have h0 : σ (i a) = (t : ℝ) / 3 := by rw [hσi, ← hst, D.level_slab]
    exact ⟨u, hu, v, hv, by rw [hσu, h0]; linarith [lt_min (half_pos hη) one_pos],
      by rw [hσv, h0]; linarith [lt_min (half_pos hη) one_pos]⟩
  -- the strip retreats along the collar to its boundary part
  set Wb : Set M := i '' {a | i' ((b : C(A, A')) a) ∈ range D.slab}
  let e := hc.isOpenEmbedding.isEmbedding.toHomeomorph
  let push : unitInterval → range c → M := fun s x =>
    c ((e.symm x).1, ⟨(1 - s) * (e.symm x).2, mul_nonneg (by linarith [s.2.2]) (e.symm x).2.2.1,
      (mul_le_of_le_one_left (e.symm x).2.2.1 (by linarith [s.2.1])).trans_lt (e.symm x).2.2.2⟩)
  have hpush : Continuous fun q : unitInterval × range c => push q.1 q.2 :=
    hc.isOpenEmbedding.continuous.comp
      ((continuous_fst.comp (e.symm.continuous.comp continuous_snd)).prodMk
        (Continuous.subtype_mk (((continuous_const.sub
          (continuous_subtype_val.comp continuous_fst)).mul (continuous_subtype_val.comp
            (continuous_snd.comp (e.symm.continuous.comp continuous_snd))))) _))
  have hce : ∀ x : range c, c (e.symm x) = x := fun x =>
    congrArg Subtype.val (e.apply_symm_apply x)
  have hρe : ∀ x : range c, ρ x = ((e.symm x).1 : M) := fun x => by
    rw [← hce x, hc.proj_apply]
  have hpush0 : ∀ x : range c, push 0 x = x := fun x => by
    refine Eq.trans ?_ (hce x)
    exact congrArg c (Prod.ext rfl (Subtype.ext (by simp)))
  have hpush1 : ∀ x : range c, push 1 x = ρ x := fun x => by
    rw [hρe, ← hc.apply_zero (e.symm x).1]
    exact congrArg c (Prod.ext rfl (Subtype.ext (by simp)))
  have hpushU : ∀ (s : unitInterval) (x : range c), (x : M) ∈ U → push s x ∈ U := fun s x hx =>
    ⟨mem_range_self _, by
      show bM (ρ (push s x)) ∈ range D.slab
      rw [show ρ (push s x) = ρ x from (hc.proj_apply _).trans (hρe x).symm]
      exact hx.2⟩
  have hρW : ∀ x ∈ U, ρ x ∈ Wb := fun x hx => by
    obtain ⟨a, ha⟩ := hrange.ge (hρT hx.1)
    refine ⟨a, ?_, ha⟩
    show i' (b a) ∈ range D.slab
    rw [← hbM, ha]
    exact hx.2
  have h₁ : ∀ x ∈ U, ∃ y ∈ Wb, ∃ η : Path x y, ∀ t, η t ∈ U := fun x hx =>
    ⟨ρ x, hρW x hx,
      ⟨⟨fun s => push s ⟨x, hx.1⟩, hpush.comp (continuous_id.prodMk continuous_const)⟩,
      hpush0 _, hpush1 _⟩, fun s => hpushU s _ hx⟩
  have h₂ : ∀ (x y : M), x ∈ Wb → y ∈ Wb → ∀ ζ : Path x y, (∀ t, ζ t ∈ U) →
      ∃ ζ' : Path x y, (∀ t, ζ' t ∈ Wb) ∧ ζ.Homotopic ζ' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨a', ha', rfl⟩ ζ hζ
    have hend : ∀ (a : A) (s : unitInterval), push s ⟨i a, hTc (hiT a)⟩ = i a := fun a s => by
      have he : e.symm ⟨i a, hTc (hiT a)⟩ = (⟨i a, hiT a⟩, ⟨0, by simp⟩) :=
        e.symm_apply_eq.2 (Subtype.ext (hc.apply_zero ⟨i a, hiT a⟩).symm)
      refine Eq.trans (congrArg c (Prod.ext ?_ (Subtype.ext ?_))) (hc.apply_zero ⟨i a, hiT a⟩)
      · rw [he]
      · rw [he]; simp
    let g : C(unitInterval, range c) := ⟨fun t => ⟨ζ t, (hζ t).1⟩, ζ.continuous.subtype_mk _⟩
    let ζ' : Path (i a) (i a') := ⟨⟨fun t => ρ (ζ t),
      hρc.comp_continuous ζ.continuous fun t => (hζ t).1⟩,
      by show ρ (ζ 0) = _; rw [ζ.source, hρi], by show ρ (ζ 1) = _; rw [ζ.target, hρi]⟩
    refine ⟨ζ', fun t => hρW _ (hζ t), ⟨?_⟩⟩
    exact
      { toFun := fun q => push q.1 (g q.2)
        continuous_toFun := hpush.comp (continuous_fst.prodMk (g.continuous.comp continuous_snd))
        map_zero_left := fun t => hpush0 _
        map_one_left := fun t => hpush1 _
        prop' := fun s t ht => by
          rcases ht with rfl | rfl
          · show push s (g 0) = ζ 0
            rw [ζ.source, show g 0 = ⟨i a, hTc (hiT a)⟩ from Subtype.ext ζ.source, hend]
          · show push s (g 1) = ζ 1
            rw [ζ.target, show g 1 = ⟨i a', hTc (hiT a')⟩ from Subtype.ext ζ.target, hend] }
  let ext := fun L' : Labelling act (range D.slab) => (Θ.pullLabels hi a₀ L').extend h₁ h₂
  have hext : ∀ (L' : Labelling act (range D.slab)) a (ha : i a ∈ U)
      (ha' : i' (b a) ∈ range D.slab) (p : Quotient (i a₀) (i a)),
      (ext L').toFun (i a) ha p = L'.toFun (i' (b a)) ha' (Θ.toEquiv a₀ a p) := by
    intro L' a ha ha' p
    rw [Labelling.extend_apply _ h₁ h₂ ha (mem_image_of_mem i ha') p (Path.refl _) fun _ => ha,
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]
    exact Θ.pullLabels_apply hi a₀ L' ha' p
  have hsub : manifoldBoundary 3 M \ {x ∈ U | σ x = 0} ⊆ i '' {a | i' ((b : C(A, A')) a) ∈
      manifoldBoundary 3 M' \ {y ∈ range D.slab | D.level y = 0}} := by
    rintro x ⟨hxT, hx⟩
    obtain ⟨a, rfl⟩ := hrange.ge hxT
    refine ⟨a, ⟨hrange' ▸ mem_range_self _, fun hy => hx ⟨(hmemU a).2 hy.1, ?_⟩⟩, rfl⟩
    rw [hσi]
    simp [show D.level (i' (b a)) = 0 from hy.2]
  let L₀ := (Θ.pullLabels hi a₀ L₀').restrict hsub
  have hL₀ : ∀ a (ha : i a ∈ manifoldBoundary 3 M \ {x ∈ U | σ x = 0})
      (ha' : i' (b a) ∈ manifoldBoundary 3 M' \ {y ∈ range D.slab | D.level y = 0})
      (p : Quotient (i a₀) (i a)),
      L₀.toFun (i a) ha p = L₀'.toFun (i' (b a)) ha' (Θ.toEquiv a₀ a p) :=
    fun a ha ha' p => Θ.pullLabels_apply hi a₀ L₀' ha' p
  have hkey : ∀ (L' : Labelling act (range D.slab)) (Q : ℝ → Prop),
      (∀ y hy₀ (hy : y ∈ range D.slab), Q (D.level y) →
        ∀ q, L₀'.toFun y hy₀ q = L'.toFun y hy q) →
      ∀ x hx₀ (hx : x ∈ U), Q (3 * σ x) → ∀ p, L₀.toFun x hx₀ p = (ext L').toFun x hx p := by
    intro L' Q hQ x hx₀ hx hxQ p
    obtain ⟨a, ha, rfl⟩ := hsub hx₀
    have ha' : i' (b a) ∈ range D.slab := (hmemU a).1 hx
    rw [hL₀ a hx₀ ha p, hext L' a hx ha' p]
    refine hQ _ ha ha' ?_ _
    rwa [hσi, mul_div_cancel₀ _ (three_ne_zero' ℝ)] at hxQ
  refine ⟨ext La', ext Lb', L₀, fun x hx p => ?_, ?_, ?_,
    fun a ha ha' p => ⟨hext La' a ha ha' p, hext Lb' a ha ha' p⟩, hL₀⟩
  · exact hab' _ _ _
  · exact fun x hx₀ hx h => hkey La' (· < 0) hLa' x hx₀ hx (show 3 * σ x < 0 by linarith)
  · exact fun x hx₀ hx h => hkey Lb' (0 < ·) hLb' x hx₀ hx (show 0 < 3 * σ x by linarith)

end Canon

end
