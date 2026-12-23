/-
A functional on the operator space of the holed torus with a marked point of colour one.
-/
import Canon.Lemmas.QuantumRep.TorusPush.Linking
import Canon.Lemmas.QuantumRep.ColourOne

/-!
# A functional on the skeins of the holed torus punctured at the top point

A skein of the thickened holed torus punctured at `basePoint` is put into `ℝ³` by
`puncturedShell`, the thin unknot is added and the linking functional of `ℝ³` is applied.  At a
parameter with `A ^ 6 = -1` this kills the relations of the operator space with `basePoint` of
colour `1` (`relations_le_ker_shellFunctional`), since the band around the marked point links the
thin unknot an odd number of times.  So it detects classes of the operator space.
-/

open Set Function Metric
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace QuantumRep.TorusPush

/-- The point of the holed torus over `topPoint`. -/
def basePoint : holedTorus :=
  ⟨topPoint, fun h => by
    have h2 : (topPoint.1 : ℂ).im ≤ 0 := h.2
    simp [topPoint, Circle.coe_exp] at h2
    linarith⟩

/-- The orientation of the thickened holed torus punctured at `basePoint`. -/
abbrev shellOrientation :
    Manifold.Orientation (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (punctured ({basePoint} : Set holedTorus) × ℝ) :=
  Skein.thickenedOrientation ((Surface.torusOrientation.restrictOpens holedTorus).restrictOpens
    (punctured ({basePoint} : Set holedTorus)))

/-- The thin unknot as a framed link. -/
def thinUnknot : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  ⟨Skein.bandSet thinBand, 1, thinBand, isBandFamily_thinBand, rfl⟩

/-- The underlying set of the thin unknot. -/
theorem coe_thinUnknot :
    (thinUnknot : Set (EuclideanSpace ℝ (Fin 3))) = Skein.bandSet thinBand :=
  rfl

/-- The punctured shell misses the thin unknot. -/
theorem disjoint_range_thinUnknot :
    Disjoint (range (puncturedShell (x₀ := basePoint)))
      (thinUnknot : Set (EuclideanSpace ℝ (Fin 3))) :=
  disjoint_range_puncturedShell_thinBand rfl

/-- The linking functional of the image in the shell together with the thin unknot. -/
def shellFunctional (A : ℂˣ) (hA : A ^ 12 = 1) :
    Skein.SkeinModule shellOrientation ℂ A →ₗ[ℂ] ℂ :=
  (Skein.linkingFunctional ℂ A hA).comp
    (Skein.SkeinModule.unionRight shellOrientation (Manifold.Orientation.euclidean 3) ℂ A
      (puncturedShell (x₀ := basePoint)) thinUnknot)

/-- The value of the functional on the class of a framed link. -/
theorem shellFunctional_mk (A : ℂˣ) (hA : A ^ 12 = 1)
    (L : Skein.FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (punctured ({basePoint} : Set holedTorus) × ℝ)) :
    shellFunctional A hA (Skein.SkeinModule.mk shellOrientation ℂ A L) =
      Skein.linkingValue ℂ A 1 ((L.map (puncturedShell (x₀ := basePoint))).union thinUnknot) := by
  rw [shellFunctional, LinearMap.comp_apply, Skein.SkeinModule.unionRight_mk
    (contMDiff_puncturedShell rfl) (injective_puncturedShell rfl) (preserves_puncturedShell rfl)
    disjoint_range_thinUnknot, Skein.linkingFunctional_mk]

/-- A small closed disc of the angles around `topPoint` lies in the image of an open topological
disc around `topPoint`. -/
theorem exists_cover_closedBall_subset {e : ℂ → Circle × Circle}
    (hec : ContinuousOn e (closedBall 0 1)) (hei : InjOn e (closedBall 0 1))
    (he0 : e 0 = topPoint) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 4 / 5 ∧ cover '' closedBall 0 δ ⊆ e '' ball 0 1 := by
  have ha0 : angles (e 0) = 0 := angles_eq_zero_iff.2 he0
  have hev : ∀ᶠ z in nhds (0 : ℂ), ‖angles (e z)‖ < 3 / 2 ∧ z ∈ ball (0 : ℂ) 1 := by
    refine Filter.Eventually.and ?_ (ball_mem_nhds _ one_pos)
    have h1 : ContinuousAt e 0 := hec.continuousAt (closedBall_mem_nhds _ one_pos)
    have h2 : ContinuousAt angles (e 0) :=
      (contMDiffAt_angles (by rw [ha0]; simp)).continuousAt
    exact (h2.comp h1).norm.eventually_lt continuousAt_const (by simp [ha0])
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hev
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖angles (e (r • z))‖ < 3 / 2 ∧ r • z ∈ ball (0 : ℂ) 1 := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    refine hsub ?_
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hz
  set e' : ℂ → ℂ := fun z => angles (e (r • z)) with he'
  have hec' : ContinuousOn e' (closedBall 0 1) := fun z hz =>
    (ContinuousAt.comp (f := fun z : ℂ => e (r • z))
      (contMDiffAt_angles (hmem z hz).1).continuousAt
      ((hec.continuousAt (closedBall_mem_nhds_of_mem (hmem z hz).2)).comp
        (continuous_const_smul r).continuousAt)).continuousWithinAt
  have hei' : InjOn e' (closedBall 0 1) := fun z hz w hw h =>
    smul_right_injective ℂ hr.ne' (hei (ball_subset_closedBall (hmem z hz).2)
      (ball_subset_closedBall (hmem w hw).2) (injective_angles h))
  obtain ⟨η, hη, hη'⟩ := exists_closedBall_subset_image_ball hec' hei'
  refine ⟨min η (4 / 5), lt_min hη (by norm_num), min_le_right _ _, ?_⟩
  rintro - ⟨w, hw, rfl⟩
  obtain ⟨z, hz, hzw⟩ : w ∈ e' '' ball 0 1 := hη' (by
    rw [show e' 0 = 0 by simp [he', ha0]]
    exact closedBall_subset_closedBall (min_le_left _ _) hw)
  exact ⟨r • z, (hmem z (ball_subset_closedBall hz)).2, by
    rw [← hzw, he', cover_angles]⟩

/-- The map `openPoint` sends the small circle of radius `δ` to the ring of radius
`holeRadius δ`. -/
theorem openPoint_cover_smul {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 4 / 5) (ζ : Circle) :
    openPoint (cover (δ • (ζ : ℂ))) = ringLoop (holeRadius δ) ζ := by
  have hn : ‖δ • (ζ : ℂ)‖ = δ := by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hδ.le]
  rw [openPoint, angles_cover_of_norm_lt (by rw [hn]; linarith), openHole, hn, smul_smul,
    div_mul_cancel₀ _ hδ.ne']
  rfl

/-- **A band around the marked point links the thin unknot an odd number of times.** -/
theorem odd_edgeLinking_disc {e : ℂ → holedTorus} (hec : ContinuousOn e (closedBall 0 1))
    (hei : InjOn e (closedBall 0 1)) (he0 : e 0 = basePoint) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ ≤ 4 / 5)
    (hsub : cover '' closedBall 0 δ ⊆ (fun z => (e z : Circle × Circle)) '' ball 0 1)
    (ℓ : C(Circle, ↥(range thinEdge)ᶜ))
    (hℓ : ∀ ζ : Circle, (ℓ ζ : EuclideanSpace ℝ (Fin 3)) =
      shell (openPoint (e ζ : Circle × Circle), 1)) :
    Odd (edgeLinking ℓ) := by
  have hn : ∀ ζ : Circle, ‖δ • (ζ : ℂ)‖ = δ := fun ζ => by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hδ.le]
  have hmem : ∀ ζ : Circle, cover (δ • (ζ : ℂ)) ∈ holedTorus := fun ζ h =>
    absurd (im_cover_pos (by rw [hn]; exact hδ')) (not_lt.2 h.2)
  set g : C(Circle, holedTorus) :=
    ⟨fun ζ => ⟨cover (δ • (ζ : ℂ)), hmem ζ⟩,
      (continuous_cover.comp (continuous_subtype_val.const_smul δ)).subtype_mk _⟩ with hg
  obtain ⟨u, H, hH, hH0, hH1⟩ := exists_homotopy_sphere_image hec hei g
    (fun ζ => by
      obtain ⟨z, hz, hze⟩ := hsub ⟨δ • (ζ : ℂ), by
        rw [mem_closedBall_zero_iff, hn], rfl⟩
      exact ⟨z, hz, Subtype.ext hze⟩)
    (fun ζ h => by
      have h1 : cover (δ • (ζ : ℂ)) = topPoint :=
        congrArg Subtype.val (h.trans he0)
      have h2 := angles_eq_zero_iff.2 h1
      rw [angles_cover_of_norm_lt (by rw [hn]; linarith)] at h2
      exact smul_ne_zero hδ.ne' (Circle.coe_ne_zero ζ) h2)
  have hne : ∀ q, ((H q : holedTorus) : Circle × Circle) ≠ topPoint := fun q h =>
    hH q (Subtype.ext (h.trans (congrArg Subtype.val he0).symm))
  have hc : Continuous fun q => shell (openPoint (H q : Circle × Circle), 1) :=
    contMDiff_shell.continuous.comp ((continuous_iff_continuousAt.2 fun q =>
      ContinuousAt.comp (f := fun q => (H q : Circle × Circle))
        (contMDiffAt_openPoint (hne q)).continuousAt
        (continuous_subtype_val.comp H.continuous).continuousAt).prodMk continuous_const)
  have hout : ∀ q, shell (openPoint (H q : Circle × Circle), 1) ∉ range thinEdge := fun q =>
    shell_notMem_thinEdge (openPoint_notMem_window (H q).2 (hne q)) 1
  set ℓ₀ : C(Circle, ↥(range thinEdge)ᶜ) :=
    ⟨fun ζ => ⟨_, hout (0, ζ)⟩, (hc.comp (Continuous.prodMk_right 0)).subtype_mk _⟩ with hℓ₀
  have h1 : edgeLinking ℓ₀ = edgeLinking ℓ * Circle.degree u := by
    rw [← Knot.loopLinking_comp]
    exact edgeLinking_eq_of_homotopy _ hc hout (fun ζ => rfl) fun ζ => by
      rw [ContinuousMap.comp_apply, hℓ, hH1]
  have h2 : Odd (edgeLinking ℓ₀) := by
    refine odd_edgeLinking_ringLoop (c := holeRadius δ)
      ⟨(one_fifth_lt_holeRadius hδ).le, ?_⟩ (t := 1) ℓ₀ fun ζ => ?_
    · exact (strictMono_holeRadius.monotone hδ').trans (holeRadius_of_ge le_rfl).le
    · show shell (openPoint ((H (0, ζ) : holedTorus) : Circle × Circle), 1) = _
      rw [hH0, ← openPoint_cover_smul hδ hδ']
      rfl
  rw [h1, Int.odd_mul] at h2
  exact h2.1

/-- **The functional kills the relations of the colour `1`.** -/
theorem relations_le_ker_shellFunctional {A : ℂˣ} (hA : (A : ℂ) ^ 6 = -1) (hA12 : A ^ 12 = 1)
    (c : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary holedTorus) → ℕ) :
    relations shellOrientation A c (fun _ => 1) ≤ LinearMap.ker (shellFunctional A hA12) := by
  set j := puncturedShell (x₀ := basePoint) with hjdef
  have hj := contMDiff_puncturedShell (x₀ := basePoint) rfl
  have hinj := injective_puncturedShell (x₀ := basePoint) rfl
  have ho := preserves_puncturedShell (x₀ := basePoint) rfl
  have hdisj := disjoint_range_thinUnknot
  set J : holedTorus × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun q => shell (openPoint (q.1 : Circle × Circle), q.2) with hJ
  have hcoe : ∀ L : Skein.FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (punctured ({basePoint} : Set holedTorus) × ℝ),
      ((L.map j : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
        Set (EuclideanSpace ℝ (Fin 3))) = J '' shadow L := by
    intro L
    rw [Skein.FramedLink.coe_map hj hinj ho L, shadow, image_image]
    rfl
  refine sup_le (fun x hx => ?_) (Submodule.span_le.mpr ?_)
  · rw [LinearMap.mem_ker, shellFunctional, LinearMap.comp_apply,
      mem_radical_iff.mp hx j thinUnknot hj hinj ho hdisj, map_zero]
  rintro x (⟨L, L', e, he0, hec, hei, hcl, hL, hL', rfl⟩ | ⟨L, L', e, b, -⟩)
  · rw [SetLike.mem_coe, LinearMap.mem_ker]
    rw [mem_singleton_iff] at he0
    set ê : ℂ → Circle × Circle := fun z => (e z : Circle × Circle) with hê
    have hêc : ContinuousOn ê (closedBall 0 1) := continuous_subtype_val.comp_continuousOn hec
    have hêi : InjOn ê (closedBall 0 1) := fun z hz w hw h => hei hz hw (Subtype.ext h)
    obtain ⟨δ, hδ, hδ', hsub⟩ :=
      exists_cover_closedBall_subset hêc hêi (congrArg Subtype.val he0)
    have hfar : ∀ y : holedTorus, y ∉ e '' ball 0 1 → δ ≤ ‖angles (y : Circle × Circle)‖ := by
      intro y hy
      by_contra h
      obtain ⟨z, hz, hzy⟩ := hsub
        ⟨angles (y : Circle × Circle), mem_closedBall_zero_iff.2 (not_le.1 h).le, cover_angles _⟩
      exact hy ⟨z, hz, Subtype.ext hzy⟩
    set Ψ : ℂ × ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun q => shell (fillPoint δ (ê q.1), q.2) with hΨ
    have hcyl : Skein.solidCylinder ⊆ closedBall (0 : ℂ) 1 ×ˢ (univ : Set ℝ) :=
      prod_mono subset_rfl (subset_univ _)
    have hΨc' : ContinuousOn Ψ (closedBall (0 : ℂ) 1 ×ˢ univ) :=
      contMDiff_shell.continuous.comp_continuousOn
        (((continuous_fillPoint hδ hδ').comp_continuousOn
          (hêc.comp continuousOn_fst fun _ hq => hq.1)).prodMk continuousOn_snd)
    have hΨi : InjOn Ψ Skein.solidCylinder := by
      rintro ⟨z, t⟩ ⟨hz, -⟩ ⟨z', t'⟩ ⟨hz', -⟩ h
      have h' := injective_shell h
      rw [Prod.mk.injEq] at h'
      exact Prod.ext (hêi hz hz' (injective_fillPoint hδ hδ' h'.1)) h'.2
    have hsphere : ∀ ζ ∈ sphere (0 : ℂ) 1, e ζ ∉ e '' ball 0 1 := by
      rintro ζ hζ ⟨z, hz, h⟩
      have h1 := hei (ball_subset_closedBall hz) (sphere_subset_closedBall hζ) h
      rw [h1, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hζ] at hz
      exact lt_irrefl _ hz
    have hΨs : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ t : ℝ, Ψ (ζ, t) = J (e ζ, t) := fun ζ hζ t => by
      simp only [hΨ, hJ, hê, fillPoint_of_le (hfar _ (hsphere ζ hζ))]
    have hsideeq : Ψ '' (sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) =
        J '' ((e '' sphere (0 : ℂ) 1) ×ˢ Icc (-1) 1) := by
      ext y
      constructor
      · rintro ⟨⟨ζ, t⟩, ⟨hζ, ht⟩, rfl⟩
        exact ⟨(e ζ, t), ⟨⟨ζ, hζ, rfl⟩, ht⟩, (hΨs ζ hζ t).symm⟩
      · rintro ⟨⟨_, t⟩, ⟨⟨ζ, hζ, rfl⟩, ht⟩, rfl⟩
        exact ⟨(ζ, t), ⟨hζ, ht⟩, hΨs ζ hζ t⟩
    have hsiderange : Ψ '' (sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) ⊆ range j := by
      rw [hsideeq]
      rintro y ⟨⟨_, t⟩, ⟨⟨ζ, hζ, rfl⟩, -⟩, rfl⟩
      have hne : e ζ ≠ basePoint := by
        intro h
        exact hsphere ζ hζ ⟨0, mem_ball_self one_pos, he0.trans h.symm⟩
      exact ⟨(⟨e ζ, by simpa [mem_punctured] using hne⟩, t), rfl⟩
    have hmiss : Disjoint (Ψ '' (closedBall (0 : ℂ) 1 ×ˢ (univ : Set ℝ)))
        ((L.map j : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
          Set (EuclideanSpace ℝ (Fin 3))) := by
      rw [hcoe, Set.disjoint_left]
      rintro x ⟨⟨z, t⟩, ⟨hz, -⟩, rfl⟩ ⟨⟨y, s⟩, hy, h⟩
      have hout : y ∉ e '' closedBall 0 1 := fun hy' =>
        Set.disjoint_left.1 hL hy ⟨hy', mem_univ _⟩
      have h' := injective_shell h
      rw [Prod.mk.injEq] at h'
      rw [← fillPoint_of_le (hfar y fun hy' => hout (image_mono ball_subset_closedBall hy'))]
        at h'
      exact hout ⟨z, hz, Subtype.ext (injective_fillPoint hδ hδ' h'.1).symm⟩
    have hζs : ∀ ζ : Circle, (ζ : ℂ) ∈ sphere (0 : ℂ) 1 := fun ζ =>
      mem_sphere_zero_iff_norm.2 (Circle.norm_coe ζ)
    have hloop : ∀ ζ : Circle, Ψ ((ζ : ℂ), 1) ∉ range thinEdge := by
      intro ζ hmem
      refine Set.disjoint_left.1 hdisj
        (hsiderange ⟨((ζ : ℂ), 1), ⟨hζs ζ, by constructor <;> norm_num⟩, rfl⟩) ?_
      obtain ⟨x, hx⟩ := hmem
      rw [← hx]
      exact ⟨0, (2 * Real.pi)⁻¹ * x, 1, by norm_num, rfl⟩
    have hΨloop : Continuous fun ζ : Circle => Ψ ((ζ : ℂ), 1) :=
      hΨc'.comp_continuous (continuous_subtype_val.prodMk continuous_const)
        fun ζ => ⟨sphere_subset_closedBall (hζs ζ), mem_univ _⟩
    set ℓ : C(Circle, ↥(range thinEdge)ᶜ) :=
      ⟨fun ζ => ⟨Ψ ((ζ : ℂ), 1), hloop ζ⟩, hΨloop.subtype_mk _⟩ with hℓ
    have hodd : Odd (edgeLinking ℓ) :=
      odd_edgeLinking_disc hec hei he0 hδ hδ' hsub ℓ fun ζ => hΨs _ (hζs ζ) 1
    have hX₀ : (((L.map j).union thinUnknot : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
        Set (EuclideanSpace ℝ (Fin 3))) =
        ((L.map j : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
          Set (EuclideanSpace ℝ (Fin 3))) ∪ Skein.bandSet thinBand := by
      rw [Skein.FramedLink.coe_map_union hj hinj ho L hdisj,
        Skein.FramedLink.coe_map hj hinj ho L, coe_thinUnknot]
    have hYu : Disjoint ((L.map j : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
        Set (EuclideanSpace ℝ (Fin 3))) (Skein.bandSet thinBand) := by
      rw [Skein.FramedLink.coe_map hj hinj ho L]
      exact hdisj.mono_left (image_subset_range _ _)
    have hin : Disjoint (Ψ '' (ball (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1))
        ((L.map j : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
          Set (EuclideanSpace ℝ (Fin 3))) :=
      hmiss.mono_left (image_mono (prod_mono ball_subset_closedBall (subset_univ _)))
    have hside : Disjoint (Ψ '' (sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1))
        (((L.map j).union thinUnknot : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
          Set (EuclideanSpace ℝ (Fin 3))) := by
      rw [hX₀, disjoint_union_right]
      exact ⟨hmiss.mono_left (image_mono (prod_mono sphere_subset_closedBall (subset_univ _))),
        hdisj.mono_left hsiderange⟩
    have hX₁ : (((L'.map j).union thinUnknot :
        Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))) =
        (((L.map j).union thinUnknot : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
          Set (EuclideanSpace ℝ (Fin 3))) ∪ Ψ '' (sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
      rw [hX₀, Skein.FramedLink.coe_map_union hj hinj ho L' hdisj, coe_thinUnknot,
        ← Skein.FramedLink.coe_map hj hinj ho L', hcoe, hcoe, hL', image_union, hsideeq,
        union_right_comm]
    obtain ⟨hn, hs⟩ := Skein.FramedLink.numComponents_selfLinking_piercedCylinderUnion
      (hΨc'.mono hcyl) hΨi isBandFamily_thinBand hX₀ hYu hin hside hX₁ ℓ (fun ζ => rfl) hodd
    rw [map_sub, map_smul, shellFunctional_mk, shellFunctional_mk,
      Skein.linkingValue_of_selfLinking_add_two hA12 hn hs, peripheralValue,
      Units.val_inv_eq_inv_val, smul_eq_mul]
    have hinv : (A : ℂ) * (A : ℂ)⁻¹ = 1 := mul_inv_cancel₀ A.ne_zero
    linear_combination (Skein.linkingValue ℂ A 1 ((L.map j).union thinUnknot)) *
      ((-(A : ℂ) ^ 2 + (A : ℂ)⁻¹ ^ 4) * hA -
        ((A : ℂ) * (A : ℂ)⁻¹ + 1) *
          ((A : ℂ) ^ 4 + (A : ℂ) ^ 2 * ((A : ℂ) ^ 2 * (A : ℂ)⁻¹ ^ 2 + 1)) * hinv)
  · -- the holed torus has no boundary
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    have he : ((𝓡 1).prod (𝓡 1)).boundary holedTorus = ∅ :=
      ModelWithCorners.Boundaryless.boundary_eq_empty
    exact absurd ((congrArg (fun s : Set holedTorus => (y : holedTorus) ∈ s) he).mp y.2)
      (notMem_empty _)

end QuantumRep.TorusPush
