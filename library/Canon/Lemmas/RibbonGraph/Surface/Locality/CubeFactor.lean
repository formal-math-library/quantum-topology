/-
Cube relations factor through small open subsets, for the locality of skein categories in Cooke,
Excision of skein categories and factorisation homology.
-/
import Canon.Lemmas.RibbonGraph.Surface.Locality.CollarCut
import Canon.Lemmas.RibbonGraph.Surface.Locality.Transport

/-!
# Factoring pictures through members

Let diagrams be pictured in a cube and suppose that they can be moved so that the cube becomes as
small as wanted around an interior point, with the coupons outside unchanged. Then the coupons
outside the cube are contracted almost to points, the small cube is moved horizontally off the
columns of these points and pushed down its own column into the collar at the bottom. Below a
height in the collar the diagrams then lie over a member of a fine basis, and above it they agree.

## Main statements

* `RibbonGraphB.SurfaceDiagram.IsCubePicture.exists_low`
* `RibbonGraphB.SurfaceDiagram.IsCubePicture.exists_factor`
-/

open CategoryTheory MonoidalCategory Set Function Filter Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB.SurfaceDiagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] [T2Space M] {U : Opens M} {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
  {n : ℕ} {ε : ℝ × ℝ × ℝ → M × ℝ} {F : Fin n → Figure C}
  {T : Fin n → SurfaceDiagram U X Y} {P : Opens M → Prop}

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [T2Space M] in
/-- Whether a map keeps a square upward depends on the square on the unit square alone. -/
theorem upward_congr_plaque {Θ : M × ℝ → M × ℝ}
    (hΘ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ Θ)
    {g g' : ℝ × ℝ → M × ℝ}
    (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ g)
    (hg' : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ g') (h : EqOn g g' unitSquare)
    {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (hpos : 0 < (spaceMapDeriv Θ (g' q) (spaceDeriv g' q (0, 1))).2.2) :
    0 < (spaceMapDeriv Θ (g q) (spaceDeriv g q (0, 1))).2.2 := by
  rw [← spaceMapCLM_apply, ← spaceDeriv_comp_space (hΘ.mdifferentiableAt (by simp))
    (hg'.mdifferentiableAt (by simp))] at hpos
  rw [← spaceMapCLM_apply, ← spaceDeriv_comp_space (hΘ.mdifferentiableAt (by simp))
    (hg.mdifferentiableAt (by simp))]
  refine lt_of_lt_of_eq hpos (congrArg (fun L => L ((0 : ℝ), (1 : ℝ)))
    (fderiv_eq_of_eqOn_unitSquare ?_ ?_ (fun p hp => ?_) hq).symm)
  · exact (contMDiff_iff_contDiff.1 (contMDiff_snd.comp (hΘ.comp hg))).differentiable
      (WithTop.coe_ne_zero.2 (by simp))
  · exact (contMDiff_iff_contDiff.1 (contMDiff_snd.comp (hΘ.comp hg'))).differentiable
      (WithTop.coe_ne_zero.2 (by simp))
  · show (Θ (g p)).2 = (Θ (g' p)).2
    rw [h hp]

omit [T2Space M] in
/-- A point of a diagram close to the bottom lies over a point of its bottom. -/
theorem exists_bottom_of_low (S : SurfaceDiagram U X Y) :
    ∃ δ > (0 : ℝ), (∀ c, ∀ q ∈ unitSquare, δ < (S.plaque c q).2) ∧
      ∀ x ∈ S.support, x.2 ≤ δ → x.1 ∈ (fun a => a.1.proj) '' X.pts := by
  obtain ⟨δ, hδ, -, hcol, hpl⟩ := S.exists_end_collar
  refine ⟨δ, hδ, fun c q hq => (hpl _ ⟨c, rfl⟩ ⟨q, hq⟩).1, fun x hx hxδ => ?_⟩
  have h0 := (S.snd_mem_Icc_of_mem_support hx).1
  rw [S.support_eq_figure] at hx
  rcases hx with ⟨z, hz, rfl⟩ | hx
  · have h1 := (hcol false z (by simpa [level, abs_of_nonneg h0] using hxδ)).1 hz
    rw [SurfaceBoundary.cylinder_eq_segments] at h1
    obtain ⟨a, ha, t, -, x, -, y, -, w, rfl⟩ := h1
    exact ⟨a, ha, rfl⟩
  · obtain ⟨w, hw, q, rfl⟩ := mem_iUnion₂.1 hx
    exact absurd hxδ (not_le.2 (hpl w hw q).1)

omit [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [T2Space M] in
/-- The small positive numbers lie below the heights of a compact set of positive heights. -/
theorem eventually_lt_height {K : Set (M × ℝ)} (hK : IsCompact K) (h : ∀ x ∈ K, 0 < x.2) :
    ∀ᶠ m : ℝ in 𝓝[>] 0, ∀ x ∈ K, m < x.2 :=
  nhdsWithin_le_nhds (hK.eventually_forall_of_forall_eventually fun x hx =>
    (isOpen_lt continuous_fst (continuous_snd.comp continuous_snd)).mem_nhds
      (show ((0 : ℝ), x) ∈ {z : ℝ × M × ℝ | z.1 < z.2.2} from h x hx))

/-- **A picture pushed into the collar.** If the cube of a picture can be made small around a point
with the coupons outside unchanged, isomorphic diagrams are pictured in a cube over a member below
a height `l`, with no coupon between `l` and `u` and over the member below `u`. -/
theorem IsCubePicture.exists_low (h : IsCubePicture ε F T)
    (hF : ∀ i, ∀ w ∈ (F i).2, ∀ q, w.1 q ∈ openCube) (hP : IsFineBasisOn U P) (i₀ : Fin n)
    (hsmall : ∃ y₀ ∈ ε '' openCube, ∀ O ∈ 𝓝 y₀,
      ∃ (T' : Fin n → SurfaceDiagram U X Y) (ε' : ℝ × ℝ × ℝ → M × ℝ),
        (∀ i, (T i).SpaceIsotopic (T' i)) ∧ IsCubePicture ε' F T' ∧ MapsTo ε' (Icc 0 1) O ∧
          ∀ i, ((T' i).figure.outside (ε' '' Icc 0 1)).2 =
            ((T i).figure.outside (ε '' Icc 0 1)).2) :
    ∃ (W : Opens M) (l u : ℝ) (T' : Fin n → SurfaceDiagram U X Y) (ε' : ℝ × ℝ × ℝ → M × ℝ),
      P W ∧ 0 ≤ l ∧ l < u ∧ u < 1 ∧ (∀ i, (T i).SpaceIsotopic (T' i)) ∧ IsCubePicture ε' F T' ∧
        (∀ y ∈ ε' '' Icc (0 : ℝ × ℝ × ℝ) 1, y.1 ∈ W ∧ y.2 ≤ l) ∧
        (∀ i c, ∀ q ∈ unitSquare, ((T' i).plaque c q).2 ∉ Ioo l u) ∧
        ∀ i, ∀ x ∈ (T' i).support, x.2 < u → x.1 ∈ W := by
  classical
  set I := ε '' openCube with hIdef
  set K := ε '' Icc (0 : ℝ × ℝ × ℝ) 1 with hKdef
  have hI : IsOpen I := h.cube.isOpen_image
  have hIK : I ⊆ K := image_mono openCube_subset_Icc
  have hKc : IsCompact K := isCompact_Icc.image h.cube.contMDiff.continuous
  -- the contraction of the coupons outside the cube
  obtain ⟨Z, p, hZc, hZU, hZK, hcontract⟩ := (T i₀).exists_contraction_away hKc.isClosed hI hIK
    fun c => (h.plaque_cases hF i₀ c).imp id And.right
  -- the column
  obtain ⟨y₀, hy₀, hsm⟩ := hsmall
  obtain ⟨Hm, KH, hH, hKH, hyI, hys⟩ :=
    exists_horizontal_move hI hy₀ (finite_range fun c => (p c).1)
  set m' : M := (Hm 1 y₀).1 with hm'
  have hyU := h.cube.image_subset hyI
  obtain ⟨W, hW, hWU, hWs⟩ := hP.exists_mem U le_rfl (insert m' ((fun a => a.1.proj) '' X.pts))
    ((X.finite.image _).insert _)
    (insert_subset hyU.1 (by rintro _ ⟨a, ha, rfl⟩; exact X.mem_surface a ha))
  obtain ⟨χ, -, hχ⟩ := ((SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, ℝ × ℝ)) m').mem_iff).1
    ((W.isOpen.inter (finite_range fun c => (p c).1).isClosed.isOpen_compl).mem_nhds
      ⟨hWs (mem_insert _ _), hys⟩)
  have hχc : IsCompact (tsupport χ) := χ.hasCompactSupport
  have hχs : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ χ := χ.contMDiff
  set B : Set M := interior {q | χ q = 1} with hBdef
  have hmB : m' ∈ B := mem_interior_iff_mem_nhds.2 χ.eventuallyEq_one
  have hBχ : ∀ q ∈ B, q ∈ tsupport χ := fun q hq => subset_tsupport _ (by
    show χ q ≠ 0
    rw [show χ q = 1 from interior_subset (s := {q | χ q = 1}) hq]
    exact one_ne_zero)
  obtain ⟨Φ, hΦs, hΦ0, hΦid, hΦinj, hΦdet, hΦout⟩ := hcontract (tsupport χ ×ˢ univ)
    ((isClosed_tsupport _).prod isClosed_univ) fun c hc => (hχ hc.1).2 (mem_range_self c)
  -- the small cube
  have hy₀U : y₀.2 ∈ Ioo (0 : ℝ) 1 := (h.cube.image_subset hy₀).2
  set b : ℝ := (y₀.2 + 1) / 2 with hbdef
  have hO : I ∩ Hm 1 ⁻¹' (B ×ˢ Ioo 0 b) ∈ 𝓝 y₀ :=
    (hI.inter ((isOpen_interior.prod isOpen_Ioo).preimage
      (hH.contMDiff_apply 1).continuous)).mem_nhds
      ⟨hy₀, hmB, by rw [hH.snd_eq]; exact ⟨hy₀U.1, by linarith [hy₀U.2]⟩⟩
  obtain ⟨S, ε', hiso, h', hmaps, hout⟩ := hsm _ hO
  have hK' : ∀ y ∈ ε' '' Icc (0 : ℝ × ℝ × ℝ) 1, y ∈ I ∧ Hm 1 y ∈ B ×ˢ Ioo 0 b := by
    rintro _ ⟨x, hx, rfl⟩
    exact hmaps hx
  -- the heights
  choose δ hδ0 hδpl hδlow using fun i => (S i).exists_bottom_of_low
  have hKHc : ∀ x ∈ KH, 0 < x.2 := fun x hx => (h.cube.image_subset (hKH hx)).2.1
  obtain ⟨m, ⟨⟨⟨⟨hmδ, hmZ⟩, hmH⟩, hmK⟩, hmb⟩, hm0⟩ :=
    ((((((eventually_all.2 fun i => eventually_le_nhds (hδ0 i)).filter_mono nhdsWithin_le_nhds).and
      (eventually_lt_height hZc fun x hx => (hZU hx).2.1)).and
      (eventually_lt_height hH.isCompact hKHc)).and
      (eventually_lt_height ((isCompact_Icc.image h'.cube.contMDiff.continuous).image
        (hH.contMDiff_apply 1).continuous) (by
          rintro _ ⟨y, hy, rfl⟩
          exact (hK' y hy).2.2.1))).and
      ((eventually_lt_nhds (show (0 : ℝ) < b by linarith [hy₀U.1])).filter_mono
        nhdsWithin_le_nhds)).and self_mem_nhdsWithin |>.exists
  have hm0 : (0 : ℝ) < m := hm0
  have hb1 : b < 1 := by linarith [hy₀U.2]
  set a : ℝ := m / 4 with hadef
  set r : ℝ := min (m / 8) ((1 - b) / 2) with hrdef
  set w : ℝ := 1 - m / 4 with hwdef
  have hr : 0 < r := lt_min (by linarith) (by linarith)
  have hr1 : r ≤ m / 8 := min_le_left _ _
  have hr2 : r ≤ (1 - b) / 2 := min_le_right _ _
  have hab : a ≤ b := by linarith
  have hw : w ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  -- the three motions, one after the other
  set τ : ℝ → ℝ → ℝ := fun s t => Real.smoothTransition (3 * t - s) with hτ
  have hτm : ∀ s t, τ s t ∈ Icc (0 : ℝ) 1 := fun s t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hτstage : ∀ s t, τ (s + 1) t ≠ 0 → τ s t = 1 := fun s t ht =>
    Real.smoothTransition.one_of_one_le (by
      by_contra hlt
      exact ht (Real.smoothTransition.zero_of_nonpos (by linarith)))
  have hτs : ∀ s, ContDiff ℝ ∞ (τ s) := fun s =>
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  set V : ℝ → M × ℝ → M × ℝ := columnPush r a b w χ with hVdef
  set G : ℝ → M × ℝ → M × ℝ := fun t x => V (τ 2 t) (Hm (τ 1 t) (Φ (τ 0 t) x)) with hGdef
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × M × ℝ => G z.1 z.2) :=
    (contMDiff_columnPush r a b w hχs).comp (((hτs 2).contMDiff.comp contMDiff_fst).prodMk
      (hH.contMDiff.comp (((hτs 1).contMDiff.comp contMDiff_fst).prodMk
        (hΦs.comp (((hτs 0).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)))))
  have hslice : ∀ {G' : ℝ → M × ℝ → M × ℝ},
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun z : ℝ × M × ℝ => G' z.1 z.2) → ∀ s,
      ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (G' s) :=
    fun hG' s => hG'.comp (contMDiff_const.prodMk contMDiff_id)
  have hd : ∀ t x v, spaceMapDeriv (G t) x v = spaceMapDeriv (V (τ 2 t))
      (Hm (τ 1 t) (Φ (τ 0 t) x)) (spaceMapDeriv (Hm (τ 1 t)) (Φ (τ 0 t) x)
        (spaceMapDeriv (Φ (τ 0 t)) x v)) := fun t x v => by
    have h1 : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
        (fun y => Hm (τ 1 t) (Φ (τ 0 t) y)) x :=
      ((hH.contMDiff_apply _).comp (hslice hΦs _)).mdifferentiableAt (by simp)
    show spaceMapDeriv (fun y => V (τ 2 t) ((fun y => Hm (τ 1 t) (Φ (τ 0 t) y)) y)) x v = _
    rw [spaceMapDeriv_comp (Ψ := V (τ 2 t)) (Θ := fun y => Hm (τ 1 t) (Φ (τ 0 t) y))
        ((hslice (contMDiff_columnPush r a b w hχs) _).mdifferentiableAt (by simp)) h1,
      spaceMapDeriv_comp ((hH.contMDiff_apply _).mdifferentiableAt (by simp))
        ((hslice hΦs _).mdifferentiableAt (by simp))]
  have hVid : ∀ s x, x.1 ∉ tsupport χ → V s x = x := fun s x hx =>
    columnPush_eq_self (by rw [image_eq_zero_of_notMem_tsupport hx, mul_zero])
  have hV0 : ∀ x, V 0 x = x := fun x => columnPush_eq_self (by simp)
  set Kc : Set (M × ℝ) := Z ∪ KH ∪ tsupport χ ×ˢ Icc (a - r) (b + r) with hKcdef
  have hGid : ∀ t, ∀ x ∉ Kc, G t x = x := fun t x hx => by
    simp only [hKcdef, mem_union, not_or] at hx
    show V _ (Hm _ (Φ _ x)) = x
    rw [hΦid _ x hx.1.1, hH.eq_self _ x hx.1.2]
    by_cases h1 : x.1 ∈ tsupport χ
    · refine columnPush_eq_self_of_height hr ?_
      by_contra hh
      push Not at hh
      exact hx.2 ⟨h1, hh.1.le, hh.2.le⟩
    · exact hVid _ x h1
  have hGinj : ∀ t, Injective (G t) := fun t x y e => hΦinj _ (hH.injective _
    (columnPush_injective hr hab hw (hτm 2 t) (fun q => χ.mem_Icc) e))
  have hGdet : ∀ t x, 0 < det3 (spaceMapDeriv (G t) x (1, 0, 0)) (spaceMapDeriv (G t) x (0, 1, 0))
      (spaceMapDeriv (G t) x (0, 0, 1)) := fun t x => by
    simp only [hd, ← spaceMapCLM_apply]
    rw [det3_map (spaceMapCLM (V (τ 2 t)) (Hm (τ 1 t) (Φ (τ 0 t) x))),
      det3_map (spaceMapCLM (Hm (τ 1 t)) (Φ (τ 0 t) x))]
    simp only [spaceMapCLM_apply]
    refine mul_pos ?_ (mul_pos (hH.det3_pos _ _) (hΦdet _ _))
    rw [spaceMapDeriv_columnPush_basis hχs]
    exact deriv_squeezeLine_pos hr le_rfl hab
      (mul_nonneg (mul_nonneg hw.1 (hτm 2 t).1) χ.mem_Icc.1) (lt_of_le_of_lt
        (mul_le_of_le_one_right (mul_nonneg hw.1 (hτm 2 t).1) χ.mem_Icc.2)
        (lt_of_le_of_lt (mul_le_of_le_one_right hw.1 (hτm 2 t).2) hw.2))
  have hKcU : Kc ⊆ (U : Set M) ×ˢ Ioo 0 1 :=
    union_subset (union_subset hZU (hKH.trans h.cube.image_subset)) fun x hx =>
      ⟨hWU (hχ hx.1).1, by linarith [hx.2.1], by linarith [hx.2.2]⟩
  -- the two kinds of squares
  have hcases : ∀ i c, (∀ q ∈ unitSquare, (S i).plaque c q ∈ ε' '' Icc 0 1) ∨
      ∃ c₀, (∀ q ∈ unitSquare, (T i₀).plaque c₀ q ∉ K) ∧
        EqOn ((S i).plaque c) ((T i₀).plaque c₀) unitSquare := fun i c => by
    rcases h'.plaque_cases hF i c with h1 | ⟨h1, -⟩
    · exact Or.inl fun q hq => image_mono openCube_subset_Icc (h1 q hq)
    · rw [hout i, h.outside_eq i i₀] at h1
      obtain ⟨⟨c₀, hc₀⟩, hdisj⟩ := h1
      have he : ∀ q (hq : q ∈ unitSquare), (T i₀).plaque c₀ q = (S i).plaque c q :=
        fun q hq => congrFun (congrArg Prod.fst hc₀) ⟨q, hq⟩
      refine Or.inr ⟨c₀, fun q hq hqK => ?_, fun q hq => (he q hq).symm⟩
      rw [he q hq] at hqK
      exact disjoint_left.1 hdisj ⟨⟨q, hq⟩, rfl⟩ hqK
  have hΦK : ∀ s, ∀ x ∈ I, ∀ᶠ y in 𝓝 x, Φ s y = y := fun s x hx =>
    eventually_of_mem (hZc.isClosed.isOpen_compl.mem_nhds fun hxZ =>
      disjoint_left.1 hZK hxZ (hIK hx)) fun y hy => hΦid s y hy
  have hΦnot : ∀ s, ∀ x ∉ K, Φ s x ∉ K := fun s x hx hxK => hx (by
    have e := hΦinj s (hΦid s (Φ s x) fun hxZ => disjoint_left.1 hZK hxZ hxK)
    rwa [← e])
  have hHout : ∀ s, ∀ x ∉ K, ∀ᶠ y in 𝓝 x, Hm s y = y := fun s x hx =>
    eventually_of_mem (hH.isCompact.isClosed.isOpen_compl.mem_nhds fun hxH =>
      hx (hIK (hKH hxH))) fun y hy => hH.eq_self s y hy
  choose T' hT'iso hT' using fun i => (S i).exists_isomorphic_of_compactMotion hG
    ((hZc.union hH.isCompact).union (hχc.prod isCompact_Icc)) hKcU
    (fun x => by
      show V _ (Hm _ (Φ _ x)) = x
      simp [hτ, hΦ0, hH.zero, hV0, Real.smoothTransition.zero_of_nonpos])
    hGid hGinj hGdet fun t _ c q hq => by
    rcases hcases i c with h1 | ⟨c₀, hc₀, he⟩
    · -- a square in the small cube
      have hx := h1 q hq
      rw [hd, spaceMapDeriv_of_eventually_eq_id (hΦK _ _ (hK' _ hx).1),
        (hΦK _ _ (hK' _ hx).1).self_of_nhds]
      have hv : 0 < (spaceMapDeriv (Hm (τ 1 t)) ((S i).plaque c q)
          (spaceDeriv ((S i).plaque c) q (0, 1))).2.2 := by
        rw [hH.spaceMapDeriv_height]
        exact (S i).plaque_upward c q hq
      by_cases h2 : τ 2 t = 0
      · rw [h2, spaceMapDeriv_of_eventually_eq_id (Eventually.of_forall hV0)]
        exact hv
      · rw [hτstage 1 t (by norm_num; exact h2)] at hv ⊢
        exact columnPush_upward hr hab hw (hτm 2 t) (eventually_of_mem
          (isOpen_interior.mem_nhds (hK' _ hx).2.1) fun z hz =>
            interior_subset (s := {q | χ q = 1}) hz) hv
    · -- a square outside the cube
      refine upward_congr_plaque (hslice hG t) ((S i).contMDiff_plaque c)
        ((T i₀).contMDiff_plaque c₀) he hq ?_
      obtain ⟨hup, hL⟩ := hΦout c₀ hc₀ q hq
      have hxK := hΦnot (τ 0 t) _ (hc₀ q hq)
      rw [hd, (hHout _ _ hxK).self_of_nhds, spaceMapDeriv_of_eventually_eq_id (hHout _ _ hxK)]
      have hVev : ∀ᶠ y in 𝓝 (Φ (τ 0 t) ((T i₀).plaque c₀ q)), V (τ 2 t) y = y := by
        by_cases h2 : τ 2 t = 0
        · exact Eventually.of_forall fun y => h2 ▸ hV0 y
        · have h1 : τ 0 t = 1 := hτstage 0 t (by
            norm_num
            rw [hτstage 1 t (by norm_num; exact h2)]
            exact one_ne_zero)
          rw [h1]
          exact eventually_of_mem (((isClosed_tsupport _).isOpen_compl.preimage
            continuous_fst).mem_nhds fun hy => hL ⟨hy, trivial⟩) fun y hy => hVid _ y hy
      rw [spaceMapDeriv_of_eventually_eq_id hVev]
      exact hup _
  -- where the cube and the diagrams have come to
  have h1τ : ∀ s ≤ (2 : ℝ), τ s 1 = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hG1 : ∀ x, G 1 x = V 1 (Hm 1 (Φ 1 x)) := fun x => by
    simp only [hGdef, h1τ 2 le_rfl, h1τ 1 (by norm_num), h1τ 0 (by norm_num)]
  have hcubeG : ∀ y ∈ ε' '' Icc (0 : ℝ × ℝ × ℝ) 1,
      (G 1 y).1 ∈ B ∧ (G 1 y).2 ∈ Icc a (m / 2) := fun y hy => by
    obtain ⟨hyI', hyB, hyb⟩ := hK' y hy
    rw [hG1, (hΦK 1 y hyI').self_of_nhds]
    have hlt := hmK _ (mem_image_of_mem _ hy)
    refine ⟨hyB, ?_⟩
    show squeezeLine r a b a (w * 1 * χ (Hm 1 y).1) (Hm 1 y).2 ∈ Icc a (m / 2)
    rw [show χ (Hm 1 y).1 = 1 from interior_subset (s := {q | χ q = 1}) hyB, mul_one, mul_one,
      squeezeLine_eq hr (by linarith) hyb.2.le, hwdef, sub_sub_cancel]
    constructor <;> nlinarith [hyb.2]
  have hpict : IsCubePicture (G 1 ∘ ε') F T' := h'.of_figure
    ((hslice hG 1).mdifferentiable (by simp)) (hGinj 1) (subset_univ _)
    (h'.cube.comp_space (hslice hG 1) (hGinj 1).injOn (fun y _ => hGdet 1 y) fun y hy =>
      ⟨hWU (hχ (hBχ _ (hcubeG y hy).1)).1, by linarith [(hcubeG y hy).2.1],
        by linarith [(hcubeG y hy).2.2]⟩)
    fun i => by rw [SurfaceFigure.inside_univ, hT' i]
  have hΦhigh : ∀ x, x.2 < m ∨ (Φ 1 x).2 < m → x ∉ Z ∧ Φ 1 x = x := fun x hx => by
    have hxZ : x ∉ Z := by
      intro hxZ
      have h1 : Φ 1 x ∈ Z := by
        by_contra hn
        exact hn ((hΦinj 1 (hΦid 1 _ hn)).symm ▸ hxZ)
      rcases hx with h2 | h2
      · linarith [hmZ x hxZ]
      · linarith [hmZ _ h1]
    exact ⟨hxZ, hΦid 1 x hxZ⟩
  refine ⟨W, m / 2, 3 * m / 4, T', G 1 ∘ ε', hW, by linarith, by linarith, by linarith,
    fun i => Relation.EqvGen.trans _ _ _ (hiso i) (hT'iso i), hpict, fun y hy => ?_,
    fun i c q hq hqI => ?_, fun i x hx hxu => ?_⟩
  · rw [image_comp] at hy
    obtain ⟨y, hy, rfl⟩ := hy
    exact ⟨(hχ (hBχ _ (hcubeG y hy).1)).1, (hcubeG y hy).2.2⟩
  · have hw : (unitSquare.domRestrict ((T' i).plaque c), Arrow.mk ((T' i).colouring.coupon c)) ∈
        ((S i).figure.mapSpace (G 1)).2 := hT' i ▸ mem_range_self c
    obtain ⟨_, ⟨c', rfl⟩, he⟩ := hw
    have he' : (T' i).plaque c q = G 1 ((S i).plaque c' q) :=
      (congrFun (congrArg Prod.fst he) ⟨q, hq⟩).symm
    rw [he'] at hqI
    rcases hcases i c' with h1 | ⟨c₀, hc₀, heq⟩
    · exact absurd (hcubeG _ (h1 q hq)).2.2 (not_le.2 hqI.1)
    · have hx : (S i).plaque c' q ∉ K := heq hq ▸ hc₀ q hq
      have hL : (Φ 1 ((S i).plaque c' q)).1 ∉ tsupport χ := fun hy =>
        (hΦout c₀ hc₀ q hq).2 ⟨by rwa [← heq hq], trivial⟩
      rw [hG1, (hHout 1 _ (hΦnot 1 _ hx)).self_of_nhds, hVid 1 _ hL] at hqI
      rw [(hΦhigh _ (Or.inr (by linarith [hqI.2]))).2] at hqI
      linarith [hqI.2, hmδ i, hδpl i c' q hq]
  · rw [(T' i).support_eq_figure, hT' i, SurfaceFigure.points_mapSpace,
      ← (S i).support_eq_figure] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    rw [hG1] at hxu ⊢
    by_cases hy : (Hm 1 (Φ 1 z)).1 ∈ tsupport χ
    · exact (hχ hy).1
    rw [hVid 1 _ hy] at hxu ⊢
    rw [hH.snd_eq] at hxu
    obtain ⟨-, hzΦ⟩ := hΦhigh z (Or.inr (by linarith))
    rw [hzΦ] at hxu ⊢
    rw [hH.eq_self 1 z fun hzH => by linarith [hmH z hzH]]
    exact hWs (mem_insert_of_mem _ (hδlow i z hz (by linarith [hmδ i])))

/-- **Pictures factor through members.** If the cube of a picture can be made small around a point
with the coupons outside unchanged, the diagrams can be moved to stacks of diagrams over one member,
pictured by the same figures, and one common diagram above them. -/
theorem IsCubePicture.exists_factor (h : IsCubePicture ε F T)
    (hF : ∀ i, ∀ w ∈ (F i).2, ∀ q, w.1 q ∈ openCube) (hP : IsFineBasisOn U P)
    (hsmall : ∃ y₀ ∈ ε '' openCube, ∀ O ∈ 𝓝 y₀,
      ∃ (T' : Fin n → SurfaceDiagram U X Y) (ε' : ℝ × ℝ × ℝ → M × ℝ),
        (∀ i, (T i).SpaceIsotopic (T' i)) ∧ IsCubePicture ε' F T' ∧ MapsTo ε' (Icc 0 1) O ∧
          ∀ i, ((T' i).figure.outside (ε' '' Icc 0 1)).2 =
            ((T i).figure.outside (ε '' Icc 0 1)).2) :
    ∃ (W : Opens M) (hW : P W) (hX : ∀ a ∈ X.pts, a.1.proj ∈ W)
      (Z : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C) (T' : Fin n → SurfaceDiagram W (X.restrict W hX) Z)
      (ε' : ℝ × ℝ × ℝ → M × ℝ) (R : SurfaceDiagram U (Z.inclusion (hP.le W hW)) Y),
      IsCubePicture ε' F T' ∧ ∀ i, ∃ H : SurfaceDiagram U X Y,
        ((T' i).inclusion (hP.le W hW)).IsStack R H ∧ (T i).SpaceIsotopic H := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨y₀, hy₀, hsm⟩ := hsmall
    have hy := h.cube.image_subset hy₀
    obtain ⟨W, hW, hWU, hWs⟩ := hP.exists_mem U le_rfl
      (insert y₀.1 ((fun a => a.1.proj) '' (X.pts ∪ Y.pts)))
      (((X.finite.union Y.finite).image _).insert _) (insert_subset hy.1 (by
        rintro _ ⟨a, ha | ha, rfl⟩
        exacts [X.mem_surface a ha, Y.mem_surface a ha]))
    obtain ⟨T', ε', -, h', hmaps, -⟩ := hsm ((W : Set M) ×ˢ univ)
      ((W.isOpen.prod isOpen_univ).mem_nhds ⟨hWs (mem_insert _ _), trivial⟩)
    exact ⟨W, hW, fun a ha => hWs (mem_insert_of_mem _ ⟨a, Or.inl ha, rfl⟩),
      Y.restrict W fun a ha => hWs (mem_insert_of_mem _ ⟨a, Or.inr ha, rfl⟩),
      Fin.elim0, ε', verticals Y, ⟨⟨h'.cube.1, h'.cube.2.1, h'.cube.2.2.1, fun x hx =>
        ⟨(hmaps hx).1, (h'.cube.2.2.2 x hx).2⟩⟩, fun i => i.elim0, fun i => i.elim0⟩,
      fun i => i.elim0⟩
  obtain ⟨W, l, u, S, ε', hW, hl, hlu, hu, hiso, h', hlow, hband, hover⟩ :=
    h.exists_low hF hP ⟨0, hn⟩ hsmall
  obtain ⟨hX, Z, T', ε'', R, h'', e⟩ :=
    h'.exists_factor_of_low hF ⟨0, hn⟩ (hP.le W hW) hl hlu hu hlow hband hover
  refine ⟨W, hW, hX, Z, T', ε'', R, h'', fun i => ?_⟩
  obtain ⟨H, hH, hSH⟩ := e i
  exact ⟨H, hH, Relation.EqvGen.trans _ _ _ (hiso i) hSH⟩

end RibbonGraphB.SurfaceDiagram

end
