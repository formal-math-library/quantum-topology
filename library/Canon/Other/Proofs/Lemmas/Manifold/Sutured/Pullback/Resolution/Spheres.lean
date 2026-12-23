import Canon.Other.Proofs.Lemmas.Manifold.LevelRaise
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.InnermostCircle
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscAnnulus
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Children
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.Resolution.Parts

/-!
# A resolution has no spheres

A sphere among the zeros of a resolution in a thin cut lies above the small height. Far from one
it would be a sphere of the level and near one a sphere of the sheet. Otherwise an innermost
circle over a fixed distance from one bounds a disc in it, carried by a flow to the level or to
the sheet and enlarged there by an annulus to a disc whose rim lies on both.

## Main results

* `Canon.Sutured.Piece.CrossingFrame.IsFine.eventually_sphereFree_child`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

section Parts

variable {X : Type} [TopologicalSpace X] {R K O : Set X}

/-- A preconnected set in a space that meets an open and closed part lies in it. -/
private theorem subset_of_isPreconnected (hO : IsOpen O) (hK : IsClosed K) (hRO : R ∩ O = K)
    {S : Set X} (hS : IsPreconnected S) (hSR : S ⊆ R) (hne : (S ∩ K).Nonempty) : S ⊆ K := by
  intro x hx
  by_contra hxK
  obtain ⟨y, hy, hyO, hyK⟩ := hS O Kᶜ hO hK.isOpen_compl
    (fun y _ => (em (y ∈ K)).imp (fun h => (hRO.ge h).2) id)
    (hne.mono fun y hy => ⟨hy.1, (hRO.ge hy.2).2⟩) ⟨x, hx, hxK⟩
  exact hyK (hRO.le ⟨hSR hy, hyO⟩)

/-- An open part that is a sphere is not carried into an open part of a set without spheres. -/
private theorem false_of_sphere_graph [T2Space X] {A S W : Set X} (e : ↥R ≃ₜ ↥A) (hA : A ⊆ S)
    (hW : IsOpen W) (hSW : S ∩ W ⊆ A) (hO : IsOpen O) (hRO : R ∩ O = K) (hK : IsCompact K)
    (E : K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hKW : ∀ x : R, x.1 ∈ K → (e x).1 ∈ W) (hS : SphereFree S) : False := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ _)
  have : PreconnectedSpace K :=
    E.symm.surjective.denseRange.preconnectedSpace E.symm.continuous
  let x₀ : K := E.symm ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨V, hV, hVe⟩ := isOpen_induced_iff.1
    ((hO.preimage continuous_subtype_val).preimage e.symm.continuous)
  let j : K → X := fun x => (e ⟨x.1, (hRO.ge x.2).1⟩).1
  have hj : Continuous j :=
    continuous_subtype_val.comp (e.continuous.comp (continuous_subtype_val.subtype_mk _))
  have hji : Injective j := fun x y h =>
    Subtype.ext (Subtype.mk.inj (e.injective (Subtype.ext h)))
  have hrange : range j = S ∩ (V ∩ W) := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, rfl⟩
      refine ⟨hA (e _).2, ?_, hKW _ x.2⟩
      refine (hVe.ge (?_ : e ⟨x.1, (hRO.ge x.2).1⟩ ∈ _) :)
      show (e.symm (e _)).1 ∈ O
      rw [e.symm_apply_apply]
      exact (hRO.ge x.2).2
    · obtain ⟨hyS, hyV, hyW⟩ := hy
      have hyA := hSW ⟨hyS, hyW⟩
      have hmem : (e.symm ⟨y, hyA⟩).1 ∈ K :=
        hRO.le ⟨(e.symm ⟨y, hyA⟩).2, (hVe.le (show (⟨y, hyA⟩ : A) ∈ _ from hyV) :)⟩
      exact ⟨⟨_, hmem⟩, congrArg Subtype.val (e.apply_symm_apply ⟨y, hyA⟩)⟩
  have hclopen : Chartwise.IsClopenPart (range j) S := by
    rw [hrange]
    exact isClopenPart_inter (hV.inter hW) (hrange ▸ isCompact_range hj)
  have hcomp : connectedComponentIn S (j x₀) = range j :=
    (hclopen.connectedComponentIn_eq (mem_range_self x₀)).symm.trans
      ((connectedComponentIn_subset _ _).antisymm
        ((isPreconnected_range hj).subset_connectedComponentIn (mem_range_self x₀) subset_rfl))
  exact (hS _ (hclopen.subset (mem_range_self x₀))).false ((Homeomorph.setCongr hcomp).trans
    ((hj.isClosedEmbedding hji).isEmbedding.toHomeomorph.symm.trans E))

end Parts

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {P : Piece N} {φ : N → ℂ} {g : N → ℝ} {F : P.CrossingFrame φ g} {B η ε : ℝ}

omit [T2Space N] [SigmaCompactSpace N] in
/-- The maps of a flow are injective. -/
private theorem flow_injective {Φ : ℝ → N → N} {X : N → EuclideanSpace ℝ (Fin 3)}
    (hΦ : IsFlowOf Φ X) (s : ℝ) : Injective (Φ s) := fun x y h => by
  simpa only [← hΦ.map_add, neg_add_cancel, hΦ.map_zero] using congrArg (Φ (-s)) h

namespace CrossingFrame.IsFine

variable (hF : F.IsFine B η ε)
include hF

omit [T2Space N] [SigmaCompactSpace N] in
/-- Short moves along either flow keep the heights above `η`. -/
theorem height_lt {h h' : ℝ} (heq : h ≤ F.radius / 2 → h' = h)
    (hd : |h' - h| ≤ F.radius / 4) (hh : η < h) : η < h' := by
  rcases le_or_gt h (F.radius / 2) with hle | hgt
  · rwa [heq hle]
  · linarith [(abs_le.1 hd).1, hF.height_le, F.reach_le, F.reach_pos]

omit [T2Space N] [SigmaCompactSpace N] in
/-- Above the height a zero over an imaginary part of a given size is a regular point of the two
equations. -/
theorem exists_prescribed_circle (hφ : P.IsSheet φ) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {w : ℝ}
    (hw : F.reach / 2 ≤ w) (hw' : w ≤ F.reach) {x : N} (hre : 0 < (φ x).re)
    (hu : (φ x).im * (φ x).im - w * w = 0) (hη : η ≤ P.height x)
    (h0 : P.resolution φ g ε x = 0) (a b c : ℝ) :
    ∃ v, mvfderiv (𝓡 3) (P.resolution φ g ε) x v = a ∧
      mvfderiv (𝓡 3) (fun y => (φ y).im * (φ y).im - w * w) x v = b ∧
        (P.height x ≤ η → mvfderiv (𝓡 3) (fun y => P.height y - η) x v = c) := by
  have hr := F.reach_pos
  have hxs : x ∈ P.side := hF.height_pos.le.trans hη
  have habs : |(φ x).im| = w :=
    (abs_eq_abs.2 (mul_self_eq_mul_self_iff.1 (sub_eq_zero.1 hu))).trans
      (abs_of_pos (by linarith))
  have hne : (φ x).im ≠ 0 := fun h => by rw [h, abs_zero] at habs; linarith
  have huτ : |(φ x).im| ≤ F.radius := by rw [habs]; linarith [F.reach_le]
  have hfar : 0 < (φ x).re → F.reach / 2 ≤ |(φ x).im| := fun _ => hw.trans habs.ge
  obtain ⟨hD, hgx, hle⟩ := hF.gauge_and_level_of_far hφ hxs hfar h0
  have hL : 0 < mvfderiv (𝓡 3) (P.resolution φ g ε) x (F.levelField x) :=
    lt_of_lt_of_le (half_pos ((pow_pos (half_pos hr) 2).trans_le hD))
      (hF.deriv_levelField hφ hg hxs hfar h0)
  obtain ⟨-, l2, l3⟩ := F.level_deriv x hxs (by linarith)
  obtain ⟨s1, -, s3⟩ := F.sheet_deriv x hxs hre.le (by rw [habs]; linarith)
  specialize l2 huτ hre.le
  let R : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mvfderiv (𝓡 3) (P.resolution φ g ε) x
  let U : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mvfderiv (𝓡 3) (fun y => (φ y).im) x
  let H : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mvfderiv (𝓡 3) P.height x
  have hd : ∀ {q : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q →
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) q x := fun hq => (hq x).mdifferentiableAt (by simp)
  have hH := P.isCompactSide.contMDiff
  have hval : ∀ v : EuclideanSpace ℝ (Fin 3),
      mvfderiv (𝓡 3) (fun y => (φ y).im * (φ y).im - w * w) x v = 2 * (φ x).im * U v ∧
        mvfderiv (𝓡 3) (fun y => P.height y - η) x v = H v := fun v => by
    obtain ⟨γ, hγ0, -, hγ⟩ := exists_curve_hasDerivAt x v
    refine ⟨((hγ _ (hd ((hφ.contMDiff_im.mul hφ.contMDiff_im).sub contMDiff_const))).unique
      (((hγ _ (hd hφ.contMDiff_im)).mul (hγ _ (hd hφ.contMDiff_im))).sub_const _)).trans ?_,
      ((hγ _ (hd (hH.sub contMDiff_const))).unique ((hγ _ (hd hH)).sub_const η))⟩
    simp only [comp_apply, hγ0]
    show U v * _ + _ * U v = _
    ring
  set β := b / (2 * (φ x).im)
  have hβ : 2 * (φ x).im * β = b := mul_div_cancel₀ b (mul_ne_zero two_ne_zero hne)
  let V : EuclideanSpace ℝ (Fin 3) := β • F.sheetField x
  by_cases hlow : P.height x ≤ η
  · have hlow' := hlow.trans hF.height_le_radius
    obtain ⟨k1, k2, -⟩ := F.height_deriv x hxs (by linarith [hF.height_le])
    specialize k2 huτ hre.le
    let W : EuclideanSpace ℝ (Fin 3) := V + c • F.heightField x
    refine ⟨W + ((a - R W) / R (F.levelField x)) • F.levelField x, ?_, ?_, fun _ => ?_⟩
    · show R _ = a
      rw [map_add, map_smul, smul_eq_mul,
        div_mul_cancel₀ _ (show R (F.levelField x) ≠ 0 from hL.ne'), add_sub_cancel]
    · refine (hval _).1.trans ?_
      rw [map_add, map_add, map_smul, map_smul, map_smul,
        show U (F.sheetField x) = 1 from s1, show U (F.heightField x) = 0 from k2,
        show U (F.levelField x) = 0 from l2]
      simpa using hβ
    · refine (hval _).2.trans ?_
      rw [map_add, map_add, map_smul, map_smul, map_smul,
        show H (F.sheetField x) = 0 from s3 hlow', show H (F.heightField x) = 1 from k1,
        show H (F.levelField x) = 0 from l3 hlow']
      simp
  · refine ⟨V + ((a - R V) / R (F.levelField x)) • F.levelField x, ?_, ?_,
      fun h => absurd h hlow⟩
    · show R _ = a
      rw [map_add, R.map_smul _ (F.levelField x), smul_eq_mul,
        div_mul_cancel₀ _ (show R (F.levelField x) ≠ 0 from hL.ne'), add_sub_cancel]
    · refine (hval _).1.trans ?_
      rw [map_add, map_smul, map_smul, show U (F.sheetField x) = 1 from s1,
        show U (F.levelField x) = 0 from l2]
      simpa using hβ

omit [SigmaCompactSpace N] in
/-- Of the circles over a given imaginary part on a sphere of zeros one bounds a disc there that
lies on one side of it. -/
theorem exists_disc_of_sphere (hφ : P.IsSheet φ) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {K O : Set N}
    (hO : IsOpen O) (hKc : IsCompact K) (hRO : P.resolved φ g η ε ∩ O = K)
    (hKη : ∀ y ∈ K, η < P.height y)
    (E : K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {w : ℝ} (hw : F.reach / 2 ≤ w)
    (hw' : w ≤ F.reach)
    (hmeet : ∃ x ∈ K, max |(φ x).im| (-(φ x).re) = w) :
    ∃ D : ℂ → N, IsDiscMap D ∧ MapsTo D (closedBall 0 1) K ∧
      (∃ σ : ℝ, |σ| = w ∧ ∀ ζ ∈ sphere (0 : ℂ) 1, (φ (D ζ)).im = σ ∧ 0 < (φ (D ζ)).re) ∧
      ((∀ z ∈ ball (0 : ℂ) 1, w < max |(φ (D z)).im| (-(φ (D z)).re)) ∨
        ∀ z ∈ ball (0 : ℂ) 1, max |(φ (D z)).im| (-(φ (D z)).re) < w) := by
  have hr := F.reach_pos
  have hw0 : 0 < w := by linarith
  have hw2 : w ≤ 1 / 2 := by linarith [F.reach_le, F.radius_le]
  have hφc := hφ.contMDiff.continuous
  have hres := contMDiff_resolution (ε := ε) hφ hg
  have hH := P.isCompactSide.contMDiff
  set d : N → ℝ := fun y => max |(φ y).im| (-(φ y).re)
  have hdc : Continuous d :=
    (Complex.continuous_im.comp hφc).abs.max (Complex.continuous_re.comp hφc).neg
  set C : Set N := {x | x ∈ {y | 0 < (φ y).re} ∩ {y | 0 < cutGauge φ y} ∧
    P.resolution φ g ε x = 0 ∧ (φ x).im * (φ x).im - w * w = 0 ∧ 0 ≤ P.height x - η} with hCdef
  have hCR : C ⊆ P.resolved φ g η ε := fun x hx => ⟨sub_nonneg.1 hx.2.2.2, hx.1.2, hx.2.1⟩
  have hKC : ∀ x ∈ K, d x = w → x ∈ C := fun x hx hdx => by
    obtain ⟨hxR, -⟩ := hRO.ge hx
    have h1 : |(φ x).im| ≤ w := (le_max_left _ _).trans_eq hdx
    have h2 : -(φ x).re ≤ w := (le_max_right |(φ x).im| _).trans_eq hdx
    have e := sq_re_add_sq_im hφ (hF.subset_side hxR)
    have hre : 0 < (φ x).re := by nlinarith [abs_mul_abs_self (φ x).im, abs_nonneg (φ x).im]
    have h3 : |(φ x).im| = w := by
      rcases max_choice |(φ x).im| (-(φ x).re) with h | h
      · exact h.symm.trans hdx
      · linarith [h.symm.trans hdx]
    refine ⟨⟨hre, hxR.2.1⟩, hxR.2.2, ?_, sub_nonneg.2 hxR.1⟩
    rw [← abs_mul_abs_self (φ x).im, h3, sub_self]
  have hCabs : ∀ x ∈ C, |(φ x).im| = w := fun x hx =>
    (abs_eq_abs.2 (mul_self_eq_mul_self_iff.1 (sub_eq_zero.1 hx.2.2.1))).trans (abs_of_pos hw0)
  have hCd : ∀ x ∈ C, d x = w := fun x hx => by
    show max _ _ = w
    rw [hCabs x hx, max_eq_left]
    linarith [show 0 < (φ x).re from hx.1.1]
  have hZ : OneManifoldBoundary fun x : C => P.height x.1 - η :=
    oneManifoldBoundary_pairLevel hres
      ((hφ.contMDiff_im.mul hφ.contMDiff_im).sub contMDiff_const) (hH.sub contMDiff_const)
      ((isOpen_lt continuous_const (Complex.continuous_re.comp hφc)).inter
        (isOpen_lt continuous_const (contMDiff_cutGauge hφ.contMDiff).continuous)) rfl
      (fun x hx => (surjective_mfderiv_pair_iff ((hres x).mdifferentiableAt (by simp))
        ((((hφ.contMDiff_im.mul hφ.contMDiff_im).sub contMDiff_const) x).mdifferentiableAt
          (by simp))).2 fun a b =>
          let ⟨v, h1, h2, _⟩ := hF.exists_prescribed_circle hφ hg hw hw' hx.1.1 hx.2.2.1
            (sub_nonneg.1 hx.2.2.2) hx.2.1 a b 0
          ⟨v, h1, h2⟩)
      fun x hx h0 => (surjective_mfderiv_triple_iff ((hres x).mdifferentiableAt (by simp))
        ((((hφ.contMDiff_im.mul hφ.contMDiff_im).sub contMDiff_const) x).mdifferentiableAt
          (by simp)) (((hH.sub contMDiff_const) x).mdifferentiableAt (by simp))).2 fun a b c =>
          let ⟨v, h1, h2, h3⟩ := hF.exists_prescribed_circle hφ hg hw hw' hx.1.1 hx.2.2.1
            (sub_nonneg.1 hx.2.2.2) hx.2.1 a b c
          ⟨v, h1, h2, h3 (sub_eq_zero.1 h0).le⟩
  have hCc : IsCompact C := by
    rw [show C = P.side ∩ ({x | η ≤ P.height x} ∩ {x | P.resolution φ g ε x = 0} ∩
      {x | (φ x).im * (φ x).im - w * w = 0} ∩ {x | 0 ≤ (φ x).re}) from Set.ext fun x =>
      ⟨fun h => ⟨hF.subset_side (hCR h), ⟨⟨sub_nonneg.1 h.2.2.2, h.2.1⟩, h.2.2.1⟩,
        (show 0 < (φ x).re from h.1.1).le⟩,
      fun ⟨hs, ⟨⟨h1, h2⟩, h3⟩, h4⟩ => by
        have habs : |(φ x).im| = w := (abs_eq_abs.2 (mul_self_eq_mul_self_iff.1
          (sub_eq_zero.1 h3))).trans (abs_of_pos hw0)
        refine ⟨⟨re_pos_of_im_le hφ hs h4 (habs.trans_le hw2), lt_of_lt_of_le ?_
          (sq_im_le_normSq_sub_one _)⟩, h2, h3, sub_nonneg.2 h1⟩
        rw [← sq_abs, habs]
        positivity⟩]
    exact P.isCompact_side.inter_right ((((isClosed_le continuous_const hH.continuous).inter
      (isClosed_eq hres.continuous continuous_const)).inter (isClosed_eq
        (((Complex.continuous_im.comp hφc).mul (Complex.continuous_im.comp hφc)).sub
          continuous_const) continuous_const)).inter
      (isClosed_le continuous_const (Complex.continuous_re.comp hφc)))
  have : CompactSpace C := isCompact_iff_compactSpace.1 hCc
  let cir : C → Set N := fun c => Subtype.val '' connectedComponent c
  have hcirK : ∀ c : C, c.1 ∈ K → cir c ⊆ K := fun c hc =>
    subset_of_isPreconnected hO hKc.isClosed hRO
      (isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn)
      (image_subset_iff.2 fun y _ => hCR y.2) ⟨c.1, mem_image_of_mem _ mem_connectedComponent, hc⟩
  set Fam := cir '' {c | c.1 ∈ K}
  obtain ⟨x, hxK, hxw⟩ := hmeet
  obtain ⟨f, hf, hfK, hfrim, hfin⟩ := exists_disc_avoiding_circles E (F := Fam)
    ((hZ.finite_components.image (Subtype.val '' ·)).subset
      (image_subset_iff.2 fun c _ => ⟨_, mem_range_self c, rfl⟩))
    ⟨_, mem_image_of_mem cir (x := ⟨x, hKC x hxK hxw⟩) hxK⟩
    (by
      rintro _ ⟨c, hc, rfl⟩
      rcases hZ.arc_or_circle c with ⟨ea, hea⟩ | ⟨⟨ec⟩, -⟩
      · have h0 : P.height (ea ⟨0, by simp⟩).1.1 - η = 0 := (hea ⟨0, by simp⟩).2 (Or.inl rfl)
        linarith [hKη _ (hcirK c hc (mem_image_of_mem _ (ea ⟨0, by simp⟩).2))]
      · refine ⟨fun u => (ec.symm u).1.1, continuous_subtype_val.comp
          (continuous_subtype_val.comp ec.symm.continuous), fun u v h => ec.symm.injective
            (Subtype.ext (Subtype.ext h)), ?_⟩
        ext y
        exact ⟨fun ⟨u, hu⟩ => ⟨_, (ec.symm u).2, hu⟩,
          fun ⟨c', hc', hy⟩ => ⟨ec ⟨c', hc'⟩, by simpa using hy⟩⟩)
    (by rintro _ ⟨c, hc, rfl⟩; exact hcirK c hc)
    (by
      rintro _ ⟨c, -, rfl⟩ _ ⟨c', -, rfl⟩ hne
      refine disjoint_left.2 ?_
      rintro _ ⟨a, ha, rfl⟩ ⟨a', ha', he⟩
      refine hne (congrArg (Subtype.val '' ·) ?_)
      rw [connectedComponent_eq ha, connectedComponent_eq ha', Subtype.ext he])
  set L := Complex.orthonormalBasisOneI.repr
  have hL : ∀ z ∈ closedBall (0 : ℂ) 1, L z ∈ planeDisc := fun z hz =>
    mem_closedBall_zero_iff.2 ((L.norm_map z).trans_le (mem_closedBall_zero_iff.1 hz))
  classical
  let D : ℂ → N := fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then f ⟨L z, hL z hz⟩ else x
  have hDf : ∀ z (hz : z ∈ closedBall (0 : ℂ) 1), D z = f ⟨L z, hL z hz⟩ := fun z hz => dif_pos hz
  have hD : IsDiscMap D := ⟨continuousOn_iff_continuous_domRestrict.2
      ((hf.continuous.comp ((L.continuous.comp continuous_subtype_val).subtype_mk _)).congr
        fun z => (hDf z.1 z.2).symm),
    fun z hz z' hz' h => L.injective (Subtype.mk.inj
      (hf.injective (((hDf z hz).symm.trans h).trans (hDf z' hz'))))⟩
  have hDK : MapsTo D (closedBall 0 1) K := fun z hz => by
    rw [hDf z hz]
    exact hfK (mem_range_self _)
  refine ⟨D, hD, hDK, ?_, ?_⟩
  · obtain ⟨c, hc, hceq⟩ := hfrim
    have hrim : ∀ ζ ∈ sphere (0 : ℂ) 1, D ζ ∈ cir c := fun ζ hζ => by
      rw [hceq, hDf ζ (sphere_subset_closedBall hζ)]
      exact mem_image_of_mem f ((L.norm_map ζ).trans (mem_sphere_zero_iff_norm.1 hζ))
    refine ⟨(φ c.1).im, hCabs c.1 c.2, fun ζ hζ => ?_⟩
    obtain ⟨a, ha, hae⟩ := hrim ζ hζ
    rw [← hae]
    refine ⟨?_, a.2.1.1⟩
    by_contra hne
    have hmem := (((isPreconnected_connectedComponent (x := c)).image _
      continuous_subtype_val.continuousOn).image (fun y => (φ y).im)
      (Complex.continuous_im.comp hφc).continuousOn).ordConnected.uIcc_subset
      (mem_image_of_mem (fun y => (φ y).im) (mem_image_of_mem Subtype.val ha))
      (mem_image_of_mem (fun y => (φ y).im) (mem_image_of_mem Subtype.val mem_connectedComponent))
    have hneg : (φ a.1).im = -(φ c.1).im :=
      (abs_eq_abs.1 ((hCabs a.1 a.2).trans (hCabs c.1 c.2).symm)).resolve_left hne
    obtain ⟨_, ⟨b, -, rfl⟩, hb⟩ := hmem (show (0 : ℝ) ∈ uIcc (φ a.1).im (φ c.1).im by
      rw [hneg, mem_uIcc]
      rcases le_total 0 (φ c.1).im with h | h
      · exact Or.inl ⟨by linarith, h⟩
      · exact Or.inr ⟨h, by linarith⟩)
    have hbw := hCabs b.1 b.2
    rw [show (φ b.1).im = 0 from hb, abs_zero] at hbw
    exact hw0.ne hbw
  · have hoff : ∀ z ∈ ball (0 : ℂ) 1, d (D z) ≠ w := fun z hz hdz => by
      have hz' := ball_subset_closedBall hz
      refine disjoint_left.1 (hfin _ (mem_image_of_mem cir (x := ⟨D z, hKC _ (hDK hz') hdz⟩)
        (hDK hz'))) (mem_image_of_mem _ mem_connectedComponent) ?_
      exact ⟨⟨L z, hL z hz'⟩, (L.norm_map z).trans_lt (mem_ball_zero_iff.1 hz), (hDf z hz').symm⟩
    by_contra! hcon
    obtain ⟨⟨z₁, hz₁, h₁⟩, z₂, hz₂, h₂⟩ := hcon
    obtain ⟨z, hz, hdz⟩ := ((convex_ball (0 : ℂ) 1).isPreconnected.image (fun z => d (D z))
      (hdc.comp_continuousOn (hD.continuousOn.mono ball_subset_closedBall))).ordConnected.out
      (mem_image_of_mem _ hz₁) (mem_image_of_mem _ hz₂) (show w ∈ Icc _ _ from ⟨h₁, h₂⟩)
    exact hoff z hz hdz

omit [SigmaCompactSpace N] in
/-- A disc of zeros inside the far side gives one in the level with rim in the sheet. -/
theorem exists_disc_level (hφ : P.IsSheet φ) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {D : ℂ → N}
    (hD : IsDiscMap D) (hDR : MapsTo D (closedBall 0 1) (P.resolved φ g η ε)) {w σ : ℝ}
    (hw : F.reach / 2 < w) (hw' : w ≤ F.reach) (hσ : |σ| = w)
    (hrim : ∀ ζ ∈ sphere (0 : ℂ) 1, (φ (D ζ)).im = σ ∧ 0 < (φ (D ζ)).re)
    (hball : ∀ z ∈ ball (0 : ℂ) 1, w < max |(φ (D z)).im| (-(φ (D z)).re)) :
    ∃ f : ℂ → N, IsDiscMap f ∧ MapsTo f (closedBall 0 1) {x | 0 < P.height x ∧ g x = 0} ∧
      MapsTo f (ball 0 1) (P.sheet φ)ᶜ ∧ MapsTo f (sphere 0 1) (P.sheet φ) := by
  have hr := F.reach_pos
  obtain ⟨e, -, he⟩ := hF.exists_homeomorph_far hφ hg
  have hfarw : ∀ z ∈ closedBall (0 : ℂ) 1,
      (z ∈ ball (0 : ℂ) 1 → D z ∈ farRegion φ w) ∧ D z ∈ farRegion φ (F.reach / 2) := fun z hz => by
    have key : ∀ a, 0 ≤ a → a < max |(φ (D z)).im| (-(φ (D z)).re) → D z ∈ farRegion φ a :=
      fun a ha h => (lt_max_iff.1 h).symm.imp (fun h' => by linarith) id
    refine ⟨fun hb => key w (by linarith) (hball z hb), key _ (by linarith) ?_⟩
    rw [← ball_union_sphere] at hz
    rcases hz with hb | hs
    · exact hw.trans (hball z hb)
    · exact lt_max_of_lt_left (by rw [(hrim z hs).1, hσ]; exact hw)
  set D₁ : ℂ → N := fun z => F.levelFlow (-g (D z)) (D z)
  have hfacts : ∀ z ∈ closedBall (0 : ℂ) 1, D₁ z ∈ P.side ∧ g (D₁ z) = 0 ∧
      η ≤ P.height (D₁ z) ∧ (z ∈ ball (0 : ℂ) 1 → D₁ z ∈ farRegion φ w) := fun z hz => by
    have hzs := hF.subset_side (hDR hz)
    obtain ⟨-, hgz, hle⟩ := hF.gauge_and_level_of_far hφ hzs
      (fun hre => ((hfarw z hz).2.resolve_left fun h : (φ (D z)).re < 0 => h.not_gt hre).le)
      (hDR hz).2.2
    obtain ⟨o1, o2, -, -, -, o6, o7⟩ :=
      F.level_orbit (D z) hzs (by linarith) (-g (D z)) (by rw [abs_neg]; linarith)
    exact ⟨o1, by rw [o2, add_neg_cancel], (hF.height_le_iff o6 o7).2 (hDR hz).1, fun hb =>
      ((levelFlow_regions hφ hzs (hgz.trans hle) (by rw [abs_neg]; exact hgz.trans hle) hw').1).2
        ((hfarw z hz).1 hb)⟩
  have hD₁ : IsDiscMap D₁ := by
    refine ⟨F.isFlowOf_levelFlow.contMDiff.continuous.comp_continuousOn
      ((hg.continuous.comp_continuousOn hD.continuousOn).neg.prodMk hD.continuousOn),
      fun z hz z' hz' h => hD.injOn hz hz' ?_⟩
    have h' := e.injective (a₁ := ⟨D z, hDR hz, (hfarw z hz).2⟩)
      (a₂ := ⟨D z', hDR hz', (hfarw z' hz').2⟩) (Subtype.ext (by rw [he, he]; exact h))
    exact congrArg Subtype.val h'
  have hrim₁ : ∀ ζ ∈ sphere (0 : ℂ) 1, φ (D₁ ζ) = φ (D ζ) := fun ζ hζ => by
    have hzs := hF.subset_side (hDR (sphere_subset_closedBall hζ))
    obtain ⟨hu, hre⟩ := hrim ζ hζ
    obtain ⟨-, hgz, hle⟩ := hF.gauge_and_level_of_far hφ hzs
      (fun _ => by rw [hu, hσ]; exact hw.le) (hDR (sphere_subset_closedBall hζ)).2.2
    exact (F.level_orbit (D ζ) hzs (by linarith) (-g (D ζ)) (by rw [abs_neg]; linarith)).2.2.1
      (by rw [hu, hσ]; linarith [F.reach_le]) hre.le
  set A : ℂ → ℝ → N := fun ζ t => F.sheetFlow (-(t * σ)) (D₁ ζ)
  have hA : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      A ζ t ∈ P.side ∧ 0 < (φ (A ζ t)).re ∧ (φ (A ζ t)).im = (1 - t) * σ ∧
        g (A ζ t) = 0 ∧ η ≤ P.height (A ζ t) := by
    intro ζ hζ t ht
    obtain ⟨h1, h2, h3, -⟩ := hfacts ζ (sphere_subset_closedBall hζ)
    obtain ⟨hu, hre⟩ := hrim ζ hζ
    obtain ⟨o1, o2, o3, o4, -, o6, o7⟩ := F.sheet_orbit (D₁ ζ) h1
      (by rw [hrim₁ ζ hζ]; exact hre.le) (by rw [hrim₁ ζ hζ, hu, hσ]; linarith) (-(t * σ))
      (by rw [abs_neg, abs_mul, hσ, abs_of_nonneg ht.1]; nlinarith [ht.2])
    refine ⟨o1, o2, ?_, (o4 (by rw [h2, abs_zero]; linarith [F.radius_pos])).trans h2,
      (hF.height_le_iff o6 o7).2 h3⟩
    rw [o3, hrim₁ ζ hζ, hu]
    ring
  have hw0 : 0 < w := (half_pos hr).trans hw
  obtain ⟨f, hf, hfrim, hfin⟩ := hD₁.exists_extend_annulus (A := A)
    (F.isFlowOf_sheetFlow.contMDiff.continuous.comp_continuousOn
      (((continuous_snd.mul continuous_const).neg.continuousOn).prodMk
        (hD₁.continuousOn.comp continuousOn_fst fun p hp => sphere_subset_closedBall hp.1)))
    (by
      rintro ⟨ζ, t⟩ ⟨hζ, ht⟩ ⟨ζ', t'⟩ ⟨hζ', ht'⟩ h
      have h' : A ζ t = A ζ' t' := h
      have hu := (hA ζ hζ t ht).2.2.1
      rw [h', (hA ζ' hζ' t' ht').2.2.1] at hu
      obtain rfl : t' = t := by
        linarith [mul_right_cancel₀ (show σ ≠ 0 from fun h => by
          rw [h, abs_zero] at hσ; exact hw0.ne hσ) hu]
      exact Prod.ext (hD₁.injOn (sphere_subset_closedBall hζ) (sphere_subset_closedBall hζ')
        (flow_injective F.isFlowOf_sheetFlow _ h')) rfl)
    (fun ζ _ => by simp [A, F.isFlowOf_sheetFlow.map_zero])
    (by
      rintro ζ hζ t ht ⟨z, hz, he'⟩
      obtain ⟨-, hre, hu, -, -⟩ := hA ζ hζ t (Ioc_subset_Icc_self ht)
      have hlt : |(φ (A ζ t)).im| < w := by
        rw [hu, abs_mul, hσ, abs_of_nonneg (by linarith [ht.2])]
        nlinarith [ht.1]
      rw [← ball_union_sphere] at hz
      rcases hz with hb | hs
      · rcases (he' ▸ (hfacts z (ball_subset_closedBall hb)).2.2.2 hb :
          A ζ t ∈ farRegion φ w) with h | h
        · exact (show (φ (A ζ t)).re < 0 from h).not_gt hre
        · exact (show w < |(φ (A ζ t)).im| from h).not_gt hlt
      · rw [← he', hrim₁ z hs, (hrim z hs).1, hσ] at hlt
        exact lt_irrefl _ hlt)
  refine ⟨f, hf, fun z hz => ?_, fun z hz hsheet => ?_, fun z hz => ?_⟩
  · rcases hfin z hz with ⟨y, hy, e'⟩ | ⟨ζ, hζ, t, ht, e', -⟩
    · exact e' ▸ ⟨hF.height_pos.trans_le (hfacts y hy).2.2.1, (hfacts y hy).2.1⟩
    · exact e' ▸ ⟨hF.height_pos.trans_le (hA ζ hζ t ht).2.2.2.2, (hA ζ hζ t ht).2.2.2.1⟩
  · have hone : (φ (f z)).re = 1 ∧ (φ (f z)).im = 0 := by simp [hsheet.2]
    rcases hfin z (ball_subset_closedBall hz) with ⟨y, hy, e'⟩ | ⟨ζ, hζ, t, ht, e', ht1⟩
    · rw [← e'] at hone
      rw [← ball_union_sphere] at hy
      rcases hy with hb | hs
      · rcases (hfacts y (ball_subset_closedBall hb)).2.2.2 hb with h | h
        · linarith [show (φ (D₁ y)).re < 0 from h, hone.1]
        · have h' : w < |(φ (D₁ y)).im| := h
          rw [hone.2, abs_zero] at h'
          linarith
      · rw [hrim₁ y hs, (hrim y hs).1] at hone
        rw [hone.2, abs_zero] at hσ
        exact hw0.ne hσ
    · rw [e', (hA ζ hζ t ht).2.2.1] at hone
      rcases mul_eq_zero.1 hone.2 with h | h
      · linarith [ht1 hz]
      · rw [h, abs_zero] at hσ
        exact hw0.ne hσ
  · obtain ⟨h1, h2, h3, -⟩ := hA z hz 1 (right_mem_Icc.2 zero_le_one)
    rw [hfrim z hz]
    exact ⟨h1, hφ.eq_one_of_im_eq_zero h1 (by rw [h3, sub_self, zero_mul]) h2.le⟩

omit [SigmaCompactSpace N] in
/-- A disc of zeros inside the near side gives one in the sheet with rim in the level. -/
theorem exists_disc_sheet (hφ : P.IsSheet φ) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {D : ℂ → N}
    (hD : IsDiscMap D) (hDR : MapsTo D (closedBall 0 1) (P.resolved φ g η ε)) {w σ : ℝ}
    (hw : F.reach / 2 ≤ w) (hw' : w < F.reach) (hσ : |σ| = w)
    (hrim : ∀ ζ ∈ sphere (0 : ℂ) 1, (φ (D ζ)).im = σ ∧ 0 < (φ (D ζ)).re)
    (hball : ∀ z ∈ ball (0 : ℂ) 1, max |(φ (D z)).im| (-(φ (D z)).re) < w) :
    ∃ f : ℂ → N, IsDiscMap f ∧ MapsTo f (closedBall 0 1) (P.sheet φ) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, g (f z) = 0 := by
  have hr := F.reach_pos
  have hε := hF.eps_pos
  have hw0 : 0 < w := (half_pos hr).trans_le hw
  have hw2 : w ≤ 1 / 2 := by linarith [F.reach_le, F.radius_le]
  obtain ⟨e, he⟩ := hF.exists_homeomorph_near hφ hg
  have hnear : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < (φ (D z)).re ∧ |(φ (D z)).im| ≤ w := fun z hz => by
    rw [← ball_union_sphere] at hz
    rcases hz with hb | hs
    · have hzs := hF.subset_side (hDR (ball_subset_closedBall hb))
      obtain ⟨h1, h2⟩ := max_lt_iff.1 (hball z hb)
      refine ⟨?_, h1.le⟩
      nlinarith [sq_re_add_sq_im hφ hzs, abs_mul_abs_self (φ (D z)).im,
        abs_nonneg (φ (D z)).im]
    · exact ⟨(hrim z hs).2, by rw [(hrim z hs).1, hσ]⟩
  -- the level function over the rim
  set gσ := 2 * ε * gaugeRatio σ
  have hgσ : |gσ| = 2 * ε * gaugeRatio w := by
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * ε), abs_gaugeRatio, hσ]
  have hb : 0 < |gσ| ∧ |gσ| ≤ F.reach := by
    obtain ⟨-, h2, h3⟩ := gaugeRatio_bounds hw0.ne' (by rwa [abs_of_pos hw0])
    have hκ := h3.2 hw0
    rw [abs_of_pos hκ, abs_of_pos hw0, le_div_iff₀ hw0] at h2
    rw [hgσ]
    refine ⟨by positivity, le_of_mul_le_mul_right ?_ hw0⟩
    calc 2 * ε * gaugeRatio w * w = 2 * ε * (gaugeRatio w * w) := by ring
      _ ≤ 2 * ε * 1 := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ ≤ F.reach * w := by
          nlinarith [hF.eps_speed, F.one_le_speed, F.reach_le, F.radius_le,
            mul_le_mul_of_nonneg_left hw hr.le, mul_pos hr hr]
  set D₂ : ℂ → N := fun z => F.sheetFlow (-(φ (D z)).im) (D z)
  have hfacts : ∀ z ∈ closedBall (0 : ℂ) 1, D₂ z ∈ P.sheet φ ∧ |gσ| ≤ |g (D₂ z)| ∧
      (z ∈ sphere (0 : ℂ) 1 → g (D₂ z) = gσ) := fun z hz => by
    have hzs := hF.subset_side (hDR hz)
    obtain ⟨hre, hu⟩ := hnear z hz
    have hne := im_ne_zero_of_gauge_pos hφ hzs (hDR hz).2.1 hre.le
    have hgz := (hF.deriv_sheetField hφ hg (hF.height_pos.trans_le (hDR hz).1) hre
      (by linarith) hne (hDR hz).2.2).1
    rw [heightProfile_of_ge hε (by linarith [hF.eps_le, (hDR hz).1])] at hgz
    obtain ⟨o1, o2, o3, o4, o5, -, -⟩ := F.sheet_orbit (D z) hzs hre.le (by linarith)
      (-(φ (D z)).im) (by rw [abs_neg]; linarith)
    have hlow : |gσ| ≤ |g (D z)| := by
      rw [hgσ, hgz, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * ε)]
      exact mul_le_mul_of_nonneg_left (gaugeRatio_le_abs hne hu) (by linarith)
    refine ⟨⟨o1, hφ.eq_one_of_im_eq_zero o1 (by rw [o3, add_neg_cancel]) o2.le⟩, ?_, fun hs => ?_⟩
    · rcases le_or_gt |g (D z)| (F.radius / 2) with hle | hgt
      · rwa [show g (D₂ z) = g (D z) from o4 hle]
      · have := abs_sub_abs_le_abs_sub (g (D z)) (g (D₂ z))
        rw [abs_sub_comm] at this
        linarith [show |g (D₂ z) - g (D z)| ≤ F.radius / 4 from o5, hb.2, F.reach_le]
    · have hval : g (D z) = gσ := by rw [hgz, (hrim z hs).1]
      exact (o4 (by rw [hval]; linarith [hb.2, F.reach_le])).trans hval
  have hD₂ : IsDiscMap D₂ := by
    refine ⟨F.isFlowOf_sheetFlow.contMDiff.continuous.comp_continuousOn
      (((continuous_im hφ).comp_continuousOn hD.continuousOn).neg.prodMk hD.continuousOn),
      fun z hz z' hz' h => hD.injOn hz hz' ?_⟩
    have hn : ∀ y ∈ closedBall (0 : ℂ) 1, D y ∈ nearRegion φ F.reach := fun y hy =>
      ⟨(hnear y hy).1, (hnear y hy).2.trans_lt hw'⟩
    exact congrArg Subtype.val (e.injective (a₁ := ⟨D z, hDR hz, hn z hz⟩)
      (a₂ := ⟨D z', hDR hz', hn z' hz'⟩) (Subtype.ext (by rw [he, he]; exact h)))
  set A : ℂ → ℝ → N := fun ζ t => F.levelFlow (-(t * gσ)) (D₂ ζ)
  have hA : ∀ ζ ∈ sphere (0 : ℂ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      A ζ t ∈ P.sheet φ ∧ g (A ζ t) = (1 - t) * gσ := by
    intro ζ hζ t ht
    obtain ⟨⟨hs, h1⟩, -, hval⟩ := hfacts ζ (sphere_subset_closedBall hζ)
    specialize hval hζ
    obtain ⟨o1, o2, o3, -⟩ := F.level_orbit (D₂ ζ) hs (by rw [hval]; linarith [hb.2])
      (-(t * gσ)) (by rw [abs_neg, abs_mul, abs_of_nonneg ht.1]; nlinarith [hb.1, hb.2, ht.2])
    exact ⟨⟨o1, (o3 (by rw [h1, Complex.one_im, abs_zero]; linarith [F.radius_pos])
      (by rw [h1, Complex.one_re]; exact zero_le_one)).trans h1⟩, by rw [o2, hval]; ring⟩
  obtain ⟨f, hf, hfrim, hfin⟩ := hD₂.exists_extend_annulus (A := A)
    (F.isFlowOf_levelFlow.contMDiff.continuous.comp_continuousOn
      (((continuous_snd.mul continuous_const).neg.continuousOn).prodMk
        (hD₂.continuousOn.comp continuousOn_fst fun p hp => sphere_subset_closedBall hp.1)))
    (by
      rintro ⟨ζ, t⟩ ⟨hζ, ht⟩ ⟨ζ', t'⟩ ⟨hζ', ht'⟩ h
      have h' : A ζ t = A ζ' t' := h
      have hv := (hA ζ hζ t ht).2
      rw [h', (hA ζ' hζ' t' ht').2] at hv
      obtain rfl : t' = t := by linarith [mul_right_cancel₀ (abs_pos.1 hb.1) hv]
      exact Prod.ext (hD₂.injOn (sphere_subset_closedBall hζ) (sphere_subset_closedBall hζ')
        (flow_injective F.isFlowOf_levelFlow _ h')) rfl)
    (fun ζ _ => by simp [A, F.isFlowOf_levelFlow.map_zero])
    (by
      rintro ζ hζ t ht ⟨z, hz, he'⟩
      have hlow := (hfacts z hz).2.1
      rw [he', (hA ζ hζ t (Ioc_subset_Icc_self ht)).2, abs_mul (1 - t),
        abs_of_nonneg (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t)] at hlow
      nlinarith [hb.1, ht.1])
  refine ⟨f, hf, fun z hz => ?_, fun z hz => ?_⟩
  · rcases hfin z hz with ⟨y, hy, e'⟩ | ⟨ζ, hζ, t, ht, e', -⟩
    · exact e' ▸ (hfacts y hy).1
    · exact e' ▸ (hA ζ hζ t ht).1
  · rw [hfrim z hz, (hA z hz 1 (right_mem_Icc.2 zero_le_one)).2, sub_self, zero_mul]

omit [SigmaCompactSpace N] in
/-- There is no sphere of zeros above the height. -/
theorem false_of_sphere (hφ : P.IsSheet φ) (hg : P.IsCompetitor g)
    (hfree : SphereFree (P.sheet φ))
    (hS : ∀ D : ℂ → N, IsDiscMap D → MapsTo D (closedBall 0 1) (P.sheet φ) →
      ∃ z ∈ sphere (0 : ℂ) 1, g (D z) ≠ 0)
    (hT : ∀ f : ℂ → N, IsDiscMap f →
      MapsTo f (closedBall 0 1) {x | 0 < P.height x ∧ g x = 0} →
      MapsTo f (ball 0 1) (P.sheet φ)ᶜ → ∃ z ∈ sphere (0 : ℂ) 1, f z ∉ P.sheet φ)
    {K O : Set N} (hO : IsOpen O) (hKc : IsCompact K) (hRO : P.resolved φ g η ε ∩ O = K)
    (hKη : ∀ y ∈ K, η < P.height y)
    (E : K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : False := by
  have hr := F.reach_pos
  have hφc := hφ.contMDiff.continuous
  set R := P.resolved φ g η ε
  have hKR : K ⊆ R := fun y hy => (hRO.ge hy).1
  set w := 3 * F.reach / 4 with hwdef
  by_cases hAll : K ⊆ farRegion φ (F.reach / 2)
  · obtain ⟨e, -, he⟩ := hF.exists_homeomorph_far hφ hg.contMDiff
    refine false_of_sphere_graph (W := farRegion φ (F.reach / 2) ∩ {z | η < P.height z})
      (O := O) e (inter_subset_left.trans inter_subset_left)
      ((isOpen_farRegion hφc _).inter (isOpen_lt continuous_const P.continuous_height))
      (fun y hy => ⟨⟨hy.1, (show η < P.height y from hy.2.2).le⟩, hy.2.1⟩) hO (Subset.antisymm
        (fun y hy => hRO.le ⟨hy.1.1, hy.2⟩) fun y hy => ⟨⟨hKR hy, hAll hy⟩, (hRO.ge hy).2⟩)
      hKc E (fun x hx => ⟨(e x).2.2, ?_⟩) hg.sphereFree
    have hxs := hF.subset_side x.2.1
    obtain ⟨-, hgx, hle⟩ := hF.gauge_and_level_of_far hφ hxs
      (fun hre => (x.2.2.resolve_left fun h : (φ x.1).re < 0 => h.not_gt hre).le) x.2.1.2.2
    obtain ⟨-, -, -, -, -, o6, o7⟩ :=
      F.level_orbit x.1 hxs (by linarith) (-g x.1) (by rw [abs_neg]; linarith)
    show η < P.height (e x).1
    rw [he]
    exact hF.height_lt o6 o7 (hKη _ hx)
  by_cases hAll' : K ⊆ nearRegion φ F.reach
  · obtain ⟨e, he⟩ := hF.exists_homeomorph_near hφ hg.contMDiff
    refine false_of_sphere_graph (W := {z | 2 * ε * gaugeRatio F.reach < |g z|} ∩
      {z | η < P.height z}) (O := O) e (inter_subset_left.trans inter_subset_left)
      ((isOpen_lt continuous_const hg.contMDiff.continuous.abs).inter
        (isOpen_lt continuous_const P.continuous_height))
      (fun y hy => ⟨⟨hy.1, (show η < P.height y from hy.2.2).le⟩, hy.2.1⟩) hO (Subset.antisymm
        (fun y hy => hRO.le ⟨hy.1.1, hy.2⟩) fun y hy => ⟨⟨hKR hy, hAll' hy⟩, (hRO.ge hy).2⟩)
      hKc E (fun x hx => ⟨(e x).2.2, ?_⟩) hfree
    obtain ⟨-, -, -, -, -, o6, o7⟩ := F.sheet_orbit x.1 (hF.subset_side x.2.1) x.2.2.1.le
      ((show |(φ x.1).im| < F.reach from x.2.2.2).le.trans (by linarith)) (-(φ x.1).im)
      (by rw [abs_neg]; linarith [show |(φ x.1).im| < F.reach from x.2.2.2])
    show η < P.height (e x).1
    rw [he]
    exact hF.height_lt o6 o7 (hKη _ hx)
  obtain ⟨x₁, hx₁, hx₁'⟩ := not_subset.1 hAll
  obtain ⟨x₂, hx₂, hx₂'⟩ := not_subset.1 hAll'
  set d : N → ℝ := fun y => max |(φ y).im| (-(φ y).re)
  have hd₁ : d x₁ ≤ w := by
    simp only [farRegion, mem_ofPred_eq, not_or, not_lt] at hx₁'
    exact max_le (by linarith [hx₁'.2]) (by linarith [hx₁'.1])
  have hd₂ : w ≤ d x₂ := by
    simp only [nearRegion, mem_ofPred_eq, not_and, not_lt] at hx₂'
    rcases lt_or_ge 0 (φ x₂).re with hre | hre
    · exact le_max_of_le_left (by linarith [hx₂' hre])
    · rcases le_or_gt w |(φ x₂).im| with h | h
      · exact le_max_of_le_left h
      · refine le_max_of_le_right ?_
        nlinarith [sq_re_add_sq_im hφ (hF.subset_side (hKR hx₂)),
          abs_mul_abs_self (φ x₂).im, abs_nonneg (φ x₂).im, F.reach_le, F.radius_le]
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ _)
  have hKpre : IsPreconnected K := isPreconnected_iff_preconnectedSpace.2
    (E.symm.surjective.denseRange.preconnectedSpace E.symm.continuous)
  obtain ⟨x, hx, hxw⟩ := (hKpre.image d ((Complex.continuous_im.comp hφc).abs.max
    (Complex.continuous_re.comp hφc).neg).continuousOn).ordConnected.out
    (mem_image_of_mem d hx₁) (mem_image_of_mem d hx₂) (show w ∈ Icc _ _ from ⟨hd₁, hd₂⟩)
  obtain ⟨D, hD, hDK, ⟨σ, hσ, hrim⟩, hside⟩ := hF.exists_disc_of_sphere hφ hg.contMDiff hO hKc
    hRO hKη E (w := w) (by linarith) (by linarith) ⟨x, hx, hxw⟩
  rcases hside with hball | hball
  · obtain ⟨f, hf, h1, h2, h3⟩ := hF.exists_disc_level hφ hg.contMDiff hD
      (fun z hz => hKR (hDK hz)) (by linarith) (by linarith) hσ hrim hball
    obtain ⟨z, hz, hne⟩ := hT f hf h1 h2
    exact hne (h3 hz)
  · obtain ⟨f, hf, h1, h2⟩ := hF.exists_disc_sheet hφ hg.contMDiff hD
      (fun z hz => hKR (hDK hz)) (by linarith) (by linarith) hσ hrim hball
    obtain ⟨z, hz, hne⟩ := hS f hf h1
    exact hne (h2 z hz)

/-- In thin cuts a resolution has no spheres. -/
theorem eventually_sphereFree_child (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ)
    (hg : P.IsCompetitor g) (hfree : SphereFree (P.sheet φ))
    (hS : ∀ D : ℂ → N, IsDiscMap D → MapsTo D (closedBall 0 1) (P.sheet φ) →
      ∃ z ∈ sphere (0 : ℂ) 1, g (D z) ≠ 0)
    (hT : ∀ f : ℂ → N, IsDiscMap f →
      MapsTo f (closedBall 0 1) {x | 0 < P.height x ∧ g x = 0} →
      MapsTo f (ball 0 1) (P.sheet φ)ᶜ → ∃ z ∈ sphere (0 : ℂ) 1, f z ∉ P.sheet φ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ C : Piece N, P.IsChildOfWidth φ δ C →
      C.IsSignedLevel (P.resolution φ g ε) →
        SphereFree (C.side ∩ P.resolution φ g ε ⁻¹' {0}) := by
  obtain ⟨b, hb, hbD⟩ := hF.exists_pos_le_gauge hφ hg.contMDiff
  filter_upwards [Ioc_mem_nhdsGT (mul_pos hb hF.height_pos)] with δ hδ C hC hh x hx
  refine ⟨fun E => ?_⟩
  obtain ⟨-, hoff⟩ := hh.sphere_component hN hx E
  have hres := contMDiff_resolution (ε := ε) hφ hg.contMDiff
  set S := C.side ∩ P.resolution φ g ε ⁻¹' {0}
  set K := connectedComponentIn S x
  obtain ⟨O, hO, hOK⟩ :=
    exists_isOpen_inter_eq_connectedComponentIn hh.isCompact (hh.finite_components hN) x
  have hKS : K ⊆ S := connectedComponentIn_subset _ _
  have hxK : x ∈ K := mem_connectedComponentIn hx
  have hKc : IsCompact K := hh.isCompact.of_isClosed_subset (closure_subset_iff_isClosed.1
    (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn (subset_closure hxK)
      (closure_minimal hKS hh.isCompact.isClosed))) hKS
  set O' := O ∩ {z | 0 < C.height z}
  have hO' : IsOpen O' := hO.inter (isOpen_lt continuous_const C.continuous_height)
  set A : Set N := {z | z ∈ univ ∧ 0 ≤ P.cutHeight φ δ z ∧ P.resolution φ g ε z = 0} with hAdef
  have hKpos : ∀ y ∈ K, 0 < C.height y := fun y hy =>
    lt_of_le_of_ne (hKS hy).1 (Ne.symm (hoff y hy))
  have hAO : A ∩ O' = K := Subset.antisymm
    (fun z ⟨hz, hzO, hpos⟩ => hOK.le ⟨⟨(show 0 < C.height z from hpos).le, hz.2.2⟩, hzO⟩)
    fun y hy => ⟨⟨mem_univ y, hC.cutHeight_nonneg (hKS hy).1, (hKS hy).2⟩,
      (hOK.ge hy).2, hKpos y hy⟩
  have hAc : IsCompact A := by
    rw [show A = {z | 0 ≤ P.cutHeight φ δ z} ∩ P.resolution φ g ε ⁻¹' {0} from
      Set.ext fun z => ⟨fun h => h.2, fun h => ⟨mem_univ z, h⟩⟩]
    exact ((hC.1.2 δ ⟨hC.1.1, le_rfl⟩).1.isCompact).inter_right
      (isClosed_singleton.preimage hres.continuous)
  have hpos : ∀ z ∈ A, 0 < P.height z ∧ 0 < cutGauge φ z := fun z hz => by
    obtain ⟨h1, h2⟩ := P.cutHeight_nonneg_subset hδ.1 hz.2.1
    exact ⟨h1, Complex.normSq_pos.2
      (sub_ne_zero.2 fun h => h2 ⟨(show 0 < P.height z from h1).le, h⟩)⟩
  obtain ⟨z, hz, hmin⟩ := hKc.exists_isMinOn ⟨x, hxK⟩ P.continuous_height.continuousOn
  have hzη : η < P.height z := by
    by_contra! hle
    obtain ⟨y, ⟨hyA, hyO⟩, hlt⟩ := exists_lt_of_level_raise hres
      (contMDiff_cutHeight (P := P) hφ.contMDiff δ) P.isCompactSide.contMDiff isOpen_univ
      hAdef hAc (fun p hp hpc => hF.exists_descent hφ hg.contMDiff (hpos p hp).1 (hpos p hp).2
        hp.2.2 hpc δ) (hAO.ge hz).1 hle
      (by rw [← hC.height_eq (hKS hz).1]; exact hKpos z hz)
      (hO'.mem_nhds (hAO.ge hz).2)
    exact (hmin (hAO.le ⟨hyA, hyO⟩) : P.height z ≤ P.height y).not_gt hlt
  have hKη : ∀ y ∈ K, η < P.height y := fun y hy => hzη.trans_le (hmin hy)
  refine hF.false_of_sphere hφ hg hfree hS hT hO' hKc (Subset.antisymm (fun y hy => ?_)
    fun y hy => ⟨⟨(hKη y hy).le, (hpos y (hAO.ge hy).1).2, (hKS hy).2⟩, (hAO.ge hy).2⟩) hKη E
  obtain ⟨⟨hη, hD, h0⟩, hyO⟩ := hy
  refine hAO.le ⟨⟨mem_univ y, ?_, h0⟩, hyO⟩
  show 0 ≤ cutGauge φ y * P.height y - δ
  linarith [hδ.2, mul_le_mul (hbD y (hF.height_pos.le.trans hη) hη hD h0) hη hF.height_pos.le
    hD.le]

end CrossingFrame.IsFine

end Canon.Sutured.Piece

end
