import Canon.Lemmas.Skein.SLnWeb.StandardWall
import Canon.Lemmas.Skein.Wall.BallOff

/-!
# Moves shrunk off a wall

A move of webs in a coordinate ball, or in a coordinate half-ball at the boundary, is isotopic,
web by web, to the same move in a ball or half-ball with no point over a given wall curve: the
ball shrinks into itself about a point off the wall, the half-disc about its centre on the
boundary.

## Main results

* `Skein.FramedWeb.IsBallMove.exists_off_wall`: balls.
* `Skein.FramedWeb.IsWallMove.exists_off_wall`: half-balls.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein.FramedWeb

open SLnCounit

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {A : Set S} {n : ℕ} {ι : Type*}
  {W : ι → FramedWeb (𝓡∂ 2) S n}

/-- **A move in a ball is shrunk off the wall.** -/
theorem IsBallMove.exists_off_wall [T2Space S] (hA : IsWallCurve (𝓡∂ 2) A)
    {P : ι → Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)))}
    {V : ι → Set (EuclideanSpace ℝ (Fin 3))} (h : IsBallMove o W P V) :
    ∃ (φ : EuclideanSpace ℝ (Fin 3) → S × ℝ) (W' : ι → FramedWeb (𝓡∂ 2) S n),
      IsOrientedBall (thickenedOrientation o) φ ∧
      Disjoint (φ '' standardBall) (Prod.fst ⁻¹' A) ∧ (∀ i, (W i).Isotopic (W' i)) ∧
      (∀ i, (W' i).HasPicture φ standardBall (P i) (V i) fun _ => ∅) ∧
      ∀ i j, AgreeOutside (φ '' standardBall) (W' i) (W' j) := by
  obtain ⟨φ₀, hφ₀, hpic₀, hout₀⟩ := h
  obtain ⟨φ, hφ, hinj, heq⟩ := hφ₀.exists_injective
  have hpic : ∀ i, (W i).HasPicture φ standardBall (P i) (V i) fun _ => ∅ := fun i =>
    (hpic₀ i).congr uniqueMDiffOn_standardBall (hφ₀.1.mdifferentiable (by simp))
      (hφ.1.mdifferentiable (by simp)) heq
  have hout : ∀ i j, AgreeOutside (φ '' standardBall) (W i) (W j) := fun i j => by
    rw [show φ '' standardBall = φ₀ '' standardBall from image_congr heq]
    exact hout₀ i j
  obtain ⟨x₀, r, hr, -, -, hoff⟩ := hφ.exists_affine_off_wall hA (finrank_euclideanSpace_fin)
  obtain ⟨C, k, hk, -, hk1⟩ := ((CompactFamily.isLocalised_add_const (v := x₀)
    (ℓ := (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) rfl).comp
    (CompactFamily.isLocalised_add_clm (ℓ := (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))
      ((r - 1) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) (κ := r - 1)
      (by simpa using hr) (fun x => by simp) fun _ _ => rfl)) 6
  have hsm : ∀ {g : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
      ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => g q.1 q.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
        fun p : ℝ × EuclideanSpace ℝ (Fin 3) => g p.1 p.2 := by
    intro g hg
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hg.contMDiff
  obtain ⟨Ψ, hΨ, hΨ0, hΨq, hΨfix⟩ := Manifold.exists_diffeomorph_family_implant hinj
    (isLocalDiffeomorph_of_preserves hφ.1 hφ.2.1) hk.isCompact (hsm hk.contDiff)
    (hsm hk.inverse.contDiff) (fun s => Function.rightInverse_invFun (hk.bijective s).2)
    (fun s => Function.leftInverse_invFun (hk.bijective s).1) hk.zero hk.eq_self
  have hfix : ∀ v (x : S × ℝ), x.1 ∈ (𝓡∂ 2).boundary S → Ψ v x = x := fun v x hx => by
    refine hΨfix v x fun hmem => ?_
    obtain ⟨z, -, rfl⟩ := hmem
    refine Set.disjoint_left.1 (Skein.IsOrientedBall.disjoint_boundary hφ) (mem_range_self z) ?_
    rw [ModelWithCorners.boundary_of_boundaryless_right]
    exact ⟨hx, trivial⟩
  obtain ⟨W', hW'⟩ := exists_isotopic_family W hΨ hΨ0 fun s =>
    respectsWalls_of_fix ((Ψ s).mdifferentiable (by simp)) (hfix s)
  have hmap : EqOn (fun z => φ (x₀ + r • z)) (Ψ 1 ∘ φ) standardBall := fun z hz => by
    show _ = Ψ 1 (φ z)
    rw [hΨq, hk1 z (norm_le_six_of_mem_standardBall hz)]
    refine congrArg φ ?_
    simp only [smul_apply, ContinuousLinearMap.id_apply]
    module
  refine ⟨fun z => φ (x₀ + r • z), W', hφ.comp_affine_of_injective hinj x₀ hr,
    Set.disjoint_left.2 ?_, fun i => (hW' i).1, fun i => ?_, fun i j => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩ hzA
    exact hoff z hz hzA
  · refine ((hpic i).image (Ψ 1) (hφ.1.mdifferentiable (by simp)) (hW' i).2.1 (hW' i).2.2.1
      (hW' i).2.2.2).congr uniqueMDiffOn_standardBall ?_ ?_ hmap
    · exact ((Ψ 1).mdifferentiable (by simp)).comp (hφ.1.mdifferentiable (by simp))
    · exact (hφ.comp_affine_of_injective hinj x₀ hr).1.mdifferentiable (by simp)
  · rw [hmap.image_eq, image_comp]
    exact (hout i j).image (Ψ 1) (hW' i).2.1 (hW' i).2.2.1 (hW' i).2.2.2 (hW' j).2.1
      (hW' j).2.2.1 (hW' j).2.2.2

/-- **A move at a wall is shrunk off a wall curve.** -/
theorem IsWallMove.exists_off_wall [T2Space S] (hA : IsWallCurve (𝓡∂ 2) A)
    {P : ι → Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))}
    {V : ι → Set (EuclideanHalfSpace 2 × ℝ)}
    {T : ι → Fin n → Set (EuclideanHalfSpace 2 × ℝ)} (h : IsWallMove o W P V T) :
    ∃ (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) (W' : ι → FramedWeb (𝓡∂ 2) S n),
      IsOrientedHalfDisc o ψ ∧ IsHeightChange f ∧
      Disjoint (Prod.map ψ f '' standardHalfBall) (Prod.fst ⁻¹' A) ∧
      (∀ i, (W i).Isotopic (W' i)) ∧
      (∀ i, (W' i).HasPicture (Prod.map ψ f) standardHalfBall (P i) (V i) (T i)) ∧
      (∀ i j, AgreeOutside (Prod.map ψ f '' standardHalfBall) (W' i) (W' j)) ∧
      ∀ i, NoEndBetween (𝓡∂ 2) ((W' i).carrier \ Prod.map ψ f '' standardHalfBall) (ψ 0)
        {(ψ 0, f (-1))} {(ψ 0, f 1)} := by
  obtain ⟨ψ₀, f, hψ₀, hf, hpic₀, hout₀, hno₀⟩ := h
  obtain ⟨ψ, hψ, hinj, heq⟩ := exists_injective_halfDisc hψ₀
  have h0mem : (0 : EuclideanHalfSpace 2) ∈ standardHalfDisc := fun k => by
    rw [show (0 : EuclideanHalfSpace 2).1 = 0 from rfl]
    simp
  have hmap : EqOn (Prod.map ψ f) (Prod.map ψ₀ f) standardHalfBall := fun p hp =>
    Prod.ext (heq hp.1) rfl
  have hdiff : ∀ {χ : EuclideanHalfSpace 2 → S}, ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ χ →
      MDifferentiable ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map χ f) :=
    fun hχ => (hχ.prodMap hf.1.contMDiff).mdifferentiable (by simp)
  have hpic : ∀ i, (W i).HasPicture (Prod.map ψ f) standardHalfBall (P i) (V i) (T i) := fun i =>
    (hpic₀ i).congr uniqueMDiffOn_standardHalfBall (hdiff hψ₀.1) (hdiff hψ.1) hmap
  -- near its centre the half-disc is off the wall
  have hb0 : ψ 0 ∈ (𝓡∂ 2).boundary S := (hψ.2.2.2 0).2 rfl
  have hopen : IsOpen {z : EuclideanHalfSpace 2 | ψ z ∉ A} :=
    hA.isClosed.isOpen_compl.preimage hψ.1.continuous
  obtain ⟨U, hU, hUA⟩ := isOpen_induced_iff.1 hopen
  have hUA' : ∀ z : EuclideanHalfSpace 2, z.1 ∈ U ↔ ψ z ∉ A := fun z =>
    Set.ext_iff.1 hUA z
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU 0
    ((hUA' 0).2 fun h' => Set.disjoint_left.1 hA.disjoint_boundary h' hb0)
  set r : ℝ := δ / 12
  have hr : 0 < r := by positivity
  obtain ⟨C, k, hk, hks, hk1⟩ := (CompactFamily.isLocalised_add_clm
    (ℓ := (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
    ((r - 1) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) (κ := r - 1)
    (by simpa using hr) (fun x => by simp) fun x hx => by simp [hx]) 6
  obtain ⟨G, hG, hG0, hGq⟩ := exists_halfPlane_diffeotopy hk hks hinj
    fun x => hψ.isLocalDiffeomorphAt x
  let Ψ := fun s => (G s).prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)
  obtain ⟨W', hW'⟩ := exists_isotopic_family W (Ψ := Ψ)
    ((hG.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd))
    (fun x => Prod.ext (hG0 x.1) rfl) fun s => respectsWalls_prodMap_id (G s)
  have hGpres := Manifold.Orientation.preserves_of_diffeomorph_family o G hG
    (Diffeomorph.ext hG0) 1
  have hGoff : ∀ x ∈ standardHalfDisc, G 1 (ψ x) ∉ A := by
    intro x hx
    have hx' : ∀ k, |x.1 k| ≤ 3 := hx
    have hn : ‖x.1‖ ≤ 6 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_left (by norm_num)]
      have h0 := pow_le_pow_left₀ (abs_nonneg _) (hx' 0) 2
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hx' 1) 2
      simp only [Real.norm_eq_abs]
      nlinarith
    obtain ⟨w, hw, hw'⟩ := hGq 1 x
    rw [hw', ← hUA']
    refine hδU ?_
    rw [hw, hk1 _ hn, mem_ball_zero_iff]
    simp only [show x.1 + ((r - 1) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x.1 =
      r • x.1 by simp [sub_smul]]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    calc r * ‖x.1‖ ≤ δ / 12 * 6 := mul_le_mul_of_nonneg_left hn hr.le
      _ < δ := by linarith
  have hcomp : Prod.map (G 1 ∘ ψ) f = Ψ 1 ∘ Prod.map ψ f := rfl
  refine ⟨G 1 ∘ ψ, f, W', ⟨(G 1).contMDiff.comp hψ.1, fun x => (hGpres _).comp (hψ.2.1 x)
      ((G 1).mdifferentiable (by simp) _) (hψ.1.mdifferentiable (by simp) _),
      ((G 1).injective.comp hinj).injOn,
      fun x => (KRel.mem_boundary_diffeomorph_iff (G 1) _).trans (hψ.2.2.2 x)⟩, hf,
    Set.disjoint_left.2 ?_, fun i => (hW' i).1, fun i => ?_, fun i j => ?_, fun i => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ hpA
    exact hGoff p.1 hp.1 hpA
  · rw [hcomp]
    exact (hpic i).image (Ψ 1) (hdiff hψ.1) (hW' i).2.1 (hW' i).2.2.1 (hW' i).2.2.2
  · rw [hcomp, image_comp, hmap.image_eq]
    exact (hout₀ i j).image (Ψ 1) (hW' i).2.1 (hW' i).2.2.1 (hW' i).2.2.2 (hW' j).2.1
      (hW' j).2.2.1 (hW' j).2.2.2
  · rw [hcomp, image_comp, carrier_image (Ψ 1) (hW' i).2.1,
      ← image_sdiff (f := ⇑(Ψ 1)) (Ψ 1).injective, hmap.image_eq]
    have h' := hno₀ i
    rw [← heq h0mem] at h'
    exact h'.image hb0 (G 1) (f := id) strictMono_id

end Skein.FramedWeb
