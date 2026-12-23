import Canon.Topology.Knot.ColoredJones.KauffmanBracket

noncomputable section

namespace EuclideanOrientationModel

open Set Filter
open scoped Manifold

/-- The real vector space `ℝ × ℝ × ℝ`, our model of `ℝ³`, is three-dimensional.
See more: Przytycki, Sikora, On skein algebras and Sl2(C)-character varieties, §2, Definition 2.1,
p. 4, pdf p. 4.
-/
theorem finrank_euclidean :
    Module.finrank ℝ (ℝ × ℝ × ℝ) = 3 := by
  norm_num [Module.finrank_prod]

/-- Changing the index type of an orientation by `f.symm` and then by `f` gives the orientation
back.
See more: Przytycki, Sikora, On skein algebras and Sl2(C)-character varieties, §2, Definition 2.1,
p. 4, pdf p. 4.
-/
theorem reindex_reindex_symm {W : Type*} [AddCommGroup W] [Module ℝ W] {κ κ' : Type*}
    (f : κ ≃ κ') (o : Orientation ℝ W κ') :
    Orientation.reindex ℝ W f (Orientation.reindex ℝ W f.symm o) = o := by
  simpa only [Orientation.reindex_symm] using
    (Orientation.reindex ℝ W f).apply_symm_apply o

/-- `ℝ³` with its usual orientation, as a `ManifoldOrientation` for the model charts: each point
is given the class of the ordered basis `v₁, v₂, v₃` that orients the standard ball.
See more: Przytycki, Sikora, On skein algebras and Sl2(C)-character varieties, §2, Definition 2.1,
p. 4, pdf p. 4.
-/
def standardOrientation :
    ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) where
  toFun := fun _ ↦
    Orientation.reindex ℝ (ℝ × ℝ × ℝ)
      (finCongr finrank_euclidean).symm Canon.Skein.StandardBall.orientation
  eventually_det_pos _ := by
    refine Eventually.of_forall fun _ b c hb hc ↦ ?_
    -- the chart is the identity, and so is its derivative
    rw [extChartAt_model_space_eq_id]
    rw [PartialEquiv.refl_coe, mfderiv_id]
    exact (b.orientation_eq_iff_det_pos c).mp (hb.trans hc.symm)

/-- With `ℝ³` oriented in the standard way, the cube `euclideanChart` used in the skein relations
is an oriented chart. Indeed, on the standard ball it is just the inclusion, which extends to the
identity map and so has identity derivative.
See more: Przytycki, Sikora, On skein algebras and Sl2(C)-character varieties, §2, Definition 2.1,
p. 4, pdf p. 4.
-/
theorem euclideanChart_mem_orientedCharts_standard : euclideanChart ∈
    SkeinCube.orientedCharts standardOrientation := by
  change Canon.Skein.IsOrientedBallChart
    𝓘(ℝ, ℝ × ℝ × ℝ) standardOrientation (euclideanChart.comp SkeinCube.ofStandardBall)
  refine ⟨inferInstance, univ, id, isOpen_univ,
    fun _ ↦ mem_univ _, contMDiffOn_id, injOn_id _, fun p _ ↦ ?_, fun _ ↦ rfl⟩
  refine ⟨ContinuousLinearEquiv.refl ℝ _, ?deriv, ?orient⟩
  -- the derivative of the identity
  case deriv =>
    simp only [fderiv_fun_id, id, PartialEquiv.refl_coe, extChartAt_model_space_eq_id]
    rfl
  -- the identity preserves the orientation
  case orient =>
    calc
      Orientation.map (Fin 3)
          (LinearEquiv.refl ℝ (ℝ × ℝ × ℝ)) Canon.Skein.StandardBall.orientation
      _ = Canon.Skein.StandardBall.orientation := by
        rw [Orientation.map_refl]
        rfl
      _ = Orientation.reindex ℝ (ℝ × ℝ × ℝ)
            (finCongr finrank_euclidean) (Orientation.reindex ℝ (ℝ × ℝ × ℝ)
              (finCongr finrank_euclidean).symm Canon.Skein.StandardBall.orientation) := by
        rw [reindex_reindex_symm]

/-- The linear automorphism of `ℝ³` that changes the sign of the first coordinate,
`(x, y, z) ↦ (-x, y, z)`.
See more: Przytycki, Sikora, On skein algebras and Sl2(C)-character varieties, §2, Definition 2.1,
p. 4, pdf p. 4.
-/
def reflectEuclidean :
    (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) :=
  (ContinuousLinearEquiv.neg ℝ).prodCongr
    (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ))

/-- Since `reflectEuclidean` has determinant `-1`, it reverses the orientation of the standard
ball.
See more: Przytycki, Sikora, On skein algebras and Sl2(C)-character varieties, §2, Definition 2.1,
p. 4, pdf p. 4.
-/
theorem map_reflectEuclidean_orientation : Orientation.map (Fin 3)
    reflectEuclidean.toLinearEquiv Canon.Skein.StandardBall.orientation
      = -Canon.Skein.StandardBall.orientation := by
  -- in block form, the reflection is `-1` on the line and `1` on the plane
  have hsplit : (reflectEuclidean.toLinearEquiv : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ)) =
      LinearMap.prodMap (-LinearMap.id) LinearMap.id := by
    exact LinearMap.ext fun _ ↦ rfl
  refine (Orientation.map_eq_neg_iff_det_neg _ _ ?_).2 ?_
  · rw [Fintype.card_fin, finrank_euclidean]
  · rw [hsplit, LinearMap.det_prodMap]
    simp

/-- Reflecting the cube first, `euclideanChart ∘ reflect`, gives a chart that is NOT oriented for
the standard orientation of `ℝ³`. Any smooth extension of it agrees with the reflection around the
centre, so its derivative there is orientation-reversing. Hence being an oriented chart for
`standardOrientation` is a real restriction.
See more: Przytycki, Sikora, On skein algebras and Sl2(C)-character varieties, §2, Definition 2.1,
p. 4, pdf p. 4.
-/
theorem reflect_notMem_orientedCharts_standard : euclideanChart.comp SkeinCube.reflect ∉
    SkeinCube.orientedCharts standardOrientation := by
  intro hchart
  change Canon.Skein.IsOrientedBallChart
    𝓘(ℝ, ℝ × ℝ × ℝ) standardOrientation
    ((euclideanChart.comp SkeinCube.reflect).comp SkeinCube.ofStandardBall) at hchart
  obtain ⟨-, S, G, -, hS, -, -, hG, hagree⟩ := hchart
  -- the centre of the ball lies in the domain of the extension `G`
  have hmid : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hcentre : (0 : ℝ × ℝ × ℝ) ∈ S := hS (⟨0, hmid⟩, ⟨0, hmid⟩, ⟨0, hmid⟩)
  -- on the open cube, `G` is the reflection
  have hside : Ioo (-1 : ℝ) 1 ∈ nhds (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hopen : (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) ∈
      nhds (0 : ℝ × ℝ × ℝ) :=
    prod_mem_nhds hside (prod_mem_nhds hside hside)
  have hlocal : G =ᶠ[nhds (0 : ℝ × ℝ × ℝ)] reflectEuclidean := by
    filter_upwards [hopen] with v hv
    simp only [Set.mem_prod] at hv
    obtain ⟨h₁, h₂, h₃⟩ := hv
    exact (hagree (⟨v.1, Ioo_subset_Icc_self h₁⟩, ⟨v.2.1, Ioo_subset_Icc_self h₂⟩,
      ⟨v.2.2, Ioo_subset_Icc_self h₃⟩)).symm
  -- so the derivative of `G` at the centre is the reflection too
  have hslope : fderiv ℝ (fun v ↦ extChartAt 𝓘(ℝ, ℝ × ℝ × ℝ) (G 0) (G v)) 0 =
      (reflectEuclidean :
        (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ)) := by
    simp only [id, PartialEquiv.refl_coe, extChartAt_model_space_eq_id]
    exact hlocal.fderiv_eq.trans reflectEuclidean.fderiv
  obtain ⟨A, hA, hsign⟩ := hG 0 hcentre
  obtain rfl : A = reflectEuclidean :=
    ContinuousLinearEquiv.coe_injective (hA.trans hslope)
  -- an orientation would then equal its own opposite
  rw [map_reflectEuclidean_orientation] at hsign
  change _ = Orientation.reindex ℝ (ℝ × ℝ × ℝ)
    (finCongr finrank_euclidean) (Orientation.reindex ℝ (ℝ × ℝ × ℝ)
      (finCongr finrank_euclidean).symm Canon.Skein.StandardBall.orientation) at hsign
  rw [reindex_reindex_symm] at hsign
  exact Module.Ray.ne_neg_self _ hsign.symm

end EuclideanOrientationModel
