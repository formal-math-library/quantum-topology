import Canon.Other.Proofs.Lemmas.Manifold.Open.EuclideanSubset
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.SeifertFibration

/-!
# Seifert fibred spaces

Homeomorphic images of Seifert fibred spaces are Seifert fibred, and so is `S¹ × ℂ`, with the
product fibration.
-/

noncomputable section

open Set Topology

namespace Canon

theorem fibredSolidTorusFiber_zero_one (z : Circle) (w : ClosedDisc) :
    fibredSolidTorusFiber 0 1 (z, w) = {y | y.2 = w} := by
  ext y
  rw [mem_fibredSolidTorusFiber]
  constructor
  · rintro ⟨u, -, h⟩
    simpa [rotateDisc_one] using h.symm
  · intro h
    exact ⟨y.1 * z⁻¹, by simp, by simpa [rotateDisc_one] using h.symm⟩

/-- The product fibration of `S¹ × ℂ`. -/
def circleProdFibers : Set (Set (Circle × ℂ)) :=
  range fun c : ℂ => {y : Circle × ℂ | y.2 = c}

theorem isSeifertFibration_circleProdFibers : IsSeifertFibration circleProdFibers := by
  refine isSeifertFibration_of_charts ⟨?_, fun x => ⟨_, ⟨⟨x.2, rfl⟩, rfl⟩, ?_⟩⟩ ?_
  · rintro ⟨c, hc⟩
    exact (hc ▸ (rfl : ((1 : Circle), c).2 = c) : ((1 : Circle), c) ∈ (∅ : Set (Circle × ℂ)))
  · rintro C ⟨⟨c, rfl⟩, (hx : x.2 = c)⟩
    simp [hx]
  rintro C ⟨c, rfl⟩
  refine ⟨0, 1, fun s => (s.1, c + (s.2 : ℂ)), one_pos, isCoprime_one_right, ?_, ?_, fun s =>
    ⟨c + (s.2 : ℂ), ?_⟩⟩
  · refine ((continuous_fst.prodMk (continuous_const.add
      (continuous_subtype_val.comp continuous_snd))).isClosedEmbedding fun a b h => ?_).isEmbedding
    refine Prod.ext (congrArg Prod.fst h :) (Subtype.ext ?_)
    simpa using congrArg Prod.snd h
  · have hopen : IsOpen (Prod.snd ⁻¹' Metric.ball c 1 : Set (Circle × ℂ)) :=
      Metric.isOpen_ball.preimage continuous_snd
    refine Filter.mem_of_superset
      (hopen.mem_nhdsSet.2 fun y (hy : y.2 = c) => by simp [hy]) fun y (hy : dist y.2 c < 1) => ?_
    rw [dist_eq_norm] at hy
    exact ⟨(y.1, ⟨y.2 - c, mem_closedBall_zero_iff.2 hy.le⟩), by simp⟩
  · rw [fibredSolidTorusFiber_zero_one]
    ext y
    constructor
    · intro (hy : y.2 = c + s.2)
      exact ⟨(y.1, s.2), rfl, Prod.ext rfl hy.symm⟩
    · rintro ⟨t, (ht : t.2 = s.2), rfl⟩
      simp [ht]

theorem exists_isOpenEmbedding_circle_prod_complex :
    ∃ f : Circle × ℂ → EuclideanSpace ℝ (Fin 3), IsOpenEmbedding f := by
  have hT := isOpenEmbedding_standardTubeMap
  have hnp : ∀ s, standardTubeMap s ∈ ({SphereThree.northPole}ᶜ : Set SphereThree) := fun s h => by
    have h' : SphereThree.firstCoord (standardTubeMap s) = 0 := by
      rw [show standardTubeMap s = SphereThree.northPole from h]
      simp [SphereThree.firstCoord, SphereThree.northPole, SphereThree.mk', Complex.ext_iff]
    rw [SphereThree.firstCoord_standardTubeMap] at h'
    simp [(Real.sqrt_pos.2 (one_add_normSq_pos s.2)).ne', Circle.coe_ne_zero] at h'
  refine ⟨fun s => sphereThreeHomeomorph.symm ⟨standardTubeMap s, hnp s⟩, ?_⟩
  refine sphereThreeHomeomorph.symm.isOpenEmbedding.comp ?_
  exact IsOpenEmbedding.of_comp _ isOpen_compl_singleton.isOpenEmbedding_subtypeVal hT

theorem isOrientableManifold_circle_prod_complex : IsOrientableManifold 3 (Circle × ℂ) :=
  exists_isOpenEmbedding_circle_prod_complex.elim fun _ hf =>
    isOrientableManifold_of_isOpenEmbedding hf

/-- `S¹ × ℂ` is Seifert fibred. -/
theorem isSeifertFibred_circle_prod_complex : IsSeifertFibred (Circle × ℂ) :=
  ⟨isOrientableManifold_circle_prod_complex, _, isSeifertFibration_circleProdFibers⟩

theorem IsSeifertFibration.image_homeomorph {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {F : Set (Set M)} (h : IsSeifertFibration F) (g : M ≃ₜ N) :
    IsSeifertFibration ((g '' ·) '' F) := by
  refine isSeifertFibration_of_charts ⟨?_, fun y => ?_⟩ ?_
  · rintro ⟨C, hC, h0⟩
    exact h.1.1 (by simpa using (image_eq_empty.1 h0) ▸ hC)
  · obtain ⟨C, ⟨hC, hy⟩, huniq⟩ := h.1.2 (g.symm y)
    refine ⟨g '' C, ⟨⟨C, hC, rfl⟩, g.symm y, hy, by simp⟩, ?_⟩
    rintro _ ⟨⟨D, hD, rfl⟩, z, hz, hzy⟩
    rw [huniq D ⟨hD, by rwa [← hzy, Homeomorph.symm_apply_apply]⟩]
  · rintro _ ⟨C, hC, rfl⟩
    obtain ⟨p, q, φ, hq, hpq, hφ, hn, hf⟩ := h.2.2 C hC
    refine ⟨p, q, g ∘ φ, hq, hpq, g.isEmbedding.comp hφ, ?_,
      fun x => ⟨_, hf x, (image_comp g φ _).symm⟩⟩
    obtain ⟨U, hU, hCU, hUs⟩ := mem_nhdsSet_iff_exists.1 hn
    rw [range_comp]
    exact mem_nhdsSet_iff_exists.2 ⟨g '' U, g.isOpenMap U hU, image_mono hCU, image_mono hUs⟩

theorem IsSeifertFibred.of_homeomorph {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] (h : IsSeifertFibred M) (g : M ≃ₜ N) : IsSeifertFibred N :=
  ⟨IsOrientableManifold.of_homeomorph h.1 g, h.2.elim fun _ hF => ⟨_, hF.image_homeomorph g⟩⟩

end Canon
