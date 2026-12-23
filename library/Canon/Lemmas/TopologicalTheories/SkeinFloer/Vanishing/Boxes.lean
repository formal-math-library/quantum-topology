/-
Boxes of Morse coordinates in the base of a family of charts, and the sign of another coordinate.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Cochains.SheetGenerator
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.ChartGenerator
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.CoordinateTransition

/-!
# Boxes at a critical point

At a critical point in the target of Morse coordinates there are arbitrarily small open sets of
the base which have only the classes of a point and are boxes for the coordinate: the images of
the products of a ball of parameters and a ball of `y`.  Another coordinate differs there by the
sign which is the determinant of the change.

## Main results

* `FarTopology.SkeinFloer.MorseCoordinates.exists_isCoordBox`: boxes form a basis.
* `FarTopology.SkeinFloer.MorseCoordinates.exists_isCoordSign`: the sign.
-/

open AlgebraicTopology Matrix Metric Set Filter Topology TopologicalSpace

noncomputable section

namespace FarTopology.SkeinFloer

/-- A pair of real vectors as a complex vector, and back. -/
def splitComplexHomeomorph (d : ℕ) : SplitCoord d ≃ₜ (Fin (d + 1) → ℂ) where
  toFun z i := ⟨z.1 i, z.2 i⟩
  invFun := splitOfComplex
  left_inv z := Prod.ext rfl rfl
  right_inv v := funext fun i => rfl
  continuous_toFun := continuous_pi fun i =>
    Complex.equivRealProdCLM.symm.continuous.comp
      (f := fun z : SplitCoord d => (z.1 i, z.2 i)) (by fun_prop)
  continuous_invFun := continuous_splitOfComplex

namespace MorseCoordinates

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : PairData V}
  {c : ChartFamily L} {l m : ℕ}

/-- **Boxes form a basis of neighbourhoods** of a critical point in the target. -/
theorem exists_isCoordBox (M : MorseCoordinates c l m) (z : c.crit) (hz : z.1.1 ∈ M.chart.target)
    {N : Set c.base} (hN : N ∈ 𝓝 z.1) (k : Type) [Field k] :
    ∃ W : Opens c.base, z.1 ∈ W ∧ (W : Set c.base) ⊆ N ∧ (∀ u ∈ W, u.1 ∈ M.chart.target) ∧
      (∀ n, pointClasses k W n = ⊤) ∧
      ∀ (y : C(W, Fin m → ℂ)) (hy : ∀ u, ∑ i, y u i ^ 2 = c.gen u.1.1),
        (∀ u, y u = M.coord u.1.1) →
          IsCoordBox (f := fun u : c.base => c.gen u.1) k y hy := by
  have htgt : {u : c.base | u.1 ∈ M.chart.target} ∈ 𝓝 z.1 :=
    (M.chart.open_target.preimage continuous_subtype_val).mem_nhds hz
  cases m with
  | zero =>
    obtain ⟨O, hO, hON⟩ := mem_nhds_subtype _ _ _ |>.1 (inter_mem hN htgt)
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1
      (inter_mem hO (c.isOpen_zeroSection.mem_nhds z.1.2))
    let W : Opens c.base := ⟨Subtype.val ⁻¹' ball z.1.1 δ,
      isOpen_ball.preimage continuous_subtype_val⟩
    refine ⟨W, mem_ball_self hδ, fun u hu => (hON (hsub hu).1).1,
      fun u hu => (hON (hsub hu).1).2, fun n => ?_, fun y hy _ => trivial⟩
    let φ : W ≃ₜ ball z.1.1 δ :=
      { toFun := fun u => ⟨u.1.1, u.2⟩
        invFun := fun p => ⟨⟨p.1, (hsub p.2).2⟩, p.2⟩
        left_inv := fun u => rfl
        right_inv := fun p => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have := (convex_ball (E := Coord c.paramDim × Coord L.halfDim) z.1.1 δ).contractibleSpace
      ⟨_, mem_ball_self hδ⟩
    have := φ.contractibleSpace
    exact pointClasses_eq_top_of_contractibleSpace
  | succ d =>
    have : Nonempty c.base := ⟨z.1⟩
    let e : OpenPartialHomeomorph ((Fin l → ℂ) × SplitCoord d) c.base :=
      (((Homeomorph.refl (Fin l → ℂ)).prodCongr
          (splitComplexHomeomorph d)).toOpenPartialHomeomorph.trans M.chart).trans
        (IsOpenEmbedding.toOpenPartialHomeomorph Subtype.val
          c.isOpen_zeroSection.isOpenEmbedding_subtypeVal).symm
    have hsrc : ∀ p, p ∈ e.source ↔ (p.1, splitComplexHomeomorph d p.2) ∈ M.chart.source := by
      intro p
      simp only [e, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        IsOpenEmbedding.toOpenPartialHomeomorph_target, Homeomorph.toOpenPartialHomeomorph_source,
        univ_inter, mem_inter_iff, mem_preimage, Subtype.range_coe_subtype]
      exact ⟨fun h => h.1, fun h => ⟨h, M.target_subset (M.chart.map_source h)⟩⟩
    have hval : ∀ p ∈ e.source, (e p).1 = M.chart (p.1, splitComplexHomeomorph d p.2) := by
      intro p hp
      exact (IsOpenEmbedding.toOpenPartialHomeomorph Subtype.val
        c.isOpen_zeroSection.isOpenEmbedding_subtypeVal).right_inv hp.2
    have hsymm : ∀ u, (e.symm u).2 = splitOfComplex (M.coord u.1) := fun u => rfl
    set x₀ := (M.chart.symm z.1.1).1
    have hp0 : ((x₀, 0) : (Fin l → ℂ) × SplitCoord d) ∈ e.source ∧ e (x₀, 0) = z.1 := by
      have h1 : splitComplexHomeomorph d 0 = (M.chart.symm z.1.1).2 :=
        ((M.coord_eq_zero hz z.2).trans (funext fun i => rfl)).symm
      have h2 : (x₀, splitComplexHomeomorph d 0) = M.chart.symm z.1.1 := Prod.ext rfl h1
      have hs : ((x₀, 0) : (Fin l → ℂ) × SplitCoord d) ∈ e.source :=
        (hsrc _).2 (h2 ▸ M.chart.map_target hz)
      exact ⟨hs, Subtype.ext ((hval _ hs).trans (by rw [h2, M.chart.right_inv hz]))⟩
    obtain ⟨δ, hδ, hdom, hbN, hopen, hmem⟩ :=
      exists_coordinateBox_subset (e := e) hp0.1 (N := N) (hp0.2.symm ▸ hN)
    rw [hp0.2] at hmem
    have hf : ∀ p ∈ germDomain (ball x₀ δ) (EuclideanSpace ℝ (Fin (d + 1))) δ,
        c.gen (e p).1 = splitSquare p.2 := fun p hp => by
      rw [hval p (hdom hp), M.gen_eq _ ((hsrc p).1 (hdom hp)),
        ← splitSquare_splitOfComplex]
      exact congrArg splitSquare ((splitComplexHomeomorph d).left_inv p.2)
    refine ⟨⟨coordinateBox e (ball x₀ δ) δ, hopen⟩, hmem, hbN, ?_, fun n => ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact hval p (hdom hp) ▸ M.chart.map_source ((hsrc p).1 (hdom hp))
    · exact pointClasses_coordinateBox_eq_top hdom (convex_ball _ _) (mem_ball_self hδ) hδ
    · intro y hy hyc
      have key : splitCoordMap (W := ⟨coordinateBox e (ball x₀ δ) δ, hopen⟩) y =
          boxCoordinate hdom :=
        ContinuousMap.ext fun u => (congrArg splitOfComplex (hyc u)).trans (hsymm u.1).symm
      refine ⟨nonempty_logLocus_coordinateBox (f := fun u : c.base => c.gen u.1) hdom hf
        (mem_ball_self hδ) hδ, ?_, fun n hn => pointClasses_logLocus_eq_top
          (f := fun u : c.base => c.gen u.1) hdom hf (convex_ball _ _) (mem_ball_self hδ) hδ hn⟩
      have hgenr : ∀ (y₁ : C(coordinateBox e (ball x₀ δ) δ, SplitCoord d))
          (h₁ : ∀ u, splitSquare (y₁ u) = c.gen u.1.1), y₁ = boxCoordinate hdom →
          IsReducedGenerator k (vanishingClass (f := fun u : c.base => c.gen u.1) k y₁ h₁) := by
        rintro _ _ rfl
        exact isReducedGenerator_vanishingClass (R := k) (f := fun u : c.base => c.gen u.1)
          hdom hf (convex_ball _ _) (mem_ball_self hδ) hδ
      exact hgenr _ _ key

/-- **The sign of another coordinate** on the small sets at a critical point. -/
theorem exists_isCoordSign (M : MorseCoordinates c l m)
    {η : Coord c.paramDim × Coord L.halfDim → Fin m → ℂ} (z : c.crit)
    (hz : z.1.1 ∈ M.chart.target) (hη : AnalyticAt ℂ η z.1.1)
    (hgen : ∀ᶠ w in 𝓝 z.1.1, c.gen w = ∑ i, η w i ^ 2)
    (hzero : ∀ᶠ w in 𝓝 z.1.1, coordGradient c.gen w = 0 → η w = 0) :
    ∃ P : Matrix (Fin m) (Fin m) ℂ, Pᵀ * P = 1 ∧ (P.det = 1 ∨ P.det = -1) ∧
      coordDerivMatrix η z.1.1 = P * M.derivMatrix z.1.1 ∧
      ∃ N ∈ 𝓝 z.1, ∀ W : Opens c.base, (W : Set c.base) ⊆ N → ∀ (k : Type) [Field k] (ε : k),
        (P.det = 1 ∧ ε = 1 ∨ P.det = -1 ∧ ε = -1) →
        ∀ (y y' : C(W, Fin m → ℂ)) (hy : ∀ u, ∑ i, y u i ^ 2 = c.gen u.1.1)
          (hy' : ∀ u, ∑ i, y' u i ^ 2 = c.gen u.1.1),
          (∀ u, y u = M.coord u.1.1) → (∀ u, y' u = η u.1.1) →
            IsCoordSign (f := fun u : c.base => c.gen u.1) k y y' hy hy' ε := by
  cases m with
  | zero =>
    refine ⟨1, by simp, Or.inl (by simp), Matrix.ext fun i => i.elim0, univ, univ_mem,
      fun W _ k _ ε h y y' _ _ _ _ => ?_⟩
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · simp at h
      norm_num at h
  | succ d =>
    obtain ⟨P, hP, hdet, hder, N, hN, h⟩ := M.exists_det_vanishingClass.{0} z hz hη hgen hzero
    refine ⟨P, hP, hdet, hder, N, hN, fun W hW k _ ε hε y y' hy hy' hyc hy'c => ?_⟩
    obtain ⟨h1, h2⟩ := h (W : Set c.base) hW k (splitCoordMap y) (splitCoordMap y')
      (splitSquare_splitCoordMap (f := fun u : c.base => c.gen u.1) y hy)
      (splitSquare_splitCoordMap (f := fun u : c.base => c.gen u.1) y' hy')
      (fun u => congrArg splitOfComplex (hyc u)) (fun u => congrArg splitOfComplex (hy'c u))
    rcases hε with ⟨hd, rfl⟩ | ⟨hd, rfl⟩
    · simpa [IsCoordSign] using h1 hd
    · simpa [IsCoordSign, sub_neg_eq_add] using h2 hd

end MorseCoordinates

end FarTopology.SkeinFloer
