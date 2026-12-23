import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.CurlResolution
import Canon.Other.Proofs.Lemmas.KnotPolynomial.LeTran.PretzelFinite
import Canon.Other.Proofs.Lemmas.Skein.PretzelTwoThree.TopCurves

/-!
# The second relation of the bottom within the arc bounds

Beside the circles of the left and outer loops, the graph of class two that winds `n - 1` times is
up to framing the curled graph that winds `n` times, and the curl resolves into a meridian beside
the graph of class one and into a graph of class two. The three graphs meet the ray and the
segment as the degree bound needs and their values give the second trace equation.

## Main results

* `Canon.PretzelTwoThree.exists_arcRelation_bottom`
-/

noncomputable section

open Real Set Function
open Canon.Skein Canon.Skein.TwicePuncturedDisc
open LaurentPolynomial
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

namespace Canon.PretzelTwoThree

open KnotPolynomial (tUnit)

/-- The second relation beside any numbers of left and outer loops, within the arc bounds. -/
theorem exists_arcRelation_bottom {n : ℕ} (hn : 3 ≤ n)
    (e : MvPolynomial (Fin 3) ℂ[T;T⁻¹] ≃ₐ[ℂ[T;T⁻¹]]
      SkeinAlgebra TwicePuncturedDisc.orientation ℂ[T;T⁻¹] tUnit)
    (he₀ : e (MvPolynomial.X 0) = SkeinAlgebra.mk _ _ _ loopLeft.flatLift)
    (he₁ : e (MvPolynomial.X 1) = SkeinAlgebra.mk _ _ _ loopRight.flatLift)
    (he₂ : e (MvPolynomial.X 2) = SkeinAlgebra.mk _ _ _ loopOuter.flatLift) (k l : ℕ) :
    ∃ F ∈ arcSpan tUnit (k + l + (n - 1)) (k + (n - 3)),
      ∃ G ∈ arcSpan tUnit (k + l + n) (k + (n - 1)),
      ∃ G' ∈ arcSpan tUnit (k + l + n) (k + (n - 2)), ∃ u v,
      evalNegOne u = -1 ∧ evalNegOne v = -1 ∧
      handlebodyClass n F =
        meridianValue • handlebodyClass n (u • G) + handlebodyClass n (v • G') ∧
      MvPolynomial.map evalNegOne (e.symm F) +
          MvPolynomial.X 1 * MvPolynomial.map evalNegOne (e.symm G) +
          MvPolynomial.map evalNegOne (e.symm G') =
        MvPolynomial.X 0 ^ k * MvPolynomial.X 2 ^ l *
          relationPoly (n : ℤ) (-MvPolynomial.X 1) (-MvPolynomial.X 0) (-MvPolynomial.X 2) := by
  obtain ⟨c, h₁, h₂, h₃, hc, hk, hl, ⟨H₁, A₁⟩, ⟨H₂, A₂⟩, ⟨H₃, A₃⟩⟩ :=
    exists_topShadows hn k l 0 1 0
  set L := (coreLink hc).map (contMDiff_handlebodyEmbedding n) (injective_handlebodyEmbedding n)
    (isOrientationPreserving_handlebodyEmbedding n).injective_mfderiv with hLdef
  have hL : ∀ p ∈ L.image, (p.1.1 2) ^ 2 + (p.1.1 3) ^ 2 < knotRadius (18 / 100) ^ 2 :=
    sq_lt_of_mem_image_coreLink hc
  have hθ : (18 / 100 : ℝ) ∈ Icc (3 / 20 : ℝ) (9 / 20) := ⟨by norm_num, by norm_num⟩
  have band : ∀ {K a b : ℤ} {g : ℝ → ℝ}, IsGraph K a b g →
      ∃ ν, IsStraightBand (n : ℤ) ν (levelCurve (18 / 100) (graphLoop g)) := fun hg =>
    exists_isStraightBand (isStraightKnot_levelCurve hg.isLevelLoop hθ).1
      (isStraightKnot_levelCurve hg.isLevelLoop hθ).2
  have off : ∀ {ν : FramedLink (𝓡 3) (modelKnot n).sphereComplement} {b : ℝ → ℝ × ℝ},
      IsStraightBand n ν (levelCurve (18 / 100) b) → Disjoint L.image ν.image :=
    fun hν => hν.disjoint fun _ => hL
  -- the graphs of the level and the curled graph
  obtain ⟨ν₁, hν₁⟩ := band H₁.isGraph
  obtain ⟨νG, hνG⟩ := band H₂.isGraph
  obtain ⟨νB, hνB⟩ := band H₃.isGraph
  obtain ⟨ε, hε0, hε, hnp⟩ : ∃ ε : ℝ, ε ≠ 0 ∧ |ε| ≤ 1 / 10 ∧ 0 < ((n : ℤ) : ℝ) * ε :=
    ⟨1 / 20, by norm_num, by norm_num,
      mul_pos (by exact_mod_cast (show 0 < n by omega)) (by norm_num)⟩
  have hk' : IsCurlShape 0 (1 / 6) 1 := .inl ⟨rfl, rfl, rfl⟩
  have hb : IsCurlBase 0 ε (graphLoop (unitRepeat ((n : ℤ) : ℝ)
      (slopedBase n 1 ε))) :=
    ⟨(isGraph_slopedBase n 1 ε).isLevelLoop, 1, 0, fun t ht => by
      simpa [graphLoop] using isPinned_slopedBase (n := (n : ℤ)) (a := 1) (ε := ε) t ht⟩
  obtain ⟨ν, hν⟩ := exists_isStraightBand_curl (n := (n : ℤ)) hb hε0 hε hk'
    (show (0 : ℝ) < 3 / 100 by norm_num) (θ := 18 / 100) ⟨by norm_num, by norm_num⟩
  have hd : Disjoint L.image ν.image := hν.disjoint fun u p hp =>
    sq_lt_knotRadius_curl (hL p hp) (by norm_num) ⟨by norm_num, by norm_num⟩ u
  have hg₁ : IsGraph ((n : ℤ) - 1) 0 (0 + 2) (shadowGraph h₁) := by
    have h := H₁.isGraph
    rwa [Nat.cast_sub (show 1 ≤ n by omega)] at h
  have hslide := mk_union_topFinger_isFramingMultiple (n := (n : ℤ)) (show (n : ℤ) ≠ 1 by omega)
    hε hnp hg₁ (isGraph_slopedBase (n : ℤ) 1 ε) isPinned_slopedBase hL hν₁ hν
    (off hν₁) hd tUnit
  obtain ⟨L', U, hL', hU, hres⟩ := exists_mk_union_curl_eq (n := (n : ℤ)) hε0 hε
    (isGraph_slopedBase n 1 ε) isPinned_slopedBase hL hν H₂.isGraph
    (by simpa using H₃.isGraph) hνG hνB hd (off hνG) (off hνB) tUnit
  -- the skeins of the disc
  refine ⟨SkeinAlgebra.mk _ _ _ (topLink hc H₁), ?_, SkeinAlgebra.mk _ _ _ (topLink hc H₂), ?_,
    SkeinAlgebra.mk _ _ _ (topLink hc H₃), ?_, ?_⟩
  · have h := mk_topLink_mem_span hc H₁ A₁ (by omega) (by omega) ℂ[T;T⁻¹] tUnit
    rwa [hk, show n - 1 - 2 = n - 3 by omega] at h
  · have h := mk_topLink_mem_span hc H₂ A₂ (by omega) (by omega) ℂ[T;T⁻¹] tUnit
    rwa [hk] at h
  · have h := mk_topLink_mem_span hc H₃ A₃ (by omega) (by omega) ℂ[T;T⁻¹] tUnit
    rwa [hk] at h
  have hmap : ∀ D : FramedLink discModel (twicePuncturedDisc × openUnitInterval),
      SkeinModule.map ℂ[T;T⁻¹] tUnit (contMDiff_handlebodyEmbedding n)
        (injective_handlebodyEmbedding n) (isOrientationPreserving_handlebodyEmbedding n)
        (SkeinAlgebra.mk _ _ _ D) = SkeinModule.mk _ _ _ (D.map (contMDiff_handlebodyEmbedding n)
          (injective_handlebodyEmbedding n)
          (isOrientationPreserving_handlebodyEmbedding n).injective_mfderiv) :=
    fun D => SkeinModule.map_mk _ _ _ D
  obtain ⟨u, v, hu, hv, hrel⟩ := exists_bottomRelation
    (F := SkeinAlgebra.mk _ _ _ (topLink hc H₁)) (G := SkeinAlgebra.mk _ _ _ (topLink hc H₂))
    (G' := SkeinAlgebra.mk _ _ _ (topLink hc H₃))
    (by rw [hmap]; exact mk_map_union_topLink_isFramingMultiple hc H₁ hν₁ (off hν₁) _)
    (L := L') (by
      rw [hmap, SkeinModule.mk_eq_mk_of_isIsotopic hL']
      exact mk_map_union_topLink_isFramingMultiple hc H₂ hνG (off hνG) _)
    (by rw [hmap]; exact mk_map_union_topLink_isFramingMultiple hc H₃ hνB (off hνB) _)
    hU hslide hres
  refine ⟨u, v, hu, hv, hrel, ?_⟩
  have h := map_symm_mk_topLink_relation hc hn H₁ H₂ H₃ evalNegOne evalNegOne_tUnit e
    he₀ he₁ he₂
  rwa [hk, hl] at h

end Canon.PretzelTwoThree

end
