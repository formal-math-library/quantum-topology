/-
The twists of a link at a box as fillings of one piece.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.CrossingRecord
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.CrossingSurgery

/-!
# A link twisted no times, once and twice at a box

The exterior of a crossing link is filled at the circle by no turn, by one turn and by two turns,
and along the parallel.  Filling the auxiliary knot back gives the exteriors of the link, of the
twisted link and of the link twisted twice, with the classes one on every meridian: the data of
a progression of values along twists.  Neither a band nor a gluing enters.

## Main results

* `SeibergWitten.TorsionSide.TubedLink.exists_progression`: the fillings.
-/

open scoped Manifold ContDiff
open Set Knot Kirby.CrossingCircle SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide

attribute [local instance] TorusSystem.addCommGroupH

private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)
private abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev o3 : Manifold.Orientation (𝓡 3) S3 := Manifold.sphereOrientation 3

private theorem pathConnectedSpace_sphere : PathConnectedSpace S3 :=
  isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        exact_mod_cast Nat.one_lt_ofNat)
    _ zero_le_one)

/-- **A link twisted no times, once and twice at a box** gives one piece with fillings along the
slopes of a progression.  `hsigns` and `hsigns₂` compare the signs of meridional closings after
one turn and after two. -/
theorem TubedLink.exists_progression
    (hsigns : ∀ {m : ℕ} {L : Link (𝓡 3) R3 m} {a b : Fin m} {Φ : ℝ × ℂ → R3}, IsBox L a b Φ →
      ∀ {LS : Link (𝓡 3) S3 (m + 2)} (T : Tube LS) {q : ℤ} {ε : ℝ},
      (∀ j t, LS j.castSucc.castSucc t = L.toSphere j t) → 0 < ε →
      (∀ t w, T (Fin.last (m + 1)) (t, w) = stereoInv (Φ (tubeCoord
        (t, ε • Clasper.discShrink (if q = 1 then w else (starRingEnd ℂ) w))))) →
      ∀ hF : TubeTurn T o3 q (twistMap (stereoInv ∘ Φ)),
      ∀ κ₀ κ₁, IsMeridional (TubeTurn.id T o3).tube κ₀ → IsMeridional hF.tube κ₁ →
        ∀ hf₀ hf₁, (κ₀.comp (TubeTurn.id T o3).filling hf₀).sign =
          (κ₁.comp hF.filling hf₁).sign)
    (hsigns₂ : ∀ {m : ℕ} {L : Link (𝓡 3) R3 m} {a b : Fin m} {Φ : ℝ × ℂ → R3}, IsBox L a b Φ →
      ∀ {LS : Link (𝓡 3) S3 (m + 2)} (T : Tube LS) {q : ℤ} {ε : ℝ},
      (∀ j t, LS j.castSucc.castSucc t = L.toSphere j t) → 0 < ε →
      (∀ t w, T (Fin.last (m + 1)) (t, w) = stereoInv (Φ (tubeCoord
        (t, ε • Clasper.discShrink (if q = 1 then w else (starRingEnd ℂ) w))))) →
      TubeTurn T o3 q (twistMap (stereoInv ∘ Φ)) →
      ∀ hF : TubeTurn T o3 (2 * q) (twistMap (stereoInv ∘ Φ) ∘ twistMap (stereoInv ∘ Φ)),
      ∀ κ₀ κ₁, IsMeridional (TubeTurn.id T o3).tube κ₀ → IsMeridional hF.tube κ₁ →
        ∀ hf₀ hf₁, (κ₀.comp (TubeTurn.id T o3).filling hf₀).sign =
          (κ₁.comp hF.filling hf₁).sign)
    {m : ℕ} {L L₁ L₂ : Link (𝓡 3) R3 m} {a b : Fin m} {Φ : ℝ × ℂ → R3} (hbox : IsBox L a b Φ)
    (hL₁ : ∀ j t, L₁ j t = twistMap Φ (L j t)) (hL₂ : ∀ j t, L₂ j t = twistMap Φ (L₁ j t)) :
    ∃ (T : Tube L.toSphere) (T₁ : Tube L₁.toSphere) (T₂ : Tube L₂.toSphere)
      (hT : T.PreservesOrientation o3) (hT₁ : T₁.PreservesOrientation o3)
      (hT₂ : T₂.PreservesOrientation o3) (hm : 0 < m)
      (Z : (geometricSystem Comparison.plain).Piece)
      (π : (geometricSystem Comparison.plain).H Z →+ ℤ × (ℤ × ℤ)) (q : ℤ)
      (S₀ : Valuation.SlopeFilling Z π (AddMonoidHom.snd ℤ ℤ))
      (S₁ : Valuation.SlopeFilling Z π (AddMonoidHom.snd ℤ ℤ - q • AddMonoidHom.fst ℤ ℤ))
      (S₂ : Valuation.SlopeFilling Z π (AddMonoidHom.snd ℤ ℤ - (2 * q) • AddMonoidHom.fst ℤ ℤ))
      (_ : Valuation.SlopeFilling Z π (AddMonoidHom.fst ℤ ℤ))
      (f₀ : (geometricSystem Comparison.plain).Filling S₀.piece
        (TubedLink.piece ⟨m, L.toSphere, T, hT, hm⟩))
      (f₁ : (geometricSystem Comparison.plain).Filling S₁.piece
        (TubedLink.piece ⟨m, L₁.toSphere, T₁, hT₁, hm⟩))
      (f₂ : (geometricSystem Comparison.plain).Filling S₂.piece
        (TubedLink.piece ⟨m, L₂.toSphere, T₂, hT₂, hm⟩)) (k : ℤ),
      Valuation.SlopeFilling.NearlyAdmissible π ∧ k ≠ 0 ∧
      (TubedLink.meridianClass ⟨m, L.toSphere, T, hT, hm⟩).comp
          ((geometricSystem Comparison.plain).fillIncl f₀) = S₀.meridianHom ∧
      (TubedLink.meridianClass ⟨m, L₁.toSphere, T₁, hT₁, hm⟩).comp
          ((geometricSystem Comparison.plain).fillIncl f₁) = S₁.meridianHom ∧
      (TubedLink.meridianClass ⟨m, L₂.toSphere, T₂, hT₂, hm⟩).comp
          ((geometricSystem Comparison.plain).fillIncl f₂) = S₂.meridianHom ∧
      TubedLink.meridianClass ⟨m, L.toSphere, T, hT, hm⟩ f₀.filling.core = k ∧
      TubedLink.meridianClass ⟨m, L₁.toSphere, T₁, hT₁, hm⟩ f₁.filling.core = k ∧
      TubedLink.meridianClass ⟨m, L₂.toSphere, T₂, hT₂, hm⟩ f₂.filling.core = k ∧
      S₁.coreSign = S₀.coreSign ∧ S₂.coreSign = S₀.coreSign ∧
      (∀ c c' c₁ c₁', (((TorusManifold.Closing.ofTube T o3).comp f₀.filling c).comp
          S₀.filling.filling c').sign =
        (((TorusManifold.Closing.ofTube T₁ o3).comp f₁.filling c₁).comp
          S₁.filling.filling c₁').sign) ∧
      ∀ c c' c₂ c₂', (((TorusManifold.Closing.ofTube T o3).comp f₀.filling c).comp
          S₀.filling.filling c').sign =
        (((TorusManifold.Closing.ofTube T₂ o3).comp f₂.filling c₂).comp
          S₂.filling.filling c₂').sign := by
  obtain ⟨LS, σ, k, Y, _, _, _, _, _, _, oY, G, K, τ, s₁, s₂, hLS, hLS₁, hc, hinj, hloc, hor,
    hGC, hformula, hall⟩ := exists_crossingSurgery hbox hL₁
  obtain ⟨Tstd, hstd, -⟩ :=
    Tube.exists_preservesOrientation_sphereLinkingNumber_eq LS fun _ => 0
  obtain ⟨T, q, ε, u, L', T', f, g, hε, hlink, hq, hturn, htube, hrest, hL', hT', hT'or, hslot,
    hincl, hfstd, hg, hgm, hgp⟩ := hall Tstd hstd
  have hM := TubeTurn.id T o3
  have hturn₂ : TubeTurn T o3 (2 * q)
      (twistMap (stereoInv ∘ Φ) ∘ twistMap (stereoInv ∘ Φ)) := two_mul q ▸ hturn.comp hturn
  obtain ⟨π, hπm, hπc, hk₁, hk₂⟩ := hlink.exists_hom
  obtain ⟨p₀, T₀', g₀, c₀, hp₀, hcore₀, hadm₀, h₀, hg₀, hc₀, -, hcomp₀, hkc₀, hmer₀⟩ :=
    hlink.exists_side hπm hk₁ hM hLS
  obtain ⟨p₁, T₁', g₁, c₁, hp₁, hcore₁, hadm₁, h₁, hg₁, hc₁, -, hcomp₁, hkc₁, hmer₁⟩ :=
    hlink.exists_side hπm hk₁ hturn hLS₁
  have hLS₂ : ∀ j t, (twistMap (stereoInv ∘ Φ) ∘ twistMap (stereoInv ∘ Φ))
      (LS j.castSucc.castSucc t) = L₂.toSphere j t := fun j t => by
    rw [Function.comp_apply, hLS₁, Link.toSphere_apply, Link.toSphere_apply,
      hbox.twistMap_toSphere, hL₂]
  obtain ⟨p₂, T₂', g₂, c₂, hp₂, hcore₂, hadm₂, h₂, hg₂, hc₂, -, hcomp₂, hkc₂, hmer₂⟩ :=
    hlink.exists_side hπm hk₁ hturn₂ hLS₂
  obtain ⟨pL, -, hpL, hcoreL, hadmL, -⟩ := hlink.exists_smoothedSide hπm hπc hk₁ hk₂ f hslot
    (ContinuousMap.ext fun v => Subtype.ext ((hincl _).trans (hT' _ _).symm)) hg u hgm hgp
  rw [show ((0 : ℤ) * σ) • AddMonoidHom.fst ℤ ℤ = 0 by rw [zero_mul, zero_smul], sub_zero] at hp₀
  rw [show 2 * q * σ = 2 * (q * σ) from mul_assoc _ _ _] at hp₂
  have := pathConnectedSpace_sphere
  have hZ := pathConnectedSpace_linkPiece T o3
  have := hM.filling.pathConnectedSpace
  have := hturn.filling.pathConnectedSpace
  have := hturn₂.filling.pathConnectedSpace
  have := f.pathConnectedSpace
  refine ⟨T₀', T₁', T₂', h₀, h₁, h₂, hlink.pos, ⟨linkPiece T o3, ⟨inferInstance⟩⟩, π, q * σ,
    ⟨⟨linkPiece hM.tube o3, ⟨inferInstance⟩⟩, ⟨hM.filling, 0, 1, hM.isSlopeStandard_filling⟩,
      p₀, hp₀, σ, hcore₀, hadm₀⟩,
    ⟨⟨linkPiece hturn.tube o3, ⟨inferInstance⟩⟩,
      ⟨hturn.filling, 0, 1, hturn.isSlopeStandard_filling⟩, p₁, hp₁, σ, hcore₁, hadm₁⟩,
    ⟨⟨linkPiece hturn₂.tube o3, ⟨inferInstance⟩⟩,
      ⟨hturn₂.filling, 0, 1, hturn₂.isSlopeStandard_filling⟩, p₂, hp₂, σ, hcore₂, hadm₂⟩,
    ⟨⟨linkPiece T' oY, ⟨inferInstance⟩⟩, ⟨f, 0, 1, hfstd⟩, pL, hpL, u, hcoreL, hadmL⟩,
    ⟨g₀, 0, 1, hg₀⟩, ⟨g₁, 0, 1, hg₁⟩, ⟨g₂, 0, 1, hg₂⟩, k,
    fun N s hs hN => hlink.nearlyAdmissible hπm hπc hk₁ hk₂ hs hN, hlink.linking_knot_ne_zero,
    ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl,
    fun c c' c₁ c₁' => hsigns hbox T hLS hε htube hturn _ _
      (hmer₀ c _ (.ofTube T₀')) (hmer₁ c₁ _ (.ofTube T₁')) c' c₁',
    fun c c' c₂ c₂' => hsigns₂ hbox T hLS hε htube hturn hturn₂ _ _
      (hmer₀ c _ (.ofTube T₀')) (hmer₂ c₂ _ (.ofTube T₂')) c' c₂'⟩
  · exact (congrArg (fun c => AddMonoidHom.comp c g₀.inclH)
      (TubedLink.meridianClass_eq ⟨m, _, T₀', h₀, hlink.pos⟩ hc₀)).trans hcomp₀
  · exact (congrArg (fun c => AddMonoidHom.comp c g₁.inclH)
      (TubedLink.meridianClass_eq ⟨m, _, T₁', h₁, hlink.pos⟩ hc₁)).trans hcomp₁
  · exact (congrArg (fun c => AddMonoidHom.comp c g₂.inclH)
      (TubedLink.meridianClass_eq ⟨m, _, T₂', h₂, hlink.pos⟩ hc₂)).trans hcomp₂
  · exact (DFunLike.congr_fun (TubedLink.meridianClass_eq ⟨m, _, T₀', h₀, hlink.pos⟩ hc₀) _).trans
      hkc₀
  · exact (DFunLike.congr_fun (TubedLink.meridianClass_eq ⟨m, _, T₁', h₁, hlink.pos⟩ hc₁) _).trans
      hkc₁
  · exact (DFunLike.congr_fun (TubedLink.meridianClass_eq ⟨m, _, T₂', h₂, hlink.pos⟩ hc₂) _).trans
      hkc₂

end SeibergWitten.TorsionSide

end
