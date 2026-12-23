import Canon.Other.Proofs.Lemmas.Knot.Cobordism.EulerCharacteristic
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.Tracks
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerBridge

/-!
# Tracks are invertible

A collared track gives the morphism of its isotopy, padded by rests; so its inverse is that of
the reversed isotopy. Its Euler characteristic is zero, as its slices form a continuous family.

## Main results

* `LinkCobordism.IsTrack.isIso_toHom`, `LinkCobordism.IsTrack.exists_inverse`;
* `LinkCobordism.IsTrack.eulerCharacteristic_eq`.
-/

noncomputable section

open Set Function CategoryTheory

namespace Canon

open SphereIsotopy SphereTurn

variable {A B : Link}

namespace SphereIsotopy

variable {f : SphereIsotopy A.toSphereLink B.toSphereLink}

/-- A collared track gives the morphism of its isotopy. -/
theorem toHom_eq_trackHom_of_isTrackOf {S : CollaredCobordism A B}
    (h : S.toLinkCobordism.IsTrackOf f) : S.toHom = f.trackHom (avoidsPole_of_isTrackOf h) := by
  have hf := avoidsPole_of_isTrackOf h
  have rest : ∀ (L : Link), (CollaredCobordism.product L).toLinkCobordism.IsTrackOf
      (SphereIsotopy.refl L.toSphereLink) := fun L _ hτ =>
    ⟨L, Equiv.refl _, LinkCobordism.isSliceAt_product L hτ, fun _ _ => rfl⟩
  have hrest : ((SphereIsotopy.refl A.toSphereLink).trans
      (f.trans (SphereIsotopy.refl B.toSphereLink))).RestsNearEnds := by
    refine ⟨1 / 5, by norm_num, fun i => ⟨fun τ hτ => ?_, fun τ hτ => ?_⟩⟩
    · funext t
      show (if τ ≤ 1 / 2 then _ else _) = _
      rw [if_pos (by linarith)]
      rfl
    · funext t
      simp only [SphereIsotopy.trans]
      rw [if_neg (by linarith), if_neg (by linarith), if_neg (by norm_num), if_neg (by norm_num)]
      rfl
  have hpad := toHom_eq_trackHom (isTrackOf_stack (rest A) (isTrackOf_stack h (rest B))) hrest
    hf ((isIsotopicIn_refl_trans (U := {pole}ᶜ)
      (hf.trans (avoidsPole_refl B.avoidsPole_toSphereLink))).trans
        (isIsotopicIn_trans_refl (U := {pole}ᶜ) hf))
  refine Eq.trans ?_ hpad
  show S.toHom = 𝟙 A ≫ S.toHom ≫ 𝟙 B
  simp

/-- The morphisms of an isotopy and of its reversal are inverse. -/
theorem isIso_trackHom (hf : f.AvoidsPole) : IsIso (f.trackHom hf) := by
  have hf' : f.reverse.AvoidsPole := StaysIn.reverse (U := {pole}ᶜ) hf
  refine ⟨f.reverse.trackHom hf', ?_, ?_⟩
  · rw [← trackHom_trans hf hf', ← trackHom_refl A (avoidsPole_refl A.avoidsPole_toSphereLink)]
    exact trackHom_eq_of_isIsotopicOff _ _ (isIsotopicIn_trans_reverse hf)
  · rw [← trackHom_trans hf' hf, ← trackHom_refl B (avoidsPole_refl B.avoidsPole_toSphereLink)]
    exact trackHom_eq_of_isIsotopicOff _ _ (isIsotopicIn_reverse_trans hf)

end SphereIsotopy

namespace LinkCobordism.IsTrack

/-- A collared track is an isomorphism of links. -/
theorem isIso_toHom {S : CollaredCobordism A B} (h : S.toLinkCobordism.IsTrack) :
    IsIso S.toHom := by
  obtain ⟨f, hf⟩ := h
  rw [toHom_eq_trackHom_of_isTrackOf hf]
  exact isIso_trackHom _

/-- The slices of a track form a continuous family. -/
theorem nonempty_sweep {T : LinkCobordism A B} (h : T.IsTrack) : Nonempty (T.Sweep 0 1 A B) := by
  obtain ⟨f, hT⟩ := h
  have hf := avoidsPole_of_isTrackOf hT
  refine ⟨?_⟩
  exact
    { le := zero_le_one
      link := spaceStage hf
      component := fun _ => Equiv.refl _
      final := f.component
      start_eq := fun i s => congrFun (spaceCurve_of_nonpos f i le_rfl) s
      final_eq := fun i => ⟨f.reparam i, fun s => (spaceCurve_of_one_le f i s le_rfl).symm⟩
      continuousOn := fun i => (hf.contDiff_spaceCurve i).continuous.continuousOn
      continuousOn_deriv := fun i => by
        have hc := hf.contDiff_spaceCurve i
        refine (((hc.continuous_fderiv (by simp)).clm_apply
          (continuous_const (y := ((0 : ℝ), (1 : ℝ))))).congr fun p => ?_).continuousOn
        exact ((hc.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt (f := fun t => (p.1, t))
          p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv.symm
      isSliceAt := (isTrackOf_iff_isTracedBy hf).1 hT }

/-- Below its last time a track has Euler characteristic zero. -/
theorem hasEulerChar {T : LinkCobordism A B} (h : T.IsTrack) : HasEulerChar T.carrier 0 := by
  obtain ⟨γ⟩ := h.nonempty_sweep
  have hall : T.below 1 = T.carrier :=
    Set.ext fun q => ⟨fun hq => hq.1, fun hq => ⟨hq, (T.mem_slab q hq).2⟩⟩
  exact hall ▸ γ.hasEulerChar_below T.hasEulerChar_below_zero

/-- The Euler characteristic of a track is zero. -/
theorem eulerCharacteristic_eq {T : LinkCobordism A B} (h : T.IsTrack) :
    eulerCharacteristic T.carrier = 0 :=
  h.hasEulerChar.eulerCharacteristic_eq

/-- The inverse of a collared track is given by a collared track. -/
theorem exists_inverse {S : CollaredCobordism A B} (h : S.toLinkCobordism.IsTrack) :
    ∃ U : CollaredCobordism B A, U.toLinkCobordism.IsTrack ∧ S.toHom ≫ U.toHom = 𝟙 A ∧
      U.toHom ≫ S.toHom = 𝟙 B := by
  obtain ⟨f, hf⟩ := h
  have ha := avoidsPole_of_isTrackOf hf
  have har : f.reverse.AvoidsPole := StaysIn.reverse (U := {pole}ᶜ) ha
  obtain ⟨U, hU⟩ := exists_isTrackOf har.middle (restsNearEnds_middle _)
  have e : U.toHom = f.reverse.trackHom har :=
    toHom_eq_trackHom hU (restsNearEnds_middle _) har
      (isIsotopicIn_middle (U := {pole}ᶜ) har).symm
  refine ⟨U, ⟨_, hU⟩, ?_, ?_⟩
  · rw [e, toHom_eq_trackHom_of_isTrackOf hf, ← trackHom_trans ha har,
      ← trackHom_refl A (avoidsPole_refl A.avoidsPole_toSphereLink)]
    exact trackHom_eq_of_isIsotopicOff _ _ (isIsotopicIn_trans_reverse ha)
  · rw [e, toHom_eq_trackHom_of_isTrackOf hf, ← trackHom_trans har ha,
      ← trackHom_refl B (avoidsPole_refl B.avoidsPole_toSphereLink)]
    exact trackHom_eq_of_isIsotopicOff _ _ (isIsotopicIn_reverse_trans ha)

end LinkCobordism.IsTrack

end Canon
