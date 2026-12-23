/-
Closed framed tangles are framed oriented links.
-/
import Canon.Knot.SelfLinking
import Canon.Lemmas.Knot.FramedComponent
import Canon.Lemmas.Knot.PushoffLinkingNumber
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.PrescribedBoard
import Canon.Lemmas.QuiverSeries.Bridge.ClosedBraidPlat
import Canon.Tangle.FramedRibbon
import Canon.Tangle.StringLinkClosure

/-!
# Endomorphisms of the unit object of the category of framed tangles

The curves of a closed framed tangle, with the field along them, are a framed link of `ℝ³`; its
self-linking numbers are those of the tangle. Every framed oriented link of the 3-sphere, its
framing given by integers, is in this way exactly one endomorphism of the empty word in the
category of framed tangles, and every endomorphism of the empty word is such a link.

## Main results

* `FramedTangleB.exists_framedLink`: the framed link of a closed framed tangle.
* `FramedTangleB.isSelfLinkingNumber_component_iff`: its self-linking numbers.
* `QuantumInvariant.existsUnique_closedClass`: a framed link is exactly one endomorphism.
* `QuantumInvariant.exists_closedClass_link`: every endomorphism is a framed link.
-/

open Knot Kontsevich TangleB
open scoped Manifold Topology

namespace FramedTangleB

variable {m : ℕ} {T : FramedTangleB 0 m} {K : FramedLink (EuclideanSpace ℝ (Fin 3)) m}

/-- The linking integral of a component of the framed link of `T` and its push-off. -/
theorem linkingIntegral_pushoff (hK : ∀ i s t, t = 2 * Real.pi * s →
      K.toFun i t = toSpace (T.circle i s) ∧ K.framing i t = toSpace (T.circleFrame i s))
    (i : Fin m) (ε : ℝ) :
    linkingIntegral (K.toFun i) (K.pushoff i ε) = 4 * Real.pi * T.pushOffLinking i ε := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  rw [pushOffLinking, mul_div_cancel₀ _ (by positivity), linkingIntegral,
    ← GaussLinking.gaussLinking_comp_mul_left hπ, div_self hπ]
  refine congrArg₂ (GaussLinking.gaussLinking 1) (funext fun s => ?_) (funext fun s => ?_)
  · rw [(hK i s _ rfl).1]
    rfl
  · rw [FramedLink.pushoff, (hK i s _ rfl).1, (hK i s _ rfl).2]
    rfl

/-- The self-linking number of a component of the framed link of `T` is that of `T`. -/
theorem isSelfLinkingNumber_component_iff (hK : ∀ i s t, t = 2 * Real.pi * s →
      K.toFun i t = toSpace (T.circle i s) ∧ K.framing i t = toSpace (T.circleFrame i s))
    (i : Fin m) (z : ℤ) : (K.component i).IsSelfLinkingNumber z ↔ T.selfLinking i = z := by
  obtain ⟨ε₁, h₁, hε⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (T.eventually_pushOffLinking_eq i)
  constructor
  · rintro ⟨ε₀, h₀, H⟩
    obtain ⟨P, h0, h1, h2⟩ := H (min ε₀ ε₁) (lt_min h₀ h₁) (min_le_left _ _)
    have h3 : T.pushOffLinking i (min ε₀ ε₁) = T.selfLinking i :=
      hε ⟨lt_min h₀ h₁, min_le_right _ _⟩
    have h4 := P.linkingNumber_cast (i := 0) (j := 1) (by decide)
    rw [h2, h0, h1] at h4
    have h5 := linkingIntegral_pushoff hK i (min ε₀ ε₁)
    rw [← h3, h4, eq_div_iff (by positivity), mul_comm]
    exact h5.symm
  · intro h
    refine K.exists_pos_forall_link_pushoff i h₁ fun ε h2 h3 => ?_
    rw [linkingIntegral_pushoff hK, show T.pushOffLinking i ε = T.selfLinking i from hε ⟨h2, h3⟩, h]

/-- The curves of the framed link of `T` are the link of the underlying tangle. -/
theorem toLink_eq_circleLink3 (hK : ∀ i s t, t = 2 * Real.pi * s →
      K.toFun i t = toSpace (T.circle i s) ∧ K.framing i t = toSpace (T.circleFrame i s)) :
    K.toLink = circleLink3 T.toTangleB :=
  Knot.Link.ext fun i t => ((hK i (t / (2 * Real.pi)) t (by field_simp)).1).trans
    (ofBoxSpace_apply _).symm

/-- The curves of a closed framed tangle, with the field along them, are a framed link of `ℝ³`. -/
theorem exists_framedLink (T : FramedTangleB 0 m) :
    ∃ K : FramedLink (EuclideanSpace ℝ (Fin 3)) m, ∀ i s t, t = 2 * Real.pi * s →
      K.toFun i t = toSpace (T.circle i s) ∧ K.framing i t = toSpace (T.circleFrame i s) := by
  have hd : ∀ i t, deriv (circleLink3 T.toTangleB i) t =
      ofBoxSpace (deriv (T.circleFramedLink.toFun i) t) := fun i t =>
    (ofBoxSpace.hasFDerivAt.comp_hasDerivAt t
      ((T.circleFramedLink.toLink.contDiff i).differentiable (by simp) t).hasDerivAt).deriv
  refine ⟨FramedLink.withFraming (circleLink3 T.toTangleB)
    (fun i t => ofBoxSpace (T.circleFramedLink.framing i t))
    (fun i => ofBoxSpace.contDiff.comp (T.circleFramedLink.contDiff_framing i))
    (fun i t => congrArg ofBoxSpace (T.circleFramedLink.periodic_framing i t))
    (fun i t c h => T.circleFramedLink.not_tangent i t c (ofBoxSpace_injective ?_)), ?_⟩
  · rw [map_smul, ← hd]
    exact h
  · rintro i s _ rfl
    have hs : 2 * Real.pi * s / (2 * Real.pi) = s := by field_simp
    refine ⟨?_, ?_⟩
    · exact (circleLink3_apply _ _ _).trans (by rw [hs]; exact ofBoxSpace_apply _)
    · exact (ofBoxSpace_apply _).trans (by rw [circleFramedLink_framing, hs]; rfl)

end FramedTangleB

namespace QuantumInvariant

variable {m : ℕ}

/-- Every framed link of the 3-sphere is the link of a closed framed tangle. -/
theorem exists_closedTangle
    (L : IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    ∃ T : FramedTangleB 0 m, (∀ j, T.selfLinking j = L.framing j) ∧
      L.toLink.IsotopicB (circleLink3 T.toTangleB).toSphere := by
  obtain ⟨k, hk⟩ := L.toLink.exists_isotopic_toSphere
  obtain ⟨S, W, hW, hb, hiso⟩ := exists_isMorseWord_boardNumber_eq ⟨k, L.framing⟩
  have hi : S.IsProjImmersed := fun j hj => hW.proj_ne_zero hj
  obtain ⟨harc, hcircle⟩ := (isProjImmersed_iff _).1 hi
  let F := FramedTangleB.markFrame S harc hcircle [] (ρ := 1 / 4) (by norm_num) (by norm_num)
    fun m _ i => i.elim0
  have hF : F.toTangleB = S := FramedTangleB.markFrame_toTangle _ _ _ _ _ _ _
  refine ⟨F, fun j => ?_, ?_⟩
  · have h := hb j
    rw [boardNumber_of_isProjImmersed hi] at h
    rw [FramedTangleB.selfLinking_markFrame, ← h]
    simp [markSum]
  · rw [hF]
    exact hk.trans (Knot.Link.isotopic_toSphere_iff.2 hiso)

/-- Closed framed tangles with isotopic links and equal self-linking numbers are one morphism of
the category of framed tangles. -/
theorem eq_of_isMember {f f' : FT.of [] ⟶ FT.of []} {T T' : FramedTangleB 0 m}
    (hf : FT.IsMember f T) (hf' : FT.IsMember f' T') (hs : ∀ j, T.selfLinking j = T'.selfLinking j)
    (h : (circleLink3 T.toTangleB).IsotopicB (circleLink3 T'.toTangleB)) : f = f' := by
  choose a ha using fun j => T.exists_int_selfLinking j
  obtain ⟨S, W, hW, hb, hiso⟩ := exists_isMorseWord_boardNumber_eq ⟨circleLink3 T.toTangleB, a⟩
  have hp : Autonomous.WordCat.IsPath [] W [] := by
    have h₀ := hW.isPath
    rwa [botWord, topWord, faceWord_of_no_arcs, faceWord_of_no_arcs] at h₀
  have key : ∀ {U : FramedTangleB 0 m}, (∀ j, T.selfLinking j = U.selfLinking j) →
      (circleLink3 T.toTangleB).IsotopicB (circleLink3 U.toTangleB) →
      (FramedHom.stacking.wordClass W hp).IsClassOf U := fun {U} hU hi => by
    refine QuiverSeries.isClassOf_wordClass_of_isotopicB (M := []) List.nodup_nil hW hp 1 ?_
      fun j => ?_
    · have := QuiverSeries.isotopicB_circleLink_of_circleLink3 (hiso.symm.trans hi)
      convert this using 1
      exact Knot.Link.ext fun j t => rfl
    · rw [hb, Equiv.Perm.one_apply, ← hU, ha]
      simp [markSum]
  exact ((key (fun _ => rfl) (Knot.Link.IsotopicB.refl _)).eq hf).symm.trans ((key hs h).eq hf')

/-- **A framed link is exactly one endomorphism of the unit object.** For every framed oriented
link of the 3-sphere exactly one endomorphism of the empty word in the category of framed tangles
is the class of a closed framed tangle with this link and with its framings as self-linking
numbers. -/
theorem existsUnique_closedClass
    (L : IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    ∃! f : FT.of [] ⟶ FT.of [], ∃ T : FramedTangleB 0 m, FT.IsMember f T ∧
      (∀ j, T.selfLinking j = L.framing j) ∧
        L.toLink.IsotopicB (circleLink3 T.toTangleB).toSphere := by
  obtain ⟨T, hT, hL⟩ := exists_closedTangle L
  have he : T.HasEnds [] [] := ⟨faceWord_of_no_arcs _ false, faceWord_of_no_arcs _ true⟩
  refine ⟨FramedHom.mk T he, ⟨T, ⟨he, rfl⟩, hT, hL⟩, ?_⟩
  rintro f ⟨T', hf, hT', hL'⟩
  exact eq_of_isMember hf ⟨he, rfl⟩ (fun j => (hT' j).trans (hT j).symm)
    (Knot.Link.isotopic_toSphere_iff.1 (hL'.symm.trans hL))

/-- **Every endomorphism of the unit object is a framed link**: it is the class of a closed framed
tangle. -/
theorem exists_closedClass_link (f : FT.of [] ⟶ FT.of []) :
    ∃ (m : ℕ) (L : IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (T : FramedTangleB 0 m), FT.IsMember f T ∧ (∀ j, T.selfLinking j = L.framing j) ∧
        L.toLink = (circleLink3 T.toTangleB).toSphere := by
  obtain ⟨⟨⟨a, c, T⟩, hT⟩, hf⟩ := Quot.exists_rep f
  have ha : a = 0 := by
    have h := T.toTangleB.length_topWord_add_length_botWord
    rw [hT.1, hT.2] at h
    simpa using h.symm
  subst ha
  choose z hz using fun j => T.exists_int_selfLinking j
  exact ⟨c, ⟨(circleLink3 T.toTangleB).toSphere, z⟩, T, ⟨hT, hf.symm⟩, hz, rfl⟩

end QuantumInvariant
