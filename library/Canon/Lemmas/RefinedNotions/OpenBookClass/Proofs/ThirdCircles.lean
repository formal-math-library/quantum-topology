/-
A third family of circles for the data of a vertex of one structure.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CarriedSystems.Proofs.ReadVertices
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BentFamilies
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ThirdFamilies
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.Proofs.NearStabilisation

/-!
# A third family of circles for given data

The complex of a diagram is compared with that of other upper circles by triangles, and these need
data of all three families of circles.  For given data of the first two there is a third family for
which the paths of the given data are paths of data of all three: circles close to the upper ones of
the diagram are moved by an isotopy.  Isotopies carry the settings of one structure to such
settings, since they do not change the classes of the surface.

## Main results

* `RefinedNotions.OpenBookClass.isGuardedSetting_of_isTrivial`: settings under isotopies.
* `RefinedNotions.OpenBookClass.exists_thirdCircles`: the third family.
-/

open Set Bruschlinsky HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily isDiagramFamily_lower isDiagramFamily_upper withCircles)
open scoped Manifold ContDiff ENNReal Real

noncomputable section

namespace RefinedNotions.OpenBookClass

/-- A map with the class zero has a real lift. -/
theorem exists_realClass_eq {S : Type} [TopologicalSpace S] {u : C(S, AddCircle (1 : ℝ))}
    (h : angleClass u = 0) : ∃ g, realClass g = u := by
  obtain ⟨g, hg⟩ := cls_eq_zero_iff.1 h
  refine ⟨(2 * π)⁻¹ • g, ContinuousMap.ext fun x => AddCircle.injective_toCircle one_ne_zero ?_⟩
  refine Eq.trans ?_ (hg x).symm
  show AddCircle.toCircle (((2 * π)⁻¹ * g x : ℝ) : AddCircle (1 : ℝ)) = _
  rw [AddCircle.toCircle_apply_mk, div_one, mul_inv_cancel_left₀ Real.two_pi_pos.ne']

section Motions

variable {E : PointedDiagram} {X : SurfaceMotion E} {χ : C(E.Surface, AddCircle (1 : ℝ)) →+ ℝ}

/-- **Isotopies do not change a pairing** that vanishes at maps with a real lift. -/
theorem push_of_isTrivial (hX : X.IsTrivial) (hχ : ∀ g, χ (realClass g) = 0) : X.push χ = χ := by
  obtain ⟨Φ, hΦ, h1⟩ := hX
  have hc : Continuous fun p : ℝ × E.Surface => Φ p.1 p.2 := hΦ.contMDiff.continuous
  have h : ContinuousMap.Homotopic (.id E.Surface) X.toMap :=
    ⟨{ toFun := fun p => Φ p.1 p.2
       continuous_toFun := hc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
         continuous_snd)
       map_zero_left := fun x => hΦ.apply_zero x
       map_one_left := fun x => congrArg (fun g : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface => g x)
         h1 }⟩
  refine AddMonoidHom.ext fun u => ?_
  obtain ⟨g, hg⟩ := exists_realClass_eq (u := u.comp X.toMap - u) (by
    rw [map_sub, sub_eq_zero]
    exact (pullback_eq_of_homotopic h (angleClass u)).symm.trans (pullback_id _))
  have := hχ g
  rwa [hg, map_sub, sub_eq_zero] at this

/-- **Isotopies carry settings to settings.** -/
theorem isGuardedSetting_of_isTrivial (hX : X.IsTrivial) (hχ : ∀ g, χ (realClass g) = 0)
    {m : Fin E.k} {f : Flavour} {a₀ b₀ : CircleFamily E} (ha : IsDiagramFamily E a₀)
    (hb : IsDiagramFamily E b₀) {n : ℕ} {c : Fin n → CircleFamily E} {T T' : Set (Fin n)}
    (h : IsGuardedSetting χ m a₀ b₀ f c T T') :
    IsGuardedSetting χ m a₀ b₀ f (fun i => X.family (c i)) T T' :=
  push_of_isTrivial hX hχ ▸ h.map X (hX.areEquivalentFamilies m ha) (hX.areEquivalentFamilies m hb)

end Motions

/-- **A place for necks** off families of circles, where given data of two of them are standard. -/
theorem exists_quietPlace {E : PointedDiagram} (m : Fin E.k) {n : ℕ} {c : Fin n → CircleFamily E}
    (h : AreFamilies E c) {i j : Fin n} (hij : i ≠ j) (A : AnalyticData (h.pair hij)) :
    ∃ M : NeckPlace E, (∀ x, M.Misses (c x)) ∧ M.IsQuietSet A.nearDiagonal := by
  obtain ⟨-, -, hAV, -, hAB, -, -⟩ := A.isData
  let G : Set E.Surface := {x | ∀ s, x ∈ SymmetricProductSpace.points s → s ∈ A.nearDiagonal}
  have hT : IsClosed ((⋃ x, ⋃ k, range (c x k)) ∪ Gᶜ) :=
    (isClosed_iUnion_of_finite fun x => isClosed_iUnion_of_finite fun k =>
      (isCompact_range ((h.multi.isCurveFamily_curve x).continuous k)).isClosed).union
        (isOpen_setOf_forall_points hAV).isClosed_compl
  obtain ⟨d, hd, hdis, hdT, -⟩ := FurtherProofs.RibbonDiagrams.exists_nearCoordinates E m hT (by
    refine disjoint_right.2 ?_
    rintro _ ⟨l, rfl⟩ (hx | hx)
    · obtain ⟨x, hx⟩ := mem_iUnion.1 hx
      exact (h.isDiagramFamily x).w_notMem l hx
    · refine hx fun s hs => ?_
      obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective s
      obtain ⟨k, hk⟩ := SymmetricProductSpace.mem_points_mk.1 hs
      exact hAB ⟨p, ⟨k, hk ▸ A.w_mem l⟩, rfl⟩)
  refine ⟨⟨d, hd, hdis⟩, fun x k t ht => disjoint_left.1 hdT ht
    (.inl (mem_iUnion₂.2 ⟨x, k, t, rfl⟩)), fun x ⟨a, ha, had⟩ => ?_⟩
  by_contra hx
  exact disjoint_left.1 hdT had (.inr fun haG => hx (haG x ha))

variable {X : BasedThreeManifold} {s : X.SpinClass} {B : AnalyticDiagram X.orientation}
  {hd : 0 < B.genus + 1 - 1} {χ : C(B.Surface, AddCircle (1 : ℝ)) →+ ℝ} [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **A third family of circles** for given data of a vertex of one structure. -/
theorem exists_thirdCircles (hχ : IsChernFunction B.inclusion X.orientation s χ)
    (v : SpinVertex .hat s hd χ)
    (A : AnalyticData (withCircles v.isLower v.isUpper v.crosses)) :
    ∃ b : CircleFamily (AnalyticBridge.pointed B hd),
      AreEquivalentFamilies ((AnalyticBridge.pointed B hd).w 0) B.upper b ∧
      IsGuardedSetting (E := AnalyticBridge.pointed B hd) χ (0 : Fin 1) B.lower B.upper .hat
        ![v.lower, v.upper, b] {0} {1, 2} ∧
      IsGuardedSetting (E := AnalyticBridge.pointed B hd) χ (0 : Fin 1) B.lower B.upper .minus
        ![v.lower, b] {0} {1} ∧
      ∃ (h : AreFamilies (AnalyticBridge.pointed B hd) ![v.lower, v.upper, b])
        (Δ : MultiAnalyticData h.multi), Δ.nearDiagonal ⊆ A.nearDiagonal ∧
          ∀ (Z : MarkedSurface B.Surface)
          (J : EndomorphismPath 𝓘(ℝ, Fin (AnalyticBridge.pointed B hd).d → ℂ)
            (SymmetricProductSpace Z.Carrier (AnalyticBridge.pointed B hd).d)),
          (markedData (D := withCircles v.isLower v.isUpper v.crosses) Z A).IsPath J →
            (markedData (D := withCircles v.isLower v.isUpper v.crosses) Z
              (Δ.pairData 0 1 (by decide))).IsPath J := by
  let E := AnalyticBridge.pointed B hd
  have hQ := isSidedClass_spinTuples hd hχ
  have hR := hasReferences_spinTuples hd hχ
  have := hR.choose_spec.1
  obtain ⟨⟨a, b⟩, ⟨-, hb⟩, hs, hs'⟩ := (hR.choose_spec.2.1.and ((hR.choose_spec.2.2 .hat v.lower
    v.lower v.upper v.upper v.related_lower v.related_upper).1 v.isSetting)).exists
  have hm := hQ.pair hs' (i := 1) (j := 2) (by decide) (by simp) (by simp)
  obtain ⟨M, hM, hMA⟩ := exists_quietPlace (0 : Fin E.k) hs.areFamilies (i := 0) (j := 1)
    (by decide) A
  obtain ⟨c, hc, -⟩ := exists_isShrunkCoordinate M.coord M.target (l := 1 / 2) (by norm_num)
    (by norm_num)
  obtain ⟨Φ, hΦ, hΔ⟩ := exists_thirdFamily (N := ⟨c, hc.target, disjoint_source_of_shrunk hc
    M.disjoint⟩) hc hs.areFamilies hM (i := 0) (j := 1) (by decide) hMA
  obtain ⟨⟨_, _, _⟩, rfl, hX⟩ := exists_motion (E := E) (K := univ) (Φ := Φ) ⟨hΦ.contMDiff,
    hΦ.apply_zero, hΦ.eq_of_notMem, fun t x hx => hΦ.eq_of_mem t x (.inl (.inl hx))⟩
  have hl := isDiagramFamily_lower E
  have hu := isDiagramFamily_upper E
  have h₁ := isGuardedSetting_of_isTrivial hX hχ.eq_zero hl hu hs
  have h₂ := isGuardedSetting_of_isTrivial hX hχ.eq_zero hl hu hm
  have el : ∀ i, Φ 1 ∘ v.lower i = v.lower i := fun i => funext fun t =>
    hΦ.eq_of_mem 1 _ (.inl (.inr (.inl (mem_iUnion.2 ⟨i, t, rfl⟩))))
  have eu : ∀ i, Φ 1 ∘ v.upper i = v.upper i := fun i => funext fun t =>
    hΦ.eq_of_mem 1 _ (.inl (.inr (.inr (mem_iUnion.2 ⟨i, t, rfl⟩))))
  have e : (fun i k => Φ 1 ∘ ![v.lower, v.upper, b] i k) =
      ![v.lower, v.upper, fun k => Φ 1 ∘ b k] := by
    funext i
    fin_cases i
    exacts [funext el, funext eu, rfl]
  have e' : (fun i k => Φ 1 ∘ ![v.lower, b] i k) = ![v.lower, fun k => Φ 1 ∘ b k] := by
    funext i
    fin_cases i
    exacts [funext el, rfl]
  rw [e] at hΔ
  obtain ⟨h, Δ, -, hΔA, -, hΔ⟩ := hΔ
  exact ⟨fun k => Φ 1 ∘ b k,
    hb.trans (hX.areEquivalentFamilies _ (hs.areFamilies.isDiagramFamily 2)), e ▸ h₁, e' ▸ h₂, h, Δ,
    hΔA, hΔ⟩

end RefinedNotions.OpenBookClass
