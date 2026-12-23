import Canon.Lemmas.Links3.Proofs.Skein.SkeinModules
import Canon.Other.Proofs.Lemmas.Skein.Torus.DoubleCrossing

/-!
# Resolved crossings in the thickened torus

`Canon.Skein.Torus.Resolves` compares three sets of angles and heights with a crossing and its two
smoothings in a window of the torus.  For links given by angles and heights it is the relation of
the published skein triples in the ball of that window.

## Main results

* `Published3.Links.resolves_iff`: it says that the three links are a crossing and its smoothings in
  the chart of the window and agree outside it, and that the fourth set is what they have in common
  there.
* `Published3.Links.exists_isSkeinTriple_of_resolves`: up to isotopy the three links then form a
  published skein triple.
-/

open Set Real
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links

open Canon.Skein Canon.Skein.Torus

variable {n a b : ℕ} {V : Fin n → ℝ → ℝ × ℝ} {Z : Fin n → ℝ → ℝ} {VA : Fin a → ℝ → ℝ × ℝ}
  {ZA : Fin a → ℝ → ℝ} {VB : Fin b → ℝ → ℝ × ℝ} {ZB : Fin b → ℝ → ℝ}

/-- The framed points of a link in angle coordinates lie over its set of angles and heights. -/
theorem framedPoint_mem_support_angleLink (h : IsAngleLink V Z) {c : ℝ} (hc : c ≠ 0) {v : ℝ × ℝ}
    {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    framedPoint c v z ∈ (angleLink c hc h).support ↔ (v, z) ∈ coverSet V Z := by
  rw [support_angleLink, mem_iUnion]
  constructor
  · rintro ⟨i, t, e⟩
    obtain ⟨hv, hz'⟩ := (proj_framedPoint_eq_iff (h.height_mem i t) hz).1
      (congrArg Bundle.TotalSpace.proj e)
    exact ⟨i, t, hv.symm, hz'.symm⟩
  · rintro ⟨i, t, hv, hz'⟩
    refine ⟨i, t, ?_⟩
    rw [show z = Z i t from hz']
    exact (framedPoint_congr hv).symm

/-- A link in angle coordinates agrees with a model in the chart of a window, and with a set `K` of
framed points outside it, only if its angles and heights do. -/
theorem mem_coverSet_of_agreesWith {w : Window} (h : IsAngleLink V Z)
    {K : Set (TangentBundle (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (Canon.Torus × Canon.openUnitInterval))}
    {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : AgreesWith w.chart K S (angleLink (1 / 8) (by norm_num) h)) :
    (∀ p ∈ modelBox, (w.angles (p 0) (p 1), Window.height (p 2)) ∈ coverSet V Z ↔ p ∈ S) ∧
      ∀ v, ∀ z ∈ Ioo (0 : ℝ) 1, (v, z) ∉ w.boxSet →
        ((v, z) ∈ coverSet V Z ↔ framedPoint (1 / 8) v z ∈ K) := by
  refine ⟨fun p hp => ?_, fun v z hz hb => ?_⟩
  · have hz : Window.height (p 2) ∈ Ioo (0 : ℝ) 1 := Window.height_mem ((hp 2).trans (by norm_num))
    have e := w.tangentMap_chart_vertical hp
    rw [← framedPoint_mem_support_angleLink h (by norm_num : (1 / 8 : ℝ) ≠ 0) hz, hK.2, mem_union,
      ← e, or_iff_right fun hp' => hK.1.notMem_of_mem_left ⟨_, hp', rfl⟩ ⟨p, hp, rfl⟩]
    refine ⟨fun ⟨q, hq, hqp⟩ => ?_, fun hS => ⟨p, ⟨hS, hp⟩, rfl⟩⟩
    obtain rfl : q = p := w.chart_injective (congrArg Bundle.TotalSpace.proj hqp)
    exact hq.1
  · rw [← framedPoint_mem_support_angleLink h (by norm_num : (1 / 8 : ℝ) ≠ 0) hz, hK.2, mem_union,
      or_iff_left fun hv => ?_]
    obtain ⟨p, hp, hv, hz'⟩ := (Window.framedPoint_mem_localPiece_iff hz).1 hv
    exact hb ⟨p, hp.2, hv, hz'⟩

/-- **Resolutions in a window.**  Three links in angle coordinates are a crossing and its two
smoothings in a window, with the common set `P` of angles and heights outside it, exactly when in
the chart of the window they are the three models of a Kauffman triple and outside the chart they
have the same framed points, those over `P`. -/
theorem resolves_iff (w : Window) (h : IsAngleLink V Z) (hA : IsAngleLink VA ZA)
    (hB : IsAngleLink VB ZB) (P : Set ((ℝ × ℝ) × ℝ)) :
    Resolves w (coverSet V Z) (coverSet VA ZA) (coverSet VB ZB) P ↔
      ∃ K, (∀ v, ∀ z ∈ Ioo (0 : ℝ) 1, (v, z) ∉ w.boxSet →
          ((v, z) ∈ P ↔ framedPoint (1 / 8) v z ∈ K)) ∧
        AgreesWith w.chart K crossingModel (angleLink (1 / 8) (by norm_num) h) ∧
        AgreesWith w.chart K smoothingModelA (angleLink (1 / 8) (by norm_num) hA) ∧
        AgreesWith w.chart K smoothingModelB (angleLink (1 / 8) (by norm_num) hB) := by
  constructor
  · rintro ⟨hin, hout⟩
    have hK := Window.agreesWith_angleLink h (fun p hp => (hin p hp).1)
      fun v z hz hb => (hout v z hz hb).1
    exact ⟨_, fun v z hz hb => (hout v z hz hb).1.symm.trans
        ((mem_coverSet_of_agreesWith h hK).2 v z hz hb), hK,
      Window.agreesWith_angleLink hA (fun p hp => (hin p hp).2.1)
        fun v z hz hb => (hout v z hz hb).2.1,
      Window.agreesWith_angleLink hB (fun p hp => (hin p hp).2.2)
        fun v z hz hb => (hout v z hz hb).2.2⟩
  · rintro ⟨K, hP, hK, hKA, hKB⟩
    obtain ⟨i, o⟩ := mem_coverSet_of_agreesWith h hK
    obtain ⟨iA, oA⟩ := mem_coverSet_of_agreesWith hA hKA
    obtain ⟨iB, oB⟩ := mem_coverSet_of_agreesWith hB hKB
    refine ⟨fun p hp => ⟨i p hp, iA p hp, iB p hp⟩, fun v z hz hb => ?_⟩
    rw [hP v z hz hb]
    exact ⟨o v z hz hb, oA v z hz hb, oB v z hz hb⟩

/-- **Resolutions are skein triples.**  Let three links in angle coordinates be a crossing and its
two smoothings in a window of the torus.  Then links of annuli that are thickenings of the three
are isotopic, each for itself, to the members of a published skein triple of the thickened
torus. -/
theorem exists_isSkeinTriple_of_resolves {w : Window} {P : Set ((ℝ × ℝ) × ℝ)}
    (hr : Resolves w (coverSet V Z) (coverSet VA ZA) (coverSet VB ZB) P)
    (h : IsAngleLink V Z) (hA : IsAngleLink VA ZA) (hB : IsAngleLink VB ZB)
    {K K₀ K₁ : Skein.FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ))
      (Canon.Torus × Canon.openUnitInterval)}
    (hK : IsThickening (angleLink (1 / 8) (by norm_num) h) K)
    (hK₀ : IsThickening (angleLink (1 / 8) (by norm_num) hA) K₀)
    (hK₁ : IsThickening (angleLink (1 / 8) (by norm_num) hB) K₁) :
    ∃ J J₀ J₁ : Skein.FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ))
        (Canon.Torus × Canon.openUnitInterval),
      K.IsotopicB J ∧ K₀.IsotopicB J₀ ∧ K₁.IsotopicB J₁ ∧
        Skein.IsSkeinTriple (Manifold.Orientation.ofOther (thickeningOrientation orientation))
          J J₀ J₁ :=
  (isKauffmanTriple_iff_isSkeinTriple
    (Manifold.Orientation.ofOther (thickeningOrientation orientation)) (by simp) hK hK₀ hK₁).1
    ⟨_, _, _, .refl _, .refl _, .refl _, hr.isKauffmanTriple h hA hB⟩

end Published3.Links
