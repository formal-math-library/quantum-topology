import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscRetreat
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageImage
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Transport
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.SameSigns
import Canon.Other.Proofs.Manifold.ThreeManifold.EmbeddedSurface

/-!
# Scaffolds of compact sides

A scaffold of a compact side is what a frame asks of a piece apart from the sutures: cores, each a
stage of its own sticking out of the side in a finger, a convex body in a chart of the edge, and a
sheet off the cores whose components are discs and whose complement is simply connected. The discs
that reach no core have rims that bound no disc in the edge. A loop of a core in the side that
bounds a disc in the side bounds one in the core.

## Main definitions

* `Canon.Sutured.IsLevelChart`
* `Canon.Sutured.Scaffold`
* `Canon.Sutured.Scaffold.sheet`
* `Canon.Sutured.Scaffold.map`: a scaffold carried along a diffeomorphism keeping the sides.

## Main results

* `Canon.Sutured.Scaffold.sheet_map`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A smooth chart in which the function has the signs of the last coordinate. -/
structure IsLevelChart (h : N → ℝ) (e : OpenPartialHomeomorph (ℂ × ℝ) N) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ e e.source
  contMDiffOn_symm : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ e.symm e.target
  pos_iff : ∀ p ∈ e.source, 0 < h (e p) ↔ 0 < p.2
  eq_zero_iff : ∀ p ∈ e.source, h (e p) = 0 ↔ p.2 = 0

/-- The part of the side `0 ≤ h` outside the cores. -/
def offCoresOf (h : N → ℝ) {n : ℕ} (k : Fin n → N → ℝ) : Set N :=
  {x | 0 ≤ h x ∧ ∀ i, k i x ≤ 0}

/-- The sheet of `ψ` outside the cores. -/
def sheetOf (h : N → ℝ) {n : ℕ} (k : Fin n → N → ℝ) (ψ : N → ℂ) : Set N :=
  offCoresOf h k ∩ ψ ⁻¹' {1}

/-- The open part of the side outside the cores and off the sheet. -/
def regionsOf (h : N → ℝ) {n : ℕ} (k : Fin n → N → ℝ) (ψ : N → ℂ) : Set N :=
  {y | 0 < h y ∧ (∀ i, k i y < 0) ∧ ψ y ≠ 1}

/-- A scaffold of the side `0 ≤ h`. -/
structure Scaffold (h : N → ℝ) where
  /-- The number of cores. -/
  card : ℕ
  /-- The cores. -/
  core : Fin card → N → ℝ
  /-- The sheet is `disc = 1` off the cores. -/
  disc : N → ℂ
  isStage : ∀ i, Chartwise.IsStage {x | 0 ≤ core i x} (core i)
  disjoint : Pairwise fun i j => Disjoint {x | 0 ≤ core i x} {x | 0 ≤ core j x}
  core_transverse : ∀ i x, h x = 0 → core i x = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, core i y)) x)
  mouth : ∀ i, Nonempty ({x | h x = 0 ∧ 0 ≤ core i x} ≃ₜ closedBall (0 : ℂ) 1)
  /-- What sticks out of the side of each core is convex in a chart of the edge. -/
  finger : ∀ i, ∃ (e : OpenPartialHomeomorph (ℂ × ℝ) N) (C : Set (ℂ × ℝ)), IsLevelChart h e ∧
    IsCompact C ∧ Convex ℝ C ∧ C ⊆ e.source ∧ (∃ p ∈ C, p.2 = 0) ∧
    e '' C = {x | 0 ≤ core i x ∧ h x ≤ 0}
  /-- Discs retreat from the side into the part of each core in it. -/
  discsRetreat : ∀ i, Chartwise.DiscsRetreat {x | 0 ≤ h x} {x | 0 ≤ h x ∧ 0 ≤ core i x}
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ disc
  norm_eq_one : ∀ x ∈ offCoresOf h core, ‖disc x‖ = 1
  regular : ∀ x ∈ sheetOf h core disc,
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (disc y).im) x ≠ 0
  transverse_edge : ∀ x ∈ sheetOf h core disc, h x = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, (disc y).im)) x)
  transverse_core : ∀ i, ∀ x ∈ sheetOf h core disc, core i x = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (core i y, (disc y).im)) x)
  transverse_mouth : ∀ i, ∀ x ∈ sheetOf h core disc, h x = 0 → core i x = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (h y, core i y, (disc y).im)) x)
  isDisc : ∀ x ∈ sheetOf h core disc,
    Nonempty (connectedComponentIn (sheetOf h core disc) x ≃ₜ closedBall (0 : ℂ) 1)
  simplyConnected : ∀ x ∈ regionsOf h core disc,
    SimplyConnectedSpace (connectedComponentIn (regionsOf h core disc) x)
  isPreconnected_collar :
    ∀ i, IsPreconnected {x | 0 < h x ∧ core i x = 0 ∧ disc x ≠ 1}
  isPreconnected_bottom : ∀ x ∈ sheetOf h core disc,
    IsPreconnected (connectedComponentIn (sheetOf h core disc) x ∩ {y | ∃ i, core i y = 0})
  /-- A disc off the cores has its rim in the edge, and this bounds no disc there. -/
  essential : ∀ x ∈ sheetOf h core disc,
    (∀ i, Disjoint (connectedComponentIn (sheetOf h core disc) x) {y | core i y = 0}) →
      (∃ f : closedBall (0 : ℂ) 1 ≃ₜ connectedComponentIn (sheetOf h core disc) x,
        ∀ z, h (f z) = 0 ↔ ‖(z : ℂ)‖ = 1) ∧
      ¬ BoundsDiscIn {y | h y = 0}
        (connectedComponentIn (sheetOf h core disc) x ∩ {y | h y = 0})

namespace Scaffold

variable {h : N → ℝ} (S : Scaffold h)

/-- The sheet of a scaffold. -/
def sheet : Set N := sheetOf h S.core S.disc

/-- Each core is smooth. -/
theorem contMDiff_core (i : Fin S.card) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (S.core i) :=
  (S.isStage i).isCompactSide.contMDiff

/-- A surjective differential stays so when carried along a diffeomorphism. -/
private theorem surjective_comp_symm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : N → V} (Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) {y : N}
    (hG : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) G (Φ.symm y))
    (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) G (Φ.symm y))) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) (fun z => G (Φ.symm z)) y) := by
  have h₁ := hG.hasMFDerivAt.comp y (Φ.symm.mdifferentiable (by simp) y).hasMFDerivAt
  rw [show (fun z => G (Φ.symm z)) = G ∘ Φ.symm from rfl, h₁.mfderiv]
  exact hs.comp (Φ.symm.mfderivToContinuousLinearEquiv (by simp) y).surjective

/-- A scaffold carried along a diffeomorphism that takes the side of `h` to that of `h'`. -/
def map (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {h' : N → ℝ} (hh' : Chartwise.IsCompactSide h')
    (Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N)
    (hΦ : ∀ x, (0 < h' (Φ x) ↔ 0 < h x) ∧ (h' (Φ x) = 0 ↔ h x = 0)) : Scaffold h' :=
  have hpos : ∀ y, 0 < h' y ↔ 0 < h (Φ.symm y) := fun y => by
    simpa using (hΦ (Φ.symm y)).1
  have hzero : ∀ y, h' y = 0 ↔ h (Φ.symm y) = 0 := fun y => by
    simpa using (hΦ (Φ.symm y)).2
  have hnn : ∀ y, 0 ≤ h' y ↔ 0 ≤ h (Φ.symm y) := fun y => by
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, eq_comm, hpos, hzero, @eq_comm _ (0 : ℝ)]
  have hsheet : ∀ y, y ∈ sheetOf h' (fun i z => S.core i (Φ.symm z)) (fun z => S.disc (Φ.symm z)) ↔
      Φ.symm y ∈ sheetOf h S.core S.disc := fun y =>
    and_congr_left' (and_congr_left' (hnn y))
  have hset : sheetOf h' (fun i z => S.core i (Φ.symm z)) (fun z => S.disc (Φ.symm z)) =
      Φ '' sheetOf h S.core S.disc := by
    ext y
    exact ⟨fun hy => ⟨_, (hsheet y).1 hy, Φ.apply_symm_apply y⟩,
      by rintro ⟨x, hx, rfl⟩; exact (hsheet _).2 (by simpa using hx)⟩
  have hreg : regionsOf h' (fun i z => S.core i (Φ.symm z)) (fun z => S.disc (Φ.symm z)) =
      Φ '' regionsOf h S.core S.disc := by
    ext y
    exact ⟨fun hy => ⟨_, ⟨(hpos y).1 hy.1, hy.2⟩, Φ.apply_symm_apply y⟩,
      by rintro ⟨x, hx, rfl⟩; exact ⟨(hΦ x).1.2 hx.1, by simpa using hx.2⟩⟩
  have hcomp : ∀ x ∈ sheetOf h S.core S.disc,
      connectedComponentIn (sheetOf h' (fun i z => S.core i (Φ.symm z))
        (fun z => S.disc (Φ.symm z))) (Φ x) =
        Φ '' connectedComponentIn (sheetOf h S.core S.disc) x := fun x hx => by
    rw [hset]
    exact (Φ.toHomeomorph.image_connectedComponentIn hx).symm
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => (S.disc z).im :=
    Complex.imCLM.contMDiff.comp S.contMDiff
  have hmd : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : N → V},
      ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ G → ∀ y, MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) G y :=
    fun hG y => (hG y).mdifferentiableAt (by simp)
  have hswap : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : N → V},
      ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ G → ∀ y, h' y = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun z => (h z, G z)) (Φ.symm y)) →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun z => (h' z, G (Φ.symm z))) y) :=
    fun hG y hy hs => surjective_mfderiv_prodMk_congr
      (f := fun z => h (Φ.symm z)) (hmd (hh.comp Φ.symm.contMDiff) y) (hmd hh'.contMDiff y)
      (hmd (hG.comp Φ.symm.contMDiff) y) ((hzero y).1 hy) hy (hh'.regular y hy)
      (Filter.Eventually.of_forall fun z hz => ((hpos z).2 hz).le)
      (surjective_comp_symm Φ (hmd (hh.prodMk_space hG) _) hs)
  { card := S.card
    core := fun i z => S.core i (Φ.symm z)
    disc := fun z => S.disc (Φ.symm z)
    isStage := fun i => by
      have : {z | 0 ≤ S.core i (Φ.symm z)} = Φ '' {x | 0 ≤ S.core i x} := by
        ext y
        exact ⟨fun hy => ⟨_, hy, Φ.apply_symm_apply y⟩, by rintro ⟨x, hx, rfl⟩; simpa using hx⟩
      rw [this]
      exact (S.isStage i).image Φ
    disjoint := fun i j hij => (S.disjoint hij).preimage Φ.symm
    core_transverse := fun i y hy hk =>
      hswap (S.contMDiff_core i) y hy (S.core_transverse i _ ((hzero y).1 hy) hk)
    mouth := fun i => by
      obtain ⟨e⟩ := S.mouth i
      refine ⟨(Φ.symm.toHomeomorph.subtype fun y => ?_).trans e⟩
      exact and_congr_left' (hzero y)
    finger := fun i => by
      obtain ⟨e, C, he, hC, hCv, hCe, hp, heq⟩ := S.finger i
      refine ⟨e.trans Φ.toHomeomorph.toOpenPartialHomeomorph, C, ⟨?_, ?_, fun p hp => ?_,
        fun p hp => ?_⟩, hC, hCv, by simpa using hCe, hp, ?_⟩
      · exact (Φ.contMDiff.comp_contMDiffOn he.contMDiffOn).mono (by simp)
      · exact (he.contMDiffOn_symm.comp Φ.symm.contMDiff.contMDiffOn fun y hy => hy).mono
          fun y hy => hy.2
      · exact (hΦ _).1.trans (he.pos_iff p hp.1)
      · exact (hΦ _).2.trans (he.eq_zero_iff p hp.1)
      · rw [show ⇑(e.trans Φ.toHomeomorph.toOpenPartialHomeomorph) = Φ ∘ e from rfl, image_comp,
          heq]
        ext y
        refine ⟨?_, fun ⟨h1, h2⟩ => ⟨Φ.symm y, ⟨h1, ?_⟩, Φ.apply_symm_apply y⟩⟩
        · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
          exact ⟨by simpa using h1, not_lt.1 fun hlt => h2.not_gt ((hΦ x).1.1 hlt)⟩
        · exact not_lt.1 fun hlt => h2.not_gt ((hpos y).2 hlt)
    discsRetreat := fun i => by
      have h1 : {y | 0 ≤ h' y} = Φ.symm.toHomeomorph ⁻¹' {x | 0 ≤ h x} := Set.ext hnn
      have h2 : {y | 0 ≤ h' y ∧ 0 ≤ S.core i (Φ.symm y)} =
          Φ.symm.toHomeomorph ⁻¹' {x | 0 ≤ h x ∧ 0 ≤ S.core i x} :=
        Set.ext fun y => and_congr_left' (hnn y)
      rw [h1, h2]
      exact (S.discsRetreat i).preimage _
    contMDiff := S.contMDiff.comp Φ.symm.contMDiff
    norm_eq_one := fun y hy => S.norm_eq_one _ ⟨(hnn y).1 hy.1, hy.2⟩
    regular := fun y hy =>
      Chartwise.mfderiv_comp_diffeomorph_symm_ne_zero Φ (hmd him _)
        (S.regular _ ((hsheet y).1 hy))
    transverse_edge := fun y hy hy0 =>
      hswap him y hy0 (S.transverse_edge _ ((hsheet y).1 hy) ((hzero y).1 hy0))
    transverse_core := fun i y hy hk =>
      surjective_comp_symm Φ (hmd ((S.contMDiff_core i).prodMk_space him) _)
        (S.transverse_core i _ ((hsheet y).1 hy) hk)
    transverse_mouth := fun i y hy hy0 hk =>
      hswap ((S.contMDiff_core i).prodMk_space him) y hy0
        (S.transverse_mouth i _ ((hsheet y).1 hy) ((hzero y).1 hy0) hk)
    isDisc := fun y hy => by
      obtain ⟨e⟩ := S.isDisc _ ((hsheet y).1 hy)
      rw [← Φ.apply_symm_apply y, hcomp _ ((hsheet y).1 hy)]
      exact ⟨(Φ.toHomeomorph.image _).symm.trans e⟩
    simplyConnected := fun y hy => by
      rw [hreg] at hy ⊢
      obtain ⟨x, hx, rfl⟩ := hy
      have := S.simplyConnected x hx
      rw [show connectedComponentIn (Φ '' regionsOf h S.core S.disc) (Φ x) =
        Φ.toHomeomorph '' connectedComponentIn (regionsOf h S.core S.disc) x from
        (Φ.toHomeomorph.image_connectedComponentIn hx).symm]
      exact (Φ.toHomeomorph.image _).symm.toHomotopyEquiv.simplyConnectedSpace
    isPreconnected_collar := fun i => by
      have : {y | 0 < h' y ∧ S.core i (Φ.symm y) = 0 ∧ S.disc (Φ.symm y) ≠ 1} =
          Φ '' {x | 0 < h x ∧ S.core i x = 0 ∧ S.disc x ≠ 1} := by
        ext y
        exact ⟨fun hy => ⟨_, ⟨(hpos y).1 hy.1, hy.2⟩, Φ.apply_symm_apply y⟩,
          by rintro ⟨x, hx, rfl⟩; exact ⟨(hΦ x).1.2 hx.1, by simpa using hx.2⟩⟩
      rw [this]
      exact (S.isPreconnected_collar i).image _ Φ.continuous.continuousOn
    isPreconnected_bottom := fun y hy => by
      rw [← Φ.apply_symm_apply y, hcomp _ ((hsheet y).1 hy)]
      have hk : {z | ∃ i, S.core i (Φ.symm z) = 0} = Φ '' {x | ∃ i, S.core i x = 0} := by
        ext z
        exact ⟨fun hz => ⟨_, hz, Φ.apply_symm_apply z⟩, by rintro ⟨x, hx, rfl⟩; simpa using hx⟩
      rw [hk, ← image_inter (f := Φ) Φ.injective]
      exact (S.isPreconnected_bottom _ ((hsheet y).1 hy)).image _ Φ.continuous.continuousOn
    essential := fun y hy hfree => by
      have hx := (hsheet y).1 hy
      rw [← Φ.apply_symm_apply y, hcomp _ hx] at hfree ⊢
      obtain ⟨⟨f, hf⟩, hno⟩ := S.essential _ hx fun i => disjoint_left.2 fun x hx' hk =>
        disjoint_left.1 (hfree i) (mem_image_of_mem Φ hx')
          (show S.core i (Φ.symm (Φ x)) = 0 by simpa using hk)
      refine ⟨⟨f.trans (Φ.toHomeomorph.image _), fun z => (hΦ _).2.trans (hf z)⟩, fun hb => hno ?_⟩
      have h₁ := hb.image Φ.symm.toHomeomorph
      have hedge : Φ.symm '' {z | h' z = 0} = {x | h x = 0} := by
        ext x
        exact ⟨by rintro ⟨z, hz, rfl⟩; exact (hzero z).1 hz,
          fun hx => ⟨Φ x, (hΦ x).2.2 hx, Φ.symm_apply_apply x⟩⟩
      rw [show ⇑Φ.symm.toHomeomorph = ⇑Φ.symm from rfl, hedge, image_inter (f := Φ.symm)
        Φ.symm.injective,
        hedge, image_image] at h₁
      simpa using h₁ }

/-- The sheet of a carried scaffold. -/
theorem sheet_map (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {h' : N → ℝ}
    (hh' : Chartwise.IsCompactSide h') (Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N)
    (hΦ : ∀ x, (0 < h' (Φ x) ↔ 0 < h x) ∧ (h' (Φ x) = 0 ↔ h x = 0)) :
    (S.map hh hh' Φ hΦ).sheet = Φ '' S.sheet := by
  ext y
  have hpos : ∀ x, 0 ≤ h' (Φ x) ↔ 0 ≤ h x := fun x => by
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, eq_comm, (hΦ x).1, (hΦ x).2, @eq_comm _ (0 : ℝ)]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨Φ.symm y, ⟨⟨(hpos _).1 (by simpa using h1), h2⟩, h3⟩, Φ.apply_symm_apply y⟩
  · rintro ⟨x, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    exact ⟨⟨(hpos x).2 h1, fun i => show S.core i (Φ.symm (Φ x)) ≤ 0 by simpa using h2 i⟩,
      show S.disc (Φ.symm (Φ x)) = 1 by simpa using h3⟩

end Scaffold

end Canon.Sutured

end
