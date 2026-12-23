/-
A banded loop in the plane coloured one is the loop value times the empty link.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Skein.ChartCircle
import Canon.Lemmas.Skein.StripGraph.StateUnique
import Canon.Lemmas.Skein.StripGraphExamples
import Canon.Lemmas.TemperleyLieb.JonesWenzl
import Canon.Lemmas.Topology.SuperlevelComponent

/-!
# The value of a loop coloured one

A banded graph in an open subset of a surface is one in the surface, with the same states.  So the
round loop of the annulus is a banded loop in the plane; coloured one its state is a circle, which
bounds a disc, and its skein element is `-(A² + A⁻²)` times the empty link.

## Main results

* `Skein.StripGraph.mapOpens`: a banded graph of an open subset, in the surface.
* `Skein.StripGraph.IsState.mapOpens`: a state stays one.
* `Skein.StripGraphExamples.isColouredSkein_planeRing_iff`: the loop coloured one in the plane.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace

noncomputable section

namespace Skein.StripGraph

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {U : Opens F} {nV nE : ℕ}

/-- A banded graph in an open subset of a surface, in the surface. -/
def mapOpens (G : StripGraph U nV nE) : StripGraph F nV nE where
  ends := G.ends
  disc v := Subtype.val '' G.disc v
  strip e := Subtype.val ∘ G.strip e
  valence_le := G.valence_le
  disc_homeomorph v := by
    obtain ⟨e⟩ := G.disc_homeomorph v
    exact ⟨(Topology.IsEmbedding.subtypeVal.homeomorphImage _).symm.trans e⟩
  disjoint_disc v w h := (G.disjoint_disc v w h).image Subtype.val_injective.injOn
    (subset_univ _) (subset_univ _)
  contMDiffOn_strip e := contMDiff_subtype_val.comp_contMDiffOn (G.contMDiffOn_strip e)
  mfderivWithin_strip_injective e q hq := by
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q :=
      ((uniqueDiffOn_Icc one_pos).prod (uniqueDiffOn_Icc (by norm_num)) q hq).uniqueMDiffWithinAt
    rw [mfderiv_comp_mfderivWithin q
      ((Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 2) (n := ∞) U
          (G.strip e q)).mdifferentiableAt (by simp))
      ((G.contMDiffOn_strip e q hq).mdifferentiableWithinAt (by simp)) hu]
    exact ((Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 2) (n := ∞) U
        (G.strip e q)).mfderivToContinuousLinearEquiv
      (by simp)).injective.comp (G.mfderivWithin_strip_injective e q hq)
  strip_injective e e' q hq q' hq' h :=
    G.strip_injective e e' q hq q' hq' (Subtype.val_injective h)
  strip_inter_disc e v := by
    rw [image_comp, ← image_inter Subtype.val_injective, G.strip_inter_disc e v]
    ext x
    constructor
    · rintro ⟨_, ⟨b, hb, s, hs, rfl⟩, rfl⟩
      exact ⟨b, hb, s, hs, rfl⟩
    · rintro ⟨b, hb, s, hs, rfl⟩
      exact ⟨_, ⟨b, hb, s, hs, rfl⟩, rfl⟩

/-- A state of a banded graph in an open subset is a state in the surface. -/
theorem IsState.mapOpens {G : StripGraph U nV nE} {colour : Fin nE → ℕ}
    {D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)} {C : Set U}
    (hC : G.IsState colour D C) : G.mapOpens.IsState colour D (Subtype.val '' C) := by
  have hv := Subtype.val_injective (p := fun x : F => x ∈ U)
  have hd : ∀ e, range (G.mapOpens.diagramPoint colour e) =
      Subtype.val '' range (G.diagramPoint colour e) := fun e => by
    rw [← range_comp]
    refine congrArg range (funext fun c => ?_)
    cases c <;> rfl
  have hp : ∀ v, G.mapOpens.vertexPoints colour v = Subtype.val '' G.vertexPoints colour v :=
    fun v => by
      ext x
      constructor
      · rintro ⟨h, hh, k, rfl⟩
        exact ⟨_, ⟨h, hh, k, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨h, hh, k, rfl⟩, rfl⟩
        exact ⟨h, hh, k, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := hC
  refine ⟨?_, fun e b => ?_, fun e x hx => ?_, fun v x hx => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rcases h1 hx with h | h
    · obtain ⟨v, hv'⟩ := mem_iUnion.1 h
      exact Or.inl (mem_iUnion.2 ⟨v, x, hv', rfl⟩)
    · obtain ⟨e, q, hq, rfl⟩ := mem_iUnion.1 h
      exact Or.inr (mem_iUnion.2 ⟨e, q, hq, rfl⟩)
  · show Subtype.val '' C ∩ (fun s => (G.strip e (if b then 1 else 0, s) : F)) '' Icc (-1) 1 = _
    rw [← image_image Subtype.val (fun s => G.strip e (if b then 1 else 0, s)), ← image_inter hv,
      h2 e b, ← range_comp]
    rfl
  · change x ∈ Subtype.val '' C ∩ (Subtype.val ∘ G.strip e) '' _ at hx
    rw [image_comp, ← image_inter hv] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨a, ha⟩ := h3 e y hy
    refine ⟨a, ?_⟩
    show connectedComponentIn (Subtype.val '' C ∩ (Subtype.val ∘ G.strip e) '' _) _ ∩ _ = _
    rw [image_comp, ← image_inter hv,
      ← Topology.IsEmbedding.subtypeVal.image_connectedComponentIn_eq, hd,
      ← image_inter hv, ha, image_pair]
    cases a <;> cases (D e).1 _ <;> rfl
  · change x ∈ Subtype.val '' C ∩ Subtype.val '' G.disc v at hx
    rw [← image_inter hv] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨h, hh, h', hh', hne, k, k', hk⟩ := h4 v y hy
    refine ⟨h, hh, h', hh', hne, k, k', ?_⟩
    show connectedComponentIn (Subtype.val '' C ∩ Subtype.val '' G.disc v) _ ∩ _ = _
    rw [← image_inter hv,
      ← Topology.IsEmbedding.subtypeVal.image_connectedComponentIn_eq, hp,
      ← image_inter hv, hk, image_pair]
    rfl

end Skein.StripGraph

namespace Skein.StripGraphExamples

open Skein.StripGraph

/-- The round loop as a banded graph in the plane. -/
def planeRing : StripGraph (EuclideanSpace ℝ (Fin 2)) 1 1 := ring.mapOpens

/-- The core circle is the state of the loop coloured one in the plane. -/
theorem isState_planeRing (D : Fin 1 → TemperleyLiebB.Diagram 1 1) :
    planeRing.IsState (fun _ => 1) D
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 2) := by
  have : Subsingleton (TemperleyLiebB.Diagram 1 1) :=
    Fintype.card_le_one_iff_subsingleton.1 (by decide)
  have hsphere : Subtype.val '' RingGraph.core =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
    ext x
    simp only [mem_image, mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, show 1 < ‖x‖ ∧ ‖x‖ < 3 by rw [hx]; norm_num⟩, hx, rfl⟩
  rw [← hsphere, Subsingleton.elim D fun _ => TemperleyLiebB.Diagram.id 1]
  exact isState_ring_core.mapOpens

/-- **The loop value.**  The loop coloured one in the plane has exactly one element, `-A² - A⁻²`
times the empty link. -/
theorem isColouredSkein_planeRing_iff (o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)))
    (A : ℂˣ) (x : SkeinModule (thickenedOrientation o) ℂ A) :
    planeRing.IsColouredSkein o A (fun _ => 1) x ↔
      x = (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) • (1 :
          SkeinModule (thickenedOrientation o) ℂ A) := by
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y => (4 / 3 : ℝ) • y
  have hψ : ContMDiff (𝓡 2) (𝓡 2) ∞ ψ := (contDiff_const_smul _).contMDiff
  have hbij : ∀ y, Function.Bijective (mfderiv (𝓡 2) (𝓡 2) ψ y) := fun y => by
    have hd : ⇑(fderiv ℝ ψ y) = fun a => (4 / 3 : ℝ) • a := by
      rw [show fderiv ℝ ψ y = (4 / 3 : ℝ) • ContinuousLinearMap.id ℝ _ from
        ((hasFDerivAt_id y).const_smul (4 / 3 : ℝ)).fderiv]
      rfl
    have hb : Function.Bijective fun a : EuclideanSpace ℝ (Fin 2) => (4 / 3 : ℝ) • a :=
      ⟨smul_right_injective _ (by norm_num), fun a => ⟨(3 / 4 : ℝ) • a, by simp [smul_smul]⟩⟩
    rw [mfderiv_eq_fderiv]
    exact hd ▸ hb
  have hinj : InjOn ψ {y | ∀ k, |y k| ≤ 3} :=
    (smul_right_injective _ (by norm_num : (4 / 3 : ℝ) ≠ 0)).injOn
  have him : ψ '' Metric.sphere 0 (3 / 2) = Metric.sphere 0 2 := by
    ext y
    simp only [mem_image, mem_sphere_zero_iff_norm, ψ]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [norm_smul, hz]; norm_num
    · intro hy
      exact ⟨(3 / 4 : ℝ) • y, by rw [norm_smul, hy]; norm_num, by simp [smul_smul]⟩
  obtain ⟨m, β, hβ, hset⟩ := SkeinModule.exists_isBandFamily_circle_chart hψ hbij hinj
  rw [him] at hset
  let L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    FramedLink.ofSet _ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 2 ×ˢ Icc (-1) 1)
  have hL : (L : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) =
      Metric.sphere 0 2 ×ˢ Icc (-1) 1 := FramedLink.coe_ofSet ⟨m, β, hβ, hset⟩
  have hval : SkeinModule.mk (thickenedOrientation o) ℂ A L =
      (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) • (1 : SkeinModule (thickenedOrientation o) ℂ A) := by
    have h := SkeinModule.mk_ofSet_circle_chart (thickenedOrientation o) ℂ A hψ hbij hinj
    rw [him] at h
    refine h.trans ?_
    rw [← neg_smul]
    exact congrArg₂ _ (by ring) rfl
  have hkey : ∀ L' : (∀ _ : Fin 1, TemperleyLiebB.Diagram 1 1) →
      FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2) × ℝ),
      (∀ D, ∃ C, planeRing.IsState (fun _ => 1) D C ∧
        (L' D : Set (EuclideanSpace ℝ (Fin 2) × ℝ)) = C ×ˢ Icc (-1) 1) →
      (∑ D, (∏ e, (TemperleyLiebB.TL.basis ℂ (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) 1).repr
          (TemperleyLiebB.jonesWenzl ℂ _ 1) (D e)) •
        SkeinModule.mk (thickenedOrientation o) ℂ A (L' D)) =
      (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) • (1 : SkeinModule (thickenedOrientation o) ℂ A) := by
    intro L' hL'
    have : Subsingleton (TemperleyLiebB.Diagram 1 1) :=
      Fintype.card_le_one_iff_subsingleton.1 (by decide)
    obtain ⟨C, hC, hCL⟩ := hL' fun _ => TemperleyLiebB.Diagram.id 1
    rw [Fintype.sum_subsingleton _ (fun _ => TemperleyLiebB.Diagram.id 1),
      Finset.prod_eq_one fun e _ => ?_, one_smul,
      mk_eq_of_isState o ℂ A hC (isState_planeRing _) hCL hL, hval]
    rw [TemperleyLiebB.jonesWenzl_one, ← TemperleyLiebB.TL.basis_id, Module.Basis.repr_self,
      Finsupp.single_eq_same]
  constructor
  · rintro ⟨L', hL', rfl⟩
    exact hkey L' hL'
  · rintro rfl
    exact ⟨fun _ => L, fun D => ⟨_, isState_planeRing D, hL⟩,
      (hkey _ fun D => ⟨_, isState_planeRing D, hL⟩).symm⟩

end Skein.StripGraphExamples

end
