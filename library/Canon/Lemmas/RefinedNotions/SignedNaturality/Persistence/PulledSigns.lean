/-
Orientations of triangles and their signs under a diffeomorphism of the target.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Regularity
import Canon.Lemmas.Supplements.TriangleRatio.Ratio
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.PushedFamilies
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.PushedLinearization

/-!
# Signs of triangles under a diffeomorphism

An orientation over the image of a class of triangles is carried back to one over the class.  Where
two orientations agree at the carried representatives, a triangle and its image have the same sign.

## Main results

* `RefinedNotions.SignedNaturality.isClassOrientation_pushRep`: the orientation carried back.
* `RefinedNotions.SignedNaturality.triangleSign_comp`: the signs of triangles.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer HeegaardFloer.ModuliTransport
open FloerAnalysis hiding triangleStrip
open FarFloer.Signs FarFloer.Sutured Supplements.TriangleRatio
open FarFloer.ContactIndependence (IsOverTriangle TriangleOrientation)

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {d : ℕ} {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X'] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] {Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X'}
  {Tα Tβ Tγ : Set X} {Tα' Tβ' Tγ' : Set X'} (hα : Φ '' Tα = Tα') (hβ : Φ '' Tβ = Tβ')
  (hγ : Φ '' Tγ = Tγ')

/-- **An orientation carried back.** -/
theorem isClassOrientation_pushRep {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}
    {𝒦' : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X')}
    {P : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X'}
    (hP : MapsTo P 𝒦 𝒦') (hi : ∀ K z, Intertwines Φ (fun _ => K z) fun _ => P K z)
    (hc : ContinuousOn P 𝒦) {x y v : X} {x' y' v' : X'} (hx : Φ x = x') (hy : Φ y = y')
    (hv : Φ v = v') {ψ : TriangleClass Tα Tβ Tγ x y v}
    {sgn : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X' → StripRep d X' → StripBorder d → ℤ}
    (ho : IsClassOrientation 𝒦' (triangleImage Φ.toHomeomorph hα hβ hγ hx hy hv ψ) sgn) :
    IsClassOrientation 𝒦 ψ fun K r b => sgn (P K) (pushRep Φ r) b :=
  ⟨fun _ _ _ h => ho.eq_one_or_of_framing _ _ _ (isFramingOver_pushRep hP hi hα hβ hγ hx hy hv h),
    fun _ _ _ _ _ _ _ h => ho.eq_mul _ _ _ _ _ _ _ (detLineSign_pushRep hP hi hα hβ hγ hx hy hv
      hc h)⟩

variable {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X'}
  (h : ∀ z, Intertwines Φ (fun _ => K z) fun _ => K' z)
include h

/-- **The image of a holomorphic triangle** is one of the image class. -/
theorem comp_mem_triangleModuli {x y v : X} {x' y' v' : X'} (hx : Φ x = x') (hy : Φ y = y')
    (hv : Φ v = v') {ψ : TriangleClass Tα Tβ Tγ x y v} {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ) :
    (Φ.toHomeomorph : C(X, X')).comp u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K'
      (triangleImage Φ.toHomeomorph hα hβ hγ hx hy hv ψ) := by
  obtain ⟨hW, rfl, hsm, heq⟩ := hu
  exact ⟨isWhitneyTriangle_comp _ (mapsTo_iff_image_subset.2 hα.le)
    (mapsTo_iff_image_subset.2 hβ.le) (mapsTo_iff_image_subset.2 hγ.le) hx hy hv hW, rfl,
    FurtherTheory.FloerNaturality.equation_comp (fun z p v => h z 0 p v) hsm heq⟩

/-- **The triangles of a class and of its image** correspond. -/
theorem bijOn_comp_triangleModuli {x y v : X} {x' y' v' : X'} (hx : Φ x = x') (hy : Φ y = y')
    (hv : Φ v = v') (ψ : TriangleClass Tα Tβ Tγ x y v) :
    BijOn (ContinuousMap.comp (Φ.toHomeomorph : C(X, X'))) (triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ)
      (triangleModuli 𝓘(ℝ, Fin d → ℂ) K' (triangleImage Φ.toHomeomorph hα hβ hγ hx hy hv ψ)) := by
  refine ⟨fun u hu => comp_mem_triangleModuli hα hβ hγ h hx hy hv hu, fun u _ u' _ e =>
    ContinuousMap.ext fun z => Φ.injective (DFunLike.congr_fun e z), fun w hw => ?_⟩
  have hback {T : Set X} {T' : Set X'} (hT : Φ '' T = T') : Φ.symm '' T' = T := by
    simp [← hT, image_image]
  have hp {z : X} {z' : X'} (hz : Φ z = z') : Φ.symm z' = z := by simp [← hz]
  have hw' := comp_mem_triangleModuli (hback hα) (hback hβ) (hback hγ) (fun z => (h z).symm)
    (hp hx) (hp hy) (hp hv) hw
  rw [show triangleImage Φ.symm.toHomeomorph (hback hα) (hback hβ) (hback hγ) (hp hx) (hp hy)
    (hp hv) (triangleImage Φ.toHomeomorph hα hβ hγ hx hy hv ψ) = ψ from
      (triangleImage Φ.toHomeomorph hα hβ hγ hx hy hv).symm_apply_apply ψ] at hw'
  exact ⟨_, hw', ContinuousMap.ext fun z => Φ.apply_symm_apply (w z)⟩

section Signs

variable {𝒥₁ 𝒥₂ 𝒥₃ : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {𝒥₁' 𝒥₂' 𝒥₃' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X')}
  {o₁ : CoherentOrientation 𝒥₁ Tα Tβ} {o₂ : CoherentOrientation 𝒥₂ Tβ Tγ}
  {o₃ : CoherentOrientation 𝒥₃ Tα Tγ} {o₁' : CoherentOrientation 𝒥₁' Tα' Tβ'}
  {o₂' : CoherentOrientation 𝒥₂' Tβ' Tγ'} {o₃' : CoherentOrientation 𝒥₃' Tα' Tγ'}
  {J₁ J₂ J₃ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {J₁' J₂' J₃' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)}
  {𝒦' : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X')} {G : Set ↥(Tα ∩ Tβ)} {G' : Set ↥(Tα' ∩ Tβ')}
  (o : TriangleOrientation o₁ o₂ o₃ J₁ J₂ J₃ 𝒦 G)
  (o' : TriangleOrientation o₁' o₂' o₃' J₁' J₂' J₃' 𝒦' G')
  (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (hK' : IsTamedTriangleFamily Tα' Tβ' Tγ' K')
  {x : ↥(Tα ∩ Tβ)} {y : ↥(Tβ ∩ Tγ)} {v : ↥(Tα ∩ Tγ)} {x' : ↥(Tα' ∩ Tβ')} {y' : ↥(Tβ' ∩ Tγ')}
  {v' : ↥(Tα' ∩ Tγ')} (hx : Φ x = x') (hy : Φ y = y') (hv : Φ v = v')
  {ψ : TriangleClass Tα Tβ Tγ (x : X) y v}
include hK hK'

/-- A sign of a triangle is one of its image, where the orientations agree. -/
theorem hasTriangleSign_comp (hm : K' ∈ 𝒦')
    (hs : ∀ r, IsOverTriangle r K ψ → ∀ b : StripBorder d,
      b.IsFraming (FarFloer.ContactIndependence.triangleOperator r K)
        (FarFloer.ContactIndependence.triangleSections d)
        (FarFloer.ContactIndependence.triangleTargets d)
        (FarFloer.ContactIndependence.triangleForms d) →
      o'.sign (triangleImage Φ.toHomeomorph hα hβ hγ hx hy hv ψ) K' (pushRep Φ r) b =
        o.sign ψ K r b) {u : C(closedBall (0 : ℂ) 1, X)} {ε : ℤ} (hu : o.HasTriangleSign K ψ u ε) :
    o'.HasTriangleSign K' (triangleImage Φ.toHomeomorph hα hβ hγ hx hy hv ψ)
      ((Φ.toHomeomorph : C(X, X')).comp u) ε := by
  obtain ⟨-, hu, r, b, hr, hmap, hlin, hm0, hn0, hb, hε⟩ := hu
  refine ⟨hm, comp_mem_triangleModuli hα hβ hγ h hx hy hv hu, pushRep Φ r, b,
    isOverTriangle_pushRep h hα hβ hγ hx hy hv hr, fun p hp => ?_,
    isTriangleLinearization_pushRep h hK hK' hu hr hmap hlin, hm0, hn0,
    (triangleOperator_pushRep h r).symm ▸ hb, (hs r hr b hb).trans hε⟩
  show Φ (r.map p) = _
  rw [hmap p hp, MaslovTransport.diskExtension_comp]
  rfl

/-- **A triangle and its image have the same sign**, where the orientations agree. -/
theorem triangleSign_comp (hm : K ∈ 𝒦) (hm' : K' ∈ 𝒦')
    (hs : ∀ r, IsOverTriangle r K ψ → ∀ b : StripBorder d,
      b.IsFraming (FarFloer.ContactIndependence.triangleOperator r K)
        (FarFloer.ContactIndependence.triangleSections d)
        (FarFloer.ContactIndependence.triangleTargets d)
        (FarFloer.ContactIndependence.triangleForms d) →
      o'.sign (triangleImage Φ.toHomeomorph hα hβ hγ hx hy hv ψ) K' (pushRep Φ r) b =
        o.sign ψ K r b) (u : C(closedBall (0 : ℂ) 1, X)) :
    o'.triangleSign K' (triangleImage Φ.toHomeomorph hα hβ hγ hx hy hv ψ)
      ((Φ.toHomeomorph : C(X, X')).comp u) = o.triangleSign K ψ u := by
  have hback {T : Set X} {T' : Set X'} (hT : Φ '' T = T') : Φ.symm '' T' = T := by
    simp [← hT, image_image]
  have hp {z : X} {z' : X'} (hz : Φ z = z') : Φ.symm z' = z := by simp [← hz]
  have hψ : triangleImage Φ.symm.toHomeomorph (hback hα) (hback hβ) (hback hγ) (hp hx) (hp hy)
      (hp hv) (triangleImage Φ.toHomeomorph hα hβ hγ hx hy hv ψ) = ψ :=
    (triangleImage Φ.toHomeomorph hα hβ hγ hx hy hv).symm_apply_apply ψ
  have hiff : ∀ ε, o'.HasTriangleSign K' (triangleImage Φ.toHomeomorph hα hβ hγ hx hy hv ψ)
      ((Φ.toHomeomorph : C(X, X')).comp u) ε ↔ o.HasTriangleSign K ψ u ε := fun ε => by
    refine ⟨fun hu => ?_, hasTriangleSign_comp hα hβ hγ h o o' hK hK' hx hy hv hm' hs⟩
    have key := hasTriangleSign_comp (hback hα) (hback hβ) (hback hγ) (fun z => (h z).symm) o' o
      hK' hK (hp hx) (hp hy) (hp hv) hm (fun r hr b hb => ?_) hu
    · rw [hψ] at key
      convert key
      exact ContinuousMap.ext fun z => (Φ.symm_apply_apply (u z)).symm
    · rw [hψ]
      have e : pushRep Φ (pushRep Φ.symm r) = r := pushRep_pushRep_symm r
      have hr' : IsOverTriangle (pushRep Φ.symm r) K ψ := hψ ▸ isOverTriangle_pushRep
        (fun z => (h z).symm) (hback hα) (hback hβ) (hback hγ) (hp hx) (hp hy) (hp hv) hr
      have := hs _ hr' b ((triangleOperator_pushRep (fun z => (h z).symm) r).symm ▸ hb)
      rw [e] at this
      exact this.symm
  classical
  exact if_congr (hiff 1) rfl (if_congr (hiff (-1)) rfl rfl)

end Signs

end RefinedNotions.SignedNaturality
