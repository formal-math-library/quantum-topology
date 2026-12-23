/-
Coherent systems of orientations on a Riemann surface and on a larger one that it lies in.
-/
import Canon.Lemmas.SharedLemmasB.FilledSurface.GenericPaths
import Canon.Lemmas.FloerApplications.Signs.PathCongr
import Canon.Lemmas.FloerApplications.Sutured.EmbeddingPullback
import Canon.Lemmas.FloerAnalysis.Stab.DiscAvoidance
import Canon.Lemmas.HeegaardFloer.Conjugation.SymmetricProduct

/-!
# Systems of orientations on a filled surface

For data on a Riemann surface and on a larger one that fill each other, with tori that correspond,
the coherent systems of orientations of the larger surface restrict to the smaller one.  A disc has
the sign of its image, and two systems that agree on the classes with multiplicity zero at a point
outside the smaller surface restrict to systems that agree on all classes.

## Main results

* `SharedLemmasB.IsFilling.exists_restriction`: the restriction.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis SymmetricProductSpace FarFloer.Sutured

noncomputable section

namespace SharedLemmasB.IsFilling

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d d' : ℕ}
  {e : OpenPartialHomeomorph S S'} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S' => TangentSpace 𝓘(ℝ, ℂ) p}
  {a b : Fin d → Set S} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}

section Tuples

variable {V' : Set (SymmetricProductSpace S' d)} {a' b' : Fin d → Set S'}
  (h : IsFilling e (Stab.mapPoints d e) V V' g g')

/-- The diffeomorphism of the tuples of points onto the open set of their images. -/
abbrev diffeo :=
  targetDiffeo (Stab.mapPoints d e) (eq_univ_of_forall h.mem_source) h.mapPoints_smooth.1
    h.mapPoints_smooth.2.1

include h in
/-- A path and the carried one on the open set of the images. -/
theorem intertwines_push (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :
    ModuliTransport.Intertwines h.diffeo J (restrictPath _ (mapFields (pushField e) J)) :=
  intertwines_targetDiffeo _ _ _ _
    (FarFloer.Transfer.intertwinesOn_pushPath h.mdifferentiable_mapPoints _)

include h in
/-- The tori on the open set of the images. -/
theorem image_torus (ha : Stab.mapPoints d e '' torus a = torus a') :
    h.diffeo '' torus a = Subtype.val ⁻¹' torus a' := by
  ext y
  rw [← ha]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, he⟩
    exact ⟨x, hx, Subtype.ext he⟩

variable (hV' : IsOpen V') (ha : Stab.mapPoints d e '' torus a = torus a')
  (hb : Stab.mapPoints d e '' torus b = torus b')
  (h𝒥 : ∀ J ∈ 𝒥, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J)

/-- The restriction of a system of orientations of the larger surface. -/
def restrictOrientation
    (o : CoherentOrientation {J | IsNearlySymmetricPathFor SymmetricProductSpace.mk V' g' J}
      (torus a') (torus b')) : CoherentOrientation 𝒥 (torus a) (torus b) :=
  embeddingOrientation (h.image_torus ha) (h.image_torus hb) (P := mapFields (pushField e))
    (fun J hJ => h.isNearlySymmetricPathFor_push hV' (h𝒥 J hJ)) ((h.continuousOn_push hV').mono h𝒥)
    (fun J hJ => (h.isNearlySymmetricPathFor_push hV' (h𝒥 J hJ)).1)
    (fun J _ => h.intertwines_push J) o

/-- **Discs have the signs of their images.** -/
theorem diskSign_restrictOrientation
    (o : CoherentOrientation {J | IsNearlySymmetricPathFor SymmetricProductSpace.mk V' g' J}
      (torus a') (torus b'))
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} (hJ : J ∈ 𝒥)
    {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}
    (hJ' : IsNearlySymmetricPathFor SymmetricProductSpace.mk V' g' J')
    (hc : CarriesPath (Stab.mapPoints d e) J J') {x y : ↥(torus a ∩ torus b)}
    {φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y}
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ)
    {x' y' : ↥(torus a' ∩ torus b')}
    {φ' : WhitneyClass (torus a') (torus b') (x' : SymmetricProductSpace S' d) y'}
    {u' : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S' d)}
    (hu' : u' ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J' (torus a') (torus b') x' y' φ')
    (he : ∀ z, u' z = Stab.mapPoints d e (u z)) :
    (h.restrictOrientation hV' ha hb h𝒥 o).diskSign J φ {v | IsTranslate u v} =
      o.diskSign J' φ' {v | IsTranslate u' v} := by
  refine (diskSign_embedding _ _ _ _ _ _ _ hJ hu).trans ?_
  obtain ⟨-, hW, rfl, -⟩ := hu
  obtain ⟨-, hW', rfl, -⟩ := hu'
  obtain rfl : x' = embPoint (h.image_torus ha) (h.image_torus hb) x :=
    Subtype.ext ((hW'.1 ⟨-Complex.I, by simp⟩ rfl).symm.trans
      ((he _).trans (congrArg (Stab.mapPoints d e) (hW.1 ⟨-Complex.I, by simp⟩ rfl))))
  obtain rfl : y' = embPoint (h.image_torus ha) (h.image_torus hb) y :=
    Subtype.ext ((hW'.2.1 ⟨Complex.I, by simp⟩ rfl).symm.trans
      ((he _).trans (congrArg (Stab.mapPoints d e) (hW.2.1 ⟨Complex.I, by simp⟩ rfl))))
  obtain rfl := (ContinuousMap.ext he : u' = embDisk h.diffeo u)
  exact FarFloer.Signs.diskSign_congr_path o (h.eqOn_of_carriesPath hJ' hc)
    hJ' (h.isNearlySymmetricPathFor_push hV' (h𝒥 J hJ)) _

/-- **Agreement restricts.**  Systems that agree on the classes with multiplicity zero at a point
outside the image restrict to systems that agree. -/
theorem sign_restrictOrientation_eq
    {o o' : CoherentOrientation {J | IsNearlySymmetricPathFor SymmetricProductSpace.mk V' g' J}
      (torus a') (torus b')} {z : S'} (hz : z ∉ e.target)
    (hoo : ∀ (x : ↥(torus a' ∩ torus b'))
      (φ : WhitneyClass (torus a') (torus b') (x : SymmetricProductSpace S' d) x) J r b,
      HasClassMultiplicity SymmetricProductSpace.mk a' b' z φ 0 →
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V' g' J → r.IsOver φ →
      b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
        o.sign φ J r b = o'.sign φ J r b)
    {x : ↥(torus a ∩ torus b)}
    {φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) x}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} (hJ : J ∈ 𝒥)
    {r : StripRep d (SymmetricProductSpace S d)} {c : StripBorder d} (hr : r.IsOver φ)
    (hc : c.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    (h.restrictOrientation hV' ha hb h𝒥 o).sign φ J r c =
      (h.restrictOrientation hV' ha hb h𝒥 o').sign φ J r c := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep φ
  refine hoo _ _ _ _ _ (Stab.hasClassMultiplicity_zero_of_notMem_points _ fun w hw => hz ?_)
    (h.isNearlySymmetricPathFor_push hV' (h𝒥 J hJ)) (isOver_inclRep (isOver_pushRep _ _ rfl rfl hr))
    ?_
  · obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 hw
    exact e.map_source (h.source_eq ▸ mem_univ p)
  · rw [operator_inclRep, operator_pushRep (h.intertwines_push J)]
    exact hc

end Tuples

variable {G : SymmetricProductSpace S d → SymmetricProductSpace S' d'}
  {V' : Set (SymmetricProductSpace S' d')} {a' b' : Fin d' → Set S'}

/-- **Restriction of systems of orientations.**  The systems of the larger surface restrict to the
smaller one: discs have the signs of their images, and two systems that agree on the classes from a
tuple to itself with multiplicity zero at a point outside the image restrict to systems that agree
on all classes from a tuple to itself. -/
theorem exists_restriction (h : IsFilling e G V V' g g') (hV' : IsOpen V')
    (ha : G '' torus a = torus a') (hb : G '' torus b = torus b')
    (h𝒥 : ∀ J ∈ 𝒥, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J)
    {z : S'} (hz : z ∉ e.target) :
    ∃ res : CoherentOrientation {J | IsNearlySymmetricPathFor SymmetricProductSpace.mk V' g' J}
        (torus a') (torus b') → CoherentOrientation 𝒥 (torus a) (torus b),
      (∀ o, ∀ J ∈ 𝒥, ∀ J', IsNearlySymmetricPathFor SymmetricProductSpace.mk V' g' J' →
        CarriesPath G J J' → ∀ (x y : ↥(torus a ∩ torus b)) (x' y' : ↥(torus a' ∩ torus b'))
          (φ : WhitneyClass (torus a) (torus b) x.1 y.1)
          (φ' : WhitneyClass (torus a') (torus b') x'.1 y'.1),
          ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J _ _ _ _ φ,
          ∀ u' ∈ moduliSpace 𝓘(ℝ, Fin d' → ℂ) J' _ _ _ _ φ', (∀ w, u' w = G (u w)) →
            (res o).diskSign J φ {v | IsTranslate u v} =
              o.diskSign J' φ' {v | IsTranslate u' v}) ∧
      ∀ o o', (∀ (x : ↥(torus a' ∩ torus b')) (φ : WhitneyClass (torus a') (torus b') x.1 x.1)
          J r c, HasClassMultiplicity SymmetricProductSpace.mk a' b' z φ 0 →
          IsNearlySymmetricPathFor SymmetricProductSpace.mk V' g' J → r.IsOver φ →
          c.IsFraming (r.operator J) (stripSections d') (stripTargets d') (stripForms d') →
            o.sign φ J r c = o'.sign φ J r c) →
        ∀ (x : ↥(torus a ∩ torus b)) (φ : WhitneyClass (torus a) (torus b) x.1 x.1) J r c,
          J ∈ 𝒥 → r.IsOver φ →
          c.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
            (res o).sign φ J r c = (res o').sign φ J r c := by
  obtain rfl := h.size_eq
  obtain rfl : G = Stab.mapPoints d e := funext fun x => SymmetricProductSpace.ext (h.points_map x)
  exact ⟨h.restrictOrientation hV' ha hb h𝒥, fun o _ hJ _ hJ' hc _ _ _ _ _ _ _ hu _ hu' he =>
      h.diskSign_restrictOrientation hV' ha hb h𝒥 o hJ hJ' hc hu hu' he,
    fun _ _ hoo _ _ _ _ _ hJ hr hc => h.sign_restrictOrientation_eq hV' ha hb h𝒥 hz hoo hJ hr hc⟩

end SharedLemmasB.IsFilling
