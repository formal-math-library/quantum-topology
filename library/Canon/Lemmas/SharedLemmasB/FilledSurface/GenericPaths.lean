/-
Generic nearly symmetric paths on a Riemann surface and on a larger one that it lies in.
-/
import Canon.Lemmas.SharedLemmasB.FilledSurface.Basic

/-!
# Generic paths on a filled surface

For data on a Riemann surface and on a larger one that fill each other, a property holds for a
generic nearly symmetric path near the complex structure on the larger surface exactly when it holds
for the path carried from a generic one of the smaller surface.

## Main results

* `SharedLemmasB.IsFilling.isGenericNear_iff`: the equivalence.
* `SharedLemmasB.exists_model_iff`: generic paths near the complex structure of given data.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis SymmetricProductSpace

noncomputable section

namespace SharedLemmasB

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d d' : ℕ}
  {e : OpenPartialHomeomorph S S'} {G : SymmetricProductSpace S d → SymmetricProductSpace S' d'}
  {V : Set (SymmetricProductSpace S d)} {V' : Set (SymmetricProductSpace S' d')}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S' => TangentSpace 𝓘(ℝ, ℂ) p}

omit [Nonempty S'] in
/-- On both surfaces the tuples have the same number of points. -/
theorem IsFilling.size_eq (h : IsFilling e G V V' g g') : d = d' := by
  have hc := congrArg Multiset.card
    (h.points_map (SymmetricProductSpace.mk fun _ => Classical.arbitrary S))
  rw [card_points, Multiset.card_map, card_points] at hc
  exact hc.symm

/-- The members of a nearly symmetric path are nearly symmetric. -/
theorem isNearlySymmetricPathFor_constantPath
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (constantPath (J s)) :=
  ⟨⟨fun _ _ => hJ.1.1 s hs, hJ.1.2.comp (contMDiff_const.prodMk contMDiff_snd).contMDiffOn
    fun _ _ => ⟨hs, mem_univ _⟩⟩, fun _ _ => hJ.2.1 s hs, fun _ _ => hJ.2.2 s hs⟩

/-- **A property of a generic path on the larger surface** is, on the smaller one, that of the paths
carried from a generic path. -/
theorem IsFilling.isGenericNear_iff (h : IsFilling e G V V' g g') (hV' : IsOpen V')
    (hI : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g
      (constantPath (complexStructure (d := d) (SymmetricProductSpace S d))))
    {Q : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d') → Prop} :
    IsGenericNear {J | IsNearlySymmetricPathFor SymmetricProductSpace.mk V' g' J}
        (complexStructure _) Q ↔
      IsGenericNear {J | IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J}
        (complexStructure _) fun J => ∀ J',
          IsNearlySymmetricPathFor SymmetricProductSpace.mk V' g' J' →
            CarriesPath G J J' → Q J' := by
  obtain rfl := h.size_eq
  obtain rfl : G = Stab.mapPoints d e := funext fun x => SymmetricProductSpace.ext (h.points_map x)
  set A : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :=
    {J | IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J}
  set A' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)) :=
    {J | IsNearlySymmetricPathFor SymmetricProductSpace.mk V' g' J}
  have hf : MapsTo (mapFields (pushField e)) A A' := fun J hJ =>
    h.isNearlySymmetricPathFor_push hV' hJ
  have hk : MapsTo (mapFields (pushField e.symm)) A' A := fun J hJ =>
    h.isNearlySymmetricPathFor_pull hJ
  have hfk : ∀ J ∈ A', ∀ s ∈ Icc (0 : ℝ) 1, pushField e (pushField e.symm (J s)) = J s :=
    fun J hJ s hs => (h.eqOn_of_carriesPath hJ (h.carriesPath_pull J) hs).symm
  have hkf : ∀ J ∈ A, ∀ s ∈ Icc (0 : ℝ) 1, pushField e.symm (pushField e (J s)) = J s :=
    fun J _ s _ => h.pushField_symm_pushField (J s)
  constructor <;> intro hQ
  · rw [← h.pushField_complexStructure] at hQ
    exact (hQ.transfer hf hk (h.continuousOn_push hV') h.continuousOn_pull hkf hfk
      (fun J hJ s hs => isNearlySymmetricPathFor_constantPath hJ hs) hI).mono
        fun J _ hQ J' hJ' hc => hQ J' hJ' (h.eqOn_of_carriesPath hJ' hc)
  · have hI' : constantPath (complexStructure (d := d) (SymmetricProductSpace S' d)) ∈ A' :=
      h.pushField_complexStructure ▸ hf hI
    rw [← h.pushField_symm_pushField (complexStructure _), h.pushField_complexStructure] at hQ
    exact (hQ.transfer hk hf h.continuousOn_pull (h.continuousOn_push hV') hfk hkf
      (fun J hJ s hs => isNearlySymmetricPathFor_constantPath hJ hs) hI').mono fun J hJ hQ =>
        hQ _ (hk hJ) (fun _ _ => rfl) J hJ (h.carriesPath_pull J)

/-- **Every nearly symmetric path is carried to one**, and two that are carried to the same path
agree for `0 ≤ s ≤ 1`. -/
theorem IsFilling.exists_carriesPath (h : IsFilling e G V V' g g') (hV' : IsOpen V')
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J) :
    ∃ J', IsNearlySymmetricPathFor SymmetricProductSpace.mk V' g' J' ∧ CarriesPath G J J' ∧
      ∀ J₁, CarriesPath G J₁ J' → EqOn J₁ J (Icc 0 1) := by
  obtain rfl := h.size_eq
  obtain rfl : G = Stab.mapPoints d e := funext fun x => SymmetricProductSpace.ext (h.points_map x)
  refine ⟨_, h.isNearlySymmetricPathFor_push hV' hJ, h.carriesPath_push J, fun J₁ hJ₁ s hs =>
    funext fun x => ContinuousLinearMap.ext fun v => ?_⟩
  exact (Stab.bijective_mfderiv_mapPoints h.contMDiffOn_omega.1 h.contMDiffOn_omega.2
    (h.mem_source x)).1 ((hJ₁ s hs x v).trans (h.carriesPath_push J s hs x v).symm)

/-- The generic paths near the complex structure for given data are those of the set of all nearly
symmetric paths. -/
theorem exists_model_iff {a b : Fin d → Set S} {B : Set S} (h : ∃ J, IsNearlySymmetric a b B V g J)
    {Q : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) → Prop} :
    (∃ U : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)),
      IsOpen U ∧ complexStructure _ ∈ U ∧ HoldsForGenericPath.model SymmetricProductSpace.mk V g
        ({F | IsNearlySymmetric a b B V g F} ∩ U) Q) ↔
      IsGenericNear {J | IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J}
        (complexStructure _) Q := by
  refine exists_congr fun U => and_congr_right fun _ => and_congr_right fun _ => ?_
  have hset : nearlySymmetricPaths SymmetricProductSpace.mk V g
      ({F | IsNearlySymmetric a b B V g F} ∩ U) =
      {J | IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J ∧
        ∀ s ∈ Icc (0 : ℝ) 1, J s ∈ U} := Set.ext fun J =>
    ⟨fun hJ => ⟨hJ.1, fun s hs => (hJ.2 s hs).2⟩, fun hJ => ⟨hJ.1, fun s hs =>
      ⟨((HoldsForGenericPath.nearlySymmetricPaths_eq_setOf h).ge hJ.1).2 s hs, hJ.2 s hs⟩⟩⟩
  unfold HoldsForGenericPath.model
  rw [hset]
  rfl

end SharedLemmasB
