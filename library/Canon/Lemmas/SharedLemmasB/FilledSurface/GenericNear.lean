/-
Generic paths of structures under two maps of fields that are inverse to each other.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Deformation
import Canon.Lemmas.FloerAnalysis.Stab.PushPath
import Canon.Lemmas.Sutured.GenericPaths

/-!
# Generic paths near a field

A property holds for a generic path of a set, near a field, when for some neighbourhood of the
field it holds on a dense countable intersection of open sets of the paths with members there.  Two
maps of fields, continuous and inverse to each other on the members of the paths of two sets, carry
one such property to the other.

## Main definitions and results

* `SharedLemmasB.IsGenericNear A F Q`: the property `Q` holds for a generic path of `A` near `F`.
* `SharedLemmasB.IsGenericNear.transfer`: the transfer.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis

noncomputable section

namespace SharedLemmasB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X X' : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [TopologicalSpace X'] [ChartedSpace E X']

/-- The property `Q` holds for a generic path of the set `A` near the field `F`: for some
neighbourhood of `F` it holds on a dense countable intersection of open sets of the paths of `A`
with members there. -/
def IsGenericNear (A : Set (EndomorphismPath 𝓘(ℝ, E) X)) (F : EndomorphismField 𝓘(ℝ, E) X)
    (Q : EndomorphismPath 𝓘(ℝ, E) X → Prop) : Prop :=
  ∃ U : Set (EndomorphismField 𝓘(ℝ, E) X), IsOpen U ∧ F ∈ U ∧
    ∃ G : Set {J // J ∈ A ∧ ∀ s ∈ Icc (0 : ℝ) 1, J s ∈ U}, IsGδ G ∧ Dense G ∧ ∀ J ∈ G, Q J.1

/-- A property that follows from a generic one is generic. -/
theorem IsGenericNear.mono {A : Set (EndomorphismPath 𝓘(ℝ, E) X)}
    {F : EndomorphismField 𝓘(ℝ, E) X} {P Q : EndomorphismPath 𝓘(ℝ, E) X → Prop}
    (h : IsGenericNear A F P) (hPQ : ∀ J ∈ A, P J → Q J) : IsGenericNear A F Q :=
  let ⟨U, hU, hF, G, hG, hd, hP⟩ := h
  ⟨U, hU, hF, G, hG, hd, fun J hJ => hPQ _ J.2.1 (hP J hJ)⟩

/-- A map of fields applied to the members of a path. -/
def mapFields (f : EndomorphismField 𝓘(ℝ, E) X → EndomorphismField 𝓘(ℝ, E) X')
    (J : EndomorphismPath 𝓘(ℝ, E) X) : EndomorphismPath 𝓘(ℝ, E) X' :=
  fun s => f (J s)

variable {A : Set (EndomorphismPath 𝓘(ℝ, E) X)}
  {A' : Set (EndomorphismPath 𝓘(ℝ, E) X')}
  {f : EndomorphismField 𝓘(ℝ, E) X → EndomorphismField 𝓘(ℝ, E) X'}
  {k : EndomorphismField 𝓘(ℝ, E) X' → EndomorphismField 𝓘(ℝ, E) X}

/-- **Transfer of generic properties.**  Let `f` and `k` carry the paths of `A` and of `A'` to each
other, continuously, and be inverse to each other on their members with `0 ≤ s ≤ 1`.  If `Q` holds
for a generic path of `A'` near `f F`, then for a generic path of `A` near `F` it holds for all
paths of `A'` that agree with the carried one for `0 ≤ s ≤ 1`. -/
theorem IsGenericNear.transfer {F : EndomorphismField 𝓘(ℝ, E) X}
    {Q : EndomorphismPath 𝓘(ℝ, E) X' → Prop} (hQ : IsGenericNear A' (f F) Q)
    (hf : MapsTo (mapFields f) A A') (hk : MapsTo (mapFields k) A' A)
    (hfc : ContinuousOn (mapFields f) A) (hkc : ContinuousOn (mapFields k) A')
    (hkf : ∀ J ∈ A, ∀ s ∈ Icc (0 : ℝ) 1, k (f (J s)) = J s)
    (hfk : ∀ J ∈ A', ∀ s ∈ Icc (0 : ℝ) 1, f (k (J s)) = J s)
    (hA : ∀ J ∈ A, ∀ s ∈ Icc (0 : ℝ) 1, constantPath (J s) ∈ A) (hF : constantPath F ∈ A) :
    IsGenericNear A F fun J => ∀ J' ∈ A', EqOn J' (mapFields f J) (Icc 0 1) → Q J' := by
  obtain ⟨U', hU', hF', G, hG, hGd, hQ⟩ := hQ
  have hfield : ContinuousOn f (constantPath ⁻¹' A) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_induced_rng.2 ?_
    have hc : Continuous
        (constantPath : EndomorphismField 𝓘(ℝ, E) X → EndomorphismPath 𝓘(ℝ, E) X) :=
      continuous_induced_dom
    exact hfc.comp_continuous (hc.comp continuous_subtype_val) fun F => F.2
  obtain ⟨U, hU, hUeq⟩ := continuousOn_iff'.1 hfield U' hU'
  have hmem : ∀ J ∈ A, ∀ s ∈ Icc (0 : ℝ) 1, (J s ∈ U ↔ f (J s) ∈ U') := fun J hJ s hs =>
    ⟨fun h => (hUeq.ge ⟨h, hA J hJ s hs⟩).1, fun h => (hUeq.le ⟨h, hA J hJ s hs⟩).1⟩
  let f' : {J // J ∈ A ∧ ∀ s ∈ Icc (0 : ℝ) 1, J s ∈ U} →
      {J // J ∈ A' ∧ ∀ s ∈ Icc (0 : ℝ) 1, J s ∈ U'} := fun J =>
    ⟨mapFields f J.1, hf J.2.1, fun s hs => (hmem _ J.2.1 s hs).1 (J.2.2 s hs)⟩
  let k' : {J // J ∈ A' ∧ ∀ s ∈ Icc (0 : ℝ) 1, J s ∈ U'} →
      {J // J ∈ A ∧ ∀ s ∈ Icc (0 : ℝ) 1, J s ∈ U} := fun J =>
    ⟨mapFields k J.1, hk J.2.1, fun s hs => (hmem _ (hk J.2.1) s hs).2 (by
      rw [mapFields, hfk _ J.2.1 s hs]
      exact J.2.2 s hs)⟩
  have hf' : Continuous f' := continuous_induced_rng.2
    (hfc.comp_continuous continuous_subtype_val fun J => J.2.1)
  have hk' : Continuous k' := continuous_induced_rng.2
    (hkc.comp_continuous continuous_subtype_val fun J => J.2.1)
  have hins : ∀ J J' : {J // J ∈ A' ∧ ∀ s ∈ Icc (0 : ℝ) 1, J s ∈ U'},
      EqOn J.1 J'.1 (Icc 0 1) → Inseparable J J' := fun J J' h =>
    (subtype_inseparable_iff J J').2 (nhds_eq_of_eqOn_Icc (A := J.1) (B := J'.1) h)
  refine ⟨U, hU, (hmem _ hF 0 (by simp)).2 hF', f' ⁻¹' G, hG.preimage hf',
    Stab.dense_preimage_of_inverse (f := f') hk' (fun J => hins _ _ (hfk _ J.2.1))
      (fun J => (subtype_inseparable_iff _ _).2 (nhds_eq_of_eqOn_Icc (hkf _ J.2.1))) hG hGd,
    fun J hJ J' hJ' he => ?_⟩
  refine hQ ⟨J', hJ', fun s hs => he hs ▸ (f' J).2.2 s hs⟩ ?_
  obtain ⟨T, hT, -, rfl⟩ := hG
  exact fun t ht => ((hins _ _ he).mem_open_iff (hT t ht)).2 (hJ t ht)

end SharedLemmasB
