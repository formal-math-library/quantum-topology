/-
What the recognition of curves near a stable curve uses besides the recognition itself.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Normalised.Member
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.OfDeformation
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.Perturbation.Dimension
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.Perturbation.Functions
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.Perturbation.NearlyWithin
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Recognition.Discs
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Deformation
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.Approximation

/-!
# Curves near a stable curve: thresholds and functions

What holds eventually along every sequence approximating a stable curve holds for all curves
nearly within it for a small radius and bound, so a set of classes with all these is a
neighbourhood of its class.  Curves approximating a stable curve carry functions with simple
poles at the images of those of a normalised cover that tend to the cover.

## Main results

* `StableMappingClass.Moduli.exists_threshold`
* `StableMappingClass.Moduli.mem_nhds_mk_of_isNearlyWithin`
* `StableMappingClass.Moduli.CoverDiscs.Normalises.exists_polarFunction_tendsto`
-/

open Set Function Metric Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ} {C : StableNodalCurve g n}
  {z : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ}

/-- **Thresholds**: what holds eventually along every approximating sequence holds for all
curves nearly within for some radius and bound. -/
theorem exists_threshold (hz : IsCoordinateSystem (specialPoint C) z)
    {Q : ∀ D : StableNodalCurve g n, (C.carrier → D.carrier) → Prop}
    (hQ : ∀ (D : ℕ → StableNodalCurve g n) (h : ∀ m, C.carrier → (D m).carrier),
      IsApproximation C z atTop D h → ∀ᶠ m in atTop, Q (D m) (h m)) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∃ ε > 0, ∀ (D : StableNodalCurve g n) (h : C.carrier → D.carrier),
      IsNearlyWithinBy z r ε D h → Q D h := by
  by_contra hc
  push Not at hc
  set r : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 2)
  have hr : ∀ m, r m ∈ Ioo (0 : ℝ) 1 := fun m =>
    ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith [m.cast_nonneg (α := ℝ)]⟩
  choose D h hD hnot using fun m => hc (r m) (hr m) (r m) (hr m).1
  have hlim : Tendsto r atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have H : IsApproximation C z atTop D h :=
    ⟨hz, r, r, tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun m => (hr m).1⟩, hlim,
      Eventually.of_forall hD⟩
  obtain ⟨m, hm⟩ := (hQ D h H).exists
  exact hnot m hm

/-- A set with the classes of all curves nearly within a stable curve, for some radius and bound,
is a neighbourhood of its class. -/
theorem mem_nhds_mk_of_isNearlyWithin (hz : IsCoordinateSystem (specialPoint C) z) {r ε : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hε : 0 < ε) {S : Set (StableNodalCurve.Moduli g n)}
    (hS : ∀ D : StableNodalCurve g n, IsNearlyWithin z r ε D → StableNodalCurve.Moduli.mk D ∈ S) :
    S ∈ 𝓝 (StableNodalCurve.Moduli.mk C) := by
  have := C.compactSpace
  refine (nhds_hasBasis C).mem_iff.2 ⟨(core z r, ε), ⟨(hz.isClosed_core hr1).isCompact, ?_, hε⟩,
    image_subset_iff.2 fun D hD => hS D (isNearlyWithin_of_isDeformationWithin hz hr hr1 hD)⟩
  exact (hz.disjoint_core_range hr).mono_right ((range_specialPoint C).symm ▸ subset_union_left)

namespace CoverDiscs

variable {F : CoverDiscs C} {f : C.carrier → ℂ} {P : Finset C.carrier} {r : ℂ}

/-- The sites are the branches and marks. -/
theorem siteCentre_eq_specialPoint (F : CoverDiscs C) : F.siteCentre = Moduli.specialPoint C := by
  funext s
  obtain ⟨k, b⟩ | i := s
  · exact F.coord_branch k b
  · exact F.coord_mark i

/-- The coordinates of the cover at branches and marks are coordinates at the special points. -/
theorem isCoordinateSystem_specialPoint (F : CoverDiscs C) :
    IsCoordinateSystem (Moduli.specialPoint C) F.siteCoord :=
  F.siteCentre_eq_specialPoint ▸ F.isCoordinateSystem_siteCoord

/-- The poles of a normalised cover are off the special points. -/
theorem Normalises.notMem_range_specialPoint (hF : F.Normalises f P r) {p : C.carrier}
    (hp : p ∈ P) : p ∉ range (Moduli.specialPoint C) := by
  rw [← F.siteCentre_eq_specialPoint]
  rintro ⟨s, rfl⟩
  exact hF.pole_notMem _ hp _ ⟨0, mem_closedBall_self zero_le_two, rfl⟩

/-- **Functions near the cover.**  Curves approximating `C` in the coordinates of a normalised
cover with many poles carry functions with simple poles at the images of its poles that tend to
it, uniformly on compact sets off the poles and special points. -/
theorem Normalises.exists_polarFunction_tendsto (hF : F.Normalises f P r)
    (hf0 : ∀ p ∈ P, f p = 0)
    (hmany : ∀ x, 2 * finrank ℂ (RiemannSurface.holomorphicOneForms C.carrier) + 1 + 2 * C.nodes ≤
      ((P : Set C.carrier) ∩ connectedComponent x).ncard)
    {α : Type*} {l : Filter α} {D : α → StableNodalCurve g n}
    {h : ∀ a, C.carrier → (D a).carrier} (H : IsApproximation C F.siteCoord l D h) :
    ∃ G : ∀ a, (D a).carrier → ℂ,
      (∀ a, G a ∈ polarFunctions (D a).node fun p : P => h a p) ∧
      ∀ K, IsCompact K → Disjoint K (range (Moduli.specialPoint C) ∪ P) →
        TendstoUniformlyOn (fun a x => G a (h a x)) f l K := by
  have := C.compactSpace
  have := fun a => (D a).compactSpace
  obtain ⟨hz, ρ, ε, hρ, hε, hD⟩ := H
  have hlim : IsCurveLimit l C.node (fun a => (D a).node) h (range (Moduli.specialPoint C)) :=
    isCurveLimit_of_isNearlyWithinBy hz hρ hε hD
  have hpB : ∀ p : P, (p : C.carrier) ∉ range (Moduli.specialPoint C) := fun p =>
    hF.notMem_range_specialPoint p.2
  obtain ⟨x₀⟩ : Nonempty C.carrier := ⟨F.center (.inl (.inl ⟨0, F.crit_pos⟩))⟩
  have : Nonempty P := by
    obtain ⟨p, hp, -⟩ := nonempty_of_ncard_ne_zero
      (s := (P : Set C.carrier) ∩ connectedComponent x₀) (by have := hmany x₀; omega)
    exact ⟨⟨p, hp⟩⟩
  obtain ⟨Q⟩ := hlim.nonempty_poleCoordinates (p := fun p : P => (p : C.carrier))
    Subtype.val_injective hpB
  have hdim : ∀ᶠ a in l, finrank ℂ (polarFunctions C.node fun p : P => (p : C.carrier)) ≤
      finrank ℂ (polarFunctions (D a).node fun p : P => h a p) := by
    filter_upwards [hlim.eventually_injOn (P : Set C.carrier) P.finite_toSet.isCompact
      (Set.disjoint_left.2 fun p hp => hF.notMem_range_specialPoint hp)] with a ha
    refine finrank_polarFunctions_le C (D a) Subtype.val_injective (fun p hp => hpB p ?_)
      (fun x => by simpa using hmany x) fun p q he => Subtype.ext (ha.1 p.2 q.2 he)
    rw [range_specialPoint]
    exact Or.inl hp
  obtain ⟨G, hG, hconv, -⟩ := Q.exists_tendsto hlim isPoleFamily_comp hdim
    (hF.mem_polarFunctions hf0)
  refine ⟨G, hG, fun K hK hKd => hconv K hK ?_⟩
  rwa [show range (fun p : P => (p : C.carrier)) = P from Subtype.range_coe]

end CoverDiscs

end StableMappingClass.Moduli
