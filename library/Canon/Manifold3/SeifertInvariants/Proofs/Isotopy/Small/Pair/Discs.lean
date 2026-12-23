/-
A non-separating disc of each side off the curve.
-/
import Canon.Lemmas.Manifold3.Compressible
import Canon.Lemmas.Manifold3.SeifertIsotopy.Pair.NullCurve
import Canon.Lemmas.Surface.GenusTwoCurves
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Pair.CutChart
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Pair.LevelDisc

/-!
# A non-separating disc off the curve

The circle of an essential disc of a side with free groups is null there, so some simple curve
off the given one is null there and does not separate the level of genus two.  It bounds a disc of
the side, which is essential: a curve that does not separate is no contractible one.

## Main results

* `Manifold3.SeifertIsotopy.exists_nonseparating_sideDisc`
* `Manifold3.SeifertIsotopy.exists_nonseparating_sideDisc_level`: the form below a regular level.
-/

open Set Function Topology
open Surface Surface.GenusTwo
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M] [T2Space M] {L A γ E : Set M}

/-- A curve that does not separate a surface of genus two is not contractible. -/
theorem not_isContractibleCurve_of_isPreconnected_compl {S : Type*} [TopologicalSpace S]
    (hS : IsOfType S 2 0 0) {f : C(Circle, S)} (hf : IsEmbedding f)
    (hc : IsConnected (range f)ᶜ) : ¬IsContractibleCurve (range f) := by
  obtain ⟨h, hh⟩ := hS.exists_homeomorph_image_eq_of_cutCurves isOfType_standard_two
    (a := fun _ : Fin 1 => range f) (b := fun _ : Fin 1 => range (holeLoop 2 1))
    (fun _ => ⟨f, hf, rfl⟩) Subsingleton.pairwise (by rwa [iUnion_const])
    (fun _ => isSimpleClosedCurve_range_holeLoop 1) Subsingleton.pairwise
    (by rw [iUnion_const]; exact isConnected_compl_rightHole)
  have hh : h '' range f = range (holeLoop 2 1) := hh 0
  rintro ⟨c, hc, hcr, hcn⟩
  refine not_isContractibleCurve_range_holeLoop 1
    ⟨(h : C(S, standard 2)).comp c, h.isEmbedding.comp hc, ?_, hcn.comp_right _⟩
  rw [← hh, ← hcr, ← range_comp]
  rfl

/-- **A non-separating disc of a side off the curve.** -/
theorem exists_nonseparating_sideDisc (hL : IsOfType ↥L 2 0 0)
    (hfree : ∀ a : ↥A, IsFreeGroup (FundamentalGroup ↥A a)) (hLA : L ⊆ A)
    (hdisc : ∀ f : C(Circle, ↥A), Injective f → (∀ u, (f u : M) ∈ L) → f.Nullhomotopic →
      ∃ D ⊆ A, IsProperDiscRel L D ∧ D ∩ L = range (Subtype.val ∘ f))
    (e : C(Circle, ↥L)) (he : range (Subtype.val ∘ e) = γ) (hE : IsSideDisc L A E)
    (hEγ : Disjoint E γ) :
    ∃ m, IsSideDisc L A m ∧ IsPreconnected (L \ m) ∧ Disjoint m γ := by
  obtain ⟨⟨⟨d, hd, rfl, hdL⟩, hess⟩, hEA⟩ := hE
  set b := boundaryLoop d hd.continuous hdL
  have hbe : IsEmbedding b := isEmbedding_boundaryLoop hd hdL
  have hbr : range b = Subtype.val ⁻¹' range d := range_boundaryLoop d hd.continuous hdL
  let j : C(↥L, ↥A) := ⟨fun x => ⟨x, hLA x.2⟩, by fun_prop⟩
  let Δ : C(Metric.closedBall (0 : ℂ) 1, ↥A) :=
    ⟨fun z => ⟨d z, hEA (mem_range_self z)⟩, hd.continuous.subtype_mk _⟩
  have hnull : (j.comp b).Nullhomotopic := by
    have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
    exact ((id_nullhomotopic (Metric.closedBall (0 : ℂ) 1)).comp_left
      Circle.toClosedBall).comp_right Δ
  have hd' : Disjoint (range b) (range e) := disjoint_left.2 <| by
    rintro _ ⟨u, rfl⟩ ⟨z, hz⟩
    exact disjoint_left.1 hEγ (mem_range_self (Circle.toClosedBall u))
      (he ▸ ⟨z, congrArg Subtype.val hz⟩)
  obtain ⟨f, hf, hfd, hfc, hfn⟩ := exists_nonseparating_null_curve hL j hfree b e hbe.injective hd'
    (fun h => hess ⟨b, hbe, hbr, h⟩) hnull
  obtain ⟨m, hmA, hm, hmL⟩ := hdisc (j.comp f)
    (fun z w h => hf (Subtype.ext (congrArg (fun x : ↥A => (x : M)) h))) (fun u => (f u).2) hfn
  have hfe : IsEmbedding f := (f.continuous.isClosedEmbedding hf).isEmbedding
  have hpre : (Subtype.val ⁻¹' m : Set ↥L) = range f := by
    ext x
    refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨u, hu⟩ := hmL.subset ⟨hx, x.2⟩
      exact ⟨u, Subtype.ext hu⟩
    · rintro ⟨u, rfl⟩
      exact (hmL.ge ⟨u, rfl⟩).1
  have hmγ : Disjoint m γ := disjoint_left.2 fun x hx hxγ => by
    obtain ⟨z, rfl⟩ := he.ge hxγ
    obtain ⟨u, hu⟩ := hmL.subset ⟨hx, (e z).2⟩
    exact disjoint_left.1 hfd ⟨u, Subtype.ext hu⟩ ⟨z, rfl⟩
  refine ⟨m, ⟨⟨hm, ?_⟩, hmA⟩, ?_, hmγ⟩
  · rw [hpre]
    exact not_isContractibleCurve_of_isPreconnected_compl hL hfe
      ⟨⟨e 1, fun h => disjoint_left.1 hfd h (mem_range_self 1)⟩, hfc⟩
  · have := hfc.image _ (continuous_subtype_val (p := (· ∈ L))).continuousOn
    rwa [← hpre, ← preimage_compl, Subtype.image_preimage_coe, ← sdiff_eq] at this

/-- **A non-separating disc below a regular level off the curve.** For the side above apply it to
the negated function. -/
theorem exists_nonseparating_sideDisc_level [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {h : M → ℝ} {t : ℝ}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = t → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (hLt : L = h ⁻¹' {t})
    (hL : IsOfType ↥L 2 0 0)
    (hfree : ∀ a : ↥(h ⁻¹' Iic t), IsFreeGroup (FundamentalGroup ↥(h ⁻¹' Iic t) a))
    (e : C(Circle, ↥L)) (he : range (Subtype.val ∘ e) = γ)
    (hE : IsSideDisc L (h ⁻¹' Iic t) E) (hEγ : Disjoint E γ) :
    ∃ m, IsSideDisc L (h ⁻¹' Iic t) m ∧ IsPreconnected (L \ m) ∧ Disjoint m γ := by
  subst hLt
  refine exists_nonseparating_sideDisc hL hfree (preimage_mono fun x hx => le_of_eq hx)
    (fun f hf hfL hnull => ?_) e he hE hEγ
  exact exists_isProperDiscRel_of_nullhomotopic hh hreg f hf hfL hnull

end Manifold3.SeifertIsotopy

end
