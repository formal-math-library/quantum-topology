/-
Left-handed Dehn twists of a closed surface with marked points are the smooth ones.
-/
import Canon.Bridge.Proofs.Skein.GenusTwo.CrossTransverse
import Canon.Bridge.Proofs.Surface.CurveSmoothing
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.MarkedTwist
import Canon.Lemmas.Links2.Proofs.DehnTwist.Power
import Canon.Surface.ToHomeoMod

/-!
# Left-handed Dehn twists of a closed surface with marked points

Let `S` be a closed oriented surface with a finite set `P` of marked points.  The Dehn twist about a
smooth curve off `P` turns an annulus around the curve, off `P`, once to the left, by any angle
function.  The class of this diffeomorphism is the one left-handed Dehn twist about the curve in the
sense of `Surface.IsLeftDehnTwist`.

## Main results

* `Surface.isLeftDehnTwist_iff_eq_twist`: the twist along an annulus.
* `Surface.isLeftDehnTwist_iff_eq_toHomeoMod`: the positive Dehn twist of `Mod(S, P)`.
* `Surface.exists_annularBand`: every smooth simple closed curve off `P` has such an annulus.
* `Surface.existsUnique_isLeftDehnTwist_of_finite`: every simple closed curve off `P`, smooth or
  not, has exactly one left-handed Dehn twist.
-/

open scoped Manifold ContDiff
open Set Function
open Published2.DehnTwist (AnnularBand Profile)

noncomputable section

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {o : Manifold.Orientation (𝓡 2) S} {P c : Set S}

/-- A curve on a closed surface with finitely many marked points has at most one left-handed Dehn
twist. -/
theorem IsLeftDehnTwist.eq_of_finite [CompactSpace S] (hP : P.Finite) {φ φ' : HomeoMod o P}
    (h : IsLeftDehnTwist o c φ) (h' : IsLeftDehnTwist o c φ') : φ = φ' :=
  AdditionalLemmas.Lego.eq_of_isLeftDehnTwist_of_isClosed (X :=
    { orientation := o
      finrank_eq_two := finrank_euclideanSpace_fin
      t2Space := inferInstance
      compactSpace := inferInstance
      markedPoints := ∅
      markedPoints_subset := empty_subset _
      existsUnique_markedPoint := fun x hx => by
        simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx }) hP.isClosed h h'

/-- **The left-handed Dehn twist about a smooth curve** off finitely many marked points of a closed
surface is the class of the positive Dehn twist among diffeomorphisms. -/
theorem isLeftDehnTwist_iff_eq_toHomeoMod [CompactSpace S] (hP : P.Finite) {D : Mod o P}
    (hD : IsPositiveDehnTwist o P c D) {φ : HomeoMod o P} :
    IsLeftDehnTwist o c φ ↔ φ = Mod.toHomeoMod o P D := by
  have h : IsLeftDehnTwist o c (Mod.toHomeoMod o P D) := by
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective D
    refine ⟨1, ⟨f, diffeoGroup_le_homeoGroup P f.2⟩, f, c, rfl, hD, image_id c, ?_⟩
    rw [one_mul, inv_one, mul_one]
    rfl
  exact ⟨fun h' => h'.eq_of_finite hP h, fun h' => h' ▸ h⟩

/-- **The left-handed Dehn twist turns an annulus once to the left.**  Let `b` be an annulus, off
finitely many marked points of a closed surface, which preserves the orientation of the plane
annulus, the radius before the angle.  The left-handed Dehn twist about its core is the class of the
diffeomorphism that turns the annulus by one turn, with any angle function. -/
theorem isLeftDehnTwist_iff_eq_twist [CompactSpace S] (hP : P.Finite) (b : AnnularBand (𝓡 2) S)
    (hb : Disjoint (range b) P)
    (ho : (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves (-o) b) (f : Profile)
    {φ : HomeoMod o P} : IsLeftDehnTwist o (range b.core) φ ↔
      φ = Mod.toHomeoMod o P (QuotientGroup.mk (b.twistDiffeo o hb f 1)) :=
  isLeftDehnTwist_iff_eq_toHomeoMod hP
    ((Published2.Links.DehnTwistPower.isPositiveDehnTwist_iff o f).2 ⟨b, hb, ho, rfl, rfl⟩)

variable (o) in
/-- A smooth simple closed curve off a closed set is the core of an annulus off that set. -/
private theorem exists_annularBand_range (hP : IsClosed P) (γ : Canon.SimpleClosedCurve (𝓡 2) S)
    (hd : Disjoint γ.range P) : ∃ b : AnnularBand (𝓡 2) S, range b.core = γ.range ∧
      Disjoint (range b) P ∧
      (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves (-o) b := by
  obtain ⟨e, he, hcore, heP⟩ := γ.exists_band_subset o.toOther hP.isOpen_compl
    (disjoint_left.1 hd)
  set b := Published2.Links.DehnTwist.middleBand he
  have hb : ∀ (x : ℝ) (t : Icc (0 : ℝ) 1), b (Circle.exp (2 * Real.pi * x), t) =
      e (x, 3 * ((t : ℝ) - 1 / 2)) := Published2.Links.DehnTwist.middleBand_apply he
  have hexp (z : Circle) : ∃ x : ℝ, Circle.exp (2 * Real.pi * x) = z := by
    obtain ⟨x, rfl⟩ := Circle.exp_surjective z
    exact ⟨x / (2 * Real.pi), by rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']⟩
  have hbc (x : ℝ) : b.core (Circle.exp (2 * Real.pi * x)) = γ x := by
    rw [AnnularBand.core, hb, sub_self, mul_zero]
    exact hcore x
  have hbr : range b.core = γ.range := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨x, rfl⟩ := hexp z
      exact ⟨x, (hbc x).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, hbc x⟩
  have hbP : Disjoint (range b) P := disjoint_left.2 (by
    rintro _ ⟨⟨z, t⟩, rfl⟩
    obtain ⟨x, rfl⟩ := hexp z
    exact hb x t ▸ heP (mem_range_self _))
  rcases Published2.Links.DehnTwistPower.preserves_or_preserves_neg b o with h | h
  · obtain ⟨b', hr, hc, ho, -⟩ := Published2.Links.DehnTwistPower.exists_reversed b (-o)
      (by rwa [Manifold.Orientation.neg_neg])
    exact ⟨b', hc.trans hbr, hr ▸ hbP, ho⟩
  · exact ⟨b, hbr, hbP, h⟩

variable (o) in
/-- **A smooth simple closed curve off a closed set is the core of an annulus off that set**, which
preserves the orientation of the plane annulus, the radius before the angle. -/
theorem exists_annularBand (hc : IsSmoothLoop (𝓡 2) c) (hP : IsClosed P) (hd : Disjoint c P) :
    ∃ b : AnnularBand (𝓡 2) S, range b.core = c ∧ Disjoint (range b) P ∧
      (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves (-o) b := by
  obtain ⟨γ, rfl⟩ := hc.exists_simpleClosedCurve
  exact exists_annularBand_range o hP γ hd

/-- **A simple closed curve off the marked points has exactly one left-handed Dehn twist**, on a
closed surface with finitely many marked points.  The curve need not be smooth. -/
theorem existsUnique_isLeftDehnTwist_of_finite [CompactSpace S] (hP : P.Finite)
    (hc : IsSimpleClosedCurve c) (hd : Disjoint c P) :
    ∃! φ : HomeoMod o P, IsLeftDehnTwist o c φ := by
  obtain ⟨γ, F, hF, h0, hFP, h1⟩ := exists_isotopy_image_eq_smooth hP.isClosed hc hd
  have hγ : Disjoint γ.range P := by
    rw [← h1, ← (image_congr (hFP 1)).trans (image_id P)]
    exact (disjoint_image_iff (F 1).injective).2 hd
  obtain ⟨b, hbγ, hbP, ho⟩ := exists_annularBand_range o hP.isClosed γ hγ
  have hD := Published2.Links.DehnTwistPower.isPositiveDehnTwist_twistClass b o hbP ho
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (b.twistClass o hbP 1)
  rw [← hf, hbγ] at hD
  have hm := mem_homeoGroup_of_isotopy (o := o) hF h0 (fun t x hx => by
    simp [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx) 1
  let h : homeoGroup o P := ⟨F 1, hm.1, hm.2.1, (image_congr (hFP 1)).trans (image_id P)⟩
  let g : homeoGroup o P := ⟨f, diffeoGroup_le_homeoGroup P f.2⟩
  have hT : IsLeftDehnTwist o c (HomeoMod.mk (h⁻¹ * g * h⁻¹⁻¹)) := by
    refine ⟨h⁻¹, g, f, γ.range, rfl, hD, ?_, rfl⟩
    show (F 1).symm '' γ.range = c
    rw [← h1, ← image_comp, Homeomorph.symm_comp_self, image_id]
  exact ⟨_, hT, fun φ hφ => hφ.eq_of_finite hP hT⟩

end Surface
