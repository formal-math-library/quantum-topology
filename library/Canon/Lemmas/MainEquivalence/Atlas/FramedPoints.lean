import Canon.Lemmas.LanglandsStatement.Whittaker.AtlasPoint
import Canon.Lemmas.MainEquivalence.Atlas.SectionAtlas

/-!
# Points of the stack of bundles with sections on two charts

A point of `Bun_{N,F}` over an algebra has sections over those of the torus bundle on two charts,
which differ by a point of the radical. In terms of such sections morphisms are the arrows of the
double coset groupoid of the radical. So a point given by a family that is an atlas of this groupoid
has a coproduct with every point, over a free extension of algebras.

## Main definitions

* `LanglandsStatement.FramedPoint`: points with sections.

## Main results

* `LanglandsStatement.FramedPoint.exists_coproduct`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open BeilinsonDrinfeldGrassmannian ClassicalLanglands HopfAlgebra HopfAlgebra.BorelTorus
open BunUnipotent BunUnipotent.Cospan PositiveGradedBialgebra
open scoped MonObj

namespace LanglandsStatement

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  {C : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup C}
  {R₀ R₁ R : CommAlgCat.{u} k} {a₀ : R₀ ⟶ R} {a₁ : R₁ ⟶ R}

/-- **A point with sections** over those of the torus bundle on two charts. They differ by the point
`transition` of the radical, before the transition of the torus bundle. -/
structure FramedPoint (r : AddMonoidAlgebra k X →ₐc[k] H ⧸ P.borel)
    (c : TwoCharts X C F R₀ R₁ R a₀ a₁) where
  /-- The point. -/
  point : BunUnipotentPoint P C F
  /-- The point of the radical by which the sections differ. -/
  transition : (P.radicalCospan a₀ a₁ c.point).M.obj point.borel.algebra
  /-- The section on the first chart. -/
  sect₀ : (c.frame point.borel.algebra).piece₀ ⟶ point.borel.torsor.tot
  /-- The section on the second chart. -/
  sect₁ : (c.frame point.borel.algebra).piece₁ ⟶ point.borel.torsor.tot
  isTransition : (c.frame point.borel.algebra).IsTransition (borelProjection r) P.torusInclusion
    P.radicalInclusion point.borel.torsor point.toFixed sect₀ sect₁ (radicalPoint _ transition)

namespace FramedPoint

variable {r : AddMonoidAlgebra k X →ₐc[k] H ⧸ P.borel} {c : TwoCharts X C F R₀ R₁ R a₀ a₁}
  {Y Y' Y'' : FramedPoint r c}

/-- The arrow `q` of a morphism moves the sections. -/
structure IsArrow (m : Y.point ⟶ Y'.point)
    (q : (P.radicalCospan a₀ a₁ c.point).L.obj Y'.point.borel.algebra ×
      (P.radicalCospan a₀ a₁ c.point).R.obj Y'.point.borel.algebra) : Prop where
  sect₀ : Y'.sect₀ ≫ m.borel.torsor.hom = lift ((c.frameMap m.borel.map).map₀ ≫ Y.sect₀)
    (radicalPoint _ q.1 ≫ P.radicalInclusion) ≫ Y.point.borel.torsor.act
  sect₁ : Y'.sect₁ ≫ m.borel.torsor.hom = lift ((c.frameMap m.borel.map).map₁ ≫ Y.sect₁)
    (radicalPoint _ q.2 ≫ P.radicalInclusion) ≫ Y.point.borel.torsor.act

/-- Arrows compose. -/
theorem IsArrow.comp {m : Y.point ⟶ Y'.point} {m' : Y'.point ⟶ Y''.point} {q q'}
    (h : IsArrow m q) (h' : IsArrow m' q') :
    IsArrow (m ≫ m') ((P.radicalCospan a₀ a₁ c.point).mapArrow m'.borel.map q * q') where
  sect₀ := radical_lift_comp R₀ m.borel.map m'.borel.map
    ⟨m.borel.torsor.isPullback, m.borel.torsor.act_hom⟩ h.sect₀ h'.sect₀
  sect₁ := radical_lift_comp R₁ m.borel.map m'.borel.map
    ⟨m.borel.torsor.isPullback, m.borel.torsor.act_hom⟩ h.sect₁ h'.sect₁

variable [CharZero k] [Algebra.FiniteType k H] [DecidableEq X] {deg : X →+ ℤ}
  (hA : IsPositiveGrading deg (CharacterAction.conjugation P.isNormalised_radical).grading)
  (hinj : Function.Injective P.productHom) (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)

omit [CharZero k] [Algebra.FiniteType k H] [DecidableEq X] in
include hinj hr in
/-- Every morphism has a unique arrow. -/
theorem existsUnique_isArrow (m : Y.point ⟶ Y'.point) : ∃! q, IsArrow m q ∧
    (P.radicalCospan a₀ a₁ c.point).Carries Y'.transition
      ((P.radicalCospan a₀ a₁ c.point).M.map m.borel.map Y.transition) q := by
  have hker : ∀ {D : Over (Spec (CommRingCat.of k))} (b : D ⟶ P.borelGroup),
      b ≫ borelProjection r = 1 → ∃! n : D ⟶ P.radicalGroup, n ≫ P.radicalInclusion = b :=
    fun b hb => existsUnique_radical_point hinj hr b hb
  obtain ⟨⟨n₀, n₁⟩, ⟨h₀, h₁, hn⟩, huniq⟩ := Y.isTransition.existsUnique_arrow
    (c.frameMap m.borel.map) hker hker Y'.isTransition
    ⟨m.borel.torsor.isPullback, m.borel.torsor.act_hom⟩ m.hom_toFixed
  obtain ⟨l, rfl⟩ := (radicalPoint _).surjective n₀
  obtain ⟨l', rfl⟩ := (radicalPoint _).surjective n₁
  refine ⟨(l, l'), ⟨⟨h₀, h₁⟩, (carries_frame_iff c m.borel.map l l').mpr hn⟩, fun q hq ↦ ?_⟩
  have e := huniq (radicalPoint _ q.1, radicalPoint _ q.2)
    ⟨hq.1.sect₀, hq.1.sect₁, (carries_frame_iff c m.borel.map q.1 q.2).mp hq.2⟩
  exact Prod.ext ((radicalPoint _).injective (congrArg Prod.fst e))
    ((radicalPoint _).injective (congrArg Prod.snd e))

include hA hinj hr in
/-- Every arrow over a map of algebras comes from a unique morphism. -/
theorem existsUnique_hom (f : Y.point.borel.algebra ⟶ Y'.point.borel.algebra)
    {q : (P.radicalCospan a₀ a₁ c.point).L.obj Y'.point.borel.algebra ×
      (P.radicalCospan a₀ a₁ c.point).R.obj Y'.point.borel.algebra}
    (hq : (P.radicalCospan a₀ a₁ c.point).Carries Y'.transition
      ((P.radicalCospan a₀ a₁ c.point).M.map f Y.transition) q) :
    ∃! m : Y.point ⟶ Y'.point, m.borel.map = f ∧ IsArrow m q := by
  have := flat_borelGroup_hom (P := P)
  have := locallyOfFinitePresentation_borelGroup_hom (P := P)
  obtain ⟨u, ⟨hu, hu', h₀, h₁⟩, huniq⟩ := Y.isTransition.existsUnique_map (c.frameMap f)
    (radicalInclusion_borelProjection (r := r) hr) Y'.isTransition _ _
    ((carries_frame_iff c f q.1 q.2).mp hq)
  obtain ⟨m, hm, hm'⟩ := BunUnipotentPoint.existsUnique_hom hA hinj hr c
    (A := Y.point) (A' := Y'.point) ⟨f, ⟨u, hu.isPullback, hu.act⟩⟩ hu'
  refine ⟨m, ⟨by rw [hm], ⟨?_, ?_⟩⟩, fun m₁ ⟨hm₁, hm₂⟩ ↦ hm' m₁ ?_⟩
  · rw [hm]
    exact h₀
  · rw [hm]
    exact h₁
  · subst hm₁
    exact BunPoint.Hom.ext rfl (huniq _
      ⟨⟨m₁.borel.torsor.isPullback, m₁.borel.torsor.act_hom⟩, m₁.hom_toFixed, hm₂.sect₀, hm₂.sect₁⟩)

include hA hinj hr in
/-- Every point has sections. -/
theorem exists_point_eq (y : BunUnipotentPoint P C F) : ∃ Y : FramedPoint r c, Y.point = y := by
  obtain ⟨g, x₀, x₁, h⟩ := exists_transition_point hA hinj hr c y.fixed
  exact ⟨⟨y, g, x₀, x₁, h⟩, rfl⟩

variable (r c) in
include hA hinj hr in
/-- Every point of the radical is a transition. -/
theorem exists_transition_eq (A : CommAlgCat.{u} k)
    (g : (P.radicalCospan a₀ a₁ c.point).M.obj A) :
    ∃ (Y : FramedPoint r c) (e : A = Y.point.borel.algebra), e ▸ g = Y.transition := by
  have := flat_borelGroup_hom (P := P)
  have := locallyOfFinitePresentation_borelGroup_hom (P := P)
  obtain ⟨T, v, x₀, x₁, h⟩ := SchemeTorsor.TwoPieceFrame.exists_isTransition
    (torusInclusion_borelProjection (r := r) hr) (radicalInclusion_borelProjection (r := r) hr)
    (c.frame A) (radicalPoint _ g)
  have hv : InducesTorusTorsor (fst C _) T F v :=
    (inducesTorusTorsor_iff hinj hr).mpr ⟨h.proj, h.equivariant⟩
  obtain ⟨E, w, hw⟩ := BunUnipotentPoint.exists_inducedGroupTorsor hA hinj hr c ⟨A, T⟩ hv
  exact ⟨⟨⟨⟨A, T⟩, v, hv, E, w, hw⟩, g, x₀, x₁, h⟩, rfl, rfl⟩

include hA hinj hr in
/-- **A point given by an atlas has a coproduct with every point**, over a free extension. -/
theorem exists_coproduct {N : ℕ} (hY : (P.radicalCospan a₀ a₁ c.point).IsAtlasObject Y.transition N)
    (a : BunUnipotentPoint P C F) :
    ∃ (b : BunUnipotentPoint P C F) (m₁ : a ⟶ b) (m₀ : Y.point ⟶ b) (x : Fin N → b.borel.algebra),
      IsFreeExtension m₁.borel.map x ∧
        ∀ {y : BunUnipotentPoint P C F} (f₁ : a ⟶ y) (f₀ : Y.point ⟶ y),
          ∃! t : b ⟶ y, m₁ ≫ t = f₁ ∧ m₀ ≫ t = f₀ := by
  let d := P.radicalCospan a₀ a₁ c.point
  obtain ⟨A, rfl⟩ := exists_point_eq (r := r) (c := c) hA hinj hr a
  obtain ⟨B, j, x, e, p, hfree, hp, huniv⟩ := hY _ A.transition
  obtain ⟨D, rfl, hD⟩ := exists_transition_eq r c hA hinj hr B (d.M.map j A.transition)
  have hD' : d.M.map j A.transition = D.transition := hD
  have h₁ : d.Carries D.transition (d.M.map j A.transition) 1 := by
    rw [hD']
    exact carries_one _
  have h₀ : d.Carries D.transition (d.M.map e Y.transition) p⁻¹ := by
    rw [← hD']
    simpa using hp.mul_inv (carries_one _)
  obtain ⟨m₁, ⟨hm₁, hm₁'⟩, -⟩ := existsUnique_hom hA hinj hr j h₁
  obtain ⟨m₀, ⟨hm₀, hm₀'⟩, -⟩ := existsUnique_hom hA hinj hr e h₀
  refine ⟨D.point, m₁, m₀, x, hm₁ ▸ hfree, fun {y} f₁ f₀ ↦ ?_⟩
  obtain ⟨Z, rfl⟩ := exists_point_eq (r := r) (c := c) hA hinj hr y
  obtain ⟨q₁, ⟨hf₁, hq₁⟩, hq₁'⟩ := existsUnique_isArrow hinj hr f₁
  obtain ⟨q₀, ⟨hf₀, hq₀⟩, hq₀'⟩ := existsUnique_isArrow hinj hr f₀
  obtain ⟨h, ⟨hj, he₀, hh⟩, hhuniq⟩ := huniv _ f₁.borel.map f₀.borel.map (q₁ * q₀⁻¹)
    (hq₀.mul_inv hq₁)
  have hct : d.Carries Z.transition (d.M.map h D.transition) q₁ := by
    rw [← hD', map_map, hj]
    exact hq₁
  obtain ⟨t, ⟨ht, ht'⟩, htuniq⟩ := existsUnique_hom hA hinj hr h hct
  have hp₁ (h : D.point.borel.algebra ⟶ Z.point.borel.algebra) : d.mapArrow h 1 = 1 :=
    Prod.ext (map_one _) (map_one _)
  have hp₀ (h : D.point.borel.algebra ⟶ Z.point.borel.algebra) :
      d.mapArrow h p⁻¹ = (d.mapArrow h p)⁻¹ :=
    Prod.ext (map_inv (d.L.map h).hom p.1) (map_inv (d.R.map h).hom p.2)
  have hu₁ (m) (h : m.borel.map = f₁.borel.map ∧ IsArrow m q₁) : m = f₁ :=
    (existsUnique_hom hA hinj hr f₁.borel.map hq₁).unique h ⟨rfl, hf₁⟩
  have hu₀ (m) (h : m.borel.map = f₀.borel.map ∧ IsArrow m q₀) : m = f₀ :=
    (existsUnique_hom hA hinj hr f₀.borel.map hq₀).unique h ⟨rfl, hf₀⟩
  refine ⟨t, ⟨hu₁ _ ⟨?_, ?_⟩, hu₀ _ ⟨?_, ?_⟩⟩, fun t' ⟨ht₁, ht₀⟩ ↦ htuniq t' ?_⟩
  · exact (congrArg₂ (· ≫ ·) hm₁ ht).trans hj
  · have h := hm₁'.comp ht'
    rwa [ht, hp₁, one_mul] at h
  · exact (congrArg₂ (· ≫ ·) hm₀ ht).trans he₀
  · have h := hm₀'.comp ht'
    rwa [ht, hp₀, hh, mul_inv_rev, inv_inv, inv_mul_cancel_right] at h
  subst ht₁ ht₀
  obtain ⟨q, ⟨hq, hqc⟩, -⟩ := existsUnique_isArrow hinj hr t'
  have e₁ : m₁.borel.map ≫ t'.borel.map = j ≫ t'.borel.map := by rw [hm₁]
  have e₀ : m₀.borel.map ≫ t'.borel.map = e ≫ t'.borel.map := by rw [hm₀]
  obtain rfl : q = q₁ := by
    refine hq₁' q ⟨?_, ?_⟩
    · have h := hm₁'.comp hq
      rwa [hp₁, one_mul] at h
    · have h := h₁.mul_mapArrow hqc
      rwa [hp₁, one_mul, ← e₁] at h
  have hq₀'' := hq₀' _ ⟨hm₀'.comp hq, by
    have h := h₀.mul_mapArrow hqc
    rwa [← e₀] at h⟩
  refine ⟨hhuniq _ ⟨e₁.symm, e₀.symm, ?_⟩, hq⟩
  rw [← hq₀'', hp₀, mul_inv_rev, inv_inv, mul_inv_cancel_left]

end FramedPoint

end LanglandsStatement
