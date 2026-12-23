import Canon.Lemmas.ClassicalLanglands.Connection.AbelianGeometry
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Laumon.NaturalLineOperation
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.AbelJacobiConnections.MultiplicativeFamilies
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.DegreeClassPoint

/-!
# Multiplicative families on the Jacobian that are trivial on the fibres of the curve

A family of line bundles on the Jacobian that is multiplicative for the addition is trivial as
soon as it is trivial on the curve; over a reduced base it is so as soon as its fibres over the
rational points are, and for these it is enough to be trivial on the curve away from a point, the
restriction to the curve having degree zero.

See more: Milne, Jacobian varieties, Section 6; Stacks Project, Tag 0EX7.

## Main results

* `LanglandsSpectral.RankOne.eq_one_of_multiplicative`
* `LanglandsSpectral.RankOne.eq_one_of_multiplicative_of_forall_fibre`
* `LanglandsSpectral.RankOne.along_eq_one_of_punctured`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  SatakeTheory.RankOne.AlgebraicGeometry MonObj
open ClassicalLanglands SatakeTheory.RankOne.ClassicalLanglands AlgebraicGeometry.Scheme
open ClassicalLanglands.Picard (TwoChartCover)
open AlgebraicGeometry.Scheme.LineClass (along mk_eq_mk_iff along_along along_one)
open scoped MonObj

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

open _root_.LanglandsSpectral.RankOne

variable {k : Type u} [Field k] {A S : Over (Spec (CommRingCat.of k))} [GrpObj A]

/-- Multiplicative families stay multiplicative along maps of the base. -/
theorem multiplicative_along {T : Over (Spec (CommRingCat.of k))} (t : T ⟶ S)
    {e : (A ⊗ S).left.LineClass}
    (hm : along (μ[A] ▷ S) e = along (fst A A ▷ S) e * along (snd A A ▷ S) e) :
    along (μ[A] ▷ T) (along (A ◁ t) e) =
      along (fst A A ▷ T) (along (A ◁ t) e) * along (snd A A ▷ T) (along (A ◁ t) e) := by
  have h := congrArg (along ((A ⊗ A) ◁ t)) hm
  simp only [Scheme.LineClass.along_mul, along_along] at h ⊢
  simpa only [whisker_exchange] using h

/-- The trivial family is multiplicative. -/
theorem multiplicative_one :
    along (μ[A] ▷ S) (1 : (A ⊗ S).left.LineClass) =
      along (fst A A ▷ S) 1 * along (snd A A ▷ S) 1 := by
  rw [along_one, along_one, along_one, _root_.mul_one]

variable [IsAbelianVariety A] {D : Over (Spec (CommRingCat.of k))}
  {Q : RigidifiedLineBundle η[A] D}

/-- A multiplicative family is the inverse image of the Poincaré bundle at a point. -/
theorem exists_along_eq (hQ : IsDualAbelianVariety A D Q) {e : (A ⊗ S).left.LineClass}
    (hm : along (μ[A] ▷ S) e = along (fst A A ▷ S) e * along (snd A A ▷ S) e) :
    ∃ y : S ⟶ D, e = along (A ◁ y) (LineClass.mk Q.bundle.1 Q.bundle.2) := by
  obtain ⟨N, hN, rfl⟩ := LineClass.mk_surjective e
  obtain ⟨ρ⟩ := Scheme.LineClass.mk_eq_one_iff.1 (along_sectionAlong_one_of_multiplicative hm)
  obtain ⟨y, ⟨i, -⟩, -⟩ := hQ.universal S ⟨⟨N, hN⟩, ρ⟩ (hasPicZeroFibres_of_multiplicative hN hm)
  exact ⟨y, mk_eq_mk_iff.2 ⟨i.symm⟩⟩

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X} {f : X ⟶ A}
  (r : (picardDegreeFunctor x 0).RepresentableBy A) {U : RigidifiedLineBundle x A}
  (hU : (r.homEquiv (𝟙 A)).1 = Quotient.mk'' U) (hQ : IsDualAbelianVariety A D Q) (φ : D ≅ A)
  (hφ : ∀ (T : Over (Spec (CommRingCat.of k))) (a : T ⟶ D),
    Nonempty ((Scheme.Modules.pullback (X ◁ (a ≫ φ.hom)).left).obj U.bundle.1 ≅
      (Scheme.Modules.pullback (f ▷ T).left).obj
        ((Scheme.Modules.pullback (A ◁ a).left).obj Q.bundle.1)))
  {e : (A ⊗ S).left.LineClass}
  (hm : along (μ[A] ▷ S) e = along (fst A A ▷ S) e * along (snd A A ▷ S) e)

include r hU hQ hφ hm in
/-- **A multiplicative family trivial on the curve is trivial.** -/
theorem eq_one_of_multiplicative (hX : along (f ▷ S) e = 1) : e = 1 := by
  obtain ⟨π, hπ⟩ := exists_along_eq hQ (multiplicative_one (A := A) (S := S))
  rw [hπ]
  refine lineClass_eq_of_multiplicative r hU hQ φ hφ hm π ?_
  rw [← hπ, hX, along_one]

include r hU hQ hφ hm in
/-- **A multiplicative family over a reduced base that is trivial on the curve over every
rational point is trivial.** -/
theorem eq_one_of_multiplicative_of_forall_fibre [AlgebraicGeometry.IsReduced S.left]
    [LocallyOfFiniteType S.hom]
    (h : ∀ s : 𝟙_ _ ⟶ S, along (f ▷ 𝟙_ _) (along (A ◁ s) e) = 1) : e = 1 :=
  haveI := IsAbelianVariety.isIntegral A
  Scheme.LineClass.eq_one_of_forall_rational_point η[A] e
    (along_sectionAlong_one_of_multiplicative hm) fun s =>
      eq_one_of_multiplicative r hU hQ φ hφ (multiplicative_along s hm) (h s)

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
include r hU hQ hφ hm in
/-- A multiplicative family restricts to the curve with degree zero. -/
theorem isDegreeClass_along_zero : Autoduality.IsDegreeClass (along (f ▷ S) e) 0 := by
  obtain ⟨y, rfl⟩ := exists_along_eq hQ hm
  have h₀ : Autoduality.IsDegreeClass (LineClass.mk U.bundle.1 U.bundle.2) 0 :=
    ⟨_, _, rfl, UniversalClass.hasFibreDegree r hU⟩
  have h₁ : along (X ◁ (y ≫ φ.hom)) (LineClass.mk U.bundle.1 U.bundle.2) =
      along (f ▷ S) (along (A ◁ y) (LineClass.mk Q.bundle.1 Q.bundle.2)) :=
    mk_eq_mk_iff.2 (hφ S y)
  exact h₁ ▸ h₀.along (y ≫ φ.hom)

include r hU hQ hφ in
/-- **A multiplicative class on the Jacobian trivial on the curve away from a point is trivial on
the curve.** -/
theorem along_eq_one_of_punctured {e : (A ⊗ 𝟙_ _).left.LineClass}
    (hm : along (μ[A] ▷ 𝟙_ _) e = along (fst A A ▷ 𝟙_ _) e * along (snd A A ▷ 𝟙_ _) e)
    (y : closedPoints X.left) (hne : Nonempty (punctured y)) (hyx : ∀ q, x.left q = y.1)
    (hy : along (openι (punctured y) ▷ 𝟙_ _) (along (f ▷ 𝟙_ _) e) = 1) :
    along (f ▷ 𝟙_ _) e = 1 := by
  have : AlgebraicGeometry.IsIntegral X.left := CurveBridge.isIntegral X.hom
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  let a := along (f ▷ 𝟙_ _) e
  let a' := along (ρ_ X).inv a
  have ha' : along (ρ_ X).hom a' = a := by
    rw [along_along, Iso.hom_inv_id]
    simp [Scheme.LineClass.along, Scheme.LineClass.pullback_id]
  let T := ClassicalLanglands.Picard.specOver k k
  let χ : X.left.LineClass →* Multiplicative ℤ :=
    (Autoduality.degreeHom C k).comp (Scheme.LineClass.pullback (fst X T).left)
  have hχ : χ (Autoduality.pointIdealClass x) ≠ 1 := fun h => by
    have := (degreeHom_pointIdealClass C x).symm.trans h
    simp at this
  have hχa : χ a' = 1 := by
    have hd := (isDegreeClass_along_zero r hU hQ φ hφ
      (multiplicative_along (toUnit T) hm))
    change Autoduality.degreeHom C k (along (fst X T) a') = 1
    have e' : along (fst X T) a' = along (f ▷ T) (along (A ◁ toUnit T) e) := by
      simp only [a', a, along_along]
      congr 1
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [e']
    obtain ⟨M, hM, he⟩ := LineClass.mk_surjective (along (f ▷ T) (along (A ◁ toUnit T) e))
    rw [← he, Autoduality.degreeHom_eq_one_iff C hM]
    have := (hd.hasFibreDegree he) k _ (𝟙 T)
    exact this.of_iso ((Scheme.Modules.pullbackCongr (by
      rw [MonoidalCategory.whiskerLeft_id]; rfl)).app _ ≪≫ (Scheme.Modules.pullbackId _).app _)
  have hya : Scheme.LineClass.pullback (punctured y).ι a' = 1 := by
    change along (openι (punctured y)) a' = 1
    have e' : openι (punctured y) ≫ (ρ_ X).inv =
        (ρ_ _).inv ≫ openι (punctured y) ▷ 𝟙_ _ := rightUnitor_inv_naturality _
    rw [along_along, e', ← along_along, hy, along_one]
  change a = 1
  rw [← ha', eq_one_of_pullback_punctured X.hom χ y hne
    (pullback_punctured_pointIdealClass x y hyx) hχ hya hχa, along_one]

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
