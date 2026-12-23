import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.ProjectorStack
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.FreeSquare

/-!
# The inverse image of a vector bundle

The lines in the inverse image of a vector bundle, and the projectors of rank one, are base changes
of those of the vector bundle.

## Main definitions

* `WebsterWilliamson.QuotientStack.VectorBundle.pullback`: the inverse image of a vector bundle.
* `WebsterWilliamson.QuotientStack.VectorBundle.linesMap`, `projectorsMap`: the maps of the lines
  and of the projectors.
* `WebsterWilliamson.QuotientStack.VectorBundle.projectorChart`: the projectors over a chart.

## Main results

* `WebsterWilliamson.QuotientStack.Map.IsSmooth.baseChange`: base changes of smooth maps.
* `WebsterWilliamson.QuotientStack.VectorBundle.bijective_projectorSquare`: the projectors over a
  chart of the source are those over its image.
-/

open CategoryTheory Opposite Abelian Matrix StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

/-- The base change of a smooth map is smooth. -/
theorem Map.IsSmooth.baseChange {k : Type} [CommRing k] {S₀ S T₀ T : QuotientStack k} {φ : Map S₀ S}
    (hφ : φ.IsSmooth) {π₀ : Map T₀ S₀} (hπ₀ : π₀.IsSmooth) {π : Map T S} {j : Map T₀ T}
    (hj : ∀ {B : Type} [CommRing B] [Algebra k B] {I : Ideal B} (_ : I ^ 2 = ⊥)
      (z : T₀.Points (B ⧸ I)) (y : T.Points B) (g : T.Group (B ⧸ I)) (x : S₀.Points B)
      (g' : S.Group B), g • j.onPoints z = mapPoint (Ideal.Quotient.mkₐ k I) y →
        mapPoint (Ideal.Quotient.mkₐ k I) x = π₀.onPoints z →
          mapGroup (Ideal.Quotient.mkₐ k I) g' = π.onGroup _ g →
            g' • φ.onPoints x = π.onPoints y → ∃ (z' : T₀.Points B) (h : T.Group B),
              mapPoint (Ideal.Quotient.mkₐ k I) z' = z ∧ mapGroup (Ideal.Quotient.mkₐ k I) h = g ∧
                h • j.onPoints z' = y)
    (hcomp : ∀ {A : Type} [CommRing A] [Algebra k A] (z : T₀.Points A),
      π.onPoints (j.onPoints z) = φ.onPoints (π₀.onPoints z)) : j.IsSmooth := by
  intro A _ _ x hx B _ _ I hI y f g hg
  obtain ⟨f', g', h₁, h₂, h₃⟩ := hφ (hπ₀ hx) B I hI (π.onPoints y) f (π.onGroup _ g) (by
    rw [← hcomp, ← π.onPoints_mapPoint, ← π.onPoints_smul, hg, π.onPoints_mapPoint])
  obtain ⟨z, h, e₁, e₂, e₃⟩ := hj hI (mapPoint f x) y g (mapPoint f' (π₀.onPoints x)) g'
    (by rw [j.onPoints_mapPoint, hg]) (by rw [← mapPoint_comp, h₁, π₀.onPoints_mapPoint]) h₂
      (by rw [φ.onPoints_mapPoint, h₃])
  obtain ⟨f'', g'', h₄, h₅, h₆⟩ := hx B I hI z f 1 (by rw [one_smul, e₁])
  refine ⟨f'', h * j.onGroup B g'', h₄, ?_, ?_⟩
  · rw [map_mul, e₂, ← j.onGroup_mapGroup, h₅, map_one, mul_one]
  · rw [mul_smul, ← j.onPoints_mapPoint, ← j.onPoints_smul, h₆, e₃]

namespace VectorBundle

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section Maps

variable {k : Type} [CommRing k] {S₀ S : QuotientStack k} (φ : Map S₀ S) (V : VectorBundle S ι)

/-- The inverse image of a vector bundle. -/
def pullback : VectorBundle S₀ ι where
  value A _ _ := (V.value A).comp (φ.onGroup A)
  map_value f g := (V.map_value f _).trans (congrArg _ (φ.onGroup_mapGroup f g).symm)

/-- The map of the projectors in the inverse image of a vector bundle. -/
def projectorsMap : Map (V.pullback φ).projectors V.projectors where
  onGroup A _ _ := φ.onGroup A
  onPoints x := (φ.onPoints x.1, x.2)
  onGroup_mapGroup := φ.onGroup_mapGroup
  onPoints_mapPoint f x := Prod.ext (φ.onPoints_mapPoint f x.1) rfl
  onPoints_smul g x := Prod.ext (φ.onPoints_smul g x.1) rfl

/-- The map of the lines with a complement in the inverse image of a vector bundle. -/
def linesMap : Map (V.pullback φ).lines V.lines where
  onGroup A _ _ := ((φ.onGroup A).prodMap (.id Aˣ) : S₀.Group A × Aˣ →* S.Group A × Aˣ)
  onPoints x := (φ.onPoints x.1, x.2)
  onGroup_mapGroup f g := Prod.ext (φ.onGroup_mapGroup f g.1) rfl
  onPoints_mapPoint f x := Prod.ext (φ.onPoints_mapPoint f x.1) rfl
  onPoints_smul g x := Prod.ext (φ.onPoints_smul g.1 x.1) rfl

variable {φ} (hφ : φ.IsSmooth)
include hφ

theorem isSmooth_projectorsMap : (V.projectorsMap φ).IsSmooth := by
  refine hφ.baseChange (V.pullback φ).isSmooth_ofProjectors (π := V.ofProjectors)
    (fun {B} _ _ I hI z y g x g' h h₁ h₂ h₃ ↦ ?_) fun _ ↦ rfl
  obtain ⟨z, P⟩ : S₀.Points (B ⧸ I) × LineProjector ι (B ⧸ I) := z
  obtain ⟨y, Q⟩ : S.Points B × LineProjector ι B := y
  let g : S.Group (B ⧸ I) := g
  have h₂ : mapGroup (Ideal.Quotient.mkₐ k I) g' = g := h₂
  have h₄ : V.value _ g • P = Q.map (Ideal.Quotient.mk I) := congr(($h).2)
  refine ⟨(x, (V.value B g')⁻¹ • Q), g', Prod.ext h₁ ?_, h₂,
    Prod.ext h₃ (smul_inv_smul (V.value B g') Q)⟩
  change ((V.value B g')⁻¹ • Q).map (Ideal.Quotient.mkₐ k I).toRingHom = P
  rw [LineProjector.map_smul, map_inv, V.map_value, h₂]
  exact inv_smul_eq_iff.2 h₄.symm

theorem isSmooth_linesMap : (V.linesMap φ).IsSmooth := by
  refine hφ.baseChange (V.pullback φ).isSmooth_projection (π := V.projection)
    (fun {B} _ _ I hI z y g x g' h h₁ h₂ h₃ ↦ ?_) fun _ ↦ rfl
  obtain ⟨z, P⟩ : S₀.Points (B ⧸ I) × LinePair ι (B ⧸ I) := z
  obtain ⟨y, Q⟩ : S.Points B × LinePair ι B := y
  obtain ⟨g, u⟩ : S.Group (B ⧸ I) × (B ⧸ I)ˣ := g
  have h₂ : mapGroup (Ideal.Quotient.mkₐ k I) g' = g := h₂
  have h₄ : (V.value _ g, u) • P = Q.map (Ideal.Quotient.mk I) := congr(($h).2)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective u.1
  obtain ⟨t, rfl⟩ : IsUnit a := by
    rw [← IsNilpotent.isUnit_quotient_mk_iff (I := I) ⟨2, hI⟩, ha]
    exact u.isUnit
  have ht : Units.map (Ideal.Quotient.mkₐ k I).toRingHom.toMonoidHom t = u := Units.ext ha
  refine ⟨(x, (V.value B g', t)⁻¹ • Q), (g', t), Prod.ext h₁ ?_, Prod.ext h₂ ht,
    Prod.ext h₃ (smul_inv_smul (V.value B g', t) Q)⟩
  have h₅ : (GeneralLinearGroup.map (Ideal.Quotient.mkₐ k I).toRingHom (V.value B g')⁻¹,
      Units.map (Ideal.Quotient.mkₐ k I).toRingHom.toMonoidHom t⁻¹) = (V.value _ g, u)⁻¹ :=
    Prod.ext ((map_inv _ _).trans (congrArg (·⁻¹) ((V.map_value _ _).trans (congrArg _ h₂))))
      ((map_inv _ _).trans (congrArg (·⁻¹) ht))
  exact (LinePair.map_smul _ _ Q).trans ((congrArg (· • _) h₅).trans (inv_smul_eq_iff.2 h₄.symm))

end Maps

variable {k : Type} [Field k] [Fintype k] {S₀ S : QuotientStack k} {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] (V : VectorBundle S ι)

instance finiteType_universalRing (q : Chart S F) :
    Algebra.FiniteType F (LineProjector.UniversalRing ι q.ring) :=
  .trans (S := q.ring) inferInstance inferInstance

/-- The projectors of rank one over a chart. -/
def projectorChart (q : Chart S F) : Chart V.projectors F :=
  (V.isUniversal_ofProjectors q.point).chart

/-- The projection of the projectors of rank one over a chart. -/
def projectorChartProjection (q : Chart S F) :
    (chartMap V.isSmooth_ofProjectors).obj (V.projectorChart q) ⟶ q :=
  (V.isUniversal_ofProjectors q.point).projection V.isSmooth_ofProjectors

theorem bijective_projectorChartProjection (q : Chart S F) (p : Chart V.projectors F) :
    Function.Bijective fun f : p ⟶ V.projectorChart q ↦
      (chartMap V.isSmooth_ofProjectors).map f ≫ V.projectorChartProjection q :=
  (V.isUniversal_ofProjectors q.point).bijective_projection V.isSmooth_ofProjectors p

/-- The projectors over the charts are adjoint to the projection. -/
def projectorAdjunction : chartMap (F := F) V.isSmooth_ofProjectors ⊣
    chartPullback V.isSmooth_ofProjectors V.projectorChartProjection
      V.bijective_projectorChartProjection :=
  chartAdjunction _ _ _

variable {φ : Map S₀ S} (hφ : φ.IsSmooth) (p : Chart S₀ F)

/-- The fibre product of a chart with the projectors is the same on both stacks. -/
theorem bijective_projectorSquare (q : Chart V.projectors F) :
    Function.Bijective fun f : q ⟶ (chartMap (V.isSmooth_projectorsMap hφ)).obj
      ((V.pullback φ).projectorChart p) ↦ (chartMap V.isSmooth_ofProjectors).map f ≫
        squareHom hφ (V.pullback φ).isSmooth_ofProjectors V.isSmooth_ofProjectors
          (V.isSmooth_projectorsMap hφ) (.refl _) ((V.pullback φ).projectorChartProjection p) := by
  have hx := V.isUniversal_ofProjectors (φ.onPoints p.point)
  rw [← φ.onPoints_mapPoint] at hx
  have h : φ.onGroup _ ((V.pullback φ).projectorChartProjection p).translation * 1 = 1 :=
    (mul_one _).trans (map_one _)
  have h' := bijective_squareHom hφ (V.pullback φ).isSmooth_ofProjectors V.isSmooth_ofProjectors
    (V.isSmooth_projectorsMap hφ) (.refl _) ((V.pullback φ).projectorChartProjection p) rfl le_rfl h
  exact h' (fun f x g hg ↦ hx.existsUnique f x g hg) q

end VectorBundle

end WebsterWilliamson.QuotientStack
