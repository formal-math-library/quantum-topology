import Canon.StatementNotions.WebsterWilliamson.Charts.Site
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.RingTheory.Smooth.Basic

/-!
# Maps of quotient stacks

Let a map of quotient stacks be smooth and affine. Then every chart of the source is a chart of the
target, and the fibre product of a chart of the target with the source is a chart of the source.

## Main definitions

* `WebsterWilliamson.QuotientStack.Map`: an equivariant map.
* `WebsterWilliamson.QuotientStack.Map.IsUniversal`: the fibre product with a chart of the target.
* `WebsterWilliamson.QuotientStack.Map.IsAffineBundle`: the fibres are affine spaces.
* `WebsterWilliamson.QuotientStack.chartMap`: charts of the source as charts of the target.
* `WebsterWilliamson.QuotientStack.chartPullback`: the functor of the fibre products.

## Main results

* `WebsterWilliamson.QuotientStack.Map.IsSmooth.of_isUniversal`: a criterion for smooth maps.
* `WebsterWilliamson.QuotientStack.Map.IsUniversal.bijective_projection`: the universal property of
  the fibre product with a chart.
* `WebsterWilliamson.QuotientStack.chartAdjunction`: the two functors are adjoint.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.QuotientStack

section Map

variable {k : Type} [CommRing k]

/-- A map of quotient stacks: a map of the groups and an equivariant map of the spaces. -/
structure Map (S T : QuotientStack k) where
  /-- The map of the groups. -/
  onGroup (A : Type) [CommRing A] [Algebra k A] : S.Group A →* T.Group A
  /-- The map of the spaces. -/
  onPoints {A : Type} [CommRing A] [Algebra k A] (x : S.Points A) : T.Points A
  onGroup_mapGroup {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (f : A →ₐ[k] B) (g : S.Group A) : onGroup B (mapGroup f g) = mapGroup f (onGroup A g)
  onPoints_mapPoint {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (f : A →ₐ[k] B) (x : S.Points A) : onPoints (mapPoint f x) = mapPoint f (onPoints x)
  onPoints_smul {A : Type} [CommRing A] [Algebra k A] (g : S.Group A) (x : S.Points A) :
    onPoints (g • x) = onGroup A g • onPoints x

namespace Map

variable {S T : QuotientStack k} (φ : Map S T) {A B : Type} [CommRing A] [Algebra k A] [CommRing B]
  [Algebra k B]

/-- The point `x` of the source, with values in the algebra `B` over `A`, is universal among the
points over the point `y` of the target, and the element `h` of the group relates `y` to the image
of `x`. -/
structure IsUniversal [Algebra A B] [IsScalarTower k A B] (y : T.Points A) (x : S.Points B)
    (h : T.Group B) : Prop where
  smul_onPoints : h • φ.onPoints x = mapPoint (IsScalarTower.toAlgHom k A B) y
  existsUnique {C : Type} [CommRing C] [Algebra k C] (f : A →ₐ[k] C) (x' : S.Points C)
    (h' : T.Group C) (hx' : h' • φ.onPoints x' = mapPoint f y) : ∃! σ : (B →ₐ[k] C) × S.Group C,
      σ.1.comp (IsScalarTower.toAlgHom k A B) = f ∧ σ.2 • x' = mapPoint σ.1 x ∧
        mapGroup σ.1 h * φ.onGroup C σ.2 = h'

/-- A map is smooth, if it sends the smooth points to smooth points. -/
def IsSmooth : Prop :=
  ∀ {A : Type} [CommRing A] [Algebra k A] {x : S.Points A}, QuotientStack.IsSmooth x →
    QuotientStack.IsSmooth (φ.onPoints x)

variable {φ}

/-- A map whose fibres are smooth is smooth. -/
theorem IsSmooth.of_isUniversal (hφ : ∀ (A : Type) [CommRing A] [Algebra k A] (y : T.Points A),
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra k B) (_ : Algebra A B) (_ : IsScalarTower k A B)
      (x : S.Points B) (h : T.Group B), Algebra.FormallySmooth A B ∧ φ.IsUniversal y x h) :
    φ.IsSmooth := by
  intro A _ _ x hx D _ _ I hI y f g hg
  let q := Ideal.Quotient.mkₐ k I
  obtain ⟨B, _, _, _, _, u, h, hB, hu⟩ := hφ D y
  obtain ⟨⟨s, c⟩, ⟨h₁, h₂, h₃⟩, -⟩ := hu.existsUnique q (mapPoint f x) g (by
    rwa [φ.onPoints_mapPoint])
  obtain ⟨t, ht⟩ := Algebra.FormallySmooth.comp_surjective D B I hI
    ⟨s.toRingHom, fun d ↦ congr($h₁ d)⟩
  replace ht : q.comp (t.restrictScalars k) = s := AlgHom.ext fun b ↦ congr($ht b)
  have ht' : (t.restrictScalars k).comp (IsScalarTower.toAlgHom k D B) = AlgHom.id k D :=
    AlgHom.ext t.commutes
  obtain ⟨f', g', e₁, e₂, e₃⟩ := hx D I hI (mapPoint (t.restrictScalars k) u) f c (by
    rw [h₂, ← ht, mapPoint_comp])
  refine ⟨f', mapGroup (t.restrictScalars k) h * φ.onGroup D g', e₁, ?_, ?_⟩
  · rw [map_mul, ← φ.onGroup_mapGroup, e₂, ← h₃, ← ht, mapGroup_comp]
  · rw [mul_smul, ← φ.onPoints_mapPoint, ← φ.onPoints_smul, e₃, φ.onPoints_mapPoint,
      ← mapPoint_smul, hu.smul_onPoints, ← mapPoint_comp, ht', mapPoint_id]

/-- The universal point over a smooth point is smooth. -/
theorem IsUniversal.isSmooth [Algebra A B] [IsScalarTower k A B] {y : T.Points A} {x : S.Points B}
    {h : T.Group B} (hx : φ.IsUniversal y x h) (hy : QuotientStack.IsSmooth y) :
    QuotientStack.IsSmooth x := by
  intro C _ _ I hI z f g hg
  let q := Ideal.Quotient.mkₐ k I
  obtain ⟨f', g', e₁, e₂, e₃⟩ := hy C I hI (φ.onPoints z) (f.comp (IsScalarTower.toAlgHom k A B))
    (φ.onGroup _ g * (mapGroup f h)⁻¹) (by
      rw [mapPoint_comp, ← hx.smul_onPoints, mapPoint_smul, mul_smul, inv_smul_smul,
        ← φ.onPoints_mapPoint, ← φ.onPoints_smul, hg, φ.onPoints_mapPoint])
  obtain ⟨⟨s, c⟩, ⟨h₁, h₂, h₃⟩, -⟩ := hx.existsUnique f' z g'⁻¹ (by rw [← e₃, inv_smul_smul])
  have key := (hx.existsUnique (q.comp f') (mapPoint q z) (mapGroup q g')⁻¹ (by
      rw [mapPoint_comp, inv_smul_eq_iff, φ.onPoints_mapPoint, ← e₃, mapPoint_smul])).unique
    (y₁ := (q.comp s, mapGroup q c)) (y₂ := (f, g⁻¹))
    ⟨by rw [AlgHom.comp_assoc, h₁], by rw [← mapPoint_smul, h₂, mapPoint_comp],
      by rw [mapGroup_comp, φ.onGroup_mapGroup, ← map_mul, h₃, map_inv]⟩
    ⟨e₁.symm, by rw [inv_smul_eq_iff, hg], by rw [e₂, map_inv, mul_inv_rev, inv_inv]⟩
  refine ⟨s, c⁻¹, congr($key.1), ?_, ?_⟩
  · rw [map_inv, inv_eq_iff_eq_inv]
    exact congr($key.2)
  · rw [← h₂, inv_smul_smul]

variable (φ) in
/-- The fibres of a map of quotient stacks are affine spaces with coordinates `ι`: over every point
of the target there is a universal point with values in the polynomial ring. -/
def IsAffineBundle (ι : Type) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra k A] (y : T.Points A),
    ∃ (x : S.Points (MvPolynomial ι A)) (h : T.Group (MvPolynomial ι A)), φ.IsUniversal y x h

theorem IsAffineBundle.isSmooth {ι : Type} (hφ : φ.IsAffineBundle ι) : φ.IsSmooth :=
  IsSmooth.of_isUniversal fun A _ _ y ↦
    ⟨MvPolynomial ι A, _, _, _, inferInstance, _, _, inferInstance,
      (hφ A y).choose_spec.choose_spec⟩

end Map

end Map

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {φ : Map S T} (hφ : φ.IsSmooth)

/-- Charts of the source of a smooth map are charts of the target. -/
def chartMap : Chart S F ⥤ Chart T F where
  obj p := Chart.mk p.ring (φ.onPoints p.point) (hφ p.isSmooth) p.level
  map f := .mk f.algHom f.power f.algHom_frobenius (φ.onGroup _ f.translation)
    (φ.onPoints_smul .. |>.symm.trans <| (congrArg _ f.translation_smul).trans <|
      φ.onPoints_mapPoint ..) f.level_le
  map_id _ := Chart.Hom.ext rfl rfl (map_one (φ.onGroup _))
  map_comp _ _ := Chart.Hom.ext rfl rfl ((map_mul (φ.onGroup _) _ _).trans
    (congrArg (· * _) (φ.onGroup_mapGroup ..)))

namespace Map.IsUniversal

variable {q : Chart T F} {B : Type} [CommRing B] [Algebra k B] [Algebra F B] [IsScalarTower k F B]
  [Algebra.FiniteType F B] [Algebra q.ring B] [IsScalarTower k q.ring B] [IsScalarTower F q.ring B]
  {x : S.Points B} {h : T.Group B} (hx : φ.IsUniversal q.point x h)

/-- The universal point over a chart of the target is a chart of the source. -/
def chart : Chart S F := Chart.mk B x (hx.isSmooth q.isSmooth) q.level

/-- The projection from the fibre product with a chart of the target. -/
def projection : (chartMap hφ).obj hx.chart ⟶ q :=
  .mk (IsScalarTower.toAlgHom k q.ring B) 0
    (fun c ↦ (IsScalarTower.algebraMap_apply F q.ring B c).symm) h hx.smul_onPoints le_rfl

/-- The universal property of the fibre product with a chart of the target. -/
theorem bijective_projection (p : Chart S F) :
    Function.Bijective fun f : p ⟶ hx.chart ↦ (chartMap hφ).map f ≫ hx.projection hφ := by
  refine ⟨fun f g h ↦ ?_, fun g ↦ ?_⟩
  · have := (hx.existsUnique _ p.point _
      ((chartMap hφ).map f ≫ hx.projection hφ).translation_smul).unique
      (y₁ := (f.algHom, f.translation)) (y₂ := (g.algHom, g.translation))
      ⟨rfl, f.translation_smul, rfl⟩
      ⟨congr(($h).algHom).symm, g.translation_smul, congr(($h).translation).symm⟩
    exact Chart.Hom.ext congr($this.1)
      ((add_zero _).symm.trans (congr(($h).power).trans (add_zero _))) congr($this.2)
  · obtain ⟨⟨s, c⟩, ⟨h₁, h₂, h₃⟩, -⟩ := hx.existsUnique g.algHom p.point g.translation
      g.translation_smul
    have hs (a : F) : s (algebraMap F B ((Chart.frobenius k F ^ g.power) a)) =
        algebraMap F p.ring a :=
      (congrArg s (IsScalarTower.algebraMap_apply F q.ring B _)).trans
        (congr($h₁ _).trans (g.algHom_frobenius a))
    exact ⟨.mk s g.power hs c h₂ g.level_le, Chart.Hom.ext h₁ (add_zero _) h₃⟩

end Map.IsUniversal

variable {v : Chart T F → Chart S F} (ε : ∀ q, (chartMap hφ).obj (v q) ⟶ q)
  (hε : ∀ q p, Function.Bijective fun f : p ⟶ v q ↦ (chartMap hφ).map f ≫ ε q)

theorem map_comp_symm_projection (p p' : Chart S F) (q : Chart T F) (f : p' ⟶ p)
    (g : (chartMap hφ).obj p ⟶ q) :
    (Equiv.ofBijective _ (hε q p')).symm ((chartMap hφ).map f ≫ g) =
      f ≫ (Equiv.ofBijective _ (hε q p)).symm g := by
  obtain ⟨g, rfl⟩ := (hε q p).2 g
  rw [Equiv.symm_apply_eq, Equiv.ofBijective_symm_apply_apply _ (hε q p)]
  simp

/-- The functor of the fibre products with the charts of the target. -/
def chartPullback : Chart T F ⥤ Chart S F :=
  Adjunction.rightAdjointOfEquiv _ fun p' p q ↦ map_comp_symm_projection hφ ε hε p p' q

/-- The fibre products with the charts of the target are right adjoint to the charts of the source
as charts of the target. -/
def chartAdjunction : chartMap hφ ⊣ chartPullback hφ ε hε :=
  Adjunction.adjunctionOfEquivRight _ _

end WebsterWilliamson.QuotientStack
