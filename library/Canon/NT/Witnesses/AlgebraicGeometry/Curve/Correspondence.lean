import Canon.AlgebraicGeometry.Curve.Correspondence
import Canon.AlgebraicGeometry.Curve.Correspondence.Jacobian
import Canon.AlgebraicGeometry.Curve.Correspondence.Sanity
import Mathlib.Algebra.Polynomial.Expand

universe u

open AlgebraicGeometry CategoryTheory Polynomial MonoidalCategory MonObj CartesianMonoidalCategory

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.Curve.Correspondence

variable (k : Type u) [Field k]

/-- The affine line `𝔸¹_k = Spec k[t]`. -/
abbrev affineLine : Scheme.{u} := Spec (.of k[X])

instance : (affineLine k).Over (Spec (.of k)) :=
  ⟨Spec.map (CommRingCat.ofHom (algebraMap k k[X]))⟩

/-- The ring map `k[t] → k[t]`, `t ↦ t²`. -/
abbrev squareRingHom : k[X] →+* k[X] := (expand k 2).toRingHom

lemma squareRingHom_isIntegral : (squareRingHom k).IsIntegral := by
  have hX : (squareRingHom k).IsIntegralElem X := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C X, monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    simp [squareRingHom, expand_X]
  intro p
  induction p using Polynomial.induction_on with
  | C a =>
    have h : squareRingHom k (C a) = C a := expand_C 2 a
    exact h ▸ RingHom.isIntegralElem_map (squareRingHom k)
  | add p q hp hq => exact RingHom.IsIntegralElem.add _ hp hq
  | monomial n a hp =>
    rw [pow_succ, ← _root_.mul_assoc]
    exact RingHom.IsIntegralElem.mul _ hp hX

lemma squareRingHom_finite : (squareRingHom k).Finite := by
  refine RingHom.finite_iff_isIntegral_and_finiteType.mpr ⟨squareRingHom_isIntegral k, ?_⟩
  refine RingHom.FiniteType.of_comp_finiteType (f := algebraMap k k[X]) ?_
  have h : (squareRingHom k).comp (algebraMap k k[X]) = algebraMap k k[X] :=
    (expand k 2).comp_algebraMap
  rw [h]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

/-- The squaring map `𝔸¹ → 𝔸¹`, `t ↦ t²`, a finite surjective `k`-morphism of degree `2`. -/
def square : affineLine k ⟶ affineLine k := Spec.map (CommRingCat.ofHom (squareRingHom k))

instance : (square k).IsOver (Spec (.of k)) := by
  constructor
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1
  ext1
  exact (expand k 2).comp_algebraMap

instance : IsFinite (square k) :=
  (IsFinite.SpecMap_iff _).mpr (squareRingHom_finite k)

instance : Surjective (square k) := by
  rw [surjective_iff]
  exact (squareRingHom_isIntegral k).comap_surjective (expand_injective two_pos)

/-- The correspondence `𝔸¹ ← 𝔸¹ → 𝔸¹` with `α = (t ↦ t²)`, `β = 𝟙`: the transpose of the graph of
the squaring map, the many-valued map `P ↦ {Q : Q² = P} = {±√P}` of degree two
(Milne §10, p. 105). -/
def squareRoots : Correspondence k (affineLine k) (affineLine k) where
  Y := affineLine k
  α := square k
  β := 𝟙 _

/-- `squareRoots` over `k = ℚ`, every parameter concrete: `𝔸¹_ℚ ← 𝔸¹_ℚ → 𝔸¹_ℚ`, `α = (t ↦ t²)`,
`β = 𝟙`, the many-valued map `P ↦ {±√P}`. -/
def sqrQ : Correspondence ℚ (affineLine ℚ) (affineLine ℚ) where
  Y := affineLine ℚ
  α := square ℚ
  β := 𝟙 _

section Point

/-- `J(Spec k)` is trivial (`Spec k` has no point of codimension one). -/
instance : Unique (Scheme.PicZero k (Spec (.of k))) :=
  @Unique.mk' _ ⟨0⟩ Scheme.subsingleton_picZero_spec

/-- The base point `Spec k → Spec k` of the point, as a `k`-point. -/
def pointBase : 𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of k)).asOver (Spec (.of k)) :=
  Over.homMk (𝟙 _) (Category.comp_id _)

lemma toUnit_comp_pointBase :
    toUnit ((Spec (.of k)).asOver (Spec (.of k))) ≫ pointBase k = 𝟙 _ := by
  ext1
  simp only [pointBase, Over.comp_left, Over.id_left]
  exact Category.comp_id _

/-- The degenerate Jacobian model of the point `X = Spec k` (genus `0`, dimension `0`): `J` is the
trivial group scheme `Spec k`, `aj` the identity, `J(k) = J(X) = 0`. -/
def pointJacobianModel : Scheme.JacobianModel k (Spec (.of k)) where
  J := 𝟙_ (Over (Spec (.of k)))
  isProper := by change IsProper (𝟙 _); infer_instance
  smooth := by change Smooth (𝟙 _); infer_instance
  isIntegral := by change IsIntegral (Spec (.of k)); infer_instance
  pointsEquiv := Equiv.ofUnique _ _
  map_mul _ _ := Subsingleton.elim _ _
  basePoint := pointBase k
  abelJacobi := toUnit _
  pointsEquiv_abelJacobi _ _ := Subsingleton.elim _ _
  albanese A _ _ _ _ g hg := by
    refine ⟨η[A], ⟨inferInstance, ?_⟩, fun f ⟨hf, _⟩ ↦ ?_⟩
    · rw [← Category.id_comp g, ← toUnit_comp_pointBase k, Category.assoc, hg, Hom.one_def,
        toUnit_unique (toUnit (𝟙_ _)) (𝟙 _), Category.id_comp]
    · have h := hf.one_hom
      rwa [toUnit_unique η[𝟙_ (Over (Spec (.of k)))] (𝟙 _), Category.id_comp] at h

end Point

end NT.Witnesses.AlgebraicGeometry.Curve.Correspondence

