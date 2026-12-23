import Canon.Lemmas.StatementNotions.WebsterWilliamson.CircleBundle
import Canon.Lemmas.StatementNotions.WebsterWilliamson.GysinSequence
import Canon.Lemmas.StatementNotions.WebsterWilliamson.LineSpace

/-!
# The circle bundle of a map to the projective space

For a map to the space of lines in Hilbert space, the unit vectors in the lines form a circle
bundle.
-/

universe w

open Set Topology

noncomputable section

namespace WebsterWilliamson

variable {X : Type*} [TopologicalSpace X]

/-- The unit vectors in a line that depends on a parameter. -/
def CircleBundle (l : C(X, Line)) : Type _ := {z : X × UnitVector // z.2.line = l z.1}

namespace CircleBundle

variable {l : C(X, Line)}

instance : TopologicalSpace (CircleBundle l) := instTopologicalSpaceSubtype

instance [T2Space X] : T2Space (CircleBundle l) := inferInstanceAs (T2Space (Subtype _))

/-- The parameter of a unit vector. -/
def base : C(CircleBundle l, X) := ⟨fun z ↦ z.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- The unit vector. -/
def vector : C(CircleBundle l, UnitVector) :=
  ⟨fun z ↦ z.1.2, continuous_snd.comp continuous_subtype_val⟩

instance : MulAction Circle (CircleBundle l) where
  smul c z := ⟨(z.1.1, c • z.1.2), (UnitVector.line_smul _ _).trans z.2⟩
  one_smul z := Subtype.ext (Prod.ext rfl (one_smul Circle z.1.2))
  mul_smul c c' z := Subtype.ext (Prod.ext rfl (mul_smul c c' z.1.2))

instance : ContinuousSMul Circle (CircleBundle l) where
  continuous_smul := Continuous.subtype_mk ((base.continuous.comp continuous_snd).prodMk
    (continuous_fst.smul (vector.continuous.comp continuous_snd))) _

theorem eq_one_of_smul_eq {c : Circle} {z : CircleBundle l} (h : c • z = z) : c = 1 :=
  UnitVector.eq_one_of_smul_eq (congrArg vector h)

theorem base_eq_iff (z z' : CircleBundle l) : base z = base z' ↔ ∃ c : Circle, z' = c • z := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ rfl⟩
  obtain ⟨c, hc⟩ := (UnitVector.line_eq_iff z.1.2 z'.1.2).1
    (z.2.trans ((congrArg l h).trans z'.2.symm))
  exact ⟨c, Subtype.ext (Prod.ext h.symm hc)⟩

theorem base_surjective : Function.Surjective (base : CircleBundle l → X) := fun x ↦ by
  obtain ⟨ξ, hξ⟩ := UnitVector.line_surjective (l x)
  exact ⟨⟨(x, ξ), hξ⟩, rfl⟩

theorem isClosedMap_base : IsClosedMap (base : CircleBundle l → X) := by
  refine isClosedMap_of_compact_family (K := Circle) fun x ↦ ?_
  obtain ⟨N, hN, s, hs, hs'⟩ := UnitVector.exists_local_unitVector (l x)
  let σ (y : l ⁻¹' N) : CircleBundle l := ⟨(y.1, s ⟨l y, y.2⟩), hs' _⟩
  have hσ : Continuous σ := (continuous_subtype_val.prodMk (hs.comp
    ((l.continuous.comp continuous_subtype_val).subtype_mk _))).subtype_mk _
  refine ⟨l ⁻¹' N, l.continuous.continuousAt hN, fun y c ↦ c • σ y,
    continuous_snd.smul (hσ.comp continuous_fst), fun y ↦ ?_⟩
  ext z
  rw [mem_preimage, mem_singleton_iff, mem_range]
  exact eq_comm.trans ((base_eq_iff (σ y) z).trans (exists_congr fun c ↦ eq_comm))

end CircleBundle

open CategoryTheory TopCat.Sheaf.Microlocal StatementNotions.WebsterWilliamson

/-- The space of lines is a free quotient of the unit vectors by the circle. -/
theorem isFreeQuotient_line : IsFreeQuotient Circle (TopCat.ofHom UnitVector.line) where
  surjective := UnitVector.line_surjective
  isClosedMap := UnitVector.isClosedMap_line
  free _ _ := UnitVector.eq_one_of_smul_eq
  apply_eq_iff := UnitVector.line_eq_iff

variable {X : TopCat.{0}}

/-- The projection of the circle bundle of a map to the lines. -/
abbrev circleProj (l : C(X, Line)) : TopCat.of (CircleBundle l) ⟶ X :=
  TopCat.ofHom CircleBundle.base

/-- The circle bundle of a map to the lines is a free quotient by the circle. -/
theorem isFreeQuotient_circleProj (l : C(X, Line)) : IsFreeQuotient Circle (circleProj l) where
  surjective := CircleBundle.base_surjective
  isClosedMap := CircleBundle.isClosedMap_base
  free _ _ := CircleBundle.eq_one_of_smul_eq
  apply_eq_iff := CircleBundle.base_eq_iff

variable {k : Type} [CommRing k]
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) X)]

/-- The Euler class of the circle bundle of a map is the inverse image of that of the unit vectors
over their lines. -/
theorem hasEulerClass_circleProj [T2Space X] (l : C(X, Line))
    {x : CohomologyClass k (TopCat.of Line) 2}
    (hx : HasEulerClass (TopCat.ofHom UnitVector.line) x) :
    HasEulerClass (circleProj l) (pullClass (TopCat.ofHom l) x) := by
  have w : circleProj l ≫ TopCat.ofHom l =
      TopCat.ofHom CircleBundle.vector ≫ TopCat.ofHom UnitVector.line :=
    TopCat.hom_ext (ContinuousMap.ext fun z ↦ z.2.symm)
  refine hx.baseChange w (isIso_baseChange_app_of_isClosedMap w UnitVector.isClosedMap_line
    CircleBundle.isClosedMap_base (isFreeQuotient_circleProj l).isCompact_fibre
    (fun y z hz z' hz' h ↦ ?_) (fun y ξ hξ ↦ ⟨⟨(y, ξ), hξ⟩, rfl, rfl⟩) _)
  exact Subtype.ext (Prod.ext (Eq.trans hz hz'.symm) h)

end WebsterWilliamson
