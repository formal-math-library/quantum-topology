import Canon.Lemmas.StatementNotions.WebsterWilliamson.LineIsometries
import Canon.Lemmas.StatementNotions.WebsterWilliamson.PolynomialCohomology

/-!
# The cohomology of spaces of isometries between lines

The isometries between the lines of two tuples identify the classes of these lines.  If the
cohomology ring of the base is polynomial in the classes of all lines, that of the isometries is
polynomial in the classes of the lines of one tuple.
-/

universe w

open CategoryTheory InnerProductSpace TopCat.Sheaf.Microlocal StatementNotions.WebsterWilliamson

open scoped lp

noncomputable section

namespace WebsterWilliamson.LineIsometries

attribute [local instance] sheafLinear endGRing endGAlgebra

section Spaces

variable {X ι : Type*} [TopologicalSpace X] {ℓ m : ι → C(X, Line)}

/-- An isometry takes a unit vector to a unit vector, and is determined by both. -/
theorem exists_apply_eq (z : LineIsometries ℓ m) {i : ι} {u : UnitVector}
    (hu : u.line = ℓ i (base z)) :
    ∃ v : UnitVector, v.1 = z.1.2 i u.1 ∧ v.line = m i (base z) ∧ u.isometry v = z.1.2 i := by
  obtain ⟨u', v, hu', hv, hz⟩ := z.2 i
  obtain ⟨c, rfl⟩ := (UnitVector.line_eq_iff u' u).1 (hu'.trans hu.symm)
  refine ⟨c • v, ?_, (UnitVector.line_smul c v).trans hv, ?_⟩
  · rw [hz, UnitVector.coe_smul, UnitVector.coe_smul, map_smul, UnitVector.isometry_apply]
  · rw [hz, UnitVector.isometry_smul_left, UnitVector.isometry_smul_right, smul_smul,
      ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_smul]

/-- The image of a unit vector under an isometry. -/
def apply (z : LineIsometries ℓ m) {i : ι} {u : UnitVector} (hu : u.line = ℓ i (base z)) :
    UnitVector :=
  ⟨z.1.2 i u.1, by obtain ⟨v, hv, -⟩ := exists_apply_eq z hu; rw [← hv, v.2]⟩

/-- The image of a unit vector lies in the corresponding line of the second tuple. -/
theorem line_apply (z : LineIsometries ℓ m) {i : ι} {u : UnitVector}
    (hu : u.line = ℓ i (base z)) : (apply z hu).line = m i (base z) := by
  obtain ⟨v, hv, hv', -⟩ := exists_apply_eq z hu
  exact (congrArg UnitVector.line (Subtype.ext hv.symm)).trans hv'

/-- An isometry is determined by the image of a unit vector. -/
theorem isometry_apply (z : LineIsometries ℓ m) {i : ι} {u : UnitVector}
    (hu : u.line = ℓ i (base z)) : u.isometry (apply z hu) = z.1.2 i := by
  obtain ⟨v, hv, -, hv'⟩ := exists_apply_eq z hu
  exact (congrArg u.isometry (Subtype.ext hv.symm)).trans hv'

/-- Isometries between the lines of two tuples, with unit vectors in the lines of the first one, are
the same as unit vectors in all these lines. -/
def unitVectorsHomeomorph (ℓ : ι ⊕ ι → C(X, Line)) :
    UnitVectors (fun i ↦ (ℓ (.inl i)).comp
      (base (ℓ := fun i ↦ ℓ (.inl i)) (m := fun i ↦ ℓ (.inr i)))) ≃ₜ UnitVectors ℓ where
  toFun z := ⟨(base z.1.1, Sum.elim z.1.2 fun i ↦ apply z.1.1 (z.2 i)),
    Sum.rec z.2 fun i ↦ line_apply z.1.1 (z.2 i)⟩
  invFun z := ⟨(⟨(z.1.1, fun i ↦ (z.1.2 (.inl i)).isometry (z.1.2 (.inr i))),
    fun i ↦ ⟨_, _, z.2 _, z.2 _, rfl⟩⟩, fun i ↦ z.1.2 (.inl i)), fun i ↦ z.2 _⟩
  left_inv z := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl
    (funext fun i ↦ isometry_apply z.1.1 (z.2 i)))) rfl)
  right_inv z := Subtype.ext (Prod.ext rfl (funext (Sum.rec (fun _ ↦ rfl)
    fun i ↦ Subtype.ext (UnitVector.isometry_apply _ _))))
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (base.continuous.comp (by fun_prop))
      (continuous_pi (Sum.rec (fun i ↦ ?_) fun i ↦ Continuous.subtype_mk ?_ _))) _
    · dsimp only [Sum.elim_inl]
      fun_prop
    · have h : Continuous fun z : UnitVectors fun i ↦ (ℓ (.inl i)).comp
          (base (ℓ := fun i ↦ ℓ (.inl i)) (m := fun i ↦ ℓ (.inr i))) ↦ z.1.1.1.2 i := by
        fun_prop
      exact h.clm_apply (UnitVector.continuous_val.comp (by fun_prop))
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk (Continuous.prodMk
      (by fun_prop) (continuous_pi fun i ↦ ?_)) _) (by fun_prop)) _
    exact continuous_rankOne (UnitVector.continuous_val.comp (by fun_prop))
      (UnitVector.continuous_val.comp (by fun_prop))

end Spaces

variable {X : TopCat.{0}} {ι : Type}

/-- Two families of lines are homotopic if a family of operators restricts to isometries between
them. -/
theorem homotopic_of_operator {f g : C(X, Line)} (T : C(X, ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)))
    (hT : ∀ x, ∀ u : UnitVector, u.line = f x → ∃ v : UnitVector, v.1 = T x u.1 ∧ v.line = g x) :
    g.Homotopic f := by
  have hT' (y : CircleBundle f) : ‖T y.1.1 y.1.2.1‖ = 1 := by
    obtain ⟨v, hv, -⟩ := hT y.1.1 y.1.2 y.2
    rw [← hv, v.2]
  let v : C(CircleBundle f, UnitVector) := ⟨fun y ↦ ⟨_, hT' y⟩,
    ((T.continuous.comp CircleBundle.base.continuous).clm_apply (UnitVector.continuous_val.comp
      CircleBundle.vector.continuous)).subtype_mk _⟩
  refine homotopic_of_isometry (isFreeQuotient_circleProj f).isOpenQuotientMap (u := v)
    (v := CircleBundle.vector) (fun y ↦ ?_) (fun y ↦ y.2.symm) fun y y' h ↦ ?_
  · obtain ⟨w, hw, hw'⟩ := hT y.1.1 y.1.2 y.2
    exact hw'.symm.trans (congrArg UnitVector.line (Subtype.ext hw))
  · obtain ⟨c, rfl⟩ := (CircleBundle.base_eq_iff y y').1 h
    exact ⟨c, Subtype.ext (map_smul (T y.1.1) (c : ℂ) y.1.2.1), rfl⟩

/-- The isometries make the two tuples of lines homotopic. -/
theorem homotopic_comp_base (ℓ m : ι → C(X, Line)) (i : ι) :
    ((m i).comp (base (ℓ := ℓ) (m := m))).Homotopic ((ℓ i).comp base) :=
  homotopic_of_operator (X := TopCat.of (LineIsometries ℓ m)) ⟨fun z ↦ z.1.2 i, by fun_prop⟩
    fun z _ hu ↦ ⟨apply z hu, rfl, line_apply z hu⟩

variable {k : Type} [CommRing k]
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) X)]
  {x : CohomologyClass k (TopCat.of Line) 2}

/-- The isometries identify the classes of the two tuples of lines. -/
theorem pullClass_base_eq [T2Space X] (ℓ m : ι → C(X, Line)) (i : ι) :
    pullClass (TopCat.ofHom (base (ℓ := ℓ) (m := m))) (pullClass (TopCat.ofHom (m i)) x) =
      pullClass (TopCat.ofHom base) (pullClass (TopCat.ofHom (ℓ i)) x) :=
  (pullClass_comp (TopCat.ofHom base) (TopCat.ofHom (m i)) x).symm.trans
    ((pullClass_eq_of_homotopic (X := TopCat.of (LineIsometries ℓ m))
      (homotopic_comp_base ℓ m i) x).trans
        (pullClass_comp (TopCat.ofHom base) (TopCat.ofHom (ℓ i)) x))

/-- **The cohomology ring of the isometries.** It is polynomial in the classes of the lines of the
first tuple. -/
theorem exists_algEquiv_cohomologyRing [T2Space X] [Finite ι]
    (hx : HasEulerClass (TopCat.ofHom UnitVector.line) x) (ℓ : ι ⊕ ι → C(X, Line))
    [ContractibleSpace (UnitVectors ℓ)] :
    ∃ e : MvPolynomial ι k ≃ₐ[k] CohomologyRing k
        (TopCat.of (LineIsometries (fun i ↦ ℓ (.inl i)) fun i ↦ ℓ (.inr i))),
      ∀ i, e (.X i) = DirectSum.of _ 2
        (pullClass (TopCat.ofHom base) (pullClass (TopCat.ofHom (ℓ (.inl i))) x)) := by
  have := (unitVectorsHomeomorph ℓ).contractibleSpace
  have h := StatementNotions.WebsterWilliamson.exists_algEquiv_cohomologyRing hx
    (X := TopCat.of (LineIsometries (fun i ↦ ℓ (.inl i)) fun i ↦ ℓ (.inr i)))
    fun i ↦ (ℓ (.inl i)).comp base
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun i ↦ (he i).trans (congrArg _ (pullClass_comp (TopCat.ofHom base)
    (TopCat.ofHom (ℓ (.inl i))) x))⟩

end WebsterWilliamson.LineIsometries
