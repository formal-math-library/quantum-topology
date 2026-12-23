import Canon.Lemmas.StatementNotions.SatakeTorus.DeRhamDegree
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The crystal of a family of vector spaces on the rational points

A family `V` of vector spaces indexed by the rational points of the affine Grassmannian of a torus
gives a crystal: at a de Rham point over `R` it is the sum over `y` of `V y`, extended to the part
of `R` where the point has the value `y`.

## Main definitions

* `StatementNotions.SatakeTorus.crystalOfFamily`: the crystal.
* `StatementNotions.SatakeTorus.familyValueEquiv`: its values at the rational points.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry LanglandsStatement
open scoped TensorProduct DirectSum Classical

namespace StatementNotions.SatakeTorus

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  (V : TorusGrassmannianPoints k M → ModuleCat.{u} k) {R S : CommAlgCat.{u} k}

/-- The part of an algebra where a point has a given value. -/
abbrev degreePiece (z : DRPoint k M R) (y : TorusGrassmannianPoints k M) : Type u :=
  R ⧸ Ideal.span ({1 - degreeIdempotent z y} : Set R)

/-- The value at a point of the crystal of a family. -/
abbrev FamilyValue (z : DRPoint k M R) : Type u :=
  ⨁ y, degreePiece z y ⊗[k] V y

/-- The map of a member of a family into the value at a point. -/
def familyGen (z : DRPoint k M R) (y : TorusGrassmannianPoints k M) :
    V y →ₛₗ[algebraMap k R] FamilyValue V z where
  toFun v := DirectSum.lof R _ (fun y => degreePiece z y ⊗[k] V y) y (1 ⊗ₜ v)
  map_add' v v' := by rw [TensorProduct.tmul_add, map_add]
  map_smul' c v := by
    rw [← map_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul' c,
      TensorProduct.smul_tmul' (algebraMap k R c), algebraMap_smul]

theorem smul_familyGen (z : DRPoint k M R) (y : TorusGrassmannianPoints k M) (v : V y) :
    degreeIdempotent z y • familyGen V z y v = familyGen V z y v := by
  change _ • DirectSum.lof R _ _ y _ = DirectSum.lof R _ _ y _
  rw [← map_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
  refine congrArg _ (congrArg (· ⊗ₜ[k] v) ?_)
  exact (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton_self (1 - degreeIdempotent z y))).symm

variable {V} {z : DRPoint k M R} {P : Type u} [AddCommGroup P] [Module S P]

/-- The part of an algebra and a member of the family generate the summand. -/
theorem mk_tmul (y : TorusGrassmannianPoints k M) (r : R) (v : V y) :
    DirectSum.lof R _ (fun y => degreePiece z y ⊗[k] V y) y ((Ideal.Quotient.mk _ r) ⊗ₜ v) =
      r • familyGen V z y v := by
  change _ = r • DirectSum.lof R _ _ y _
  rw [← map_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
  rfl

/-- Semilinear maps out of a value agree when they agree on the members of the family. -/
theorem familyValue_ext {σ : R →+* S} {L L' : FamilyValue V z →ₛₗ[σ] P}
    (h : ∀ y v, L (familyGen V z y v) = L' (familyGen V z y v)) : L = L' := by
  refine LinearMap.ext fun x => ?_
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x x' hx hx' => rw [map_add, map_add, hx, hx']
  | of y x =>
    rw [← DirectSum.lof_eq_of R]
    induction x with
    | zero => rw [map_zero, map_zero, map_zero]
    | add x x' hx hx' => rw [map_add, map_add, map_add, hx, hx']
    | tmul s v =>
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
      rw [mk_tmul, LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, h]

variable (f : R →ₐ[k] S)

/-- The additive map of a semilinear map fixed by the idempotent. -/
def familyLiftPiece {y : TorusGrassmannianPoints k M} (φ : V y →ₛₗ[algebraMap k S] P)
    (hφ : ∀ v, f (degreeIdempotent z y) • φ v = φ v) : degreePiece z y →+ V y →+ P :=
  QuotientAddGroup.lift (Ideal.span ({1 - degreeIdempotent z y} : Set R)).toAddSubgroup
    (AddMonoidHom.mk' (fun r => AddMonoidHom.mk' (fun v => f r • φ v)
        fun v v' => by rw [map_add, smul_add])
      fun r r' => AddMonoidHom.ext fun v => by
        change f (r + r') • φ v = f r • φ v + f r' • φ v
        rw [map_add, add_smul])
    fun x hx => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      refine AddMonoidHom.ext fun v => ?_
      change f (b * (1 - degreeIdempotent z y)) • φ v = 0
      rw [map_mul, map_sub, map_one, mul_smul, sub_smul, one_smul, hφ, sub_self, smul_zero]

/-- The additive map on a summand of a semilinear map fixed by the idempotent. -/
def familyLiftOne {y : TorusGrassmannianPoints k M} (φ : V y →ₛₗ[algebraMap k S] P)
    (hφ : ∀ v, f (degreeIdempotent z y) • φ v = φ v) : degreePiece z y ⊗[k] V y →+ P :=
  TensorProduct.liftAddHom (familyLiftPiece f φ hφ) fun c s v => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
    change f (c • r) • φ v = f r • φ (c • v)
    rw [LinearMap.map_smulₛₗ, smul_smul, map_smul, Algebra.smul_def, mul_comm]

theorem familyLiftOne_smul {y : TorusGrassmannianPoints k M} (φ : V y →ₛₗ[algebraMap k S] P)
    (hφ : ∀ v, f (degreeIdempotent z y) • φ v = φ v) (r : R) (x : degreePiece z y ⊗[k] V y) :
    familyLiftOne f φ hφ (r • x) = f r • familyLiftOne f φ hφ x := by
  induction x with
  | zero => simp
  | add x x' hx hx' => rw [smul_add, map_add, map_add, hx, hx', smul_add]
  | tmul s v =>
    obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective s
    rw [TensorProduct.smul_tmul']
    change f (r * r') • φ v = f r • f r' • φ v
    rw [map_mul, mul_smul]

/-- **Semilinear maps fixed by the idempotents extend to the value of a family.** -/
def familyLift (φ : ∀ y, V y →ₛₗ[algebraMap k S] P)
    (hφ : ∀ y v, f (degreeIdempotent z y) • φ y v = φ y v) :
    FamilyValue V z →ₛₗ[f.toRingHom] P where
  toFun := DirectSum.toAddMonoid fun y => familyLiftOne f (φ y) (hφ y)
  map_add' := map_add _
  map_smul' r x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | add x x' hx hx' => rw [smul_add, map_add, map_add, hx, hx', smul_add]
    | of y x =>
      rw [← DirectSum.of_smul, DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of]
      exact familyLiftOne_smul f _ _ r x

theorem familyLift_gen (φ : ∀ y, V y →ₛₗ[algebraMap k S] P)
    (hφ : ∀ y v, f (degreeIdempotent z y) • φ y v = φ y v) (y : TorusGrassmannianPoints k M)
    (v : V y) : familyLift f φ hφ (familyGen V z y v) = φ y v := by
  change DirectSum.toAddMonoid (fun y => familyLiftOne f (φ y) (hφ y))
    (DirectSum.lof R _ _ y ((1 : degreePiece z y) ⊗ₜ[k] v)) = _
  rw [DirectSum.lof_eq_of, DirectSum.toAddMonoid_of]
  change f 1 • φ y v = φ y v
  rw [map_one, one_smul]

variable (V)

/-- The map between the values of a family along a map of points. -/
def familyTransition (f : R ⟶ S) {w : DRPoint k M S} (h : pullPoint f z = w) :
    FamilyValue V z →ₛₗ[f.hom.toRingHom] FamilyValue V w :=
  familyLift (V := V) (z := z) (P := FamilyValue V w) f.hom (familyGen V w) fun y v => by
    rw [map_degreeIdempotent, h]
    exact smul_familyGen V w y v

theorem familyTransition_gen (f : R ⟶ S) {w : DRPoint k M S} (h : pullPoint f z = w)
    (y : TorusGrassmannianPoints k M) (v : V y) :
    familyTransition V f h (familyGen V z y v) = familyGen V w y v :=
  familyLift_gen (V := V) (z := z) (P := FamilyValue V w) f.hom _ _ y v

theorem familyTransition_id (h : pullPoint (𝟙 R) z = z) (x : FamilyValue V z) :
    familyTransition V (𝟙 R) h x = x :=
  LinearMap.congr_fun (familyValue_ext (V := V) (z := z) (P := FamilyValue V z)
    (L' := { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl })
    fun y v => familyTransition_gen V (𝟙 R) h y v) x

theorem familyTransition_comp {T : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T) {w : DRPoint k M S}
    {w' : DRPoint k M T} (hf : pullPoint f z = w) (hg : pullPoint g w = w')
    (hfg : pullPoint (f ≫ g) z = w') (x : FamilyValue V z) :
    familyTransition V (f ≫ g) hfg x = familyTransition V g hg (familyTransition V f hf x) :=
  LinearMap.congr_fun (familyValue_ext
    (L' :=
      { toFun := fun x => familyTransition V g hg (familyTransition V f hf x)
        map_add' := fun x x' => by rw [map_add, map_add]
        map_smul' := fun r x => by rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ]; rfl })
    fun y v => (familyTransition_gen V (f ≫ g) hfg y v).trans
      ((congrArg (familyTransition V g hg) (familyTransition_gen V f hf y v)).trans
        (familyTransition_gen V g hg y v)).symm) x

/-- The map of modules along a map of points. -/
def familyRestrict (f : R ⟶ S) {w : DRPoint k M S} (h : pullPoint f z = w) :
    ModuleCat.of R (FamilyValue V z) ⟶
      (ModuleCat.restrictScalars f.hom.toRingHom).obj (ModuleCat.of S (FamilyValue V w)) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars f.hom.toRingHom).obj
      (ModuleCat.of S (FamilyValue V w)))
    { toFun := familyTransition V f h
      map_add' := map_add (familyTransition V f h)
      map_smul' := (familyTransition V f h).map_smulₛₗ }

/-- The family of modules over the de Rham points of a family of vector spaces. -/
def familyModules : PointModules (loopQuotient k (AddMonoidAlgebra k M)) where
  obj X := ModuleCat.of X.unop.unop.1 (FamilyValue V (R := X.unop.unop.1) X.unop.unop.2)
  map i := familyRestrict V i.unop.unop.1 i.unop.unop.2
  map_id X := ModuleCat.hom_ext <| LinearMap.ext fun x =>
    familyTransition_id V (R := X.unop.unop.1) (z := X.unop.unop.2) (𝟙 X : X ⟶ X).unop.unop.2 x
  map_comp i j := ModuleCat.hom_ext <| LinearMap.ext fun x =>
    familyTransition_comp V i.unop.unop.1 j.unop.unop.1 i.unop.unop.2 j.unop.unop.2
      (i ≫ j).unop.unop.2 x

/-- Semilinear maps out of a value factor uniquely through the maps along the maps of points. -/
theorem existsUnique_familyTransition (f : R ⟶ S) {w : DRPoint k M S} (h : pullPoint f z = w)
    (g : FamilyValue V z →ₛₗ[f.hom.toRingHom] P) :
    ∃! L : FamilyValue V w →ₗ[S] P, ∀ x, L (familyTransition V f h x) = g x := by
  let φ (y : TorusGrassmannianPoints k M) : V y →ₛₗ[algebraMap k S] P :=
    { toFun := fun v => g (familyGen V z y v)
      map_add' := fun v v' => by rw [map_add, map_add]
      map_smul' := fun c v => by
        rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ]
        exact congrArg (fun s : S => s • g (familyGen V z y v)) (f.hom.commutes c) }
  have hφ : ∀ y v, (AlgHom.id k S) (degreeIdempotent w y) • φ y v = φ y v := fun y v => by
    change degreeIdempotent w y • g (familyGen V z y v) = g (familyGen V z y v)
    rw [← h, ← map_degreeIdempotent]
    exact (g.map_smulₛₗ _ _).symm.trans (congrArg g (smul_familyGen V z y v))
  let L : FamilyValue V w →ₗ[S] P :=
    { toFun := familyLift (AlgHom.id k S) φ hφ
      map_add' := map_add (familyLift (AlgHom.id k S) φ hφ)
      map_smul' := (familyLift (AlgHom.id k S) φ hφ).map_smulₛₗ }
  refine ⟨L, fun x => ?_, fun L' hL => ?_⟩
  · exact LinearMap.congr_fun (familyValue_ext
      (L := L.comp (familyTransition V f h)) (L' := g) fun y v =>
        (congrArg L (familyTransition_gen V f h y v)).trans (familyLift_gen _ φ hφ y v)) x
  · refine familyValue_ext fun y v => ?_
    exact ((congrArg L' (familyTransition_gen V f h y v).symm).trans (hL _)).trans
      (familyLift_gen (AlgHom.id k S) φ hφ y v).symm

/-- **The crystal of a family of vector spaces on the rational points.** -/
def crystalOfFamily : Crystal (loopQuotient k (AddMonoidAlgebra k M)) :=
  ⟨familyModules V, isCartesian_of_existsUnique _ fun X Y i P hP hM g =>
    @existsUnique_familyTransition k _ M _ _ _ V X.unop.unop.1 Y.unop.unop.1 X.unop.unop.2 P hP hM
      i.unop.unop.1 Y.unop.unop.2 i.unop.unop.2 g⟩

/-! ### The values at the rational points -/

/-- The component at a rational point of a member of the family. -/
def familyComponent (y μ : TorusGrassmannianPoints k M) :
    V μ →ₛₗ[algebraMap k (CommAlgCat.of k k)] V y where
  toFun v := DirectSum.component k _ (fun μ => V μ) y (DirectSum.lof k _ _ μ v)
  map_add' v v' := by rw [map_add, map_add]
  map_smul' c v := by
    rw [map_smul, map_smul]
    rfl

theorem smul_familyComponent (y μ : TorusGrassmannianPoints k M) (v : V μ) :
    degreeIdempotent (constPoint (CommAlgCat.of k k) y) μ • familyComponent V y μ v =
      familyComponent V y μ v := by
  rcases eq_or_ne μ y with rfl | hne
  · rw [degreeIdempotent_constPoint]
    exact one_smul _ _
  · change _ • DirectSum.component k _ (fun μ => V μ) y (DirectSum.lof k _ _ μ v) =
      DirectSum.component k _ (fun μ => V μ) y (DirectSum.lof k _ _ μ v)
    rw [DirectSum.component.of, dif_neg hne]
    exact smul_zero _

/-- The projection of the value at a rational point to the member there. -/
def familyValueProj (y : TorusGrassmannianPoints k M) :
    FamilyValue V (constPoint (CommAlgCat.of k k) y) →ₗ[k] V y :=
  let L := familyLift (AlgHom.id k (CommAlgCat.of k k)) (familyComponent V y)
    (smul_familyComponent V y)
  { toFun := L
    map_add' := map_add L
    map_smul' := L.map_smulₛₗ }

theorem familyValueProj_gen (y μ : TorusGrassmannianPoints k M) (v : V μ) :
    familyValueProj V y (familyGen V _ μ v) =
      DirectSum.component k _ (fun μ => V μ) y (DirectSum.lof k _ _ μ v) :=
  familyLift_gen (AlgHom.id k (CommAlgCat.of k k)) _ _ μ v

/-- The inclusion of the member at a rational point in the value there. -/
def familyValueIncl (y : TorusGrassmannianPoints k M) :
    V y →ₗ[k] FamilyValue V (constPoint (CommAlgCat.of k k) y) where
  toFun := familyGen V (constPoint (CommAlgCat.of k k) y) y
  map_add' := map_add (familyGen V (constPoint (CommAlgCat.of k k) y) y)
  map_smul' c v := (familyGen V (constPoint (CommAlgCat.of k k) y) y).map_smulₛₗ c v

theorem familyValueIncl_proj (y : TorusGrassmannianPoints k M)
    (x : FamilyValue V (constPoint (CommAlgCat.of k k) y)) :
    familyValueIncl V y (familyValueProj V y x) = x := by
  let F := FamilyValue V (constPoint (CommAlgCat.of k k) y)
  let L : F →ₗ[CommAlgCat.of k k] F :=
    { toFun := fun x => familyValueIncl V y (familyValueProj V y x)
      map_add' := fun x x' => by rw [map_add, map_add]
      map_smul' := fun r x =>
        (congrArg (familyValueIncl V y) ((familyValueProj V y).map_smul r x)).trans
          ((familyValueIncl V y).map_smul r _) }
  have h : L = LinearMap.id := familyValue_ext (S := CommAlgCat.of k k) (V := V) (P := F)
    (z := constPoint (CommAlgCat.of k k) y) fun μ v => by
      change familyValueIncl V y (familyValueProj V y (familyGen V _ μ v)) = familyGen V _ μ v
      rw [familyValueProj_gen]
      rcases eq_or_ne μ y with rfl | hne
      · rw [DirectSum.component.lof_self]
        rfl
      · have h0 : degreeIdempotent (constPoint (CommAlgCat.of k k) y) μ = 0 :=
          degreeIdempotent_eq_zero _ fun p hp => hne (hp.symm.trans (degree_constPoint y p))
        rw [← smul_familyGen V _ μ v, h0, DirectSum.component.of, dif_neg hne, map_zero]
        exact (zero_smul _ _).symm
  exact LinearMap.congr_fun h x

/-- **The value of the crystal of a family at a rational point is the member there.** -/
def familyValueEquiv (y : TorusGrassmannianPoints k M) :
    V y ≃ₗ[k] FamilyValue V (constPoint (CommAlgCat.of k k) y) :=
  LinearEquiv.ofLinearMap (familyValueIncl V y) (familyValueProj V y)
    (LinearMap.ext (familyValueIncl_proj V y))
    (LinearMap.ext fun v => (familyValueProj_gen V y y v).trans
      (DirectSum.component.lof_self k (M := fun μ => V μ) y v))

/-- Every rational point of the de Rham functor is a rational point. -/
theorem exists_eq_constPoint (z : DRPoint k M (CommAlgCat.of k k)) :
    ∃ y, z = constPoint (CommAlgCat.of k k) y :=
  ⟨degree z (default : PrimeSpectrum k), eq_constPoint fun p =>
    congrArg (degree z) (Subsingleton.elim p _)⟩

/-- An algebra of finite type in which an idempotent is not zero has a rational point where it is
one. -/
theorem exists_pieceHom [IsAlgClosed k] [Algebra.FiniteType k R] {e : R}
    (he : IsIdempotentElem e) (hne : e ≠ 0) :
    Nonempty ((R ⧸ Ideal.span ({1 - e} : Set R)) →ₐ[k] k) := by
  have : Nontrivial (R ⧸ Ideal.span ({1 - e} : Set R)) := by
    refine Ideal.Quotient.nontrivial_iff.2 fun h => hne ?_
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 ((Ideal.eq_top_iff_one _).1 h)
    calc e = b * (1 - e) * e := by rw [hb, one_mul]
      _ = 0 := by rw [mul_assoc, he.one_sub_mul_self, mul_zero]
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (R ⧸ Ideal.span ({1 - e} : Set R))
  let _ := Ideal.Quotient.field m
  have : Algebra.FiniteType k (R ⧸ Ideal.span ({1 - e} : Set R)) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  have : Algebra.FiniteType k ((R ⧸ Ideal.span ({1 - e} : Set R)) ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  have := finite_of_finite_type_of_isJacobsonRing k ((R ⧸ Ideal.span ({1 - e} : Set R)) ⧸ m)
  exact ⟨(IsAlgClosed.lift (M := k) (S := (R ⧸ Ideal.span ({1 - e} : Set R)) ⧸ m)).comp
    (Ideal.Quotient.mkₐ k m)⟩

/-- **The crystal of a finite family of finite-dimensional spaces is holonomic with finite
support.** -/
theorem isFiniteHolonomic_crystalOfFamily [IsAlgClosed k]
    (hV : ∀ y, Module.Finite k (V y)) (hs : {y | Nontrivial (V y)}.Finite) :
    IsFiniteHolonomic k (AddMonoidAlgebra k M) (crystalOfFamily V) := by
  refine ⟨fun z => ?_, constPoint (CommAlgCat.of k k) '' {y | Nontrivial (V y)}, hs.image _,
    fun R _ z hz => ?_⟩
  · obtain ⟨y, rfl⟩ := exists_eq_constPoint z
    exact Module.Finite.equiv (familyValueEquiv V y)
  · suffices h : (LinearMap.id : FamilyValue V z →ₗ[R] FamilyValue V z) = 0 from
      (⟨fun x x' => (LinearMap.congr_fun h x).trans (LinearMap.congr_fun h x').symm⟩ :
        Subsingleton (FamilyValue V z))
    refine familyValue_ext (S := R) (V := V) (z := z) (P := FamilyValue V z) fun y v => ?_
    by_cases hy : Nontrivial (V y)
    · by_cases h0 : degreeIdempotent z y = 0
      · rw [← smul_familyGen V z y v, h0, zero_smul, map_zero, map_zero]
      · obtain ⟨g⟩ := exists_pieceHom (isIdempotentElem_degreeIdempotent z y) h0
        refine (hz (CommAlgCat.of k k) (Field.toIsField k) (inferInstanceAs (Module.Finite k k))
          (CommAlgCat.ofHom (g.comp (Ideal.Quotient.mkₐ k _))) _ ⟨y, hy, rfl⟩ ?_).elim
        refine Eq.trans (eq_constPoint fun p => ?_) (pullPoint_constPoint _ y).symm
        rw [degree_pullPoint]
        refine (degreeIdempotent_notMem_iff z y _).1 fun hp =>
          p.2.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
        have h1 : g (Ideal.Quotient.mk _ (degreeIdempotent z y)) = 1 := by
          rw [← map_one g]
          exact congrArg g (Ideal.Quotient.eq.2
            (Ideal.mem_span_singleton_self (1 - degreeIdempotent z y))).symm
        rw [← h1]
        exact hp
    · have := not_nontrivial_iff_subsingleton.1 hy
      rw [Subsingleton.elim v 0, map_zero, map_zero, map_zero]

end StatementNotions.SatakeTorus

end
