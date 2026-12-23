import Canon.Lemmas.StatementNotions.SatakeTorus.ArcFunctions
import Canon.Lemmas.StatementNotions.SatakeTorus.CrystalParts
import Canon.Lemmas.StatementNotions.SatakeTorus.Translates
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The arcs act trivially on the crystals on the affine Grassmannian of a torus

The arcs fix every coset, so the identity is an equivariant structure on each crystal.  In
characteristic zero it is the only one: the coordinates of the action at a rational point are
functions on the arcs that depend on reduced points alone, hence constants.

## Main results

* `StatementNotions.SatakeTorus.Equivariance.act_apply`: every equivariant structure is the identity.
* `StatementNotions.SatakeTorus.trivialEquivariance`: the identity structure.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement

namespace StatementNotions.SatakeTorus

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
  {A : Crystal (loopQuotient k (AddMonoidAlgebra k M))} {R S : CommAlgCat.{u} k}

theorem pullPoint_id (z : DRPoint k M R) : pullPoint (𝟙 R) z = z := by
  rw [pullPoint, redMap, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

theorem pullPoint_comp {T : CommAlgCat.{u} k} (f : R ⟶ S) (f' : S ⟶ T) (z : DRPoint k M R) :
    pullPoint (f ≫ f') z = pullPoint f' (pullPoint f z) := by
  rw [pullPoint, redMap, Functor.map_comp, Functor.map_comp_apply]

variable (A) in
/-- **The identity equivariant structure.** -/
def trivialEquivariance : Equivariance A where
  act h := A.congr (isTranslate_arc_iff.1 h)
  natural {R S} f _ _ y _ _ _ h h' _ hy hz v := by
    obtain rfl := isTranslate_arc_iff.1 h
    obtain rfl := isTranslate_arc_iff.1 h'
    rfl
  act_one _ _ := rfl
  act_mul h' h _ _ := by
    obtain rfl := isTranslate_arc_iff.1 h
    obtain rfl := isTranslate_arc_iff.1 h'
    rfl

/-! ### Arcs over the reduced quotient -/

/-- The arc over the reduced quotient of an arc. -/
abbrev redArc (g : ArcGroup k (AddMonoidAlgebra k M) R) :
    ArcGroup k (AddMonoidAlgebra k M) ((CommAlgCat.nilradicalReduction k).obj R) :=
  pointsMap k _ (PowerSeries.mapAlgHom (Ideal.Quotient.mkₐ k (nilradical R))) g

theorem map_redArc (f : R ⟶ S) (g : ArcGroup k (AddMonoidAlgebra k M) R) :
    (arcGroupFunctor k (AddMonoidAlgebra k M)).map (redMap f) (redArc g) =
      redArc (pointsMap k _ (PowerSeries.mapAlgHom f.hom) g) := by
  refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x => PowerSeries.ext fun n => ?_))
  rfl

variable [Module.Free ℤ M]

/-- Every arc over the reduced quotient lifts. -/
theorem redArc_surjective (R : CommAlgCat.{u} k) :
    Function.Surjective (redArc : ArcGroup k (AddMonoidAlgebra k M) R → _) := fun g => by
  let ρ : PowerSeries R →ₐ[k] PowerSeries (Red R) :=
    PowerSeries.mapAlgHom (Ideal.Quotient.mkₐ k (nilradical R))
  have hlift : ∀ u : (PowerSeries (Red R))ˣ, ∃ v : (PowerSeries R)ˣ,
      Units.map (ρ : PowerSeries R →* PowerSeries (Red R)) v = u := fun u => by
    obtain ⟨s, hs⟩ : ∃ s : PowerSeries R, ρ s = (u : PowerSeries (Red R)) := by
      refine ⟨PowerSeries.mk fun n => (Ideal.Quotient.mk_surjective
        (PowerSeries.coeff n (u : PowerSeries (Red R)))).choose, PowerSeries.ext fun n => ?_⟩
      change PowerSeries.coeff n ((PowerSeries.mk _).map (Ideal.Quotient.mk (nilradical R))) = _
      rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
      exact (Ideal.Quotient.mk_surjective (PowerSeries.coeff n (u : PowerSeries (Red R)))).choose_spec
    have hu : IsUnit s := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      have h : IsUnit (Ideal.Quotient.mk (nilradical R) (PowerSeries.constantCoeff s)) := by
        have h' := u.isUnit
        rw [← hs, PowerSeries.isUnit_iff_constantCoeff] at h'
        change IsUnit (PowerSeries.constantCoeff (s.map (Ideal.Quotient.mk (nilradical R)))) at h'
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
          PowerSeries.coeff_zero_eq_constantCoeff_apply] at h'
        exact h'
      obtain ⟨b, hb⟩ := h.exists_right_inv
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      have hn : IsNilpotent (PowerSeries.constantCoeff s * b - 1) :=
        mem_nilradical.1 (Ideal.Quotient.eq.1 hb)
      have hu' : IsUnit (PowerSeries.constantCoeff s * b) := by
        rw [← sub_add_cancel (PowerSeries.constantCoeff s * b) 1]
        exact hn.isUnit_add_one
      exact isUnit_of_mul_isUnit_left hu'
    exact ⟨hu.unit, Units.ext hs⟩
  choose v hv using hlift
  let b := Module.Free.chooseBasis ℤ M
  let χ := charactersEval k M (PowerSeries (Red R)) g
  let L : M →ₗ[ℤ] Additive (PowerSeries R)ˣ :=
    b.constr ℤ fun i => Additive.ofMul (v (χ (Multiplicative.ofAdd (b i))))
  obtain ⟨g', hg'⟩ := (charactersEval_bijective k M (PowerSeries R)).2
    (AddMonoidHom.toMultiplicativeLeft L.toAddMonoidHom)
  refine ⟨g', (charactersEval_bijective k M (PowerSeries (Red R))).1 ?_⟩
  refine (charactersEval_pointsMap k M ρ g').trans ?_
  rw [hg']
  apply MonoidHom.toAdditiveRight.injective
  refine AddMonoidHom.toIntLinearMap_injective (b.ext fun i => ?_)
  change Additive.ofMul (Units.map (ρ : PowerSeries R →* PowerSeries (Red R))
    (Additive.toMul (L (b i)))) = Additive.ofMul (χ (Multiplicative.ofAdd (b i)))
  rw [b.constr_basis]
  exact congrArg Additive.ofMul (hv _)

variable [Module.Finite ℤ M]

/-! ### The coordinates of the value at a rational point -/

variable (A) in
/-- Coordinates on the values at the points with one value. -/
theorem exists_coordinates (y : TorusGrassmannianPoints k M) :
    ∃ (ι : Type u) (L : ∀ R : CommAlgCat.{u} k, A.value R (constPoint R y) →ₗ[R] (ι →₀ R)),
      (∀ R, Function.Injective (L R)) ∧ ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) x i,
        L S (A.transition f (pullPoint_constPoint f y) x) i = f.hom (L R x i) := by
  let b := Module.Basis.ofVectorSpace k (rationalValue A y)
  let g (R : CommAlgCat.{u} k) :
      rationalValue A y →ₛₗ[(scalarMap R).hom.toRingHom] (Module.Basis.ofVectorSpaceIndex k
        (rationalValue A y) →₀ R) :=
    { toFun := fun v => Finsupp.mapRange (algebraMap k R) (map_zero _) (b.repr v)
      map_add' := fun v v' => by
        rw [map_add, Finsupp.mapRange_add (map_add _)]
      map_smul' := fun c v => Finsupp.ext fun i => by
        rw [show b.repr (c • v) = c • b.repr v from map_smul b.repr c v]
        simp
        exact (Algebra.smul_def c _).symm }
  let L (R : CommAlgCat.{u} k) := A.desc (scalarMap R) (pullPoint_constPoint (scalarMap R) y) (g R)
  let J (R : CommAlgCat.{u} k) : _ →ₗ[R] A.value R (constPoint R y) :=
    Finsupp.linearCombination R fun i => constTransition A R y (b i)
  have hJ : ∀ R x, J R (L R x) = x := fun R => LinearMap.congr_fun
    (A.ext_transition (scalarMap R) (pullPoint_constPoint (scalarMap R) y)
      (L := (J R).comp (L R)) (L' := LinearMap.id) fun v => by
        change J R (L R (constTransition A R y v)) = constTransition A R y v
        rw [show L R (constTransition A R y v) = g R v from A.desc_transition _ _ _ v]
        change Finsupp.linearCombination R _
          (Finsupp.mapRange (algebraMap k R) (map_zero _) (b.repr v)) = _
        conv_rhs => rw [← b.linearCombination_repr v]
        induction b.repr v using Finsupp.induction_linear with
        | zero =>
          simp
          exact (map_zero (constTransition A R y)).symm
        | add a a' ha ha' =>
          rw [Finsupp.mapRange_add (map_add _), map_add, map_add, ha, ha', map_add]
        | single i c =>
          rw [Finsupp.mapRange_single, Finsupp.linearCombination_single,
            Finsupp.linearCombination_single, LinearMap.map_smulₛₗ]
          rfl)
  have hL : ∀ R i, L R (constTransition A R y (b i)) = Finsupp.single i 1 := fun R i => by
    rw [show L R (constTransition A R y (b i)) = g R (b i) from A.desc_transition _ _ _ _]
    change Finsupp.mapRange (algebraMap k R) (map_zero _) (b.repr (b i)) = _
    rw [b.repr_self, Finsupp.mapRange_single, map_one]
  refine ⟨_, L, fun R x x' h => by rw [← hJ R x, h, hJ R x'], fun {R S} f x i => ?_⟩
  have key : ∀ l, L S (A.transition f (pullPoint_constPoint f y) (J R l)) =
      Finsupp.mapRange f.hom (map_zero _) l := fun l => by
    induction l using Finsupp.induction_linear with
    | zero =>
      simp
      exact (congrArg (L S) (map_zero (A.transition f _))).trans (map_zero _)
    | add a a' ha ha' => rw [map_add, map_add, map_add, ha, ha', Finsupp.mapRange_add (map_add _)]
    | single j r =>
      rw [Finsupp.linearCombination_single, LinearMap.map_smulₛₗ, map_smul, Finsupp.mapRange_single]
      rw [show A.transition f (pullPoint_constPoint f y) (constTransition A R y (b j)) =
        constTransition A S y (b j) from (A.transition_comp _ f _ _ (pullPoint_constPoint _ y) _).symm.trans
          (A.transition_congr (CommAlgCat.hom_ext (Subsingleton.elim _ _)) _ _ _), hL]
      simp
  have := congrArg (fun l => l i) (key (L R x))
  rw [hJ] at this
  exact this

variable [CharZero k] (E : Equivariance A)

/-- The arcs fix the value at a point with one value. -/
theorem Equivariance.act_const (y : TorusGrassmannianPoints k M)
    {g : ArcGroup k (AddMonoidAlgebra k M) (Red R)}
    (h : IsTranslate (ArcGroup.toLoopGroup k _ _ g) (constPoint R y) (constPoint R y))
    (v : rationalValue A y) : E.act h (constTransition A R y v) = constTransition A R y v := by
  have hfix : ∀ (R : CommAlgCat.{u} k) (g : ArcGroup k (AddMonoidAlgebra k M) (Red R)),
      IsTranslate (ArcGroup.toLoopGroup k _ _ g) (constPoint R y) (constPoint R y) :=
    fun R g => isTranslate_arc_iff.2 rfl
  let X (R : CommAlgCat.{u} k) (g : ArcGroup k (AddMonoidAlgebra k M) (Red R)) :
      A.value R (constPoint R y) := E.act (hfix R g) (constTransition A R y v)
  have hXf : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) (g : ArcGroup k (AddMonoidAlgebra k M) (Red R)),
      A.transition f (pullPoint_constPoint f y) (X R g) =
        X S ((arcGroupFunctor k (AddMonoidAlgebra k M)).map (redMap f) g) := fun {R S} f g => by
    refine (E.natural f (hfix R g) (hfix S _) rfl (pullPoint_constPoint f y)
      (pullPoint_constPoint f y) _).symm.trans (congrArg (E.act (hfix S _)) ?_)
    exact (A.transition_comp _ f _ _ (pullPoint_constPoint _ y) v).symm.trans
      (A.transition_congr (CommAlgCat.hom_ext (Subsingleton.elim _ _)) _ _ v)
  obtain ⟨ι, L, hinj, hnat⟩ := exists_coordinates A y
  have hconst : X R g = X R 1 := by
    obtain ⟨g, rfl⟩ := redArc_surjective R g
    refine hinj R (Finsupp.ext fun i => ?_)
    let P (R : CommAlgCat.{u} k) (g : ArcGroup k (AddMonoidAlgebra k M) R) : R :=
      L R (X R (redArc g)) i
    have hf : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) g,
        f.hom (P R g) = L S (X S ((arcGroupFunctor k _).map (redMap f) (redArc g))) i :=
      fun {R S} f g => by rw [← hXf]; exact (hnat f _ i).symm
    have hP : IsNaturalArcFunction P := fun R S f g => by
      rw [hf, map_redArc]
    have hr : IsReducedArcFunction P := fun R S f f' h g => by rw [hf, hf, h]
    have h := eq_apply_one hP hr R g
    change L R (X R (redArc g)) i = L R (X R (redArc 1)) i at h
    rwa [show redArc (1 : ArcGroup k (AddMonoidAlgebra k M) R) = 1 from map_one _] at h
  exact hconst.trans (E.act_one (hfix R 1) _)

/-- **The arcs act by the identity.** -/
theorem Equivariance.act_apply {g : ArcGroup k (AddMonoidAlgebra k M) (Red R)} {y z : DRPoint k M R}
    (h : IsTranslate (ArcGroup.toLoopGroup k _ _ g) y z) (x : A.value R y) :
    E.act h x = A.congr (isTranslate_arc_iff.1 h) x := by
  obtain rfl := isTranslate_arc_iff.1 h
  refine LinearMap.congr_fun (f := (E.act h).toLinearMap) (g := LinearMap.id)
    (part_ext A fun a v => ?_) x
  refine eq_part A (x := E.act h (part A y a v)) ?_ ?_
  · rw [← map_smul, smul_part]
  · let f := pieceMap R (degreeIdempotent y a)
    refine (E.natural f h (isTranslate_arc_iff.2 rfl) rfl (pullPoint_pieceMap y a)
      (pullPoint_pieceMap y a) (part A y a v)).symm.trans ?_
    rw [transition_part]
    exact E.act_const a _ v

/-- **An equivariant structure is unique.** -/
instance : Subsingleton (Equivariance A) :=
  ⟨fun E E' => by
    have h : @E.act = @E'.act := by
      funext R g y z h
      exact LinearEquiv.ext fun x => (E.act_apply h x).trans (E'.act_apply h x).symm
    cases E
    cases E'
    subst h
    rfl⟩

end StatementNotions.SatakeTorus

end
