import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.DualHomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Twist
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.MixedSheaves
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.RationalComplex
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Twist
import Canon.StatementNotions.WebsterWilliamson.HalfTwist
import Canon.StatementNotions.WebsterWilliamson.WeightsSystem

/-!
# The weights of half Tate twists

A half Tate twist lowers the weights of a complex by one, and a shift raises them by one. So the
functor `⟨d⟩ = [d](d/2)` keeps the weights.

## Main results

* `WebsterWilliamson.IsPointwisePure.unitTwist`: the weight of a twist of a pointwise pure sheaf.
* `WebsterWilliamson.Weil.nonempty_dualHomology_unitTwist_iso`: the dual of a twist.
* `WebsterWilliamson.Weil.HasWeightLE.twistShift`, `WebsterWilliamson.Weil.HasWeightGE.twistShift`
-/

open CategoryTheory Limits DerivedCategory Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]

section Linear

variable {R : Type} [CommRing R]

private lemma smul_comp_smul {C : Type*} [Category* C] [Preadditive C] [Linear R C] {X Y Z : C}
    (c d : R) (f : X ⟶ Y) (g : Y ⟶ Z) : (c • f) ≫ (d • g) = (c * d) • (f ≫ g) := by
  rw [Linear.smul_comp, Linear.comp_smul, smul_smul]

private lemma limMap_smul {A B : ℕᵒᵖ ⥤ ModuleCat.{0} R} (c : R) (φ : A ⟶ B) :
    limMap (c • φ) = c • limMap φ :=
  limit.hom_ext fun m ↦ by
    rw [limMap_π, Linear.smul_comp, limMap_π]
    exact Linear.comp_smul ..

end Linear

section Stalks

variable [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

theorem sheafFiber_map_smul (P : (lisseEtaleTopology S F).Point)
    {A B : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} (c : R) (φ : A ⟶ B) :
    P.sheafFiber.map (c • φ) = c • P.sheafFiber.map φ := by
  ext x
  obtain ⟨p, y, s, rfl⟩ := P.toPresheafFiber_jointly_surjective (P := A.obj) x
  have h (φ : A ⟶ B) := P.toPresheafFiber_naturality_apply φ.hom p y s
  exact (h (c • φ)).trans ((map_smul (P.toPresheafFiber p y B.obj).hom c _).trans
    (congrArg (c • ·) (h φ).symm))

variable (u : Rˣ) (V : WeilSystem S F R)

theorem stalkFrobenius_unitTwist (P : (lisseEtaleTopology S F).Point) :
    stalkFrobenius ((Weil.unitTwist S F u).obj V) P = (u : R) • stalkFrobenius V P := by
  ext m : 2
  exact (congrArg (_ ≫ ·) (sheafFiber_map_smul P (u : R) (V.obj.str.app m))).trans
    (Linear.comp_smul ..)

theorem stalkFrobeniusPow_unitTwist : ∀ (n : ℕ) (P : (lisseEtaleTopology S F).Point),
    stalkFrobeniusPow ((Weil.unitTwist S F u).obj V) n P =
      ((u ^ n : Rˣ) : R) • stalkFrobeniusPow V n P
  | 0, P => ((congrArg (· • stalkFrobeniusPow V 0 P) (congrArg Units.val (pow_zero u))).trans
      (one_smul R _)).symm
  | n + 1, P => (congrArg₂ (· ≫ ·) (stalkFrobeniusPow_unitTwist n (frobeniusPoint P))
      (stalkFrobenius_unitTwist u V P)).trans ((smul_comp_smul ..).trans
        (congrArg (· • stalkFrobeniusPow V (n + 1) P) (congrArg Units.val (pow_succ u n).symm)))

/-- The action of `F_(q ^ n)^*` on the stalks of a twist. -/
theorem pointFrobenius_unitTwist {P : (lisseEtaleTopology S F).Point} {n : ℕ}
    (f : frobeniusPoint^[n] P ≅ P) : pointFrobenius ((Weil.unitTwist S F u).obj V) f =
      ((u ^ n : Rˣ) : R) • pointFrobenius V f :=
  (congrArg (fun φ ↦ limMap (Functor.whiskerLeft V.obj.a f.hom.sheafFiber ≫ φ))
    (stalkFrobeniusPow_unitTwist u V n P)).trans ((congrArg limMap (Linear.comp_smul ..)).trans
      (limMap_smul ..))

end Stalks

/-- The eigenvalues of the multiple of an endomorphism by a unit. -/
theorem hasEigenvalue_of_units_smul {O K : Type} [CommRing O] [Field K] [Algebra O K]
    {M : ModuleCat.{0} O} (c : Oˣ) {φ ψ : M ⟶ M} (h : ψ = (c : O) • φ) {α : K}
    (hα : Module.End.HasEigenvalue (LinearMap.baseChange K (M := M) (N := M) ψ.hom) α) :
    Module.End.HasEigenvalue (LinearMap.baseChange K (M := M) (N := M) φ.hom)
      ((algebraMap O K c)⁻¹ * α) := by
  subst h
  obtain ⟨x, hx⟩ := hα.exists_hasEigenvector
  have hc : algebraMap O K c ≠ 0 := (c.isUnit.map (algebraMap O K)).ne_zero
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := x)
    ⟨Module.End.mem_eigenspace_iff.2 ?_, hx.2⟩
  rw [mul_smul, ← hx.apply_eq_smul, ModuleCat.hom_smul, LinearMap.baseChange_smul,
    LinearMap.smul_apply, ← algebraMap_smul K (c : O), inv_smul_smul₀ hc]

section Pure

variable [IsAlgClosure k F] {O : Type} [CommRing O] [IsDomain O] [CharZero O] {r : Oˣ}
  (hr : (r : O) ^ 2 = Nat.card k) {V : WeilSystem S F O} {v : ℤ}

include hr

/-- The weight of a twist by a power of a square root of the number of elements of the finite
field. -/
theorem IsPointwisePure.unitTwist (h : IsPointwisePure V v) (d : ℤ) :
    IsPointwisePure ((Weil.unitTwist S F (r ^ d)).obj V) (v + d) := by
  intro P n f hn α hα
  let K := AlgebraicClosure (FractionRing O)
  have hα' := h P n f hn _ (hasEigenvalue_of_units_smul ((r ^ d) ^ n)
    (pointFrobenius_unitTwist (r ^ d) V f) hα)
  obtain ⟨hq, hr'⟩ := pos_and_algebraMap_sq_eq K hr
  have hr₁ : (algebraMap O K r ^ n) ^ 2 = (Nat.card k ^ n : ℕ) := by
    rw [← pow_mul, mul_comm, pow_mul, hr', Nat.cast_pow]
  have h₁ := isWeilNumber_zpow_mul (pow_pos hq n) hr₁ hα' d
  have hc : algebraMap O K ((r ^ d) ^ n : Oˣ) = (algebraMap O K r ^ n) ^ d := by
    rw [← zpow_natCast, ← zpow_mul, algebraMap_units_zpow, mul_comm, zpow_mul, zpow_natCast]
  have hc₀ : algebraMap O K ((r ^ d) ^ n : Oˣ) ≠ 0 :=
    (((r ^ d) ^ n : Oˣ).isUnit.map (algebraMap O K)).ne_zero
  rwa [← hc, mul_inv_cancel_left₀ hc₀] at h₁

/-- The weights of a twist of a mixed sheaf. -/
theorem HasPointwiseWeights.unitTwist {U U' : Set ℤ} (h : HasPointwiseWeights V U) {d : ℤ}
    (hU : ∀ u ∈ U, u + d ∈ U') :
    HasPointwiseWeights ((Weil.unitTwist S F (r ^ d)).obj V) U' :=
  HasFiniteFiltration.map_functor (Q := hasPureWeight S F O U') (Q' := hasPureWeight S F O U)
    (G := Weil.unitTwist S F (r ^ d)) (fun _ ⟨u, hu, h⟩ ↦ ⟨u + d, hU u hu, h.unitTwist hr d⟩) h

end Pure

namespace Weil

/-- The dual of a twist is the inverse twist of the dual. -/
theorem nonempty_dualHomology_unitTwist_iso [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]
    {ℓ : ℕ} {j : ℤ} (u : Rˣ) (K : Plus (WeilSystem S F R)) :
    Nonempty ((dualHomology S F R ℓ j).obj (op ((unitTwist S F u).mapDerivedPlus.obj K)) ≅
      (unitTwist S F u⁻¹).obj ((dualHomology S F R ℓ j).obj (op K))) := by
  let T := toSystem S F R
  let L := T.mapDerivedPlus.objPreimage K
  let e : T.mapDerivedPlus.obj L ≅ K := T.mapDerivedPlus.objObjPreimageIso K
  have h₁ : PreservesFiniteLimits (T ⋙ unitTwist S F u) := inferInstance
  have h₂ : PreservesFiniteColimits (T ⋙ unitTwist S F u) := inferInstance
  let η := derivedPlusCompIso (toSystemTwistIso (S := S) (F := F) u) ≪≫
    T.mapDerivedPlusComp (unitTwist S F u)
  obtain ⟨i⟩ := nonempty_toSystem_dualHomology_iso (S := S) (F := F) (R := R) (ℓ := ℓ) (j := j)
  obtain ⟨t⟩ := nonempty_unitTwist_sheafMaps_iso (S := S) (F := F) u
    (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ R) 1 ∅))⟦j⟧)
  let H := dualHomology S F R ℓ j
  exact ⟨H.mapIso (η.app L ≪≫ (unitTwist S F u).mapDerivedPlus.mapIso e).op ≪≫
    i.app (op ((Charts.unitTwist S F u).mapDerivedPlus.obj L)) ≪≫ T.mapIso (t.app (op L)) ≪≫
    (toSystemTwistIso u⁻¹).app _ ≪≫
    (unitTwist S F u⁻¹).mapIso (i.symm.app (op L) ≪≫ H.mapIso e.symm.op)⟩

section Complexes

variable [S.IsAlgebraic] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {K : RationalComplex S F E} {v : ℤ} (d : ℤ)

private lemma retract_shift {L : (latticeComplex S F E).FullSubcategory}
    (t : Retract K ((ofLattice S F E).obj L)) :
    Nonempty (Retract (K⟦d⟧) ((ofLattice S F E).obj (L⟦d⟧))) :=
  ⟨(t.map (shiftFunctor _ d)).trans (.ofIso (((ofLattice S F E).commShiftIso d).symm.app L))⟩

/-- A shift adds to the weights. -/
theorem HasWeightLE.shift (h : HasWeightLE v K) : HasWeightLE (v + d) (K⟦d⟧) := by
  obtain ⟨L, hL, ⟨t⟩⟩ := Weil.hasLattice_iff.1 h
  refine Weil.hasLattice_iff.2 ⟨L⟦d⟧, fun j ↦ ?_, retract_shift d t⟩
  rw [add_assoc]
  exact (hL (d + j)).of_iso ((Plus.homologyFunctor _ j).mapIso
    (((latticeComplex S F E).ι.commShiftIso d).app L) ≪≫ (homologyShiftIso _ d j).app L.obj)

theorem HasWeightGE.shift [Fact S.HasSmoothSpace] (h : HasWeightGE v K) :
    HasWeightGE (v + d) (K⟦d⟧) := by
  obtain ⟨L, hL, ⟨t⟩⟩ := Weil.hasLattice_iff.1 h
  refine Weil.hasLattice_iff.2 ⟨L⟦d⟧, fun j ↦ ?_, retract_shift d t⟩
  obtain ⟨i⟩ := nonempty_shift_dualHomology_iso (S := S) (F := F) (R := IntegerRing E) (ℓ := ℓ)
    (sub_add_cancel j d)
  rw [show -(v + d) + j = -v + (j - d) by ring]
  exact (hL (j - d)).of_iso ((dualHomology S F _ ℓ j).mapIso
    (((latticeComplex S F E).ι.commShiftIso d).app L).symm.op ≪≫ i.app (op L.obj))

variable (r : SquareRoot E k)

/-- A half Tate twist lowers the weights. -/
theorem HasWeightLE.halfTwist (h : HasWeightLE v K) :
    HasWeightLE (v - d) ((Weil.halfTwist S F r d).obj K) := by
  obtain ⟨L, hL, ⟨t⟩⟩ := Weil.hasLattice_iff.1 h
  refine Weil.hasLattice_iff.2 ⟨(latticeTwist S F (r.1 ^ (-d))).obj L, fun j ↦ ?_,
    ⟨(t.map _).trans (.ofIso ((complexTwistIso S F (r.1 ^ (-d))).app L))⟩⟩
  refine HasPointwiseWeights.of_iso ((hL j).unitTwist r.2 (d := -d) fun u hu ↦ ?_)
    (((unitTwist S F (r.1 ^ (-d))).mapDerivedPlusHomologyIso j).app L.obj)
  have hu' : u ≤ v + j := hu
  exact Set.mem_Iic.2 (by omega)

theorem HasWeightGE.halfTwist [Fact S.HasSmoothSpace] (h : HasWeightGE v K) :
    HasWeightGE (v - d) ((Weil.halfTwist S F r d).obj K) := by
  obtain ⟨L, hL, ⟨t⟩⟩ := Weil.hasLattice_iff.1 h
  refine Weil.hasLattice_iff.2 ⟨(latticeTwist S F (r.1 ^ (-d))).obj L, fun j ↦ ?_,
    ⟨(t.map _).trans (.ofIso ((complexTwistIso S F (r.1 ^ (-d))).app L))⟩⟩
  obtain ⟨i⟩ := nonempty_dualHomology_unitTwist_iso (ℓ := ℓ) (j := j) (r.1 ^ (-d)) L.obj
  rw [← zpow_neg, neg_neg] at i
  refine HasPointwiseWeights.of_iso ((hL j).unitTwist r.2 (d := d) fun u hu ↦ ?_) i
  have hu' : u ≤ -v + j := hu
  exact Set.mem_Iic.2 (by omega)

/-- The functor `⟨d⟩` keeps the weights. -/
theorem HasWeightLE.twistShift (h : HasWeightLE v K) :
    HasWeightLE v ((Weil.twistShift S F r d).obj K) := by
  have h' := (h.halfTwist d r).shift d
  rwa [sub_add_cancel] at h'

theorem HasWeightGE.twistShift [Fact S.HasSmoothSpace] (h : HasWeightGE v K) :
    HasWeightGE v ((Weil.twistShift S F r d).obj K) := by
  have h' := (h.halfTwist d r).shift d
  rwa [sub_add_cancel] at h'

end Complexes

end Weil

end WebsterWilliamson
