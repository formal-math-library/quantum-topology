import Canon.ClassicalLanglands.AffineGrassmannian
import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing
import Canon.Lemmas.ClassicalLanglands.SquareRoot.Tangent

/-!
# Test schemes of dual numbers

The dual numbers over an algebra as an algebra over a field, with the maps out of them, and points
of a group with values in an algebra as maps of schemes.

## Main definitions

* `SatakeTheory.CoarseFunctor.dual`: the dual numbers, with `dualι`, `dualπ`, `dualLift`, `dualMap`.
* `SatakeTheory.CoarseFunctor.groupPoint`: a point of a group as a map of schemes.

## Main results

* `SatakeTheory.CoarseFunctor.isPullback_dualι`: dual numbers are compatible with base change.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra ClassicalLanglands LanglandsStatement
open scoped MonObj

namespace SatakeTheory.CoarseFunctor

section Dual

variable {k : Type u} [CommRing k]

/-- The dual numbers over an algebra. -/
abbrev dual (R : CommAlgCat.{u} k) : CommAlgCat.{u} k := .of k (DualNumber R)

/-- The inclusion of the constants. -/
abbrev dualι (R : CommAlgCat.{u} k) : R ⟶ dual R := CommAlgCat.ofHom (inlAlgHom k R)

/-- The value at `ε = 0`. -/
abbrev dualπ (R : CommAlgCat.{u} k) : dual R ⟶ R := CommAlgCat.ofHom (fstAlgHom k R)

variable {R A : CommAlgCat.{u} k}

/-- The map that takes `ε` to an element of square zero. -/
def dualLift (f : R ⟶ A) (e : A) (he : e * e = 0) : dual R ⟶ A :=
  CommAlgCat.ofHom (DualNumber.lift ⟨(f.hom, e), he, fun _ ↦ Commute.all _ _⟩)

theorem dualLift_apply (f : R ⟶ A) (e : A) (he : e * e = 0) (x : DualNumber R) :
    (dualLift f e he).hom x = f.hom x.fst + f.hom x.snd * e :=
  DualNumber.lift_apply_apply _ x

/-- Maps from the dual numbers are determined by the constants and `ε`. -/
theorem dual_hom_ext {f g : dual R ⟶ A} (h : dualι R ≫ f = dualι R ≫ g)
    (hε : f.hom DualNumber.eps = g.hom DualNumber.eps) : f = g := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
  have h1 (r : R) : f.hom (TrivSqZeroExt.inl r) = g.hom (TrivSqZeroExt.inl r) :=
    congrArg (fun f => f.hom r) h
  have h2 : x = TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inl x.snd * DualNumber.eps :=
    TrivSqZeroExt.ext (by simp) (by simp)
  rw [h2, map_add, map_add, map_mul, map_mul, h1, h1, hε]

@[reassoc (attr := simp)]
theorem dualι_dualLift (f : R ⟶ A) (e : A) (he : e * e = 0) : dualι R ≫ dualLift f e he = f :=
  CommAlgCat.hom_ext (AlgHom.ext fun r =>
    (dualLift_apply f e he (TrivSqZeroExt.inl r)).trans (by simp))

@[simp]
theorem dualLift_eps (f : R ⟶ A) (e : A) (he : e * e = 0) :
    (dualLift f e he).hom DualNumber.eps = e :=
  (dualLift_apply f e he _).trans (by simp)

@[reassoc (attr := simp)]
theorem dualι_dualπ : dualι R ≫ dualπ R = 𝟙 R := by
  ext r
  simp

/-- The dual numbers in another variable. -/
def dualShift (R : CommAlgCat.{u} k) : dual R ⟶ dual (dual R) :=
  dualLift (dualι R ≫ dualι (dual R)) DualNumber.eps DualNumber.eps_mul_eps

@[reassoc (attr := simp)]
theorem dualι_dualShift : dualι R ≫ dualShift R = dualι R ≫ dualι (dual R) :=
  dualι_dualLift _ _ _

theorem dualShift_eps : (dualShift R).hom DualNumber.eps = DualNumber.eps :=
  dualLift_eps _ _ _

theorem dualShift_dualLift (f : dual R ⟶ A) (e : A) (he : e * e = 0) :
    dualShift R ≫ dualLift f e he = dualLift (dualι R ≫ f) e he := by
  refine dual_hom_ext ?_ ?_
  · rw [dualι_dualShift_assoc, dualι_dualLift, dualι_dualLift]
  · refine Eq.trans ?_ (dualLift_eps (dualι R ≫ f) e he).symm
    exact (congrArg (dualLift f e he).hom dualShift_eps).trans (dualLift_eps f e he)

theorem dualShift_dualπ : dualShift R ≫ dualπ (dual R) = dualπ R ≫ dualι R := by
  refine dual_hom_ext ?_ ?_
  · rw [dualι_dualShift_assoc, dualι_dualπ, dualι_dualπ_assoc, Category.comp_id]
  · refine (congrArg (dualπ (dual R)).hom dualShift_eps).trans ?_
    simp

theorem dualLift_eps_dualπ (f : R ⟶ dual A) :
    dualLift f DualNumber.eps DualNumber.eps_mul_eps ≫ dualπ A = dualπ R ≫ f ≫ dualπ A :=
  CommAlgCat.hom_ext (AlgHom.ext fun x => (congrArg TrivSqZeroExt.fst
    (dualLift_apply f DualNumber.eps DualNumber.eps_mul_eps x)).trans (by simp))

theorem dualLift_dualι_eps :
    dualLift (dualι R) DualNumber.eps DualNumber.eps_mul_eps = 𝟙 (dual R) :=
  dual_hom_ext (by simp) (dualLift_eps _ _ _)

end Dual

section Loops

variable {k : Type u} [Field k] {R A Q : CommAlgCat.{u} k}

/-- The map of dual numbers. -/
def dualMap (r : R ⟶ Q) : dual R ⟶ dual Q :=
  dualLift (r ≫ dualι Q) DualNumber.eps DualNumber.eps_mul_eps

@[reassoc (attr := simp)]
theorem dualι_dualMap (r : R ⟶ Q) : dualι R ≫ dualMap r = r ≫ dualι Q :=
  dualι_dualLift _ _ _

theorem dualMap_eps (r : R ⟶ Q) : (dualMap r).hom DualNumber.eps = DualNumber.eps :=
  dualLift_eps _ _ _

theorem dualMap_dualπ (r : R ⟶ Q) : dualMap r ≫ dualπ Q = dualπ R ≫ r :=
  (dualLift_eps_dualπ _).trans (by simp)

/-- Scaling of `ε`. -/
abbrev dualScale (a : R) : dual R ⟶ dual R := CommAlgCat.ofHom (scaleAlgHom k a)

@[reassoc (attr := simp)]
theorem dualι_dualScale (a : R) : dualι R ≫ dualScale a = dualι R :=
  CommAlgCat.hom_ext (AlgHom.ext fun x => TrivSqZeroExt.ext (by simp [scaleAlgHom])
    (by simp [scaleAlgHom]))

theorem dualScale_dualπ (a : R) : dualScale a ≫ dualπ R = dualπ R :=
  CommAlgCat.hom_ext (AlgHom.ext fun x => by simp [scaleAlgHom])

theorem dualMap_dualScale (r : R ⟶ Q) (a : R) :
    dualMap r ≫ dualScale (r.hom a) = dualScale a ≫ dualMap r := by
  refine dual_hom_ext ?_ ?_
  · rw [dualι_dualMap_assoc, dualι_dualScale, dualι_dualScale_assoc, dualι_dualMap]
  · have h : (dualScale a).hom DualNumber.eps = TrivSqZeroExt.inr a :=
      TrivSqZeroExt.ext (by simp [scaleAlgHom]) (by simp [scaleAlgHom])
    refine (congrArg (dualScale (r.hom a)).hom (dualMap_eps r)).trans (Eq.trans ?_
      ((congrArg (dualMap r).hom h).trans (dualLift_apply _ _ DualNumber.eps_mul_eps _)).symm)
    exact TrivSqZeroExt.ext (by simp [scaleAlgHom]) (by simp [scaleAlgHom])

/-- Dual numbers are compatible with base change. -/
theorem isPushout_dualι (r : R ⟶ Q) : IsPushout r (dualι R) (dualι Q) (dualMap r) := by
  have he (s : PushoutCocone r (dualι R)) :
      s.inr.hom DualNumber.eps * s.inr.hom DualNumber.eps = 0 := by
    rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
  refine ⟨⟨(dualι_dualMap r).symm⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s => dualLift s.inl (s.inr.hom DualNumber.eps) (he s)) (fun s => dualι_dualLift _ _ _)
    (fun s => dual_hom_ext ?_ ?_) fun s m h₁ h₂ => dual_hom_ext ?_ ?_⟩⟩
  · rw [dualι_dualMap_assoc, dualι_dualLift, s.condition]
  · exact (congrArg (dualLift s.inl _ (he s)).hom (dualMap_eps r)).trans (dualLift_eps _ _ (he s))
  · exact h₁.trans (dualι_dualLift _ _ _).symm
  · refine Eq.trans ?_ (dualLift_eps _ _ (he s)).symm
    exact (congrArg m.hom (dualMap_eps r)).symm.trans (congrArg (fun f => f.hom DualNumber.eps) h₂)

/-- The spectrum of the dual numbers is a fibre product. -/
theorem isPullback_dualι (r : R ⟶ Q) :
    IsPullback (testHom (dualι Q)) (testHom (dualMap r)) (testHom r) (testHom (dualι R)) := by
  have := preservesLimitsOfSize_algSpec.{0, 0, u} (R := CommRingCat.of k)
  exact (isPushout_dualι r).op.flip.map (algSpec (.of k))

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- A point of the group with values in an algebra as a map of schemes. -/
def groupPoint (g : Points k H A) : testScheme A ⟶ (Spec (.of H)).asOver (Spec (.of k)) :=
  algHomEquivSpec g.val.ofConv

theorem groupPoint_mul (g g' : Points k H A) :
    groupPoint (g * g') = groupPoint g * groupPoint g' :=
  algHomEquivSpec_mul g.val g'.val

theorem groupPoint_one : groupPoint (1 : Points k H A) = 1 :=
  algHomEquivSpec_one

theorem testHom_groupPoint (φ : A ⟶ Q) (g : Points k H A) :
    testHom φ ≫ groupPoint g = groupPoint (pointsMap k H φ.hom g) :=
  (algHomEquivSpec_comp φ.hom g.val.ofConv).symm

/-- Every point of the group on an affine scheme has values in its functions. -/
theorem groupPoint_bijective (A : CommAlgCat.{u} k) :
    Function.Bijective (groupPoint (k := k) (H := H) (A := A)) :=
  ⟨fun _ _ h => Points.toAlgHom_injective (algHomEquivSpec.injective h), fun γ =>
    ⟨Points.ofAlgHom k H (algHomEquivSpec.symm γ), algHomEquivSpec.apply_symm_apply γ⟩⟩

variable (r : R ⟶ Q) {T : Over (Spec (CommRingCat.of k))} (u : T ⟶ testScheme Q)
  (e : T ⟶ testScheme (dual R)) (h : u ≫ testHom r = e ≫ testHom (dualι R))

/-- A point with values in the dual numbers, from its value at `ε = 0` and the value of `ε`. -/
def dualPoint : T ⟶ testScheme (dual Q) :=
  (isPullback_dualι r).lift u e h

@[reassoc (attr := simp)]
theorem dualPoint_dualι : dualPoint r u e h ≫ testHom (dualι Q) = u :=
  IsPullback.lift_fst _ _ _ _

@[reassoc (attr := simp)]
theorem dualPoint_dualMap : dualPoint r u e h ≫ testHom (dualMap r) = e :=
  IsPullback.lift_snd _ _ _ _

/-- **The point `1 + ε v` of the group**, for a tangent vector `v` at the unit. -/
def tangentLoop (v : tangentSpace k H Q) : T ⟶ (Spec (.of H)).asOver (Spec (.of k)) :=
  dualPoint r u e h ≫ groupPoint (tangentPoint v)

theorem tangentLoop_add (v w : tangentSpace k H Q) :
    tangentLoop r u e h (v + w) = tangentLoop r u e h v * tangentLoop r u e h w := by
  rw [tangentLoop, tangentPoint_add, groupPoint_mul, MonObj.comp_mul]
  rfl

/-- Maps to the dual numbers are determined by the value at `ε = 0` and that of `ε`. -/
theorem dualPoint_hom_ext {a b : T ⟶ testScheme (dual Q)}
    (h₁ : a ≫ testHom (dualι Q) = b ≫ testHom (dualι Q))
    (h₂ : a ≫ testHom (dualMap r) = b ≫ testHom (dualMap r)) : a = b :=
  (isPullback_dualι r).hom_ext h₁ h₂

theorem comp_dualPoint {T' : Over (Spec (CommRingCat.of k))} (t : T' ⟶ T) :
    t ≫ dualPoint r u e h =
      dualPoint r (t ≫ u) (t ≫ e) (by rw [Category.assoc, Category.assoc, h]) :=
  dualPoint_hom_ext r (by rw [Category.assoc, dualPoint_dualι, dualPoint_dualι])
    (by rw [Category.assoc, dualPoint_dualMap, dualPoint_dualMap])

/-- The loops are natural. -/
theorem comp_tangentLoop {T' : Over (Spec (CommRingCat.of k))} (t : T' ⟶ T)
    (v : tangentSpace k H Q) {u' : T' ⟶ testScheme Q} {e' : T' ⟶ testScheme (dual R)}
    (hu : t ≫ u = u') (he : t ≫ e = e') : t ≫ tangentLoop r u e h v =
      tangentLoop r u' e' (by rw [← hu, ← he, Category.assoc, Category.assoc, h]) v := by
  subst hu he
  rw [tangentLoop, tangentLoop, ← comp_dualPoint r u e h, Category.assoc]

theorem testHom_comp_dualι_dualπ (Q : CommAlgCat.{u} k) :
    testHom (dualπ Q) ≫ testHom (dualι Q) = 𝟙 _ := by
  rw [← Functor.map_comp, ← op_comp, dualι_dualπ]
  simp

/-- The loop is `1` where `ε` vanishes. -/
theorem tangentLoop_eq_one {e₀ : T ⟶ testScheme R} (he : e = e₀ ≫ testHom (dualπ R))
    (v : tangentSpace k H Q) : tangentLoop r u e h v = 1 := by
  have h0 : u ≫ testHom r = e₀ := by
    rw [h, he, Category.assoc, testHom_comp_dualι_dualπ, Category.comp_id]
  have h1 : dualPoint r u e h = u ≫ testHom (dualπ Q) := by
    refine dualPoint_hom_ext r ?_ ?_
    · rw [dualPoint_dualι, Category.assoc, testHom_comp_dualι_dualπ, Category.comp_id]
    · rw [dualPoint_dualMap, he, ← h0, Category.assoc, Category.assoc]
      refine congrArg (u ≫ ·) ?_
      rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, dualMap_dualπ]
  have h2 : pointsMap k H (dualπ Q).hom (tangentPoint v) = 1 :=
    Points.toAlgHom_injective (AlgHom.ext fun x => by
      simp [Points.toAlgHom_pointsMap, toAlgHom_tangentPoint, Points.toAlgHom_one_apply])
  rw [tangentLoop, h1, Category.assoc, testHom_groupPoint, h2, groupPoint_one, MonObj.comp_one]

/-- Scaling `ε` scales the tangent vector. -/
theorem tangentLoop_smul (a : R) (v : tangentSpace k H Q) {e' : T ⟶ testScheme (dual R)}
    (h' : u ≫ testHom r = e' ≫ testHom (dualι R)) (he : e' = e ≫ testHom (dualScale a)) :
    tangentLoop r u e' h' v = tangentLoop r u e h (r.hom a • v) := by
  subst he
  have key : dualPoint r u (e ≫ testHom (dualScale a)) h' =
      dualPoint r u e h ≫ testHom (dualScale (r.hom a)) := by
    refine dualPoint_hom_ext r ?_ ?_
    · rw [dualPoint_dualι, Category.assoc, ← Functor.map_comp, ← op_comp, dualι_dualScale,
        dualPoint_dualι]
    · rw [dualPoint_dualMap, Category.assoc, ← Functor.map_comp, ← op_comp, dualMap_dualScale,
        op_comp, Functor.map_comp, dualPoint_dualMap_assoc]
  rw [tangentLoop, key, Category.assoc, testHom_groupPoint]
  exact congrArg (dualPoint r u e h ≫ groupPoint ·) (tangentPoint_smul _ v).symm

/-- Maps of dual numbers compose. -/
theorem dualMap_comp (r : R ⟶ Q) (q : Q ⟶ A) : dualMap r ≫ dualMap q = dualMap (r ≫ q) := by
  refine dual_hom_ext ?_ ?_
  · rw [dualι_dualMap_assoc, dualι_dualMap, dualι_dualMap, Category.assoc]
  · exact (congrArg (dualMap q).hom (dualMap_eps r)).trans
      ((dualMap_eps q).trans (dualMap_eps (r ≫ q)).symm)

/-- The map of dual numbers, on elements. -/
theorem dualMap_apply (r : R ⟶ Q) (x : DualNumber R) : (dualMap r).hom x =
    TrivSqZeroExt.inl (r.hom x.fst) + TrivSqZeroExt.inr (r.hom x.snd) :=
  (dualLift_apply (r ≫ dualι Q) DualNumber.eps DualNumber.eps_mul_eps x).trans
    (TrivSqZeroExt.ext (by simp) (by simp))

/-- Loops are compatible with maps of the parameters and of the functions. -/
theorem tangentLoop_baseChange {R' Q' : CommAlgCat.{u} k} (φ : R ⟶ R') (q : Q ⟶ Q') (r' : R' ⟶ Q')
    (hr : r ≫ q = φ ≫ r') (u' : T ⟶ testScheme Q') (e' : T ⟶ testScheme (dual R'))
    (h' : u' ≫ testHom r' = e' ≫ testHom (dualι R')) (hu : u' ≫ testHom q = u)
    (he : e' ≫ testHom (dualMap φ) = e) (v : tangentSpace k H Q) :
    tangentLoop r' u' e' h' (tangentBaseChange q.hom v) = tangentLoop r u e h v := by
  have hT : tangentPoint (tangentBaseChange q.hom v) = pointsMap k H (dualMap q).hom
      (tangentPoint v) := by
    refine Points.toAlgHom_injective (AlgHom.ext fun x => ?_)
    have hm (y : DualNumber Q) := dualMap_apply q y
    refine TrivSqZeroExt.ext ?_ ?_ <;>
      simp [Points.toAlgHom_pointsMap, toAlgHom_tangentPoint, hm, tangentBaseChange]
  have key : dualPoint r u e h = dualPoint r' u' e' h' ≫ testHom (dualMap q) := by
    refine dualPoint_hom_ext r ?_ ?_
    · rw [dualPoint_dualι, Category.assoc, ← Functor.map_comp, ← op_comp, dualι_dualMap, op_comp,
        Functor.map_comp, dualPoint_dualι_assoc, hu]
    · rw [dualPoint_dualMap, Category.assoc, ← Functor.map_comp, ← op_comp, dualMap_comp, hr,
        ← dualMap_comp, op_comp, Functor.map_comp, dualPoint_dualMap_assoc, he]
  rw [tangentLoop, tangentLoop, key, Category.assoc, testHom_groupPoint, hT]

/-- The loop of a conjugate. -/
theorem tangentLoop_tangentAdjoint (g : Points k H Q) (v : tangentSpace k H Q) :
    tangentLoop r u e h (tangentAdjoint g v) =
      (u ≫ groupPoint g) * tangentLoop r u e h v * (u ≫ groupPoint g)⁻¹ := by
  have h1 (g : Points k H Q) : dualPoint r u e h ≫ groupPoint (pointsMap k H (inlAlgHom k Q) g) =
      u ≫ groupPoint g := by
    refine Eq.trans ?_ (dualPoint_dualι_assoc r u e h (groupPoint g))
    exact congrArg (dualPoint r u e h ≫ ·) (testHom_groupPoint (dualι Q) g).symm
  have h2 : (u ≫ groupPoint g)⁻¹ = u ≫ groupPoint g⁻¹ := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← MonObj.comp_mul, ← groupPoint_mul, mul_inv_cancel, groupPoint_one, MonObj.comp_one]
  rw [tangentLoop, tangentPoint_tangentAdjoint, groupPoint_mul, groupPoint_mul, MonObj.comp_mul,
    MonObj.comp_mul, h1, ← map_inv, h1, h2]
  rfl

end Loops

end SatakeTheory.CoarseFunctor
