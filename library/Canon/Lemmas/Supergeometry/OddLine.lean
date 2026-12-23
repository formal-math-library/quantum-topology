import Canon.Lemmas.Supergeometry.Quotient
import Canon.Lemmas.Supergeometry.SuperDomain
import Canon.Supergeometry.OddPath.Operations

/-!
# The product of a supermanifold with the odd line

The functions on `S × ℝ^{0|1}` over an open set of `S` are the elements `a + θ b`.

## Main definitions

* `Supermanifold.oddLine S`: the supermanifold `S × ℝ^{0|1}`, with the projection `oddLineProj S`.
* `Supermanifold.toOddLine f η`: the morphism to it with the components `f` and `η`.
* `Supermanifold.oddLineMap c g`: the morphism `(t, θ) ↦ (c t, s θ + τ)`, for an isometry
  `g = (τ, s)` of the odd line over the source.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (ThetaPair)

variable {p q : ℕ}

section Exterior

/-- The inclusion of the exterior algebra of `ℝ^q` in that of `ℝ^{q+1}`. -/
def exteriorIncl (q : ℕ) :
    ExteriorAlgebra ℝ (Fin q → ℝ) →ₐ[ℝ] ExteriorAlgebra ℝ (Fin (q + 1) → ℝ) :=
  ExteriorAlgebra.map (LinearMap.pi
    (Fin.snoc (α := fun _ => (Fin q → ℝ) →ₗ[ℝ] ℝ) (fun i => LinearMap.proj i) 0))

theorem exteriorIncl_ι (v : Fin q → ℝ) : exteriorIncl q (ExteriorAlgebra.ι ℝ v) =
    ExteriorAlgebra.ι ℝ (Fin.snoc (α := fun _ => ℝ) v 0) := by
  refine (ExteriorAlgebra.map_apply_ι _ _).trans (congrArg _ (funext fun i => ?_))
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

theorem involute_exteriorIncl (a : ExteriorAlgebra ℝ (Fin q → ℝ)) :
    CliffordAlgebra.involute (exteriorIncl q a) = exteriorIncl q (CliffordAlgebra.involute a) := by
  have h : (CliffordAlgebra.involute.comp (exteriorIncl q)) =
      (exteriorIncl q).comp CliffordAlgebra.involute := ExteriorAlgebra.hom_ext (LinearMap.ext
    fun v => by
      change CliffordAlgebra.involute (exteriorIncl q (ExteriorAlgebra.ι ℝ v)) =
        exteriorIncl q (CliffordAlgebra.involute (ExteriorAlgebra.ι ℝ v))
      rw [exteriorIncl_ι]
      refine (CliffordAlgebra.involute_ι _).trans (Eq.trans ?_
        (congrArg _ (CliffordAlgebra.involute_ι v)).symm)
      exact (congrArg Neg.neg (exteriorIncl_ι v).symm).trans (map_neg _ _).symm)
  exact AlgHom.congr_fun h a

/-- The last generator. -/
def lastGenerator (q : ℕ) : ExteriorAlgebra ℝ (Fin (q + 1) → ℝ) :=
  ExteriorAlgebra.ι ℝ (Pi.single (Fin.last q) 1)

theorem lastGenerator_mul_self : lastGenerator q * lastGenerator q = 0 :=
  ExteriorAlgebra.ι_sq_zero _

theorem exteriorIncl_mul_lastGenerator (a : ExteriorAlgebra ℝ (Fin q → ℝ)) :
    exteriorIncl q a * lastGenerator q =
      lastGenerator q * exteriorIncl q (CliffordAlgebra.involute a) := by
  rw [lastGenerator, mul_eq_involute_mul, ← involute_exteriorIncl,
    CliffordAlgebra.involute_involutive]

/-- The element `a + θ b`, for the last generator `θ`. -/
def exteriorJoin (q : ℕ) : ExteriorAlgebra ℝ (Fin q → ℝ) × ExteriorAlgebra ℝ (Fin q → ℝ) →ₗ[ℝ]
    ExteriorAlgebra ℝ (Fin (q + 1) → ℝ) :=
  (exteriorIncl q).toLinearMap.coprod
    ((LinearMap.mulLeft ℝ (lastGenerator q)).comp (exteriorIncl q).toLinearMap)

theorem exteriorJoin_apply (a b : ExteriorAlgebra ℝ (Fin q → ℝ)) :
    exteriorJoin q (a, b) = exteriorIncl q a + lastGenerator q * exteriorIncl q b :=
  rfl

theorem exteriorJoin_mul (a b a' b' : ExteriorAlgebra ℝ (Fin q → ℝ)) :
    exteriorJoin q (a, b) * exteriorJoin q (a', b') =
      exteriorJoin q (a * a', b * a' + CliffordAlgebra.involute a * b') := by
  have e : lastGenerator q * exteriorIncl q b * (lastGenerator q * exteriorIncl q b') = 0 := by
    rw [mul_assoc, ← mul_assoc (exteriorIncl q _), exteriorIncl_mul_lastGenerator, mul_assoc,
      ← mul_assoc, lastGenerator_mul_self, zero_mul]
  simp only [exteriorJoin_apply]
  rw [add_mul, mul_add, mul_add, e, add_zero, ← mul_assoc (exteriorIncl q _) (lastGenerator q),
    exteriorIncl_mul_lastGenerator, mul_assoc, mul_assoc, ← map_mul, ← map_mul, ← map_mul,
    add_assoc, ← mul_add, ← map_add, add_comm (b * a')]

theorem involute_exteriorJoin (a b : ExteriorAlgebra ℝ (Fin q → ℝ)) :
    CliffordAlgebra.involute (exteriorJoin q (a, b)) =
      exteriorJoin q (CliffordAlgebra.involute a, -CliffordAlgebra.involute b) := by
  simp only [exteriorJoin_apply]
  rw [map_add, map_mul, involute_exteriorIncl, involute_exteriorIncl, map_neg, mul_neg,
    show CliffordAlgebra.involute (lastGenerator q) = -lastGenerator q from
      CliffordAlgebra.involute_ι _, neg_mul]

theorem bijective_exteriorJoin (q : ℕ) : Function.Bijective (exteriorJoin q) := by
  have hs : Function.Surjective (exteriorJoin q) := fun x => by
    induction x using CliffordAlgebra.left_induction with
    | algebraMap r => exact ⟨(algebraMap ℝ _ r, 0), by
        rw [exteriorJoin_apply, AlgHom.commutes, map_zero, mul_zero, add_zero]⟩
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩
    | ι_mul x v hx =>
      obtain ⟨⟨a, b⟩, rfl⟩ := hx
      refine ⟨_, (exteriorJoin_mul (ExteriorAlgebra.ι ℝ (Fin.init (α := fun _ => ℝ) v))
        (algebraMap ℝ _ (v (Fin.last q))) a b).symm.trans (congrArg (· * _) ?_)⟩
      rw [exteriorJoin_apply, exteriorIncl_ι, AlgHom.commutes, ← Algebra.commutes,
        ← Algebra.smul_def, lastGenerator, ← map_smul, ← map_add]
      refine congrArg (ExteriorAlgebra.ι ℝ) (funext fun i => ?_)
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp
      · simp [Fin.init, Fin.castSucc_ne_last]
  have : Module.Finite ℝ (ExteriorAlgebra ℝ (Fin q → ℝ)) := .of_basis (grassmannBasis q)
  have : Module.Finite ℝ (ExteriorAlgebra ℝ (Fin (q + 1) → ℝ)) := .of_basis (grassmannBasis (q + 1))
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hs, hs⟩
  rw [Module.finrank_prod, Module.finrank_eq_card_basis (grassmannBasis q),
    Module.finrank_eq_card_basis (grassmannBasis (q + 1)), Fintype.card_finset, Fintype.card_finset,
    Fintype.card_fin, Fintype.card_fin, pow_succ, mul_two]

end Exterior

theorem linear_comp_mem {m : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))}
    (L : ExteriorAlgebra ℝ (Fin q → ℝ) →ₗ[ℝ] ExteriorAlgebra ℝ (Fin m → ℝ))
    (a : grassmannFunctions p q W) : (fun x => L (a.1 x)) ∈ grassmannFunctions p m W := fun s => by
  have h : ∀ x, (grassmannBasis m).repr (L (a.1 x)) s = ∑ t, (grassmannBasis q).repr (a.1 x) t *
      (grassmannBasis m).repr (L (grassmannBasis q t)) s := fun x => by
    conv_lhs => rw [← (grassmannBasis q).sum_repr (a.1 x)]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul]
  simp only [h]
  exact contMDiff_finsetSum fun t _ => (a.2 t).mul contMDiff_const

section Functions

variable {A : SuperCommAlgebra.{u}} {V : Opens (EuclideanSpace ℝ (Fin p))}

/-- If `A` is the algebra of functions in `p|q` coordinates, then `A[θ]` is that in `p|q+1`
coordinates. -/
def adjoinOddHom (φ : A ≃+* grassmannFunctions p q V)
    (hφ : ∀ a, (φ (A.parity a)).1 = grassmannParity (φ a).1) :
    A.adjoinOdd →+* grassmannFunctions p (q + 1) V where
  toFun x := ⟨fun v => exteriorJoin q ((φ (ThetaPair.const x)).1 v,
      (φ (ThetaPair.coeff x)).1 v), (grassmannFunctions p (q + 1) V).add_mem
    (linear_comp_mem (exteriorIncl q).toLinearMap (φ (ThetaPair.const x)))
    (linear_comp_mem ((LinearMap.mulLeft ℝ (lastGenerator q)).comp (exteriorIncl q).toLinearMap)
      (φ (ThetaPair.coeff x)))⟩
  map_one' := Subtype.ext (funext fun v => by
    have h : exteriorJoin q (1, 0) = 1 := by
      rw [exteriorJoin_apply, map_one, map_zero, mul_zero, add_zero]
    exact (congrArg₂ (fun a b : grassmannFunctions p q V => exteriorJoin q (a.1 v, b.1 v))
      (map_one φ) (map_zero φ)).trans h)
  map_mul' x y := Subtype.ext (funext fun v => by
    refine Eq.trans ?_ (exteriorJoin_mul _ _ _ _).symm
    have k (a b : A) : (φ (a * b)).1 v = (φ a).1 v * (φ b).1 v :=
      congrArg (fun a => a.1 v) (map_mul φ a b)
    refine congrArg (exteriorJoin q) (Prod.ext (k _ _) ?_)
    refine (congrArg (fun a => a.1 v) (map_add φ _ _)).trans (congrArg₂ (· + ·) (k _ _) ?_)
    exact (k _ _).trans (congrArg (· * _) (congrFun (hφ _) v)))
  map_zero' := Subtype.ext (funext fun v => (congrArg₂ (fun a b : grassmannFunctions p q V =>
    exteriorJoin q (a.1 v, b.1 v)) (map_zero φ) (map_zero φ)).trans (map_zero (exteriorJoin q)))
  map_add' x y := Subtype.ext (funext fun v => by
    have k (a b : A) : (φ (a + b)).1 v = (φ a).1 v + (φ b).1 v :=
      congrArg (fun a => a.1 v) (map_add φ a b)
    refine Eq.trans ?_ (map_add (exteriorJoin q) (_, _) (_, _))
    exact congrArg (exteriorJoin q) (Prod.ext (k _ _) (k _ _)))

theorem bijective_adjoinOddHom (φ : A ≃+* grassmannFunctions p q V)
    (hφ : ∀ a, (φ (A.parity a)).1 = grassmannParity (φ a).1) :
    Function.Bijective (adjoinOddHom φ hφ) := by
  have hb := bijective_exteriorJoin q
  refine ⟨fun x y e => ?_, fun f => ?_⟩
  · have h v := hb.1 (congrFun (congrArg Subtype.val e) v)
    exact ThetaPair.ext (φ.injective (Subtype.ext (funext fun v => congrArg Prod.fst (h v))))
      (φ.injective (Subtype.ext (funext fun v => congrArg Prod.snd (h v))))
  · let L := (LinearEquiv.ofBijective (exteriorJoin q) hb).symm
    obtain ⟨a, ha⟩ := φ.surjective ⟨_, linear_comp_mem ((LinearMap.fst ℝ _ _).comp L.toLinearMap) f⟩
    obtain ⟨b, hb'⟩ := φ.surjective
      ⟨_, linear_comp_mem ((LinearMap.snd ℝ _ _).comp L.toLinearMap) f⟩
    refine ⟨ThetaPair.mk a b, Subtype.ext (funext fun v => ?_)⟩
    refine (congrArg₂ (fun a b : grassmannFunctions p q V => exteriorJoin q (a.1 v, b.1 v))
      ha hb').trans ?_
    exact (LinearEquiv.ofBijective (exteriorJoin q) hb).apply_symm_apply (f.1 v)

end Functions

/-- The product `S × ℝ^{0|1}` of a supermanifold with the odd line. -/
def oddLine (S : Supermanifold.{u}) : Supermanifold.{u} where
  space := S.space
  evenDim := S.evenDim
  oddDim := S.oddDim + 1
  functions U := (S.functions U).adjoinOdd
  constants := Algebra.ofId ℝ _
  restrict h := (S.restrict h).adjoinOdd
  restrict_refl U a := ThetaPair.ext (S.restrict_refl U _) (S.restrict_refl U _)
  restrict_restrict h h' a := ThetaPair.ext (S.restrict_restrict h h' _)
    (S.restrict_restrict h h' _)
  glue U s hs := by
    obtain ⟨a, ha, ha'⟩ := S.glue U (fun i => ThetaPair.const (s i))
      fun i j => congrArg ThetaPair.const (hs i j)
    obtain ⟨b, hb, hb'⟩ := S.glue U (fun i => ThetaPair.coeff (s i))
      fun i j => congrArg ThetaPair.coeff (hs i j)
    exact ⟨ThetaPair.mk a b, fun i => ThetaPair.ext (ha i) (hb i), fun c hc =>
      ThetaPair.ext (ha' _ fun i => congrArg ThetaPair.const (hc i))
        (hb' _ fun i => congrArg ThetaPair.coeff (hc i))⟩
  locallyTrivial x := by
    obtain ⟨U, W, e, hx, φ, hc, hp, hr⟩ := S.locallyTrivial x
    refine ⟨U, W, e, hx, fun V h => .ofBijective _ (bijective_adjoinOddHom (φ V h) (hp V h)),
      fun V h c => ?_, fun V h a => ?_, fun V V' h h' a y => ?_⟩
    · refine Subtype.ext (funext fun v => ?_)
      have k : φ V h (S.restrict le_top (algebraMap ℝ _ c)) = algebraMap ℝ _ c :=
        (congrArg (fun a => φ V h (S.restrict le_top a)) (S.constants.commutes c).symm).trans
          (hc V h c)
      have k' : φ V h (S.restrict le_top 0) = 0 :=
        (congrArg (φ V h) (map_zero (S.restrict le_top).toAlgHom)).trans (map_zero (φ V h))
      refine (congrArg₂ (fun a b : grassmannFunctions S.evenDim S.oddDim V =>
        exteriorJoin S.oddDim (a.1 v, b.1 v)) k k').trans ?_
      refine (exteriorJoin_apply _ _).trans ?_
      refine (congrArg₂ (· + ·) ((exteriorIncl _).commutes c)
        (congrArg (_ * ·) (map_zero (exteriorIncl _)))).trans ?_
      rw [mul_zero, add_zero]
      rfl
    · refine funext fun v => Eq.trans ?_ (involute_exteriorJoin _ _).symm
      refine congrArg (exteriorJoin S.oddDim) (Prod.ext (congrFun (hp V h _) v) ?_)
      exact (congrArg (fun a => a.1 v) (map_neg (φ V h) _)).trans
        (congrArg Neg.neg (congrFun (hp V h _) v))
    · exact congrArg₂ (fun a b => exteriorJoin S.oddDim (a, b)) (hr V V' h h' _ y)
        (hr V V' h h' _ y)

end Supermanifold

namespace SuperCommAlgebra

variable {A B C : SuperCommAlgebra.{u}}

/-- The odd variable `θ` of `A[θ]`. -/
def theta (A : SuperCommAlgebra.{u}) : A.adjoinOdd :=
  ThetaPair.mk 0 1

/-- The inclusion of `A` in `A[θ]`. -/
def inclOdd (A : SuperCommAlgebra.{u}) : Hom A A.adjoinOdd where
  toFun a := ThetaPair.mk a 0
  map_one' := rfl
  map_mul' a b := ThetaPair.ext rfl (show (0 : A) = 0 * b + A.parity a * 0 by
    rw [zero_mul, mul_zero, add_zero])
  map_zero' := rfl
  map_add' a b := ThetaPair.ext rfl (add_zero (0 : A)).symm
  commutes' r := rfl
  map_parity a := ThetaPair.ext rfl (show (0 : A) = -A.parity 0 by rw [map_zero, neg_zero])

/-- The homomorphism from `A[θ]` to `A` that sends `θ` to the odd element `η`. -/
def evalOdd (η : A.oddPart) : Hom A.adjoinOdd A where
  toFun x := ThetaPair.const x + η * ThetaPair.coeff x
  map_one' := show (1 : A) + η * 0 = 1 by rw [mul_zero, add_zero]
  map_mul' x y := congrArg ThetaPair.const (map_mul (OddIsometry.ofParts 1 η.1 (map_one _)
    (one_mul 1) η.2).substitute.toAlgHom x y)
  map_zero' := show (0 : A) + η * 0 = 0 by rw [mul_zero, add_zero]
  map_add' x y := congrArg ThetaPair.const (map_add (OddIsometry.ofParts 1 η.1 (map_one _)
    (one_mul 1) η.2).substitute.toAlgHom x y)
  commutes' r := show algebraMap ℝ A r + η * 0 = algebraMap ℝ A r by rw [mul_zero, add_zero]
  map_parity x := congrArg ThetaPair.const ((OddIsometry.ofParts 1 η.1 (map_one _)
    (one_mul 1) η.2).substitute.map_parity x)

theorem eq_add_theta_mul (x : A.adjoinOdd) :
    x = A.inclOdd (ThetaPair.const x) + A.theta * A.inclOdd (ThetaPair.coeff x) := by
  refine ThetaPair.ext ?_ ?_
  · change x.1 = x.1 + 0 * x.2
    rw [zero_mul, add_zero]
  · change x.2 = 0 + (1 * x.2 + A.parity 0 * 0)
    rw [one_mul, mul_zero, add_zero, zero_add]

theorem adjoinOdd_theta (f : Hom A B) : f.adjoinOdd A.theta = B.theta :=
  ThetaPair.ext (map_zero f.toAlgHom) (map_one f.toAlgHom)

theorem adjoinOdd_inclOdd (f : Hom A B) (a : A) : f.adjoinOdd (A.inclOdd a) = B.inclOdd (f a) :=
  ThetaPair.ext rfl (map_zero f.toAlgHom)

namespace OddIsometry

theorem map_substitute (f : Hom A B) (g : OddIsometry A) (x : A.adjoinOdd) :
    (g.map f).substitute (f.adjoinOdd x) = f.adjoinOdd (g.substitute x) :=
  ThetaPair.ext ((congrArg (_ + ·) (map_mul f.toAlgHom _ _).symm).trans
    (map_add f.toAlgHom _ _).symm) (map_mul f.toAlgHom _ _).symm

theorem substitute_substitute (g h : OddIsometry A) (x : A.adjoinOdd) :
    g.substitute (h.substitute x) = (h * g).substitute x := by
  have e : ∀ b, h.sign * b = b * h.sign := fun b => A.even_comm _ b h.parity_sign
  refine ThetaPair.ext ?_ ?_
  · change x.const + h.translation * x.coeff + g.translation * (h.sign * x.coeff) =
      x.const + (h.translation + h.sign * g.translation) * x.coeff
    rw [e g.translation, add_mul, mul_assoc g.translation, add_assoc]
  · change g.sign * (h.sign * x.coeff) = h.sign * g.sign * x.coeff
    rw [e g.sign, mul_assoc]

theorem mul_map (f : Hom A B) (g h : OddIsometry A) : (g * h).map f = g.map f * h.map f :=
  OddIsometry.ext (map_mul f.toAlgHom _ _)
    ((map_add f.toAlgHom _ _).trans (congrArg (_ + ·) (map_mul f.toAlgHom _ _)))

theorem map_map (f : Hom A B) (f' : Hom B C) (g : OddIsometry A) :
    (g.map f).map f' = g.map (f'.comp f) :=
  rfl

theorem substitute_theta (g : OddIsometry A) :
    g.substitute A.theta = ThetaPair.mk g.translation g.sign :=
  ThetaPair.ext (show 0 + g.translation * 1 = g.translation by rw [zero_add, mul_one])
    (mul_one g.sign)

theorem substitute_inclOdd (g : OddIsometry A) (a : A) : g.substitute (A.inclOdd a) = A.inclOdd a :=
  ThetaPair.ext (show a + g.translation * 0 = a by rw [mul_zero, add_zero]) (mul_zero g.sign)

end OddIsometry

end SuperCommAlgebra

namespace Supermanifold

open SuperCommAlgebra (ThetaPair OddIsometry)

variable {R S T : Supermanifold.{u}}

/-- The projection of `S × ℝ^{0|1}` to `S`. -/
def oddLineProj (S : Supermanifold.{u}) : Hom (oddLine S) S where
  toContinuousMap := .id S.space
  pullback V := (S.functions V).inclOdd
  pullback_restrict h a := ThetaPair.ext rfl (map_zero (S.restrict _).toAlgHom).symm

/-- The odd coordinate of `S × ℝ^{0|1}`. -/
def oddTheta (U : Opens S.space) : (oddLine S).functions U :=
  (S.functions U).theta

theorem oddTheta_mem (U : Opens S.space) : oddTheta U ∈ ((oddLine S).functions U).oddPart :=
  ThetaPair.ext ((map_zero _).trans neg_zero.symm) (congrArg Neg.neg (map_one _))

/-- The morphism to `S × ℝ^{0|1}` whose components are a morphism to `S` and an odd function. -/
def toOddLine (f : Hom R S) (η : (R.functions ⊤).oddPart) : Hom R (oddLine S) where
  toContinuousMap := f.toContinuousMap
  pullback V := (SuperCommAlgebra.evalOdd ⟨R.restrict le_top η.1, by
    exact ((R.restrict _).map_parity η.1).symm.trans ((congrArg _ η.2).trans
      (map_neg (R.restrict _).toAlgHom _))⟩).comp (f.pullback V).adjoinOdd
  pullback_restrict {V V'} h a := by
    refine (congrArg₂ (fun a b => a + R.restrict le_top η.1 * b) (f.pullback_restrict h _)
      (f.pullback_restrict h _)).trans (Eq.trans ?_ (map_add (R.restrict _).toAlgHom _ _).symm)
    refine congrArg (_ + ·) (Eq.trans ?_ (map_mul (R.restrict _).toAlgHom _ _).symm)
    exact congrArg (· * _) (R.restrict_restrict _ _ _).symm

theorem toOddLine_pullback_incl (f : Hom R S) (η : (R.functions ⊤).oddPart) (V : Opens S.space)
    (a : S.functions V) : (toOddLine f η).pullback V (ThetaPair.mk a 0) = f.pullback V a :=
  (congrArg (fun b => f.pullback V a + R.restrict le_top η.1 * b)
    (map_zero (f.pullback V).toAlgHom)).trans ((congrArg (_ + ·) (mul_zero _)).trans (add_zero _))

theorem oddLineProj_comp_toOddLine (f : Hom R S) (η : (R.functions ⊤).oddPart) :
    (oddLineProj S).comp (toOddLine f η) = f :=
  Hom.ext_of_pullback rfl fun V a =>
    (toOddLine_pullback_incl f η V a).trans (R.restrict_refl _ _).symm

theorem toOddLine_pullback_theta (f : Hom R S) (η : (R.functions ⊤).oddPart) (V : Opens S.space) :
    (toOddLine f η).pullback V (oddTheta V) = R.restrict le_top η.1 :=
  (congrArg₂ (fun a b => a + R.restrict le_top η.1 * b) (map_zero (f.pullback V).toAlgHom)
    (map_one (f.pullback V).toAlgHom)).trans ((zero_add _).trans (mul_one _))

theorem toOddLine_onGlobal (f : Hom R S) (η : (R.functions ⊤).oddPart) :
    (toOddLine f η).onGlobal (oddTheta ⊤) = η.1 :=
  (congrArg (R.restrict _) (toOddLine_pullback_theta f η ⊤)).trans
    ((R.restrict_restrict _ _ _).trans (R.restrict_refl _ _))

/-- Morphisms to `S × ℝ^{0|1}` with the same components are equal. -/
theorem oddLine_hom_ext {k k' : Hom R (oddLine S)}
    (h : (oddLineProj S).comp k = (oddLineProj S).comp k')
    (h' : k.onGlobal (oddTheta ⊤) = k'.onGlobal (oddTheta ⊤)) : k = k' := by
  have hc : k.toContinuousMap = k'.toContinuousMap :=
    congrArg (fun k : Hom R S => k.toContinuousMap) h
  have key : ∀ (k : Hom R (oddLine S)) (V : Opens S.space) (a : (oddLine S).functions V),
      k.pullback V a = ((oddLineProj S).comp k).pullback V (ThetaPair.const a) +
        R.restrict le_top (k.onGlobal (oddTheta ⊤)) *
          ((oddLineProj S).comp k).pullback V (ThetaPair.coeff a) := fun k V a => by
    refine (congrArg (k.pullback V) (SuperCommAlgebra.eq_add_theta_mul a)).trans
      ((map_add (k.pullback V).toAlgHom _ _).trans (congrArg (_ + ·)
        ((map_mul (k.pullback V).toAlgHom _ _).trans (congrArg (· * _) ?_))))
    refine (congrArg (k.pullback V)
      (SuperCommAlgebra.adjoinOdd_theta (S.restrict le_top)).symm).trans ?_
    exact (k.pullback_restrict (V := V) (V' := ⊤) le_top (oddTheta ⊤)).trans
      (R.restrict_restrict _ _ _).symm
  refine Hom.ext_of_pullback hc fun V a => ?_
  have hV : Opens.comap k.toContinuousMap V ≤ Opens.comap k'.toContinuousMap V := hc ▸ le_rfl
  refine (key k V a).trans (Eq.trans ?_ (congrArg (R.restrict hV) (key k' V a).symm))
  refine Eq.trans ?_ (map_add (R.restrict hV).toAlgHom _ _).symm
  refine congrArg₂ (· + ·) (Hom.pullback_congr h V _) (Eq.trans ?_
    (map_mul (R.restrict hV).toAlgHom _ _).symm)
  refine congrArg₂ (· * ·) ?_ (Hom.pullback_congr h V _)
  exact (congrArg (R.restrict le_top) h').trans (R.restrict_restrict _ _ _).symm

/-- The morphism `(t, θ) ↦ (c t, s θ + τ)` of products with the odd line, for `g = (τ, s)`. -/
def oddLineMap (c : Hom T S) (g : OddIsometry (T.functions ⊤)) : Hom (oddLine T) (oddLine S) where
  toContinuousMap := c.toContinuousMap
  pullback V := (g.map (T.restrict le_top)).substitute.comp (c.pullback V).adjoinOdd
  pullback_restrict {V V'} h a := by
    have e : g.map (T.restrict le_top) = (g.map (T.restrict le_top)).map
        (T.restrict (OrderHomClass.mono (Opens.comap c.toContinuousMap) h)) :=
      OddIsometry.ext (T.restrict_restrict _ _ _).symm (T.restrict_restrict _ _ _).symm
    have e' : (c.pullback V).adjoinOdd ((S.restrict h).adjoinOdd a) =
        (T.restrict (OrderHomClass.mono (Opens.comap c.toContinuousMap) h)).adjoinOdd
          ((c.pullback V').adjoinOdd a) :=
      ThetaPair.ext (c.pullback_restrict h _) (c.pullback_restrict h _)
    exact (congrArg₂ (fun (g : OddIsometry _) x => g.substitute x) e e').trans
      (OddIsometry.map_substitute _ _ _)

theorem oddLineMap_id (S : Supermanifold.{u}) : oddLineMap (.id S) 1 = .id (oddLine S) := by
  refine Hom.ext_of_pullback rfl fun V a => Eq.trans ?_ ((oddLine S).restrict_refl _ _).symm
  refine (congrArg (fun g => OddIsometry.substitute g a)
    (OddIsometry.map_identity (S.restrict le_top))).trans ?_
  exact OddIsometry.substitute_one a

theorem oddLineMap_comp (c : Hom T S) (g : OddIsometry (T.functions ⊤)) (d : Hom R T)
    (h : OddIsometry (R.functions ⊤)) : (oddLineMap c g).comp (oddLineMap d h) =
      oddLineMap (c.comp d) (g.map d.onGlobal * h) := by
  refine Hom.ext_of_pullback rfl fun V a => Eq.trans ?_ ((oddLine R).restrict_refl _ _).symm
  have e (x : T.functions ⊤) : d.pullback (Opens.comap c.toContinuousMap V) (T.restrict le_top x) =
      R.restrict le_top (d.onGlobal x) :=
    (d.pullback_restrict le_top x).trans (R.restrict_restrict _ _ _).symm
  refine (congrArg (h.map (R.restrict le_top)).substitute
    (OddIsometry.map_substitute _ _ _).symm).trans ((OddIsometry.substitute_substitute _ _ _).trans
      (congrArg (fun g : OddIsometry _ => g.substitute _) ?_))
  exact (congrArg (· * _) (OddIsometry.ext (e _) (e _))).trans
    (OddIsometry.mul_map (R.restrict le_top) (g.map d.onGlobal) h).symm

theorem oddLineProj_comp_map (c : Hom T S) (g : OddIsometry (T.functions ⊤)) :
    (oddLineProj S).comp (oddLineMap c g) = c.comp (oddLineProj T) := by
  refine Hom.ext_of_pullback rfl fun V a => Eq.trans ?_ ((oddLine T).restrict_refl _ _).symm
  refine (congrArg (g.map (T.restrict le_top)).substitute
    (SuperCommAlgebra.adjoinOdd_inclOdd (c.pullback V) a)).trans ?_
  exact OddIsometry.substitute_inclOdd _ _

theorem oddLineMap_onGlobal (c : Hom T S) (g : OddIsometry (T.functions ⊤)) :
    (oddLineMap c g).onGlobal (oddTheta ⊤) = ThetaPair.mk g.translation g.sign := by
  refine (congrArg (fun x => (oddLine T).restrict _ ((g.map (T.restrict le_top)).substitute x))
    (SuperCommAlgebra.adjoinOdd_theta (c.pullback ⊤))).trans ?_
  refine (congrArg ((oddLine T).restrict _) (OddIsometry.substitute_theta _)).trans ?_
  exact ThetaPair.ext ((T.restrict_restrict _ _ _).trans (T.restrict_refl _ _))
    ((T.restrict_restrict _ _ _).trans (T.restrict_refl _ _))

/-- The base map and the isometry are determined by the morphism. -/
theorem oddLineMap_injective {c d : Hom T S} {g h : OddIsometry (T.functions ⊤)}
    (e : oddLineMap c g = oddLineMap d h) : c = d ∧ g = h := by
  have k : ThetaPair.mk g.translation g.sign = ThetaPair.mk h.translation h.sign :=
    (oddLineMap_onGlobal c g).symm.trans ((congrArg (fun f : Hom _ _ => f.onGlobal (oddTheta ⊤))
      e).trans (oddLineMap_onGlobal d h))
  refine ⟨?_, OddIsometry.ext (congrArg ThetaPair.coeff k) (congrArg ThetaPair.const k)⟩
  have hc (c : Hom T S) (g : OddIsometry (T.functions ⊤)) :
      ((oddLineProj S).comp (oddLineMap c g)).comp (toOddLine (.id T) 0) = c :=
    (congrArg (Hom.comp · _) (oddLineProj_comp_map c g)).trans
      (congrArg c.comp (oddLineProj_comp_toOddLine (.id T) 0))
  rw [← hc c g, e, hc]

end Supermanifold
