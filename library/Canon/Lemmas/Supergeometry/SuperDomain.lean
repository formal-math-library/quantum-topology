/-
The standard supermanifolds: open subsets of ℝ^p with functions valued in an exterior algebra.
-/
import Canon.Supergeometry.Supermanifold

/-!
# Superdomains

An open subset `W` of `ℝ^p`, with the sheaf `C^∞ ⊗ Λ[θ₁, …, θ_q]`, is a supermanifold of
dimension `p|q`.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

namespace Supermanifold

variable {p q : ℕ}

/-- The exterior algebra of `ℝ^q`, graded by the grade involution, is supercommutative. -/
theorem mul_eq_involute_mul (a : ExteriorAlgebra ℝ (Fin q → ℝ)) (v : Fin q → ℝ) :
    ExteriorAlgebra.ι ℝ v * a = CliffordAlgebra.involute a * ExteriorAlgebra.ι ℝ v := by
  induction a using ExteriorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, Algebra.commutes]
  | ι w =>
    rw [show CliffordAlgebra.involute (ExteriorAlgebra.ι ℝ w) = -ExteriorAlgebra.ι ℝ w from
      CliffordAlgebra.involute_ι w, neg_mul, eq_neg_iff_add_eq_zero, ExteriorAlgebra.ι_add_mul_swap]
  | mul a b ha hb => rw [map_mul, ← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
  | add a b ha hb => rw [map_add, mul_add, ha, hb, add_mul]

/-- An even element of the exterior algebra is central. -/
theorem exterior_even_comm (a b : ExteriorAlgebra ℝ (Fin q → ℝ))
    (ha : CliffordAlgebra.involute a = a) : a * b = b * a := by
  induction b using ExteriorAlgebra.induction with
  | algebraMap r => rw [Algebra.commutes]
  | ι w => rw [mul_eq_involute_mul a w, ha]
  | mul b c hb hc => rw [← mul_assoc, hb, mul_assoc, hc, mul_assoc]
  | add b c hb hc => rw [mul_add, hb, hc, add_mul]

/-- An odd element passes an element at the cost of the grade involution. -/
theorem exterior_odd_comm (a b : ExteriorAlgebra ℝ (Fin q → ℝ))
    (ha : CliffordAlgebra.involute a = -a) : a * b = CliffordAlgebra.involute b * a := by
  induction b using ExteriorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, Algebra.commutes]
  | ι w =>
    rw [show CliffordAlgebra.involute (ExteriorAlgebra.ι ℝ w) = -ExteriorAlgebra.ι ℝ w from
      CliffordAlgebra.involute_ι w, neg_mul, mul_eq_involute_mul a w, ha, neg_mul, neg_neg]
  | mul b c hb hc => rw [← mul_assoc, hb, mul_assoc, hc, map_mul, mul_assoc]
  | add b c hb hc => rw [mul_add, hb, hc, map_add, add_mul]

theorem grassmannParity_mem {W : Opens (EuclideanSpace ℝ (Fin p))}
    (f : grassmannFunctions p q W) : grassmannParity f.1 ∈ grassmannFunctions p q W := fun s => by
  have h : ∀ x, (grassmannBasis q).repr (CliffordAlgebra.involute (f.1 x)) s =
      ∑ t, (grassmannBasis q).repr (f.1 x) t *
        (grassmannBasis q).repr (CliffordAlgebra.involute (grassmannBasis q t)) s := fun x => by
    conv_lhs => rw [← (grassmannBasis q).sum_repr (f.1 x)]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul]
  simp only [grassmannParity, h]
  exact contMDiff_finsetSum fun t _ => (f.2 t).mul contMDiff_const

/-- The superalgebra of functions of a superdomain. -/
def domainAlgebra (p q : ℕ) (W : Opens (EuclideanSpace ℝ (Fin p))) : SuperCommAlgebra where
  carrier := grassmannFunctions p q W
  parity := AlgEquiv.ofBijective
    { toFun := fun f => ⟨grassmannParity f.1, grassmannParity_mem f⟩
      map_one' := Subtype.ext (funext fun _ => map_one CliffordAlgebra.involute)
      map_mul' := fun _ _ => Subtype.ext (funext fun _ => map_mul CliffordAlgebra.involute _ _)
      map_zero' := Subtype.ext (funext fun _ => map_zero CliffordAlgebra.involute)
      map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add CliffordAlgebra.involute _ _)
      commutes' := fun _ => Subtype.ext (funext fun _ => AlgHom.commutes _ _) }
    (Function.Involutive.bijective fun _ =>
      Subtype.ext (funext fun _ => CliffordAlgebra.involute_involutive _))
  parity_parity _ := Subtype.ext (funext fun _ => CliffordAlgebra.involute_involutive _)
  even_comm _ _ h := Subtype.ext (funext fun x =>
    exterior_even_comm _ _ (congrFun (congrArg Subtype.val h) x))
  odd_comm _ _ h := Subtype.ext (funext fun x =>
    exterior_odd_comm _ _ (congrFun (congrArg Subtype.val h) x))

/-- The restriction of functions to a smaller open set. -/
def domainRestrict {V V' : Opens (EuclideanSpace ℝ (Fin p))} (h : V ≤ V') :
    SuperCommAlgebra.Hom (domainAlgebra p q V') (domainAlgebra p q V) where
  toAlgHom :=
    { toFun := fun f => ⟨fun x => f.1 (Opens.inclusion h x), fun s =>
        (f.2 s).comp (contMDiff_inclusion h)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  map_parity _ := rfl

/-- An open subset of an open subset of `ℝ^p`, as an open subset of `ℝ^p`. -/
def openImage {W : Opens (EuclideanSpace ℝ (Fin p))} (U : Opens W) :
    Opens (EuclideanSpace ℝ (Fin p)) :=
  ⟨Subtype.val '' (U : Set W), W.2.isOpenMap_subtype_val _ U.2⟩

theorem openImage_mono {W : Opens (EuclideanSpace ℝ (Fin p))} {U V : Opens W} (h : U ≤ V) :
    openImage U ≤ openImage V :=
  Set.image_mono h

theorem superDomain_glue (p q : ℕ) (W : Opens (EuclideanSpace ℝ (Fin p))) {ι : Type}
    (U : ι → Opens W) (s : ∀ i, domainAlgebra p q (openImage (U i)))
    (hs : ∀ i j, domainRestrict (openImage_mono (inf_le_left : U i ⊓ U j ≤ U i)) (s i) =
      domainRestrict (openImage_mono (inf_le_right : U i ⊓ U j ≤ U j)) (s j)) :
    ∃! a : domainAlgebra p q (openImage (iSup U)),
      ∀ i, domainRestrict (openImage_mono (le_iSup U i)) a = s i := by
  have hcov : ∀ x : openImage (iSup U), ∃ i, x.1 ∈ openImage (U i) := fun x => by
    obtain ⟨w, hw, hwx⟩ := x.2
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hw
    exact ⟨i, w, hi, hwx⟩
  choose c hc using hcov
  have hag : ∀ (x : openImage (iSup U)) i (hi : x.1 ∈ openImage (U i)),
      (s (c x)).1 ⟨x.1, hc x⟩ = (s i).1 ⟨x.1, hi⟩ := fun x i hi => by
    have hm : x.1 ∈ openImage (U (c x) ⊓ U i) := by
      obtain ⟨w, hw, hwx⟩ := hc x
      obtain ⟨w', hw', hwx'⟩ := hi
      obtain rfl := Subtype.ext (hwx.trans hwx'.symm)
      exact ⟨w, ⟨hw, hw'⟩, hwx⟩
    exact congrFun (congrArg Subtype.val (hs (c x) i)) ⟨x.1, hm⟩
  let a : openImage (iSup U) → ExteriorAlgebra ℝ (Fin q → ℝ) := fun x => (s (c x)).1 ⟨x.1, hc x⟩
  have ha : a ∈ grassmannFunctions p q (openImage (iSup U)) := fun t x => by
    classical
    let r : EuclideanSpace ℝ (Fin p) → ℝ := fun y =>
      if hy : y ∈ openImage (iSup U) then (grassmannBasis q).repr (a ⟨y, hy⟩) t else 0
    have e₁ : (fun y : openImage (iSup U) => (grassmannBasis q).repr (a y) t) =
        fun y => r y.1 := funext fun y => by simp only [r, dif_pos y.2]
    have e₂ : (fun y : openImage (U (c x)) => r y.1) =
        fun y => (grassmannBasis q).repr ((s (c x)).1 y) t := funext fun y => by
      have hy : y.1 ∈ openImage (iSup U) := openImage_mono (le_iSup U (c x)) y.2
      simp only [r, dif_pos hy, a, hag ⟨y.1, hy⟩ (c x) y.2]
    rw [e₁]
    refine (contMDiffAt_subtype_iff (f := r)).mpr ?_
    have := (s (c x)).2 t ⟨x.1, hc x⟩
    rw [← e₂] at this
    exact (contMDiffAt_subtype_iff (f := r) (x := (⟨x.1, hc x⟩ : openImage (U (c x))))).mp this
  refine ⟨⟨a, ha⟩, fun i => Subtype.ext (funext fun x =>
      hag ⟨x.1, openImage_mono (le_iSup U i) x.2⟩ i x.2),
    fun b hb => Subtype.ext (funext fun x => ?_)⟩
  exact congrFun (congrArg Subtype.val (hb (c x))) ⟨x.1, hc x⟩

/-- The superdomain `W^{p|q}`. -/
def superDomain (p q : ℕ) (W : Opens (EuclideanSpace ℝ (Fin p))) : Supermanifold.{0} where
  space := W
  evenDim := p
  oddDim := q
  functions U := domainAlgebra p q (openImage U)
  constants := Algebra.ofId ℝ _
  restrict h := domainRestrict (openImage_mono h)
  restrict_refl _ _ := rfl
  restrict_restrict _ _ _ := rfl
  glue U s hs := superDomain_glue p q W U s hs
  locallyTrivial x := by
    let e : (⊤ : Opens W) ≃ₜ W :=
      { toFun := Subtype.val
        invFun := fun w => ⟨w, trivial⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h₁ : ∀ V, V ≤ W → openImage (chartPreimage e V) = V := fun V hV => by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨w, ⟨u, hu, rfl⟩, rfl⟩; exact hu
      · intro y hy; exact ⟨⟨y, hV hy⟩, ⟨⟨⟨y, hV hy⟩, trivial⟩, hy, rfl⟩, rfl⟩
    refine ⟨⊤, W, e, trivial, fun V hV => (AlgEquiv.ofAlgHom
      (domainRestrict (h₁ V hV).ge).toAlgHom (domainRestrict (h₁ V hV).le).toAlgHom rfl
        rfl).toRingEquiv,
      fun V h c => rfl, fun V h a => rfl, fun V V' h h' a y => rfl⟩

end Supermanifold
