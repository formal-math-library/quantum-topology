/-
Kuperberg's rule for the co-opposite Hopf algebra, on the manifold with the opposite orientation.
-/
import Canon.Lemmas.Kuperberg.Orientation
import Canon.Lemmas.Kuperberg.ReversalMove

/-!
# The mirror image of Kuperberg's rule

Let `A` be a finite-dimensional Hopf algebra over a field, with a right integral `μ_R` and a right
co-integral `e_R` such that `μ_R e_R = 1`. When the orientation of a 3-manifold changes, all
rotations and twists of a framed Heegaard diagram change their sign. Kuperberg states (p. 34) that
this is made good by the co-opposite Hopf algebra, `#(M, A) = #(-M, A^cop)`. This file proves the
identity for the contraction of every framed code.

The co-opposite has the antipode `S⁻¹`, the integrals `μ_L` and `e_R`, the phase element `a⁻¹`, the
dual phase element `α` and the tilt `T⁻¹`. Its twisted integral of index `-θ` is the twisted
integral of `A` of index `θ`, and its twisted co-integral of index `-θ` is `S e_θ`. In the code of
the manifold with the opposite orientation a crossing carries one power of `S` less than in the code
of the manifold, and the lower circles are run through backwards; the missing power of `S` is the
one on `e_θ`.

## Main definitions

* `Supplements.MirrorImage.copPair P`: the normalised pair of integrals of the co-opposite with
  the same co-integral.

## Main results

* `Supplements.MirrorImage.contraction_comp_antipode`: an antipode on all crossings can be moved
  to the lower circles, which are then run through backwards.
* `Supplements.MirrorImage.framedContraction_cop`: the identity of the two contractions.
-/

open Coalgebra HopfAlgebra WithConv TensorProduct Kuperberg

namespace Supplements.MirrorImage

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A]

/-- The right integrals on the co-opposite are the left integrals on the Hopf algebra. -/
theorem isRightIntegralOn_cop_iff (μ : A →ₗ[k] k) :
    Hopf.IsRightIntegralOn k (A := Hopf.Cop k A) μ ↔ Hopf.IsLeftIntegralOn k (A := A) μ := by
  refine forall_congr' fun a => ?_
  have h (t : A ⊗[k] A) : TensorProduct.lid k A (μ.rTensor A (TensorProduct.comm k A A t)) =
      TensorProduct.rid k A (μ.lTensor A t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add s t hs ht => simp only [map_add, hs, ht]
  exact Eq.congr (h _) rfl

variable [FiniteDimensional k A]

/-- The normalised pair of integrals of the co-opposite which has the same co-integral. -/
noncomputable def copPair (P : IntegralPair k A) : IntegralPair k (Hopf.Cop k A) :=
  IntegralPair.mk (H := Hopf.Cop k A) (twistedIntegral (H := A) P 1) (P.cointegral : A)
    ((isRightIntegralOn_cop_iff _).2 (isLeftIntegralOn_twistedIntegral_one P))
    P.isRightIntegral (twistedIntegral_one_cointegral P)

/-- The phase element of the co-opposite is the inverse of the phase element. -/
theorem phaseElement_copPair (P : IntegralPair k A) :
    phaseElement (copPair P) = (antipode k (phaseElement P) : A) := by
  have ha := isGroupLikeElem_phaseElement P
  have h1 : phaseElement (copPair P) =
      TensorProduct.lid k A ((twistedIntegral P 1).rTensor A (comul (R := k) P.cointegral)) :=
    Hopf.Cop.rid_lTensor_comm (k := k) (A := A) (twistedIntegral P 1) (comul P.cointegral)
  have h2 (t : A ⊗[k] A) : TensorProduct.lid k A ((twistedIntegral P 1).rTensor A t) =
      TensorProduct.lid k A (P.integral.rTensor A (t * (phaseElement P ⊗ₜ phaseElement P))) *
        antipode k (phaseElement P) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [twistedIntegral_one_apply, mul_assoc, ha.mul_antipode_cancel]
    | add s t hs ht => simp only [map_add, add_mul, hs, ht]
  have h3 : P.cointegral * phaseElement P = P.cointegral := by
    rw [P.isRightIntegral (phaseElement P), ha.counit_eq_one, one_smul]
  have h4 : TensorProduct.lid k A (P.integral.rTensor A (comul P.cointegral)) = 1 := by
    rw [P.isRightIntegralOn P.cointegral, P.integral_cointegral, one_smul]
  refine h1.trans ((h2 _).trans ?_)
  rw [← ha.comul_eq_tmul_self, ← Bialgebra.comul_mul, h3, h4, one_mul]

/-- The dual phase element of the co-opposite is the dual phase element. -/
theorem dualPhase_copPair_apply (P : IntegralPair k A) (x : A) :
    dualPhase (H := Hopf.Cop k A) (copPair P) x = dualPhase P x := by
  change twistedIntegral P 1 (x * P.cointegral) = P.integral (x * P.cointegral)
  rw [twistedIntegral_one_apply, mul_assoc, P.isRightIntegral,
    (isGroupLikeElem_phaseElement P).counit_eq_one, one_smul]

/-- The integer powers of the phase element of the co-opposite. -/
theorem phaseElementPow_copPair (P : IntegralPair k A) (m : ℤ) :
    @Eq A (phaseElementPow (H := Hopf.Cop k A) (copPair P) m) (phaseElementPow P (-m)) := by
  have hb := phaseElement_copPair P
  have hc : @Eq A (antipode k (A := Hopf.Cop k A) (phaseElement (copPair P))) (phaseElement P) :=
    (congrArg (Hopf.DrinfeldDouble.antipodeInv k A) hb).trans
      (Hopf.DrinfeldDouble.antipodeInv_antipode k A _)
  refine (congrArg₂ (fun b c : A => if 0 ≤ m then b ^ m.toNat else c ^ (-m).toNat) hb hc).trans ?_
  rw [phaseElementPow]
  obtain hm | rfl | hm := lt_trichotomy m 0
  · rw [if_neg hm.not_ge, if_pos (by omega)]
  · simp
  · rw [if_pos hm.le, if_neg (by omega), neg_neg]

/-- The twisted integrals of the co-opposite are those of the Hopf algebra, with the opposite
half-integer index: the index `m - 1/2` becomes `1/2 - m`. -/
theorem twistedIntegral_copPair_apply (P : IntegralPair k A) (m : ℤ) (x : A) :
    twistedIntegral (H := Hopf.Cop k A) (copPair P) m x = twistedIntegral P (1 - m) x := by
  have h : twistedIntegral (H := Hopf.Cop k A) (copPair P) m x =
      twistedIntegral P 1 (x * phaseElementPow P (-m)) :=
    congrArg (fun y : A => twistedIntegral P 1 (x * y)) (phaseElementPow_copPair P m)
  rw [h, twistedIntegral_apply, twistedIntegral_apply,
    phaseElementPow_eq_zpow, phaseElementPow_eq_zpow, phaseElementPow_eq_zpow, mul_assoc,
    ← Units.val_mul, ← zpow_add, neg_add_eq_sub]

/-- The dual phase element of the co-opposite after its antipode. -/
theorem dualPhase_comp_antipode_copPair (P : IntegralPair k A) :
    @Eq (A →ₗ[k] k) (dualPhase (copPair P) ∘ₗ antipode k (A := Hopf.Cop k A))
      (dualPhase P ∘ₗ antipode k) := by
  refine LinearMap.ext fun y : A => ?_
  refine (dualPhase_copPair_apply P (Hopf.DrinfeldDouble.antipodeInv k A y)).trans ?_
  have h := LinearMap.congr_fun (dualPhase_comp_antipode_antipode P)
    (Hopf.DrinfeldDouble.antipodeInv k A y)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Hopf.DrinfeldDouble.antipode_antipodeInv] at h
  exact h.symm

omit [FiniteDimensional k A] in
/-- The convolution powers of a linear form on the co-opposite. -/
theorem convForm_pow (f : A →ₗ[k] k) (n : ℕ) :
    Hopf.Cop.convForm f ^ n = Hopf.Cop.convForm (toConv f ^ n).ofConv := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih, pow_succ']
    exact Hopf.Cop.convForm_mul (toConv f ^ n) (toConv f)

/-- The convolution powers of the dual phase element of the co-opposite. -/
theorem dualPhasePow_copPair_apply (P : IntegralPair k A) (m : ℤ) (x : A) :
    dualPhasePow (H := Hopf.Cop k A) (copPair P) m x = dualPhasePow P m x := by
  have h1 : toConv (dualPhase (H := Hopf.Cop k A) (copPair P)) =
      Hopf.Cop.convForm (dualPhase P) :=
    WithConv.ext (LinearMap.ext (dualPhase_copPair_apply P))
  have h2 : toConv (dualPhase (copPair P) ∘ₗ antipode k (A := Hopf.Cop k A)) =
      Hopf.Cop.convForm (dualPhase P ∘ₗ antipode k) :=
    WithConv.ext (dualPhase_comp_antipode_copPair P)
  rw [dualPhasePow, dualPhasePow, h1, h2, convForm_pow, convForm_pow]
  split_ifs <;> rfl

/-- The twisted co-integrals of the co-opposite are the images of the twisted co-integrals under
the antipode. -/
theorem twistedCointegral_copPair (P : IntegralPair k A) (m : ℤ) :
    @Eq A (twistedCointegral (H := Hopf.Cop k A) (copPair P) (1 - m))
      (antipode k (twistedCointegral P m)) := by
  have key (v : A) (hv : v = TensorProduct.lid k A
      ((dualPhasePow P (1 - m)).rTensor A (comul P.cointegral))) :
      v = antipode k (twistedCointegral P m) := by
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
    intro φ
    rw [map_sub, sub_eq_zero]
    have h1 := dualPhaseUnit_zpow_mul_apply_cointegral P (1 - m) (toConv φ)
    rw [← toConv_dualPhasePow] at h1
    have h2 : φ (twistedCointegral P (1 - m)) =
        (toConv φ * toConv (dualPhasePow P (1 - m))) P.cointegral :=
      apply_rid_lTensor_eq_mul' φ _ _
    rw [antipode_twistedCointegral, map_smul, smul_eq_mul, h2, ← h1, hv,
      ← apply_rid_lTensor]
    exact apply_rid_lTensor_eq_mul' _ _ _
  have h3 : dualPhasePow (H := Hopf.Cop k A) (copPair P) (1 - m) = dualPhasePow P (1 - m) :=
    LinearMap.ext (dualPhasePow_copPair_apply P (1 - m))
  have h4 : @Eq A (twistedCointegral (H := Hopf.Cop k A) (copPair P) (1 - m))
      (TensorProduct.lid k A ((dualPhasePow P (1 - m)).rTensor A (comul P.cointegral))) := by
    refine Eq.trans ?_ (Hopf.Cop.rid_lTensor_comm (dualPhasePow P (1 - m)) (comul P.cointegral))
    rw [twistedCointegral, h3]
    rfl
  exact key _ h4

/-- The antipode of the co-opposite, as a linear automorphism. -/
theorem antipodeEquiv_cop_zpow_apply (n : ℤ) (x : A) :
    @Eq A ((antipodeEquiv k (Hopf.Cop k A) ^ n) x) ((antipodeEquiv k A ^ (-n)) x) := by
  have h1 : antipodeEquiv k (Hopf.Cop k A) = ((antipodeEquiv k A)⁻¹ : A ≃ₗ[k] A) := by
    refine LinearEquiv.ext fun y : A => ?_
    apply (Hopf.antipode_bijective k A).1
    refine (Hopf.DrinfeldDouble.antipode_antipodeInv k A y).trans ?_
    exact (antipode_antipodeEquiv_inv_apply y).symm
  have h2 : antipodeEquiv k (Hopf.Cop k A) ^ n = (((antipodeEquiv k A)⁻¹ ^ n : A ≃ₗ[k] A)) := by
    rw [h1]
    rfl
  rw [zpow_neg, ← inv_zpow]
  exact LinearEquiv.congr_fun h2 x

/-- The maps `x ↦ ∑ f(x₁) x₂ g(x₃)` of the co-opposite. -/
theorem coadjoint_cop (f g : A →ₗ[k] k) :
    @Eq (A →ₗ[k] A) (coadjoint (H := Hopf.Cop k A) f g) (coadjoint g f) := by
  have key (u : A →ₗ[k] A) (hu : ∀ φ : A →ₗ[k] k, φ ∘ₗ u = φ ∘ₗ coadjoint g f) :
      u = coadjoint g f := by
    refine LinearMap.ext fun x => ?_
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
    intro φ
    rw [map_sub, sub_eq_zero]
    exact LinearMap.congr_fun (hu φ) x
  refine key _ fun φ => ?_
  refine (comp_coadjoint (H := Hopf.Cop k A) φ f g).trans ?_
  have h : Hopf.Cop.convForm f * Hopf.Cop.convForm φ * Hopf.Cop.convForm g =
      Hopf.Cop.convForm (toConv g * toConv φ * toConv f).ofConv := by
    have h1 := Hopf.Cop.convForm_mul (toConv f) (toConv φ)
    have h2 := Hopf.Cop.convForm_mul (toConv φ * toConv f) (toConv g)
    rw [ofConv_toConv, ofConv_toConv] at h1
    rw [h1, ← ofConv_toConv g, h2, mul_assoc]
  rw [comp_coadjoint]
  exact congrArg WithConv.ofConv h

/-- The tilt of the co-opposite is the inverse of the tilt. -/
theorem tilt_copPair_apply (P : IntegralPair k A) (x : A) :
    @Eq A (tilt (H := Hopf.Cop k A) (copPair P) x) (tiltInv P x) := by
  have h0 : (antipodeEquiv k (Hopf.Cop k A))⁻¹ * (antipodeEquiv k (Hopf.Cop k A))⁻¹ =
      antipodeEquiv k (Hopf.Cop k A) ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_ofNat, sq, mul_inv_rev]
  have h1 (y : A) : @Eq A (((antipodeEquiv k (Hopf.Cop k A))⁻¹ *
      (antipodeEquiv k (Hopf.Cop k A))⁻¹) y) (antipode k (antipode k y)) := by
    rw [h0]
    exact antipodeEquiv_cop_zpow_apply (-2) y
  have h2 : @Eq (A →ₗ[k] A) (coadjoint (H := Hopf.Cop k A) (dualPhase (copPair P))
      (dualPhase (copPair P) ∘ₗ antipode k (A := Hopf.Cop k A)))
      (coadjoint (dualPhase P ∘ₗ antipode k) (dualPhase P)) :=
    (congrArg₂ (coadjoint (H := Hopf.Cop k A)) (LinearMap.ext (dualPhase_copPair_apply P))
      (dualPhase_comp_antipode_copPair P)).trans
        (coadjoint_cop (dualPhase P) (dualPhase P ∘ₗ antipode k))
  exact (h1 _).trans
    (congrArg (fun y : A => antipode k (antipode k y)) (LinearMap.congr_fun h2 x))

/-- The inverse of the tilt of the co-opposite is the tilt. -/
theorem tiltInv_copPair_apply (P : IntegralPair k A) (x : A) :
    @Eq A (tiltInv (H := Hopf.Cop k A) (copPair P) x) (tilt P x) := by
  have h0 : (antipodeEquiv k A)⁻¹ * (antipodeEquiv k A)⁻¹ = antipodeEquiv k A ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_ofNat, sq, mul_inv_rev]
  have h1 (y : A) : @Eq A (antipode k (A := Hopf.Cop k A) (antipode k (A := Hopf.Cop k A) y))
      (((antipodeEquiv k A)⁻¹ * (antipodeEquiv k A)⁻¹) y) := by
    rw [h0]
    exact antipodeEquiv_cop_zpow_apply 2 y
  have h2 : @Eq (A →ₗ[k] A) (coadjoint (H := Hopf.Cop k A)
      (dualPhase (copPair P) ∘ₗ antipode k (A := Hopf.Cop k A)) (dualPhase (copPair P)))
      (coadjoint (dualPhase P) (dualPhase P ∘ₗ antipode k)) :=
    (congrArg₂ (coadjoint (H := Hopf.Cop k A)) (dualPhase_comp_antipode_copPair P)
      (LinearMap.ext (dualPhase_copPair_apply P))).trans
        (coadjoint_cop (dualPhase P ∘ₗ antipode k) (dualPhase P))
  exact (h1 _).trans (congrArg ((antipodeEquiv k A)⁻¹ * (antipodeEquiv k A)⁻¹)
    (LinearMap.congr_fun h2 x))

/-- The powers of the tilt of the co-opposite. -/
theorem tiltPow_copPair (P : IntegralPair k A) (t : ℤ) :
    @Eq (A →ₗ[k] A) (tiltPow (H := Hopf.Cop k A) (copPair P) t) (tiltPow P (-t)) := by
  have h : @Eq (A →ₗ[k] A) (tiltPow (H := Hopf.Cop k A) (copPair P) t)
      (if 0 ≤ t then tiltInv P ^ t.toNat else tilt P ^ (-t).toNat) :=
    congrArg₂ (fun b c : A →ₗ[k] A => if 0 ≤ t then b ^ t.toNat else c ^ (-t).toNat)
      (LinearMap.ext (tilt_copPair_apply P)) (LinearMap.ext (tiltInv_copPair_apply P))
  refine h.trans ?_
  rw [tiltPow]
  obtain ht | rfl | ht := lt_trichotomy t 0
  · rw [if_neg ht.not_ge, if_pos (by omega)]
  · simp
  · rw [if_pos ht.le, if_neg (by omega), neg_neg]

/-- The endomorphism of a crossing for the co-opposite has both exponents of the opposite sign. -/
theorem crossingMap_copPair_apply (P : IntegralPair k A) (n t : ℤ) (x : A) :
    @Eq A (crossingMap (H := Hopf.Cop k A) (copPair P) n t x) (crossingMap P (-n) (-t) x) :=
  (antipodeEquiv_cop_zpow_apply n _).trans
    (congrArg (antipodeEquiv k A ^ (-n)) (LinearMap.congr_fun (tiltPow_copPair P t) x))

variable {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq X]

/-- The contraction for the co-opposite runs through the lower circles backwards. -/
theorem contraction_cop (b : Module.Basis ι k A) (lower : List (A × List X))
    (upper : List ((A →ₗ[k] k) × List X)) (f : X → A →ₗ[k] A) :
    contraction (H := Hopf.Cop k A) b lower upper f =
      contraction b (lower.map fun c => (c.1, c.2.reverse)) upper f := by
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  simp only [circleWeight, List.map_map, Function.comp_def]
  congr 1
  refine List.map_congr_left fun c _ => ?_
  have h := Hopf.Cop.prod_map_convForm (k := k) (A := A) (c.2.map fun x => toConv (b.coord (a x)))
  simp only [List.map_map, Function.comp_def] at h
  rw [List.map_reverse]
  exact congrArg (fun F : WithConv (Hopf.Cop k A →ₗ[k] k) => F c.1) h

omit [FiniteDimensional k A] [Fintype X] in
/-- Reversing the lists of the circles does not change how often a crossing occurs. -/
theorem count_flatten_map_reverse {D E : Type*} (g : D → E) (l : List (D × List X)) (x : X) :
    ((l.map fun c => (g c.1, c.2.reverse)).map Prod.snd).flatten.count x =
      (l.map Prod.snd).flatten.count x := by
  simp only [List.count_flatten, List.map_map, Function.comp_def, List.count_reverse]

omit [FiniteDimensional k A] in
/-- An antipode on all crossings can be moved to the vectors of the lower circles, which are then
run through backwards. -/
theorem contraction_comp_antipode (b : Module.Basis ι k A) (lower : List (A × List X))
    (upper : List ((A →ₗ[k] k) × List X)) (f : X → A →ₗ[k] A)
    (hl : ∀ x, (lower.map Prod.snd).flatten.count x = 1)
    (hu : ∀ x, (upper.map Prod.snd).flatten.count x = 1) :
    contraction b lower upper (fun x => f x ∘ₗ antipode k) =
      contraction b (lower.map fun c => (antipode k c.1, c.2.reverse)) upper f := by
  classical
  have hl' (x : X) :=
    (count_flatten_map_reverse (antipode k (A := A)) lower x).trans (hl x)
  rw [contraction_eq_basisContraction b lower upper _ hl hu,
    contraction_eq_basisContraction b _ upper f hl' hu]
  have hU : ⇑(upperForm upper hu fun x => f x ∘ₗ antipode k) =
      fun h => upperForm upper hu f fun x => antipode k (h x) := by
    funext h
    simp only [upperForm, circleForm_apply]
    rfl
  rw [hU, ← basisContraction_comp b (lowerForm lower hl) (upperForm upper hu f) fun _ => antipode k]
  congr 1
  funext φ
  simp only [lowerForm, circleForm_apply, List.map_map, Function.comp_def]
  congr 1
  refine List.map_congr_left fun d _ => ?_
  simp only [LinearEquiv.coe_coe, WithConv.symm_linearEquiv_apply]
  rw [prod_map_toConv_comp_reverse convMul_comp_antipode counit_comp_antipode]
  rfl

/-- **The mirror image.** Kuperberg's contraction for the co-opposite Hopf algebra, with all
rotations and twists of the opposite sign, is the contraction for the Hopf algebra. -/
theorem framedContraction_cop (b : Module.Basis ι k A) (P : IntegralPair k A)
    (lower upper : List (ℤ × List X)) (n t : X → ℤ)
    (hl : ∀ x, (lower.map Prod.snd).flatten.count x = 1)
    (hu : ∀ x, (upper.map Prod.snd).flatten.count x = 1) :
    framedContraction (H := Hopf.Cop k A) b (copPair P) (lower.map fun c => (1 - c.1, c.2))
        (upper.map fun c => (1 - c.1, c.2)) (fun x => 1 - n x) (fun x => -t x) =
      framedContraction b P lower upper n t := by
  have h1 : @Eq (List (A × List X)) ((lower.map fun c => (1 - c.1, c.2)).map fun c =>
      (twistedCointegral (H := Hopf.Cop k A) (copPair P) c.1, c.2))
      (lower.map fun c => (antipode k (twistedCointegral P c.1), c.2)) := by
    rw [List.map_map]
    exact List.map_congr_left fun c _ => Prod.ext (twistedCointegral_copPair P c.1) rfl
  have h2 : @Eq (List ((A →ₗ[k] k) × List X)) ((upper.map fun c => (1 - c.1, c.2)).map fun c =>
      (twistedIntegral (H := Hopf.Cop k A) (copPair P) c.1, c.2))
      (upper.map fun c => (twistedIntegral P c.1, c.2)) := by
    rw [List.map_map]
    refine List.map_congr_left fun c _ => Prod.ext (LinearMap.ext fun x : A => ?_) rfl
    refine (twistedIntegral_copPair_apply P (1 - c.1) x).trans ?_
    rw [sub_sub_cancel]
  have h3 : @Eq (X → A →ₗ[k] A)
      (fun x => crossingMap (H := Hopf.Cop k A) (copPair P) (1 - n x) (-t x))
      (fun x => crossingMap P (n x - 1) (t x)) := by
    refine funext fun x => LinearMap.ext fun y : A => ?_
    refine (crossingMap_copPair_apply P (1 - n x) (-t x) y).trans ?_
    rw [neg_sub, neg_neg]
    rfl
  have h4 : (fun x => crossingMap P (n x) (t x)) =
      fun x => crossingMap P (n x - 1) (t x) ∘ₗ antipode k := by
    refine funext fun x => ?_
    have h := crossingMap_add_left P (n x - 1) (t x) 1
    rwa [sub_add_cancel, zpow_one] at h
  have hl' (x : X) := (count_flatten_map_snd_map (twistedCointegral P) lower x).trans (hl x)
  have hu' (x : X) := (count_flatten_map_snd_map (twistedIntegral P) upper x).trans (hu x)
  have h5 : framedContraction b P lower upper n t = _ :=
    (congrArg (contraction b _ _) h4).trans (contraction_comp_antipode b _ _ _ hl' hu')
  rw [h5]
  refine Eq.trans ?_ ((contraction_cop b (lower.map fun c => (antipode k (twistedCointegral P c.1),
    c.2)) (upper.map fun c => (twistedIntegral P c.1, c.2))
      fun x => crossingMap P (n x - 1) (t x)).trans ?_)
  · exact congr (congrArg₂ (contraction (H := Hopf.Cop k A) b) h1 h2) h3
  · rw [List.map_map, List.map_map]
    rfl

end Supplements.MirrorImage
