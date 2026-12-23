import Canon.Lemmas.Soergel.Bridge
import Canon.Lemmas.Soergel.SymmetricBalanced
import Canon.Lemmas.Soergel.Yified.StabilisationModel

/-!
# Twisted actions on the models of the crossings

The models `Fp` and `Fm` of a crossing on a complex `X` with a twisted action carry the twisted
action of the composite: on the two strands of the crossing the map back acts with opposite
signs, and the operators of `X` act componentwise. When the homotopy of the upper strand of `X`
is zero the higher homotopies differ from those of `X` by one term, which is computed.

## Main definitions

* `Soergel.TwistedAction.posCrossing`, `Soergel.TwistedAction.negCrossing`: the actions.

## Main results

* `Soergel.IsTwistedAction.swap`: the relations of a single crossing.
* `Soergel.TwistedAction.posCrossing_u`, `Soergel.TwistedAction.negCrossing_u`.
-/

noncomputable section

namespace Soergel

section Ring

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Ring A] {i j : ι}

/-- The homotopies of a single crossing of the strands `i` and `j` with map back `β`. -/
def swapXi (i j : ι) (β : A) (p : ι) : A :=
  if p = i then β else if p = j then -β else 0

/-- A map back with both composites `x i - y j`, on which `x` and `y` act alike, gives the
relations of the transposition of `i` and `j`. -/
theorem IsTwistedAction.swap (hij : i ≠ j) {x y : ι → A} {d β : A}
    (hxx : ∀ p q, Commute (x p) (x q)) (hyy : ∀ p q, Commute (y p) (y q))
    (hxy : ∀ p q, Commute (x p) (y q)) (hxd : ∀ p, Commute (x p) d) (hyd : ∀ p, Commute (y p) d)
    (hxβ : ∀ p, Commute (x p) β) (hyβ : ∀ p, Commute (y p) β) (hd : d * d = 0) (hβ : β * β = 0)
    (hdβ : d * β + β * d = x i - y j) (hsum : x i + x j = y i + y j)
    (hne : ∀ p, p ≠ i → p ≠ j → x p = y p) (hβy : ∀ p, β * x p = β * y p) :
    IsTwistedAction (Equiv.swap i j) x y d (swapXi i j β) (fun _ => 0) (fun _ => ⊤) ⊤ := by
  have hdξ : ∀ p, d * swapXi i j β p + swapXi i j β p * d = x p - y (Equiv.swap i j p) :=
      fun p => by
      unfold swapXi
      by_cases hp : p = i
      · rw [if_pos hp, hp, Equiv.swap_apply_left, hdβ]
      by_cases hq : p = j
      · rw [if_neg hp, if_pos hq, hq, Equiv.swap_apply_right, mul_neg, neg_mul, ← neg_add, hdβ,
          neg_sub, sub_eq_sub_iff_add_eq_add, add_comm (x j), ← add_comm (y i)]
        exact hsum.symm.trans (by abel)
      · rw [if_neg hp, if_neg hq, mul_zero, zero_mul, add_zero,
          Equiv.swap_apply_of_ne_of_ne hp hq, hne p hp hq, sub_self]
  have hdu : ∀ l : ℕ, d * (0 : A) - 0 * d =
      ∑ p, hTwo l (x p) (y (Equiv.swap i j p)) * swapXi i j β p := fun l => by
      rw [mul_zero, zero_mul, sub_zero, eq_comm]
      have hc : ∀ p q, Commute β (hTwo l (x p) (y q)) := fun p q =>
        commute_hTwo (hxβ p).symm (hyβ q).symm l
      have h0 : ∀ p q, β * hTwo l (x p) (y q) = β * hTwo l (x p) (x q) := fun p q =>
        (BimoduleComplex.mul_hTwo_congr (hβy q) (hxβ p).symm (hyβ q).symm (hxy q q) l).symm
      rw [Finset.sum_eq_add i j hij (fun c _ hc' => by simp [swapXi, hc'.1, hc'.2]) (by simp)
        (by simp)]
      simp only [swapXi, if_true, if_neg hij.symm, Equiv.swap_apply_left, Equiv.swap_apply_right,
        mul_neg, ← sub_eq_add_neg]
      rw [← (hc i j).eq, ← (hc j i).eq, h0, h0, hTwo_comm (hxx i j), sub_self]
  exact
    { x_x := hxx
      y_y := hyy
      x_y := hxy
      x_d := hxd
      y_d := hyd
      x_ξ p q := by
        unfold swapXi
        split_ifs
        exacts [hxβ p, (hxβ p).neg_right, Commute.zero_right _]
      y_ξ p q := by
        unfold swapXi
        split_ifs
        exacts [hyβ p, (hyβ p).neg_right, Commute.zero_right _]
      x_u _ _ := Commute.zero_right _
      y_u _ _ := Commute.zero_right _
      u_u _ _ := Commute.zero_right _
      u_ξ _ _ := Commute.zero_left _
      d_d := hd
      ξ_sq p := by
        unfold swapXi
        split_ifs <;> simp [hβ]
      ξ_ξ p q := by
        unfold swapXi
        split_ifs <;> simp [hβ]
      map_symmetric := map_symmetric_of_swap hij hne hsum
        (mul_eq_mul_of_homotopy (hxx i j) (hyy i j) (hxy j j) (hxd j) (hyd j) (hxβ j) (hyβ j)
          (hβy j) hdβ hsum)
      d_ξ := hdξ
      u_zero := rfl
      u_eq_zero := fun _ _ => rfl
      x_deg := fun _ => trivial
      y_deg := fun _ => trivial
      d_deg := trivial
      ξ_deg := fun _ => trivial
      u_deg := fun _ => trivial
      d_u := fun l _ => hdu l }

/-- The sum in the higher homotopies of the composite of a crossing with an action that is zero
on its upper strand has one term, in which the middle variable may be taken on the left. -/
theorem sum_swapXi_hThree (hij : i ≠ j) {x y z η : ι → A} {τ : Equiv.Perm ι} {β : A} (hη : η j = 0)
    (hxβ : ∀ p, Commute (x p) β)
    (hyβ : Commute (y i) β) (hzβ : Commute (z (τ i)) β) (hβy : β * x i = β * y i) (l : ℕ) :
    ∑ p, hThree l (x p) (y (Equiv.swap i j p)) (z (τ (Equiv.swap i j p))) *
        (swapXi i j β p * η (Equiv.swap i j p)) =
      -(hThree l (x j) (x i) (z (τ i)) * (β * η i)) := by
  have key : ∀ l : ℕ,
      β * hThree l (x j) (x i) (z (τ i)) = β * hThree l (x j) (y i) (z (τ i)) := by
    intro l
    induction l with
    | zero => simp [hThree]
    | succ l ih =>
      have h2 : ∀ l : ℕ, β * hTwo l (x i) (z (τ i)) = β * hTwo l (y i) (z (τ i)) := by
        intro l
        induction l with
        | zero => simp
        | succ l ih =>
          rw [hTwo_succ, hTwo_succ, mul_add, mul_add, ← mul_assoc, hβy, mul_assoc,
            ← mul_assoc β, hyβ.symm.eq, mul_assoc (y i), ih, ← mul_assoc, hyβ.eq, mul_assoc]
      rw [hThree, hThree, mul_add, mul_add, h2, ← mul_assoc, ← (hxβ j).eq, mul_assoc, ih,
        ← mul_assoc, (hxβ j).eq, mul_assoc]
  rw [Finset.sum_eq_single j, Equiv.swap_apply_right]
  · have hj : swapXi i j β j = -β := by simp [swapXi, hij.symm]
    rw [hj, neg_mul, mul_neg, ← mul_assoc, ← mul_assoc,
      ← (commute_hThree (hxβ j).symm (hxβ i).symm hzβ.symm l).eq,
      ← (commute_hThree (hxβ j).symm hyβ.symm hzβ.symm l).eq, key]
  · intro p _ hp
    by_cases h : p = i
    · rw [h, Equiv.swap_apply_left, hη, mul_zero, mul_zero]
    · rw [swapXi, if_neg h, if_neg hp, zero_mul, mul_zero]
  · exact fun h => absurd (Finset.mem_univ j) h

end Ring

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {i j : Fin n} {X : BimoduleComplex k n}

namespace Fp

variable (i j X) in
/-- Componentwise operators with one coefficient on all the components. -/
def operatorHom : Module.End k X.carrier →+* Module.End k (Fp i j X).carrier where
  toFun F := operator i j F 1
  map_one' := LinearMap.ext fun _ => Fp.ext rfl rfl (by simp [p2_operator])
  map_mul' F G := by rw [operator_mul, mul_one]
  map_zero' := operator_zero 1
  map_add' _ _ := LinearMap.ext fun _ => Fp.ext (by simp [p0_operator]) (by simp [p1_operator])
    (by simp [p2_operator])

theorem operatorHom_apply (F : Module.End k X.carrier) :
    operatorHom i j X F = operator i j F 1 :=
  rfl

variable (i j X) in
/-- The part of the differential that comes from the crossing. -/
def crossingD : Module.End k (Fp i j X).carrier :=
  Fp.lift i j 0 0 (Fp.p0 i j + X.xl i ∘ₗ Fp.p1 i j)

variable (i j X) in
/-- The map back of the crossing. -/
def crossingBack : Module.End k (Fp i j X).carrier :=
  Fp.lift i j (-(X.xl j ∘ₗ Fp.p2 i j)) (Fp.p2 i j) 0

theorem crossingD_add_operator :
    crossingD i j X + operator i j X.d (-1) = (Fp i j X).d :=
  LinearMap.ext fun _ => Fp.ext (by simp [crossingD, p0_lift, p0_operator, p0_d])
    (by simp [crossingD, p1_lift, p1_operator, p1_d])
    (by simp [crossingD, p2_lift, p2_operator, p2_d, sub_eq_add_neg])

theorem crossingD_operator {F : Module.End k X.carrier}
    (hF : ∀ p, Commute F (X.xl p : Module.End k X.carrier)) (c : k) :
    crossingD i j X * operator i j F c =
      operator i j F 1 * crossingD i j X := by
  refine LinearMap.ext fun u => Fp.ext ?_ ?_ ?_ <;>
    simp only [Module.End.mul_apply, crossingD, p0_lift, p1_lift, p2_lift, p0_operator,
      p1_operator, p2_operator, LinearMap.zero_apply, LinearMap.add_apply, LinearMap.comp_apply,
      map_zero, map_add, one_smul]
  exact congrArg _ (LinearMap.congr_fun (hF i).eq _).symm

theorem crossingBack_operator {F : Module.End k X.carrier}
    (hF : ∀ p, Commute F (X.xl p : Module.End k X.carrier)) (c : k) :
    crossingBack i j X * operator i j F c = c • (operator i j F 1 * crossingBack i j X) := by
  refine LinearMap.ext fun u => Fp.ext ?_ ?_ ?_ <;>
    simp only [Module.End.mul_apply, crossingBack, p0_lift, p1_lift, p2_lift, p0_operator,
      p1_operator, p2_operator, LinearMap.zero_apply, LinearMap.smul_apply, LinearMap.neg_apply,
      LinearMap.comp_apply, map_zero, map_neg, map_smul, smul_neg, smul_zero]
  exact congrArg Neg.neg (congrArg _ (LinearMap.congr_fun (hF j).eq _).symm)

theorem hasBidegree_crossingBack : (Fp i j X).HasBidegree (crossingBack i j X) 2 (-1) := by
  intro a b u hu
  obtain ⟨-, -, h2⟩ := (mem_piece_iff _ _ a b u).mp hu
  refine (mem_piece_iff _ _ _ _ _).mpr ⟨?_, ?_, ?_⟩ <;>
    simp only [crossingBack, p0_lift, p1_lift, p2_lift, LinearMap.neg_apply, LinearMap.comp_apply,
      LinearMap.zero_apply, zero_mem]
  · refine neg_mem ?_
    convert! X.xl_mem j _ _ _ h2 using 2
    ring
  · convert! h2 using 2
    ring

theorem commute_crossingD_xl (p : Fin n) :
    Commute ((Fp i j X).xl p : Module.End k (Fp i j X).carrier) (crossingD i j X) := by
  refine LinearMap.ext fun u => Fp.ext ?_ ?_ ?_ <;>
    simp only [Module.End.mul_apply, crossingD, p0_xl, p1_xl, p2_xl, p0_lift, p1_lift, p2_lift,
      LinearMap.zero_apply, LinearMap.add_apply, LinearMap.comp_apply, map_zero, map_add, neg_zero,
      sub_zero, add_zero, smul_zero, map_smul, X.xl_comm_apply p i, smul_add,
      smul_sub, smul_neg]
  abel

theorem commute_crossingBack_xl (p : Fin n) :
    Commute ((Fp i j X).xl p : Module.End k (Fp i j X).carrier) (crossingBack i j X) := by
  refine LinearMap.ext fun u => Fp.ext ?_ ?_ ?_ <;>
    simp only [Module.End.mul_apply, crossingBack, p0_xl, p1_xl, p2_xl, p0_lift, p1_lift, p2_lift,
      LinearMap.zero_apply, LinearMap.neg_apply, LinearMap.comp_apply, map_zero, map_neg,
      X.xl_comm_apply j p, neg_add_cancel, smul_zero, neg_neg, add_zero]
  rw [sub_self, smul_zero, add_zero]

theorem isTwistedAction_crossing (hij : i ≠ j) :
    IsTwistedAction (Equiv.swap i j) (Fp i j X).xl (fun p => operatorHom i j X (X.xl p))
      (crossingD i j X) (swapXi i j (crossingBack i j X)) (fun _ => 0) (fun _ => ⊤) ⊤ := by
  have hxl : ∀ p q, Commute (X.xl p : Module.End k X.carrier) (X.xl q) := fun p q => X.xl_comm p q
  have hmem : ∀ p, operatorHom i j X (X.xl p) ∈ (Fp i j X).biCentralizer := fun p =>
    operator_mem_biCentralizer (TwistedAction.xl_mem_biCentralizer X p) 1
  refine IsTwistedAction.swap hij (fun p q => (Fp i j X).xl_comm p q)
    (fun p q => (hxl p q).map _)
    (fun p q => (LinearMap.ext fun u =>
      ((mem_biHom_of_mem_biCentralizer (hmem q)).1 p u).symm))
    commute_crossingD_xl
    (fun p => (crossingD_operator (fun q => hxl p q) 1).symm)
    commute_crossingBack_xl
    (fun p => ((crossingBack_operator (fun q => hxl p q) 1).trans (one_smul _ _)).symm)
    ?_ ?_ ?_ ?_ (fun p hpi hpj => ?_) fun p => ?_
  · refine LinearMap.ext fun u => Fp.ext ?_ ?_ ?_ <;>
      simp [crossingD, p0_lift, p1_lift, p2_lift]
  · refine LinearMap.ext fun u => Fp.ext ?_ ?_ ?_ <;>
      simp [crossingBack, p0_lift, p1_lift, p2_lift]
  · refine LinearMap.ext fun u => Fp.ext ?_ ?_ ?_ <;>
      simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply, map_add, map_sub,
        crossingD, crossingBack, operatorHom_apply, p0_lift, p1_lift, p2_lift, p0_operator,
        p1_operator, p2_operator, p0_xl_left hij, p1_xl_left hij, p2_xl, LinearMap.zero_apply,
        LinearMap.neg_apply, LinearMap.comp_apply, add_zero, zero_add, one_smul,
        X.xl_comm_apply j i] <;>
      abel
  · refine LinearMap.ext fun u => Fp.ext ?_ ?_ ?_ <;>
      simp only [LinearMap.add_apply, map_add, operatorHom_apply, p0_operator, p1_operator,
        p2_operator, p0_xl_left hij, p1_xl_left hij, p0_xl_right hij, p1_xl_right hij, p2_xl,
        one_smul] <;>
      abel
  · refine LinearMap.ext fun u => Fp.ext ?_ ?_ ?_ <;>
      simp only [operatorHom_apply, p0_operator, p1_operator, p2_operator, p0_xl_of_ne hpi hpj,
        p1_xl_of_ne hpi hpj, p2_xl, one_smul]
  · refine LinearMap.ext fun u => Fp.ext ?_ ?_ ?_ <;>
      simp only [Module.End.mul_apply, crossingBack, operatorHom_apply, p0_lift, p1_lift, p2_lift,
        p2_operator, p2_xl, one_smul, LinearMap.neg_apply, LinearMap.comp_apply,
        LinearMap.zero_apply]

theorem isTwistedAction_coefficients {τ : Equiv.Perm (Fin n)} (T : TwistedAction X τ) :
    IsTwistedAction τ (fun p => operatorHom i j X (X.xl p)) (Fp i j X).xr
      (operator i j X.d (-1)) (fun p => operator i j (T.ξ p) (-1))
      (fun l => operatorHom i j X (T.u l)) (fun _ => ⊤) ⊤ := by
  have h := T.isTwistedAction.map (operatorHom i j X)
  have hs : ∀ F : Module.End k X.carrier,
      Commute (operator i j (1 : Module.End k X.carrier) (-1)) (operatorHom i j X F) :=
    fun F => by
      change _ * _ = _ * _
      simp [operatorHom_apply, operator_mul]
  have := h.mulSign (s := operator i j (1 : Module.End k X.carrier) (-1))
    (by rw [operator_mul, one_mul, neg_mul_neg, one_mul]; exact map_one (operatorHom i j X))
    (fun _ => hs _) (fun _ => hs _) (hs _) (fun _ => hs _) fun _ => hs _
  have hsign : ∀ F : Module.End k X.carrier,
      operator i j (1 : Module.End k X.carrier) (-1) * operatorHom i j X F =
        operator i j F (-1) :=
    fun F => by rw [operatorHom_apply, operator_mul, one_mul, mul_one]
  have hr : (fun p => operatorHom i j X (X.xr p)) = (Fp i j X).xr := funext fun p =>
    LinearMap.ext fun u => Fp.ext rfl rfl
      ((p2_operator _ _ _).trans ((one_smul k _).trans (p2_xr _ _ p u).symm))
  simpa only [hsign, hr] using this

end Fp

namespace Fm

variable (i j X) in
/-- Componentwise operators with one coefficient on all the components. -/
def operatorHom : Module.End k X.carrier →+* Module.End k (Fm i j X).carrier where
  toFun F := operator i j F 1
  map_one' := LinearMap.ext fun _ => Fm.ext (by simp [p0_operator]) rfl rfl
  map_mul' F G := by rw [operator_mul, mul_one]
  map_zero' := operator_zero 1
  map_add' _ _ := LinearMap.ext fun _ => Fm.ext (by simp [p0_operator]) (by simp [p1_operator])
    (by simp [p2_operator])

theorem operatorHom_apply (F : Module.End k X.carrier) :
    operatorHom i j X F = operator i j F 1 :=
  rfl

variable (i j X) in
/-- The part of the differential that comes from the crossing. -/
def crossingD : Module.End k (Fm i j X).carrier :=
  Fm.lift i j 0 (-(X.xl j ∘ₗ Fm.p0 i j)) (Fm.p0 i j)

variable (i j X) in
/-- The map back of the crossing. -/
def crossingBack : Module.End k (Fm i j X).carrier :=
  Fm.lift i j (Fm.p1 i j + X.xl i ∘ₗ Fm.p2 i j) 0 0

theorem crossingD_add_operator :
    crossingD i j X + operator i j X.d (-1) = (Fm i j X).d :=
  LinearMap.ext fun _ => Fm.ext (by simp [crossingD, p0_lift, p0_operator, p0_d])
    (by simp [crossingD, p1_lift, p1_operator, p1_d])
    (by simp [crossingD, p2_lift, p2_operator, p2_d])

theorem crossingD_operator {F : Module.End k X.carrier}
    (hF : ∀ p, Commute F (X.xl p : Module.End k X.carrier)) (c : k) :
    crossingD i j X * operator i j F c = c • (operator i j F 1 * crossingD i j X) := by
  refine LinearMap.ext fun u => Fm.ext ?_ ?_ ?_ <;>
    simp only [Module.End.mul_apply, crossingD, p0_lift, p1_lift, p2_lift, p0_operator,
      p1_operator, p2_operator, LinearMap.zero_apply, LinearMap.smul_apply, LinearMap.neg_apply,
      LinearMap.comp_apply, map_zero, map_neg, map_smul, smul_neg, smul_zero]
  exact congrArg Neg.neg (congrArg _ (LinearMap.congr_fun (hF j).eq _).symm)

theorem crossingBack_operator {F : Module.End k X.carrier}
    (hF : ∀ p, Commute F (X.xl p : Module.End k X.carrier)) (c : k) :
    crossingBack i j X * operator i j F c = operator i j F 1 * crossingBack i j X := by
  refine LinearMap.ext fun u => Fm.ext ?_ ?_ ?_ <;>
    simp only [Module.End.mul_apply, crossingBack, p0_lift, p1_lift, p2_lift, p0_operator,
      p1_operator, p2_operator, LinearMap.zero_apply, LinearMap.add_apply, LinearMap.comp_apply,
      map_zero, map_add, one_smul]
  exact congrArg _ (LinearMap.congr_fun (hF i).eq _).symm

theorem hasBidegree_crossingBack : (Fm i j X).HasBidegree (crossingBack i j X) 2 (-1) := by
  intro a b u hu
  obtain ⟨-, h1, h2⟩ := (mem_piece_iff _ _ a b u).mp hu
  refine (mem_piece_iff _ _ _ _ _).mpr ⟨?_, ?_, ?_⟩ <;>
    simp only [crossingBack, p0_lift, p1_lift, p2_lift, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.zero_apply, zero_mem]
  refine add_mem ?_ ?_
  · convert! h1 using 2 <;> ring
  · convert! X.xl_mem i _ _ _ h2 using 2 <;> ring

theorem commute_crossingD_xl (p : Fin n) :
    Commute ((Fm i j X).xl p : Module.End k (Fm i j X).carrier) (crossingD i j X) := by
  refine LinearMap.ext fun u => Fm.ext ?_ ?_ ?_ <;>
    simp only [Module.End.mul_apply, crossingD, p0_xl, p1_xl, p2_xl, p0_lift, p1_lift, p2_lift,
      LinearMap.zero_apply, LinearMap.neg_apply, LinearMap.comp_apply, map_zero, map_neg,
      X.xl_comm_apply j p, neg_add_cancel, neg_neg, sub_self, smul_zero, add_zero]

theorem commute_crossingBack_xl (p : Fin n) :
    Commute ((Fm i j X).xl p : Module.End k (Fm i j X).carrier) (crossingBack i j X) := by
  refine LinearMap.ext fun u => Fm.ext ?_ ?_ ?_ <;>
    simp only [Module.End.mul_apply, crossingBack, p0_xl, p1_xl, p2_xl, p0_lift, p1_lift, p2_lift,
      LinearMap.zero_apply, LinearMap.add_apply, LinearMap.comp_apply, map_zero, map_add, neg_zero,
      sub_zero, add_zero, smul_zero, map_smul, X.xl_comm_apply p i, smul_add,
      smul_sub, smul_neg]
  abel

theorem isTwistedAction_crossing (hij : i ≠ j) :
    IsTwistedAction (Equiv.swap i j) (Fm i j X).xl (fun p => operatorHom i j X (X.xl p))
      (crossingD i j X) (swapXi i j (crossingBack i j X)) (fun _ => 0) (fun _ => ⊤) ⊤ := by
  have hxl : ∀ p q, Commute (X.xl p : Module.End k X.carrier) (X.xl q) := fun p q => X.xl_comm p q
  have hmem : ∀ p, operatorHom i j X (X.xl p) ∈ (Fm i j X).biCentralizer := fun p =>
    operator_mem_biCentralizer (TwistedAction.xl_mem_biCentralizer X p) 1
  refine IsTwistedAction.swap hij (fun p q => (Fm i j X).xl_comm p q)
    (fun p q => (hxl p q).map _)
    (fun p q => (LinearMap.ext fun u =>
      ((mem_biHom_of_mem_biCentralizer (hmem q)).1 p u).symm))
    commute_crossingD_xl
    (fun p => ((crossingD_operator (fun q => hxl p q) 1).trans (one_smul _ _)).symm)
    commute_crossingBack_xl
    (fun p => (crossingBack_operator (fun q => hxl p q) 1).symm)
    ?_ ?_ ?_ ?_ (fun p hpi hpj => ?_) fun p => ?_
  · refine LinearMap.ext fun u => Fm.ext ?_ ?_ ?_ <;>
      simp [crossingD, p0_lift, p1_lift, p2_lift]
  · refine LinearMap.ext fun u => Fm.ext ?_ ?_ ?_ <;>
      simp [crossingBack, p0_lift, p1_lift, p2_lift]
  · refine LinearMap.ext fun u => Fm.ext ?_ ?_ ?_ <;>
      simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply, map_add, map_sub,
        crossingD, crossingBack, operatorHom_apply, p0_lift, p1_lift, p2_lift, p0_operator,
        p1_operator, p2_operator, p1_xl_left hij, p2_xl_left hij, p0_xl, LinearMap.zero_apply,
        LinearMap.neg_apply, LinearMap.comp_apply, add_zero, zero_add, one_smul,
        X.xl_comm_apply j i] <;>
      abel
  · refine LinearMap.ext fun u => Fm.ext ?_ ?_ ?_ <;>
      simp only [LinearMap.add_apply, map_add, operatorHom_apply, p0_operator, p1_operator,
        p2_operator, p1_xl_left hij, p2_xl_left hij, p1_xl_right hij, p2_xl_right hij, p0_xl,
        one_smul] <;>
      abel
  · refine LinearMap.ext fun u => Fm.ext ?_ ?_ ?_ <;>
      simp only [operatorHom_apply, p0_operator, p1_operator, p2_operator, p1_xl_of_ne hpi hpj,
        p2_xl_of_ne hpi hpj, p0_xl, one_smul]
  · refine LinearMap.ext fun u => Fm.ext ?_ ?_ ?_ <;>
      simp only [Module.End.mul_apply, crossingBack, operatorHom_apply, p0_lift, p1_lift, p2_lift,
        p1_operator, p2_operator, p1_xl, p2_xl, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.zero_apply, map_add, map_smul, smul_add, smul_sub, smul_neg]
    abel

theorem isTwistedAction_coefficients {τ : Equiv.Perm (Fin n)} (T : TwistedAction X τ) :
    IsTwistedAction τ (fun p => operatorHom i j X (X.xl p)) (Fm i j X).xr
      (operator i j X.d (-1)) (fun p => operator i j (T.ξ p) (-1))
      (fun l => operatorHom i j X (T.u l)) (fun _ => ⊤) ⊤ := by
  have h := T.isTwistedAction.map (operatorHom i j X)
  have hs : ∀ F : Module.End k X.carrier,
      Commute (operator i j (1 : Module.End k X.carrier) (-1)) (operatorHom i j X F) :=
    fun F => by
      change _ * _ = _ * _
      simp [operatorHom_apply, operator_mul]
  have := h.mulSign (s := operator i j (1 : Module.End k X.carrier) (-1))
    (by rw [operator_mul, one_mul, neg_mul_neg, one_mul]; exact map_one (operatorHom i j X))
    (fun _ => hs _) (fun _ => hs _) (hs _) (fun _ => hs _) fun _ => hs _
  have hsign : ∀ F : Module.End k X.carrier,
      operator i j (1 : Module.End k X.carrier) (-1) * operatorHom i j X F =
        operator i j F (-1) :=
    fun F => by rw [operatorHom_apply, operator_mul, one_mul, mul_one]
  have hr : (fun p => operatorHom i j X (X.xr p)) = (Fm i j X).xr := funext fun p =>
    LinearMap.ext fun u => Fm.ext
      ((p0_operator _ _ _).trans ((one_smul k _).trans (p0_xr _ _ p u).symm)) rfl rfl
  simpa only [hsign, hr] using this

end Fm

theorem hasBidegree_swapXi {M : BimoduleComplex k n} (i j : Fin n) {β : Module.End k M.carrier}
    {p q : ℤ} (h : M.HasBidegree β p q) (r : Fin n) : M.HasBidegree (swapXi i j β r) p q := by
  unfold swapXi
  split_ifs
  exacts [h, neg_one_zsmul β ▸ h.zsmul (-1), hasBidegree_zero]

end BimoduleComplex

namespace TwistedAction

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {X : BimoduleComplex k n} {τ : Equiv.Perm (Fin n)}

/-- The action on the model of a positive crossing on a complex with a twisted action. -/
def posCrossing (T : TwistedAction X τ) (i : Fin (n - 1)) :
    TwistedAction (Fp (lo n i) (hi n i) X) (τ * Equiv.swap (lo n i) (hi n i)) where
  ξ p := swapXi (lo n i) (hi n i) (Fp.crossingBack _ _ X) p +
    Fp.operator _ _ (T.ξ (Equiv.swap (lo n i) (hi n i) p)) (-1)
  u l := 0 + Fp.operatorHom _ _ X (T.u l) + ∑ p,
    hThree l ((Fp (lo n i) (hi n i) X).xl p : Module.End k (Fp (lo n i) (hi n i) X).carrier)
        (Fp.operatorHom _ _ X (X.xl (Equiv.swap (lo n i) (hi n i) p)))
        ((Fp (lo n i) (hi n i) X).xr (τ (Equiv.swap (lo n i) (hi n i) p))) *
      (swapXi (lo n i) (hi n i) (Fp.crossingBack _ _ X) p *
        Fp.operator _ _ (T.ξ (Equiv.swap (lo n i) (hi n i) p)) (-1))
  isTwistedAction := by
    have hA := T.isTwistedAction
    have hξ := fun p q => (hA.x_ξ p q).symm
    have hu := fun p l => (hA.x_u p l).symm
    have hd := fun p => (hA.x_d p).symm
    have hxo : ∀ (p : Fin n) {F : Module.End k X.carrier}, F ∈ X.biCentralizer → ∀ c,
        Commute ((Fp (lo n i) (hi n i) X).xl p : Module.End k _) (Fp.operator _ _ F c) :=
      fun p F hF c => LinearMap.ext fun v =>
        ((mem_biHom_of_mem_biCentralizer (Fp.operator_mem_biCentralizer hF c)).1 p v).symm
    have hzD : ∀ p, Commute ((Fp (lo n i) (hi n i) X).xr p : Module.End k _)
        (Fp.crossingD _ _ X) := fun p => by
      rw [← Fp.crossingD_add_operator.trans rfl |> eq_sub_of_add_eq |> Eq.symm]
      exact (show Commute ((Fp (lo n i) (hi n i) X).xr p : Module.End k _)
        (Fp (lo n i) (hi n i) X).d from ((Fp (lo n i) (hi n i) X).d_xr p).symm).sub_right
        (LinearMap.ext fun v => ((mem_biHom_of_mem_biCentralizer
          (Fp.operator_mem_biCentralizer (d_mem_biCentralizer X) (-1))).2 p v).symm)
    have hzβ : ∀ p, Commute ((Fp (lo n i) (hi n i) X).xr p : Module.End k _)
        (Fp.crossingBack _ _ X) := fun p => LinearMap.ext fun v => Fp.ext
      (by simp [Module.End.mul_apply, Fp.crossingBack, Fp.p0_lift, Fp.p0_xr, Fp.p2_xr,
        X.xl_xr_comm_apply])
      (by simp [Module.End.mul_apply, Fp.crossingBack, Fp.p1_lift, Fp.p1_xr, Fp.p2_xr])
      (by simp [Module.End.mul_apply, Fp.crossingBack, Fp.p2_lift, Fp.p2_xr])
    have hDodd : ∀ {F : Module.End k X.carrier}, (∀ p, Commute F (X.xl p)) →
        Fp.crossingD (lo n i) (hi n i) X * Fp.operator _ _ F (-1) =
          -(Fp.operator _ _ F (-1) * Fp.crossingD _ _ X) := fun {F} hF =>
      (Fp.crossingD_operator hF _).trans <| LinearMap.ext fun v => Fp.ext
        (by simp [Fp.crossingD, Fp.p0_lift, Fp.p0_operator])
        (by simp [Fp.crossingD, Fp.p1_lift, Fp.p1_operator])
        (by simp [Fp.crossingD, Fp.p2_lift, Fp.p2_operator, add_comm])
    have hβodd : ∀ {F : Module.End k X.carrier}, (∀ p, Commute F (X.xl p)) → ∀ p,
        swapXi (lo n i) (hi n i) (Fp.crossingBack _ _ X) p * Fp.operator _ _ F (-1) =
          -(Fp.operator _ _ F (-1) * swapXi (lo n i) (hi n i) (Fp.crossingBack _ _ X) p) :=
      fun {F} hF p => by
        have h : Fp.crossingBack (lo n i) (hi n i) X * Fp.operator _ _ F (-1) =
            -(Fp.operator _ _ F (-1) * Fp.crossingBack _ _ X) := by
          rw [Fp.crossingBack_operator hF, neg_one_smul]
          refine congrArg Neg.neg (LinearMap.ext fun v => Fp.ext ?_ ?_ ?_) <;>
            simp [Fp.crossingBack, Fp.p0_lift, Fp.p1_lift, Fp.p2_lift, Fp.p0_operator,
              Fp.p1_operator, Fp.p2_operator]
        unfold swapXi
        split_ifs
        exacts [h, by rw [neg_mul, h, mul_neg], by rw [zero_mul, mul_zero, neg_zero]]
    have := (Fp.isTwistedAction_crossing (X := X) (lo_ne_hi n i)).mul
      (Fp.isTwistedAction_coefficients T)
      (fun p q => (Fp (lo n i) (hi n i) X).xl_xr_comm p q)
      (fun p => hxo p (d_mem_biCentralizer X) _) hzD
      (fun p q => hxo p (T.xi_mem_biCentralizer q) _)
      (fun p q => by unfold swapXi; split_ifs; exacts [hzβ p, (hzβ p).neg_right,
        Commute.zero_right _])
      (fun p l => hxo p (T.u_mem_biCentralizer l) _) (fun _ _ => Commute.zero_right _)
      (fun _ _ => Commute.zero_left _)
      (fun l => (Fp.crossingD_operator (fun p => hu p l) 1))
      (fun _ => Commute.zero_left _)
      (fun p l => by
        have h : Commute (Fp.crossingBack (lo n i) (hi n i) X) (Fp.operatorHom _ _ X (T.u l)) :=
          (Fp.crossingBack_operator (fun q => hu q l) 1).trans (one_smul k _)
        unfold swapXi; split_ifs; exacts [h, h.neg_left, Commute.zero_left _])
      (fun _ _ => Commute.zero_left _)
      (hDodd hd) (fun q => hDodd fun p => hξ p q) (fun p => hβodd hd p)
      (fun p q => hβodd (fun r => hξ r q) p)
    rw [Fp.crossingD_add_operator] at this
    exact this
  hasBidegree_ξ p :=
    (hasBidegree_swapXi _ _ Fp.hasBidegree_crossingBack p).add
      (Fp.hasBidegree_operator (T.hasBidegree_ξ _) _)
  hasBidegree_u l := by
    refine (hasBidegree_zero.add (Fp.hasBidegree_operator (T.hasBidegree_u l) _)).add
      (hasBidegree_sum fun p _ => ?_)
    exact ((hasBidegree_hThree (hasBidegree_xl _)
      (Fp.hasBidegree_operator (hasBidegree_xl _) _) (hasBidegree_xr _) l).mul
      ((hasBidegree_swapXi _ _ Fp.hasBidegree_crossingBack p).mul
        (Fp.hasBidegree_operator (T.hasBidegree_ξ _) _))).of_eq (by ring) (by ring)

/-- The action on the model of a negative crossing on a complex with a twisted action. -/
def negCrossing (T : TwistedAction X τ) (i : Fin (n - 1)) :
    TwistedAction (Fm (lo n i) (hi n i) X) (τ * Equiv.swap (lo n i) (hi n i)) where
  ξ p := swapXi (lo n i) (hi n i) (Fm.crossingBack _ _ X) p +
    Fm.operator _ _ (T.ξ (Equiv.swap (lo n i) (hi n i) p)) (-1)
  u l := 0 + Fm.operatorHom _ _ X (T.u l) + ∑ p,
    hThree l ((Fm (lo n i) (hi n i) X).xl p : Module.End k (Fm (lo n i) (hi n i) X).carrier)
        (Fm.operatorHom _ _ X (X.xl (Equiv.swap (lo n i) (hi n i) p)))
        ((Fm (lo n i) (hi n i) X).xr (τ (Equiv.swap (lo n i) (hi n i) p))) *
      (swapXi (lo n i) (hi n i) (Fm.crossingBack _ _ X) p *
        Fm.operator _ _ (T.ξ (Equiv.swap (lo n i) (hi n i) p)) (-1))
  isTwistedAction := by
    have hA := T.isTwistedAction
    have hξ := fun p q => (hA.x_ξ p q).symm
    have hu := fun p l => (hA.x_u p l).symm
    have hd := fun p => (hA.x_d p).symm
    have hxo : ∀ (p : Fin n) {F : Module.End k X.carrier}, F ∈ X.biCentralizer → ∀ c,
        Commute ((Fm (lo n i) (hi n i) X).xl p : Module.End k _) (Fm.operator _ _ F c) :=
      fun p F hF c => LinearMap.ext fun v =>
        ((mem_biHom_of_mem_biCentralizer (Fm.operator_mem_biCentralizer hF c)).1 p v).symm
    have hzD : ∀ p, Commute ((Fm (lo n i) (hi n i) X).xr p : Module.End k _)
        (Fm.crossingD _ _ X) := fun p => LinearMap.ext fun v => Fm.ext
      (by simp [Module.End.mul_apply, Fm.crossingD, Fm.p0_lift, Fm.p0_xr])
      (by simp [Module.End.mul_apply, Fm.crossingD, Fm.p1_lift, Fm.p1_xr, Fm.p0_xr,
        X.xl_xr_comm_apply])
      (by simp [Module.End.mul_apply, Fm.crossingD, Fm.p2_lift, Fm.p2_xr, Fm.p0_xr])
    have hzβ : ∀ p, Commute ((Fm (lo n i) (hi n i) X).xr p : Module.End k _)
        (Fm.crossingBack _ _ X) := fun p => LinearMap.ext fun v => Fm.ext
      (by simp [Module.End.mul_apply, Fm.crossingBack, Fm.p0_lift, Fm.p0_xr, Fm.p1_xr, Fm.p2_xr,
        X.xl_xr_comm_apply])
      (by simp [Module.End.mul_apply, Fm.crossingBack, Fm.p1_lift, Fm.p1_xr])
      (by simp [Module.End.mul_apply, Fm.crossingBack, Fm.p2_lift, Fm.p2_xr])
    have hDodd : ∀ {F : Module.End k X.carrier}, (∀ p, Commute F (X.xl p)) →
        Fm.crossingD (lo n i) (hi n i) X * Fm.operator _ _ F (-1) =
          -(Fm.operator _ _ F (-1) * Fm.crossingD _ _ X) := fun {F} hF => by
      rw [Fm.crossingD_operator hF, neg_one_smul]
      refine congrArg Neg.neg (LinearMap.ext fun v => Fm.ext ?_ ?_ ?_) <;>
        simp [Fm.crossingD, Fm.p0_lift, Fm.p1_lift, Fm.p2_lift, Fm.p0_operator, Fm.p1_operator,
          Fm.p2_operator]
    have hβodd : ∀ {F : Module.End k X.carrier}, (∀ p, Commute F (X.xl p)) → ∀ p,
        swapXi (lo n i) (hi n i) (Fm.crossingBack _ _ X) p * Fm.operator _ _ F (-1) =
          -(Fm.operator _ _ F (-1) * swapXi (lo n i) (hi n i) (Fm.crossingBack _ _ X) p) :=
      fun {F} hF p => by
        have h : Fm.crossingBack (lo n i) (hi n i) X * Fm.operator _ _ F (-1) =
            -(Fm.operator _ _ F (-1) * Fm.crossingBack _ _ X) := by
          rw [Fm.crossingBack_operator hF]
          refine LinearMap.ext fun v => Fm.ext ?_ ?_ ?_ <;>
            simp [Fm.crossingBack, Fm.p0_lift, Fm.p1_lift, Fm.p2_lift, Fm.p0_operator,
              Fm.p1_operator, Fm.p2_operator, add_comm]
        unfold swapXi
        split_ifs
        exacts [h, by rw [neg_mul, h, mul_neg], by rw [zero_mul, mul_zero, neg_zero]]
    have := (Fm.isTwistedAction_crossing (X := X) (lo_ne_hi n i)).mul
      (Fm.isTwistedAction_coefficients T)
      (fun p q => (Fm (lo n i) (hi n i) X).xl_xr_comm p q)
      (fun p => hxo p (d_mem_biCentralizer X) _) hzD
      (fun p q => hxo p (T.xi_mem_biCentralizer q) _)
      (fun p q => by unfold swapXi; split_ifs; exacts [hzβ p, (hzβ p).neg_right,
        Commute.zero_right _])
      (fun p l => hxo p (T.u_mem_biCentralizer l) _) (fun _ _ => Commute.zero_right _)
      (fun _ _ => Commute.zero_left _)
      (fun l => (Fm.crossingD_operator (fun p => hu p l) 1).trans (one_smul k _))
      (fun _ => Commute.zero_left _)
      (fun p l => by
        have h : Commute (Fm.crossingBack (lo n i) (hi n i) X) (Fm.operatorHom _ _ X (T.u l)) :=
          Fm.crossingBack_operator (fun q => hu q l) 1
        unfold swapXi; split_ifs; exacts [h, h.neg_left, Commute.zero_left _])
      (fun _ _ => Commute.zero_left _)
      (hDodd hd) (fun q => hDodd fun p => hξ p q) (fun p => hβodd hd p)
      (fun p q => hβodd (fun r => hξ r q) p)
    rw [Fm.crossingD_add_operator] at this
    exact this
  hasBidegree_ξ p :=
    (hasBidegree_swapXi _ _ Fm.hasBidegree_crossingBack p).add
      (Fm.hasBidegree_operator (T.hasBidegree_ξ _) _)
  hasBidegree_u l := by
    refine (hasBidegree_zero.add (Fm.hasBidegree_operator (T.hasBidegree_u l) _)).add
      (hasBidegree_sum fun p _ => ?_)
    exact ((hasBidegree_hThree (hasBidegree_xl _)
      (Fm.hasBidegree_operator (hasBidegree_xl _) _) (hasBidegree_xr _) l).mul
      ((hasBidegree_swapXi _ _ Fm.hasBidegree_crossingBack p).mul
        (Fm.hasBidegree_operator (T.hasBidegree_ξ _) _))).of_eq (by ring) (by ring)

/-- The higher homotopies on the model of a positive crossing when that of `X` on the upper
strand is zero. -/
theorem posCrossing_u (T : TwistedAction X τ) (i : Fin (n - 1)) (h0 : T.ξ (hi n i) = 0) (l : ℕ) :
    (T.posCrossing i).u l = Fp.operatorHom _ _ X (T.u l) -
      hThree l ((Fp (lo n i) (hi n i) X).xl (hi n i) :
          Module.End k (Fp (lo n i) (hi n i) X).carrier)
          ((Fp (lo n i) (hi n i) X).xl (lo n i)) ((Fp (lo n i) (hi n i) X).xr (τ (lo n i))) *
        (Fp.crossingBack _ _ X * Fp.operator _ _ (T.ξ (lo n i)) (-1)) := by
  have h := Fp.isTwistedAction_crossing (X := X) (lo_ne_hi n i)
  have hβ : swapXi (lo n i) (hi n i) (Fp.crossingBack (lo n i) (hi n i) X) (lo n i) =
      Fp.crossingBack (lo n i) (hi n i) X :=
    if_pos rfl
  refine (congrArg₂ (· + ·) (zero_add _) (sum_swapXi_hThree (lo_ne_hi n i)
    (x := (Fp (lo n i) (hi n i) X).xl) (y := fun p => Fp.operatorHom _ _ X (X.xl p))
    (z := (Fp (lo n i) (hi n i) X).xr) (η := fun p => Fp.operator _ _ (T.ξ p) (-1))
    (by rw [h0, Fp.operator_zero])
    (fun p => hβ ▸ h.x_ξ p (lo n i)) (hβ ▸ h.y_ξ _ _) ?_ ?_ l)).trans (sub_eq_add_neg _ _).symm
  · exact LinearMap.ext fun v => Fp.ext
      (by simp [Module.End.mul_apply, Fp.crossingBack, Fp.p0_lift, Fp.p0_xr, Fp.p2_xr,
        X.xl_xr_comm_apply])
      (by simp [Module.End.mul_apply, Fp.crossingBack, Fp.p1_lift, Fp.p1_xr, Fp.p2_xr])
      (by simp [Module.End.mul_apply, Fp.crossingBack, Fp.p2_lift, Fp.p2_xr])
  · exact LinearMap.ext fun v => Fp.ext
      (by simp [Module.End.mul_apply, Fp.crossingBack, Fp.p0_lift, Fp.p2_xl, Fp.operatorHom_apply,
        Fp.p2_operator])
      (by simp [Module.End.mul_apply, Fp.crossingBack, Fp.p1_lift, Fp.p2_xl, Fp.operatorHom_apply,
        Fp.p2_operator])
      (by simp [Module.End.mul_apply, Fp.crossingBack, Fp.p2_lift])

/-- The higher homotopies on the model of a negative crossing when that of `X` on the upper
strand is zero. -/
theorem negCrossing_u (T : TwistedAction X τ) (i : Fin (n - 1)) (h0 : T.ξ (hi n i) = 0) (l : ℕ) :
    (T.negCrossing i).u l = Fm.operatorHom _ _ X (T.u l) -
      hThree l ((Fm (lo n i) (hi n i) X).xl (hi n i) :
          Module.End k (Fm (lo n i) (hi n i) X).carrier)
          ((Fm (lo n i) (hi n i) X).xl (lo n i)) ((Fm (lo n i) (hi n i) X).xr (τ (lo n i))) *
        (Fm.crossingBack _ _ X * Fm.operator _ _ (T.ξ (lo n i)) (-1)) := by
  have h := Fm.isTwistedAction_crossing (X := X) (lo_ne_hi n i)
  have hβ : swapXi (lo n i) (hi n i) (Fm.crossingBack (lo n i) (hi n i) X) (lo n i) =
      Fm.crossingBack (lo n i) (hi n i) X :=
    if_pos rfl
  refine (congrArg₂ (· + ·) (zero_add _) (sum_swapXi_hThree (lo_ne_hi n i)
    (x := (Fm (lo n i) (hi n i) X).xl) (y := fun p => Fm.operatorHom _ _ X (X.xl p))
    (z := (Fm (lo n i) (hi n i) X).xr) (η := fun p => Fm.operator _ _ (T.ξ p) (-1))
    (by rw [h0, Fm.operator_zero])
    (fun p => hβ ▸ h.x_ξ p (lo n i)) (hβ ▸ h.y_ξ _ _) ?_ ?_ l)).trans (sub_eq_add_neg _ _).symm
  · exact LinearMap.ext fun v => Fm.ext
      (by simp [Module.End.mul_apply, Fm.crossingBack, Fm.p0_lift, Fm.p0_xr, Fm.p1_xr, Fm.p2_xr,
        X.xl_xr_comm_apply])
      (by simp [Module.End.mul_apply, Fm.crossingBack, Fm.p1_lift, Fm.p1_xr])
      (by simp [Module.End.mul_apply, Fm.crossingBack, Fm.p2_lift, Fm.p2_xr])
  · refine LinearMap.ext fun v => Fm.ext ?_ ?_ ?_ <;>
      simp only [Module.End.mul_apply, Fm.crossingBack, Fm.p0_lift, Fm.p1_lift, Fm.p2_lift,
        Fm.operatorHom_apply, Fm.p1_operator, Fm.p2_operator, Fm.p1_xl_left (lo_ne_hi n i),
        Fm.p2_xl_left (lo_ne_hi n i), LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.zero_apply, map_add]
    abel

end TwistedAction

end Soergel
