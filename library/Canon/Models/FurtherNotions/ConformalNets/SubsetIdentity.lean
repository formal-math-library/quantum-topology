/-
Identity sectors of the subset net.
-/
import Canon.ConformalNet.Adjunction
import Canon.Lemmas.FurtherNotions.ConformalNets.SubsetFusion

/-!
# Identity sectors of the subset net

On an identity sector of the subset net the points of the two parts of the upper half circle act at
their images under the collapse, and at no other places.

## Main results

* `FurtherNotions.Subsets.isLeftIdentity_moved`, `FurtherNotions.Subsets.isRightIdentity_moved`: the
  sectors moved by a collapse.
* `FurtherNotions.Subsets.eq_of_isLeftIdentity`, `FurtherNotions.Subsets.eq_of_isRightIdentity`: there are
  no others.
-/

open VonNeumannAlgebra ConformalNet ConformalNet.SubsetNet FurtherNotions.Diagonal

noncomputable section

namespace FurtherNotions.Subsets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

open BiInterval

variable {a b Φ : ℝ → ℝ}

/-- The map of the lower half circle fixes it. -/
theorem lowerMap_self (a b : ℝ → ℝ) {x : ℝ} (h₁ : -1 < x) (h₂ : x < 1) : lowerMap a b x = x := by
  rw [lowerMap, if_neg (not_lt.2 h₁.le), if_neg (not_lt.2 h₂.le)]

/-- What the lower half circle sees on a moved sector. -/
theorem pullLower_reverse (a b : ℝ → ℝ) (s : Half) :
    pullLower a b standard.reverse s = pullLower id id standard.reverse s := by
  refine Set.ext fun x => ?_
  have h₁ : (-1 : ℝ) < x := x.2.1
  have h₂ : (x : ℝ) < -(-1) := x.2.2
  have h : ∀ a' b' : ℝ → ℝ,
      lowerMap a' b' (standard.reverse.sign * x) = standard.reverse.sign * x := fun a' b' =>
    lowerMap_self a' b' (show (-1 : ℝ) < -1 * x by linarith)
      (show (-1 : ℝ) * x < 1 by linarith)
  show lowerMap a b _ ∈ points s ↔ lowerMap id id _ ∈ points s
  rw [h, h]

/-- What the left part sees on the vacuum sector, embedded in the upper half circle by `a`. -/
theorem preimage_left (b : ℝ → ℝ) {e : Interval.Emb standard.leftPart.oriented standard.oriented}
    (he : ∀ x, (point e x : ℝ) = a x) (s : Half) :
    preimage e (pullLower id id standard s) = (pullPair a b standard s).1 := by
  refine preimage_pull e (g := fun x => lowerMap id id (standard.sign * x))
    (g' := fun x => whiteMap a (standard.sign * x)) (fun x => ?_) s
  refine ((congrArg (lowerMap id id) (one_mul _)).trans
    (lowerMap_self id id (point e x).2.1 (point e x).2.2)).trans ((he x).trans ?_)
  show a x = whiteMap a (1 * x)
  rw [one_mul]
  exact (if_neg (not_le.2 x.2.1)).symm

/-- What the right part sees on the vacuum sector, embedded in the upper half circle by `b`. -/
theorem preimage_right (a : ℝ → ℝ) {e : Interval.Emb standard.rightPart.oriented standard.oriented}
    (he : ∀ x, (point e x : ℝ) = b x) (s : Half) :
    preimage e (pullLower id id standard s) = (pullPair a b standard s).2 := by
  refine preimage_pull e (g := fun x => lowerMap id id (standard.sign * x))
    (g' := fun x => blackMap b (standard.sign * x)) (fun x => ?_) s
  refine ((congrArg (lowerMap id id) (one_mul _)).trans
    (lowerMap_self id id (point e x).2.1 (point e x).2.2)).trans ((he x).trans ?_)
  show b x = blackMap b (1 * x)
  rw [one_mul]
  exact (if_neg (not_le.2 x.2.2)).symm

/-- The left part acts on a moved sector as on the vacuum sector after the move. -/
theorem upper_left (b : ℝ → ℝ) {e : Interval.Emb standard.leftPart.oriented standard.oriented}
    (he : ∀ x, (point e x : ℝ) = a x) (x : (alg (Index standard.leftPart.oriented)).Elements) :
    vacuum.upper _ isUpper_standard (net.map e x) =
      (moved a b).upper _ isUpper_standard (fusion.left _ x) :=
  congrArg toOp ((pullback_eq (fun s => (preimage_left b he s).symm) x).symm.trans
    (pullback_eq (r := Prod.fst) (fun _ => rfl) x))

/-- The right part acts on a moved sector as on the vacuum sector after the move. -/
theorem upper_right (a : ℝ → ℝ) {e : Interval.Emb standard.rightPart.oriented standard.oriented}
    (he : ∀ x, (point e x : ℝ) = b x) (y : (alg (Index standard.rightPart.oriented)).Elements) :
    vacuum.upper _ isUpper_standard (net.map e y) =
      (moved a b).upper _ isUpper_standard (fusion.right _ y) :=
  congrArg toOp ((pullback_eq (fun s => (preimage_right a he s).symm) y).symm.trans
    (pullback_eq (r := Prod.snd) (fun _ => rfl) y))

/-- The lower half circle acts on a moved sector as on the vacuum sector. -/
theorem lower_eq (a b : ℝ → ℝ) (x : (alg (Index standard.reverse.oriented)).Elements) :
    vacuum.lower _ isLower_standard_reverse x = (moved a b).lower _ isLower_standard_reverse x :=
  congrArg (fun r => toOp (pullback r x)) (funext fun s => (pullLower_reverse a b s).symm)

/-- **The sector moved by a left collapse is a left identity sector.** -/
theorem isLeftIdentity_moved (hΦ : Sector.IsLeftCollapse Φ)
    (l : WhiteEmb standard.leftPart.oriented standard) (r : Emb standard.rightPart standard)
    (hl : ∀ u, (l.toFun u : ℝ) = Φ ((u : ℝ) - 1 / 3))
    (hr : ∀ u, (r.toFun u : ℝ) = Φ ((u : ℝ) + 1 / 3))
    (ha : ∀ x, -1 < x → x < 1 / 3 → a x = Φ (x - 1 / 3))
    (hb : ∀ x, -(1 / 3) < x → x < 1 → b x = Φ (x + 1 / 3)) :
    (moved a b).IsLeftIdentity fusion := by
  have h₁ : ∀ x, (point (standard.toOriented.comp l.toEmb) x : ℝ) = a x := fun x =>
    (one_mul _).trans ((hl _).trans (ha x x.2.1 x.2.2).symm)
  have h₂ : ∀ x, (point r.oriented x : ℝ) = b x := fun x =>
    (one_mul _).trans ((hr _).trans ((congrArg (fun t => Φ (t + 1 / 3)) (one_mul (x : ℝ))).trans
      (hb x x.2.1 x.2.2).symm))
  exact ⟨Φ, hΦ, vacuum, LinearIsometryEquiv.refl ℂ _, l, r, isVacuum_vacuum, hl, hr,
    fun x v => DFunLike.congr_fun (upper_left _ h₁ x) v,
    fun y v => DFunLike.congr_fun (upper_right _ h₂ y) v,
    fun x v => DFunLike.congr_fun (lower_eq _ _ x) v⟩

/-- **The sector moved by a right collapse is a right identity sector.** -/
theorem isRightIdentity_moved (hΦ : Sector.IsRightCollapse Φ)
    (l : Emb standard.leftPart standard) (r : BlackEmb standard.rightPart.oriented standard)
    (hl : ∀ u, (l.toFun u : ℝ) = Φ ((u : ℝ) - 1 / 3))
    (hr : ∀ u, (r.toFun u : ℝ) = Φ ((u : ℝ) + 1 / 3))
    (ha : ∀ x, -1 < x → x < 1 / 3 → a x = Φ (x - 1 / 3))
    (hb : ∀ x, -(1 / 3) < x → x < 1 → b x = Φ (x + 1 / 3)) :
    (moved a b).IsRightIdentity fusion := by
  have h₁ : ∀ x, (point l.oriented x : ℝ) = a x := fun x =>
    (one_mul _).trans ((hl _).trans ((congrArg (fun t => Φ (t - 1 / 3)) (one_mul (x : ℝ))).trans
      (ha x x.2.1 x.2.2).symm))
  have h₂ : ∀ x, (point (standard.toOriented.comp r.toEmb) x : ℝ) = b x := fun x =>
    (one_mul _).trans ((hr _).trans (hb x x.2.1 x.2.2).symm)
  exact ⟨Φ, hΦ, vacuum, LinearIsometryEquiv.refl ℂ _, l, r, isVacuum_vacuum, hl, hr,
    fun x v => DFunLike.congr_fun (upper_left _ h₁ x) v,
    fun y v => DFunLike.congr_fun (upper_right _ h₂ y) v,
    fun x v => DFunLike.congr_fun (lower_eq _ _ x) v⟩

/-- Maps of sets that pull all functions back alike are equal. -/
theorem eq_of_pullback_eq {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {r s : κ → ι}
    (h : ∀ x : (alg ι).Elements, toOp (pullback r x) = toOp (pullback s x)) (k : κ) :
    r k = s k := by
  obtain ⟨x, hx⟩ := exists_indicator (r k)
  have h' : value k (pullback r x) = value k (pullback s x) :=
    congrArg (value k) (Subtype.ext (h x))
  rw [value_pullback, value_pullback] at h'
  by_contra hne
  have h₁ : value (r k) x = 1 := (hx _).trans (if_pos rfl)
  have h₂ : value (s k) x = 0 := (hx _).trans (if_neg fun e => hne e.symm)
  rw [h₁, h₂] at h'
  exact one_ne_zero h'

/-- On every vacuum sector of the identity defect the two half circles act alike. -/
theorem upper_eq_lower {H : Sector (BicolouredNet.identity net) (BicolouredNet.identity net)}
    (hH : H.IsVacuum) (z : (alg Half).Elements) (v : H.space) :
    H.upper _ isUpper_standard z v = H.lower _ isLower_standard_reverse
      ((BicolouredNet.identity net).map standard.flip z) v := by
  obtain ⟨S, U, hl, hr⟩ := hH
  obtain ⟨w, rfl⟩ := U.surjective v
  have hc : (S.right z).unop = S.rep z := S.right_of_mem_center z (mem_commutant_iff.2 fun g hg =>
    DiagonalOperators.mul_comm_of_mem_diagonal hg z.2)
  refine (hl z w).symm.trans ((congrArg U ?_).trans (hr z w))
  show S.rep z w = (S.right z).unop w
  rw [hc]

/-- If the left part acts as on the vacuum sector after an embedding, then the embedding is the
move. -/
theorem eq_of_upper_left {e : Interval.Emb standard.leftPart.oriented standard.oriented}
    (h : ∀ x, vacuum.upper _ isUpper_standard (net.map e x) =
      (moved a b).upper _ isUpper_standard (fusion.left _ x))
    (x : Point standard.leftPart.oriented) : a x = point e x := by
  let s : Half := ({point e x} : Set (Point standard.oriented))
  have h' : preimage e (pullLower id id standard s) = (pullPair a b standard s).1 :=
    eq_of_pullback_eq (fun y =>
      (congrArg toOp (pullback_eq (r := preimage e) (fun _ => rfl) y)).trans
        ((h y).trans (congrArg toOp (pullback_eq (r := Prod.fst) (fun _ => rfl) y).symm))) s
  have hx : lowerMap id id (1 * point e x) ∈ points s :=
    ⟨point e x, rfl, ((congrArg (lowerMap id id) (one_mul _)).trans
      (lowerMap_self id id (point e x).2.1 (point e x).2.2)).symm⟩
  obtain ⟨y, hy, hy'⟩ : whiteMap a (1 * x) ∈ points s := (Set.ext_iff.1 h' x).1 hx
  obtain rfl : y = point e x := hy
  exact ((congrArg (whiteMap a) (one_mul _)).trans (if_neg (not_le.2 x.2.1))).symm.trans hy'.symm

/-- If the right part acts as on the vacuum sector after an embedding, then the embedding is the
move. -/
theorem eq_of_upper_right {e : Interval.Emb standard.rightPart.oriented standard.oriented}
    (h : ∀ y, vacuum.upper _ isUpper_standard (net.map e y) =
      (moved a b).upper _ isUpper_standard (fusion.right _ y))
    (x : Point standard.rightPart.oriented) : b x = point e x := by
  let s : Half := ({point e x} : Set (Point standard.oriented))
  have h' : preimage e (pullLower id id standard s) = (pullPair a b standard s).2 :=
    eq_of_pullback_eq (fun y =>
      (congrArg toOp (pullback_eq (r := preimage e) (fun _ => rfl) y)).trans
        ((h y).trans (congrArg toOp (pullback_eq (r := Prod.snd) (fun _ => rfl) y).symm))) s
  have hx : lowerMap id id (1 * point e x) ∈ points s :=
    ⟨point e x, rfl, ((congrArg (lowerMap id id) (one_mul _)).trans
      (lowerMap_self id id (point e x).2.1 (point e x).2.2)).symm⟩
  obtain ⟨y, hy, hy'⟩ : blackMap b (1 * x) ∈ points s := (Set.ext_iff.1 h' x).1 hx
  obtain rfl : y = point e x := hy
  exact ((congrArg (blackMap b) (one_mul _)).trans (if_neg (not_le.2 x.2.2))).symm.trans hy'.symm

/-- A vacuum sector that agrees with a moved one on the lower half circle agrees there with the
vacuum sector on the upper one. -/
theorem upper_vacuum {H : Sector (BicolouredNet.identity net) (BicolouredNet.identity net)}
    (hH : H.IsVacuum) {U : H.space ≃ₗᵢ[ℂ] (moved a b).space}
    (h : ∀ x v, U (H.lower _ isLower_standard_reverse x v) =
      (moved a b).lower _ isLower_standard_reverse x (U v))
    (z : (alg Half).Elements) (v : H.space) :
    U (H.upper _ isUpper_standard z v) = vacuum.upper _ isUpper_standard z (U v) := by
  rw [upper_eq_lower hH, h]
  exact (DFunLike.congr_fun (lower_eq a b _) (U v)).symm.trans
    (upper_eq_lower isVacuum_vacuum z (U v)).symm

/-- **A left identity sector moves the points by a left collapse.** -/
theorem eq_of_isLeftIdentity (h : (moved a b).IsLeftIdentity fusion) :
    ∃ Φ, Sector.IsLeftCollapse Φ ∧ (∀ x, -1 < x → x < 1 / 3 → a x = Φ (x - 1 / 3)) ∧
      ∀ x, -(1 / 3) < x → x < 1 → b x = Φ (x + 1 / 3) := by
  obtain ⟨Φ, hΦ, H, U, l, r, hH, hl, hr, h₁, h₂, h₃⟩ := h
  refine ⟨Φ, hΦ, fun x hx hx' => ?_, fun x hx hx' => ?_⟩
  · refine (eq_of_upper_left (e := standard.toOriented.comp l.toEmb) (b := b) (fun y => ?_)
      ⟨x, hx, hx'⟩).trans ((one_mul _).trans (hl _))
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := U.surjective v
    exact (upper_vacuum hH h₃ _ w).symm.trans (h₁ y w)
  · refine (eq_of_upper_right (e := r.oriented) (a := a) (fun y => ?_) ⟨x, hx, hx'⟩).trans
      ((one_mul _).trans ((hr _).trans (congrArg (fun t => Φ (t + 1 / 3)) (one_mul x))))
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := U.surjective v
    exact (upper_vacuum hH h₃ _ w).symm.trans (h₂ y w)

/-- **A right identity sector moves the points by a right collapse.** -/
theorem eq_of_isRightIdentity (h : (moved a b).IsRightIdentity fusion) :
    ∃ Φ, Sector.IsRightCollapse Φ ∧ (∀ x, -1 < x → x < 1 / 3 → a x = Φ (x - 1 / 3)) ∧
      ∀ x, -(1 / 3) < x → x < 1 → b x = Φ (x + 1 / 3) := by
  obtain ⟨Φ, hΦ, H, U, l, r, hH, hl, hr, h₁, h₂, h₃⟩ := h
  refine ⟨Φ, hΦ, fun x hx hx' => ?_, fun x hx hx' => ?_⟩
  · refine (eq_of_upper_left (e := l.oriented) (b := b) (fun y => ?_) ⟨x, hx, hx'⟩).trans
      ((one_mul _).trans ((hl _).trans (congrArg (fun t => Φ (t - 1 / 3)) (one_mul x))))
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := U.surjective v
    exact (upper_vacuum hH h₃ _ w).symm.trans (h₁ y w)
  · refine (eq_of_upper_right (e := standard.toOriented.comp r.toEmb) (a := a) (fun y => ?_)
      ⟨x, hx, hx'⟩).trans ((one_mul _).trans (hr _))
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := U.surjective v
    exact (upper_vacuum hH h₃ _ w).symm.trans (h₂ y w)

end FurtherNotions.Subsets

end
