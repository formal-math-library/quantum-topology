import Canon.Lemmas.QuantumAffine.Exchange
import Canon.Lemmas.QuantumAffine.RankOne.Deformation
import Canon.Lemmas.QuantumAffine.Subquotient

/-!
# Rank-one modules with all the loop relations

Operators with the relations of the quantum loop algebra of `sl₂`, whose Cartan zero mode has only
integral powers of `q` as eigenvalues, form a `LoopAction` on one node. Stable subspaces and their
quotients carry such operators again.
-/

open Module

namespace QuantumAffine.RankOne

variable {k : Type*} [Field k]

/-- The pairs of operators intertwined by a linear map. -/
def intertwiner {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f : W →ₗ[k] V) : Subalgebra k (End k W × End k V) where
  carrier := {a | f ∘ₗ a.1 = a.2 ∘ₗ f}
  mul_mem' {a b} ha hb := by
    refine LinearMap.ext fun w => ?_
    simp only [Prod.fst_mul, Prod.snd_mul, LinearMap.comp_apply, End.mul_apply]
    rw [show f (a.1 (b.1 w)) = a.2 (f (b.1 w)) from LinearMap.congr_fun ha _,
      show f (b.1 w) = b.2 (f w) from LinearMap.congr_fun hb _]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, LinearMap.comp_add,
      LinearMap.add_comp] at ha hb ⊢
    rw [ha, hb]
  algebraMap_mem' r := LinearMap.ext fun w => by simp [Algebra.algebraMap_eq_smul_one]

/-- The relations follow from those of their images under an injective homomorphism. -/
theorem SlTwoRelations.of_injective {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    {q : k} {xp xm h : ℤ → A} {ψp ψm : ℕ → A} (φ : A →ₐ[k] B) (hφ : Function.Injective φ)
    (H : SlTwoRelations q (fun m => φ (xp m)) (fun m => φ (xm m)) (fun r => φ (h r))
      (fun s => φ (ψp s)) fun s => φ (ψm s)) : SlTwoRelations q xp xm h ψp ψm where
  plus_comm s t := hφ (by rw [map_mul, map_mul]; exact H.plus_comm s t)
  minus_comm s t := hφ (by rw [map_mul, map_mul]; exact H.minus_comm s t)
  plus_minus_comm s t := hφ (by rw [map_mul, map_mul]; exact H.plus_minus_comm s t)
  imag_comm r s := hφ (by rw [map_mul, map_mul]; exact H.imag_comm r s)
  imag_plus_comm r s := hφ (by rw [map_mul, map_mul]; exact H.imag_plus_comm r s)
  imag_minus_comm r s := hφ (by rw [map_mul, map_mul]; exact H.imag_minus_comm r s)
  minus_zero_mul_plus_zero := hφ (by rw [map_mul, map_one]; exact H.minus_zero_mul_plus_zero)
  plus_zero_lowering l := hφ (by rw [map_smul, map_mul, map_mul]; exact H.plus_zero_lowering l)
  plus_zero_raising l := hφ (by rw [map_smul, map_mul, map_mul]; exact H.plus_zero_raising l)
  natCast_smul_plus s := hφ (by
    simp only [map_sum, map_smul, map_mul]; exact H.natCast_smul_plus s)
  natCast_smul_minus s := hφ (by
    simp only [map_sum, map_smul, map_mul]; exact H.natCast_smul_minus s)
  imag_lowering r l hr := hφ (by
    simp only [map_sub, map_smul, map_mul]; exact H.imag_lowering r l hr)
  imag_raising r l hr := hφ (by
    simp only [map_sub, map_smul, map_mul]; exact H.imag_raising r l hr)
  lowering_exchange a l := hφ (by
    simp only [map_sub, map_smul, map_mul]; exact H.lowering_exchange a l)
  raising_exchange a l := hφ (by
    simp only [map_sub, map_smul, map_mul]; exact H.raising_exchange a l)
  commutator a b := hφ (by
    simp only [map_sub, map_smul, map_mul, apply_ite φ, map_zero]; exact H.commutator a b)

/-- The imaginary root vector of index `0` does not occur in the relations. -/
theorem SlTwoRelations.update_imag_zero {A : Type*} [Ring A] [Algebra k A] {q : k}
    {xp xm h : ℤ → A} {ψp ψm : ℕ → A} (H : SlTwoRelations q xp xm h ψp ψm) :
    SlTwoRelations q xp xm (Function.update h 0 0) ψp ψm := by
  refine { H with
    imag_comm := fun r s => ?_, imag_plus_comm := fun r s => ?_, imag_minus_comm := fun r s => ?_
    natCast_smul_plus := fun s => ?_, natCast_smul_minus := fun s => ?_
    imag_lowering := fun r l hr => ?_, imag_raising := fun r l hr => ?_ }
  · rcases eq_or_ne r 0 with rfl | hr
    · simp
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    simpa [hr, hs] using H.imag_comm r s
  · rcases eq_or_ne r 0 with rfl | hr
    · simp
    · simpa [hr] using H.imag_plus_comm r s
  · rcases eq_or_ne r 0 with rfl | hr
    · simp
    · simpa [hr] using H.imag_minus_comm r s
  · refine (H.natCast_smul_plus s).trans (Finset.sum_congr rfl fun t _ => ?_)
    rw [Function.update_of_ne (by omega)]
  · refine (H.natCast_smul_minus s).trans (Finset.sum_congr rfl fun t _ => ?_)
    rw [Function.update_of_ne (by omega)]
  · simpa [hr] using H.imag_lowering r l hr
  · simpa [hr] using H.imag_raising r l hr

/-- The relations pass to operators intertwined with them by an injective map. -/
theorem SlTwoRelations.of_intertwine_injective {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (f : W →ₗ[k] V) (hf : Function.Injective f) {q : k}
    {xp xm h : ℤ → End k V} {ψp ψm : ℕ → End k V} (H : SlTwoRelations q xp xm h ψp ψm)
    {xp' xm' h' : ℤ → End k W} {ψp' ψm' : ℕ → End k W}
    (hxp : ∀ m, f ∘ₗ xp' m = xp m ∘ₗ f) (hxm : ∀ m, f ∘ₗ xm' m = xm m ∘ₗ f)
    (hh : ∀ r, f ∘ₗ h' r = h r ∘ₗ f) (hψp : ∀ s, f ∘ₗ ψp' s = ψp s ∘ₗ f)
    (hψm : ∀ s, f ∘ₗ ψm' s = ψm s ∘ₗ f) : SlTwoRelations q xp' xm' h' ψp' ψm' := by
  let T := intertwiner f
  let snd : T →ₐ[k] End k V := (AlgHom.snd k _ _).comp T.val
  have hinj : Function.Injective snd := fun a b hab => Subtype.ext <| Prod.ext
    (LinearMap.ext fun w => hf <| (LinearMap.congr_fun a.2 w).trans <|
      (LinearMap.congr_fun hab (f w)).trans (LinearMap.congr_fun b.2 w).symm) hab
  have HT : SlTwoRelations q (fun m => (⟨(xp' m, xp m), hxp m⟩ : T))
      (fun m => ⟨(xm' m, xm m), hxm m⟩) (fun r => ⟨(h' r, h r), hh r⟩)
      (fun s => ⟨(ψp' s, ψp s), hψp s⟩) (fun s => ⟨(ψm' s, ψm s), hψm s⟩) :=
    SlTwoRelations.of_injective snd hinj H
  exact HT.map ((AlgHom.fst k _ _).comp T.val)

/-- The relations pass to operators intertwined with them by a surjective map. -/
theorem SlTwoRelations.of_intertwine_surjective {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (f : W →ₗ[k] V) (hf : Function.Surjective f) {q : k}
    {xp xm h : ℤ → End k W} {ψp ψm : ℕ → End k W} (H : SlTwoRelations q xp xm h ψp ψm)
    {xp' xm' h' : ℤ → End k V} {ψp' ψm' : ℕ → End k V}
    (hxp : ∀ m, f ∘ₗ xp m = xp' m ∘ₗ f) (hxm : ∀ m, f ∘ₗ xm m = xm' m ∘ₗ f)
    (hh : ∀ r, f ∘ₗ h r = h' r ∘ₗ f) (hψp : ∀ s, f ∘ₗ ψp s = ψp' s ∘ₗ f)
    (hψm : ∀ s, f ∘ₗ ψm s = ψm' s ∘ₗ f) : SlTwoRelations q xp' xm' h' ψp' ψm' := by
  let T := intertwiner f
  let fst : T →ₐ[k] End k W := (AlgHom.fst k _ _).comp T.val
  have hinj : Function.Injective fst := fun a b hab => Subtype.ext <| Prod.ext hab <| by
    refine LinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := hf v
    exact ((LinearMap.congr_fun a.2 w).symm.trans (congrArg (fun g => f (g w)) hab)).trans
      (LinearMap.congr_fun b.2 w)
  have HT : SlTwoRelations q (fun m => (⟨(xp m, xp' m), hxp m⟩ : T))
      (fun m => ⟨(xm m, xm' m), hxm m⟩) (fun r => ⟨(h r, h' r), hh r⟩)
      (fun s => ⟨(ψp s, ψp' s), hψp s⟩) (fun s => ⟨(ψm s, ψm' s), hψm s⟩) :=
    SlTwoRelations.of_injective fst hinj H
  exact HT.map ((AlgHom.snd k _ _).comp T.val)

/-- The Cartan matrix of `sl₂`, on one node. -/
def slTwoCartan : Unit → Unit → ℤ :=
  fun _ _ => 2

/-- The symmetriser of `sl₂`, on one node. -/
def slTwoSymmetriser : Unit → ℕ :=
  fun _ => 1

section

variable [CharZero k] {q : kˣ}

/-- The exponential series of the imaginary root vectors exchanges with a lowering current as
asked of a `LoopAction`. -/
theorem cartan_exchange {A : Type*} [Ring A] [Algebra k A] {t : kˣ} {φ a : ℕ → A} {φ' : A}
    {x : ℤ → A} (hinv : φ' * φ 0 = 1) (hinv' : φ 0 * φ' = 1)
    (hcomm : ∀ r, Commute φ' (a r)) (h0 : ∀ n, φ 0 * x n = (t : k) • (x n * φ 0))
    (hφ : ∀ m, ((m + 1 : ℕ) : k) • φ (m + 1) =
      ∑ r ∈ Finset.range (m + 1), a (r + 1) * φ (m - r))
    (hx : ∀ (r : ℕ) (n : ℤ), a (r + 1) * x n - x n * a (r + 1) =
      ((t : k) ^ (r + 1) - (t : k)⁻¹ ^ (r + 1)) • x (n + (r + 1)))
    (m : ℕ) (n : ℤ) :
    φ (m + 1) * x n - (t : k) • (φ m * x (n + 1)) =
      (t : k) • (x n * φ (m + 1)) - x (n + 1) * φ m := by
  have hE := exchange_of_commutator (E := fun j => φ' * φ j) t.ne_zero a x hinv
    (fun j => by
      rw [← mul_smul_comm, hφ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by rw [← mul_assoc, (hcomm _).eq, mul_assoc])
    hx m n
  have h := congrArg (φ 0 * ·) hE
  simp only [mul_sub, mul_smul_comm, ← mul_assoc, h0, hinv', one_mul, smul_mul_assoc] at h
  rw [h]
  simp only [mul_assoc, hinv', one_mul, smul_smul, ne_eq, Units.ne_zero,
    not_false_eq_true, inv_mul_cancel₀, one_smul]

/-- Lowering and raising exchange under `q ↦ q⁻¹`. -/
theorem SlTwoRelations.dual {A : Type*} [Ring A] [Algebra k A] {xp xm h : ℤ → A} {ψp ψm : ℕ → A}
    {q : k} (H : SlTwoRelations q xp xm h ψp ψm) :
    SlTwoRelations q⁻¹ xm xp (fun r => -h r) ψp ψm where
  plus_comm := H.plus_comm
  minus_comm := H.minus_comm
  plus_minus_comm := H.plus_minus_comm
  imag_comm r s := ((H.imag_comm r s).neg_left).neg_right
  imag_plus_comm r s := (H.imag_plus_comm r s).neg_left
  imag_minus_comm r s := (H.imag_minus_comm r s).neg_left
  minus_zero_mul_plus_zero := H.minus_zero_mul_plus_zero
  plus_zero_lowering l := by rw [inv_pow, inv_inv]; exact H.plus_zero_raising l
  plus_zero_raising l := by rw [inv_pow]; exact H.plus_zero_lowering l
  natCast_smul_plus s := (H.natCast_smul_plus s).trans (Finset.sum_congr rfl fun t _ => by
    rw [inv_inv, neg_mul, smul_neg, ← neg_smul, ← neg_mul, neg_sub])
  natCast_smul_minus s := (H.natCast_smul_minus s).trans (Finset.sum_congr rfl fun t _ => by
    rw [inv_inv, neg_mul, smul_neg, ← neg_smul, ← neg_mul, neg_sub])
  imag_lowering r l hr := by
    have := congrArg (-·) (H.imag_raising r l hr)
    simp only [neg_sub] at this
    rw [neg_mul, mul_neg, neg_sub_neg, this, inv_inv, inv_pow, inv_inv, ← neg_sub q q⁻¹, neg_mul,
      div_neg, neg_neg, ← neg_smul]
    congr 1
    ring
  imag_raising r l hr := by
    have := congrArg (-·) (H.imag_lowering r l hr)
    simp only [neg_sub] at this
    rw [neg_mul, mul_neg, neg_sub_neg, this, inv_inv, inv_pow, inv_inv, ← neg_sub q q⁻¹, neg_mul,
      div_neg, neg_smul, neg_neg]
    congr 1
    ring
  lowering_exchange a l := by rw [inv_pow, inv_inv]; exact H.raising_exchange a l
  raising_exchange a l := by rw [inv_pow]; exact H.lowering_exchange a l
  commutator a b := by
    rw [← neg_sub (xp b * xm a), H.commutator, inv_inv, ← neg_sub q, inv_neg, neg_smul, add_comm b]

variable {V : Type*} [AddCommGroup V] [Module k V] {xp xm h : ℤ → End k V} {ψp ψm : ℕ → End k V}

/-- The exchange of the Cartan series with the lowering current. -/
theorem SlTwoRelations.exchangeRelations (H : SlTwoRelations (q : k) xp xm h ψp ψm)
    (hk : ψp 0 * ψm 0 = 1) (hq : (q : k) - (q : k)⁻¹ ≠ 0) :
    ExchangeRelations (Sum.elim (fun x : Unit × ℕ => ψp x.2) fun x => ψm x.2)
      (fun j => ((q ^ (-((slTwoSymmetriser j : ℤ) * slTwoCartan j ())) : kˣ) : k)) xm := by
  have hz : ∀ n, ψp 0 * xm n = ((q : k) ^ 2)⁻¹ • (xm n * ψp 0) := H.plus_zero_lowering
  have hzm : ∀ n, ψm 0 * xm n = (q : k) ^ 2 • (xm n * ψm 0) := fun n => by
    calc ψm 0 * xm n = (q : k) ^ 2 • (ψm 0 * (((q : k) ^ 2)⁻¹ • (xm n * ψp 0)) * ψm 0) := by
          rw [mul_smul_comm, smul_mul_assoc, smul_smul,
            mul_inv_cancel₀ (pow_ne_zero 2 q.ne_zero), one_smul, mul_assoc, mul_assoc, hk,
            mul_one]
      _ = (q : k) ^ 2 • (xm n * ψm 0) := by
          rw [← hz, ← mul_assoc, H.minus_zero_mul_plus_zero, one_mul]
  have hP : ∀ (m : ℕ) (n : ℤ), ψp (m + 1) * xm n - ((q : k) ^ 2)⁻¹ • (ψp m * xm (n + 1)) =
      ((q : k) ^ 2)⁻¹ • (xm n * ψp (m + 1)) - xm (n + 1) * ψp m := by
    intro m n
    have := cartan_exchange (t := (q ^ 2)⁻¹) (φ := ψp) (x := xm) (φ' := ψm 0)
      (a := fun r => (((q : k) - (q : k)⁻¹) * r) • h r) H.minus_zero_mul_plus_zero hk
      (fun r => ((H.imag_minus_comm r 0).symm).smul_right _)
      (fun n => by simpa using hz n)
      (fun m => (H.natCast_smul_plus (m + 1)).trans (Finset.sum_congr rfl fun r _ => by
        rw [smul_mul_assoc, Nat.add_sub_cancel]))
      (fun r n => by
        rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, H.imag_lowering _ _ (by omega),
          smul_smul, Nat.cast_add_one, Nat.cast_add_one, Units.val_inv_eq_inv_val,
          Units.val_pow_eq_pow_val, inv_inv]
        congr 1
        rw [mul_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, mul_div_cancel₀ _
          (mul_ne_zero hq (Nat.cast_add_one_ne_zero r))]
        simp only [← zpow_natCast, Nat.cast_add_one]
        ring)
      m n
    simpa using this
  have hM : ∀ (m : ℕ) (n : ℤ), ψm (m + 1) * xm (-n) - (q : k) ^ 2 • (ψm m * xm (-(n + 1))) =
      (q : k) ^ 2 • (xm (-n) * ψm (m + 1)) - xm (-(n + 1)) * ψm m := by
    intro m n
    have := cartan_exchange (t := q ^ 2) (φ := ψm) (x := fun l => xm (-l)) (φ' := ψp 0)
      (a := fun r => (((q : k)⁻¹ - (q : k)) * r) • h (-r)) hk H.minus_zero_mul_plus_zero
      (fun r => ((H.imag_plus_comm _ 0).symm).smul_right _)
      (fun n => by simpa using hzm (-n))
      (fun m => (H.natCast_smul_minus (m + 1)).trans (Finset.sum_congr rfl fun r _ => by
        rw [smul_mul_assoc, Nat.add_sub_cancel]))
      (fun r n => by
        rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, H.imag_lowering _ _ (by omega),
          smul_smul, Units.val_pow_eq_pow_val, neg_add n]
        congr 2
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, inv_pow, inv_inv, Int.cast_neg,
          Int.cast_natCast]
        have : ((r + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.2 r.succ_ne_zero
        rw [show (q : k)⁻¹ - (q : k) = -((q : k) - (q : k)⁻¹) by ring]
        generalize (q : k) - (q : k)⁻¹ = w at hq ⊢
        field_simp
        ring)
      m n
    simpa using this
  refine ⟨fun _ n => ?_, fun _ m n => ?_, fun _ m n => ?_⟩
  · simpa [slTwoCartan, slTwoSymmetriser, zpow_neg] using hz n
  · simpa [slTwoCartan, slTwoSymmetriser, zpow_neg] using hP m n
  · have := hM m (-(n + 1))
    rw [show -(-(n + 1) + 1) = n by ring, neg_neg] at this
    have := congrArg (((q : k) ^ 2)⁻¹ • ·) this
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 q.ne_zero), one_smul] at this
    simp only [slTwoCartan, slTwoSymmetriser, Sum.elim_inr, Nat.cast_one, one_mul, zpow_neg,
      Units.val_inv_eq_inv_val, zpow_ofNat]
    linear_combination (norm := module) -this

/-- The operators with the relations of the quantum loop algebra of `sl₂` as an action on one
node. -/
def SlTwoRelations.toLoopAction (H : SlTwoRelations (q : k) xp xm h ψp ψm)
    (hk : ψp 0 * ψm 0 = 1) (hq : (q : k) - (q : k)⁻¹ ≠ 0) :
    LoopAction slTwoCartan slTwoSymmetriser q V where
  xPlus _ n := xp n
  xMinus _ n := xm n
  cartan := Sum.elim (fun x => ψp x.2) fun x => ψm x.2
  cartan_comm x y := by
    rcases x with x | x <;> rcases y with y | y
    exacts [H.plus_comm _ _, H.plus_minus_comm _ _, (H.plus_minus_comm _ _).symm,
      H.minus_comm _ _]
  cartan_zero_mul _ := hk
  lowering_exchange _ := H.exchangeRelations hk hq
  raising_exchange _ := by
    have H' : SlTwoRelations ((q⁻¹ : kˣ) : k) xm xp (fun r => -h r) ψp ψm := by
      rw [Units.val_inv_eq_inv_val]; exact H.dual
    have := H'.exchangeRelations hk (by
      rw [Units.val_inv_eq_inv_val, inv_inv, ← neg_sub]; exact neg_ne_zero.2 hq)
    simpa [inv_zpow'] using this
  commutator_ne i j n m hij := absurd (Subsingleton.elim i j) hij
  commutator _ := Or.inr fun n m => by
    rw [cartanDifference, H.commutator]
    simp [slTwoSymmetriser, smul_smul, hq]

end

/-- A stable subspace for both Cartan series is stable for the imaginary root vectors. -/
theorem SlTwoRelations.imag_mem [CharZero k] {q : k} {V : Type*} [AddCommGroup V] [Module k V]
    {xp xm h : ℤ → End k V} {ψp ψm : ℕ → End k V} (H : SlTwoRelations q xp xm h ψp ψm)
    (hk : ψp 0 * ψm 0 = 1) (hq : q - q⁻¹ ≠ 0) {N : Submodule k V}
    (hp : ∀ s, ∀ v ∈ N, ψp s v ∈ N) (hm : ∀ s, ∀ v ∈ N, ψm s v ∈ N) {r : ℤ} (hr : r ≠ 0) :
    ∀ v ∈ N, h r v ∈ N := by
  have key : ∀ {φ : ℕ → End k V} {φ' : End k V} {g : ℕ → End k V} {w : k}, w ≠ 0 →
      φ 0 * φ' = 1 → (∀ v ∈ N, φ' v ∈ N) → (∀ s, ∀ v ∈ N, φ s v ∈ N) →
      (∀ s : ℕ, (s : k) • φ s = ∑ t ∈ Finset.range s,
        (w * (t + 1 : ℕ)) • (g (t + 1) * φ (s - 1 - t))) →
      ∀ t : ℕ, ∀ v ∈ N, g (t + 1) v ∈ N := by
    intro φ φ' g w hw hinv hφ' hφ hrec t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro v hv
      have h1 := LinearMap.congr_fun (hrec (t + 1)) (φ' v)
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.smul_apply, End.mul_apply,
        show φ 0 (φ' v) = v from LinearMap.congr_fun hinv v] at h1
      refine (N.smul_mem_iff (mul_ne_zero hw (Nat.cast_ne_zero.2 t.succ_ne_zero))).1 ?_
      rw [eq_sub_of_add_eq' h1.symm]
      refine N.sub_mem (N.smul_mem _ (hφ _ _ (hφ' v hv))) ?_
      rw [LinearMap.sum_apply]
      refine N.sum_mem fun i hi => ?_
      rw [LinearMap.smul_apply, End.mul_apply]
      exact N.smul_mem _ (ih i (Finset.mem_range.1 hi) _ (hφ _ _ (hφ' v hv)))
  have hw : q⁻¹ - q ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 hq
  obtain ⟨t, rfl | rfl⟩ : ∃ t : ℕ, r = ((t + 1 : ℕ) : ℤ) ∨ r = -((t + 1 : ℕ) : ℤ) :=
    ⟨r.natAbs - 1, by omega⟩
  · exact key (g := fun n : ℕ => h n) hq hk (hm 0) hp H.natCast_smul_plus t
  · exact key (g := fun n : ℕ => h (-(n : ℤ))) hw H.minus_zero_mul_plus_zero (hp 0) hm
      H.natCast_smul_minus t

variable {q : kˣ} {V : Type*} [AddCommGroup V] [Module k V]

/-- A representation of the relations of the quantum loop algebra of `sl₂` of type one: the zero
modes are inverse and every joint generalised eigenvalue has an integral power of `q` as zero
mode. -/
structure SlTwoModule [CharZero k] (q : kˣ) (hq : (q : k) - (q : k)⁻¹ ≠ 0) (V : Type*)
    [AddCommGroup V] [Module k V] where
  /-- The modes of `x⁺`. -/
  raise : ℤ → End k V
  /-- The modes of `x⁻`. -/
  lower : ℤ → End k V
  /-- The imaginary root vectors. -/
  imag : ℤ → End k V
  /-- The modes of `ψ⁺`. -/
  plus : ℕ → End k V
  /-- The modes of `ψ⁻`. -/
  minus : ℕ → End k V
  /-- The relations hold. -/
  relations : SlTwoRelations (q : k) raise lower imag plus minus
  /-- The zero modes are inverse to each other. -/
  plus_zero_mul_minus_zero : plus 0 * minus 0 = 1
  /-- The weights are integral. -/
  weight : ∀ p, (relations.toLoopAction plus_zero_mul_minus_zero hq).lSpace p ≠ ⊥ →
    ∃ z : ℤ, p (.inl ((), 0)) = (q : k) ^ z

/-- The joint generalised eigenspaces depend only on the Cartan modes. -/
theorem lSpace_eq_of_cartan_eq {C C' : Unit → Unit → ℤ} {d d' : Unit → ℕ} {q' : kˣ}
    {A : LoopAction C d q V} {B : LoopAction C' d' q' V} (h : ∀ x, A.cartan x = B.cartan x)
    (p : CartanIndex Unit → k) : A.lSpace p = B.lSpace p := by
  simp [LoopAction.lSpace, h]

namespace SlTwoModule

variable [CharZero k] {hq : (q : k) - (q : k)⁻¹ ≠ 0} (S : SlTwoModule q hq V)

/-- The underlying action on one node. -/
def action : LoopAction slTwoCartan slTwoSymmetriser q V :=
  S.relations.toLoopAction S.plus_zero_mul_minus_zero hq

/-- The commutator holds at the node. -/
theorem isFull_action : S.action.IsFull := by
  intro i n m
  simp only [action, SlTwoRelations.toLoopAction, cartanDifference]
  rw [S.relations.commutator]
  simp [slTwoSymmetriser, smul_smul, hq]

variable {N : Submodule k V} (hN : S.action.IsStable N)

/-- The restriction of an imaginary root vector to a stable subspace. -/
noncomputable def imagRestrict (r : ℤ) : End k N :=
  if hr : r = 0 then 0 else
    (S.imag r).restrict (S.relations.imag_mem S.plus_zero_mul_minus_zero hq
      (fun s _ hv => hN.cartan (.inl ((), s)) hv) (fun s _ hv => hN.cartan (.inr ((), s)) hv) hr)

/-- The relations on a stable subspace. -/
theorem relations_restrict : SlTwoRelations (q : k)
    (fun n => (S.raise n).restrict (hN.xPlus () n))
    (fun n => (S.lower n).restrict (hN.xMinus () n)) (S.imagRestrict hN)
    (fun s => (S.plus s).restrict (hN.cartan (.inl ((), s))))
    fun s => (S.minus s).restrict (hN.cartan (.inr ((), s))) := by
  refine S.relations.update_imag_zero.of_intertwine_injective N.subtype N.subtype_injective
    (fun _ => rfl) (fun _ => rfl) (fun r => ?_) (fun _ => rfl) fun _ => rfl
  rcases eq_or_ne r 0 with rfl | hr
  · simp [imagRestrict]
  · rw [imagRestrict, dif_neg hr, Function.update_of_ne hr]
    rfl

/-- The imaginary root vectors on the quotient by a stable subspace. -/
noncomputable def imagQuotient (r : ℤ) : End k (V ⧸ N) :=
  if hr : r = 0 then 0 else
    N.mapQ N (S.imag r) (S.relations.imag_mem S.plus_zero_mul_minus_zero hq
      (fun s _ hv => hN.cartan (.inl ((), s)) hv) (fun s _ hv => hN.cartan (.inr ((), s)) hv) hr)

/-- The relations on the quotient by a stable subspace. -/
theorem relations_quotient : SlTwoRelations (q : k)
    (fun n => N.mapQ N (S.raise n) (hN.xPlus () n))
    (fun n => N.mapQ N (S.lower n) (hN.xMinus () n)) (S.imagQuotient hN)
    (fun s => N.mapQ N (S.plus s) (hN.cartan (.inl ((), s))))
    fun s => N.mapQ N (S.minus s) (hN.cartan (.inr ((), s))) := by
  refine S.relations.update_imag_zero.of_intertwine_surjective N.mkQ N.mkQ_surjective
    (fun _ => rfl) (fun _ => rfl) (fun r => ?_) (fun _ => rfl) fun _ => rfl
  rcases eq_or_ne r 0 with rfl | hr
  · simp [imagQuotient]
  · rw [imagQuotient, dif_neg hr, Function.update_of_ne hr]
    rfl

/-- The restriction to a stable subspace. -/
noncomputable def restrict [IsAlgClosed k] [FiniteDimensional k V] : SlTwoModule q hq N where
  raise n := (S.raise n).restrict (hN.xPlus () n)
  lower n := (S.lower n).restrict (hN.xMinus () n)
  imag := S.imagRestrict hN
  plus s := (S.plus s).restrict (hN.cartan (.inl ((), s)))
  minus s := (S.minus s).restrict (hN.cartan (.inr ((), s)))
  relations := S.relations_restrict hN
  plus_zero_mul_minus_zero := LinearMap.ext fun w => Subtype.ext
    (LinearMap.congr_fun S.plus_zero_mul_minus_zero (w : V))
  weight p hp := by
    refine S.weight p fun h0 => hp (Submodule.finrank_eq_zero.1 ?_)
    have := LoopAction.finrank_lSpace_add hN p
    rw [show S.action.lSpace p = ⊥ from h0, finrank_bot] at this
    rw [lSpace_eq_of_cartan_eq (B := LoopAction.restrict hN) (fun x => by rcases x with x | x <;> rfl)]
    omega

/-- The quotient by a stable subspace. -/
noncomputable def quotient [IsAlgClosed k] [FiniteDimensional k V] :
    SlTwoModule q hq (V ⧸ N) where
  raise n := N.mapQ N (S.raise n) (hN.xPlus () n)
  lower n := N.mapQ N (S.lower n) (hN.xMinus () n)
  imag := S.imagQuotient hN
  plus s := N.mapQ N (S.plus s) (hN.cartan (.inl ((), s)))
  minus s := N.mapQ N (S.minus s) (hN.cartan (.inr ((), s)))
  relations := S.relations_quotient hN
  plus_zero_mul_minus_zero := Submodule.linearMap_qext N <| LinearMap.ext fun w =>
    congrArg N.mkQ (LinearMap.congr_fun S.plus_zero_mul_minus_zero w)
  weight p hp := by
    refine S.weight p fun h0 => hp (Submodule.finrank_eq_zero.1 ?_)
    have := LoopAction.finrank_lSpace_add hN p
    rw [show S.action.lSpace p = ⊥ from h0, finrank_bot] at this
    rw [lSpace_eq_of_cartan_eq (B := LoopAction.quotient hN) (fun x => by rcases x with x | x <;> rfl)]
    omega

/-- The cartan modes of a restriction. -/
theorem lSpace_restrict [IsAlgClosed k] [FiniteDimensional k V] (p : CartanIndex Unit → k) :
    (S.restrict hN).action.lSpace p = (LoopAction.restrict hN).lSpace p :=
  lSpace_eq_of_cartan_eq (fun x => by rcases x with x | x <;> rfl) p

/-- The cartan modes of a quotient. -/
theorem lSpace_quotient [IsAlgClosed k] [FiniteDimensional k V] (p : CartanIndex Unit → k) :
    (S.quotient hN).action.lSpace p = (LoopAction.quotient hN).lSpace p :=
  lSpace_eq_of_cartan_eq (fun x => by rcases x with x | x <;> rfl) p

end SlTwoModule

end QuantumAffine.RankOne
