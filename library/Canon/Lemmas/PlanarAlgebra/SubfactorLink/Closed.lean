/-
The values of closed networks, of closures and of straight strings.
-/
import Canon.Lemmas.PlanarAlgebra.SubfactorLink.Eval
import Canon.Lemmas.PlanarAlgebra.PresentationOfHom
import Canon.Lemmas.PlanarAlgebra.Embedding.BoxAlgebra

/-!
# Closed networks and straight strings in a subfactor calculus

In a subfactor calculus a closed network is a number, closing all strings of a tangle is the
closure of its value, the value of a single straight string with networks beside it is a multiple
of that string, and moving the string of a closed tangle around the sphere keeps its value.

## Main results

* `PlanarEmbedding.SubfactorCalculus.netHom`: the number of a closed network.
* `PlanarEmbedding.SubfactorCalculus.netHom_closeLeft`: the two closures of one string agree.
* `PlanarEmbedding.SubfactorCalculus.exists_eq_smul_idn_of_straight`: a straight string.
-/

noncomputable section

namespace PlanarEmbedding

open PlanarAlgebraB (Slice Valid TangleB)

universe u

variable {W : Bool → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)] {L : ℕ → Type u}

namespace StarCalculus

variable (K : StarCalculus W) {x : ∀ k, L k → W false}
  (hx : ∀ k l, x k l ∈ K.gr false (k + k)) {s : Bool}

/-- The value of a single box is its label. -/
theorem tangleVal_box {k : ℕ} (l : L k) : K.tangleVal hx (TangleB.box l) = x k l := by
  show K.actAt 0 k k (x k l) (K.idn false k) = x k l
  rw [SliceCalculus.actAt_zero, K.act_idn (hx k l) ⟨k, rfl⟩]

/-- Closing the last string around the right is a cap in the middle. -/
theorem tangleVal_closeRight_one (T : TangleB L s 1 1) :
    K.tangleVal hx T.closeRight = K.cap 0 (K.tangleVal hx T) := by
  obtain ⟨⟨w, hw⟩⟩ := T
  show K.tangleOp x (Slice.cap 0 :: (w ++ [Slice.cup 0])) (K.unit s) = _
  rw [SliceCalculus.tangleOp_cons, SliceCalculus.tangleOp_append]
  rfl

/-- A tangle on one string closed around the left. -/
theorem tangleVal_closeLeft_one (T : TangleB L s 1 1) :
    K.tangleVal hx T.closeLeft =
      K.cap 0 (K.cap 0 (K.ins 1 (K.tangleVal hx T) (K.cup 0 (K.unit (!s))))) := by
  obtain ⟨⟨w, hw⟩⟩ := T
  show K.tangleOp x (Slice.cap 0 :: (w.map (Slice.shift 1) ++ [Slice.cup 0])) (K.unit (!s)) = _
  have ht : s = shade (!s) 1 := (Bool.not_not s).symm
  have hv := K.tangleOp_mem hx (hw.add_right 1) (K.idn_mem (s := s) 1)
  rw [SliceCalculus.tangleOp_cons, SliceCalculus.tangleOp_append,
    K.tangleOp_shift hx (R := 0) hw ht (y := K.tangleOp x [Slice.cup 0] (K.unit (!s)))
      (K.arc_mem (!s))]
  show K.cap 0 (K.cap (0 + 2) (K.ins 1 _ (K.cup 0 (K.unit (!s))))) = _
  rw [K.cap_cap (m := 0)
    (K.mem_of_eq (K.ins_mem (m := 2) ht hv (K.arc_mem _) (by omega)) rfl) le_rfl le_rfl]
  rfl

/-- Closing all strings is the closure of the value. -/
theorem tangleVal_closure {k : ℕ} (T : TangleB L s k k) :
    K.tangleVal hx (TangleB.closure k T) = K.contract 0 k (K.tangleVal hx T) := by
  obtain ⟨⟨w, hw⟩⟩ := T
  obtain ⟨h', e⟩ := TangleB.closure_ofWord k w hw
  refine (congrArg (K.tangleVal hx) e).trans ?_
  show K.tangleOp x _ (K.unit s) = _
  have hcap : ∀ z : W s, K.tangleOp x ((List.range k).map Slice.cap) z = K.contract 0 k z :=
    fun z => by simpa using K.tangleOp_caps (x := x) 0 k z
  have hcup : K.tangleOp x ((List.range k).reverse.map Slice.cup) (K.unit s) = K.idn s k := by
    rw [← K.ins_unit (K.idn_mem (s := s) k)]
    have h := K.tangleOp_cups (x := x) (K.unit_mem s) le_rfl k
    simp only [Nat.zero_add, shade_zero] at h
    exact h
  rw [SliceCalculus.tangleOp_append, hcap, SliceCalculus.tangleOp_append, hcup]
  rfl

/-- A tangle on the right of a straight string. -/
theorem tangleVal_addStrandLeft {k : ℕ} (T : TangleB L s k k) :
    K.tangleVal hx T.addStrandLeft =
      K.actAt 1 k k (K.tangleVal hx T) (K.idn (!s) (k + 1)) := by
  obtain ⟨⟨w, hw⟩⟩ := T
  have ht : s = shade (!s) 1 := (Bool.not_not s).symm
  exact K.tangleOp_shift hx (R := k + 1) hw ht
    (K.mem_of_eq (K.idn_mem (k + 1)) (by omega))

include hx in
/-- A list of slices that leaves a string straight keeps what is on its two sides apart. -/
theorem exists_eq_ins_of_passWord {w : List (Slice L)} {a p : ℕ} (hw : Valid s a w 1)
    (hp : PlanarAlgebraB.Presentation.straight.passWord w p = some 0) :
    ∃ (r : ℕ) (t u : Bool) (R : W u) (Lft : W s), a = p + 1 + r ∧ t = shade s p ∧
      u = shade t 1 ∧ R ∈ K.gr u r ∧ Lft ∈ K.gr s p ∧
      K.tangleOp x w (K.idn s 1) = K.ins p (K.ins 1 R (K.cup 0 (K.unit t))) Lft := by
  induction w generalizing a p with
  | nil =>
    cases hw
    cases hp
    refine ⟨0, s, !s, K.unit (!s), K.unit s, rfl, rfl, rfl, K.unit_mem _, K.unit_mem _, ?_⟩
    rw [K.unit_ins (t := !s) (p := 1) rfl (K.arc_mem s) (by omega), K.ins_unit (K.arc_mem s)]
    rfl
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := hw
    rw [PlanarAlgebraB.Presentation.straight.passWord, Option.bind_eq_some_iff] at hp
    obtain ⟨p', hp', hp''⟩ := hp
    obtain ⟨r, t, u, R, Lft, ha, ht, hu, hR, hL, e⟩ := ih hw hp''
    obtain ⟨τ, z, hτ, hz, hpar, hop, -⟩ := K.exists_actAt_self hx hg
    have htop := hg.pos_add_top_le
    have hX : K.ins 1 R (K.cup 0 (K.unit t)) ∈ K.gr t (2 + r) :=
      K.ins_mem hu hR (K.arc_mem t) (by omega)
    rw [SliceCalculus.tangleOp_cons, e, hop (a + 1) (hg.mono (Nat.le_succ a)) _
      (K.mem_of_eq (K.ins_mem ht hX hL le_rfl) (by omega))]
    unfold PlanarAlgebraB.Presentation.straight.pass at hp'
    split at hp'
    · -- the slice is on the right of the string
      cases hp'
      obtain ⟨i, hi⟩ : ∃ i, g.pos = p + 1 + i := ⟨g.pos - (p + 1), by omega⟩
      obtain ⟨r', hr'⟩ : ∃ r', r = i + g.bot + r' := ⟨r - (i + g.bot), by omega⟩
      have hR' : R ∈ K.gr u (i + g.bot + r') := K.mem_of_eq hR hr'
      have hτ' : τ = shade u i := by rw [hτ, hi, hu, ← shade_add, ht, ← shade_add, Nat.add_assoc]
      refine ⟨i + g.top + r', t, u, K.actAt i g.top g.bot z R, Lft, by omega, ht, hu,
        K.actAt_mem hτ' hz hR', hL, ?_⟩
      rw [K.ins_actAt hu hτ' hz hR' (K.arc_mem t) (by omega),
        K.ins_actAt (r := r' + 1) ht (show τ = shade t (1 + i) by rw [shade_add, ← hu, hτ'])
          hz (K.mem_of_eq hX (by omega)) hL le_rfl,
        show g.pos = p + (1 + i) by omega]
    · -- the slice is on the left of the string
      split at hp'
      case isFalse => exact absurd hp' (by simp)
      obtain rfl : p + g.bot - g.top = p' := by simpa using hp'
      obtain ⟨q, hq⟩ : ∃ q, p = g.pos + g.top + q := ⟨p - (g.pos + g.top), by omega⟩
      have hL' : Lft ∈ K.gr s (g.pos + g.bot + q) := K.mem_of_eq hL (by omega)
      have et : t = shade s p := by
        rw [ht, ← shade_add_even s _ hpar,
          show p + g.bot - g.top + (g.top + g.bot) = p + (g.bot + g.bot) by omega,
          shade_add_even _ _ ⟨g.bot, rfl⟩]
      refine ⟨r, t, u, R, K.actAt g.pos g.top g.bot z Lft, by omega, et, hu, hR,
        K.mem_of_eq (K.actAt_mem hτ hz hL') hq.symm, ?_⟩
      have hZ : K.ins g.pos z Lft ∈ K.gr s (p + (g.bot + g.bot)) :=
        K.mem_of_eq (K.ins_mem hτ hz hL' (by omega)) (by omega)
      rw [SliceCalculus.actAt_apply, SliceCalculus.actAt_apply,
        K.ins_comm hτ ht (by rw [shade_add_even _ _ hpar, ht]) hz hX hL
          (show g.pos ≤ p + g.bot - g.top by omega) le_rfl,
        show p + g.bot - g.top + (g.top + g.bot) = p + (g.bot + g.bot) by omega,
        K.contract_ins_right et hX hZ (by omega) le_rfl]

end StarCalculus

namespace SubfactorCalculus

variable (K : SubfactorCalculus W) {x : ∀ k, L k → W false}
  (hx : ∀ k l, x k l ∈ K.gr false (k + k)) {s : Bool}

/-- The number of a closed network: the coefficient of the empty diagram in its value. -/
def netHom (hx : ∀ k l, x k l ∈ K.gr false (k + k)) (s : Bool) : TangleB L s 0 0 →* ℂ where
  toFun T := K.coeff (K.tangleVal hx T)
  map_one' := by rw [K.tangleVal_one hx]; exact K.coeff_unit s
  map_mul' T T' := by
    show K.coeff (K.tangleVal hx (T.comp T')) = _
    rw [K.tangleVal_comp hx]
    conv_lhs => rw [K.eq_coeff_smul (K.tangleVal_mem hx T)]
    rw [map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul]
    congr 2
    exact K.idn_act (r := 0) (K.tangleVal_mem hx T')

/-- The number of a closed network, as a coefficient. -/
theorem netHom_apply (T : TangleB L s 0 0) :
    K.netHom hx s T = K.coeff (K.tangleVal hx T) := rfl

/-- Moving one string around the sphere keeps the closed value. -/
theorem coeff_cap_ins_arc {v : W s} (hv : v ∈ K.gr s 2) :
    K.coeff (K.cap 0 (K.cap 0 (K.ins 1 v (K.cup 0 (K.unit (!s)))))) = K.coeff (K.cap 0 v) := by
  cases s with
  | false => exact K.spherical hv
  | true =>
    show K.coeff (K.cap 0 (K.cap 0 (K.ins 1 v (K.cup 0 (K.unit false))))) = _
    have ht : true = shade false 1 := rfl
    have hy := K.ins_mem (s := false) ht hv (K.arc_mem false) (show 1 ≤ 2 by omega)
    have hx' := K.cap_mem (m := 2) hy (p := 2) le_rfl
    have hy' := K.ins_mem (s := true) (t := false) rfl hx' (K.arc_mem true)
      (show 1 ≤ 2 by omega)
    have hturn : K.cap 2 (K.ins 1 (K.cap 2 (K.ins 1 v (K.cup 0 (K.unit false))))
        (K.cup 0 (K.unit true))) = v := by
      have hidn : K.ins 1 (K.cup 0 (K.unit false)) (K.cup 0 (K.unit true)) = K.idn true 2 :=
        (K.idn_add (s := true) 1 1).symm
      rw [K.ins_cap (j := 2) (s := true) (t := false) rfl hy (K.arc_mem true)
          (show 1 ≤ 2 by omega) le_rfl,
        K.ins_ins (s := true) (t := false) rfl ht (K.arc_mem false) hv (K.arc_mem true)
          (show 1 ≤ 2 by omega) (show 1 ≤ 2 by omega), hidn]
      exact K.turn even_two hv
    conv_rhs => rw [← hturn]
    rw [K.cap_cap (q := 0) (m := 0) hy' le_rfl le_rfl, K.spherical hx',
      K.cap_cap (q := 0) (m := 0) hy le_rfl le_rfl]

/-- The two closures of a tangle on one string have the same number. -/
theorem netHom_closeLeft (T : TangleB L s 1 1) :
    K.netHom hx (!s) T.closeLeft = K.netHom hx s T.closeRight := by
  rw [netHom_apply, netHom_apply, K.tangleVal_closeLeft_one hx, K.tangleVal_closeRight_one hx,
    K.coeff_cap_ins_arc (K.tangleVal_mem hx T)]

/-- A closed network on the right of a straight string is its number times the string. -/
theorem tangleVal_addStrandLeft_closed (T : TangleB L s 0 0) :
    K.tangleVal hx T.addStrandLeft = K.netHom hx s T • K.idn (!s) 1 := by
  rw [K.tangleVal_addStrandLeft hx, SliceCalculus.actAt_apply, SliceCalculus.contract_zero]
  conv_lhs => rw [K.eq_coeff_smul (K.tangleVal_mem hx T)]
  rw [map_smul, LinearMap.smul_apply,
    K.unit_ins (Bool.not_not s).symm (K.idn_mem 1) (by omega), netHom_apply]

include hx in
/-- A straight string with networks on its sides is a multiple of the straight string. -/
theorem exists_eq_smul_idn_of_straight {w : List (Slice L)} (hw : Valid s 1 w 1)
    (hp : PlanarAlgebraB.Presentation.straight.passWord w 0 = some 0) :
    ∃ c : ℂ, K.tangleOp x w (K.idn s 1) = c • K.idn s 1 := by
  obtain ⟨r, t, u, R, Lft, hr, ht, hu, hR, hL, e⟩ :=
    K.exists_eq_ins_of_passWord hx hw hp
  obtain rfl : r = 0 := by omega
  obtain rfl : t = s := ht
  refine ⟨K.coeff Lft * K.coeff R, ?_⟩
  rw [e]
  conv_lhs => rw [K.eq_coeff_smul hR, K.eq_coeff_smul hL]
  rw [map_smul, map_smul, LinearMap.smul_apply, K.unit_ins hu (K.arc_mem _) (by omega),
    map_smul, LinearMap.smul_apply, K.ins_unit (K.arc_mem _), smul_smul]
  rfl

end SubfactorCalculus

end PlanarEmbedding

end
