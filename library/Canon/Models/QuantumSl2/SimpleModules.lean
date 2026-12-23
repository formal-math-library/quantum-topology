import Canon.Models.QuantumSl2.DividedPowers


noncomputable section

namespace UqSl2

universe u

variable {k : Type u} [Field k]

abbrev Simple (k : Type u) [Field k] (n : ℕ) : Type u := Fin (n + 1) → k

namespace Simple

variable (q : kˣ) (n : ℕ)

def wt (i : ℕ) : k := ((q ^ ((n : ℤ) - 2 * i) : kˣ) : k)

def up (v : Simple k n) (i : Fin (n + 1)) : k :=
  if h : (i : ℕ) + 1 < n + 1 then v ⟨i + 1, h⟩ else 0

def down (v : Simple k n) (i : Fin (n + 1)) : k :=
  if h : 0 < (i : ℕ) then v ⟨i - 1, by omega⟩ else 0

def opK : Module.End k (Simple k n) where
  toFun v i := wt q n i * v i
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

def opKinv : Module.End k (Simple k n) where
  toFun v i := wt q⁻¹ n i * v i
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

def opE : Module.End k (Simple k n) where
  toFun v i := qInt q (i + 1) * up n v i
  map_add' _ _ := funext fun _ => by simp only [up, Pi.add_apply]; split_ifs <;> ring
  map_smul' _ _ := funext fun _ => by
    simp only [up, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

def opF : Module.End k (Simple k n) where
  toFun v i := qInt q (n + 1 - i) * down n v i
  map_add' _ _ := funext fun _ => by simp only [down, Pi.add_apply]; split_ifs <;> ring
  map_smul' _ _ := funext fun _ => by
    simp only [down, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

def gen : Gen → Module.End k (Simple k n)
  | .E => opE q n
  | .F => opF q n
  | .K => opK q n
  | .Kinv => opKinv q n

variable {q n}

@[simp] theorem opK_apply (v : Simple k n) (i : Fin (n + 1)) : opK q n v i = wt q n i * v i := rfl

@[simp] theorem opKinv_apply (v : Simple k n) (i : Fin (n + 1)) :
    opKinv q n v i = wt q⁻¹ n i * v i := rfl

@[simp] theorem opE_apply (v : Simple k n) (i : Fin (n + 1)) :
    opE q n v i = qInt q (i + 1) * up n v i := rfl

@[simp] theorem opF_apply (v : Simple k n) (i : Fin (n + 1)) :
    opF q n v i = qInt q (n + 1 - i) * down n v i := rfl

theorem wt_mul_wt_inv (i : ℕ) : wt q n i * wt q⁻¹ n i = 1 := by
  simp only [wt, inv_zpow', ← Units.val_mul, ← zpow_add, zpow_zero, Units.val_one, add_neg_cancel]

theorem wt_succ (i : ℕ) : wt q n i = ((q ^ 2 : kˣ) : k) * wt q n (i + 1) := by
  simp only [wt, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
  congr 2; push_cast; ring

theorem wt_inv_succ (i : ℕ) : wt q⁻¹ n (i + 1) = ((q ^ 2 : kˣ) : k) * wt q⁻¹ n i := by
  simp only [wt, inv_zpow', ← Units.val_mul, ← zpow_natCast, ← zpow_add]
  congr 2; push_cast; ring

theorem wt_eq {i b : ℕ} (h : i + b = n) : wt q n i = (q : k) ^ b * (q : k)⁻¹ ^ i := by
  subst h
  simp only [wt, Units.val_zpow_eq_zpow_val, show ((i + b : ℕ) : ℤ) - 2 * i = b + -(i : ℤ) by
    push_cast; ring, zpow_add₀ (Units.ne_zero q), zpow_neg, zpow_natCast, inv_pow]

theorem wt_inv_eq {i b : ℕ} (h : i + b = n) : wt q⁻¹ n i = (q : k)⁻¹ ^ b * (q : k) ^ i := by
  rw [wt_eq (q := q⁻¹) h, Units.val_inv_eq_inv_val, inv_inv]

theorem qInt_comm_identity (a b : ℕ) :
    ((q : k) - (q : k)⁻¹) * (qInt q (a + 1) * qInt q b - qInt q (b + 1) * qInt q a) =
      (q : k) ^ b * (q : k)⁻¹ ^ a - (q : k)⁻¹ ^ b * (q : k) ^ a := by
  have ha := qInt_mul_sub (q := q) a
  have hb := qInt_mul_sub (q := q) b
  simp only [qInt]
  linear_combination (q : k) ^ a * hb - (q : k) ^ b * ha

theorem opK_opKinv : opK q n * opKinv q n = 1 := by
  refine LinearMap.ext fun v => funext fun i => ?_
  simp only [Module.End.mul_apply, opK_apply, opKinv_apply, Module.End.one_apply]
  linear_combination v i * wt_mul_wt_inv (q := q) (n := n) i

theorem opKinv_opK : opKinv q n * opK q n = 1 := by
  refine LinearMap.ext fun v => funext fun i => ?_
  simp only [Module.End.mul_apply, opK_apply, opKinv_apply, Module.End.one_apply]
  linear_combination v i * wt_mul_wt_inv (q := q) (n := n) i

theorem opK_opE : opK q n * opE q n = ((q ^ 2 : kˣ) : k) • (opE q n * opK q n) := by
  refine LinearMap.ext fun v => funext fun i => ?_
  simp only [Module.End.mul_apply, opK_apply, opE_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, up]
  split_ifs
  · linear_combination qInt q (i + 1) * v ⟨i + 1, by omega⟩ * wt_succ (q := q) (n := n) i
  · ring

theorem opK_opF : opK q n * opF q n = ((q ^ (-2 : ℤ) : kˣ) : k) • (opF q n * opK q n) := by
  refine LinearMap.ext fun v => funext fun i => ?_
  simp only [Module.End.mul_apply, opK_apply, opF_apply, LinearMap.smul_apply, Pi.smul_apply,
    smul_eq_mul, down]
  split_ifs with h
  · obtain ⟨j, hj⟩ : ∃ j, (i : ℕ) = j + 1 := ⟨i - 1, by omega⟩
    have hw := wt_succ (q := q) (n := n) j
    have hc : ((q ^ (-2 : ℤ) : kˣ) : k) * ((q ^ 2 : kˣ) : k) = 1 := qm2_mul_q2
    simp only [hj, Nat.add_sub_cancel] at hw ⊢
    linear_combination (-(((q ^ (-2 : ℤ) : kˣ) : k) * qInt q (n + 1 - (j + 1)) *
        v ⟨j, by omega⟩)) * hw - (wt q n (j + 1) * qInt q (n + 1 - (j + 1)) * v ⟨j, by omega⟩) * hc
  · ring

theorem up_opF (v : Simple k n) (i : Fin (n + 1)) {b : ℕ} (hb : (i : ℕ) + b = n) :
    up n (opF q n v) i = qInt q b * v i := by
  unfold up
  split_ifs with h
  · simp only [opF_apply, down, show n + 1 - ((i : ℕ) + 1) = b by omega,
      dif_pos (Nat.succ_pos (i : ℕ)), Nat.add_sub_cancel]
  · obtain rfl : b = 0 := by omega
    simp only [qInt, zero_mul]

theorem down_opE (v : Simple k n) (i : Fin (n + 1)) :
    down n (opE q n v) i = qInt q i * v i := by
  unfold down
  split_ifs with h
  · simp only [opE_apply, up, show (i : ℕ) - 1 + 1 = i by omega, dif_pos i.2]
  · simp only [show (i : ℕ) = 0 by omega, qInt, zero_mul]

theorem opE_opF : ((q : k) - ((q⁻¹ : kˣ) : k)) • (opE q n * opF q n - opF q n * opE q n) =
    opK q n - opKinv q n := by
  refine LinearMap.ext fun v => funext fun i => ?_
  obtain ⟨b, hb⟩ : ∃ b, (i : ℕ) + b = n := ⟨n - i, by have := i.2; omega⟩
  have key := qInt_comm_identity (q := q) i b
  simp only [Module.End.mul_apply, opK_apply, opKinv_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Units.val_inv_eq_inv_val,
    wt_eq hb, inv_inv]
  rw [opE_apply, opF_apply, up_opF v i hb, down_opE, show n + 1 - (i : ℕ) = b + 1 by omega]
  linear_combination v i * key
end Simple

variable {q : kˣ} {n : ℕ}

variable (q n) in
def simpleRep : U q →ₐ[k] Module.End k (Simple k n) :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (Simple.gen q n), by
    rintro _ _ ⟨⟩ <;>
      simp only [map_mul, map_smul, map_sub, map_one, FreeAlgebra.lift_ι_apply, Simple.gen]
    · exact Simple.opK_opKinv
    · exact Simple.opKinv_opK
    · exact Simple.opK_opE
    · exact Simple.opK_opF
    · exact Simple.opE_opF⟩

@[simp] theorem simpleRep_gen (g : Gen) : simpleRep q n (gen g) = Simple.gen q n g := by
  simp [simpleRep]

end UqSl2
