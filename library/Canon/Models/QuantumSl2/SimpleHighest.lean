import Canon.Models.QuantumSl2.SimpleUnipotent


noncomputable section

open TensorProduct Finset

namespace UqSl2

universe u

variable {k : Type u} [Field k] {q : kˣ}

def Simple.entry {n : ℕ} (v : Simple k n) (i : ℕ) : k := if h : i < n + 1 then v ⟨i, h⟩ else 0

def coord (m n i j : ℕ) : (Simple k m ⊗[k] Simple k n) →ₗ[k] k :=
  if h : i < m + 1 ∧ j < n + 1 then
    Finsupp.lapply (⟨i, h.1⟩, ⟨j, h.2⟩) ∘ₗ (tensorBasis m n).repr.toLinearMap
  else 0

namespace Simple

theorem entry_of_le {n i : ℕ} (v : Simple k n) (h : n < i) : v.entry i = 0 := by
  rw [Simple.entry, dif_neg (by omega)]

theorem entry_fin {n : ℕ} (v : Simple k n) (i : Fin (n + 1)) : v.entry i = v i := by
  rw [Simple.entry, dif_pos i.2]

theorem entry_opK {n i : ℕ} (v : Simple k n) : (opK q n v).entry i = wt q n i * v.entry i := by
  unfold Simple.entry; split_ifs <;> simp

theorem entry_opE {n i : ℕ} (v : Simple k n) (hi : i ≤ n) :
    (opE q n v).entry i = qInt q (i + 1) * v.entry (i + 1) := by
  unfold Simple.entry; simp only [opE_apply, up]; split_ifs <;> first | rfl | omega

theorem entry_opF_zero {n : ℕ} (v : Simple k n) : (opF q n v).entry 0 = 0 := by
  simp [Simple.entry, down]

end Simple

theorem coord_tmul (m n i j : ℕ) (y : Simple k m) (w : Simple k n) :
    coord m n i j (y ⊗ₜ w) = y.entry i * w.entry j := by
  unfold coord Simple.entry
  split_ifs with h h1 h2 h1 h2 <;> first | omega | skip
  · simp [tensorBasis, Module.Basis.tensorProduct_repr_tmul_apply, mul_comm]
  all_goals simp

theorem coord_fin (m n : ℕ) (p : Fin (m + 1) × Fin (n + 1)) (v : Simple k m ⊗[k] Simple k n) :
    coord m n p.1 p.2 v = (tensorBasis m n).repr v p := by
  rw [coord, dif_pos ⟨p.1.2, p.2.2⟩]; rfl

theorem coord_of_lt {m n i j : ℕ} (h : m < i ∨ n < j) (v : Simple k m ⊗[k] Simple k n) :
    coord m n i j v = 0 := by
  rw [coord, dif_neg (by omega)]; rfl

theorem eq_zero_of_coord {m n : ℕ} {v : Simple k m ⊗[k] Simple k n}
    (h : ∀ i j, coord m n i j v = 0) : v = 0 :=
  (tensorBasis m n).repr.injective <| by
    ext p; rw [← coord_fin]; simpa using h p.1 p.2

variable (s : kˣ) (m n : ℕ)

theorem coord_tensorOp_E {i j : ℕ} (hi : i ≤ m) (hj : j ≤ n) (v : Simple k m ⊗[k] Simple k n) :
    coord m n i j (tensorOp s m n (gen .E) v) =
      Simple.wt (s ^ 2) m i * qInt (s ^ 2) (j + 1) * coord m n i (j + 1) v +
        qInt (s ^ 2) (i + 1) * coord m n (i + 1) j v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul y w =>
    simp only [tensorOp, tensorRep, AlgHom.comp_apply, comulL_E, map_add, LinearMap.add_apply,
      pairRep_tmul, map_one, Module.End.one_apply, simpleRep_gen, Simple.gen, coord_tmul,
      Simple.entry_opK, Simple.entry_opE _ hi, Simple.entry_opE _ hj]
    ring
  | add x y hx hy => simp only [map_add, hx, hy]; ring

theorem coord_pairOp_F_one_zero (j : ℕ) (u : Simple k m ⊗[k] Simple k n) :
    coord m n 0 j (pairOp s m n (gen .F ⊗ₜ 1) u) = 0 := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul y w =>
    rw [pairRep_tmul, coord_tmul, simpleRep_gen]
    exact mul_eq_zero_of_left (Simple.entry_opF_zero y) _
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

theorem coord_thetaOp_zero (j : ℕ) (v : Simple k m ⊗[k] Simple k n) :
    coord m n 0 j (thetaOp s m n v) = coord m n 0 j v := by
  rw [thetaOp, theta_eq_one_add, map_add, map_one, map_mul, LinearMap.add_apply,
    Module.End.one_apply, Module.End.mul_apply, map_add, coord_pairOp_F_one_zero, add_zero]

theorem coord_comm (i j : ℕ) (u : Simple k m ⊗[k] Simple k n) :
    coord n m j i (TensorProduct.comm k _ _ u) = coord m n i j u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul y w => rw [TensorProduct.comm_tmul, coord_tmul, coord_tmul, mul_comm]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

theorem coord_diagFactor (i j : ℕ) (u : Simple k m ⊗[k] Simple k n) :
    coord m n i j (diagFactor s m n u) = diagCoeff s m n i j * coord m n i j u := by
  by_cases h : i < m + 1 ∧ j < n + 1
  · have key : coord m n i j ∘ₗ diagFactor s m n = diagCoeff s m n i j • coord m n i j := by
      refine (tensorBasis m n).ext fun p => ?_
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, diagFactor_basis, map_smul,
        smul_eq_mul, coord, dif_pos h, LinearEquiv.coe_coe, Module.Basis.repr_self,
        Finsupp.lapply_apply, Finsupp.single_apply]
      split_ifs with hp
      · subst hp; rfl
      · simp
    exact congrArg (fun f => f u) key
  · rw [coord_of_lt (by omega), coord_of_lt (by omega), mul_zero]

theorem coord_braiding (i j : ℕ) (v : Simple k m ⊗[k] Simple k n) :
    coord n m j i (braiding s m n v) = diagCoeff s m n i j * coord m n i j (thetaOp s m n v) := by
  rw [braiding, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, coord_comm,
    coord_diagFactor]

theorem coord_braiding_corner (p : ℕ) (v : Simple k m ⊗[k] Simple k n) :
    coord n m p 0 (braiding s m n v) = diagCoeff s m n 0 p * coord m n 0 p v := by
  rw [coord_braiding, coord_thetaOp_zero]


def wtSpace (r : ℤ) : Submodule k (Simple k m ⊗[k] Simple k n) where
  carrier := {v | ∀ i j : ℕ, (m : ℤ) - 2 * i + ((n : ℤ) - 2 * j) ≠ r → coord m n i j v = 0}
  add_mem' ha hb i j h := by rw [map_add, ha i j h, hb i j h, add_zero]
  zero_mem' _ _ _ := map_zero _
  smul_mem' c v hv i j h := by rw [map_smul, hv i j h, smul_zero]

namespace Simple

def Supp {n : ℕ} (d : ℤ) (v : Simple k n) : Prop := ∀ a : ℕ, (a : ℤ) ≠ d → v.entry a = 0

variable {n : ℕ}

theorem supp_single (i : Fin (n + 1)) : Supp (i : ℤ) (Pi.single i 1 : Simple k n) := by
  intro a ha
  unfold Simple.entry
  split_ifs with h
  · rw [Pi.single_apply, if_neg]
    intro h'
    exact ha (by rw [← h'])
  · rfl

theorem supp_smul {d : ℤ} {v : Simple k n} (c : k) (hv : Supp d v) : Supp d (c • v) := by
  intro a ha
  have := hv a ha
  unfold Simple.entry at this ⊢
  split_ifs with h
  · rw [dif_pos h] at this; simp [this]
  · rfl

theorem supp_opF {d : ℤ} {v : Simple k n} (hv : Supp d v) : Supp (d + 1) (opF q n v) := by
  intro a ha
  rcases a with _ | a
  · exact entry_opF_zero v
  · by_cases h : a + 1 < n + 1
    · have := hv a (by push_cast at ha; omega)
      unfold Simple.entry at this ⊢
      rw [dif_pos h, opF_apply, down, dif_pos (by simp)]
      rw [dif_pos (by omega)] at this
      simp [this]
    · exact entry_of_le _ (by omega)

theorem supp_opE {d : ℤ} {v : Simple k n} (hv : Supp d v) : Supp (d - 1) (opE q n v) := by
  intro a ha
  by_cases h : a ≤ n
  · rw [entry_opE v h, hv (a + 1) (by push_cast; omega), mul_zero]
  · exact entry_of_le _ (by omega)

theorem supp_pow {X : Module.End k (Simple k n)} {t₀ : ℤ}
    (hX : ∀ d (v : Simple k n), Supp d v → Supp (d + t₀) (X v)) (t : ℕ) :
    ∀ d (v : Simple k n), Supp d v → Supp (d + t * t₀) ((X ^ t) v) := by
  induction t with
  | zero => intro d v hv; simpa using hv
  | succ t ih =>
    intro d v hv
    rw [pow_succ', Module.End.mul_apply]
    have := hX _ _ (ih d v hv)
    convert this using 1
    push_cast; ring

end Simple

theorem supp_divF {n : ℕ} (t : ℕ) (d : ℤ) (v : Simple k n) (hv : Simple.Supp d v) :
    Simple.Supp (d + t) (simpleRep q n (divF q t) v) := by
  rw [divF, map_smul, map_pow, simpleRep_gen, LinearMap.smul_apply]
  refine Simple.supp_smul _ ?_
  rw [show Simple.gen q n Gen.F = Simple.opF q n from rfl]
  simpa using Simple.supp_pow (fun d v hv => Simple.supp_opF (q := q) hv) t d v hv

theorem supp_divE {n : ℕ} (t : ℕ) (d : ℤ) (v : Simple k n) (hv : Simple.Supp d v) :
    Simple.Supp (d - t) (simpleRep q n (divE q t) v) := by
  rw [divE, map_smul, map_pow, simpleRep_gen, LinearMap.smul_apply]
  refine Simple.supp_smul _ ?_
  rw [show Simple.gen q n Gen.E = Simple.opE q n from rfl]
  have hE : ∀ d (v : Simple k n), Simple.Supp d v → Simple.Supp (d + -1) (Simple.opE q n v) :=
    fun d v hv => by simpa [sub_eq_add_neg] using Simple.supp_opE (q := q) hv
  convert Simple.supp_pow hE t d v hv using 2
  ring

theorem basis_mem_wtSpace {r : ℤ} (p : Fin (m + 1) × Fin (n + 1))
    (hp : (m : ℤ) - 2 * (p.1 : ℕ) + ((n : ℤ) - 2 * (p.2 : ℕ)) = r) :
    tensorBasis (k := k) m n p ∈ wtSpace m n r := by
  intro i j hij
  rw [tensorBasis_apply, coord_tmul]
  by_cases hi : (i : ℤ) = (p.1 : ℕ)
  · rw [Simple.supp_single p.2 j (by omega), mul_zero]
  · rw [Simple.supp_single p.1 i hi, zero_mul]

theorem map_mem_wtSpace {r : ℤ} (t : ℤ) {X : Module.End k (Simple k m)}
    {Y : Module.End k (Simple k n)}
    (hX : ∀ d (v : Simple k m), Simple.Supp d v → Simple.Supp (d + t) (X v))
    (hY : ∀ d (v : Simple k n), Simple.Supp d v → Simple.Supp (d - t) (Y v))
    {v : Simple k m ⊗[k] Simple k n} (hv : v ∈ wtSpace m n r) :
    TensorProduct.map X Y v ∈ wtSpace m n r := by
  rw [← (tensorBasis m n).sum_repr v, map_sum]
  refine Submodule.sum_mem _ fun p _ => ?_
  rw [map_smul]
  by_cases hp : (m : ℤ) - 2 * (p.1 : ℕ) + ((n : ℤ) - 2 * (p.2 : ℕ)) = r
  · refine Submodule.smul_mem _ _ fun i j hij => ?_
    rw [tensorBasis_apply, TensorProduct.map_tmul, coord_tmul]
    by_cases hi : (i : ℤ) = (p.1 : ℕ) + t
    · rw [hY _ _ (Simple.supp_single p.2) j (by omega), mul_zero]
    · rw [hX _ _ (Simple.supp_single p.1) i hi, zero_mul]
  · rw [← coord_fin, hv _ _ hp, zero_smul]
    exact Submodule.zero_mem _

theorem thetaOp_mem_wtSpace {r : ℤ} {v : Simple k m ⊗[k] Simple k n}
    (hv : v ∈ wtSpace m n r) : thetaOp s m n v ∈ wtSpace m n r := by
  rw [thetaOp, theta, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun t _ => ?_
  rw [map_smul, LinearMap.smul_apply, pairRep_tmul_eq]
  exact Submodule.smul_mem _ _ (map_mem_wtSpace m n t (supp_divF t) (supp_divE t) hv)

theorem braiding_mem_wtSpace {r : ℤ} {v : Simple k m ⊗[k] Simple k n}
    (hv : v ∈ wtSpace m n r) : braiding s m n v ∈ wtSpace n m r := by
  intro a b h
  rw [coord_braiding, thetaOp_mem_wtSpace s m n hv b a (by omega), mul_zero]


theorem qInt_ne_zero_of_qFact {N j : ℕ} (h : qFact q N ≠ 0) (hj0 : 0 < j) (hj : j ≤ N) :
    qInt q j ≠ 0 := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [qFact_succ] at h
    rcases Nat.lt_or_ge j (N + 1) with hl | hl
    · exact ih (right_ne_zero_of_mul h) (by omega)
    · rw [show j = N + 1 by omega]; exact left_ne_zero_of_mul h

theorem coord_eq_zero_of_E (hs : qFact (s ^ 2) (m + n + 1) ≠ 0)
    {z : Simple k m ⊗[k] Simple k n} (hE : tensorOp s m n (gen .E) z = 0) {p : ℕ}
    (h0 : coord m n 0 p z = 0) : ∀ i ≤ p, coord m n i (p - i) z = 0 := by
  intro i
  induction i with
  | zero => intro _; simpa using h0
  | succ i ih =>
    intro hi
    by_cases hr : i ≤ m ∧ p - i - 1 ≤ n
    · have e := coord_tensorOp_E s m n hr.1 hr.2 z
      rw [hE, map_zero, show p - i - 1 + 1 = p - i by omega, ih (by omega), mul_zero,
        zero_add] at e
      rw [show p - (i + 1) = p - i - 1 by omega]
      exact (mul_eq_zero.1 e.symm).resolve_left
        (qInt_ne_zero_of_qFact hs (by omega) (by omega))
    · exact coord_of_lt (by omega) z

theorem eq_zero_of_highest (hs : qFact (s ^ 2) (m + n + 1) ≠ 0) {r : ℤ} {p : ℕ}
    (hp : (m : ℤ) + n - 2 * p = r) {z : Simple k m ⊗[k] Simple k n} (hz : z ∈ wtSpace m n r)
    (hE : tensorOp s m n (gen .E) z = 0) (h0 : coord m n 0 p z = 0) : z = 0 :=
  eq_zero_of_coord fun i j => by
    by_cases h : i + j = p
    · have := coord_eq_zero_of_E s m n hs hE h0 i (by omega)
      rwa [show p - i = j by omega] at this
    · exact hz i j (by omega)

theorem wt_mul_wt {i p : ℕ} (h : i + 1 ≤ p) :
    Simple.wt (s ^ 2) m i * Simple.wt (s ^ 2) n (p - i - 1) =
      ((s ^ (2 * ((m : ℤ) + n - 2 * p + 2)) : kˣ) : k) := by
  rw [wt_sq, wt_sq, val_zpow_mul]
  congr 2
  push_cast [Nat.cast_sub (show 1 ≤ p - i by omega), Nat.cast_sub (show i ≤ p by omega)]
  ring

theorem coord_relation (hs : qFact (s ^ 2) (m + n + 1) ≠ 0)
    {v : Simple k m ⊗[k] Simple k n} {w : Simple k n ⊗[k] Simple k m}
    (hv : tensorOp s m n (gen .E) v = 0) (hw : tensorOp s n m (gen .E) w = 0) (p : ℕ) :
    ∀ i ≤ p, coord m n i (p - i) v * coord n m p 0 w =
      ((s ^ (2 * (i : ℤ) * ((m : ℤ) + n - 2 * p + 2)) : kˣ) : k) * coord m n 0 p v *
        coord n m (p - i) i w := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    by_cases hr : i + 1 ≤ m ∧ p - i - 1 ≤ n
    · have ev := coord_tensorOp_E s m n (i := i) (j := p - i - 1) (by omega) hr.2 v
      have ew := coord_tensorOp_E s n m (i := p - i - 1) (j := i) hr.2 (by omega) w
      rw [hv, map_zero, show p - i - 1 + 1 = p - i by omega] at ev
      rw [hw, map_zero, show p - i - 1 + 1 = p - i by omega] at ew
      have hQ : ((s ^ (2 * ((i + 1 : ℕ) : ℤ) * ((m : ℤ) + n - 2 * p + 2)) : kˣ) : k) =
          Simple.wt (s ^ 2) m i * Simple.wt (s ^ 2) n (p - i - 1) *
            ((s ^ (2 * (i : ℤ) * ((m : ℤ) + n - 2 * p + 2)) : kˣ) : k) := by
        rw [wt_mul_wt s m n (by omega), val_zpow_mul]
        congr 2; push_cast; ring
      have hq := qInt_ne_zero_of_qFact (q := s ^ 2) hs (j := i + 1) (by omega) (by omega)
      rw [show p - (i + 1) = p - i - 1 by omega, hQ]
      refine mul_left_cancel₀ hq ?_
      have ih' := ih (by omega)
      linear_combination coord n m p 0 w * ev.symm -
        Simple.wt (s ^ 2) m i * qInt (s ^ 2) (p - i) * ih' -
        Simple.wt (s ^ 2) m i * ((s ^ (2 * (i : ℤ) * ((m : ℤ) + n - 2 * p + 2)) : kˣ) : k) *
          coord m n 0 p v * ew.symm
    · rw [coord_of_lt (i := i + 1) (j := p - (i + 1)) (by omega) v,
        coord_of_lt (i := p - (i + 1)) (j := i + 1) (by omega) w]
      simp

theorem twist_ratio {r p i : ℕ} (hp : m + n = r + 2 * p) (hi : i ≤ p) :
    twistScalar s r / (twistScalar s m * twistScalar s n) *
        ((s ^ (2 * (i : ℤ) * ((m : ℤ) + n - 2 * p + 2)) : kˣ) : k) *
        ((s ^ (2 * ((p - i : ℕ) : ℤ) * ((n : ℤ) + m - 2 * p + 2)) : kˣ) : k) =
      diagCoeff s m n 0 p * diagCoeff s n m 0 p := by
  have hne : twistScalar s m * twistScalar s n ≠ 0 :=
    mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hne]
  simp only [twistScalar, diagCoeff, ← Units.val_mul, ← zpow_natCast, ← zpow_add]
  congr 2
  have h : (m : ℤ) + n = r + 2 * p := by exact_mod_cast hp
  push_cast [Nat.cast_sub hi]
  linear_combination (-((m : ℤ) + n + r + 2 * p) - 2 + 4 * p) * h

theorem braiding_braiding_highest (r : ℕ) (hs : qFact (s ^ 2) (m + n + 1) ≠ 0)
    (v : Simple k m ⊗[k] Simple k n) (hE : tensorOp s m n (gen .E) v = 0)
    (hv : v ∈ Submodule.span k ((tensorBasis m n) '' {p | (m : ℤ) - 2 * (p.1 : ℕ) +
      ((n : ℤ) - 2 * (p.2 : ℕ)) = r})) :
    braiding s n m (braiding s m n v) =
      (twistScalar s r / (twistScalar s m * twistScalar s n)) • v := by
  have hvw : v ∈ wtSpace m n r := by
    refine Submodule.span_le.2 ?_ hv
    rintro _ ⟨p, hp, rfl⟩
    exact basis_mem_wtSpace m n p hp
  have hs' : qFact (s ^ 2) (n + m + 1) ≠ 0 := by rwa [add_comm n m]
  by_cases hex : ∃ p : ℕ, m + n = r + 2 * p
  swap
  · have : v = 0 := eq_zero_of_coord fun i j => hvw i j (fun h => hex ⟨i + j, by omega⟩)
    simp [this]
  obtain ⟨p, hp⟩ := hex
  have hpz : (m : ℤ) + n - 2 * p = r := by omega
  have hpz' : (n : ℤ) + m - 2 * p = r := by omega
  have hwE : tensorOp s n m (gen .E) (braiding s m n v) = 0 := by
    rw [← braiding_comm s m n hs, hE, map_zero]
  have huE : tensorOp s m n (gen .E) (braiding s n m (braiding s m n v)) = 0 := by
    rw [← braiding_comm s n m hs', hwE, map_zero]
  have hww := braiding_mem_wtSpace s m n hvw
  have huw := braiding_mem_wtSpace s n m hww
  by_cases hx0 : coord m n 0 p v = 0
  · have : v = 0 := eq_zero_of_highest s m n hs hpz hvw hE hx0
    simp [this]
  by_cases hy0 : coord n m 0 p (braiding s m n v) = 0
  · have hw0 := eq_zero_of_highest s n m hs' hpz' hww hwE hy0
    have : v = 0 := (braiding_bijective s m n).1 (by rw [hw0, map_zero])
    exact absurd (by simp [this]) hx0
  have R1 := coord_relation s m n hs hE hwE p
  have R2 := coord_relation s n m hs' hwE huE p
  have c1 := coord_braiding_corner s m n p v
  have c2 := coord_braiding_corner s n m p (braiding s m n v)
  apply (tensorBasis m n).repr.injective
  ext ⟨i, j⟩
  rw [map_smul, Finsupp.smul_apply, ← coord_fin, ← coord_fin, smul_eq_mul]
  dsimp only
  by_cases hij : (i : ℕ) + j = p
  · have hj : (j : ℕ) = p - i := by omega
    rw [hj]
    have e1 := R1 i (by omega)
    have e2 := R2 (p - i) (by omega)
    rw [show p - (p - i) = i by omega, c2] at e2
    rw [c1] at e1
    have hr := twist_ratio s m n hp (i := i) (by omega)
    have hQ : ((s ^ (2 * (i : ℤ) * ((m : ℤ) + n - 2 * p + 2)) : kˣ) : k) *
        ((s ^ (2 * ((p - i : ℕ) : ℤ) * ((n : ℤ) + m - 2 * p + 2)) : kˣ) : k) *
        coord m n 0 p v * coord n m 0 p (braiding s m n v) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)) hx0) hy0
    refine mul_left_cancel₀ hQ ?_
    linear_combination (-(diagCoeff s n m 0 p * coord n m 0 p (braiding s m n v))) * e1 -
      ((s ^ (2 * (i : ℤ) * ((m : ℤ) + n - 2 * p + 2)) : kˣ) : k) * coord m n 0 p v * e2 -
      coord m n 0 p v * coord n m 0 p (braiding s m n v) * coord m n i (p - i) v * hr
  · rw [huw _ _ (by omega), hvw _ _ (by omega), mul_zero]

theorem braiding_braiding_highest_generic (m n r : ℕ)
    (v : Simple (RatFunc ℚ) m ⊗[RatFunc ℚ] Simple (RatFunc ℚ) n)
    (hE : tensorOp genericUnit m n (gen .E) v = 0)
    (hv : v ∈ Submodule.span (RatFunc ℚ) ((tensorBasis m n) '' {p | (m : ℤ) - 2 * (p.1 : ℕ) +
      ((n : ℤ) - 2 * (p.2 : ℕ)) = r})) :
    braiding genericUnit n m (braiding genericUnit m n v) =
      (twistScalar genericUnit r / (twistScalar genericUnit m * twistScalar genericUnit n)) • v :=
  braiding_braiding_highest genericUnit m n r (qFact_genericSq_ne_zero _) v hE hv

end UqSl2
