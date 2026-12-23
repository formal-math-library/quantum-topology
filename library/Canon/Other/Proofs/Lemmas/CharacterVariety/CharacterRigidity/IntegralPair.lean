import Canon.Other.Proofs.Lemmas.CharacterVariety.HandlebodyDensity.Pair
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.RingTheory.Int.Basic

/-!
# Free groups in `SL(2, ℤ)`

Two matrices of `SL(2, ℤ)` whose commutator has trace `2` commute: otherwise they fix one rational
line, and are then `±` unipotent. A free group on a countable set has a faithful representation in
`SL(2, ℤ)`, by parabolic elements with distinct integer cusps. In a free group the elements
commuting with an element that some homomorphism sends to a central generator of the Heisenberg
group are its powers.

## Main results

* `Canon.CharacterVariety.CharacterRigidity.commute_of_sTr_commutator`
* `Canon.CharacterVariety.CharacterRigidity.exists_injective_freeGroup`
* `Canon.CharacterVariety.CharacterRigidity.commutator_centralizer`
-/

open Matrix Canon.CharacterVariety.HandlebodyDensity
open scoped MatrixGroups commutatorElement

namespace Canon.CharacterVariety.CharacterRigidity

/-- Upper triangular matrices of `SL(2, ℤ)` commute. -/
private lemma commute_of_triangular {M N : SL(2, ℤ)} (hM : M.1 1 0 = 0) (hN : N.1 1 0 = 0) :
    Commute M N := by
  have key : ∀ A : SL(2, ℤ), A.1 1 0 = 0 → A.1 0 0 = A.1 1 1 := fun A hA => by
    have h := det_eq A
    rw [hA, mul_zero, sub_zero] at h
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hM, hN]
  · ring
  · rw [key M hM, key N hN]; ring
  · ring

/-- Two matrices of `SL(2, ℤ)` whose commutator has trace `2` commute. -/
theorem commute_of_sTr_commutator {M N : SL(2, ℤ)} (h : sTr ⁅M, N⁆ = 2) : Commute M N := by
  by_contra hne
  set a := (M * N).1 0 0 - (N * M).1 0 0 with ha
  set b := (M * N).1 0 1 - (N * M).1 0 1 with hb
  set c := (M * N).1 1 0 - (N * M).1 1 0 with hc
  rw [commutatorElement_def, sTr_eq] at h
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two] at h ha hb hc
  have hdM := det_eq M
  have hdN := det_eq N
  -- the commutator of the matrices is nilpotent, and orthogonal to both
  have hnil : a * a + b * c = 0 := by
    rw [ha, hb, hc]
    linear_combination h - 2 * (N.1 0 0 * N.1 1 1 - N.1 0 1 * N.1 1 0) * hdM - 2 * hdN
  have horth : ∀ A : SL(2, ℤ), A = M ∨ A = N →
      a * (A.1 0 0 - A.1 1 1) + b * A.1 1 0 + c * A.1 0 1 = 0 := by
    rintro A (rfl | rfl) <;> rw [ha, hb, hc] <;> ring
  have hne0 : ¬ (a = 0 ∧ b = 0 ∧ c = 0) := fun ⟨h1, h2, h3⟩ => hne (by
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination h1 - ha
    · linear_combination h2 - hb
    · linear_combination h3 - hc
    · linear_combination ha - h1)
  -- so both fix one line
  obtain ⟨p, q, hpq, hfix⟩ : ∃ p q : ℤ, ¬ (p = 0 ∧ q = 0) ∧ ∀ A : SL(2, ℤ), A = M ∨ A = N →
      p * (A.1 1 0 * p + A.1 1 1 * q) - q * (A.1 0 0 * p + A.1 0 1 * q) = 0 := by
    by_cases hb0 : b = 0
    · have ha0 : a = 0 := mul_self_eq_zero.1 (by linear_combination hnil - c * hb0)
      refine ⟨0, 1, by simp, fun A hA => ?_⟩
      have h01 : A.1 0 1 = 0 := (mul_eq_zero.1 (show c * A.1 0 1 = 0 by
        linear_combination horth A hA - (A.1 0 0 - A.1 1 1) * ha0 - A.1 1 0 * hb0)).resolve_left
          fun hc0 => hne0 ⟨ha0, hb0, hc0⟩
      simp [h01]
    · exact ⟨-b, a, fun h => hb0 (by simpa using h.1), fun A hA => by
        linear_combination b * horth A hA - A.1 0 1 * hnil⟩
  obtain ⟨p', q', hg, hp, hq⟩ := Int.exists_gcd_one (m := p) (n := q)
    (Int.gcd_pos_iff.2 (by tauto))
  obtain ⟨x, y, hxy⟩ := Int.isCoprime_iff_gcd_eq_one.2 hg
  let g : SL(2, ℤ) := ⟨!![p', -y; q', x], by rw [Matrix.det_fin_two_of]; linear_combination hxy⟩
  have hgv : g.1 = !![p', -y; q', x] := rfl
  have htri : ∀ A : SL(2, ℤ), A = M ∨ A = N → (g⁻¹ * A * g).1 1 0 = 0 := fun A hA => by
    have h0 := hfix A hA
    have hd : (Int.gcd p q : ℤ) ≠ 0 := by
      simpa [Int.gcd_eq_zero_iff] using hpq
    generalize (Int.gcd p q : ℤ) = G at hd hp hq
    subst hp hq
    have h1 : G * G *
        (p' * (A.1 1 0 * p' + A.1 1 1 * q') - q' * (A.1 0 0 * p' + A.1 0 1 * q')) = 0 := by
      linear_combination h0
    have h2 := (mul_eq_zero.1 h1).resolve_left (mul_ne_zero hd hd)
    simp only [mul_entry, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, hgv]
    simp
    linear_combination h2
  have hcomm := commute_of_triangular (htri M (.inl rfl)) (htri N (.inr rfl))
  refine hne ?_
  have e : ∀ A : SL(2, ℤ), MulAut.conj g (g⁻¹ * A * g) = A := fun A => by
    simp [MulAut.conj_apply, mul_assoc]
  exact e M ▸ e N ▸ hcomm.map (MulAut.conj g).toMonoidHom

/-- The parabolic matrix fixing the cusp `a`. -/
private def cuspShear (a : ℤ) : SL(2, ℤ) :=
  ⟨!![1 - 5 * a, 5 * a ^ 2; -5, 1 + 5 * a], by rw [Matrix.det_fin_two_of]; ring⟩

/-- The nonzero vectors that the shear at the cusp `a` sends to, by the sign of the power. -/
private def cuspSet (a : ℤ) (e : Bool) : Set {v : ℤ × ℤ // v ≠ 0} :=
  {v | let s := v.1.1 - a * v.1.2
    bif e then (0 < s ∧ v.1.2 < -2 * s) ∨ (s < 0 ∧ -2 * s < v.1.2) ∨ (s = 0 ∧ v.1.2 ≠ 0)
    else (0 < s ∧ 2 * s < v.1.2) ∨ (s < 0 ∧ v.1.2 < 2 * s)}

/-- A free group on a countable type has a faithful representation in `SL(2, ℤ)`. -/
theorem exists_injective_freeGroup (ι : Type*) [Countable ι] :
    ∃ σ : FreeGroup ι →* SL(2, ℤ), Function.Injective σ := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat ι
  suffices h : ∃ σ : FreeGroup ℕ →* SL(2, ℤ), Function.Injective σ by
    obtain ⟨σ, hσ⟩ := h
    exact ⟨σ.comp (FreeGroup.map f), hσ.comp (FreeGroup.map_injective hf)⟩
  let act : MulAction SL(2, ℤ) {v : ℤ × ℤ // v ≠ 0} :=
    { smul := fun g v => ⟨(g.1 0 0 * v.1.1 + g.1 0 1 * v.1.2,
        g.1 1 0 * v.1.1 + g.1 1 1 * v.1.2), fun h => v.2 (by
          obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 h
          refine Prod.ext ?_ ?_ <;> simp
          · linear_combination g.1 1 1 * h1 - g.1 0 1 * h2 - v.1.1 * det_eq g
          · linear_combination g.1 0 0 * h2 - g.1 1 0 * h1 - v.1.2 * det_eq g)⟩
      mul_smul := fun g h v => Subtype.ext (Prod.ext
        (show (g * h).1 0 0 * v.1.1 + (g * h).1 0 1 * v.1.2 = _ by
          simp only [mul_entry]; show _ = g.1 0 0 * (_ + _) + g.1 0 1 * (_ + _); ring)
        (show (g * h).1 1 0 * v.1.1 + (g * h).1 1 1 * v.1.2 = _ by
          simp only [mul_entry]; show _ = g.1 1 0 * (_ + _) + g.1 1 1 * (_ + _); ring))
      one_smul := fun v => Subtype.ext (Prod.ext
        (show (1 : SL(2, ℤ)).1 0 0 * v.1.1 + (1 : SL(2, ℤ)).1 0 1 * v.1.2 = _ by simp)
        (show (1 : SL(2, ℤ)).1 1 0 * v.1.1 + (1 : SL(2, ℤ)).1 1 1 * v.1.2 = _ by simp)) }
  have hact : ∀ (g : SL(2, ℤ)) (v : {v : ℤ × ℤ // v ≠ 0}), (g • v).1 =
      (g.1 0 0 * v.1.1 + g.1 0 1 * v.1.2, g.1 1 0 * v.1.1 + g.1 1 1 * v.1.2) := fun _ _ => rfl
  have hsh : ∀ a : ℤ, (cuspShear a).1 = !![1 - 5 * a, 5 * a ^ 2; -5, 1 + 5 * a] := fun _ => rfl
  have hs : ∀ (a : ℤ) (v : {v : ℤ × ℤ // v ≠ 0}),
      (cuspShear a • v).1.1 - a * (cuspShear a • v).1.2 = v.1.1 - a * v.1.2 ∧
      (cuspShear a • v).1.2 = v.1.2 - 5 * (v.1.1 - a * v.1.2) ∧
      ((cuspShear a)⁻¹ • v).1.1 - a * ((cuspShear a)⁻¹ • v).1.2 = v.1.1 - a * v.1.2 ∧
      ((cuspShear a)⁻¹ • v).1.2 = v.1.2 + 5 * (v.1.1 - a * v.1.2) := fun a v => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [hact, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, hsh] <;> ring
  have hdisj : ∀ (a b : ℤ) (e e' : Bool), a ≠ b ∨ e ≠ e' →
      Disjoint (cuspSet a e) (cuspSet b e') := fun a b e e' hne => Set.disjoint_left.2
    fun v hv hv' => by
    rcases eq_or_ne a b with rfl | hab
    · cases e <;> cases e' <;> simp_all [cuspSet] <;> omega
    · have h1 : 2 * |v.1.1 - a * v.1.2| < |v.1.2| := by
        cases e <;> simp [cuspSet] at hv <;>
          rcases le_or_gt 0 (v.1.1 - a * v.1.2) with h | h <;>
          rcases le_or_gt 0 v.1.2 with h' | h' <;>
          simp only [abs_of_nonneg, abs_of_neg, h, h'] <;> omega
      have h2 : 2 * |v.1.1 - b * v.1.2| < |v.1.2| := by
        cases e' <;> simp [cuspSet] at hv' <;>
          rcases le_or_gt 0 (v.1.1 - b * v.1.2) with h | h <;>
          rcases le_or_gt 0 v.1.2 with h' | h' <;>
          simp only [abs_of_nonneg, abs_of_neg, h, h'] <;> omega
      have h3 : |v.1.2| ≤ |b - a| * |v.1.2| :=
        le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs (sub_ne_zero.2 hab.symm))
      have h4 := abs_sub (v.1.1 - a * v.1.2) (v.1.1 - b * v.1.2)
      rw [show v.1.1 - a * v.1.2 - (v.1.1 - b * v.1.2) = (b - a) * v.1.2 by ring, abs_mul] at h4
      omega
  refine ⟨FreeGroup.lift fun n : ℕ => cuspShear n, FreeGroup.injective_lift_of_ping_pong
    (fun n : ℕ => cuspShear n) (fun n : ℕ => cuspSet n true) (fun n : ℕ => cuspSet n false)
    (fun n => ⟨⟨((n : ℤ), 1), by simp⟩, by simp [cuspSet]⟩)
    (fun m n h => hdisj _ _ _ _ (.inl (by exact_mod_cast h)))
    (fun m n h => hdisj _ _ _ _ (.inl (by exact_mod_cast h)))
    (fun m n => hdisj _ _ _ _ (.inr (by simp))) (fun n => ?_) fun n => ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨h1, h2, -⟩ := hs n v
    have h0 : ¬ (v.1.1 - n * v.1.2 = 0 ∧ v.1.2 = 0) := fun ⟨h, h'⟩ =>
      v.2 (Prod.ext (by rw [h', mul_zero, sub_zero] at h; exact h) h')
    simp only [cuspSet, Set.mem_compl_iff, Set.mem_ofPred_eq, cond_false, cond_true] at hv ⊢
    rw [h1, h2]
    generalize v.1.1 - n * v.1.2 = s at *
    generalize v.1.2 = t at *
    omega
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨-, -, h1, h2⟩ := hs n v
    have h0 : ¬ (v.1.1 - n * v.1.2 = 0 ∧ v.1.2 = 0) := fun ⟨h, h'⟩ =>
      v.2 (Prod.ext (by rw [h', mul_zero, sub_zero] at h; exact h) h')
    simp only [cuspSet, Set.mem_compl_iff, Set.mem_ofPred_eq, cond_false, cond_true] at hv ⊢
    simp only [Pi.inv_apply]
    rw [h1, h2]
    generalize v.1.1 - n * v.1.2 = s at *
    generalize v.1.2 = t at *
    omega

/-- The integral Heisenberg group. -/
@[ext]
private structure Heisenberg where
  x : ℤ
  y : ℤ
  z : ℤ

namespace Heisenberg

private instance : Mul Heisenberg := ⟨fun p q => ⟨p.x + q.x, p.y + q.y, p.z + q.z + p.x * q.y⟩⟩
private instance : One Heisenberg := ⟨⟨0, 0, 0⟩⟩
private instance : Inv Heisenberg := ⟨fun p => ⟨-p.x, -p.y, -p.z + p.x * p.y⟩⟩

@[simp] private lemma mul_x (p q : Heisenberg) : (p * q).x = p.x + q.x := rfl
@[simp] private lemma mul_y (p q : Heisenberg) : (p * q).y = p.y + q.y := rfl
@[simp] private lemma mul_z (p q : Heisenberg) : (p * q).z = p.z + q.z + p.x * q.y := rfl
@[simp] private lemma one_x : (1 : Heisenberg).x = 0 := rfl
@[simp] private lemma one_y : (1 : Heisenberg).y = 0 := rfl
@[simp] private lemma one_z : (1 : Heisenberg).z = 0 := rfl
@[simp] private lemma inv_x (p : Heisenberg) : p⁻¹.x = -p.x := rfl
@[simp] private lemma inv_y (p : Heisenberg) : p⁻¹.y = -p.y := rfl
@[simp] private lemma inv_z (p : Heisenberg) : p⁻¹.z = -p.z + p.x * p.y := rfl

private instance : Group Heisenberg where
  mul_assoc p q r := by ext <;> simp <;> ring
  one_mul p := by ext <;> simp
  mul_one p := by ext <;> simp
  inv_mul_cancel p := by ext <;> simp

end Heisenberg

variable {ι : Type*}

/-- In a free group, the elements commuting with a product `c` in which the commutator of two
generators occurs once, all other generators killed, are the powers of `c`, and `c` is conjugate
to none of its other powers. -/
theorem commutator_centralizer [Countable ι] [DecidableEq ι] {x y : ι} (hxy : x ≠ y)
    {c : FreeGroup ι} (hc : ∀ (H : Type) [Group H] (f : ι → H),
      (∀ z, z ≠ x → z ≠ y → f z = 1) → FreeGroup.lift f c = ⁅f x, f y⁆) :
    (∀ w, Commute w c → w ∈ Subgroup.zpowers c) ∧
      ∀ (w : FreeGroup ι) (k : ℤ), w * c * w⁻¹ = c ^ k → k = 1 := by
  classical
  let h : FreeGroup ι →* Heisenberg := FreeGroup.lift fun z =>
    if z = x then ⟨1, 0, 0⟩ else if z = y then ⟨0, 1, 0⟩ else 1
  have hhc : h c = ⟨0, 0, 1⟩ := by
    rw [hc Heisenberg _ (fun z h1 h2 => by simp [h1, h2])]
    simp only [if_pos, if_neg hxy.symm, commutatorElement_def]
    ext <;> simp
  have hpow : ∀ (n t : ℤ), (⟨0, 0, t⟩ : Heisenberg) ^ n = ⟨0, 0, n * t⟩ := fun n t => by
    induction n using Int.induction_on with
    | zero => ext <;> simp
    | succ n ih => rw [_root_.zpow_add, ih, zpow_one]; (ext <;> simp); ring
    | pred n ih => rw [_root_.zpow_sub, ih, zpow_one]; (ext <;> simp); ring
  constructor
  · intro w hw
    let K : Subgroup (FreeGroup ι) := Subgroup.closure {w, c}
    have hK : ∀ a b : K, a * b = b * a := by
      have : IsMulCommutative K := Subgroup.isMulCommutative_closure (by
        rintro a (rfl | rfl) b (rfl | rfl)
        exacts [rfl, hw.eq, hw.eq.symm, rfl])
      exact fun a b => this.is_comm.comm a b
    have : Subsingleton (IsFreeGroup.Generators K) := ⟨fun u v => by
      by_contra huv
      let S : SL(2, ℤ) := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
      let T : SL(2, ℤ) := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
      let f : K →* SL(2, ℤ) := IsFreeGroup.lift fun z => if z = u then S else T
      have hST : S * T = T * S := by
        have := congrArg f (hK (IsFreeGroup.of u) (IsFreeGroup.of v))
        simpa [f, map_mul, Ne.symm huv] using this
      have h00 : (S * T).1 0 0 = (T * S).1 0 0 := by rw [hST]
      rw [mul_entry, mul_entry] at h00
      simp [S, T] at h00⟩
    obtain ⟨d, hd⟩ : ∃ d : K, ∀ a : K, a ∈ Subgroup.zpowers d := by
      let b := IsFreeGroup.basis K
      refine ⟨if h : Nonempty (IsFreeGroup.Generators K) then IsFreeGroup.of h.some else 1,
        fun a => ?_⟩
      obtain ⟨a, rfl⟩ := b.repr.symm.surjective a
      induction a using FreeGroup.induction_on with
      | C1 => simp
      | of u =>
        have : IsFreeGroup.of u = b.repr.symm (FreeGroup.of u) := rfl
        rw [dif_pos ⟨u⟩, Subsingleton.elim (Nonempty.intro u).some u, this]
        exact Subgroup.mem_zpowers _
      | inv_of u hu => rw [map_inv]; exact inv_mem hu
      | mul a a' ha ha' => rw [map_mul]; exact mul_mem ha ha'
    obtain ⟨m, hm⟩ := hd ⟨c, Subgroup.subset_closure (by simp)⟩
    obtain ⟨l, hl⟩ := hd ⟨w, Subgroup.subset_closure (by simp)⟩
    have hm' : (d : FreeGroup ι) ^ m = c := by simpa using congrArg Subtype.val hm
    have hl' : (d : FreeGroup ι) ^ l = w := by simpa using congrArg Subtype.val hl
    -- the root lies over the centre, so it is `c` or its inverse
    have hm0 : m ≠ 0 := fun h0 => by
      rw [h0, zpow_zero] at hm'
      rw [← hm', map_one] at hhc
      simpa using congrArg Heisenberg.z hhc
    have hx : ∀ (p : Heisenberg) (n : ℤ), (p ^ n).x = n * p.x ∧ (p ^ n).y = n * p.y := fun p n => by
      induction n using Int.induction_on with
      | zero => simp
      | succ n ih =>
        rw [_root_.zpow_add, zpow_one, Heisenberg.mul_x, Heisenberg.mul_y, ih.1, ih.2]
        constructor <;> ring
      | pred n ih =>
        rw [_root_.zpow_sub, zpow_one, Heisenberg.mul_x, Heisenberg.mul_y, Heisenberg.inv_x,
          Heisenberg.inv_y, ih.1, ih.2]
        constructor <;> ring
    have hh : h d ^ m = ⟨0, 0, 1⟩ := by rw [← map_zpow, hm', hhc]
    obtain ⟨e1, e2⟩ := hx (h d) m
    rw [hh] at e1 e2
    have hd0 : h d = ⟨0, 0, (h d).z⟩ := by
      ext
      · exact (mul_eq_zero.1 e1.symm).resolve_left hm0
      · exact (mul_eq_zero.1 e2.symm).resolve_left hm0
      · rfl
    rw [hd0, hpow] at hh
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (congrArg Heisenberg.z hh) with rfl | rfl
    · exact ⟨l, by simp [← hm', ← hl']⟩
    · exact ⟨-l, by simp [← hm', ← hl']⟩
  · intro w k hk
    have h1 := congrArg h hk
    rw [map_zpow, map_mul, map_mul, hhc, hpow, map_inv] at h1
    have h2 : h w * (⟨0, 0, 1⟩ : Heisenberg) * (h w)⁻¹ = ⟨0, 0, 1⟩ := by
      (ext <;> simp); ring
    rw [h2] at h1
    simpa using (congrArg Heisenberg.z h1).symm

end Canon.CharacterVariety.CharacterRigidity
