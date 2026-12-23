/-
Lifts of the sewing parameter by functions times one field, with their bounds.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Duality
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.Kernels
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Germ.LiftExistence
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.NodalSeries
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.Curves

/-!
# Lifts by functions times one field

Let `v` be the expansions of a field, without zero or pole at the two branches, and `g`, `F`
functions with one principal part and with jets at the branches.  Combinations of them times `v`
are fields with one pole, so every tuple without pole or constant at the branches starts a lift
whose higher orders are functions times `v`; all constants depend only on those of the data.

## Main results

* `LaurentSeries.norm_coeff_mul_le`: coefficients of products.
* `FarTopology.ConformalBlocks.exists_fieldKernels`: the fields with one pole.
* `FarTopology.ConformalBlocks.exists_fieldLift`: the lifts.
-/

noncomputable section

open BordismB Finset
open scoped Manifold

namespace LaurentSeries

/-- The coefficients of a product grow at most geometrically. -/
theorem norm_coeff_mul_le {f g : LaurentSeries ℂ} {a b : ℕ} {A B R : ℝ} (hR : 1 ≤ R)
    (hf0 : ∀ j < -(a : ℤ), f.coeff j = 0) (hg0 : ∀ j < -(b : ℤ), g.coeff j = 0)
    (hf : ∀ j : ℤ, ‖f.coeff j‖ ≤ A * R ^ j.natAbs) (hg : ∀ j : ℤ, ‖g.coeff j‖ ≤ B * R ^ j.natAbs)
    (j : ℤ) :
    ‖(f * g).coeff j‖ ≤
      A * B * ((a + b + 1 : ℕ) : ℝ) * R ^ (2 * (a + b)) * (2 * R) ^ j.natAbs := by
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (hf 0)
  have hB : 0 ≤ B := by simpa using (norm_nonneg _).trans (hg 0)
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  rw [FarTopology.ConformalBlocks.coeff_mul_eq_sum hf0 hg0]
  refine (norm_sum_le_of_le (Icc (-(a : ℤ)) (j - -(b : ℤ)))
    (n := fun _ => A * B * R ^ (j.natAbs + 2 * (a + b))) fun i hi => ?_).trans ?_
  · rw [Finset.mem_Icc] at hi
    rw [norm_mul]
    refine (mul_le_mul (hf i) (hg (j - i)) (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm, ← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by omega)) (by positivity)
  · rw [sum_const, nsmul_eq_mul, Int.card_Icc, pow_add, mul_pow]
    calc ((j - -(b : ℤ) + 1 - -(a : ℤ)).toNat : ℝ) * (A * B * (R ^ j.natAbs * R ^ (2 * (a + b))))
        ≤ (((a + b + 1) * 2 ^ j.natAbs : ℕ) : ℝ) *
            (A * B * (R ^ j.natAbs * R ^ (2 * (a + b)))) := by
          refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity)
          have h2 : j.natAbs < 2 ^ j.natAbs := Nat.lt_two_pow_self
          calc (j - -(b : ℤ) + 1 - -(a : ℤ)).toNat ≤ (a + b + 1) + j.natAbs := by omega
            _ ≤ (a + b + 1) * (j.natAbs + 1) := by nlinarith [Nat.zero_le ((a + b) * j.natAbs)]
            _ ≤ (a + b + 1) * 2 ^ j.natAbs := Nat.mul_le_mul_left _ h2
      _ = _ := by push_cast; ring

end LaurentSeries

namespace FarTopology.ConformalBlocks

/-- The function `f` is `ξ ^ d` at the branch `β` and zero at the other, both up to degree `1`, has
poles of order at most `n` at the other points and is at most `B` off the discs of radius `ρ`. -/
structure HasExactPart {S : MarkedSurface} {m : ℕ} (c : PointedCurve S m) (p q : S.points)
    (d : ℤ) (β : Bool) (n : ℕ) (ρ B : ℝ) (f : markedFunctions c.insertion) : Prop where
  /-- At the branches the function is `ξ ^ d` at `β` up to degree `1`. -/
  exact_part : ∀ b', ∀ j ≤ (1 : ℤ),
    (expansionHom c.insertion f (Sum.inl (cond b' q p))).coeff j =
      if b' = β ∧ j = d then 1 else 0
  /-- The poles elsewhere are of bounded order. -/
  poles : ∀ i, i ≠ Sum.inl p → i ≠ Sum.inl q → ∀ j < -(n : ℤ),
    (expansionHom c.insertion f i).coeff j = 0
  /-- The values off the discs are bounded. -/
  bound : ∀ y ∈ discExterior c.insertion ρ, ‖f.1 y‖ ≤ B

/-- The series `v` and `w` are a field without zero or pole at the branches and its inverse there,
with poles of order at most `n` and growth `M`, `R`. -/
structure IsUnitField {S : MarkedSurface} {m : ℕ} (p q : S.points) (n : ℕ) (M R : ℝ)
    (v : PointIndex S m → LaurentSeries ℂ) (w : Bool → LaurentSeries ℂ) : Prop where
  /-- The poles of the field are of bounded order. -/
  poles : ∀ i, ∀ j < -(n : ℤ), (v i).coeff j = 0
  /-- The field has no pole at the branches. -/
  regular : ∀ b, ∀ j < (0 : ℤ), (v (Sum.inl (cond b q p))).coeff j = 0
  /-- The inverse has no pole. -/
  inverse_regular : ∀ b, ∀ j < (0 : ℤ), (w b).coeff j = 0
  /-- The inverse. -/
  inverse : ∀ b, w b * v (Sum.inl (cond b q p)) = 1
  /-- The growth of the field. -/
  growth : ∀ i (j : ℤ), ‖(v i).coeff j‖ ≤ M * R ^ j.natAbs
  /-- The growth of the inverse. -/
  inverse_growth : ∀ b (j : ℕ), ‖(w b).coeff (j : ℤ)‖ ≤ M * R ^ j

/-- The functions `E` times the field `v` are fields with one pole at the branches. -/
structure IsFieldKernels {S : MarkedSurface} {m : ℕ} (c : PointedCurve S m) (p q : S.points)
    (v : PointIndex S m → LaurentSeries ℂ) (ρ : ℝ) (n : ℕ) (M R : ℝ)
    (E : Bool → ℕ → markedFunctions c.insertion) : Prop where
  /-- At the branches the field is `ξ ^ (1 - N) d/dξ` up to degree `1`. -/
  exact_part : ∀ b' b (N : ℕ), ∀ j ≤ (1 : ℤ),
    ((expansionHom c.insertion (E b N) * v) (Sum.inl (cond b' q p))).coeff j =
      if b' = b ∧ j = 1 - (N : ℤ) then 1 else 0
  /-- The poles elsewhere are of bounded order. -/
  poles : ∀ b N i, i ≠ Sum.inl p → i ≠ Sum.inl q → ∀ j < -(n : ℤ),
    ((expansionHom c.insertion (E b N) * v) i).coeff j = 0
  /-- The coefficients grow at most geometrically. -/
  growth : ∀ b N i (j : ℤ),
    ‖((expansionHom c.insertion (E b N) * v) i).coeff j‖ ≤ M * R ^ (N + j.natAbs)
  /-- The functions grow at most geometrically off the discs. -/
  bound : ∀ b N, ∀ y ∈ discExterior c.insertion ρ, ‖(E b N).1 y‖ ≤ M * R ^ N

/-- **Fields with one pole**, with constants depending only on those of the functions and of the
field. -/
theorem exists_fieldKernels (n : ℕ) {M R : ℝ} (hM : 0 ≤ M) (hR : 1 ≤ R) :
    ∃ (n' : ℕ) (M' R' : ℝ), 0 ≤ M' ∧ 1 ≤ R' ∧ ∀ {S : MarkedSurface} {m : ℕ}
      (c : PointedCurve S m) {p q : S.points} {ρ : ℝ} (g F : Bool → ℕ → markedFunctions c.insertion)
      {v : PointIndex S m → LaurentSeries ℂ} {w : Bool → LaurentSeries ℂ},
      IsDiscRadius c.insertion ρ → R⁻¹ ≤ ρ → ρ ≤ R → IsUnitField p q n M R v w →
      (∀ b (k : ℕ), 1 ≤ k → HasExactPart c p q (-(k : ℤ)) b n ρ (M * R ^ k) (g b k)) →
      (∀ b (d : ℕ), d ≤ 1 → HasExactPart c p q (d : ℤ) b n ρ M (F b d)) →
      ∃ E, IsFieldKernels c p q v ρ n' M' R' E ∧ ∀ L : markedFunctions c.insertion →ₗ[ℂ] ℂ,
        (∀ b (k : ℕ), 1 ≤ k → L (g b k) = 0) → (∀ b (d : ℕ), d ≤ 1 → L (F b d) = 0) →
          ∀ b N, L (E b N) = 0 := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  refine ⟨2 * n, M * M + M * M * M * ((n + n + 1 : ℕ) : ℝ) * R ^ (2 * (n + n)), 4 * R ^ 3,
    by positivity, by linarith [one_le_pow₀ (n := 3) hR], ?_⟩
  intro S m c p q ρ g F v w hρ hρ1 hρ2 hv hg hF
  let P := c.insertion
  have hcE : ∀ (f : markedFunctions P) i (j : ℤ),
      expansionCoeff P i j f = (expansionHom P f i).coeff j := fun _ _ _ => rfl
  obtain ⟨E, hE, hEb⟩ := exists_kernels_mul
    (fun b j => expansionCoeff P (Sum.inl (cond b q p)) j) g F w
    (fun b' b k hk j hj => (hg b k hk).exact_part b' j hj)
    (fun b' b d hd j hj => (hF b d hd).exact_part b' j hj) hv.inverse_regular hR hv.inverse_growth
  have hy : ∀ b N, ∀ y ∈ discExterior P ρ, ‖(E b N).1 y‖ ≤ M * M * (2 * R) ^ N :=
    fun b N y hy => hEb ((LinearMap.proj y).comp (markedFunctions P).subtype) M
      (fun b k hk => (hg b k hk).bound y hy) (fun b d hd => (hF b d hd).bound y hy) b N
  have hR2 : 2 * R ≤ 4 * R ^ 3 := by
    nlinarith [le_self_pow₀ hR (show 3 ≠ 0 by norm_num)]
  have hpow : ∀ j : ℤ, ρ ^ (-j) ≤ R ^ j.natAbs := fun j => by
    rcases Int.natAbs_eq j with h | h
    · rw [h, zpow_neg, zpow_natCast, Int.natAbs_natCast, ← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.2 hρ.pos.le) (inv_le_of_inv_le₀ hR0 hρ1) _
    · rw [h, neg_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast]
      exact pow_le_pow_left₀ hρ.pos.le hρ2 _
  have hcoef : ∀ b N i (j : ℤ),
      ‖(expansionHom P (E b N) i).coeff j‖ ≤ M * M * (2 * R) ^ N * R ^ j.natAbs := fun b N i j =>
    (norm_coeff_expansionHom_le hρ (hy b N) le_rfl (by linarith [hρ.pos]) i j).trans
      (mul_le_mul_of_nonneg_left (hpow j) (by positivity))
  have hp0 : ∀ b N i, i ≠ Sum.inl p → i ≠ Sum.inl q → ∀ j < -(n : ℤ),
      (expansionHom P (E b N) i).coeff j = 0 := fun b N i hip hiq j hj => by
    have h := hEb (expansionCoeff P i j) 0
      (fun b k hk => le_of_eq (by rw [hcE, (hg b k hk).poles i hip hiq j hj, norm_zero, zero_mul]))
      (fun b d hd => le_of_eq (by rw [hcE, (hF b d hd).poles i hip hiq j hj, norm_zero])) b N
    rw [zero_mul, zero_mul, norm_le_zero_iff, hcE] at h
    exact h
  refine ⟨E, ⟨fun b' b N j hj => ?_, fun b N i hip hiq j hj => ?_, fun b N i j => ?_,
    fun b N y h => (hy b N y h).trans (mul_le_mul (le_add_of_nonneg_right (by positivity))
      (pow_le_pow_left₀ (by positivity) hR2 N) (by positivity) (by positivity))⟩, fun L hg0 hF0 b N =>
    norm_le_zero_iff.1 ((hEb L 0 (fun b k hk => by rw [hg0 b k hk, norm_zero, zero_mul])
      (fun b d hd => by rw [hF0 b d hd, norm_zero]) b N).trans_eq (by ring))⟩
  · rw [Pi.mul_apply, LaurentSeries.coeff_mul_eq_ite_of_inverse (hv.regular b') (hv.inverse b')
      (N := (N : ℤ)) (a := if b' = b then 1 else 0) (fun j hj => ?_) hj]
    · rw [ite_and]
      split_ifs <;> rfl
    · have h := hE b' b N j hj
      rcases eq_or_ne b' b with rfl | hb
      · exact (hcE _ _ _).symm.trans h
      · rw [if_neg hb, zero_mul] at h ⊢
        exact (hcE _ _ _).symm.trans h
  · exact LaurentSeries.coeff_mul_eq_zero_of_lt (hp0 b N i hip hiq) (hv.poles i) (by omega)
  · have hbelow : ∀ j < -((n + N : ℕ) : ℤ), (expansionHom P (E b N) i).coeff j = 0 := by
      intro j hj
      by_cases hi : i = Sum.inl p ∨ i = Sum.inl q
      · have h := fun b' => hE b' b N j (by omega)
        rcases hi with rfl | rfl
        · have h := h false
          rw [hv.inverse_regular b (j - 1 + N) (by omega), mul_zero] at h
          exact (hcE _ _ _).symm.trans h
        · have h := h true
          rw [hv.inverse_regular b (j - 1 + N) (by omega), mul_zero] at h
          exact (hcE _ _ _).symm.trans h
      · rw [not_or] at hi
        exact hp0 b N i hi.1 hi.2 j (by omega)
    rw [Pi.mul_apply]
    refine (LaurentSeries.norm_coeff_mul_le hR hbelow (hv.poles i) (hcoef b N i) (hv.growth i)
      j).trans ?_
    have hN : ((n + N + n + 1 : ℕ) : ℝ) ≤ ((n + n + 1 : ℕ) : ℝ) * 2 ^ N := by
      have h2 : N < 2 ^ N := Nat.lt_two_pow_self
      have h3 : n + N + n + 1 ≤ (n + n + 1) * 2 ^ N := by
        calc n + N + n + 1 ≤ (n + n + 1) * (N + 1) := by nlinarith
          _ ≤ _ := Nat.mul_le_mul_left _ h2
      exact_mod_cast h3
    have hj : (2 * R) ^ j.natAbs ≤ (4 * R ^ 3) ^ j.natAbs := pow_le_pow_left₀ (by positivity) hR2 _
    calc M * M * (2 * R) ^ N * M * ((n + N + n + 1 : ℕ) : ℝ) * R ^ (2 * (n + N + n)) *
          (2 * R) ^ j.natAbs
        ≤ M * M * (2 * R) ^ N * M * (((n + n + 1 : ℕ) : ℝ) * 2 ^ N) * R ^ (2 * (n + N + n)) *
          (4 * R ^ 3) ^ j.natAbs := by gcongr
      _ = M * M * M * ((n + n + 1 : ℕ) : ℝ) * R ^ (2 * (n + n)) *
          (4 * R ^ 3) ^ (N + j.natAbs) := by
          rw [show 2 * (n + N + n) = 2 * (n + n) + 2 * N by ring, pow_add R, pow_mul R 2 N,
            pow_add (4 * R ^ 3) N, show 4 * R ^ 3 = 2 * R * 2 * R ^ 2 by ring]
          simp only [mul_pow]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
          (by positivity)

/-- **Lifts by functions times one field.**  From fields with one pole every tuple without pole or
constant at the branches starts a lift, whose higher orders are functions times the field. -/
theorem exists_fieldLift (n : ℕ) {M R : ℝ} (hM : 0 ≤ M) (hR : 1 ≤ R) :
    ∃ R', 1 ≤ R' ∧ ∀ {S : MarkedSurface} {m : ℕ} (c : PointedCurve S m) {p q : S.points} {ρ : ℝ}
      {v : PointIndex S m → LaurentSeries ℂ} {E : Bool → ℕ → markedFunctions c.insertion}
      (ℓ₀ : PointIndex S m → LaurentSeries ℂ),
      IsFieldKernels c p q v ρ n M R E →
      (∀ b, ∀ j < (1 : ℤ), (ℓ₀ (Sum.inl (cond b q p))).coeff j = 0) →
      (∀ i, i ≠ Sum.inl p → i ≠ Sum.inl q → ∀ j < -(n : ℤ), (ℓ₀ i).coeff j = 0) →
      (∀ i (j : ℤ), ‖(ℓ₀ i).coeff j‖ ≤ M * R ^ j.natAbs) →
      ∃ f : ℕ → markedFunctions c.insertion,
        IsSewingLift p q ((ℓ₀ (Sum.inl p)).coeff 1 + (ℓ₀ (Sum.inl q)).coeff 1)
          (fun k => if k = 0 then ℓ₀ else expansionHom c.insertion (f k) * v) n M R' ∧
        (∀ k, ∀ y ∈ discExterior c.insertion ρ, ‖(f k).1 y‖ ≤ M * R' ^ k) ∧
        ∀ L : markedFunctions c.insertion →ₗ[ℂ] ℂ, (∀ b N, L (E b N) = 0) →
          ∀ k, L (f k) = 0 := by
  obtain ⟨R', hR', -, h⟩ := exists_isSewingLift_of_kernels n hM hR
  refine ⟨R', hR', ?_⟩
  intro S m c p q ρ v E ℓ₀ hE hℓ hpole hgrow
  let T : markedFunctions c.insertion × ℂ →ₗ[ℂ] PointIndex S m → LaurentSeries ℂ :=
    { toFun := fun f => expansionHom c.insertion f.1 * v + f.2 • ℓ₀
      map_add' := fun f f' => by
        rw [Prod.fst_add, Prod.snd_add, map_add, add_mul]
        funext i
        ext j
        simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, HahnSeries.coeff_add,
          HahnSeries.coeff_smul, smul_eq_mul, add_mul]
        ring
      map_smul' := fun a f => by
        funext i
        ext j
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, Pi.add_apply,
          Pi.smul_apply, Pi.mul_apply, Connection.series_smul_mul, HahnSeries.coeff_add,
          HahnSeries.coeff_smul, smul_eq_mul]
        ring }
  have hzero : (0 : ℂ) • ℓ₀ = 0 := by
    funext i
    ext j
    simp only [Pi.smul_apply, HahnSeries.coeff_smul, smul_eq_mul, zero_mul, Pi.zero_apply,
      HahnSeries.coeff_zero]
  have hT0 : T (0, 1) = ℓ₀ := by simp [T]
  have hTE : ∀ b N, T (E b N, 0) = expansionHom c.insertion (E b N) * v := fun b N => by simp [T, hzero]
  obtain ⟨u, hu0, hlift, hspan, hbd⟩ := h T (fun b N => (E b N, 0)) (0, 1)
    (fun b' b N _ j hj => by rw [hTE]; exact hE.exact_part b' b N j hj)
    (fun b => by rw [hT0]; exact hℓ b)
    (fun b N i _ hp hq => by rw [hTE]; exact hE.poles b N i hp hq)
    (by rw [hT0]; exact hpole) (by rw [hT0]; exact hgrow)
    (fun b N i j _ => by rw [hTE]; exact hE.growth b N i j)
  have hk : ∀ k, T (u k) = if k = 0 then ℓ₀ else expansionHom c.insertion (u k).1 * v := fun k => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [hu0, hT0, if_pos rfl]
    · have hsnd : (u k).2 = 0 := by
        refine (Submodule.span_le (p := LinearMap.ker (LinearMap.snd ℂ
          (markedFunctions c.insertion) ℂ))).2 ?_ (hspan k hk)
        rintro _ (⟨N, -, rfl⟩ | ⟨N, -, rfl⟩) <;> simp
      simp [T, hsnd, hzero, if_neg hk.ne']
  refine ⟨fun k => (u k).1, ?_, fun k y hy => ?_, fun L hL k => norm_le_zero_iff.1
    ((hbd (L.comp (LinearMap.fst ℂ _ ℂ)) 0 (by simp) (fun b N _ => by simp [hL]) k).trans_eq
      (zero_mul _))⟩
  · rw [hT0, funext hk] at hlift
    exact hlift
  · exact hbd ((LinearMap.proj y).comp ((markedFunctions c.insertion).subtype.comp
      (LinearMap.fst ℂ _ ℂ))) M (by simpa using hM) (fun b N _ => hE.bound b N y hy) k

end FarTopology.ConformalBlocks

end
