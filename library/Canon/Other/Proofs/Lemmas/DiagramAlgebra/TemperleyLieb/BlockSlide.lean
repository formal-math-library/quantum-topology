import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.BlockCrossing
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.OmegaSlide

/-!
# A bundle slides over a twisted petal

The strands of a bundle carrying an idempotent slide one after the other over a petal with the
weights of a twist: the bundle carried round a leg of the petal gives the same as the bundle
spliced to a parallel of the petal, up to the twist of the colour of the bundle.

## Main definitions

* `Canon.StrandShift.SlidesAt`: vectors in which cups slide between two bundles round a hole.

## Main results

* `Canon.StrandShift.sum_twistWeight_blockRound_eq`: the slide of a bundle.
-/

noncomputable section

namespace Canon.StrandShift

variable {K : Type*} [Field K] {δ : K} {R : Type*} [Ring R] [Algebra K R] (S : StrandShift δ R)
  {V : Type*} [AddCommGroup V] [Module K V]

/-- Vectors for two bundles of `m` strands behind `q` strands and before `e`, for every `m`, in
which a cup in one bundle slides to a cap in the other. -/
structure SlidesAt (W : ℕ → R →ₗ[K] V) (q e : ℕ) : Prop where
  /-- A cup in the left bundle slides to a cap in the right one. -/
  left : ∀ c k x, k ≤ c → S.IsHom 0 (q + (c + 2) + c + e) x →
    W (c + 2) (S.sh (q + k) S.cup * x) = W c (S.sh (q + c + (c - k)) S.cap * x)
  /-- A cup in the right bundle slides to a cap in the left one. -/
  right : ∀ c k x, k ≤ c → S.IsHom 0 (q + (c + 2) + c + e) x →
    W (c + 2) (S.sh (q + (c + 2) + k) S.cup * x) = W c (S.sh (q + (c - k)) S.cap * x)

variable {S} {A : Kˣ} {W : ℕ → R →ₗ[K] V} {q e : ℕ}

/-- A crossing in the left bundle is a factor if the opposite cap kills. -/
theorem SlidesAt.map_crossing_mul (hW : S.SlidesAt W q e) {c k : ℕ} (h : k + 2 ≤ c) {y : R}
    (hy : S.IsHom 0 (q + c + c + e) y) (hcap : S.sh (q + c + (c - 2 - k)) S.cap * y = 0) :
    W c (S.crossing A (q + k) * y) = (A : K) • W c y := by
  obtain ⟨b, rfl⟩ : ∃ b, c = b + 2 := ⟨c - 2, by omega⟩
  have hz : S.IsHom 0 (q + (b + 2) + b + e) (S.sh (q + k) S.cap * y) := by
    have h' := ((isHom_cap S).sh (q + k)).stable (2 * b + 2 + e - k)
    rw [show q + k + 2 + (2 * b + 2 + e - k) = q + (b + 2) + (b + 2) + e by omega,
      show q + k + 0 + (2 * b + 2 + e - k) = q + (b + 2) + b + e by omega] at h'
    exact h'.mul hy
  have e₁ : S.sh (q + b + (b - k)) S.cap * S.sh (q + k) S.cap =
      S.sh (q + k) S.cap * S.sh (q + (b + 2) + (b + 2 - 2 - k)) S.cap := by
    rw [S.sh_cap_mul_sh S.cap (i := q + k) (j := b + (b - k) - k)
      (k := q + (b + 2) + (b + 2 - 2 - k)) (by omega),
      show q + k + (b + (b - k) - k) = q + b + (b - k) by omega]
  rw [crossing, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, map_mul, mul_assoc, map_add,
    map_smul, map_smul, hW.left b k _ (by omega) hz, ← mul_assoc, e₁, mul_assoc, hcap, mul_zero,
    map_zero, smul_zero, add_zero]

/-- A strand on its way back across a left bundle is a factor if the opposite caps kill. -/
theorem SlidesAt.map_strandBack_mul (hW : S.SlidesAt W q e) {c l : ℕ} (hl : l + 1 ≤ c) :
    ∀ {y : R}, S.IsHom 0 (q + c + c + e) y →
      (∀ k < l, S.sh (q + c + (c - 2 - k)) S.cap * y = 0) →
      W c (S.strandBack A q l * y) = (A : K) ^ l • W c y := by
  induction l with
  | zero => simp
  | succ l ih =>
    intro y hy hcap
    have hy' := (S.isHom_crossing A (k := q + l) (n := q + c + c + e) (by omega)).mul hy
    rw [strandBack_succ, mul_assoc, ih (by omega) hy' fun k hk => ?_,
      hW.map_crossing_mul (by omega) hy (hcap l (by omega)), smul_smul, pow_succ]
    rw [← mul_assoc, ← (S.isHom_crossing A (k := q + l) (n := q + l + 2) le_rfl).comm _
      (j := c + (c - 2 - k) - (l + 2)) (i := q + c + (c - 2 - k)) (by omega) (by omega), mul_assoc,
      hcap k (by omega),
      mul_zero]

variable (S) (hδ : δ = -qInt (A ^ 2) 2) {r : ℕ}
  (hq : ∀ d : ℕ, 0 < d → d < r → qInt (A ^ 2) d ≠ 0)
include hδ hq

/-- A bundle moved over nested cups with an idempotent leaves them behind. -/
theorem blockOver_mul_sh_projection_arcCup {m : ℕ} (hm : m < r) (p j : ℕ) :
    S.blockOver A p j m * S.sh (p + j) (S.projection (A ^ 2) m * S.arcCup m) =
      S.blockBack A⁻¹ (p + m) j m * S.sh p (S.projection (A ^ 2) m * S.arcCup m) := by
  have hc : S.blockBack A⁻¹ (p + m) j m * S.sh p (S.projection (A ^ 2) m) =
      S.sh p (S.projection (A ^ 2) m) * S.blockBack A⁻¹ (p + m) j m := by
    rw [← S.sh_blockBack A⁻¹ (add_zero (p + m))]
    exact (((isHom_projection (A ^ 2) S m).sh p).comm _ (j := 0) rfl rfl).symm
  rw [map_mul, map_mul, ← mul_assoc, (isTurn_projection hδ hq hm).blockOver_mul_sh hδ, mul_assoc,
    S.blockOver_mul_sh_arcCup hδ, ← mul_assoc, ← mul_assoc, hc]

/-- A bundle round a leg of the twisted petal is the bundle spliced to a parallel of it. -/
theorem sum_twistWeight_blockRound_eq {n : ℕ} (hr : n + 1 < r) :
    ∀ {J : ℕ}, J < r → ∀ {p e : ℕ} {W : ℕ → R →ₗ[K] V}, S.SlidesAt W (p + J) e →
      (∀ m k x y, W m (x * S.sh k (S.projection (A ^ 2) (n + 1)) * y) = 0) →
      ∀ {z : R}, S.IsHom 0 (p + J + e) z → S.sh p (S.projection (A ^ 2) J) * z = z →
        ∑ m ∈ Finset.range (n + 1), twistWeight A m • W m (S.blockBack A p J m *
            S.blockOver A p J m * (S.sh (p + J) (S.projection (A ^ 2) m * S.arcCup m) * z)) =
          ((-1) ^ J * ((A⁻¹ : Kˣ) : K) ^ (J ^ 2 + 2 * J)) •
            ∑ m ∈ Finset.range (n + 1), twistWeight A m • W (m + J)
              (S.sh (p + 2 * J) (S.projection (A ^ 2) m * S.arcCup m) *
                (S.sh p (S.arcCup J) * z))
  | 0, _, p, e, W, _, _, z, _, _ => by simp [blockOver]
  | j + 1, hJ, p, e, W, hW, hkill, z, hz, hP => by
    set P := S.projection (A ^ 2)
    set w : ℕ → R →ₗ[K] V := fun m => (W m).comp ((LinearMap.mulLeft K
      (S.blockBack A (p + 1) j m * S.blockBack A⁻¹ (p + 1 + m) j m)).comp
        ((LinearMap.mulRight K z).comp (S.sh p).toLinearMap))
    have hδ' : δ = -qInt (A⁻¹ ^ 2) 2 := by rwa [qInt_inv_sq_two]
    have hw : ∀ m x, w m x = W m (S.blockBack A (p + 1) j m * S.blockBack A⁻¹ (p + 1 + m) j m *
        (S.sh p x * z)) := fun m x => rfl
    have hcup : S.IsTurn 0 2 S.cup S.cap := by
      simpa using IsTurn.cup (S := S) (Nat.zero_le 0)
    have hcap : S.IsTurn 2 0 S.cap S.cup := by simpa using IsTurn.cap (S := S) (Nat.zero_le 0)
    have hfull : ∀ {c : ℕ} {x : R}, S.IsHom 1 (2 * c + 3) x →
        S.IsHom 0 (p + 1 + c + (c + 2) + (j + e)) (S.sh p x * z) := by
      intro c x hx
      have h := (hx.sh p).stable (j + e)
      rw [show p + 1 + (j + e) = p + (j + 1) + e by omega,
        show p + (2 * c + 3) + (j + e) = p + 1 + c + (c + 2) + (j + e) by omega] at h
      exact h.mul hz
    have hleft : ∀ c k x, k ≤ c → S.IsHom 1 (2 * c + 3) x →
        w (c + 2) (S.sh (1 + k) S.cup * x) = w c (S.sh (1 + c + (c - k)) S.cap * x) := by
      intro c k x hk hx
      have h₁ := hfull hx
      simp only [hw, map_mul, S.sh_sh (show p + (1 + k) = p + 1 + k by omega),
        S.sh_sh (show p + (1 + c + (c - k)) = p + 1 + c + (c - k) by omega), mul_assoc]
      generalize S.sh p x * z = u at h₁
      have e₁ : S.blockBack A⁻¹ (p + 1 + (c + 2)) j (c + 2) * S.sh (p + 1 + k) S.cup =
          S.sh (p + 1 + k) S.cup * S.blockBack A⁻¹ (p + 1 + c) j (c + 2) := by
        rw [← S.sh_blockBack A⁻¹ (add_zero (p + 1 + (c + 2))),
          ← S.sh_blockBack A⁻¹ (add_zero (p + 1 + c))]
        exact (((isHom_cup S).sh (p + 1 + k)).comm _ (j := c - k) (by omega) (by omega)).symm
      have e₂ := hcup.blockBack_mul_sh hδ (p + 1) j k (c - k)
      rw [show k + 2 + (c - k) = c + 2 by omega, show k + 0 + (c - k) = c by omega,
        show p + 1 + j + k = p + (j + 1) + k by omega] at e₂
      have e₃ : S.sh (p + (j + 1) + c + (c - k)) S.cap * S.blockBack A (p + 1) j c =
          S.blockBack A (p + 1) j c * S.sh (p + (j + 1) + c + (c - k)) S.cap :=
        ((S.isHom_blockBack A (k := p + 1) (m := j) (n := c) le_rfl).comm _ (j := c - k)
          (by omega) (by omega)).symm
      have e₄ := hcap.blockBack_mul_sh hδ' (p + 1 + c) j (c - k) k
      rw [show c - k + 0 + k = c by omega, show c - k + 2 + k = c + 2 by omega,
        show p + 1 + c + j + (c - k) = p + (j + 1) + c + (c - k) by omega] at e₄
      rw [← mul_assoc (S.blockBack A⁻¹ _ _ _), e₁, mul_assoc, ← mul_assoc _ (S.sh _ S.cup), e₂,
        mul_assoc, hW.left c k _ hk, ← mul_assoc, e₃, mul_assoc, ← mul_assoc (S.sh _ S.cap), ← e₄,
        mul_assoc]
      have h' := (S.isHom_blockBack A (k := p + 1) (m := j) (n := c)
        (N := p + (j + 1) + (c + 2) + c + e) (by omega)).mul
          ((S.isHom_blockBack A⁻¹ (k := p + 1 + c) (m := j) (n := c + 2) (by omega)).mul
            (show S.IsHom 0 (p + (j + 1) + (c + 2) + c + e) u from
              (show p + 1 + c + (c + 2) + (j + e) = p + (j + 1) + (c + 2) + c + e by omega) ▸ h₁))
      exact h'
    have hright : ∀ c k x, k ≤ c → S.IsHom 1 (2 * c + 3) x →
        w (c + 2) (S.sh (1 + (c + 2) + k) S.cup * x) = w c (S.sh (1 + (c - k)) S.cap * x) := by
      intro c k x hk hx
      have h₁ := hfull hx
      simp only [hw, map_mul,
        S.sh_sh (show p + (1 + (c + 2) + k) = p + 1 + (c + 2) + k by omega),
        S.sh_sh (show p + (1 + (c - k)) = p + 1 + (c - k) by omega), mul_assoc]
      generalize S.sh p x * z = u at h₁
      have e₁ := hcup.blockBack_mul_sh hδ' (p + 1 + (c + 2)) j k (c - k)
      rw [show k + 2 + (c - k) = c + 2 by omega, show k + 0 + (c - k) = c by omega,
        show p + 1 + (c + 2) + j + k = p + (j + 1) + (c + 2) + k by omega] at e₁
      have e₂ : S.blockBack A (p + 1) j (c + 2) * S.sh (p + (j + 1) + (c + 2) + k) S.cup =
          S.sh (p + (j + 1) + (c + 2) + k) S.cup * S.blockBack A (p + 1) j (c + 2) :=
        (S.isHom_blockBack A (k := p + 1) (m := j) (n := c + 2) le_rfl).comm _ (j := k)
          (by omega) (by omega)
      have e₃ := hcap.blockBack_mul_sh hδ (p + 1) j (c - k) k
      rw [show c - k + 0 + k = c by omega, show c - k + 2 + k = c + 2 by omega,
        show p + 1 + j + (c - k) = p + (j + 1) + (c - k) by omega] at e₃
      have e₄ : S.blockBack A⁻¹ (p + 1 + c) j c * S.sh (p + 1 + (c - k)) S.cap =
          S.sh (p + 1 + (c - k)) S.cap * S.blockBack A⁻¹ (p + 1 + (c + 2)) j c := by
        rw [← S.sh_blockBack A⁻¹ (add_zero (p + 1 + c)),
          ← S.sh_blockBack A⁻¹ (add_zero (p + 1 + (c + 2)))]
        exact (((isHom_cap S).sh (p + 1 + (c - k))).comm _ (j := k) (by omega) (by omega)).symm
      rw [← mul_assoc (S.blockBack A⁻¹ _ _ _), e₁, mul_assoc, ← mul_assoc _ (S.sh _ S.cup), e₂,
        mul_assoc, hW.right c k _ hk, ← mul_assoc, ← e₃, mul_assoc, ← mul_assoc (S.sh _ S.cap),
        ← e₄, mul_assoc]
      have h' := (S.isHom_blockBack A (k := p + 1) (m := j) (n := c + 2)
        (N := p + (j + 1) + (c + 2) + c + e) (by omega)).mul
          ((S.isHom_blockBack A⁻¹ (k := p + 1 + (c + 2)) (m := j) (n := c) (by omega)).mul
            (show S.IsHom 0 (p + (j + 1) + (c + 2) + c + e) u from
              (show p + 1 + c + (c + 2) + (j + e) = p + (j + 1) + (c + 2) + c + e by omega) ▸ h₁))
      exact h'
    have hslide := S.sum_twistWeight_round_eq hδ hq hleft hright hr
      (fun x => by rw [hw, map_mul (S.sh p), mul_assoc _ (S.sh p x), ← mul_assoc]; exact hkill _ _ _ _)
      (fun x => by
        rw [hw, map_mul (S.sh p), mul_assoc _ (S.sh p x), ← mul_assoc,
            ← sh_succ]; exact hkill _ _ _ _)
    -- the splice, and the rest of the bundle at its new place
    set W' : ℕ → R →ₗ[K] V := fun m =>
      (W (m + 1)).comp (LinearMap.mulLeft K (S.strandOver A (p + 1) j))
    have hW' : S.SlidesAt W' (p + 2 + j) (e + 1) := by
      have hc : ∀ {s : ℕ} (f : R), p + 2 + j ≤ s →
          S.strandOver A (p + 1) j * S.sh s f = S.sh s f * S.strandOver A (p + 1) j := fun f hs =>
        (S.isHom_strandOver A (m := p + 2 + j) (by omega)).comm f (Nat.add_sub_cancel' hs)
          (Nat.add_sub_cancel' hs)
      have hh : ∀ {c : ℕ} {x : R}, S.IsHom 0 (p + 2 + j + (c + 2) + c + (e + 1)) x →
          S.IsHom 0 (p + (j + 1) + (c + 1 + 2) + (c + 1) + e) (S.strandOver A (p + 1) j * x) := by
        intro c x hx
        rw [show p + 2 + j + (c + 2) + c + (e + 1) = p + (j + 1) + (c + 1 + 2) + (c + 1) + e by
          omega] at hx
        exact (S.isHom_strandOver A (by omega)).mul hx
      refine ⟨fun c k x hk hx => ?_, fun c k x hk hx => ?_⟩
      · simp only [W', LinearMap.comp_apply, LinearMap.mulLeft_apply]
        rw [← mul_assoc, hc _ (by omega), mul_assoc,
          show p + 2 + j + k = p + (j + 1) + (k + 1) by omega, show c + 2 + 1 = c + 1 + 2 from rfl,
          hW.left (c + 1) (k + 1) _ (by omega) (hh hx), ← mul_assoc, ← hc _ (by omega),
          mul_assoc, show p + (j + 1) + (c + 1) + (c + 1 - (k + 1)) = p + 2 + j + c + (c - k) by
            omega]
      · simp only [W', LinearMap.comp_apply, LinearMap.mulLeft_apply]
        rw [← mul_assoc, hc _ (by omega), mul_assoc,
          show p + 2 + j + (c + 2) + k = p + (j + 1) + (c + 1 + 2) + k by omega,
          show c + 2 + 1 = c + 1 + 2 from rfl, hW.right (c + 1) k _ (by omega) (hh hx),
          ← mul_assoc, ← hc _ (by omega), mul_assoc,
          show p + (j + 1) + (c + 1 - k) = p + 2 + j + (c - k) by omega]
    have hz' : S.IsHom 0 (p + 2 + j + (e + 1)) (S.sh p S.cup * z) := by
      have h := ((isHom_cup S).sh p).stable (j + 1 + e)
      rw [show p + 0 + (j + 1 + e) = p + (j + 1) + e by omega,
        show p + 2 + (j + 1 + e) = p + 2 + j + (e + 1) by omega] at h
      exact h.mul hz
    have hP' : S.sh (p + 2) (P j) * (S.sh p S.cup * z) = S.sh p S.cup * z := by
      rw [← mul_assoc, S.sh_mul_sh_cup _ (j := 0) rfl, add_zero, mul_assoc]
      conv_lhs => rw [← hP, ← mul_assoc (S.sh p (P j)), ← map_mul,
        S.projection_mul_projection' hδ hq hJ (Nat.le_succ j), hP]
    have hIH := sum_twistWeight_blockRound_eq (J := j) hr (by omega) hW'
      (fun m k x y => by
        simp only [W', LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc]
        exact hkill _ _ _ _) hz' hP'
    have hround : ∀ m ∈ Finset.range (n + 1), W m (S.blockBack A p (j + 1) m *
        S.blockOver A p (j + 1) m * (S.sh (p + (j + 1)) (P m * S.arcCup m) * z)) =
        w m (S.strandRound A m * (S.shift (P m) * S.shift (S.arcCup m))) := by
      intro m hm
      have hc : ∀ {B : Kˣ}, S.strandBack B p m * S.blockBack A⁻¹ (p + 1 + m) j m =
            S.blockBack A⁻¹ (p + 1 + m) j m * S.strandBack B p m ∧
          S.strandOver B p m * S.blockBack A⁻¹ (p + 1 + m) j m =
            S.blockBack A⁻¹ (p + 1 + m) j m * S.strandOver B p m := fun {B} => by
        rw [← S.sh_blockBack A⁻¹ (add_zero (p + 1 + m))]
        exact ⟨(S.isHom_strandBack B (m := p + 1 + m) (by omega)).comm _ (j := 0) rfl rfl,
          (S.isHom_strandOver B (m := p + 1 + m) (by omega)).comm _ (j := 0) rfl rfl⟩
      have hins := S.blockOver_mul_sh_projection_arcCup hδ hq (m := m)
        (by simp at hm; omega) (p + 1) j
      rw [show p + 1 + j = p + (j + 1) by omega] at hins
      rw [hw, strandRound, blockBack_succ, blockOver_succ', map_mul (S.sh p), ← map_mul S.shift,
        ← sh_succ, map_mul (S.sh p), S.sh_strandBack A (add_zero p),
        S.sh_strandOver A (add_zero p)]
      simp only [mul_assoc]
      rw [← mul_assoc (S.blockOver A (p + 1) j m), hins]
      simp only [← mul_assoc]
      rw [mul_assoc (S.blockBack A (p + 1) j m * S.strandBack A p m), hc.2, ← mul_assoc,
        mul_assoc (S.blockBack A (p + 1) j m) (S.strandBack A p m), hc.1, ← mul_assoc]
    have hsplice : ∀ m ∈ Finset.range (n + 1), w (m + 1) (S.cup * (P m * S.arcCup m)) =
        ((A⁻¹ : Kˣ) : K) ^ j • W' m (S.blockBack A (p + 2) j m * S.blockOver A (p + 2) j m *
          (S.sh (p + 2 + j) (P m * S.arcCup m) * (S.sh p S.cup * z))) := by
      intro m hm
      have hm' : m < r := by simp at hm; omega
      have hX : S.IsHom 0 (2 * m) (P m * S.arcCup m) := by
        have h := (isHom_projection (A ^ 2) S m).stable m
        rw [show m + m = 2 * m by omega] at h
        exact h.mul (S.isHom_arcCup m)
      have hc : S.strandOver A⁻¹ (p + 2 + m + m) j * S.sh (p + 2) (P m * S.arcCup m) =
          S.sh (p + 2) (P m * S.arcCup m) * S.strandOver A⁻¹ (p + 2) j := by
        rw [← S.sh_strandOver A⁻¹ (add_zero (p + 2 + m + m)),
          ← S.sh_strandOver A⁻¹ (add_zero (p + 2))]
        exact ((hX.sh (p + 2)).comm _ (j := 0) rfl (by omega)).symm
      have hc' : S.strandOver A⁻¹ (p + 2) j * S.sh p S.cup =
          S.sh p S.cup * S.strandOver A⁻¹ p j := by
        rw [← S.sh_strandOver A⁻¹ (add_zero (p + 2)), ← S.sh_strandOver A⁻¹ (add_zero p)]
        exact S.sh_mul_sh_cup _ (j := 0) rfl
      have habs : S.strandOver A⁻¹ p j * z = ((A⁻¹ : Kˣ) : K) ^ j • z := by
        conv_lhs => rw [← hP, ← mul_assoc,
          S.strandOver_mul_sh_projection_succ A⁻¹ hδ hq le_rfl hJ, smul_mul_assoc, hP]
      rw [hw, map_mul (S.sh p), show S.sh p S.cup * S.sh p (P m * S.arcCup m) =
          S.sh (p + 2) (P m * S.arcCup m) * S.sh p S.cup by
            rw [S.sh_mul_sh_cup _ (j := 0) rfl, add_zero],
        add_comm m 1, blockBack_add, blockBack_one_right,
        show p + 1 + (1 + m) = p + 2 + m by omega, add_comm 1 m,
        S.blockBack_add A⁻¹ (p + 2 + m) j m 1, blockBack_one_right]
      simp only [W', LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_assoc]
      rw [← mul_assoc (S.strandOver A⁻¹ _ _) (S.sh (p + 2) _), hc, mul_assoc,
        ← mul_assoc (S.strandOver A⁻¹ _ _) (S.sh p _), hc', mul_assoc, habs]
      simp only [mul_smul_comm, map_smul]
      refine congrArg _ (congrArg _ (congrArg _ (congrArg _ ?_)))
      rw [← mul_assoc, ← mul_assoc (S.blockOver A (p + 2) j m),
        S.blockOver_mul_sh_projection_arcCup hδ hq hm']
    have hfinal : ∀ m ∈ Finset.range (n + 1),
        W' (m + j) (S.sh (p + 2 + 2 * j) (P m * S.arcCup m) *
          (S.sh (p + 2) (S.arcCup j) * (S.sh p S.cup * z))) =
        ((A⁻¹ : Kˣ) : K) ^ j • W (m + (j + 1)) (S.sh (p + 2 * (j + 1)) (P m * S.arcCup m) *
          (S.sh p (S.arcCup (j + 1)) * z)) := by
      intro m hm
      have harc : S.strandOver A (p + 1) j * S.sh (p + 2) (S.arcCup j) =
          S.strandBack A⁻¹ (p + (j + 1)) j * S.sh (p + 1) (S.arcCup j) := by
        have h := S.blockOver_mul_sh_arcCup hδ (p + 1) 1 j
        rw [blockOver_eq_blockBack, blockBack_one_right, blockBack_succ, blockBack_zero_left,
          one_mul, show p + 1 + j = p + (j + 1) by omega] at h
        exact h
      set X := P m * S.arcCup m
      have hX : S.IsHom 0 (2 * m) X := by
        have h := (isHom_projection (A ^ 2) S m).stable m
        rw [show m + m = 2 * m by omega] at h
        exact h.mul (S.isHom_arcCup m)
      have hc₁ := (S.isHom_strandOver A (k := p + 1) (n := j) (m := p + 2 + 2 * j) (by omega)).comm
        X (j := 0) (i := p + 2 + 2 * j) (k := p + 2 + 2 * j) rfl rfl
      have hc₂ := (S.isHom_strandBack A⁻¹ (k := p + (j + 1)) (n := j) (m := p + 2 + 2 * j)
        (by omega)).comm X (j := 0) (i := p + 2 + 2 * j) (k := p + 2 + 2 * j) rfl rfl
      simp only [W', LinearMap.comp_apply, LinearMap.mulLeft_apply]
      rw [← mul_assoc, hc₁, mul_assoc, ← mul_assoc (S.strandOver A (p + 1) j), harc, mul_assoc,
        ← mul_assoc (S.sh (p + 1) _), show S.sh (p + 1) (S.arcCup j) * S.sh p S.cup =
          S.sh p (S.arcCup (j + 1)) by rw [arcCup_succ' (S := S), map_mul, sh_succ],
        ← mul_assoc, ← hc₂, mul_assoc, show p + 2 + 2 * j = p + 2 * (j + 1) by omega,
        show m + j + 1 = m + (j + 1) by omega]
      have hcapZ : ∀ l, l + 2 ≤ j + 1 → S.sh (p + l) S.cap * z = 0 := fun l hl => by
        rw [← hP, ← mul_assoc, S.sh_cap_mul_sh_projection hδ hq hJ (by omega) (by omega), zero_mul]
      have hy : S.IsHom 0 (p + (j + 1) + (m + (j + 1)) + (m + (j + 1)) + e)
          (S.sh (p + 2 * (j + 1)) X * (S.sh p (S.arcCup (j + 1)) * z)) := by
        have h₁ := (hX.sh (p + 2 * (j + 1))).stable (j + 1 + e)
        have h₂ := ((S.isHom_arcCup (j + 1)).sh p).stable (j + 1 + e)
        rw [show p + 2 * (j + 1) + 0 + (j + 1 + e) = p + 2 * (j + 1) + (j + 1 + e) by omega,
          show p + 2 * (j + 1) + 2 * m + (j + 1 + e) =
            p + (j + 1) + (m + (j + 1)) + (m + (j + 1)) + e by omega] at h₁
        rw [show p + 0 + (j + 1 + e) = p + (j + 1) + e by omega] at h₂
        exact h₁.mul (h₂.mul hz)
      refine hW.map_strandBack_mul (by omega) hy fun k hk => ?_
      set l := j + 1 - 2 - k with hl
      rw [← mul_assoc, show p + (j + 1) + (m + (j + 1)) + (m + (j + 1) - 2 - k) =
          p + 2 * (j + 1) + 2 * m + l by omega,
        ← (hX.sh (p + 2 * (j + 1))).comm S.cap (j := l) (i := p + 2 * (j + 1) + l) (by omega) rfl,
        mul_assoc, ← mul_assoc (S.sh _ S.cap),
        ← ((S.isHom_arcCup (j + 1)).sh p).comm S.cap (j := l) (i := p + l) (by omega) rfl,
        mul_assoc, hcapZ l (by omega), mul_zero, mul_zero]
    rw [Finset.sum_congr rfl fun m hm => congrArg (twistWeight A m • ·) (hround m hm), hslide,
      Finset.sum_congr rfl fun m hm => congrArg (twistWeight A m • ·) (hsplice m hm)]
    simp only [smul_comm (twistWeight A _) (((A⁻¹ : Kˣ) : K) ^ j), ← Finset.smul_sum]
    rw [hIH, Finset.sum_congr rfl fun m hm => congrArg (twistWeight A m • ·) (hfinal m hm)]
    simp only [smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    ring

end Canon.StrandShift

end
