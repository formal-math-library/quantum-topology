import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Module.Submodule.Bilinear
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Functions of small q-growth

For a unit `t` of a field and a function `f` of integer variables, the operators that multiply by
`t ^ (a · n)` and shift by `b`, with all entries of `a` and `b` at most `m` in absolute value,
produce from `f` a space of functions. The function has small q-growth when the dimension of this
space grows at most like `m ^ r`, `r` the number of variables. This is kept by products, by
pullbacks along affine maps and by finitely supported sums over some of the variables, with no
appeal to Bernstein's inequality: a variable that is set to zero or summed over is killed by an
operator of degree one, whose kernel is small because its translates are independent.
-/

noncomputable section

namespace Canon.QHolonomicity

open Module Submodule

variable {K : Type*} [Field K] (t : Kˣ) {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The multiplication by `t ^ (a · n)` after the shift by `b`. -/
def qShift (a b : ι → ℤ) : ((ι → ℤ) → K) →ₗ[K] ((ι → ℤ) → K) where
  toFun f n := ((t ^ (a ⬝ᵥ n) : Kˣ) : K) * f (n + b)
  map_add' f g := by ext n; simp [mul_add]
  map_smul' c f := by ext n; simp [mul_left_comm]

/-- The tuples with entries at most `m` in absolute value. -/
def box (ι : Type*) [Fintype ι] (m : ℕ) : Finset (ι → ℤ) :=
  haveI := Classical.decEq ι
  Fintype.piFinset fun _ => Finset.Icc (-(m : ℤ)) m

/-- The functions made from `f` by the operators of degree at most `m`. -/
def growthSpace (f : (ι → ℤ) → K) (m : ℕ) : Submodule K ((ι → ℤ) → K) :=
  span K (Set.range fun p : box ι m × box ι m => qShift t p.1.1 p.2.1 f)

/-- The dimension of the functions made from `f` by the operators of degree at most `m` grows at
most like `m` to the number of variables. -/
def IsQBounded (f : (ι → ℤ) → K) : Prop :=
  ∃ C : ℕ, ∀ m : ℕ, finrank K (growthSpace t f m) ≤ C * (m + 1) ^ Fintype.card ι

variable {t}

theorem mem_box {m : ℕ} {a : ι → ℤ} : a ∈ box ι m ↔ ∀ i, |a i| ≤ m := by
  classical
  simp [box, abs_le, forall_and, Fintype.mem_piFinset]

theorem zero_mem_box (m : ℕ) : (0 : ι → ℤ) ∈ box ι m := mem_box.2 fun i => by simp

theorem add_mem_box {m k : ℕ} {a b : ι → ℤ} (ha : a ∈ box ι m) (hb : b ∈ box ι k) :
    a + b ∈ box ι (m + k) :=
  mem_box.2 fun i => by
    have := mem_box.1 ha i
    have := mem_box.1 hb i
    simp only [Pi.add_apply, Nat.cast_add]
    exact (abs_add_le _ _).trans (by linarith)

theorem box_mono {m k : ℕ} (h : m ≤ k) : box ι m ⊆ box ι k := fun a ha =>
  mem_box.2 fun i => (mem_box.1 ha i).trans (by exact_mod_cast h)

@[simp] theorem qShift_apply (a b : ι → ℤ) (f : (ι → ℤ) → K) (n : ι → ℤ) :
    qShift t a b f n = ((t ^ (a ⬝ᵥ n) : Kˣ) : K) * f (n + b) := rfl

theorem qShift_qShift (a b a' b' : ι → ℤ) (f : (ι → ℤ) → K) :
    qShift t a b (qShift t a' b' f) =
      ((t ^ (a' ⬝ᵥ b) : Kˣ) : K) • qShift t (a + a') (b + b') f := by
  ext n
  simp [add_dotProduct, dotProduct_add, zpow_add, add_assoc]
  ring

theorem qShift_mem {a b : ι → ℤ} {f : (ι → ℤ) → K} {m : ℕ} (ha : a ∈ box ι m)
    (hb : b ∈ box ι m) : qShift t a b f ∈ growthSpace t f m :=
  subset_span ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩

theorem growthSpace_le {f : (ι → ℤ) → K} {m : ℕ} {S : Submodule K ((ι → ℤ) → K)}
    (h : ∀ a ∈ box ι m, ∀ b ∈ box ι m, qShift t a b f ∈ S) : growthSpace t f m ≤ S :=
  span_le.2 (by rintro _ ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, rfl⟩; exact h a ha b hb)

theorem growthSpace_mono {f : (ι → ℤ) → K} {m k : ℕ} (h : m ≤ k) :
    growthSpace t f m ≤ growthSpace t f k :=
  growthSpace_le fun _ ha _ hb => qShift_mem (box_mono h ha) (box_mono h hb)

theorem qShift_mem_add {f F : (ι → ℤ) → K} {m k : ℕ} {a b : ι → ℤ} (ha : a ∈ box ι k)
    (hb : b ∈ box ι k) (hF : F ∈ growthSpace t f m) :
    qShift t a b F ∈ growthSpace t f (m + k) := by
  induction hF using span_induction with
  | mem F hF =>
    obtain ⟨⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩, rfl⟩ := hF
    rw [qShift_qShift, add_comm a, add_comm b]
    exact smul_mem _ _ (qShift_mem (add_mem_box ha' ha) (add_mem_box hb' hb))
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact smul_mem _ _ hx

instance growthSpace_finite (f : (ι → ℤ) → K) (m : ℕ) :
    FiniteDimensional K (growthSpace t f m) :=
  FiniteDimensional.span_of_finite K (Set.finite_range _)

/-- A function whose spaces lie in linear images of those of a function of small growth has small
growth. -/
theorem IsQBounded.of_map {f : (κ → ℤ) → K} (hf : IsQBounded t f) {g : (ι → ℤ) → K}
    (hcard : Fintype.card κ = Fintype.card ι)
    (L : ((κ → ℤ) → K) →ₗ[K] ((ι → ℤ) → K)) (c : ℕ)
    (h : ∀ m, ∀ a ∈ box ι m, ∀ b ∈ box ι m,
      qShift t a b g ∈ (growthSpace t f (c * (m + 1))).map L) :
    IsQBounded t g := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C * (c + 1) ^ Fintype.card ι, fun m => ?_⟩
  calc finrank K (growthSpace t g m)
      ≤ finrank K ((growthSpace t f (c * (m + 1))).map L) :=
        Submodule.finrank_mono (growthSpace_le (h m))
    _ ≤ finrank K (growthSpace t f (c * (m + 1))) := finrank_map_le _ _
    _ ≤ C * (c * (m + 1) + 1) ^ Fintype.card ι := hcard ▸ hC _
    _ ≤ C * ((c + 1) * (m + 1)) ^ Fintype.card ι :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)
    _ = C * (c + 1) ^ Fintype.card ι * (m + 1) ^ Fintype.card ι := by rw [mul_pow, mul_assoc]

theorem IsQBounded.smul {f : (ι → ℤ) → K} (hf : IsQBounded t f) (c : K) :
    IsQBounded t (c • f) :=
  hf.of_map rfl (c • LinearMap.id) 1 fun m a ha b hb => by
    refine ⟨qShift t a b f, qShift_mem (box_mono (by omega) ha) (box_mono (by omega) hb), ?_⟩
    simp [map_smul]

theorem IsQBounded.add {f g : (ι → ℤ) → K} (hf : IsQBounded t f) (hg : IsQBounded t g) :
    IsQBounded t (f + g) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨C', hC'⟩ := hg
  refine ⟨C + C', fun m => ?_⟩
  calc finrank K (growthSpace t (f + g) m)
      ≤ finrank K ↥(growthSpace t f m ⊔ growthSpace t g m) :=
        Submodule.finrank_mono (growthSpace_le fun a ha b hb => by
          rw [map_add]
          exact add_mem_sup (qShift_mem ha hb) (qShift_mem ha hb))
    _ ≤ _ := finrank_add_le_finrank_add_finrank _ _
    _ ≤ _ := by rw [add_mul]; exact add_le_add (hC m) (hC' m)

theorem IsQBounded.zero : IsQBounded t (0 : (ι → ℤ) → K) :=
  ⟨0, fun m => by
    have : growthSpace t (0 : (ι → ℤ) → K) m = ⊥ :=
      eq_bot_iff.2 (growthSpace_le fun a _ b _ => by simp)
    rw [this, finrank_bot]
    exact Nat.zero_le _⟩

theorem IsQBounded.sum {α : Type*} (s : Finset α) {f : α → (ι → ℤ) → K}
    (hf : ∀ x ∈ s, IsQBounded t (f x)) : IsQBounded t (∑ x ∈ s, f x) :=
  Finset.sum_induction _ _ (fun _ _ => IsQBounded.add) IsQBounded.zero hf

/-- The product of functions of separate variables. -/
theorem IsQBounded.prod_sum {f : (ι → ℤ) → K} {g : (κ → ℤ) → K} (hf : IsQBounded t f)
    (hg : IsQBounded t g) :
    IsQBounded t fun n : ι ⊕ κ → ℤ => f (n ∘ Sum.inl) * g (n ∘ Sum.inr) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨C', hC'⟩ := hg
  let μ : ((ι → ℤ) → K) →ₗ[K] ((κ → ℤ) → K) →ₗ[K] ((ι ⊕ κ → ℤ) → K) :=
    LinearMap.mk₂ K (fun F G n => F (n ∘ Sum.inl) * G (n ∘ Sum.inr))
      (fun F F' G => by ext n; simp [add_mul]) (fun c F G => by ext n; simp [mul_assoc])
      (fun F G G' => by ext n; simp [mul_add]) (fun c F G => by ext n; simp [mul_left_comm])
  refine ⟨C * C', fun m => ?_⟩
  let B := Module.finBasis K (growthSpace t f m)
  let B' := Module.finBasis K (growthSpace t g m)
  let S : Submodule K ((ι ⊕ κ → ℤ) → K) :=
    span K (Set.range fun p : Fin (finrank K (growthSpace t f m)) ×
      Fin (finrank K (growthSpace t g m)) => μ (B p.1).1 (B' p.2).1)
  have hS : ∀ F ∈ growthSpace t f m, ∀ G ∈ growthSpace t g m, μ F G ∈ S := by
    intro F hF G hG
    have eF : F = ∑ i, B.repr ⟨F, hF⟩ i • (B i).1 := by
      have h := congrArg (growthSpace t f m).subtype (B.sum_repr ⟨F, hF⟩)
      simp only [map_sum, map_smul, Submodule.subtype_apply] at h
      exact h.symm
    have eG : G = ∑ i, B'.repr ⟨G, hG⟩ i • (B' i).1 := by
      have h := congrArg (growthSpace t g m).subtype (B'.sum_repr ⟨G, hG⟩)
      simp only [map_sum, map_smul, Submodule.subtype_apply] at h
      exact h.symm
    rw [eF, eG]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    refine sum_mem fun i _ => ?_
    first
      | exact smul_mem _ _ (sum_mem fun j _ => smul_mem _ _ (subset_span ⟨(i, j), rfl⟩))
      | exact smul_mem _ _ (sum_mem fun j _ => smul_mem _ _ (subset_span ⟨(j, i), rfl⟩))
  have : FiniteDimensional K S := FiniteDimensional.span_of_finite K (Set.finite_range _)
  calc finrank K (growthSpace t _ m) ≤ finrank K S := by
        refine Submodule.finrank_mono (growthSpace_le fun a ha b hb => ?_)
        have e : qShift t a b (fun n : ι ⊕ κ → ℤ => f (n ∘ Sum.inl) * g (n ∘ Sum.inr)) =
            μ (qShift t (a ∘ Sum.inl) (b ∘ Sum.inl) f)
              (qShift t (a ∘ Sum.inr) (b ∘ Sum.inr) g) := by
          ext n
          have hd : a ⬝ᵥ n = (a ∘ Sum.inl) ⬝ᵥ (n ∘ Sum.inl) + (a ∘ Sum.inr) ⬝ᵥ (n ∘ Sum.inr) := by
            simp [dotProduct, Fintype.sum_sum_type]
          simp [μ, hd, zpow_add, Pi.add_comp]
          ring
        rw [e]
        exact hS _ (qShift_mem (mem_box.2 fun i => mem_box.1 ha _)
          (mem_box.2 fun i => mem_box.1 hb _)) _ (qShift_mem (mem_box.2 fun i => mem_box.1 ha _)
          (mem_box.2 fun i => mem_box.1 hb _))
    _ ≤ _ := (finrank_range_le_card _).trans_eq (by simp)
    _ ≤ C * (m + 1) ^ Fintype.card ι * (C' * (m + 1) ^ Fintype.card κ) :=
        Nat.mul_le_mul (hC m) (hC' m)
    _ = C * C' * (m + 1) ^ Fintype.card (ι ⊕ κ) := by rw [Fintype.card_sum, pow_add]; ring

/-- A change of variables by an invertible integral matrix and a translation. -/
theorem IsQBounded.comp_addEquiv {f : (κ → ℤ) → K} (hf : IsQBounded t f)
    (hcard : Fintype.card κ = Fintype.card ι) (e : (ι → ℤ) ≃+ (κ → ℤ)) (v : κ → ℤ) :
    IsQBounded t fun n => f (e n + v) := by
  classical
  let dual : (ι → ℤ) → (κ → ℤ) := fun a k => a ⬝ᵥ e.symm (Pi.single k 1)
  have hdual : ∀ a y, dual a ⬝ᵥ y = a ⬝ᵥ e.symm y := by
    intro a y
    conv_rhs => rw [← Finset.univ_sum_single y, map_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show (Pi.single k (y k) : κ → ℤ) = y k • Pi.single k 1 by simp [← Pi.single_smul],
      map_zsmul, dotProduct_smul, smul_eq_mul, mul_comm]
  let c₁ : ℕ := ∑ k, ∑ i, (e.symm (Pi.single k 1) i).natAbs
  let c₂ : ℕ := ∑ i, ∑ k, (e (Pi.single i 1) k).natAbs
  refine hf.of_map hcard (LinearMap.funLeft K K fun n => e n + v) (c₁ + c₂)
    fun m a ha b hb => ?_
  refine ⟨(((t ^ (-(dual a ⬝ᵥ v)) : Kˣ) : K)) • qShift t (dual a) (e b) f, smul_mem _ _
    (qShift_mem (mem_box.2 fun k => ?_) (mem_box.2 fun k => ?_)), ?_⟩
  · have h1 : |dual a k| ≤ ∑ i, (m : ℤ) * |e.symm (Pi.single k 1) i| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (mem_box.1 ha i) (abs_nonneg _))
    have h2 : (∑ i, (e.symm (Pi.single k 1) i).natAbs) ≤ c₁ :=
      Finset.single_le_sum (f := fun k => ∑ i, (e.symm (Pi.single k 1) i).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    rw [← Finset.mul_sum] at h1
    have h3 : (∑ i, |e.symm (Pi.single k 1) i|) ≤ (c₁ : ℤ) := by
      exact_mod_cast (le_of_eq (by push_cast; simp)).trans (Int.ofNat_le.2 h2)
    refine h1.trans ?_
    push_cast
    nlinarith
  · have hb' : e b k = ∑ i, b i * e (Pi.single i 1) k := by
      conv_lhs => rw [← Finset.univ_sum_single b, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (Pi.single i (b i) : ι → ℤ) = b i • Pi.single i 1 by simp [← Pi.single_smul],
        map_zsmul, Pi.smul_apply, smul_eq_mul]
    have h1 : |e b k| ≤ ∑ i, (m : ℤ) * |e (Pi.single i 1) k| := hb' ▸
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (mem_box.1 hb i) (abs_nonneg _))
    have h2 : (∑ i, (e (Pi.single i 1) k).natAbs) ≤ c₂ :=
      Finset.sum_le_sum fun i _ => Finset.single_le_sum
        (f := fun k => (e (Pi.single i 1) k).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    rw [← Finset.mul_sum] at h1
    have h3 : (∑ i, |e (Pi.single i 1) k|) ≤ (c₂ : ℤ) := by
      exact_mod_cast (le_of_eq (by push_cast; simp)).trans (Int.ofNat_le.2 h2)
    refine h1.trans ?_
    push_cast
    nlinarith
  · ext n
    simp [LinearMap.funLeft, dotProduct_add, hdual, ← mul_assoc, add_right_comm]
    exact Or.inl (by rw [zpow_add₀ t.ne_zero, mul_left_comm, inv_mul_cancel₀ (zpow_ne_zero _
      t.ne_zero), mul_one])

/-- A renaming of the variables. -/
theorem IsQBounded.reindex {f : (κ → ℤ) → K} (hf : IsQBounded t f) (e : κ ≃ ι) :
    IsQBounded t fun n => f (n ∘ e) :=
  (congrArg (IsQBounded t) (funext fun n => by simp)).mp
    (hf.comp_addEquiv (Fintype.card_congr e)
      { toFun := fun n : ι → ℤ => n ∘ e
        invFun := fun y => y ∘ e.symm
        left_inv := fun n => by ext; simp
        right_inv := fun y => by ext; simp
        map_add' := fun n n' => rfl } 0)

/-- The rank of the image of a subspace and the dimension of what is killed add up. -/
theorem finrank_map_add_finrank_ker {W W' : Type*} [AddCommGroup W] [Module K W] [AddCommGroup W']
    [Module K W'] (L : W →ₗ[K] W') (S : Submodule K W) [FiniteDimensional K S] :
    finrank K (S.map L) + finrank K ↥(LinearMap.ker L ⊓ S) = finrank K S := by
  have h := LinearMap.finrank_range_add_finrank_ker (L.domRestrict S)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← h, ← LinearEquiv.finrank_eq (comapSubtypeEquivOfLe (inf_le_right :
    LinearMap.ker L ⊓ S ≤ S)), comap_inf, comap_subtype_self, inf_top_eq]

/-- Summing the drops in dimension bounds the image of a map that kills an operator. -/
theorem mul_finrank_map_le {W W' : Type*} [AddCommGroup W] [Module K W] [AddCommGroup W']
    [Module K W'] (V : ℕ → Submodule K W) [∀ i, FiniteDimensional K (V i)] (hV : Monotone V)
    (θ : W →ₗ[K] W) (hθ : ∀ i, ∀ x ∈ V i, θ x ∈ V (i + 1)) (Φ : W →ₗ[K] W')
    (hΦ : ∀ i, ∀ x ∈ V i, Φ (θ x) = 0) (m : ℕ) :
    m * finrank K ((V m).map Φ) ≤
      finrank K (V (2 * m)) + m * finrank K ↥(LinearMap.ker θ ⊓ V (2 * m)) := by
  have rkθ : ∀ (S : Submodule K W) [FiniteDimensional K S],
      finrank K (S.map θ) + finrank K ↥(LinearMap.ker θ ⊓ S) = finrank K S := by
    intro S _
    exact finrank_map_add_finrank_ker θ S
  have rkΦ : ∀ (S : Submodule K W) [FiniteDimensional K S],
      finrank K (S.map Φ) + finrank K ↥(LinearMap.ker Φ ⊓ S) = finrank K S := by
    intro S _
    exact finrank_map_add_finrank_ker Φ S
  have step : ∀ i, finrank K ((V (i + 1)).map Φ) + finrank K (V i) ≤
      finrank K (V (i + 1)) + finrank K ↥(LinearMap.ker θ ⊓ V i) := by
    intro i
    have h1 := rkΦ (V (i + 1))
    have h2 := rkθ (V i)
    have h3 : finrank K ((V i).map θ) ≤ finrank K ↥(LinearMap.ker Φ ⊓ V (i + 1)) := by
      refine Submodule.finrank_mono ?_
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨hΦ i x hx, hθ i x hx⟩
    omega
  have key : ∀ k ≤ m, k * finrank K ((V m).map Φ) + finrank K (V m) ≤
      finrank K (V (m + k)) + k * finrank K ↥(LinearMap.ker θ ⊓ V (2 * m)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := step (m + k)
      have h3 : finrank K ((V m).map Φ) ≤ finrank K ((V (m + k + 1)).map Φ) :=
        Submodule.finrank_mono (map_mono (hV (by omega)))
      have h4 : finrank K ↥(LinearMap.ker θ ⊓ V (m + k)) ≤
          finrank K ↥(LinearMap.ker θ ⊓ V (2 * m)) :=
        Submodule.finrank_mono (inf_le_inf_left _ (hV (by omega)))
      rw [show m + (k + 1) = m + k + 1 by omega, Nat.succ_mul, Nat.succ_mul]
      omega
  have h := key m le_rfl
  rw [← two_mul m] at h
  omega

/-- A bound on `m * d m` by `C * (m + 1) ^ (k + 1)` gives one on `d m` by a multiple of
`(m + 1) ^ k`. -/
theorem le_mul_pow_of_mul_le {d : ℕ → ℕ} {C k : ℕ}
    (h : ∀ m, m * d m ≤ C * (m + 1) ^ (k + 1)) :
    ∀ m, d m ≤ (2 * C + d 0) * (m + 1) ^ k := by
  intro m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.le_add_right (2 * C) (d 0)))
  refine Nat.le_of_mul_le_mul_left ?_ hm
  refine (h m).trans ?_
  rw [pow_succ]
  calc C * ((m + 1) ^ k * (m + 1)) ≤ C * ((m + 1) ^ k * (2 * m)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = m * (2 * C * (m + 1) ^ k) := by ring

theorem elim_dotProduct (x y : ℤ) (a n : ι → ℤ) :
    (fun o : Option ι => o.elim x a) ⬝ᵥ (fun o => o.elim y n) = x * y + a ⬝ᵥ n := by
  simp [dotProduct, Fintype.sum_option]

theorem elim_mem_box {m : ℕ} {x : ℤ} {a : ι → ℤ} (hx : |x| ≤ m) (ha : a ∈ box ι m) :
    (fun o : Option ι => o.elim x a) ∈ box (Option ι) m :=
  mem_box.2 fun o => match o with
    | none => hx
    | some i => mem_box.1 ha i

/-- Setting a variable to zero keeps small growth, if `t` is not a root of unity. -/
theorem IsQBounded.restrict (ht : ∀ k : ℤ, t ^ k = 1 → k = 0) {f : (Option ι → ℤ) → K}
    (hf : IsQBounded t f) : IsQBounded t fun n : ι → ℤ => f fun o => o.elim 0 n := by
  classical
  obtain ⟨C, hC⟩ := hf
  rw [Fintype.card_option] at hC
  let Φ : ((Option ι → ℤ) → K) →ₗ[K] ((ι → ℤ) → K) :=
    LinearMap.funLeft K K fun n o => o.elim 0 n
  let e₀ : Option ι → ℤ := fun o => o.elim 1 0
  have he₀ : e₀ ∈ box (Option ι) 1 :=
    elim_mem_box (by simp) (zero_mem_box 1)
  let θ : ((Option ι → ℤ) → K) →ₗ[K] ((Option ι → ℤ) → K) := qShift t e₀ 0 - LinearMap.id
  have hdot : ∀ N : Option ι → ℤ, e₀ ⬝ᵥ N = N none := fun N => by
    simp [e₀, dotProduct, Fintype.sum_option]
  have hθ : ∀ F N, θ F N = (((t ^ N none : Kˣ) : K) - 1) * F N := fun F N => by
    simp [θ, hdot, sub_mul]
  let V : ℕ → Submodule K ((Option ι → ℤ) → K) := growthSpace t f
  have hker : ∀ M : ℕ, (M + 1) * finrank K ↥(LinearMap.ker θ ⊓ V M) ≤ C * (2 * M + 1) ^
      (Fintype.card ι + 1) := by
    intro M
    let S := LinearMap.ker θ ⊓ V M
    have : FiniteDimensional K S := Submodule.finiteDimensional_inf_right _ _
    have hsupp : ∀ F ∈ S, ∀ N : Option ι → ℤ, N none ≠ 0 → F N = 0 := by
      intro F hF N hN
      have h1 := congrFun (LinearMap.mem_ker.1 hF.1) N
      rw [hθ, Pi.zero_apply, mul_eq_zero, sub_eq_zero] at h1
      exact h1.resolve_left fun h => hN (ht _ (Units.ext h))
    let σ : (Fin (M + 1) → S) →ₗ[K] ((Option ι → ℤ) → K) :=
      ∑ j : Fin (M + 1), (qShift t 0 fun o => o.elim (j : ℤ) 0) ∘ₗ S.subtype ∘ₗ
        LinearMap.proj j
    have hσ : ∀ F N, σ F N = ∑ j, (F j).1 (N + fun o => o.elim ((j : Fin (M + 1)) : ℤ) 0) :=
      fun F N => by simp [σ]
    have hinj : Function.Injective σ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro F hF
      funext j
      ext N
      by_cases hN : N none = 0
      · have h1 := congrFun hF (N - fun o => o.elim ((j : Fin (M + 1)) : ℤ) 0)
        rw [hσ, Finset.sum_eq_single j] at h1
        · simpa using h1
        · intro l _ hl
          refine hsupp _ (F l).2 _ ?_
          simp only [Pi.add_apply, Pi.sub_apply, Option.elim_none, hN]
          have : (l : ℕ) ≠ (j : ℕ) := fun h => hl (Fin.ext h)
          omega
        · simp
      · simpa using hsupp _ (F j).2 N hN
    have hrange : LinearMap.range σ ≤ V (M + M) := by
      rintro _ ⟨F, rfl⟩
      rw [LinearMap.sum_apply]
      refine sum_mem fun j _ => qShift_mem_add (zero_mem_box M)
        (elim_mem_box ?_ (zero_mem_box M)) (F j).2.2
      rw [abs_of_nonneg (Int.natCast_nonneg _)]
      exact_mod_cast Nat.le_of_lt_succ j.2
    calc (M + 1) * finrank K ↥S = finrank K (Fin (M + 1) → S) := by
          simp [Module.finrank_pi_fintype]
      _ = finrank K (LinearMap.range σ) := (LinearMap.finrank_range_of_inj hinj).symm
      _ ≤ finrank K (V (M + M)) := Submodule.finrank_mono hrange
      _ ≤ _ := by rw [← two_mul]; exact hC _
  have hbound : ∀ m, m * finrank K ((V m).map Φ) ≤
      C * (2 * 4 ^ (Fintype.card ι + 1)) * (m + 1) ^ (Fintype.card ι + 1) := by
    intro m
    have h1 := mul_finrank_map_le V (fun _ _ h => growthSpace_mono h) θ
      (fun i F hF => sub_mem (qShift_mem_add he₀ (zero_mem_box 1) hF)
        (growthSpace_mono (Nat.le_succ i) hF)) Φ
      (fun i F _ => funext fun n => by
        show θ F _ = 0
        rw [hθ]
        simp) m
    have h2 : m * finrank K ↥(LinearMap.ker θ ⊓ V (2 * m)) ≤
        (2 * m + 1) * finrank K ↥(LinearMap.ker θ ⊓ V (2 * m)) :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 := hker (2 * m)
    have h4 := hC (2 * m)
    have h5 : ∀ j ≤ 4 * m + 3, C * (j + 1) ^ (Fintype.card ι + 1) ≤
        C * 4 ^ (Fintype.card ι + 1) * (m + 1) ^ (Fintype.card ι + 1) := fun j hj => by
      rw [mul_assoc, ← mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    calc m * finrank K ((V m).map Φ) ≤ _ := h1.trans (add_le_add h4 (h2.trans h3))
      _ ≤ _ := add_le_add (h5 (2 * m) (by omega)) (h5 (2 * (2 * m)) (by omega))
      _ = _ := by ring
  refine ⟨_, fun m => le_trans (Submodule.finrank_mono (growthSpace_le fun a ha b hb => ?_))
    (le_mul_pow_of_mul_le hbound m)⟩
  refine ⟨qShift t (fun o => o.elim 0 a) (fun o => o.elim 0 b) f,
    qShift_mem (elim_mem_box (by simp) ha) (elim_mem_box (by simp) hb), funext fun n => ?_⟩
  simp only [Φ, LinearMap.funLeft_apply, qShift_apply, elim_dotProduct, mul_zero, zero_add]
  congr 2
  funext o
  cases o <;> simp

/-- Setting several variables to zero keeps small growth. -/
theorem IsQBounded.restrict_right (ht : ∀ k : ℤ, t ^ k = 1 → k = 0) :
    ∀ {κ : Type} [Fintype κ] {f : (ι ⊕ κ → ℤ) → K}, IsQBounded t f →
      IsQBounded t fun n : ι → ℤ => f (Sum.elim n 0) := by
  suffices h : ∀ k (f : (ι ⊕ Fin k → ℤ) → K), IsQBounded t f →
      IsQBounded t fun n : ι → ℤ => f (Sum.elim n 0) by
    intro κ _ f hf
    have := h _ _ (hf.reindex (Equiv.sumCongr (Equiv.refl ι) (Fintype.equivFin κ)))
    convert this using 2 with n
    congr 1
    ext (i | x) <;> simp
  intro k
  induction k with
  | zero =>
    intro f hf
    have := hf.reindex (Equiv.sumEmpty ι (Fin 0))
    convert this using 2 with n
    congr 1
    ext (i | x)
    · simp
    · exact x.elim0
  | succ k ih =>
    intro f hf
    let e : ι ⊕ Fin (k + 1) ≃ Option (ι ⊕ Fin k) :=
      { toFun := Sum.elim (fun i => some (.inl i))
          (Fin.cases none fun x => some (.inr x))
        invFun := fun o => o.elim (.inr 0) (Sum.map id Fin.succ)
        left_inv := by
          rintro (i | x)
          · rfl
          · cases x using Fin.cases <;> simp
        right_inv := by rintro (_ | (i | x)) <;> simp }
    have := ih _ ((hf.reindex e).restrict ht)
    convert this using 2 with n
    congr 1
    ext (i | x)
    · simp [e]
    · cases x using Fin.cases <;> simp [e]

/-- Functions that do not depend on their variables. -/
theorem isQBounded_const (c : K) : IsQBounded t fun _ : ι → ℤ => c := by
  refine ⟨3 ^ Fintype.card ι, fun m => ?_⟩
  let u : box ι m → (ι → ℤ) → K := fun a n => ((t ^ (a.1 ⬝ᵥ n) : Kˣ) : K)
  have : FiniteDimensional K (span K (Set.range u)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range _)
  calc finrank K (growthSpace t (fun _ : ι → ℤ => c) m)
      ≤ finrank K (span K (Set.range u)) := by
        refine Submodule.finrank_mono (growthSpace_le fun a ha b _ => ?_)
        have e : qShift t a b (fun _ : ι → ℤ => c) =
            c • fun n : ι → ℤ => ((t ^ (a ⬝ᵥ n) : Kˣ) : K) := by ext n; simp [mul_comm]
        rw [e]
        exact smul_mem _ _ (subset_span ⟨⟨a, ha⟩, rfl⟩)
    _ ≤ _ := finrank_range_le_card _
    _ ≤ 3 ^ Fintype.card ι * (m + 1) ^ Fintype.card ι := by
      classical
      rw [Fintype.card_coe, box, Fintype.card_piFinset, Finset.prod_const, ← mul_pow]
      refine Nat.pow_le_pow_left ?_ _
      rw [Int.card_Icc]
      omega

/-- The pullback along an affine map. -/
theorem IsQBounded.comp_affine (ht : ∀ k : ℤ, t ^ k = 1 → k = 0) {κ : Type} [Fintype κ]
    {f : (κ → ℤ) → K} (hf : IsQBounded t f) (l : (ι → ℤ) →+ (κ → ℤ)) (v : κ → ℤ) :
    IsQBounded t fun n => f (l n + v) := by
  let e : (ι ⊕ κ → ℤ) ≃+ (ι ⊕ κ → ℤ) :=
    { toFun := fun n => Sum.elim (n ∘ Sum.inl) (n ∘ Sum.inr + l (n ∘ Sum.inl))
      invFun := fun n => Sum.elim (n ∘ Sum.inl) (n ∘ Sum.inr - l (n ∘ Sum.inl))
      left_inv := fun n => by ext (i | i) <;> simp
      right_inv := fun n => by ext (i | i) <;> simp
      map_add' := fun n n' => by
        ext (i | i) <;> simp [Pi.add_comp, add_add_add_comm] }
  have h := ((isQBounded_const (ι := ι) (1 : K)).prod_sum hf).comp_addEquiv rfl e
    (Sum.elim 0 v)
  convert h.restrict_right ht using 2 with n
  have hinl : Sum.elim n (0 : κ → ℤ) ∘ Sum.inl = n := rfl
  simp [e, Pi.add_comp, hinl]

/-- The product of two functions of the same variables. -/
theorem IsQBounded.mul (ht : ∀ k : ℤ, t ^ k = 1 → k = 0) {ι : Type} [Fintype ι]
    {f g : (ι → ℤ) → K} (hf : IsQBounded t f) (hg : IsQBounded t g) :
    IsQBounded t (f * g) := by
  have h := (hf.prod_sum hg).comp_affine ht
    { toFun := fun n : ι → ℤ => Sum.elim n n
      map_zero' := by ext (i | i) <;> rfl
      map_add' := fun n n' => by ext (i | i) <;> rfl } 0
  convert h using 2 with n
  simp

theorem IsQBounded.prod (ht : ∀ k : ℤ, t ^ k = 1 → k = 0) {ι : Type} [Fintype ι] {α : Type*}
    (s : Finset α) {f : α → (ι → ℤ) → K} (hf : ∀ x ∈ s, IsQBounded t (f x)) :
    IsQBounded t (∏ x ∈ s, f x) :=
  Finset.prod_induction _ _ (fun _ _ => IsQBounded.mul ht) (isQBounded_const 1) hf

/-- The functions with finitely many nonzero values on each line in the extra variable. -/
def lineFinite : Submodule K ((Option ι → ℤ) → K) where
  carrier := {F | ∀ n : ι → ℤ, (Function.support fun z : ℤ => F fun o => o.elim z n).Finite}
  zero_mem' n := by simp
  add_mem' hF hG n := ((hF n).union (hG n)).subset (Function.support_add _ _)
  smul_mem' c F hF n := (hF n).subset (Function.support_const_smul_subset c _)

/-- A sum over a variable with finitely many nonzero terms keeps small growth. -/
theorem IsQBounded.finsum {f : (Option ι → ℤ) → K} (hf : IsQBounded t f)
    (hfin : ∀ n : ι → ℤ, (Function.support fun z : ℤ => f fun o => o.elim z n).Finite) :
    IsQBounded t fun n : ι → ℤ => ∑ᶠ z : ℤ, f fun o => o.elim z n := by
  classical
  obtain ⟨C, hC⟩ := hf
  rw [Fintype.card_option] at hC
  let W : Submodule K ((Option ι → ℤ) → K) := lineFinite
  have hshift : ∀ a b F, F ∈ W → qShift t a b F ∈ W := by
    intro a b F hF n
    refine ((hF (n + b ∘ some)).preimage ((add_left_injective (b none)).injOn)).subset
      fun z hz => ?_
    have hz' : F ((fun o => o.elim z n) + b) ≠ 0 := fun h => hz (by simp [h])
    show F (fun o => o.elim (z + b none) (n + b ∘ some)) ≠ 0
    convert hz' using 2
    funext o
    cases o <;> rfl
  have hle : ∀ m, growthSpace t f m ≤ W := fun m =>
    growthSpace_le fun a _ b _ => hshift a b f hfin
  let Φ : W →ₗ[K] ((ι → ℤ) → K) :=
    { toFun := fun F n => ∑ᶠ z : ℤ, F.1 fun o => o.elim z n
      map_add' := fun F G => funext fun n => finsum_add_distrib (F.2 n) (G.2 n)
      map_smul' := fun c F => funext fun n => (mul_finsum' _ c (F.2 n)).symm }
  let e₀ : Option ι → ℤ := fun o => o.elim 1 0
  have he₀ : e₀ ∈ box (Option ι) 1 := elim_mem_box (by simp) (zero_mem_box 1)
  let θ : W →ₗ[K] W := (qShift t 0 e₀).restrict (hshift 0 e₀) - LinearMap.id
  have hθ : ∀ (F : W) N, (θ F).1 N = F.1 (N + e₀) - F.1 N := fun F N => by
    simp [θ, LinearMap.restrict_apply]
  let V : ℕ → Submodule K W := fun m => (growthSpace t f m).comap W.subtype
  have hVd : ∀ m, finrank K (V m) = finrank K (growthSpace t f m) := fun m =>
    LinearEquiv.finrank_eq (comapSubtypeEquivOfLe (hle m))
  have : ∀ m, FiniteDimensional K (V m) := fun m =>
    Module.Finite.equiv (comapSubtypeEquivOfLe (hle m)).symm
  have hker : LinearMap.ker θ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro F hF
    ext N
    have hper : ∀ (n : ι → ℤ) (z : ℤ),
        F.1 (fun o => o.elim (z + 1) n) = F.1 fun o => o.elim z n := by
      intro n z
      have h1 := congrFun (congrArg Subtype.val hF) fun o => o.elim z n
      rw [hθ] at h1
      have e : (fun o : Option ι => o.elim z n) + e₀ = fun o => o.elim (z + 1) n := by
        funext o; cases o <;> simp [e₀]
      rw [e] at h1
      simpa [sub_eq_zero] using h1
    have hconst : ∀ (n : ι → ℤ) (z : ℤ),
        F.1 (fun o => o.elim z n) = F.1 fun o => o.elim 0 n := by
      intro n z
      induction z using Int.induction_on with
      | zero => rfl
      | succ i ih => rw [hper, ih]
      | pred i ih => rw [← ih, ← hper n (-i - 1), sub_add_cancel]
    obtain ⟨z, hz⟩ := (F.2 (N ∘ some)).exists_notMem
    simp only [Function.mem_support, not_not] at hz
    rw [hconst] at hz
    have e : N = fun o : Option ι => o.elim (N none) (N ∘ some) := by
      funext o; cases o <;> rfl
    rw [e, hconst, hz]
    rfl
  have hbound : ∀ m, m * finrank K ((V m).map Φ) ≤
      C * 2 ^ (Fintype.card ι + 1) * (m + 1) ^ (Fintype.card ι + 1) := by
    intro m
    have h1 := mul_finrank_map_le V (fun _ _ h => comap_mono (growthSpace_mono h)) θ
      (fun i F hF => by
        show qShift t 0 e₀ F.1 - F.1 ∈ growthSpace t f (i + 1)
        exact sub_mem (qShift_mem_add (zero_mem_box 1) he₀ hF)
          (growthSpace_mono (Nat.le_succ i) hF)) Φ
      (fun i F _ => funext fun n => by
        show (∑ᶠ z : ℤ, (θ F).1 fun o => o.elim z n) = 0
        simp only [hθ]
        have e : ∀ z : ℤ, ((fun o : Option ι => o.elim z n) + e₀) =
            fun o => o.elim (z + 1) n := fun z => by
          funext o; cases o <;> simp [e₀]
        simp only [e]
        rw [finsum_sub_distrib ((F.2 n).preimage (add_left_injective 1).injOn |>.subset
          fun z hz => hz) (F.2 n), sub_eq_zero]
        exact finsum_comp_equiv (Equiv.addRight (1 : ℤ))
          (f := fun z => F.1 fun o => o.elim z n)) m
    rw [hker, bot_inf_eq, finrank_bot, mul_zero, add_zero, hVd] at h1
    refine h1.trans ((hC _).trans ?_)
    rw [mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  refine ⟨_, fun m => le_trans (Submodule.finrank_mono (growthSpace_le fun a ha b hb => ?_))
    (le_mul_pow_of_mul_le hbound m)⟩
  refine ⟨⟨qShift t (fun o => o.elim 0 a) (fun o => o.elim 0 b) f, hshift _ _ f hfin⟩,
    qShift_mem (elim_mem_box (by simp) ha) (elim_mem_box (by simp) hb), funext fun n => ?_⟩
  show (∑ᶠ z : ℤ, qShift t (fun o => o.elim 0 a) (fun o => o.elim 0 b) f
    fun o => o.elim z n) = _
  simp only [qShift_apply, elim_dotProduct, zero_mul, zero_add]
  have e : ∀ z : ℤ, (((fun o : Option ι => o.elim z n) + fun o => o.elim 0 b) : Option ι → ℤ) =
      fun o => o.elim z (n + b) := fun z => by
    funext o; cases o <;> simp
  simp only [e]
  exact (mul_finsum' _ _ (hfin (n + b))).symm

end Canon.QHolonomicity
