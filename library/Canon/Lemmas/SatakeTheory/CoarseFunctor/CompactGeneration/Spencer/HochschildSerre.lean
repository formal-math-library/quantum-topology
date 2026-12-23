import Canon.ClassicalLanglands.RelativeDeRham
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.CartanExact
import Mathlib.Algebra.Lie.Prod
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Forms on a product of Lie rings

Let `G` and `H` be Lie rings over a field `k` of characteristic zero and `N` a representation of
`G × H` over `k`.  If every closed form of positive degree on `H` with values in `N` is exact, the
forms on `G × H` with values in `N` have the cohomology of the forms on `G` with values in the
invariants of `H`.  This is the degenerate case of the Hochschild–Serre spectral sequence.  If also
the invariants of `H` are zero, the complex of forms on `G × H` is exact.

Forms on `G × H` are filtered by the number of arguments in `G`; a linear choice of primitives of
the closed forms on `H` gives a primitive step by step.

## Main results

* `SatakeTheory.CoarseFunctor.Spencer.exists_curryLeft_sub_diff_eq_zero`: a form whose differential
  is killed by `H` is killed by `H` up to a differential.
* `SatakeTheory.CoarseFunctor.Spencer.exists_eq_fst_add_diff` and
  `SatakeTheory.CoarseFunctor.Spencer.exists_diff_eq_of_fst`: the comparison with forms on `G`.
* `SatakeTheory.CoarseFunctor.Spencer.exact_prod`: exactness on `H` gives exactness on `G × H`.
-/

universe u v w x y

noncomputable section

open ClassicalLanglands ClassicalLanglands.DeRhamForm AlternatingMap

namespace SatakeTheory.CoarseFunctor.Spencer

section Linear

variable {k : Type u} [Field k] {L : Type v} [AddCommGroup L] [Module k L]
  {N : Type x} [AddCommGroup N] [Module k N]

/-- Contraction with a vector, as a linear map on forms. -/
def contraction (n : ℕ) (x : L) : (L [⋀^Fin (n + 1)]→ₗ[k] N) →ₗ[k] (L [⋀^Fin n]→ₗ[k] N) :=
  (LinearMap.applyₗ x).comp curryLeftLinearMap

@[simp]
theorem contraction_apply (n : ℕ) (x : L) (θ : L [⋀^Fin (n + 1)]→ₗ[k] N) :
    contraction n x θ = θ.curryLeft x := rfl

/-- Contractions anticommute. -/
theorem curryLeft_curryLeft {n : ℕ} (θ : L [⋀^Fin (n + 2)]→ₗ[k] N) (x y : L) :
    (θ.curryLeft x).curryLeft y = -(θ.curryLeft y).curryLeft x := by
  have h := θ.curryLeft_same (x + y)
  simp only [map_add, curryLeft_add, LinearMap.add_apply, curryLeft_same, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left (by rwa [add_comm] at h)

/-- The contraction of an alternatised form. -/
theorem curryLeft_alternatizeUncurryFin {n : ℕ}
    (f : L →ₗ[k] L [⋀^Fin (n + 1)]→ₗ[k] N) (x : L) :
    (alternatizeUncurryFin f).curryLeft x =
      f x - alternatizeUncurryFin ((contraction n x).comp f) := by
  ext v
  rw [curryLeft_apply_apply, alternatizeUncurryFin_apply, Fin.sum_univ_succ,
    AlternatingMap.sub_apply, alternatizeUncurryFin_apply, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · simp [Matrix.vecCons]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul, neg_inj]
    congr 1
    simp only [LinearMap.comp_apply, contraction_apply, curryLeft_apply_apply]
    congr 1
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [Fin.removeNth, Matrix.vecCons]
    · simp [Fin.removeNth, Matrix.vecCons]

/-- A form takes the same value on two tuples if the differences of their entries kill it. -/
theorem apply_eq_of_curryLeft_sub {n : ℕ} (θ : L [⋀^Fin (n + 1)]→ₗ[k] N)
    (v w : Fin (n + 1) → L) (h : ∀ i, θ.curryLeft (v i - w i) = 0) : θ v = θ w := by
  have hs : ∀ {n : ℕ} (θ : L [⋀^Fin (n + 1)]→ₗ[k] N) (v w : Fin (n + 1) → L),
      θ.curryLeft (v 0 - w 0) = 0 → θ v = θ.curryLeft (w 0) (Fin.tail v) := fun θ v w h => by
    rw [_root_.map_sub, sub_eq_zero] at h
    conv_lhs => rw [← Fin.cons_self_tail v]
    exact DFunLike.congr_fun h (Fin.tail v)
  induction n with
  | zero =>
    rw [hs θ v w (h 0), hs θ w w (by simp)]
    exact congrArg _ (Subsingleton.elim _ _)
  | succ n ih =>
    rw [hs θ v w (h 0), hs θ w w (by simp)]
    refine ih _ _ _ fun i => ?_
    rw [curryLeft_curryLeft, show Fin.tail v i - Fin.tail w i = v i.succ - w i.succ from rfl, h,
      curryLeft_zero, LinearMap.zero_apply, neg_zero]

end Linear

section Product

variable {k : Type u} [Field k] {G : Type v} {H : Type w} [AddCommGroup G] [Module k G]
  [AddCommGroup H] [Module k H] {N : Type x} [AddCommGroup N] [Module k N]

/-- The restriction of forms on a product to the second factor. -/
def restrictRight (n : ℕ) : ((G × H) [⋀^Fin n]→ₗ[k] N) →ₗ[k] (H [⋀^Fin n]→ₗ[k] N) where
  toFun θ := θ.compLinearMap (LinearMap.inr k G H)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrictRight_apply {n : ℕ} (θ : (G × H) [⋀^Fin n]→ₗ[k] N) (v : Fin n → H) :
    restrictRight n θ v = θ fun i => (0, v i) := rfl

theorem curryLeft_restrictRight {n : ℕ} (θ : (G × H) [⋀^Fin (n + 1)]→ₗ[k] N) (y : H) :
    (restrictRight (n + 1) θ).curryLeft y = restrictRight n (θ.curryLeft (0, y)) :=
  curryLeft_compLinearMap _ _ _

variable (k G H N) in
/-- The forms on a product which vanish whenever fewer than `p` arguments lie in the first factor
and the others in the second. -/
def lowForms : ℕ → ∀ n : ℕ, Submodule k ((G × H) [⋀^Fin n]→ₗ[k] N)
  | 0, _ => ⊤
  | _ + 1, 0 => (restrictRight 0).ker
  | p + 1, n + 1 => (restrictRight (n + 1)).ker ⊓
      ⨅ x : G, (lowForms p n).comap (contraction n (x, 0))

theorem mem_lowForms_succ {p n : ℕ} {θ : (G × H) [⋀^Fin (n + 1)]→ₗ[k] N} :
    θ ∈ lowForms k G H N (p + 1) (n + 1) ↔
      restrictRight (n + 1) θ = 0 ∧ ∀ x : G, θ.curryLeft (x, 0) ∈ lowForms k G H N p n := by
  simp [lowForms]

/-- A form which vanishes on all mixed tuples is zero. -/
theorem eq_zero_of_mem_lowForms : ∀ {n : ℕ} {θ : (G × H) [⋀^Fin n]→ₗ[k] N},
    θ ∈ lowForms k G H N (n + 1) n → θ = 0
  | 0, θ, h => AlternatingMap.ext fun v => by
    rw [Subsingleton.elim v fun i => (0, (v i).2)]
    exact DFunLike.congr_fun (show restrictRight 0 θ = 0 from h) fun i => (v i).2
  | n + 1, θ, h => AlternatingMap.ext fun v => by
    obtain ⟨h₀, h⟩ := mem_lowForms_succ.1 h
    rw [apply_eq_of_curryLeft_sub θ v (fun i => (0, (v i).2)) fun i => by
      rw [show v i - (0, (v i).2) = ((v i).1, 0) by ext <;> simp, eq_zero_of_mem_lowForms (h _)]]
    exact DFunLike.congr_fun h₀ fun i => (v i).2

/-- Contraction with the second factor. -/
theorem curryLeft_mem_lowForms : ∀ {p n : ℕ} {θ : (G × H) [⋀^Fin (n + 1)]→ₗ[k] N},
    θ ∈ lowForms k G H N p (n + 1) → ∀ y : H, θ.curryLeft (0, y) ∈ lowForms k G H N p n
  | 0, _, _, _, _ => trivial
  | p + 1, 0, θ, h, y => by
    change restrictRight 0 _ = 0
    rw [← curryLeft_restrictRight, (mem_lowForms_succ.1 h).1, curryLeft_zero, LinearMap.zero_apply]
  | p + 1, n + 1, θ, h, y => by
    obtain ⟨h₀, h⟩ := mem_lowForms_succ.1 h
    refine mem_lowForms_succ.2 ⟨?_, fun x => ?_⟩
    · rw [← curryLeft_restrictRight, h₀, curryLeft_zero, LinearMap.zero_apply]
    · rw [curryLeft_curryLeft]
      exact neg_mem (curryLeft_mem_lowForms (h x) y)

/-- A form killed by the second factor vanishes on all tuples which meet it. -/
theorem mem_lowForms_of_curryLeft_eq_zero : ∀ {p n : ℕ} {θ : (G × H) [⋀^Fin (n + 1)]→ₗ[k] N},
    (∀ y : H, θ.curryLeft (0, y) = 0) → p ≤ n + 1 → θ ∈ lowForms k G H N p (n + 1)
  | 0, _, _, _, _ => trivial
  | p + 1, n, θ, h, hp => by
    refine mem_lowForms_succ.2 ⟨ext_curryLeft fun y => ?_, fun x => ?_⟩
    · rw [curryLeft_restrictRight, h, _root_.map_zero, curryLeft_zero, LinearMap.zero_apply]
    · cases n with
      | zero =>
        obtain rfl : p = 0 := by omega
        trivial
      | succ n =>
        refine mem_lowForms_of_curryLeft_eq_zero (fun y => ?_) (by omega)
        rw [curryLeft_curryLeft, h, curryLeft_zero, LinearMap.zero_apply, neg_zero]

variable (s : ∀ m : ℕ, (H [⋀^Fin (m + 1)]→ₗ[k] N) →ₗ[k] (H [⋀^Fin m]→ₗ[k] N))

/-- An operator on forms on the second factor as one on the forms on the product: it acts on the
part with `p` arguments in the first factor. -/
def extendRight : ∀ p m : ℕ, ((G × H) [⋀^Fin (m + p + 1)]→ₗ[k] N) →ₗ[k]
    ((G × H) [⋀^Fin (m + p)]→ₗ[k] N)
  | 0, m =>
    { toFun := fun θ => (s m (restrictRight (m + 1) θ)).compLinearMap (LinearMap.snd k G H)
      map_add' := fun θ θ' => by simp only [_root_.map_add]; rfl
      map_smul' := fun a θ => by simp only [_root_.map_smul]; rfl }
  | p + 1, m => ((p : k) + 1)⁻¹ • alternatizeUncurryFinLM ∘ₗ
      LinearMap.compRight k (extendRight p m) ∘ₗ
      LinearMap.lcomp k _ (LinearMap.inl k G H ∘ₗ LinearMap.fst k G H) ∘ₗ curryLeftLinearMap

theorem extendRight_succ_apply (p m : ℕ) (θ : (G × H) [⋀^Fin (m + (p + 1) + 1)]→ₗ[k] N) :
    extendRight s (p + 1) m θ = ((p : k) + 1)⁻¹ • alternatizeUncurryFin
      (extendRight s p m ∘ₗ θ.curryLeft ∘ₗ LinearMap.inl k G H ∘ₗ LinearMap.fst k G H) :=
  rfl

theorem restrictRight_extendRight_succ (p m : ℕ) (θ : (G × H) [⋀^Fin (m + (p + 1) + 1)]→ₗ[k] N) :
    restrictRight (m + (p + 1)) (extendRight s (p + 1) m θ) = 0 := by
  ext v
  rw [extendRight_succ_apply, _root_.map_smul, AlternatingMap.smul_apply, restrictRight_apply,
    alternatizeUncurryFin_apply, Finset.sum_eq_zero fun i _ => ?_, smul_zero]
  · rfl
  · simp [show ((0 : G), (0 : H)) = 0 from rfl]

/-- Contraction with the first factor lowers the number of arguments in it. -/
theorem curryLeft_extendRight [CharZero k] : ∀ (p m : ℕ)
    (θ : (G × H) [⋀^Fin (m + (p + 1) + 1)]→ₗ[k] N) (x : G),
    (extendRight s (p + 1) m θ).curryLeft (x, 0) = extendRight s p m (θ.curryLeft (x, 0))
  | 0, 0, θ, x => by
    ext v
    rw [extendRight_succ_apply]
    simp [alternatizeUncurryFin_apply]
  | 0, m + 1, θ, x => by
    have h : contraction m ((x, 0) : G × H) ∘ₗ extendRight s 0 (m + 1) ∘ₗ θ.curryLeft ∘ₗ
        LinearMap.inl k G H ∘ₗ LinearMap.fst k G H = 0 := LinearMap.ext fun w =>
      (curryLeft_compLinearMap (LinearMap.snd k G H)
        (s (m + 1) (restrictRight (m + 2) (θ.curryLeft (w.1, 0)))) (x, 0)).trans (by simp)
    rw [extendRight_succ_apply, curryLeft_smul, LinearMap.smul_apply,
      curryLeft_alternatizeUncurryFin, h, Nat.cast_zero, zero_add, inv_one, one_smul]
    exact (congrArg _ (_root_.map_zero alternatizeUncurryFinLM)).trans (sub_zero _)
  | p + 1, m, θ, x => by
    have h : contraction (m + p) ((x, 0) : G × H) ∘ₗ extendRight s (p + 1) m ∘ₗ θ.curryLeft ∘ₗ
        LinearMap.inl k G H ∘ₗ LinearMap.fst k G H = -(extendRight s p m ∘ₗ
          (θ.curryLeft (x, 0)).curryLeft ∘ₗ LinearMap.inl k G H ∘ₗ LinearMap.fst k G H) := by
      refine LinearMap.ext fun w => ?_
      simp only [LinearMap.comp_apply, contraction_apply, LinearMap.neg_apply]
      rw [curryLeft_extendRight, curryLeft_curryLeft]
      exact _root_.map_neg (extendRight s p m) _
    have e := extendRight_succ_apply s p m (θ.curryLeft (x, 0))
    rw [eq_inv_smul_iff₀ (Nat.cast_add_one_ne_zero p)] at e
    rw [extendRight_succ_apply, curryLeft_smul, LinearMap.smul_apply,
      curryLeft_alternatizeUncurryFin (n := m + p), h,
      inv_smul_eq_iff₀ (Nat.cast_add_one_ne_zero _),
      ← alternatizeUncurryFinLM_apply (-_), _root_.map_neg, alternatizeUncurryFinLM_apply, ← e,
      sub_neg_eq_add, Nat.cast_succ, add_smul ((p : k) + 1), one_smul]
    exact add_comm _ _

/-- The extended operator takes values in forms which vanish when fewer than `p` arguments lie in
the first factor. -/
theorem extendRight_mem_lowForms [CharZero k] : ∀ (p m : ℕ)
    (θ : (G × H) [⋀^Fin (m + p + 1)]→ₗ[k] N), extendRight s p m θ ∈ lowForms k G H N p (m + p)
  | 0, _, _ => trivial
  | p + 1, m, θ => mem_lowForms_succ.2 ⟨restrictRight_extendRight_succ s p m θ, fun x => by
      rw [curryLeft_extendRight]
      exact extendRight_mem_lowForms p m _⟩

end Product

section Commuting

variable {k : Type u} [Field k] {L : Type v} [LieRing L] [Module k L] [LieRingModule L k]
  [LieRinehartRing k L] {N : Type x} [AddCommGroup N] [Module k N] [LieRingModule L N]
  [IsFlatConnection k L N]

/-- The Lie derivative along a vector on a tuple that commutes with it. -/
theorem lieDeriv_apply_of_lie_eq_zero {n : ℕ} (θ : L [⋀^Fin n]→ₗ[k] N) {x : L} {v : Fin n → L}
    (h : ∀ i, ⁅x, v i⁆ = 0) : lieDeriv n x θ v = ⁅x, θ v⁆ := by
  rw [Point.lieDeriv_apply, Finset.sum_eq_zero fun i _ => ?_, sub_zero]
  rw [h]
  exact θ.map_coord_zero i (by simp)

end Commuting

section Diff

variable {k : Type u} [Field k] {G : Type v} {H : Type w} [LieRing G] [Module k G] [LieRing H]
  [Module k H] [LieRingModule (G × H) k] [LieRinehartRing k (G × H)] [LieRingModule H k]
  [LieRinehartRing k H] {N : Type x} [AddCommGroup N] [Module k N] [LieRingModule (G × H) N]
  [IsFlatConnection k (G × H) N] [LieRingModule H N] [IsFlatConnection k H N]
  (hN : ∀ (y : H) (n : N), ⁅y, n⁆ = ⁅((0, y) : G × H), n⁆)

include hN in
/-- Restriction to the second factor commutes with the differential. -/
theorem restrictRight_diff {n : ℕ} (θ : (G × H) [⋀^Fin n]→ₗ[k] N) :
    restrictRight (n + 1) (diff n θ) = diff n (restrictRight n θ) :=
  AlternatingMap.ext fun v => (diff_map (AddMonoidHom.id N) (fun y : H => ((0, y) : G × H))
    (fun y z => by simp) hN n (restrictRight n θ) θ (fun _ => rfl) v).symm

omit [LieRingModule H k] [LieRinehartRing k H] [LieRingModule H N] [IsFlatConnection k H N] in
/-- Restriction to the second factor commutes with Lie derivatives along the first. -/
theorem restrictRight_lieDeriv (x : G) {n : ℕ} (θ : (G × H) [⋀^Fin n]→ₗ[k] N) (v : Fin n → H) :
    restrictRight n (lieDeriv n (x, 0) θ) v = ⁅((x, 0) : G × H), restrictRight n θ v⁆ := by
  exact lieDeriv_apply_of_lie_eq_zero θ (by simp)

omit [LieRingModule H k] [LieRinehartRing k H] [LieRingModule H N] [IsFlatConnection k H N] in
/-- Lie derivatives along the first factor keep the number of arguments in it. -/
theorem lieDeriv_mem_lowForms (x : G) : ∀ {p n : ℕ} {θ : (G × H) [⋀^Fin n]→ₗ[k] N},
    θ ∈ lowForms k G H N p n → lieDeriv n (x, 0) θ ∈ lowForms k G H N p n
  | 0, _, _, _ => trivial
  | p + 1, 0, θ, h => AlternatingMap.ext fun v => by
    rw [restrictRight_lieDeriv, show restrictRight 0 θ = 0 from h]
    simp
  | p + 1, n + 1, θ, h => by
    obtain ⟨h₀, h⟩ := mem_lowForms_succ.1 h
    refine mem_lowForms_succ.2 ⟨AlternatingMap.ext fun v => ?_, fun x' => ?_⟩
    · rw [restrictRight_lieDeriv, h₀]
      simp
    · rw [curryLeft_lieDeriv]
      refine sub_mem (lieDeriv_mem_lowForms x (h x')) ?_
      simpa using h ⁅x, x'⁆

variable {s : ∀ m : ℕ, (H [⋀^Fin (m + 1)]→ₗ[k] N) →ₗ[k] (H [⋀^Fin m]→ₗ[k] N)}
  (hs : ∀ m φ, diff (m + 1) φ = 0 → diff m (s m φ) = φ)

include hN hs in
/-- One step of the filtration by the number of arguments in the first factor. -/
theorem sub_diff_extendRight_mem [CharZero k] : ∀ (p m : ℕ)
    {θ : (G × H) [⋀^Fin (m + p + 1)]→ₗ[k] N}, θ ∈ lowForms k G H N p (m + p + 1) →
    diff (m + p + 1) θ ∈ lowForms k G H N (p + 1) (m + p + 2) →
    θ - (-1 : ℤ) ^ p • diff (m + p) (extendRight s p m θ) ∈ lowForms k G H N (p + 1) (m + p + 1)
  | 0, m, θ, _, hd => by
    have h := (mem_lowForms_succ.1 hd).1
    rw [restrictRight_diff hN] at h
    refine mem_lowForms_succ.2 ⟨?_, fun _ => trivial⟩
    rw [pow_zero, one_smul, _root_.map_sub]
    exact sub_eq_zero.2 ((restrictRight_diff hN (extendRight s 0 m θ)).trans (hs m _ h)).symm
  | p + 1, m, θ, h', hd => by
    obtain ⟨h₀, h⟩ := mem_lowForms_succ.1 h'
    obtain ⟨-, hd⟩ := mem_lowForms_succ.1 hd
    refine mem_lowForms_succ.2 ⟨?_, fun x => ?_⟩
    · rw [_root_.map_sub, map_zsmul, restrictRight_diff hN, restrictRight_extendRight_succ,
        _root_.map_zero, smul_zero, h₀, sub_zero]
    · have e : diff (m + p + 1) (θ.curryLeft (x, 0)) =
          lieDeriv (m + p + 2) (x, 0) θ - (diff (m + p + 2) θ).curryLeft (x, 0) := by
        rw [curryLeft_diff]
        exact (sub_sub_cancel _ _).symm
      have e₁ := sub_diff_extendRight_mem p m (h x)
        (e ▸ sub_mem (lieDeriv_mem_lowForms x h') (hd x))
      have e₂ : (diff (m + (p + 1)) (extendRight s (p + 1) m θ)).curryLeft (x, 0) =
          lieDeriv (m + (p + 1)) (x, 0) (extendRight s (p + 1) m θ) -
            diff (m + p) (extendRight s p m (θ.curryLeft (x, 0))) := by
        rw [← curryLeft_extendRight]
        exact curryLeft_diff (m + p) (x, 0) (extendRight s (p + 1) m θ)
      have e₃ : (θ - (-1 : ℤ) ^ (p + 1) • diff (m + (p + 1)) (extendRight s (p + 1) m θ)).curryLeft
          (x, 0) = (θ.curryLeft (x, 0) -
            (-1 : ℤ) ^ p • diff (m + p) (extendRight s p m (θ.curryLeft (x, 0)))) -
          (-1 : ℤ) ^ (p + 1) • lieDeriv (m + (p + 1)) (x, 0) (extendRight s (p + 1) m θ) := by
        have e₄ : ((-1 : ℤ) ^ (p + 1) • diff (m + (p + 1)) (extendRight s (p + 1) m θ)).curryLeft
            (x, 0) = (-1 : ℤ) ^ (p + 1) •
              (diff (m + (p + 1)) (extendRight s (p + 1) m θ)).curryLeft (x, 0) :=
          map_zsmul (contraction (m + (p + 1)) ((x, 0) : G × H)) _ _
        rw [curryLeft_sub, LinearMap.sub_apply, e₄, e₂, smul_sub, pow_succ]
        simp only [mul_neg, mul_one, neg_smul]
        abel
      rw [e₃]
      exact sub_mem e₁ (zsmul_mem (lieDeriv_mem_lowForms x
        (extendRight_mem_lowForms s (p + 1) m θ)) _)

/-- The differential of forms is linear if the Lie ring acts trivially on the scalars. -/
theorem diff_smul_of_lie_eq_zero (h₀ : ∀ (y : H) (c : k), ⁅y, c⁆ = 0) (n : ℕ) (c : k)
    (φ : H [⋀^Fin n]→ₗ[k] N) : diff n (c • φ) = c • diff n φ :=
  AlternatingMap.ext fun v => (diff_map (DistribSMul.toAddMonoidHom N c) id (fun _ _ => rfl)
    (fun y n => by simp [IsFlatConnection.lie_smul, h₀]) n φ (c • φ) (fun _ => rfl) v).symm

variable (h₀ : ∀ (y : H) (c : k), ⁅y, c⁆ = 0)
  (hH : ∀ (m : ℕ) (φ : H [⋀^Fin (m + 1)]→ₗ[k] N), diff (m + 1) φ = 0 → ∃ η, diff m η = φ)

include h₀ hH in
/-- Primitives of closed forms on the second factor can be chosen linearly. -/
theorem exists_linear_primitive :
    ∃ s : ∀ m : ℕ, (H [⋀^Fin (m + 1)]→ₗ[k] N) →ₗ[k] (H [⋀^Fin m]→ₗ[k] N),
      ∀ m φ, diff (m + 1) φ = 0 → diff m (s m φ) = φ := by
  have h : ∀ m : ℕ, ∃ s : (H [⋀^Fin (m + 1)]→ₗ[k] N) →ₗ[k] (H [⋀^Fin m]→ₗ[k] N),
      ∀ φ, diff (m + 1) φ = 0 → diff m (s φ) = φ := fun m => by
    let d : (H [⋀^Fin m]→ₗ[k] N) →ₗ[k] (H [⋀^Fin (m + 1)]→ₗ[k] N) :=
      { toFun := diff m
        map_add' := _root_.map_add (diff m)
        map_smul' := diff_smul_of_lie_eq_zero h₀ m }
    obtain ⟨r, hr⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
    obtain ⟨s, hs⟩ := r.exists_extend
    refine ⟨s, fun φ hφ => ?_⟩
    have e := congrArg Subtype.val (LinearMap.congr_fun hr ⟨φ, hH m φ hφ⟩)
    rw [← hs] at e
    exact e
  choose s hs using h
  exact ⟨s, hs⟩

include h₀ hN hH in
/-- **A form whose differential is killed by the second factor** is killed by it up to a
differential. -/
theorem exists_curryLeft_sub_diff_eq_zero [CharZero k] {n : ℕ} (θ : (G × H) [⋀^Fin (n + 1)]→ₗ[k] N)
    (hθ : ∀ y : H, (diff (n + 1) θ).curryLeft (0, y) = 0) :
    ∃ η, ∀ y : H, (θ - diff n η).curryLeft (0, y) = 0 := by
  obtain ⟨s, hs⟩ := exists_linear_primitive h₀ hH
  have h : ∀ p ≤ n + 1, ∃ η, θ - diff n η ∈ lowForms k G H N p (n + 1) := fun p => by
    induction p with
    | zero => exact fun _ => ⟨0, trivial⟩
    | succ p ih =>
      intro hp
      obtain ⟨η, hη⟩ := ih (by omega)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_succ_iff.1 hp)
      refine ⟨η + (-1 : ℤ) ^ p • extendRight s p m (θ - diff (m + p) η), ?_⟩
      rw [_root_.map_add, map_zsmul, ← sub_sub]
      refine sub_diff_extendRight_mem hN hs p m hη ?_
      rw [_root_.map_sub, diff_diff, sub_zero]
      exact mem_lowForms_of_curryLeft_eq_zero hθ (by omega)
  obtain ⟨η, hη⟩ := h _ le_rfl
  exact ⟨η, fun y => eq_zero_of_mem_lowForms (curryLeft_mem_lowForms hη y)⟩

section Invariants

variable [LieRingModule G k] [LieRinehartRing k G] {M : Type y} [AddCommGroup M] [Module k M]
  [LieRingModule G M] [IsFlatConnection k G M] {j : M →ₗ[k] N} (hj : Function.Injective j)
  (hjG : ∀ (x : G) (m : M), j ⁅x, m⁆ = ⁅((x, 0) : G × H), j m⁆)
  (hjH : ∀ n : N, n ∈ j.range ↔ ∀ y : H, ⁅((0, y) : G × H), n⁆ = 0)

omit [LieRingModule H k] [LieRinehartRing k H] [LieRingModule H N] [IsFlatConnection k H N]
  [LieRingModule G k] [LieRinehartRing k G] [LieRingModule G M] [IsFlatConnection k G M] in
include hj hjH in
/-- A form that only depends on the first components and is invariant under the second factor comes
from a form on the first factor with values in the invariants. -/
theorem exists_form_of_invariant {n : ℕ} {θ : (G × H) [⋀^Fin n]→ₗ[k] N}
    (hθ : ∀ v, θ v = θ fun i => ((v i).1, 0)) (hL : ∀ y : H, lieDeriv n (0, y) θ = 0) :
    ∃ φ : G [⋀^Fin n]→ₗ[k] M, ∀ v, θ v = j (φ fun i => (v i).1) := by
  have h : ∀ v : Fin n → G, θ.compLinearMap (LinearMap.inl k G H) v ∈ j.range := fun v =>
    (hjH _).2 fun y => (lieDeriv_apply_of_lie_eq_zero θ (by simp)).symm.trans
      (DFunLike.congr_fun (hL y) _)
  refine ⟨(LinearEquiv.ofInjective j hj).symm.toLinearMap.compAlternatingMap
    ((θ.compLinearMap (LinearMap.inl k G H)).codRestrict j.range h), fun v => ?_⟩
  exact (hθ v).trans (congrArg Subtype.val ((LinearEquiv.ofInjective j hj).apply_symm_apply
    ⟨_, h fun i => (v i).1⟩)).symm

omit [LieRingModule G k] [LieRinehartRing k G] [LieRingModule G M] [IsFlatConnection k G M] in
include hN h₀ hH hj hjH in
/-- **A form whose differential is killed by the second factor** is, up to a differential, a form on
the first factor with values in the invariants. -/
theorem exists_eq_fst_add_diff [CharZero k] {n : ℕ} (θ : (G × H) [⋀^Fin (n + 1)]→ₗ[k] N)
    (hθ : ∀ y : H, (diff (n + 1) θ).curryLeft (0, y) = 0) :
    ∃ (φ : G [⋀^Fin (n + 1)]→ₗ[k] M) (η : (G × H) [⋀^Fin n]→ₗ[k] N),
      ∀ v, θ v = j (φ fun i => (v i).1) + diff n η v := by
  obtain ⟨η, hη⟩ := exists_curryLeft_sub_diff_eq_zero hN h₀ hH θ hθ
  obtain ⟨φ, hφ⟩ := exists_form_of_invariant hj hjH (θ := θ - diff n η)
    (fun v => apply_eq_of_curryLeft_sub _ v _ fun i => by
      rw [show v i - ((v i).1, 0) = (0, (v i).2) by ext <;> simp, hη]) fun y => by
    have e := curryLeft_diff n (0, y) (θ - diff n η)
    rw [_root_.map_sub, diff_diff, sub_zero, hθ, hη, _root_.map_zero, sub_zero] at e
    exact e.symm
  exact ⟨φ, η, fun v => by rw [← hφ, AlternatingMap.sub_apply, sub_add_cancel]⟩

include hN h₀ hH hj hjG hjH in
/-- **A form on the first factor** with values in the invariants is exact if it is exact as a form
on the product. -/
theorem exists_diff_eq_of_fst [CharZero k] {n : ℕ} (φ : G [⋀^Fin (n + 1)]→ₗ[k] M)
    (η : (G × H) [⋀^Fin n]→ₗ[k] N) (h : ∀ v, diff n η v = j (φ fun i => (v i).1)) :
    ∃ φ', diff n φ' = φ := by
  have hη (y : H) : (diff n η).curryLeft (0, y) = 0 := AlternatingMap.ext fun v =>
    (h _).trans ((congrArg j (φ.map_coord_zero 0 rfl)).trans (_root_.map_zero j))
  obtain ⟨φ', η', hd, hη'⟩ : ∃ (φ' : G [⋀^Fin n]→ₗ[k] M) (η' : (G × H) [⋀^Fin n]→ₗ[k] N),
      diff n η' = 0 ∧ ∀ v, (η - η') v = j (φ' fun i => (v i).1) := by
    cases n with
    | zero =>
      obtain ⟨φ', hφ'⟩ := exists_form_of_invariant hj hjH (θ := η)
        (fun v => congrArg η (Subsingleton.elim _ _)) fun y => by rw [← curryLeft_diff_zero, hη]
      exact ⟨φ', 0, _root_.map_zero _, fun v => by rw [sub_zero, hφ']⟩
    | succ n =>
      obtain ⟨φ', η', h'⟩ := exists_eq_fst_add_diff hN h₀ hH hj hjH η hη
      exact ⟨φ', diff n η', diff_diff n η', fun v => by
        rw [AlternatingMap.sub_apply, h', add_sub_cancel_right]⟩
  refine ⟨φ', AlternatingMap.ext fun v => hj ?_⟩
  have e := diff_map j.toAddMonoidHom (fun x : G => ((x, 0) : G × H)) (fun x y => by simp) hjG n φ'
    (η - η') (fun v => (hη' fun i => (v i, 0)).symm) v
  rw [_root_.map_sub, hd, sub_zero, h] at e
  exact e

end Invariants

include hN h₀ hH in
/-- **Exactness of the complex of forms on the second factor** gives exactness on the product. -/
theorem exact_prod [CharZero k] (hH₀ : ∀ φ : H [⋀^Fin 0]→ₗ[k] N, diff 0 φ = 0 → φ = 0) :
    (∀ θ : (G × H) [⋀^Fin 0]→ₗ[k] N, diff 0 θ = 0 → θ = 0) ∧
      ∀ (n : ℕ) (θ : (G × H) [⋀^Fin (n + 1)]→ₗ[k] N), diff (n + 1) θ = 0 → ∃ η, diff n η = θ := by
  refine ⟨fun θ hθ => eq_zero_of_mem_lowForms (hH₀ _ ?_), fun n θ hθ => ?_⟩
  · rw [← restrictRight_diff hN, hθ, _root_.map_zero]
  · have hj : ∀ n : N, n ∈ (0 : PUnit.{1} →ₗ[k] N).range ↔ ∀ y : H, ⁅((0, y) : G × H), n⁆ = 0 :=
      fun n => by
        rw [LinearMap.range_zero, Submodule.mem_bot]
        refine ⟨fun h y => by rw [h, lie_zero], fun h => ?_⟩
        refine DFunLike.congr_fun (hH₀ (AlternatingMap.constOfIsEmpty k H (Fin 0) n)
          (ext_curryLeft fun y => ext_zero ?_)) ![]
        rw [curryLeft_diff_zero, lieDeriv_zero_apply]
        exact (hN y n).trans (h y)
    obtain ⟨φ, η, h⟩ := exists_eq_fst_add_diff hN h₀ hH (fun _ _ _ => rfl) hj θ fun y => by
      rw [hθ, curryLeft_zero, LinearMap.zero_apply]
    exact ⟨η, AlternatingMap.ext fun v => by rw [h, LinearMap.zero_apply, zero_add]⟩

end Diff

end SatakeTheory.CoarseFunctor.Spencer
