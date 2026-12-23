/-
Sublevel regions in a product with an interval, exhausted by finite unions of product strips.
-/
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Strips

For a family `f u` of functions on an open set `B`, Lipschitz in `u` with a modulus that is a
multiple of one nonnegative function `χ`, the region where `f u x` is negative over an interval is
exhausted by finite unions of products of a sublevel set of a slice and a small interval. Slices
shifted alternately by one and three small multiples of `χ` make consecutive products nested over
their overlap.

## Main results

* `Microlocal.Estimates.StripFamily.induction`: a property of pairs of open sets that holds for
  products and passes to unions of two and of increasing sequences holds for the region and the
  product of a lower sublevel set with the interval.
-/

open TopologicalSpace Set Filter Topology

noncomputable section

namespace Microlocal.Estimates

variable {Z : Type*} [TopologicalSpace Z]

/-- The interior of the part of `B` where a function is negative. -/
def below (B : Opens Z) (g : Z → ℝ) : Opens Z :=
  ⟨interior {z | z ∈ B ∧ g z < 0}, isOpen_interior⟩

theorem below_le (B : Opens Z) (g : Z → ℝ) : below B g ≤ B :=
  fun _ hz => (interior_subset (s := {z | z ∈ B ∧ g z < 0}) hz).1

/-- For a function continuous on `B`, `below B g` is the part of `B` where it is negative. -/
theorem mem_below {B : Opens Z} {g : Z → ℝ} (hg : ContinuousOn g B) {z : Z} :
    z ∈ below B g ↔ z ∈ B ∧ g z < 0 := by
  refine ⟨fun hz => interior_subset (s := {z | z ∈ B ∧ g z < 0}) hz, fun hz => ?_⟩
  exact interior_maximal (fun _ h => h) (hg.isOpen_inter_preimage B.isOpen isOpen_Iio) hz

variable {E : Type*} [TopologicalSpace E]

/-- The product of an open set with an open interval. -/
def slab (A : Opens E) (a b : ℝ) : Opens (E × ℝ) :=
  ⟨(A : Set E) ×ˢ Ioo a b, A.isOpen.prod isOpen_Ioo⟩

theorem mem_slab {A : Opens E} {a b : ℝ} {p : E × ℝ} :
    p ∈ slab A a b ↔ p.1 ∈ A ∧ a < p.2 ∧ p.2 < b := Iff.rfl

theorem slab_mono {A A' : Opens E} (h : A ≤ A') {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    slab A a b ≤ slab A' a' b' :=
  fun _ hp => ⟨h hp.1, ha.trans_lt hp.2.1, hp.2.2.trans_le hb⟩

/-- A family `f u`, `α ≤ u ≤ β`, of continuous functions on an open set `B`, together with the
function `χ` that bounds its dependence on `u` and a budget `T` for the shifts by multiples of
`χ`. -/
structure StripFamily (E : Type*) [TopologicalSpace E] where
  /-- The open set on which the functions live. -/
  B : Opens E
  /-- The modulus. -/
  χ : E → ℝ
  /-- The family. -/
  f : ℝ → E → ℝ
  /-- The lower end. -/
  α : ℝ
  /-- The upper end. -/
  β : ℝ
  /-- The Lipschitz constant. -/
  M : ℝ
  /-- The budget of shifts. -/
  T : ℝ
  α_lt_β : α < β
  M_nonneg : 0 ≤ M
  T_pos : 0 < T
  small : M * (β - α) ≤ T / 2
  χ_nonneg : ∀ x ∈ B, 0 ≤ χ x
  continuousOn_χ : ContinuousOn χ B
  continuousOn_f : ContinuousOn (fun p : E × ℝ => f p.2 p.1) ((B : Set E) ×ˢ Icc α β)
  lipschitz : ∀ x ∈ B, ∀ u ∈ Icc α β, ∀ v ∈ Icc α β, |f u x - f v x| ≤ M * |u - v| * χ x

namespace StripFamily

variable (S : StripFamily E)

/-- A slice shifted by a multiple of the modulus. -/
def slice (u t : ℝ) (x : E) : ℝ := S.f u x + t * S.χ x

/-- The region of `B × (α, β)` where the family is negative. -/
def region : Opens (E × ℝ) := below (slab S.B S.α S.β) fun p => S.f p.2 p.1

/-- The sublevel set contained in all shifted slices that occur. -/
def base : Opens E := below S.B (S.slice S.α S.T)

theorem continuousOn_slice {u : ℝ} (hu : u ∈ Icc S.α S.β) (t : ℝ) :
    ContinuousOn (S.slice u t) S.B :=
  (S.continuousOn_f.comp (continuous_id.prodMk continuous_const).continuousOn
    fun _ hx => ⟨hx, hu⟩).add (continuousOn_const.mul S.continuousOn_χ)

theorem mem_region {p : E × ℝ} :
    p ∈ S.region ↔ p ∈ slab S.B S.α S.β ∧ S.f p.2 p.1 < 0 :=
  mem_below (S.continuousOn_f.mono fun p (hp : p ∈ slab S.B S.α S.β) =>
    ⟨hp.1, Ioo_subset_Icc_self hp.2⟩)

/-- The base lies in every shifted slice with shift at most half of the budget. -/
theorem base_le {u : ℝ} (hu : u ∈ Icc S.α S.β) {t : ℝ} (ht : t ≤ S.T / 2) :
    S.base ≤ below S.B (S.slice u t) := by
  intro x hx
  have hα : S.α ∈ Icc S.α S.β := ⟨le_rfl, S.α_lt_β.le⟩
  obtain ⟨hxB, hx⟩ := (mem_below (S.continuousOn_slice hα S.T)).1 hx
  refine (mem_below (S.continuousOn_slice hu t)).2 ⟨hxB, ?_⟩
  have hlip := abs_le.1 (S.lipschitz x hxB u hu S.α hα)
  have hχ := S.χ_nonneg x hxB
  have : |u - S.α| ≤ S.β - S.α := by
    rw [abs_of_nonneg (sub_nonneg.2 hu.1)]
    linarith [hu.2]
  have : S.M * |u - S.α| ≤ S.M * (S.β - S.α) := mul_le_mul_of_nonneg_left this S.M_nonneg
  have : S.M * |u - S.α| * S.χ x ≤ S.T / 2 * S.χ x :=
    mul_le_mul_of_nonneg_right (this.trans S.small) hχ
  have : t * S.χ x ≤ S.T / 2 * S.χ x := mul_le_mul_of_nonneg_right ht hχ
  simp only [slice] at hx ⊢
  linarith [hlip.2]

section Grid

variable (N : ℕ)

/-- The mesh of the grid with `N + 1` intervals. -/
def mesh : ℝ := (S.β - S.α) / (N + 1)

/-- The points of the grid. -/
def node (k : ℕ) : ℝ := S.α + k * S.mesh N

theorem mesh_pos : 0 < S.mesh N := div_pos (sub_pos.2 S.α_lt_β) (by positivity)

theorem node_succ (k : ℕ) : S.node N (k + 1) = S.node N k + S.mesh N := by
  simp only [node, Nat.cast_add, Nat.cast_one]
  ring

theorem node_last : S.node N (N + 1) = S.β := by
  have : ((N : ℝ) + 1) ≠ 0 := by positivity
  simp only [node, mesh, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

theorem node_mono {k l : ℕ} (h : k ≤ l) : S.node N k ≤ S.node N l := by
  have : (k : ℝ) ≤ l := by exact_mod_cast h
  simp only [node]
  nlinarith [S.mesh_pos N]

theorem node_mem {k : ℕ} (h : k ≤ N + 1) : S.node N k ∈ Icc S.α S.β :=
  ⟨le_of_eq_of_le (by simp [node]) (S.node_mono N (Nat.zero_le k)),
    (S.node_mono N h).trans_eq (S.node_last N)⟩

/-- The alternating shift. -/
def shift (δ : ℝ) (k : ℕ) : ℝ := if Even k then δ else 3 * δ

/-- The sublevel set over the `k`-th node. -/
def stripBase (δ : ℝ) (k : ℕ) : Opens E :=
  below S.B (S.slice (S.node N k) (shift δ k))

/-- The `k`-th strip. -/
def strip (δ : ℝ) (k : ℕ) : Opens (E × ℝ) :=
  slab (S.stripBase N δ k) (max S.α (S.node N k - S.mesh N)) (min S.β (S.node N k + S.mesh N))

/-- The union of the first `m + 1` strips. -/
def strips (δ : ℝ) (m : ℕ) : Opens (E × ℝ) :=
  (Finset.range (m + 1)).sup (S.strip N δ)

theorem shift_mem {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) : δ ≤ shift δ k ∧ shift δ k ≤ 3 * δ := by
  unfold shift
  split <;> constructor <;> linarith

variable {N}

theorem mem_strips {δ : ℝ} {m : ℕ} {p : E × ℝ} :
    p ∈ S.strips N δ m ↔ ∃ k ≤ m, p ∈ S.strip N δ k := by
  induction m with
  | zero => simp [strips]
  | succ m ih =>
    rw [strips, Finset.range_add_one, Finset.sup_insert, Opens.mem_sup, ← strips, ih]
    constructor
    · rintro (h | ⟨k, hk, h⟩)
      · exact ⟨m + 1, le_rfl, h⟩
      · exact ⟨k, hk.trans m.le_succ, h⟩
    · rintro ⟨k, hk, h⟩
      rcases eq_or_lt_of_le hk with rfl | hk
      · exact Or.inl h
      · exact Or.inr ⟨k, Nat.lt_succ_iff.1 hk, h⟩

theorem mem_strip {δ : ℝ} {k : ℕ} (hk : k ≤ N + 1) {p : E × ℝ} :
    p ∈ S.strip N δ k ↔ p.1 ∈ S.B ∧ S.slice (S.node N k) (shift δ k) p.1 < 0 ∧
      p.2 ∈ Ioo S.α S.β ∧ |p.2 - S.node N k| < S.mesh N := by
  rw [strip, mem_slab, stripBase, mem_below (S.continuousOn_slice (S.node_mem N hk) _),
    max_lt_iff, lt_min_iff, abs_lt, mem_Ioo]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅, h₆⟩
    exact ⟨h₁, h₂, ⟨h₃, h₅⟩, by linarith, by linarith⟩
  · rintro ⟨h₁, h₂, ⟨h₃, h₅⟩, h₄, h₆⟩
    exact ⟨⟨h₁, h₂⟩, ⟨h₃, by linarith⟩, h₅, by linarith⟩

/-- A union of strips lies in the region. -/
theorem strips_le_region {δ : ℝ} (hδ : 0 ≤ δ) (hN : S.M * S.mesh N ≤ δ / 2) {m : ℕ}
    (hm : m ≤ N + 1) : S.strips N δ m ≤ S.region := by
  intro p hp
  obtain ⟨k, hkm, hp⟩ := S.mem_strips.1 hp
  obtain ⟨hB, hneg, hu, hdist⟩ := (S.mem_strip (hkm.trans hm)).1 hp
  refine S.mem_region.2 ⟨⟨hB, hu⟩, ?_⟩
  have hlip := abs_le.1 (S.lipschitz _ hB _ (Ioo_subset_Icc_self hu) _ (S.node_mem N (hkm.trans hm)))
  have hχ := S.χ_nonneg _ hB
  have h₁ : S.M * |p.2 - S.node N k| * S.χ p.1 ≤ δ / 2 * S.χ p.1 :=
    mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hdist.le S.M_nonneg).trans hN) hχ
  have h₂ : δ * S.χ p.1 ≤ shift δ k * S.χ p.1 :=
    mul_le_mul_of_nonneg_right (shift_mem hδ k).1 hχ
  simp only [slice] at hneg
  linarith [hlip.2, mul_nonneg hδ hχ]

/-- A point of the region far enough below zero lies in the full union of strips. -/
theorem mem_strips_of_lt {δ : ℝ} (hδ : 0 ≤ δ) (hN : S.M * S.mesh N ≤ δ / 2) {p : E × ℝ}
    (hp : p ∈ slab S.B S.α S.β) (hlt : S.f p.2 p.1 + 7 / 2 * δ * S.χ p.1 < 0) :
    p ∈ S.strips N δ (N + 1) := by
  have hh := S.mesh_pos N
  let k := ⌊(p.2 - S.α) / S.mesh N⌋₊
  have hk : (k : ℝ) ≤ (p.2 - S.α) / S.mesh N :=
    Nat.floor_le (div_nonneg (sub_nonneg.2 hp.2.1.le) hh.le)
  have hk' : (p.2 - S.α) / S.mesh N < k + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hh] at hk
  rw [div_lt_iff₀ hh] at hk'
  have hkN : k ≤ N + 1 := by
    by_contra hc
    have := S.node_mono N (le_of_not_ge hc)
    rw [S.node_last N] at this
    simp only [node] at this
    linarith [hp.2.2]
  have hd : |p.2 - S.node N k| < S.mesh N := by
    rw [abs_lt]
    simp only [node]
    constructor <;> nlinarith
  refine S.mem_strips.2 ⟨k, hkN, (S.mem_strip hkN).2 ⟨hp.1, ?_, hp.2, hd⟩⟩
  have hlip := abs_le.1 (S.lipschitz _ hp.1 _ (Ioo_subset_Icc_self hp.2) _ (S.node_mem N hkN))
  have hχ := S.χ_nonneg _ hp.1
  have h₁ : S.M * |p.2 - S.node N k| * S.χ p.1 ≤ δ / 2 * S.χ p.1 :=
    mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hd.le S.M_nonneg).trans hN) hχ
  have h₂ : shift δ k * S.χ p.1 ≤ 3 * δ * S.χ p.1 :=
    mul_le_mul_of_nonneg_right (shift_mem hδ k).2 hχ
  simp only [slice]
  linarith [hlip.1]

/-- Over the overlap of two consecutive strips the two sublevel sets are nested. -/
theorem stripBase_nested {δ : ℝ} (hδ : 0 ≤ δ) (hN : S.M * S.mesh N ≤ δ / 2) {k : ℕ}
    (hk : k + 1 ≤ N + 1) :
    S.stripBase N δ k ≤ S.stripBase N δ (k + 1) ∨
      S.stripBase N δ (k + 1) ≤ S.stripBase N δ k := by
  have hk₀ : k ≤ N + 1 := k.le_succ.trans hk
  have key : ∀ (a b : ℕ), a ≤ N + 1 → b ≤ N + 1 → |S.node N a - S.node N b| ≤ S.mesh N →
      shift δ a = δ → shift δ b = 3 * δ → S.stripBase N δ b ≤ S.stripBase N δ a := by
    intro a b ha hb hab hsa hsb x hx
    obtain ⟨hxB, hx⟩ := (mem_below (S.continuousOn_slice (S.node_mem N hb) _)).1 hx
    refine (mem_below (S.continuousOn_slice (S.node_mem N ha) _)).2 ⟨hxB, ?_⟩
    have hlip := abs_le.1 (S.lipschitz _ hxB _ (S.node_mem N ha) _ (S.node_mem N hb))
    have hχ := S.χ_nonneg _ hxB
    have h₁ : S.M * |S.node N a - S.node N b| * S.χ x ≤ δ / 2 * S.χ x :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hab S.M_nonneg).trans hN) hχ
    have h₂ : 0 ≤ δ * S.χ x := mul_nonneg hδ hχ
    simp only [slice, hsa, hsb] at hx ⊢
    linarith [hlip.2]
  have hd : |S.node N k - S.node N (k + 1)| ≤ S.mesh N := by
    rw [S.node_succ, sub_add_cancel_left, abs_neg, abs_of_pos (S.mesh_pos N)]
  by_cases he : Even k
  · exact Or.inr (key k (k + 1) hk₀ hk hd (if_pos he) (if_neg (by simp [Nat.even_add_one, he])))
  · exact Or.inl (key (k + 1) k hk hk₀ (by rwa [abs_sub_comm])
      (if_pos (by simp [Nat.even_add_one, he])) (if_neg he))

end Grid

/-- A property of pairs of open subsets of `E × ℝ` that holds for products of the sublevel sets
of shifted slices and the base with subintervals, and passes to unions of two and of increasing
sequences, holds for the region and the product of the base with the whole interval. -/
theorem induction (P : Opens (E × ℝ) → Opens (E × ℝ) → Prop)
    (hprod : ∀ u ∈ Icc S.α S.β, ∀ t ∈ Icc 0 (S.T / 2), ∀ a b, S.α ≤ a → a < b → b ≤ S.β →
      P (slab (below S.B (S.slice u t)) a b) (slab S.base a b))
    (hunion : ∀ A A' A₀ A₀', A₀ ≤ A → A₀' ≤ A' → P A A₀ → P A' A₀' →
      P (A ⊓ A') (A₀ ⊓ A₀') → P (A ⊔ A') (A₀ ⊔ A₀'))
    (hiSup : ∀ (A : ℕ → Opens (E × ℝ)) A₀, Monotone A → (∀ n, A₀ ≤ A n) → (∀ n, P (A n) A₀) →
      P (⨆ n, A n) A₀) :
    P S.region (slab S.base S.α S.β) := by
  -- the small shifts
  let δ : ℕ → ℝ := fun n => S.T / 8 * (1 / 8) ^ n
  have hδ : ∀ n, 0 < δ n := fun n => mul_pos (by linarith [S.T_pos]) (by positivity)
  have hδT : ∀ n, 3 * δ n ≤ S.T / 2 := fun n => by
    have : (1 / 8 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    simp only [δ]
    nlinarith [S.T_pos]
  have hNex : ∀ n, ∃ N : ℕ, S.M * S.mesh N ≤ δ n / 2 := fun n => by
    obtain ⟨N, hN⟩ := exists_nat_gt (S.M * (S.β - S.α) * (2 / δ n))
    refine ⟨N, ?_⟩
    have h2 : S.M * (S.β - S.α) * 2 < δ n * N := by
      rw [← mul_div_assoc, div_lt_iff₀ (hδ n)] at hN
      linarith
    rw [mesh, mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < N + 1)]
    nlinarith [hδ n]
  choose N hN using hNex
  have hshift : ∀ n k, shift (δ n) k ∈ Icc 0 (S.T / 2) := fun n k =>
    ⟨(hδ n).le.trans (shift_mem (hδ n).le k).1, (shift_mem (hδ n).le k).2.trans (hδT n)⟩
  -- finite unions of strips, by induction on their number
  have hfin : ∀ n m, m ≤ N n + 1 → P (S.strips (N n) (δ n) m)
        (slab S.base S.α (min S.β (S.node (N n) m + S.mesh (N n)))) ∧
      slab S.base S.α (min S.β (S.node (N n) m + S.mesh (N n))) ≤ S.strips (N n) (δ n) m := by
    intro n m
    have hh := S.mesh_pos (N n)
    have hbase : ∀ k ≤ N n + 1, S.base ≤ S.stripBase (N n) (δ n) k := fun k hk =>
      S.base_le (S.node_mem _ hk) (hshift n k).2
    induction m with
    | zero =>
      intro _
      have h0 : S.node (N n) 0 = S.α := by simp [node]
      have hmax : max S.α (S.node (N n) 0 - S.mesh (N n)) = S.α :=
        max_eq_left (by linarith)
      have hs : S.strips (N n) (δ n) 0 = S.strip (N n) (δ n) 0 := by simp [strips]
      rw [hs, strip, hmax]
      exact ⟨hprod _ (S.node_mem _ (Nat.zero_le _)) _ (hshift n 0) _ _ le_rfl
        (lt_min S.α_lt_β (by linarith)) (min_le_left _ _),
        slab_mono (hbase 0 (Nat.zero_le _)) le_rfl le_rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨ih, ihle⟩ := ih (m.le_succ.trans hm)
      have hα : S.α ≤ S.node (N n) m := (S.node_mem _ (m.le_succ.trans hm)).1
      have hnode : S.node (N n) (m + 1) = S.node (N n) m + S.mesh (N n) := S.node_succ _ m
      have hle1 : S.node (N n) (m + 1) ≤ S.β := (S.node_mem _ hm).2
      set a := S.node (N n) m with ha
      set h := S.mesh (N n)
      have hmin : min S.β (a + h) = a + h := min_eq_right (by linarith)
      have hmax : max S.α (S.node (N n) (m + 1) - h) = a := max_eq_right (by linarith) |>.trans
        (by linarith)
      rw [hmin] at ih ihle
      set c := min S.β (S.node (N n) (m + 1) + h)
      have hc : a + h ≤ c := le_min (by linarith) (by linarith)
      have hs : S.strips (N n) (δ n) (m + 1) =
          S.strips (N n) (δ n) m ⊔ S.strip (N n) (δ n) (m + 1) := by
        simp only [strips]
        rw [Finset.range_add_one, Finset.sup_insert, sup_comm]
      have hst : S.strip (N n) (δ n) (m + 1) = slab (S.stripBase (N n) (δ n) (m + 1)) a c := by
        rw [strip, hmax]
      have hPst : P (S.strip (N n) (δ n) (m + 1)) (slab S.base a c) := hst ▸
        hprod _ (S.node_mem _ hm) _ (hshift n (m + 1)) _ _ hα (by linarith) (min_le_left _ _)
      have hlest : slab S.base a c ≤ S.strip (N n) (δ n) (m + 1) :=
        hst ▸ slab_mono (hbase _ hm) le_rfl le_rfl
      -- the overlap with the last strip is a product over the smaller sublevel set
      have hover : ∀ A, (A = S.stripBase (N n) (δ n) m ∧
            S.stripBase (N n) (δ n) m ≤ S.stripBase (N n) (δ n) (m + 1)) ∨
          (A = S.stripBase (N n) (δ n) (m + 1) ∧
            S.stripBase (N n) (δ n) (m + 1) ≤ S.stripBase (N n) (δ n) m) →
          S.strips (N n) (δ n) m ⊓ S.strip (N n) (δ n) (m + 1) = slab A a (a + h) := by
        intro A hA
        have hAm : A ≤ S.stripBase (N n) (δ n) m ∧ A ≤ S.stripBase (N n) (δ n) (m + 1) := by
          rcases hA with ⟨rfl, hA⟩ | ⟨rfl, hA⟩
          · exact ⟨le_rfl, hA⟩
          · exact ⟨hA, le_rfl⟩
        refine le_antisymm (fun p hp => ?_) (le_inf (fun p hp => ?_) ?_)
        · obtain ⟨hp₁, hp₂⟩ := Opens.mem_inf.1 hp
          obtain ⟨k, hk, hpk⟩ := S.mem_strips.1 hp₁
          rw [hst, mem_slab] at hp₂
          rw [strip, mem_slab, max_lt_iff, lt_min_iff] at hpk
          have hkm : k = m := by
            by_contra hne
            have := S.node_mono (N n) (Nat.succ_le_of_lt (lt_of_le_of_ne hk hne))
            rw [Nat.succ_eq_add_one, S.node_succ] at this
            linarith [hpk.2.2.2, hp₂.2.1]
          subst hkm
          refine mem_slab.2 ⟨?_, hp₂.2.1, by linarith [hpk.2.2.2]⟩
          rcases hA with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact hpk.1
          · exact hp₂.1
        · rw [mem_slab] at hp
          refine S.mem_strips.2 ⟨m, le_rfl, mem_slab.2 ⟨hAm.1 hp.1, max_lt ?_ ?_, lt_min ?_ ?_⟩⟩
            <;> linarith [hp.2.1, hp.2.2]
        · rw [hst]
          exact slab_mono hAm.2 le_rfl hc
      have hPov : P (S.strips (N n) (δ n) m ⊓ S.strip (N n) (δ n) (m + 1))
          (slab S.base a (a + h)) := by
        rcases S.stripBase_nested (hδ n).le (hN n) hm with hle | hle
        · rw [hover _ (Or.inl ⟨rfl, hle⟩)]
          exact hprod _ (S.node_mem _ (m.le_succ.trans hm)) _ (hshift n m) _ _ hα
            (by linarith) (by linarith)
        · rw [hover _ (Or.inr ⟨rfl, hle⟩)]
          exact hprod _ (S.node_mem _ hm) _ (hshift n (m + 1)) _ _ hα (by linarith) (by linarith)
      have hinf : slab S.base S.α (a + h) ⊓ slab S.base a c = slab S.base a (a + h) :=
        le_antisymm (fun p hp => ⟨hp.1.1, hp.2.2.1, hp.1.2.2⟩)
          (le_inf (slab_mono le_rfl hα le_rfl) (slab_mono le_rfl le_rfl hc))
      have hsup : slab S.base S.α (a + h) ⊔ slab S.base a c = slab S.base S.α c := by
        refine le_antisymm (sup_le (slab_mono le_rfl le_rfl hc) (slab_mono le_rfl hα le_rfl))
          fun p hp => ?_
        by_cases hpa : p.2 < a + h
        · exact Or.inl ⟨hp.1, hp.2.1, hpa⟩
        · exact Or.inr ⟨hp.1, by linarith, hp.2.2⟩
      rw [hs, ← hsup]
      exact ⟨hunion _ _ _ _ ihle hlest ih hPst (hinf ▸ hPov), sup_le_sup ihle hlest⟩
  -- the full unions increase to the region
  let A : ℕ → Opens (E × ℝ) := fun n => S.strips (N n) (δ n) (N n + 1)
  have htop : ∀ n, min S.β (S.node (N n) (N n + 1) + S.mesh (N n)) = S.β := fun n => by
    rw [S.node_last]
    exact min_eq_left (by linarith [S.mesh_pos (N n)])
  have hfull : ∀ n, P (A n) (slab S.base S.α S.β) ∧ slab S.base S.α S.β ≤ A n := fun n => by
    have := hfin n (N n + 1) le_rfl
    rwa [htop] at this
  have hmono : Monotone A := monotone_nat_of_le_succ fun n p hp => by
    have hreg := S.mem_region.1 (S.strips_le_region (hδ n).le (hN n) le_rfl hp)
    obtain ⟨k, hk, hp⟩ := S.mem_strips.1 hp
    obtain ⟨hB, hneg, hu, hdist⟩ := (S.mem_strip hk).1 hp
    refine S.mem_strips_of_lt (hδ _).le (hN _) hreg.1 ?_
    have hlip := abs_le.1 (S.lipschitz _ hB _ (Ioo_subset_Icc_self hu) _ (S.node_mem _ hk))
    have hχ := S.χ_nonneg _ hB
    have h₁ : S.M * |p.2 - S.node (N n) k| * S.χ p.1 ≤ δ n / 2 * S.χ p.1 :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hdist.le S.M_nonneg).trans (hN n)) hχ
    have h₂ : δ n * S.χ p.1 ≤ shift (δ n) k * S.χ p.1 :=
      mul_le_mul_of_nonneg_right (shift_mem (hδ n).le k).1 hχ
    have h₃ : δ (n + 1) = δ n / 8 := by simp only [δ, pow_succ]; ring
    have h₄ : 0 ≤ δ n * S.χ p.1 := mul_nonneg (hδ n).le hχ
    simp only [slice] at hneg
    rw [h₃]
    linarith [hlip.2]
  have hsup : ⨆ n, A n = S.region := by
    refine le_antisymm (iSup_le fun n => S.strips_le_region (hδ n).le (hN n) le_rfl) fun p hp => ?_
    obtain ⟨hps, hneg⟩ := S.mem_region.1 hp
    have hlim : Tendsto (fun n => S.f p.2 p.1 + 7 / 2 * δ n * S.χ p.1) atTop
        (𝓝 (S.f p.2 p.1)) := by
      have h0 : Tendsto δ atTop (𝓝 0) := by
        simpa [δ] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
          (by norm_num)).const_mul (S.T / 8)
      simpa using tendsto_const_nhds.add ((h0.const_mul (7 / 2)).mul_const (S.χ p.1))
    obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hneg).exists
    exact Opens.mem_iSup.2 ⟨n, S.mem_strips_of_lt (hδ n).le (hN n) hps hn⟩
  rw [← hsup]
  exact hiSup A _ hmono (fun n => (hfull n).2) fun n => (hfull n).1

end StripFamily

end Microlocal.Estimates
