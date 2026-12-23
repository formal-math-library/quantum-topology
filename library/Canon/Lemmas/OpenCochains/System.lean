/-
Systems of cochains indexed by the open subsets of a space, and gluing of exactness.
-/
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Abel
import Mathlib.Topology.Basic

/-!
# Cochains over the open subsets of a space

A cochain system over a space `B` is a complex `M` of modules with, for every subset `U` of `B`,
the subcomplex of the cochains that *vanish over* `U`, so that `M / vanishing U` plays the role
of the cochains of the part over `U`.  The axioms are those that singular cochains satisfy: two
cochains over `U` and `V` that agree over `U ∩ V` glue, small simplices, and the cochains over an
increasing union of open sets are the compatible families.

Exactness in one degree passes from `U`, `V` and `U ∩ V` to `U ∪ V`, and from the members of an
increasing sequence to its union.  Hence it holds over the whole space as soon as it holds over
every open set contained in a member of a countable open cover.  This replaces the Mayer–Vietoris
sequence and Milnor's limit sequence in proofs by comparison on a cover.

## Main definitions

* `OpenCochains.CochainSystem`: cochain systems.
* `OpenCochains.CochainSystem.IsExactAt`: exactness over a subset in one degree.
* `OpenCochains.CochainSystem.shift`, `OpenCochains.CochainSystem.cone`: the shifted system and
  the cone of a map of degree one between systems.

## Main results

* `OpenCochains.CochainSystem.isExactAt_union`, `OpenCochains.CochainSystem.isExactAt_iUnion`,
  `OpenCochains.CochainSystem.isExactAt_univ`: gluing of exactness.
* `OpenCochains.CochainSystem.exists_cocycle_union`,
  `OpenCochains.CochainSystem.exists_cocycle_iUnion`: gluing of cocycles.
-/

universe u v w

namespace OpenCochains

/-- A complex of modules with the subcomplexes of the cochains vanishing over the subsets of `B`,
with the gluing properties of singular cochains. -/
structure CochainSystem (R : Type w) [CommRing R] (B : Type u) [TopologicalSpace B] where
  /-- The cochains of degree `n`. -/
  M : ℕ → Type v
  [addCommGroup : ∀ n, AddCommGroup (M n)]
  [module : ∀ n, Module R (M n)]
  /-- The differential into degree `n + 1`. -/
  d : ∀ n, M n →ₗ[R] M (n + 1)
  d_d : ∀ n x, d (n + 1) (d n x) = 0
  /-- The cochains vanishing over a subset. -/
  vanish : Set B → ∀ n, Submodule R (M n)
  d_mem : ∀ U n, ∀ x ∈ vanish U n, d n x ∈ vanish U (n + 1)
  mono : ∀ ⦃U V : Set B⦄, U ⊆ V → ∀ n, vanish V n ≤ vanish U n
  /-- A cochain vanishing over `U ∩ V` is the sum of one vanishing over `U` and one over `V`. -/
  exists_add : ∀ U V n, ∀ x ∈ vanish (U ∩ V) n,
    ∃ a ∈ vanish U n, ∃ b ∈ vanish V n, a + b = x
  /-- Small simplices in degree zero. -/
  small_zero : ∀ ⦃U V : Set B⦄, IsOpen U → IsOpen V → ∀ x, x ∈ vanish U 0 → x ∈ vanish V 0 →
    d 0 x ∈ vanish (U ∪ V) 1 → x ∈ vanish (U ∪ V) 0
  /-- Small simplices in positive degree. -/
  small_succ : ∀ ⦃U V : Set B⦄, IsOpen U → IsOpen V → ∀ n x, x ∈ vanish U (n + 1) →
    x ∈ vanish V (n + 1) → d (n + 1) x ∈ vanish (U ∪ V) (n + 2) →
      ∃ y, y ∈ vanish U n ∧ y ∈ vanish V n ∧ x - d n y ∈ vanish (U ∪ V) (n + 1)
  /-- A compatible sequence over an increasing sequence of open sets is given by one cochain. -/
  exists_limit : ∀ V : ℕ → Set B, Monotone V → (∀ k, IsOpen (V k)) → ∀ n (x : ℕ → M n),
    (∀ k, x (k + 1) - x k ∈ vanish (V k) n) → ∃ y, ∀ k, y - x k ∈ vanish (V k) n
  /-- A cochain vanishing over every member of an increasing sequence of open sets vanishes
  over the union. -/
  mem_iUnion : ∀ V : ℕ → Set B, Monotone V → (∀ k, IsOpen (V k)) → ∀ n x,
    (∀ k, x ∈ vanish (V k) n) → x ∈ vanish (⋃ k, V k) n

/-- The cochains of each degree form an abelian group. -/
instance CochainSystem.instAddCommGroupM {R : Type w} [CommRing R] {B : Type u}
    [TopologicalSpace B] (S : CochainSystem.{u, v} R B) (n : ℕ) : AddCommGroup (S.M n) :=
  S.addCommGroup n

/-- The cochains of each degree form a module. -/
instance CochainSystem.instModuleM {R : Type w} [CommRing R] {B : Type u}
    [TopologicalSpace B] (S : CochainSystem.{u, v} R B) (n : ℕ) : Module R (S.M n) :=
  S.module n

variable {R : Type w} [CommRing R] {B : Type u} [TopologicalSpace B]

namespace CochainSystem

variable (S T : CochainSystem.{u, v} R B)

/-- Exactness over `U` in degree `n`: a cochain whose differential vanishes over `U` is, up to a
cochain vanishing over `U`, a differential (and zero in degree `0`). -/
def IsExactAt (U : Set B) : ℕ → Prop
  | 0 => ∀ x : S.M 0, S.d 0 x ∈ S.vanish U 1 → x ∈ S.vanish U 0
  | n + 1 => ∀ x : S.M (n + 1), S.d (n + 1) x ∈ S.vanish U (n + 2) →
      ∃ y : S.M n, x - S.d n y ∈ S.vanish U (n + 1)

variable {S}

/-- Two cochains over `U` and `V` agreeing over `U ∩ V` glue to one over `U ∪ V`, up to the small
simplices. -/
theorem exists_glue {U V : Set B} {n : ℕ} {a b : S.M n} (h : a - b ∈ S.vanish (U ∩ V) n) :
    ∃ c, c - a ∈ S.vanish U n ∧ c - b ∈ S.vanish V n := by
  obtain ⟨p, hp, q, hq, hpq⟩ := S.exists_add U V n _ h
  refine ⟨a - p, by simpa using Submodule.neg_mem _ hp, ?_⟩
  have e : a - p - b = q := by rw [sub_right_comm, ← hpq, add_sub_cancel_left]
  rwa [e]

/-- A cochain with primitives over `U` and over `V` whose difference is exact over `U ∩ V` has
a primitive over `U ∪ V`. -/
theorem exists_primitive_union {U V : Set B} (hU : IsOpen U) (hV : IsOpen V) {n : ℕ}
    (hUV : S.IsExactAt (U ∩ V) n) {x : S.M (n + 1)}
    (hx : S.d (n + 1) x ∈ S.vanish (U ∪ V) (n + 2))
    {a : S.M n} (ha : x - S.d n a ∈ S.vanish U (n + 1))
    {b : S.M n} (hb : x - S.d n b ∈ S.vanish V (n + 1)) :
    ∃ y : S.M n, x - S.d n y ∈ S.vanish (U ∪ V) (n + 1) := by
  have hd : S.d n (a - b) ∈ S.vanish (U ∩ V) (n + 1) := by
    have h := Submodule.sub_mem _ (S.mono Set.inter_subset_right _ hb)
      (S.mono Set.inter_subset_left _ ha)
    rwa [sub_sub_sub_cancel_left, ← map_sub] at h
  obtain ⟨b', hb', hab⟩ : ∃ b', x - S.d n b' ∈ S.vanish V (n + 1) ∧
      a - b' ∈ S.vanish (U ∩ V) n := by
    cases n with
    | zero => exact ⟨b, hb, hUV _ hd⟩
    | succ m =>
      obtain ⟨z, hz⟩ := hUV _ hd
      refine ⟨b + S.d m z, ?_, ?_⟩
      · rwa [map_add, S.d_d, add_zero]
      · rwa [← sub_sub]
  obtain ⟨c, hcU, hcV⟩ := exists_glue hab
  have hxU : x - S.d n c ∈ S.vanish U (n + 1) := by
    have h := Submodule.sub_mem _ ha (S.d_mem U n _ hcU)
    rwa [map_sub, sub_sub, add_sub_cancel] at h
  have hxV : x - S.d n c ∈ S.vanish V (n + 1) := by
    have h := Submodule.sub_mem _ hb' (S.d_mem V n _ hcV)
    rwa [map_sub, sub_sub, add_sub_cancel] at h
  obtain ⟨y, -, -, hy⟩ := S.small_succ hU hV n _ hxU hxV (by rwa [map_sub, S.d_d, sub_zero])
  refine ⟨c + y, ?_⟩
  rwa [map_add, ← sub_sub]

/-- Exactness over two open sets, and over their intersection in the degree below, gives
exactness over the union. -/
theorem isExactAt_union {U V : Set B} (hU : IsOpen U) (hV : IsOpen V) :
    ∀ n, S.IsExactAt U n → S.IsExactAt V n → (∀ m, m + 1 = n → S.IsExactAt (U ∩ V) m) →
      S.IsExactAt (U ∪ V) n
  | 0, h₁, h₂, _ => fun x hx =>
    S.small_zero hU hV x (h₁ x (S.mono Set.subset_union_left _ hx))
      (h₂ x (S.mono Set.subset_union_right _ hx)) hx
  | n + 1, h₁, h₂, h => fun x hx => by
    obtain ⟨a, ha⟩ := h₁ x (S.mono Set.subset_union_left _ hx)
    obtain ⟨b, hb⟩ := h₂ x (S.mono Set.subset_union_right _ hx)
    exact exists_primitive_union hU hV (h n rfl) hx ha hb

/-- A cochain with a primitive over every member of an increasing sequence of open sets, over
which exactness holds in the degree below, has a primitive over the union. -/
theorem exists_primitive_iUnion {V : ℕ → Set B} (hm : Monotone V) (hV : ∀ k, IsOpen (V k))
    {n : ℕ} (hex : ∀ k, S.IsExactAt (V k) n) {x : S.M (n + 1)} (a : ℕ → S.M n)
    (ha : ∀ k, x - S.d n (a k) ∈ S.vanish (V k) (n + 1)) :
    ∃ y : S.M n, x - S.d n y ∈ S.vanish (⋃ k, V k) (n + 1) := by
  classical
  have step : ∀ k (p : S.M n), x - S.d n p ∈ S.vanish (V k) (n + 1) →
      ∃ q, x - S.d n q ∈ S.vanish (V (k + 1)) (n + 1) ∧ q - p ∈ S.vanish (V k) n := by
    intro k p hp
    have hd : S.d n (a (k + 1) - p) ∈ S.vanish (V k) (n + 1) := by
      have h := Submodule.sub_mem _ hp (S.mono (hm k.le_succ) _ (ha (k + 1)))
      rwa [sub_sub_sub_cancel_left, ← map_sub] at h
    cases n with
    | zero => exact ⟨a (k + 1), ha _, hex k _ hd⟩
    | succ m =>
      obtain ⟨z, hz⟩ := hex k _ hd
      refine ⟨a (k + 1) - S.d m z, ?_, ?_⟩
      · rw [map_sub, S.d_d, sub_zero]
        exact ha _
      · rwa [sub_right_comm]
  choose q hq hq' using step
  let s : ∀ k, {p : S.M n // x - S.d n p ∈ S.vanish (V k) (n + 1)} := fun k =>
    Nat.rec ⟨a 0, ha 0⟩ (fun k p => ⟨q k p.1 p.2, hq k p.1 p.2⟩) k
  obtain ⟨y, hy⟩ := S.exists_limit V hm hV n (fun k => (s k).1) fun k => hq' k (s k).1 (s k).2
  refine ⟨y, S.mem_iUnion V hm hV _ _ fun k => ?_⟩
  have h := Submodule.sub_mem _ (s k).2 (S.d_mem _ n _ (hy k))
  rwa [map_sub, sub_sub, add_sub_cancel] at h

/-- Exactness over the members of an increasing sequence of open sets, in this degree and in the
one below, gives exactness over the union. -/
theorem isExactAt_iUnion {V : ℕ → Set B} (hm : Monotone V) (hV : ∀ k, IsOpen (V k)) :
    ∀ n, (∀ k, S.IsExactAt (V k) n) → (∀ m, m + 1 = n → ∀ k, S.IsExactAt (V k) m) →
      S.IsExactAt (⋃ k, V k) n
  | 0, h, _ => fun x hx =>
    S.mem_iUnion V hm hV 0 x fun k => h k x (S.mono (Set.subset_iUnion V k) _ hx)
  | n + 1, h, h' => fun x hx => by
    choose a ha using fun k => h k x (S.mono (Set.subset_iUnion V k) _ hx)
    exact exists_primitive_iUnion hm hV (h' n rfl) a ha

/-- A property of open sets closed under two-set unions with a good intersection and under
increasing unions holds for the whole space if it holds below the members of a countable open
cover. -/
theorem property_univ {P : Set B → Prop}
    (hunion : ∀ ⦃U V⦄, IsOpen U → IsOpen V → P U → P V → P (U ∩ V) → P (U ∪ V))
    (hseq : ∀ V : ℕ → Set B, Monotone V → (∀ k, IsOpen (V k)) → (∀ k, P (V k)) → P (⋃ k, V k))
    {U : ℕ → Set B} (hU : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = Set.univ)
    (hloc : ∀ i (W : Set B), IsOpen W → W ⊆ U i → P W) : P Set.univ := by
  have fin : ∀ k (W : Set B), IsOpen W → W ⊆ ⋃ i, ⋃ (_ : i < k + 1), U i → P W := by
    intro k
    induction k with
    | zero =>
      intro W hW h
      exact hloc 0 W hW fun x hx => by simpa using h hx
    | succ k ih =>
      intro W hW h
      have hopen : IsOpen (⋃ i, ⋃ (_ : i < k + 1), U i) :=
        isOpen_iUnion fun i => isOpen_iUnion fun _ => hU i
      have e : W = W ∩ (⋃ i, ⋃ (_ : i < k + 1), U i) ∪ W ∩ U (k + 1) := by
        refine Set.Subset.antisymm (fun x hx => ?_)
          (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
        obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 (h hx)
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact Or.inl ⟨hx, Set.mem_iUnion₂.2 ⟨i, hi, hxi⟩⟩
        · exact Or.inr ⟨hx, hxi⟩
      rw [e]
      exact hunion (hW.inter hopen) (hW.inter (hU _))
        (ih _ (hW.inter hopen) Set.inter_subset_right)
        (hloc _ _ (hW.inter (hU _)) Set.inter_subset_right)
        (hloc _ _ ((hW.inter hopen).inter (hW.inter (hU _)))
          fun _ hx => hx.2.2)
  have hmono : Monotone fun k => ⋃ i, ⋃ (_ : i < k + 1), U i := fun k l hkl =>
    Set.iUnion₂_mono' fun i hi => ⟨i, by omega, subset_rfl⟩
  have hopen : ∀ k, IsOpen (⋃ i, ⋃ (_ : i < k + 1), U i) := fun k =>
    isOpen_iUnion fun i => isOpen_iUnion fun _ => hU i
  have e : (⋃ k, ⋃ i, ⋃ (_ : i < k + 1), U i) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcover.symm ▸ Set.mem_univ x : x ∈ ⋃ i, U i)
    exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion₂.2 ⟨i, i.lt_succ_self, hi⟩⟩
  rw [← e]
  exact hseq _ hmono hopen fun k => fin k _ (hopen k) subset_rfl

/-- **Local to global.**  Exactness in the degrees up to `n` over every open set contained in a
member of a countable open cover gives exactness in these degrees over the whole space. -/
theorem isExactAt_univ {U : ℕ → Set B} (hU : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = Set.univ)
    {n : ℕ} (hloc : ∀ i (W : Set B), IsOpen W → W ⊆ U i → ∀ m ≤ n, S.IsExactAt W m) :
    ∀ m ≤ n, S.IsExactAt Set.univ m := by
  refine property_univ (P := fun W => ∀ m ≤ n, S.IsExactAt W m)
    (fun U V hU hV h₁ h₂ h m hm => ?_) (fun V hmV hV h m hm => ?_) hU hcover hloc
  · exact isExactAt_union hU hV m (h₁ m hm) (h₂ m hm) fun k hk => h k (by omega)
  · exact isExactAt_iUnion hmV hV m (fun k => h k m hm) fun j hj k => h k j (by omega)

/-- Cocycles over two open sets whose difference is exact over the intersection glue to a cocycle
over the union, which differs from each by a differential. -/
theorem exists_cocycle_union {U V : Set B} (hU : IsOpen U) (hV : IsOpen V) {n : ℕ}
    {a b : S.M (n + 1)} (ha : S.d (n + 1) a ∈ S.vanish U (n + 2))
    (hb : S.d (n + 1) b ∈ S.vanish V (n + 2)) {z : S.M n}
    (hab : a - b - S.d n z ∈ S.vanish (U ∩ V) (n + 1)) :
    ∃ x, S.d (n + 1) x ∈ S.vanish (U ∪ V) (n + 2) ∧ x - a ∈ S.vanish U (n + 1) ∧
      x - (b + S.d n z) ∈ S.vanish V (n + 1) := by
  obtain ⟨c, hcU, hcV⟩ := exists_glue (a := a) (b := b + S.d n z) (by rwa [← sub_sub])
  have hdU : S.d (n + 1) c ∈ S.vanish U (n + 2) := by
    have h := Submodule.add_mem _ (S.d_mem U _ _ hcU) ha
    rwa [map_sub, sub_add_cancel] at h
  have hdV : S.d (n + 1) c ∈ S.vanish V (n + 2) := by
    have h := Submodule.add_mem _ (S.d_mem V _ _ hcV) hb
    rwa [map_sub, map_add, S.d_d, add_zero, sub_add_cancel] at h
  obtain ⟨y, hyU, hyV, hy⟩ := S.small_succ hU hV (n + 1) _ hdU hdV
    (by rw [S.d_d]; exact Submodule.zero_mem _)
  refine ⟨c - y, by rwa [map_sub], ?_, ?_⟩
  · rw [sub_right_comm]
    exact Submodule.sub_mem _ hcU hyU
  · rw [sub_right_comm]
    exact Submodule.sub_mem _ hcV hyV

/-- Cocycles over an increasing sequence of open sets, each next one differing from the one
before by a differential, glue to a cocycle over the union. -/
theorem exists_cocycle_iUnion {V : ℕ → Set B} (hm : Monotone V) (hV : ∀ k, IsOpen (V k))
    {n : ℕ} (a : ℕ → S.M (n + 1)) (ha : ∀ k, S.d (n + 1) (a k) ∈ S.vanish (V k) (n + 2))
    (hab : ∀ k, ∃ z, a (k + 1) - a k - S.d n z ∈ S.vanish (V k) (n + 1)) :
    ∃ x, S.d (n + 1) x ∈ S.vanish (⋃ k, V k) (n + 2) ∧
      ∀ k, ∃ z, x - a k - S.d n z ∈ S.vanish (V k) (n + 1) := by
  choose z hz using hab
  let w : ℕ → S.M n := fun k => ∑ i ∈ Finset.range k, z i
  obtain ⟨x, hx⟩ := S.exists_limit V hm hV (n + 1) (fun k => a k - S.d n (w k)) fun k => by
    have e : a (k + 1) - S.d n (w (k + 1)) - (a k - S.d n (w k)) =
        a (k + 1) - a k - S.d n (z k) := by
      simp only [w, Finset.sum_range_succ, map_add]
      abel
    rw [e]
    exact hz k
  refine ⟨x, S.mem_iUnion V hm hV _ _ fun k => ?_, fun k => ⟨-w k, ?_⟩⟩
  · have h := Submodule.add_mem _ (S.d_mem _ _ _ (hx k)) (ha k)
    rwa [map_sub, map_sub, S.d_d, sub_zero, sub_add_cancel] at h
  · have h := hx k
    rwa [map_neg, sub_neg_eq_add, sub_add]

variable (S)

/-- The system shifted by one degree: in degree `n + 1` the cochains of degree `n`, and in degree
`0` cochains that vanish over every set. -/
def shift : CochainSystem.{u, v} R B where
  M n := S.M (n - 1)
  d n := match n with
    | 0 => 0
    | m + 1 => S.d m
  d_d n x := by
    cases n with
    | zero => exact map_zero _
    | succ m => exact S.d_d m x
  vanish U n := match n with
    | 0 => ⊤
    | m + 1 => S.vanish U m
  d_mem U n x hx := by
    cases n with
    | zero => exact Submodule.zero_mem _
    | succ m => exact S.d_mem U m x hx
  mono U V h n := by
    cases n with
    | zero => exact le_rfl
    | succ m => exact S.mono h m
  exists_add U V n x hx := by
    cases n with
    | zero => exact ⟨x, trivial, 0, trivial, add_zero x⟩
    | succ m => exact S.exists_add U V m x hx
  small_zero _ _ _ _ _ _ _ _ := trivial
  small_succ U V hU hV n x h₁ h₂ h₃ := by
    cases n with
    | zero =>
      exact ⟨0, trivial, trivial, by simpa using S.small_zero hU hV x h₁ h₂ h₃⟩
    | succ m => exact S.small_succ hU hV m x h₁ h₂ h₃
  exists_limit V hm hV n x hx := by
    cases n with
    | zero => exact ⟨0, fun _ => trivial⟩
    | succ m => exact S.exists_limit V hm hV m x hx
  mem_iUnion V hm hV n x hx := by
    cases n with
    | zero => trivial
    | succ m => exact S.mem_iUnion V hm hV m x hx

/-- A map of degree one between two systems: linear maps commuting with the differentials and
keeping the cochains vanishing over each set. -/
structure Hom where
  /-- The map from degree `n` to degree `n + 1`. -/
  app : ∀ n, S.M n →ₗ[R] T.M (n + 1)
  d_app : ∀ n x, T.d (n + 1) (app n x) = app (n + 1) (S.d n x)
  app_mem : ∀ U n, ∀ x ∈ S.vanish U n, app n x ∈ T.vanish U (n + 1)

variable {S T}

/-- The cone of a map of degree one: pairs `(a, b)` with the differential
`(a, b) ↦ (da, f a - db)`. -/
def cone (f : Hom S T) : CochainSystem.{u, v} R B where
  M n := S.M n × T.M n
  d n := ((S.d n).comp (LinearMap.fst R (S.M n) (T.M n))).prod
    ((f.app n).comp (LinearMap.fst R (S.M n) (T.M n)) -
      (T.d n).comp (LinearMap.snd R (S.M n) (T.M n)))
  d_d n x := by
    refine Prod.ext (S.d_d n x.1) ?_
    change f.app (n + 1) (S.d n x.1) - T.d (n + 1) (f.app n x.1 - T.d n x.2) = 0
    rw [map_sub, T.d_d, sub_zero, f.d_app, sub_self]
  vanish U n := (S.vanish U n).prod (T.vanish U n)
  d_mem U n x hx :=
    ⟨S.d_mem U n _ hx.1, Submodule.sub_mem _ (f.app_mem U n _ hx.1) (T.d_mem U n _ hx.2)⟩
  mono _ _ h n := Submodule.prod_mono (S.mono h n) (T.mono h n)
  exists_add U V n x hx := by
    obtain ⟨a, ha, a', ha', e⟩ := S.exists_add U V n _ hx.1
    obtain ⟨b, hb, b', hb', e'⟩ := T.exists_add U V n _ hx.2
    exact ⟨(a, b), ⟨ha, hb⟩, (a', b'), ⟨ha', hb'⟩, Prod.ext e e'⟩
  small_zero U V hU hV x h₁ h₂ h₃ := by
    have ha := S.small_zero hU hV x.1 h₁.1 h₂.1 h₃.1
    refine ⟨ha, T.small_zero hU hV x.2 h₁.2 h₂.2 ?_⟩
    have h := Submodule.sub_mem _ (f.app_mem _ _ _ ha) h₃.2
    change f.app 0 x.1 - (f.app 0 x.1 - T.d 0 x.2) ∈ _ at h
    rwa [sub_sub_cancel] at h
  small_succ U V hU hV n x h₁ h₂ h₃ := by
    obtain ⟨y, hy₁, hy₂, hy⟩ := S.small_succ hU hV n x.1 h₁.1 h₂.1 h₃.1
    have hd : T.d (n + 1) (x.2 - f.app n y) ∈ T.vanish (U ∪ V) (n + 2) := by
      have h := Submodule.sub_mem _ (f.app_mem _ _ _ hy) h₃.2
      change f.app (n + 1) (x.1 - S.d n y) - (f.app (n + 1) x.1 - T.d (n + 1) x.2) ∈ _ at h
      rwa [map_sub, sub_sub_sub_cancel_left, ← f.d_app, ← map_sub] at h
    obtain ⟨z, hz₁, hz₂, hz⟩ := T.small_succ hU hV n _
      (Submodule.sub_mem _ h₁.2 (f.app_mem _ _ _ hy₁))
      (Submodule.sub_mem _ h₂.2 (f.app_mem _ _ _ hy₂)) hd
    refine ⟨(y, -z), ⟨hy₁, Submodule.neg_mem _ hz₁⟩, ⟨hy₂, Submodule.neg_mem _ hz₂⟩, hy, ?_⟩
    change x.2 - (f.app n y - T.d n (-z)) ∈ _
    rwa [map_neg, sub_neg_eq_add, ← sub_sub]
  exists_limit V hm hV n x hx := by
    obtain ⟨a, ha⟩ := S.exists_limit V hm hV n (fun k => (x k).1) fun k => (hx k).1
    obtain ⟨b, hb⟩ := T.exists_limit V hm hV n (fun k => (x k).2) fun k => (hx k).2
    exact ⟨(a, b), fun k => ⟨ha k, hb k⟩⟩
  mem_iUnion V hm hV n x hx :=
    ⟨S.mem_iUnion V hm hV n _ fun k => (hx k).1, T.mem_iUnion V hm hV n _ fun k => (hx k).2⟩

end CochainSystem

end OpenCochains
