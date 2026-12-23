/-
Chains on tuples of vertices and acyclicity of families of faces.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.OfFn
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Order.UpperLower.Basic

/-!
# Chains on tuples of vertices

For a type `V` of vertices, an abstract simplicial complex is handled through its set
`K : Set (Finset V)` of faces, the empty face included, closed under taking subsets
(`IsLowerSet K`). Its augmented ordered chain complex lives in the one module `List V →₀ ℤ`: a
list of length `k` is a chain of degree `k - 1`, and the empty list spans degree `-1`.

`Acyclic K m` says that the reduced homology of `K` vanishes in all degrees `≤ m - 2`. So
`Acyclic K 1` says that `K` has a vertex, and a complex is `d`-acyclic when `Acyclic K (d + 2)`.

## Main results

* `exists_carried_homotopy`: two chain maps with a common carrier are chain homotopic.
* `Acyclic.of_cone`, `acyclic_simplexBoundary`: cones and boundaries of simplices.
* `Acyclic.union`, `exists_bd_of_union`: the two halves of Mayer–Vietoris.
* `Acyclic.image`: acyclicity is invariant under injective relabelling.
-/

namespace StableMappingClass.Acyclic

variable {V W : Type*}

/-- The cone on a chain with apex `a`: prefix `a` to every list. -/
noncomputable def cone (a : V) : (List V →₀ ℤ) →ₗ[ℤ] (List V →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ (List.cons a)

/-- The boundary of a single list, by recursion on its first vertex. -/
noncomputable def bdList : List V → (List V →₀ ℤ)
  | [] => 0
  | a :: l => Finsupp.single l 1 - cone a (bdList l)

/-- The boundary of a chain. -/
noncomputable def bd : (List V →₀ ℤ) →ₗ[ℤ] (List V →₀ ℤ) :=
  Finsupp.linearCombination ℤ bdList

/-- The cone sends a list to the list with the apex in front. -/
@[simp] theorem cone_single (a : V) (l : List V) (r : ℤ) :
    cone a (Finsupp.single l r) = Finsupp.single (a :: l) r :=
  Finsupp.mapDomain_single

/-- The boundary of a single list. -/
theorem bd_single (l : List V) (r : ℤ) : bd (Finsupp.single l r) = r • bdList l :=
  Finsupp.linearCombination_single _ _ _

/-- The boundary of the empty list is zero. -/
@[simp] theorem bd_single_nil (r : ℤ) : bd (Finsupp.single ([] : List V) r) = 0 := by
  simp [bd_single, bdList]

/-- The boundary formula of a cone. -/
theorem bd_cone (a : V) (x : List V →₀ ℤ) : bd (cone a x) = x - cone a (bd x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | single l r =>
    simp only [cone_single, bd_single, bdList, smul_sub, Finsupp.smul_single, smul_eq_mul,
      mul_one, map_smul]

/-- The boundary squares to zero. -/
@[simp] theorem bd_bd (x : List V →₀ ℤ) : bd (bd x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single l r =>
    rw [bd_single, map_smul]
    suffices h : bd (bdList l) = 0 by simp [h]
    induction l with
    | nil => simp [bdList]
    | cons a l ih => simp [bdList, bd_cone, bd_single, ih]

/-- Two linear maps on chains agree when they agree on lists. -/
theorem hom_ext {M : Type*} [AddCommGroup M] {f g : (List V →₀ ℤ) →ₗ[ℤ] M}
    (h : ∀ l, f (Finsupp.single l 1) = g (Finsupp.single l 1)) : f = g :=
  Finsupp.lhom_ext fun l r => by
    rw [← smul_eq_mul r 1 |>.trans (mul_one r), ← Finsupp.smul_single, map_smul, map_smul, h]

/-- A linear map sends the chains on a set of lists into a submodule when it sends each list
there. -/
theorem map_mem {M : Type*} [AddCommGroup M] {S : Set (List V)} {N : Submodule ℤ M}
    (f : (List V →₀ ℤ) →ₗ[ℤ] M) (h : ∀ l ∈ S, f (Finsupp.single l 1) ∈ N)
    {x : List V →₀ ℤ} (hx : x ∈ Finsupp.supported ℤ ℤ S) : f x ∈ N := by
  have hs : Finsupp.supported ℤ ℤ S ≤ N.comap f := by
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    exact h l hl
  exact hs hx

/-- Two linear maps agree on the chains on a set of lists when they agree on each list. -/
theorem map_congr {M : Type*} [AddCommGroup M] {S : Set (List V)}
    {f g : (List V →₀ ℤ) →ₗ[ℤ] M}
    (h : ∀ l ∈ S, f (Finsupp.single l 1) = g (Finsupp.single l 1))
    {x : List V →₀ ℤ} (hx : x ∈ Finsupp.supported ℤ ℤ S) : f x = g x := by
  have : (f - g) x ∈ (⊥ : Submodule ℤ M) :=
    map_mem (f - g) (fun l hl => by simp [h l hl]) hx
  simpa [sub_eq_zero] using this

/-- The cone on chains on `S` lies on `T` when prefixing the apex sends `S` into `T`. -/
theorem cone_mem {S T : Set (List V)} {a : V} (h : ∀ l ∈ S, a :: l ∈ T) {x : List V →₀ ℤ}
    (hx : x ∈ Finsupp.supported ℤ ℤ S) : cone a x ∈ Finsupp.supported ℤ ℤ T :=
  map_mem _ (fun l hl => by simpa using Finsupp.single_mem_supported ℤ 1 (h l hl)) hx

/-- Every list in the boundary of `l` is one shorter and has only vertices of `l`. -/
theorem bdList_mem (l : List V) :
    bdList l ∈ Finsupp.supported ℤ ℤ {t : List V | t.length + 1 = l.length ∧ t.Sublist l} := by
  induction l with
  | nil => exact zero_mem _
  | cons a l ih =>
    refine sub_mem (Finsupp.single_mem_supported ℤ 1 ⟨rfl, List.sublist_cons_self a l⟩) ?_
    refine cone_mem (fun t ht => ?_) ih
    exact ⟨by simpa using ht.1, ht.2.cons_cons a⟩

/-- The chains of length `k` on `K`: those supported on lists of length `k` whose vertices form
a face. -/
noncomputable def chainsOn [DecidableEq V] (K : Set (Finset V)) (k : ℕ) :
    Submodule ℤ (List V →₀ ℤ) :=
  Finsupp.supported ℤ ℤ {l | l.length = k ∧ l.toFinset ∈ K}

variable [DecidableEq V]

/-- A list is a chain on `K` when its vertices form a face. -/
theorem single_mem_chainsOn {K : Set (Finset V)} {l : List V} {k : ℕ} (r : ℤ)
    (hk : l.length = k) (hl : l.toFinset ∈ K) : Finsupp.single l r ∈ chainsOn K k :=
  Finsupp.single_mem_supported ℤ r ⟨hk, hl⟩

/-- The lists in the support of a chain on `K` have faces as vertex sets. -/
theorem of_mem_support {K : Set (Finset V)} {k : ℕ} {x : List V →₀ ℤ} (hx : x ∈ chainsOn K k)
    {l : List V} (hl : l ∈ x.support) : l.length = k ∧ l.toFinset ∈ K :=
  (Finsupp.mem_supported ℤ x).1 hx hl

/-- Membership of a chain in the chains on `K`, list by list. -/
theorem mem_chainsOn {K : Set (Finset V)} {k : ℕ} {x : List V →₀ ℤ} :
    x ∈ chainsOn K k ↔ ∀ l ∈ x.support, l.length = k ∧ l.toFinset ∈ K :=
  Finsupp.mem_supported ℤ x

/-- Chains on a smaller family are chains on a larger one. -/
theorem chainsOn_mono {K L : Set (Finset V)} (h : K ⊆ L) (k : ℕ) :
    chainsOn K k ≤ chainsOn L k :=
  Finsupp.supported_mono fun _ hl => ⟨hl.1, h hl.2⟩

/-- A chain lying on both of two families lies on their intersection. -/
theorem mem_chainsOn_inter {A B : Set (Finset V)} {k : ℕ} {x : List V →₀ ℤ}
    (ha : x ∈ chainsOn A k) (hb : x ∈ chainsOn B k) : x ∈ chainsOn (A ∩ B) k :=
  mem_chainsOn.2 fun _ hl =>
    ⟨(of_mem_support ha hl).1, (of_mem_support ha hl).2, (of_mem_support hb hl).2⟩

/-- A chain on a union splits into chains on the two parts. -/
theorem exists_add_of_mem_union {A B : Set (Finset V)} {k : ℕ} {x : List V →₀ ℤ}
    (hx : x ∈ chainsOn (A ∪ B) k) :
    ∃ a ∈ chainsOn A k, ∃ b ∈ chainsOn B k, a + b = x := by
  classical
  refine ⟨x.filter (fun l => l.toFinset ∈ A), mem_chainsOn.2 fun l hl => ?_,
    x.filter (fun l => ¬ l.toFinset ∈ A), mem_chainsOn.2 fun l hl => ?_,
    Finsupp.filter_add_filter_not x _⟩
  · rw [Finsupp.support_filter, Finset.mem_filter] at hl
    exact ⟨(of_mem_support hx hl.1).1, hl.2⟩
  · rw [Finsupp.support_filter, Finset.mem_filter] at hl
    exact ⟨(of_mem_support hx hl.1).1, (of_mem_support hx hl.1).2.resolve_left hl.2⟩

/-- The boundary of chains on a complex are chains on it, one shorter. -/
theorem bd_mem {K : Set (Finset V)} (hK : IsLowerSet K) {k : ℕ} {x : List V →₀ ℤ}
    (hx : x ∈ chainsOn K (k + 1)) : bd x ∈ chainsOn K k := by
  refine map_mem bd (fun l hl => ?_) hx
  rw [bd_single, one_smul]
  refine Finsupp.supported_mono ?_ (bdList_mem l)
  exact fun t ht => ⟨by have := ht.1; have := hl.1; omega,
    hK (fun v hv => List.mem_toFinset.2 (ht.2.subset (List.mem_toFinset.1 hv))) hl.2⟩

/-- The cone on chains on `K` is a chain on `L` when adding the apex sends `K` into `L`. -/
theorem cone_mem_chainsOn {K L : Set (Finset V)} {a : V} (h : ∀ s ∈ K, insert a s ∈ L) {k : ℕ}
    {x : List V →₀ ℤ} (hx : x ∈ chainsOn K k) : cone a x ∈ chainsOn L (k + 1) := by
  refine cone_mem (fun l hl => ?_) hx
  exact ⟨by simp [hl.1], by simpa [List.toFinset_cons] using h _ hl.2⟩

/-- The boundary of chains of length zero vanishes. -/
theorem bd_eq_zero_of_mem_zero {K : Set (Finset V)} {x : List V →₀ ℤ}
    (hx : x ∈ chainsOn K 0) : bd x = 0 :=
  map_congr (g := 0) (fun l hl => by simp [List.length_eq_zero_iff.1 hl.1]) hx

/-- `Acyclic K m`: every cycle of length less than `m` is a boundary, that is, the reduced
homology of `K` vanishes in all degrees `≤ m - 2`. -/
def _root_.StableMappingClass.Acyclic (K : Set (Finset V)) (m : ℕ) : Prop :=
  ∀ k, k < m → ∀ z ∈ chainsOn K k, bd z = 0 → ∃ y ∈ chainsOn K (k + 1), bd y = z

/-- Every family is acyclic to length zero. -/
theorem acyclic_zero (K : Set (Finset V)) : Acyclic K 0 := fun _ hk => absurd hk (by omega)

/-- Acyclicity to a length gives it to all smaller lengths. -/
theorem mono {K : Set (Finset V)} {m n : ℕ} (h : Acyclic K n) (hmn : m ≤ n) : Acyclic K m :=
  fun k hk => h k (by omega)

/-- A complex that is acyclic to a positive length and has the empty face has a vertex. -/
theorem exists_vertex {K : Set (Finset V)} {m : ℕ} (h : Acyclic K m) (hm : 0 < m)
    (h₀ : (∅ : Finset V) ∈ K) : ∃ a, ({a} : Finset V) ∈ K := by
  obtain ⟨y, hy, hbd⟩ := h 0 hm (Finsupp.single [] 1)
    (single_mem_chainsOn 1 rfl (by simpa using h₀)) (by simp)
  have hne : y.support.Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hc
    rw [hc, map_zero] at hbd
    exact Finsupp.single_ne_zero.2 one_ne_zero hbd.symm
  obtain ⟨l, hl⟩ := hne
  obtain ⟨hlen, hK⟩ := of_mem_support hy hl
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hlen
  exact ⟨a, by simpa using hK⟩

/-- A cone is acyclic in all lengths. -/
theorem of_cone {K : Set (Finset V)} {a : V} (h : ∀ s ∈ K, insert a s ∈ K) (m : ℕ) :
    Acyclic K m := fun k _ z hz hbd =>
  ⟨cone a z, cone_mem_chainsOn h hz,
    by rw [bd_cone, hbd, map_zero, sub_zero]⟩

/-- The boundary of a simplex with `c` vertices is acyclic to length `c - 1`. -/
theorem acyclic_simplexBoundary (σ : Finset V) : Acyclic {s | s ⊂ σ} (σ.card - 1) := by
  intro k hk z hz hbd
  obtain ⟨a, ha⟩ : σ.Nonempty := Finset.card_pos.1 (by omega)
  refine ⟨cone a z, cone_mem (S := {l | l.length = k ∧ l.toFinset ∈ {s | s ⊂ σ}})
    (fun l hl => ?_) hz, by rw [bd_cone, hbd, map_zero, sub_zero]⟩
  refine ⟨by simp [hl.1], ?_⟩
  refine Finset.ssubset_iff_subset_ne.2 ⟨?_, fun he => ?_⟩
  · simpa [List.toFinset_cons, Finset.insert_subset_iff] using ⟨ha, hl.2.1⟩
  · have := List.toFinset_card_le (a :: l)
    rw [he] at this
    simp only [List.length_cons, hl.1] at this
    omega

/-- First half of Mayer–Vietoris: a union is acyclic when its parts are and their intersection
is acyclic to one length less. -/
theorem union {A B : Set (Finset V)} {m : ℕ} (hA : IsLowerSet A) (hB : IsLowerSet B)
    (hAm : Acyclic A m) (hBm : Acyclic B m) (hI : Acyclic (A ∩ B) (m - 1)) :
    Acyclic (A ∪ B) m := by
  intro k hk z hz hbd
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_of_mem_union hz
  rw [map_add] at hbd
  have hw : ∃ w ∈ chainsOn (A ∩ B) k, bd w = bd a := by
    rcases k with _ | j
    · exact ⟨0, zero_mem _, by simp [bd_eq_zero_of_mem_zero ha]⟩
    · refine hI j (by omega) _ (mem_chainsOn_inter (bd_mem hA ha) ?_) (bd_bd a)
      rw [eq_neg_of_add_eq_zero_left hbd]
      exact neg_mem (bd_mem hB hb)
  obtain ⟨w, hw, hwa⟩ := hw
  obtain ⟨p, hp, hpa⟩ := hAm k hk (a - w)
    (sub_mem ha (chainsOn_mono Set.inter_subset_left _ hw)) (by simp [hwa])
  obtain ⟨q, hq, hqb⟩ := hBm k hk (b + w)
    (add_mem hb (chainsOn_mono Set.inter_subset_right _ hw))
    (by rw [map_add, hwa, add_comm]; exact hbd)
  exact ⟨p + q, add_mem (chainsOn_mono Set.subset_union_left _ hp)
    (chainsOn_mono Set.subset_union_right _ hq), by rw [map_add, hpa, hqb]; abel⟩

/-- A cycle on `A` that bounds on `A ∪ B` bounds on `A` when `A ∩ B` is acyclic in its
length. -/
theorem exists_bd_of_union {A B : Set (Finset V)} {m k : ℕ} (hA : IsLowerSet A)
    (hB : IsLowerSet B) (hI : Acyclic (A ∩ B) m) (hk : k < m) {z : List V →₀ ℤ}
    (hz : z ∈ chainsOn A k) {y : List V →₀ ℤ} (hy : y ∈ chainsOn (A ∪ B) (k + 1))
    (hyz : bd y = z) : ∃ x ∈ chainsOn A (k + 1), bd x = z := by
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_of_mem_union hy
  rw [map_add] at hyz
  have hbA : bd b ∈ chainsOn A k := by
    rw [eq_sub_of_add_eq' hyz]
    exact sub_mem hz (bd_mem hA ha)
  obtain ⟨w, hw, hwb⟩ := hI k hk _ (mem_chainsOn_inter hbA (bd_mem hB hb)) (bd_bd b)
  exact ⟨a + w, add_mem ha (chainsOn_mono Set.inter_subset_left _ hw),
    by rw [map_add, hwb, hyz]⟩

omit [DecidableEq V] in
/-- Two chain maps that agree on the empty list and send every list to chains carried by a
nonempty finite set of vertices depending monotonically on the list are chain homotopic, by a
homotopy carried in the same way. The vertex sets live over any type of target vertices. -/
theorem exists_carried_homotopy [DecidableEq W] (P Q : (List V →₀ ℤ) →ₗ[ℤ] (List W →₀ ℤ))
    (C : List V → Finset W)
    (hP : ∀ x, bd (P x) = P (bd x)) (hQ : ∀ x, bd (Q x) = Q (bd x))
    (hnil : P (Finsupp.single [] 1) = Q (Finsupp.single [] 1))
    (hne : ∀ l, l ≠ [] → (C l).Nonempty)
    (hmono : ∀ l t : List V, t ⊆ l → C t ⊆ C l)
    (hPC : ∀ l, P (Finsupp.single l 1) ∈ chainsOn {s | s ⊆ C l} l.length)
    (hQC : ∀ l, Q (Finsupp.single l 1) ∈ chainsOn {s | s ⊆ C l} l.length) :
    ∃ H : (List V →₀ ℤ) →ₗ[ℤ] (List W →₀ ℤ),
      (∀ l, H (Finsupp.single l 1) ∈ chainsOn {s | s ⊆ C l} (l.length + 1)) ∧
      ∀ x, bd (H x) + H (bd x) = P x - Q x := by
  classical
  let step : ((List V →₀ ℤ) →ₗ[ℤ] (List W →₀ ℤ)) → List V → (List W →₀ ℤ) := fun G l =>
    if h : (C l).Nonempty then cone h.choose
      (P (Finsupp.single l 1) - Q (Finsupp.single l 1) - G (bd (Finsupp.single l 1)))
    else 0
  let Hn : ℕ → (List V →₀ ℤ) →ₗ[ℤ] (List W →₀ ℤ) := fun n =>
    Nat.rec 0 (fun _ G => Finsupp.linearCombination ℤ (step G)) n
  let H : (List V →₀ ℤ) →ₗ[ℤ] (List W →₀ ℤ) :=
    Finsupp.linearCombination ℤ fun l => Hn l.length (Finsupp.single l 1)
  have hH : ∀ l, H (Finsupp.single l 1) = Hn l.length (Finsupp.single l 1) := fun l =>
    (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)
  have hsucc : ∀ n l, l.length = n + 1 →
      H (Finsupp.single l 1) = step H l := by
    intro n l hl
    rw [hH, hl]
    change Finsupp.linearCombination ℤ (step (Hn n)) _ = _
    rw [Finsupp.linearCombination_single, one_smul]
    have : Hn n (bd (Finsupp.single l 1)) = H (bd (Finsupp.single l 1)) :=
      map_congr (S := {t | t.length + 1 = l.length ∧ t.Sublist l})
        (fun t ht => by rw [hH, show t.length = n by have := ht.1; omega])
        (by rw [bd_single, one_smul]; exact bdList_mem l)
    simp only [step, this]
  suffices main : ∀ n l, l.length = n →
      H (Finsupp.single l 1) ∈ chainsOn {s | s ⊆ C l} (l.length + 1) ∧
        bd (H (Finsupp.single l 1)) + H (bd (Finsupp.single l 1)) =
          P (Finsupp.single l 1) - Q (Finsupp.single l 1) by
    refine ⟨H, fun l => (main _ l rfl).1, fun x => ?_⟩
    exact LinearMap.congr_fun (hom_ext (f := bd ∘ₗ H + H ∘ₗ bd) (g := P - Q)
      fun l => by simpa using (main _ l rfl).2) x
  intro n
  induction n with
  | zero =>
    intro l hl
    obtain rfl := List.length_eq_zero_iff.1 hl
    have h0 : H (Finsupp.single [] 1) = 0 := hH []
    exact ⟨by rw [h0]; exact zero_mem _, by rw [h0, bd_single_nil, hnil]; simp⟩
  | succ n ih =>
    intro l hl
    have hl0 : l ≠ [] := by intro h; simp [h] at hl
    have hC := hne l hl0
    have hbdl : bd (Finsupp.single l 1) ∈
        Finsupp.supported ℤ ℤ {t | t.length + 1 = l.length ∧ t.Sublist l} := by
      rw [bd_single, one_smul]; exact bdList_mem l
    have hcyc : bd (P (Finsupp.single l 1) - Q (Finsupp.single l 1)
        - H (bd (Finsupp.single l 1))) = 0 := by
      have := map_congr (f := bd ∘ₗ H + H ∘ₗ bd) (g := P - Q)
        (fun t ht => by simpa using (ih t (by have := ht.1; omega)).2) hbdl
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, bd_bd,
        map_zero, add_zero] at this
      rw [map_sub, map_sub, hP, hQ, this, sub_self]
    have hin : H (bd (Finsupp.single l 1)) ∈ chainsOn {s | s ⊆ C l} l.length :=
      map_mem H (fun t ht => by
        have h := (ih t (by have := ht.1; omega)).1
        rw [ht.1] at h
        exact chainsOn_mono (fun s hs => hs.trans (hmono l t ht.2.subset)) _ h) hbdl
    rw [hsucc n l hl]
    simp only [step, dif_pos hC]
    refine ⟨cone_mem_chainsOn (fun s hs => Finset.insert_subset hC.choose_spec hs)
      (sub_mem (sub_mem (hPC l) (hQC l)) hin), ?_⟩
    · rw [bd_cone, hcyc, map_zero, sub_zero, sub_add_cancel]

/-- The chain map induced by a map of vertices. -/
noncomputable def chainMap (f : V → W) : (List V →₀ ℤ) →ₗ[ℤ] (List W →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ (List.map f)

omit [DecidableEq V] in
/-- The chain map of a vertex map sends a list to its image list. -/
@[simp] theorem chainMap_single (f : V → W) (l : List V) (r : ℤ) :
    chainMap f (Finsupp.single l r) = Finsupp.single (l.map f) r :=
  Finsupp.mapDomain_single

omit [DecidableEq V] in
/-- The chain map of a vertex map commutes with cones. -/
theorem chainMap_cone (f : V → W) (a : V) (x : List V →₀ ℤ) :
    chainMap f (cone a x) = cone (f a) (chainMap f x) :=
  LinearMap.congr_fun (hom_ext (f := chainMap f ∘ₗ cone a) (g := cone (f a) ∘ₗ chainMap f)
    fun l => by simp) x

omit [DecidableEq V] in
/-- The chain map of a vertex map commutes with boundaries. -/
theorem bd_chainMap (f : V → W) (x : List V →₀ ℤ) : bd (chainMap f x) = chainMap f (bd x) := by
  refine LinearMap.congr_fun (hom_ext (f := bd ∘ₗ chainMap f) (g := chainMap f ∘ₗ bd)
    fun l => ?_) x
  simp only [LinearMap.comp_apply, chainMap_single, bd_single, one_smul]
  induction l with
  | nil => simp [bdList]
  | cons a l ih => simp [bdList, map_sub, ih, chainMap_cone]

/-- A vertex map that sends faces to faces sends chains to chains. -/
theorem chainMap_mem [DecidableEq W] {K : Set (Finset V)} {L : Set (Finset W)} {f : V → W}
    (h : ∀ s ∈ K, s.image f ∈ L) {k : ℕ} {x : List V →₀ ℤ} (hx : x ∈ chainsOn K k) :
    chainMap f x ∈ chainsOn L k :=
  map_mem _ (fun l hl => by
    rw [chainMap_single]
    exact single_mem_chainsOn 1 (by simp [hl.1])
      (by
        have e : (l.map f).toFinset = l.toFinset.image f := by ext; simp
        rw [e]
        exact h _ hl.2)) hx

/-- Acyclicity is invariant under injective relabelling of the vertices. -/
theorem image [DecidableEq W] {K : Set (Finset V)} {m : ℕ} (hK : Acyclic K m) {f : V → W}
    (hf : Set.InjOn f {v | ∃ s ∈ K, v ∈ s}) : Acyclic (Finset.image f '' K) m := by
  classical
  intro k hk z hz hbd
  by_cases hne : z = 0
  · exact ⟨0, zero_mem _, by simp [hne]⟩
  rcases isEmpty_or_nonempty V with hV | hV
  · obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hne
    obtain ⟨hlen, s, hs, hse⟩ := of_mem_support hz hl
    have hl0 : l = [] := List.toFinset_eq_empty_iff l |>.1
      (by rw [← hse]; simp [Finset.eq_empty_of_isEmpty s])
    have hk0 : k = 0 := by simpa [hl0] using hlen.symm
    subst hk0
    obtain ⟨y, hy, hyz⟩ := hK 0 hk (Finsupp.single [] (z []))
      (single_mem_chainsOn _ rfl (by simpa [Finset.eq_empty_of_isEmpty s] using hs)) (by simp)
    refine ⟨chainMap f y, chainMap_mem (fun s hs => Set.mem_image_of_mem _ hs) hy, ?_⟩
    rw [bd_chainMap, hyz, chainMap_single]
    ext t
    by_cases ht : t = []
    · simp [ht]
    · have : t ∉ z.support := fun h => ht (List.length_eq_zero_iff.1 (of_mem_support hz h).1)
      simp [Finsupp.notMem_support_iff.1 this, Ne.symm ht]
  let g : W → V := Function.invFunOn f {v | ∃ s ∈ K, v ∈ s}
  have hgf : ∀ s ∈ K, (s.image f).image g = s := fun s hs => by
    rw [Finset.image_image]
    refine (Finset.image_congr fun v hv => ?_).trans Finset.image_id
    exact hf.leftInvOn_invFunOn ⟨s, hs, hv⟩
  have hback : ∀ t ∈ Finset.image f '' K, t.image g ∈ K := by
    rintro _ ⟨s, hs, rfl⟩; rwa [hgf s hs]
  obtain ⟨y, hy, hyz⟩ := hK k hk (chainMap g z) (chainMap_mem hback hz)
    (by rw [bd_chainMap, hbd, map_zero])
  refine ⟨chainMap f y, chainMap_mem (fun s hs => Set.mem_image_of_mem _ hs) hy, ?_⟩
  rw [bd_chainMap, hyz]
  refine (map_congr (f := chainMap f ∘ₗ chainMap g) (g := LinearMap.id) ?_ hz)
  rintro l ⟨-, s, hs, hse⟩
  suffices h : (l.map g).map f = l by simp [h]
  rw [List.map_map]
  refine (List.map_congr_left fun w hw => ?_).trans (List.map_id l)
  obtain ⟨v, hv, rfl⟩ : ∃ v ∈ s, f v = w := by
    have : w ∈ s.image f := by rw [hse]; exact List.mem_toFinset.2 hw
    simpa using this
  exact congrArg f (hf.leftInvOn_invFunOn ⟨s, hs, hv⟩)

end StableMappingClass.Acyclic
