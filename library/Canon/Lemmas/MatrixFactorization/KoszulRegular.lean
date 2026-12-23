import Mathlib.RingTheory.Regular.RegularSequence

/-!
# Koszul factorizations of a regular sequence

A list of pairs `(a₁, b₁), …, (a_m, b_m)` of elements of a commutative ring `S` and an `S`-module
`N` give the Koszul factorization: the module `N ⊗ Λ(e₁, …, e_m)`, a sum of `2 ^ m` copies of
`N`, with the endomorphism `D = ∑ (a_k e_k ∧ · + b_k ι_k)`, whose square is multiplication by
`∑ a_k b_k`.  It is built here one pair at a time: the first pair of the list is the outermost
tensor factor, and `(a, b) ⊗ P` is `P × P` with `D (p, q) = (d p + b q, a p - d q)`.

Every pair carries a choice of one of its two elements.  If the chosen elements form a weakly
regular sequence on `N` in some order and `∑ a_k b_k` acts on `N` as zero, then the cohomology
`ker D / im D` is `N / (c₁, …, c_m) N`: the class of a cocycle corresponds to the class of its
component at the summand `e_T`, where `T` is the set of pairs whose chosen element is the first
one.

## Main definitions

* `MatrixFactorization.Kos.Carrier`, `Kos.diff`: the module and its endomorphism `D`.
* `Kos.proj`: the component at `e_T`.

## Main results

* `Kos.diff_diff`: `D² = ∑ a_k b_k`.
* `Kos.exists_perm_linearEquiv`: a permutation of the pairs changes the factorization by an
  isomorphism, and the component at `e_T` by a sign.
* `Kos.proj_diff_mem`, `Kos.exists_diff_eq`, `Kos.exists_cocycle`: the component at `e_T` of a
  coboundary lies in `(c₁, …, c_m) N`, a cocycle whose component lies there is a coboundary, and
  every element of `N` is the component of a cocycle.
-/

universe u v w

open RingTheory.Sequence

open scoped Pointwise

namespace MatrixFactorization

namespace Kos

variable {S : Type u} [CommRing S]

/-- The module of the Koszul factorization of a list of pairs on the module `N`: one copy of `N`
for the empty list, and two copies of the module of the tail for a list with a head. -/
abbrev Carrier (N : Type v) : List (S × S × Bool) → Type v
  | [] => N
  | _ :: l => Carrier N l × Carrier N l

/-- The chosen element of a pair: the first one if the flag is set, else the second one. -/
def chosen (p : S × S × Bool) : S :=
  bif p.2.2 then p.1 else p.2.1

/-- The potential `∑ a_k b_k` of a list of pairs. -/
def potential (l : List (S × S × Bool)) : S :=
  (l.map fun p => p.1 * p.2.1).sum

section

variable (N : Type v) [AddCommGroup N] [Module S N]

/-- The module of a Koszul factorization is an additive commutative group, componentwise. -/
instance Carrier.instAddCommGroup : ∀ l : List (S × S × Bool), AddCommGroup (Carrier N l)
  | [] => inferInstanceAs (AddCommGroup N)
  | _ :: l =>
    letI := Carrier.instAddCommGroup l
    inferInstanceAs (AddCommGroup (Carrier N l × Carrier N l))

/-- The module of a Koszul factorization is a module, componentwise. -/
instance Carrier.instModule : ∀ l : List (S × S × Bool), Module S (Carrier N l)
  | [] => inferInstanceAs (Module S N)
  | _ :: l =>
    letI := Carrier.instModule l
    inferInstanceAs (Module S (Carrier N l × Carrier N l))

/-- The endomorphism `D` of the Koszul factorization: zero for the empty list, and
`D (p, q) = (D p + b q, a p - D q)` for a list with head `(a, b)`. -/
def diff : ∀ l : List (S × S × Bool), Carrier N l →ₗ[S] Carrier N l
  | [] => 0
  | p :: l =>
    ((diff l).comp (LinearMap.fst S _ _) + p.2.1 • LinearMap.snd S _ _).prod
      (p.1 • LinearMap.fst S _ _ - (diff l).comp (LinearMap.snd S _ _))

/-- The component of an element of the Koszul factorization at the summand `e_T`, where `T` is
the set of pairs whose chosen element is the first one. -/
def proj : ∀ l : List (S × S × Bool), Carrier N l →ₗ[S] N
  | [] => LinearMap.id
  | p :: l => bif p.2.2 then (proj l).comp (LinearMap.snd S _ _)
      else (proj l).comp (LinearMap.fst S _ _)

/-- For the empty list `D` is zero. -/
@[simp]
theorem diff_nil (z : Carrier N ([] : List (S × S × Bool))) : diff N [] z = 0 :=
  rfl

/-- The endomorphism `D` for a list with head `(a, b)`:
`D (p, q) = (D p + b q, a p - D q)`. -/
@[simp]
theorem diff_cons (p : S × S × Bool) (l : List (S × S × Bool)) (z : Carrier N (p :: l)) :
    diff N (p :: l) z = (diff N l z.1 + p.2.1 • z.2, p.1 • z.1 - diff N l z.2) :=
  rfl

/-- For the empty list the component at `e_T` is the element itself. -/
@[simp]
theorem proj_nil (z : Carrier N ([] : List (S × S × Bool))) : proj N [] z = z :=
  rfl

/-- The component at `e_T` for a list with a head: that of the second component if the chosen
element of the head is its first element, else that of the first component. -/
theorem proj_cons (p : S × S × Bool) (l : List (S × S × Bool)) (z : Carrier N (p :: l)) :
    proj N (p :: l) z = bif p.2.2 then proj N l z.2 else proj N l z.1 := by
  obtain ⟨a, b, c⟩ := p
  cases c <;> rfl

/-- The square of `D` is multiplication by the potential `∑ a_k b_k`. -/
theorem diff_diff : ∀ (l : List (S × S × Bool)) (z : Carrier N l),
    diff N l (diff N l z) = potential l • z
  | [], z => by
    show (0 : N) = potential ([] : List (S × S × Bool)) • z
    simp [potential]
  | p :: l, z => by
    have h1 := diff_diff l z.1
    have h2 := diff_diff l z.2
    have hp : potential (p :: l) = p.1 * p.2.1 + potential l := by simp [potential]
    rw [diff_cons, diff_cons, hp]
    refine Prod.ext ?_ ?_
    · simp only [map_add, map_smul, h1, smul_sub, add_smul, mul_smul, Prod.fst_add,
        Prod.smul_fst]
      rw [smul_comm p.2.1 p.1 z.1]
      abel
    · simp only [map_smul, map_sub, h2, smul_add, add_smul, mul_smul, Prod.snd_add,
        Prod.smul_snd]
      abel

/-- The elements of the Koszul factorization that a scalar annihilates on `N` it annihilates on
the factorization. -/
theorem smul_eq_zero_of_forall {s : S} (hs : ∀ n : N, s • n = 0) :
    ∀ (l : List (S × S × Bool)) (z : Carrier N l), s • z = 0
  | [], z => hs z
  | _ :: l, z => Prod.ext (smul_eq_zero_of_forall hs l z.1) (smul_eq_zero_of_forall hs l z.2)

/-- A scalar that is regular on `N` is regular on the Koszul factorization. -/
theorem isSMulRegular {c : S} (hc : IsSMulRegular N c) :
    ∀ l : List (S × S × Bool), IsSMulRegular (Carrier N l) c
  | [] => hc
  | _ :: l => fun _ _ h =>
    Prod.ext (isSMulRegular hc l (congrArg Prod.fst h)) (isSMulRegular hc l (congrArg Prod.snd h))

end

section map

variable {N : Type v} [AddCommGroup N] [Module S N] {N' : Type w} [AddCommGroup N']
  [Module S N'] (f : N →ₗ[S] N')

/-- The map of Koszul factorizations induced by a linear map of modules, componentwise. -/
def map : ∀ l : List (S × S × Bool), Carrier N l →ₗ[S] Carrier N' l
  | [] => f
  | _ :: l => (map l).prodMap (map l)

/-- For the empty list the induced map is the map itself. -/
@[simp]
theorem map_nil (z : Carrier N ([] : List (S × S × Bool))) : map f [] z = f z :=
  rfl

/-- The induced map for a list with a head acts on both components. -/
@[simp]
theorem map_cons (p : S × S × Bool) (l : List (S × S × Bool)) (z : Carrier N (p :: l)) :
    map f (p :: l) z = (map f l z.1, map f l z.2) :=
  rfl

/-- The induced map commutes with `D`. -/
theorem diff_map : ∀ (l : List (S × S × Bool)) (z : Carrier N l),
    diff N' l (map f l z) = map f l (diff N l z)
  | [], z => (map_zero f).symm
  | p :: l, z => by
    rw [diff_cons, map_cons, map_cons, diff_cons]
    simp only [diff_map l, map_add, map_smul, map_sub]

/-- The induced map commutes with the component at `e_T`. -/
theorem proj_map : ∀ (l : List (S × S × Bool)) (z : Carrier N l),
    proj N' l (map f l z) = f (proj N l z)
  | [], z => rfl
  | p :: l, z => by
    rw [proj_cons, proj_cons, map_cons]
    cases p.2.2
    · exact proj_map l z.1
    · exact proj_map l z.2

/-- The map induced by a surjection is surjective. -/
theorem map_surjective (hf : Function.Surjective f) :
    ∀ l : List (S × S × Bool), Function.Surjective (map f l)
  | [] => hf
  | _ :: l => fun z => by
    obtain ⟨x, hx⟩ := map_surjective hf l z.1
    obtain ⟨y, hy⟩ := map_surjective hf l z.2
    exact ⟨(x, y), Prod.ext hx hy⟩

end map

section

variable (N : Type v) [AddCommGroup N] [Module S N]

/-- The kernel of the map induced by the quotient map `N → N / c N` consists of the multiples
of `c`. -/
theorem map_mkQ_eq_zero_iff (c : S) : ∀ (l : List (S × S × Bool)) (z : Carrier N l),
    map (Submodule.mkQ (c • (⊤ : Submodule S N))) l z = 0 ↔ ∃ y : Carrier N l, c • y = z
  | [], z => by
    rw [map_nil, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_smul_pointwise_iff_exists]
    simp
  | p :: l, z => by
    rw [map_cons, Prod.mk_eq_zero, map_mkQ_eq_zero_iff c l, map_mkQ_eq_zero_iff c l]
    constructor
    · rintro ⟨⟨x, hx⟩, y, hy⟩
      exact ⟨(x, y), Prod.ext hx hy⟩
    · rintro ⟨y, rfl⟩
      exact ⟨⟨y.1, rfl⟩, y.2, rfl⟩

/-- An element of `N` lies in `(c, r₁, …, r_k) N` exactly when its class in `N / c N` lies in
`(r₁, …, r_k) (N / c N)`. -/
theorem mem_ofList_cons_smul_top_iff (c : S) (rs : List S) (x : N) :
    x ∈ (Ideal.ofList (c :: rs) • ⊤ : Submodule S N) ↔
      Submodule.mkQ (c • (⊤ : Submodule S N)) x
        ∈ (Ideal.ofList rs • ⊤ : Submodule S (QuotSMulTop c N)) := by
  have h : (Ideal.ofList rs • ⊤ : Submodule S (QuotSMulTop c N))
      = Submodule.map (Submodule.mkQ (c • (⊤ : Submodule S N))) (Ideal.ofList rs • ⊤) := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
  rw [h, ← Submodule.mem_comap, Submodule.comap_map_eq, Submodule.ker_mkQ,
    Ideal.ofList_cons_smul, sup_comm]

end

/-- One step of the computation of the cohomology of a Koszul factorization.  Let `Q` be a
module with an endomorphism `d` whose square is `-(c e)`, on which `c` is regular, and let
`ρ : Q → Q'` be a surjection with kernel `c Q` that commutes with the endomorphisms.  If the
cohomology of `Q'` is computed by the component `π'`, then the cohomology of `Q × Q` with
`D (p, q) = (d p + c q, e p - d q)` is computed by the component `π` of `p`, and the cohomology
of `Q × Q` with `D (p, q) = (d p + e q, c p - d q)` by the component `π` of `q`. -/
theorem step_aux {Q : Type*} {Q' : Type*} {N : Type*} {N' : Type*} [AddCommGroup Q]
    [Module S Q] [AddCommGroup Q'] [Module S Q'] [AddCommGroup N] [Module S N] [AddCommGroup N']
    [Module S N'] (d : Q →ₗ[S] Q) (d' : Q' →ₗ[S] Q') (ρ : Q →ₗ[S] Q') (π : Q →ₗ[S] N)
    (π' : Q' →ₗ[S] N') (mk : N →ₗ[S] N') (J : Submodule S N) (J' : Submodule S N') (c e : S)
    (hρd : ∀ q, d' (ρ q) = ρ (d q)) (hρπ : ∀ q, π' (ρ q) = mk (π q))
    (hsurj : Function.Surjective ρ) (hker : ∀ q, ρ q = 0 ↔ ∃ y, c • y = q)
    (hc : IsSMulRegular Q c) (hdd : ∀ q, d (d q) = -((c * e) • q))
    (hJ : ∀ x, x ∈ J ↔ mk x ∈ J') (hmk : ∀ x, mk (c • x) = 0)
    (ih1 : ∀ z, π' (d' z) ∈ J') (ih2 : ∀ z, d' z = 0 → π' z ∈ J' → ∃ y, d' y = z)
    (ih3 : ∀ n, ∃ z, d' z = 0 ∧ π' z - n ∈ J') :
    ((∀ p q, π (d p + c • q) ∈ J) ∧
      (∀ p q, d p + c • q = 0 → π p ∈ J → ∃ y y', d y + c • y' = p ∧ e • y - d y' = q) ∧
      ∀ n, ∃ p q, d p + c • q = 0 ∧ e • p - d q = 0 ∧ π p - n ∈ J) ∧
    ((∀ p q, π (c • p - d q) ∈ J) ∧
      (∀ p q, c • p - d q = 0 → π q ∈ J → ∃ y y', d y + e • y' = p ∧ c • y - d y' = q) ∧
      ∀ n, ∃ p q, d p + e • q = 0 ∧ c • p - d q = 0 ∧ π q - n ∈ J) := by
  have hρc : ∀ q, ρ (c • q) = 0 := fun q => (hker _).2 ⟨q, rfl⟩
  refine ⟨⟨fun p q => ?_, fun p q h1 hp => ?_, fun n => ?_⟩,
    ⟨fun p q => ?_, fun p q h2 hq => ?_, fun n => ?_⟩⟩
  · rw [hJ, map_add, map_add, map_smul, hmk, add_zero, ← hρπ, ← hρd]
    exact ih1 _
  · have hcoc : d' (ρ p) = 0 := by
      rw [hρd, eq_neg_of_add_eq_zero_left h1, ← smul_neg, hρc]
    obtain ⟨y', hy'⟩ := ih2 _ hcoc (by rw [hρπ, ← hJ]; exact hp)
    obtain ⟨y, rfl⟩ := hsurj y'
    rw [hρd, ← sub_eq_zero, ← map_sub, hker] at hy'
    obtain ⟨q'', hq''⟩ := hy'
    refine ⟨y, -q'', ?_, ?_⟩
    · rw [smul_neg, hq'']
      abel
    · refine hc ?_
      show c • (e • y - d (-q'')) = c • q
      have h3 : c • q = -d p := eq_neg_of_add_eq_zero_right h1
      rw [map_neg, sub_neg_eq_add, smul_add, ← map_smul, hq'', map_sub, hdd, h3, smul_smul]
      abel
  · obtain ⟨z', hz', hn⟩ := ih3 (mk n)
    obtain ⟨p, rfl⟩ := hsurj z'
    rw [hρd, hker] at hz'
    obtain ⟨q', hq'⟩ := hz'
    refine ⟨p, -q', ?_, ?_, ?_⟩
    · rw [smul_neg, hq', add_neg_cancel]
    · refine hc ?_
      show c • (e • p - d (-q')) = c • 0
      rw [map_neg, sub_neg_eq_add, smul_add, ← map_smul, hq', hdd, smul_smul, smul_zero,
        add_neg_cancel]
    · rw [hJ, map_sub, ← hρπ]
      exact hn
  · rw [hJ, map_sub, map_smul, map_sub, hmk, zero_sub, ← hρπ, ← hρd]
    exact Submodule.neg_mem _ (ih1 _)
  · have hcoc : d' (ρ q) = 0 := by
      rw [hρd, ← eq_of_sub_eq_zero h2, hρc]
    obtain ⟨y', hy'⟩ := ih2 _ hcoc (by rw [hρπ, ← hJ]; exact hq)
    obtain ⟨y, rfl⟩ := hsurj y'
    rw [hρd, ← sub_eq_zero, ← map_sub, hker] at hy'
    obtain ⟨p'', hp''⟩ := hy'
    refine ⟨-p'', -y, ?_, ?_⟩
    · refine hc ?_
      show c • (d (-p'') + e • -y) = c • p
      have h3 : c • p = d q := eq_of_sub_eq_zero h2
      rw [map_neg, smul_add, smul_neg, ← map_smul, hp'', map_sub, hdd, h3, smul_neg, smul_neg,
        smul_smul]
      abel
    · rw [map_neg, sub_neg_eq_add, smul_neg, hp'']
      abel
  · obtain ⟨z', hz', hn⟩ := ih3 (mk n)
    obtain ⟨q, rfl⟩ := hsurj z'
    rw [hρd, hker] at hz'
    obtain ⟨p', hp'⟩ := hz'
    refine ⟨p', q, ?_, ?_, ?_⟩
    · refine hc ?_
      show c • (d p' + e • q) = c • 0
      rw [smul_add, ← map_smul, hp', hdd, smul_smul, smul_zero, neg_add_cancel]
    · rw [hp', sub_self]
    · rw [hJ, map_sub, ← hρπ]
      exact hn

/-- The three statements that identify the cohomology of the Koszul factorization of a list of
pairs whose chosen elements form a weakly regular sequence on `N`, in the order of the list, and
whose potential annihilates `N`. -/
theorem exact_aux : ∀ (l : List (S × S × Bool)) (N : Type v) [AddCommGroup N] [Module S N],
    IsWeaklyRegular N (l.map chosen) → (∀ n : N, potential l • n = 0) →
    (∀ z, proj N l (diff N l z) ∈ (Ideal.ofList (l.map chosen) • ⊤ : Submodule S N)) ∧
    (∀ z, diff N l z = 0 → proj N l z ∈ (Ideal.ofList (l.map chosen) • ⊤ : Submodule S N) →
      ∃ y, diff N l y = z) ∧
    ∀ n, ∃ z, diff N l z = 0 ∧
      proj N l z - n ∈ (Ideal.ofList (l.map chosen) • ⊤ : Submodule S N)
  | [], N, _, _, _, _ => by
    refine ⟨fun z => ?_, fun z _ hz => ?_, fun n => ⟨n, rfl, ?_⟩⟩
    · rw [diff_nil, map_zero]
      exact Submodule.zero_mem _
    · rw [List.map_nil, Ideal.ofList_nil, Submodule.bot_smul, Submodule.mem_bot, proj_nil] at hz
      exact ⟨z, hz.symm⟩
    · rw [proj_nil, sub_self]
      exact Submodule.zero_mem _
  | (a, b, ch) :: l, N, _, _, hreg, hw => by
    rw [List.map_cons, isWeaklyRegular_cons_iff] at hreg
    obtain ⟨hc, hreg'⟩ := hreg
    have hpot : potential ((a, b, ch) :: l) = a * b + potential l := by simp [potential]
    have hD2 : ∀ q : Carrier N l, diff N l (diff N l q) = -((a * b) • q) := by
      intro q
      rw [diff_diff]
      have h1 := smul_eq_zero_of_forall N hw l q
      rw [hpot, add_smul] at h1
      exact eq_neg_of_add_eq_zero_right h1
    have hmk : ∀ c : S, ∀ x : N, Submodule.mkQ (c • (⊤ : Submodule S N)) (c • x) = 0 := by
      intro c x
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
    have hw' : ∀ (c e : S), c * e = a * b → ∀ n : QuotSMulTop c N, potential l • n = 0 := by
      intro c e hce n
      obtain ⟨n, rfl⟩ := Submodule.mkQ_surjective _ n
      have h1 := hw n
      rw [hpot, add_smul] at h1
      rw [← map_smul, eq_neg_of_add_eq_zero_right h1, ← hce, mul_smul, map_neg, hmk, neg_zero]
    cases ch
    · -- the chosen element is `b`
      replace hreg' : IsWeaklyRegular (QuotSMulTop b N) (l.map chosen) := hreg'
      replace hc : IsSMulRegular N b := hc
      obtain ⟨ih1, ih2, ih3⟩ := exact_aux l (QuotSMulTop b N) hreg' (hw' b a (mul_comm b a))
      obtain ⟨⟨h1, h2, h3⟩, -⟩ := step_aux (diff N l) (diff (QuotSMulTop b N) l)
        (map (Submodule.mkQ (b • (⊤ : Submodule S N))) l) (proj N l) (proj (QuotSMulTop b N) l)
        (Submodule.mkQ (b • (⊤ : Submodule S N))) (Ideal.ofList (b :: l.map chosen) • ⊤)
        (Ideal.ofList (l.map chosen) • ⊤) b a (diff_map _ l) (proj_map _ l)
        (map_surjective _ (Submodule.mkQ_surjective _) l) (map_mkQ_eq_zero_iff N b l)
        (isSMulRegular N hc l) (by rw [mul_comm b a]; exact hD2)
        (mem_ofList_cons_smul_top_iff N b (l.map chosen)) (hmk b) ih1 ih2 ih3
      refine ⟨fun z => h1 z.1 z.2, fun z hz hproj => ?_, fun n => ?_⟩
      · obtain ⟨y, y', e1, e2⟩ := h2 z.1 z.2 (congrArg Prod.fst hz) hproj
        exact ⟨(y, y'), Prod.ext e1 e2⟩
      · obtain ⟨p, q, e1, e2, hn⟩ := h3 n
        exact ⟨(p, q), Prod.ext e1 e2, hn⟩
    · -- the chosen element is `a`
      replace hreg' : IsWeaklyRegular (QuotSMulTop a N) (l.map chosen) := hreg'
      replace hc : IsSMulRegular N a := hc
      obtain ⟨ih1, ih2, ih3⟩ := exact_aux l (QuotSMulTop a N) hreg' (hw' a b rfl)
      obtain ⟨-, h1, h2, h3⟩ := step_aux (diff N l) (diff (QuotSMulTop a N) l)
        (map (Submodule.mkQ (a • (⊤ : Submodule S N))) l) (proj N l) (proj (QuotSMulTop a N) l)
        (Submodule.mkQ (a • (⊤ : Submodule S N))) (Ideal.ofList (a :: l.map chosen) • ⊤)
        (Ideal.ofList (l.map chosen) • ⊤) a b (diff_map _ l) (proj_map _ l)
        (map_surjective _ (Submodule.mkQ_surjective _) l) (map_mkQ_eq_zero_iff N a l)
        (isSMulRegular N hc l) hD2
        (mem_ofList_cons_smul_top_iff N a (l.map chosen)) (hmk a) ih1 ih2 ih3
      refine ⟨fun z => h1 z.1 z.2, fun z hz hproj => ?_, fun n => ?_⟩
      · obtain ⟨y, y', e1, e2⟩ := h2 z.1 z.2 (congrArg Prod.snd hz) hproj
        exact ⟨(y, y'), Prod.ext e1 e2⟩
      · obtain ⟨p, q, e1, e2, hn⟩ := h3 n
        exact ⟨(p, q), Prod.ext e1 e2, hn⟩

section perm

variable (N : Type v) [AddCommGroup N] [Module S N]

/-- The exchange of the first two pairs of a list, as a linear automorphism of the module of the
Koszul factorization: the components at `1`, `e₁`, `e₂` are kept and the component at `e₁ ∧ e₂`
changes its sign. -/
def swapEquiv (M : Type*) [AddCommGroup M] [Module S M] :
    ((M × M) × (M × M)) ≃ₗ[S] ((M × M) × (M × M)) :=
  LinearEquiv.ofLinearMap
    (((LinearMap.fst S M M).comp (LinearMap.fst S _ _)).prod
        ((LinearMap.fst S M M).comp (LinearMap.snd S _ _)) |>.prod
      (((LinearMap.snd S M M).comp (LinearMap.fst S _ _)).prod
        (-(LinearMap.snd S M M).comp (LinearMap.snd S _ _))))
    (((LinearMap.fst S M M).comp (LinearMap.fst S _ _)).prod
        ((LinearMap.fst S M M).comp (LinearMap.snd S _ _)) |>.prod
      (((LinearMap.snd S M M).comp (LinearMap.fst S _ _)).prod
        (-(LinearMap.snd S M M).comp (LinearMap.snd S _ _))))
    (LinearMap.ext fun z => by simp)
    (LinearMap.ext fun z => by simp)

/-- The exchange of the first two pairs in components. -/
theorem swapEquiv_apply (M : Type*) [AddCommGroup M] [Module S M] (z : (M × M) × (M × M)) :
    swapEquiv (S := S) M z = ((z.1.1, z.2.1), (z.1.2, -z.2.2)) :=
  rfl

/-- The endomorphism `D` for a list with two pairs in front, in the four components. -/
theorem diff_cons_cons (p p' : S × S × Bool) (l : List (S × S × Bool))
    (z : Carrier N (p :: p' :: l)) :
    diff N (p :: p' :: l) z
      = ((diff N l z.1.1 + p'.2.1 • z.1.2 + p.2.1 • z.2.1,
          p'.1 • z.1.1 - diff N l z.1.2 + p.2.1 • z.2.2),
        (p.1 • z.1.1 - (diff N l z.2.1 + p'.2.1 • z.2.2),
          p.1 • z.1.2 - (p'.1 • z.2.1 - diff N l z.2.2))) :=
  rfl

/-- The component at `e_T` for a list with two pairs in front. -/
theorem proj_cons_cons (p p' : S × S × Bool) (l : List (S × S × Bool))
    (z : Carrier N (p :: p' :: l)) :
    proj N (p :: p' :: l) z
      = bif p.2.2 then (bif p'.2.2 then proj N l z.2.2 else proj N l z.2.1)
        else (bif p'.2.2 then proj N l z.1.2 else proj N l z.1.1) := by
  obtain ⟨a, b, c⟩ := p
  obtain ⟨a', b', c'⟩ := p'
  cases c <;> cases c' <;> rfl

/-- A permutation of the pairs changes the Koszul factorization by an isomorphism that commutes
with `D`, and the component at `e_T` by a sign. -/
theorem exists_perm_linearEquiv {l l' : List (S × S × Bool)} (h : l.Perm l') :
    ∃ (e : Carrier N l ≃ₗ[S] Carrier N l') (u : ℤˣ),
      (∀ z, diff N l' (e z) = e (diff N l z)) ∧ ∀ z, proj N l' (e z) = u • proj N l z := by
  induction h with
  | nil => exact ⟨LinearEquiv.refl S _, 1, fun z => rfl, fun z => (one_smul _ _).symm⟩
  | cons x _ ih =>
    obtain ⟨e, u, he, hu⟩ := ih
    refine ⟨LinearEquiv.prodCongr e e, u, fun z => ?_, fun z => ?_⟩
    · rw [diff_cons, diff_cons]
      refine Prod.ext ?_ ?_
      · simp only [LinearEquiv.prodCongr_apply, he, map_add, map_smul]
      · simp only [LinearEquiv.prodCongr_apply, he, map_sub, map_smul]
    · rw [proj_cons, proj_cons]
      cases x.2.2
      · exact hu z.1
      · exact hu z.2
  | swap x y l =>
    refine ⟨swapEquiv (Carrier N l), if x.2.2 && y.2.2 then -1 else 1, fun z => ?_, fun z => ?_⟩
    · rw [swapEquiv_apply, swapEquiv_apply, diff_cons_cons, diff_cons_cons]
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> simp only [map_neg, smul_neg] <;> abel
    · rw [swapEquiv_apply, proj_cons_cons, proj_cons_cons]
      rcases x.2.2 <;> rcases y.2.2 <;> simp
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁, u₁, he₁, hu₁⟩ := ih₁
    obtain ⟨e₂, u₂, he₂, hu₂⟩ := ih₂
    refine ⟨e₁.trans e₂, u₂ * u₁, fun z => ?_, fun z => ?_⟩
    · simp only [LinearEquiv.trans_apply, he₂, he₁]
    · rw [LinearEquiv.trans_apply, hu₂, hu₁, mul_smul]

end perm

section main

variable (N : Type v) [AddCommGroup N] [Module S N] (l : List (S × S × Bool))

/-- The ideal generated by a list does not change under a permutation of the list. -/
theorem ofList_eq_of_perm {rs rs' : List S} (h : rs.Perm rs') :
    Ideal.ofList rs = Ideal.ofList rs' := by
  unfold Ideal.ofList
  congr 1
  ext r
  exact h.mem_iff

/-- The potential of a list of pairs does not change under a permutation of the list. -/
theorem potential_eq_of_perm {l l' : List (S × S × Bool)} (h : l.Perm l') :
    potential l = potential l' :=
  (h.map _).sum_eq

variable {N l}

/-- If the chosen elements form a weakly regular sequence on `N` in some order and the potential
annihilates `N`, the component at `e_T` of a coboundary lies in `(c₁, …, c_m) N`. -/
theorem proj_diff_mem (hreg : ∃ l', l.Perm l' ∧ IsWeaklyRegular N (l'.map chosen))
    (hw : ∀ n : N, potential l • n = 0) (z : Carrier N l) :
    proj N l (diff N l z) ∈ (Ideal.ofList (l.map chosen) • ⊤ : Submodule S N) := by
  obtain ⟨l', hp, hreg⟩ := hreg
  obtain ⟨e, u, he, hu⟩ := exists_perm_linearEquiv N hp
  obtain ⟨h1, -, -⟩ := exact_aux l' N hreg (by rwa [← potential_eq_of_perm hp])
  have h := h1 (e z)
  rw [he, hu, ← ofList_eq_of_perm (hp.map chosen)] at h
  have h' := Submodule.smul_of_tower_mem _ (u⁻¹ : ℤˣ) h
  rwa [smul_smul, inv_mul_cancel, one_smul] at h'

/-- If the chosen elements form a weakly regular sequence on `N` in some order and the potential
annihilates `N`, a cocycle whose component at `e_T` lies in `(c₁, …, c_m) N` is a coboundary. -/
theorem exists_diff_eq (hreg : ∃ l', l.Perm l' ∧ IsWeaklyRegular N (l'.map chosen))
    (hw : ∀ n : N, potential l • n = 0) (z : Carrier N l) (hz : diff N l z = 0)
    (hproj : proj N l z ∈ (Ideal.ofList (l.map chosen) • ⊤ : Submodule S N)) :
    ∃ y, diff N l y = z := by
  obtain ⟨l', hp, hreg⟩ := hreg
  obtain ⟨e, u, he, hu⟩ := exists_perm_linearEquiv N hp
  obtain ⟨-, h2, -⟩ := exact_aux l' N hreg (by rwa [← potential_eq_of_perm hp])
  obtain ⟨y, hy⟩ := h2 (e z) (by rw [he, hz, map_zero]) (by
    rw [hu, ← ofList_eq_of_perm (hp.map chosen)]
    exact Submodule.smul_of_tower_mem _ u hproj)
  refine ⟨e.symm y, e.injective ?_⟩
  rw [← he, e.apply_symm_apply, hy]

/-- If the chosen elements form a weakly regular sequence on `N` in some order and the potential
annihilates `N`, every element of `N` is, modulo `(c₁, …, c_m) N`, the component at `e_T` of a
cocycle. -/
theorem exists_cocycle (hreg : ∃ l', l.Perm l' ∧ IsWeaklyRegular N (l'.map chosen))
    (hw : ∀ n : N, potential l • n = 0) (n : N) :
    ∃ z, diff N l z = 0 ∧ proj N l z - n ∈ (Ideal.ofList (l.map chosen) • ⊤ : Submodule S N) := by
  obtain ⟨l', hp, hreg⟩ := hreg
  obtain ⟨e, u, he, hu⟩ := exists_perm_linearEquiv N hp
  obtain ⟨-, -, h3⟩ := exact_aux l' N hreg (by rwa [← potential_eq_of_perm hp])
  obtain ⟨z, hz, hn⟩ := h3 (u • n)
  refine ⟨e.symm z, e.injective ?_, ?_⟩
  · rw [← he, e.apply_symm_apply, hz, map_zero]
  · have h := hu (e.symm z)
    rw [e.apply_symm_apply] at h
    rw [h, ← smul_sub, ← ofList_eq_of_perm (hp.map chosen)] at hn
    have h' := Submodule.smul_of_tower_mem _ (u⁻¹ : ℤˣ) hn
    rwa [smul_smul, inv_mul_cancel, one_smul] at h'

end main

end Kos

end MatrixFactorization
