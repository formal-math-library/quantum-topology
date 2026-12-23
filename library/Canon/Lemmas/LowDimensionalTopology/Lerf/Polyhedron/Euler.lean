/-
A count of the triangles of an equivariant triangulation of an open surface.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.Jump
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Field.ZMod

/-!
# The triangles of an equivariant triangulation

A free group of rank `k` acts on triangles, every edge of which lies in exactly two of them.
A finite cycle of edges is the boundary of a colouring of the triangles by two colours.  In
coordinates on the finitely many orbits this makes the first cohomology over `ZMod 2` of the
quotient small: a cocycle is a coboundary when it is zero on a path for each generator and on the
boundary of the triangles labelled in the cone of each generator.  So there are at most twice as
many orbits of triangles as of vertices, and four times the rank more.

## Main results

* `LowDimensionalTopology.Polyhedron.card_le_of_colouring`
-/

open Finset Function
open scoped Pointwise Classical

noncomputable section

namespace LowDimensionalTopology.Polyhedron

variable {α : Type*} {k : ℕ} [MulAction (FreeGroup (Fin k)) α]

/-- The chain of edges crossed by a walk. -/
def walkChain {Γ : SimpleGraph α} {u v : α} (p : Γ.Walk u v) : List (Finset α) :=
  p.darts.map fun d => {d.fst, d.snd}

/-- The parity of the number of times each edge occurs in a list. -/
theorem sum_map_eq_sum_oddEdges {φ : Finset α → ZMod 2} (L : List (Finset α)) :
    (L.map φ).sum = ∑ e ∈ L.toFinset.filter (fun e => Odd (L.count e)), φ e := by
  rw [Finset.sum_list_map_count, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs with h
  · rw [nsmul_eq_mul, ZMod.natCast_eq_one_iff_odd.2 h, one_mul]
  · rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff_even).2 (Nat.not_odd_iff_even.1 h), zero_mul]

/-- Every vertex other than the ends is met an even number of times. -/
theorem sum_map_mem_walkChain {Γ : SimpleGraph α} (x : α) {u v : α} (p : Γ.Walk u v) :
    ((walkChain p).map fun e => if x ∈ e then (1 : ZMod 2) else 0).sum =
      (if x = u then 1 else 0) + (if x = v then 1 else 0) := by
  induction p with
  | nil => simp [walkChain, CharTwo.add_self_eq_zero]
  | @cons u w v h q ih =>
    simp only [walkChain, SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    have hne := h.ne
    by_cases hu : x = u
    · subst hu; simp [hne]
    by_cases hw : x = w
    · subst hw; simp [hu, ← add_assoc, CharTwo.add_self_eq_zero]
    · simp [hu, hw]

/-- A list of linear maps adds up pointwise. -/
theorem list_sum_apply {K V W : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] (L : List (V →ₗ[K] W)) (v : V) :
    L.sum v = (L.map fun l => l v).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

/-- The functions invariant under an involution have at least half the dimension. -/
theorem card_le_two_mul_finrank_ker {K P : Type*} [Field K] [CharP K 2] [Fintype P] (ι : P → P)
    (hι : ∀ p, ι (ι p) = p) :
    Fintype.card P ≤ 2 * Module.finrank K
      (LinearMap.ker (LinearMap.id + LinearMap.funLeft K K ι : (P → K) →ₗ[K] P → K)) := by
  set M : (P → K) →ₗ[K] P → K := LinearMap.id + LinearMap.funLeft K K ι with hM
  have h1 := M.finrank_range_add_finrank_ker
  have h2 : LinearMap.range M ≤ LinearMap.ker M := by
    rintro _ ⟨φ, rfl⟩
    ext p
    simp [hM, LinearMap.funLeft_apply, hι, add_comm (φ (ι p)), CharTwo.add_self_eq_zero]
  have h3 := Submodule.finrank_mono h2
  rw [Module.finrank_pi] at h1
  omega

/-- A subspace is small when finitely many linear conditions put it into a small space. -/
theorem finrank_le_add {K V A B : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [FiniteDimensional K V]
    [FiniteDimensional K A] [FiniteDimensional K B] (W : Submodule K V) (ψ : W →ₗ[K] A)
    (L : B →ₗ[K] V) (h : (LinearMap.ker ψ).map W.subtype ≤ LinearMap.range L) :
    Module.finrank K W ≤ Module.finrank K A + Module.finrank K B := by
  have h1 := ψ.finrank_range_add_finrank_ker
  have h2 := Submodule.finrank_le (LinearMap.range ψ)
  have h3 := Submodule.finrank_mono h
  rw [Submodule.finrank_map_subtype_eq] at h3
  have h4 := LinearMap.finrank_range_le L
  omega

/-- The graph of the edges of the triangles. -/
def edgeGraph (T : Set (Finset α)) : SimpleGraph α where
  Adj x y := x ≠ y ∧ ∃ t ∈ T, x ∈ t ∧ y ∈ t
  symm := ⟨fun _ _ ⟨h, t, ht, hx, hy⟩ => ⟨h.symm, t, ht, hy, hx⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

namespace TriangleAction

variable {T : Set (Finset α)} {R : Finset (Finset α)} (A : TriangleAction (k := k) T R)
include A

theorem reachable {r₀ : Finset α} (hr₀T : r₀ ∈ T) {v₀ : α} (hv₀ : v₀ ∈ r₀) {t : Finset α}
    (ht : t ∈ T) {x : α} (hx : x ∈ t) : (edgeGraph T).Reachable v₀ x := by
  have hstep : ∀ t ∈ T, ∀ x ∈ t, ∀ y ∈ t, (edgeGraph T).Reachable x y := fun t ht x hx y hy => by
    rcases eq_or_ne x y with rfl | h
    · rfl
    · exact SimpleGraph.Adj.reachable ⟨h, t, ht, hx, hy⟩
  let U : Set (Finset α) := {t | t ∈ T ∧ ∀ x ∈ t, (edgeGraph T).Reachable v₀ x}
  have hU : U = T := A.connected U (fun t ht => ht.1) ⟨r₀, hr₀T, hstep r₀ hr₀T v₀ hv₀⟩
    fun t ht t' ht' hc => by
      obtain ⟨x, hx⟩ := Finset.card_pos.1 (zero_lt_two.trans_le hc)
      rw [Finset.mem_inter] at hx
      exact ⟨ht', fun y hy => (ht.2 x hx.1).trans (hstep t' ht' x hx.2 y hy)⟩
  exact (hU.symm ▸ ht : t ∈ U).2 x hx

theorem sum_walkChain_eq_zero {ℓ : Finset α → FreeGroup (Fin k)}
    (hℓ : ∀ t ∈ T, ∃ r ∈ R, ℓ t • r = t)
    (hℓg : ∀ g : FreeGroup (Fin k), ∀ t ∈ T, ℓ (g • t) = g * ℓ t) {r₀ : Finset α} (hr₀T : r₀ ∈ T)
    (hcol : ∀ z : Finset (Finset α), (∀ e ∈ z, e.card = 2 ∧ ∃ t ∈ T, e ⊆ t) →
      (∀ x, Even (z.filter (x ∈ ·)).card) →
      ∃ X : Finset α → ZMod 2, ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → ∀ e, e ⊆ t → e ⊆ t' → e.card = 2 →
        X t + X t' = if e ∈ z then 1 else 0)
    {ω : Finset α → ZMod 2} (hδ : ∀ t ∈ T, ∑ a ∈ t, ω (t.erase a) = 0)
    (hcone : ∀ c, boundarySum T ω (fun t => cone c (ℓ t)) = 0) {u : α}
    (p : (edgeGraph T).Walk u u) : ((walkChain p).map ω).sum = 0 := by
  set z := (walkChain p).toFinset.filter fun e => Odd ((walkChain p).count e)
  have hz : ∀ e ∈ z, e.card = 2 ∧ ∃ t ∈ T, e ⊆ t := fun e he => by
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (Finset.mem_filter.1 he).1)
    obtain ⟨hne, t, ht, hx, hy⟩ := d.adj
    exact ⟨Finset.card_pair hne, t, ht, by simp [Finset.insert_subset_iff, hx, hy]⟩
  have heven : ∀ x, Even (z.filter (x ∈ ·)).card := fun x => by
    have := sum_map_mem_walkChain x p
    rw [CharTwo.add_self_eq_zero, sum_map_eq_sum_oddEdges] at this
    rw [← ZMod.natCast_eq_zero_iff_even, Finset.card_filter, Nat.cast_sum]
    simpa using this
  obtain ⟨X, hX⟩ := hcol z hz heven
  have hjX : ∀ e, jump T X e = if e ∈ z then 1 else 0 := fun e => by
    rcases A.edgeStar_cases e with h | ⟨t, t', hne, ht, ht', h⟩
    · rw [jump, h, finsum_mem_empty, if_neg]
      intro he
      obtain ⟨h2, t, ht, hsub⟩ := hz e he
      exact (h ▸ ⟨h2, ht, hsub⟩ : t ∈ (∅ : Set (Finset α)))
    · obtain ⟨h2, -, hs⟩ : t ∈ edgeStar T e := h ▸ Set.mem_insert _ _
      obtain ⟨-, -, hs'⟩ : t' ∈ edgeStar T e := h ▸ Set.mem_insert_of_mem _ rfl
      rw [jump, h, finsum_mem_pair hne, hX t ht t' ht' hne e hs hs' h2]
  have hXfin : (support (jump T X)).Finite := z.finite_toSet.subset fun e he => by
    by_contra hn
    exact he (by rw [hjX, if_neg (fun h => hn (Finset.mem_coe.2 h))])
  have hSX : ((walkChain p).map ω).sum = boundarySum T ω X := by
    rw [boundarySum, finsum_eq_sum_of_support_subset _ (s := z) fun e he => by
      have := left_ne_zero_of_mul he
      simpa [hjX] using this]
    simp only [sum_map_eq_sum_oddEdges]
    exact Finset.sum_congr rfl fun e he => by rw [hjX, if_pos he, one_mul]
  rw [hSX, A.boundarySum_eq_zero hℓ hℓg hr₀T hδ hcone hXfin]

/-- **The potential**: an invariant cocycle that kills the loops of the generators and all closed
walks is the coboundary of an invariant function. -/
theorem exists_potential {r₀ : Finset α} (hr₀T : r₀ ∈ T) {v₀ : α} (hv₀ : v₀ ∈ r₀)
    {ω : Finset α → ZMod 2} (hωg : ∀ (g : FreeGroup (Fin k)) e, ω (g • e) = ω e)
    (hclosed : ∀ {u : α} (p : (edgeGraph T).Walk u u), ((walkChain p).map ω).sum = 0)
    (hloop : ∀ j : Fin k, ∃ p : (edgeGraph T).Walk v₀ (FreeGroup.of j • v₀),
      ((walkChain p).map ω).sum = 0) :
    ∃ f : α → ZMod 2, (∀ t ∈ T, ∀ (g : FreeGroup (Fin k)), ∀ x ∈ t, f (g • x) = f x) ∧
      ∀ t ∈ T, ∀ x ∈ t, ∀ y ∈ t, x ≠ y → ω {x, y} = f x + f y := by
  let S {u v : α} (p : (edgeGraph T).Walk u v) : ZMod 2 := ((walkChain p).map ω).sum
  have hS : ∀ {u v x : α} (p : (edgeGraph T).Walk u v) (q : (edgeGraph T).Walk v x),
      S (p.append q) = S p + S q := fun {u v x} p q => by
    simp [S, walkChain, SimpleGraph.Walk.darts_append]
  let trans (g : FreeGroup (Fin k)) : edgeGraph T →g edgeGraph T :=
    ⟨(g • ·), fun {x y} ⟨h, t, ht, hx, hy⟩ => ⟨fun h' => h (MulAction.injective g h'), g • t,
      A.smul_mem g t ht, Finset.smul_mem_smul_finset hx, Finset.smul_mem_smul_finset hy⟩⟩
  have hreachg : ∀ g : FreeGroup (Fin k), (edgeGraph T).Reachable v₀ (g • v₀) := fun g =>
    A.reachable hr₀T hv₀ (A.smul_mem g _ hr₀T) (Finset.smul_mem_smul_finset hv₀)
  let f : α → ZMod 2 := fun x => if h : (edgeGraph T).Reachable v₀ x then S h.some else 0
  have hwalk : ∀ {x} (p : (edgeGraph T).Walk v₀ x), S p = f x := fun {x} p => by
    have h : (edgeGraph T).Reachable v₀ x := ⟨p⟩
    have : S (p.append h.some.reverse) = 0 := hclosed _
    rw [hS, show S h.some.reverse = S h.some by
      simp [S, walkChain, SimpleGraph.Walk.darts_reverse, List.map_reverse, List.sum_reverse,
        Function.comp_def, Finset.pair_comm], CharTwo.add_eq_zero] at this
    simp only [f, dif_pos h, this]
  have hmap : ∀ (g : FreeGroup (Fin k)) {x y} (p : (edgeGraph T).Walk x y),
      S (p.map (trans g)) = S p := fun g {x y} p => by
    simp only [S, walkChain, SimpleGraph.Walk.darts_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun d _ => ?_)
    show ω {g • d.fst, g • d.snd} = ω {d.fst, d.snd}
    rw [← hωg g {d.fst, d.snd}]
    simp [Finset.smul_finset_def]
  have hfg : ∀ (g : FreeGroup (Fin k)) x, (edgeGraph T).Reachable v₀ x →
      f (g • x) = f (g • v₀) + f x := fun g x hx => by
    have h : S ((hreachg g).some.append (hx.some.map (trans g))) = f (g • x) := hwalk _
    rw [hS, hmap, hwalk, hwalk] at h
    exact h.symm
  have hgen : ∀ g : FreeGroup (Fin k), f (g • v₀) = 0 := by
    have h1 : f v₀ = 0 := by rw [← hwalk (SimpleGraph.Walk.nil' v₀)]; simp [S, walkChain]
    have hj : ∀ j, f (FreeGroup.of j • v₀) = 0 := fun j => by
      obtain ⟨p, hp⟩ := hloop j
      rw [← hwalk p]
      exact hp
    intro g
    induction g using FreeGroup.induction_on with
    | C1 => rwa [one_smul]
    | of j => exact hj j
    | inv_of j _ =>
      have := hfg (FreeGroup.of j) _ (hreachg (FreeGroup.of j)⁻¹)
      rw [smul_inv_smul, h1, hj, zero_add] at this
      exact this.symm
    | mul a b ha hb => rw [mul_smul, hfg a _ (hreachg b), ha, hb, add_zero]
  refine ⟨f, fun t ht g x hx => by rw [hfg g x (A.reachable hr₀T hv₀ ht hx), hgen, zero_add],
    fun t ht x hx y hy hxy => ?_⟩
  have h := hwalk ((A.reachable hr₀T hv₀ ht hx).some.append
    (SimpleGraph.Walk.cons (show (edgeGraph T).Adj x y from ⟨hxy, t, ht, hx, hy⟩) .nil))
  rw [hS, hwalk] at h
  rw [← h]
  simp [S, walkChain, ← add_assoc, CharTwo.add_self_eq_zero]

end TriangleAction

/-- **The triangles of an equivariant triangulation with colourings of bounded chains.**  A free
group of rank `k` acting freely on triangles, each edge in exactly two of them, has at most twice
as many orbits of triangles as of vertices and four times the rank more, when every finite cycle
of edges is the boundary of a colouring. -/
theorem card_le_of_colouring (hfree : ∀ (g : FreeGroup (Fin k)) (x : α), g • x = x → g = 1)
    {T : Set (Finset α)} (hcard : ∀ t ∈ T, t.card = 3)
    (hsmul : ∀ (g : FreeGroup (Fin k)), ∀ t ∈ T, t.image (g • ·) ∈ T)
    (hother : ∀ t ∈ T, ∀ a ∈ t, ∃! t', t' ∈ T ∧ t' ≠ t ∧ t.erase a ⊆ t')
    (hconn : ∀ S ⊆ T, S.Nonempty →
      (∀ t ∈ S, ∀ t' ∈ T, 2 ≤ (t ∩ t').card → t' ∈ S) → S = T)
    (hcol : ∀ z : Finset (Finset α), (∀ e ∈ z, e.card = 2 ∧ ∃ t ∈ T, e ⊆ t) →
      (∀ x, Even (z.filter (x ∈ ·)).card) →
      ∃ X : Finset α → ZMod 2, ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → ∀ e, e ⊆ t → e ⊆ t' → e.card = 2 →
        X t + X t' = if e ∈ z then 1 else 0)
    {R : Finset (Finset α)} (hRT : ↑R ⊆ T)
    (hR : ∀ t ∈ T, ∃! g : FreeGroup (Fin k), t.image (g • ·) ∈ R)
    (Q : Finset α) (hQ : ∀ t ∈ T, ∀ x ∈ t, ∃ g : FreeGroup (Fin k), g • x ∈ Q) :
    R.card ≤ 2 * Q.card + 4 * k := by
  have A : TriangleAction T R := ⟨hfree, hcard, hsmul, hother, hconn, hRT, hR⟩
  have hfact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases R.eq_empty_or_nonempty with rfl | ⟨r₀, hr₀⟩
  · simp
  have hr₀T : r₀ ∈ T := hRT hr₀
  obtain ⟨v₀, hv₀⟩ : r₀.Nonempty := Finset.card_pos.1 (by rw [hcard _ hr₀T]; norm_num)
  obtain ⟨ℓ, hℓ, hℓR, hℓg⟩ := A.exists_label
  have herase : ∀ (g : FreeGroup (Fin k)) (t : Finset α) (a : α),
      g • t.erase a = (g • t).erase (g • a) := fun g t a =>
    Finset.image_erase (MulAction.injective g) t a
  -- darts at the representatives
  let P := {x : (_ : Finset α) × α // x ∈ R.sigma fun r => r}
  have hrep : ∀ t ∈ T, (ℓ t)⁻¹ • t ∈ R := fun t ht => by
    obtain ⟨r, hr, hrt⟩ := hℓ t ht
    rwa [inv_smul_eq_iff.2 hrt.symm]
  let dart : ∀ (t : Finset α) (a : α), t ∈ T → a ∈ t → P := fun t a ht ha =>
    ⟨⟨(ℓ t)⁻¹ • t, (ℓ t)⁻¹ • a⟩, Finset.mem_sigma.2 ⟨hrep t ht, Finset.smul_mem_smul_finset ha⟩⟩
  have hP : ∀ p : P, p.1.1 ∈ T ∧ p.1.2 ∈ p.1.1 ∧ ℓ p.1.1 = 1 := fun p =>
    ⟨hRT (Finset.mem_sigma.1 p.2).1, (Finset.mem_sigma.1 p.2).2, hℓR _ (Finset.mem_sigma.1 p.2).1⟩
  have hdart : ∀ p : P, dart p.1.1 p.1.2 (hP p).1 (hP p).2.1 = p := fun p =>
    Subtype.ext (by simp [dart, (hP p).2.2])
  choose o ho huo using fun p : P => hother _ (hP p).1 _ (hP p).2.1
  choose a' ha' hae using fun p : P => A.exists_erase_eq (ho p).1
    (A.card_erase (hP p).1 (hP p).2.1) (ho p).2.2
  let ι : P → P := fun p => dart (o p) (a' p) (ho p).1 (ha' p)
  have hι : ∀ (t t' : Finset α) (a b : α) (ht : t ∈ T) (ha : a ∈ t) (ht' : t' ∈ T) (hb : b ∈ t'),
      t' ≠ t → t'.erase b = t.erase a → ι (dart t a ht ha) = dart t' b ht' hb := by
    intro t t' a b ht ha ht' hb hne he
    set p := dart t a ht ha
    have hop : o p = (ℓ t)⁻¹ • t' := (huo p _ ⟨A.smul_mem _ _ ht',
      fun h => hne (MulAction.injective _ h), by
        rw [← herase]
        exact Finset.smul_finset_subset_smul_finset (he ▸ Finset.erase_subset _ _)⟩).symm
    have hb' : a' p = (ℓ t)⁻¹ • b := by
      refine (Finset.erase_inj _ (ha' p)).1 ?_
      rw [hae p, hop, ← herase (ℓ t)⁻¹ t', he, herase]
    exact Subtype.ext (by simp [ι, dart, hop, hb', hℓg _ _ ht', mul_smul])
  have hι2 : ∀ p, ι (ι p) = p := fun p =>
    (hι (o p) p.1.1 (a' p) p.1.2 (ho p).1 (ha' p) (hP p).1 (hP p).2.1 (ho p).2.1.symm
      (hae p).symm).trans (hdart p)
  -- cocycle candidates
  let M : (P → ZMod 2) →ₗ[ZMod 2] (P → ZMod 2) :=
      LinearMap.id + LinearMap.funLeft (ZMod 2) (ZMod 2) ι
  have hPcard : Fintype.card P = 3 * R.card := by
    rw [Fintype.card_coe, Finset.card_sigma, Finset.sum_congr rfl fun r hr => hcard r (hRT hr),
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hM : Fintype.card P ≤ 2 * Module.finrank (ZMod 2) (LinearMap.ker M) :=
    card_le_two_mul_finrank_ker (K := ZMod 2) ι hι2
  -- functions of the darts as functions of the edges
  let w : (P → ZMod 2) →ₗ[ZMod 2] (Finset α → ZMod 2) := LinearMap.pi fun e =>
    if h : ∃ t a, t ∈ T ∧ a ∈ t ∧ t.erase a = e then
      LinearMap.proj (dart h.choose h.choose_spec.choose h.choose_spec.choose_spec.1
        h.choose_spec.choose_spec.2.1) else 0
  have hw : ∀ φ ∈ LinearMap.ker M, ∀ (t : Finset α) (a : α) (ht : t ∈ T) (ha : a ∈ t),
      w φ (t.erase a) = φ (dart t a ht ha) := by
    intro φ hφ t a ht ha
    have key : ∀ (t' : Finset α) (b : α) (ht' : t' ∈ T) (hb : b ∈ t'), t'.erase b = t.erase a →
        φ (dart t' b ht' hb) = φ (dart t a ht ha) := by
      intro t' b ht' hb he
      by_cases hne : t' = t
      · subst hne
        obtain rfl := (Finset.erase_inj _ hb).1 he
        rfl
      · rw [← hι t t' a b ht ha ht' hb hne he]
        have := congrFun hφ (dart t a ht ha)
        simp only [M, LinearMap.add_apply, LinearMap.id_apply, LinearMap.funLeft_apply,
          Pi.add_apply,
          Pi.zero_apply] at this
        exact (CharTwo.add_eq_zero.1 this).symm
    have h : ∃ t' a', t' ∈ T ∧ a' ∈ t' ∧ t'.erase a' = t.erase a := ⟨t, a, ht, ha, rfl⟩
    simp only [w, LinearMap.pi_apply, dif_pos h, LinearMap.proj_apply]
    exact key _ _ h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2.1
      h.choose_spec.choose_spec.2.2
  have hwg : ∀ φ ∈ LinearMap.ker M, ∀ (g : FreeGroup (Fin k)) e, w φ (g • e) = w φ e := by
    intro φ hφ g e
    by_cases h : ∃ t a, t ∈ T ∧ a ∈ t ∧ t.erase a = e
    · obtain ⟨t, a, ht, ha, rfl⟩ := h
      rw [herase, hw φ hφ _ _ (A.smul_mem g t ht) (Finset.smul_mem_smul_finset ha),
        hw φ hφ t a ht ha]
      exact congrArg φ (Subtype.ext (by simp [dart, hℓg g t ht, mul_smul]))
    · have h' : ¬ ∃ t a, t ∈ T ∧ a ∈ t ∧ t.erase a = g • e := fun ⟨t, a, ht, ha, he⟩ =>
        h ⟨g⁻¹ • t, g⁻¹ • a, A.smul_mem _ _ ht, Finset.smul_mem_smul_finset ha, by
          rw [← herase, he, inv_smul_smul]⟩
      simp only [w, LinearMap.pi_apply, dif_neg h, dif_neg h', LinearMap.zero_apply]
  have hreachg : ∀ g : FreeGroup (Fin k), (edgeGraph T).Reachable v₀ (g • v₀) := fun g =>
    A.reachable hr₀T hv₀ (A.smul_mem g _ hr₀T) (Finset.smul_mem_smul_finset hv₀)
  -- the linear conditions
  have hjump : ∀ c : FreeGroup (Fin k) × Fin k, (support (jump T fun t => cone c (ℓ t))).Finite :=
    A.finite_support_jump_cone hℓ hℓg
  let path : ∀ j : Fin k, (edgeGraph T).Walk v₀ (FreeGroup.of j • v₀) := fun j =>
    Classical.choice (hreachg _)
  let ψ : LinearMap.ker M →ₗ[ZMod 2] ((R → ZMod 2) × (Fin k → ZMod 2)) × (Fin k → ZMod 2) :=
    ((LinearMap.pi fun r : R => ∑ a ∈ (r : Finset α),
        (LinearMap.proj ((r : Finset α).erase a)).comp (w.comp (LinearMap.ker M).subtype)).prod
      (LinearMap.pi fun j : Fin k => ((walkChain (path j)).map fun e =>
        (LinearMap.proj e).comp (w.comp (LinearMap.ker M).subtype)).sum)).prod
      (LinearMap.pi fun j : Fin k => ∑ e ∈ (hjump (1, j)).toFinset,
        jump T (fun t => cone (1, j) (ℓ t)) e •
          (LinearMap.proj e).comp (w.comp (LinearMap.ker M).subtype))
  have hsel : ∃ q : α → α, (∀ (g : FreeGroup (Fin k)) x, q (g • x) = q x) ∧
      ∀ t ∈ T, ∀ x ∈ t, q x ∈ Q ∧ ∃ g : FreeGroup (Fin k), g • q x = x := by
    let sel : MulAction.orbitRel.Quotient (FreeGroup (Fin k)) α → α := fun c =>
      if h : ∃ y ∈ Q, (Quotient.mk'' y : MulAction.orbitRel.Quotient (FreeGroup (Fin k)) α) = c
        then h.choose else v₀
    refine ⟨fun x => sel (Quotient.mk'' x), fun g x => congrArg sel (Quotient.sound ⟨g, rfl⟩),
      fun t ht x hx => ?_⟩
    obtain ⟨g, hg⟩ := hQ t ht x hx
    have h : ∃ y ∈ Q, (Quotient.mk'' y : MulAction.orbitRel.Quotient (FreeGroup (Fin k)) α) =
        Quotient.mk'' x := ⟨g • x, hg, Quotient.sound ⟨g, rfl⟩⟩
    simp only [sel, dif_pos h]
    refine ⟨h.choose_spec.1, ?_⟩
    obtain ⟨u, hu⟩ := Quotient.exact' h.choose_spec.2.symm
    exact ⟨u, hu⟩
  obtain ⟨q, hqg, hqQ⟩ := hsel
  let ext : (Q → ZMod 2) →ₗ[ZMod 2] (α → ZMod 2) := LinearMap.pi fun x =>
    if h : q x ∈ Q then LinearMap.proj ⟨q x, h⟩ else 0
  let L : (Q → ZMod 2) →ₗ[ZMod 2] (P → ZMod 2) := LinearMap.pi fun p =>
    ∑ x ∈ p.1.1.erase p.1.2, (LinearMap.proj x).comp ext
  have hker : (LinearMap.ker ψ).map (LinearMap.ker M).subtype ≤ LinearMap.range L := by
    rintro _ ⟨⟨φ, hφ⟩, hψ, rfl⟩
    have h1 := congrArg (fun z => z.1.1) (LinearMap.mem_ker.1 hψ)
    have h2 := congrArg (fun z => z.1.2) (LinearMap.mem_ker.1 hψ)
    have h3 := congrArg (fun z => z.2) (LinearMap.mem_ker.1 hψ)
    simp only [ψ, LinearMap.prod_apply] at h1 h2 h3
    set ω := w φ with hωdef
    have hωg := hwg φ hφ
    have hδ : ∀ t ∈ T, ∑ a ∈ t, ω (t.erase a) = 0 := by
      intro t ht
      obtain ⟨r, hr, hrt⟩ := hℓ t ht
      rw [← hrt, Finset.smul_finset_def, Finset.sum_image (MulAction.injective _).injOn,
        ← Finset.smul_finset_def]
      simp only [← herase, hωdef, hωg]
      simpa [LinearMap.sum_apply] using congrFun h1 ⟨r, hr⟩
    have hcone : ∀ c, boundarySum T ω (fun t => cone c (ℓ t)) = 0 := by
      intro c
      rw [← A.boundarySum_comp_smul hωg _ c.1]
      have : ∀ t ∈ T, cone c (ℓ (c.1 • t)) = cone (1, c.2) (ℓ t) := fun t ht => by
        rw [hℓg _ _ ht]
        simpa using cone_mul_left c.1 (1, c.2) (ℓ t)
      rw [boundarySum, jump_congr this, finsum_eq_sum_of_support_subset _
        (s := (hjump (1, c.2)).toFinset)
        fun x hx => (hjump (1, c.2)).mem_toFinset.2 (left_ne_zero_of_mul hx)]
      simpa [LinearMap.sum_apply] using congrFun h3 c.2
    obtain ⟨f, hfg, hfω⟩ := A.exists_potential hr₀T hv₀ hωg
      (fun p => A.sum_walkChain_eq_zero hℓ hℓg hr₀T hcol hδ hcone p)
      fun j => ⟨path j, by
        simpa [list_sum_apply, List.map_map, Function.comp_def, hωdef] using congrFun h2 j⟩
    refine ⟨fun y => f y, funext fun p => ?_⟩
    obtain ⟨ht, ha, -⟩ := hP p
    obtain ⟨x, y, hxy, he⟩ := Finset.card_eq_two.1 (A.card_erase ht ha)
    have hmem : ∀ z ∈ ({x, y} : Finset α), z ∈ p.1.1 := fun z hz =>
      Finset.mem_of_mem_erase (he ▸ hz)
    have hfq : ∀ z ∈ p.1.1, ext (fun y => f y) z = f z := fun z hz => by
      obtain ⟨hzQ, g, hg⟩ := hqQ _ ht z hz
      have := hfg _ ht g⁻¹ z hz
      rw [show g⁻¹ • z = q z from inv_smul_eq_iff.2 hg.symm] at this
      simp [ext, dif_pos hzQ, this]
    show (∑ z ∈ p.1.1.erase p.1.2, (LinearMap.proj z).comp ext) (fun y => f y) = φ p
    rw [LinearMap.sum_apply, he, Finset.sum_pair hxy, ← congrArg φ (hdart p), ← hw φ hφ _ _ ht ha,
      he, hfω _ ht x (hmem x (by simp)) y (hmem y (by simp)) hxy]
    simp [hfq x (hmem x (by simp)), hfq y (hmem y (by simp))]
  have h := finrank_le_add (LinearMap.ker M) ψ L hker
  simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_coe, Fintype.card_fin] at h
  omega

end LowDimensionalTopology.Polyhedron
