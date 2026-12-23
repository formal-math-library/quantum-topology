import Canon.Lemmas.NormalSurfaces.OrbitCount.Classes
import Canon.Published3.OrbitCounting.Census
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Union
import Mathlib.Data.Multiset.Bind

/-!
# The output of the orbit counting algorithm with orientations

The official output lists the total weights of the orbits of the numbers **with** orientations, and
the weight of a number may depend on its orientation. The proofs do not need such weights: there the
algorithm runs on the numbers `0, …, N - 1`, a number has one weight, and the output has for each
orbit of the numbers **without** orientations its total weight and the information whether it is
one-sided, which means that only one orbit of the numbers with orientations lies over it. Hence the
two outputs differ, and this file proves how.

## Main results

* `Published3.Links.OrbitCensus.census_eq`: the official output for weights that do not depend on
  the orientations, in terms of the output of the proofs.
* `Published3.Links.OrbitCensus.census_eq_map_dedup`: the output of the proofs for all weights, in
  terms of the official output for the weights that list the numbers.
* `Published3.Links.OrbitCensus.exists_census_ne`: for weights that depend on the orientations the
  output of the proofs does not determine the official one.
-/

open Finset Relation Published3.OrbitCounting NormalSurfaces.OrbitCount

namespace Published3.Links.OrbitCensus

/-! ### Numbers with orientations in the proofs -/

section LiftOrbit

variable {N : ℕ} {G : ℕ × Bool → ℕ × Bool → Prop}

open Classical in
/-- The orbit of a number with an orientation, cut to `[0, N)`. -/
noncomputable def liftOrbit (N : ℕ) (G : ℕ × Bool → ℕ × Bool → Prop) (u : ℕ × Bool) :
    Finset (ℕ × Bool) :=
  {v ∈ range N ×ˢ {false, true} | EqvGen G u v}

/-- The numbers in the orbit of a number with an orientation. -/
theorem mem_liftOrbit {u v : ℕ × Bool} : v ∈ liftOrbit N G u ↔ v.1 < N ∧ EqvGen G u v := by
  simp [liftOrbit]

/-- Numbers with orientations in the same orbit have the same orbit. -/
theorem liftOrbit_congr {u v : ℕ × Bool} (h : EqvGen G u v) :
    liftOrbit N G u = liftOrbit N G v := by
  ext w
  simp only [mem_liftOrbit]
  exact and_congr_right fun _ => ⟨.trans _ _ _ (.symm _ _ h), .trans _ _ _ h⟩

/-- The numbers in the orbit of a number. -/
theorem mem_orbit {i j : ℕ} : j ∈ orbit N G i ↔ j < N ∧ Joined G i j := by
  simp [orbit]

/-- Over an orbit of numbers lie at most two orbits of numbers with orientations. -/
theorem image_liftOrbit (hG : IsEven G) {i : ℕ} (hi : i < N) :
    (orbit N G i ×ˢ {false, true}).image (liftOrbit N G) =
      {liftOrbit N G (i, false), liftOrbit N G (i, true)} := by
  classical
  ext o
  simp only [mem_image, mem_product, mem_orbit, mem_insert, mem_singleton, Prod.exists]
  constructor
  · rintro ⟨j, b, ⟨⟨-, s, s', h⟩, -⟩, rfl⟩
    have h' : EqvGen G (i, s ^^ (s' ^^ b)) (j, b) := by
      by_cases hb : s' = b
      · subst hb
        simpa using h
      · have := hG.eqvGen _ _ h
        cases s' <;> cases b <;> simp_all
    rw [← liftOrbit_congr h']
    cases s ^^ (s' ^^ b) <;> simp
  · rintro (rfl | rfl)
    exacts [⟨i, false, ⟨⟨hi, .refl _ _⟩, .inl rfl⟩, rfl⟩,
      ⟨i, true, ⟨⟨hi, .refl _ _⟩, .inr rfl⟩, rfl⟩]

variable {M : Type*} [AddCommMonoid M]

/-- If an orbit of numbers is two-sided, then each orbit over it contains every number once. -/
theorem sum_liftOrbit (hG : IsEven G) {i : ℕ} (h : ¬EqvGen G (i, false) (i, true)) (b : Bool)
    (f : ℕ → M) : ∑ u ∈ liftOrbit N G (i, b), f u.1 = ∑ j ∈ orbit N G i, f j := by
  classical
  have hb : ¬EqvGen G (i, b) (i, !b) := by
    cases b
    · exact h
    · exact fun h' => h (.symm _ _ h')
  have himage : (liftOrbit N G (i, b)).image Prod.fst = orbit N G i := by
    ext j
    simp only [mem_image, mem_liftOrbit, mem_orbit]
    constructor
    · rintro ⟨u, ⟨hu, h⟩, rfl⟩
      exact ⟨hu, _, _, h⟩
    · rintro ⟨hj, s, s', hs⟩
      by_cases hsb : s = b
      · exact ⟨(j, s'), ⟨hj, hsb ▸ hs⟩, rfl⟩
      · have := hG.eqvGen _ _ hs
        exact ⟨(j, !s'), ⟨hj, by cases s <;> cases b <;> simp_all⟩, rfl⟩
  rw [← himage, sum_image]
  rintro ⟨j, c⟩ hc ⟨j', c'⟩ hc' (rfl : j = j')
  refine Prod.ext rfl ?_
  by_contra hcc
  have hc := (mem_liftOrbit.1 (mem_coe.1 hc)).2
  have hc' := (mem_liftOrbit.1 (mem_coe.1 hc')).2
  have h1 := hG.eqvGen _ _ hc'
  refine hb (.trans _ _ _ hc (.symm _ _ ?_))
  cases c <;> cases c' <;> simp_all

/-- If an orbit of numbers is one-sided, then the orbit over it contains every number twice. -/
theorem sum_liftOrbit_of_odd (hG : IsEven G) {i : ℕ} (h : EqvGen G (i, false) (i, true)) (b : Bool)
    (f : ℕ → M) : ∑ u ∈ liftOrbit N G (i, b), f u.1 =
      ∑ j ∈ orbit N G i, f j + ∑ j ∈ orbit N G i, f j := by
  have hb (c : Bool) : EqvGen G (i, b) (i, c) := by
    cases b <;> cases c
    exacts [.refl _, h, .symm _ _ h, .refl _]
  have : liftOrbit N G (i, b) = orbit N G i ×ˢ {false, true} := by
    ext ⟨j, c⟩
    simp only [mem_liftOrbit, mem_product, mem_orbit]
    constructor
    · exact fun h => ⟨⟨h.1, _, _, h.2⟩, by simp⟩
    · rintro ⟨⟨hj, s, s', hs⟩, -⟩
      refine ⟨hj, ?_⟩
      by_cases hsc : s' = c
      · exact hsc ▸ (hb s).trans _ _ _ hs
      · have := hG.eqvGen _ _ hs
        refine (hb (!s)).trans _ _ _ ?_
        cases s' <;> cases c <;> simp_all
  rw [this, ← sum_add_distrib, sum_product]
  exact sum_congr rfl fun j _ => sum_pair Bool.false_ne_true

/-- If one number of an orbit is joined to itself with the other orientation, then all are. -/
theorem odd_congr (hG : IsEven G) {i k : ℕ} (h : Joined G i k)
    (hk : EqvGen G (k, false) (k, true)) : EqvGen G (i, false) (i, true) := by
  obtain ⟨s, s', h⟩ := h
  have h' := hG.eqvGen _ _ h
  have hk' (b : Bool) : EqvGen G (k, b) (k, !b) := by
    cases b
    exacts [hk, .symm _ _ hk]
  have : EqvGen G (i, s) (i, !s) := .trans _ _ _ h (.trans _ _ _ (hk' s') (.symm _ _ h'))
  cases s
  exacts [this, .symm _ _ this]

/-- For weights that do not depend on the orientations, the total weights of the orbits of the
numbers with orientations follow from the output of the proofs. -/
theorem map_sum_liftOrbit (hG : IsEven G) (f : ℕ → M) :
    ((range N ×ˢ {false, true}).image (liftOrbit N G)).val.map (fun o => ∑ u ∈ o, f u.1) =
      (census N G f).bind fun c => if c.2 then {c.1 + c.1} else {c.1, c.1} := by
  classical
  have hd : ((range N).image (orbit N G) : Set (Finset ℕ)).PairwiseDisjoint
      fun c => (c ×ˢ {false, true}).image (liftOrbit N G) := by
    intro c hc c' hc' hcc
    obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_coe.1 hc)
    obtain ⟨j, hj, rfl⟩ := mem_image.1 (mem_coe.1 hc')
    refine disjoint_left.2 fun o ho ho' => hcc ?_
    obtain ⟨u, hu, rfl⟩ := mem_image.1 ho
    obtain ⟨v, hv, hvu⟩ := mem_image.1 ho'
    have hu := mem_orbit.1 (mem_product.1 hu).1
    have hv := mem_orbit.1 (mem_product.1 hv).1
    have h1 : Joined G v.1 u.1 :=
      ⟨_, _, (mem_liftOrbit.1 (hvu ▸ mem_liftOrbit.2 ⟨hu.1, .refl u⟩ : u ∈ liftOrbit N G v)).2⟩
    have h2 : Joined G i j := hu.2.trans hG (h1.symm.trans hG hv.2.symm)
    ext k
    simp only [mem_orbit]
    exact and_congr_right fun _ => ⟨h2.symm.trans hG, h2.trans hG⟩
  have h1 : (range N ×ˢ {false, true}).image (liftOrbit N G) =
      ((range N).image (orbit N G)).disjiUnion _ hd := by
    ext o
    simp only [mem_image, mem_disjiUnion, mem_product]
    constructor
    · rintro ⟨u, ⟨hu, hu'⟩, rfl⟩
      exact ⟨_, ⟨u.1, hu, rfl⟩, u, ⟨mem_orbit.2 ⟨mem_range.1 hu, .refl _ _⟩, hu'⟩, rfl⟩
    · rintro ⟨_, ⟨i, -, rfl⟩, u, ⟨hu, hu'⟩, rfl⟩
      exact ⟨u, ⟨mem_range.2 (mem_orbit.1 hu).1, hu'⟩, rfl⟩
  rw [h1, disjiUnion_val, Multiset.map_bind, census, Multiset.bind_map]
  refine Multiset.bind_congr fun c hc => ?_
  obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_def.2 hc)
  rw [mem_range] at hi
  rw [image_liftOrbit hG hi]
  by_cases h : EqvGen G (i, false) (i, true)
  · rw [liftOrbit_congr h, pair_eq_singleton, singleton_val, Multiset.map_singleton,
      sum_liftOrbit_of_odd hG h, if_pos]
    exact decide_eq_true ⟨i, mem_orbit.2 ⟨hi, .refl _ _⟩, h⟩
  · rw [insert_val_of_notMem, Multiset.map_cons, singleton_val, Multiset.map_singleton,
      sum_liftOrbit hG h, sum_liftOrbit hG h, if_neg]
    · rfl
    · simp only [decide_eq_true_eq, not_exists, not_and]
      exact fun k hk hk' => h (odd_congr hG (mem_orbit.1 hk).2 hk')
    · intro h'
      refine h (mem_liftOrbit.1 (?_ : (i, true) ∈ liftOrbit N G (i, false))).2
      rw [mem_singleton.1 h']
      exact mem_liftOrbit.2 ⟨hi, .refl _⟩

end LiftOrbit

/-! ### The relation of a system of pairings -/

variable {A : Type*} (S : OrientedPairingSystem A)

/-- The pairings of a system as a relation on the numbers less one. -/
def liftRel (u v : ℕ × Bool) : Prop :=
  ∃ g ∈ S.signed, (u.1 + 1 : ℤ) ∈ g.1.domain ∧ (v.1 + 1 : ℤ) = g.1.map (u.1 + 1) ∧
    v.2 = (g.2 ^^ u.2)

variable {S}

/-- The exchange of all orientations respects the relation. -/
theorem isEven_liftRel : IsEven (liftRel S) := by
  rintro u v ⟨g, hg, h₁, h₂, h₃⟩
  exact ⟨g, hg, h₁, h₂, by rw [h₃]; cases g.2 <;> cases u.2 <;> rfl⟩

/-- A pairing of a system carries positive numbers to positive numbers. -/
theorem pos_of_mem {g : IntervalPairing × Bool} (hg : g ∈ S.signed) {x : ℤ} (hx : x ∈ g.1.domain) :
    0 < x ∧ 0 < g.1.map x := by
  have hg' : g.1 ∈ S.pairings := S.map_fst_signed ▸ Multiset.mem_map_of_mem Prod.fst hg
  have h₁ := mem_Icc.1 (S.domain_subset _ hg' hx)
  have h₂ : g.1.map x ∈ g.1.range := by
    simp only [IntervalPairing.domain, IntervalPairing.range, IntervalPairing.map, mem_Ico] at hx ⊢
    split_ifs <;> omega
  have h₃ := mem_Icc.1 (S.range_subset _ hg' h₂)
  omega

/-- The orbits of the numbers with orientations. -/
theorem sameLift_iff (u v : ℕ × Bool) :
    S.SameLift (u.1 + 1, u.2) (v.1 + 1, v.2) ↔ EqvGen (liftRel S) u v := by
  constructor
  · have key : ∀ p q, S.SameLift p q →
        EqvGen (liftRel S) ((p.1 - 1).toNat, p.2) ((q.1 - 1).toNat, q.2) := fun p q h => by
      induction h with
      | rel p q h =>
        obtain ⟨g, hg, h, rfl⟩ := h
        have h' := pos_of_mem hg h
        have e₁ : (((p.1 - 1).toNat : ℤ) + 1) = p.1 := by omega
        exact .rel _ _ ⟨g, hg, by rwa [e₁], by rw [e₁]; dsimp only; omega, rfl⟩
      | refl p => exact .refl _
      | symm p q _ ih => exact .symm _ _ ih
      | trans p q r _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    intro h
    simpa using key _ _ h
  · intro h
    induction h with
    | rel u v h =>
      obtain ⟨g, hg, h₁, h₂, h₃⟩ := h
      exact .rel _ _ ⟨g, hg, h₁, Prod.ext h₂ h₃⟩
    | refl u => exact .refl _
    | symm u v _ ih => exact .symm _ _ ih
    | trans u v w _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- The orbits of the numbers. -/
theorem sameOrbit_iff (i j : ℕ) : S.SameOrbit (i + 1) (j + 1) ↔ Joined (liftRel S) i j := by
  constructor
  · have key : ∀ x y, S.SameOrbit x y →
        Joined (liftRel S) (x - 1).toNat (y - 1).toNat := fun x y h => by
      induction h with
      | rel x y h =>
        obtain ⟨_, hp, h, rfl⟩ := h
        rw [← S.map_fst_signed] at hp
        obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.1 hp
        have h' := pos_of_mem hg h
        have e₁ : (((x - 1).toNat : ℤ) + 1) = x := by omega
        exact ⟨false, g.2 ^^ false, .rel _ _ ⟨g, hg, by rwa [e₁], by rw [e₁]; dsimp only; omega,
          rfl⟩⟩
      | refl x => exact .refl _ _
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans isEven_liftRel ih₂
    intro h
    simpa using key _ _ h
  · rintro ⟨s, s', h⟩
    have key : ∀ u v, EqvGen (liftRel S) u v → S.SameOrbit (u.1 + 1) (v.1 + 1) := fun u v h => by
      induction h with
      | rel u v h =>
        obtain ⟨g, hg, h₁, h₂, -⟩ := h
        exact .rel _ _ ⟨g.1, S.map_fst_signed ▸ Multiset.mem_map_of_mem Prod.fst hg, h₁, h₂⟩
      | refl u => exact .refl _
      | symm u v _ ih => exact .symm _ _ ih
      | trans u v w _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    exact key _ _ h

/-- The official output in terms of the numbers `0, …, N - 1` with orientations. -/
theorem census_eq_map_liftOrbit [AddCommMonoid A] (S : OrientedPairingSystem A) :
    S.census = ((range S.size ×ˢ {false, true}).image (liftOrbit S.size (liftRel S))).val.map
      fun o => ∑ u ∈ o, S.weight (u.1 + 1) u.2 := by
  classical
  let σ : ℕ × Bool ↪ ℤ × Bool := ⟨fun u => (u.1 + 1, u.2), fun u v h => by
    simp only [Prod.mk.injEq, add_left_inj, Nat.cast_inj] at h
    exact Prod.ext h.1 h.2⟩
  have hσ : ∀ u, σ u = ((u.1 + 1 : ℤ), u.2) := fun _ => rfl
  have hI : Icc 1 (S.size : ℤ) ×ˢ {false, true} = (range S.size ×ˢ {false, true}).map σ := by
    ext ⟨x, b⟩
    simp only [mem_product, mem_Icc, mem_map, mem_range, hσ, Prod.mk.injEq]
    exact ⟨fun h => ⟨((x - 1).toNat, b), ⟨by omega, h.2⟩, by omega, rfl⟩,
      fun ⟨u, h, hx, hb⟩ => ⟨by omega, hb ▸ h.2⟩⟩
  let F (p : ℤ × Bool) : Finset (ℤ × Bool) :=
    {q ∈ Icc 1 (S.size : ℤ) ×ˢ {false, true} | S.SameLift p q}
  have hF : ∀ u, F (σ u) = (liftOrbit S.size (liftRel S) u).map σ := fun u => by
    simp only [F, hI, filter_map, liftOrbit]
    exact congrArg (map σ) (filter_congr fun v _ => sameLift_iff u v)
  have himage : (Icc 1 (S.size : ℤ) ×ˢ {false, true}).image F =
      ((range S.size ×ˢ {false, true}).image (liftOrbit S.size (liftRel S))).map
        (mapEmbedding σ).toEmbedding := by
    rw [hI, map_eq_image, map_eq_image, image_image, image_image]
    exact image_congr fun u _ => hF u
  refine (congrArg (fun B : Finset (Finset (ℤ × Bool)) =>
    B.val.map fun o => ∑ p ∈ o, S.weight p.1 p.2) himage).trans ?_
  rw [map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun o _ => sum_map o σ fun p => S.weight p.1 p.2

/-- **The official output for weights that do not depend on the orientations**: a two-sided orbit in
the output of the proofs gives two orbits with its weight, and a one-sided orbit gives one orbit
with twice its weight. -/
theorem census_eq [AddCommMonoid A] (S : OrientedPairingSystem A) {f : ℕ → A}
    (hf : ∀ (i : ℕ) b, S.weight (i + 1) b = f i) :
    S.census = (NormalSurfaces.OrbitCount.census S.size (liftRel S) f).bind fun c =>
      if c.2 then {c.1 + c.1} else {c.1, c.1} := by
  rw [← map_sum_liftOrbit isEven_liftRel, census_eq_map_liftOrbit]
  exact Multiset.map_congr rfl fun o _ => sum_congr rfl fun u _ => hf u.1 u.2

/-- The same pairings with other weights. -/
def withWeight (S : OrientedPairingSystem A) {B : Type*} (w : ℤ → Bool → B) :
    OrientedPairingSystem B where
  size := S.size
  pairings := S.pairings
  weight := w
  domain_subset := S.domain_subset
  range_subset := S.range_subset
  signed := S.signed
  map_fst_signed := S.map_fst_signed

/-- **The output of the proofs** for any weights can be read off from the official output for the
weights that list the numbers: a one-sided orbit contains its numbers twice. -/
theorem census_eq_map_dedup (S : OrientedPairingSystem A) {B : Type*} [AddCommMonoid B]
    (f : ℕ → B) :
    NormalSurfaces.OrbitCount.census S.size (liftRel S) f =
      (withWeight S fun x _ => ({(x - 1).toNat} : Multiset ℕ)).census.dedup.map fun m =>
        (∑ i ∈ m.toFinset, f i, decide ¬m.Nodup) := by
  classical
  let T := withWeight S fun x _ => ({(x - 1).toNat} : Multiset ℕ)
  let O : Finset (Finset ℕ) := (range S.size).image (orbit S.size (liftRel S))
  let P (c : Finset ℕ) : Prop := ∃ i ∈ c, EqvGen (liftRel S) (i, false) (i, true)
  let g (c : Finset ℕ) : Multiset ℕ := if P c then c.val + c.val else c.val
  have hg (c : Finset ℕ) : (g c).toFinset = c := by
    simp only [g]
    split_ifs <;> simp
  have hT : T.census = O.val.bind fun c => if P c then {g c} else {g c, g c} := by
    rw [census_eq T (f := fun i => {i}) fun i _ => by simp [T, withWeight]]
    refine (Multiset.bind_map _ _ _).trans (Multiset.bind_congr fun c _ => ?_)
    simp only [sum_multiset_singleton, decide_eq_true_eq, g]
    split_ifs with h h' h'
    exacts [rfl, absurd h h', absurd h' h, rfl]
  have hdedup : T.census.dedup = O.val.map g := by
    have h1 : (O.val.map g).Nodup := O.nodup.map_on fun c _ c' _ h => by rw [← hg c, h, hg]
    rw [← Multiset.dedup_eq_self.2 h1, Multiset.dedup_ext]
    intro m
    rw [hT, Multiset.mem_bind, Multiset.mem_map]
    refine exists_congr fun c => and_congr_right fun _ => ?_
    split_ifs <;> simp [eq_comm]
  rw [hdedup, Multiset.map_map]
  refine Multiset.map_congr rfl fun c hc => Prod.ext (by simp [hg]) ?_
  obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_def.2 hc)
  have hi' : i ∈ orbit S.size (liftRel S) i := mem_orbit.2 ⟨mem_range.1 hi, .refl _ _⟩
  simp only [Function.comp_apply, decide_eq_decide]
  change P _ ↔ ¬(g _).Nodup
  simp only [g]
  split_ifs with h
  · exact iff_of_true h fun h' => Multiset.disjoint_left.1 (Multiset.nodup_add.1 h').2.2 hi' hi'
  · exact iff_of_false h (not_not.2 (nodup _))

/-- Two numbers that a pairing carries to each other. If `b` is true, then it exchanges the
orientations. The weights are intersection numbers with signs. -/
def pair (b : Bool) : OrientedPairingSystem ℤ where
  size := 2
  pairings := {.between 1 2 1 false}
  weight _ c := if c then -1 else 1
  domain_subset := by decide
  range_subset := by decide
  signed := {(.between 1 2 1 false, b)}
  map_fst_signed := rfl

/-- The relation on the two numbers. -/
theorem liftRel_pair {b : Bool} {u v : ℕ × Bool} :
    liftRel (pair b) u v ↔ u.1 = 0 ∧ v.1 = 1 ∧ v.2 = (b ^^ u.2) := by
  simp only [liftRel, pair, Multiset.mem_singleton, exists_eq_left, IntervalPairing.between,
    IntervalPairing.domain, IntervalPairing.map, mem_Ico, Bool.false_eq_true, if_false]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨by omega, by omega, h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨by omega, by omega, h3⟩⟩

/-- Two numbers with orientations lie in one orbit if their orientations agree, after that of the
second number has been exchanged if the pairing asks for it. -/
theorem eqvGen_pair {b : Bool} {u v : ℕ × Bool} (hu : u.1 < 2) (hv : v.1 < 2) :
    EqvGen (liftRel (pair b)) u v ↔
      (u.2 ^^ (b && decide (u.1 = 1))) = (v.2 ^^ (b && decide (v.1 = 1))) := by
  constructor
  · intro h
    clear hu hv
    induction h with
    | rel u v h =>
      obtain ⟨h1, h2, h3⟩ := liftRel_pair.1 h
      rw [h1, h2, h3]
      cases b <;> cases u.2 <;> rfl
    | refl u => rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · obtain ⟨i, c⟩ := u
    obtain ⟨j, d⟩ := v
    have h (c : Bool) : EqvGen (liftRel (pair b)) (0, c) (1, b ^^ c) :=
      .rel _ _ (liftRel_pair.2 ⟨rfl, rfl, rfl⟩)
    intro hcd
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · simp at hcd
      exact hcd ▸ .refl _
    · have := h c
      cases b <;> cases c <;> cases d <;> simp_all
    · have := (h d).symm
      cases b <;> cases c <;> cases d <;> simp_all
    · simp at hcd
      exact hcd ▸ .refl _

/-- In both cases the two numbers form a two-sided orbit. -/
theorem census_pair (b : Bool) (f : ℕ → ℤ) :
    NormalSurfaces.OrbitCount.census 2 (liftRel (pair b)) f = {(f 0 + f 1, false)} := by
  classical
  have h1 : ∀ i ∈ range 2, orbit 2 (liftRel (pair b)) i = {0, 1} := by
    intro i hi
    ext j
    rw [mem_orbit, mem_insert, mem_singleton]
    refine ⟨fun h => by omega, fun h => ?_⟩
    have hj : j < 2 := by omega
    refine ⟨hj, false, (b && decide (i = 1)) ^^ (b && decide (j = 1)), ?_⟩
    rw [eqvGen_pair (mem_range.1 hi) hj]
    simp
  have h2 : ¬∃ i ∈ ({0, 1} : Finset ℕ), EqvGen (liftRel (pair b)) (i, false) (i, true) := by
    rintro ⟨i, hi, h⟩
    rw [mem_insert, mem_singleton] at hi
    rw [eqvGen_pair (by dsimp only; omega) (by dsimp only; omega)] at h
    revert h
    cases b && decide (i = 1) <;> simp
  rw [NormalSurfaces.OrbitCount.census, image_congr h1, image_const ⟨0, by simp⟩, singleton_val,
    Multiset.map_singleton, sum_pair Nat.zero_ne_one, decide_eq_false h2]

/-- The two total intersection numbers in the official output. -/
theorem mem_census_pair {b : Bool} {a : ℤ} : a ∈ (pair b).census ↔
    ∃ c : Bool, a = (if c then -1 else 1) + if b ^^ c then -1 else 1 := by
  have h1 (i : ℕ) (hi : i < 2) (c : Bool) : liftOrbit 2 (liftRel (pair b)) (i, c) =
      {(0, c ^^ (b && decide (i = 1))), (1, b ^^ (c ^^ (b && decide (i = 1))))} := by
    ext ⟨j, d⟩
    rw [mem_liftOrbit, mem_insert, mem_singleton, Prod.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨hj, h⟩
      rw [eqvGen_pair hi hj] at h
      dsimp only at h hj
      rw [h]
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      all_goals cases b <;> cases d <;> simp
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      all_goals
        refine ⟨by simp, (eqvGen_pair hi (by simp)).2 ?_⟩
        cases b <;> cases c <;> simp
  rw [census_eq_map_liftOrbit]
  simp only [Multiset.mem_map, mem_val, mem_image, mem_product]
  constructor
  · rintro ⟨_, ⟨u, ⟨hu, -⟩, rfl⟩, rfl⟩
    exact ⟨u.2 ^^ (b && decide (u.1 = 1)), by
      rw [show (pair b).size = 2 from rfl, ← Prod.mk.eta (p := u), h1 _ (mem_range.1 hu),
        sum_pair (by simp)]
      rfl⟩
  · rintro ⟨c, rfl⟩
    refine ⟨_, ⟨(0, c), ⟨by simp [pair], by simp⟩, rfl⟩, ?_⟩
    rw [show (pair b).size = 2 from rfl, h1 0 (by simp), sum_pair (by simp)]
    simp [pair]

/-- **Weights that depend on the orientations**: there are two systems with equal sizes and weights
for which the outputs of the proofs agree, whatever the weights are there, but not the official
ones. The official output has the total intersection numbers `2` and `-2` in one case and twice `0`
in the other one. -/
theorem exists_census_ne : ∃ S T : OrientedPairingSystem ℤ, S.size = T.size ∧ S.weight = T.weight ∧
    (∀ f : ℕ → ℤ, NormalSurfaces.OrbitCount.census S.size (liftRel S) f =
      NormalSurfaces.OrbitCount.census T.size (liftRel T) f) ∧ S.census ≠ T.census := by
  refine ⟨pair false, pair true, rfl, rfl,
    fun f => (census_pair false f).trans (census_pair true f).symm, fun h => ?_⟩
  obtain ⟨c, hc⟩ := mem_census_pair.1
    (h ▸ mem_census_pair.2 ⟨true, rfl⟩ : (0 : ℤ) ∈ (pair false).census)
  revert hc
  cases c <;> decide

end Published3.Links.OrbitCensus
