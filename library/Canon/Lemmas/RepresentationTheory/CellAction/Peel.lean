import Canon.Lemmas.Braid.Anchor.Knitting
import Canon.Lemmas.RepresentationTheory.CellAction.Anchors
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Peeling alternating twists off an anchor

A path for two letters is a sequence of vertices over them, each linked for these letters to its
neighbours in the sequence alone. Along it the classes of successive cones of alternating twists
form a knitting, so fewer twists than the length of the path plus one create no anchor on it.
-/

open MvPolynomial

namespace CellAction

open CellComplex

variable {k S V : Type} [Field k] [NeZero (2 : k)] [Fintype S] [DecidableEq S]
  {Ω : Weights k S} {𝒞 : Cells Ω V} {Λ : Links 𝒞}

namespace TwistCone

variable {M L N : Type} [AddCommGroup M] [Module (MvPolynomial S k) M] [AddCommGroup L]
  [Module (MvPolynomial S k) L] [AddCommGroup N] [Module (MvPolynomial S k) N]
  {X' : CellComplex k S M} {Y : CellComplex k S L} {t : S} {v : V}
  (K : TwistCone Ω X' Y t N)

include K in
/-- An element of the twist that bounds in the cone is, at every target, the image of one cycle at
the vertex, up to boundaries. -/
theorem exists_of_isBoundary (hne : 𝒞.π v ≠ t) {a b : ℤ} {e : N} (he : 𝒞.IsSolution v e)
    (hb : IsBoundary 𝒞 Y v a b (K.j e)) :
    ∃ z, IsCycle 𝒞 X' v (a - 1) b z ∧ ∀ w ∈ Λ.targets v t,
      IsBoundary 𝒞 X' w (a + 𝒞.depth v - 𝒞.depth w) b
        (Λ.transport K.isTwist v w e - (C K.c : MvPolynomial S k) • Λ.unitCoeff v w • z) := by
  obtain ⟨n, hn, hns, hnm⟩ := hb
  refine ⟨K.q n, ⟨?_, hns.map K.q, ?_⟩, fun w hw => ?_⟩
  · have := K.q_mem hn
    rwa [show b - 1 + 1 = b by ring] at this
  · have h1 := hnm.map K.q
    rw [map_sub, K.q_j, K.q_d, zero_sub, neg_neg] at h1
    exact h1
  · refine ⟨Λ.transport K.isTwist v w (K.r n), K.transport_mem Λ hw hn,
      Λ.isSolution_transport' K.isTwist hw (hns.map K.r), ?_⟩
    have h1 := (Λ.negligible_iff_transport K.isTwist hne
      (he.sub (((hns.map K.r).map K.dN).add ((hns.map K.q).map K.unit)))).1
      (by rw [← K.r_d, ← K.r_j e, ← map_sub]; exact hnm.map K.r) w hw
    rw [map_sub, map_add, K.transport_dN, K.transport_unit Λ hw] at h1
    convert h1 using 1
    abel

end TwistCone

open Classical in
/-- `Links.exists_back`, for a twist whose letter equals that of the vertex. -/
theorem negligible_back {v w v' : V} {r r' : S} (hw : w ∈ Λ.targets v r') (hr : 𝒞.π v = r)
    (hv' : v' ∈ Λ.targets w r) {M N : Type} [AddCommGroup M] [Module (MvPolynomial S k) M]
    [AddCommGroup N] [Module (MvPolynomial S k) N] {u : M →+ N} (h : Ω.IsTwist r u) {m : M}
    (hm : 𝒞.IsSolution v m) :
    𝒞.Negligible v' (Λ.transport h w v' (Λ.unitCoeff v w • u m) -
      (C (if v' = v then (Λ.exists_back hw).choose else 0) : MvPolynomial S k) • m) := by
  subst hr
  exact (Λ.exists_back hw).choose_spec.2 v' hv' h hm

/-- Vertices at the places `1, …, m - 1` over two letters, each linked for these letters exactly
to its neighbours. -/
structure Path (Λ : Links 𝒞) (s u : S) (m : ℤ) where
  place : ℤ → V
  injective : ∀ {i j}, 1 ≤ i → i < m → 1 ≤ j → j < m → place i = place j → i = j
  letter : ∀ {i}, 1 ≤ i → i < m → 𝒞.π (place i) = s ∨ 𝒞.π (place i) = u
  mem_targets : ∀ {i t w}, 1 ≤ i → i < m → (t = s ∨ t = u) → t ≠ 𝒞.π (place i) →
    (w ∈ Λ.targets (place i) t ↔
      ∃ j, 1 ≤ j ∧ j < m ∧ (j = i - 1 ∨ j = i + 1) ∧ w = place j)

variable {M N : ℕ → Type} [∀ p, AddCommGroup (M p)] [∀ p, Module (MvPolynomial S k) (M p)]
  [∀ p, AddCommGroup (N p)] [∀ p, Module (MvPolynomial S k) (N p)]
  (X : ∀ p, CellComplex k S (M p)) {t : ℕ → S}
  (K : ∀ p, TwistCone Ω (X p) (X (p + 1)) (t p) (N p)) {m : ℤ} (P : Path Λ (t 0) (t 1) m)

/-- The data of a sequence of twists alternating along a path. -/
structure Alternates (t : ℕ → S) : Prop where
  periodic : ∀ p, t (p + 2) = t p
  ne : t 0 ≠ t 1

namespace Alternates

omit [Fintype S] [DecidableEq S]

variable {t : ℕ → S} (h : Alternates t)
include h

theorem succ_ne (p : ℕ) : t p ≠ t (p + 1) := by
  induction p with
  | zero => exact h.ne
  | succ p ih => rw [h.periodic]; exact ih.symm

theorem eq_or (p : ℕ) : t p = t 0 ∨ t p = t 1 := by
  induction p using Nat.twoStepInduction with
  | zero => exact Or.inl rfl
  | one => exact Or.inr rfl
  | more p ih _ => rwa [h.periodic]

theorem eq_of_eq_or (p : ℕ) {s : S} (hs : s = t 0 ∨ s = t 1) (hne : s ≠ t p) : s = t (p + 1) := by
  rcases h.eq_or p with hp | hp <;> rcases h.eq_or (p + 1) with hp' | hp' <;>
    rcases hs with rfl | rfl <;>
    first | exact hp'.symm | exact absurd hp.symm hne | exact absurd (hp.trans hp'.symm) (h.succ_ne p)

end Alternates

namespace Path

variable {P}

/-- The place `i` carries a twist at stage `p`. -/
def Live (P : Path Λ (t 0) (t 1) m) (p : ℕ) (i : ℤ) : Prop :=
  1 ≤ i ∧ i < m ∧ 𝒞.π (P.place i) = t p

theorem live_neighbour (ht : Alternates t) {p : ℕ} {i j : ℤ} (hi : P.Live p i) (hj1 : 1 ≤ j)
    (hjm : j < m) (hij : j = i - 1 ∨ j = i + 1) :
    P.Live (p + 1) j ∧ P.place j ∈ Λ.targets (P.place i) (t (p + 1)) := by
  have hw := (P.mem_targets hi.1 hi.2.1 (ht.eq_or (p + 1))
    (hi.2.2 ▸ (ht.succ_ne p).symm)).2 ⟨j, hj1, hjm, hij, rfl⟩
  exact ⟨⟨hj1, hjm, Λ.π_eq hw⟩, hw⟩

theorem live_or (ht : Alternates t) (p : ℕ) {i : ℤ} (h1 : 1 ≤ i) (hm : i < m) :
    P.Live p i ∨ P.Live (p + 1) i := by
  by_cases h : 𝒞.π (P.place i) = t p
  · exact Or.inl ⟨h1, hm, h⟩
  · exact Or.inr ⟨h1, hm, ht.eq_of_eq_or p (P.letter h1 hm) h⟩

theorem not_live_succ (ht : Alternates t) {p : ℕ} {i : ℤ} (hi : P.Live p i) :
    ¬P.Live (p + 1) i := fun h => ht.succ_ne p (hi.2.2.symm.trans h.2.2)

variable (P)

/-- The cycles at one place and stage: none off the path or at the other letter. -/
def cycles (p : ℕ) (l b : ℤ) (i : ℤ) : AddSubgroup (M p) where
  carrier := {z | IsCycle 𝒞 (X p) (P.place i) (-l - b - 𝒞.depth (P.place i)) b z ∧
    (¬P.Live p i → z = 0)}
  zero_mem' := ⟨IsCycle.zero, fun _ => rfl⟩
  add_mem' h h' := ⟨h.1.add h'.1, fun hl => by rw [h.2 hl, h'.2 hl, add_zero]⟩
  neg_mem' h := ⟨h.1.neg, fun hl => by rw [h.2 hl, neg_zero]⟩

/-- The boundaries among the cycles at one place and stage. -/
def boundaries (p : ℕ) (l b : ℤ) (i : ℤ) : AddSubgroup (P.cycles X p l b i) where
  carrier := {z | IsBoundary 𝒞 (X p) (P.place i) (-l - b - 𝒞.depth (P.place i)) b z.1}
  zero_mem' := IsBoundary.zero
  add_mem' h h' := h.add h'
  neg_mem' h := h.neg

/-- The classes at one place and stage. -/
abbrev Classes (p : ℕ) (l b : ℤ) (i : ℤ) : Type :=
  P.cycles X p l b i ⧸ P.boundaries X p l b i

open Classical in
/-- The scalar of a transport to a neighbour and back. -/
noncomputable def backCoeff (i j : ℤ) : k :=
  if h : P.place j ∈ Λ.targets (P.place i) (𝒞.π (P.place j)) then (Λ.exists_back h).choose else 1

theorem backCoeff_ne_zero (i j : ℤ) : P.backCoeff i j ≠ 0 := by
  rw [backCoeff]
  split
  · next h => exact (Λ.exists_back h).choose_spec.1
  · exact one_ne_zero

/-- The scalars that make the maps between successive stages a knitting. -/
noncomputable def coeff : ℕ → ℤ → ℤ → k
  | 0, _, _ => 1
  | p + 1, i, j => (K (p + 1)).c / (P.backCoeff i j * coeff p j i)

theorem coeff_ne_zero (p : ℕ) (i j : ℤ) : P.coeff X K p i j ≠ 0 := by
  induction p generalizing i j with
  | zero => exact one_ne_zero
  | succ p ih =>
    exact div_ne_zero (K (p + 1)).c_ne_zero (mul_ne_zero (P.backCoeff_ne_zero i j) (ih j i))

/-- The image of an element at a neighbour, before the inclusion in the cone. -/
noncomputable def image (p : ℕ) (i j : ℤ) : M p →+ N p :=
  (DistribSMul.toAddMonoidHom (N p) ((C (P.coeff X K p i j) : MvPolynomial S k) *
    Λ.unitCoeff (P.place i) (P.place j))).comp (K p).u

variable {l b : ℤ}

theorem isCycle_image (ht : Alternates t) {p : ℕ} {i j : ℤ} (hi : P.Live p i) (hj1 : 1 ≤ j)
    (hjm : j < m) (hij : j = i - 1 ∨ j = i + 1) {z : M p} (hz : z ∈ P.cycles X p l b i) :
    (K p).j (P.image X K p i j z) ∈ P.cycles X (p + 1) l b j := by
  obtain ⟨hj, hw⟩ := live_neighbour ht hi hj1 hjm hij
  refine ⟨?_, fun h => absurd hj h⟩
  have h1 := ((K (p + 1)).isCycle_unitCoeff Λ hw ((K p).isCycle_ju hi.2.2 hz.1)).smul
    (P.coeff X K p i j)
  rw [show -l - b - 𝒞.depth (P.place i) - 1 + 1 + 𝒞.depth (P.place i) - 𝒞.depth (P.place j) =
    -l - b - 𝒞.depth (P.place j) by ring] at h1
  simpa [image, mul_smul] using h1

theorem isBoundary_image (ht : Alternates t) {p : ℕ} {i j : ℤ} (hi : P.Live p i) (hj1 : 1 ≤ j)
    (hjm : j < m) (hij : j = i - 1 ∨ j = i + 1) {a : ℤ} {z : M p}
    (hzs : 𝒞.IsSolution (P.place i) z) (hz : IsBoundary 𝒞 (X p) (P.place i) a b z) :
    IsBoundary 𝒞 (X (p + 1)) (P.place j) (a + 𝒞.depth (P.place i) - 𝒞.depth (P.place j)) b
      ((K p).j (P.image X K p i j z)) := by
  obtain ⟨-, hw⟩ := live_neighbour ht hi hj1 hjm hij
  have hju : 𝒞.IsSolution (P.place i) ((K p).j ((K p).u z)) := by
    have ht' : Ω.IsTwist (𝒞.π (P.place i)) (K p).u := by rw [hi.2.2]; exact (K p).isTwist
    exact (Cells.isSolution_u ht' hzs).map (K p).j
  have h1 := ((K (p + 1)).isBoundary_unitCoeff Λ hw hju
    (((K p).isBoundary_ju hi.2.2).2 hz)).smul (P.coeff X K p i j)
  rw [show a - 1 + 1 + 𝒞.depth (P.place i) = a + 𝒞.depth (P.place i) by ring] at h1
  simpa [image, mul_smul] using h1

open Classical in
/-- The map on cycles between neighbours at successive stages. -/
noncomputable def cycleMap (ht : Alternates t) (l b : ℤ) (p : ℕ) (i j : ℤ) :
    P.cycles X p l b i →+ P.cycles X (p + 1) l b j where
  toFun z := if h : P.Live p i ∧ 1 ≤ j ∧ j < m ∧ (j = i - 1 ∨ j = i + 1)
    then ⟨_, P.isCycle_image X K ht h.1 h.2.1 h.2.2.1 h.2.2.2 z.2⟩ else 0
  map_zero' := by split_ifs <;> ext <;> simp
  map_add' z z' := by split_ifs <;> ext <;> simp

/-- The map on classes between neighbours at successive stages. -/
noncomputable def classMap (ht : Alternates t) (l b : ℤ) (p : ℕ) (i j : ℤ) :
    P.Classes X p l b i →+ P.Classes X (p + 1) l b j :=
  QuotientAddGroup.map _ _ (P.cycleMap X K ht l b p i j) fun z hz => by
    rw [AddSubgroup.mem_comap]
    simp only [cycleMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    split_ifs with h
    · have h1 := P.isBoundary_image X K ht h.1 h.2.1 h.2.2.1 h.2.2.2 z.2.1.sol hz
      rwa [show -l - b - 𝒞.depth (P.place i) + 𝒞.depth (P.place i) - 𝒞.depth (P.place j) =
        -l - b - 𝒞.depth (P.place j) by ring] at h1
    · exact zero_mem _

theorem classMap_mk (ht : Alternates t) {p : ℕ} {i j : ℤ} (z : P.cycles X p l b i)
    (h : P.Live p i ∧ 1 ≤ j ∧ j < m ∧ (j = i - 1 ∨ j = i + 1)) :
    P.classMap X K ht l b p i j z =
      (⟨_, P.isCycle_image X K ht h.1 h.2.1 h.2.2.1 h.2.2.2 z.2⟩ :
        P.cycles X (p + 1) l b j) := by
  simp [classMap, cycleMap, h]

theorem mk_eq_zero {p : ℕ} {i : ℤ} {z : P.cycles X p l b i} :
    (z : P.Classes X p l b i) = 0 ↔
      IsBoundary 𝒞 (X p) (P.place i) (-l - b - 𝒞.depth (P.place i)) b z.1 :=
  QuotientAddGroup.eq_zero_iff z

theorem classes_eq_zero {p : ℕ} {i : ℤ} (h : ¬P.Live p i) (y : P.Classes X p l b i) : y = 0 := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [mk_eq_zero, z.2.2 h]
  exact IsBoundary.zero

/-- The two sides of a cancellation at a place, read at the neighbours in the cycle below. -/
theorem exists_cycle_of_cancel (ht : Alternates t) {p : ℕ} {i : ℤ} (hi : P.Live (p + 1) i)
    {f : P.Classes X p l b (i - 1)} {g : P.Classes X p l b (i + 1)}
    (hfg : P.classMap X K ht l b p (i - 1) i f + P.classMap X K ht l b p (i + 1) i g = 0) :
    ∃ z, IsCycle 𝒞 (X p) (P.place i) (-l - b - 𝒞.depth (P.place i) - 1) b z ∧
      (∀ z₀ : P.cycles X p l b (i - 1), (z₀ : P.Classes X p l b (i - 1)) = f →
        1 ≤ i - 1 → IsBoundary 𝒞 (X p) (P.place (i - 1))
          (-l - b - 𝒞.depth (P.place (i - 1))) b
          ((C (P.coeff X K p (i - 1) i * P.backCoeff (i - 1) i) : MvPolynomial S k) • z₀.1 -
            (C (K p).c : MvPolynomial S k) •
              Λ.unitCoeff (P.place i) (P.place (i - 1)) • z)) ∧
      ∀ z₀ : P.cycles X p l b (i + 1), (z₀ : P.Classes X p l b (i + 1)) = g →
        i + 1 < m → IsBoundary 𝒞 (X p) (P.place (i + 1))
          (-l - b - 𝒞.depth (P.place (i + 1))) b
          ((C (P.coeff X K p (i + 1) i * P.backCoeff (i + 1) i) : MvPolynomial S k) • z₀.1 -
            (C (K p).c : MvPolynomial S k) •
              Λ.unitCoeff (P.place i) (P.place (i + 1)) • z) := by
  classical
  have hπ : 𝒞.π (P.place i) ≠ t p := hi.2.2 ▸ (ht.succ_ne p).symm
  have hside : ∀ j, (j = i - 1 ∨ j = i + 1) → 1 ≤ j → j < m →
      P.Live p j ∧ P.place j ∈ Λ.targets (P.place i) (t p) ∧
        P.place i ∈ Λ.targets (P.place j) (t (p + 1)) := by
    intro j hj h1 hm
    have h := live_neighbour (P := P) ht hi h1 hm hj
    rw [Live, ht.periodic] at h
    exact ⟨h.1, h.2, (live_neighbour ht h.1 hi.1 hi.2.1 (by omega)).2⟩
  -- representatives, and the element of the twist that they give
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective f
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective g
  let part : ∀ j, P.cycles X p l b j → N p := fun j z₀ =>
    if j = i - 1 ∨ j = i + 1 then if 1 ≤ j ∧ j < m then P.image X K p j i z₀.1 else 0 else 0
  have hmap : ∀ j (hj : j = i - 1 ∨ j = i + 1) (z₀ : P.cycles X p l b j),
      ∃ w : P.cycles X (p + 1) l b i, P.classMap X K ht l b p j i z₀ = w ∧
        w.1 = (K p).j (part j z₀) ∧ 𝒞.IsSolution (P.place i) (part j z₀) := by
    intro j hj z₀
    simp only [part, if_pos hj]
    by_cases h : 1 ≤ j ∧ j < m
    · have hl := (hside j hj h.1 h.2).1
      refine ⟨_, P.classMap_mk X K ht z₀ ⟨hl, hi.1, hi.2.1, by omega⟩, by simp [if_pos h], ?_⟩
      rw [if_pos h]
      have := (P.isCycle_image X K ht hl hi.1 hi.2.1 (by omega) z₀.2).1.sol.map (K p).r
      rwa [(K p).r_j] at this
    · refine ⟨0, ?_, by simp [if_neg h], by rw [if_neg h]; exact Cells.IsSolution.zero⟩
      rw [P.classes_eq_zero X (fun hl => h ⟨hl.1, hl.2.1⟩) (z₀ : P.Classes X p l b j), map_zero,
        QuotientAddGroup.mk_zero]
  obtain ⟨w₁, e₁, hw₁, hs₁⟩ := hmap _ (Or.inl rfl) f
  obtain ⟨w₂, e₂, hw₂, hs₂⟩ := hmap _ (Or.inr rfl) g
  rw [e₁, e₂, ← QuotientAddGroup.mk_add, mk_eq_zero, AddSubgroup.coe_add, hw₁, hw₂,
    ← map_add] at hfg
  obtain ⟨z, hz, hzw⟩ := (K p).exists_of_isBoundary (Λ := Λ) hπ (hs₁.add hs₂) hfg
  refine ⟨z, hz, ?_⟩
  -- the transport of the part of a neighbour
  have hpart : ∀ j (hj : j = i - 1 ∨ j = i + 1) (z₀ : P.cycles X p l b j) j'
      (hj' : j' = i - 1 ∨ j' = i + 1) (h1 : 1 ≤ j') (hm : j' < m),
      𝒞.Negligible (P.place j')
        (Λ.transport (K p).isTwist (P.place i) (P.place j') (part j z₀) -
          (C (if j' = j then P.coeff X K p j i * P.backCoeff j i else 0) : MvPolynomial S k) •
            z₀.1) := by
    intro j hj z₀ j' hj' h1 hm
    simp only [part, if_pos hj]
    by_cases h : 1 ≤ j ∧ j < m
    swap
    · rw [if_neg h, map_zero, zero_sub,
        z₀.2.2 (fun hl => h ⟨hl.1, hl.2.1⟩), smul_zero, neg_zero]
      exact Cells.Negligible.zero
    rw [if_pos h]
    obtain ⟨hl, -, hw⟩ := hside j hj h.1 h.2
    obtain ⟨hl', hw', -⟩ := hside j' hj' h1 hm
    have hx : P.place i ∈ Λ.targets (P.place j) (𝒞.π (P.place i)) := hi.2.2.symm ▸ hw
    have h2 := (negligible_back hx hl.2.2 hw' (K p).isTwist z₀.2.1.sol).smul
      (C (P.coeff X K p j i) : MvPolynomial S k)
    have hiff : (P.place j' = P.place j) ↔ j' = j :=
      ⟨P.injective h1 hm h.1 h.2, fun e => e ▸ rfl⟩
    rw [smul_sub, ← Λ.transport_smul _ (Ω.refl_C _ _), smul_smul, smul_smul, ← map_mul] at h2
    convert h2 using 3
    · simp [image]
    · by_cases e : j' = j
      · subst e; simp [backCoeff, dif_pos hx]
      · simp [e, hiff]
  have hmain : ∀ j' (hj' : j' = i - 1 ∨ j' = i + 1) (h1 : 1 ≤ j') (hm : j' < m),
      IsBoundary 𝒞 (X p) (P.place j') (-l - b - 𝒞.depth (P.place j')) b
        ((C (if j' = i - 1 then P.coeff X K p (i - 1) i * P.backCoeff (i - 1) i else 0) :
            MvPolynomial S k) • f.1 +
          (C (if j' = i + 1 then P.coeff X K p (i + 1) i * P.backCoeff (i + 1) i else 0) :
            MvPolynomial S k) • g.1 -
          (C (K p).c : MvPolynomial S k) • Λ.unitCoeff (P.place i) (P.place j') • z) := by
    intro j' hj' h1 hm
    have hb := hzw _ (hside j' hj' h1 hm).2.1
    rw [show -l - b - 𝒞.depth (P.place i) + 𝒞.depth (P.place i) - 𝒞.depth (P.place j') =
      -l - b - 𝒞.depth (P.place j') by ring, map_add] at hb
    convert hb.add (IsBoundary.of_negligible
      ((hpart _ (Or.inl rfl) f j' hj' h1 hm).add (hpart _ (Or.inr rfl) g j' hj' h1 hm))).neg
      using 1
    abel
  refine ⟨fun z₀ he h1 => ?_, fun z₀ he hm => ?_⟩
  · have h2 := hmain (i - 1) (Or.inl rfl) h1 (by have := hi.2.1; omega)
    rw [if_pos rfl, if_neg (by omega), map_zero, zero_smul, add_zero] at h2
    have h3 := (P.mk_eq_zero X).1 (show ((z₀ - f : P.cycles X p l b (i - 1)) :
      P.Classes X p l b (i - 1)) = 0 by rw [QuotientAddGroup.mk_sub, he, sub_self])
    convert h2.add (h3.smul (P.coeff X K p (i - 1) i * P.backCoeff (i - 1) i)) using 1
    rw [AddSubgroup.coe_sub, smul_sub]
    abel
  · have h2 := hmain (i + 1) (Or.inr rfl) (by have := hi.1; omega) hm
    rw [if_pos rfl, if_neg (by omega), map_zero, zero_smul, zero_add] at h2
    have h3 := (P.mk_eq_zero X).1 (show ((z₀ - g : P.cycles X p l b (i + 1)) :
      P.Classes X p l b (i + 1)) = 0 by rw [QuotientAddGroup.mk_sub, he, sub_self])
    convert h2.add (h3.smul (P.coeff X K p (i + 1) i * P.backCoeff (i + 1) i)) using 1
    rw [AddSubgroup.coe_sub, smul_sub]
    abel

include K in
/-- The classes along a path of a sequence of alternating twists form a knitting, if the first
complex has no anchors of the level one higher on the path. -/
theorem isKnitting (ht : Alternates t)
    (h0 : ∀ i, 1 ≤ i → i < m → ¬Anchor 𝒞 (X 0) (P.place i) (l + 1)) :
    Anchor.IsKnitting (W := fun p i => P.Classes X p l b i) (P.classMap X K ht l b) m where
  eq_zero p i hi y := P.classes_eq_zero X (fun ⟨_, _, _⟩ => by omega) y
  first i h1 hm f g hfg := by
    rcases live_or (P := P) ht 0 h1 hm with hi | hi
    · constructor <;> refine P.classes_eq_zero X (fun hl => ?_) _
      · exact not_live_succ ht hl
          (live_neighbour ht hi hl.1 hl.2.1 (Or.inl rfl)).1
      · exact not_live_succ ht hl
          (live_neighbour ht hi hl.1 hl.2.1 (Or.inr rfl)).1
    obtain ⟨z, hz, hzf, hzg⟩ := P.exists_cycle_of_cancel X K ht hi hfg
    have hzb : IsBoundary 𝒞 (X 0) (P.place i) (-l - b - 𝒞.depth (P.place i) - 1) b z := by
      by_contra hb
      exact h0 i h1 hm ⟨_, b, z, by ring, hz, hb⟩
    have hkey : ∀ j, (j = i - 1 ∨ j = i + 1) → ∀ z₀ : P.cycles X 0 l b j, 1 ≤ j → j < m →
        IsBoundary 𝒞 (X 0) (P.place j) (-l - b - 𝒞.depth (P.place j)) b
          ((C (P.coeff X K 0 j i * P.backCoeff j i) : MvPolynomial S k) • z₀.1 -
            (C (K 0).c : MvPolynomial S k) • Λ.unitCoeff (P.place i) (P.place j) • z) →
        (z₀ : P.Classes X 0 l b j) = 0 := by
      intro j hj z₀ hj1 hjm hb
      have hw : P.place j ∈ Λ.targets (P.place i) (t 0) := by
        have := (live_neighbour ht hi hj1 hjm hj).2
        rwa [ht.periodic] at this
      have h2 := ((K 0).isBoundary_unitCoeff Λ hw hz.sol hzb).smul (K 0).c
      rw [show -l - b - 𝒞.depth (P.place i) - 1 + 1 + 𝒞.depth (P.place i) -
        𝒞.depth (P.place j) = -l - b - 𝒞.depth (P.place j) by ring] at h2
      have h3 := (hb.add h2).smul (P.coeff X K 0 j i * P.backCoeff j i)⁻¹
      rw [sub_add_cancel, smul_smul, ← map_mul, inv_mul_cancel₀
        (mul_ne_zero (P.coeff_ne_zero X K 0 j i) (P.backCoeff_ne_zero j i)), map_one,
        one_smul] at h3
      exact (P.mk_eq_zero X).2 h3
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective f
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective g
    constructor
    · by_cases hj : 1 ≤ i - 1
      · exact hkey _ (Or.inl rfl) f hj (by omega) (hzf f rfl hj)
      · exact P.classes_eq_zero X (fun hl => hj hl.1) _
    · by_cases hj : i + 1 < m
      · exact hkey _ (Or.inr rfl) g (by omega) hj (hzg g rfl hj)
      · exact P.classes_eq_zero X (fun hl => hj hl.2.1) _
  exact p i h1 hm f g hfg := by
    rcases live_or (P := P) ht (p + 1) h1 hm with hi | hi
    · refine ⟨0, ?_, ?_⟩ <;> rw [map_zero] <;> refine P.classes_eq_zero X (fun hl => ?_) _
      · exact not_live_succ ht hl (live_neighbour ht hi hl.1 hl.2.1 (Or.inl rfl)).1
      · exact not_live_succ ht hl (live_neighbour ht hi hl.1 hl.2.1 (Or.inr rfl)).1
    obtain ⟨z, hz, hzf, hzg⟩ := P.exists_cycle_of_cancel X K ht hi hfg
    have hip : P.Live p i := ⟨h1, hm, hi.2.2.trans (ht.periodic p)⟩
    obtain ⟨z₁, hz₁, hzb⟩ := (K p).exists_isBoundary_sub_ju hip.2.2 hz
    rw [show -l - b - 𝒞.depth (P.place i) - 1 + 1 = -l - b - 𝒞.depth (P.place i) by ring] at hz₁
    let y : P.cycles X p l b i := ⟨z₁, hz₁, fun h => absurd hip h⟩
    have hkey : ∀ j (hj : j = i - 1 ∨ j = i + 1) (z₀ : P.cycles X (p + 1) l b j) (hj1 : 1 ≤ j)
        (hjm : j < m),
        IsBoundary 𝒞 (X (p + 1)) (P.place j) (-l - b - 𝒞.depth (P.place j)) b
          ((C (P.coeff X K (p + 1) j i * P.backCoeff j i) : MvPolynomial S k) • z₀.1 -
            (C (K (p + 1)).c : MvPolynomial S k) •
              Λ.unitCoeff (P.place i) (P.place j) • z) →
        (z₀ : P.Classes X (p + 1) l b j) = P.classMap X K ht l b p i j y := by
      intro j hj z₀ hj1 hjm hb
      have hw := (live_neighbour ht hip hj1 hjm hj).2
      have hju : 𝒞.IsSolution (P.place i) ((K p).j ((K p).u z₁)) :=
        ((K p).isCycle_ju hip.2.2 hz₁).sol
      have h2 := ((K (p + 1)).isBoundary_unitCoeff Λ hw (hz.sol.sub hju) hzb).smul (K (p + 1)).c
      rw [show -l - b - 𝒞.depth (P.place i) - 1 + 1 + 𝒞.depth (P.place i) -
        𝒞.depth (P.place j) = -l - b - 𝒞.depth (P.place j) by ring] at h2
      rw [P.classMap_mk X K ht y ⟨hip, hj1, hjm, hj⟩, ← sub_eq_zero, ← QuotientAddGroup.mk_sub,
        mk_eq_zero]
      have hne := P.coeff_ne_zero X K p i j
      have hb' := P.backCoeff_ne_zero j i
      have hc := (K (p + 1)).c_ne_zero
      have h3 := (hb.add h2).smul (P.coeff X K (p + 1) j i * P.backCoeff j i)⁻¹
      have he : P.coeff X K (p + 1) j i * P.backCoeff j i =
          (K (p + 1)).c * (P.coeff X K p i j)⁻¹ := by
        rw [coeff]; field_simp
      convert h3 using 1
      have hcc : (C (P.coeff X K p i j * (K (p + 1)).c⁻¹) : MvPolynomial S k) *
          C (K (p + 1)).c = C (P.coeff X K p i j) := by
        rw [← map_mul, inv_mul_cancel_right₀ hc]
      have hid : (C (P.coeff X K p i j * (K (p + 1)).c⁻¹) : MvPolynomial S k) *
          C ((K (p + 1)).c * (P.coeff X K p i j)⁻¹) = 1 := by
        rw [← map_mul, ← map_one C]
        congr 1
        field_simp
      simp only [he, mul_inv_rev, inv_inv, smul_add, smul_sub, smul_smul, ← mul_assoc, hcc, hid,
        one_smul, image, y, AddSubgroup.coe_sub, AddMonoidHom.coe_comp, Function.comp_apply,
        DistribSMul.toAddMonoidHom_apply, map_smul]
      abel
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective f
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective g
    refine ⟨(y : P.Classes X p l b i), ?_, ?_⟩
    · by_cases hj : 1 ≤ i - 1
      · exact hkey _ (Or.inl rfl) f hj (by omega) (hzf f rfl hj)
      · rw [P.classes_eq_zero X (fun hl => hj hl.1) (f : P.Classes X (p + 1) l b (i - 1)),
          P.classes_eq_zero X (fun hl => hj hl.1) (P.classMap X K ht l b p i (i - 1) y)]
    · by_cases hj : i + 1 < m
      · exact hkey _ (Or.inr rfl) g (by omega) hj (hzg g rfl hj)
      · rw [P.classes_eq_zero X (fun hl => hj hl.2.1) (g : P.Classes X (p + 1) l b (i + 1)),
          P.classes_eq_zero X (fun hl => hj hl.2.1) (P.classMap X K ht l b p i (i + 1) y)]

include K in
/-- Fewer than `m` alternating twists create no anchor of the level in question on the path. -/
theorem not_anchor (ht : Alternates t)
    (h0 : ∀ i, 1 ≤ i → i < m → ¬Anchor 𝒞 (X 0) (P.place i) l) :
    ∀ j : ℕ, (j : ℤ) < m → ∀ i, P.Live j i → ¬Anchor 𝒞 (X j) (P.place i) l := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases j with _ | j
    · exact fun _ i hi => h0 i hi.1 hi.2.1
    intro hjm i hi hA
    have hne : 𝒞.π (P.place i) ≠ t j := hi.2.2 ▸ (ht.succ_ne j).symm
    rcases (K j).anchor_other' Λ hne hA with ⟨a, b, e, hl, he, hnb, himg⟩ | ⟨w, hw, hwA⟩
    swap
    · obtain ⟨i', h1, hm, -, rfl⟩ := (P.mem_targets hi.1 hi.2.1 (ht.eq_or j) hne.symm).1 hw
      exact ih j (by omega) (by omega) i' ⟨h1, hm, Λ.π_eq hw⟩ hwA
    rcases j with _ | j
    · exact h0 i hi.1 hi.2.1 ⟨a, b, e, hl, he, hnb⟩
    -- the cycle comes from two stages below
    have hij : P.Live j i := ⟨hi.1, hi.2.1, hi.2.2.trans (ht.periodic j)⟩
    obtain ⟨e₀, he₀, heb⟩ := (K j).exists_isBoundary_sub_ju hij.2.2 he
    have ha : a + 1 = -(l - 1) - b - 𝒞.depth (P.place i) := by omega
    have hy : e₀ ∈ P.cycles X j (l - 1) b i := ⟨ha ▸ he₀, fun h => absurd hij h⟩
    have hK := P.isKnitting X K ht (l := l - 1) (b := b) (by simpa using h0)
    have hmap : ∀ i', (i' = i - 1 ∨ i' = i + 1) →
        P.classMap X K ht (l - 1) b j i i' ((⟨e₀, hy⟩ : P.cycles X j (l - 1) b i) :
          P.Classes X j (l - 1) b i) = 0 := by
      intro i' hi'
      by_cases h : 1 ≤ i' ∧ i' < m
      swap
      · exact P.classes_eq_zero X (fun hl' => h ⟨hl'.1, hl'.2.1⟩) _
      have hw := (live_neighbour ht hij h.1 h.2 hi').2
      rw [P.classMap_mk X K ht _ ⟨hij, h.1, h.2, hi'⟩, mk_eq_zero]
      have hju := ((K j).isCycle_ju hij.2.2 he₀).sol
      have h1 := (himg _ hw).add
        ((K (j + 1)).isBoundary_unitCoeff Λ hw (he.sol.sub hju) heb).neg
      rw [show a + 1 + 𝒞.depth (P.place i) - 𝒞.depth (P.place i') =
        -(l - 1) - b - 𝒞.depth (P.place i') by omega] at h1
      convert h1.smul (P.coeff X K j i i') using 1
      simp [image, mul_smul, smul_sub]
    have hzero := hK.eq_zero_of_comp (p := j) (by push_cast at hjm; omega) hi.1 hi.2.1
      (hmap _ (Or.inl rfl)) (hmap _ (Or.inr rfl))
    rw [mk_eq_zero, ← ha] at hzero
    refine hnb ?_
    have h2 := ((K j).isBoundary_ju hij.2.2).2 hzero
    rw [show a + 1 - 1 = a by ring] at h2
    simpa using heb.add h2

end Path

end CellAction
