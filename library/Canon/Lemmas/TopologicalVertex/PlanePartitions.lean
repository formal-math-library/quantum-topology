/-
Plane partitions with three legs and their rotation.
-/
import Canon.Lemmas.TopologicalVertex.Interlacing
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Plane partitions with three legs

For three diagrams `l`, `m`, `n` a configuration is a lower set of `ℕ³` which contains the three
infinite legs of these cross sections and only finitely many further boxes.  Its volume is the
number of these boxes less the multiple counting of the boxes in several legs.  A rotation of the
axes permutes the three diagrams cyclically.  Outside the leg along the third axis a configuration
is given by the heights of its columns.

## Main results

* `TopologicalVertex.Configuration.rotate`: the cyclic symmetry.
* `TopologicalVertex.Configuration.volume_eq_sum`: the volume by the heights.
-/

noncomputable section

namespace TopologicalVertex

/-- The leg along the first axis. -/
def legOne (l : YoungDiagram) : Set (ℕ × ℕ × ℕ) := {p | (p.2.1, p.2.2) ∈ l}

/-- The leg along the second axis. -/
def legTwo (m : YoungDiagram) : Set (ℕ × ℕ × ℕ) := {p | (p.2.2, p.1) ∈ m}

/-- The leg along the third axis. -/
def legThree (n : YoungDiagram) : Set (ℕ × ℕ × ℕ) := {p | (p.1, p.2.1) ∈ n}

/-- A plane partition with three legs. -/
@[ext]
structure Configuration (l m n : YoungDiagram) where
  /-- The boxes. -/
  carrier : Set (ℕ × ℕ × ℕ)
  /-- The boxes form a lower set. -/
  isLowerSet : IsLowerSet carrier
  /-- The legs are present. -/
  legs_subset : legOne l ∪ legTwo m ∪ legThree n ⊆ carrier
  /-- Only finitely many boxes lie outside the legs. -/
  finite : (carrier \ (legOne l ∪ legTwo m ∪ legThree n)).Finite

/-- The number by which the boxes in several legs are counted too often. -/
def overlap (l m n : YoungDiagram) : ℤ :=
  (legOne l ∩ legTwo m).ncard + (legTwo m ∩ legThree n).ncard + (legThree n ∩ legOne l).ncard -
    (legOne l ∩ legTwo m ∩ legThree n).ncard

namespace Configuration

variable {l m n : YoungDiagram}

/-- The volume: the further boxes less the overlaps of the legs. -/
def volume (π : Configuration l m n) : ℤ :=
  (π.carrier \ (legOne l ∪ legTwo m ∪ legThree n)).ncard - overlap l m n

/-- The new coordinates of a box under the rotation. -/
def rot : ℕ × ℕ × ℕ ≃ ℕ × ℕ × ℕ where
  toFun p := (p.2.2, p.1, p.2.1)
  invFun p := (p.2.1, p.2.2, p.1)

/-- The rotation preserves the order in both directions. -/
theorem rot_le_rot {a b : ℕ × ℕ × ℕ} : rot a ≤ rot b ↔ a ≤ b := by
  simp only [rot, Equiv.coe_fn_mk, Prod.le_def]
  tauto

/-- The rotation carries the legs of `n`, `l`, `m` to those of `l`, `m`, `n`. -/
theorem preimage_rot_legs (l m n : YoungDiagram) :
    rot ⁻¹' legOne l = legThree l ∧ rot ⁻¹' legTwo m = legOne m ∧
      rot ⁻¹' legThree n = legTwo n :=
  ⟨rfl, rfl, rfl⟩

/-- The union of the legs under the rotation. -/
theorem preimage_rot_union (l m n : YoungDiagram) :
    rot ⁻¹' (legOne n ∪ legTwo l ∪ legThree m) = legOne l ∪ legTwo m ∪ legThree n := by
  rw [Set.preimage_union, Set.preimage_union, (preimage_rot_legs n l m).1,
    (preimage_rot_legs n l m).2.1, (preimage_rot_legs n l m).2.2]
  ext p
  simp only [Set.mem_union]
  tauto

/-- **The rotation of the axes.** -/
def rotate (l m n : YoungDiagram) : Configuration n l m ≃ Configuration l m n where
  toFun π :=
    { carrier := rot ⁻¹' π.carrier
      isLowerSet := fun _ _ h ha => π.isLowerSet (rot_le_rot.2 h) ha
      legs_subset := (preimage_rot_union l m n).ge.trans (Set.preimage_mono π.legs_subset)
      finite := by
        rw [← preimage_rot_union, ← Set.preimage_sdiff]
        exact π.finite.preimage rot.injective.injOn }
  invFun π :=
    { carrier := rot.symm ⁻¹' π.carrier
      isLowerSet := fun a b h ha => π.isLowerSet
        (rot_le_rot.1 (by rwa [rot.apply_symm_apply, rot.apply_symm_apply])) ha
      legs_subset := fun p hp => π.legs_subset (by
        rw [← preimage_rot_union l m n, Set.mem_preimage, rot.apply_symm_apply]
        exact hp)
      finite := by
        refine (π.finite.preimage rot.symm.injective.injOn).subset fun p hp => ?_
        rw [Set.mem_preimage, ← preimage_rot_union, Set.mem_sdiff,
          Set.mem_preimage, rot.apply_symm_apply]
        exact ⟨hp.1, hp.2⟩ }
  left_inv π := Configuration.ext (by
    change rot.symm ⁻¹' (rot ⁻¹' π.carrier) = π.carrier
    ext p
    simp)
  right_inv π := Configuration.ext (by
    change rot ⁻¹' (rot.symm ⁻¹' π.carrier) = π.carrier
    ext p
    simp)

/-- **The rotation keeps the volume.** -/
theorem volume_rotate (π : Configuration n l m) : (rotate l m n π).volume = π.volume := by
  have hn : ∀ s : Set (ℕ × ℕ × ℕ), (rot ⁻¹' s).ncard = s.ncard := fun s =>
    Set.ncard_preimage_of_injective_subset_range rot.injective (by simp [rot.range_eq_univ])
  obtain ⟨h1, h2, h3⟩ := preimage_rot_legs n l m
  rw [volume, volume, overlap, overlap]
  simp only [rotate, Equiv.coe_fn_mk]
  rw [← preimage_rot_union, ← Set.preimage_sdiff, hn, ← h1, ← h2, ← h3]
  simp only [← Set.preimage_inter, hn]
  rw [show legTwo l ∩ legThree m ∩ legOne n = legOne n ∩ legTwo l ∩ legThree m by
    rw [Set.inter_comm (legTwo l ∩ legThree m), ← Set.inter_assoc]]
  omega

variable (π : Configuration l m n)

/-- The columns outside the third leg are finite. -/
theorem finite_column {x y : ℕ} (h : (x, y) ∉ n) : {z | (x, y, z) ∈ π.carrier}.Finite := by
  refine ((((Finset.range (l.rowLen y + m.colLen x + 1)).finite_toSet).union
    (π.finite.preimage (f := fun z => (x, y, z))
      fun a _ b _ e => (Prod.ext_iff.1 (Prod.ext_iff.1 e).2).2))).subset fun z hz => ?_
  rw [Set.mem_union, Set.mem_preimage]
  by_cases hleg : (x, y, z) ∈ legOne l ∪ legTwo m ∪ legThree n
  · left
    simp only [Finset.coe_range, Set.mem_Iio]
    rcases hleg with (h1 | h2) | h3
    · have := (YoungDiagram.mem_iff_lt_rowLen.1 h1 : z < l.rowLen y)
      omega
    · have := (YoungDiagram.mem_iff_lt_colLen.1 h2 : z < m.colLen x)
      omega
    · exact absurd h3 h
  · exact Or.inr ⟨hz, hleg⟩

open Classical in
/-- The height of a column outside the third leg; `0` inside it. -/
def height (x y : ℕ) : ℕ :=
  if (x, y) ∈ n then 0 else {z | (x, y, z) ∈ π.carrier}.ncard

/-- A column outside the third leg is the interval below its height. -/
theorem mem_carrier_iff {x y z : ℕ} (h : (x, y) ∉ n) :
    (x, y, z) ∈ π.carrier ↔ z < π.height x y := by
  classical
  rw [height, if_neg h]
  have hfin := π.finite_column h
  have hdown : ∀ {a b : ℕ}, a ≤ b → (x, y, b) ∈ π.carrier → (x, y, a) ∈ π.carrier :=
    fun hab hb => π.isLowerSet (Prod.mk_le_mk.2 ⟨le_rfl, Prod.mk_le_mk.2 ⟨le_rfl, hab⟩⟩) hb
  constructor
  · intro hz
    have : (Finset.range (z + 1) : Set ℕ) ⊆ {z | (x, y, z) ∈ π.carrier} := fun a ha => by
      simp only [Finset.coe_range, Set.mem_Iio] at ha
      exact hdown (by omega) hz
    have := Set.ncard_le_ncard this hfin
    rw [Set.ncard_coe_finset, Finset.card_range] at this
    omega
  · intro hz
    by_contra hn
    have hsub : {z | (x, y, z) ∈ π.carrier} ⊆ (Finset.range z : Set ℕ) := fun a ha => by
      simp only [Finset.coe_range, Set.mem_Iio]
      by_contra hge
      exact hn (hdown (not_lt.1 hge) ha)
    have := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset, Finset.card_range] at this
    omega

/-- The boxes of the third leg are all present. -/
theorem mem_carrier_of_mem {x y z : ℕ} (h : (x, y) ∈ n) : (x, y, z) ∈ π.carrier :=
  π.legs_subset (Or.inr h)

/-- The heights are at least those of the first two legs. -/
theorem le_height {x y : ℕ} (h : (x, y) ∉ n) :
    l.rowLen y ≤ π.height x y ∧ m.colLen x ≤ π.height x y := by
  refine ⟨le_of_forall_lt fun z hz => (π.mem_carrier_iff h).1 ?_,
    le_of_forall_lt fun z hz => (π.mem_carrier_iff h).1 ?_⟩
  · exact π.legs_subset (Or.inl (Or.inl (YoungDiagram.mem_iff_lt_rowLen.2 hz)))
  · exact π.legs_subset (Or.inl (Or.inr (YoungDiagram.mem_iff_lt_colLen.2 hz)))

/-- The heights decrease. -/
theorem height_anti {x y x' y' : ℕ} (hx : x ≤ x') (hy : y ≤ y') (h : (x, y) ∉ n) :
    π.height x' y' ≤ π.height x y := by
  have h' : (x', y') ∉ n := fun hn => h (n.up_left_mem hx hy hn)
  refine le_of_forall_lt fun z hz => (π.mem_carrier_iff h).1 ?_
  exact π.isLowerSet (Prod.mk_le_mk.2 ⟨hx, Prod.mk_le_mk.2 ⟨hy, le_rfl⟩⟩)
    ((π.mem_carrier_iff h').2 hz)

/-- Far from the origin only the legs remain. -/
theorem exists_bound : ∃ K : ℕ, l.colLen 0 ≤ K ∧ m.rowLen 0 ≤ K ∧ n.colLen 0 ≤ K ∧
    n.rowLen 0 ≤ K ∧ (∀ x y, K ≤ x → π.height x y = l.rowLen y) ∧
      ∀ x y, K ≤ y → π.height x y = m.colLen x := by
  obtain ⟨B, hB⟩ := (π.finite.image fun p => max p.1 p.2.1).bddAbove
  refine ⟨max (B + 1) (max (max (l.colLen 0) (m.rowLen 0)) (max (n.colLen 0) (n.rowLen 0))),
    by omega, by omega, by omega, by omega, fun x y hx => ?_, fun x y hy => ?_⟩
  · have hn : (x, y) ∉ n := fun h => by
      have := YoungDiagram.mem_iff_lt_colLen.1 h
      have := n.colLen_anti 0 y y.zero_le
      omega
    refine le_antisymm (le_of_forall_lt fun z hz => ?_) (π.le_height hn).1
    by_contra hge
    have hm := (π.mem_carrier_iff hn).2 hz
    have : max x y ≤ B := hB ⟨(x, y, z), ⟨hm, ?_⟩, rfl⟩
    · omega
    · rintro ((h1 | h2) | h3)
      · exact hge ((YoungDiagram.mem_iff_lt_rowLen.1 h1 : z < l.rowLen y))
      · have := (YoungDiagram.mem_iff_lt_rowLen.1 h2 : x < m.rowLen z)
        have := m.rowLen_anti 0 z z.zero_le
        omega
      · exact hn h3
  · have hn : (x, y) ∉ n := fun h => by
      have := YoungDiagram.mem_iff_lt_rowLen.1 h
      have := n.rowLen_anti 0 x x.zero_le
      omega
    refine le_antisymm (le_of_forall_lt fun z hz => ?_) (π.le_height hn).2
    by_contra hge
    have hm := (π.mem_carrier_iff hn).2 hz
    have : max x y ≤ B := hB ⟨(x, y, z), ⟨hm, ?_⟩, rfl⟩
    · omega
    · rintro ((h1 | h2) | h3)
      · have := (YoungDiagram.mem_iff_lt_colLen.1 h1 : y < l.colLen z)
        have := l.colLen_anti 0 z z.zero_le
        omega
      · exact hge ((YoungDiagram.mem_iff_lt_colLen.1 h2 : z < m.colLen x))
      · exact hn h3

/-- The number of boxes over a finite set of columns. -/
theorem ncard_columns (S : Finset (ℕ × ℕ)) (s : Set (ℕ × ℕ × ℕ)) (lo hi : ℕ → ℕ → ℕ)
    (hs : ∀ x y z, (x, y, z) ∈ s ↔ (x, y) ∈ S ∧ lo x y ≤ z ∧ z < hi x y) :
    (s.ncard : ℤ) = ∑ p ∈ S, ((hi p.1 p.2 - lo p.1 p.2 : ℕ) : ℤ) := by
  have : s = ((S.sigma fun p => Finset.Ico (lo p.1 p.2) (hi p.1 p.2)).image
      fun q => (q.1.1, q.1.2, q.2) : Finset (ℕ × ℕ × ℕ)) := by
    ext ⟨x, y, z⟩
    simp only [hs, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_sigma,
      Finset.mem_Ico]
    constructor
    · exact fun h => ⟨⟨(x, y), z⟩, h, rfl⟩
    · rintro ⟨⟨⟨a, b⟩, c⟩, h, e⟩
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact h
  rw [this, Set.ncard_coe_finset, Finset.card_image_of_injective _ (fun q q' e => by
    obtain ⟨⟨a, b⟩, c⟩ := q
    obtain ⟨⟨a', b'⟩, c'⟩ := q'
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    rfl), Finset.card_sigma]
  simp only [Nat.card_Ico, Nat.cast_sum]

/-- **The volume by the heights.** -/
theorem volume_eq_sum {K : ℕ} (hl : l.colLen 0 ≤ K) (hm : m.rowLen 0 ≤ K) (hn : n.colLen 0 ≤ K)
    (hn' : n.rowLen 0 ≤ K) (hx : ∀ x y, K ≤ x → π.height x y = l.rowLen y)
    (hy : ∀ x y, K ≤ y → π.height x y = m.colLen x) :
    π.volume = ∑ p ∈ Finset.range K ×ˢ Finset.range K,
      ((π.height p.1 p.2 : ℤ) - l.rowLen p.2 - m.colLen p.1) := by
  classical
  have l0 : ∀ y, K ≤ y → l.rowLen y = 0 := fun y h => rowLen_eq_zero (hl.trans h)
  have m0 : ∀ x, K ≤ x → m.colLen x = 0 := fun x h => by
    rw [← YoungDiagram.rowLen_transpose]
    exact rowLen_eq_zero (by rw [YoungDiagram.colLen_transpose]; omega)
  have n0 : ∀ x y, (x, y) ∈ n → x < K ∧ y < K := fun x y h => by
    have := YoungDiagram.mem_iff_lt_rowLen.1 h
    have := YoungDiagram.mem_iff_lt_colLen.1 h
    have := n.rowLen_anti 0 x x.zero_le
    have := n.colLen_anti 0 y y.zero_le
    omega
  set S := Finset.range K ×ˢ Finset.range K with hS
  set P := S.filter (fun p => p ∈ n) with hP
  set Q := S.filter (fun p => p ∉ n) with hQ
  have memS : ∀ x y, (x, y) ∈ S ↔ x < K ∧ y < K := fun x y => by simp [hS]
  have e0 := ncard_columns Q (π.carrier \ (legOne l ∪ legTwo m ∪ legThree n))
    (fun x y => max (l.rowLen y) (m.colLen x)) (fun x y => π.height x y) fun x y z => by
      simp only [legOne, legTwo, legThree, Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq,
        YoungDiagram.mem_iff_lt_rowLen (μ := l), YoungDiagram.mem_iff_lt_colLen (μ := m), hQ,
        Finset.mem_filter, memS]
      constructor
      · rintro ⟨hc, hleg⟩
        simp only [not_or, not_lt] at hleg
        have hz := (π.mem_carrier_iff hleg.2).1 hc
        refine ⟨⟨⟨?_, ?_⟩, hleg.2⟩, max_le hleg.1.1 hleg.1.2, hz⟩
        · by_contra h
          have := hx x y (not_lt.1 h)
          omega
        · by_contra h
          have := hy x y (not_lt.1 h)
          omega
      · rintro ⟨⟨-, hn⟩, hlo, hhi⟩
        refine ⟨(π.mem_carrier_iff hn).2 hhi, ?_⟩
        simp only [not_or, not_lt]
        exact ⟨⟨le_trans (le_max_left _ _) hlo, le_trans (le_max_right _ _) hlo⟩, hn⟩
  have e12 := ncard_columns S (legOne l ∩ legTwo m) (fun _ _ => 0)
    (fun x y => min (l.rowLen y) (m.colLen x)) fun x y z => by
      simp only [legOne, legTwo, Set.mem_inter_iff, Set.mem_ofPred_eq,
        YoungDiagram.mem_iff_lt_rowLen (μ := l), YoungDiagram.mem_iff_lt_colLen (μ := m), memS,
        lt_min_iff, Nat.zero_le, true_and]
      refine ⟨fun h => ⟨⟨?_, ?_⟩, h⟩, fun h => h.2⟩
      · by_contra hge
        have := m0 x (not_lt.1 hge)
        omega
      · by_contra hge
        have := l0 y (not_lt.1 hge)
        omega
  have e23 := ncard_columns P (legTwo m ∩ legThree n) (fun _ _ => 0)
    (fun x _ => m.colLen x) fun x y z => by
      simp only [legTwo, legThree, Set.mem_inter_iff, Set.mem_ofPred_eq,
        YoungDiagram.mem_iff_lt_colLen (μ := m), hP, Finset.mem_filter, memS, Nat.zero_le,
        true_and]
      exact ⟨fun h => ⟨⟨n0 x y h.2, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  have e31 := ncard_columns P (legThree n ∩ legOne l) (fun _ _ => 0)
    (fun _ y => l.rowLen y) fun x y z => by
      simp only [legOne, legThree, Set.mem_inter_iff, Set.mem_ofPred_eq,
        YoungDiagram.mem_iff_lt_rowLen (μ := l), hP, Finset.mem_filter, memS, Nat.zero_le,
        true_and]
      exact ⟨fun h => ⟨⟨n0 x y h.1, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  have e123 := ncard_columns P (legOne l ∩ legTwo m ∩ legThree n) (fun _ _ => 0)
    (fun x y => min (l.rowLen y) (m.colLen x)) fun x y z => by
      simp only [legOne, legTwo, legThree, Set.mem_inter_iff, Set.mem_ofPred_eq,
        YoungDiagram.mem_iff_lt_rowLen (μ := l), YoungDiagram.mem_iff_lt_colLen (μ := m), hP,
        Finset.mem_filter, memS, lt_min_iff, Nat.zero_le, true_and]
      exact ⟨fun h => ⟨⟨n0 x y h.2, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  rw [volume, overlap, e0, e12, e23, e31, e123, hP, hQ]
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p ∈ n
  · have hh : π.height p.1 p.2 = 0 := if_pos hp
    simp only [hp, not_true_eq_false, if_true, if_false, hh]
    omega
  · have := π.le_height (x := p.1) (y := p.2) hp
    simp only [hp, not_false_eq_true, if_true, if_false]
    omega

end Configuration

end TopologicalVertex
