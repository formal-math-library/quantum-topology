/-
Counting the corners on a side of a normal curve against its uncrossed edges.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.Roots
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin

/-!
# The corners of a side

Each tail on a side chooses one of its uncrossed edges: a bridge, or else one along the least of its
uncrossed regions, or else the first one of a shortest way to a root.  No edge other than a bridge
is chosen from both its ends.  So twice the darts of the side are at most three times its uncrossed
darts and uncrossed bridge darts together, which says that cutting off a side never raises the
number of corners plus twice the number of bridges.

## Main results

* `PatternedComplex.IsCurveSide.two_mul_card_le`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex}

open scoped Classical in
/-- The least dart of the region of a dart, which names the region. -/
noncomputable def regionKey (d : Fin C.size) : Fin C.size :=
  (Finset.univ.filter fun e => C.SameRegion d e).min'
    ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ d, Perm.SameCycle.refl _ _⟩⟩

/-- The name of a region is one of its darts. -/
theorem sameRegion_regionKey (d : Fin C.size) : C.SameRegion d (regionKey d) := by
  classical
  exact (Finset.mem_filter.1 (Finset.min'_mem (Finset.univ.filter fun e => C.SameRegion d e)
    ⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ d, Perm.SameCycle.refl _ _⟩⟩)).2

/-- Two darts have the same name exactly when they are of one region. -/
theorem regionKey_eq_iff {d e : Fin C.size} :
    regionKey d = regionKey e ↔ C.SameRegion d e := by
  refine ⟨fun h => (sameRegion_regionKey d).trans (h ▸ (sameRegion_regionKey e).symm), fun h => ?_⟩
  classical
  have hset : (Finset.univ.filter fun x => C.SameRegion d x) =
      Finset.univ.filter fun x => C.SameRegion e x :=
    Finset.filter_congr fun x _ => ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩
  simp only [regionKey, hset]

variable (X T : Finset (Fin C.size))

/-- The edge chosen by the tail of its dart. -/
def IsChosen (a : Fin C.size) : Prop :=
  a ∈ T ∧ a ∉ X ∧ (C.IsBridge a ∨
    (¬ C.Crosses X a ∧ ∀ b, AtTail a b → b ∈ T → b ∉ X →
      ¬ C.IsBridge b ∧ (¬ C.Crosses X b → regionKey a ≤ regionKey b)) ∨
    ∃ n, ReachesIn X T n (C.flip a) ∧ ∀ m ≤ n, ¬ ReachesIn X T m a)

variable {X T}

/-- Darts at one tail share the others at it. -/
theorem atTail_iff_of_atTail {d a : Fin C.size} (h : AtTail d a) (b : Fin C.size) :
    AtTail a b ↔ AtTail d b := by
  rcases h with rfl | rfl | rfl
  · rfl
  · exact atTail_rot
  · exact atTail_rot.trans atTail_rot

/-- Darts at one tail reach roots together. -/
theorem reachesIn_iff_of_atTail {d a : Fin C.size} (h : AtTail d a) {n : ℕ} :
    ReachesIn X T n a ↔ ReachesIn X T n d := by
  rcases h with rfl | rfl | rfl
  · rfl
  · exact reachesIn_rot
  · exact reachesIn_rot.trans reachesIn_rot

namespace IsCurveSide

variable (hT : C.IsCurveSide X T)
include hT

/-- Every tail chooses an edge. -/
theorem exists_isChosen (hV : C.IsVertexCapped) (hX : C.IsNormalCrossing X) {d : Fin C.size}
    (hd : d ∈ T) : ∃ a, AtTail d a ∧ IsChosen X T a := by
  classical
  have hex := hT.exists_reachesIn hV hX hd
  have hspec := Nat.find_spec hex
  have hmin : ∀ m < Nat.find hex, ¬ ReachesIn X T m d := fun m hm => Nat.find_min hex hm
  match hn : Nat.find hex with
  | 0 =>
    rw [hn] at hspec
    obtain ⟨a, hda, ha⟩ := hspec
    by_cases hb : ∃ b, AtTail d b ∧ b ∈ T ∧ b ∉ X ∧ C.IsBridge b
    · obtain ⟨b, hdb, hbT, hbX, hbb⟩ := hb
      exact ⟨b, hdb, hbT, hbX, Or.inl hbb⟩
    · let s := Finset.univ.filter fun b => AtTail d b ∧ b ∈ T ∧ b ∉ X ∧ ¬ C.Crosses X b
      have hne : s.Nonempty := by
        refine ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, hda, ha.1, ha.2.1, ?_⟩⟩
        exact ha.2.2.resolve_left fun h => hb ⟨a, hda, ha.1, ha.2.1, h⟩
      obtain ⟨c, hc, hcmin⟩ := Finset.exists_min_image s regionKey hne
      obtain ⟨-, hdc, hcT, hcX, hcc⟩ := Finset.mem_filter.1 hc
      refine ⟨c, hdc, hcT, hcX, Or.inr (Or.inl ⟨hcc, fun b hb' hbT hbX => ?_⟩)⟩
      have hdb := (atTail_iff_of_atTail hdc b).1 hb'
      exact ⟨fun h => hb ⟨b, hdb, hbT, hbX, h⟩,
        fun h => hcmin b (Finset.mem_filter.2 ⟨Finset.mem_univ _, hdb, hbT, hbX, h⟩)⟩
  | n + 1 =>
    rw [hn] at hspec hmin
    obtain ⟨a, hda, haT, haX, ha⟩ := hspec
    exact ⟨a, hda, haT, haX, Or.inr (Or.inr ⟨n, ha,
      fun m hm h => hmin m (by omega) ((reachesIn_iff_of_atTail hda).1 h)⟩)⟩

/-- No edge other than a bridge is chosen from both its ends. -/
theorem not_isChosen_flip (hB : C.IsBridgeless) {a : Fin C.size} (ha : IsChosen X T a)
    (hb : ¬ C.IsBridge a) : ¬ IsChosen X T (C.flip a) := by
  rintro ⟨hfT, hfX, hf⟩
  obtain ⟨haT, haX, ha⟩ := ha
  have hb' : ¬ C.IsBridge (C.flip a) := fun h => hb ⟨C.flip_flip a ▸ h.2, h.1⟩
  replace ha := ha.resolve_left hb
  replace hf := hf.resolve_left hb'
  have hroot : ∀ e, C.rot e ∈ T → ¬ C.Crosses X (C.flip e) → ReachesIn X T 0 e ∧
      C.rot e ∉ X ∧ ¬ C.Crosses X (C.rot e) := fun e he hc => by
    have hc' : ¬ C.Crosses X (C.rot e) := fun h => hc (h.congr (sameRegion_flip_rot e).symm)
    have hx : C.rot e ∉ X := fun h => hc' (crosses_of_mem h)
    exact ⟨⟨C.rot e, Or.inr (Or.inl rfl), he, hx, Or.inr hc'⟩, hx, hc'⟩
  rcases ha with ⟨hca, hmin⟩ | ⟨n, hn, hn'⟩ <;> rcases hf with ⟨hcf, hmin'⟩ | ⟨k, hk, hk'⟩
  · by_cases hr : C.rot a ∈ T ∧ C.rot (C.flip a) ∈ T
    · obtain ⟨-, hx₁, hc₁⟩ := hroot a hr.1 hcf
      obtain ⟨-, hx₂, hc₂⟩ := hroot (C.flip a) hr.2 (by rwa [C.flip_flip])
      have k₁ := (hmin (C.rot a) (Or.inr (Or.inl rfl)) hr.1 hx₁).2 hc₁
      have k₂ := (hmin' (C.rot (C.flip a)) (Or.inr (Or.inl rfl)) hr.2 hx₂).2 hc₂
      rw [regionKey_eq_iff.2 (sameRegion_flip_rot a).symm] at k₁
      have e₂ : C.SameRegion (C.rot (C.flip a)) a :=
        (C.flip_flip a ▸ sameRegion_flip_rot (C.flip a)).symm
      rw [regionKey_eq_iff.2 e₂] at k₂
      exact hB a (regionKey_eq_iff.1 (le_antisymm k₁ k₂))
    · exact hr ⟨hT.rot_mem a haT, hT.rot_mem _ hfT⟩
  · exact hk' 0 (Nat.zero_le _) (hroot (C.flip a) (hT.rot_mem _ hfT) (by rwa [C.flip_flip])).1
  · exact hn' 0 (Nat.zero_le _) (hroot a (hT.rot_mem a haT) hcf).1
  · rw [C.flip_flip] at hk
    by_cases h : k ≤ n
    · exact hn' k h hk
    · exact hk' n (by omega) hn

open scoped Classical in
/-- Twice the darts of a side are at most three times its uncrossed darts and uncrossed bridge
darts together. -/
theorem two_mul_card_le (hV : C.IsVertexCapped) (hB : C.IsBridgeless)
    (hX : C.IsNormalCrossing X) :
    2 * T.card ≤
      3 * ({d ∈ T | d ∉ X}.card + {d ∈ T | d ∉ X ∧ C.IsBridge d}.card) := by
  set G := {d ∈ T | IsChosen X T d}
  set I := {d ∈ T | d ∉ X}
  set B := {d ∈ T | d ∉ X ∧ C.IsBridge d}
  have h3 : T.card ≤ 3 * G.card := by
    let f : Fin C.size → Finset (Fin C.size) := fun a => {a, C.rot a, C.rot (C.rot a)}
    have hsub : T ⊆ G.biUnion f := fun d hd => by
      obtain ⟨a, hda, ha⟩ := hT.exists_isChosen hV hX hd
      refine Finset.mem_biUnion.2 ⟨a, Finset.mem_filter.2 ⟨ha.1, ha⟩, ?_⟩
      rcases hda with rfl | rfl | rfl <;> simp [f, C.rot_rot_rot]
    calc T.card ≤ (G.biUnion f).card := Finset.card_le_card hsub
      _ ≤ G.card * 3 := Finset.card_biUnion_le_card_mul _ _ _ fun a _ => Finset.card_le_three
      _ = 3 * G.card := by ring
  have hflip : G.card + {d ∈ G | ¬ C.IsBridge d}.card ≤ I.card := by
    rw [← Finset.card_image_of_injective {d ∈ G | ¬ C.IsBridge d} C.flip.injective,
      ← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card (Finset.union_subset ?_ ?_)
      · exact fun a ha => Finset.mem_filter.2
          ⟨(Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2.2.1⟩
      · intro a ha
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨hbG, -⟩ := Finset.mem_filter.1 hb
        obtain ⟨hbT, hbc⟩ := Finset.mem_filter.1 hbG
        exact Finset.mem_filter.2
          ⟨(hT.flip_mem_iff b hbT).2 hbc.2.1, fun h => hbc.2.1 ((hX.flip_mem_iff b).1 h)⟩
    · refine Finset.disjoint_left.2 fun a ha ha' => ?_
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha'
      obtain ⟨hbG, hbb⟩ := Finset.mem_filter.1 hb
      exact hT.not_isChosen_flip hB (Finset.mem_filter.1 hbG).2 hbb (Finset.mem_filter.1 ha).2
  have hbr : {d ∈ G | C.IsBridge d}.card ≤ B.card := Finset.card_le_card fun a ha => by
    obtain ⟨haG, hab⟩ := Finset.mem_filter.1 ha
    obtain ⟨haT, hac⟩ := Finset.mem_filter.1 haG
    exact Finset.mem_filter.2 ⟨haT, hac.2.1, hab⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := G) (fun d => C.IsBridge d)
  omega

end IsCurveSide

end NormalSurfaces.Knottedness.PatternedComplex
