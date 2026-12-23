/-
The levels of the inductive definition agree with the level of all structures.
-/
import Canon.Topology.Stratified.Conical.Space
import Mathlib.Algebra.Order.Monoid.Prod

/-!
# The levels and the level of all conically smooth structures

The structures of rank less than `n` are exactly the conically smooth structures of that rank,
with the same charts and the same conical smoothness between basics. So the atlas of a conically
smooth stratified space is a conically smooth atlas in the sense of the level of all structures.

## Main results

* `Topology.ConicalLevel.smoothOn_toStructure`: the two smoothness notions agree.
* `Topology.ConicallySmoothStratifiedSpace.isConicallySmoothAtlas_charts`: the charts of a space
  form a conically smooth atlas.
-/

open Set
open scoped NNReal

noncomputable section

namespace Topology

open ConicalLevel

/-- Ranks as members of an ordered monoid with strictly monotone sums, for inductions on the sum of
several ranks. -/
abbrev Height : Type :=
  ℕ ×ₗ ℕ

namespace Height

/-- The height of a rank. -/
def of (r : ℕ∞) : Height :=
  toLex (if r = ⊤ then 1 else 0, r.toNat)

theorem of_lt_of {r s : ℕ∞} (h : r < s) : of r < of s := by
  obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt h)
  rcases eq_or_ne s ⊤ with rfl | hs
  · exact Prod.Lex.toLex_lt_toLex.2 (.inl (by simp))
  · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.1 hs
    exact Prod.Lex.toLex_lt_toLex.2 (.inr ⟨by simp, by simpa using h⟩)

theorem add_lt_left {x y : Height} (h : x < y) (z : Height) : x + z < y + z :=
  add_lt_add_left h z

theorem add_lt_right {x y : Height} (h : x < y) (z : Height) : z + x < z + y :=
  add_lt_add_right h z

end Height

/-- The height of the rank of a structure. -/
def ConicallySmoothStructure.height {X : StratifiedSpace.{0}} (a : ConicallySmoothStructure X) :
    Height :=
  .of a.1

theorem ConicallySmoothStructure.isEmpty_of_lt_one {X : StratifiedSpace.{0}}
    (a : ConicallySmoothStructure X) (h : a.1 < 1) : IsEmpty X.carrier := by
  refine ⟨fun z => ?_⟩
  have h0 := (a.2.hasRank 0).1 ⟨RelSeries.singleton _ (WithUpper.ofUpper (X.strat z)), rfl⟩
  rw [ENat.lt_one_iff_eq_zero.1 h] at h0
  exact lt_irrefl _ h0

namespace BasicChart

variable {S S' S'' : StratifiedSpace.{0} → Type 1} {X : StratifiedSpace.{0}}

theorem mapStr_mapStr (u : ∀ L, S L → S' L) (v : ∀ L, S' L → S'' L) (φ : BasicChart S X) :
    (φ.mapStr u).mapStr v = φ.mapStr fun L a => v L (u L a) :=
  rfl

theorem mapStr_injective {u : ∀ L, S L → S' L} (hu : ∀ L, Function.Injective (u L)) :
    Function.Injective (mapStr (X := X) u) := by
  rintro ⟨k, L, a, f⟩ ⟨k', L', a', f'⟩ h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h)
  obtain ⟨ha, rfl⟩ := Prod.mk.inj (eq_of_heq h)
  cases hu L ha
  rfl

end BasicChart

namespace ConicalLevel

theorem stageRank_lt : ∀ (n : ℕ) {X : StratifiedSpace.{0}} (a : (stage n).Str X),
    (stageRank n a).1 < n
  | 0, _, a => a.elim
  | n + 1, _, .inl a => (stageRank_lt n a).trans (Nat.lt_succ_self n)
  | n + 1, _, .inr _ => Nat.lt_succ_self n

theorem stageRank_injective : ∀ (n : ℕ) {X : StratifiedSpace.{0}},
    Function.Injective (stageRank n (X := X))
  | 0, _, a => a.elim
  | n + 1, X, a => by
    intro b h
    rcases a with a | A <;> rcases b with b | B
    · exact congrArg Sum.inl (stageRank_injective n h)
    · have h' : (stageRank n a).1 = n := congrArg Sigma.fst h
      exact absurd h' (stageRank_lt n a).ne
    · have h' : n = (stageRank n b).1 := congrArg Sigma.fst h
      exact absurd h'.symm (stageRank_lt n b).ne
    · exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj h).2)

theorem exists_stageRank_eq : ∀ (n : ℕ) {X : StratifiedSpace.{0}}
    (a : Σ r : ℕ, (stage r).Atlas r X), a.1 < n → ∃ b, stageRank n b = a
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, _, a, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · obtain ⟨b, hb⟩ := exists_stageRank_eq n a h
      exact ⟨.inl b, hb⟩
    · obtain ⟨r, A⟩ := a
      cases h
      exact ⟨.inr A, rfl⟩

theorem rank_lt_upTo : ∀ (r : ℕ∞) {X : StratifiedSpace.{0}} (a : (upTo r).Str X),
    (upTo r).rank a < r
  | (n : ℕ), _, a => (fst_stageRank n a).symm.trans_lt (Nat.cast_lt.2 (stageRank_lt n a))
  | ⊤, _, a => ENat.natCast_lt_top a.1

theorem toStructure_top_injective {X : StratifiedSpace.{0}} :
    Function.Injective (toStructure ⊤ (X := X)) := by
  rintro ⟨r, A⟩ ⟨r', B⟩ h
  obtain rfl : r = r' := Nat.cast_injective (R := ℕ∞) (congrArg Sigma.fst h)
  exact congrArg _ (eq_of_heq (Sigma.mk.inj h).2)

theorem toStructure_injective : ∀ (r : ℕ∞) {X : StratifiedSpace.{0}},
    Function.Injective (toStructure r (X := X))
  | (n : ℕ), _ => toStructure_top_injective.comp (stageRank_injective n)
  | ⊤, _ => toStructure_top_injective

theorem exists_toStructure_eq (r : ℕ∞) {X : StratifiedSpace.{0}} (a : ConicallySmoothStructure X)
    (h : a.1 < r) : ∃ b, toStructure r b = a := by
  obtain ⟨s, A⟩ := a
  obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt h)
  match r, h with
  | (n : ℕ), h =>
    obtain ⟨b, hb⟩ := exists_stageRank_eq n ⟨m, A⟩ (Nat.cast_lt.1 h)
    exact ⟨b, congrArg (toStructure ⊤) hb⟩
  | ⊤, _ => exact ⟨⟨m, A⟩, rfl⟩

theorem charts_toStructure_stage : ∀ (n : ℕ) {X : StratifiedSpace.{0}} (a : (stage n).Str X),
    (toStructure n a).charts =
      BasicChart.mapStr (fun _ => toStructure n) '' (stage n).charts a
  | 0, _, a => a.elim
  | n + 1, _, .inl a => by
    refine (charts_toStructure_stage n a).trans ?_
    exact (Set.image_image (BasicChart.mapStr fun _ => toStructure ((n + 1 : ℕ) : ℕ∞))
      (BasicChart.mapStr fun _ => Sum.inl) ((stage n).charts a)).symm
  | n + 1, _, .inr A =>
    (Set.image_image (BasicChart.mapStr fun _ => toStructure ((n + 1 : ℕ) : ℕ∞))
      (BasicChart.mapStr fun _ => Sum.inl) A.charts).symm

theorem charts_toStructure : ∀ (r : ℕ∞) {X : StratifiedSpace.{0}} (a : (upTo r).Str X),
    (toStructure r a).charts =
      BasicChart.mapStr (fun _ => toStructure r) '' (upTo r).charts a
  | (n : ℕ), _, a => charts_toStructure_stage n a
  | ⊤, _, a => (Set.image_image (BasicChart.mapStr fun _ => toStructure ⊤)
      (BasicChart.mapStr fun _ => stageRank a.1) a.2.charts).symm

/-- Conical smoothness in the level of rank less than `n` is conical smoothness. -/
theorem smoothOn_toStructure (n : ℕ∞) {Y Z : StratifiedSpace.{0}} (a : (upTo n).Str Y)
    (b : (upTo n).Str Z) (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set (E × OpenCone Y.carrier))
    (g : E × OpenCone Y.carrier → F × OpenCone Z.carrier) :
    conicallySmoothLevel.SmoothOn (toStructure n a) (toStructure n b) E F U g ↔
      (upTo n).SmoothOn a b E F U g := by
  induction hm : Height.of ((upTo n).rank a) + Height.of ((upTo n).rank b) using
    WellFoundedLT.induction generalizing Y Z a b E F with
  | _ m ih =>
  rw [ConicalLevel.SmoothOn.eq_1 conicallySmoothLevel, ConicalLevel.SmoothOn.eq_1 (upTo n)]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  change (∀ ψ, ψ ∈ (toStructure n a).charts → _) ∧ (∀ χ, χ ∈ (toStructure n b).charts → _) ↔ _
  simp only [charts_toStructure, Set.forall_mem_image]
  refine and_congr (forall_congr' fun ψ => imp_congr_right fun hψ => ?_)
    (forall_congr' fun χ => imp_congr_right fun hχ =>
      forall_congr' fun h => imp_congr_right fun _ => ?_)
  · exact ih _ (hm ▸ Height.add_lt_left (Height.of_lt_of ((upTo n).rank_link_lt a ψ hψ)) _) _ _ _ _ _ _ rfl
  · exact ih _ (hm ▸ Height.add_lt_right (Height.of_lt_of ((upTo n).rank_link_lt b χ hχ)) _) _ _ _ _ _ _ rfl

theorem isSmoothOpenEmbedding_toStructure (n : ℕ∞) {Y Z : StratifiedSpace.{0}}
    (a : (upTo n).Str Y) (b : (upTo n).Str Z) (E F : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E × OpenCone Y.carrier → F × OpenCone Z.carrier) :
    conicallySmoothLevel.IsSmoothOpenEmbedding (toStructure n a) (toStructure n b) E F g ↔
      (upTo n).IsSmoothOpenEmbedding a b E F g := by
  simp only [IsSmoothOpenEmbedding, smoothOn_toStructure]

end ConicalLevel

/-- The conditions other than maximality of `IsConicallySmoothAtlas`, on charts from a level,
are the conditions on an atlas over that level. -/
theorem isConicallySmoothAtlas_image {X : StratifiedSpace.{0}} {r : ℕ∞} (hX : IsCZeroStratified X)
    (hr : X.HasRank r) {A : Set (BasicChart (upTo r).Str X)}
    (hA : Maximal ((upTo r).IsPreAtlas r X) A) :
    IsConicallySmoothAtlas X (BasicChart.mapStr (fun _ => toStructure r) '' A) := by
  refine ⟨hX, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
  · rintro _ ⟨φ, hφ, rfl⟩
    refine ⟨hA.1.compactSpace φ hφ, ?_, hA.1.isStratifiedOpenEmbedding φ hφ⟩
    exact hr.exists_length_eq ((fst_toStructure r φ.str).trans_lt (hA.1.rank_lt φ hφ))
  · rw [Set.image_image]
    exact hA.1.isTopologicalBasis
  · rintro _ ⟨φ, hφ, rfl⟩ _ ⟨ψ, hψ, rfl⟩ g hg
    exact (isSmoothOpenEmbedding_toStructure r _ _ _ _ g).2 (hA.1.transition φ hφ ψ hψ g hg)
  · intro B hB hAB φ hφ
    obtain ⟨hB₁, hB₂, hB₃⟩ := hB
    have hlt : ∀ ψ ∈ B, ψ.str.1 < r := fun ψ hψ => hr.lt_of_exists (hB₁ ψ hψ).2.1
    have hsurj : ∀ ψ ∈ B, ∃ ψ', BasicChart.mapStr (fun _ => toStructure r) ψ' = ψ := by
      rintro ⟨k, L, a, f⟩ hψ
      obtain ⟨b, rfl⟩ := exists_toStructure_eq r a (hlt _ hψ)
      exact ⟨⟨k, L, b, f⟩, rfl⟩
    have hAB' : A ⊆ BasicChart.mapStr (fun _ => toStructure r) ⁻¹' B :=
      fun ψ hψ => hAB (Set.mem_image_of_mem _ hψ)
    have himage : (fun ψ : BasicChart (upTo r).Str X => range ψ.map) ''
        (BasicChart.mapStr (fun _ => toStructure r) ⁻¹' B) =
        (fun ψ : BasicChart ConicallySmoothStructure X => range ψ.map) '' B := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨ψ, hψ, rfl⟩
        exact ⟨_, hψ, rfl⟩
      · rintro _ ⟨ψ, hψ, rfl⟩
        obtain ⟨ψ', rfl⟩ := hsurj ψ hψ
        exact ⟨ψ', hψ, rfl⟩
    have hpre : (upTo r).IsPreAtlas r X (BasicChart.mapStr (fun _ => toStructure r) ⁻¹' B) :=
      ⟨fun ψ hψ => (hB₁ _ hψ).1, fun ψ hψ => fst_toStructure r ψ.str ▸ hlt _ hψ,
        fun ψ hψ => (hB₁ _ hψ).2.2, himage ▸ hB₂,
        fun ψ hψ χ hχ g hg =>
          (isSmoothOpenEmbedding_toStructure r _ _ _ _ g).1 (hB₃ _ hψ _ hχ g hg)⟩
    obtain ⟨φ', rfl⟩ := hsurj φ hφ
    exact Set.mem_image_of_mem _ (hA.2 hpre hAB' hφ)

/-- The charts of a conically smooth stratified space form a conically smooth atlas. -/
theorem ConicallySmoothStratifiedSpace.isConicallySmoothAtlas_charts
    (X : ConicallySmoothStratifiedSpace) :
    IsConicallySmoothAtlas X.toStratifiedSpace X.charts :=
  isConicallySmoothAtlas_image X.str.2.isCZeroStratified X.str.2.hasRank X.str.2.maximal

end Topology
