/-
Two points with two strata.
-/
import Canon.Lemmas.Topology.Conical.EmptyLink
import Canon.Lemmas.Topology.Conical.Examples

/-!
# Two points with two strata

The two-point space as a conically smooth stratified space in two ways: with two strata that are
not comparable, and with two strata one below the other, although both are open. The identity
from the first to the second is a stratified homeomorphism whose inverse is not stratified.

## Main definitions

* `Topology.Conical.pointsApart`, `Topology.Conical.pointsOrdered`.
-/

open Set

noncomputable section

namespace Topology.Conical

open ConicalLevel

variable {P : Type} [PartialOrder P]

/-- The two-point space stratified by a map to a poset. -/
abbrev stratifiedPoints (s : Bool → P) : StratifiedSpace.{0} where
  carrier := Bool
  poset := P
  strat := ⟨fun b => WithUpper.toUpper (s b), continuous_of_discreteTopology⟩
  continuous_toUpperSet := continuous_of_discreteTopology

theorem isCZeroStratified_stratifiedPoints (s : Bool → P) :
    IsCZeroStratified (stratifiedPoints s) := by
  refine .of_openCover (ι := Bool) (fun _ => StratifiedSpace.oneStratum PUnit.{1})
    (fun k => ⟨⟨fun _ => k, continuous_const⟩,
      ⟨fun _ => WithUpper.toUpper (s k), continuous_const⟩, fun _ => rfl⟩)
    (fun k => OrderEmbedding.ofMapLEIff (fun _ => s k) fun _ _ => iff_of_true le_rfl le_rfl)
    (fun _ => isCZeroStratified_oneStratum_point) (fun k => ?_) (fun _ _ => rfl)
    fun x => ⟨x, PUnit.unit, rfl⟩
  exact .of_continuous_injective_isOpenMap continuous_const
    (fun _ _ _ => Subsingleton.elim _ _) fun _ _ => isOpen_discrete _

/-- The chart at a point, with the empty link at some level. -/
def stratifiedPointChart {r : ℕ∞} (s : Bool → P) (e : (upTo r).Str StratifiedSpace.empty)
    (k : Bool) : BasicChart (upTo r).Str (stratifiedPoints s) :=
  ⟨0, StratifiedSpace.empty, e, fun _ => k⟩

theorem exists_stratifiedPoints {r : ℕ∞} (s : Bool → P) (hr : (stratifiedPoints s).HasRank r)
    (e : (upTo r).Str StratifiedSpace.empty) (he : (upTo r).rank e < r) :
    ∃ A : (upTo r).Atlas r (stratifiedPoints s), range (stratifiedPointChart s e) ⊆ A.charts := by
  refine exists_atlas_superset hr (isCZeroStratified_stratifiedPoints s) ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact inferInstanceAs (CompactSpace PEmpty)
  · rintro _ ⟨k, rfl⟩
    exact he
  · rintro _ ⟨k, rfl⟩
    exact isStratifiedOpenEmbedding_of_emptyLink
      (.of_continuous_injective_isOpenMap continuous_const
        (fun x y _ => Prod.ext (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)
          (Subsingleton.elim (α := OpenCone PEmpty) _ _)) fun _ _ => isOpen_discrete _)
      (WithUpper.toUpper (s k)) fun _ => rfl
  · refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ fun x u hx _ => ?_
    · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      exact isOpen_discrete _
    · exact ⟨_, mem_image_of_mem _ ⟨x, rfl⟩, ⟨(0, OpenCone.apex), rfl⟩,
        by rintro _ ⟨y, rfl⟩; exact hx⟩
  · rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩ g -
    have : IsEmpty (stratifiedPointChart s e k).link.carrier := inferInstanceAs (IsEmpty PEmpty)
    have : IsEmpty (stratifiedPointChart s e k').link.carrier := inferInstanceAs (IsEmpty PEmpty)
    have hpt : ∀ j, Subsingleton (EuclideanSpace ℝ (Fin (stratifiedPointChart s e j).dim) ×
        OpenCone (stratifiedPointChart s e j).link.carrier) := fun _ =>
      inferInstanceAs (Subsingleton (EuclideanSpace ℝ (Fin 0) × OpenCone PEmpty.{1}))
    have := hpt k
    have := hpt k'
    rw [← isSmoothOpenEmbedding_toStructure]
    refine ⟨.of_continuous_injective_isOpenMap (continuous_of_const fun x y =>
        congrArg g (Subsingleton.elim x y)) (fun x y _ => Subsingleton.elim x y) fun u _ => ?_,
      smoothOn_subsingleton (F := EuclideanSpace ℝ (Fin 0)) _ _ _ _,
      fun h _ => smoothOn_subsingleton (F := EuclideanSpace ℝ (Fin 0)) _ _ _ _⟩
    exact isOpen_discrete _

/-- Two incomparable elements. -/
abbrev Antichain₂ : Type := {p : Bool × Bool // p.1 ≠ p.2}

/-- The two incomparable values. -/
def apart (b : Bool) : Antichain₂ := ⟨(b, !b), by cases b <;> simp⟩

theorem antichain₂_eq_of_le {a b : Antichain₂} (h : a ≤ b) : a = b := by
  obtain ⟨⟨a₁, a₂⟩, ha⟩ := a
  obtain ⟨⟨b₁, b₂⟩, hb⟩ := b
  obtain ⟨h₁, h₂⟩ : a₁ ≤ b₁ ∧ a₂ ≤ b₂ := h
  refine Subtype.ext ?_
  revert ha hb h₁ h₂
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> decide

theorem hasRank_apart : (stratifiedPoints apart).HasRank 1 := .of_nat (m := 1) fun n => by
  refine ⟨fun ⟨c, hc⟩ => hc ▸ ?_, fun h => ?_⟩
  · by_contra h
    have hlt : (c ⟨0, by omega⟩ : Antichain₂) < c ⟨1, by omega⟩ := c.step ⟨0, by omega⟩
    exact hlt.ne (antichain₂_eq_of_le hlt.le)
  · obtain rfl : n = 0 := Nat.lt_one_iff.1 h
    exact ⟨RelSeries.singleton _ (apart true), rfl⟩

theorem hasRank_bool : (stratifiedPoints (id : Bool → Bool)).HasRank 2 := .of_nat (m := 2) fun n => by
  refine ⟨fun ⟨c, hc⟩ => hc ▸ LTSeries.length_lt_card (α := Bool) c, fun h => ?_⟩
  rcases n with - | - | n
  · exact ⟨RelSeries.singleton _ true, rfl⟩
  · exact ⟨(RelSeries.singleton {(a, b) : Bool × Bool | a < b} false).snoc true
      (show false < true by decide), rfl⟩
  · omega

/-- Two points in two incomparable strata. -/
def pointsApart : ConicallySmoothStratifiedSpace :=
  ⟨_, 1, (exists_stratifiedPoints apart hasRank_apart emptyLink₁ zero_lt_one).choose⟩

/-- Two points in two strata, `false` below `true`. -/
def pointsOrdered : ConicallySmoothStratifiedSpace :=
  ⟨_, 2, (exists_stratifiedPoints id hasRank_bool emptyLink₂ zero_lt_two).choose⟩

/-- The identity from the incomparable strata to the ordered ones is a stratified map. -/
def pointsHom : StratifiedHom pointsApart.toStratifiedSpace.strat
    pointsOrdered.toStratifiedSpace.strat :=
  ⟨⟨fun b : Bool => b, continuous_id⟩,
    ⟨fun p => WithUpper.toUpper (WithUpper.ofUpper p : Antichain₂).1.1,
      IsUpper.continuous_iff_Iic.2 fun w => by
        refine Eq.mpr (congrArg IsClosed ?_) ((Set.toFinite
          {a : Antichain₂ | WithUpper.toUpper a.1.1 ≤ w}).isClosed_biUnion fun a _ =>
            isClosed_Iic (a := WithUpper.toUpper a))
        ext p
        refine ⟨fun hp => mem_iUnion₂.2 ⟨WithUpper.ofUpper p, hp,
          show (WithUpper.ofUpper p : Antichain₂) ≤ WithUpper.ofUpper p from le_rfl⟩, fun hp => ?_⟩
        obtain ⟨a, ha, hpa⟩ := mem_iUnion₂.1 hp
        obtain rfl : (WithUpper.ofUpper p : Antichain₂) = a :=
          antichain₂_eq_of_le (show (WithUpper.ofUpper p : Antichain₂) ≤ a from hpa)
        exact ha⟩,
    fun _ => rfl⟩

theorem exists_pointChart_apart (b : Bool) :
    ∃ φ ∈ pointsApart.charts, φ.dim = 0 ∧ IsEmpty φ.link.carrier ∧ ∀ z, φ.map z = b :=
  ⟨_, mem_image_of_mem _ ((exists_stratifiedPoints apart hasRank_apart emptyLink₁
    zero_lt_one).choose_spec ⟨b, rfl⟩), rfl, inferInstanceAs (IsEmpty PEmpty), fun _ => rfl⟩

theorem exists_pointChart_ordered (b : Bool) :
    ∃ φ ∈ pointsOrdered.charts, φ.dim = 0 ∧ IsEmpty φ.link.carrier ∧ ∀ z, φ.map z = b :=
  ⟨_, mem_image_of_mem _ ((exists_stratifiedPoints id hasRank_bool emptyLink₂
    zero_lt_two).choose_spec ⟨b, rfl⟩), rfl, inferInstanceAs (IsEmpty PEmpty), fun _ => rfl⟩

end Topology.Conical

end
