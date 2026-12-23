/-
The disjoint union of two open-closed surfaces.
-/
import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory
import Canon.Lemmas.OpenClosedTFT.DisjointCylinders
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# The disjoint union of two open-closed surfaces

The pieces of `OpenClosedBorderedSurface.disjointUnion S₁ S₂` are those of `S₁` followed by
those of `S₂`.  A string boundary of a summand is one of the union, with the same direction and
the same sector.

## Main statements

* `OpenClosedBorderedSurface.disjointUnion`.
* `OpenClosedBorderedSurface.isString_disjointUnion_left`,
  `OpenClosedBorderedSurface.isString_disjointUnion_right`.
-/

open Set Manifold
open scoped Manifold ContDiff

noncomputable section

universe u w

namespace OpenClosedBorderedSurface

open OpenClosedTopologicalFieldTheory

variable {L : Type w}

/-- The set of points of an image piece is the image of the set of points. -/
theorem carrier_map' {W W' : Type*} (f : W → W') (p : Piece W) :
    (p.map f).carrier = f '' p.carrier := by
  rcases p with ⟨P, ε | ⟨x, y⟩⟩ <;> rfl

/-- The set of points of a piece is connected. -/
theorem isConnected_carrier (S : OpenClosedBorderedSurface.{u} L) (k : Fin S.n) :
    IsConnected (S.piece k).carrier := by
  have h := S.isPieceOf k
  generalize S.piece k = p at h ⊢
  rcases p with ⟨P, ε | ⟨x, y⟩⟩
  · obtain ⟨x, hx, rfl⟩ := h
    exact isConnected_connectedComponentIn_iff.2 hx
  · obtain ⟨-, γ, hγ, rfl, -, -⟩ := h
    exact isConnected_range hγ.continuous


/-- The ends of an image piece are the images of the ends. -/
theorem ends_map' {W W' : Type*} (f : W → W') (p : Piece W) : (p.map f).ends = f '' p.ends := by
  rcases p with ⟨P, ε | ⟨x, y⟩⟩
  · exact (image_empty f).symm
  · exact (image_pair f x y).symm

/-- The ends of a piece belong to it. -/
theorem ends_subset_carrier' (S : OpenClosedBorderedSurface.{u} L) (k : Fin S.n) :
    (S.piece k).ends ⊆ (S.piece k).carrier := by
  have h := S.isPieceOf k
  generalize S.piece k = p at h ⊢
  rcases p with ⟨P, ε | ⟨x, y⟩⟩
  · exact empty_subset _
  · obtain ⟨-, γ, -, rfl, h0, h1⟩ := h
    rintro z (rfl | rfl)
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩

/-- The pieces of a disjoint union. -/
def unionPiece (S₁ S₂ : OpenClosedBorderedSurface.{u} L) :
    Fin (S₁.n + S₂.n) → Piece (S₁.W ⊕ S₂.W) :=
  Fin.append (fun k => (S₁.piece k).map Sum.inl) (fun k => (S₂.piece k).map Sum.inr)

/-- The disjoint union of two open-closed surfaces: the pieces of the first come first. -/
def disjointUnion (S₁ S₂ : OpenClosedBorderedSurface.{u} L) :
    OpenClosedBorderedSurface.{u} L where
  W := S₁.W ⊕ S₂.W
  orientation := S₁.orientation.sum S₂.orientation
  n := S₁.n + S₂.n
  piece := unionPiece S₁ S₂
  label := Fin.append S₁.label S₂.label
  isPieceOf := by
    intro i
    rw [ModelWithCorners.boundary_disjointUnion]
    induction i using Fin.addCases with
    | left k =>
      rw [unionPiece, Fin.append_left]
      have h := S₁.isPieceOf k
      generalize S₁.piece k = p at h ⊢
      rcases p with ⟨P, ε | ⟨x, y⟩⟩
      · obtain ⟨x, hx, rfl⟩ := h
        exact ⟨Sum.inl x, Or.inl ⟨x, hx, rfl⟩,
          OpenClosedAnnulus.connectedComponentIn_inl_union _ hx⟩
      · obtain ⟨hP, γ, hγ, rfl, h0, h1⟩ := h
        exact ⟨(image_mono hP).trans subset_union_left, Sum.inl ∘ γ,
          Topology.IsEmbedding.inl.comp hγ, range_comp _ _, congrArg Sum.inl h0,
          congrArg Sum.inl h1⟩
    | right k =>
      rw [unionPiece, Fin.append_right]
      have h := S₂.isPieceOf k
      generalize S₂.piece k = p at h ⊢
      rcases p with ⟨P, ε | ⟨x, y⟩⟩
      · obtain ⟨x, hx, rfl⟩ := h
        exact ⟨Sum.inr x, Or.inr ⟨x, hx, rfl⟩,
          OpenClosedAnnulus.connectedComponentIn_inr_union _ hx⟩
      · obtain ⟨hP, γ, hγ, rfl, h0, h1⟩ := h
        exact ⟨(image_mono hP).trans subset_union_right, Sum.inr ∘ γ,
          Topology.IsEmbedding.inr.comp hγ, range_comp _ _, congrArg Sum.inr h0,
          congrArg Sum.inr h1⟩
  boundary_subset := by
    rw [ModelWithCorners.boundary_disjointUnion]
    rintro z (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 (S₁.boundary_subset hx)
      refine mem_iUnion.2 ⟨Fin.castAdd _ k, ?_⟩
      rw [unionPiece, Fin.append_left, carrier_map']
      exact mem_image_of_mem _ hk
    · obtain ⟨k, hk⟩ := mem_iUnion.1 (S₂.boundary_subset hx)
      refine mem_iUnion.2 ⟨Fin.natAdd _ k, ?_⟩
      rw [unionPiece, Fin.append_right, carrier_map']
      exact mem_image_of_mem _ hk
  meet := by
    intro i j hij z hz
    induction i using Fin.addCases with
    | left k =>
      induction j using Fin.addCases with
      | left l =>
        simp only [unionPiece, Fin.append_left, carrier_map', ends_map'] at hz ⊢
        obtain ⟨⟨x, hx, rfl⟩, hy⟩ := hz
        obtain ⟨he, hl⟩ := S₁.meet k l (fun h => hij (by rw [h])) x
          ⟨hx, Sum.inl_injective.mem_set_image.1 hy⟩
        exact ⟨mem_image_of_mem _ he, hl⟩
      | right l =>
        simp only [unionPiece, Fin.append_left, Fin.append_right, carrier_map'] at hz
        obtain ⟨⟨x, -, rfl⟩, y, -, e⟩ := hz
        exact absurd e Sum.inr_ne_inl
    | right k =>
      induction j using Fin.addCases with
      | left l =>
        simp only [unionPiece, Fin.append_left, Fin.append_right, carrier_map'] at hz
        obtain ⟨⟨x, -, rfl⟩, y, -, e⟩ := hz
        exact absurd e Sum.inl_ne_inr
      | right l =>
        simp only [unionPiece, Fin.append_right, carrier_map', ends_map'] at hz ⊢
        obtain ⟨⟨x, hx, rfl⟩, hy⟩ := hz
        obtain ⟨he, hl⟩ := S₂.meet k l (fun h => hij (by rw [h])) x
          ⟨hx, Sum.inr_injective.mem_set_image.1 hy⟩
        exact ⟨mem_image_of_mem _ he, hl⟩
  ends_subset := by
    intro i z hz
    induction i using Fin.addCases with
    | left k =>
      simp only [unionPiece, Fin.append_left, ends_map'] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      obtain ⟨l, hl, hxl⟩ := S₁.ends_subset k x hx
      refine ⟨Fin.castAdd _ l, fun h => hl (Fin.castAdd_injective _ _ h), ?_⟩
      rw [unionPiece, Fin.append_left, carrier_map']
      exact mem_image_of_mem _ hxl
    | right k =>
      simp only [unionPiece, Fin.append_right, ends_map'] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      obtain ⟨l, hl, hxl⟩ := S₂.ends_subset k x hx
      refine ⟨Fin.natAdd _ l, fun h => hl (Fin.natAdd_injective _ _ h), ?_⟩
      rw [unionPiece, Fin.append_right, carrier_map']
      exact mem_image_of_mem _ hxl

variable {S₁ S₂ : OpenClosedBorderedSurface.{u} L} {m₁ n₁ m₂ n₂ : ℕ}

/-- A list of pieces of each surface gives a list of pieces of the disjoint union. -/
def unionList (l₁ : Fin m₁ → Fin S₁.n) (l₂ : Fin m₂ → Fin S₂.n) :
    Fin (m₁ + m₂) → Fin (S₁.n + S₂.n) :=
  Fin.append (fun i => Fin.castAdd S₂.n (l₁ i)) (fun i => Fin.natAdd S₁.n (l₂ i))

theorem piece_unionList (l₁ : Fin m₁ → Fin S₁.n) (l₂ : Fin m₂ → Fin S₂.n) (i : Fin (m₁ + m₂)) :
    (disjointUnion S₁ S₂).piece (unionList l₁ l₂ i) =
      Fin.append (fun k => (S₁.piece (l₁ k)).map Sum.inl)
        (fun k => (S₂.piece (l₂ k)).map Sum.inr) i := by
  induction i using Fin.addCases with
  | left k => simp [disjointUnion, unionList, unionPiece]
  | right k => simp [disjointUnion, unionList, unionPiece]

/-- A piece keeps its direction in the left summand. -/
theorem hasDirection_inl {ε : Bool} {p : Piece S₁.W}
    (h : HasDirection S₁.orientation ε p) :
    HasDirection (S₁.orientation.sum S₂.orientation) ε (p.map Sum.inl) := by
  rcases p with ⟨I, δ | ⟨x, y⟩⟩
  · exact h
  · obtain ⟨ψ, ⟨hc, hp, hi, hb⟩, hr, h0, h1⟩ := h
    refine ⟨Sum.inl ∘ ψ, ⟨ContMDiff.inl.comp hc,
      (Orientation.preserves_inl_comp_iff _ _ _ ψ).2 hp, Sum.inl_injective.comp_injOn hi,
      fun z => ?_⟩, ?_, ?_, ?_⟩
    · rw [ModelWithCorners.boundary_disjointUnion, ← hb z]
      simp
    · rw [← hr]
      exact range_comp _ _
    · cases ε <;> exact congrArg Sum.inl h0
    · cases ε <;> exact congrArg Sum.inl h1

/-- A piece keeps its direction in the right summand. -/
theorem hasDirection_inr {ε : Bool} {p : Piece S₂.W}
    (h : HasDirection S₂.orientation ε p) :
    HasDirection (S₁.orientation.sum S₂.orientation) ε (p.map Sum.inr) := by
  rcases p with ⟨I, δ | ⟨x, y⟩⟩
  · exact h
  · obtain ⟨ψ, ⟨hc, hp, hi, hb⟩, hr, h0, h1⟩ := h
    refine ⟨Sum.inr ∘ ψ, ⟨ContMDiff.inr.comp hc,
      (Orientation.preserves_inr_comp_iff _ _ _ ψ).2 hp, Sum.inr_injective.comp_injOn hi,
      fun z => ?_⟩, ?_, ?_, ?_⟩
    · rw [ModelWithCorners.boundary_disjointUnion, ← hb z]
      simp
    · rw [← hr]
      exact range_comp _ _
    · cases ε <;> exact congrArg Sum.inr h0
    · cases ε <;> exact congrArg Sum.inr h1

/-- The strings of the summands are strings of the disjoint union, with the same sectors. -/
theorem isString_disjointUnion_left {ε : Bool} {s : Option (L × L)} {k : Fin S₁.n}
    (h : IsString S₁ ε s k) : IsString (disjointUnion S₁ S₂) ε s (Fin.castAdd S₂.n k) := by
  obtain ⟨hl, hd, hs⟩ := h
  have hp : (disjointUnion S₁ S₂).piece (Fin.castAdd S₂.n k) = (S₁.piece k).map Sum.inl := by
    simp [disjointUnion, unionPiece]
  have hlab : (disjointUnion S₁ S₂).label (Fin.castAdd S₂.n k) = none := by
    simp [disjointUnion, hl]
  refine ⟨hlab, hp ▸ hasDirection_inl hd, ?_⟩
  cases s with
  | none =>
    change ((disjointUnion S₁ S₂).piece (Fin.castAdd S₂.n k)).ends = ∅
    rw [hp]
    exact (ends_map' Sum.inl (S₁.piece k)).trans
      ((congrArg (image Sum.inl) (show (S₁.piece k).ends = ∅ from hs)).trans (image_empty _))
  | some ab =>
    obtain ⟨-, I, x, y, e, ⟨j, hj, hlj⟩, j', hj', hlj'⟩ := hs
    refine ⟨hlab, Sum.inl '' I, Sum.inl x, Sum.inl y, by rw [hp, e]; rfl,
      ⟨Fin.castAdd _ j, ?_, ?_⟩, Fin.castAdd _ j', ?_, ?_⟩
    all_goals simp [disjointUnion, unionPiece, carrier_map', hlj, hlj']
    exacts [mem_image_of_mem _ hj, mem_image_of_mem _ hj']

/-- The same for the second summand. -/
theorem isString_disjointUnion_right {ε : Bool} {s : Option (L × L)} {k : Fin S₂.n}
    (h : IsString S₂ ε s k) : IsString (disjointUnion S₁ S₂) ε s (Fin.natAdd S₁.n k) := by
  obtain ⟨hl, hd, hs⟩ := h
  have hp : (disjointUnion S₁ S₂).piece (Fin.natAdd S₁.n k) = (S₂.piece k).map Sum.inr := by
    simp [disjointUnion, unionPiece]
  have hlab : (disjointUnion S₁ S₂).label (Fin.natAdd S₁.n k) = none := by
    simp [disjointUnion, hl]
  refine ⟨hlab, hp ▸ hasDirection_inr hd, ?_⟩
  cases s with
  | none =>
    change ((disjointUnion S₁ S₂).piece (Fin.natAdd S₁.n k)).ends = ∅
    rw [hp]
    exact (ends_map' Sum.inr (S₂.piece k)).trans
      ((congrArg (image Sum.inr) (show (S₂.piece k).ends = ∅ from hs)).trans (image_empty _))
  | some ab =>
    obtain ⟨-, I, x, y, e, ⟨j, hj, hlj⟩, j', hj', hlj'⟩ := hs
    refine ⟨hlab, Sum.inr '' I, Sum.inr x, Sum.inr y, by rw [hp, e]; rfl,
      ⟨Fin.natAdd _ j, ?_, ?_⟩, Fin.natAdd _ j', ?_, ?_⟩
    all_goals simp [disjointUnion, unionPiece, carrier_map', hlj, hlj']
    exacts [mem_image_of_mem _ hj, mem_image_of_mem _ hj']

/-- The lists of two injective lists are injective. -/
theorem injective_unionList {l₁ : Fin m₁ → Fin S₁.n} {l₂ : Fin m₂ → Fin S₂.n}
    (h₁ : Function.Injective l₁) (h₂ : Function.Injective l₂) :
    Function.Injective (unionList l₁ l₂) := by
  intro i j h
  induction i using Fin.addCases with
  | left k =>
    induction j using Fin.addCases with
    | left l =>
      simp only [unionList, Fin.append_left] at h
      rw [h₁ (Fin.castAdd_injective _ _ h)]
    | right l =>
      simp only [unionList, Fin.append_left, Fin.append_right] at h
      exact absurd (congrArg Fin.val h) (by simp; omega)
  | right k =>
    induction j using Fin.addCases with
    | left l =>
      simp only [unionList, Fin.append_left, Fin.append_right] at h
      exact absurd (congrArg Fin.val h) (by simp; omega)
    | right l =>
      simp only [unionList, Fin.append_right] at h
      rw [h₂ (Fin.natAdd_injective _ _ h)]

/-- The string boundaries of a disjoint union which are listed in the two lists. -/
theorem mem_range_unionList_left {l₁ : Fin m₁ → Fin S₁.n} {l₂ : Fin m₂ → Fin S₂.n} {k : Fin S₁.n}
    (h : k ∈ range l₁) : Fin.castAdd S₂.n k ∈ range (unionList l₁ l₂) := by
  obtain ⟨i, rfl⟩ := h
  exact ⟨Fin.castAdd m₂ i, by simp [unionList]⟩

/-- The same for the second summand. -/
theorem mem_range_unionList_right {l₁ : Fin m₁ → Fin S₁.n} {l₂ : Fin m₂ → Fin S₂.n} {k : Fin S₂.n}
    (h : k ∈ range l₂) : Fin.natAdd S₁.n k ∈ range (unionList l₁ l₂) := by
  obtain ⟨i, rfl⟩ := h
  exact ⟨Fin.natAdd m₁ i, by simp [unionList]⟩

section Open

variable {S₁ S₂ : OpenClosedBorderedSurface.{u} Unit} {m₁ n₁ m₂ n₂ : ℕ}
  {inc₁ : Fin m₁ → Fin S₁.n} {out₁ : Fin n₁ → Fin S₁.n} {inc₂ : Fin m₂ → Fin S₂.n}
  {out₂ : Fin n₂ → Fin S₂.n}

/-- If all string boundaries of two surfaces are the intervals of two pairs of lists, and every
component has free boundary, the same holds of the disjoint union and the joined lists, given
that no piece has both directions. -/
theorem strings_disjointUnion
    (hd : ∀ k, ¬ (HasDirection (disjointUnion S₁ S₂).orientation true
        ((disjointUnion S₁ S₂).piece k) ∧
      HasDirection (disjointUnion S₁ S₂).orientation false ((disjointUnion S₁ S₂).piece k)))
    (h₁ : IsEnumeration S₁ (fun _ => some ((), ())) (fun _ => some ((), ())) inc₁ out₁ ∧
      (∀ k, S₁.label k = none → k ∈ range inc₁ ∪ range out₁) ∧
        ∀ x : S₁.W, ∃ k, S₁.label k ≠ none ∧
          (connectedComponent x ∩ (S₁.piece k).carrier).Nonempty)
    (h₂ : IsEnumeration S₂ (fun _ => some ((), ())) (fun _ => some ((), ())) inc₂ out₂ ∧
      (∀ k, S₂.label k = none → k ∈ range inc₂ ∪ range out₂) ∧
        ∀ x : S₂.W, ∃ k, S₂.label k ≠ none ∧
          (connectedComponent x ∩ (S₂.piece k).carrier).Nonempty) :
    IsEnumeration (disjointUnion S₁ S₂) (fun _ => some ((), ())) (fun _ => some ((), ()))
        (unionList inc₁ inc₂) (unionList out₁ out₂) ∧
      (∀ k, (disjointUnion S₁ S₂).label k = none →
        k ∈ range (unionList inc₁ inc₂) ∪ range (unionList out₁ out₂)) ∧
        ∀ x : (disjointUnion S₁ S₂).W, ∃ k, (disjointUnion S₁ S₂).label k ≠ none ∧
          (connectedComponent x ∩ ((disjointUnion S₁ S₂).piece k).carrier).Nonempty := by
  obtain ⟨⟨a₁, b₁, c₁, d₁, -, -⟩, hl₁, hf₁⟩ := h₁
  obtain ⟨⟨a₂, b₂, c₂, d₂, -, -⟩, hl₂, hf₂⟩ := h₂
  have hall : ∀ k, (disjointUnion S₁ S₂).label k = none →
      k ∈ range (unionList inc₁ inc₂) ∪ range (unionList out₁ out₂) := by
    intro k hk
    change Fin (S₁.n + S₂.n) at k
    induction k using Fin.addCases with
    | left k =>
      rcases hl₁ k (by simpa [disjointUnion] using hk) with h | h
      · exact Or.inl (mem_range_unionList_left h)
      · exact Or.inr (mem_range_unionList_left h)
    | right k =>
      rcases hl₂ k (by simpa [disjointUnion] using hk) with h | h
      · exact Or.inl (mem_range_unionList_right h)
      · exact Or.inr (mem_range_unionList_right h)
  have hi : ∀ i, IsString (disjointUnion S₁ S₂) true (some ((), ())) (unionList inc₁ inc₂ i) := by
    intro i
    induction i using Fin.addCases with
    | left i => simpa [unionList] using isString_disjointUnion_left (S₂ := S₂) (c₁ i)
    | right i => simpa [unionList] using isString_disjointUnion_right (S₁ := S₁) (c₂ i)
  have ho : ∀ i, IsString (disjointUnion S₁ S₂) false (some ((), ())) (unionList out₁ out₂ i) := by
    intro i
    induction i using Fin.addCases with
    | left i => simpa [unionList] using isString_disjointUnion_left (S₂ := S₂) (d₁ i)
    | right i => simpa [unionList] using isString_disjointUnion_right (S₁ := S₁) (d₂ i)
  refine ⟨⟨injective_unionList a₁ a₂, injective_unionList b₁ b₂, hi, ho, ?_, ?_⟩, hall, ?_⟩
  · intro k s hk
    rcases hall k hk.1 with h | ⟨i, rfl⟩
    · exact h
    · exact (hd _ ⟨hk.2.1, (ho i).2.1⟩).elim
  · intro k s hk
    rcases hall k hk.1 with ⟨i, rfl⟩ | h
    · exact (hd _ ⟨(hi i).2.1, hk.2.1⟩).elim
    · exact h
  · rintro (x | x)
    · obtain ⟨k, hk, z, hz, hzk⟩ := hf₁ x
      refine ⟨Fin.castAdd _ k, by simpa [disjointUnion] using hk, Sum.inl z,
        continuous_inl.image_connectedComponent_subset x ⟨z, hz, rfl⟩, ?_⟩
      simp [disjointUnion, unionPiece, carrier_map']
      exact mem_image_of_mem _ hzk
    · obtain ⟨k, hk, z, hz, hzk⟩ := hf₂ x
      refine ⟨Fin.natAdd _ k, by simpa [disjointUnion] using hk, Sum.inr z,
        continuous_inr.image_connectedComponent_subset x ⟨z, hz, rfl⟩, ?_⟩
      simp [disjointUnion, unionPiece, carrier_map']
      exact mem_image_of_mem _ hzk

end Open

end OpenClosedBorderedSurface

end
