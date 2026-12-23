/-
Free unions of purely open and of planar open cobordisms.
-/
import Canon.Lemmas.OpenClosedTFT.Colourings
import Canon.Lemmas.OpenClosedTFT.StripCrossing

/-!
# Free unions of purely open and planar open cobordisms

The disjoint union of two enumerated surfaces is a free union of them.  It is purely open when
both are, and planar when both are: the first surface is pressed to the left of a line in the
strip and the second to the right of it.

## Main statements

* `OpenClosedBorderedSurface.isFreeUnion_disjointUnion`,
  `OpenClosedBorderedSurface.isPurelyOpen_disjointUnion`,
  `OpenClosedBorderedSurface.isPlanarOpen_disjointUnion`.
-/

open Set Manifold
open scoped Manifold ContDiff

noncomputable section

universe u w

namespace OpenClosedBorderedSurface

open OpenClosedTopologicalFieldTheory

section Labels

variable {L : Type w} {S₁ S₂ : OpenClosedBorderedSurface.{u} L} {m₁ n₁ m₂ n₂ : ℕ}

/-- The disjoint union is a free union, for every choice of listed pieces. -/
theorem isFreeUnion_disjointUnion (inc₁ : Fin m₁ → Fin S₁.n) (out₁ : Fin n₁ → Fin S₁.n)
    (inc₂ : Fin m₂ → Fin S₂.n) (out₂ : Fin n₂ → Fin S₂.n) :
    IsFreeUnion S₁ S₂ (disjointUnion S₁ S₂) inc₁ out₁ inc₂ out₂ (unionList inc₁ inc₂)
      (unionList out₁ out₂) := by
  refine ⟨Sum.inl, Sum.inr, continuous_inl, Sum.inl_injective, continuous_inr,
    Sum.inr_injective, fun x _ => Orientation.preserves_inl _ _ x,
    fun x _ => Orientation.preserves_inr _ _ x, isCompl_range_inl_range_inr,
    piece_unionList inc₁ inc₂, piece_unionList out₁ out₂, fun k c hk => ?_, fun k c hk => ?_⟩
  · refine ⟨Fin.castAdd _ k, ?_, ?_⟩
    · simp [disjointUnion, hk]
    · simp [disjointUnion, unionPiece, carrier_map']
  · refine ⟨Fin.natAdd _ k, ?_, ?_⟩
    · simp [disjointUnion, hk]
    · simp [disjointUnion, unionPiece, carrier_map']

end Labels

end OpenClosedBorderedSurface

namespace OpenClosedBorderedSurface

open OpenClosedTopologicalFieldTheory

variable {S₁ S₂ : OpenClosedBorderedSurface.{u} Unit} {m₁ n₁ m₂ n₂ : ℕ}
  {inc₁ : Fin m₁ → Fin S₁.n} {out₁ : Fin n₁ → Fin S₁.n} {inc₂ : Fin m₂ → Fin S₂.n}
  {out₂ : Fin n₂ → Fin S₂.n}

/-- **Purely open cobordisms are closed under disjoint union**, given that no piece of the
disjoint union has both directions. -/
theorem isPurelyOpen_disjointUnion
    (hd : ∀ k, ¬ (HasDirection (disjointUnion S₁ S₂).orientation true
        ((disjointUnion S₁ S₂).piece k) ∧
      HasDirection (disjointUnion S₁ S₂).orientation false ((disjointUnion S₁ S₂).piece k)))
    (h₁ : S₁.IsPurelyOpen inc₁ out₁) (h₂ : S₂.IsPurelyOpen inc₂ out₂) :
    (disjointUnion S₁ S₂).IsPurelyOpen (unionList inc₁ inc₂) (unionList out₁ out₂) :=
  strings_disjointUnion hd h₁ h₂

end OpenClosedBorderedSurface

namespace OpenClosedBorderedSurface

variable {S₁ S₂ : OpenClosedBorderedSurface.{u} Unit} {m₁ n₁ m₂ n₂ : ℕ}

/-- An interval that is placed by `e` is placed by a change of `e` which moves it by a
translation. -/
theorem MapsToInterval.shift {W W' : Type u} {e : W → ℝ × ℝ} {e' : W' → ℝ × ℝ} {j : W → W'}
    {p : Piece W} {i i' : ℕ} {h d : ℝ} (hp : MapsToInterval e p i h) (hends : p.ends ⊆ p.carrier)
    (hd : (i' : ℝ) = i + d)
    (hj : ∀ x ∈ p.carrier, (e x).2 = h → (e x).1 ∈ Icc ((i : ℝ) + 3 / 4) (i + 5 / 4) →
      e' (j x) = ((e x).1 + d, h)) :
    MapsToInterval e' (p.map j) i' h := by
  obtain ⟨I, x, y, rfl, himg, hx, hy⟩ := hp
  have hmem : ∀ z ∈ I, (e z).2 = h ∧ (e z).1 ∈ Icc ((i : ℝ) + 3 / 4) (i + 5 / 4) := fun z hz => by
    have hz' : e z ∈ e '' I := mem_image_of_mem e hz
    rw [himg] at hz'
    exact ⟨hz'.2, hz'.1⟩
  have key : ∀ z ∈ I, e' (j z) = ((e z).1 + d, h) := fun z hz =>
    hj z hz (hmem z hz).1 (hmem z hz).2
  refine ⟨j '' I, j x, j y, rfl, ?_, ?_, ?_⟩
  · ext ⟨s, t⟩
    simp only [mem_image, mem_prod, mem_Icc, mem_singleton_iff, exists_exists_and_eq_and]
    constructor
    · rintro ⟨z, hz, e0⟩
      rw [key z hz, Prod.mk.injEq] at e0
      obtain ⟨rfl, rfl⟩ := e0
      have := (hmem z hz).2
      exact ⟨⟨by linarith [this.1], by linarith [this.2]⟩, rfl⟩
    · rintro ⟨⟨hs1, hs2⟩, rfl⟩
      have : ((s - d, t) : ℝ × ℝ) ∈ e '' I := by
        rw [himg]
        exact ⟨⟨by linarith, by linarith⟩, rfl⟩
      obtain ⟨z, hz, ez⟩ := this
      refine ⟨z, hz, ?_⟩
      rw [key z hz, ez]
      simp
  · rw [key x (hends (Or.inl rfl)), hx]
    simp only [Prod.mk.injEq, and_true]
    linarith
  · rw [key y (hends (Or.inr rfl)), hy]
    simp only [Prod.mk.injEq, and_true]
    linarith

/-- The height of a point of an interval placed by `e`. -/
theorem MapsToInterval.height {W : Type u} {e : W → ℝ × ℝ} {p : Piece W} {i : ℕ} {h : ℝ}
    (hp : MapsToInterval e p i h) {x : W} (hx : x ∈ p.carrier) :
    (e x).2 = h ∧ (e x).1 ∈ Icc ((i : ℝ) + 3 / 4) (i + 5 / 4) := by
  obtain ⟨I, a, b, rfl, himg, -, -⟩ := hp
  have : e x ∈ e '' I := mem_image_of_mem e hx
  rw [himg] at this
  exact ⟨this.2, this.1⟩

open Classical in
/-- **Planarity passes to the disjoint union**, the first surface on the left. -/
theorem isPlanarOpen_disjointUnion {inc₁ : Fin m₁ → Fin S₁.n} {out₁ : Fin n₁ → Fin S₁.n}
    {inc₂ : Fin m₂ → Fin S₂.n} {out₂ : Fin n₂ → Fin S₂.n}
    (h₁ : S₁.IsPlanarOpen inc₁ out₁) (h₂ : S₂.IsPlanarOpen inc₂ out₂)
    (hop : (disjointUnion S₁ S₂).IsPurelyOpen (unionList inc₁ inc₂) (unionList out₁ out₂)) :
    (disjointUnion S₁ S₂).IsPlanarOpen (unionList inc₁ inc₂) (unionList out₁ out₂) := by
  obtain ⟨-, e₁, he₁, hr₁, hi₁, ho₁, hz₁⟩ := h₁
  obtain ⟨-, e₂, he₂, hr₂, hi₂, ho₂, hz₂⟩ := h₂
  -- the dividing line joins `m₁ + 1 / 2` below to `n₁ + 1 / 2` above
  let line : ℝ → ℝ := fun t => (1 - t) * m₁ + t * n₁ + 1 / 2
  let g₁ : ℝ → ℝ → ℝ := fun t x => pressLeft (line t - 1 / 4) x
  let g₂ : ℝ → ℝ → ℝ := fun t x => line t - 1 / 2 - pressLeft (-(3 / 4)) (-x)
  have hg₁ : Continuous fun p : ℝ × ℝ => g₁ p.1 p.2 :=
    continuous_pressLeft.comp
      ((show Continuous fun p : ℝ × ℝ => line p.1 - 1 / 4 by fun_prop).prodMk continuous_snd)
  have hg₂ : Continuous fun p : ℝ × ℝ => g₂ p.1 p.2 :=
    (show Continuous fun p : ℝ × ℝ => line p.1 - 1 / 2 by fun_prop).sub
      (continuous_pressLeft.comp (continuous_const.prodMk continuous_snd.neg))
  have hE₁ := isEmbedding_of_shift he₁ hg₁ fun t => pressLeft_injective _
  have hE₂ := isEmbedding_of_shift he₂ hg₂ fun t x y h =>
    neg_inj.1 (pressLeft_injective _ (sub_right_injective h))
  let E : S₁.W ⊕ S₂.W → ℝ × ℝ := Sum.elim (fun x => (g₁ (e₁ x).2 (e₁ x).1, (e₁ x).2))
    (fun x => (g₂ (e₂ x).2 (e₂ x).1, (e₂ x).2))
  have hline0 : line 0 = m₁ + 1 / 2 := by simp [line]
  have hline1 : line 1 = n₁ + 1 / 2 := by simp [line]
  have hright : ∀ (i : ℕ) (t x : ℝ), x ∈ Icc ((i : ℝ) + 3 / 4) (i + 5 / 4) →
      g₂ t x = x + (line t - 1 / 2) := fun i t x hx => by
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    simp only [g₂, pressLeft_of_le (show -x ≤ -(3 / 4 : ℝ) by linarith [hx.1])]
    ring
  refine ⟨hop, E, ?_, ?_, ?_, ?_, ?_⟩
  · refine (Continuous.isClosedEmbedding (hE₁.continuous.sumElim hE₂.continuous) ?_).isEmbedding
    refine Function.Injective.sumElim hE₁.injective hE₂.injective fun x y h => ?_
    simp only [Prod.mk.injEq, g₁, g₂] at h
    rw [← h.2] at h
    have a := pressLeft_lt (line (e₁ x).2 - 1 / 4) (e₁ x).1
    have b := pressLeft_lt (-(3 / 4)) (-(e₂ y).1)
    linarith [h.1]
  · rintro (x | x)
    · exact hr₁ x
    · exact hr₂ x
  · intro i
    rw [piece_unionList]
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      refine (hi₁ i).shift (ends_subset_carrier' S₁ _) (d := 0) (by simp) fun x hx h hr => ?_
      have : (i : ℝ) + 1 ≤ m₁ := by exact_mod_cast i.isLt
      simp only [E, Sum.elim_inl, g₁, h, add_zero, Prod.mk.injEq, and_true]
      exact pressLeft_of_le (by rw [hline0]; linarith [hr.2])
    | right i =>
      rw [Fin.append_right]
      refine (hi₂ i).shift (ends_subset_carrier' S₂ _) (d := (m₁ : ℝ))
        (by push_cast [Fin.val_natAdd]; ring) fun x hx h hr => ?_
      simp only [E, Sum.elim_inr, h, Prod.mk.injEq, and_true]
      rw [hright i 0 _ hr, hline0]
      ring
  · intro i
    rw [piece_unionList]
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      refine (ho₁ i).shift (ends_subset_carrier' S₁ _) (d := 0) (by simp) fun x hx h hr => ?_
      have : (i : ℝ) + 1 ≤ n₁ := by exact_mod_cast i.isLt
      simp only [E, Sum.elim_inl, g₁, h, add_zero, Prod.mk.injEq, and_true]
      exact pressLeft_of_le (by rw [hline1]; linarith [hr.2])
    | right i =>
      rw [Fin.append_right]
      refine (ho₂ i).shift (ends_subset_carrier' S₂ _) (d := (n₁ : ℝ))
        (by push_cast [Fin.val_natAdd]; ring) fun x hx h hr => ?_
      simp only [E, Sum.elim_inr, h, Prod.mk.injEq, and_true]
      rw [hright i 1 _ hr, hline1]
      ring
  · rintro (x | x)
    · constructor
      · intro h
        obtain ⟨i, hi⟩ := (hz₁ x).1 h
        refine ⟨Fin.castAdd m₂ i, ?_⟩
        rw [piece_unionList, Fin.append_left]
        exact (carrier_map' Sum.inl _).symm ▸ mem_image_of_mem _ hi
      · intro h
        obtain ⟨i, hi⟩ := (hz₁ x).2 h
        refine ⟨Fin.castAdd n₂ i, ?_⟩
        rw [piece_unionList, Fin.append_left]
        exact (carrier_map' Sum.inl _).symm ▸ mem_image_of_mem _ hi
    · constructor
      · intro h
        obtain ⟨i, hi⟩ := (hz₂ x).1 h
        refine ⟨Fin.natAdd m₁ i, ?_⟩
        rw [piece_unionList, Fin.append_right]
        exact (carrier_map' Sum.inr _).symm ▸ mem_image_of_mem _ hi
      · intro h
        obtain ⟨i, hi⟩ := (hz₂ x).2 h
        refine ⟨Fin.natAdd n₁ i, ?_⟩
        rw [piece_unionList, Fin.append_right]
        exact (carrier_map' Sum.inr _).symm ▸ mem_image_of_mem _ hi

end OpenClosedBorderedSurface

end
