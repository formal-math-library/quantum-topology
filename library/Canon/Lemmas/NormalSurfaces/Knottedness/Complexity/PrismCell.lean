/-
Cells that are prisms between two lakes.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.CutSides
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.Roots
import Canon.Lemmas.NormalSurfaces.Knottedness.ProductSet

/-!
# Prism cells

A cell is a prism between two lakes when it is the product part of its verticals.  On a sphere it
is enough that two lakes are the ends, with one dart at each tail, and that the third edge at a
tail of one end leads to a tail of the other: the sides then have four edges, as otherwise two
edges of one end would be a closed curve with the verticals all on one of its sides.

## Main definitions

* `PatternedComplex.IsPrism`, `PatternedComplex.IsPrismCell`.

## Main results

* `PatternedComplex.exists_isPrism_of_ends`, `PatternedComplex.isPrismCell_of_ends`.
* `PatternedComplex.IsPrism.exists_ends`: conversely a prism has two ends.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

open scoped Classical

variable {C : PatternedComplex}

/-- The cell of `d` is a prism between two lakes with the verticals `V`. -/
structure IsPrism (d : Fin C.size) (V : Finset (Fin C.size)) : Prop where
  /-- The cell consists of the tails of the verticals. -/
  darts : C.productDarts V = cellDarts d
  /-- A vertical is one from both its ends. -/
  flip_mem : ∀ v ∈ V, C.flip v ∈ V
  /-- The sides have four edges. -/
  rim : ∀ v ∈ V, C.next (C.next (C.next (C.next v))) = v
  /-- Opposite edges of a side are two. -/
  next_next_ne : ∀ v ∈ V, C.next (C.next v) ≠ v
  /-- Opposite edges of a side are verticals together. -/
  next_next_mem : ∀ v ∈ V, C.next (C.next v) ∈ V
  /-- The other two edges of a side are no verticals. -/
  next_not_mem : ∀ v ∈ V, C.next v ∉ V
  /-- The ends are lakes. -/
  kind_end : ∀ v ∈ V, C.kind (C.flip (C.next v)) = .lake

/-- The cell of `d` is a prism between two lakes. -/
def IsPrismCell (d : Fin C.size) : Prop :=
  ∃ V, IsPrism d V

/-- Being a prism is a property of the cell. -/
theorem IsPrismCell.congr {d e : Fin C.size} (hde : C.cellSetoid d e) (h : IsPrismCell d) :
    IsPrismCell e := by
  obtain ⟨V, hV⟩ := h
  refine ⟨V, hV.darts.trans (Finset.ext fun x => ?_), hV.flip_mem, hV.rim, hV.next_next_ne,
    hV.next_next_mem,
    hV.next_not_mem, hV.kind_end⟩
  simp only [mem_cellDarts]
  exact ⟨fun h => Setoid.trans' _ (Setoid.symm' _ hde) h, fun h => Setoid.trans' _ hde h⟩

/-- The cell is that of any of its darts. -/
theorem cellDarts_eq_of_mem {d e : Fin C.size} (h : e ∈ cellDarts d) : cellDarts d = cellDarts e :=
  Finset.ext fun x => by
    simp only [mem_cellDarts] at h ⊢
    exact ⟨fun hx => Setoid.trans' _ (Setoid.symm' _ h) hx, fun hx => Setoid.trans' _ h hx⟩

/-- The dart on the other end above the tail of a dart of an end. -/
def crossEnd (e : Fin C.size) : Fin C.size :=
  C.rot (C.rot (C.flip (C.rot e)))

/-- Crossing twice comes back. -/
theorem crossEnd_crossEnd (e : Fin C.size) : crossEnd (crossEnd e) = e := by
  simp [crossEnd, C.rot_rot_rot, C.flip_flip]

/-- The third edge at a tail ends at the third edge above it. -/
theorem flip_rot_eq (e : Fin C.size) : C.flip (C.rot e) = C.rot (crossEnd e) := by
  simp [crossEnd, C.rot_rot_rot]

/-- The regions of the ends are run through by the pairs of sides. -/
theorem next_next_rot (e : Fin C.size) :
    C.next (C.next (C.rot e)) = C.rot (C.flip (C.rot (C.rot (crossEnd e)))) := by
  simp [crossEnd, next_apply, C.rot_rot_rot]

/-- A dart of one end and the dart after it avoid the edges of the other end. -/
private theorem ne_of_ends {x y : Fin C.size}
    (hone : ∀ e, C.SameRegion x e ∨ C.SameRegion y e →
      ¬ (C.SameRegion x (C.rot e) ∨ C.SameRegion y (C.rot e)))
    (hxy : ¬ C.SameRegion x y) (hX : ∀ e, C.SameRegion x e → C.SameRegion y (crossEnd e))
    {c p : Fin C.size} (hc : C.SameRegion x c) (hp : C.SameRegion y p) :
    c ≠ p ∧ c ≠ C.flip p ∧ C.rot c ≠ p ∧ C.rot c ≠ C.flip p := by
  refine ⟨fun h => hxy (hc.trans (h ▸ hp.symm)), fun h => ?_,
    fun h => hone c (Or.inl hc) (Or.inr (h ▸ hp)), fun h => ?_⟩
  · refine hone p (Or.inr hp) (Or.inl (hc.trans ?_))
    have hn : C.SameRegion c (C.next c) := (Perm.SameCycle.refl _ _).apply_right
    rwa [h, next_flip, ← h] at hn
  · refine hone _ (Or.inr (hX c hc)) (Or.inr ?_)
    rw [← flip_rot_eq c, h, C.flip_flip]
    exact hp

/-- **Four edges round a side**: when the third edges at the tails of two lake regions on a
sphere lead from each to the other, a region crossed by such an edge has two of them, as otherwise
they would cut the one lake off from the other. -/
theorem next_four_rot_of_ends (hC : C.IsSpherical) {x y : Fin C.size}
    (hone : ∀ e, C.SameRegion x e ∨ C.SameRegion y e →
      ¬ (C.SameRegion x (C.rot e) ∨ C.SameRegion y (C.rot e)))
    (hxy : ¬ C.SameRegion x y) (hX : ∀ e, C.SameRegion x e → C.SameRegion y (crossEnd e))
    (hY : ∀ e, C.SameRegion y e → C.SameRegion x (crossEnd e)) {e : Fin C.size}
    (he : C.SameRegion x e) :
    C.next (C.next (C.next (C.next (C.rot e)))) = C.rot e := by
  let f : Fin C.size → Fin C.size := fun e => C.flip (C.rot (C.rot (crossEnd e)))
  have hf : ∀ e, C.next (C.next (C.rot e)) = C.rot (f e) := fun e => next_next_rot e
  have hpred : ∀ x e, C.SameRegion x e → C.SameRegion x (C.flip (C.rot (C.rot e))) :=
      fun x e h => by
    have h₁ := (Perm.SameCycle.refl C.next (C.flip (C.rot (C.rot e)))).apply_right
    rw [next_flip_rot_rot] at h₁
    exact h.trans h₁.symm
  by_contra hne
  have h₁ : C.SameRegion y (f e) := hpred y _ (hX e he)
  have hg : C.SameRegion x (f (f e)) := hpred x _ (hY _ h₁)
  have h₃ : C.SameRegion y (f (f (f e))) := hpred y _ (hX _ hg)
  let p₁ := f e
  let p₂ := f (f (f e))
  have hne' : p₁ ≠ p₂ := fun h => hne <| by
    have hh : C.next (C.next (C.rot (f (f e)))) = C.next (C.next (C.rot e)) := by
      rw [hf, hf]
      exact (congrArg C.rot h).symm
    rw [hf e, hf (f e)]
    exact C.next.injective (C.next.injective hh)
  have hG₁ : C.SameRegion (C.rot e) (C.flip p₁) := by
    have : C.flip p₁ = C.next (C.rot e) := by
      simp [p₁, f, crossEnd, next_apply, C.rot_rot_rot, C.flip_flip]
    rw [this]
    exact (Perm.SameCycle.refl _ _).apply_right
  have hG₂ : C.SameRegion (C.rot e) (C.flip p₂) := by
    have : C.flip p₂ = C.next (C.rot (f (f e))) := by
      simp [p₂, f, crossEnd, next_apply, C.rot_rot_rot, C.flip_flip]
    rw [this, ← hf (f e), ← hf e]
    exact (Perm.SameCycle.refl _ _).apply_right.apply_right.apply_right.apply_right.apply_right
  have hnotY : ∀ p, C.SameRegion (C.rot e) p → ¬ C.SameRegion y p := fun p hp hyp =>
    hone e (Or.inl he) (Or.inr (hyp.trans hp.symm))
  let Z : Finset (Fin C.size) := {p₁, C.flip p₁, p₂, C.flip p₂}
  let z : Fin C.size → ZMod 2 := fun p => if p ∈ Z then 1 else 0
  have hd₁ : p₁ ≠ C.flip p₁ := (C.flip_ne _).symm
  have hd₂ : p₁ ≠ C.flip p₂ := fun h => hnotY _ hG₂ (h ▸ h₁)
  have hd₃ : p₂ ≠ C.flip p₁ := fun h => hnotY _ hG₁ (h ▸ h₃)
  have hd₄ : p₂ ≠ C.flip p₂ := (C.flip_ne _).symm
  have hd₅ : C.flip p₁ ≠ C.flip p₂ := fun h => hne' (C.flip.injective h)
  obtain ⟨p, hrot, hflip⟩ := hC.exists_cellPotential (z := z) (fun q => by
    rw [CharTwo.neg_eq]
    refine if_congr ?_ rfl rfl
    simp only [Z, Finset.mem_insert, Finset.mem_singleton]
    have h : ∀ r, C.flip q = r ↔ q = C.flip r := fun r =>
      ⟨fun h => by rw [← h, C.flip_flip], fun h => by rw [h, C.flip_flip]⟩
    simp only [h, C.flip_flip]
    tauto) (fun q => by
    simp only [z, Finset.sum_boole, Finset.filter_filter]
    have hset : ({r | C.SameRegion q r ∧ r ∈ Z} : Finset (Fin C.size)) =
        {r ∈ Z | C.SameRegion q r} := by ext r; simp [and_comm]
    rw [hset, Finset.natCast_card_filter]
    simp only [Z]
    rw [Finset.sum_insert (by simp [hd₁, hne', hd₂]),
      Finset.sum_insert (by simp [hd₃.symm, hd₅]), Finset.sum_insert (by simp [hd₄]),
      Finset.sum_singleton]
    have e₁ : C.SameRegion q p₁ ↔ C.SameRegion q p₂ :=
      ⟨fun h => h.trans (h₁.symm.trans h₃), fun h => h.trans (h₃.symm.trans h₁)⟩
    have e₂ : C.SameRegion q (C.flip p₁) ↔ C.SameRegion q (C.flip p₂) :=
      ⟨fun h => h.trans (hG₁.symm.trans hG₂), fun h => h.trans (hG₂.symm.trans hG₁)⟩
    simp only [e₁, e₂]
    generalize (if C.SameRegion q p₂ then (1 : ZMod 2) else 0) = s
    generalize (if C.SameRegion q (C.flip p₂) then (1 : ZMod 2) else 0) = t
    rw [show s + (t + (s + t)) = (s + s) + (t + t) by abel, CharTwo.add_self_eq_zero,
      CharTwo.add_self_eq_zero, add_zero])
  -- the potential is constant on the first end and so on the other
  have hxZ : ∀ c, C.SameRegion x c → c ∉ Z ∧ C.rot c ∉ Z := fun c hc => by
    have hy := fun p => ne_of_ends hone hxy hX hc (p := p)
    simp only [Z, Finset.mem_insert, Finset.mem_singleton, not_or]
    obtain ⟨a₁, a₂, a₃, a₄⟩ := hy p₁ h₁
    obtain ⟨b₁, b₂, b₃, b₄⟩ := hy p₂ h₃
    exact ⟨⟨a₁, a₂, b₁, b₂⟩, a₃, a₄, b₃, b₄⟩
  have hconst : ∀ c, C.SameRegion x c → p c = p x := fun c hc => by
    obtain ⟨n, rfl⟩ := SameRegion.exists_iterate hc
    clear hc
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', next_apply, hrot, hflip,
        show z (C.next^[n] x) = 0 from if_neg (hxZ _ (sameRegion_iterate_next n x)).1,
        add_zero, ih]
  have hY' : ∀ c, C.SameRegion y c → p c = p x := fun c hc => by
    have hc' := hY c hc
    conv_lhs => rw [← crossEnd_crossEnd c]
    rw [crossEnd, hrot, hrot, hflip, show z (C.rot (crossEnd c)) = 0 from
      if_neg (hxZ _ hc').2, add_zero, hrot, hconst _ hc']
  have hn : C.SameRegion y (C.next p₁) := h₁.apply_right
  have hlast : p (C.next p₁) = p p₁ + 1 := by
    rw [next_apply, hrot, hflip, show z p₁ = 1 from if_pos (by simp [Z])]
  rw [hY' _ hn, hY' _ h₁] at hlast
  exact one_ne_zero (add_left_cancel (hlast.symm.trans (add_zero _).symm))

/-- **Two lake ends make a prism on a sphere**: every tail of the cell has exactly one dart in an
end, and the third edge at a tail of an end leads to a tail of the other. -/
theorem exists_isPrism_of_ends (hC : C.IsSpherical) {d a b : Fin C.size}
    (ha : a ∈ cellDarts d) (hb : b ∈ cellDarts d) (hka : C.kind a = .lake)
    (hkb : C.kind b = .lake) (hab : ¬ C.SameRegion a b)
    (hcov : ∀ x ∈ cellDarts d, ∃ e, AtTail x e ∧ (C.SameRegion a e ∨ C.SameRegion b e))
    (hone : ∀ e, C.SameRegion a e ∨ C.SameRegion b e →
      ¬ (C.SameRegion a (C.rot e) ∨ C.SameRegion b (C.rot e)))
    (hA : ∀ e, C.SameRegion a e → C.SameRegion b (crossEnd e))
    (hB : ∀ e, C.SameRegion b e → C.SameRegion a (crossEnd e)) :
    ∃ V, IsPrism d V ∧ C.rot a ∈ V := by
  let IsEnd : Fin C.size → Prop := fun e => C.SameRegion a e ∨ C.SameRegion b e
  have hcross : ∀ e, IsEnd e → IsEnd (crossEnd e) := fun e he =>
    he.elim (fun h => Or.inr (hA e h)) fun h => Or.inl (hB e h)
  have hpred : ∀ x e, C.SameRegion x e → C.SameRegion x (C.flip (C.rot (C.rot e))) :=
      fun x e h => by
    have h₁ := (Perm.SameCycle.refl C.next (C.flip (C.rot (C.rot e)))).apply_right
    rw [next_flip_rot_rot] at h₁
    exact h.trans h₁.symm
  have hkend : ∀ e, IsEnd e → C.kind e = .lake := fun e he => he.elim
    (fun h => (C.kind_eq_of_sameRegion h).trans hka) fun h => (C.kind_eq_of_sameRegion h).trans hkb
  have hcell : ∀ e, IsEnd e → e ∈ cellDarts d := fun e he => mem_cellDarts.2 (he.elim
    (fun h => Setoid.trans' _ (mem_cellDarts.1 ha) (cellSetoid_of_sameRegion h))
    fun h => Setoid.trans' _ (mem_cellDarts.1 hb) (cellSetoid_of_sameRegion h))
  have hrotcell : ∀ x ∈ cellDarts d, C.rot x ∈ cellDarts d := fun x hx =>
    mem_cellDarts.2 (Setoid.trans' _ (mem_cellDarts.1 hx)
      (StateCircles.circleSetoid_left C.rot C.flip x))
  refine ⟨({e | IsEnd e} : Finset (Fin C.size)).image C.rot, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    Finset.mem_image_of_mem _
      (Finset.mem_filter.2 ⟨Finset.mem_univ a, Or.inl (Perm.SameCycle.refl _ _)⟩)⟩
  · ext x
    simp only [productDarts, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ((⟨e, he, rfl⟩ | ⟨_, ⟨e, he, rfl⟩, rfl⟩) | ⟨_, ⟨e, he, rfl⟩, rfl⟩)
      · exact hrotcell _ (hcell e he)
      · exact hrotcell _ (hrotcell _ (hcell e he))
      · rw [C.rot_rot_rot]
        exact hcell e he
    · intro hx
      obtain ⟨e, hxe, he⟩ := hcov x hx
      rcases hxe with rfl | rfl | rfl
      · exact Or.inr ⟨_, ⟨_, he, rfl⟩, C.rot_rot_rot _⟩
      · exact Or.inl (Or.inr ⟨_, ⟨_, he, rfl⟩, C.rot_rot_rot x⟩)
      · exact Or.inl (Or.inl ⟨_, he, C.rot_rot_rot x⟩)
  all_goals
    intro v hv
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    obtain ⟨e, he, rfl⟩ := hv
  · exact ⟨crossEnd e, hcross e he, (flip_rot_eq e).symm⟩
  · -- four edges
    exact he.elim (next_four_rot_of_ends hC hone hab hA hB) fun h =>
      next_four_rot_of_ends hC (fun x h h' => hone x h.symm h'.symm) (fun h' => hab h'.symm) hB hA h
  · -- opposite verticals rise from different ends
    intro heq
    rw [next_next_rot] at heq
    have hf := C.rot.injective heq
    rcases he with he | he
    · exact hab (he.trans (hf ▸ hpred b _ (hA e he)).symm)
    · exact hab ((hf ▸ hpred a _ (hB e he)).trans he.symm)
  · exact ⟨C.flip (C.rot (C.rot (crossEnd e))),
      (hcross e he).imp (hpred a _) (hpred b _), (next_next_rot e).symm⟩
  · rintro ⟨x, hx, hxe⟩
    refine hone _ (hcross e he) ?_
    rw [next_apply, flip_rot_eq e] at hxe
    rw [← C.rot.injective hxe]
    exact hx
  · rw [next_apply, flip_rot_eq e, kind_flip_rot_rot]
    exact hkend _ (hcross e he)

/-- A cell with two lake ends is a prism. -/
theorem isPrismCell_of_ends (hC : C.IsSpherical) {d a b : Fin C.size}
    (ha : a ∈ cellDarts d) (hb : b ∈ cellDarts d) (hka : C.kind a = .lake)
    (hkb : C.kind b = .lake) (hab : ¬ C.SameRegion a b)
    (hcov : ∀ x ∈ cellDarts d, ∃ e, AtTail x e ∧ (C.SameRegion a e ∨ C.SameRegion b e))
    (hone : ∀ e, C.SameRegion a e ∨ C.SameRegion b e →
      ¬ (C.SameRegion a (C.rot e) ∨ C.SameRegion b (C.rot e)))
    (hA : ∀ e, C.SameRegion a e → C.SameRegion b (crossEnd e))
    (hB : ∀ e, C.SameRegion b e → C.SameRegion a (crossEnd e)) : IsPrismCell d :=
  let ⟨V, hV, _⟩ := exists_isPrism_of_ends hC ha hb hka hkb hab hcov hone hA hB
  ⟨V, hV⟩

namespace IsPrism

variable {d : Fin C.size} {V : Finset (Fin C.size)} (h : IsPrism d V)
include h

/-- The next dart at the tail of a vertical is none. -/
theorem rot_notMem {v : Fin C.size} (hv : v ∈ V) : C.rot v ∉ V := fun hr => by
  refine h.next_not_mem _ (h.flip_mem v hv) ?_
  rwa [next_apply, C.flip_flip]

/-- The dart before a vertical at its tail is none. -/
theorem rot_rot_notMem {v : Fin C.size} (hv : v ∈ V) : C.rot (C.rot v) ∉ V := fun hr => by
  have := h.rot_notMem hr
  rw [C.rot_rot_rot] at this
  exact this hv

/-- Before a vertical at its tail is a dart of an end, a lake. -/
theorem kind_end_dart {e : Fin C.size} (he : C.rot e ∈ V) : C.kind e = .lake := by
  have := h.kind_end _ (h.flip_mem _ he)
  rwa [next_apply, C.flip_flip, ← kind_rot, C.rot_rot_rot] at this

/-- The dart before an end dart along its rim is an end dart. -/
theorem rot_pred_mem {e : Fin C.size} (he : C.rot e ∈ V) :
    C.rot (C.flip (C.rot (C.rot e))) ∈ V := by
  have := h.next_next_mem _ (h.flip_mem _ he)
  simpa [next_apply, C.flip_flip] using this

/-- The region of an end dart consists of end darts. -/
theorem rot_mem_of_sameRegion {e b : Fin C.size} (he : C.rot e ∈ V) (hb : C.SameRegion e b) :
    C.rot b ∈ V := by
  obtain ⟨n, hn⟩ := SameRegion.exists_iterate hb.symm
  clear hb
  induction n generalizing b with
  | zero => exact (show b = e from hn) ▸ he
  | succ n ih =>
    have := h.rot_pred_mem (ih (b := C.next b) (by rwa [← Function.iterate_succ_apply]))
    rwa [next_apply, C.rot_rot_rot, C.flip_flip] at this

/-- Above an end dart there is one. -/
theorem rot_crossEnd_mem {e : Fin C.size} (he : C.rot e ∈ V) : C.rot (crossEnd e) ∈ V := by
  rw [← flip_rot_eq]
  exact h.flip_mem _ he

/-- Every tail of a prism has a dart in an end. -/
theorem exists_end_atTail {x : Fin C.size} (hx : x ∈ cellDarts d) :
    ∃ e, AtTail x e ∧ C.rot e ∈ V := by
  rw [← h.darts] at hx
  simp only [productDarts, Finset.mem_union, Finset.mem_image] at hx
  rcases hx with (hx | ⟨v, hv, rfl⟩) | ⟨v, hv, rfl⟩
  · exact ⟨_, Or.inr (Or.inr rfl), by rwa [C.rot_rot_rot]⟩
  · exact ⟨_, Or.inr (Or.inl rfl), by rwa [C.rot_rot_rot]⟩
  · exact ⟨_, Or.inl rfl, by rwa [C.rot_rot_rot]⟩

/-- The end darts are in the cell. -/
theorem mem_cellDarts_of_rot_mem {e : Fin C.size} (he : C.rot e ∈ V) : e ∈ cellDarts d := by
  rw [← h.darts]
  simp only [productDarts, Finset.mem_union, Finset.mem_image]
  exact Or.inr ⟨_, he, C.rot_rot_rot e⟩

/-- Above neighbouring darts of an end are darts of one region. -/
private theorem sameRegion_crossEnd_next {e : Fin C.size} (he : C.rot e ∈ V) :
    C.SameRegion (crossEnd e) (crossEnd (C.next e)) := by
  have he' : C.rot (C.next e) ∈ V := h.rot_mem_of_sameRegion he (sameRegion_iterate_next 1 e)
  have hf : C.flip (C.rot (C.rot (C.next e))) = e := by
    rw [next_apply, C.rot_rot_rot, C.flip_flip]
  have hrim := h.rim _ (h.flip_mem _ he')
  rw [flip_rot_eq] at hrim
  simp only [next_next_rot, crossEnd_crossEnd, hf] at hrim
  have h₁ := (Perm.SameCycle.refl C.next (C.flip (C.rot (C.rot (crossEnd e))))).apply_right
  rw [next_flip_rot_rot] at h₁
  rw [C.rot.injective hrim] at h₁
  exact h₁.symm

/-- **A prism has two lakes as its ends.** -/
theorem exists_ends (hC : C.IsSpherical) :
    ∃ a b, a ∈ cellDarts d ∧ b ∈ cellDarts d ∧ C.kind a = .lake ∧ C.kind b = .lake ∧
      ¬ C.SameRegion a b ∧ (∀ e, C.rot e ∈ V ↔ C.SameRegion a e ∨ C.SameRegion b e) ∧
      (∀ e, C.SameRegion a e → C.SameRegion b (crossEnd e)) ∧
      ∀ e, C.SameRegion b e → C.SameRegion a (crossEnd e) := by
  obtain ⟨a, -, ha⟩ := h.exists_end_atTail (mem_cellDarts.2 (Setoid.refl' C.cellSetoid d))
  have hflipV : ∀ x, C.flip x ∈ V ↔ x ∈ V :=
    fun x => ⟨fun hx => C.flip_flip x ▸ h.flip_mem _ hx, h.flip_mem x⟩
  -- the verticals cross each rim evenly
  obtain ⟨p, hrot, hflip⟩ := hC.exists_cellPotential
    (z := fun x => if x ∈ V then (1 : ZMod 2) else 0)
    (fun x => by rw [CharTwo.neg_eq]; exact if_congr (hflipV x) rfl rfl) (fun x => by
      rw [Finset.sum_boole, Finset.filter_filter, Finset.natCast_card_filter, Finset.sum_ite,
        Finset.sum_const_zero, add_zero]
      refine Finset.sum_involution (fun y _ => C.next (C.next y))
        (fun y _ => CharTwo.add_self_eq_zero _) (fun y hy _ heq => ?_) (fun y hy => ?_)
        fun y hy => h.rim y (Finset.mem_filter.1 hy).2.2
      · exact h.next_next_ne y (Finset.mem_filter.1 hy).2.2 heq
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact ⟨hy.1.apply_right.apply_right, h.next_next_mem y hy.2⟩)
  have hconst : ∀ e b, C.rot e ∈ V → C.SameRegion e b → p b = p e := fun e b he hb => by
    obtain ⟨n, rfl⟩ := SameRegion.exists_iterate hb
    clear hb
    induction n with
    | zero => rfl
    | succ n ih =>
      have hx : C.next^[n] e ∉ V := fun hx => by
        refine h.rot_notMem hx (h.rot_mem_of_sameRegion he (sameRegion_iterate_next n e))
      rw [Function.iterate_succ_apply', next_apply, hrot, hflip, if_neg hx, add_zero, ih]
  have hcross : ∀ e, C.rot e ∈ V → p (crossEnd e) = p e + 1 := fun e he => by
    rw [crossEnd, hrot, hrot, hflip, if_pos he, hrot]
  have hne : ¬ C.SameRegion a (crossEnd a) := fun hab => by
    have := hcross a ha
    rw [hconst a _ ha hab] at this
    exact one_ne_zero (add_left_cancel (this.symm.trans (add_zero _).symm))
  have hpred : ∀ x e, C.SameRegion x e → C.SameRegion x (C.flip (C.rot (C.rot e))) :=
      fun x e hx => by
    have h₁ := (Perm.SameCycle.refl C.next (C.flip (C.rot (C.rot e)))).apply_right
    rw [next_flip_rot_rot] at h₁
    exact hx.trans h₁.symm
  -- above one region there is one region
  have hstep := fun e he => h.sameRegion_crossEnd_next (e := e) he
  have hmap : ∀ e b, C.rot e ∈ V → C.SameRegion e b → C.SameRegion (crossEnd e) (crossEnd b) := by
    intro e b he hb
    obtain ⟨n, rfl⟩ := SameRegion.exists_iterate hb
    clear hb
    induction n with
    | zero => exact Perm.SameCycle.refl _ _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (hstep _ (h.rot_mem_of_sameRegion he (sameRegion_iterate_next n e)))
  have hB : ∀ e, C.SameRegion (crossEnd a) e → C.SameRegion a (crossEnd e) := fun e he => by
    have := hmap _ e (h.rot_crossEnd_mem ha) he
    rwa [crossEnd_crossEnd] at this
  refine ⟨a, crossEnd a, h.mem_cellDarts_of_rot_mem ha,
    h.mem_cellDarts_of_rot_mem (h.rot_crossEnd_mem ha), h.kind_end_dart ha,
    h.kind_end_dart (h.rot_crossEnd_mem ha), hne, fun e => ⟨fun he => ?_, fun he => he.elim
      (h.rot_mem_of_sameRegion ha) (h.rot_mem_of_sameRegion (h.rot_crossEnd_mem ha))⟩,
    fun e he => hmap a e ha he, hB⟩
  -- the tails at the two ends are closed in the cell
  let S : Finset (Fin C.size) :=
    {x | ∃ y, AtTail x y ∧ C.rot y ∈ V ∧ (C.SameRegion a y ∨ C.SameRegion (crossEnd a) y)}
  have hclosed : cellDarts a ⊆ S := by
    refine cellDarts_subset_of_closed (fun x hx => ?_) (fun x hx => ?_)
      (Finset.mem_filter.2 ⟨Finset.mem_univ a, a, Or.inl rfl, ha, Or.inl (Perm.SameCycle.refl _ _)⟩)
      <;> obtain ⟨y, hxy, hy, hy'⟩ := (Finset.mem_filter.1 hx).2
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, y, atTail_rot.2 hxy, hy, hy'⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rcases hxy with rfl | rfl | rfl
      · refine ⟨C.next y, Or.inr (Or.inl rfl), h.rot_mem_of_sameRegion hy
          (sameRegion_iterate_next 1 y), hy'.imp ?_ ?_⟩ <;> exact fun h' => h'.apply_right
      · refine ⟨C.flip x, Or.inl rfl, ?_, hy'.imp ?_ ?_⟩
        · have := h.rot_pred_mem hy
          rwa [C.rot_rot_rot] at this
        all_goals
          intro h'
          have := hpred _ _ h'
          rwa [C.rot_rot_rot] at this
      · rw [C.rot_rot_rot] at hy
        refine ⟨crossEnd (C.rot (C.rot x)), Or.inr (Or.inr ?_),
          h.rot_crossEnd_mem (by rwa [C.rot_rot_rot]), ?_⟩
        · rw [crossEnd, C.rot_rot_rot]
        · exact hy'.elim (fun h' => Or.inr (hmap a _ ha h')) fun h' => Or.inl (hB _ h')
  have hde : e ∈ cellDarts a := by
    rw [← cellDarts_eq_of_mem (h.mem_cellDarts_of_rot_mem ha)]
    exact h.mem_cellDarts_of_rot_mem he
  obtain ⟨y, hey, hy, hy'⟩ := (Finset.mem_filter.1 (hclosed hde)).2
  rcases hey with rfl | rfl | rfl
  · exact hy'
  · exact absurd hy (h.rot_notMem he)
  · rw [C.rot_rot_rot] at hy
    refine absurd he ?_
    exact h.rot_notMem hy

end IsPrism

end NormalSurfaces.Knottedness.PatternedComplex
