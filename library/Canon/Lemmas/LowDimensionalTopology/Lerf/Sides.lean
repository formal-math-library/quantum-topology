/-
The sides of cuts away from a connected base.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.Cut
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Finset.Card

/-!
# Sides away from a base

Fix a set `L` whose points are joined by walks inside it.  A cut is a class of boundary points of
some set together with a side of it that misses `L`.  Cuts whose classes are apart have nested or
disjoint sides.  Only boundedly many sides contain a given point.  If the set and `L` are invariant
under right translation by a subgroup `H`, the translates of a side by `H` are equal or disjoint.

## Main results

* `LowDimensionalTopology.FarCut.exists_farCut`: a class that misses the base gives a cut.
* `LowDimensionalTopology.FarCut.subset_or_subset_or_disjoint`: cuts that are apart.
* `LowDimensionalTopology.FarCut.card_le_length`: sides through one point are few.
* `LowDimensionalTopology.FarCut.disjoint_translate`: translates of a side are disjoint.
-/

open scoped Classical

namespace LowDimensionalTopology

variable {K : Type*} [Group K]

/-- Any two points of `L` are joined by a walk inside `L`. -/
def Linked (S : Finset K) (L : Set K) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, ∃ l : List K, (∀ s ∈ l, s ∈ S) ∧ endPoint l a = b ∧
    ∀ i, endPoint (l.take i) a ∈ L

/-- No walk of length at most `r` joins a point of `C` to one of `C'`, in either direction. -/
def Apart (S : Finset K) (r : ℕ) (C C' : Set K) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C', ¬ Near S r x y ∧ ¬ Near S r y x

theorem Apart.symm {S : Finset K} {r : ℕ} {C C' : Set K} (h : Apart S r C C') :
    Apart S r C' C :=
  fun x hx y hy => (h y hy x hx).symm

theorem near_refl (S : Finset K) (r : ℕ) (a : K) : Near S r a a :=
  ⟨[], by simp, by simp, rfl⟩

theorem near_step {S : Finset K} {r : ℕ} (hr : 1 ≤ r) {s : K} (hs : s ∈ S) (a : K) :
    Near S r a (s * a) :=
  ⟨[s], by simp [hs], by simpa using hr, rfl⟩

/-- A cut far from the base: a class of boundary points and a side of it that misses `L`. -/
structure FarCut (S : Finset K) (ρ : ℕ) (L : Set K) where
  /-- The set whose boundary is cut. -/
  set : Set K
  /-- A point of the class. -/
  pt : K
  pt_mem : pt ∈ boundary S set
  /-- The side. -/
  side : Set K
  isSide : IsSide S set (component S ρ set pt) side
  disjoint_side : Disjoint L side

namespace FarCut

variable {S : Finset K} {ρ : ℕ} {L : Set K}

/-- The class of a cut. -/
def cls (c : FarCut S ρ L) : Set K := component S ρ c.set c.pt

theorem pt_mem_cls (c : FarCut S ρ L) : c.pt ∈ c.cls := self_mem_component _

theorem cls_subset_boundary (c : FarCut S ρ L) : c.cls ⊆ boundary S c.set :=
  component_subset_boundary c.pt_mem

/-- A class that misses the base gives a cut. -/
theorem exists_farCut (hS : IsSimplyConnectedWithin S ρ) (hSinv : ∀ s ∈ S, s⁻¹ ∈ S)
    (hL : Linked S L) {Ω : Set K} {a : K} (ha : a ∈ boundary S Ω)
    (hdisj : Disjoint L (component S ρ Ω a)) : ∃ c : FarCut S ρ L, c.set = Ω ∧ c.pt = a := by
  obtain ⟨A, hA⟩ := exists_isSide hS hSinv ha
  have hiff : ∀ x ∈ L, ∀ y ∈ L, x ∈ A ↔ y ∈ A := by
    intro x hx y hy
    obtain ⟨l, hl, rfl, hin⟩ := hL x hx y hy
    exact (hA.mem_iff_of_walk hl fun i hi => Set.disjoint_left.1 hdisj (hin i) hi).symm
  by_cases h : ∃ x ∈ L, x ∈ A
  · obtain ⟨x, hx, hxA⟩ := h
    exact ⟨⟨Ω, a, ha, Aᶜ, hA.compl,
      Set.disjoint_left.2 fun y hy hyA => hyA ((hiff x hx y hy).1 hxA)⟩, rfl, rfl⟩
  · push Not at h
    exact ⟨⟨Ω, a, ha, A, hA, Set.disjoint_left.2 h⟩, rfl, rfl⟩

variable {c c' : FarCut S ρ L}

/-- The class of a cut that is apart lies on one side. -/
theorem mem_side_iff (hap : Apart S ρ c.cls c'.cls) {x : K} (hx : x ∈ c'.cls) :
    x ∈ c.side ↔ c'.pt ∈ c.side := by
  have key : ∀ x y, Relation.EqvGen (NearBoundary S ρ c'.set) x y → x ∈ c'.cls →
      (x ∈ c.side ↔ y ∈ c.side) := by
    intro x y h
    induction h with
    | rel x y h =>
      intro hxc
      obtain ⟨l, hl, hlen, rfl⟩ := h.2.2
      exact (c.isSide.mem_iff_of_walk hl fun i hi =>
        (hap _ hi x hxc).2 (near_endPoint_take hl hlen x i)).symm
    | refl _ => exact fun _ => Iff.rfl
    | symm x y h ih => exact fun hy => (ih (hy.trans _ _ _ (h.symm _ _))).symm
    | trans x y z h h' ih ih' => exact fun hx => (ih hx).trans (ih' (hx.trans _ _ _ h))
  exact (key c'.pt x hx c'.pt_mem_cls).symm

/-- A step does not cross two cuts that are apart. -/
theorem not_crosses_both (hρ : 1 ≤ ρ) (hap : Apart S ρ c.cls c'.cls) {s g : K} (hs : s ∈ S)
    (h : Crosses c.set c.cls s g) : ¬ Crosses c'.set c'.cls s g := by
  rintro (⟨-, -, h'⟩ | ⟨-, -, h'⟩) <;> obtain ⟨-, -, h⟩ | ⟨-, -, h⟩ := h
  · exact (hap _ h _ h').1 (near_refl _ _ _)
  · exact (hap _ h _ h').2 (near_step hρ hs _)
  · exact (hap _ h _ h').1 (near_step hρ hs _)
  · exact (hap _ h _ h').1 (near_refl _ _ _)

/-- Along a walk out of `T` some step crosses out of it. -/
theorem exists_step_leaving {T : Set K} {x y : K} (hx : x ∈ T) (hy : y ∉ T) {l : List K}
    (hl : ∀ s ∈ l, s ∈ S) (hend : endPoint l x = y) :
    ∃ s ∈ S, ∃ g, g ∈ T ∧ s * g ∉ T := by
  induction l generalizing x with
  | nil => exact absurd (hend ▸ hx) hy
  | cons s l ih =>
    by_cases h : s * x ∈ T
    · exact ih h (fun t ht => hl t (by simp [ht])) hend
    · exact ⟨s, hl s (by simp), x, hx, h⟩

variable (hgen : ∀ g : K, ∃ l : List K, (∀ s ∈ l, s ∈ S) ∧ endPoint l 1 = g)
include hgen

/-- Any two points are joined by a walk. -/
theorem exists_walk (x y : K) : ∃ l : List K, (∀ s ∈ l, s ∈ S) ∧ endPoint l x = y := by
  obtain ⟨l, hl, he⟩ := hgen (y * x⁻¹)
  exact ⟨l, hl, by rw [← one_mul x, endPoint_mul_right, he, inv_mul_cancel_right]⟩

variable (hne : L.Nonempty) (hρ : 1 ≤ ρ)
include hne hρ

/-- Of two cuts that are apart, one has its class outside the side of the other. -/
theorem pt_notMem_or (hap : Apart S ρ c.cls c'.cls) : c.pt ∉ c'.side ∨ c'.pt ∉ c.side := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx⟩ := hne
  obtain ⟨l, hl, he⟩ := exists_walk hgen x c.pt
  obtain ⟨s, hs, g, hg, hg'⟩ := exists_step_leaving (T := (c.side ∪ c'.side)ᶜ) (x := x)
    (y := c.pt) (fun h => h.elim (Set.disjoint_left.1 c.disjoint_side hx)
      (Set.disjoint_left.1 c'.disjoint_side hx)) (fun h => h (Or.inr hcon.1)) hl he
  simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hg hg'
  replace hg' : s * g ∈ c.side ∨ s * g ∈ c'.side := or_iff_not_and_not.2 hg'
  rcases hg' with h | h
  · have hcr : Crosses c.set c.cls s g := (c.isSide s hs g).1 (iff_of_false hg.1 (not_not.2 h))
    have hsame := c'.isSide.mem_iff hs (not_crosses_both hρ hap hs hcr)
    rcases hcr with ⟨-, -, hg1⟩ | ⟨-, -, hg1⟩
    · exact hg.2 ((mem_side_iff hap.symm hg1).2 hcon.1)
    · exact hg.2 (hsame.1 ((mem_side_iff hap.symm hg1).2 hcon.1))
  · have hcr : Crosses c'.set c'.cls s g := (c'.isSide s hs g).1 (iff_of_false hg.2 (not_not.2 h))
    have hsame := c.isSide.mem_iff hs (not_crosses_both hρ hap.symm hs hcr)
    rcases hcr with ⟨-, -, hg1⟩ | ⟨-, -, hg1⟩
    · exact hg.1 ((mem_side_iff hap hg1).2 hcon.2)
    · exact hg.1 (hsame.1 ((mem_side_iff hap hg1).2 hcon.2))

/-- A cut with its class inside a side has its own side inside. -/
theorem side_subset (hap : Apart S ρ c.cls c'.cls) (h : c'.pt ∈ c.side) : c'.side ⊆ c.side := by
  have hc : c.pt ∉ c'.side := (pt_notMem_or hgen hne hρ hap).resolve_right (not_not.2 h)
  intro x hx
  by_contra hxc
  obtain ⟨y, hy⟩ := hne
  obtain ⟨l, hl, he⟩ := exists_walk hgen x y
  obtain ⟨s, hs, g, ⟨hg, hgc⟩, hg'⟩ := exists_step_leaving (T := c'.side \ c.side) ⟨hx, hxc⟩
    (fun h' => Set.disjoint_left.1 c'.disjoint_side hy h'.1) hl he
  by_cases hin : s * g ∈ c'.side
  · have hsg : s * g ∈ c.side := by_contra fun h' => hg' ⟨hin, h'⟩
    rcases (c.isSide s hs g).1 (iff_of_false hgc (not_not.2 hsg)) with ⟨-, -, h1⟩ | ⟨-, -, h1⟩
    · exact hc ((mem_side_iff hap.symm h1).1 hg)
    · exact hc ((mem_side_iff hap.symm h1).1 hin)
  · have hcr : Crosses c'.set c'.cls s g := (c'.isSide s hs g).1 (iff_of_true hg hin)
    have hsame := c.isSide.mem_iff hs (not_crosses_both hρ hap.symm hs hcr)
    rcases hcr with ⟨-, -, h1⟩ | ⟨-, -, h1⟩
    · exact hgc ((mem_side_iff hap h1).2 h)
    · exact hgc (hsame.1 ((mem_side_iff hap h1).2 h))

/-- **Cuts that are apart have nested or disjoint sides.** -/
theorem subset_or_subset_or_disjoint (hap : Apart S ρ c.cls c'.cls) :
    (c'.pt ∈ c.side ∧ c'.side ⊆ c.side) ∨ (c.pt ∈ c'.side ∧ c.side ⊆ c'.side) ∨
      Disjoint c.side c'.side := by
  by_cases h1 : c'.pt ∈ c.side
  · exact Or.inl ⟨h1, side_subset hgen hne hρ hap h1⟩
  by_cases h2 : c.pt ∈ c'.side
  · exact Or.inr (Or.inl ⟨h2, side_subset hgen hne hρ hap.symm h2⟩)
  refine Or.inr (Or.inr (Set.disjoint_left.2 fun x hx hx' => ?_))
  obtain ⟨y, hy⟩ := hne
  obtain ⟨l, hl, he⟩ := exists_walk hgen x y
  obtain ⟨s, hs, g, ⟨hg, hgc⟩, hg'⟩ := exists_step_leaving (T := c.side ∩ c'.side) ⟨hx, hx'⟩
    (fun h' => Set.disjoint_left.1 c.disjoint_side hy h'.1) hl he
  by_cases hin : s * g ∈ c.side
  · have hcr : Crosses c'.set c'.cls s g :=
      (c'.isSide s hs g).1 (iff_of_true hgc fun h' => hg' ⟨hin, h'⟩)
    rcases hcr with ⟨-, -, h3⟩ | ⟨-, -, h3⟩
    · exact h1 ((mem_side_iff hap h3).1 hg)
    · exact h1 ((mem_side_iff hap h3).1 hin)
  · have hcr : Crosses c.set c.cls s g := (c.isSide s hs g).1 (iff_of_true hg hin)
    have hsame := c'.isSide.mem_iff hs (not_crosses_both hρ hap hs hcr)
    rcases hcr with ⟨-, -, h3⟩ | ⟨-, -, h3⟩
    · exact h2 ((mem_side_iff hap.symm h3).1 hgc)
    · exact h2 ((mem_side_iff hap.symm h3).1 (hsame.2 hgc))

omit hgen hne hρ in
/-- Sides through one point are no more than the vertices of a walk to it from the base. -/
theorem card_le_length {x y : K} (hx : x ∈ L) {l : List K} (hl : ∀ s ∈ l, s ∈ S)
    (he : endPoint l x = y) (F : Finset (FarCut S ρ L))
    (hap : ∀ c ∈ F, ∀ c' ∈ F, c ≠ c' → Apart S ρ c.cls c'.cls) (hmem : ∀ c ∈ F, y ∈ c.side) :
    F.card ≤ l.length + 1 := by
  have key : ∀ c : F, ∃ i ∈ Finset.range (l.length + 1),
      endPoint (l.take i) x ∈ c.1.cls := by
    intro c
    by_contra hcon
    push Not at hcon
    refine Set.disjoint_left.1 c.1.disjoint_side hx
      ((c.1.isSide.mem_iff_of_walk hl fun i => ?_).1 (he.symm ▸ hmem c.1 c.2))
    rcases le_total i l.length with h | h
    · exact hcon i (Finset.mem_range.2 (by omega))
    · rw [List.take_of_length_le h, ← List.take_length (l := l)]
      exact hcon _ (by simp)
  choose i hi hmemi using key
  have hinj : Function.Injective i := by
    intro a b hab
    by_contra hne'
    exact (hap a.1 a.2 b.1 b.2 (fun h => hne' (Subtype.ext h)) _ (hmemi a) _
      (hab ▸ hmemi b)).1 (near_refl _ _ _)
  simpa using Finset.card_le_card_of_injOn (s := F.attach) i (fun a _ => hi a) hinj.injOn

omit hgen hne hρ

/-- The translate of a cut by a symmetry of the base. -/
def translate (c : FarCut S ρ L) (h : K) (hL : (· * h) '' L = L) : FarCut S ρ L where
  set := (· * h) '' c.set
  pt := c.pt * h
  pt_mem := by
    rw [boundary_image_mul_right]
    exact ⟨_, c.pt_mem, rfl⟩
  side := (· * h) '' c.side
  isSide := by
    rw [component_image_mul_right]
    exact c.isSide.image_mul_right h
  disjoint_side := by
    have := Set.disjoint_image_of_injective (mul_left_injective h) c.disjoint_side
    rwa [hL] at this

theorem cls_translate (c : FarCut S ρ L) (h : K) (hL : (· * h) '' L = L) :
    (c.translate h hL).cls = (· * h) '' c.cls :=
  component_image_mul_right _ _ _

/-- The elements of `H` that carry the class to itself. -/
def stab (c : FarCut S ρ L) (H : Subgroup K) : Subgroup K where
  carrier := {h | h ∈ H ∧ (· * h) '' c.cls = c.cls}
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, by
    rw [show (fun x => x * (a * b)) = (fun x => x * b) ∘ fun x => x * a from
      funext fun x => (mul_assoc x a b).symm, Set.image_comp, ha.2, hb.2]⟩
  one_mem' := ⟨one_mem H, by simp⟩
  inv_mem' {a} ha := ⟨inv_mem ha.1, by
    conv_lhs => rw [← ha.2, Set.image_image]
    simp⟩

theorem stab_le (c : FarCut S ρ L) (H : Subgroup K) : c.stab H ≤ H := fun _ h => h.1

/-- Distinct classes of one set are apart. -/
theorem apart_of_notMem {Ω : Set K} {a b : K} (ha : a ∈ boundary S Ω)
    (hb : b ∈ boundary S Ω) (hab : b ∉ component S ρ Ω a) :
    Apart S ρ (component S ρ Ω a) (component S ρ Ω b) := by
  intro x hx y hy
  have hxy : y ∉ component S ρ Ω a := fun h => hab (h.trans _ _ _ (hy.symm _ _))
  exact ⟨fun h => hxy (mem_component_of_near hx (component_subset_boundary ha hx)
      (component_subset_boundary hb hy) h),
    fun h => hxy (hx.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
      ⟨component_subset_boundary hb hy, component_subset_boundary ha hx, h⟩)))⟩

include hgen hne hρ

/-- Symmetries of the set that move the class move the side off itself. -/
theorem disjoint_translate (c : FarCut S ρ L) {H : Subgroup K}
    (hΩ : ∀ h ∈ H, (· * h) '' c.set = c.set) (hL : ∀ h ∈ H, (· * h) '' L = L) {h : K}
    (hh : h ∈ H) (hhs : h ∉ c.stab H) : Disjoint c.side ((· * h) '' c.side) := by
  have hapart : ∀ g ∈ H, g ∉ c.stab H → ∀ hg : (· * g) '' L = L,
      Apart S ρ c.cls (c.translate g hg).cls := by
    intro g hg hgs hgL
    have hmem : c.pt * g ∈ boundary S c.set := by
      have := (c.translate g hgL).pt_mem
      rwa [show (c.translate g hgL).set = c.set from hΩ g hg] at this
    rw [cls_translate]
    have hcls : (· * g) '' c.cls = component S ρ c.set (c.pt * g) := by
      rw [cls, ← component_image_mul_right, hΩ g hg]
    rw [hcls]
    refine apart_of_notMem c.pt_mem hmem fun hin => hgs ⟨hg, ?_⟩
    rw [hcls, component_eq_of_mem hin, cls]
  -- a side that contains its translate gives arbitrarily many sides through one point
  have hnest : ∀ g ∈ H, g ∉ c.stab H → c.pt * g ∉ c.side := by
    intro g hg hgs hin
    have hsub : (· * g) '' c.side ⊆ c.side :=
      side_subset hgen hne hρ (c' := c.translate g (hL g hg)) (hapart g hg hgs (hL g hg)) hin
    have hpow : ∀ n, c.pt * g ^ (n + 1) ∈ c.side := by
      intro n
      induction n with
      | zero => simpa using hin
      | succ n ih =>
        rw [pow_succ, ← mul_assoc]
        exact hsub ⟨_, ih, rfl⟩
    have hnot : ∀ n : ℕ, g ^ (n + 1) ∉ c.stab H := by
      intro n hn
      have h1 : c.pt * g ^ (n + 1) ∈ c.cls := hn.2 ▸ ⟨_, c.pt_mem_cls, rfl⟩
      rcases n with _ | n
      · exact hgs (by simpa using hn)
      · have h2 : c.pt * g ^ (n + 1) * g ∈ (c.translate g (hL g hg)).side :=
          ⟨_, hpow n, rfl⟩
        rw [mul_assoc, ← pow_succ] at h2
        have h3 := (mem_side_iff (c := c.translate g (hL g hg)) (c' := c)
          (hapart g hg hgs (hL g hg)).symm h1).1 h2
        exact (pt_notMem_or hgen hne hρ (hapart g hg hgs (hL g hg))).resolve_right
          (not_not.2 hin) h3
    obtain ⟨x, hx⟩ := hne
    obtain ⟨l, hl, he⟩ := exists_walk hgen x (c.pt * g)
    set N := l.length + 2
    -- the translates of the cut by `g⁻ʲ` all contain `c.pt * g`
    let cuts : ℕ → FarCut S ρ L := fun j =>
      c.translate (g⁻¹ ^ j) (hL _ (pow_mem (inv_mem hg) j))
    have hap : ∀ i j, i < j → Apart S ρ (cuts i).cls (cuts j).cls := by
      intro i j hij
      obtain ⟨d, rfl⟩ : ∃ d, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
      have hgd : g⁻¹ ^ (d + 1) ∉ c.stab H := by
        rw [inv_pow]
        exact fun h' => hnot d (by simpa using inv_mem h')
      have hA := hapart _ (pow_mem (inv_mem hg) _) hgd (hL _ (pow_mem (inv_mem hg) _))
      simp only [cuts, cls_translate]
      rw [cls_translate] at hA
      intro a ha b hb
      obtain ⟨a, ha', rfl⟩ := ha
      obtain ⟨b, hb', rfl⟩ := hb
      have hb'' : b * g⁻¹ ^ (d + 1) ∈ (· * g⁻¹ ^ (d + 1)) '' c.cls := ⟨b, hb', rfl⟩
      have := hA a ha' _ hb''
      simp only [pow_add g⁻¹ i (d + 1), (Commute.pow_pow_self g⁻¹ i (d + 1)).eq, ← mul_assoc]
      constructor <;> rintro ⟨m, hm, hlen, hend⟩ <;> rw [endPoint_mul_right] at hend
      · exact this.1 ⟨m, hm, hlen, mul_right_cancel hend⟩
      · exact this.2 ⟨m, hm, hlen, mul_right_cancel hend⟩
    have hinj : Set.InjOn cuts ↑(Finset.range N) := by
      intro i _ j _ hij
      by_contra hne'
      rcases lt_or_gt_of_ne hne' with h | h
      all_goals
        have := hap _ _ h
        rw [hij] at this
        exact (this _ (cuts _).pt_mem_cls _ (cuts _).pt_mem_cls).1 (near_refl _ _ _)
    have := card_le_length hx hl he ((Finset.range N).image cuts)
      (by
        intro a ha b hb hab
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hb
        rcases lt_trichotomy i j with h | h | h
        · exact hap i j h
        · exact absurd (congrArg cuts h) hab
        · exact (hap j i h).symm)
      (by
        intro a ha
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
        refine ⟨c.pt * g ^ (j + 1), hpow j, ?_⟩
        simp only [mul_assoc, pow_succ', inv_pow, mul_inv_cancel, mul_one])
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at this
    omega
  have hh' : h⁻¹ ∉ c.stab H := fun h' => hhs (by simpa using inv_mem h')
  rcases subset_or_subset_or_disjoint hgen hne hρ (hapart h hh hhs (hL h hh)) with
    ⟨h1, -⟩ | ⟨h1, -⟩ | h1
  · exact absurd h1 (hnest h hh hhs)
  · obtain ⟨x, hx, hxe⟩ := h1
    have hx' : x = c.pt * h⁻¹ := eq_mul_inv_of_mul_eq hxe
    exact absurd (hx' ▸ hx) (hnest _ (inv_mem hh) hh')
  · exact h1

end FarCut

end LowDimensionalTopology
