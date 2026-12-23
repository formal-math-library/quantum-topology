/-
Systems of disjoint simple closed curves with the same points, and closed curves made of arcs.
-/
import Canon.Lemmas.Skein.Homotopy.TraceLoopValue
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.Topology.AnnulusCore
import Canon.Lemmas.Topology.FinitePieces
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Simple closed curves determined by their points

An injective map of the circle into a Hausdorff space is determined by its image up to a
homeomorphism of the circle, hence up to free homotopy and reversal.  Consequently two finite
systems of pairwise disjoint simple closed curves with the same union correspond curve by curve,
up to free homotopy and reversal, and a class function of the fundamental group that is invariant
under inversion has the same product of values on both.

The second part builds simple closed curves out of arcs: a closed path made of two or of four
injective paths that meet only at their common end points is a simple closed curve.  The arcs come
in the arrangement met at a crossing of a link: two *outer* arcs, which meet a set `B` at most in
their end points, and two *inner* arcs inside `B` (`Path.IsArcQuad`).  The final statements
compute the product of a class function over a system of simple closed curves which consists of a
given system together with one closed curve made of the four arcs, or with two closed curves made
of an outer and an inner arc each.

## Main definitions and results

* `Circle.homotopic_or_homotopic_inv_of_range_eq`: injective closed curves with the same image
  are freely homotopic up to reversal.
* `FundamentalGroup.exists_equiv_homotopic_of_iUnion_range_eq`,
  `FundamentalGroup.prod_eq_of_iUnion_range_eq`: two systems of disjoint simple closed curves with
  the same union.
* `Path.IsSimpleClosed`: a closed path that is injective apart from its two ends.
* `Path.injective_trans`, `Path.isSimpleClosed_trans`: concatenations of arcs.
* `Path.IsArcQuad`: two outer and two inner arcs.
* `FundamentalGroup.prod_eq_of_isArcQuad_cycle`, `FundamentalGroup.prod_eq_of_isArcQuad_pair`:
  the product of a class function over a system of curves with one, respectively two, closed
  curves made of the arcs.
-/

open Set Function unitInterval

variable {X : Type*} [TopologicalSpace X]

/-- **Simple closed curves with the same image.**  Two injective continuous maps of the circle
into a Hausdorff space with the same image are homotopic, possibly after reversing one of them:
they differ by a homeomorphism of the circle, which has degree `1` or `-1`. -/
theorem Circle.homotopic_or_homotopic_inv_of_range_eq [T2Space X] {c c' : C(Circle, X)}
    (hc : Injective c) (hc' : Injective c') (h : range c = range c') :
    c.Homotopic c' ∨ c.Homotopic (c'.comp Circle.invMap) := by
  have hemb : Topology.IsEmbedding c' := (c'.continuous.isClosedEmbedding hc').isEmbedding
  let e := hemb.toHomeomorph
  have hmem : ∀ z, c z ∈ range c' := fun z => h ▸ mem_range_self z
  let u : C(Circle, Circle) :=
    ⟨fun z => e.symm ⟨c z, hmem z⟩, e.symm.continuous.comp (c.continuous.subtype_mk hmem)⟩
  have hu : ∀ z, c' (u z) = c z := fun z =>
    congrArg Subtype.val (e.apply_symm_apply ⟨c z, hmem z⟩)
  have huinj : Injective u := fun z w hzw => hc (by rw [← hu z, ← hu w, hzw])
  have hcu : c = c'.comp u := by
    ext1 z
    exact (hu z).symm
  rw [hcu]
  rcases Circle.degree_eq_one_or_neg_one_of_injective u huinj with hd | hd
  · left
    have h5 : u.Homotopic (ContinuousMap.id Circle) :=
      Circle.homotopic_of_degree_eq (by rw [hd, Circle.degree_id])
    have := ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl c') h5
    rwa [ContinuousMap.comp_id] at this
  · right
    have h5 : u.Homotopic Circle.invMap := by
      refine Circle.homotopic_of_degree_eq ?_
      have : Circle.invMap = ⟨fun z : Circle => z ^ (-1 : ℤ), continuous_zpow (-1)⟩ := by
        ext1 z
        simp
      rw [hd, this, Circle.degree_zpow]
    exact ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl c') h5

namespace FundamentalGroup

/-- Two finite systems of pairwise disjoint simple closed curves of a Hausdorff space with the
same union correspond under a bijection of the indices so that corresponding curves are
homotopic as maps of the circle, possibly after reversing one of them. -/
theorem exists_equiv_homotopic_of_iUnion_range_eq [T2Space X] {ι K : Type*} [Finite ι]
    [Finite K] {c : ι → C(Circle, X)} {D : K → C(Circle, X)} (hc : ∀ i, Injective (c i))
    (hcd : Pairwise (Disjoint on fun i => range (c i))) (hD : ∀ k, Injective (D k))
    (hDd : Pairwise (Disjoint on fun k => range (D k)))
    (h : ⋃ i, range (c i) = ⋃ k, range (D k)) :
    ∃ e : ι ≃ K, ∀ i, (c i).Homotopic (D (e i)) ∨
      (c i).Homotopic ((D (e i)).comp Circle.invMap) := by
  obtain ⟨e, he⟩ := FinitePieces.exists_equiv (C := fun i => range (c i))
    (D := fun k => range (D k)) (fun i => isConnected_range (c i).continuous)
    (fun i => (isCompact_range (c i).continuous).isClosed) hcd
    (fun k => isConnected_range (D k).continuous)
    (fun k => (isCompact_range (D k).continuous).isClosed) hDd h
  exact ⟨e, fun i => Circle.homotopic_or_homotopic_inv_of_range_eq (hc i) (hD (e i)) (he i)⟩

variable {x : X} {R : Type*} [CommMonoid R] {f : FundamentalGroup X x → R}

/-- **Products of a class function over two systems of curves with the same points.**  Let `f`
be a function on the fundamental group of a Hausdorff space that is constant on conjugacy classes
and invariant under inversion.  For two finite systems of pairwise disjoint simple closed curves
with the same union, the products of the values of `f` on elements representing the curves are
equal. -/
theorem prod_eq_of_iUnion_range_eq [T2Space X] (hconj : ∀ a g, f (a * g * a⁻¹) = f g)
    (hinv : ∀ g, f g⁻¹ = f g) {ι K : Type*} [Fintype ι] [Fintype K] {c : ι → C(Circle, X)}
    {D : K → C(Circle, X)} (hc : ∀ i, Injective (c i))
    (hcd : Pairwise (Disjoint on fun i => range (c i))) (hD : ∀ k, Injective (D k))
    (hDd : Pairwise (Disjoint on fun k => range (D k)))
    (h : ⋃ i, range (c i) = ⋃ k, range (D k)) {γ : ι → FundamentalGroup X x}
    {δ : K → FundamentalGroup X x} (hγ : ∀ i, RepresentsLoop (γ i) (c i))
    (hδ : ∀ k, RepresentsLoop (δ k) (D k)) : ∏ i, f (γ i) = ∏ k, f (δ k) := by
  obtain ⟨e, he⟩ := exists_equiv_homotopic_of_iUnion_range_eq hc hcd hD hDd h
  have hf : ∀ {g g' : FundamentalGroup X x}, IsConj g g' → f g = f g' := fun hc => by
    obtain ⟨a, ha⟩ := isConj_iff.1 hc
    rw [← ha, hconj]
  rw [← Equiv.prod_comp e fun k => f (δ k)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases he i with hi | hi
  · exact hf (((hγ i).of_homotopic hi).isConj (hδ (e i)))
  · have h1 : RepresentsLoop (γ i)⁻¹ (D (e i)) :=
      ((hγ i).of_homotopic hi).inv fun z => by simp
    rw [← hinv (γ i)]
    exact hf (h1.isConj (hδ (e i)))

end FundamentalGroup

namespace Path

/-- A closed path is *simple closed* if it takes no value twice, except that it ends where it
starts: the closed curve it runs along is injective. -/
def IsSimpleClosed {x : X} (p : Path x x) : Prop :=
  ∀ s t : I, p s = p t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)

/-- A closed curve that runs along a simple closed path is injective. -/
theorem IsSimpleClosed.injective {x : X} {p : Path x x} (hp : p.IsSimpleClosed)
    {ℓ : C(Circle, X)} (hℓ : ∀ t : I, ℓ (Circle.exp (2 * Real.pi * t)) = p t) :
    Injective ℓ := by
  intro z w hzw
  obtain ⟨s, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq z
  obtain ⟨t, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq w
  rw [hℓ, hℓ] at hzw
  rcases hp s t hzw with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · simp
  · simp

/-- A closed curve that runs along a closed path has the same points as the path. -/
theorem range_eq_of_circleMap {x : X} {p : Path x x} {ℓ : C(Circle, X)}
    (hℓ : ∀ t : I, ℓ (Circle.exp (2 * Real.pi * t)) = p t) : range ℓ = range p := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨t, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq z
    exact ⟨t, (hℓ t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, hℓ t⟩

/-- The concatenation of two injective paths that meet only where the first ends and the second
starts is injective. -/
theorem injective_trans {a b c : X} {p : Path a b} {q : Path b c} (hp : Injective p)
    (hq : Injective q) (h : ∀ s t, p s = q t → s = 1 ∧ t = 0) : Injective (p.trans q) := by
  intro s t hst
  rw [Path.trans_apply, Path.trans_apply] at hst
  split_ifs at hst with hs ht ht
  · have h1 := congrArg Subtype.val (hp hst)
    simp only at h1
    exact Subtype.ext (by linarith)
  · have h1 := congrArg Subtype.val (h _ _ hst).2
    simp only [Icc.coe_zero] at h1
    exact absurd (by linarith : (t : ℝ) ≤ 1 / 2) ht
  · have h1 := congrArg Subtype.val (h _ _ hst.symm).2
    simp only [Icc.coe_zero] at h1
    exact absurd (by linarith : (s : ℝ) ≤ 1 / 2) hs
  · have h1 := congrArg Subtype.val (hq hst)
    simp only at h1
    exact Subtype.ext (by linarith)

/-- The concatenation of two injective paths, from `a` to `b` and back, that meet only at `a` and
at `b` is a simple closed path. -/
theorem isSimpleClosed_trans {a b : X} {p : Path a b} {q : Path b a} (hp : Injective p)
    (hq : Injective q) (h : ∀ s t, p s = q t → (s = 1 ∧ t = 0) ∨ (s = 0 ∧ t = 1)) :
    (p.trans q).IsSimpleClosed := by
  have key : ∀ s t : I, (s : ℝ) ≤ 1 / 2 → ¬ (t : ℝ) ≤ 1 / 2 → (p.trans q) s = (p.trans q) t →
      s = 0 ∧ t = 1 := by
    intro s t hs ht hst
    rw [Path.trans_apply, Path.trans_apply, dif_pos hs, dif_neg ht] at hst
    rcases h _ _ hst with ⟨-, h2⟩ | ⟨h1, h2⟩
    · have h3 := congrArg Subtype.val h2
      simp only [Icc.coe_zero] at h3
      exact absurd (by linarith : (t : ℝ) ≤ 1 / 2) ht
    · have h3 := congrArg Subtype.val h1
      have h4 := congrArg Subtype.val h2
      simp only [Icc.coe_zero, Icc.coe_one] at h3 h4
      exact ⟨Subtype.ext (by simp only [Icc.coe_zero]; linarith),
        Subtype.ext (by simp only [Icc.coe_one]; linarith)⟩
  intro s t hst
  by_cases hs : (s : ℝ) ≤ 1 / 2 <;> by_cases ht : (t : ℝ) ≤ 1 / 2
  · left
    rw [Path.trans_apply, Path.trans_apply, dif_pos hs, dif_pos ht] at hst
    have h1 := congrArg Subtype.val (hp hst)
    simp only at h1
    exact Subtype.ext (by linarith)
  · exact Or.inr (Or.inl (key s t hs ht hst))
  · exact Or.inr (Or.inr (key t s ht hs hst.symm).symm)
  · left
    rw [Path.trans_apply, Path.trans_apply, dif_neg hs, dif_neg ht] at hst
    have h1 := congrArg Subtype.val (hq hst)
    simp only at h1
    exact Subtype.ext (by linarith)

/-- The paths `u₁`, `u₃` are *outer arcs* and the paths `u₂`, `u₄` are *inner arcs* for the set
`B`: all four are injective, the two outer arcs are disjoint and meet `B` at most in their end
points, and the two inner arcs are disjoint and lie in `B`.  At a crossing of a link in a ball
`B`, the outer arcs are the parts of the link outside the ball and the inner arcs are the two
strands of a smoothing. -/
structure IsArcQuad (B : Set X) {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : X} (u₁ : Path a₁ b₁) (u₂ : Path a₂ b₂)
    (u₃ : Path a₃ b₃) (u₄ : Path a₄ b₄) : Prop where
  /-- The first outer arc is injective. -/
  inj₁ : Injective u₁
  /-- The first inner arc is injective. -/
  inj₂ : Injective u₂
  /-- The second outer arc is injective. -/
  inj₃ : Injective u₃
  /-- The second inner arc is injective. -/
  inj₄ : Injective u₄
  /-- The outer arcs are disjoint. -/
  disjoint_outer : Disjoint (range u₁) (range u₃)
  /-- The inner arcs are disjoint. -/
  disjoint_inner : Disjoint (range u₂) (range u₄)
  /-- The first outer arc meets `B` at most in its end points. -/
  outer₁ : ∀ t, u₁ t ∈ B → t = 0 ∨ t = 1
  /-- The second outer arc meets `B` at most in its end points. -/
  outer₃ : ∀ t, u₃ t ∈ B → t = 0 ∨ t = 1
  /-- The first inner arc lies in `B`. -/
  inner₂ : range u₂ ⊆ B
  /-- The second inner arc lies in `B`. -/
  inner₄ : range u₄ ⊆ B

namespace IsArcQuad

variable {B : Set X}

/-- Exchanging the two outer arcs and the two inner arcs. -/
theorem swap {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : X} {u₁ : Path a₁ b₁} {u₂ : Path a₂ b₂}
    {u₃ : Path a₃ b₃} {u₄ : Path a₄ b₄} (h : IsArcQuad B u₁ u₂ u₃ u₄) : IsArcQuad B u₃ u₄ u₁ u₂ :=
  ⟨h.inj₃, h.inj₄, h.inj₁, h.inj₂, h.disjoint_outer.symm, h.disjoint_inner.symm, h.outer₃,
    h.outer₁, h.inner₄, h.inner₂⟩

/-- An outer arc followed by an inner arc back to its starting point is a simple closed path. -/
theorem isSimpleClosed_trans {p q a₃ b₃ a₄ b₄ : X} {u₁ : Path p q} {u₂ : Path q p}
    {u₃ : Path a₃ b₃} {u₄ : Path a₄ b₄} (h : IsArcQuad B u₁ u₂ u₃ u₄) :
    (u₁.trans u₂).IsSimpleClosed := by
  refine Path.isSimpleClosed_trans h.inj₁ h.inj₂ fun s t hst => ?_
  rcases h.outer₁ s (hst ▸ h.inner₂ (mem_range_self t)) with rfl | rfl
  · right
    refine ⟨rfl, h.inj₂ ?_⟩
    rw [← hst, u₁.source, u₂.target]
  · left
    refine ⟨rfl, h.inj₂ ?_⟩
    rw [← hst, u₁.target, u₂.source]

/-- The two closed paths made of an outer and an inner arc each are disjoint. -/
theorem disjoint_range_trans {p q r s : X} {u₁ : Path p q} {u₂ : Path q p} {u₃ : Path r s}
    {u₄ : Path s r} (h : IsArcQuad B u₁ u₂ u₃ u₄) :
    Disjoint (range (u₁.trans u₂)) (range (u₃.trans u₄)) := by
  have h14 : Disjoint (range u₁) (range u₄) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, rfl⟩ ⟨t', ht'⟩
    have hmem : u₁ t ∈ range u₂ := by
      rcases h.outer₁ t (ht' ▸ h.inner₄ (mem_range_self t')) with rfl | rfl
      · exact ⟨1, by rw [u₁.source, u₂.target]⟩
      · exact ⟨0, by rw [u₁.target, u₂.source]⟩
    exact Set.disjoint_left.mp h.disjoint_inner hmem ⟨t', ht'⟩
  have h32 : Disjoint (range u₃) (range u₂) := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, rfl⟩ ⟨t', ht'⟩
    have hmem : u₃ t ∈ range u₄ := by
      rcases h.outer₃ t (ht' ▸ h.inner₂ (mem_range_self t')) with rfl | rfl
      · exact ⟨1, by rw [u₃.source, u₄.target]⟩
      · exact ⟨0, by rw [u₃.target, u₄.source]⟩
    exact Set.disjoint_left.mp h.disjoint_inner ⟨t', ht'⟩ hmem
  rw [Path.trans_range, Path.trans_range]
  exact (h.disjoint_outer.union_right h14).union_left (h32.symm.union_right h.disjoint_inner)

/-- The four arcs, run one after the other around a cycle, form a simple closed path. -/
theorem isSimpleClosed_cycle {p q r s : X} {u₁ : Path p q} {u₂ : Path q r} {u₃ : Path r s}
    {u₄ : Path s p} (h : IsArcQuad B u₁ u₂ u₃ u₄) :
    (((u₁.trans u₂).trans u₃).trans u₄).IsSimpleClosed := by
  have h12 : ∀ a b, u₁ a = u₂ b → a = 1 ∧ b = 0 := by
    intro a b hab
    rcases h.outer₁ a (hab ▸ h.inner₂ (mem_range_self b)) with rfl | rfl
    · exact absurd ⟨1, u₄.target.trans u₁.source.symm⟩
        (Set.disjoint_left.mp h.disjoint_inner ⟨b, hab.symm⟩)
    · exact ⟨rfl, h.inj₂ (by rw [← hab, u₁.target, u₂.source])⟩
  have h23 : ∀ a b, u₂ a = u₃ b → a = 1 ∧ b = 0 := by
    intro a b hab
    rcases h.outer₃ b (hab ▸ h.inner₂ (mem_range_self a)) with rfl | rfl
    · exact ⟨h.inj₂ (by rw [hab, u₃.source, u₂.target]), rfl⟩
    · exact absurd ⟨0, u₄.source.trans u₃.target.symm⟩
        (Set.disjoint_left.mp h.disjoint_inner ⟨a, hab⟩)
  have h34 : ∀ a b, u₃ a = u₄ b → a = 1 ∧ b = 0 := by
    intro a b hab
    rcases h.outer₃ a (hab ▸ h.inner₄ (mem_range_self b)) with rfl | rfl
    · exact absurd ⟨b, hab.symm⟩
        (Set.disjoint_left.mp h.disjoint_inner ⟨1, u₂.target.trans u₃.source.symm⟩)
    · exact ⟨rfl, h.inj₄ (by rw [← hab, u₃.target, u₄.source])⟩
  have h41 : ∀ a b, u₄ a = u₁ b → a = 1 ∧ b = 0 := by
    intro a b hab
    rcases h.outer₁ b (hab ▸ h.inner₄ (mem_range_self a)) with rfl | rfl
    · exact ⟨h.inj₄ (by rw [hab, u₁.source, u₄.target]), rfl⟩
    · exact absurd ⟨a, hab⟩
        (Set.disjoint_left.mp h.disjoint_inner ⟨0, u₂.source.trans u₁.target.symm⟩)
  have hinj12 : Injective (u₁.trans u₂) := Path.injective_trans h.inj₁ h.inj₂ h12
  have h123 : ∀ a b, (u₁.trans u₂) a = u₃ b → a = 1 ∧ b = 0 := by
    intro a b hab
    rw [Path.trans_apply] at hab
    split_ifs at hab with ha
    · exact absurd ⟨b, hab.symm⟩ (Set.disjoint_left.mp h.disjoint_outer ⟨_, rfl⟩)
    · obtain ⟨h1, h2⟩ := h23 _ _ hab
      have h3 := congrArg Subtype.val h1
      simp only [Icc.coe_one] at h3
      exact ⟨Subtype.ext (by simp only [Icc.coe_one]; linarith), h2⟩
  have hinj123 : Injective ((u₁.trans u₂).trans u₃) := Path.injective_trans hinj12 h.inj₃ h123
  refine Path.isSimpleClosed_trans hinj123 h.inj₄ fun a b hab => ?_
  rw [Path.trans_apply] at hab
  split_ifs at hab with ha
  · rw [Path.trans_apply] at hab
    split_ifs at hab with ha'
    · obtain ⟨h1, h2⟩ := h41 _ _ hab.symm
      have h3 := congrArg Subtype.val h2
      simp only [Icc.coe_zero] at h3
      exact Or.inr ⟨Subtype.ext (by simp only [Icc.coe_zero]; linarith), h1⟩
    · exact absurd ⟨b, hab.symm⟩ (Set.disjoint_left.mp h.disjoint_inner ⟨_, rfl⟩)
  · obtain ⟨h1, h2⟩ := h34 _ _ hab
    have h3 := congrArg Subtype.val h1
    simp only [Icc.coe_one] at h3
    exact Or.inl ⟨Subtype.ext (by simp only [Icc.coe_one]; linarith), h2⟩

/-- The four arcs lie in the union of `B` and the two outer arcs. -/
theorem range_subset {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : X} {u₁ : Path a₁ b₁} {u₂ : Path a₂ b₂}
    {u₃ : Path a₃ b₃} {u₄ : Path a₄ b₄} (h : IsArcQuad B u₁ u₂ u₃ u₄) :
    range u₁ ∪ range u₂ ∪ range u₃ ∪ range u₄ ⊆ B ∪ range u₁ ∪ range u₃ := by
  rintro y (((hy | hy) | hy) | hy)
  · exact Or.inl (Or.inr hy)
  · exact Or.inl (Or.inl (h.inner₂ hy))
  · exact Or.inr hy
  · exact Or.inl (Or.inl (h.inner₄ hy))

end IsArcQuad

end Path

namespace FundamentalGroup

open Path.Homotopic.Quotient

variable [T2Space X] [PathConnectedSpace X] {x : X} {R : Type*} [CommMonoid R]
  {f : FundamentalGroup X x → R} {ι J : Type*} [Fintype ι] [Fintype J] {c : ι → C(Circle, X)}
  {D : J → C(Circle, X)} {B : Set X} {γ : ι → FundamentalGroup X x}
  {δ : J → FundamentalGroup X x}

/-- **A system of curves with one more closed path.**  Let `c` be a finite system of pairwise
disjoint simple closed curves whose union consists of the curves of a second such system `D` and
of a simple closed path `P` disjoint from them.  For a class function `f` invariant under
inversion, the product of the values of `f` on elements representing the curves `c` is the value
of `f` on `P` times the product of its values on elements representing the curves `D`. -/
theorem prod_eq_loopValue_mul_prod (hconj : ∀ a g, f (a * g * a⁻¹) = f g)
    (hinv : ∀ g, f g⁻¹ = f g) (hc : ∀ i, Injective (c i))
    (hcd : Pairwise (Disjoint on fun i => range (c i))) (hD : ∀ j, Injective (D j))
    (hDd : Pairwise (Disjoint on fun j => range (D j))) {y : X} {P : Path y y}
    (hP : P.IsSimpleClosed) (hDP : ∀ j, Disjoint (range (D j)) (range P))
    (hunion : ⋃ i, range (c i) = (⋃ j, range (D j)) ∪ range P)
    (hγ : ∀ i, RepresentsLoop (γ i) (c i)) (hδ : ∀ j, RepresentsLoop (δ j) (D j)) :
    ∏ i, f (γ i) = loopValue f (mk P) * ∏ j, f (δ j) := by
  obtain ⟨ℓ, hℓ⟩ := exists_circleMap P
  obtain ⟨δ₀, hδ₀⟩ := exists_representsLoop x ℓ
  have hrange : range ℓ = range P := Path.range_eq_of_circleMap hℓ
  have key := prod_eq_of_iUnion_range_eq hconj hinv (c := c)
    (D := fun k : Option J => k.elim ℓ D) (γ := γ) (δ := fun k : Option J => k.elim δ₀ δ) hc hcd
    (by
      rintro (_ | j)
      · exact hP.injective hℓ
      · exact hD j)
    (by
      rintro (_ | j) (_ | j') hjj'
      · exact absurd rfl hjj'
      · show Disjoint (range ℓ) (range (D j'))
        rw [hrange]
        exact (hDP j').symm
      · show Disjoint (range (D j)) (range ℓ)
        rw [hrange]
        exact hDP j
      · exact hDd fun h => hjj' (congrArg some h))
    (by
      rw [hunion, Set.iUnion_option, union_comm]
      simp only [Option.elim_none, Option.elim_some, hrange])
    hγ
    (by
      rintro (_ | j)
      · exact hδ₀
      · exact hδ j)
  rw [key, Fintype.prod_option]
  simp only [Option.elim_none, Option.elim_some]
  rw [hδ₀.apply_eq_loopValue hconj P hℓ]

/-- **A system of curves with a closed curve made of four arcs.**  Let `c` be a finite system of
pairwise disjoint simple closed curves whose union consists of the curves of a second such system
`D`, which avoid the set `B`, and of two outer and two inner arcs for `B` that form a cycle.  For
a class function `f` invariant under inversion, the product of the values of `f` on elements
representing the curves `c` is the value of `f` on the cycle of the four arcs times the product
of its values on elements representing the curves `D`. -/
theorem prod_eq_of_isArcQuad_cycle (hconj : ∀ a g, f (a * g * a⁻¹) = f g)
    (hinv : ∀ g, f g⁻¹ = f g) (hc : ∀ i, Injective (c i))
    (hcd : Pairwise (Disjoint on fun i => range (c i))) (hD : ∀ j, Injective (D j))
    (hDd : Pairwise (Disjoint on fun j => range (D j))) {p q r s : X} {u₁ : Path p q}
    {u₂ : Path q r} {u₃ : Path r s} {u₄ : Path s p} (hu : Path.IsArcQuad B u₁ u₂ u₃ u₄)
    (hDu : ∀ j, Disjoint (range (D j)) (B ∪ range u₁ ∪ range u₃))
    (hunion : ⋃ i, range (c i) =
      (⋃ j, range (D j)) ∪ (range u₁ ∪ range u₂ ∪ range u₃ ∪ range u₄))
    (hγ : ∀ i, RepresentsLoop (γ i) (c i)) (hδ : ∀ j, RepresentsLoop (δ j) (D j)) :
    ∏ i, f (γ i) =
      loopValue f ((mk u₁).trans ((mk u₂).trans ((mk u₃).trans (mk u₄)))) * ∏ j, f (δ j) := by
  have hrange : range (((u₁.trans u₂).trans u₃).trans u₄) =
      range u₁ ∪ range u₂ ∪ range u₃ ∪ range u₄ := by
    rw [Path.trans_range, Path.trans_range, Path.trans_range]
  have key := prod_eq_loopValue_mul_prod hconj hinv hc hcd hD hDd hu.isSimpleClosed_cycle
    (fun j => by rw [hrange]; exact (hDu j).mono_right hu.range_subset)
    (by rw [hrange]; exact hunion) hγ hδ
  rw [key, mk_trans, mk_trans, mk_trans, trans_assoc, trans_assoc]

/-- **A system of curves with two closed curves made of two arcs each.**  Let `c` be a finite
system of pairwise disjoint simple closed curves whose union consists of the curves of a second
such system `D`, which avoid the set `B`, and of two outer and two inner arcs for `B`, each inner
arc joining the ends of an outer arc.  For a class function `f` invariant under inversion, the
product of the values of `f` on elements representing the curves `c` is the product of the values
of `f` on the two closed paths made of an outer and an inner arc, times the product of its values
on elements representing the curves `D`. -/
theorem prod_eq_of_isArcQuad_pair (hconj : ∀ a g, f (a * g * a⁻¹) = f g)
    (hinv : ∀ g, f g⁻¹ = f g) (hc : ∀ i, Injective (c i))
    (hcd : Pairwise (Disjoint on fun i => range (c i))) (hD : ∀ j, Injective (D j))
    (hDd : Pairwise (Disjoint on fun j => range (D j))) {p q r s : X} {u₁ : Path p q}
    {u₂ : Path q p} {u₃ : Path r s} {u₄ : Path s r} (hu : Path.IsArcQuad B u₁ u₂ u₃ u₄)
    (hDu : ∀ j, Disjoint (range (D j)) (B ∪ range u₁ ∪ range u₃))
    (hunion : ⋃ i, range (c i) =
      (⋃ j, range (D j)) ∪ (range u₁ ∪ range u₂ ∪ range u₃ ∪ range u₄))
    (hγ : ∀ i, RepresentsLoop (γ i) (c i)) (hδ : ∀ j, RepresentsLoop (δ j) (D j)) :
    ∏ i, f (γ i) =
      loopValue f ((mk u₁).trans (mk u₂)) * loopValue f ((mk u₃).trans (mk u₄)) *
        ∏ j, f (δ j) := by
  obtain ⟨ℓ, hℓ⟩ := exists_circleMap (u₃.trans u₄)
  obtain ⟨δ₀, hδ₀⟩ := exists_representsLoop x ℓ
  have hrange : range ℓ = range u₃ ∪ range u₄ := by
    rw [Path.range_eq_of_circleMap hℓ, Path.trans_range]
  have hrange' : range (u₁.trans u₂) = range u₁ ∪ range u₂ := Path.trans_range _ _
  have hsub : range u₁ ∪ range u₂ ∪ range u₃ ∪ range u₄ ⊆ B ∪ range u₁ ∪ range u₃ :=
    hu.range_subset
  have key := prod_eq_loopValue_mul_prod hconj hinv (c := c)
    (D := fun k : Option J => k.elim ℓ D) (γ := γ) (δ := fun k : Option J => k.elim δ₀ δ) hc hcd
    (by
      rintro (_ | j)
      · exact hu.swap.isSimpleClosed_trans.injective hℓ
      · exact hD j)
    (by
      rintro (_ | j) (_ | j') hjj'
      · exact absurd rfl hjj'
      · show Disjoint (range ℓ) (range (D j'))
        rw [hrange]
        exact ((hDu j').mono_right fun y hy => hsub (by
          simp only [mem_union] at hy ⊢
          tauto)).symm
      · show Disjoint (range (D j)) (range ℓ)
        rw [hrange]
        exact (hDu j).mono_right fun y hy => hsub (by
          simp only [mem_union] at hy ⊢
          tauto)
      · exact hDd fun h => hjj' (congrArg some h))
    hu.isSimpleClosed_trans
    (by
      rintro (_ | j)
      · show Disjoint (range ℓ) (range (u₁.trans u₂))
        rw [Path.range_eq_of_circleMap hℓ]
        exact hu.disjoint_range_trans.symm
      · show Disjoint (range (D j)) (range (u₁.trans u₂))
        rw [hrange']
        exact (hDu j).mono_right fun y hy => hsub (by
          simp only [mem_union] at hy ⊢
          tauto))
    (by
      rw [hunion, Set.iUnion_option, hrange']
      simp only [Option.elim_none, Option.elim_some, hrange]
      ext y
      simp only [mem_union]
      tauto)
    hγ
    (by
      rintro (_ | j)
      · exact hδ₀
      · exact hδ j)
  rw [key, Fintype.prod_option]
  simp only [Option.elim_none, Option.elim_some]
  rw [hδ₀.apply_eq_loopValue hconj (u₃.trans u₄) hℓ, mk_trans, mk_trans, mul_assoc]

end FundamentalGroup
