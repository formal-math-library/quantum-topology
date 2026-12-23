/-
The trace identity for the cores of a crossing and of its two smoothings.
-/
import Canon.Lemmas.Skein.Homotopy.TraceCrossing
import Canon.Lemmas.Skein.BandAnnulus

/-!
# The three states of a crossing and the trace identity

Let `κ j`, `j : Fin n`, be closed curves in standard position at a crossing seen through a map
`φ : ℝ³ → X` (`Skein.Homotopy.IsCrossingCores`).  Three systems of closed curves agree with the
curves `κ` outside the image of the standard ball: the curves `κ` themselves, which meet the ball
in the two strands of the crossing, and the cores of the two smoothings, which meet it in the two
branches of the `0`-smoothing, respectively of the `∞`-smoothing.  Each of the three pictures
joins the four ports in pairs by two disjoint arcs inside the ball (`Skein.Homotopy.IsInnerPair`),
in the three possible ways.  Together with the two outer arcs, one of the three pictures closes
up to two closed curves and the other two to one closed curve each; with `a`, `b` the classes of
the two closed curves of the first, the other two have the classes `a b` and `a b⁻¹`.

Hence, for a function `f` on the fundamental group with `f 1 = 2` that is constant on conjugacy
classes and satisfies `f g * f h = f (g * h) + f (g * h⁻¹)`, the three products of the values
`-f` over the curves of the three systems add up to zero
(`Skein.Homotopy.IsCrossingCores.prod_add_prod_add_prod_eq_zero`): the skein relation at `A = -1`.

## Main definitions and results

* `Skein.Homotopy.IsInnerPair`: two disjoint arcs of `ℝ³` that make up a set in the standard
  ball; `isInnerPair_strand`, `isInnerPair_zero`, `isInnerPair_infty`: the three pictures.
* `FundamentalGroup.loopValue_mul_loopValue_track`: the trace identity for the three ways of
  closing up two paths through a simply connected chart.
* `Skein.Homotopy.IsCrossingCores.prod_eq_of_cycle`, `prod_eq_of_pair`: the product of a class
  function over a system of curves which is one of the three states.
* `Skein.Homotopy.IsCrossingCores.prod_add_prod_add_prod_eq_zero`: the trace identity of the
  three states.
-/

open Set Function unitInterval

/-- The reverse of a concatenation of homotopy classes of paths is the concatenation of the
reverses in the opposite order. -/
theorem Path.Homotopic.Quotient.symm_of_trans {X : Type*} [TopologicalSpace X] {x y z : X}
    (a : Path.Homotopic.Quotient x y) (b : Path.Homotopic.Quotient y z) :
    (a.trans b).symm = b.symm.trans a.symm := by
  induction a using Path.Homotopic.Quotient.ind with | mk a =>
  induction b using Path.Homotopic.Quotient.ind with | mk b =>
  rw [← mk_trans, ← mk_symm, Path.trans_symm]
  rfl

namespace FundamentalGroup

open Path.Homotopic.Quotient

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace X]
  [SimplyConnectedSpace Y] {x : X} {R : Type*} {f : FundamentalGroup X x → R}

/-- The value on a closed path of the negative of a function is the negative of its value. -/
theorem loopValue_neg [Neg R] {y : X} (a : Path.Homotopic.Quotient y y) :
    loopValue (fun g => -f g) a = -loopValue f a :=
  rfl

/-- **The trace identity for two paths through a chart.**  Let `A₁`, from `p₁` to `q₁`, and `A₃`,
from `p₃` to `q₃`, be classes of paths whose four ends lie in the image of a simply connected
chart `φ`, and close them up by tracks of the chart in the three possible ways: to the two
closed paths `A₁ (q₁ p₁)` and `A₃ (q₃ p₃)`, to the closed path `A₁ (q₁ p₃) A₃ (q₃ p₁)`, and to
the closed path `A₁ (q₁ q₃) A₃⁻¹ (p₃ p₁)`.  If a class function `f` satisfies
`f g * f h = f (g * h) + f (g * h⁻¹)`, the product of its values on the first two is the sum of
its values on the other two. -/
theorem loopValue_mul_loopValue_track [Mul R] [Add R] (hconj : ∀ a g, f (a * g * a⁻¹) = f g)
    (hrel : ∀ g h, f g * f h = f (g * h) + f (g * h⁻¹)) (φ : C(Y, X)) {p₁' q₁' p₃' q₃' : Y}
    {p₁ q₁ p₃ q₃ : X} (hp₁ : φ p₁' = p₁) (hq₁ : φ q₁' = q₁) (hp₃ : φ p₃' = p₃)
    (hq₃ : φ q₃' = q₃) (A₁ : Path.Homotopic.Quotient p₁ q₁) (A₃ : Path.Homotopic.Quotient p₃ q₃) :
    loopValue f (A₁.trans (track φ q₁' p₁' hq₁ hp₁)) *
        loopValue f (A₃.trans (track φ q₃' p₃' hq₃ hp₃)) =
      loopValue f (A₁.trans ((track φ q₁' p₃' hq₁ hp₃).trans
          (A₃.trans (track φ q₃' p₁' hq₃ hp₁)))) +
        loopValue f (A₁.trans ((track φ q₁' q₃' hq₁ hq₃).trans
          (A₃.symm.trans (track φ p₃' p₁' hp₃ hp₁)))) := by
  have hb : loopValue f ((track φ p₁' p₃' hp₁ hp₃).trans (A₃.trans (track φ q₃' p₁' hq₃ hp₁))) =
      loopValue f (A₃.trans (track φ q₃' p₃' hq₃ hp₃)) := by
    rw [loopValue_trans_comm hconj, trans_assoc, track_trans]
  have key := loopValue_mul_loopValue hconj hrel (A₁.trans (track φ q₁' p₁' hq₁ hp₁))
    ((track φ p₁' p₃' hp₁ hp₃).trans (A₃.trans (track φ q₃' p₁' hq₃ hp₁)))
  rw [hb] at key
  rw [key]
  simp only [symm_of_trans, track_symm, trans_assoc, track_trans_assoc]

end FundamentalGroup

noncomputable section

namespace Skein.Homotopy

open KauffmanSphere (E3 smoothingArcs)
open FundamentalGroup Path.Homotopic.Quotient

/-! ### The three pictures in the standard ball -/

/-- The paths `w` and `w'` of `ℝ³` are the two *inner arcs* of the set `V`: they are injective
and disjoint, and the set `V`, which lies in the standard ball, consists of their points.  The
cores of the standard crossing and of each of its two smoothings inside the standard ball are
such sets. -/
structure IsInnerPair (V : Set E3) {a b a' b' : E3} (w : Path a b) (w' : Path a' b') : Prop where
  /-- The first inner arc is injective. -/
  inj : Injective w
  /-- The second inner arc is injective. -/
  inj' : Injective w'
  /-- The inner arcs are disjoint. -/
  disjoint : Disjoint (range w) (range w')
  /-- The set `V` consists of the points of the two arcs. -/
  union_eq : range w ∪ range w' = V
  /-- The set `V` lies in the standard ball. -/
  subset : V ⊆ standardBall

namespace IsInnerPair

variable {V : Set E3} {a b a' b' : E3} {w : Path a b} {w' : Path a' b'}

/-- The two inner arcs may be exchanged. -/
theorem swap (h : IsInnerPair V w w') : IsInnerPair V w' w :=
  ⟨h.inj', h.inj, h.disjoint.symm, by rw [union_comm]; exact h.union_eq, h.subset⟩

/-- The first inner arc may be run backwards. -/
theorem symm (h : IsInnerPair V w w') : IsInnerPair V w.symm w' :=
  ⟨h.inj.comp symm_bijective.injective, h.inj', by rw [Path.symm_range]; exact h.disjoint,
    by rw [Path.symm_range]; exact h.union_eq, h.subset⟩

/-- The second inner arc may be run backwards. -/
theorem symm' (h : IsInnerPair V w w') : IsInnerPair V w w'.symm :=
  h.swap.symm.swap

/-- The first inner arc lies in the standard ball. -/
theorem range_subset (h : IsInnerPair V w w') : range w ⊆ standardBall :=
  (subset_union_left.trans h.union_eq.le).trans h.subset

/-- The second inner arc lies in the standard ball. -/
theorem range_subset' (h : IsInnerPair V w w') : range w' ⊆ standardBall :=
  h.swap.range_subset

end IsInnerPair

/-- The cores of the two bands of the standard crossing inside the standard ball. -/
def strandSet : Set E3 :=
  overCore '' Icc (-3 : ℝ) 3 ∪ underCore '' Icc (-3 : ℝ) 3

/-- The core of the upper band of the standard crossing, as a path from the west port to the
east port. -/
def overPath : Path (overCore (-3)) (overCore 3) :=
  (Path.segment (-3 : ℝ) 3).push overCore rfl rfl

/-- The core of the lower band of the standard crossing, as a path from the south port to the
north port. -/
def underPath : Path (underCore (-3)) (underCore 3) :=
  (Path.segment (-3 : ℝ) 3).push underCore rfl rfl

/-- A branch of a standard smoothing, as a path between two named points. -/
def branchPath (α β : ℝ) {a b : E3} (ha : branch α β (-3) = a) (hb : branch α β 3 = b) :
    Path a b :=
  (Path.segment (-3 : ℝ) 3).push (branch α β) ha hb

/-- The two strands of the standard crossing are the inner arcs of its cores. -/
theorem isInnerPair_strand : IsInnerPair strandSet overPath underPath where
  inj := Path.push_injective (Path.segment_injective_of_ne (by norm_num))
    overCore_injective.injOn rfl rfl
  inj' := Path.push_injective (Path.segment_injective_of_ne (by norm_num))
    underCore_injective.injOn rfl rfl
  disjoint := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, rfl⟩ ⟨t', ht'⟩
    exact overCore_ne_underCore _ _ ht'.symm
  union_eq := by
    rw [overPath, underPath, range_arc _ (by norm_num), range_arc _ (by norm_num), strandSet]
  subset := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact overCore_mem_standardBall hx
    · exact underCore_mem_standardBall hy

/-- The two branches of a standard smoothing are the inner arcs of its cores in the standard
ball. -/
theorem isInnerPair_branch {α : ℝ} (hα : α = 1 ∨ α = -1) {a b a' b' : E3}
    (ha : branch α 1 (-3) = a) (hb : branch α 1 3 = b) (ha' : branch α (-1) (-3) = a')
    (hb' : branch α (-1) 3 = b') :
    IsInnerPair (smoothingArcs α ∩ standardBall) (branchPath α 1 ha hb)
      (branchPath α (-1) ha' hb') where
  inj := Path.push_injective (Path.segment_injective_of_ne (by norm_num))
    (branch_injective hα 1).injOn ha hb
  inj' := Path.push_injective (Path.segment_injective_of_ne (by norm_num))
    (branch_injective hα (-1)).injOn ha' hb'
  disjoint := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, rfl⟩ ⟨t', ht'⟩
    exact branch_ne hα _ _ ht'.symm
  union_eq := by
    rw [branchPath, branchPath, range_arc _ (by norm_num), range_arc _ (by norm_num)]
    apply Subset.antisymm
    · rintro _ (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · exact branch_mem hα (Or.inl rfl) hu
      · exact branch_mem hα (Or.inr rfl) hu
    · intro p hp
      obtain ⟨β, rfl | rfl, u, hu, rfl⟩ := exists_eq_branch hα hp
      · exact Or.inl ⟨u, hu, rfl⟩
      · exact Or.inr ⟨u, hu, rfl⟩
  subset := inter_subset_right

/-- The two branches of the standard `0`-smoothing: from the west port to the north port and
from the south port to the east port. -/
theorem isInnerPair_zero :
    IsInnerPair (smoothingArcs 1 ∩ standardBall)
      (branchPath 1 1 branch_one_one_neg_three branch_one_one_three)
      (branchPath 1 (-1) branch_one_neg_one_neg_three branch_one_neg_one_three) :=
  isInnerPair_branch (Or.inl rfl) _ _ _ _

/-- The two branches of the standard `∞`-smoothing: from the east port to the north port and
from the south port to the west port. -/
theorem isInnerPair_infty :
    IsInnerPair (smoothingArcs (-1) ∩ standardBall)
      (branchPath (-1) 1 branch_neg_one_one_neg_three branch_neg_one_one_three)
      (branchPath (-1) (-1) branch_neg_one_neg_one_neg_three branch_neg_one_neg_one_three) :=
  isInnerPair_branch (Or.inr rfl) _ _ _ _

/-! ### The states -/

variable {X : Type*} [TopologicalSpace X] {n : ℕ} {κ : Fin n → C(ℝ, X)} {φ : C(E3, X)}
  {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ : ℝ}

/-- Two outer arcs for the image of the standard ball and the images of two inner arcs form a
quadruple of outer and inner arcs. -/
theorem isArcQuad (hφ : InjOn φ standardBall) {K : Set X} {p₁ q₁ p₃ q₃ : X} {u₁ : Path p₁ q₁}
    {u₃ : Path p₃ q₃} (hO : IsOuterPair K (φ '' standardBall) u₁ u₃) {V : Set E3}
    {a' b' a'' b'' : E3} {w : Path a' b'} {w' : Path a'' b''} (hI : IsInnerPair V w w')
    {a b c d : X} (ha : φ a' = a) (hb : φ b' = b) (hc : φ a'' = c) (hd : φ b'' = d) :
    Path.IsArcQuad (φ '' standardBall) u₁ (w.push φ ha hb) u₃ (w'.push φ hc hd) where
  inj₁ := hO.inj₁
  inj₂ := Path.push_injective hI.inj (hφ.mono hI.range_subset) ha hb
  inj₃ := hO.inj₃
  inj₄ := Path.push_injective hI.inj' (hφ.mono hI.range_subset') hc hd
  disjoint_outer := hO.disjoint
  disjoint_inner := by
    rw [Path.range_push, Path.range_push, Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', hpp'⟩
    have e := hφ (hI.range_subset' hp') (hI.range_subset hp) hpp'
    subst e
    exact Set.disjoint_left.mp hI.disjoint hp hp'
  outer₁ := hO.outer₁
  outer₃ := hO.outer₃
  inner₂ := by
    rw [Path.range_push]
    exact image_mono hI.range_subset
  inner₄ := by
    rw [Path.range_push]
    exact image_mono hI.range_subset'

namespace IsCrossingCores

/-- A closed curve written as the curve `κ j` of period one has the points of `κ j`. -/
theorem range_eq_of_exp {d : Fin n → C(Circle, X)}
    (hd : ∀ j s, d j (Circle.exp (2 * Real.pi * s)) = κ j s) (j : Fin n) :
    range (d j) = range (κ j) := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul z
    exact ⟨s, (hd j s).symm⟩
  · rintro ⟨s, rfl⟩
    exact ⟨_, hd j s⟩

/-- The closed curves of a family in standard position at a crossing are injective. -/
theorem injective_of_exp (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) {d : Fin n → C(Circle, X)}
    (hd : ∀ j s, d j (Circle.exp (2 * Real.pi * s)) = κ j s) (j : Fin n) : Injective (d j) := by
  intro z z' hzz'
  obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul z
  obtain ⟨s', rfl⟩ := Circle.exists_exp_two_pi_mul z'
  rw [hd, hd] at hzz'
  obtain ⟨-, k, rfl⟩ := h.eq_imp _ _ _ _ hzz'
  rw [mul_add, Circle.exp_add, mul_comm (2 * Real.pi) (k : ℝ), Circle.exp_int_mul_two_pi, mul_one]

/-- The closed curves of a family in standard position at a crossing are pairwise disjoint. -/
theorem pairwise_disjoint_range (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂)
    {d : Fin n → C(Circle, X)} (hd : ∀ j s, d j (Circle.exp (2 * Real.pi * s)) = κ j s) :
    Pairwise (Disjoint on fun j => range (d j)) := by
  intro j j' hjj'
  show Disjoint (range (d j)) (range (d j'))
  rw [range_eq_of_exp hd, range_eq_of_exp hd, Set.disjoint_left]
  rintro _ ⟨s, rfl⟩ ⟨s', hs'⟩
  exact hjj' (h.eq_imp _ _ _ _ hs'.symm).1

/-- The curves other than the two through the crossing miss the image of the ball and the outer
arcs. -/
theorem disjoint_range_of_ne (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) {p₁ q₁ p₃ q₃ : X}
    {u₁ : Path p₁ q₁} {u₃ : Path p₃ q₃}
    (hO : IsOuterPair (range (κ i₁) ∪ range (κ i₂)) (φ '' standardBall) u₁ u₃) {j : Fin n}
    (hj : j ≠ i₁ ∧ j ≠ i₂) :
    Disjoint (range (κ j)) (φ '' standardBall ∪ range u₁ ∪ range u₃) := by
  have hK : ∀ s, κ j s ∉ range (κ i₁) ∪ range (κ i₂) := by
    rintro s (⟨s', hs'⟩ | ⟨s', hs'⟩)
    · exact hj.1 (h.eq_imp _ _ _ _ hs'.symm).1
    · exact hj.2 (h.eq_imp _ _ _ _ hs'.symm).1
  rw [Set.disjoint_left]
  rintro _ ⟨s, rfl⟩ ((hB | hu) | hu)
  · rcases h.mem_ball_imp hB with ⟨h', -⟩ | ⟨h', -⟩
    · exact hj.1 h'
    · exact hj.2 h'
  · exact hK s (hO.subset (Or.inl hu))
  · exact hK s (hO.subset (Or.inr hu))

/-- The points of the curves in the image of the ball are the points of the two strands. -/
theorem iUnion_range_eq_strand (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) :
    ⋃ j, range (κ j) = ((⋃ j, range (κ j)) \ φ '' standardBall) ∪ φ '' strandSet := by
  ext y
  constructor
  · intro hy
    by_cases hyB : y ∈ φ '' standardBall
    · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hy
      obtain ⟨p, hp, hps⟩ := hyB
      rcases h.strand j s p hp hps.symm with ⟨-, t, ht, rfl, -⟩ | ⟨-, t, ht, rfl, -⟩
      · exact Or.inr ⟨_, Or.inl ⟨t, ht, rfl⟩, hps⟩
      · exact Or.inr ⟨_, Or.inr ⟨t, ht, rfl⟩, hps⟩
    · exact Or.inl ⟨hy, hyB⟩
  · rintro (⟨hy, -⟩ | ⟨_, ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩, rfl⟩)
    · exact hy
    · exact mem_iUnion.2 ⟨i₁, _, h.over x hx⟩
    · exact mem_iUnion.2 ⟨i₂, _, h.under x hx⟩

/-- The points of a state: a system of curves which agrees with the curves `κ` outside the image
of the ball and consists of two inner arcs inside is made of the curves other than the two
through the crossing, the two outer arcs and the two inner arcs. -/
theorem eq_union_of_state (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) {p₁ q₁ p₃ q₃ : X}
    {u₁ : Path p₁ q₁} {u₃ : Path p₃ q₃}
    (hO : IsOuterPair (range (κ i₁) ∪ range (κ i₂)) (φ '' standardBall) u₁ u₃) {V : Set E3}
    {a b a' b' : X} {v : Path a b} {v' : Path a' b'} (hV : range v ∪ range v' = φ '' V)
    (hp₁ : p₁ ∈ range v ∪ range v') (hq₁ : q₁ ∈ range v ∪ range v')
    (hp₃ : p₃ ∈ range v ∪ range v') (hq₃ : q₃ ∈ range v ∪ range v') :
    ((⋃ j, range (κ j)) \ φ '' standardBall) ∪ φ '' V =
      (⋃ j : {j : Fin n // j ≠ i₁ ∧ j ≠ i₂}, range (κ j)) ∪
        (range u₁ ∪ range v ∪ range u₃ ∪ range v') := by
  ext y
  constructor
  · rintro (⟨hy, hyB⟩ | hy)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      by_cases hj' : j ≠ i₁ ∧ j ≠ i₂
      · exact Or.inl (mem_iUnion.2 ⟨⟨j, hj'⟩, hj⟩)
      · have hK : y ∈ range (κ i₁) ∪ range (κ i₂) := by
          rw [not_and_or, not_not, not_not] at hj'
          rcases hj' with rfl | rfl
          · exact Or.inl hj
          · exact Or.inr hj
        rcases hO.cover ⟨hK, hyB⟩ with h' | h'
        · exact Or.inr (Or.inl (Or.inl (Or.inl h')))
        · exact Or.inr (Or.inl (Or.inr h'))
    · rw [← hV] at hy
      rcases hy with h' | h'
      · exact Or.inr (Or.inl (Or.inl (Or.inr h')))
      · exact Or.inr (Or.inr h')
  · have houter : ∀ {p q : X} (u : Path p q), range u ⊆ range (κ i₁) ∪ range (κ i₂) →
        (∀ t, u t ∈ φ '' standardBall → t = 0 ∨ t = 1) → p ∈ range v ∪ range v' →
        q ∈ range v ∪ range v' → ∀ y ∈ range u,
        y ∈ ((⋃ j, range (κ j)) \ φ '' standardBall) ∪ φ '' V := by
      intro p q u hu hout hp hq y hy
      by_cases hyB : y ∈ φ '' standardBall
      · right
        rw [← hV]
        obtain ⟨t, rfl⟩ := hy
        rcases hout t hyB with rfl | rfl
        · rw [u.source]
          exact hp
        · rw [u.target]
          exact hq
      · refine Or.inl ⟨?_, hyB⟩
        rcases hu hy with ⟨s, rfl⟩ | ⟨s, rfl⟩
        · exact mem_iUnion.2 ⟨i₁, s, rfl⟩
        · exact mem_iUnion.2 ⟨i₂, s, rfl⟩
    rintro (hy | (((hy | hy) | hy) | hy))
    · obtain ⟨⟨j, hj⟩, hy⟩ := mem_iUnion.1 hy
      refine Or.inl ⟨mem_iUnion.2 ⟨j, hy⟩, fun hyB => ?_⟩
      obtain ⟨s, rfl⟩ := hy
      rcases h.mem_ball_imp hyB with ⟨h', -⟩ | ⟨h', -⟩
      · exact hj.1 h'
      · exact hj.2 h'
    · exact houter u₁ (subset_union_left.trans hO.subset) hO.outer₁ hp₁ hq₁ y hy
    · exact Or.inr (hV ▸ Or.inl hy)
    · exact houter u₃ (subset_union_right.trans hO.subset) hO.outer₃ hp₃ hq₃ y hy
    · exact Or.inr (hV ▸ Or.inr hy)

variable [T2Space X] [PathConnectedSpace X] {x : X} {R : Type*} [CommMonoid R]
  {f : FundamentalGroup X x → R} {d : Fin n → C(Circle, X)} {δ : Fin n → FundamentalGroup X x}
  {ι : Type*} [Fintype ι] {c : ι → C(Circle, X)} {γ : ι → FundamentalGroup X x}

/-- **A state that closes up to one curve.**  Let `c` be a system of pairwise disjoint simple
closed curves which agrees with the curves `κ` outside the image of the ball and consists inside
of two inner arcs, of which the first leads from the end of the first outer arc to the start of
the second, and the second from the end of the second outer arc to the start of the first.  For a
class function `f` invariant under inversion, the product of the values of `f` over the curves
`c` is its value on the closed path made of the four arcs times the product of its values over
the curves `κ` other than the two through the crossing. -/
theorem prod_eq_of_cycle (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂)
    (hconj : ∀ a g, f (a * g * a⁻¹) = f g) (hinv : ∀ g, f g⁻¹ = f g)
    (hd : ∀ j s, d j (Circle.exp (2 * Real.pi * s)) = κ j s)
    (hδ : ∀ j, RepresentsLoop (δ j) (d j)) {p₁ q₁ p₃ q₃ : X} {u₁ : Path p₁ q₁} {u₃ : Path p₃ q₃}
    (hO : IsOuterPair (range (κ i₁) ∪ range (κ i₂)) (φ '' standardBall) u₁ u₃) {V : Set E3}
    {q₁' p₃' q₃' p₁' : E3} {w : Path q₁' p₃'} {w' : Path q₃' p₁'} (hI : IsInnerPair V w w')
    (hq₁ : φ q₁' = q₁) (hp₃ : φ p₃' = p₃) (hq₃ : φ q₃' = q₃) (hp₁ : φ p₁' = p₁)
    (hc : ∀ i, Injective (c i)) (hcd : Pairwise (Disjoint on fun i => range (c i)))
    (hcV : ⋃ i, range (c i) = ((⋃ j, range (κ j)) \ φ '' standardBall) ∪ φ '' V)
    (hγ : ∀ i, RepresentsLoop (γ i) (c i)) :
    ∏ i, f (γ i) =
      loopValue f ((Path.Homotopic.Quotient.mk u₁).trans ((track φ q₁' p₃' hq₁ hp₃).trans
          ((Path.Homotopic.Quotient.mk u₃).trans (track φ q₃' p₁' hq₃ hp₁)))) *
        ∏ j : {j : Fin n // j ≠ i₁ ∧ j ≠ i₂}, f (δ j) := by
  have hunion := h.eq_union_of_state hO (v := w.push φ hq₁ hp₃) (v' := w'.push φ hq₃ hp₁)
    (by rw [Path.range_push, Path.range_push, ← image_union, hI.union_eq])
    (Or.inr ⟨1, Path.target _⟩) (Or.inl ⟨0, Path.source _⟩) (Or.inl ⟨1, Path.target _⟩)
    (Or.inr ⟨0, Path.source _⟩)
  have key := prod_eq_of_isArcQuad_cycle hconj hinv hc hcd
    (D := fun j : {j : Fin n // j ≠ i₁ ∧ j ≠ i₂} => d j)
    (fun j => h.injective_of_exp hd j)
    (fun j j' hjj' => h.pairwise_disjoint_range hd fun e => hjj' (Subtype.ext e))
    (isArcQuad h.injOn hO hI hq₁ hp₃ hq₃ hp₁)
    (fun j => by rw [range_eq_of_exp hd]; exact h.disjoint_range_of_ne hO j.2)
    (by simp only [range_eq_of_exp hd]; rw [hcV, hunion]) hγ (fun j => hδ j)
  rw [key, mk_push, mk_push]

/-- **A state that closes up to two curves.**  Let `c` be a system of pairwise disjoint simple
closed curves which agrees with the curves `κ` outside the image of the ball and consists inside
of two inner arcs, each leading from the end of an outer arc back to its start.  For a class
function `f` invariant under inversion, the product of the values of `f` over the curves `c` is
the product of its values on the two closed paths made of an outer and an inner arc, times the
product of its values over the curves `κ` other than the two through the crossing. -/
theorem prod_eq_of_pair (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂)
    (hconj : ∀ a g, f (a * g * a⁻¹) = f g) (hinv : ∀ g, f g⁻¹ = f g)
    (hd : ∀ j s, d j (Circle.exp (2 * Real.pi * s)) = κ j s)
    (hδ : ∀ j, RepresentsLoop (δ j) (d j)) {p₁ q₁ p₃ q₃ : X} {u₁ : Path p₁ q₁} {u₃ : Path p₃ q₃}
    (hO : IsOuterPair (range (κ i₁) ∪ range (κ i₂)) (φ '' standardBall) u₁ u₃) {V : Set E3}
    {q₁' p₁' q₃' p₃' : E3} {w : Path q₁' p₁'} {w' : Path q₃' p₃'} (hI : IsInnerPair V w w')
    (hq₁ : φ q₁' = q₁) (hp₁ : φ p₁' = p₁) (hq₃ : φ q₃' = q₃) (hp₃ : φ p₃' = p₃)
    (hc : ∀ i, Injective (c i)) (hcd : Pairwise (Disjoint on fun i => range (c i)))
    (hcV : ⋃ i, range (c i) = ((⋃ j, range (κ j)) \ φ '' standardBall) ∪ φ '' V)
    (hγ : ∀ i, RepresentsLoop (γ i) (c i)) :
    ∏ i, f (γ i) =
      loopValue f ((Path.Homotopic.Quotient.mk u₁).trans (track φ q₁' p₁' hq₁ hp₁)) *
          loopValue f ((Path.Homotopic.Quotient.mk u₃).trans (track φ q₃' p₃' hq₃ hp₃)) *
        ∏ j : {j : Fin n // j ≠ i₁ ∧ j ≠ i₂}, f (δ j) := by
  have hunion := h.eq_union_of_state hO (v := w.push φ hq₁ hp₁) (v' := w'.push φ hq₃ hp₃)
    (by rw [Path.range_push, Path.range_push, ← image_union, hI.union_eq])
    (Or.inl ⟨1, Path.target _⟩) (Or.inl ⟨0, Path.source _⟩) (Or.inr ⟨1, Path.target _⟩)
    (Or.inr ⟨0, Path.source _⟩)
  have key := prod_eq_of_isArcQuad_pair hconj hinv hc hcd
    (D := fun j : {j : Fin n // j ≠ i₁ ∧ j ≠ i₂} => d j)
    (fun j => h.injective_of_exp hd j)
    (fun j j' hjj' => h.pairwise_disjoint_range hd fun e => hjj' (Subtype.ext e))
    (isArcQuad h.injOn hO hI hq₁ hp₁ hq₃ hp₃)
    (fun j => by rw [range_eq_of_exp hd]; exact h.disjoint_range_of_ne hO j.2)
    (by simp only [range_eq_of_exp hd]; rw [hcV, hunion]) hγ (fun j => hδ j)
  rw [key, mk_push, mk_push]

/-- **The trace identity of the three states of a crossing.**  Let the closed curves `d j` be in
standard position at a crossing, and let `a` and `b` be systems of pairwise disjoint simple closed
curves which agree with them outside the image of the standard ball and consist, inside, of the
two branches of the standard `0`-smoothing, respectively of the standard `∞`-smoothing.  Let `F`
be a function on the fundamental group, with values in a commutative ring, which is constant on
conjugacy classes, invariant under inversion and satisfies
`F g * F h = F (g * h) + F (g * h⁻¹)`.  Then the three products of the values of `-F` over
elements representing the curves of the three systems add up to zero. -/
theorem prod_add_prod_add_prod_eq_zero {S : Type*} [CommRing S] {F : FundamentalGroup X x → S}
    (h : IsCrossingCores κ φ i₁ i₂ t₁ c₁ t₂ c₂) (hconj : ∀ a g, F (a * g * a⁻¹) = F g)
    (hinv : ∀ g, F g⁻¹ = F g) (hrel : ∀ g h, F g * F h = F (g * h) + F (g * h⁻¹))
    (hd : ∀ j s, d j (Circle.exp (2 * Real.pi * s)) = κ j s)
    (hδ : ∀ j, RepresentsLoop (δ j) (d j)) {ι₀ ι₁ : Type*} [Fintype ι₀] [Fintype ι₁]
    {a : ι₀ → C(Circle, X)} {b : ι₁ → C(Circle, X)} {α : ι₀ → FundamentalGroup X x}
    {β : ι₁ → FundamentalGroup X x} (ha : ∀ i, Injective (a i))
    (had : Pairwise (Disjoint on fun i => range (a i)))
    (haV : ⋃ i, range (a i) =
      ((⋃ j, range (κ j)) \ φ '' standardBall) ∪ φ '' (smoothingArcs 1 ∩ standardBall))
    (hα : ∀ i, RepresentsLoop (α i) (a i)) (hb : ∀ i, Injective (b i))
    (hbd : Pairwise (Disjoint on fun i => range (b i)))
    (hbV : ⋃ i, range (b i) =
      ((⋃ j, range (κ j)) \ φ '' standardBall) ∪ φ '' (smoothingArcs (-1) ∩ standardBall))
    (hβ : ∀ i, RepresentsLoop (β i) (b i)) :
    ∏ j, -F (δ j) + ∏ i, -F (α i) + ∏ i, -F (β i) = 0 := by
  let G : FundamentalGroup X x → S := fun g => -F g
  have hGconj : ∀ a g, G (a * g * a⁻¹) = G g := fun a g => congrArg Neg.neg (hconj a g)
  have hGinv : ∀ g, G g⁻¹ = G g := fun g => congrArg Neg.neg (hinv g)
  have hdi : ∀ j, Injective (d j) := fun j => h.injective_of_exp hd j
  have hdd : Pairwise (Disjoint on fun j => range (d j)) := h.pairwise_disjoint_range hd
  have hdV : ⋃ j, range (d j) = ((⋃ j, range (κ j)) \ φ '' standardBall) ∪ φ '' strandSet := by
    rw [iUnion_congr fun j => range_eq_of_exp hd j]
    exact h.iUnion_range_eq_strand
  by_cases hi : i₁ = i₂
  · subst hi
    rcases h.exists_isOuterPair_of_eq with ⟨u₁, u₃, hO⟩ | ⟨u₁, u₃, hO⟩
    · -- the `0`-smoothing closes up to two curves
      have e₀ := h.prod_eq_of_pair (f := G) hGconj hGinv hd hδ hO isInnerPair_zero.swap
        rfl rfl rfl rfl ha had haV hα
      have eK := h.prod_eq_of_cycle (f := G) hGconj hGinv hd hδ hO isInnerPair_strand.swap
        rfl rfl rfl rfl hdi hdd hdV hδ
      have e₁ := h.prod_eq_of_cycle (f := G) hGconj hGinv hd hδ hO.symm₃
        isInnerPair_infty.swap.symm' rfl rfl rfl rfl hb hbd hbV hβ
      have key := loopValue_mul_loopValue_track hconj hrel φ (p₁' := overCore 3)
        (q₁' := underCore (-3)) (p₃' := underCore 3) (q₃' := overCore (-3)) rfl rfl rfl rfl
        (Path.Homotopic.Quotient.mk u₁) (Path.Homotopic.Quotient.mk u₃)
      rw [e₀, eK, e₁]
      simp only [G, loopValue_neg, ← mk_symm] at key ⊢
      linear_combination (∏ j : {j : Fin n // j ≠ i₁ ∧ j ≠ i₁}, -F (δ j)) * key
    · -- the `∞`-smoothing closes up to two curves
      have e₁ := h.prod_eq_of_pair (f := G) hGconj hGinv hd hδ hO isInnerPair_infty.symm.symm'
        rfl rfl rfl rfl hb hbd hbV hβ
      have eK := h.prod_eq_of_cycle (f := G) hGconj hGinv hd hδ hO isInnerPair_strand.swap.symm
        rfl rfl rfl rfl hdi hdd hdV hδ
      have e₀ := h.prod_eq_of_cycle (f := G) hGconj hGinv hd hδ hO.symm₃ isInnerPair_zero.symm
        rfl rfl rfl rfl ha had haV hα
      have key := loopValue_mul_loopValue_track hconj hrel φ (p₁' := overCore 3)
        (q₁' := underCore 3) (p₃' := underCore (-3)) (q₃' := overCore (-3)) rfl rfl rfl rfl
        (Path.Homotopic.Quotient.mk u₁) (Path.Homotopic.Quotient.mk u₃)
      rw [e₀, eK, e₁]
      simp only [G, loopValue_neg, ← mk_symm] at key ⊢
      linear_combination (∏ j : {j : Fin n // j ≠ i₁ ∧ j ≠ i₁}, -F (δ j)) * key
  · -- the crossing itself has two curves through the ball
    obtain ⟨u₁, u₃, hO⟩ := h.exists_isOuterPair_of_ne hi
    have eK := h.prod_eq_of_pair (f := G) hGconj hGinv hd hδ hO isInnerPair_strand
      rfl rfl rfl rfl hdi hdd hdV hδ
    have e₀ := h.prod_eq_of_cycle (f := G) hGconj hGinv hd hδ hO isInnerPair_zero
      rfl rfl rfl rfl ha had haV hα
    have e₁ := h.prod_eq_of_cycle (f := G) hGconj hGinv hd hδ hO.symm₃
      isInnerPair_infty.swap.symm.symm' rfl rfl rfl rfl hb hbd hbV hβ
    have key := loopValue_mul_loopValue_track hconj hrel φ (p₁' := overCore 3)
      (q₁' := overCore (-3)) (p₃' := underCore 3) (q₃' := underCore (-3)) rfl rfl rfl rfl
      (Path.Homotopic.Quotient.mk u₁) (Path.Homotopic.Quotient.mk u₃)
    rw [e₀, eK, e₁]
    simp only [G, loopValue_neg, ← mk_symm] at key ⊢
    linear_combination (∏ j : {j : Fin n // j ≠ i₁ ∧ j ≠ i₂}, -F (δ j)) * key

end IsCrossingCores

end Skein.Homotopy
