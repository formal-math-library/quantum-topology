/-
Suspensions of spaces that are built from cells.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Gluing.Cells
import Canon.Lemmas.Topology.CofibredCube

/-!
# Suspensions of spaces that are built from cells

The `n`-fold reduced suspension of a pointed space is the quotient of the product with a cube of
dimension `n` by the points over the boundary of the cube and the points over the base point.  If
the space is built from cells, then the suspension is built from the products of the cells with the
cube.

## Main definitions

* `StatementNotions.KhovanovFlow.suspensionPoint X n`: the map from the product with the cube.

## Main results

* `StatementNotions.KhovanovFlow.isCellQuotient_suspensionPoint`: the suspension is the quotient.
* `StatementNotions.KhovanovFlow.t2Space_iteratedSuspension`: it is a Hausdorff space.
* `StatementNotions.KhovanovFlow.IsCellular.iteratedSuspension`: it is built from cells.
-/

universe u

open Set Topology CategoryTheory
open scoped unitInterval

namespace StatementNotions.KhovanovFlow

/-- The points of the product of a space and a cube over a given set or over the boundary of the
cube. -/
def prismBoundary {K : Type*} (B : Set K) (n : ℕ) : Set (K × (Fin n → I)) :=
  {z | z.1 ∈ B ∨ ∃ i, z.2 i = 0 ∨ z.2 i = 1}

/-- The product of a cofibred subset and a cube, together with the points over the boundary of the
cube, is cofibred. -/
theorem cofibred_prismBoundary {K : Type*} [TopologicalSpace K] {B : Set K} (hB : Cofibred B)
    (n : ℕ) : Cofibred (prismBoundary B n) := by
  convert hB.prod (cofibred_cubeBoundary n) using 1
  ext z
  exact ⟨fun h => h.elim (fun h => Or.inr ⟨h, mem_univ _⟩) fun h => Or.inl ⟨mem_univ _, h⟩,
    fun h => h.elim (fun h => Or.inr h.2) fun h => Or.inl h.1⟩

/-- The point of the `n`-fold suspension of a pointed space that is given by a point of the space
and a point of the cube of dimension `n`. -/
def suspensionPoint (X : PointedTopCat.{u}) :
    ∀ n : ℕ, X.right × (Fin n → I) → ((PointedTopCat.iteratedSuspension n).obj X).right
  | 0, z => z.1
  | n + 1, z => Quot.mk _ (suspensionPoint X n (z.1, Fin.init z.2), z.2 (Fin.last n))

/-- **The suspension as a quotient.**  The `n`-fold suspension of a pointed space is the quotient of
the product with the cube of dimension `n`. -/
theorem isCellQuotient_suspensionPoint (X : PointedTopCat.{u}) (n : ℕ) :
    IsCellQuotient (prismBoundary {X.pt} n) ((PointedTopCat.iteratedSuspension n).obj X).pt
      (suspensionPoint X n) := by
  induction n with
  | zero =>
    refine ⟨continuous_fst, fun y _ => ⟨(y, Fin.elim0), rfl⟩, fun a => ?_, fun a _ b hab => ?_⟩
    · exact ⟨Or.inl, fun h => h.elim id fun ⟨i, _⟩ => i.elim0⟩
    · exact Prod.ext hab (Subsingleton.elim _ _)
  | succ n ih =>
    have hpt : ∀ z, suspensionPoint X (n + 1) z =
        ((PointedTopCat.iteratedSuspension (n + 1)).obj X).pt ↔
          z ∈ prismBoundary {X.pt} (n + 1) := by
      intro z
      refine (PointedTopCat.suspension_mk_eq_pt_iff _ _).trans ?_
      change suspensionPoint X n (z.1, Fin.init z.2) = _ ∨ _ ↔ _
      rw [ih.eq_iff]
      constructor
      · rintro ((h | ⟨i, hi⟩) | h)
        · exact Or.inl h
        · exact Or.inr ⟨i.castSucc, hi⟩
        · exact Or.inr ⟨Fin.last n, h⟩
      · rintro (h | ⟨i, hi⟩)
        · exact Or.inl (Or.inl h)
        · induction i using Fin.lastCases with
          | last => exact Or.inr hi
          | cast i => exact Or.inl (Or.inr ⟨i, hi⟩)
    refine ⟨?_, fun y hy => ?_, hpt, fun a ha b hab => ?_⟩
    · refine continuous_quot_mk.comp ((ih.continuous.comp ?_).prodMk ?_)
      · exact continuous_fst.prodMk
          (continuous_pi fun i => (continuous_apply _).comp continuous_snd)
      · exact (continuous_apply _).comp continuous_snd
    · obtain ⟨⟨y, t⟩, rfl⟩ := Quot.exists_rep y
      by_cases h : y = ((PointedTopCat.iteratedSuspension n).obj X).pt
      · exact absurd ((PointedTopCat.suspension_mk_eq_pt_iff _ (y, t)).2 (Or.inl h)) hy
      · obtain ⟨⟨p, s⟩, rfl⟩ := ih.exists_eq y h
        refine ⟨(p, Fin.snoc (α := fun _ => I) s t), ?_⟩
        change Quot.mk _ (suspensionPoint X n (p, Fin.init (Fin.snoc (α := fun _ => I) s t)),
          Fin.snoc (α := fun _ => I) s t (Fin.last n)) = _
        rw [Fin.init_snoc, Fin.snoc_last]
    · rcases (PointedTopCat.suspension_mk_eq_mk_iff _ _ _).1 hab with h | h
      · have h1 : (a.1, Fin.init a.2) ∉ prismBoundary {X.pt} n := fun h2 => ha (h2.imp id
          fun ⟨i, hi⟩ => ⟨i.castSucc, hi⟩)
        have h3 := ih.eq_of_eq _ h1 _ (congrArg Prod.fst h)
        refine Prod.ext (Prod.mk.inj h3).1 ?_
        rw [← Fin.snoc_init_self a.2, ← Fin.snoc_init_self b.2]
        exact congrArg₂ (Fin.snoc (α := fun _ => I)) (Prod.mk.inj h3).2 (Prod.mk.inj h).2
      · exact absurd ((hpt a).1 ((PointedTopCat.suspension_mk_eq_pt_iff _ _).2 h.1)) ha

/-- The suspensions of a compact Hausdorff space are compact Hausdorff spaces. -/
theorem t2Space_iteratedSuspension (X : PointedTopCat.{u}) [CompactSpace X.right] [T2Space X.right]
    (n : ℕ) : CompactSpace ((PointedTopCat.iteratedSuspension n).obj X).right ∧
      T2Space ((PointedTopCat.iteratedSuspension n).obj X).right := by
  induction n with
  | zero => exact ⟨‹_›, ‹_›⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨inferInstanceAs (CompactSpace (Quot _)), ?_⟩
    refine isQuotientMap_quot_mk.t2Space_of_isClosed_ker ?_
    have h3 := PointedTopCat.isClosed_setOf_suspensionCollapsed
      ((PointedTopCat.iteratedSuspension n).obj X) isClosed_singleton
    convert isClosed_diagonal.union (h3.prod h3) using 1
    exact Set.ext fun p => PointedTopCat.suspension_mk_eq_mk_iff _ p.1 p.2

variable {ι : Type*} {K : ι → Type*} [∀ x, TopologicalSpace (K x)]

/-- **Suspensions are built from cells.**  If a pointed space is built from cells, then its `n`-fold
suspension is built from the products of the cells with the cube of dimension `n`. -/
theorem IsCellular.iteratedSuspension {g : ι → ℕ} {B : ∀ x, Set (K x)} {X : PointedTopCat.{u}}
    {q : ∀ x, K x → X.right} (h : IsCellular g B X.pt q) (n : ℕ) :
    IsCellular g (fun x => prismBoundary (B x) n) ((PointedTopCat.iteratedSuspension n).obj X).pt
      fun x z => suspensionPoint X n (q x z.1, z.2) := by
  have hc := isCellQuotient_suspensionPoint X n
  have hB : ∀ x, ∀ z ∉ prismBoundary (B x) n, (q x z.1, z.2) ∉ prismBoundary {X.pt} n :=
    fun x z hz h1 => h1.elim (h.ne_pt x z.1 fun h2 => hz (Or.inl h2)) fun h2 => hz (Or.inr h2)
  refine ⟨fun x => hc.continuous.comp ((h.continuous x).prodMap continuous_id), fun p hp => ?_,
    fun x z hz h1 => hB x z hz ((hc.eq_iff _).1 h1), fun x y z hz w hw hzw => ?_, fun x z hz => ?_⟩
  · obtain ⟨⟨p, s⟩, rfl⟩ := hc.exists_eq p hp
    have h1 : (p, s) ∉ prismBoundary {X.pt} n := fun h1 => hp ((hc.eq_iff _).2 h1)
    obtain ⟨x, a, ha, rfl⟩ := h.exists_eq p fun h2 => h1 (Or.inl h2)
    exact ⟨x, (a, s), fun h2 => h1 (h2.elim (fun h3 => absurd h3 ha) Or.inr), rfl⟩
  · have h1 := hc.eq_of_eq _ (hB x z hz) _ hzw
    obtain ⟨a, s⟩ := z
    obtain ⟨b, t⟩ := w
    obtain rfl : s = t := congrArg Prod.snd h1
    cases h.sigma_eq x y a (fun h2 => hz (Or.inl h2)) b (fun h2 => hw (Or.inl h2))
      (congrArg Prod.fst h1)
    rfl
  · by_cases h1 : (q x z.1, z.2) ∈ prismBoundary {X.pt} n
    · exact Or.inl ((hc.eq_iff _).2 h1)
    · have h2 : z.1 ∈ B x := hz.elim id fun h2 => absurd (Or.inr h2) h1
      rcases h.boundary x z.1 h2 with h3 | ⟨y, hy, b, hb⟩
      · exact absurd (Or.inl h3) h1
      · exact Or.inr ⟨y, hy, (b, z.2), congrArg (fun p => suspensionPoint X n (p, z.2)) hb⟩

end StatementNotions.KhovanovFlow
