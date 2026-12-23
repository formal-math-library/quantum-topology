import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Homogeneity
import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.Congruence

/-!
# Filtration of diagrams by the number of crossings

A combination of diagrams lies in `crossingLE R P lam m x y` when modulo the relations it is a
combination of diagrams with at most `m` crossings. Stacking adds these bounds and whiskering
keeps them, so the moves that change a diagram by diagrams with fewer crossings may be applied
inside larger diagrams.
-/

noncomputable section

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k}

namespace CategorifiedQuantumGroup

open TwoPresentation MonoidAlgebra
open GradedTwoQuiver hiding degree source target

/-- The number of crossings in a generator. -/
def Generator.crossings : Generator I → ℕ
  | .crossUp _ _ => 1
  | .crossDown _ _ => 1
  | _ => 0

/-- The number of crossings in a stack of slices. -/
def diagramCrossings (p : List (quiver R).Slice) : ℕ :=
  (p.map fun s => s.gen.crossings).sum

lemma diagramCrossings_append (p q : List (quiver R).Slice) :
    diagramCrossings (p ++ q) = diagramCrossings p + diagramCrossings q := by
  simp [diagramCrossings]

lemma diagramCrossings_whisker (u v : SignedSequence I) (p : List (quiver R).Slice) :
    diagramCrossings (p.map (Slice.whisker u v)) = diagramCrossings p := by
  simp [diagramCrossings, List.map_map, Function.comp_def, Slice.whisker]

variable {lam : X} {x y z : SignedSequence I}
  {m n : ℕ} {a b : (quiver R).DiagramAlgebra k}

/-- A local relation relates combinations of diagrams with the same ends. -/
lemma relation_mem_diagrams {s t : SignedSequence I}
    {r : (presentation R P).quiver.DiagramAlgebra k}
    (h : TwoPresentation.LocalRelation (presentation R P) lam s t r) :
    r ∈ (presentation R P).quiver.diagrams k s t := by
  induction h with
  | interchange g g' w =>
    refine sub_mem (mul_mem_diagrams (y := g.target ++ w ++ g'.source) ?_ ?_)
      (mul_mem_diagrams (y := g.source ++ w ++ g'.target) ?_ ?_)
    · simpa using slice_mem_diagrams (k := k) (Q := quiver R) [] g (w ++ g'.source)
    · simpa using slice_mem_diagrams (k := k) (Q := quiver R) (g.target ++ w) g' []
    · simpa using slice_mem_diagrams (k := k) (Q := quiver R) (g.source ++ w) g' []
    · simpa using slice_mem_diagrams (k := k) (Q := quiver R) [] g (w ++ g'.target)
  | given hr =>
    obtain ⟨a, b, hab, rfl⟩ := hr
    obtain ⟨N, ha, hb⟩ := CategorifiedQuantumGroup.LocalRelation.homogeneous hab
    exact sub_mem (homogeneousDiagrams_le _ _ _ _ ha) (homogeneousDiagrams_le _ _ _ _ hb)

/-- The relations from `x` to `y` are combinations of diagrams from `x` to `y`. -/
lemma relations_le_diagrams (lam : X) (x y : SignedSequence I) :
    (presentation R P).relations lam x y ≤ (quiver R).diagrams k x y := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨u, v, s, t, r, a, b, hr, ha, hb, rfl⟩
  exact mul_mem_diagrams (mul_mem_diagrams ha (whisker_mem_diagrams u v
    (relation_mem_diagrams hr))) hb

variable (R P) in
/-- The combinations of diagrams from `x` to `y` that are, modulo the relations, combinations of
diagrams with at most `m` crossings. -/
def crossingLE (lam : X) (m : ℕ) (x y : SignedSequence I) :
    Submodule k ((quiver R).DiagramAlgebra k) :=
  supported k k {p | IsDiagram x (FreeMonoid.toList p) y ∧
    diagramCrossings (FreeMonoid.toList p) ≤ m} ⊔ (presentation R P).relations lam x y

/-- It suffices to check a submodule on single diagrams and on the relations. -/
lemma crossingLE_le {M : Submodule k ((quiver R).DiagramAlgebra k)}
    (hd : ∀ p, IsDiagram x p y → diagramCrossings p ≤ m →
      single (FreeMonoid.ofList p) 1 ∈ M)
    (hr : (presentation R P).relations lam x y ≤ M) :
    crossingLE R P lam m x y ≤ M := by
  refine sup_le ?_ hr
  rw [supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨p, hp, rfl⟩
  simpa using hd (FreeMonoid.toList p) hp.1 hp.2

lemma crossingLE_le_diagrams : crossingLE R P lam m x y ≤ (quiver R).diagrams k x y :=
  crossingLE_le (fun _ hp _ => single_mem_diagrams hp) (relations_le_diagrams lam x y)

lemma relations_le_crossingLE : (presentation R P).relations lam x y ≤ crossingLE R P lam m x y :=
  le_sup_right

lemma crossingLE_mono (h : m ≤ n) : crossingLE R P lam m x y ≤ crossingLE R P lam n x y :=
  sup_le_sup_right (supported_mono (fun _ hp => And.imp_right (fun hq => le_trans hq h) hp)) _

lemma single_mem_crossingLE {p : List (quiver R).Slice} (hp : IsDiagram x p y)
    (hm : diagramCrossings p ≤ m) :
    (single (FreeMonoid.ofList p) 1 : (quiver R).DiagramAlgebra k) ∈ crossingLE R P lam m x y := by
  refine Submodule.mem_sup_left ?_
  rw [supported_eq_span_single]
  exact Submodule.subset_span ⟨FreeMonoid.ofList p, ⟨by simpa using hp, by simpa using hm⟩, rfl⟩

lemma one_mem_crossingLE (x : SignedSequence I) :
    (1 : (quiver R).DiagramAlgebra k) ∈ crossingLE R P lam m x x := by
  simpa [MonoidAlgebra.one_def] using
    single_mem_crossingLE (k := k) (R := R) (P := P) (lam := lam) (p := []) (m := m) (x := x) rfl
      (by simp [diagramCrossings])

lemma slice_mem_crossingLE (l : SignedSequence I) (g : Generator I) (r : SignedSequence I)
    (hx : l ++ g.source ++ r = x) (hy : l ++ g.target ++ r = y) (hg : g.crossings ≤ m) :
    (quiver R).slice k l g r ∈ crossingLE R P lam m x y := by
  simpa [GradedTwoQuiver.slice] using single_mem_crossingLE (k := k) (R := R) (P := P) (lam := lam)
    (p := [⟨l, g, r⟩]) ⟨hx.symm, hy⟩ (by simpa [diagramCrossings] using hg)

lemma mem_crossingLE_of_congr (ha : a ∈ crossingLE R P lam m x y)
    (h : (presentation R P).Congr lam x y b a) : b ∈ crossingLE R P lam m x y := by
  simpa using add_mem (relations_le_crossingLE (m := m) h) ha

/-- Stacking adds the bounds on the crossings. -/
lemma mul_mem_crossingLE (ha : a ∈ crossingLE R P lam m x y) (hb : b ∈ crossingLE R P lam n y z) :
    a * b ∈ crossingLE R P lam (m + n) x z := by
  have hb' := crossingLE_le_diagrams hb
  refine crossingLE_le (M := (crossingLE R P lam (m + n) x z).comap (LinearMap.mulRight k b))
    (fun p hp hm => ?_) (fun r hr => relations_le_crossingLE (mul_mem_relations_right hr hb')) ha
  refine crossingLE_le
    (M := (crossingLE R P lam (m + n) x z).comap (LinearMap.mulLeft k
      (single (FreeMonoid.ofList p) (1 : k) : (quiver R).DiagramAlgebra k)))
    (fun q hq hn => ?_)
    (fun r hr => relations_le_crossingLE (mul_mem_relations_left (single_mem_diagrams hp) hr)) hb
  simpa [FreeMonoid.ofList_append] using single_mem_crossingLE (k := k) (R := R) (P := P)
      (lam := lam)
    (hp.append hq) (m := m + n) (by rw [diagramCrossings_append]; omega)

/-- Adding strands on both sides keeps the bound on the crossings. -/
lemma whisker_mem_crossingLE (u v : SignedSequence I) {mu : X} (hv : lam + R.seqWeight v = mu)
    (ha : a ∈ crossingLE R P mu m x y) :
    (quiver R).whisker k u v a ∈ crossingLE R P lam m (u ++ x ++ v) (u ++ y ++ v) :=
  crossingLE_le (M := (crossingLE R P lam m (u ++ x ++ v) (u ++ y ++ v)).comap
      ((quiver R).whisker k u v).toLinearMap)
    (fun p hp hm => by
      simpa [whisker_single, FreeMonoid.ofList_map] using single_mem_crossingLE (k := k) (R := R)
          (P := P)
        (lam := lam) (hp.whisker u v) (m := m) (by rw [diagramCrossings_whisker]; exact hm))
    (fun r hr => relations_le_crossingLE (whisker_mem_relations u v hv hr)) ha

/-- Every combination of diagrams has some bound on its crossings. -/
lemma exists_mem_crossingLE (ha : a ∈ (quiver R).diagrams k x y) :
    ∃ m, a ∈ crossingLE R P lam m x y := by
  rw [diagrams, supported_eq_span_single] at ha
  induction ha using Submodule.span_induction with
  | mem e he =>
    obtain ⟨p, hp, rfl⟩ := he
    exact ⟨diagramCrossings (FreeMonoid.toList p), by
      simpa using single_mem_crossingLE (k := k) (R := R) (P := P) (lam := lam) hp le_rfl⟩
  | zero => exact ⟨0, zero_mem _⟩
  | add e e' _ _ he he' =>
    obtain ⟨m, hm⟩ := he
    obtain ⟨m', hm'⟩ := he'
    exact ⟨max m m', add_mem (crossingLE_mono (le_max_left m m') hm)
      (crossingLE_mono (le_max_right m m') hm')⟩
  | smul c e _ he => exact he.imp fun _ he => Submodule.smul_mem _ c he

end CategorifiedQuantumGroup

end Canon
