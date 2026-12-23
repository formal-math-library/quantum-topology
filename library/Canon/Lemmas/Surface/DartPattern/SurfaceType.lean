import Canon.Lemmas.Surface.DartPattern.Adjacency
import Canon.Lemmas.Surface.DartPattern.OfSide
import Canon.Surface.IdealTriangulation.SkewAdjacency
import Canon.Lemmas.Cluster.Criterion
import Canon.Lemmas.Cluster.Laurent

/-!
# Triangulated surfaces without interior vertices: exchange types and cluster algebras

The first part treats the exchange types of triangulated surfaces, in terms of labelled dart
patterns; the second part deduces the combinatorial form of Muller's theorem on the quantum
cluster algebras of marked surfaces.
-/

section

/-!
## The exchange types of triangulated surfaces

The interior part of the signed adjacency matrix of a labelled dart pattern is its restriction
to the labels of the interior edges.  A square integer matrix is of *surface type* when it has
the exchange type of the interior part of a finite labelled dart pattern without interior
vertices in which every component has two boundary darts.

The main result says that a nonzero matrix of surface type has the exchange type of a matrix
with a sink or a source `i` and a neighbour `j` of `i` such that deleting `i`, or deleting `j`,
leaves a matrix of surface type.  It combines three facts: flips are mutations, cutting along an
edge deletes its row and column, and the selection of a sink or a source with safe cuts.
-/

open Finset

namespace Surface

namespace DartPattern

universe uD uE

section Exchange

variable {n n' : Type*} [DecidableEq n']

/-- A bijection of the index sets that carries one matrix to another shows that they have the
same exchange type. -/
theorem sameExchangeType_of_bijective (f : n → n') (hf : Function.Bijective f)
    (A : Matrix n n ℤ) (A' : Matrix n' n' ℤ) (h : ∀ a b, A' (f a) (f b) = A a b) :
    Cluster.SameExchangeType A A' := by
  refine ⟨Equiv.ofBijective f hf, ?_⟩
  have : Matrix.reindex (Equiv.ofBijective f hf) (Equiv.ofBijective f hf) A = A' := by
    ext a b
    obtain ⟨a, rfl⟩ := hf.2 a
    obtain ⟨b, rfl⟩ := hf.2 b
    rw [h]
    simp [Equiv.ofBijective_symm_apply_apply]
  rw [this]

/-- A matrix and its mutation have the same exchange type. -/
theorem sameExchangeType_mutation (A : Matrix n' n' ℤ) (i : n') :
    Cluster.SameExchangeType A (Cluster.matrixMutation id A i) :=
  ⟨Equiv.refl n', by simpa using Relation.ReflTransGen.single ⟨i, rfl⟩⟩

/-- Mutation at an index of a subset commutes with the restriction to the subset. -/
theorem matrixMutation_submatrix {p : n' → Prop} (B : Matrix n' n' ℤ) (i : {l // p l}) :
    (Cluster.matrixMutation id B i.1).submatrix Subtype.val Subtype.val =
      Cluster.matrixMutation id (B.submatrix Subtype.val Subtype.val) i := by
  ext j k
  simp [Cluster.matrixMutation, Subtype.ext_iff]

end Exchange

variable {D : Type uD} {E : Type uE}

section Interior

variable [Fintype D] [DecidableEq E]

/-- The interior part of the signed adjacency matrix: its restriction to the labels that are not
the label of exactly one dart. -/
def intAdj (P : DartPattern D) (lab : D → E) :
    Matrix {e : E // ¬ ∃! d, lab d = e} {e : E // ¬ ∃! d, lab d = e} ℤ :=
  (adj P lab).submatrix Subtype.val Subtype.val

variable [DecidableEq D] {P P' : DartPattern D} {lab : D → E}

/-- Flips do not change the exchange type of the interior part of the signed adjacency
matrix. -/
theorem Flips.sameExchangeType (h : Flips P P') (hP : P.NoPuncture) (hlab : IsLabelling P lab) :
    Cluster.SameExchangeType (intAdj P lab) (intAdj P' lab) := by
  induction h with
  | refl => exact Cluster.SameExchangeType.refl _
  | @tail P₁ _ h1 h ih =>
    obtain ⟨x, hx, rfl⟩ := h
    have htw := Flips.tw_eq h1
    have hlab₁ : IsLabelling P₁ lab := fun d e => by rw [htw]; exact hlab d e
    have hx' : ¬ ∃! d, lab d = lab x := fun h' => hx ((hlab₁.existsUnique_iff x).1 h')
    refine ih.trans ?_
    have e1 := matrixMutation_submatrix (p := fun e : E => ¬ ∃! d, lab d = e) (adj P₁ lab)
      ⟨lab x, hx'⟩
    rw [← (Flips.noPuncture h1 hP).adj_flip hlab₁ hx] at e1
    have e2 : intAdj (P₁.flip x) lab =
        Cluster.matrixMutation id (intAdj P₁ lab) ⟨lab x, hx'⟩ := e1
    rw [e2]
    exact sameExchangeType_mutation _ _

end Interior

section Cut

variable [DecidableEq D] {P : DartPattern D} {lab : D → E}

/-- The labelling of the pattern cut along the edge of `x`: the twin of `x` gets a new label. -/
def cutLab (P : DartPattern D) (lab : D → E) (x : D) : D → Option E :=
  fun d => if d = P.tw x then none else some (lab d)

/-- Away from the label of the cut, the labelling of the cut pattern is the old one. -/
theorem cutLab_eq_some_iff (hlab : IsLabelling P lab) {x d : D} {i : E} (hi : i ≠ lab x) :
    cutLab P lab x d = some i ↔ lab d = i := by
  unfold cutLab
  by_cases h : d = P.tw x
  · rw [if_pos h, h, hlab.lab_tw]
    exact ⟨fun h' => by simp at h', fun h' => absurd h'.symm hi⟩
  · rw [if_neg h, Option.some_inj]

/-- The new label of the cut pattern is carried by the twin of the dart only. -/
theorem existsUnique_cutLab_none (x : D) : ∃! d, cutLab P lab x d = none := by
  refine ⟨P.tw x, if_pos rfl, fun d hd => ?_⟩
  by_contra h
  simp [cutLab, h] at hd

/-- The label of the cut is carried by the dart only. -/
theorem existsUnique_cutLab_self (hlab : IsLabelling P lab) {x : D} (hx : P.tw x ≠ x) :
    ∃! d, cutLab P lab x d = some (lab x) := by
  refine ⟨x, if_neg (Ne.symm hx), fun d hd => ?_⟩
  have hd' : (if d = P.tw x then none else some (lab d)) = some (lab x) := hd
  by_cases h : d = P.tw x
  · simp [h] at hd'
  · rw [if_neg h, Option.some_inj] at hd'
    exact ((hlab x d).1 hd'.symm).resolve_right h

/-- The labelling of the cut pattern is a labelling. -/
theorem IsLabelling.cut (hlab : IsLabelling P lab) {x : D} (hx : P.tw x ≠ x) :
    IsLabelling (P.cut x) (cutLab P lab x) := by
  intro d e
  unfold cutLab
  by_cases hd : d = P.tw x
  · subst hd
    by_cases he : e = P.tw x
    · simp [he]
    · simp [he, cut_tw_right]
  · by_cases he : e = P.tw x
    · subst he
      rw [if_neg hd, if_pos rfl]
      refine ⟨fun h => by simp at h, fun h => ?_⟩
      rcases h with h | h
      · exact absurd h.symm hd
      · by_cases hdx : d = x
        · rw [hdx, cut_tw_left] at h
          exact absurd h hx
        · rw [cut_tw_of_ne hdx hd] at h
          exact absurd (P.tw_injective h).symm hdx
    · rw [if_neg hd, if_neg he, Option.some_inj, hlab d e]
      by_cases hdx : d = x
      · rw [hdx, cut_tw_left]
        exact ⟨fun h => h.elim Or.inl (fun h' => absurd h' he), fun h => Or.inl (h.elim id id)⟩
      · rw [cut_tw_of_ne hdx hd]

variable [Fintype D] [DecidableEq E]

/-- Cutting along an edge does not change the entries of the signed adjacency matrix away from
the label of the edge. -/
theorem adj_cut (hlab : IsLabelling P lab) {x : D} {i j : E} (hi : i ≠ lab x) (hj : j ≠ lab x) :
    adj (P.cut x) (cutLab P lab x) (some i) (some j) = adj P lab i j := by
  simp only [adj, Matrix.of_apply, cut_nx, cutLab_eq_some_iff hlab hi, cutLab_eq_some_iff hlab hj]

/-- **Cutting is deleting.**  The interior part of the signed adjacency matrix of the pattern
cut along an interior edge has the exchange type of the old interior part with the row and the
column of the edge deleted. -/
theorem sameExchangeType_cut (hlab : IsLabelling P lab) {x : D} (hx : P.tw x ≠ x)
    (i : {e : E // ¬ ∃! d, lab d = e}) (hi : (i : E) = lab x) :
    Cluster.SameExchangeType
      ((intAdj P lab).submatrix (fun l : {l // l ≠ i} => (l : {e : E // ¬ ∃! d, lab d = e}))
        (fun l => l))
      (intAdj (P.cut x) (cutLab P lab x)) := by
  have hne : ∀ l : {l // l ≠ i}, ((l : {e : E // ¬ ∃! d, lab d = e}) : E) ≠ lab x := fun l h =>
    l.2 (Subtype.ext (h.trans hi.symm))
  have hmem : ∀ l : {l // l ≠ i},
      ¬ ∃! d, cutLab P lab x d = some ((l : {e : E // ¬ ∃! d, lab d = e}) : E) := fun l h =>
    l.1.2 (by simpa only [cutLab_eq_some_iff hlab (hne l)] using h)
  refine sameExchangeType_of_bijective
    (fun l => ⟨some ((l : {e : E // ¬ ∃! d, lab d = e}) : E), hmem l⟩) ⟨?_, ?_⟩ _ _ ?_
  · intro a b hab
    simp only [Subtype.mk.injEq, Option.some_inj] at hab
    exact Subtype.ext (Subtype.ext hab)
  · rintro ⟨o, ho⟩
    cases o with
    | none => exact absurd (existsUnique_cutLab_none x) ho
    | some e =>
      have he : e ≠ lab x := fun h => ho (h ▸ existsUnique_cutLab_self hlab hx)
      have he' : ¬ ∃! d, lab d = e := fun h => ho (by
        simpa only [cutLab_eq_some_iff hlab he] using h)
      exact ⟨⟨⟨e, he'⟩, fun h => he ((congrArg Subtype.val h).trans hi)⟩, rfl⟩
  · intro a b
    exact adj_cut hlab (hne a) (hne b)

end Cut

section Sink

variable [Fintype D] [DecidableEq E] {P : DartPattern D} {lab : D → E}

omit [Fintype D] in
/-- At a dart in sink position, no corner leads from its edge to an interior edge. -/
theorem IsLabelling.ind_mul_ind_of_sink (hlab : IsLabelling P lab) {s : D}
    (h1 : P.tw (P.nx s) = P.nx s) (h2 : P.tw (P.nx (P.tw s)) = P.nx (P.tw s)) {l : E}
    (hl : ¬ ∃! d, lab d = l) (d : D) : ind (lab d) (lab s) * ind (lab (P.nx d)) l = 0 := by
  by_cases h : lab d = lab s
  · have hb : P.tw (P.nx d) = P.nx d := by
      rcases (hlab s d).1 h.symm with h' | h'
      · rw [h']
        exact h1
      · rw [h']
        exact h2
    have hne : lab (P.nx d) ≠ l := fun h' => hl (h' ▸ (hlab.existsUnique_iff _).2 hb)
    rw [ind_of_ne hne, mul_zero]
  · rw [ind_of_ne h, zero_mul]

/-- The entries of the column of a dart in sink position, at interior labels. -/
theorem IsLabelling.adj_of_sink (hlab : IsLabelling P lab) {s : D}
    (h1 : P.tw (P.nx s) = P.nx s) (h2 : P.tw (P.nx (P.tw s)) = P.nx (P.tw s)) {l : E}
    (hl : ¬ ∃! d, lab d = l) :
    adj P lab l (lab s) = ∑ d, ind (lab d) l * ind (lab (P.nx d)) (lab s) := by
  rw [adj_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [hlab.ind_mul_ind_of_sink h1 h2 hl d, sub_zero]

/-- The column of a dart in sink position is non-negative at interior labels. -/
theorem IsLabelling.adj_nonneg_of_sink (hlab : IsLabelling P lab) {s : D}
    (h1 : P.tw (P.nx s) = P.nx s) (h2 : P.tw (P.nx (P.tw s)) = P.nx (P.tw s)) {l : E}
    (hl : ¬ ∃! d, lab d = l) : 0 ≤ adj P lab l (lab s) := by
  rw [hlab.adj_of_sink h1 h2 hl]
  exact Finset.sum_nonneg fun d _ => mul_nonneg (ind_nonneg _ _) (ind_nonneg _ _)

/-- The column of a dart in sink position is positive at the third side of its triangle, when
that side is interior. -/
theorem IsLabelling.adj_pos_of_sink (hlab : IsLabelling P lab) {s : D}
    (h1 : P.tw (P.nx s) = P.nx s) (h2 : P.tw (P.nx (P.tw s)) = P.nx (P.tw s))
    (ht : ¬ ∃! d, lab d = lab (P.nx (P.nx s))) :
    0 < adj P lab (lab (P.nx (P.nx s))) (lab s) := by
  rw [hlab.adj_of_sink h1 h2 ht]
  have := Finset.single_le_sum
    (f := fun d => ind (lab d) (lab (P.nx (P.nx s))) * ind (lab (P.nx d)) (lab s))
    (fun d _ => mul_nonneg (ind_nonneg _ _) (ind_nonneg _ _)) (Finset.mem_univ (P.nx (P.nx s)))
  simp only [P.nx_cube, ind_self, mul_one] at this
  omega

omit [Fintype D] in
/-- At a dart in source position, no corner leads from an interior edge to its edge. -/
theorem IsLabelling.ind_mul_ind_of_source (hlab : IsLabelling P lab) {s : D}
    (h1 : P.tw (P.nx (P.nx s)) = P.nx (P.nx s))
    (h2 : P.tw (P.nx (P.nx (P.tw s))) = P.nx (P.nx (P.tw s))) {l : E}
    (hl : ¬ ∃! d, lab d = l) (d : D) : ind (lab d) l * ind (lab (P.nx d)) (lab s) = 0 := by
  by_cases h : lab (P.nx d) = lab s
  · have hb : P.tw d = d := by
      have hd : P.nx (P.nx (P.nx d)) = d := P.nx_cube d
      rcases (hlab s (P.nx d)).1 h.symm with h' | h'
      · rw [h'] at hd
        rw [← hd]
        exact h1
      · rw [h'] at hd
        rw [← hd]
        exact h2
    have hne : lab d ≠ l := fun h' => hl (h' ▸ (hlab.existsUnique_iff _).2 hb)
    rw [ind_of_ne hne, zero_mul]
  · rw [ind_of_ne h, mul_zero]

/-- The entries of the column of a dart in source position, at interior labels. -/
theorem IsLabelling.adj_of_source (hlab : IsLabelling P lab) {s : D}
    (h1 : P.tw (P.nx (P.nx s)) = P.nx (P.nx s))
    (h2 : P.tw (P.nx (P.nx (P.tw s))) = P.nx (P.nx (P.tw s))) {l : E}
    (hl : ¬ ∃! d, lab d = l) :
    adj P lab l (lab s) = -∑ d, ind (lab d) (lab s) * ind (lab (P.nx d)) l := by
  rw [adj_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [hlab.ind_mul_ind_of_source h1 h2 hl d, zero_sub]

/-- The column of a dart in source position is non-positive at interior labels. -/
theorem IsLabelling.adj_nonpos_of_source (hlab : IsLabelling P lab) {s : D}
    (h1 : P.tw (P.nx (P.nx s)) = P.nx (P.nx s))
    (h2 : P.tw (P.nx (P.nx (P.tw s))) = P.nx (P.nx (P.tw s))) {l : E}
    (hl : ¬ ∃! d, lab d = l) : adj P lab l (lab s) ≤ 0 := by
  rw [hlab.adj_of_source h1 h2 hl, neg_nonpos]
  exact Finset.sum_nonneg fun d _ => mul_nonneg (ind_nonneg _ _) (ind_nonneg _ _)

/-- The column of a dart in source position is negative at the second side of its triangle,
when that side is interior. -/
theorem IsLabelling.adj_neg_of_source (hlab : IsLabelling P lab) {s : D}
    (h1 : P.tw (P.nx (P.nx s)) = P.nx (P.nx s))
    (h2 : P.tw (P.nx (P.nx (P.tw s))) = P.nx (P.nx (P.tw s)))
    (ht : ¬ ∃! d, lab d = lab (P.nx s)) : adj P lab (lab (P.nx s)) (lab s) < 0 := by
  rw [hlab.adj_of_source h1 h2 ht]
  have := Finset.single_le_sum
    (f := fun d => ind (lab d) (lab s) * ind (lab (P.nx d)) (lab (P.nx s)))
    (fun d _ => mul_nonneg (ind_nonneg _ _) (ind_nonneg _ _)) (Finset.mem_univ s)
  simp only [ind_self, mul_one] at this
  omega

end Sink

/-- A square integer matrix is of *surface type* when it has the exchange type of the interior
part of the signed adjacency matrix of a finite labelled dart pattern without interior vertices
in which every component has two boundary darts. -/
def SurfaceType.{u} {n : Type u} (A : Matrix n n ℤ) : Prop :=
  ∃ (D : Type uD) (_ : Fintype D) (_ : DecidableEq D) (E : Type uE) (_ : DecidableEq E)
    (P : DartPattern D) (lab : D → E),
    P.NoPuncture ∧ P.TwoBdry ∧ IsLabelling P lab ∧ Cluster.SameExchangeType A (intAdj P lab)

/-- **The matrices of surface type satisfy the criterion of sinks and sources.**  A nonzero
matrix of surface type has the exchange type of a matrix `A'` with indices `i` and `j` such that
the entry at `i`, `j` is not zero, the column of `i` has one sign, and the matrices obtained
from `A'` by deleting the row and column of `i`, or of `j`, are again of surface type. -/
theorem SurfaceType.exists_sink_or_source {n : Type uE} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℤ}
    (hA : SurfaceType.{uD, uE, uE} A) (h0 : A ≠ 0) :
    ∃ (m : Type uE) (_ : Fintype m) (_ : DecidableEq m) (A' : Matrix m m ℤ) (i j : m),
      Cluster.SameExchangeType A A' ∧ A' i j ≠ 0 ∧ ((∀ l, 0 ≤ A' l i) ∨ (∀ l, A' l i ≤ 0)) ∧
      SurfaceType.{uD, uE, uE} (A'.submatrix (fun l : {l // l ≠ i} => (l : m)) (fun l => l)) ∧
      SurfaceType.{uD, uE, uE} (A'.submatrix (fun l : {l // l ≠ j} => (l : m)) (fun l => l)) := by
  obtain ⟨D, _, _, E, _, P, lab, hP, h2, hlab, hS⟩ := hA
  have hX : intAdj P lab ≠ 0 := fun h => h0 (hS.symm.eq_zero h)
  obtain ⟨i₀, j₀, hij⟩ : ∃ i j, intAdj P lab i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hX (Matrix.ext h)
  -- a triangle with two interior sides
  obtain ⟨d, hd, hd'⟩ : ∃ d, P.tw d ≠ d ∧ P.tw (P.nx d) ≠ P.nx d := by
    have hsum : ∑ d, ((if lab d = i₀.1 ∧ lab (P.nx d) = j₀.1 then (1 : ℤ) else 0) -
        (if lab d = j₀.1 ∧ lab (P.nx d) = i₀.1 then 1 else 0)) ≠ 0 := hij
    obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    have hor : (lab d = i₀.1 ∧ lab (P.nx d) = j₀.1) ∨ (lab d = j₀.1 ∧ lab (P.nx d) = i₀.1) := by
      by_contra h
      rw [not_or] at h
      rw [if_neg h.1, if_neg h.2] at hd
      exact hd (sub_zero 0)
    refine ⟨d, fun h => ?_, fun h => ?_⟩
    · have hu := (hlab.existsUnique_iff d).2 h
      rcases hor with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact i₀.2 (h1 ▸ hu)
      · exact j₀.2 (h1 ▸ hu)
    · have hu := (hlab.existsUnique_iff (P.nx d)).2 h
      rcases hor with ⟨-, h1⟩ | ⟨-, h1⟩
      · exact j₀.2 (h1 ▸ hu)
      · exact i₀.2 (h1 ▸ hu)
  obtain ⟨P', s, t, hf, hs, ht, hss, hst, hcase⟩ := hP.exists_flips_sink_or_source h2 hd hd'
  have htw : P'.tw = P.tw := hf.tw_eq
  have hP' := hf.noPuncture hP
  have hlab' : IsLabelling P' lab := fun d e => by rw [htw]; exact hlab d e
  have hS' : Cluster.SameExchangeType A (intAdj P' lab) := hS.trans (hf.sameExchangeType hP hlab)
  have his : ¬ ∃! d, lab d = lab s := fun h => hs ((hlab'.existsUnique_iff s).1 h)
  have hit : ¬ ∃! d, lab d = lab t := fun h => ht ((hlab'.existsUnique_iff t).1 h)
  obtain ⟨e, -⟩ := id hS'
  refine ⟨{e : E // ¬ ∃! d, lab d = e}, Fintype.ofEquiv n e, inferInstance, intAdj P' lab,
    ⟨lab s, his⟩, ⟨lab t, hit⟩, hS', ?_, ?_, ?_, ?_⟩
  · change adj P' lab (lab s) (lab t) ≠ 0
    rw [adj_skew]
    rcases hcase with ⟨h1, h3, rfl⟩ | ⟨h1, h3, rfl⟩
    · have := hlab'.adj_pos_of_sink h1 h3 hit
      omega
    · have := hlab'.adj_neg_of_source h1 h3 hit
      omega
  · rcases hcase with ⟨h1, h3, -⟩ | ⟨h1, h3, -⟩
    · exact Or.inl fun l => hlab'.adj_nonneg_of_sink h1 h3 l.2
    · exact Or.inr fun l => hlab'.adj_nonpos_of_source h1 h3 l.2
  · exact ⟨D, inferInstance, inferInstance, Option E, inferInstance, P'.cut s, cutLab P' lab s,
      hP'.cut s, hss, hlab'.cut hs, sameExchangeType_cut hlab' hs ⟨lab s, his⟩ rfl⟩
  · exact ⟨D, inferInstance, inferInstance, Option E, inferInstance, P'.cut t, cutLab P' lab t,
      hP'.cut t, hst, hlab'.cut ht, sameExchangeType_cut hlab' ht ⟨lab t, hit⟩ rfl⟩

end DartPattern

end Surface

end

section

/-!
## Quantum cluster algebras of triangulated surfaces without interior vertices

Let `side : F → Fin 3 → E` label the sides of finitely many triangles so that no label is used
three times, every class of corners contains an end of a boundary side, and every component of
the dual graph meets two classes of corners.  Then every quantum seed whose principal part has
the exchange type of the skew-adjacency matrix of the labelling, restricted to the labels that
are not boundary labels, has its quantum cluster algebra equal to its quantum upper cluster
algebra.  This is the combinatorial form of Muller's theorem on the quantum cluster algebras of
marked surfaces with at least two marked points in each component.

The proof feeds the criterion of sinks and sources with the class of matrices of surface type.
-/

namespace Surface

open DartPattern

universe uF uE

/-- **Muller's theorem, combinatorial form.**  For a labelling of the sides of finitely many
triangles without interior vertex and with two vertices in every component, a quantum seed whose
principal part has the exchange type of the interior part of the skew-adjacency matrix has its
quantum cluster algebra equal to its quantum upper cluster algebra. -/
theorem clusterAlgebra_eq_upperClusterAlgebra_of_side {F : Type uF} {E : Type uE} [Fintype F]
    [DecidableEq E] (side : F → Fin 3 → E)
    (h0 : ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 → side q.1 q.2 = side r.1 r.2 →
      p = q ∨ q = r ∨ p = r)
    (h1 : ∀ c : F × Fin 3, ∃ (f : F) (k : Fin 3),
      (∃! p : F × Fin 3, side p.1 p.2 = side f k) ∧
      (Relation.EqvGen (CornerGlued side) (f, k) c ∨
        Relation.EqvGen (CornerGlued side) (f, k + 1) c))
    (h2 : ∀ f : F, ∃ (g g' : F) (k l : Fin 3), Relation.ReflTransGen (FaceLinked side) f g ∧
      Relation.ReflTransGen (FaceLinked side) f g' ∧
      ¬ Relation.EqvGen (CornerGlued side) (g, k) (g', l))
    {k : Type*} [CommRing k] {v : kˣ} {K : Type*} [DivisionRing K] [Algebra k K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} (A : Cluster.QuantumSeed v K ex)
    (hA : Cluster.SameExchangeType (A.B.submatrix (fun i : ex => (i : ι)) id)
      ((skewAdjacency side).submatrix
        (fun e : {e : E // ¬ ∃! p : F × Fin 3, side p.1 p.2 = e} => (e : E))
        (fun e => (e : E)))) :
    A.clusterAlgebra = A.upperClusterAlgebra := by
  classical
  have hP := noPuncture_ofSide side h0 h1
  have h2B := twoBdry_ofSide side h0 hP h2
  have hlab : IsLabelling (ofSide side h0) (fun p : F × Fin 3 => side p.1 p.2) := by
    intro d e
    constructor
    · intro h
      by_cases hed : e = d
      · exact Or.inl hed
      · exact Or.inr (sideTwin_eq_of side h0 hed h.symm).symm
    · rintro (rfl | rfl)
      · rfl
      · exact (side_sideTwin side d).symm
  have hadj : adj (ofSide side h0) (fun p : F × Fin 3 => side p.1 p.2) = skewAdjacency side := by
    ext i j
    simp only [adj, skewAdjacency, Matrix.of_apply, ofSide_nx]
    rw [Fintype.sum_prod_type]
    rfl
  obtain ⟨e, -⟩ := id hA
  let _ : Fintype {e : E // ¬ ∃! p : F × Fin 3, side p.1 p.2 = e} := Fintype.ofEquiv ex e
  have hST : SurfaceType.{uF, uE, uE} ((skewAdjacency side).submatrix
      (fun e : {e : E // ¬ ∃! p : F × Fin 3, side p.1 p.2 = e} => (e : E))
      (fun e : {e : E // ¬ ∃! p : F × Fin 3, side p.1 p.2 = e} => (e : E))) := by
    refine ⟨F × Fin 3, inferInstance, inferInstance, E, inferInstance, ofSide side h0,
      fun p => side p.1 p.2, hP, h2B, hlab, ?_⟩
    have h3 : intAdj (ofSide side h0) (fun p : F × Fin 3 => side p.1 p.2) =
        (skewAdjacency side).submatrix
          (fun e : {e : E // ¬ ∃! p : F × Fin 3, side p.1 p.2 = e} => (e : E))
          (fun e : {e : E // ¬ ∃! p : F × Fin 3, side p.1 p.2 = e} => (e : E)) := by
      change (adj (ofSide side h0) (fun p : F × Fin 3 => side p.1 p.2)).submatrix
        Subtype.val Subtype.val = _
      rw [hadj]
    rw [h3]
    exact Cluster.SameExchangeType.refl _
  exact Cluster.QuantumSeed.clusterAlgebra_eq_upperClusterAlgebra_of_criterion_of_le
    (fun _ S' => S'.clusterAlgebra_le_upperClusterAlgebra)
    (fun _ _ _ X => SurfaceType.{uF, uE, uE} X)
    (fun _ _ _ _ hX hX0 => hX.exists_sink_or_source hX0) _ hST A hA.symm

end Surface

end
