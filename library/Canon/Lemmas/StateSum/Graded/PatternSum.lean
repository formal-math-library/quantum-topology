/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.Graded.Positional
import Canon.Lemmas.StateSum.Pattern
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

/-!
# A side of a pattern as a positional sum

Let the faces of a complex be the sets of the five vertices that do not contain the vertices in
`P`, so that its tetrahedra are the facets of the side `P`.  Its positional sum, for weights that
freeze the outer edges and triangles and give the inner edges their labels of prescribed degrees,
is the sum of this side.

## Main results

* `StateSum.positionalSum_eq_sum_facets`: the positional sum as a sum over functions on pairs.
* `StateSum.positionalSum_eq_sideSum`: with frozen outer weights it is the sum of the side.
-/

open PreAbstractSimplicialComplex Finset

namespace StateSum

variable {k : Type*} [Field k] {J I₀ : Type*}

/-- The pairs of vertices that name the edges of the side `P`. -/
def sidePairs (P : Finset (Fin 5)) : Finset (Fin 5 × Fin 5) :=
  univ.filter fun x => x.1 < x.2 ∧ x ∉ sideEdges Pᶜ

/-- The pairs of vertices that name the triangles of the side `P`. -/
def sideTriangleNames (P : Finset (Fin 5)) : Finset (Fin 5 × Fin 5) :=
  univ.filter fun x => x.1 < x.2 ∧ x ∉ sideTriangles Pᶜ

variable {P : Finset (Fin 5)}

/-- Inclusions of sets of vertices may be read among numbers. -/
theorem val_finset_subset_iff {u : Finset (Fin 5)} :
    P.map Fin.valEmbedding ⊆ u.map Fin.valEmbedding ↔ P ⊆ u :=
  Finset.map_subset_map

/-- The vertices of a named triangle increase. -/
theorem triangleVertex_strictMono :
    ∀ x : Fin 5 × Fin 5, x.1 < x.2 →
      triangleVertex x 0 < triangleVertex x 1 ∧ triangleVertex x 1 < triangleVertex x 2 := by
  decide

/-- A named triangle has the vertices outside its pair. -/
theorem exists_triangleVertex_iff :
    ∀ x : Fin 5 × Fin 5, x.1 < x.2 → ∀ a : Fin 5,
      a ∈ ({triangleVertex x 0, triangleVertex x 1, triangleVertex x 2} : Finset (Fin 5)) ↔
        a ≠ x.1 ∧ a ≠ x.2 := by
  decide

/-- Every increasing triple is named by a pair. -/
theorem exists_pair_triangleVertex_eq :
    ∀ u v w : Fin 5, u < v → v < w → ∃ x : Fin 5 × Fin 5, x.1 < x.2 ∧
      triangleVertex x 0 = u ∧ triangleVertex x 1 = v ∧ triangleVertex x 2 = w := by
  decide

/-- Every increasing quadruple is a facet of the simplex on five vertices. -/
theorem exists_succAbove_eq_four {u v w z : Fin 5} (huv : u < v) (hvw : v < w) (hwz : w < z) :
    ∃ a : Fin 5, a.succAbove 0 = u ∧ a.succAbove 1 = v ∧ a.succAbove 2 = w ∧ a.succAbove 3 = z := by
  have key : ∀ u v w z : Fin 5, (u < v ∧ v < w ∧ w < z) →
      ∃ a : Fin 5, (a.succAbove 0, a.succAbove 1, a.succAbove 2, a.succAbove 3) = (u, v, w, z) := by
    decide
  obtain ⟨a, ha⟩ := key u v w z ⟨huv, hvw, hwz⟩
  simp only [Prod.mk.injEq] at ha
  exact ⟨a, ha⟩

/-- The triangles of a facet, as named by the pairs of missing vertices. -/
theorem triangleVertex_pair (p : Fin 5) (i : Fin 4) (j : Fin 3) :
    triangleVertex (min p (p.succAbove i), max p (p.succAbove i)) j =
      p.succAbove (i.succAbove j) := by
  revert p i j
  decide

/-- The pair that names a triangle of a facet increases. -/
theorem pair_lt : ∀ (p : Fin 5) (i : Fin 4), min p (p.succAbove i) < max p (p.succAbove i) := by
  decide

/-- A facet of the side carries only triangles of the side. -/
theorem pair_mem_sideTriangleNames {p : Fin 5} (hp : p ∈ P) (i : Fin 4) :
    (min p (p.succAbove i), max p (p.succAbove i)) ∈ sideTriangleNames P := by
  refine mem_filter.2 ⟨mem_univ _, pair_lt p i, fun h => ?_⟩
  obtain ⟨-, -, h1, h2⟩ := mem_filter.1 h
  rcases le_total p (p.succAbove i) with hle | hle
  · rw [min_eq_left hle] at h1
    exact mem_compl.1 h1 hp
  · rw [max_eq_left hle] at h2
    exact mem_compl.1 h2 hp

/-- A sum over the functions on a finite set, extended by a given function, is a sum over all
functions that agree with the given one off the set. -/
theorem sum_extend_eq_sum_piFinset {X A M : Type*} [Fintype X] [DecidableEq X] [Fintype A]
    [AddCommMonoid M] (E : Finset X) (f₀ : X → A) (F : (X → A) → M) :
    ∑ f : E → A, F (fun x => if h : x ∈ E then f ⟨x, h⟩ else f₀ x) =
      ∑ l ∈ Fintype.piFinset (fun x => if x ∈ E then univ else {f₀ x}), F l := by
  refine sum_bij' (fun f _ x => if h : x ∈ E then f ⟨x, h⟩ else f₀ x) (fun l _ x => l x.1)
    (fun f _ => Fintype.mem_piFinset.2 fun x => ?_) (fun _ _ => mem_univ _) (fun f _ => ?_)
    (fun l hl => ?_) (fun _ _ => rfl)
  · by_cases h : x ∈ E <;> simp [h]
  · funext x
    simp [x.2]
  · funext x
    by_cases h : x ∈ E
    · simp [h]
    · simp only [dif_neg h]
      have := Fintype.mem_piFinset.1 hl x
      rw [if_neg h, mem_singleton] at this
      exact this.symm

/-- Weights that confine the values to sets on some points and to given values on the others. -/
theorem sum_piFinset_mul_prod {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A]
    {E I : Finset X} (hI : I ⊆ E) {S : X → Finset A} {f₀ : X → A} {w : X → A → k} {u : X → A → k}
    (hin : ∀ x ∈ I, ∀ j, w x j ≠ 0 → j ∈ S x) (hu : ∀ x ∈ I, ∀ j ∈ S x, w x j = u x j)
    (hout : ∀ x ∈ E, x ∉ I → ∀ j, w x j ≠ 0 → j = f₀ x) (hone : ∀ x ∈ E, x ∉ I → w x (f₀ x) = 1)
    (F : (X → A) → k) :
    ∑ l ∈ Fintype.piFinset (fun x => if x ∈ E then univ else {f₀ x}),
        F l * ∏ x ∈ E, w x (l x) =
      ∑ l ∈ Fintype.piFinset (fun x => if x ∈ I then S x else {f₀ x}),
        F l * ∏ x ∈ I, u x (l x) := by
  classical
  have hsub : Fintype.piFinset (fun x => if x ∈ I then S x else {f₀ x}) ⊆
      Fintype.piFinset (fun x => if x ∈ E then univ else {f₀ x}) := fun l hl =>
    Fintype.mem_piFinset.2 fun x => by
      have h := Fintype.mem_piFinset.1 hl x
      by_cases hE : x ∈ E
      · simp [hE]
      · rw [if_neg (fun h' => hE (hI h'))] at h
        simpa [hE] using h
  rw [← sum_subset hsub fun l hl hl' => ?_]
  · refine sum_congr rfl fun l hl => congrArg _ ?_
    have h := Fintype.mem_piFinset.1 hl
    rw [← prod_subset hI fun x hE hx => ?_]
    · exact prod_congr rfl fun x hx => hu x hx _ (by simpa [hx] using h x)
    · have h' : l x = f₀ x := by simpa [hx] using h x
      rw [h', hone x hE hx]
  · simp only [Fintype.mem_piFinset, not_forall] at hl'
    obtain ⟨x, hx⟩ := hl'
    have hE : x ∈ E := by
      by_contra hE
      have h := Fintype.mem_piFinset.1 hl x
      rw [if_neg hE] at h
      exact hx (by rwa [if_neg fun h' => hE (hI h')])
    rw [prod_eq_zero hE, mul_zero]
    by_contra hw
    by_cases hxI : x ∈ I
    · exact hx (by rw [if_pos hxI]; exact hin x hxI _ hw)
    · exact hx (by rw [if_neg hxI, mem_singleton]; exact hout x hE hxI _ hw)

variable [Fintype J] [Fintype I₀] {L : PreAbstractSimplicialComplex ℕ}
  {O : Set (Fin 4 → ℕ)} {σ : Bool}

/-- **The positional sum on a side as a sum over functions on pairs of vertices.** -/
theorem positionalSum_eq_sum_facets
    (hL : ∀ t : Finset ℕ, t ∈ L.faces ↔
      t.Nonempty ∧ t ⊆ range 5 ∧ ¬ P.map Fin.valEmbedding ⊆ t)
    (hO : ∀ a ∈ P, Fin.val ∘ a.succAbove ∈ O ↔ xor σ (decide (Even (a : ℕ))) = true)
    (gp gn : TetWeights k J I₀) (de : ℕ → ℕ → J → k) (wt : ℕ → ℕ → ℕ → I₀ → k)
    (ℓ : Fin 5 × Fin 5 → J) (s : Fin 5 × Fin 5 → I₀) :
    positionalSum gp gn ∅ de wt L O =
      ∑ l ∈ Fintype.piFinset (fun x => if x ∈ sidePairs P then univ else {ℓ x}),
        (∑ r ∈ Fintype.piFinset (fun x => if x ∈ sideTriangleNames P then univ else {s x}),
          (∏ p ∈ P, facetWeight gp gn σ p l r) *
            ∏ x ∈ sideTriangleNames P, wt (triangleVertex x 0) (triangleVertex x 1)
              (triangleVertex x 2) (r x)) *
          ∏ x ∈ sidePairs P, de x.1 x.2 (l x) := by
  classical
  have hedge : ∀ {x : Fin 5 × Fin 5}, x ∈ sidePairs P →
      (x.1 : ℕ) < x.2 ∧ ({(x.1 : ℕ), (x.2 : ℕ)} : Finset ℕ) ∈ L.faces := fun {x} hx => by
    obtain ⟨-, hlt, hx⟩ := mem_filter.1 hx
    refine ⟨hlt, (hL _).2 ⟨by simp, ?_, ?_⟩⟩
    · simp [insert_subset_iff, x.1.isLt, x.2.isLt]
    · rw [show ({(x.1 : ℕ), (x.2 : ℕ)} : Finset ℕ) = ({x.1, x.2} : Finset (Fin 5)).map
        Fin.valEmbedding by simp, val_finset_subset_iff]
      intro h
      exact hx (mem_filter.2 ⟨mem_univ _, hlt, by rwa [compl_compl]⟩)
  let eE : {x // x ∈ sidePairs P} → L.OrdEdge := fun x => ⟨((x.1.1 : ℕ), (x.1.2 : ℕ)), hedge x.2⟩
  have hEb : Function.Bijective eE := by
    refine ⟨fun x y h => ?_, fun e => ?_⟩
    · have h' := congrArg Subtype.val h
      simp only [eE, Prod.mk.injEq] at h'
      exact Subtype.ext (Prod.ext (Fin.ext h'.1) (Fin.ext h'.2))
    · obtain ⟨⟨u, v⟩, huv, hf⟩ := e
      obtain ⟨-, hsub, hP⟩ := (hL _).1 hf
      have hu : u < 5 := mem_range.1 (hsub (by simp))
      have hv : v < 5 := mem_range.1 (hsub (by simp))
      refine ⟨⟨(⟨u, hu⟩, ⟨v, hv⟩), mem_filter.2 ⟨mem_univ _, huv, fun h => hP ?_⟩⟩, rfl⟩
      obtain ⟨-, -, h⟩ := mem_filter.1 h
      rw [compl_compl] at h
      have h' := (val_finset_subset_iff).2 h
      simpa using h'
  have htri : ∀ {x : Fin 5 × Fin 5}, x ∈ sideTriangleNames P →
      (triangleVertex x 0 : ℕ) < triangleVertex x 1 ∧
      (triangleVertex x 1 : ℕ) < triangleVertex x 2 ∧ ({(triangleVertex x 0 : ℕ),
        (triangleVertex x 1 : ℕ), (triangleVertex x 2 : ℕ)} : Finset ℕ) ∈ L.faces :=
      fun {x} hx => by
    obtain ⟨-, hlt, hx⟩ := mem_filter.1 hx
    refine ⟨(triangleVertex_strictMono x hlt).1, (triangleVertex_strictMono x hlt).2,
      (hL _).2 ⟨by simp, ?_, ?_⟩⟩
    · simp [insert_subset_iff, (triangleVertex x 0).isLt, (triangleVertex x 1).isLt,
        (triangleVertex x 2).isLt]
    · rw [show ({(triangleVertex x 0 : ℕ), (triangleVertex x 1 : ℕ), (triangleVertex x 2 : ℕ)} :
          Finset ℕ) = ({triangleVertex x 0, triangleVertex x 1, triangleVertex x 2} :
          Finset (Fin 5)).map Fin.valEmbedding by simp, val_finset_subset_iff]
      intro h
      refine hx (mem_filter.2 ⟨mem_univ _, hlt, mem_compl.2 fun h' => ?_, mem_compl.2 fun h' => ?_⟩)
      · exact ((exists_triangleVertex_iff x hlt _).1 (h h')).1 rfl
      · exact ((exists_triangleVertex_iff x hlt _).1 (h h')).2 rfl
  let eT : {x // x ∈ sideTriangleNames P} → L.OrdTriangle := fun x =>
    ⟨((triangleVertex x.1 0 : ℕ), (triangleVertex x.1 1 : ℕ), (triangleVertex x.1 2 : ℕ)),
      htri x.2⟩
  have hTb : Function.Bijective eT := by
    refine ⟨fun x y h => ?_, fun t => ?_⟩
    · have h' := congrArg Subtype.val h
      simp only [eT, Prod.mk.injEq, Fin.val_inj] at h'
      have key : ∀ a b : Fin 5 × Fin 5, a.1 < a.2 → b.1 < b.2 →
          triangleVertex a 0 = triangleVertex b 0 → triangleVertex a 1 = triangleVertex b 1 →
          triangleVertex a 2 = triangleVertex b 2 → a = b := by decide
      exact Subtype.ext (key _ _ (mem_filter.1 x.2).2.1 (mem_filter.1 y.2).2.1 h'.1 h'.2.1 h'.2.2)
    · obtain ⟨⟨u, v, w⟩, huv, hvw, hf⟩ := t
      obtain ⟨-, hsub, hP⟩ := (hL _).1 hf
      have hu : u < 5 := mem_range.1 (hsub (by simp))
      have hv : v < 5 := mem_range.1 (hsub (by simp))
      have hw : w < 5 := mem_range.1 (hsub (by simp))
      obtain ⟨x, hlt, h0, h1, h2⟩ := exists_pair_triangleVertex_eq ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ huv hvw
      refine ⟨⟨x, mem_filter.2 ⟨mem_univ _, hlt, fun h => hP fun a ha => ?_⟩⟩,
        Subtype.ext (by simp [eT, h0, h1, h2])⟩
      obtain ⟨b, hb, rfl⟩ := mem_map.1 ha
      obtain ⟨-, -, h1', h2'⟩ := mem_filter.1 h
      have hm : b ∈ ({triangleVertex x 0, triangleVertex x 1, triangleVertex x 2} :
          Finset (Fin 5)) := (exists_triangleVertex_iff x hlt b).2
        ⟨fun h => mem_compl.1 h1' (h ▸ hb), fun h => mem_compl.1 h2' (h ▸ hb)⟩
      rw [h0, h1, h2] at hm
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> simp
  have htet : ∀ {p : Fin 5}, p ∈ P → (p.succAbove 0 : ℕ) < p.succAbove 1 ∧
      (p.succAbove 1 : ℕ) < p.succAbove 2 ∧ (p.succAbove 2 : ℕ) < p.succAbove 3 ∧
      ({(p.succAbove 0 : ℕ), (p.succAbove 1 : ℕ), (p.succAbove 2 : ℕ), (p.succAbove 3 : ℕ)} :
        Finset ℕ) ∈ L.faces := fun {p} hp => by
    have hm := p.strictMono_succAbove
    refine ⟨hm (by decide), hm (by decide), hm (by decide), (hL _).2 ⟨by simp, ?_, fun h => ?_⟩⟩
    · simp [insert_subset_iff, (p.succAbove 0).isLt, (p.succAbove 1).isLt, (p.succAbove 2).isLt,
        (p.succAbove 3).isLt]
    · have h' := h (mem_map_of_mem _ hp)
      simp only [mem_insert, mem_singleton, Fin.valEmbedding_apply, Fin.val_inj] at h'
      rcases h' with h' | h' | h' | h' <;> exact Fin.succAbove_ne _ _ h'.symm
  let eσ : {p // p ∈ P} → L.OrdTetrahedron := fun p =>
    ⟨((p.1.succAbove 0 : ℕ), (p.1.succAbove 1 : ℕ), (p.1.succAbove 2 : ℕ),
      (p.1.succAbove 3 : ℕ)), htet p.2⟩
  have hσb : Function.Bijective eσ := by
    refine ⟨fun x y h => ?_, fun σ => ?_⟩
    · have h' := congrArg Subtype.val h
      simp only [eσ, Prod.mk.injEq, Fin.val_inj] at h'
      exact Subtype.ext (Fin.succAbove_left_injective (funext fun i => by
        fin_cases i
        · exact h'.1
        · exact h'.2.1
        · exact h'.2.2.1
        · exact h'.2.2.2))
    · obtain ⟨⟨u, v, w, z⟩, huv, hvw, hwz, hf⟩ := σ
      obtain ⟨-, hsub, hP⟩ := (hL _).1 hf
      have hu : u < 5 := mem_range.1 (hsub (by simp))
      have hv : v < 5 := mem_range.1 (hsub (by simp))
      have hw : w < 5 := mem_range.1 (hsub (by simp))
      have hz : z < 5 := mem_range.1 (hsub (by simp))
      obtain ⟨p, h0, h1, h2, h3⟩ :=
        exists_succAbove_eq_four (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) (w := ⟨w, hw⟩) (z := ⟨z, hz⟩)
          huv hvw hwz
      refine ⟨⟨p, ?_⟩, Subtype.ext (by simp [eσ, h0, h1, h2, h3])⟩
      by_contra hp
      refine hP fun a ha => ?_
      obtain ⟨b, hb, rfl⟩ := mem_map.1 ha
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (fun h => hp (h ▸ hb) : b ≠ p)
      fin_cases i <;> simp_all [← hi]
  have hfS : Finite L.OrdTetrahedron := Finite.of_surjective _ hσb.2
  have hfE : Finite L.OrdEdge := Finite.of_surjective _ hEb.2
  have hfT : Finite L.OrdTriangle := Finite.of_surjective _ hTb.2
  have := Fintype.ofFinite L.OrdEdge
  have := Fintype.ofFinite L.OrdTriangle
  have := Fintype.ofFinite L.OrdTetrahedron
  unfold positionalSum
  rw [finsum_eq_sum_of_fintype,
    ← (Equiv.arrowCongr (Equiv.ofBijective eE hEb) (Equiv.refl J)).sum_comp,
    ← sum_extend_eq_sum_piFinset]
  refine Fintype.sum_congr _ _ fun f => ?_
  have hlab : ∀ (e : L.OrdEdge) (x : Fin 5 × Fin 5), e.1 = ((x.1 : ℕ), (x.2 : ℕ)) →
      (Equiv.arrowCongr (Equiv.ofBijective eE hEb) (Equiv.refl J)) f e =
        if h : x ∈ sidePairs P then f ⟨x, h⟩ else ℓ x := by
    intro e x hx
    obtain ⟨y, rfl⟩ := hEb.2 e
    simp only [eE, Prod.mk.injEq, Fin.val_inj] at hx
    obtain rfl : y.1 = x := Prod.ext hx.1 hx.2
    rw [dif_pos y.2]
    simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply]
    exact congrArg f ((Equiv.ofBijective eE hEb).symm_apply_apply y)
  congr 1
  · rw [finsum_eq_sum_of_fintype,
      ← (Equiv.arrowCongr (Equiv.ofBijective eT hTb) (Equiv.refl I₀)).sum_comp,
      ← sum_extend_eq_sum_piFinset]
    refine Fintype.sum_congr _ _ fun r => ?_
    have hst : ∀ (t : L.OrdTriangle) (x : Fin 5 × Fin 5), x ∈ sideTriangleNames P →
        t.1 = ((triangleVertex x 0 : ℕ), (triangleVertex x 1 : ℕ), (triangleVertex x 2 : ℕ)) →
        (Equiv.arrowCongr (Equiv.ofBijective eT hTb) (Equiv.refl I₀)) r t =
          if h : x ∈ sideTriangleNames P then r ⟨x, h⟩ else s x := by
      intro t x hx hxt
      obtain rfl : t = eT ⟨x, hx⟩ := Subtype.ext hxt
      rw [dif_pos hx]
      simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply]
      exact congrArg r ((Equiv.ofBijective eT hTb).symm_apply_apply _)
    congr 1
    · rw [finprod_eq_prod_of_fintype, ← (Equiv.ofBijective eσ hσb).prod_comp,
        ← prod_coe_sort P]
      refine Fintype.prod_congr _ _ fun p => ?_
      have hO' : (eσ p).toFun ∈ O ↔ xor σ (decide (Even ((p : Fin 5) : ℕ))) = true := by
        rw [← hO p.1 p.2]
        congr! 1
        funext i
        fin_cases i <;> rfl
      simp only [Equiv.ofBijective_apply, Set.mem_empty_iff_false, exists_false, if_false,
        tetScalar, facetWeight, hO']
      rw [hlab _ (p.1.succAbove 0, p.1.succAbove 1) rfl,
        hlab _ (p.1.succAbove 0, p.1.succAbove 2) rfl,
        hlab _ (p.1.succAbove 1, p.1.succAbove 2) rfl,
        hlab _ (p.1.succAbove 2, p.1.succAbove 3) rfl,
        hlab _ (p.1.succAbove 1, p.1.succAbove 3) rfl,
        hlab _ (p.1.succAbove 0, p.1.succAbove 3) rfl,
        hst (eσ p).face0 _ (pair_mem_sideTriangleNames p.2 0) (by
          simp only [triangleVertex_pair]; rfl),
        hst (eσ p).face1 _ (pair_mem_sideTriangleNames p.2 1) (by
          simp only [triangleVertex_pair]; rfl),
        hst (eσ p).face2 _ (pair_mem_sideTriangleNames p.2 2) (by
          simp only [triangleVertex_pair]; rfl),
        hst (eσ p).face3 _ (pair_mem_sideTriangleNames p.2 3) (by
          simp only [triangleVertex_pair]; rfl)]
    · rw [finprod_eq_prod_of_fintype, ← (Equiv.ofBijective eT hTb).prod_comp,
        ← prod_coe_sort (sideTriangleNames P)]
      refine Fintype.prod_congr _ _ fun x => ?_
      rw [Equiv.ofBijective_apply, hst (eT x) x.1 x.2 rfl]
  · rw [finprod_eq_prod_of_fintype, ← (Equiv.ofBijective eE hEb).prod_comp,
      ← prod_coe_sort (sidePairs P)]
    refine Fintype.prod_congr _ _ fun x => ?_
    rw [Equiv.ofBijective_apply, hlab (eE x) x.1 rfl]

/-- The inner edges of a side are edges of the side. -/
theorem sideEdges_subset_sidePairs :
    sideEdges P ⊆ sidePairs P := by
  intro x hx
  obtain ⟨-, hlt, hB⟩ := mem_filter.1 hx
  refine mem_filter.2 ⟨mem_univ _, hlt, fun h => ?_⟩
  obtain ⟨-, -, hA⟩ := mem_filter.1 h
  rw [compl_compl] at hA
  have huniv : (univ : Finset (Fin 5)) ⊆ {x.1, x.2} := by
    rw [← union_compl P]
    exact union_subset hA hB
  exact absurd ((card_le_card huniv).trans card_le_two) (by simp)

/-- The inner triangles of a side are triangles of the side. -/
theorem sideTriangles_subset_sideTriangleNames : sideTriangles P ⊆ sideTriangleNames P := by
  intro x hx
  obtain ⟨-, hlt, h1, -⟩ := mem_filter.1 hx
  exact mem_filter.2 ⟨mem_univ _, hlt, fun h => mem_compl.1 (mem_filter.1 h).2.2.1 h1⟩

variable {G : Type*}

/-- **The sum of a side is a positional sum**: the weights of the inner edges confine their
labels to the degrees and are those of `d` there, the states of the inner triangles are free,
and the other edges and triangles are frozen. -/
theorem positionalSum_eq_sideSum
    (hL : ∀ t : Finset ℕ, t ∈ L.faces ↔
      t.Nonempty ∧ t ⊆ range 5 ∧ ¬ P.map Fin.valEmbedding ⊆ t)
    (hO : ∀ a ∈ P, Fin.val ∘ a.succAbove ∈ O ↔ xor σ (decide (Even (a : ℕ))) = true)
    (gp gn : TetWeights k J I₀) (col : G → Finset J) (d : J → k) (c : k)
    (g : Fin 5 → Fin 5 → G) (ℓ : Fin 5 × Fin 5 → J) (s : Fin 5 × Fin 5 → I₀)
    {de : ℕ → ℕ → J → k} {wt : ℕ → ℕ → ℕ → I₀ → k}
    (hin : ∀ x ∈ sideEdges P, ∀ j, de x.1 x.2 j ≠ 0 → j ∈ col (g x.1 x.2))
    (hd : ∀ x ∈ sideEdges P, ∀ j ∈ col (g x.1 x.2), de x.1 x.2 j = d j)
    (hout : ∀ x ∈ sidePairs P, x ∉ sideEdges P → ∀ j, de x.1 x.2 j ≠ 0 → j = ℓ x)
    (hone : ∀ x ∈ sidePairs P, x ∉ sideEdges P → de x.1 x.2 (ℓ x) = 1)
    (htin : ∀ x ∈ sideTriangles P, ∀ i,
      wt (triangleVertex x 0) (triangleVertex x 1) (triangleVertex x 2) i = 1)
    (htout : ∀ x ∈ sideTriangleNames P, x ∉ sideTriangles P → ∀ i,
      wt (triangleVertex x 0) (triangleVertex x 1) (triangleVertex x 2) i ≠ 0 → i = s x)
    (htone : ∀ x ∈ sideTriangleNames P, x ∉ sideTriangles P →
      wt (triangleVertex x 0) (triangleVertex x 1) (triangleVertex x 2) (s x) = 1) :
    sideSum gp gn col (fun _ _ _ => univ) d c σ g P ℓ s =
      (if P.card = 4 then c⁻¹ else 1) * positionalSum gp gn ∅ de wt L O := by
  rw [positionalSum_eq_sum_facets hL hO gp gn de wt ℓ s, sideSum,
    sum_piFinset_mul_prod sideEdges_subset_sidePairs
      (S := fun x => col (g x.1 x.2)) (w := fun x => de x.1 x.2) (u := fun _ => d) hin hd hout
      hone]
  refine congrArg _ (sum_congr rfl fun l _ => ?_)
  rw [mul_comm, sum_piFinset_mul_prod sideTriangles_subset_sideTriangleNames
    (S := fun _ => univ) (u := fun _ _ => 1) (fun _ _ j _ => mem_univ j)
    (fun x hx i _ => htin x hx i) htout htone]
  simp

end StateSum
