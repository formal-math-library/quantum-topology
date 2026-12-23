import Canon.Other.Proofs.Lemmas.Manifold.Torsion.DualEdgeSurface
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.LocalChains

/-!
# Wedges of tetrahedra round an edge

For singular tetrahedra glued along triangles with signs that make a cycle, the tetrahedra spanned
by a point in each tetrahedron round an edge, a point in each triangle there and two points on
either side of a point `q` of the edge agree with the cycle modulo the chains missing `q`. Their
boundary is the difference of the cones from the two points on the loop of segments round the
edge.

## Main definitions

* `Canon.dualEdgeWeight`: the sign and weight of a tetrahedron and one of its triangles at the edge.
* `Canon.dualEdgeWedge`, `Canon.dualEdgeCone`, `Canon.dualEdgeLoop`.

## Main results

* `Canon.singularBoundary_dualEdgeWedge`, `Canon.singularBoundary_dualEdgeCone`
* `Canon.isNullAway_sum_sub_dualEdgeWedge`
* `Canon.evalChain_dualEdgeLoop`
-/

noncomputable section

open Finset

namespace Canon

variable {X : Type} [TopologicalSpace X] {ι κ E : Type*} [Fintype ι] [DecidableEq E]

/-- The affine simplex with given vertices inside a singular simplex, as a chain. -/
def affinePiece {n m : ℕ} (σ : SingularSimplex X n) (v : Fin (m + 1) → ClosedSimplex n) :
    singularChains X m :=
  SingularSimplex.toChain (σ.comp (affineSimplex v))

theorem singularBoundary_affinePiece {n m : ℕ} (σ : SingularSimplex X n)
    (v : Fin (m + 2) → ClosedSimplex n) :
    singularBoundary X m (affinePiece σ v) =
      ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • affinePiece σ (v ∘ i.succAbove) := by
  rw [affinePiece, singularBoundary_toChain]
  refine sum_congr rfl fun i _ => ?_
  congr 2
  rw [← affineSimplex_face v i]
  rfl

theorem sum_zsmul_coeff {A J : Type*} [AddCommGroup A] (s : Finset J) (a : J → ℤ) (x : A) :
    (∑ j ∈ s, a j) • x = ∑ j ∈ s, a j • x :=
  sum_smul

/-- The boundary of a cone inside a simplex. -/
theorem singularBoundary_affinePiece_cons {n m : ℕ} (σ : SingularSimplex X n) (P : ClosedSimplex n)
    (v : Fin (m + 2) → ClosedSimplex n) :
    singularBoundary X (m + 1) (affinePiece σ (Fin.cons P v)) = affinePiece σ v -
      ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • affinePiece σ (Fin.cons P (v ∘ i.succAbove)) := by
  rw [singularBoundary_affinePiece, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_zsmul,
    Fin.succAbove_zero, Fin.cons_comp_succ, sub_eq_add_neg, ← sum_neg_distrib]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  rw [Fin.val_succ, pow_succ, mul_neg_one, neg_zsmul]
  congr 3
  funext l
  refine Fin.cases ?_ (fun l => ?_) l <;> simp

/-- The boundary of a double cone inside a simplex. -/
theorem singularBoundary_affinePiece_cons_cons {n m : ℕ} (σ : SingularSimplex X n)
    (P R : ClosedSimplex n) (v : Fin (m + 2) → ClosedSimplex n) :
    singularBoundary X (m + 2) (affinePiece σ (Fin.cons P (Fin.cons R v))) =
      affinePiece σ (Fin.cons R v) - affinePiece σ (Fin.cons P v) +
        ∑ i : Fin (m + 2),
          (-1 : ℤ) ^ (i : ℕ) • affinePiece σ (Fin.cons P (Fin.cons R (v ∘ i.succAbove))) := by
  rw [singularBoundary_affinePiece_cons, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_zsmul,
    Fin.succAbove_zero, Fin.cons_comp_succ]
  have h : ∀ i : Fin (m + 2), Fin.cons R v ∘ i.succ.succAbove = Fin.cons R (v ∘ i.succAbove) :=
    fun i => funext fun l => by refine Fin.cases ?_ (fun l => ?_) l <;> simp
  simp only [h, Fin.val_succ, pow_succ, mul_neg_one, neg_zsmul, sum_neg_distrib]
  abel

theorem affinePiece_face {n m : ℕ} (σ : SingularSimplex X (n + 1)) (k : Fin (n + 2))
    (v : Fin (m + 1) → ClosedSimplex n) :
    affinePiece σ (stdSimplex.map k.succAbove ∘ v) = affinePiece (σ.face k) v := by
  refine congrArg SingularSimplex.toChain (ContinuousMap.ext fun t => congrArg σ ?_)
  show affineSimplex _ t = stdSimplex.map k.succAbove (affineSimplex v t)
  rw [map_eq_affineSimplex, affineSimplex_affineSimplex]
  congr 2
  funext i
  exact map_eq_affineSimplex k.succAbove (v i)

variable (n : ι → ℤ) (φ : ι → Fin 4 → κ) (φ' : κ → Fin 3 → E) (e : E)

/-- The weight at the edge `e` of a tetrahedron with one of its triangles. -/
def dualEdgeWeight (t : ι) (k : Fin 4) : ℤ :=
  (-1) ^ (k : ℕ) * n t * ∑ j : Fin 3, if φ' (φ t k) j = e then (-1) ^ (j : ℕ) else 0

variable {n φ φ' e}

omit [Fintype ι] in
theorem edgeWeight_eq_zero {t : ι} {k : Fin 4} (h : ∀ j, φ' (φ t k) j ≠ e) :
    dualEdgeWeight n φ φ' e t k = 0 := by
  simp [dualEdgeWeight, h]

omit [Fintype ι] in
/-- The weights of one tetrahedron cancel. -/
theorem sum_dualEdgeWeight (hdd : ∀ t, ∑ k : Fin 4, (-1) ^ (k : ℕ) *
      ∑ j : Fin 3, (if φ' (φ t k) j = e then (-1) ^ (j : ℕ) else (0 : ℤ)) = 0) (t : ι) :
    ∑ k, dualEdgeWeight n φ φ' e t k = 0 := by
  calc ∑ k, dualEdgeWeight n φ φ' e t k = n t * ∑ k : Fin 4, (-1) ^ (k : ℕ) *
        ∑ j : Fin 3, (if φ' (φ t k) j = e then (-1) ^ (j : ℕ) else (0 : ℤ)) := by
        rw [mul_sum]
        exact sum_congr rfl fun k _ => by simp only [dualEdgeWeight]; ring
    _ = 0 := by rw [hdd, mul_zero]

variable [Fintype κ] [DecidableEq κ]

/-- What is attached to triangles cancels when weighted over the tetrahedra. -/
theorem sum_smul_face_eq_zero {A : Type*} [AddCommGroup A]
    (hcyc : ∀ F, ∑ t, ∑ k : Fin 4, (if φ t k = F then (-1) ^ (k : ℕ) * n t else 0) = 0)
    (Y : κ → A) : ∑ t, ∑ k : Fin 4, ((-1 : ℤ) ^ (k : ℕ) * n t) • Y (φ t k) = 0 := by
  calc ∑ t, ∑ k : Fin 4, ((-1 : ℤ) ^ (k : ℕ) * n t) • Y (φ t k)
      = ∑ F, (∑ t, ∑ k : Fin 4, if φ t k = F then (-1 : ℤ) ^ (k : ℕ) * n t else 0) • Y F := by
        simp only [sum_smul, ite_smul, zero_smul]
        symm
        rw [sum_comm]
        refine sum_congr rfl fun t _ => ?_
        rw [sum_comm]
        simp
    _ = 0 := by simp [hcyc]

variable (n φ φ' e) (σ : ι → SingularSimplex X 3) (T : ι → ClosedSimplex 3)
  (f : κ → ClosedSimplex 2) (u : ι → Fin 2 → Fin 4)

/-- The segments from the points in the tetrahedra to those in the triangles round the edge. -/
def dualEdgeLoop : singularChains X 1 :=
  ∑ t, ∑ k, dualEdgeWeight n φ φ' e t k •
    affinePiece (σ t) ![T t, stdSimplex.map k.succAbove (f (φ t k))]

/-- The cone on the loop from a point of the edge. -/
def dualEdgeCone (P : ClosedSimplex 1) : singularChains X 2 :=
  ∑ t, ∑ k, dualEdgeWeight n φ φ' e t k •
    affinePiece (σ t) ![T t, stdSimplex.map k.succAbove (f (φ t k)), stdSimplex.map (u t) P]

/-- The tetrahedra on the loop and two points of the edge. -/
def dualEdgeWedge (P Q : ClosedSimplex 1) : singularChains X 3 :=
  ∑ t, ∑ k, dualEdgeWeight n φ φ' e t k • affinePiece (σ t)
    ![T t, stdSimplex.map k.succAbove (f (φ t k)), stdSimplex.map (u t) P,
      stdSimplex.map (u t) Q]

variable {n φ φ' e σ T f u} {ρ : κ → SingularSimplex X 2}
  (hσ : ∀ t k, (σ t).face k = ρ (φ t k))
  (hcyc : ∀ F, ∑ t, ∑ k : Fin 4, (if φ t k = F then (-1) ^ (k : ℕ) * n t else 0) = 0)
  (hdd : ∀ t, ∑ k : Fin 4, (-1) ^ (k : ℕ) *
    ∑ j : Fin 3, (if φ' (φ t k) j = e then (-1) ^ (j : ℕ) else (0 : ℤ)) = 0)
  (hu : ∀ t k j, φ' (φ t k) j = e → k.succAbove ∘ j.succAbove = u t)

omit hσ hu in
include hcyc in
/-- Parts depending on the triangles and their edges at `e` only cancel. -/
theorem sum_dualEdgeWeight_smul_face {A : Type*} [AddCommGroup A] (Z : ι → Fin 4 → A)
    (Y : κ → Fin 3 → A) (h : ∀ t k j, φ' (φ t k) j = e → Z t k = Y (φ t k) j) :
    ∑ t, ∑ k, dualEdgeWeight n φ φ' e t k • Z t k = 0 := by
  refine Eq.trans (sum_congr rfl fun t _ => sum_congr rfl fun k _ => ?_)
    (sum_smul_face_eq_zero hcyc fun F =>
      ∑ j : Fin 3, if φ' F j = e then ((-1 : ℤ) ^ (j : ℕ)) • Y F j else 0)
  rw [dualEdgeWeight, mul_smul, sum_smul]
  refine congrArg _ (sum_congr rfl fun j _ => ?_)
  split_ifs with hj
  · rw [h t k j hj]
  · rw [zero_smul]

omit [Fintype κ] [DecidableEq κ] in
include hdd in
/-- Parts lying off the points of the triangles cancel. -/
theorem sum_dualEdgeWeight_smul_apex {A : Type*} [AddCommGroup A] (Y : ι → A) :
    ∑ t, ∑ k, dualEdgeWeight n φ φ' e t k • Y t = 0 :=
  sum_eq_zero fun t _ => by rw [← sum_smul, sum_dualEdgeWeight hdd, zero_smul]

theorem singularBoundary_affinePiece_two {m : ℕ} (σ : SingularSimplex X m)
    (x y z : ClosedSimplex m) : singularBoundary X 1 (affinePiece σ ![x, y, z]) =
      affinePiece σ ![y, z] - affinePiece σ ![x, z] + affinePiece σ ![x, y] := by
  rw [singularBoundary_affinePiece, Fin.sum_univ_three,
    show ![x, y, z] ∘ (0 : Fin 3).succAbove = ![y, z] from funext fun l => by fin_cases l <;> rfl,
    show ![x, y, z] ∘ (1 : Fin 3).succAbove = ![x, z] from funext fun l => by fin_cases l <;> rfl,
    show ![x, y, z] ∘ (2 : Fin 3).succAbove = ![x, y] from funext fun l => by fin_cases l <;> rfl]
  simp [sub_eq_add_neg]

theorem singularBoundary_affinePiece_three {m : ℕ} (σ : SingularSimplex X m)
    (x y z w : ClosedSimplex m) : singularBoundary X 2 (affinePiece σ ![x, y, z, w]) =
      affinePiece σ ![y, z, w] - affinePiece σ ![x, z, w] + affinePiece σ ![x, y, w] -
        affinePiece σ ![x, y, z] := by
  rw [singularBoundary_affinePiece, Fin.sum_univ_four,
    show ![x, y, z, w] ∘ (0 : Fin 4).succAbove = ![y, z, w] from
      funext fun l => by fin_cases l <;> rfl,
    show ![x, y, z, w] ∘ (1 : Fin 4).succAbove = ![x, z, w] from
      funext fun l => by fin_cases l <;> rfl,
    show ![x, y, z, w] ∘ (2 : Fin 4).succAbove = ![x, y, w] from
      funext fun l => by fin_cases l <;> rfl,
    show ![x, y, z, w] ∘ (3 : Fin 4).succAbove = ![x, y, z] from
      funext fun l => by fin_cases l <;> rfl]
  simp [sub_eq_add_neg, show (-1 : ℤ) ^ 3 = -1 from rfl]

theorem singularBoundary_affinePiece_four {m : ℕ} (σ : SingularSimplex X m)
    (x y z w v : ClosedSimplex m) : singularBoundary X 3 (affinePiece σ ![x, y, z, w, v]) =
      affinePiece σ ![y, z, w, v] - affinePiece σ ![x, z, w, v] + affinePiece σ ![x, y, w, v] -
        affinePiece σ ![x, y, z, v] + affinePiece σ ![x, y, z, w] := by
  rw [singularBoundary_affinePiece, Fin.sum_univ_five,
    show ![x, y, z, w, v] ∘ (0 : Fin 5).succAbove = ![y, z, w, v] from
      funext fun l => by fin_cases l <;> rfl,
    show ![x, y, z, w, v] ∘ (1 : Fin 5).succAbove = ![x, z, w, v] from
      funext fun l => by fin_cases l <;> rfl,
    show ![x, y, z, w, v] ∘ (2 : Fin 5).succAbove = ![x, y, w, v] from
      funext fun l => by fin_cases l <;> rfl,
    show ![x, y, z, w, v] ∘ (3 : Fin 5).succAbove = ![x, y, z, v] from
      funext fun l => by fin_cases l <;> rfl,
    show ![x, y, z, w, v] ∘ (4 : Fin 5).succAbove = ![x, y, z, w] from
      funext fun l => by fin_cases l <;> rfl]
  simp [sub_eq_add_neg, show (-1 : ℤ) ^ 3 = -1 from rfl, show (-1 : ℤ) ^ 4 = 1 from rfl]

omit [DecidableEq E] [Fintype ι] [Fintype κ] [DecidableEq κ] in
include hu in
theorem stdSimplexMap_edgeMap {t : ι} {k : Fin 4} {j : Fin 3} (h : φ' (φ t k) j = e)
    (P : ClosedSimplex 1) :
    stdSimplex.map (u t) P = stdSimplex.map k.succAbove (stdSimplex.map j.succAbove P) := by
  rw [← hu t k j h]
  exact (stdSimplex.map_comp_apply _ _ _).symm

include hσ hcyc hdd hu in
/-- The boundary of a cone on the loop is the loop. -/
theorem singularBoundary_dualEdgeCone (P : ClosedSimplex 1) :
    singularBoundary X 1 (dualEdgeCone n φ φ' e σ T f u P) = dualEdgeLoop n φ φ' e σ T f := by
  have h0 := sum_dualEdgeWeight_smul_face hcyc
    (fun t k => affinePiece (σ t)
      ![stdSimplex.map k.succAbove (f (φ t k)), stdSimplex.map (u t) P])
    (fun F j => affinePiece (ρ F) ![f F, stdSimplex.map j.succAbove P]) fun t k j h => by
      rw [← hσ, ← affinePiece_face, stdSimplexMap_edgeMap hu h]
      congr 1
      funext l
      fin_cases l <;> rfl
  have h1 := sum_dualEdgeWeight_smul_apex (n := n) hdd
    fun t => affinePiece (σ t) ![T t, stdSimplex.map (u t) P]
  simp only [dualEdgeCone, dualEdgeLoop, map_sum, map_zsmul, singularBoundary_affinePiece_two,
    zsmul_add,
    zsmul_sub, sum_add_distrib, sum_sub_distrib, h0, h1, sub_zero, zero_add]

include hσ hcyc hdd hu in
/-- The boundary of a wedge is the difference of the two cones. -/
theorem singularBoundary_dualEdgeWedge (P Q : ClosedSimplex 1) :
    singularBoundary X 2 (dualEdgeWedge n φ φ' e σ T f u P Q) =
      dualEdgeCone n φ φ' e σ T f u Q - dualEdgeCone n φ φ' e σ T f u P := by
  have h0 := sum_dualEdgeWeight_smul_face hcyc
    (fun t k => affinePiece (σ t) ![stdSimplex.map k.succAbove (f (φ t k)),
      stdSimplex.map (u t) P, stdSimplex.map (u t) Q])
    (fun F j => affinePiece (ρ F) ![f F, stdSimplex.map j.succAbove P,
      stdSimplex.map j.succAbove Q]) fun t k j h => by
      rw [← hσ, ← affinePiece_face, stdSimplexMap_edgeMap hu h, stdSimplexMap_edgeMap hu h]
      congr 1
      funext l
      fin_cases l <;> rfl
  have h1 := sum_dualEdgeWeight_smul_apex (n := n) hdd
    fun t => affinePiece (σ t) ![T t, stdSimplex.map (u t) P, stdSimplex.map (u t) Q]
  simp only [dualEdgeWedge, dualEdgeCone, map_sum, map_zsmul, singularBoundary_affinePiece_three,
    zsmul_add,
    zsmul_sub, sum_add_distrib, sum_sub_distrib, h0, h1, sub_zero, zero_add]

section Away

variable {te : ClosedSimplex 1} {q : X} (hte : ∀ i, 0 < te i) (hT : ∀ t l, 0 < T t l)
  (hf : ∀ F l, 0 < f F l)
  (hq : ∀ t s, σ t s = q → s = stdSimplex.map (u t) te ∧
    ∀ k, (∀ i, u t i ≠ k) → ∃ j, φ' (φ t k) j = e)

omit [Fintype ι] [DecidableEq E] [Fintype κ] [DecidableEq κ] in
include hq in
/-- A part whose points avoid the point of the edge misses `q`. -/
theorem affinePiece_mem_compl (t : ι) {m : ℕ} (v : Fin (m + 1) → ClosedSimplex 3)
    (h : ∀ w, (∀ k, (∀ i, u t i ≠ k) → ∃ j, φ' (φ t k) j = e) →
      affineSimplex v w ≠ stdSimplex.map (u t) te) :
    affinePiece (σ t) v ∈ chainsWithin ({q}ᶜ : Set X) m := by
  refine toChain_mem_chainsOf ?_
  rintro _ ⟨w, rfl⟩ hw
  obtain ⟨h1, h2⟩ := hq t _ hw
  exact h w h2 h1

theorem affineSimplex_apply {k m : ℕ} (v : Fin (k + 1) → ClosedSimplex m) (w : ClosedSimplex k)
    (l : Fin (m + 1)) : affineSimplex v w l = ∑ i, w i * v i l := by
  show (affineSimplex v w : Fin (m + 1) → ℝ) l = _
  simp [coe_affineSimplex]

theorem stdSimplexMap_apply_eq_zero {m r : ℕ} (g : Fin (m + 1) → Fin (r + 1)) (P : ClosedSimplex m)
    {l : Fin (r + 1)} (hl : ∀ i, g i ≠ l) : stdSimplex.map g P l = 0 := by
  simp [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, hl]

theorem stdSimplexMap_apply_pos {m r : ℕ} {g : Fin (m + 1) → Fin (r + 1)} {P : ClosedSimplex m}
    (hP : ∀ i, 0 < P i) (i : Fin (m + 1)) : 0 < stdSimplex.map g P (g i) := by
  classical
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_pos (fun l _ => hP l) ⟨i, by simp⟩

theorem stdSimplexMap_apply {m r : ℕ} {g : Fin (m + 1) → Fin (r + 1)} (hg : Function.Injective g)
    (P : ClosedSimplex m) (i : Fin (m + 1)) : stdSimplex.map g P (g i) = P i := by
  classical
  simp [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, hg.eq_iff,
    Finset.sum_filter, eq_comm]

omit [Fintype ι] [DecidableEq E] [Fintype κ] [DecidableEq κ] in
include hT in
/-- A point of a simplex on the points of a tetrahedron and of one of its triangles and two further
points lies on the line of an edge only with no weight at the first point, and on the face opposite
`k` only then. -/
theorem weight_apex_eq_zero {t : ι} {k : Fin 4} {x y : ClosedSimplex 3} {w : ClosedSimplex 3}
    (h : affineSimplex ![T t, stdSimplex.map k.succAbove (f (φ t k)), x, y] w =
      stdSimplex.map (u t) te) : w 0 = 0 := by
  obtain ⟨l, hl⟩ : ∃ l, ∀ i, u t i ≠ l := by
    by_contra hcon
    push Not at hcon
    simpa using Fintype.card_le_of_surjective (u t) fun l => hcon l
  have h0 := stdSimplexMap_apply_eq_zero (u t) te hl
  rw [← h, affineSimplex_apply, Fin.sum_univ_four] at h0
  have hnn : ∀ (a b : ClosedSimplex 3) i, 0 ≤ a i * b l := fun a b i =>
    mul_nonneg (a.2.1 i) (b.2.1 l)
  have := hnn w x 2
  have := hnn w y 3
  have := hnn w (stdSimplex.map k.succAbove (f (φ t k))) 1
  have h1 : w 0 * T t l = 0 := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
    have := hnn w (T t) 0
    linarith
  exact (mul_eq_zero.1 h1).resolve_right (hT t l).ne'

include hσ hcyc hu hte hT hf hq in
/-- The cycle agrees, modulo the chains missing `q`, with the wedge on the whole edge. -/
theorem isNullAway_sum_sub_dualEdgeWedge :
    IsNullAway {q} ((∑ t, n t • SingularSimplex.toChain (σ t)) -
      dualEdgeWedge n φ φ' e σ T f u (simplexVertex 0) (simplexVertex 1)) := by
  let F : Fin 4 → Fin 3 → ClosedSimplex 3 := fun k => simplexVertex ∘ k.succAbove
  let g : ι → Fin 4 → ClosedSimplex 3 := fun t k => stdSimplex.map k.succAbove (f (φ t k))
  let Z : ι → Fin 4 → Fin 3 → singularChains X 3 := fun t k j =>
    affinePiece (σ t) (Fin.cons (T t) (Fin.cons (g t k) (F k ∘ j.succAbove)))
  have e0 : ∀ t, affinePiece (σ t) simplexVertex = SingularSimplex.toChain (σ t) := fun t =>
    congrArg SingularSimplex.toChain
      (ContinuousMap.ext fun s => by simp [affineSimplex_simplexVertex])
  have hflat : ∑ t, ∑ k : Fin 4, ((-1 : ℤ) ^ (k : ℕ) * n t) •
      affinePiece (σ t) (Fin.cons (g t k) (F k)) = 0 := by
    refine Eq.trans (sum_congr rfl fun t _ => sum_congr rfl fun k _ => ?_) (sum_smul_face_eq_zero
      hcyc fun G => affinePiece (ρ G) (Fin.cons (f G) simplexVertex))
    rw [← hσ, ← affinePiece_face]
    congr 2
    funext l
    refine Fin.cases ?_ (fun l => ?_) l
    · simp [g]
    · simp [F, map_eq_affineSimplex, affineSimplex_vertex]
  have hfan : IsNullAway {q} ((∑ t, n t • SingularSimplex.toChain (σ t)) -
      ∑ t, ∑ k : Fin 4, ((-1 : ℤ) ^ (k : ℕ) * n t) •
        ∑ j : Fin 3, ((-1 : ℤ) ^ (j : ℕ)) • Z t k j) := by
    have key : (∑ t, n t • SingularSimplex.toChain (σ t)) -
        (∑ t, ∑ k : Fin 4, ((-1 : ℤ) ^ (k : ℕ) * n t) •
          ∑ j : Fin 3, ((-1 : ℤ) ^ (j : ℕ)) • Z t k j) =
        singularBoundary X 3 ((∑ t, n t • affinePiece (σ t) (Fin.cons (T t) simplexVertex)) -
          ∑ t, ∑ k : Fin 4, ((-1 : ℤ) ^ (k : ℕ) * n t) •
            affinePiece (σ t) (Fin.cons (T t) (Fin.cons (g t k) (F k)))) := by
      simp only [map_sub, map_sum, map_zsmul, singularBoundary_affinePiece_cons_cons, F]
      simp only [singularBoundary_affinePiece_cons, e0, zsmul_sub, zsmul_add, sum_sub_distrib,
        sum_add_distrib, hflat, ← sum_zsmul, ← mul_zsmul, Z, F]
      simp only [mul_comm (n _)]
      abel
    rw [key]
    exact isNullAway_boundary _
  have hedge : IsNullAway {q}
      ((∑ t, ∑ k : Fin 4, ((-1 : ℤ) ^ (k : ℕ) * n t) •
          ∑ j : Fin 3, ((-1 : ℤ) ^ (j : ℕ)) • Z t k j) -
        dualEdgeWedge n φ φ' e σ T f u (simplexVertex 0) (simplexVertex 1)) := by
    refine isNullAway_of_mem ?_
    rw [dualEdgeWedge, ← sum_sub_distrib]
    refine sum_mem fun t _ => ?_
    rw [← sum_sub_distrib]
    refine sum_mem fun k _ => ?_
    rw [dualEdgeWeight, mul_zsmul _ ((-1 : ℤ) ^ (k : ℕ) * n t), ← zsmul_sub, sum_zsmul_coeff,
      ← sum_sub_distrib]
    refine zsmul_mem (sum_mem fun j _ => ?_) _
    split_ifs with h
    · convert zero_mem (chainsWithin ({q}ᶜ : Set X) 3) using 1
      have hmap : ∀ i, stdSimplex.map (u t) (simplexVertex i) = F k (j.succAbove i) := fun i => by
        rw [stdSimplexMap_edgeMap hu h]
        simp [F, map_eq_affineSimplex, affineSimplex_vertex]
      have hv : (Fin.cons (T t) (Fin.cons (g t k) (F k ∘ j.succAbove)) :
          Fin 4 → ClosedSimplex 3) =
          ![T t, g t k, F k (j.succAbove 0), F k (j.succAbove 1)] :=
        funext fun l => by fin_cases l <;> rfl
      rw [hmap, hmap]
      simp only [Z, hv, g, sub_self]
    · rw [zero_zsmul, sub_zero]
      refine zsmul_mem (affinePiece_mem_compl hq t _ fun w hex hw => ?_) _
      have hF0 : ∀ (i : Fin 2) l, l ≠ k.succAbove (j.succAbove i) →
          F k (j.succAbove i) l = 0 := fun i l hl => by simp [F, simplexVertex, hl]
      have hg0 : g t k k = 0 := stdSimplexMap_apply_eq_zero _ _ fun i => Fin.succAbove_ne _ _
      have hv : (Fin.cons (T t) (Fin.cons (g t k) (F k ∘ j.succAbove)) :
          Fin 4 → ClosedSimplex 3) =
          ![T t, g t k, F k (j.succAbove 0), F k (j.succAbove 1)] :=
        funext fun l => by fin_cases l <;> rfl
      rw [hv] at hw
      have hw0 : w 0 = 0 := weight_apex_eq_zero hT hw
      have hl : ∀ l, w 1 * g t k l + w 2 * F k (j.succAbove 0) l +
          w 3 * F k (j.succAbove 1) l = stdSimplex.map (u t) te l := fun l => by
        rw [← hw, affineSimplex_apply, Fin.sum_univ_four]
        simp [hw0]
      have hk : ∀ i, u t i ≠ k := fun i hi => by
        have := hl k
        rw [hg0, hF0 0 k (Fin.succAbove_ne _ _).symm, hF0 1 k (Fin.succAbove_ne _ _).symm] at this
        have h2 := stdSimplexMap_apply_pos hte i (g := u t)
        rw [hi] at h2
        linarith
      obtain ⟨j₀, hj₀⟩ := hex k hk
      have hinj : Function.Injective (k.succAbove : Fin 3 → Fin 4) := Fin.succAbove_right_injective
      have hjne : j ≠ j₀ := fun h' => h (h' ▸ hj₀)
      have hout : ∀ i, u t i ≠ k.succAbove j₀ := fun i hi => by
        rw [← hu t k j₀ hj₀] at hi
        exact Fin.succAbove_ne _ _ (hinj hi)
      have hw1 : w 1 = 0 := by
        have := hl (k.succAbove j₀)
        rw [stdSimplexMap_apply_eq_zero _ _ hout] at this
        have h1 : w 1 * g t k (k.succAbove j₀) = 0 := by
          have hnn : ∀ (P : ClosedSimplex 3) i, 0 ≤ w i * P (k.succAbove j₀) := fun P i =>
            mul_nonneg (w.2.1 i) (P.2.1 _)
          linarith [hnn (g t k) 1, hnn (F k (j.succAbove 0)) 2, hnn (F k (j.succAbove 1)) 3]
        refine (mul_eq_zero.1 h1).resolve_right ?_
        rw [show g t k (k.succAbove j₀) = f (φ t k) j₀ from stdSimplexMap_apply hinj _ _]
        exact (hf _ _).ne'
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hjne
      have h3 := hl (k.succAbove j)
      rw [hw1, hF0 0 _ fun h' => Fin.succAbove_ne _ _ (hinj h').symm,
        hF0 1 _ fun h' => Fin.succAbove_ne _ _ (hinj h').symm] at h3
      have h4 := stdSimplexMap_apply_pos hte i (g := u t)
      rw [show u t i = k.succAbove j by rw [← hu t k j₀ hj₀]; exact congrArg _ hi] at h4
      linarith
  simpa using hfan.add hedge

omit [DecidableEq κ] [Fintype κ] in
include hu hT hf hq in
/-- The wedge on two points on one side of the point of the edge misses `q`. -/
theorem edgeWedge_mem_compl {P Q : ClosedSimplex 1}
    (h : P 1 < te 1 ∧ Q 1 < te 1 ∨ te 1 < P 1 ∧ te 1 < Q 1) :
    dualEdgeWedge n φ φ' e σ T f u P Q ∈ chainsWithin ({q}ᶜ : Set X) 3 := by
  refine sum_mem fun t _ => sum_mem fun k _ => ?_
  by_cases hj : ∃ j, φ' (φ t k) j = e
  swap
  · rw [edgeWeight_eq_zero (fun j hj' => hj ⟨j, hj'⟩), zero_zsmul]
    exact zero_mem _
  obtain ⟨j, hj⟩ := hj
  refine zsmul_mem (affinePiece_mem_compl hq t _ fun w _ hw => ?_) _
  have hw0 : w 0 = 0 := weight_apex_eq_zero hT hw
  have hl : ∀ l, w 1 * stdSimplex.map k.succAbove (f (φ t k)) l +
      w 2 * stdSimplex.map (u t) P l + w 3 * stdSimplex.map (u t) Q l =
      stdSimplex.map (u t) te l := fun l => by
    rw [← hw, affineSimplex_apply, Fin.sum_univ_four]
    simp [hw0]
  have hinj : Function.Injective (k.succAbove : Fin 3 → Fin 4) := Fin.succAbove_right_injective
  have hut : Function.Injective (u t) :=
    hu t k j hj ▸ hinj.comp Fin.succAbove_right_injective
  have hout : ∀ i, u t i ≠ k.succAbove j := fun i hi => by
    rw [← hu t k j hj] at hi
    exact Fin.succAbove_ne _ _ (hinj hi)
  have hw1 : w 1 = 0 := by
    have h' := hl (k.succAbove j)
    simp only [stdSimplexMap_apply_eq_zero _ _ hout, mul_zero, add_zero,
      stdSimplexMap_apply hinj] at h'
    exact (mul_eq_zero.1 h').resolve_right (hf _ _).ne'
  have h1 := hl (u t 1)
  simp only [hw1, zero_mul, zero_add, stdSimplexMap_apply hut] at h1
  have hsum : w 2 + w 3 = 1 := by
    have := stdSimplex.sum_eq_one w
    rw [Fin.sum_univ_four, hw0, hw1] at this
    linarith
  have h2 : 0 ≤ w 2 := w.2.1 2
  have h3 : 0 ≤ w 3 := w.2.1 3
  have h4 : w 2 * (te 1 - P 1) + w 3 * (te 1 - Q 1) = 0 := by linear_combination te 1 * hsum - h1
  rcases h with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
  · rcases h2.eq_or_lt with h5 | h5
    · nlinarith
    · linarith [mul_pos h5 (sub_pos.2 hP), mul_nonneg h3 (sub_nonneg.2 hQ.le)]
  · rcases h2.eq_or_lt with h5 | h5
    · nlinarith
    · linarith [mul_neg_of_pos_of_neg h5 (sub_neg.2 hP),
        mul_nonpos_of_nonneg_of_nonpos h3 (sub_nonpos.2 hQ.le)]

include hσ hcyc hdd hu in
/-- Wedges on adjacent pieces of the edge add up modulo boundaries. -/
theorem edgeWedge_subdivide (P R Q : ClosedSimplex 1) :
    ∃ W, singularBoundary X 3 W = dualEdgeWedge n φ φ' e σ T f u P R +
      dualEdgeWedge n φ φ' e σ T f u R Q - dualEdgeWedge n φ φ' e σ T f u P Q := by
  refine ⟨∑ t, ∑ k, dualEdgeWeight n φ φ' e t k • affinePiece (σ t) ![T t,
    stdSimplex.map k.succAbove (f (φ t k)), stdSimplex.map (u t) P, stdSimplex.map (u t) R,
    stdSimplex.map (u t) Q], ?_⟩
  have h0 := sum_dualEdgeWeight_smul_face hcyc
    (fun t k => affinePiece (σ t) ![stdSimplex.map k.succAbove (f (φ t k)),
      stdSimplex.map (u t) P, stdSimplex.map (u t) R, stdSimplex.map (u t) Q])
    (fun F j => affinePiece (ρ F) ![f F, stdSimplex.map j.succAbove P,
      stdSimplex.map j.succAbove R, stdSimplex.map j.succAbove Q]) fun t k j h => by
      rw [← hσ, ← affinePiece_face, stdSimplexMap_edgeMap hu h, stdSimplexMap_edgeMap hu h,
        stdSimplexMap_edgeMap hu h]
      congr 1
      funext l
      fin_cases l <;> rfl
  have h1 := sum_dualEdgeWeight_smul_apex (n := n) hdd fun t => affinePiece (σ t)
    ![T t, stdSimplex.map (u t) P, stdSimplex.map (u t) R, stdSimplex.map (u t) Q]
  simp only [dualEdgeWedge, map_sum, map_zsmul, singularBoundary_affinePiece_four, zsmul_add,
    zsmul_sub, sum_add_distrib, sum_sub_distrib, h0, h1]
  abel

include hσ hcyc hdd hu hte hT hf hq in
/-- The cycle agrees, modulo the chains missing `q`, with the wedge on two points on either side
of it. -/
theorem isNullAway_sum_sub_dualEdgeWedge_between {P Q : ClosedSimplex 1} (hP : P 1 < te 1)
    (hQ : te 1 < Q 1) :
    IsNullAway {q} ((∑ t, n t • SingularSimplex.toChain (σ t)) -
      dualEdgeWedge n φ φ' e σ T f u P Q) := by
  have hends : (simplexVertex 0 : ClosedSimplex 1) 1 < te 1 ∧
      te 1 < (simplexVertex 1 : ClosedSimplex 1) 1 := by
    have := stdSimplex.sum_eq_one te
    rw [Fin.sum_univ_two] at this
    have := hte 0
    constructor
    · simpa [simplexVertex] using hte 1
    · simp [simplexVertex]
      linarith
  obtain ⟨W₁, hW₁⟩ := edgeWedge_subdivide (T := T) (f := f) hσ hcyc hdd hu (simplexVertex 0) P
    (simplexVertex 1)
  obtain ⟨W₂, hW₂⟩ := edgeWedge_subdivide (T := T) (f := f) hσ hcyc hdd hu P Q (simplexVertex 1)
  have h1 := isNullAway_of_mem (edgeWedge_mem_compl (n := n) (P := simplexVertex 0) (Q := P) hu
    hT hf hq (Or.inl ⟨hends.1, hP⟩))
  have h2 := isNullAway_of_mem (edgeWedge_mem_compl (n := n) (P := Q) (Q := simplexVertex 1) hu
    hT hf hq (Or.inr ⟨hQ, hends.2⟩))
  have h := ((((isNullAway_sum_sub_dualEdgeWedge hσ hcyc hu hte hT hf hq).add h1).add h2).sub
    (isNullAway_boundary (A := ({q} : Set X)) W₁)).sub (isNullAway_boundary W₂)
  rw [hW₁, hW₂] at h
  convert h using 1
  abel

end Away

section Value

variable {K : Set X} {g : SingularSimplex X 1 → ℤ}
  (hg : ∀ w ∈ chainsWithin Kᶜ 2, evalChain g (singularBoundary X 1 w) = 0)

omit [DecidableEq E] [Fintype κ] [DecidableEq κ] [Fintype ι] in
include hg in
/-- A cochain without coboundary off `K` adds up along the sides of a triangle off `K`. -/
theorem evalChain_affinePiece_add {m : ℕ} (τ : SingularSimplex X m) (x y z : ClosedSimplex m)
    (h : ∀ w, τ (affineSimplex ![x, y, z] w) ∉ K) :
    evalChain g (affinePiece τ ![x, z]) =
      evalChain g (affinePiece τ ![x, y]) + evalChain g (affinePiece τ ![y, z]) := by
  have hm : affinePiece τ ![x, y, z] ∈ chainsWithin (Kᶜ : Set X) 2 := toChain_mem_chainsOf (by
    rintro _ ⟨w, rfl⟩
    exact h w)
  have h' := hg _ hm
  rw [singularBoundary_affinePiece_two, map_add, map_sub] at h'
  linarith

include hσ hcyc hdd hg in
/-- Off `K`, the halves of the dual edges round `e` have the value of the loop of the segments
between any inner points, with the opposite sign. -/
theorem evalChain_dualEdgeLoop
    (hK : ∀ t k j s, φ' (φ t k) j = e → (∀ i, 0 < s (Fin.succAbove k i)) → σ t s ∉ K)
    (hT : ∀ t l, 0 < T t l) (hf : ∀ F l, 0 < f F l) :
    evalChain g (∑ t, ∑ k : Fin 4, dualEdgeWeight n φ φ' e t k •
        SingularSimplex.toChain (centreEdge (σ t) k)) =
      -evalChain g (dualEdgeLoop n φ φ' e σ T f) := by
  let Tb : ι → ℤ := fun t => evalChain g (affinePiece (σ t) ![T t, stdSimplex.barycenter])
  let Fb : κ → ℤ := fun F => evalChain g (affinePiece (ρ F) ![stdSimplex.barycenter, f F])
  have key : ∀ t k, dualEdgeWeight n φ φ' e t k *
      (evalChain g (SingularSimplex.toChain (centreEdge (σ t) k)) +
        evalChain g (affinePiece (σ t) ![T t, stdSimplex.map k.succAbove (f (φ t k))])) =
      dualEdgeWeight n φ φ' e t k * (Fb (φ t k) + Tb t) := fun t k => by
    by_cases hj : ∃ j, φ' (φ t k) j = e
    swap
    · rw [edgeWeight_eq_zero (fun j hj' => hj ⟨j, hj'⟩), zero_mul, zero_mul]
    obtain ⟨j, hj⟩ := hj
    congr 1
    have hpos : ∀ (v : Fin 3 → ClosedSimplex 3), (∀ l i, 0 < v l (k.succAbove i)) → ∀ w,
        σ t (affineSimplex v w) ∉ K := fun v hv w => hK t k j _ hj fun i => by
      rw [affineSimplex_apply]
      obtain ⟨l, hl⟩ : ∃ l, 0 < w l := by
        by_contra hcon
        push Not at hcon
        have := stdSimplex.sum_eq_one w
        linarith [Finset.sum_nonpos (s := univ) fun l _ => hcon l]
      exact sum_pos' (fun l _ => mul_nonneg (w.2.1 l) (hv l i).le)
        ⟨l, mem_univ _, mul_pos hl (hv l i)⟩
    let a := stdSimplex.map k.succAbove (f (φ t k))
    let b := stdSimplex.map k.succAbove (stdSimplex.barycenter : ClosedSimplex 2)
    let c : ClosedSimplex 3 := stdSimplex.barycenter
    have hinj : Function.Injective (k.succAbove : Fin 3 → Fin 4) := Fin.succAbove_right_injective
    have ha : ∀ i, 0 < a (k.succAbove i) := fun i => stdSimplexMap_apply_pos (hf _) i
    have hb : ∀ i, 0 < b (k.succAbove i) := fun i => stdSimplexMap_apply_pos (fun l => by
      show (0 : ℝ) < (stdSimplex.barycenter : ClosedSimplex 2).val l
      rw [stdSimplex.barycenter_apply]; positivity) i
    have hc : ∀ l, 0 < c l := fun l => by
      show (0 : ℝ) < (stdSimplex.barycenter : ClosedSimplex 3).val l
      rw [stdSimplex.barycenter_apply]; positivity
    have hFb : Fb (φ t k) = evalChain g (affinePiece (σ t) ![b, a]) := by
      simp only [Fb, ← hσ, ← affinePiece_face]
      congr 2
    have hce : SingularSimplex.toChain (centreEdge (σ t) k) = affinePiece (σ t) ![b, c] := by
      show affinePiece (σ t) ![facetBarycentre k, c] = _
      congr 2
      simp [b, facetBarycentre, tupleBarycenter, map_eq_affineSimplex]
    have h1 := evalChain_affinePiece_add hg (σ t) b a c (hpos _ fun l i => by
      fin_cases l <;> [exact hb i; exact ha i; exact hc _])
    have h2 := evalChain_affinePiece_add hg (σ t) a (T t) c (hpos _ fun l i => by
      fin_cases l <;> [exact ha i; exact hT t _; exact hc _])
    have h3 := evalChain_affinePiece_add hg (σ t) a (T t) a (hpos _ fun l i => by
      fin_cases l <;> [exact ha i; exact hT t _; exact ha i])
    have h4 := evalChain_affinePiece_add hg (σ t) a a a (hpos _ fun l i => by
      fin_cases l <;> exact ha i)
    rw [hce, hFb]
    linarith
  have h0 := sum_dualEdgeWeight_smul_face (n := n) (φ' := φ') (e := e) hcyc
    (fun t k => Fb (φ t k)) (fun F _ => Fb F) fun t k j _ => rfl
  have h1 := sum_dualEdgeWeight_smul_apex (n := n) hdd Tb
  simp only [smul_eq_mul] at h0 h1
  simp only [dualEdgeLoop, map_sum, map_zsmul, smul_eq_mul]
  rw [eq_neg_iff_add_eq_zero, ← sum_add_distrib]
  refine Eq.trans (sum_congr rfl fun t _ => ?_)
    (show ∑ t, ∑ k, dualEdgeWeight n φ φ' e t k * (Fb (φ t k) + Tb t) = 0 by
      simp only [mul_add, sum_add_distrib, h0, h1, add_zero])
  rw [← sum_add_distrib]
  exact sum_congr rfl fun k _ => by rw [← key, mul_add]

end Value

end Canon

end
