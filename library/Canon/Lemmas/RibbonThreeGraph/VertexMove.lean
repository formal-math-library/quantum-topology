/-
The signed sum of the ways of joining is the same at the two ends of an edge.
-/
import Canon.Lemmas.RibbonThreeGraph.Gluing
import Canon.Lemmas.RibbonThreeGraph.Sliding
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Moving the deleted vertex along an edge

Let `u` and `otherEnd u` lie at two different vertices without loops. In a gluing at the vertex
of `u` the other vertex is still there, and its edges go to the inserted part and to four
half-edges. Permuting these four places gives a family of graphs on one set of half-edges; the
sliding relation and the antisymmetry relation give the symmetry of this family that exchanges
the two pairs of places, and this is the equality of the two signed sums.

## Main results

* `RibbonThreeGraph.signedSum_otherEnd`: the signed sums at the two ends of an edge are equal.
-/

open FockGoncharov

namespace RibbonThreeGraph

/-! ### Permutations of the four places -/

/-- The arrangement that puts the free end at the first place and starts the three others at the
number `j`. -/
def placeShift : Fin 3 → Equiv.Perm (Fin 4)
  | 0 => ⟨![3, 0, 1, 2], ![1, 2, 3, 0], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> rfl⟩
  | 1 => ⟨![3, 1, 2, 0], ![3, 1, 2, 0], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> rfl⟩
  | 2 => ⟨![3, 2, 0, 1], ![2, 3, 1, 0], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> rfl⟩

/-- The cyclic shift of the first three places. -/
def placeCycle (m : Fin 3) : Equiv.Perm (Fin 4) :=
  (Equiv.swap 0 1 * Equiv.swap 1 2) ^ (m : ℕ)

variable {Ω : Type*} [DecidableEq Ω] {𝕜 : Type*} [Field 𝕜]

omit [DecidableEq Ω] in
/-- Renaming through `κ` turns a family of graphs into the same family moved by `κ`. -/
theorem twistClass_conj (rot pair κ τ : Equiv.Perm Ω) :
    twistClass 𝕜 rot (κ⁻¹ * pair * κ) τ = twistClass 𝕜 rot pair (κ * τ) :=
  modelClass_congr κ (fun x => by simp) fun x => by simp

section Places

variable (rot pair : Equiv.Perm Ω) (w₂ : Ω) (o : Fin 4 ↪ Ω)

/-- The graph in which the free end is inserted at the place `j` and the four outer half-edges
are put at the places through the arrangement `f`. -/
noncomputable def placeClass (j : Fin 3) (f : Equiv.Perm (Fin 4)) : Space 𝕜 :=
  twistClass 𝕜 rot pair
    ((f * (placeShift j)⁻¹).viaEmbedding o * insertAt w₂ (o j.castSucc))

/-- The sum over the three insertions, antisymmetrised in the last two places. -/
noncomputable def placeSum (f : Equiv.Perm (Fin 4)) : Space 𝕜 :=
  ∑ j, (placeClass (𝕜 := 𝕜) rot pair w₂ o j f -
    placeClass (𝕜 := 𝕜) rot pair w₂ o j (f * Equiv.swap 2 3))

variable {rot pair w₂ o}

/-- Exchanging the last two places changes the sign. -/
theorem placeSum_swap_last (f : Equiv.Perm (Fin 4)) :
    placeSum (𝕜 := 𝕜) rot pair w₂ o (f * Equiv.swap 2 3) = -placeSum rot pair w₂ o f := by
  simp only [placeSum, mul_assoc, Equiv.swap_mul_self, mul_one, ← Finset.sum_neg_distrib,
    neg_sub]

/-- The place shifts send the first two places to the free end and the place of the shift. -/
theorem placeShift_swap : ∀ j : Fin 3, Equiv.swap 0 1 * (placeShift j)⁻¹ =
    (placeShift j)⁻¹ * Equiv.swap 3 j.castSucc := by
  decide +kernel

/-- A transposition of places is a transposition of half-edges. -/
theorem viaEmbedding_swap (a b : Fin 4) :
    (Equiv.swap a b).viaEmbedding o = Equiv.swap (o a) (o b) := by
  refine Equiv.ext fun x => ?_
  by_cases hx : x ∈ Set.range o
  · obtain ⟨i, rfl⟩ := hx
    rw [Equiv.Perm.viaEmbedding_apply, o.injective.map_swap]
  · rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hx, Equiv.swap_apply_of_ne_of_ne]
    · exact fun e => hx ⟨a, e.symm⟩
    · exact fun e => hx ⟨b, e.symm⟩

omit [DecidableEq Ω] in
/-- Arranging places is multiplicative. -/
theorem viaEmbedding_mul (f g : Equiv.Perm (Fin 4)) :
    (f * g).viaEmbedding o = f.viaEmbedding o * g.viaEmbedding o :=
  map_mul (Equiv.Perm.viaEmbeddingHom o) f g

variable {w₀ w₁ : Ω}

/-- Exchanging the first two places changes the sign: it reverses the order at the vertex of the
free end. -/
theorem placeClass_swap_first (h₀ : rot w₀ = w₁) (h₁ : rot w₁ = w₂) (ho : o 3 = w₁)
    (hw : w₁ ≠ w₂) (j : Fin 3) (f : Equiv.Perm (Fin 4)) :
    placeClass (𝕜 := 𝕜) rot pair w₂ o j (f * Equiv.swap 0 1) =
      -placeClass rot pair w₂ o j f := by
  have hj : o j.castSucc ≠ w₁ := by
    rw [← ho]
    exact fun e => by
      have e' := congrArg Fin.val (o.injective e)
      simp at e'
      omega
  have hconj : Equiv.swap w₁ (o j.castSucc) * insertAt w₂ (o j.castSucc) =
      insertAt w₂ (o j.castSucc) * Equiv.swap w₁ w₂ := by
    rw [Equiv.mul_swap_eq_swap_mul (insertAt w₂ (o j.castSucc)),
      Equiv.swap_apply_of_ne_of_ne hj.symm hw, Equiv.swap_apply_right]
  have key := twistClass_mul_swap (R := 𝕜) (pair := pair) (rot := rot)
    ((f * (placeShift j)⁻¹).viaEmbedding o * insertAt w₂ (o j.castSucc)) w₀
  rw [h₀, h₁] at key
  rw [placeClass, placeClass, mul_assoc f, placeShift_swap, ← mul_assoc, viaEmbedding_mul,
    viaEmbedding_swap, ho, mul_assoc, hconj, ← mul_assoc]
  exact key

/-- Exchanging the first two places changes the sign of the antisymmetrised sum. -/
theorem placeSum_swap_first (h₀ : rot w₀ = w₁) (h₁ : rot w₁ = w₂) (ho : o 3 = w₁)
    (hw : w₁ ≠ w₂) (f : Equiv.Perm (Fin 4)) :
    placeSum (𝕜 := 𝕜) rot pair w₂ o (f * Equiv.swap 0 1) = -placeSum rot pair w₂ o f := by
  have hc : Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 = Equiv.swap 2 3 * Equiv.swap 0 1 := by
    decide
  simp only [placeSum, mul_assoc f, hc, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, placeClass_swap_first h₀ h₁ ho hw, placeClass_swap_first h₀ h₁ ho hw]
  abel

/-- Shifting the three places shifts the arrangement. -/
theorem placeCycle_mul_placeShift : ∀ m j : Fin 3,
    placeCycle m * placeShift j = placeShift (m + j) ∧
      Equiv.swap 1 2 * placeCycle m * placeShift j = placeShift (-(m + j)) * Equiv.swap 2 3 := by
  decide +kernel

/-- If the insertions on every arrangement cancel, so do the antisymmetrised sums at the three
shifts of an arrangement. -/
theorem sum_placeSum_eq_zero
    (hslide : ∀ π : Equiv.Perm (Fin 4),
      ∑ j : Fin 3, twistClass 𝕜 rot pair (π.viaEmbedding o * insertAt w₂ (o j.castSucc)) = 0)
    (π : Equiv.Perm (Fin 4)) :
    ∑ n : Fin 3, placeSum (𝕜 := 𝕜) rot pair w₂ o (π * placeShift n) = 0 := by
  have hrow : ∀ π' : Equiv.Perm (Fin 4),
      ∑ j : Fin 3, placeClass (𝕜 := 𝕜) rot pair w₂ o j (π' * placeShift j) = 0 := fun π' => by
    simp only [placeClass, mul_inv_cancel_right]
    exact hslide π'
  have h1 : ∀ m : Fin 3,
      ∑ j : Fin 3, placeClass (𝕜 := 𝕜) rot pair w₂ o j (π * placeShift (m + j)) = 0 := fun m => by
    rw [← hrow (π * placeCycle m)]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc, (placeCycle_mul_placeShift m j).1]
  have h2 : ∀ m : Fin 3, ∑ j : Fin 3,
      placeClass (𝕜 := 𝕜) rot pair w₂ o j (π * placeShift (-(m + j)) * Equiv.swap 2 3) = 0 :=
    fun m => by
      rw [← hrow (π * (Equiv.swap 1 2 * placeCycle m))]
      exact Finset.sum_congr rfl fun j _ => by
        rw [mul_assoc π (Equiv.swap 1 2 * placeCycle m), (placeCycle_mul_placeShift m j).2,
          mul_assoc]
  simp only [placeSum]
  rw [Finset.sum_comm]
  have h3 : ∑ j : Fin 3, ∑ n : Fin 3,
      placeClass (𝕜 := 𝕜) rot pair w₂ o j (π * placeShift n) = 0 := by
    calc _ = ∑ j : Fin 3, ∑ m : Fin 3,
          placeClass (𝕜 := 𝕜) rot pair w₂ o j (π * placeShift (m + j)) :=
        Finset.sum_congr rfl fun j _ => (Equiv.sum_comp (Equiv.addRight j)
          fun n => placeClass (𝕜 := 𝕜) rot pair w₂ o j (π * placeShift n)).symm
      _ = 0 := by rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun m _ => h1 m
  have h4 : ∑ j : Fin 3, ∑ n : Fin 3,
      placeClass (𝕜 := 𝕜) rot pair w₂ o j (π * placeShift n * Equiv.swap 2 3) = 0 := by
    calc _ = ∑ j : Fin 3, ∑ m : Fin 3,
          placeClass (𝕜 := 𝕜) rot pair w₂ o j
            (π * placeShift (-(m + j)) * Equiv.swap 2 3) :=
        Finset.sum_congr rfl fun j _ => (Equiv.sum_comp ((Equiv.addRight j).trans (Equiv.neg _))
          fun n => placeClass (𝕜 := 𝕜) rot pair w₂ o j
            (π * placeShift n * Equiv.swap 2 3)).symm
      _ = 0 := by rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun m _ => h2 m
  simp only [Finset.sum_sub_distrib, h3, h4, sub_zero]

/-- The arrangements that occur in the four relations. -/
theorem placeShift_relations :
    let P₁ : Equiv.Perm (Fin 4) := 1
    let P₂ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
    let Q₁ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    let Q₂ : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * P₂
    let R₁ : Equiv.Perm (Fin 4) := Equiv.swap 1 3 * Equiv.swap 2 3
    let R₂ : Equiv.Perm (Fin 4) := R₁ * P₂
    let A : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
    let B : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 2 3
    let C : Equiv.Perm (Fin 4) := Equiv.swap 2 3
    (A * placeShift 0 = P₁ ∧ A * placeShift 1 = Q₁ * Equiv.swap 2 3 ∧
        A * placeShift 2 = R₁) ∧
      (B * placeShift 0 = P₁ * Equiv.swap 0 1 ∧ B * placeShift 1 = R₂ * Equiv.swap 2 3 ∧
        B * placeShift 2 = Q₂) ∧
      (C * placeShift 0 = Q₁ * Equiv.swap 0 1 ∧
        C * placeShift 1 = R₂ * Equiv.swap 0 1 * Equiv.swap 2 3 ∧ C * placeShift 2 = P₂) ∧
      placeShift 0 = R₁ * Equiv.swap 0 1 ∧ placeShift 1 = Q₂ * Equiv.swap 0 1 * Equiv.swap 2 3 ∧
        placeShift 2 = P₂ * Equiv.swap 0 1 := by
  decide +kernel

variable [CharZero 𝕜]

/-- The antisymmetrised sum is symmetric in the two pairs of places. -/
theorem placeSum_eq_placeSum_exchange (h₀ : rot w₀ = w₁) (h₁ : rot w₁ = w₂) (ho : o 3 = w₁)
    (hw : w₁ ≠ w₂)
    (hslide : ∀ π : Equiv.Perm (Fin 4),
      ∑ j : Fin 3, twistClass 𝕜 rot pair (π.viaEmbedding o * insertAt w₂ (o j.castSucc)) = 0) :
    placeSum (𝕜 := 𝕜) rot pair w₂ o 1 =
      placeSum rot pair w₂ o (Equiv.swap 0 2 * Equiv.swap 1 3) := by
  obtain ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩, ⟨c0, c1, c2⟩, e0, e1, e2⟩ := placeShift_relations
  have A := sum_placeSum_eq_zero hslide (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3)
  have B := sum_placeSum_eq_zero hslide (Equiv.swap 1 2 * Equiv.swap 2 3)
  have C := sum_placeSum_eq_zero hslide (Equiv.swap 2 3)
  have D := sum_placeSum_eq_zero hslide 1
  simp only [Fin.sum_univ_three, one_mul] at A B C D
  rw [a0, a1, a2] at A
  rw [b0, b1, b2] at B
  rw [c0, c1, c2] at C
  rw [e0, e1, e2] at D
  simp only [placeSum_swap_last, placeSum_swap_first h₀ h₁ ho hw] at A B C D
  have h2 : (2 : 𝕜) • (placeSum (𝕜 := 𝕜) rot pair w₂ o 1 -
      placeSum rot pair w₂ o (Equiv.swap 0 2 * Equiv.swap 1 3)) = 0 := by
    linear_combination (norm := module) A - B - C + D
  exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

end Places

/-! ### The two vertices at the ends of an edge -/

/-- The six ways of joining correspond to the image of the first free end and the direction of
the numbering. -/
theorem sum_vertexGluingSign_eq {𝕜 : Type*} [Field 𝕜] {M : Type*} [AddCommGroup M] [Module 𝕜 M]
    (A : Fin 3 → Equiv.Perm (Fin 4) → M) (F : Equiv.Perm (Fin 4)) :
    ∑ σ : Equiv.Perm (Fin 3), (vertexGluingSign σ : 𝕜) •
        A (σ 0) (if σ 1 = σ 0 + 1 then F else F * Equiv.swap 2 3) =
      -∑ j, (A j F - A j (F * Equiv.swap 2 3)) := by
  have hbij : Function.Bijective fun σ : Equiv.Perm (Fin 3) =>
      (σ 0, decide (σ 1 = σ 0 + 1)) := by decide +kernel
  have hsign : ∀ σ : Equiv.Perm (Fin 3),
      vertexGluingSign σ = if σ 1 = σ 0 + 1 then -1 else 1 := by
    unfold vertexGluingSign
    decide +kernel
  rw [Fintype.sum_equiv (Equiv.ofBijective _ hbij) _
    (fun p => (if p.2 then -1 else 1 : 𝕜) • A p.1 (if p.2 then F else F * Equiv.swap 2 3))
    (fun σ => by by_cases h : σ 1 = σ 0 + 1 <;> simp [hsign, h]), Fintype.sum_prod_type,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [sub_eq_add_neg, add_comm]

/-- Where the four places lie for the two vertices at the ends of an edge. -/
theorem placeShift_table : ∀ σ : Equiv.Perm (Fin 3),
    let F := if σ 1 = σ 0 + 1 then Equiv.swap 0 2 * Equiv.swap 1 3 else
      Equiv.swap 0 2 * Equiv.swap 1 3 * Equiv.swap (2 : Fin 4) 3
    let F' := if σ 1 = σ 0 + 1 then 1 else Equiv.swap (2 : Fin 4) 3
    (placeShift (σ 0) (F.symm 0) = (σ 1).castSucc ∧
        placeShift (σ 0) (F.symm 1) = (σ 2).castSucc ∧
        placeShift (σ 0) (F.symm 2) = 3 ∧ placeShift (σ 0) (F.symm 3) = (σ 0).castSucc) ∧
      placeShift (σ 0) (F'.symm 0) = 3 ∧ placeShift (σ 0) (F'.symm 1) = (σ 0).castSucc ∧
        placeShift (σ 0) (F'.symm 2) = (σ 1).castSucc ∧
        placeShift (σ 0) (F'.symm 3) = (σ 2).castSucc := by
  decide +kernel

section Edge

variable {E₁ E₂ : Type*} [Finite E₁] [Finite E₂] [DecidableEq E₁] [DecidableEq E₂]
  (G₁ : RibbonThreeGraph E₁) (G₂ : RibbonThreeGraph E₂) (u : E₁ × Bool) (d : E₂ × Bool)

/-- The place of a half-edge of the first graph around the edge of `u`: the four half-edges next
to this edge take the places of the free ends of the second graph and of the free end of the
edge. -/
def placeOf (z : E₁ × Bool) : (E₁ × Bool) ⊕ (E₂ × Bool) :=
  if z = G₁.rot u then .inr (G₂.freeEnd d 0)
  else if z = G₁.rot (G₁.rot u) then .inr (G₂.freeEnd d 1)
  else if z = G₁.rot (otherEnd u) then .inr (G₂.freeEnd d 2)
  else if z = G₁.rot (G₁.rot (otherEnd u)) then .inl (G₁.rot (otherEnd u))
  else .inl z

/-- The edges of the reference graph of the family. -/
def baseMap : (E₁ × Bool) ⊕ (E₂ × Bool) → (E₁ × Bool) ⊕ (E₂ × Bool) :=
  Sum.elim
    (fun z => if z = otherEnd u then .inl (G₁.rot (G₁.rot (otherEnd u)))
      else if z = G₁.rot (G₁.rot (otherEnd u)) then .inl (otherEnd u)
      else if z = G₁.rot (otherEnd u) then
        placeOf G₁ G₂ u d (otherEnd (G₁.rot (G₁.rot (otherEnd u))))
      else placeOf G₁ G₂ u d (otherEnd z))
    fun y => if y = G₂.freeEnd d 0 then placeOf G₁ G₂ u d (otherEnd (G₁.rot u))
      else if y = G₂.freeEnd d 1 then placeOf G₁ G₂ u d (otherEnd (G₁.rot (G₁.rot u)))
      else if y = G₂.freeEnd d 2 then placeOf G₁ G₂ u d (otherEnd (G₁.rot (otherEnd u)))
      else .inr (otherEnd y)

variable {G₁ G₂ u d}

omit [DecidableEq E₁] in
/-- The half-edges at two different vertices are different. -/
theorem ne_of_not_sameCycle {x y : E₁ × Bool} (h : ¬G₁.rot.SameCycle x y) {p q : E₁ × Bool}
    (hp : p ∈ [x, G₁.rot x, G₁.rot (G₁.rot x)]) (hq : q ∈ [y, G₁.rot y, G₁.rot (G₁.rot y)]) :
    p ≠ q := by
  have hmem : ∀ z w, w ∈ [z, G₁.rot z, G₁.rot (G₁.rot z)] → G₁.rot.SameCycle z w := by
    intro z w hw
    fin_cases hw
    exacts [Equiv.Perm.SameCycle.refl _ _, ⟨1, rfl⟩, ⟨2, rfl⟩]
  rintro rfl
  exact h ((hmem _ _ hp).trans (hmem _ _ hq).symm)

variable (hne : ¬G₁.rot.SameCycle u (otherEnd u))
include hne

omit [DecidableEq E₁] in
/-- The six half-edges around the edge of `u` are different. -/
theorem edge_star_ne :
    (G₁.rot u ≠ G₁.rot (G₁.rot u) ∧ G₁.rot u ≠ G₁.rot (otherEnd u) ∧
        G₁.rot u ≠ G₁.rot (G₁.rot (otherEnd u))) ∧
      (G₁.rot (G₁.rot u) ≠ G₁.rot (otherEnd u) ∧
        G₁.rot (G₁.rot u) ≠ G₁.rot (G₁.rot (otherEnd u))) ∧
      G₁.rot (otherEnd u) ≠ G₁.rot (G₁.rot (otherEnd u)) :=
  ⟨⟨(G₁.rot_ne _).symm, ne_of_not_sameCycle hne (by simp) (by simp),
      ne_of_not_sameCycle hne (by simp) (by simp)⟩,
    ⟨ne_of_not_sameCycle hne (by simp) (by simp), ne_of_not_sameCycle hne (by simp) (by simp)⟩,
    (G₁.rot_ne _).symm⟩

omit [DecidableEq E₂] in
/-- The places of the four half-edges next to the edge of `u`. -/
theorem placeOf_star :
    placeOf G₁ G₂ u d (G₁.rot u) = .inr (G₂.freeEnd d 0) ∧
      placeOf G₁ G₂ u d (G₁.rot (G₁.rot u)) = .inr (G₂.freeEnd d 1) ∧
      placeOf G₁ G₂ u d (G₁.rot (otherEnd u)) = .inr (G₂.freeEnd d 2) ∧
      placeOf G₁ G₂ u d (G₁.rot (G₁.rot (otherEnd u))) = .inl (G₁.rot (otherEnd u)) := by
  obtain ⟨⟨ab, ac, ae⟩, ⟨bc, be⟩, ce⟩ := edge_star_ne hne
  simp [placeOf, ab.symm, ac.symm, ae.symm, bc.symm, be.symm, ce.symm]

/-- The reference edges pair the places as the edges pair the half-edges. -/
theorem baseMap_placeOf {z : E₁ × Bool} (hz' : z ≠ otherEnd u) :
    baseMap G₁ G₂ u d (placeOf G₁ G₂ u d z) = placeOf G₁ G₂ u d (otherEnd z) := by
  obtain ⟨⟨ab, ac, ae⟩, ⟨bc, be⟩, ce⟩ := edge_star_ne hne
  obtain ⟨p0, p1, p2, p3⟩ := placeOf_star (G₂ := G₂) (d := d) hne
  have hc : G₁.rot (otherEnd u) ≠ otherEnd u := G₁.rot_ne _
  by_cases za : z = G₁.rot u
  · subst za
    rw [p0]
    simp [baseMap]
  by_cases zb : z = G₁.rot (G₁.rot u)
  · subst zb
    rw [p1]
    simp [baseMap, (G₂.freeEnd_injective d).eq_iff]
  by_cases zc : z = G₁.rot (otherEnd u)
  · subst zc
    rw [p2]
    simp [baseMap, (G₂.freeEnd_injective d).eq_iff]
  by_cases ze : z = G₁.rot (G₁.rot (otherEnd u))
  · subst ze
    rw [p3]
    simp [baseMap, hc, ce]
  rw [show placeOf G₁ G₂ u d z = .inl z by simp [placeOf, za, zb, zc, ze]]
  simp [baseMap, hz', zc, ze]

omit [DecidableEq E₂] in
/-- Places are kept half-edges. -/
theorem isKept_placeOf (hd : G₂.IsLoopFreeAt d) {z : E₁ × Bool} (hz : z ≠ u) :
    IsKept G₁ G₂ u d (placeOf G₁ G₂ u d z) := by
  unfold placeOf
  split_ifs with ha hb hc he
  · exact hd 0
  · exact hd 1
  · exact hd 2
  · exact fun h => hne (Equiv.Perm.sameCycle_apply_right.1 h)
  · intro h
    obtain ⟨i, hi⟩ := (G₁.sameCycle_iff_exists_pow u z).1 h
    fin_cases i
    exacts [hz hi.symm, ha hi.symm, hb hi.symm]

omit [DecidableEq E₂] in
/-- A kept half-edge is one of the two on the new edge, lies on an inner edge of the second
graph, or is a place. -/
theorem kept_cases {x : (E₁ × Bool) ⊕ (E₂ × Bool)} (hx : IsKept G₁ G₂ u d x) :
    x = .inl (otherEnd u) ∨ x = .inl (G₁.rot (G₁.rot (otherEnd u))) ∨
      (∃ y, x = .inr y ∧ ¬G₂.rot.SameCycle d y ∧ ¬G₂.rot.SameCycle d (otherEnd y)) ∨
      ∃ z, z ≠ u ∧ z ≠ otherEnd u ∧ placeOf G₁ G₂ u d z = x := by
  obtain ⟨p0, p1, p2, p3⟩ := placeOf_star (G₂ := G₂) (d := d) hne
  have hnea : ∀ p ∈ [G₁.rot u, G₁.rot (G₁.rot u), G₁.rot (otherEnd u),
      G₁.rot (G₁.rot (otherEnd u))], p ≠ u ∧ p ≠ otherEnd u := by
    intro p hp
    fin_cases hp
    · exact ⟨G₁.rot_ne _, ne_of_not_sameCycle hne (by simp) (by simp)⟩
    · exact ⟨G₁.toTrivalentRibbonGraph.rot_rot_ne _, ne_of_not_sameCycle hne (by simp) (by simp)⟩
    · exact ⟨(ne_of_not_sameCycle hne (by simp) (by simp)).symm, G₁.rot_ne _⟩
    · exact ⟨(ne_of_not_sameCycle hne (by simp) (by simp)).symm,
        G₁.toTrivalentRibbonGraph.rot_rot_ne _⟩
  rcases x with z | y
  · by_cases h1 : z = otherEnd u
    · exact Or.inl (by rw [h1])
    by_cases h2 : z = G₁.rot (G₁.rot (otherEnd u))
    · exact Or.inr (Or.inl (by rw [h2]))
    refine Or.inr (Or.inr (Or.inr ?_))
    by_cases h3 : z = G₁.rot (otherEnd u)
    · obtain ⟨he₁, he₂⟩ := hnea (G₁.rot (G₁.rot (otherEnd u))) (by simp)
      exact ⟨_, he₁, he₂, h3 ▸ p3⟩
    refine ⟨z, fun e => hx (e ▸ Equiv.Perm.SameCycle.refl _ _), h1, ?_⟩
    have ha : z ≠ G₁.rot u := fun e => hx ⟨1, e.symm⟩
    have hb : z ≠ G₁.rot (G₁.rot u) := fun e => hx ⟨2, e.symm⟩
    simp [placeOf, ha, hb, h2, h3]
  · rcases G₂.exists_freeEnd_or_not_sameCycle d y with ⟨i, rfl⟩ | hy
    · refine Or.inr (Or.inr (Or.inr ?_))
      fin_cases i
      exacts [⟨_, (hnea _ (by simp)).1, (hnea _ (by simp)).2, p0⟩,
        ⟨_, (hnea _ (by simp)).1, (hnea _ (by simp)).2, p1⟩,
        ⟨_, (hnea _ (by simp)).1, (hnea _ (by simp)).2, p2⟩]
    · exact Or.inr (Or.inr (Or.inl ⟨y, rfl, hx, hy⟩))

omit hne in
/-- The reference edges on the inner edges of the second graph and on the new edge. -/
theorem baseMap_inner :
    (∀ y, ¬G₂.rot.SameCycle d (otherEnd y) → baseMap G₁ G₂ u d (.inr y) = .inr (otherEnd y)) ∧
      baseMap G₁ G₂ u d (.inl (otherEnd u)) = .inl (G₁.rot (G₁.rot (otherEnd u))) ∧
      baseMap G₁ G₂ u d (.inl (G₁.rot (G₁.rot (otherEnd u)))) = .inl (otherEnd u) := by
  refine ⟨fun y hy => ?_, by simp [baseMap],
    by simp [baseMap, G₁.toTrivalentRibbonGraph.rot_rot_ne]⟩
  have h : ∀ i, y ≠ G₂.freeEnd d i := fun i e => hy (by
    rw [e, freeEnd, otherEnd_invol]
    exact G₂.toTrivalentRibbonGraph.sameCycle_rot_pow d _)
  simp [baseMap, h]

/-- The reference edges keep the kept half-edges and form an involution on them. -/
theorem baseMap_spec (hd : G₂.IsLoopFreeAt d) {x : (E₁ × Bool) ⊕ (E₂ × Bool)}
    (hx : IsKept G₁ G₂ u d x) :
    IsKept G₁ G₂ u d (baseMap G₁ G₂ u d x) ∧
      baseMap G₁ G₂ u d (baseMap G₁ G₂ u d x) = x := by
  obtain ⟨hin, hu', he⟩ := baseMap_inner (G₁ := G₁) (G₂ := G₂) (u := u) (d := d)
  rcases kept_cases hne hx with rfl | rfl | ⟨y, rfl, hy, hy'⟩ | ⟨z, hz, hz', rfl⟩
  · rw [hu', he]
    exact ⟨fun h => hne (Equiv.Perm.sameCycle_apply_right.1 (Equiv.Perm.sameCycle_apply_right.1 h)),
      rfl⟩
  · rw [he, hu']
    exact ⟨fun h => hne h, rfl⟩
  · rw [hin y hy', hin _ (by rwa [otherEnd_invol]), otherEnd_invol]
    exact ⟨hy', rfl⟩
  · have h1 : otherEnd z ≠ u := fun e => hz' (by rw [← e, otherEnd_invol])
    have h2 : otherEnd z ≠ otherEnd u := fun e => hz (otherEnd.injective e)
    rw [baseMap_placeOf hne hz', baseMap_placeOf hne h2, otherEnd_invol]
    exact ⟨isKept_placeOf hne hd h1, rfl⟩

/-- The reference edges as a permutation of the kept half-edges. -/
def basePair (hd : G₂.IsLoopFreeAt d) : Equiv.Perm (Kept G₁ G₂ u d) :=
  Function.Involutive.toPerm (fun x => ⟨baseMap G₁ G₂ u d x.1, (baseMap_spec hne hd x.2).1⟩)
    fun x => Subtype.ext (baseMap_spec hne hd x.2).2

/-- The four places, as kept half-edges. -/
def places (hd : G₂.IsLoopFreeAt d) : Fin 4 ↪ Kept G₁ G₂ u d where
  toFun := ![⟨.inr (G₂.freeEnd d 0), hd 0⟩, ⟨.inr (G₂.freeEnd d 1), hd 1⟩,
    ⟨.inr (G₂.freeEnd d 2), hd 2⟩,
    ⟨.inl (G₁.rot (otherEnd u)), fun h => hne (Equiv.Perm.sameCycle_apply_right.1 h)⟩]
  inj' i j h := by
    have h' := congrArg Subtype.val h
    fin_cases i <;> fin_cases j <;>
      simp [(G₂.freeEnd_injective d).eq_iff] at h' ⊢

omit [DecidableEq E₁] [DecidableEq E₂] in
/-- The values of the places. -/
theorem places_val (hd : G₂.IsLoopFreeAt d) :
    (places hne hd 3).1 = .inl (G₁.rot (otherEnd u)) ∧
      ∀ i : Fin 3, (places hne hd i.castSucc).1 = .inr (G₂.freeEnd d i) := by
  refine ⟨rfl, fun i => ?_⟩
  fin_cases i <;> rfl

omit [DecidableEq E₂] in
/-- The places are those of the four half-edges next to the edge, in their order. -/
theorem places_eq (hd : G₂.IsLoopFreeAt d) :
    (places hne hd 0).1 = placeOf G₁ G₂ u d (G₁.rot u) ∧
      (places hne hd 1).1 = placeOf G₁ G₂ u d (G₁.rot (G₁.rot u)) ∧
      (places hne hd 2).1 = placeOf G₁ G₂ u d (G₁.rot (otherEnd u)) ∧
      (places hne hd 3).1 = placeOf G₁ G₂ u d (G₁.rot (G₁.rot (otherEnd u))) := by
  obtain ⟨p0, p1, p2, p3⟩ := placeOf_star (G₂ := G₂) (d := d) hne
  obtain ⟨h3, hi⟩ := places_val hne hd
  rw [p0, p1, p2, p3]
  exact ⟨hi 0, hi 1, hi 2, h3⟩

/-- Reading a gluing at an end of the edge on the reference graph. -/
theorem glueMap_eq_baseMap {σ : Equiv.Perm (Fin 3)} {d₀ : E₁ × Bool}
    (hd₀ : d₀ = u ∨ d₀ = otherEnd u) (h₀ : G₁.IsLoopFreeAt d₀)
    (T : (E₁ × Bool) ⊕ (E₂ × Bool) → (E₁ × Bool) ⊕ (E₂ × Bool))
    (hin : ∀ y, ¬G₂.rot.SameCycle d y → ¬G₂.rot.SameCycle d (otherEnd y) →
      T (.inr y) = .inr y)
    (hu : T (.inl (otherEnd u)) = .inl (otherEnd d₀))
    (he : T (.inl (G₁.rot (G₁.rot (otherEnd u)))) = .inr (G₂.freeEnd d (σ 0)))
    (hz : ∀ z, z ≠ u → z ≠ otherEnd u → T (placeOf G₁ G₂ u d z) =
      if z = G₁.rot d₀ then .inr (G₂.freeEnd d (σ 1))
      else if z = G₁.rot (G₁.rot d₀) then .inr (G₂.freeEnd d (σ 2)) else .inl z)
    {x : (E₁ × Bool) ⊕ (E₂ × Bool)} (hx : IsKept G₁ G₂ u d x) :
    glueMap G₁ G₂ d₀ d σ (T x) = T (baseMap G₁ G₂ u d x) := by
  obtain ⟨bin, bu, be⟩ := baseMap_inner (G₁ := G₁) (G₂ := G₂) (u := u) (d := d)
  rcases kept_cases hne hx with rfl | rfl | ⟨y, rfl, hy, hy'⟩ | ⟨z, hz1, hz2, rfl⟩
  · rw [bu, hu, he]
    exact glueMap_freeEnd_left σ 0
  · rw [be, he, hu, glueMap_freeEnd_right, Equiv.symm_apply_apply]
    rfl
  · rw [bin y hy', hin y hy hy', hin _ hy' (by rwa [otherEnd_invol]), glueMap_inr σ hy']
  · have h1 : otherEnd z ≠ u := fun e => hz2 (by rw [← e, otherEnd_invol])
    have h2 : otherEnd z ≠ otherEnd u := fun e => hz1 (otherEnd.injective e)
    have hloop₁ : otherEnd (G₁.rot d₀) ≠ G₁.rot d₀ ∧
        otherEnd (G₁.rot d₀) ≠ G₁.rot (G₁.rot d₀) :=
      ⟨fun e => h₀ 1 ⟨1, e.symm⟩, fun e => h₀ 1 ⟨2, e.symm⟩⟩
    have hloop₂ : otherEnd (G₁.rot (G₁.rot d₀)) ≠ G₁.rot d₀ ∧
        otherEnd (G₁.rot (G₁.rot d₀)) ≠ G₁.rot (G₁.rot d₀) :=
      ⟨fun e => h₀ 2 ⟨1, e.symm⟩, fun e => h₀ 2 ⟨2, e.symm⟩⟩
    rw [baseMap_placeOf hne hz2, hz z hz1 hz2, hz _ h1 h2]
    by_cases ha : z = G₁.rot d₀
    · subst ha
      rw [if_pos rfl, if_neg hloop₁.1, if_neg hloop₁.2, glueMap_freeEnd_right,
        Equiv.symm_apply_apply]
      rfl
    rw [if_neg ha]
    by_cases hb : z = G₁.rot (G₁.rot d₀)
    · subst hb
      rw [if_pos rfl, if_neg hloop₂.1, if_neg hloop₂.2, glueMap_freeEnd_right,
        Equiv.symm_apply_apply]
      rfl
    rw [if_neg hb]
    by_cases ha' : otherEnd z = G₁.rot d₀
    · rw [if_pos ha', show z = G₁.freeEnd d₀ 1 by rw [← otherEnd_invol z, ha']; rfl]
      exact glueMap_freeEnd_left σ 1
    rw [if_neg ha']
    by_cases hb' : otherEnd z = G₁.rot (G₁.rot d₀)
    · rw [if_pos hb', show z = G₁.freeEnd d₀ 2 by rw [← otherEnd_invol z, hb']; rfl]
      exact glueMap_freeEnd_left σ 2
    rw [if_neg hb', glueMap_inl]
    intro h
    obtain ⟨i, hi⟩ := (G₁.sameCycle_iff_exists_pow _ _).1 h
    fin_cases i
    · rcases hd₀ with rfl | rfl
      exacts [h1 hi.symm, h2 hi.symm]
    · exact ha' hi.symm
    · exact hb' hi.symm

/-- The signed sums at the two ends of an edge are equal. -/
theorem signedSum_otherEnd {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (hu : G₁.IsLoopFreeAt u)
    (hu' : G₁.IsLoopFreeAt (otherEnd u)) (hd : G₂.IsLoopFreeAt d) :
    signedSum G₁ G₂ (otherEnd u) d 𝕜 = signedSum G₁ G₂ u d 𝕜 := by
  classical
  obtain ⟨⟨ab, ac, ae⟩, ⟨bc, be⟩, ce⟩ := edge_star_ne hne
  obtain ⟨q3, qi⟩ := places_val hne hd
  obtain ⟨q0a, q1b, q2c, q3e⟩ := places_eq hne hd
  obtain ⟨bin, bu, -⟩ := baseMap_inner (G₁ := G₁) (G₂ := G₂) (u := u) (d := d)
  set o := places hne hd with ho
  set R := keptRot G₁ G₂ u d with hR
  set P := basePair hne hd with hP
  let w₀ : Kept G₁ G₂ u d := ⟨.inl (otherEnd u), hne⟩
  let w₁ : Kept G₁ G₂ u d := R w₀
  let w₂ : Kept G₁ G₂ u d := R w₁
  have hR3 : ∀ x, R (R (R x)) = x := fun x => Subtype.ext (by
    obtain ⟨a | b, hx⟩ := x <;> simp [hR, keptRot_val, G₁.rot_rot_rot, G₂.rot_rot_rot])
  have hRne : ∀ x, R x ≠ x := fun x e => by
    obtain ⟨a | b, hx⟩ := x <;> have e' := congrArg Subtype.val e <;>
      simp [hR, keptRot_val, G₁.rot_ne, G₂.rot_ne] at e'
  have hPinv : ∀ x, P (P x) = x := fun x => Subtype.ext (baseMap_spec hne hd x.2).2
  have hout : ∀ x : Kept G₁ G₂ u d, x.1.isLeft → x.1 ≠ .inl (G₁.rot (otherEnd u)) →
      x ∉ Set.range o := by
    rintro x hx hx' ⟨i, rfl⟩
    induction i using Fin.lastCases with
    | last => exact hx' q3
    | cast i => rw [qi] at hx; simp at hx
  have hw2o : ∀ i, o i ≠ w₂ := fun i e => hout w₂ rfl
    (fun e' => ce.symm (Sum.inl.inj e')) ⟨i, e⟩
  have hw0o : w₀ ∉ Set.range o := hout w₀ rfl fun e => G₁.rot_ne _ (Sum.inl.inj e).symm
  have hw2r : ∀ b h, (⟨.inr b, h⟩ : Kept G₁ G₂ u d) ≠ w₂ := fun b h e => by
    simpa [w₂, w₁, w₀, hR, keptRot_val] using congrArg Subtype.val e
  have hvia : ∀ π : Equiv.Perm (Fin 4), (π.viaEmbedding o)⁻¹ = π⁻¹.viaEmbedding o := fun π =>
    (map_inv (Equiv.Perm.viaEmbeddingHom o) π).symm
  -- the insertions cancel for every arrangement
  have hslide : ∀ π : Equiv.Perm (Fin 4),
      ∑ j : Fin 3, twistClass 𝕜 R P (π.viaEmbedding o * insertAt w₂ (o j.castSucc)) = 0 := by
    classical
    intro π
    have : Fintype (Kept G₁ G₂ u d) := Fintype.ofFinite _
    simp only [← twistClass_conj]
    have hfix : ∀ (π' : Equiv.Perm (Fin 4)) x, x ∉ Set.range o → π'.viaEmbedding o x = x :=
      fun π' x hx => Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hx
    set P' := (π.viaEmbedding o)⁻¹ * P * π.viaEmbedding o with hP'
    have hw2 : w₂ ∉ Set.range o := fun ⟨i, hi⟩ => hw2o i hi
    have hP'w : P' w₀ = w₂ := by
      have : P w₀ = w₂ := Subtype.ext bu
      rw [hP', hvia]
      simp [hfix _ _ hw0o, this, hfix _ _ hw2]
    have key := sum_twistClass_insertAt_eq_zero (𝕜 := 𝕜) (rot := R) (pair := P')
      (w₀ := w₀) (w₁ := w₁) (w₂ := w₂) rfl rfl (hR3 w₀) hP'w
      (fun x => by simp [hP', hPinv]) hR3 hRne
      (D := Finset.univ.filter fun x : Kept G₁ G₂ u d => x.1.isRight)
      (B := Finset.univ.map ⟨fun j : Fin 3 => o j.castSucc,
        o.injective.comp (Fin.castSucc_injective 3)⟩) ?_ ?_
        ⟨by simp [w₀], by simp [w₁, hR, w₀, keptRot_val],
        by simp [w₂, w₁, hR, w₀, keptRot_val]⟩ ?_
    · rw [Finset.sum_map] at key
      exact key
    · intro x hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hx
      simp [qi]
    · intro x hx
      obtain ⟨a | b, hx'⟩ := x <;> simp [hR, keptRot_val] at hx ⊢
    · intro x hx
      obtain ⟨⟨a | y, hy⟩, rfl⟩ : ∃ x', x' = x := ⟨x, rfl⟩
      · simp at hx
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Sum.isRight_inr,
        Finset.mem_map, Function.Embedding.coeFn_mk, not_exists] at hx
      have hmemy : ∀ i : Fin 4, (o i).1 ≠ .inr y := by
        intro i e
        induction i using Fin.lastCases with
        | last => exact absurd (q3.symm.trans e) (by simp)
        | cast j => exact hx j (Subtype.ext e)
      have hy' : ¬G₂.rot.SameCycle d (otherEnd y) := by
        intro h
        obtain ⟨i, hi⟩ := (G₂.sameCycle_iff_exists_pow _ _).1 h
        exact hmemy i.castSucc (by rw [qi, freeEnd, hi, otherEnd_invol])
      have hyo : (⟨.inr y, hy⟩ : Kept G₁ G₂ u d) ∉ Set.range o := fun ⟨i, e⟩ =>
        hmemy i (congrArg Subtype.val e)
      have hPy : (P ⟨.inr y, hy⟩).1 = .inr (otherEnd y) := bin y hy'
      have hPo : P ⟨.inr y, hy⟩ ∉ Set.range o := by
        rintro ⟨i, e⟩
        have e' := (congrArg Subtype.val e).trans hPy
        induction i using Fin.lastCases with
        | last => exact absurd (q3.symm.trans e') (by simp)
        | cast j =>
          rw [qi] at e'
          refine hy ((G₂.sameCycle_iff_exists_pow _ _).2 ⟨j, ?_⟩)
          rw [← otherEnd_invol y, ← Sum.inr.inj e', freeEnd, otherEnd_invol]
      have hval : P' ⟨.inr y, hy⟩ = P ⟨.inr y, hy⟩ := by
        rw [hP', hvia]
        simp [hfix _ _ hyo, hfix _ _ hPo]
      rw [hval]
      refine ⟨Finset.mem_sdiff.2 ⟨by simp [hPy], fun h => ?_⟩, fun e => ?_⟩
      · obtain ⟨j, -, e⟩ := Finset.mem_map.1 h
        exact hPo ⟨j.castSucc, e⟩
      · exact otherEnd_ne y (Sum.inr.inj (hPy.symm.trans (congrArg Subtype.val e)))
  have hexch := placeSum_eq_placeSum_exchange (𝕜 := 𝕜) (rot := R) (pair := P) (w₂ := w₂)
    (o := o) (w₀ := w₀) (w₁ := w₁) rfl rfl (Subtype.ext q3)
    (fun e => ce (Sum.inl.inj (congrArg Subtype.val e))) hslide
  -- the exchange of the two vertices
  set θ := Equiv.swap (otherEnd u) u * Equiv.swap (G₁.rot (otherEnd u)) (G₁.rot u) *
    Equiv.swap (G₁.rot (G₁.rot (otherEnd u))) (G₁.rot (G₁.rot u)) with hθ
  have au := G₁.rot_ne u
  have bu' := G₁.toTrivalentRibbonGraph.rot_rot_ne u
  have cu := G₁.rot_ne (otherEnd u)
  have eu := G₁.toTrivalentRibbonGraph.rot_rot_ne (otherEnd u)
  have cross := fun {p q : E₁ × Bool} (hp : p ∈ [u, G₁.rot u, G₁.rot (G₁.rot u)])
    (hq : q ∈ [otherEnd u, G₁.rot (otherEnd u), G₁.rot (G₁.rot (otherEnd u))]) =>
    ne_of_not_sameCycle hne hp hq
  have uc : u ≠ G₁.rot (otherEnd u) := cross (by simp) (by simp)
  have ue : u ≠ G₁.rot (G₁.rot (otherEnd u)) := cross (by simp) (by simp)
  have av : G₁.rot u ≠ otherEnd u := cross (by simp) (by simp)
  have bv : G₁.rot (G₁.rot u) ≠ otherEnd u := cross (by simp) (by simp)
  have hθv : θ u = otherEnd u ∧ θ (otherEnd u) = u ∧
      θ (G₁.rot u) = G₁.rot (otherEnd u) ∧ θ (G₁.rot (otherEnd u)) = G₁.rot u ∧
      θ (G₁.rot (G₁.rot u)) = G₁.rot (G₁.rot (otherEnd u)) ∧
      θ (G₁.rot (G₁.rot (otherEnd u))) = G₁.rot (G₁.rot u) := by
    simp [hθ, Equiv.swap_apply_def, ab, ab.symm, ae, ae.symm, bc,
      bc.symm, ce, ce.symm, au, au.symm, bu', bu'.symm, cu, cu.symm, eu, eu.symm,
      uc, uc.symm, ue, ue.symm, av, av.symm, bv, bv.symm]
  have hθfix : ∀ z, z ≠ u → z ≠ otherEnd u → z ≠ G₁.rot u → z ≠ G₁.rot (otherEnd u) →
      z ≠ G₁.rot (G₁.rot u) → z ≠ G₁.rot (G₁.rot (otherEnd u)) → θ z = z := fun z a b c e f g => by
    simp [hθ, Equiv.swap_apply_def, a, b, c, e, f, g]
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hθv
  have hθrot : ∀ z, θ (G₁.rot z) = G₁.rot (θ z) := by
    intro z
    rcases eq_or_ne z u with rfl | a1
    · rw [t3, t1]
    rcases eq_or_ne z (otherEnd u) with rfl | a2
    · rw [t4, t2]
    rcases eq_or_ne z (G₁.rot u) with rfl | a3
    · rw [t5, t3]
    rcases eq_or_ne z (G₁.rot (otherEnd u)) with rfl | a4
    · rw [t6, t4]
    rcases eq_or_ne z (G₁.rot (G₁.rot u)) with rfl | a5
    · rw [G₁.rot_rot_rot, t1, t5, G₁.rot_rot_rot]
    rcases eq_or_ne z (G₁.rot (G₁.rot (otherEnd u))) with rfl | a6
    · rw [G₁.rot_rot_rot, t2, t6, G₁.rot_rot_rot]
    rw [hθfix z a1 a2 a3 a4 a5 a6]
    have hinj := G₁.rot.injective
    refine hθfix _ (fun e => a5 (hinj (e.trans (G₁.rot_rot_rot u).symm)))
      (fun e => a6 (hinj (e.trans (G₁.rot_rot_rot _).symm))) (fun e => a1 (hinj e))
      (fun e => a2 (hinj e)) (fun e => a3 (hinj e)) (fun e => a4 (hinj e))
  let Θ : Kept G₁ G₂ u d ≃ Kept G₁ G₂ (otherEnd u) d :=
    (Equiv.sumCongr θ (Equiv.refl _)).subtypeEquiv fun x => by
      rcases x with a | b
      · simp only [IsKept, Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl]
        rw [← t1, sameCycle_iff_of_semiconj θ G₁.rot G₁.rot hθrot]
      · rfl
  -- each gluing is a member of the family
  have hinner : ∀ (τ : Equiv.Perm (Fin 4)) (j : Fin 3) x, x ∉ Set.range o → x ≠ w₂ →
      (τ.viaEmbedding o * insertAt w₂ (o j.castSucc)).symm x = x := fun τ j x hx hx' => by
    rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
      (fun e => hx ⟨_, e.symm⟩) hx', Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hx]
  have hmark : ∀ (f : Equiv.Perm (Fin 4)) (j : Fin 3) (l m : Fin 4),
      placeShift j (f.symm l) = m →
      ((f * (placeShift j)⁻¹).viaEmbedding o * insertAt w₂ (o j.castSucc)).symm (o l) =
        if m = j.castSucc then w₂ else o m := by
    intro f j l m hm
    rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply]
    have hl : (f * (placeShift j)⁻¹) m = l := by simp [← hm]
    split_ifs with h
    · rw [Equiv.swap_apply_right, Equiv.Perm.viaEmbedding_apply, ← h, hl]
    · rw [Equiv.swap_apply_of_ne_of_ne (fun e => h (o.injective e)) (hw2o m),
        Equiv.Perm.viaEmbedding_apply, hl]
  have hnew : ∀ (f : Equiv.Perm (Fin 4)) (j : Fin 3),
      ((f * (placeShift j)⁻¹).viaEmbedding o * insertAt w₂ (o j.castSucc)).symm w₂ =
        o j.castSucc := fun f j => by
    rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ fun ⟨i, hi⟩ => hw2o i hi]
  have hw0 : w₀ ≠ w₂ := fun e => eu (Sum.inl.inj (congrArg Subtype.val e)).symm
  have hcast3 : ∀ k : Fin 3, (3 : Fin 4) ≠ k.castSucc := by decide
  have hclass : ∀ σ : Equiv.Perm (Fin 3),
      glueClass G₁ G₂ u d 𝕜 σ = placeClass R P w₂ o (σ 0)
          (if σ 1 = σ 0 + 1 then Equiv.swap 0 2 * Equiv.swap 1 3
            else Equiv.swap 0 2 * Equiv.swap 1 3 * Equiv.swap 2 3) ∧
        glueClass G₁ G₂ (otherEnd u) d 𝕜 σ = placeClass R P w₂ o (σ 0)
          (if σ 1 = σ 0 + 1 then 1 else Equiv.swap 2 3) := by
    intro σ
    obtain ⟨⟨A0, A1, A2, A3⟩, B0, B1, B2, B3⟩ := placeShift_table σ
    have hne12 : (σ 1).castSucc ≠ (σ 0).castSucc ∧ (σ 2).castSucc ≠ (σ 0).castSucc :=
      ⟨fun e => absurd (σ.injective (Fin.castSucc_injective 3 e)) (by decide),
        fun e => absurd (σ.injective (Fin.castSucc_injective 3 e)) (by decide)⟩
    constructor
    · generalize hf : (if σ 1 = σ 0 + 1 then Equiv.swap 0 2 * Equiv.swap 1 3
            else Equiv.swap 0 2 * Equiv.swap 1 3 * Equiv.swap (2 : Fin 4) 3) = f at A0 A1 A2 A3 ⊢
      rw [glueClass, dif_pos ⟨hu, hd⟩, placeClass, twistClass]
      set τ := (f * (placeShift (σ 0))⁻¹).viaEmbedding o * insertAt w₂ (o (σ 0).castSucc) with hτ
      refine modelClass_congr τ (fun x => ?_) (fun x => by simp [hR])
      obtain ⟨y, rfl⟩ := τ.symm.surjective x
      rw [Equiv.apply_symm_apply, ← Equiv.eq_symm_apply]
      refine Subtype.ext ?_
      rw [gluePair_val]
      let T : (E₁ × Bool) ⊕ (E₂ × Bool) → (E₁ × Bool) ⊕ (E₂ × Bool) := fun x =>
        if h : IsKept G₁ G₂ u d x then (τ.symm ⟨x, h⟩).1 else x
      have hT : ∀ x : Kept G₁ G₂ u d, T x.1 = (τ.symm x).1 := fun x => dif_pos x.2
      have hP1 : (P y).1 = baseMap G₁ G₂ u d y.1 := rfl
      rw [← hT y, ← hT (P y), hP1]
      refine glueMap_eq_baseMap hne (Or.inl rfl) hu T (fun z hz hz' => ?_) ?_ ?_
        (fun z hz hz' => ?_)
        y.2
      · rw [hT ⟨.inr z, hz⟩, hinner _ _ _ ?_ (hw2r z hz)]
        rintro ⟨i, e⟩
        have e' := congrArg Subtype.val e
        induction i using Fin.lastCases with
        | last => exact absurd (q3.symm.trans e') (by simp)
        | cast i =>
          rw [qi] at e'
          refine hz' ((G₂.sameCycle_iff_exists_pow _ _).2 ⟨i, ?_⟩)
          rw [← Sum.inr.inj e', freeEnd, otherEnd_invol]
      · exact (hT w₀).trans (by rw [hinner _ _ _ hw0o hw0])
      · exact (hT w₂).trans (by rw [hnew, qi])
      · by_cases za : z = G₁.rot u
        · subst za
          rw [if_pos rfl, ← q0a, hT, hmark f _ 0 _ A0, if_neg hne12.1, qi]
        by_cases zb : z = G₁.rot (G₁.rot u)
        · subst zb
          rw [if_neg za, if_pos rfl, ← q1b, hT, hmark f _ 1 _ A1, if_neg hne12.2, qi]
        rw [if_neg za, if_neg zb]
        by_cases zc : z = G₁.rot (otherEnd u)
        · subst zc
          rw [← q2c, hT, hmark f _ 2 _ A2, if_neg (hcast3 _), q3]
        by_cases ze : z = G₁.rot (G₁.rot (otherEnd u))
        · subst ze
          rw [← q3e, hT, hmark f _ 3 _ A3, if_pos rfl]
          rfl
        have hpl : placeOf G₁ G₂ u d z = .inl z := by simp [placeOf, za, zb, zc, ze]
        have hk : IsKept G₁ G₂ u d (.inl z) := hpl ▸ isKept_placeOf hne hd hz
        rw [hpl, hT ⟨.inl z, hk⟩, hinner _ _ _ (hout _ rfl fun e => zc (Sum.inl.inj e))
          fun e => ze (Sum.inl.inj (congrArg Subtype.val e))]
    · generalize hf : (if σ 1 = σ 0 + 1 then 1 else Equiv.swap (2 : Fin 4) 3) = f at B0 B1 B2 B3 ⊢
      rw [glueClass, dif_pos ⟨hu', hd⟩, placeClass, twistClass]
      set τ := (f * (placeShift (σ 0))⁻¹).viaEmbedding o * insertAt w₂ (o (σ 0).castSucc) with hτ
      refine modelClass_congr (Θ.symm.trans τ) (fun x => ?_) (fun x => ?_)
      · obtain ⟨y, rfl⟩ := (τ.symm.trans Θ).surjective x
        simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
        rw [← Equiv.eq_symm_apply, Equiv.symm_apply_eq]
        refine Subtype.ext ?_
        rw [gluePair_val]
        let T : (E₁ × Bool) ⊕ (E₂ × Bool) → (E₁ × Bool) ⊕ (E₂ × Bool) := fun x =>
          if h : IsKept G₁ G₂ u d x then Sum.map θ id (τ.symm ⟨x, h⟩).1 else x
        have hT : ∀ x : Kept G₁ G₂ u d, T x.1 = Sum.map θ id (τ.symm x).1 := fun x => dif_pos x.2
        have hΘ : ∀ x, (Θ x).1 = Sum.map θ id x.1 := fun x => rfl
        have hP1 : (P y).1 = baseMap G₁ G₂ u d y.1 := rfl
        rw [hΘ, hΘ, ← hT y, ← hT (P y), hP1]
        refine glueMap_eq_baseMap hne (Or.inr rfl) hu' T (fun z hz hz' => ?_) ?_ ?_
          (fun z hz hz' => ?_) y.2
        · rw [hT ⟨.inr z, hz⟩, hinner _ _ _ ?_ (hw2r z hz)]
          · rfl
          rintro ⟨i, e⟩
          have e' := congrArg Subtype.val e
          induction i using Fin.lastCases with
          | last => exact absurd (q3.symm.trans e') (by simp)
          | cast i =>
            rw [qi] at e'
            refine hz' ((G₂.sameCycle_iff_exists_pow _ _).2 ⟨i, ?_⟩)
            rw [← Sum.inr.inj e', freeEnd, otherEnd_invol]
        · refine (hT w₀).trans ?_
          rw [hinner _ _ _ hw0o hw0, otherEnd_invol]
          exact congrArg Sum.inl t2
        · exact (hT w₂).trans (by rw [hnew, qi]; rfl)
        · by_cases zc : z = G₁.rot (otherEnd u)
          · subst zc
            rw [if_pos rfl, ← q2c, hT, hmark f _ 2 _ B2, if_neg hne12.1, qi]
            rfl
          by_cases ze : z = G₁.rot (G₁.rot (otherEnd u))
          · subst ze
            rw [if_neg zc, if_pos rfl, ← q3e, hT, hmark f _ 3 _ B3, if_neg hne12.2, qi]
            rfl
          rw [if_neg zc, if_neg ze]
          by_cases za : z = G₁.rot u
          · subst za
            rw [← q0a, hT, hmark f _ 0 _ B0, if_neg (hcast3 _), q3]
            exact congrArg Sum.inl t4
          by_cases zb : z = G₁.rot (G₁.rot u)
          · subst zb
            rw [← q1b, hT, hmark f _ 1 _ B1, if_pos rfl]
            exact congrArg Sum.inl t6
          have hpl : placeOf G₁ G₂ u d z = .inl z := by simp [placeOf, za, zb, zc, ze]
          have hk : IsKept G₁ G₂ u d (.inl z) := hpl ▸ isKept_placeOf hne hd hz
          rw [hpl, hT ⟨.inl z, hk⟩, hinner _ _ _ (hout _ rfl fun e => zc (Sum.inl.inj e))
            fun e => ze (Sum.inl.inj (congrArg Subtype.val e))]
          exact congrArg Sum.inl (hθfix z hz hz' za zc zb ze)
      · obtain ⟨y, rfl⟩ := Θ.surjective x
        have hΘR : keptRot G₁ G₂ (otherEnd u) d (Θ y) = Θ (R y) := Subtype.ext (by
          obtain ⟨a | b, hy⟩ := y
          · exact congrArg Sum.inl (hθrot a).symm
          · rfl)
        simp [hΘR]
  have hsum : ∀ (d₀ : E₁ × Bool) (F : Equiv.Perm (Fin 4)),
      (∀ σ, glueClass G₁ G₂ d₀ d 𝕜 σ = placeClass R P w₂ o (σ 0)
        (if σ 1 = σ 0 + 1 then F else F * Equiv.swap 2 3)) →
      signedSum G₁ G₂ d₀ d 𝕜 = -placeSum R P w₂ o F := fun d₀ F h => by
    rw [signedSum, placeSum, ← sum_vertexGluingSign_eq (𝕜 := 𝕜) (placeClass R P w₂ o) F]
    exact Finset.sum_congr rfl fun σ _ => by rw [h σ]
  rw [hsum u _ fun σ => (hclass σ).1, hsum (otherEnd u) 1 fun σ => by
    rw [one_mul]; exact (hclass σ).2, hexch]

end Edge

end RibbonThreeGraph
