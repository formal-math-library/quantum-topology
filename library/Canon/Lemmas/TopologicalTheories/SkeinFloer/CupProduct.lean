/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TwistedVariety.TangentForm
import Canon.Lemmas.Goldman.Parabolic.FundamentalCycle
import Canon.Surface.StandardGenerators
import Mathlib.Algebra.Lie.Classical
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# The form of the twisted character variety is the cup product

Let `Σ` be a closed oriented surface with standard generators `aᵢ`, `bᵢ` of its fundamental group.
A twisted representation `ρ` acts on the traceless matrices through `π₁(Σ)`, as conjugation by `-1`
is the identity, and a tangent vector at `ρ` is a 1-cocycle of `π₁(Σ)` for this action.  The
symplectic form is the cup product of the cocycles, followed by the trace form and evaluated on the
fundamental class of `Σ`.

## Main results

* `FarTopology.SkeinFloer.twistedCharacterForm_eq_cupProduct`: in the cohomology of the group.
* `FarTopology.SkeinFloer.twistedCharacterForm_eq_singularCupProduct`: in singular cohomology.
-/

open Matrix AlgebraicTopology groupCohomology
open FurtherTheory.LagrangianFloer (relatorCocycle_eq relatorPrefix_eq)
open LieAlgebra.SpecialLinear (sl)
open scoped Manifold ContDiff Simplicial commutatorElement

noncomputable section

namespace FarTopology.SkeinFloer

section Word

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {π : Type*} [Group π]
  {A : Representation ℂ π (sl (Fin 2) ℂ)} {U : π → sl (Fin 2) ℂ}

/-- The element `x` of the group `π` is read by the function `F`: conjugation by the value of `F`
is the action of `x`, and the logarithmic derivative of `F` in the direction `v` is the value of
the cocycle `U` at `x`. -/
def IsReadBy (A : Representation ℂ π (sl (Fin 2) ℂ)) (U : π → sl (Fin 2) ℂ) (y v : E) (x : π)
    (F : E → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  (∀ X, (A x X).1 = F y * X.1 * (F y).adjugate) ∧ ∃ D, HasLogDerivAt F D y ∧ D v = (U x).1

variable {y v : E} (hU : ∀ g h, U (g * h) = U g + A g (U h))

include hU

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
/-- A cocycle vanishes at `1`. -/
theorem cocycle_apply_one : U 1 = 0 := by
  have h := hU 1 1
  rwa [mul_one, map_one, Module.End.one_apply, left_eq_add] at h

/-- Products are read by products. -/
theorem IsReadBy.mul {x x' : π} {F F' : E → Matrix (Fin 2) (Fin 2) ℂ}
    (h : IsReadBy A U y v x F) (h' : IsReadBy A U y v x' F') :
    IsReadBy A U y v (x * x') fun z => F z * F' z := by
  obtain ⟨hA, D, hD, hv⟩ := h
  obtain ⟨hA', D', hD', hv'⟩ := h'
  refine ⟨fun X => ?_, _, hD.mul hD', ?_⟩
  · rw [map_mul, Module.End.mul_apply, hA, hA', adjugate_mul_distrib]
    simp only [Matrix.mul_assoc]
  · rw [hU, hv, hv', ← hA]
    rfl

/-- Inverses are read by adjugates. -/
theorem IsReadBy.inv {x : π} {F : E → Matrix (Fin 2) (Fin 2) ℂ} (h : IsReadBy A U y v x F) :
    IsReadBy A U y v x⁻¹ fun z => (F z).adjugate := by
  obtain ⟨hA, D, hD, hv⟩ := h
  have hinv : ∀ X, (A x⁻¹ X).1 = (F y).adjugate * X.1 * F y := fun X => by
    have h := hA (A x⁻¹ X)
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at h
    rw [h, show (F y).adjugate * (F y * (A x⁻¹ X).1 * (F y).adjugate) * F y =
        (F y).adjugate * F y * (A x⁻¹ X).1 * ((F y).adjugate * F y) by
      simp only [Matrix.mul_assoc], adjugate_mul, hD.1, one_smul, Matrix.one_mul, Matrix.mul_one]
  refine ⟨fun X => by rw [hinv]; simp [adjugate_adjugate], _, hD.adjugate, ?_⟩
  have h2 := congrArg Subtype.val (hU x⁻¹ x)
  rw [inv_mul_cancel, cocycle_apply_one hU] at h2
  rw [hv, adjugate_eq_neg_of_trace_eq_zero (U x).2, Matrix.mul_neg, Matrix.neg_mul, ← hinv]
  exact neg_eq_of_add_eq_zero_left h2.symm

/-- Words are read by products. -/
theorem isReadBy_prod (L : List (π × (E → Matrix (Fin 2) (Fin 2) ℂ)))
    (hL : ∀ p ∈ L, IsReadBy A U y v p.1 p.2) :
    IsReadBy A U y v (L.map Prod.fst).prod fun z => (L.map fun p => p.2 z).prod := by
  induction L with
  | nil =>
    exact ⟨fun X => by simp, _, hasLogDerivAt_one y,
      (congrArg Subtype.val (cocycle_apply_one hU)).symm⟩
  | cons p L ih =>
    exact (hL p (by simp)).mul hU (ih fun q hq => hL q (by simp [hq]))

end Word

section Letters

variable {π : Type*} [Group π] {n : ℕ} (a b : Fin n → π)

/-- The letters of the relator `∏ ⁅aᵢ, bᵢ⁆` with the matrices of a tuple that belong to them. -/
def relatorLetters : List (π × (SurfaceTuple n → Matrix (Fin 2) (Fin 2) ℂ)) :=
  (List.ofFn fun i => [(a i, fun y => matrixAt y (Sum.inl i)),
    (b i, fun y => matrixAt y (Sum.inr i)),
    ((a i)⁻¹, fun y => (matrixAt y (Sum.inl i)).adjugate),
    ((b i)⁻¹, fun y => (matrixAt y (Sum.inr i)).adjugate)]).flatten

/-- The letters in the group. -/
theorem map_fst_relatorLetters : (relatorLetters a b).map Prod.fst =
    (List.ofFn fun i => [a i, b i, (a i)⁻¹, (b i)⁻¹]).flatten := by
  simp [relatorLetters, List.map_flatten, List.map_ofFn, Function.comp_def]

/-- The letters as matrices. -/
theorem map_snd_relatorLetters (y : SurfaceTuple n) :
    ((relatorLetters a b).map fun p => p.2 y) = surfaceLetters y := by
  simp [relatorLetters, surfaceLetters, commutatorLetters, List.map_flatten, List.map_ofFn,
    Function.comp_def]

/-- The number of letters. -/
theorem length_relatorLetters : (relatorLetters a b).length = 4 * n := by
  simp [relatorLetters, List.length_flatten, List.map_ofFn, Function.comp_def, mul_comm]

variable {a b} {A : Representation ℂ π (sl (Fin 2) ℂ)} {y v : SurfaceTuple n}
  {U : π → sl (Fin 2) ℂ}

/-- **The logarithmic derivatives of the prefixes of the relator are the values of the cocycle.** -/
theorem relatorCocycle_eq_cocycle (hy : ∀ s, (matrixAt y s).det = 1)
    (hA : ∀ s X, (A (Sum.elim a b s) X).1 = matrixAt y s * X.1 * (matrixAt y s).adjugate)
    (hU : ∀ g h, U (g * h) = U g + A g (U h))
    (hUv : ∀ s, (U (Sum.elim a b s)).1 = letterVariation y v s) {j : ℕ} (hj : j ≤ 4 * n) :
    relatorCocycle j y v = (U (((relatorLetters a b).map Prod.fst).take j).prod).1 := by
  have h : ∀ s, IsReadBy A U y v (Sum.elim a b s) fun z => matrixAt z s := fun s =>
    ⟨hA s, _, hasLogDerivAt_matrixAt (hy s), (hUv s).symm⟩
  obtain ⟨-, D, hD, hDv⟩ := isReadBy_prod hU ((relatorLetters a b).take j) fun p hp => by
    have hp := List.mem_of_mem_take hp
    simp only [relatorLetters, List.mem_flatten, List.mem_ofFn] at hp
    obtain ⟨-, ⟨i, rfl⟩, hp⟩ := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    exacts [h (Sum.inl i), h (Sum.inr i), (h (Sum.inl i)).inv hU, (h (Sum.inr i)).inv hU]
  rw [← List.map_take, ← hDv, relatorCocycle_eq hj]
  have h : (fun z => Matrix.of (prefixArray j z)) =
      fun z => (((relatorLetters a b).take j).map fun p => p.2 z).prod := funext fun z => by
    rw [← relatorPrefix_eq hj, List.map_take, map_snd_relatorLetters]
    rfl
  exact HasLogDerivAt.prefixDeriv_eq (by rw [h]; exact hD) v

end Letters

section Sum

variable {π V : Type*} [Group π] [AddCommGroup V] [Module ℂ V] {A : Representation ℂ π V}
  {B : LinearMap.BilinForm ℂ V}

/-- A group preserves a bilinear form as soon as its generators do. -/
theorem bilinForm_apply_apply {s : Set π} (hs : Subgroup.closure s = ⊤)
    (h : ∀ g ∈ s, ∀ X Y, B (A g X) (A g Y) = B X Y) (g : π) :
    ∀ X Y, B (A g X) (A g Y) = B X Y := by
  have hg : g ∈ Subgroup.closure s := hs ▸ trivial
  induction hg using Subgroup.closure_induction with
  | mem g hg => exact h g hg
  | one => exact fun X Y => by simp
  | mul g h _ _ hg hh => exact fun X Y => by simp only [map_mul, Module.End.mul_apply, hg, hh]
  | inv g _ hg =>
    have h : ∀ X, A g (A g⁻¹ X) = X := fun X => by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    exact fun X Y => by rw [← hg, h, h]

variable {U W : π → V} (hB : ∀ g X Y, B (A g X) (A g Y) = B X Y) (hs : ∀ X Y, B X Y = B Y X)
  (hU : ∀ g h, U (g * h) = U g + A g (U h)) (hW : ∀ g h, W (g * h) = W g + A g (W h))

include hB hs hU hW

/-- The antisymmetrised sum along the prefixes of a word and the cup product along the word. -/
theorem sum_prefixes_eq (L : List π) :
    ∑ j ∈ Finset.range L.length, (B (U (L.take j).prod) (W (L.take (j + 1)).prod) -
        B (W (L.take j).prod) (U (L.take (j + 1)).prod)) =
      2 * ∑ i : Fin L.length, B (U (L.take i).prod) (A (L.take i).prod (W L[i])) +
        (L.map fun l => B (U l) (W l)).sum - B (U L.prod) (W L.prod) := by
  let K : ℕ → ℂ := fun j => B (U (L.take j).prod) (W (L.take j).prod)
  have hK : ∑ i : Fin L.length, (K (i + 1) - K i) = B (U L.prod) (W L.prod) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => K (i + 1) - K i), Finset.sum_range_sub]
    have h := hU 1 1
    rw [mul_one, map_one, Module.End.one_apply, left_eq_add] at h
    simp [K, h]
  rw [Finset.sum_range, ← hK, Finset.mul_sum, ← Fin.sum_univ_fun_getElem, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : (L.take (i + 1)).prod = (L.take i).prod * L[i] := List.prod_take_succ _ _ i.2
  have h2 := hB (L.take i).prod (U L[i]) (W L[i])
  have h3 := hs (W (L.take i).prod) (A (L.take i).prod (U L[i]))
  have h4 := hs (W (L.take i).prod) (U (L.take i).prod)
  simp only [K, hp, hU, hW, map_add, LinearMap.add_apply, Fin.getElem_fin] at h2 h3 ⊢
  linear_combination h2 - h3 - h4

/-- The cup product on the chain of the relator, through its values along the word. -/
theorem linearCombination_relatorChain_eq {n : ℕ} (a b : Fin n → π) (c : Fin 0 → π)
    (hab : (List.ofFn fun i => ⁅a i, b i⁆).prod = 1) {L : List π}
    (hL : L = (List.ofFn fun i => [a i, b i, (a i)⁻¹, (b i)⁻¹]).flatten) :
    2 * Finsupp.linearCombination ℤ (fun gh : π × π => B (U gh.1) (A gh.1 (W gh.2)))
        (Goldman.relatorChain a b c) =
      ∑ j ∈ Finset.range L.length, (B (U (L.take j).prod) (W (L.take (j + 1)).prod) -
        B (W (L.take j).prod) (U (L.take (j + 1)).prod)) := by
  have hone : ∀ {V' : π → V}, (∀ g h, V' (g * h) = V' g + A g (V' h)) → V' 1 = 0 :=
    fun {V'} hV => by
      have h := hV 1 1
      rwa [mul_one, map_one, Module.End.one_apply, left_eq_add] at h
  have hinv : ∀ {V' : π → V}, (∀ g h, V' (g * h) = V' g + A g (V' h)) →
      ∀ g, A g (V' g⁻¹) = -V' g := fun {V'} hV g => by
    have h := hV g g⁻¹
    rw [mul_inv_cancel, hone hV] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  have hK : ∀ g, B (U g⁻¹) (W g⁻¹) = B (U g) (W g) := fun g => by
    rw [← hB g, hinv hU, hinv hW, map_neg, map_neg, LinearMap.neg_apply, neg_neg]
  have h1 : L.prod = 1 := by
    rw [← hab, hL]
    simp [List.prod_flatten, List.map_ofFn, Function.comp_def, commutatorElement_def, mul_assoc]
  have hLK : (L.map fun l => B (U l) (W l)).sum =
      2 * ∑ i, (B (U (a i)) (W (a i)) + B (U (b i)) (W (b i))) := by
    simp only [hL, List.map_flatten, List.map_ofFn, List.sum_flatten, Function.comp_def,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hK, List.sum_ofFn, add_zero,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [sum_prefixes_eq hB hs hU hW, h1, hone hU, hLK, Goldman.relatorChain,
    Goldman.fanChain, List.ofFn_zero, List.append_nil, ← hL]
  simp only [map_sub, map_sum, map_add, Finsupp.linearCombination_single, one_smul, hinv hW,
    hone hU, map_zero, LinearMap.zero_apply, smul_zero, add_zero, sub_zero, map_neg]
  simp only [← neg_add, Finset.sum_neg_distrib]
  ring

end Sum

section Surface

attribute [local instance 100] LieRing.ofAssociativeRing

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {x : S} {n : ℕ}
  {a b : Fin n → FundamentalGroup.Concat S x} {c : Fin 0 → FundamentalGroup.Concat S x}
  {y v w : SurfaceTuple n}

/-- **The form of the twisted character variety is the cup product**
`H¹(Σ; Ad ρ) × H¹(Σ; Ad ρ) → H²(Σ; ℂ) ≅ ℂ` of a closed oriented surface with standard generators:
at tangent vectors `v`, `w` of a twisted representation `y`, whose adjoint action on the traceless
matrices is `A`, it is the cup product of the 1-cocycles `U`, `W` with the values `v y⁻¹`, `w y⁻¹`
at the generators, paired by `tr (X Y)` and evaluated on the fundamental class `z`. -/
theorem twistedCharacterForm_eq_cupProduct (hab : Surface.IsStandardGeneratorSystem o x a b c)
    (hy : y ∈ twistedRepresentations n)
    {A : Representation ℂ (FundamentalGroup.Concat S x) (sl (Fin 2) ℂ)}
    (hA : ∀ s X, (A (Sum.elim a b s) X).1 = Matrix.of (y s) * X.1 * (Matrix.of (y s))⁻¹)
    {U W : cocycles₁ (Rep.of A)}
    (hU : ∀ s, (U (Sum.elim a b s)).1 = Matrix.of (v s) * (Matrix.of (y s))⁻¹)
    (hW : ∀ s, (W (Sum.elim a b s)).1 = Matrix.of (w s) * (Matrix.of (y s))⁻¹) {z}
    (hz : Goldman.IsFundamentalGroupCycle o x z) :
    twistedCharacterForm n y v w =
      z.sum fun gh m => m • ((U gh.1).1 * (A gh.1 (W gh.2)).1).trace := by
  obtain ⟨⟨hS, hgen, hrel⟩, ⟨γ, -, -, hγ, -⟩, hcyc⟩ := hab
  have := hS.t2Space
  have := hS.compactSpace
  have : IsManifold (𝓡∂ 2) 1 S := .of_le (n := ∞) (by simp)
  have : BoundarylessManifold (𝓡∂ 2) S :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty (by simpa using hγ.symm)
  have hinv : ∀ s, (matrixAt y s)⁻¹ = (matrixAt y s).adjugate := fun s => by
    rw [Matrix.inv_def, hy.1 s, Ring.inverse_one, one_smul]
  let B : LinearMap.BilinForm ℂ (sl (Fin 2) ℂ) :=
    traceForm₂.compl₁₂ (sl (Fin 2) ℂ).toSubmodule.subtype (sl (Fin 2) ℂ).toSubmodule.subtype
  have hA' : ∀ s X, (A (Sum.elim a b s) X).1 = matrixAt y s * X.1 * (matrixAt y s).adjugate :=
    fun s X => (hA s X).trans (congrArg _ (hinv s))
  have h : ∀ s X Y, B (A (Sum.elim a b s) X) (A (Sum.elim a b s) Y) = B X Y := fun s X Y => by
    have h := traceForm₂_conjAction (specialAt hy.1 s) X.1 Y.1
    rw [conjAction_apply, conjAction_apply] at h
    exact (congrArg₂ (fun X Y => traceForm₂ X Y) (hA' s X) (hA' s Y)).trans h
  have hB := bilinForm_apply_apply hgen (A := A) (by
    rintro g ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    exacts [h (Sum.inl i), h (Sum.inr i), i.elim0])
  have hc : ∀ (U : cocycles₁ (Rep.of A)) g h, U (g * h) = U g + A g (U h) := fun U g h =>
    ((mem_cocycles₁_iff _).1 U.2 g h).trans (add_comm _ _)
  have h1 : z.sum (fun gh m => m • B (U gh.1) (A gh.1 (W gh.2))) = _ :=
    hz.linearCombination_congr (hcyc rfl) (f := fun g h => B (U g) (A g (W h)))
      (Goldman.cupProduct_cocycle hB (hc U) (hc W)) (by
        rw [show U 1 = 0 from cocycles₁_map_one U, map_zero, LinearMap.zero_apply])
  have h2 := linearCombination_relatorChain_eq hB (fun X Y => traceForm₂_comm X.1 Y.1) (hc U)
    (hc W) a b c (by simpa using hrel) (map_fst_relatorLetters a b)
  rw [List.length_map, length_relatorLetters] at h2
  refine mul_left_cancel₀ (two_ne_zero (α := ℂ)) ?_
  refine Eq.trans ?_ (congrArg (2 * ·) h1.symm)
  rw [h2, twistedCharacterForm, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
    ← mul_assoc, mul_one_div_cancel two_ne_zero, one_mul, LinearMap.sum_apply,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  have hu := fun {j} (h : j ≤ 4 * n) => relatorCocycle_eq_cocycle hy.1 hA' (hc U)
    (fun s => (hU s).trans (congrArg _ (hinv s))) h
  have hw := fun {j} (h : j ≤ 4 * n) => relatorCocycle_eq_cocycle hy.1 hA' (hc W)
    (fun s => (hW s).trans (congrArg _ (hinv s))) h
  exact congrArg₂ (· - ·) (congrArg₂ (fun X Y => traceForm₂ X Y) (hu hj.le) (hw hj))
    (congrArg₂ (fun X Y => traceForm₂ X Y) (hw hj.le) (hu hj))

/-- **The form is the cup product in singular cohomology with local coefficients**: `z` is a
singular fundamental cycle of the surface, and the cocycles are read on the edges of its triangles,
along paths `q` from the base point to all points. -/
theorem twistedCharacterForm_eq_singularCupProduct
    (hab : Surface.IsStandardGeneratorSystem o x a b c) (hy : y ∈ twistedRepresentations n)
    {A : Representation ℂ (FundamentalGroup.Concat S x) (sl (Fin 2) ℂ)}
    (hA : ∀ s X, (A (Sum.elim a b s) X).1 = Matrix.of (y s) * X.1 * (Matrix.of (y s))⁻¹)
    {U W : cocycles₁ (Rep.of A)}
    (hU : ∀ s, (U (Sum.elim a b s)).1 = Matrix.of (v s) * (Matrix.of (y s))⁻¹)
    (hW : ∀ s, (W (Sum.elim a b s)).1 = Matrix.of (w s) * (Matrix.of (y s))⁻¹)
    {z : singularChain S 2} (hz : Manifold.IsFundamentalCycle o z) (q : ∀ p, Path x p) :
    twistedCharacterForm n y v w = z.sum fun τ m => m • ((U (Goldman.edgePair q τ).1).1 *
      (A (Goldman.edgePair q τ).1 (W (Goldman.edgePair q τ).2)).1).trace := by
  rw [twistedCharacterForm_eq_cupProduct hab hy hA hU hW
    ⟨z, q, hz, by rw [sub_self]; exact Submodule.zero_mem _⟩]
  exact Finsupp.sum_mapDomain_index (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

end Surface

end FarTopology.SkeinFloer

end
