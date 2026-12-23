import Canon.Lemmas.StatementNotions.PLTopology.Decompositions
import Canon.Lemmas.StatementNotions.PLPolytope.Boundary
import Canon.Lemmas.StatementNotions.PLPolytope.ClosedCell
import Canon.Lemmas.StatementNotions.PLPolytope.Cut

/-!
# Cells of hyperplane arrangements

Finitely many hyperplanes decompose a polytope into polytopes of the same dimension.

## Main definitions

* `PLBlob.Polytope n k`: the polytopes of dimension `k` in `ℝⁿ`.
* `PLBlob.Polytope.toManifold P`: a polytope as a manifold.

## Main results

* `PLBlob.Polytope.isBall`: polytopes are balls.
* `PLBlob.Polytope.exists_isDecomposition`: the cells of a hyperplane arrangement in a polytope.
-/

open Set PLTopology

noncomputable section

namespace PLBlob

variable {n k : ℕ}

/-- Subsets that cover a manifold and meet in their boundaries. -/
theorem isCover_inclusion {W A B N : Set (Fin n → ℝ)} {hWc hW hAc hA hBc hB hNc hN} (hAW : A ⊆ W)
    (hBW : B ⊆ W) (hAB : W ⊆ A ∪ B) (hABN : A ∩ B ⊆ N) (hNA : N ⊆ boundarySet (k + 1) A)
    (hNB : N ⊆ boundarySet (k + 1) B) :
    IsCover (X := ⟨n, W, hWc, hW⟩) (M := ⟨n, A, hAc, hA⟩) (M' := ⟨n, B, hBc, hB⟩)
      (N := ⟨n, N, hNc, hN⟩) (inclusion hAW) (inclusion hBW) (inclusion hNA) (inclusion hNB) where
  isPL_left := isPL_inclusion hAW
  isPL_right := isPL_inclusion hBW
  injective_left := inclusion_injective hAW
  injective_right := inclusion_injective hBW
  mem_or_mem x := (hAB x.2).imp (fun h => ⟨⟨x.1, h⟩, rfl⟩) fun h => ⟨⟨x.1, h⟩, rfl⟩
  isPL_seam_left := isPL_inclusion hNA
  isPL_seam_right := isPL_inclusion hNB
  seam_left_injective := inclusion_injective hNA
  seam_right_injective := inclusion_injective hNB
  eq_iff x y := by
    refine ⟨fun h => ?_, ?_⟩
    · have h : x.1 = y.1 := congrArg Subtype.val h
      exact ⟨⟨x.1, hABN ⟨x.2, h ▸ y.2⟩⟩, rfl, Subtype.ext h.symm⟩
    · rintro ⟨p, rfl, rfl⟩
      rfl

/-- A cover by two manifolds that meet in their boundaries is a decomposition. -/
theorem isDecomposition_of_isCover {W : Manifold (k + 1)} {N : Manifold k}
    {X : Bool → Manifold (k + 1)} {p : ∀ b, X b → W} {c : N → (X true).boundary}
    {c' : N → (X false).boundary} (h : IsCover (p true) (p false) c c') : IsDecomposition p := by
  obtain ⟨A, B, rfl⟩ : ∃ A B, X = fun b => cond b A B :=
    ⟨X true, X false, funext (Bool.rec rfl rfl)⟩
  have hp : p = Bool.rec (p false) (p true) := funext (Bool.rec rfl rfl)
  rw [hp]
  exact h.isDecomposition

/-- A **polytope** of dimension `k` in `ℝⁿ`. -/
structure Polytope (n k : ℕ) where
  carrier : Set (Fin n → ℝ)
  isPolytope : IsPolytope carrier
  nonempty : carrier.Nonempty
  finrank_eq : Module.finrank ℝ (vectorSpan ℝ carrier) = k

namespace Polytope

/-- A polytope as a manifold. -/
def toManifold (P : Polytope n k) : Manifold k where
  ambientDim := n
  carrier := P.carrier
  isCompact := P.isPolytope.isCompact
  isLocallyCube _ hx := P.isPolytope.isLocallyCube P.finrank_eq hx

/-- Polytopes are balls. -/
theorem isBall (P : Polytope n k) : P.toManifold.IsBall :=
  P.isPolytope.nonempty_plHomeo_cube P.nonempty P.finrank_eq

/-- The inclusion of a polytope in another one. -/
def incl {P Q : Polytope n k} (h : P.carrier ⊆ Q.carrier) : P.toManifold → Q.toManifold :=
  inclusion h

/-- A polytope decomposes into itself. -/
theorem isDecomposition_refl (P : Polytope n k) :
    IsDecomposition fun _ : Unit => incl (subset_refl P.carrier) :=
  isDecomposition_homeo Unit (X := P.toManifold) (W := P.toManifold) (PLHomeo.refl P.carrier)

/-- The part of a polytope on one side of a hyperplane. -/
def part (P : Polytope n k) (l : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (h : ∃ x ∈ P.carrier, 0 < l x) :
    Polytope n k where
  carrier := P.carrier ∩ {y | 0 ≤ l y}
  isPolytope := P.isPolytope.inter (isPolyhedron_halfSpace l)
  nonempty := h.imp fun _ hx => ⟨hx.1, hx.2.le⟩
  finrank_eq := by
    obtain ⟨x, hx, hlx⟩ := h
    rw [vectorSpan_inter_halfSpace P.isPolytope.convex hx hlx, P.finrank_eq]

/-- The section of a polytope by a hyperplane lies in the boundary of the part on one side. -/
theorem subset_boundarySet_part (P : Polytope n (k + 1)) {l : (Fin n → ℝ) →ᵃ[ℝ] ℝ}
    (h : ∃ x ∈ P.carrier, 0 < l x) :
    P.carrier ∩ {y | l y = 0} ⊆ boundarySet (k + 1) (P.part l h).carrier := fun y hy => by
  have hQ := (P.part l h).isPolytope
  obtain ⟨x, hx, hlx⟩ := h
  exact (mem_boundarySet_iff_of_convex hQ.convex hQ.isCompact (P.part l _).finrank_eq
    ⟨hy.1, hy.2.ge⟩).2 ⟨l, hy.2, fun z hz => hz.2, x, ⟨hx, hlx.le⟩, hlx⟩

/-- A hyperplane that leaves points of a polytope on both sides cuts it into two polytopes. -/
theorem isDecomposition_part (P : Polytope n (k + 1)) {l : (Fin n → ℝ) →ᵃ[ℝ] ℝ}
    (h : ∃ x ∈ P.carrier, 0 < l x) (h' : ∃ x ∈ P.carrier, 0 < (-l) x)
    (hC : ∀ b : Bool, (cond b (P.part l h) (P.part (-l) h')).carrier ⊆ P.carrier) :
    IsDecomposition fun b => incl (hC b) := by
  have hN := P.isPolytope.inter (isPolyhedron_hyperplane l)
  have hk : Module.finrank ℝ (vectorSpan ℝ (P.carrier ∩ {x | l x = 0})) = k := by
    obtain ⟨x, hx, hlx⟩ := h
    obtain ⟨y, hy, hly⟩ := h'
    have := finrank_vectorSpan_inter_hyperplane P.isPolytope.convex hx hlx hy (by simpa using hly)
    rw [P.finrank_eq] at this
    omega
  refine isDecomposition_of_isCover (N := ⟨n, _, hN.isCompact, fun z hz => hN.isLocallyCube hk hz⟩)
    (isCover_inclusion (hC true) (hC false) ?_ ?_ (P.subset_boundarySet_part h) ?_)
  · exact fun z hz => (le_total 0 (l z)).imp (fun h => ⟨hz, h⟩) fun h => ⟨hz, by simpa using h⟩
  · rintro z ⟨⟨hz, h⟩, -, h'⟩
    exact ⟨hz, le_antisymm (by simpa using h') h⟩
  · have := P.subset_boundarySet_part h'
    rwa [show {y | (-l) y = 0} = {y | l y = 0} by simp] at this

/-- A polytope on one side of a hyperplane lies in one cell. -/
theorem exists_subset_closedCell (P : Polytope n k) {l : (Fin n → ℝ) →ᵃ[ℝ] ℝ}
    (h : (∀ x ∈ P.carrier, l x ≤ 0) ∨ ∀ x ∈ P.carrier, 0 ≤ l x) : ∃ x ∈ P.carrier,
      (l x = 0 → ∀ y ∈ P.carrier, l y = 0) ∧ P.carrier = P.carrier ∩ closedCell {l} x := by
  obtain ⟨x, hx, h0⟩ : ∃ x ∈ P.carrier, l x = 0 → ∀ y ∈ P.carrier, l y = 0 := by
    by_cases! h0 : ∀ y ∈ P.carrier, l y = 0
    · exact P.nonempty.imp fun x hx => ⟨hx, fun _ => h0⟩
    · exact h0.imp fun x hx => ⟨hx.1, fun h => (hx.2 h).elim⟩
  refine ⟨x, hx, h0, (inter_eq_left.2 fun y hy => ?_).symm⟩
  simp only [closedCell, Finset.mem_singleton, forall_eq, mem_ofPred_eq]
  rcases h with h | h
  · exact ⟨fun hl => (h0 (le_antisymm (h x hx) hl) y hy).ge, fun _ => h y hy⟩
  · exact ⟨fun _ => h y hy, fun hl => (h0 (le_antisymm hl (h x hx)) y hy).le⟩

/-- A hyperplane decomposes a polytope into the polytopes on its sides. -/
theorem exists_isDecomposition_hyperplane (P : Polytope n (k + 1)) (l : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    ∃ (ι : Type) (_ : Finite ι) (C : ι → Polytope n (k + 1)) (h : ∀ a, (C a).carrier ⊆ P.carrier),
      IsDecomposition (fun a => incl (h a)) ∧ ∀ a, ∃ x ∈ P.carrier,
        (l x = 0 → ∀ y ∈ P.carrier, l y = 0) ∧ (C a).carrier = P.carrier ∩ closedCell {l} x := by
  by_cases! h1 : ∀ x ∈ P.carrier, l x ≤ 0
  · exact ⟨Unit, inferInstance, fun _ => P, fun _ => subset_rfl, P.isDecomposition_refl,
      fun _ => P.exists_subset_closedCell (.inl h1)⟩
  by_cases! h2 : ∀ x ∈ P.carrier, 0 ≤ l x
  · exact ⟨Unit, inferInstance, fun _ => P, fun _ => subset_rfl, P.isDecomposition_refl,
      fun _ => P.exists_subset_closedCell (.inr h2)⟩
  have h2' : ∃ x ∈ P.carrier, 0 < (-l) x := by simpa using h2
  refine ⟨Bool, inferInstance, fun b => cond b (P.part l h1) (P.part (-l) h2'),
    Bool.rec inter_subset_left inter_subset_left, P.isDecomposition_part h1 h2' _, ?_⟩
  rintro (_ | _)
  · obtain ⟨x, hx, hl⟩ := h2
    refine ⟨x, hx, fun h => (hl.ne h).elim, ?_⟩
    change P.carrier ∩ {y | 0 ≤ (-l) y} = _
    simp [closedCell, hl.not_ge, hl.le]
  · obtain ⟨x, hx, hl⟩ := h1
    refine ⟨x, hx, fun h => (hl.ne' h).elim, ?_⟩
    change P.carrier ∩ {y | 0 ≤ l y} = _
    simp [closedCell, hl.not_ge, hl.le]

/-- A polytope of dimension `0` is a point. -/
theorem subsingleton (Q : Polytope n 0) : Q.carrier.Subsingleton := fun x hx y hy => by
  have := vsub_mem_vectorSpan ℝ hx hy
  rwa [Submodule.finrank_eq_zero.1 Q.finrank_eq, Submodule.mem_bot, vsub_eq_zero_iff_eq] at this

/-- Finitely many hyperplanes decompose a polytope into its cells. -/
theorem exists_isDecomposition (P : Polytope n k) (L : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ)) :
    ∃ (ι : Type) (_ : Finite ι) (C : ι → Polytope n k) (h : ∀ a, (C a).carrier ⊆ P.carrier),
      IsDecomposition (fun a => incl (h a)) ∧
        ∀ a, ∃ y ∈ P.carrier, (C a).carrier = P.carrier ∩ closedCell L y := by
  classical
  cases k with
  | zero =>
    obtain ⟨x, hx⟩ := P.nonempty
    refine ⟨Unit, inferInstance, fun _ => P, fun _ => subset_rfl, P.isDecomposition_refl,
      fun _ => ⟨x, hx, (inter_eq_left.2 fun y hy => ?_).symm⟩⟩
    exact P.subsingleton hx hy ▸ self_mem_closedCell L x
  | succ k =>
    induction L using Finset.induction_on with
    | empty =>
      obtain ⟨x, hx⟩ := P.nonempty
      exact ⟨Unit, inferInstance, fun _ => P, fun _ => subset_rfl, P.isDecomposition_refl,
        fun _ => ⟨x, hx, by simp [closedCell]⟩⟩
    | insert l L _ ih =>
      obtain ⟨ι, _, C, h, hC, hL⟩ := ih
      choose κ hκ D h' hD hl using fun a => (C a).exists_isDecomposition_hyperplane l
      refine ⟨Σ a, κ a, inferInstance, fun c => D c.1 c.2, fun c => (h' c.1 c.2).trans (h c.1),
        hC.comp hD, fun c => ?_⟩
      obtain ⟨y, hy, hCy⟩ := hL c.1
      obtain ⟨x, hx, h0, hDx⟩ := hl c.1 c.2
      have hyC : y ∈ (C c.1).carrier := hCy ▸ ⟨hy, self_mem_closedCell L y⟩
      obtain ⟨z, hz, hzx⟩ := exists_closedCell_insert (hCy.subset hx).2 fun h => h0 h y hyC
      refine ⟨z, P.isPolytope.convex.segment_subset hy (h c.1 hx) hz, ?_⟩
      rw [hDx, hzx, hCy, inter_assoc]

end Polytope

/-- The cube as a polytope. -/
def cubePolytope (k : ℕ) : Polytope k k :=
  ⟨cube k, isPolytope_cube _, ⟨0, ⟨le_rfl, zero_le_one⟩⟩, finrank_vectorSpan_cube _⟩

end PLBlob

end
