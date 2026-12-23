/-
The integral of the dumbbell graph.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Hodge.Laplacian
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.AdjointPairing
import Canon.Lemmas.Gauge.GraphForm
import Canon.Lemmas.Manifold.FormExt
import Canon.Lemmas.Manifold3.KKT.Anomaly.OnePointIntegral
import Canon.Lemmas.Manifold3.KKT.Stokes.GlobalSumFlux
import Canon.Lemmas.StatementNotions.AxelrodSinger.IteratedIntegral
import Mathlib.GroupTheory.Perm.Fin

/-!
# The integral of the dumbbell

The dumbbell is the trivalent graph with two vertices joined by one edge, each with an edge to
itself.  Its form is the propagator on the edge between the vertices, paired at both ends with the
self-loop contraction `j`, a two-form with values in the adjoint bundle.  Integrated over one
vertex the propagator makes of `j` the form `d* Δ⁻¹ j`, and so the integral of the dumbbell is the
integral over the manifold of the product of this form with `j`, up to sign; as `j` is closed, any
other form with derivative `j` gives the same.

* `StatementNotions.AxelrodSinger.graphForm_dumbbell_eq_kernelPairing`: the form of the dumbbell.
* `StatementNotions.AxelrodSinger.isGraphIntegral_dumbbell`: its integral.
-/

open Module Gauge Gauge.AxelrodSinger Jacobi.Diagram
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.AxelrodSinger

/-! ### Sums over permutations of slots -/

/-- A pair of permutations of three slots, perhaps after exchanging the first slots. -/
def slotPerm (p : Bool × (Fin 2 → Equiv.Perm (Fin 3))) : Equiv.Perm (Fin 2 × Fin 3) :=
  Equiv.prodCongrRight p.2 * if p.1 then Equiv.swap (0, 0) (1, 0) else 1

theorem slotPerm_injective : Function.Injective slotPerm := by
  unfold slotPerm
  decide +kernel

/-- A permutation of the slots of two vertices that puts the last two slots of each vertex at that
vertex is a pair of permutations, perhaps after exchanging the first slots. -/
theorem exists_slotPerm (σ : Equiv.Perm (Fin 2 × Fin 3)) (h₁ : (σ (0, 1)).1 = 0)
    (h₂ : (σ (0, 2)).1 = 0) (h₃ : (σ (1, 1)).1 = 1) (h₄ : (σ (1, 2)).1 = 1) :
    ∃ p, slotPerm p = σ := by
  unfold slotPerm
  revert σ
  decide +kernel

/-- An alternating sum over the permutations of the slots of two vertices, for an edge between the
first slots and an edge between the last two slots of each vertex. -/
theorem sum_perm_dumbbell {A C₀ C₁ : Fin 2 × Fin 3 → Fin 2 × Fin 3 → ℝ}
    (hA : ∀ k l, A l k = -A k l) (h₀ : ∀ k l, k.1 ≠ 0 ∨ l.1 ≠ 0 → C₀ k l = 0)
    (h₁ : ∀ k l, k.1 ≠ 1 ∨ l.1 ≠ 1 → C₁ k l = 0) :
    ∑ σ : Equiv.Perm (Fin 2 × Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (A (σ (0, 0)) (σ (1, 0)) * (C₀ (σ (0, 1)) (σ (0, 2)) * C₁ (σ (1, 1)) (σ (1, 2)))) =
      2 * ∑ τ : Fin 2 → Equiv.Perm (Fin 3),
        (((Equiv.Perm.sign (τ 0) : ℤ) : ℝ) * ((Equiv.Perm.sign (τ 1) : ℤ) : ℝ)) *
          (A (0, τ 0 0) (1, τ 1 0) * (C₀ (0, τ 0 1) (0, τ 0 2) * C₁ (1, τ 1 1) (1, τ 1 2))) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image slotPerm)) fun σ _ hσ => ?_,
    Finset.sum_image slotPerm_injective.injOn, Fintype.sum_prod_type, Fintype.sum_bool, two_mul]
  · have hs : ∀ (b : Bool) (τ : Fin 2 → Equiv.Perm (Fin 3)),
        ((Equiv.Perm.sign (slotPerm (b, τ)) : ℤ) : ℝ) = (if b then -1 else 1) *
          (((Equiv.Perm.sign (τ 0) : ℤ) : ℝ) * ((Equiv.Perm.sign (τ 1) : ℤ) : ℝ)) := by
      intro b τ
      have := Equiv.Perm.sign_prodCongrRight τ
      cases b <;> simp [slotPerm, this]
    have hv : ∀ (b : Bool) (τ : Fin 2 → Equiv.Perm (Fin 3)) (v : Fin 2) (i : Fin 3), i ≠ 0 →
        slotPerm (b, τ) (v, i) = (v, τ v i) := by
      intro b τ v i hi
      cases b
      · simp [slotPerm]
      · simp [slotPerm, Equiv.swap_apply_of_ne_of_ne, hi]
    congr 1
    · refine Finset.sum_congr rfl fun τ _ => ?_
      have e1 : slotPerm (true, τ) (0, 0) = (1, τ 1 0) := by simp [slotPerm]
      have e2 : slotPerm (true, τ) (1, 0) = (0, τ 0 0) := by simp [slotPerm]
      rw [hs, e1, e2, hA, hv _ _ _ _ (by simp), hv _ _ _ _ (by simp), hv _ _ _ _ (by simp),
        hv _ _ _ _ (by simp)]
      simp
    · refine Finset.sum_congr rfl fun τ _ => ?_
      rw [hs]
      simp [slotPerm]
  · by_cases h : (σ (0, 1)).1 = 0 ∧ (σ (0, 2)).1 = 0 ∧ (σ (1, 1)).1 = 1 ∧ (σ (1, 2)).1 = 1
    · obtain ⟨p, rfl⟩ := exists_slotPerm σ h.1 h.2.1 h.2.2.1 h.2.2.2
      exact (hσ (Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim
    · by_cases h' : (σ (0, 1)).1 = 0 ∧ (σ (0, 2)).1 = 0
      · rw [h₁ _ _ (not_and_or.1 fun h₂ => h ⟨h'.1, h'.2, h₂⟩)]
        simp
      · rw [h₀ _ _ (not_and_or.1 h')]
        simp

/-- A sum over the colourings of the slots of two vertices. -/
theorem sum_colourings {κ : Type*} [Fintype κ] (A C₀ C₁ : κ → κ → ℝ) (f : κ → κ → κ → ℝ) :
    ∑ c : Fin 2 × Fin 3 → κ, (f (c (0, 0)) (c (0, 1)) (c (0, 2)) *
        f (c (1, 0)) (c (1, 1)) (c (1, 2))) *
          (A (c (0, 0)) (c (1, 0)) * (C₀ (c (0, 1)) (c (0, 2)) * C₁ (c (1, 1)) (c (1, 2)))) =
      ∑ a, ∑ a', A a a' * ((∑ c, ∑ d, f a c d * C₀ c d) * ∑ c, ∑ d, f a' c d * C₁ c d) := by
  let e₃ : (Fin 3 → κ) ≃ κ × κ × κ :=
    (Fin.consEquiv fun _ => κ).symm.trans ((Equiv.refl κ).prodCongr (finTwoArrowEquiv κ))
  let e : (Fin 2 × Fin 3 → κ) ≃ (κ × κ × κ) × (κ × κ × κ) :=
    (Equiv.curry (Fin 2) (Fin 3) κ).trans ((finTwoArrowEquiv _).trans (e₃.prodCongr e₃))
  refine (Fintype.sum_equiv e _ (fun p => (f p.1.1 p.1.2.1 p.1.2.2 * f p.2.1 p.2.2.1 p.2.2.2) *
    (A p.1.1 p.2.1 * (C₀ p.1.2.1 p.1.2.2 * C₁ p.2.2.1 p.2.2.2))) fun c => rfl).trans ?_
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : ∀ c d a' c' d', f a c d * f a' c' d' * (A a a' * (C₀ c d * C₁ c' d')) =
      (f a c d * C₀ c d) * (A a a' * (f a' c' d' * C₁ c' d')) := fun c d a' c' d' => by ring
  simp only [h, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a' _ => by ring

/-- A permutation of three places, after the place `3`, perhaps with the first two exchanged. -/
def placePerm (p : Bool × Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 4) :=
  (finRotate 4)⁻¹ * Equiv.Perm.decomposeFin.symm (0, p.2) * if p.1 then Equiv.swap 0 1 else 1

theorem placePerm_injective : Function.Injective placePerm := by
  unfold placePerm
  decide +kernel

theorem exists_placePerm (σ : Equiv.Perm (Fin 4)) (h : ¬ (σ 2 = 3 ∨ σ 3 = 3)) :
    ∃ p, placePerm p = σ := by
  unfold placePerm
  revert σ
  decide +kernel

theorem placePerm_apply (τ : Equiv.Perm (Fin 3)) :
    placePerm (false, τ) 0 = 3 ∧ placePerm (false, τ) 1 = (τ 0).castSucc ∧
      placePerm (true, τ) 1 = 3 ∧ placePerm (true, τ) 0 = (τ 0).castSucc ∧
      ∀ b, placePerm (b, τ) 2 = (τ 1).castSucc ∧ placePerm (b, τ) 3 = (τ 2).castSucc ∧
        Equiv.Perm.sign (placePerm (b, τ)) = (if b then 1 else -1) * Equiv.Perm.sign τ := by
  unfold placePerm
  revert τ
  decide +kernel

/-- An alternating sum over the permutations of four vectors, the last of which may only stand in
the first two places. -/
theorem sum_perm_four {T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hT : ∀ i j k l, T j i k l = -T i j k l) (h₀ : ∀ i j k l, k = 3 ∨ l = 3 → T i j k l = 0) :
    ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℝ) * T (σ 0) (σ 1) (σ 2) (σ 3) =
      -2 * ∑ τ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign τ : ℤ) : ℝ) *
        T 3 (τ 0).castSucc (τ 1).castSucc (τ 2).castSucc := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image placePerm)) fun σ _ hσ => ?_,
    Finset.sum_image placePerm_injective.injOn, Fintype.sum_prod_type, Fintype.sum_bool, neg_mul,
    two_mul, neg_add, ← Finset.sum_neg_distrib]
  · congr 1 <;> refine Finset.sum_congr rfl fun τ _ => ?_
    · obtain ⟨-, -, h1, h0, h⟩ := placePerm_apply τ
      obtain ⟨h2, h3, hs⟩ := h true
      rw [h0, h1, h2, h3, hs, hT]
      simp
    · obtain ⟨h0, h1, -, -, h⟩ := placePerm_apply τ
      obtain ⟨h2, h3, hs⟩ := h false
      rw [h0, h1, h2, h3, hs]
      simp
  · by_cases h : σ 2 = 3 ∨ σ 3 = 3
    · rw [h₀ _ _ _ _ h, mul_zero]
    · obtain ⟨p, rfl⟩ := exists_placePerm σ h
      exact (hσ (Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim

/-! ### The form of the dumbbell -/

section Form

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : PrincipalBundle G M} {D : Jacobi.Diagram (Fin 2) Empty}
  {B : LinearMap.BilinForm ℝ E} {b : Basis (Fin (finrank ℝ E)) ℝ E}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)} {q : M → P.E}

omit [IsManifold (𝓡 3) ∞ M] [FiniteDimensional ℝ E] in
/-- The form of the dumbbell on frames of the two factors. -/
theorem graphForm_dumbbell
    (hD : D.slotPair = Equiv.swap (0, 0) (1, 0) * Equiv.prodCongrRight fun _ => Equiv.swap 1 2)
    (x : Fin 2 → M) (u : Fin 2 × Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    graphForm I D B b L q x (fun a t => slotVector t u a) =
      4⁻¹ * ∑ τ : Fin 2 → Equiv.Perm (Fin 3),
        (((Equiv.Perm.sign (τ 0) : ℤ) : ℝ) * ((Equiv.Perm.sign (τ 1) : ℤ) : ℝ)) *
          ∑ a, ∑ a', L (q (x 0)) (q (x 1)) ![(u (0, τ 0 0), 0), (0, u (1, τ 1 0))] (b a) (b a') *
            ((∑ c, ∑ d, structureConstant I (G := G) B b a c d * L (q (x 0)) (q (x 0))
              ![(u (0, τ 0 1), u (0, τ 0 1)), (u (0, τ 0 2), u (0, τ 0 2))] (b c) (b d)) *
            ∑ c, ∑ d, structureConstant I (G := G) B b a' c d * L (q (x 1)) (q (x 1))
              ![(u (1, τ 1 1), u (1, τ 1 1)), (u (1, τ 1 2), u (1, τ 1 2))] (b c) (b d)) := by
  classical
  have ht : D.tailSlots = {(0, 0), (0, 1), (1, 1)} := by
    simp only [tailSlots, hD]
    decide
  have hc : D.tailSlots.card = 3 := by rw [ht]; decide
  have h00 : D.slotPair (0, 0) = (1, 0) := by rw [hD]; decide
  have h01 : D.slotPair (0, 1) = (0, 2) := by rw [hD]; decide
  have h11 : D.slotPair (1, 1) = (1, 2) := by rw [hD]; decide
  let A : (Fin 2 × Fin 3 → Fin (finrank ℝ E)) → Fin 2 × Fin 3 → Fin 2 × Fin 3 → ℝ := fun κ k l =>
    L (q (x 0)) (q (x 1)) ![(slotVector 0 u k, slotVector 1 u k),
      (slotVector 0 u l, slotVector 1 u l)] (b (κ (0, 0))) (b (κ (1, 0)))
  let C : Fin 2 → (Fin 2 × Fin 3 → Fin (finrank ℝ E)) → Fin 2 × Fin 3 → Fin 2 × Fin 3 → ℝ :=
    fun v κ k l => L (q (x v)) (q (x v)) ![(slotVector v u k, slotVector v u k),
      (slotVector v u l, slotVector v u l)] (b (κ (v, 1))) (b (κ (v, 2)))
  have hedge : ∀ κ : Fin 2 × Fin 3 → Fin (finrank ℝ E),
      D.edgeWedge (fun h => kernelComponent L q (b (κ h)) (b (κ (D.slotPair h)))) x
        (fun a t => slotVector t u a) = (8 : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin 2 × Fin 3),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * (A κ (σ (0, 0)) (σ (1, 0)) *
            (C 0 κ (σ (0, 1)) (σ (0, 2)) * C 1 κ (σ (1, 1)) (σ (1, 2)))) := by
    intro κ
    rw [edgeWedge, hc, ht, show (2 : ℝ) ^ 3 = 8 by norm_num]
    refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _ ?_)
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      h00, h01, h11]
    rfl
  have hA : ∀ κ k l, A κ l k = -A κ k l := fun κ k l => by
    simp only [A]
    rw [ContinuousAlternatingMap.vec2_eq_neg_swap (V := E →L[ℝ] E →L[ℝ] ℝ)]
    simp
  have hC : ∀ v κ k l, k.1 ≠ v ∨ l.1 ≠ v → C v κ k l = 0 := fun v κ k l h => by
    have h0 : (L (q (x v)) (q (x v)) ![(slotVector v u k, slotVector v u k),
        (slotVector v u l, slotVector v u l)]) = 0 := by
      rcases h with h | h
      · exact (L _ _).map_coord_zero 0 (by simp [slotVector, h])
      · exact (L _ _).map_coord_zero 1 (by simp [slotVector, h])
    simp only [C, h0]
    rfl
  have hcol := fun τ : Fin 2 → Equiv.Perm (Fin 3) => sum_colourings
    (fun a a' => L (q (x 0)) (q (x 1)) ![(u (0, τ 0 0), 0), (0, u (1, τ 1 0))] (b a) (b a'))
    (fun c d => L (q (x 0)) (q (x 0))
      ![(u (0, τ 0 1), u (0, τ 0 1)), (u (0, τ 0 2), u (0, τ 0 2))] (b c) (b d))
    (fun c d => L (q (x 1)) (q (x 1))
      ![(u (1, τ 1 1), u (1, τ 1 1)), (u (1, τ 1 2), u (1, τ 1 2))] (b c) (b d))
    (structureConstant I (G := G) B b)
  unfold graphForm
  simp only [hedge, sum_perm_dumbbell (hA _) (hC 0 _) (hC 1 _), Fin.prod_univ_two]
  refine Eq.trans ?_ (congrArg _ (Finset.sum_congr rfl fun τ _ => congrArg _ (hcol τ)))
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun κ _ => ?_
  have hs : ∀ (v w : Fin 2) (i : Fin 3), slotVector v u (w, i) = if w = v then u (w, i) else 0 :=
    fun v w i => rfl
  simp only [A, C, hs, if_true, zero_ne_one, one_ne_zero, if_false]
  ring

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [FiniteDimensional ℝ E] in
/-- The pairing of a kernel with a two-form. -/
theorem kernelPairing_two (ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (1 + 1)]→L[ℝ] E)
    (p p' : P.E) (ξ : E) (v : Fin 1 → EuclideanSpace ℝ (Fin 3))
    (w : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    kernelPairing L ψ p p' ξ v w = -2⁻¹ * ∑ τ : Equiv.Perm (Fin 3),
      ((Equiv.Perm.sign τ : ℤ) : ℝ) *
        L p p' ![(v 0, 0), (0, w (τ 0))] ξ (ψ p' ![w (τ 1), w (τ 2)]) := by
  let u : Fin 4 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
    ![(0, w 0), (0, w 1), (0, w 2), (v 0, 0)]
  have hu : (fun i : Fin 4 => (Fin.append (fun j => ((0 : EuclideanSpace ℝ (Fin 3)), w j))
      (fun j => (v j, (0 : EuclideanSpace ℝ (Fin 3)))) i : _ × _)) = u := by
    funext i
    fin_cases i <;> rfl
  have h := sum_perm_four (T := fun i j k l => L p p' ![u i, u j] ξ (ψ p' ![(u k).2, (u l).2]))
    (fun i j k l => by
      rw [ContinuousAlternatingMap.vec2_eq_neg_swap (V := E →L[ℝ] E →L[ℝ] ℝ)]
      simp)
    (fun i j k l hkl => by
      have h0 : ψ p' ![(u k).2, (u l).2] = 0 := by
        rcases hkl with rfl | rfl
        · exact (ψ p').map_coord_zero 0 rfl
        · exact (ψ p').map_coord_zero 1 rfl
      rw [h0, map_zero])
  have h4 : kernelPairing L ψ p p' ξ v w = (4 : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin 4),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        L p p' ![u (σ 0), u (σ 1)] ξ (ψ p' ![(u (σ 2)).2, (u (σ 3)).2]) := by
    rw [← hu]
    refine congrArg₂ _ (by norm_num) (Finset.sum_congr rfl fun σ _ => congrArg _ ?_)
    refine congrArg₂ (fun a c => L p p' a ξ (ψ p' c)) rfl ?_
    funext j
    fin_cases j <;> rfl
  rw [h4, h, ← mul_assoc]
  refine congrArg₂ _ (by norm_num) (Finset.sum_congr rfl fun τ _ => ?_)
  have h3 : ∀ i : Fin 3, u i.castSucc = (0, w i) := fun i => by fin_cases i <;> rfl
  rw [h3, h3, h3]
  rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- The form of the dumbbell is a sum of pairings of the kernel with its self-loop contraction. -/
theorem graphForm_dumbbell_eq_kernelPairing
    (hD : D.slotPair = Equiv.swap (0, 0) (1, 0) * Equiv.prodCongrRight fun _ => Equiv.swap 1 2)
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    {j : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (1 + 1)]→L[ℝ] E}
    (hj : ∀ p a v w, B (j p ![v, w]) (b a) = ∑ c, ∑ d, structureConstant I (G := G) B b a c d *
      L p p ![(v, v), (w, w)] (b c) (b d))
    (x : Fin 2 → M) (u : Fin 2 × Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    graphForm I D B b L q x (fun a t => slotVector t u a) =
      -2⁻¹ * ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        kernelPairing L j (q (x 0)) (q (x 1)) (j (q (x 0)) ![u (0, σ 1), u (0, σ 2)])
          (fun _ => u (0, σ 0)) fun i => u (1, i) := by
  have hexp := sum_smul_eq_of_orthonormal hb (by simp)
  have hL : ∀ (f : E →L[ℝ] E →L[ℝ] ℝ) (ξ ζ : E),
      ∑ a, ∑ a', f (b a) (b a') * (B ξ (b a) * B ζ (b a')) = f ξ ζ := by
    intro f ξ ζ
    conv_rhs => rw [← hexp ξ, ← hexp ζ]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun a _ => by ring
  rw [graphForm_dumbbell hD]
  simp only [← hj, hL, kernelPairing_two, Finset.mul_sum]
  refine (Fintype.sum_equiv (finTwoArrowEquiv (Equiv.Perm (Fin 3))) _ (fun τ => 4⁻¹ *
    ((((Equiv.Perm.sign τ.1 : ℤ) : ℝ) * ((Equiv.Perm.sign τ.2 : ℤ) : ℝ)) *
      L (q (x 0)) (q (x 1)) ![(u (0, τ.1 0), 0), (0, u (1, τ.2 0))]
        (j (q (x 0)) ![u (0, τ.1 1), u (0, τ.1 2)]) (j (q (x 1)) ![u (1, τ.2 1), u (1, τ.2 2)])))
    fun τ => rfl).trans ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by ring

end Form

/-! ### The integral -/

section Integral

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G] {P : PrincipalBundle G M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M} {B : LinearMap.BilinForm ℝ E}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)} {D : Jacobi.Diagram (Fin 2) Empty}

/-- **The integral of the dumbbell** is, up to sign, the integral of the product of its self-loop
contraction `j` with a form `η` of derivative `j`. -/
theorem isGraphIntegral_dumbbell
    (hD : D.slotPair = Equiv.swap (0, 0) (1, 0) * Equiv.prodCongrRight fun _ => Equiv.swap 1 2)
    (hL : IsPropagatorKernel Θ g o B L) (hΘ : IsAcyclic Θ) {r : ℝ}
    (hr : IsGraphIntegral I o D B L r)
    {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] E}
    {j : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] E}
    (hη : IsAdjointForm Θ η) (hj : IsTwistedDeriv Θ η j)
    (hJ : ∀ b : Basis (Fin (finrank ℝ E)) ℝ E, (∀ i j, B (b i) (b j) = if i = j then 1 else 0) →
      ∀ p a v w, B (j p ![v, w]) (b a) = ∑ c, ∑ d, structureConstant I (G := G) B b a c d *
        L p p ![(v, v), (w, w)] (b c) (b d)) :
    r = -Manifold.integral (𝓡 3) o (adjointPairing B η j :
      (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ) := by
  obtain ⟨b, hb⟩ := hr.1
  obtain ⟨ψ, ⟨hψ, hΔ⟩, -⟩ := existsUnique_isTwistedLaplacian (g := g) (o := o)
    ⟨LinearMap.BilinForm.isSymm_iff.2 hL.1.1, hL.1.2⟩ hΘ hη
  set q : M → P.E := Function.surjInv P.surjective_proj
  have hq : ∀ x, P.proj (q x) = x := Function.surjInv_eq P.surjective_proj
  set φ := twistedDeriv Θ ψ
  have hφ : IsAdjointForm Θ φ := isAdjointForm_twistedDeriv hψ
  have hj' : j = twistedDeriv Θ η := eq_twistedDeriv hη hj
  have hja : IsAdjointForm Θ j := hj' ▸ isAdjointForm_twistedDeriv hη
  have hΔj : IsTwistedLaplacian Θ g o φ j := hj' ▸ isTwistedLaplacian_twistedDeriv hψ hΔ
  set η₀ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] E := twistedCodiff g o Θ φ
  have hη₀ : IsTwistedCodiff Θ g o φ η₀ := isTwistedCodiff_twistedCodiff g o hφ
  have hη₀a : IsAdjointForm Θ η₀ := isAdjointForm_twistedCodiff g o hφ
  let β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ := adjointPairing B η₀ j
  have hβ : ∀ x u, β x u = 2⁻¹ * ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      B (η₀ (q x) fun _ => u (σ 0)) (j (q x) ![u (σ 1), u (σ 2)]) := fun x u => by
    refine (pairAt_apply B _ _ _).trans ?_
    refine congrArg₂ _ (by norm_num) (Finset.sum_congr rfl fun σ _ => congrArg _ ?_)
    refine congrArg₂ (fun a c => B (η₀ (q x) a) (j (q x) c)) ?_ ?_
    · funext i
      fin_cases i
      rfl
    · funext i
      fin_cases i <;> rfl
  have h1 : r = -Manifold.integral (𝓡 3) o β := by
    have hβs : Manifold.IsSmoothForm (𝓡 3) β := isSmoothForm_adjointPairing hL.1.2.2 hη₀a hja
    refine eq_of_iterated (H := fun x u => -β x u) (hr.2 b hb q hq) (fun x u => ?_) ?_
    · have h := isIntegralOverConfigurations_const_mul
        (Manifold3.KKT.isIntegralOverConfigurations_finsetSum fun σ : Equiv.Perm (Fin 3) =>
          isIntegralOverConfigurations_const_mul (hL.2.2.2 1 φ j η₀ hφ hja hΔj hη₀ (q x)
            (j (q x) ![u (σ 1), u (σ 2)]) (fun _ => u (σ 0)) q hq) ((Equiv.Perm.sign σ : ℤ) : ℝ))
        (-2⁻¹)
      rw [neg_mul] at h
      simp only [graphForm_dumbbell_eq_kernelPairing hD hb (hJ b hb)]
      exact (congrArg (IsIntegralOverConfigurations o _) (congrArg Neg.neg (hβ x u))).mpr h
    · simpa using isIntegralOverConfigurations_const_mul
        (Manifold3.KKT.isIntegralOverConfigurations_onePoint o hβs.continuousInCharts) (-1)
  let ζ := twistedCodiff g o Θ ψ
  have hζ : IsAdjointForm Θ ζ := isAdjointForm_twistedCodiff g o hψ
  let γ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ := adjointPairing B (twistedDeriv Θ ζ) j
  have hγ : Manifold.integral (𝓡 3) o γ = 0 := by
    refine (integral_adjointPairing_twistedDeriv_zero_two hL.1.2.2 hζ hja).trans ?_
    have hz : (adjointPairing B ζ (twistedDeriv Θ j) :
        (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ) = 0 := by
      rw [hj', twistedDeriv_twistedDeriv hη]
      exact funext fun _ => pairAt_zero_right B _
    rw [hz]
    exact neg_eq_zero.2 (CechDeRham.integral_zero o)
  have hsum : (adjointPairing B η j : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ) = γ + β := by
    rw [show η = twistedDeriv Θ ζ + η₀ from eq_homotopy hψ hΔ]
    exact funext fun _ => pairAt_add_left B _ _ _
  have hadd : Manifold.integral (𝓡 3) o (γ + β) =
      Manifold.integral (𝓡 3) o γ + Manifold.integral (𝓡 3) o β :=
    CechDeRham.integral_add o
      (isSmoothForm_adjointPairing hL.1.2.2 (isAdjointForm_twistedDeriv hζ) hja)
      (isSmoothForm_adjointPairing hL.1.2.2 hη₀a hja)
  rw [h1, hsum, hadd, hγ, zero_add]

end Integral

end StatementNotions.AxelrodSinger

end
