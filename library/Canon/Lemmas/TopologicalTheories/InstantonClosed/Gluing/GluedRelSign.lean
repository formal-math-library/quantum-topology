/-
The relative sign of borders glued to one border.
-/
import Canon.InstantonFloer.Orientation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.TransportHomotopy

/-!
# Relative signs after a common border

Two borders are moved and put after one common border.  The matrix that compares them is
triangular around the block of the moved borders, so its determinant is that of the block, and if
the solutions for the data of the moved borders tend to those of the piece, the relative sign is
in the end that of the piece.

* `FarTopology.InstantonClosed.eventually_relSign_append`: the relative sign.
-/

open Filter Topology
open SingularInstanton

noncomputable section

namespace FarTopology.InstantonClosed

/-- A matrix which is the identity in the columns of some unknowns and in the rows of some
equations has the determinant of the remaining block. -/
theorem det_eq_det_submatrix {a b μ ν : ℕ}
    (A : Matrix (Fin (a + μ) ⊕ Fin (b + ν)) (Fin (a + μ) ⊕ Fin (b + ν)) ℝ)
    (hc : ∀ l j, A l (Sum.inl (Fin.castAdd μ j)) =
      (1 : Matrix (Fin (a + μ) ⊕ Fin (b + ν)) (Fin (a + μ) ⊕ Fin (b + ν)) ℝ) l
        (Sum.inl (Fin.castAdd μ j)))
    (hr : ∀ i k, A (Sum.inr (Fin.castAdd ν i)) k =
      (1 : Matrix (Fin (a + μ) ⊕ Fin (b + ν)) (Fin (a + μ) ⊕ Fin (b + ν)) ℝ)
        (Sum.inr (Fin.castAdd ν i)) k) :
    A.det = (A.submatrix (Sum.map (Fin.natAdd a) (Fin.natAdd b))
      (Sum.map (Fin.natAdd a) (Fin.natAdd b))).det := by
  let e : Fin a ⊕ ((Fin μ ⊕ Fin ν) ⊕ Fin b) ≃ Fin (a + μ) ⊕ Fin (b + ν) :=
    ((Equiv.refl _).sumCongr ((Equiv.sumAssoc _ _ _).trans
      ((Equiv.refl _).sumCongr (Equiv.sumComm _ _)))).trans
      ((Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr finSumFinEquiv finSumFinEquiv))
  rw [← Matrix.det_submatrix_equiv_self e, ← Matrix.fromBlocks_toBlocks (A.submatrix e e)]
  have h₂₁ : (A.submatrix e e).toBlocks₂₁ = 0 := by
    ext l k
    rcases l with (l | l) | l <;>
      simp [Matrix.toBlocks₂₁, e, hc, Equiv.sumAssoc, Matrix.one_apply, Fin.ext_iff] <;> omega
  have h₁₁ : (A.submatrix e e).toBlocks₁₁ = 1 := by
    ext l k
    simp [Matrix.toBlocks₁₁, e, hc, Matrix.one_apply, Equiv.sumAssoc]
  rw [h₂₁, h₁₁, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
    ← Matrix.fromBlocks_toBlocks (A.submatrix e e).toBlocks₂₂]
  have k₂₁ : (A.submatrix e e).toBlocks₂₂.toBlocks₂₁ = 0 := by
    ext l k
    rcases k with k | k <;>
      simp [Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, e, hr, Matrix.one_apply, Equiv.sumAssoc,
        Fin.ext_iff]
    omega
  have k₂₂ : (A.submatrix e e).toBlocks₂₂.toBlocks₂₂ = 1 := by
    ext l k
    simp [Matrix.toBlocks₂₂, e, hr, Matrix.one_apply, Equiv.sumAssoc]
  rw [k₂₁, k₂₂, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  congr 1
  ext l k
  rcases l with l | l <;> rcases k with k | k <;>
    simp [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, e, Equiv.sumAssoc]

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {E : Submodule ℝ V} {Q0 : Set (V → ℝ)}

/-- The parts of a moved border put after another one and brought to a higher level. -/
theorem pad_append {a b m n μ ν : ℕ} (φ : Fin a → V) (R : V → Fin b → ℝ)
    (N : Matrix (Fin b) (Fin a) ℝ) (ψ : Fin m → V) (Q : V → Fin n → ℝ)
    (M : Matrix (Fin n) (Fin m) ℝ) (e : V →ₗ[ℝ] V) (e' : V → V) :
    let g : Border V V := ⟨m, n, ψ, Q, M⟩
    let G : Border V V := Border.append ⟨a, b, φ, R, N⟩ (g.transport e e')
    (∀ j, G.padψ (a + μ) (Fin.castAdd μ j) = φ j) ∧
      (∀ j, G.padψ (a + μ) (Fin.natAdd a j) = e (g.padψ μ j)) ∧
      (∀ u i, G.padQ (b + ν) u (Fin.castAdd ν i) = R u i) ∧
      (∀ u i, G.padQ (b + ν) u (Fin.natAdd b i) = g.padQ ν (e' u) i) ∧
      (∀ i j, G.padM (a + μ) (b + ν) (Fin.castAdd ν i) (Fin.castAdd μ j) = N i j) ∧
      (∀ i j, G.padM (a + μ) (b + ν) (Fin.castAdd ν i) (Fin.natAdd a j) = 0) ∧
      (∀ i j, G.padM (a + μ) (b + ν) (Fin.natAdd b i) (Fin.castAdd μ j) = 0) ∧
      ∀ i j, G.padM (a + μ) (b + ν) (Fin.natAdd b i) (Fin.natAdd a j) = g.padM μ ν i j := by
  intro g G
  have hψ : ∀ j, G.padψ (a + μ) j = if h : (j : ℕ) < a + m then
      Fin.append φ (fun j => e (ψ j)) ⟨j, h⟩ else 0 := fun j => rfl
  have hQ : ∀ u i, G.padQ (b + ν) u i = if h : (i : ℕ) < b + n then
      Fin.append (R u) (Q (e' u)) ⟨i, h⟩ else 0 := fun u i => rfl
  have hM : ∀ i j, G.padM (a + μ) (b + ν) i j = if hi : (i : ℕ) < b + n then
      if hj : (j : ℕ) < a + m then
        Fin.addCases (motive := fun _ => ℝ) (fun i' => Fin.addCases (N i') 0 ⟨j, hj⟩)
          (fun i' => Fin.addCases 0 (M i') ⟨j, hj⟩) ⟨i, hi⟩
      else 0
      else if a + m ≤ (j : ℕ) ∧ (i : ℕ) - (b + n) = (j : ℕ) - (a + m) then 1 else 0 :=
    fun i j => rfl
  have hl : ∀ {c d : ℕ} (k : ℕ) (h : k < c + d) (h' : k < c),
      (⟨k, h⟩ : Fin (c + d)) = Fin.castAdd d ⟨k, h'⟩ := fun k h h' => rfl
  have hr : ∀ {c d : ℕ} (k : ℕ) (h : c + k < c + d) (h' : k < d),
      (⟨c + k, h⟩ : Fin (c + d)) = Fin.natAdd c ⟨k, h'⟩ := fun k h h' => rfl
  refine ⟨fun j => ?_, fun j => ?_, fun u i => ?_, fun u i => ?_, fun i j => ?_, fun i j => ?_,
    fun i j => ?_, fun i j => ?_⟩
  · rw [hψ]
    simp only [Fin.val_castAdd]
    rw [dif_pos (by omega), hl _ _ j.2, Fin.append_left]
  · rw [hψ]
    simp only [Fin.val_natAdd]
    by_cases h : (j : ℕ) < m
    · rw [dif_pos (by omega), hr _ _ h, Fin.append_right]
      show e (ψ ⟨j, h⟩) = e (if h : (j : ℕ) < m then ψ ⟨j, h⟩ else 0)
      rw [dif_pos h]
    · rw [dif_neg (by omega)]
      show 0 = e (if h : (j : ℕ) < m then ψ ⟨j, h⟩ else 0)
      rw [dif_neg h, map_zero]
  · rw [hQ]
    simp only [Fin.val_castAdd]
    rw [dif_pos (by omega), hl _ _ i.2, Fin.append_left]
  · rw [hQ]
    simp only [Fin.val_natAdd]
    by_cases h : (i : ℕ) < n
    · rw [dif_pos (by omega), hr _ _ h, Fin.append_right]
      show Q (e' u) ⟨i, h⟩ = if h : (i : ℕ) < n then Q (e' u) ⟨i, h⟩ else 0
      rw [dif_pos h]
    · rw [dif_neg (by omega)]
      show 0 = if h : (i : ℕ) < n then Q (e' u) ⟨i, h⟩ else 0
      rw [dif_neg h]
  · rw [hM]
    simp only [Fin.val_castAdd]
    rw [dif_pos (by omega), dif_pos (by omega), hl _ _ i.2, hl _ _ j.2, Fin.addCases_left,
      Fin.addCases_left]
  · rw [hM]
    simp only [Fin.val_castAdd, Fin.val_natAdd]
    rw [dif_pos (by omega)]
    by_cases hj : (j : ℕ) < m
    · rw [dif_pos (by omega), hl _ _ i.2, hr _ _ hj, Fin.addCases_left, Fin.addCases_right]
      rfl
    · rw [dif_neg (by omega)]
  · rw [hM]
    simp only [Fin.val_castAdd, Fin.val_natAdd]
    by_cases hi : (i : ℕ) < n
    · rw [dif_pos (by omega), dif_pos (by omega), hr _ _ hi, hl _ _ j.2, Fin.addCases_right,
        Fin.addCases_left]
      rfl
    · rw [dif_neg (by omega), if_neg (by omega)]
  · rw [hM]
    simp only [Fin.val_natAdd]
    show _ = if hi : (i : ℕ) < n then if hj : (j : ℕ) < m then M ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else if m ≤ (j : ℕ) ∧ (i : ℕ) - n = (j : ℕ) - m then (1 : ℝ) else 0
    by_cases hi : (i : ℕ) < n
    · rw [dif_pos (by omega), dif_pos hi]
      by_cases hj : (j : ℕ) < m
      · rw [dif_pos (by omega), dif_pos hj, hr _ _ hi, hr _ _ hj, Fin.addCases_right,
          Fin.addCases_right]
      · rw [dif_neg (by omega), dif_neg hj]
    · rw [dif_neg (by omega), dif_neg hi]
      refine if_congr ?_ rfl rfl
      omega

/-- The solution of a moved border after another one, brought to a higher level. -/
theorem solve_pad_append {D : V → V} {a b m n r : ℕ} (φ : Fin a → V) (R : V → Fin b → ℝ)
    (N : Matrix (Fin b) (Fin a) ℝ) (ψ : Fin m → V) (Q : V → Fin n → ℝ)
    (M : Matrix (Fin n) (Fin m) ℝ) (e : V →ₗ[ℝ] V) (e' : V → V)
    (hG : (Border.append ⟨a, b, φ, R, N⟩
      (Border.transport e e' (⟨m, n, ψ, Q, M⟩ : Border V V))).IsFraming D E E Q0)
    {w : V} (hw : w ∈ E) (y : Fin (n + r) → ℝ) :
    let G : Border V V := Border.append ⟨a, b, φ, R, N⟩
      (Border.transport e e' (⟨m, n, ψ, Q, M⟩ : Border V V))
    let s := Border.solve D (E : Set V) (Fin.append φ fun j => e (ψ j))
      (fun u => Fin.append (R u) (Q (e' u)))
      (Border.append ⟨a, b, φ, R, N⟩ (Border.transport e e' (⟨m, n, ψ, Q, M⟩ : Border V V))).M
      (w, Fin.append (0 : Fin b → ℝ) fun i => y (Fin.castAdd r i))
    Border.solve D (E : Set V) (G.padψ (a + (m + r))) (G.padQ (b + (n + r)))
        (G.padM (a + (m + r)) (b + (n + r))) (w, Fin.append (0 : Fin b → ℝ) y) =
      (s.1, Fin.append (fun j => s.2 (Fin.castAdd m j))
        (Fin.append (fun j => s.2 (Fin.natAdd a j)) fun j => y (Fin.natAdd n j))) := by
  intro G s
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ :=
    pad_append φ R N ψ Q M e e' (μ := m + r) (ν := n + r)
  obtain ⟨hu, hs⟩ := Border.solve_spec
    (hG.2.2.2.2 w hw (Fin.append (0 : Fin b → ℝ) fun i => y (Fin.castAdd r i))).exists
  change s.1 ∈ _ at hu
  change (D s.1 + ∑ j : Fin (a + m), s.2 j • Fin.append φ (fun j => e (ψ j)) j,
    Fin.append (R s.1) (Q (e' s.1)) + fun i : Fin (b + n) => ∑ j : Fin (a + m),
      Fin.addCases (motive := fun _ => ℝ) (fun i' => Fin.addCases (N i') 0 j)
        (fun i' => Fin.addCases 0 (M i') j) i * s.2 j) = _ at hs
  refine Border.solve_eq (hG.existsUnique_pad_of_eq r (show a + (m + r) = a + m + r by omega)
    (show b + (n + r) = b + n + r by omega) hw _) ⟨hu, ?_⟩
  refine Prod.ext ?_ (funext fun i => ?_)
  · show D s.1 + _ = w
    refine Eq.trans ?_ (congrArg Prod.fst hs)
    have p1 : ∀ x, Border.padψ (⟨m, n, ψ, Q, M⟩ : Border V V) (m + r) (Fin.castAdd r x) = ψ x :=
      fun x => dif_pos x.2
    have p2 : ∀ x, Border.padψ (⟨m, n, ψ, Q, M⟩ : Border V V) (m + r) (Fin.natAdd m x) = 0 :=
      fun x => dif_neg (show ¬m + (x : ℕ) < m by omega)
    simp [Fin.sum_univ_add, q1, q2, p1, p2]
  · have h := congrFun (congrArg Prod.snd hs)
    refine Fin.addCases (fun i => ?_) (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i) i
    · have h' := h (Fin.castAdd n i)
      simp [Fin.sum_univ_add] at h'
      simp [Border.extend, Matrix.mulVec, dotProduct, Fin.sum_univ_add, q3, q5, q6, h']
    · have h' := h (Fin.natAdd b i)
      simp [Fin.sum_univ_add] at h'
      simp [Border.extend, Matrix.mulVec, dotProduct, Fin.sum_univ_add, q4, q7, q8]
      simpa [Border.padQ, Border.padM, Border.Q, Border.M] using h'
    · simp [Border.extend, Matrix.mulVec, dotProduct, Fin.sum_univ_add, q4, q7, q8]
      simp [Border.padQ, Border.padM, Border.M, ite_mul]
      have : ∀ x : Fin m, ¬ m ≤ (x : ℕ) := fun x => not_le.2 x.2
      simp [show Border.m (⟨m, n, ψ, Q, M⟩ : Border V V) = m from rfl, this, Fin.val_inj]

variable {X : Type*}

/-- **The relative sign after a common border.**  Two borders of the piece, moved and put after one
border, have in the end the relative sign of the piece, if the solutions of the second for data of
the piece tend to those of the piece. -/
theorem eventually_relSign_append {l : Filter X} {D : X → V → V} {D₁ : V → V}
    (hD : ∀ᶠ x in l, IsLinearMap ℝ fun u : E => D x u) (hD₁ : IsLinearMap ℝ fun u : E => D₁ u)
    {a b m n m' n' : ℕ} {φ : X → Fin a → V} {R : X → V → Fin b → ℝ}
    {N : X → Matrix (Fin b) (Fin a) ℝ} (e : X → V →ₗ[ℝ] V) (e' : X → V → V)
    {ψ : Fin m → V} {Q : V → Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ}
    {ψ' : Fin m' → V} {Q' : V → Fin n' → ℝ} {M' : Matrix (Fin n') (Fin m') ℝ}
    (hg : Border.IsFraming (⟨m, n, ψ, Q, M⟩ : Border V V) D₁ E E Q0)
    (hg' : Border.IsFraming (⟨m', n', ψ', Q', M'⟩ : Border V V) D₁ E E Q0)
    (hglue : ∀ᶠ x in l,
      (Border.append ⟨a, b, φ x, R x, N x⟩
          (Border.transport (e x) (e' x) ⟨m, n, ψ, Q, M⟩)).IsFraming (D x) E E Q0 ∧
        (Border.append ⟨a, b, φ x, R x, N x⟩
          (Border.transport (e x) (e' x) ⟨m', n', ψ', Q', M'⟩)).IsFraming (D x) E E Q0 ∧
        ∀ w ∈ E, e x w ∈ E)
    (hlim : ∀ w ∈ Submodule.span ℝ (Set.range ψ ∪ Set.range ψ'), ∀ y : Fin n' → ℝ,
      let s := fun x => Border.solve (D x) (E : Set V) (Fin.append (φ x) fun j => e x (ψ' j))
        (fun u => Fin.append (R x u) (Q' (e' x u)))
        (Border.append ⟨a, b, φ x, R x, N x⟩
          (Border.transport (e x) (e' x) (⟨m', n', ψ', Q', M'⟩ : Border V V))).M
        (e x w, Fin.append (0 : Fin b → ℝ) y)
      let u₀ := Border.solve D₁ (E : Set V) ψ' Q' M' (w, y)
      Tendsto (fun x j => (s x).2 (Fin.natAdd a j)) l (𝓝 u₀.2) ∧
        ∀ q ∈ Q0, Tendsto (fun x => q (e' x (s x).1)) l (𝓝 (q u₀.1))) :
    ∀ᶠ x in l, relSign (D x) (E : Set V) E Q0
        (Border.append ⟨a, b, φ x, R x, N x⟩ (Border.transport (e x) (e' x) ⟨m, n, ψ, Q, M⟩))
        (Border.append ⟨a, b, φ x, R x, N x⟩
          (Border.transport (e x) (e' x) ⟨m', n', ψ', Q', M'⟩)) =
      relSign D₁ (E : Set V) E Q0 ⟨m, n, ψ, Q, M⟩ ⟨m', n', ψ', Q', M'⟩ := by
  set g : Border V V := ⟨m, n, ψ, Q, M⟩
  set g' : Border V V := ⟨m', n', ψ', Q', M'⟩
  set G : X → Border V V := fun x =>
    Border.append ⟨a, b, φ x, R x, N x⟩ (g.transport (e x) (e' x))
  set G' : X → Border V V := fun x =>
    Border.append ⟨a, b, φ x, R x, N x⟩ (g'.transport (e x) (e' x))
  have hidx : n + m' = n' + m := hg.index_eq hD₁ hg'
  set μ := m' + m
  set ν := n' + m
  have a1 : μ = m + m' := by omega
  have a2 : ν = n + m' := by omega
  let F : X → Matrix (Fin (a + μ) ⊕ Fin (b + ν)) (Fin (a + μ) ⊕ Fin (b + ν)) ℝ := fun x =>
    Border.compMatrix (D x) (E : Set V) ((G x).padψ (a + μ)) ((G' x).padψ (a + μ))
      ((G x).padQ (b + ν)) ((G' x).padQ (b + ν)) ((G x).padM (a + μ) (b + ν))
      ((G' x).padM (a + μ) (b + ν))
  let F₀ := Border.compMatrix D₁ (E : Set V) (g.padψ μ) (g'.padψ μ) (g.padQ ν) (g'.padQ ν)
    (g.padM μ ν) (g'.padM μ ν)
  -- the data of the piece behind each column
  let w : Fin μ ⊕ Fin ν → V × (Fin ν → ℝ) :=
    Sum.elim (fun j => (g.padψ μ j - g'.padψ μ j, 0)) fun i => (0, Pi.single i 1)
  have hw : ∀ k, (w k).1 ∈ E := fun k => by
    rcases k with j | i
    · exact E.sub_mem (hg.padψ_mem E.zero_mem _ j) (hg'.padψ_mem E.zero_mem _ j)
    · exact E.zero_mem
  have hspan : ∀ k, (w k).1 ∈ Submodule.span ℝ (Set.range ψ ∪ Set.range ψ') := fun k => by
    rcases k with j | i
    · refine Submodule.sub_mem _ ?_ ?_
      · show (if h : (j : ℕ) < m then ψ ⟨j, h⟩ else 0) ∈ _
        split
        · exact Submodule.subset_span (Or.inl ⟨_, rfl⟩)
        · exact Submodule.zero_mem _
      · show (if h : (j : ℕ) < m' then ψ' ⟨j, h⟩ else 0) ∈ _
        split
        · exact Submodule.subset_span (Or.inr ⟨_, rfl⟩)
        · exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
  let s : X → Fin μ ⊕ Fin ν → V × (Fin (a + m') → ℝ) := fun x k =>
    Border.solve (D x) (E : Set V) (Fin.append (φ x) fun j => e x (ψ' j))
      (fun u => Fin.append (R x u) (Q' (e' x u))) (G' x).M
      (e x (w k).1, Fin.append (0 : Fin b → ℝ) fun i => (w k).2 (Fin.castAdd m i))
  let s₀ : Fin μ ⊕ Fin ν → V × (Fin m' → ℝ) := fun k =>
    Border.solve D₁ (E : Set V) ψ' Q' M' ((w k).1, fun i => (w k).2 (Fin.castAdd m i))
  let P : X → Fin μ ⊕ Fin ν → Fin μ → ℝ := fun x k =>
    Fin.append (fun j => (s x k).2 (Fin.natAdd a j)) fun j => (w k).2 (Fin.natAdd n' j)
  let P₀ : Fin μ ⊕ Fin ν → Fin μ → ℝ := fun k =>
    Fin.append (s₀ k).2 fun j => (w k).2 (Fin.natAdd n' j)
  have hF₀ : F₀ = 1 + Matrix.of fun l k => Sum.elim (P₀ k)
      (g.padQ ν (s₀ k).1 - g'.padQ ν (s₀ k).1 +
        (g.padM μ ν - g'.padM μ ν).mulVec (P₀ k)) l := by
    ext l k
    have hx : Border.solve D₁ (E : Set V) (g'.padψ μ) (g'.padQ ν) (g'.padM μ ν)
        (w k) = ((s₀ k).1, P₀ k) := by
      obtain ⟨hu, hs⟩ := Border.solve_spec
        (hg'.2.2.2.2 _ (hw k) fun i => (w k).2 (Fin.castAdd m i)).exists
      refine Border.solve_eq (hg'.existsUnique_pad m (hw k) (w k).2) ⟨hu, ?_⟩
      rw [Border.extend_pad]
      refine Prod.ext ?_ (funext fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i)
      · have h1 := congrArg Prod.fst hs
        refine Eq.trans ?_ h1
        show _ = D₁ _ + ∑ j, _ • ψ' j
        simp [P₀, s₀]
        rfl
      · refine Eq.trans ?_ (congrFun (congrArg Prod.snd hs) i)
        simp [P₀, s₀]
        rfl
      · simp only [Fin.append_right]
        exact Fin.append_right (u := (s₀ k).2) (v := fun j => (w k).2 (Fin.natAdd n' j)) i
    simp only [F₀, Border.compMatrix, Matrix.of_apply, Matrix.add_apply]
    erw [hx]
  have hblock : ∀ᶠ x in l, (F x).det = ((1 : Matrix (Fin μ ⊕ Fin ν) (Fin μ ⊕ Fin ν) ℝ) +
      Matrix.of fun l k => Sum.elim (P x k)
        (g.padQ ν (e' x (s x k).1) - g'.padQ ν (e' x (s x k).1) +
          (g.padM μ ν - g'.padM μ ν).mulVec (P x k)) l).det := by
    filter_upwards [hglue, hD] with x ⟨hG, hG', he⟩ hDx
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ :=
      pad_append (φ x) (R x) (N x) ψ Q M (e x) (e' x) (μ := μ) (ν := ν)
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ :=
      pad_append (φ x) (R x) (N x) ψ' Q' M' (e x) (e' x) (μ := μ) (ν := ν)
    have hQdiff : ∀ u p, ((G x).padQ (b + ν) u - (G' x).padQ (b + ν) u +
        ((G x).padM (a + μ) (b + ν) - (G' x).padM (a + μ) (b + ν)).mulVec p) =
          Fin.append (0 : Fin b → ℝ) (g.padQ ν (e' x u) - g'.padQ ν (e' x u) +
            (g.padM μ ν - g'.padM μ ν).mulVec fun j => p (Fin.natAdd a j)) := fun u p => by
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp [G, G', g, g', Matrix.mulVec, dotProduct, Fin.sum_univ_add, p3, q3, p5, q5, p6, q6]
      · simp [G, G', g, g', Matrix.mulVec, dotProduct, Fin.sum_univ_add, p4, q4, p7, q7, p8, q8]
    have huniq : ∀ f ∈ E, ∀ y, ∃! z : V × (Fin (a + μ) → ℝ), z.1 ∈ (E : Set V) ∧
        Border.extend (D x) ((G' x).padψ (a + μ)) ((G' x).padQ (b + ν))
          ((G' x).padM (a + μ) (b + ν)) z = (f, y) :=
      fun f hf y => hG'.existsUnique_pad_of_eq m (show a + μ = a + m' + m by omega)
        (show b + ν = b + n' + m by omega) hf y
    have hQ00 : ∀ i, (G x).padQ (b + ν) (0 : V) i = 0 ∧ (G' x).padQ (b + ν) (0 : V) i = 0 :=
      fun i =>
        ⟨congrFun (hG.isUniquelySolvable_pad m' (show a + μ = a + m + m' by omega)
            (show b + ν = b + n + m' by omega)).isLinearMap.map_zero i,
          congrFun (hG'.isUniquelySolvable_pad m (show a + μ = a + m' + m by omega)
            (show b + ν = b + n' + m by omega)).isLinearMap.map_zero i⟩
    have hzero : Border.solve (D x) (E : Set V) ((G' x).padψ (a + μ)) ((G' x).padQ (b + ν))
        ((G' x).padM (a + μ) (b + ν)) (0, 0) = 0 := by
      refine Border.solve_eq (huniq _ E.zero_mem _) ⟨E.zero_mem, ?_⟩
      have h0 : D x 0 = 0 := by simpa using hDx.map_zero
      refine Prod.ext (by simp [Border.extend, h0]) (funext fun i => ?_)
      simp [Border.extend, (hQ00 i).2]
    have hcol : ∀ k, Border.solve (D x) (E : Set V) ((G' x).padψ (a + μ)) ((G' x).padQ (b + ν))
        ((G' x).padM (a + μ) (b + ν)) (e x (w k).1, Fin.append (0 : Fin b → ℝ) (w k).2) =
          ((s x k).1, Fin.append (fun j => (s x k).2 (Fin.castAdd m' j)) (P x k)) := fun k =>
      solve_pad_append (φ x) (R x) (N x) ψ' Q' M' (e x) (e' x) hG' (he _ (hw k)) (w k).2
    have hk : ∀ k, Sum.elim (fun j => ((G x).padψ (a + μ) j - (G' x).padψ (a + μ) j,
          (0 : Fin (b + ν) → ℝ))) (fun i => ((0 : V), Pi.single i (1 : ℝ)))
        (Sum.map (Fin.natAdd a) (Fin.natAdd b) k) =
          (e x (w k).1, Fin.append (0 : Fin b → ℝ) (w k).2) := fun k => by
      rcases k with j | i
      · refine Prod.ext ?_ (funext fun i => Fin.addCases (fun i => by simp [w])
          (fun i => by simp [w]) i)
        simp [G, G', g, g', w, p2, q2]
      · refine Prod.ext (by simp [w]) (funext fun i' => Fin.addCases (fun i' => ?_)
          (fun i' => ?_) i')
        · simp [w, Pi.single_apply, Fin.ext_iff]
          omega
        · simp [w, Pi.single_apply]
    rw [show (F x).det = _ from det_eq_det_submatrix (F x) (fun l j => ?_) fun i k => ?_]
    · congr 1
      ext l k
      simp only [F, Matrix.submatrix_apply, Border.compMatrix, Matrix.of_apply, hk, hcol, hQdiff,
        Matrix.add_apply, Fin.append_right]
      rcases l with j | i <;> rcases k with j' | i' <;> simp [Matrix.one_apply]
    · simp only [F, Border.compMatrix, Matrix.of_apply, Sum.elim_inl]
      rw [show (G x).padψ (a + μ) (Fin.castAdd μ j) - (G' x).padψ (a + μ) (Fin.castAdd μ j) = 0 by
        simp [G, G', g, g', p1, q1], hzero]
      rcases l with l | l <;> simp [(hQ00 _).1, (hQ00 _).2]
    · simp only [F, Border.compMatrix, Matrix.of_apply, Sum.elim_inr, hQdiff, Fin.append_left,
        Pi.zero_apply, add_zero]
  have hcont : Tendsto (fun x => ((1 : Matrix (Fin μ ⊕ Fin ν) (Fin μ ⊕ Fin ν) ℝ) +
      Matrix.of fun l k => Sum.elim (P x k)
        (g.padQ ν (e' x (s x k).1) - g'.padQ ν (e' x (s x k).1) +
          (g.padM μ ν - g'.padM μ ν).mulVec (P x k)) l).det) l (𝓝 F₀.det) := by
    rw [hF₀]
    refine ((continuous_id.matrix_det).tendsto _).comp (tendsto_const_nhds.add
      (tendsto_pi_nhds.2 fun l' => tendsto_pi_nhds.2 fun k => ?_))
    obtain ⟨hp, hq⟩ := hlim _ (hspan k) fun i => (w k).2 (Fin.castAdd m i)
    have hP : Tendsto (fun x => P x k) l (𝓝 (P₀ k)) := tendsto_pi_nhds.2 fun j =>
      Fin.addCases (fun j => by simpa [P, P₀, s, s₀] using tendsto_pi_nhds.1 hp j)
        (fun j => by simpa [P, P₀] using tendsto_const_nhds) j
    show Tendsto (fun x => Sum.elim (P x k) (g.padQ ν (e' x (s x k).1) -
      g'.padQ ν (e' x (s x k).1) + (g.padM μ ν - g'.padM μ ν).mulVec (P x k)) l') l _
    rcases l' with j | i
    · exact tendsto_pi_nhds.1 hP j
    · refine (Tendsto.sub ?_ ?_).add
        (((Continuous.matrix_mulVec continuous_const continuous_id).tendsto _).comp hP
          |> tendsto_pi_nhds.1 <| i)
      · by_cases h : (i : ℕ) < n
        · simpa [Border.padQ, g, h] using hq _ (hg.2.1 ⟨i, h⟩)
        · simpa [Border.padQ, g, h] using tendsto_const_nhds
      · by_cases h : (i : ℕ) < n'
        · simpa [Border.padQ, g', h] using hq _ (hg'.2.1 ⟨i, h⟩)
        · simpa [Border.padQ, g', h] using tendsto_const_nhds
  have hne : F₀.det ≠ 0 := Border.IsUniquelySolvable.det_compMatrix_ne_zero hD₁
    (hg.isUniquelySolvable_pad m' a1 a2) (hg'.isUniquelySolvable_pad m rfl rfl)
  have hsign : ∀ᶠ r in 𝓝 F₀.det, SignType.sign r = SignType.sign F₀.det := by
    rcases lt_or_gt_of_ne hne with h | h
    · filter_upwards [eventually_lt_nhds h] with r hr
      rw [sign_neg hr, sign_neg h]
    · filter_upwards [eventually_gt_nhds h] with r hr
      rw [sign_pos hr, sign_pos h]
  filter_upwards [hcont.eventually hsign, hblock, hglue, hD] with x hx hb ⟨hG, hG', _⟩ hDx
  rw [relSign_eq hDx hG hG' (a := m') (b := m) (μ := a + μ) (ν := b + ν)
      (show a + μ = a + m + m' by omega) (show b + ν = b + n + m' by omega)
      (show a + μ = a + m' + m by omega) (show b + ν = b + n' + m by omega),
    relSign_eq hD₁ hg hg' (a := m') (b := m) (μ := μ) (ν := ν) a1 a2 rfl rfl]
  show (SignType.sign (F x).det : ℤ) = _
  rw [hb, hx]

end FarTopology.InstantonClosed

end
