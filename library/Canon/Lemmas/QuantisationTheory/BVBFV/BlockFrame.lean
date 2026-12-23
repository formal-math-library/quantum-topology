/-
Wedge products of forms on two blocks of points.
-/
import Canon.FieldTheoryResults.BVBFV.StateSpace
import Canon.Lemmas.FieldTheory.BVBFV.State.KernelProduct
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.SortingSign
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Wedge products on two blocks of points

The product of two lists of forms, each with a first factor, is the product in which the two
first factors stand in front and the others follow in a given order, with the Koszul sign.  On
the frame of two blocks of points the products of the two lists multiply, the coordinates being
numbered point by point.

## Main results

* `QuantisationTheory.BVBFV.wedgeValue_two_fronts`: the Koszul sign.
* `QuantisationTheory.BVBFV.wedgeValue_fst_snd_eq_zero`: unbalanced degrees give zero.
* `QuantisationTheory.BVBFV.wedgeValue_frame`: the frame of two blocks.
-/

open Module Function
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

attribute [local instance] emptyChartedSpace emptyIsManifold

section Signs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k k₁ k₂ : ℕ}

/-- The degrees before a given one of those behind. -/
theorem crossParity_two_blocks {α : Type*} [LinearOrder α] (p : ℤ) (a : α)
    (d₁ : Fin k₁ → ℤ) (g₁ : Fin k₁ → α) (d₂ : Fin k₂ → ℤ) (g₂ : Fin k₂ → α) :
    crossParity (List.ofFn fun x => (d₁ x, g₁ x)) ((p, a) :: List.ofFn fun y => (d₂ y, g₂ y)) =
      ∑ x, d₁ x * ((if a < g₁ x then p else 0) + ∑ y, if g₂ y < g₁ x then d₂ y else 0) := by
  have h : ∀ {m : ℕ} (d : Fin m → ℤ) (g : Fin m → α) (b : α),
      (((List.ofFn fun y => (d y, g y)).filter fun z => z.2 < b).map Prod.fst).sum =
        ∑ y, if g y < b then d y else 0 := by
    intro m d g b
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.ofFn_succ, List.filter_cons, Fin.sum_univ_succ]
      by_cases hb : g 0 < b
      · simp [hb, ih (fun y => d y.succ) (fun y => g y.succ)]
      · simp [hb, ih (fun y => d y.succ) (fun y => g y.succ)]
  rw [crossParity, List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [comp_apply, List.filter_cons, decide_eq_true_eq]
  by_cases ha : a < g₁ x <;> simp [ha, h d₂ g₂ (g₁ x)]

/-- **Two first factors move to the front**: the sign counts the factors of the first list that
pass the second first factor and the factors of the second list that stood before them. -/
theorem wedgeValue_two_fronts (σ : Fin k₁ ⊕ Fin k₂ ≃ Fin k)
    (hl : StrictMono fun x => σ (Sum.inl x)) (hr : StrictMono fun y => σ (Sum.inr y))
    (A B : HomForm V) (F : Fin k → HomForm V) {N : ℕ} (w : Fin N → V) :
    wedgeValue (A :: B :: List.ofFn F) w =
      signValue (∑ x, ((F (σ (Sum.inl x))).1 : ℤ) * ((B.1 : ℤ) +
        ∑ y, if σ (Sum.inr y) < σ (Sum.inl x) then ((F (σ (Sum.inr y))).1 : ℤ) else 0)).negOnePow *
      wedgeValue ((A :: List.ofFn fun x => F (σ (Sum.inl x))) ++
        B :: List.ofFn fun y => F (σ (Sum.inr y))) w := by
  let g : Fin 2 ⊕ Fin k → ℕ := Sum.elim (fun i => i) fun a => 2 + a
  let G : Fin 2 ⊕ Fin k → HomForm V := Sum.elim ![A, B] F
  let L₁ : List (Fin 2 ⊕ Fin k) := Sum.inl 0 :: List.ofFn fun x => Sum.inr (σ (Sum.inl x))
  let L₂ : List (Fin 2 ⊕ Fin k) := Sum.inl 1 :: List.ofFn fun y => Sum.inr (σ (Sum.inr y))
  let L : List (Fin 2 ⊕ Fin k) := Sum.inl 0 :: Sum.inl 1 :: List.ofFn Sum.inr
  have hg : Injective g := by
    rintro (i | i) (j | j) h <;> simp [g] at h
    · exact congrArg Sum.inl (Fin.ext h)
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext h)
  have hLnd : L.Nodup := by
    simp [L, List.mem_ofFn, List.nodup_ofFn, Sum.inr_injective]
  have hL'nd : (L₁ ++ L₂).Nodup := by
    simp [L₁, L₂, List.nodup_append, List.mem_ofFn, List.nodup_ofFn]
    exact ⟨fun x y h => by simpa using h, fun x y h => by simpa using h⟩
  have hperm : L.Perm (L₁ ++ L₂) := by
    refine (List.perm_ext_iff_of_nodup hLnd hL'nd).2 fun z => ?_
    rcases z with i | v
    · fin_cases i <;> simp [L, L₁, L₂, List.mem_ofFn]
    · obtain ⟨x | y, rfl⟩ := σ.surjective v <;> simp [L, L₁, L₂, List.mem_ofFn]
  have hsorted : ∀ {m : ℕ} (i : Fin 2) (f : Fin m → Fin k), StrictMono f →
      sortingSign (keyed (fun z => ((G z).1 : ℤ)) g
        (Sum.inl i :: List.ofFn fun x => Sum.inr (f x))) = 1 := by
    intro m i f hf
    refine sortingSign_eq_one (List.pairwise_map.2 ?_)
    refine List.pairwise_cons.2 ⟨fun z hz => ?_, List.pairwise_ofFn.2 fun x y hxy => ?_⟩
    · obtain ⟨x, rfl⟩ := List.mem_ofFn.1 hz
      simp only [g, Sum.elim_inl, Sum.elim_inr]
      omega
    · simp only [g, Sum.elim_inr, add_le_add_iff_left]
      exact (hf hxy).le
  have hL : sortingSign (keyed (fun z => ((G z).1 : ℤ)) g L) = 1 := by
    refine sortingSign_eq_one (List.pairwise_map.2 ?_)
    refine List.pairwise_cons.2 ⟨fun z hz => ?_, List.pairwise_cons.2 ⟨fun z hz => ?_,
      List.pairwise_ofFn.2 fun x y hxy => ?_⟩⟩
    · simp [g]
    · obtain ⟨x, rfl⟩ := List.mem_ofFn.1 hz
      simp only [g, Sum.elim_inl, Sum.elim_inr, Fin.val_one]
      omega
    · simp only [g, Sum.elim_inr, add_le_add_iff_left]
      exact hxy.le
  have h := wedgeValue_perm G hperm (hLnd.map hg) w
  rw [hL, show keyed (fun z => ((G z).1 : ℤ)) g (L₁ ++ L₂) =
    keyed (fun z => ((G z).1 : ℤ)) g L₁ ++ keyed (fun z => ((G z).1 : ℤ)) g L₂ from
    List.map_append, sortingSign_append, hsorted 0 _ hl, hsorted 1 _ hr, one_mul, one_mul] at h
  simp only [signValue, Units.val_one, Int.cast_one, one_mul] at h ⊢
  have hc : crossParity (keyed (fun z => ((G z).1 : ℤ)) g L₁) (keyed (fun z => ((G z).1 : ℤ)) g L₂) =
      ∑ x, ((F (σ (Sum.inl x))).1 : ℤ) * ((B.1 : ℤ) +
        ∑ y, if σ (Sum.inr y) < σ (Sum.inl x) then ((F (σ (Sum.inr y))).1 : ℤ) else 0) := by
    have e : ∀ l : List (ℤ × ℕ), crossParity
        ((((A.1 : ℕ) : ℤ), 0) :: l) (keyed (fun z => ((G z).1 : ℤ)) g L₂) =
        crossParity l (keyed (fun z => ((G z).1 : ℤ)) g L₂) := fun l => by
      simp [crossParity]
    simp only [L₁, keyed, List.map_cons, List.map_ofFn, Function.comp_def]
    refine (e _).trans ?_
    simp only [L₂, keyed, List.map_cons, List.map_ofFn, Function.comp_def]
    refine (crossParity_two_blocks _ _ _ _ _ _).trans (Finset.sum_congr rfl fun x _ => ?_)
    simp only [G, g, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      add_lt_add_iff_left, Fin.val_fin_lt, Fin.val_one,
      if_pos (show 1 < 2 + (σ (Sum.inl x)).val by omega)]
  rw [hc] at h
  simp only [L, L₁, L₂, G, List.map_append, List.map_cons, List.map_ofFn, Function.comp_def,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h
  exact h

/-- A form of degree above the dimension is zero. -/
theorem eq_zero_of_finrank_lt {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {d : ℕ} (hd : finrank ℝ W < d) (θ : W [⋀^Fin d]→L[ℝ] ℝ) : θ = 0 :=
  ContinuousAlternatingMap.ext fun v => θ.toAlternatingMap.map_linearDependent v fun hv =>
    absurd hv.fintype_card_le_finrank (by simpa using hd)

/-- Products pulled back from the two factors of a product of spaces vanish when the degree of
one exceeds the dimension of its factor. -/
theorem wedgeValue_fst_snd_eq_zero {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂]
    (l : List (HomForm V₁)) (l' : List (HomForm V₂))
    (h : finrank ℝ V₁ < degreeSum l ∨ finrank ℝ V₂ < degreeSum l')
    {N : ℕ} (w : Fin N → V₁ × V₂) :
    wedgeValue
        (l.map (fun a => (⟨a.1, a.2.compContinuousLinearMap (ContinuousLinearMap.fst ℝ V₁ V₂)⟩ :
            HomForm (V₁ × V₂))) ++
          l'.map fun a => (⟨a.1, a.2.compContinuousLinearMap (ContinuousLinearMap.snd ℝ V₁ V₂)⟩ :
            HomForm (V₁ × V₂))) w = 0 := by
  set m₁ := l.map fun a => (⟨a.1, a.2.compContinuousLinearMap (ContinuousLinearMap.fst ℝ V₁ V₂)⟩ :
    HomForm (V₁ × V₂))
  set m₂ := l'.map fun a => (⟨a.1, a.2.compContinuousLinearMap (ContinuousLinearMap.snd ℝ V₁ V₂)⟩ :
    HomForm (V₁ × V₂))
  have e₁ : degreeSum m₁ = degreeSum l := degreeSum_map_compContinuousLinearMap _ _
  have e₂ : degreeSum m₂ = degreeSum l' := degreeSum_map_compContinuousLinearMap _ _
  by_cases hN : degreeSum l + degreeSum l' = N
  swap
  · exact wedgeValue_of_degreeSum_ne (by rw [degreeSum_append, e₁, e₂]; exact hN) w
  subst hN
  rw [← wedgeForm_apply, wedgeForm_append m₁ m₂ e₁ e₂]
  obtain ⟨b, hb⟩ := Manifold.WedgeAlgebra.exists_continuousBilinear_wedgeAt (A := ℝ)
    (E := V₁ × V₂) (p := degreeSum l) (q := degreeSum l')
  rcases h with h | h
  · have h0 : wedgeForm (degreeSum l) m₁ = 0 := ContinuousAlternatingMap.ext fun v => by
      rw [wedgeForm_apply]
      refine (wedgeValue_map_comp l (ContinuousLinearMap.fst ℝ V₁ V₂) v).trans ?_
      rw [← wedgeForm_apply, eq_zero_of_finrank_lt h (wedgeForm (degreeSum l) l)]
      rfl
    rw [← hb, h0, map_zero]
    rfl
  · have h0 : wedgeForm (degreeSum l') m₂ = 0 := ContinuousAlternatingMap.ext fun v => by
      rw [wedgeForm_apply]
      refine (wedgeValue_map_comp l' (ContinuousLinearMap.snd ℝ V₁ V₂) v).trans ?_
      rw [← wedgeForm_apply, eq_zero_of_finrank_lt h (wedgeForm (degreeSum l') l')]
      rfl
    rw [← hb, h0, map_zero]
    rfl

end Signs

variable {n a b : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

/-- The coordinates of points are numbered point by point. -/
theorem val_powerIndex_symm {m : ℕ} (v : Fin m) (r : Fin n) :
    (((powerIndex n m).symm (v, r)) : ℕ) = r + n * v := by
  simp [powerIndex, coordinateIndex, finProdFinEquiv, add_comm]

/-- **The frame of two blocks of points** is that of the first followed by that of the second,
the coordinates being numbered point by point. -/
theorem wedgeValue_frame (l : List (HomForm ((Fin a → EuclideanSpace ℝ (Fin n)) ×
      (Fin b → EuclideanSpace ℝ (Fin n))))) (c x : Fin 0 → Empty) (e y : Fin (a + b) → N) :
    wedgeValue l (fun i : Fin (0 * (n + 1) + (a + b) * n) =>
        ((fun v => (configurationFrame (n := n) c x e y i).2 (Fin.castAdd b v)),
          fun v => (configurationFrame (n := n) c x e y i).2 (Fin.natAdd a v))) =
      wedgeValue l (Fin.append
        (fun i => ((configurationFrame (n := n) c x (fun v => e (Fin.castAdd b v))
          (fun v => y (Fin.castAdd b v)) i).2, (0 : Fin b → EuclideanSpace ℝ (Fin n))))
        fun i => ((0 : Fin a → EuclideanSpace ℝ (Fin n)),
          (configurationFrame (n := n) c x (fun v => e (Fin.natAdd a v))
            (fun v => y (Fin.natAdd a v)) i).2)) := by
  let τ := blockIndex n (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b))
  have hdim : 0 * (n + 1) + (a + b) * n = 0 * (n + 1) + a * n + (0 * (n + 1) + b * n) := by ring
  have hτ : ∀ i, τ i = Fin.cast hdim i := fun i => by
    obtain ⟨⟨v, r⟩, rfl⟩ := (powerIndex n (a + b)).symm.surjective i
    obtain ⟨u | u, rfl⟩ := finSumFinEquiv.surjective v
    · refine Fin.ext ?_
      simp [τ, blockIndex, val_powerIndex_symm]
    · refine Fin.ext ?_
      simp [τ, blockIndex, val_powerIndex_symm]
      ring
  refine Eq.trans ?_ (wedgeValue_congr_cast l hdim _).symm
  refine congrArg _ (funext fun i => ?_)
  rw [comp_apply, ← hτ]
  have hframe : ∀ {m : ℕ} (e y : Fin m → N) (i : Fin (0 * (n + 1) + m * n)),
      (configurationFrame (n := n) c x e y i).2 =
        Pi.single (powerIndex n m i).1 (tangentCoordChange (𝓡 n) (e (powerIndex n m i).1)
          (y (powerIndex n m i).1) (y (powerIndex n m i).1)
          (EuclideanSpace.single (powerIndex n m i).2 (1 : ℝ))) := by
    intro m e y i
    unfold configurationFrame powerIndex
    rcases h : coordinateIndex n 0 m i with ⟨v, _⟩ | w
    · exact v.elim0
    · simp [h]
  obtain ⟨⟨v, r⟩, rfl⟩ := (powerIndex n (a + b)).symm.surjective i
  obtain ⟨u | u, rfl⟩ := finSumFinEquiv.surjective v
  · have hi : τ ((powerIndex n (a + b)).symm (finSumFinEquiv (Sum.inl u), r)) =
        Fin.castAdd _ ((powerIndex n a).symm (u, r)) := by
      simp [τ, blockIndex]
    rw [hi, Fin.append_left]
    refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
    · simp only [hframe, Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
      by_cases hv : v = u
      · subst hv; simp
      · simp [hv]
    · simp only [hframe, Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
      exact Pi.single_eq_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega) _
  · have hi : τ ((powerIndex n (a + b)).symm (finSumFinEquiv (Sum.inr u), r)) =
        Fin.natAdd _ ((powerIndex n b).symm (u, r)) := by
      simp [τ, blockIndex]
    rw [hi, Fin.append_right]
    refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
    · simp only [hframe, Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
      exact Pi.single_eq_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega) _
    · simp only [hframe, Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
      by_cases hv : v = u
      · subst hv; simp
      · simp [hv]

end QuantisationTheory.BVBFV

end
