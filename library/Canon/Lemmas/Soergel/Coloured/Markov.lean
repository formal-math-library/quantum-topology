import Canon.Lemmas.Soergel.Coloured.Complex
import Canon.Lemmas.Braid.LabelledMarkov
import Canon.Lemmas.PLMarkov.Assembly
import Canon.Lemmas.Soergel.Symmetrizer.Interface
import Canon.Lemmas.Braid.GridPosition

/-!
# Coloured homology and the moves of Markov

The series of a coloured braid word, divided by the Poincaré polynomial of its blocks, is up to a
shift of the three degrees an invariant of labelled Markov moves, once the block bimodules are
free on the right, slide through cables and are compatible with stabilisation.  By Markov's
theorem with numbered components it is then an invariant of the closure as a link with coloured
components.

## Main results

* `Soergel.colouredSeries_append_comm`: the two orders of the parts of a word.
* `Soergel.seriesRel_of_lMarkovEquiv`: labelled Markov equivalent words.
* `Soergel.seriesRel_of_isotopic_closedBraids`: isotopic closed braids.
-/

noncomputable section

open scoped Manifold

namespace Soergel

open Braid BimoduleComplex

variable {n : ℕ}

/-- Equal sizes give the same blocks. -/
theorem cableBlock_congr {s s' : Fin n → ℕ} (h : s = s') {N : ℕ} (hN : ∑ a, s a = N)
    (hN' : ∑ a, s' a = N) : cableBlock s hN = cableBlock s' hN' := by
  subst h
  rfl

/-- Equal sizes give the same cables. -/
theorem cableBraid_congr {s s' : Fin n → ℕ} (h : s = s') {N : ℕ} (hN : ∑ a, s a = N)
    (hN' : ∑ a, s' a = N) (w : List (Fin (n - 1) × Bool)) (e : Fin n ≃ Fin n) :
    cableBraid s hN w e = cableBraid s' hN' w e := by
  subst h
  rfl

/-- The sizes at the end of a word that preserves them are those at its start. -/
theorem comp_slotsAfter_symm {s : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)}
    (h : ∀ a, s (strandPerm w a) = s a) :
    s ∘ (slotsAfter w (Equiv.refl _)).symm = s := by
  funext a
  obtain ⟨b, rfl⟩ := (slotsAfter w (Equiv.refl _)).surjective a
  simp [GridPosition.slotsAfter_eq_trans_strandPerm, h]

variable (K : Type) [Field K]

/-- **The two orders of the parts of a coloured word** have the same series, if the blocks are
free on the right and slide through the cable of the first part. -/
theorem colouredSeries_append_comm {s : Fin n → ℕ} (w₁ w₂ : List (Fin (n - 1) × Bool))
    (hclosed : ∀ a, s (strandPerm (w₁ ++ w₂) a) = s a)
    (hfree : (blockBimodule K (cableBlock s (rfl : ∑ a, s a = _))).RightFreeUpToHtpy)
    (hslide : HtpyEquiv ((blockBimodule K (cableBlock s (rfl : ∑ a, s a = _))).tensor
        (rouquierBraid K _ (cableBraid s rfl w₁ (Equiv.refl _))))
      ((rouquierBraid K _ (cableBraid s rfl w₁ (Equiv.refl _))).tensor
        (blockBimodule K (cableEndBlock s rfl w₁))))
    (j b : ℤ) :
    colouredSeries s K (w₁ ++ w₂) j b =
      colouredSeries (s ∘ (slotsAfter w₁ (Equiv.refl _)).symm) K (w₂ ++ w₁) j b := by
  set e₁ := slotsAfter w₁ (Equiv.refl (Fin n)) with he₁
  set s' := s ∘ e₁.symm with hs'
  have hN' : ∑ a, s' a = ∑ a, s a := sum_cableSizes_symm s rfl e₁
  set e₂ := slotsAfter w₂ (Equiv.refl (Fin n)) with he₂
  have hs₂ : s' ∘ e₂.symm = s := by
    refine Eq.trans ?_ (comp_slotsAfter_symm hclosed)
    funext a
    have : slotsAfter (w₁ ++ w₂) (Equiv.refl (Fin n)) = e₁.trans e₂ := by
      ext c
      simp [e₁, e₂, slotsAfter_append, GridPosition.slotsAfter_eq_trans_strandPerm]
    simp [s', this]
  have hA : cableBraid s' hN' w₁ e₂ = cableBraid s rfl w₁ (Equiv.refl _) := by
    rw [cableBraid_eq_relabel s' hN' w₁ e₂ e₂, Equiv.symm_trans_self]
    exact cableBraid_congr hs₂ _ _ _ _
  have hB : cableBraid s rfl w₂ e₁ = cableBraid s' hN' w₂ (Equiv.refl _) := by
    rw [cableBraid_eq_relabel s rfl w₂ e₁ e₁, Equiv.symm_trans_self]
  have hc₀ : cableEndBlock s (rfl : ∑ a, s a = _) (w₁ ++ w₂) = cableBlock s rfl :=
    funext fun x => congrFun (cableBlock_congr (comp_slotsAfter_symm hclosed) _ _) x
  have hclosed' : ∀ a, s' (strandPerm (w₂ ++ w₁) a) = s' a := by
    intro a
    have h₁ : ∀ c, s' (strandPerm w₁ c) = s c := fun c => by
      simp [s', e₁, GridPosition.slotsAfter_eq_trans_strandPerm]
    have h₂ : ∀ c, s (strandPerm w₂ c) = s' c := fun c => by
      have := congrFun hs₂ (e₂ c)
      simpa [e₂, GridPosition.slotsAfter_eq_trans_strandPerm] using this.symm
    have hperm : strandPerm (w₂ ++ w₁) a = strandPerm w₁ (strandPerm w₂ a) := by
      have := congrArg (fun e => e a) (slotsAfter_append w₂ w₁ (Equiv.refl (Fin n)))
      simpa [GridPosition.slotsAfter_eq_trans_strandPerm] using this
    rw [hperm, h₁, h₂]
  have hc₁ : cableEndBlock s' hN' (w₂ ++ w₁) = cableEndBlock s rfl w₁ :=
    funext fun x => congrFun (cableBlock_congr (comp_slotsAfter_symm hclosed') _ _) x
  rw [colouredSeries, colouredSeries_eq s' hN' K]
  refine hhhSeries_congr fun a => ?_
  set A := cableBraid s rfl w₁ (Equiv.refl _) with hAdef
  set B := cableBraid s' hN' w₂ (Equiv.refl _) with hBdef
  unfold colouredComplex
  rw [cableBraid_append, cableBraid_append, hc₀, hc₁, hA, ← he₁, hB, ← hBdef, ← hAdef]
  obtain ⟨f₁⟩ := (((htpyEquiv_rouquierBraid_mul K _ A B).tensor (HtpyEquiv.refl
    (blockBimodule K (cableBlock s rfl)))).trans
      (HtpyEquiv.assoc _ _ _)).homotopyEquivalent.nonempty_linearEquiv_HHH a j b
  obtain ⟨f₂⟩ := HHH.nonempty_linearEquiv_tensor_comm
    (exists_rightFree_htpyEquiv_rouquierBraid A)
    (exists_rightFree_htpyEquiv_rouquierBraid_tensor B hfree) a j b
  obtain ⟨f₃⟩ := ((HtpyEquiv.assoc _ _ _).trans (((HtpyEquiv.refl
    (rouquierBraid K _ B)).tensor hslide).trans ((HtpyEquiv.assoc _ _ _).symm.trans
      ((htpyEquiv_rouquierBraid_mul K _ B A).symm.tensor
        (HtpyEquiv.refl _))))).homotopyEquivalent.nonempty_linearEquiv_HHH a j b
  exact ⟨f₁.trans (f₂.trans f₃)⟩

/-- The three hypotheses under which coloured homology is invariant under the moves of Markov:
block bimodules are free on the right, slide through cables, and are compatible with
stabilisation. -/
structure BlockMoves : Prop where
  /-- Block bimodules have models free on the right. -/
  free : ∀ {n : ℕ} (s : Fin n → ℕ),
    (blockBimodule K (cableBlock s (rfl : ∑ a, s a = _))).RightFreeUpToHtpy
  /-- Block bimodules slide through cables. -/
  slide : ∀ {n : ℕ} (s : Fin n → ℕ) (w : List (Fin (n - 1) × Bool)),
    HtpyEquiv ((blockBimodule K (cableBlock s (rfl : ∑ a, s a = _))).tensor
        (rouquierBraid K _ (cableBraid s rfl w (Equiv.refl _))))
      ((rouquierBraid K _ (cableBraid s rfl w (Equiv.refl _))).tensor
        (blockBimodule K (cableEndBlock s rfl w)))
  /-- A stabilisation by a cable of the size of the last one. -/
  stab : ∀ (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)) (e : Bool) (s : Fin (n + 1) → ℕ),
    (∀ a, s (strandPerm w a) = s a) →
    SeriesRel (colouredSeries (Fin.snoc (α := fun _ => ℕ) s (s (Fin.last n))) K
        ((Fin.last n, e) :: w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 + 1 - 1)), x.2)))
      (blockPoincare (Fin.snoc (α := fun _ => ℕ) s (s (Fin.last n))))
      (colouredSeries s K w) (blockPoincare s)

variable {K}

/-- **Labelled Markov equivalent coloured words** have series with the same quotient by the
Poincaré polynomials of their blocks, up to a shift. -/
theorem seriesRel_of_lMarkovEquiv (hM : BlockMoves K) {ι : Type*} (col : ι → ℕ) {n n' : ℕ}
    (w : List (Fin (n - 1) × Bool)) (w' : List (Fin (n' - 1) × Bool))
    (lab : Fin n → ι) (lab' : Fin n' → ι) (hlab : ∀ a, lab (strandPerm w a) = lab a)
    (h : LMarkovEquiv (⟨n, BraidGroup.mk n (FreeGroup.mk w), lab⟩ :
        (n : ℕ) × BraidGroup n × (Fin n → ι))
      ⟨n', BraidGroup.mk n' (FreeGroup.mk w'), lab'⟩) :
    SeriesRel (colouredSeries (col ∘ lab) K w) (blockPoincare (col ∘ lab))
      (colouredSeries (col ∘ lab') K w') (blockPoincare (col ∘ lab')) := by
  let F : ((n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → ι)) → ℤ → ℤ → LaurentSeries ℤ :=
    fun x => colouredSeries (col ∘ x.2.2) K x.2.1
  let P : ((n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → ι)) → LaurentSeries ℤ :=
    fun x => blockPoincare (col ∘ x.2.2)
  have hP : ∀ x, P x ≠ 0 := fun x => blockPoincare_ne_zero _
  refine rel_of_lMarkovEquiv (fun x y => SeriesRel (F x) (P x) (F y) (P y))
    ⟨fun x => SeriesRel.refl _ _, fun hxy => hxy.symm,
      fun {x y z} hxy hyz => SeriesRel.trans (hP y) hxy hyz⟩
    ?_ ?_ ?_ w w' lab lab' hlab h
  · intro m u u' l _ huu'
    have := colouredSeries_eq_of_mk_eq (col ∘ l) K huu'
    refine ⟨0, 0, 0, fun j b => ?_⟩
    simp [F, P, this, HahnSeries.single_zero_one]
  · intro m u₁ u₂ l l' hl hl'
    have hs : (col ∘ l) ∘ (slotsAfter u₁ (Equiv.refl _)).symm = col ∘ l' := by
      funext a
      obtain ⟨c, rfl⟩ := (slotsAfter u₁ (Equiv.refl (Fin m))).surjective a
      simp [GridPosition.slotsAfter_eq_trans_strandPerm, hl']
    have hser := colouredSeries_append_comm K u₁ u₂ (s := col ∘ l)
      (fun a => congrArg col (hl a)) (hM.free _) (hM.slide _ _)
    have hpoly : blockPoincare (col ∘ l') = blockPoincare (col ∘ l) :=
      hs ▸ blockPoincare_comp _ _
    refine ⟨0, 0, 0, fun j b => ?_⟩
    simp [F, P, hser, hs, hpoly, HahnSeries.single_zero_one]
  · intro m hm u e l l' hl hcast hlast
    obtain ⟨m, rfl⟩ : ∃ m₀, m = m₀ + 1 := ⟨m - 1, by omega⟩
    have hs : col ∘ l' = Fin.snoc (α := fun _ => ℕ) (col ∘ l) ((col ∘ l) (Fin.last m)) := by
      funext a
      refine Fin.lastCases ?_ (fun c => ?_) a
      · simp only [Function.comp_apply, Fin.snoc_last, hlast]
        rfl
      · simp only [Function.comp_apply, Fin.snoc_castSucc, hcast]
    have := hM.stab m u e (col ∘ l) fun a => congrArg col (hl a)
    simp only [F, P, hs]
    exact this

/-- **Closed braids that are isotopic as links with numbered components** have series with the
same quotient by the Poincaré polynomials of the blocks, up to a shift, for every colouring of
the components. -/
theorem seriesRel_of_isotopic_closedBraids (hM : BlockMoves K) {n n' l : ℕ}
    {w : List (Fin (n - 1) × Bool)} {w' : List (Fin (n' - 1) × Bool)}
    {f : Fin l → Fin n} {f' : Fin l → Fin n'}
    {C C' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l}
    (hC : IsClosedBraidFrom w f C) (hC' : IsClosedBraidFrom w' f' C') (h : C.IsotopicB C')
    {lab : Fin n → Fin l} {lab' : Fin n' → Fin l}
    (hlab : ∀ a, lab (strandPerm w a) = lab a) (hf : ∀ c, lab (f c) = c)
    (hlab' : ∀ a, lab' (strandPerm w' a) = lab' a) (hf' : ∀ c, lab' (f' c) = c)
    (col : Fin l → ℕ) :
    SeriesRel (colouredSeries (col ∘ lab) K w) (blockPoincare (col ∘ lab))
      (colouredSeries (col ∘ lab') K w') (blockPoincare (col ∘ lab')) :=
  seriesRel_of_lMarkovEquiv hM col w w' lab lab' hlab
    (lMarkovEquiv_of_isotopic_closedBraids hC hC' h hlab hf hlab' hf')

/-- The word with every letter inverted in its place. -/
def flipLetters (w : List (Fin (n - 1) × Bool)) : List (Fin (n - 1) × Bool) :=
  w.map fun x => (x.1, !x.2)

/-- Inverting the letters in place does not change the permutation. -/
theorem strandPerm_flipLetters (w : List (Fin (n - 1) × Bool)) :
    strandPerm (flipLetters w) = strandPerm w := by
  induction w with
  | nil => rfl
  | cons x w ih => rw [flipLetters, List.map_cons, strandPerm_cons, strandPerm_cons, ← ih]; rfl

/-- Inverting the letters in place keeps words of one braid words of one braid. -/
theorem mk_flipLetters_eq_of_mk_eq {w w' : List (Fin (n - 1) × Bool)}
    (h : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w')) :
    BraidGroup.mk n (FreeGroup.mk (flipLetters w)) =
      BraidGroup.mk n (FreeGroup.mk (flipLetters w')) := by
  have hc : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val →
      (BraidGroup.σ (n := n) i)⁻¹ * (BraidGroup.σ j)⁻¹ =
        (BraidGroup.σ j)⁻¹ * (BraidGroup.σ i)⁻¹ := fun i j hij => by
    rw [← mul_inv_rev, ← mul_inv_rev, BraidGroup.σ_comm hij]
  have hb : ∀ i j : Fin (n - 1), i.val + 1 = j.val →
      (BraidGroup.σ (n := n) i)⁻¹ * (BraidGroup.σ j)⁻¹ * (BraidGroup.σ i)⁻¹ =
        (BraidGroup.σ j)⁻¹ * (BraidGroup.σ i)⁻¹ * (BraidGroup.σ j)⁻¹ := fun i j hij => by
    simp only [← mul_inv_rev, ← mul_assoc, BraidGroup.σ_braid hij]
  have hval : ∀ v : List (Fin (n - 1) × Bool),
      BraidGroup.lift _ hc hb (BraidGroup.mk n (FreeGroup.mk v)) =
        BraidGroup.mk n (FreeGroup.mk (flipLetters v)) := fun v => by
    rw [BraidGroup.lift_mk, FreeGroup.lift_mk, BraidGroup.mk_eq_lift, FreeGroup.lift_mk,
      flipLetters, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun x _ => by
      cases hx : x.2 <;> simp [hx])
  exact (hval w).symm.trans ((congrArg _ h).trans (hval w'))

/-- Labelled Markov equivalent coloured words, every letter inverted in its place, have series
with the same quotient by the Poincaré polynomials of their blocks, up to a shift. -/
theorem seriesRel_flipLetters_of_lMarkovEquiv (hM : BlockMoves K) {ι : Type*} (col : ι → ℕ)
    {n n' : ℕ} (w : List (Fin (n - 1) × Bool)) (w' : List (Fin (n' - 1) × Bool))
    (lab : Fin n → ι) (lab' : Fin n' → ι) (hlab : ∀ a, lab (strandPerm w a) = lab a)
    (h : LMarkovEquiv (⟨n, BraidGroup.mk n (FreeGroup.mk w), lab⟩ :
        (n : ℕ) × BraidGroup n × (Fin n → ι))
      ⟨n', BraidGroup.mk n' (FreeGroup.mk w'), lab'⟩) :
    SeriesRel (colouredSeries (col ∘ lab) K (flipLetters w)) (blockPoincare (col ∘ lab))
      (colouredSeries (col ∘ lab') K (flipLetters w')) (blockPoincare (col ∘ lab')) := by
  let F : ((n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → ι)) → ℤ → ℤ → LaurentSeries ℤ :=
    fun x => colouredSeries (col ∘ x.2.2) K (flipLetters x.2.1)
  let P : ((n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → ι)) → LaurentSeries ℤ :=
    fun x => blockPoincare (col ∘ x.2.2)
  refine rel_of_lMarkovEquiv (fun x y => SeriesRel (F x) (P x) (F y) (P y))
    ⟨fun x => SeriesRel.refl _ _, fun hxy => hxy.symm,
      fun {x y z} hxy hyz => SeriesRel.trans (blockPoincare_ne_zero _) hxy hyz⟩
    ?_ ?_ ?_ w w' lab lab' hlab h
  · intro m u u' l _ huu'
    have := colouredSeries_eq_of_mk_eq (col ∘ l) K (mk_flipLetters_eq_of_mk_eq huu')
    refine ⟨0, 0, 0, fun j b => ?_⟩
    simp [F, P, this, HahnSeries.single_zero_one]
  · intro m u₁ u₂ l l' hl hl'
    have hs : (col ∘ l) ∘ (slotsAfter (flipLetters u₁) (Equiv.refl _)).symm = col ∘ l' := by
      funext a
      obtain ⟨c, rfl⟩ := (slotsAfter (flipLetters u₁) (Equiv.refl (Fin m))).surjective a
      simp [GridPosition.slotsAfter_eq_trans_strandPerm, strandPerm_flipLetters, hl']
    have hser := colouredSeries_append_comm K (flipLetters u₁) (flipLetters u₂) (s := col ∘ l)
      (fun a => by
        rw [show flipLetters u₁ ++ flipLetters u₂ = flipLetters (u₁ ++ u₂) by simp [flipLetters],
          strandPerm_flipLetters]
        exact congrArg col (hl a)) (hM.free _) (hM.slide _ _)
    have hpoly : blockPoincare (col ∘ l') = blockPoincare (col ∘ l) :=
      hs ▸ blockPoincare_comp _ _
    refine ⟨0, 0, 0, fun j b => ?_⟩
    simp only [F, P, flipLetters, List.map_append] at hser ⊢
    rw [hser, show blockPoincare (col ∘ l') = blockPoincare (col ∘ l) from hpoly]
    simp only [flipLetters] at hs
    simp [hs, HahnSeries.single_zero_one]
  · intro m hm u e l l' hl hcast hlast
    obtain ⟨m, rfl⟩ : ∃ m₀, m = m₀ + 1 := ⟨m - 1, by omega⟩
    have hs : col ∘ l' = Fin.snoc (α := fun _ => ℕ) (col ∘ l) ((col ∘ l) (Fin.last m)) := by
      funext a
      refine Fin.lastCases ?_ (fun c => ?_) a
      · simp only [Function.comp_apply, Fin.snoc_last, hlast]
        rfl
      · simp only [Function.comp_apply, Fin.snoc_castSucc, hcast]
    have := hM.stab m (flipLetters u) (!e) (col ∘ l) fun a => by
      rw [strandPerm_flipLetters]
      exact congrArg col (hl a)
    show SeriesRel (colouredSeries (col ∘ l') K (flipLetters _)) (blockPoincare (col ∘ l'))
      (colouredSeries (col ∘ l) K (flipLetters u)) (blockPoincare (col ∘ l))
    rw [hs]
    simp only [flipLetters, List.map_cons, List.map_map, Function.comp_def] at this ⊢
    exact this

end Soergel
