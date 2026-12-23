import Canon.Lemmas.Soergel.Coloured.Stabilisation
import Canon.Lemmas.Soergel.Singular.ExtendScalars
import Canon.Lemmas.Soergel.Singular.Modelled
import Canon.Lemmas.Soergel.Singular.PieceBound

/-!
# The closure of one crossing of two strands of one colour

Closing one crossing of two strands of colour `r` gives the unknot of this colour with a curl. Its
coloured triply graded homology is that of the unknot with shifted degrees. For a positive crossing
the shift is found by comparing the lowest degrees: the complex of a positive crossing starts with
the bimodule of the thick strand, generated in internal degree `-r ^ 2` and homological degree zero.

## Main results

* `Soergel.Singular.exists_shift_curl`: the homology is that of the unknot up to a shift.
* `Soergel.Singular.nonempty_colouredHomology_curl`: for a positive crossing the weight is shifted
  by `r ^ 2`, the two other degrees agree.
-/

noncomputable section

namespace Soergel

namespace GradedBimoduleComplex

section Pieces

variable {k : Type} [CommRing k] {ι κ σ : Type} {wl : ι → ℤ} {wr : κ → ℤ}
  (M : GradedBimoduleComplex k wl wr) {p h : ℤ}

/-- If there is nothing up to some internal degree, then there is nothing up to it after adding
variables of positive degree. -/
theorem extendScalars_piece_eq_bot {ws : σ → ℤ} (hws : ∀ s, 0 < ws s)
    (hM : ∀ q ≤ p, M.piece q h = ⊥) : (M.extendScalars ws).piece p h = ⊥ := by
  refine eq_bot_iff.2 (extendScalars_piece_le ws M fun c m f hm hf => ?_)
  by_cases hc : c ≤ p
  · rw [hM c hc, Submodule.mem_bot] at hm
    rw [hm, zero_extTmul]
    exact zero_mem _
  · rw [← MvPolynomial.mem_weightedHomogeneousSubmodule,
      weightedHomogeneousSubmodule_eq_bot k hws (by omega), Submodule.mem_bot] at hf
    rw [hf, extTmul_zero]
    exact zero_mem _

variable (k) in
/-- The ring has nothing in negative internal degree and nothing outside homological degree zero. -/
theorem regularGraded_piece_eq_bot (hwl : ∀ i, 0 < wl i) (hp : p < 0 ∨ h ≠ 0) :
    (regularGraded k wl).piece p h = ⊥ := by
  change (if h = 0 then MvPolynomial.weightedHomogeneousSubmodule k wl p else ⊥) = ⊥
  split_ifs with h₀
  · exact weightedHomogeneousSubmodule_eq_bot k hwl (by omega)
  · rfl

/-- If there is nothing up to some internal degree, then there is nothing up to it after tensoring
with the ring. -/
theorem tensor_regularGraded_piece_eq_bot (hwr : ∀ s, 0 < wr s)
    (hM : ∀ q ≤ p, M.piece q h = ⊥) : (M.tensor (regularGraded k wr)).piece p h = ⊥ := by
  refine eq_bot_iff.2 (tensor_piece_le _ _ fun q r m f hm hf => ?_)
  by_cases hq : h - r = 0 ∧ q ≤ p
  · obtain rfl : r = h := by omega
    rw [hM q hq.2, Submodule.mem_bot] at hm
    rw [hm, zero_tmul]
    exact zero_mem _
  · rw [regularGraded_piece_eq_bot k hwr (by omega), Submodule.mem_bot] at hf
    rw [hf, tmul_zero]
    exact zero_mem _

end Pieces

section Lowest

variable {K : Type} [Field K] {N : ℕ} {ι κ : Type} {wl : ι → ℤ} {wr : κ → ℤ}
  {M : GradedBimoduleComplex K wl wr} {p b : ℤ} (el : Fin N → ι) (er : Fin N → κ)

/-- There is no homology in a homological degree without elements up to the given weight. -/
theorem subsingleton_termwiseHomology_of_piece_eq_bot (hwl : ∀ i, 0 ≤ wl i)
    (hp : ∀ q ≤ p, M.piece q b = ⊥) (l : ℤ) : Subsingleton (M.termwiseHomology el er l p b) := by
  refine subsingleton_termwiseHomology_of_forall fun f hf => funext fun I => ?_
  obtain ⟨h₁, h₂⟩ := (M.mem_hochschildChains _).1 hf I
  by_cases hI : (I.card : ℤ) = l
  · have h₀ := h₁ hI
    have hs : 0 ≤ ∑ t ∈ I, wl (el t) := Finset.sum_nonneg fun t _ => hwl _
    rwa [hp _ (by omega), Submodule.mem_bot] at h₀
  · exact h₂ hI

/-- A non-zero cycle of the lowest internal degree has a non-zero class in Hochschild degree zero if
there is nothing of this internal degree in the homological degree before. -/
theorem nontrivial_termwiseHomology_of_lowest (hwl : ∀ i, 0 < wl i)
    (hp : ∀ q < p, ∀ b, M.piece q b = ⊥) {m : M.carrier} (hm : m ∈ M.piece p b)
    (hm₀ : m ≠ 0) (hd : M.d m = 0) (hb : M.piece p (b - 1) = ⊥) :
    Nontrivial (M.termwiseHomology el er 0 p b) := by
  classical
  let f : Finset (Fin N) → M.carrier := Pi.single ∅ m
  have hf : f ∈ M.hochschildChains el 0 p b := by
    refine (M.mem_hochschildChains _).2 fun I => ⟨fun hI => ?_, fun hI => ?_⟩
    · obtain rfl : I = ∅ := Finset.card_eq_zero.1 (by exact_mod_cast hI)
      simpa [f] using hm
    · exact Pi.single_eq_of_ne (fun h => hI (by rw [h]; rfl)) _
  have hf' : f ∈ M.hochschildCycles el er 0 p b := by
    refine Submodule.mem_inf.2 ⟨hf, LinearMap.mem_ker.2 (funext fun J => ?_)⟩
    refine Finset.sum_eq_zero fun t _ => smul_eq_zero_of_right _ ?_
    rw [show f (insert t J) = 0 from Pi.single_eq_of_ne (Finset.insert_ne_empty _ _) _, map_zero]
  have hbd : M.hochschildBoundaries el er 0 p b = ⊥ := by
    refine eq_bot_iff.2 ?_
    rintro _ ⟨g, hg, rfl⟩
    have hg₀ : g = 0 := funext fun I => by
      obtain ⟨h₁, h₂⟩ := (M.mem_hochschildChains _).1 hg I
      by_cases hI : (I.card : ℤ) = 0 + 1
      · have h₀ := h₁ hI
        have hs : 0 < ∑ t ∈ I, wl (el t) := Finset.sum_pos (fun t _ => hwl _)
          (Finset.card_pos.1 (by omega))
        rwa [hp _ (by omega), Submodule.mem_bot] at h₀
      · exact h₂ hI
    rw [hg₀, map_zero]
    exact zero_mem _
  have hprev : Subsingleton (M.termHomology el er 0 p (b - 1)) := by
    have : Subsingleton (M.hochschildCycles el er 0 p (b - 1)) := by
      refine Submodule.subsingleton_iff_eq_bot.2 (eq_bot_iff.2 fun g hg => (Submodule.mem_bot K).2
        (funext fun I => ?_))
      obtain ⟨h₁, h₂⟩ := (M.mem_hochschildChains _).1 hg.1 I
      by_cases hI : (I.card : ℤ) = 0
      · obtain rfl : I = ∅ := Finset.card_eq_zero.1 (by exact_mod_cast hI)
        have h₀ := h₁ hI
        rwa [Finset.sum_empty, sub_zero, hb, Submodule.mem_bot] at h₀
      · exact h₂ hI
    exact (Submodule.mkQ_surjective _).subsingleton
  let x : M.termHomology el er 0 p b := Submodule.Quotient.mk ⟨f, hf'⟩
  have hx : x ≠ 0 := fun h => by
    have h₀ := (Submodule.Quotient.mk_eq_zero _).1 h
    rw [hbd] at h₀
    have h₁ : f = 0 := h₀
    exact hm₀ (by simpa [f] using congrFun h₁ ∅)
  have hx' : M.termHomologyMap el er 0 p b (b + 1) rfl x = 0 := by
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    have h₀ : M.d.compLeft (Finset (Fin N)) f = 0 := funext fun I => by
      by_cases hI : I = ∅
      · subst hI
        simpa [f] using hd
      · change M.d (f I) = 0
        rw [show f I = 0 from Pi.single_eq_of_ne hI _, map_zero]
    have h₁ : (M.d.compLeft (Finset (Fin N))).restrict
        (M.compLeft_d_mem_hochschildCycles el er rfl) ⟨f, hf'⟩ = 0 := Subtype.ext h₀
    rw [h₁]
    exact zero_mem _
  refine nontrivial_of_ne (Submodule.Quotient.mk ⟨x, hx'⟩) 0 fun h => ?_
  obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
  rw [Subsingleton.elim y 0, map_zero] at hy
  exact hx hy.symm

end Lowest

end GradedBimoduleComplex

namespace Singular

open GradedBimoduleComplex

section Letter

variable (k : Type) [CommRing k] (a b : ℕ)

/-- The complex of a positive crossing of colours `a` and `b` has nothing below internal degree
`-a b`, and in this degree nothing outside homological degree zero. -/
theorem positiveCrossing_piece_eq_bot {p h : ℤ}
    (hp : p < -(a * b : ℕ) ∨ p = -(a * b : ℕ) ∧ h ≠ 0) :
    (positiveCrossing k a b).piece p h = ⊥ := by
  refine eq_bot_iff.2 fun m hm => (Submodule.mem_bot k).2 (funext fun i => ?_)
  obtain ⟨h₁, h₂⟩ := Internal.mem_placedPiece.1 hm i
  by_cases hi : h = -(i : ℤ)
  · obtain ⟨f, hf, he⟩ := h₁ hi
    have hsq : (0 : ℤ) ≤ ((i : ℕ) : ℤ) * ((i : ℕ) : ℤ) := mul_self_nonneg _
    have hi₀ : (0 : ℤ) ≤ ((i : ℕ) : ℤ) := Int.natCast_nonneg _
    rw [SetLike.mem_coe, weightedHomogeneousSubmodule_eq_bot k (squareWeight_pos a b i)
      (a := p + _) (by push_cast at hp; omega), Submodule.mem_bot] at hf
    rw [← he, hf, map_zero]
    rfl
  · exact h₂ hi

variable {k} in
/-- The lowest part of the complex of a positive crossing is not zero. -/
theorem exists_mem_positiveCrossing_piece [Nontrivial k] :
    ∃ m ∈ (positiveCrossing k a b).piece (-(a * b : ℕ)) 0, m ≠ 0 := by
  let i : Fin (min a b + 1) := 0
  have := nontrivial_squareRing (k := k) (a := a) (b := b) (i := (i : ℕ)) (by omega) (by omega)
  have h := Internal.single_mem_placedPiece (σ := fun i : Fin (min a b + 1) => -((i : ℕ) : ℤ))
    (c := fun i : Fin (min a b + 1) => (a * b : ℤ) - ((i : ℕ) : ℤ) * ((i : ℕ) : ℤ) - ((i : ℕ) : ℤ))
    (Q := fun i : Fin (min a b + 1) => squarePiece k a b i) (i := i) (a := 0)
    (x := (1 : SquareRing k a b i)) SetLike.GradedOne.one_mem
  refine ⟨(Pi.single i 1 : CrossingModule k a b), ?_, fun h₀ => ?_⟩
  · rw [show (0 : ℤ) - ((a * b : ℤ) - ((i : ℕ) : ℤ) * ((i : ℕ) : ℤ) - ((i : ℕ) : ℤ)) =
      -(a * b : ℕ) by simp [i], show -((i : ℕ) : ℤ) = 0 by simp [i]] at h
    exact h
  · exact one_ne_zero (α := SquareRing k a b i)
      ((Pi.single_eq_same i 1).symm.trans (congrFun h₀ i))

variable {n : ℕ} (μ : Fin n → ℕ) (j : Fin (n - 1))

/-- The complex of a positive letter has nothing below minus the product of its two colours, and in
this internal degree nothing outside homological degree zero. -/
theorem positiveLetter_piece_eq_bot {p h : ℤ}
    (hp : p < -(μ (lo n j) * μ (hi n j) : ℕ) ∨ p = -(μ (lo n j) * μ (hi n j) : ℕ) ∧ h ≠ 0) :
    (braidComplex k μ [(j, true)]).piece p h = ⊥ :=
  tensor_regularGraded_piece_eq_bot (letterComplex μ j k true) (colourWeight_pos _) fun _ hq =>
    extendScalars_piece_eq_bot (positiveCrossing k _ _) (fun y => colourWeight_pos μ y.1)
      fun _ hq' => positiveCrossing_piece_eq_bot k _ _ (by omega)

/-- The lowest part of the complex of a positive letter is not zero. -/
theorem exists_mem_positiveLetter_piece [Nontrivial k] :
    ∃ m ∈ (braidComplex k μ [(j, true)]).piece (-(μ (lo n j) * μ (hi n j) : ℕ)) 0, m ≠ 0 := by
  obtain ⟨m, hm, hm₀⟩ := exists_mem_positiveCrossing_piece (k := k) (μ (lo n j)) (μ (hi n j))
  have h := tmul_mem_piece (letterComplex μ j k true) (regularGraded k _)
    (tmul_one_mem_extendedPiece (positiveCrossing k (μ (lo n j)) (μ (hi n j)))
      (fun y : OtherVar μ j => colourWeight μ y.1) hm) ofPoly_one_mem
  rw [add_zero, add_zero] at h
  exact ⟨_, h, fun h' => tmul_one_ne_zero _ hm₀
    ((rightUnitEquiv (letterComplex μ j k true)).map_eq_zero_iff.1 h')⟩

end Letter

/-- The word with one crossing of two strands of one colour is closable. -/
theorem endColours_curl (r : ℕ) (e : Bool) :
    endColours [(0, e)] (fun _ : Fin 2 => r) = fun _ => r := rfl

/-- The empty word on one strand is closable. -/
theorem endColours_unknot (r : ℕ) : endColours [] (fun _ : Fin 1 => r) = fun _ => r := rfl

variable (K : Type) [Field K] (r : ℕ)

/-- The closure of a positive crossing has homology in weight `-r ^ 2`. -/
theorem nontrivial_colouredHomology_curl :
    Nontrivial (colouredHomology K _ _ (endColours_curl r true) 0 (-(r * r : ℕ)) 0) := by
  obtain ⟨m, hm, hm₀⟩ := exists_mem_positiveLetter_piece (k := K) (n := 2) (fun _ => r) 0
  have hd := (braidComplex K (n := 2) (fun _ => r) [(0, true)]).d_mem _ _ _ hm
  rw [positiveLetter_piece_eq_bot K _ _ (Or.inr ⟨rfl, by omega⟩)] at hd
  exact nontrivial_termwiseHomology_of_lowest _ _ (colourWeight_pos _)
    (fun q hq b => positiveLetter_piece_eq_bot K _ _ (Or.inl hq)) hm hm₀
    ((Submodule.mem_bot K).1 hd) (positiveLetter_piece_eq_bot K _ _ (Or.inr ⟨rfl, by omega⟩))

/-- The closure of a positive crossing has no homology below weight `-r ^ 2`, and in this weight
none outside homological degree zero. -/
theorem subsingleton_colouredHomology_curl {i j : ℤ} (l : ℤ)
    (h : j < -(r * r : ℕ) ∨ j = -(r * r : ℕ) ∧ i ≠ 0) :
    Subsingleton (colouredHomology K _ _ (endColours_curl r true) i j l) :=
  subsingleton_termwiseHomology_of_piece_eq_bot _ _ (fun y => (colourWeight_pos _ y).le)
    (fun q hq => positiveLetter_piece_eq_bot K (fun _ => r) 0 (by omega)) l

/-- The unknot has homology in weight zero. -/
theorem nontrivial_colouredHomology_unknot :
    Nontrivial (colouredHomology K _ _ (endColours_unknot r) 0 0 0) :=
  nontrivial_termwiseHomology_of_lowest _ _ (colourWeight_pos _)
    (fun q hq b => regularGraded_piece_eq_bot K (colourWeight_pos _) (Or.inl hq)) ofPoly_one_mem
    (one_ne_zero (α := MvPolynomial _ K)) rfl
    (regularGraded_piece_eq_bot K (colourWeight_pos _) (Or.inr (by omega)))

/-- The unknot has no homology in negative weight and none outside homological degree zero. -/
theorem subsingleton_colouredHomology_unknot {i j : ℤ} (l : ℤ) (h : j < 0 ∨ i ≠ 0) :
    Subsingleton (colouredHomology K _ _ (endColours_unknot r) i j l) :=
  subsingleton_termwiseHomology_of_piece_eq_bot _ _ (fun y => (colourWeight_pos _ y).le)
    (fun q hq => regularGraded_piece_eq_bot K (colourWeight_pos _) (by omega)) l

variable {r}

/-- The homology of the closure of one crossing of two strands of colour `r` is that of the unknot
of this colour up to a shift of the three degrees. -/
theorem exists_shift_curl (hr : 1 ≤ r) (e : Bool) :
    ∃ a b c : ℤ, ∀ i j l : ℤ,
      Nonempty (colouredHomology K _ _ (endColours_curl r e) i j l ≃ₗ[K]
        colouredHomology K _ _ (endColours_unknot r) (i + a) (j + b) (l + c)) := by
  refine exists_shift_of_seriesRel (hasCabledSeries K _ (fun _ => hr) _ _)
    (hasCabledSeries K _ (fun _ => hr) _ _) ?_
  have h := (blockMoves K).stab 0 [] (!e) (fun _ : Fin 1 => r) fun _ => rfl
  have hs : Fin.snoc (α := fun _ => ℕ) (fun _ : Fin 1 => r) r = fun _ : Fin 2 => r :=
    funext fun s => by fin_cases s <;> rfl
  rw [hs] at h
  exact h

/-- The homology of the closure of one positive crossing of two strands of colour `r` is that of the
unknot of this colour with the weight shifted by `r ^ 2`. -/
theorem nonempty_colouredHomology_curl (hr : 1 ≤ r) (i j l : ℤ) :
    Nonempty (colouredHomology K _ _ (endColours_curl r true) i j l ≃ₗ[K]
      colouredHomology K _ _ (endColours_unknot r) i (j + (r * r : ℕ)) l) := by
  obtain ⟨a, b, c, h⟩ := exists_shift_curl K hr true
  obtain ⟨e⟩ := h 0 (-(r * r : ℕ)) 0
  obtain ⟨e'⟩ := h (-a) (-b) (-c)
  rw [neg_add_cancel, neg_add_cancel, neg_add_cancel] at e'
  have hn := not_subsingleton_iff_nontrivial.2
    (e.toEquiv.nontrivial_congr.1 (nontrivial_colouredHomology_curl K r))
  have hn' := not_subsingleton_iff_nontrivial.2
    (e'.toEquiv.nontrivial_congr.2 (nontrivial_colouredHomology_unknot K r))
  have h₁ : ¬(-(r * r : ℕ) + b < 0 ∨ 0 + a ≠ 0) :=
    fun h' => hn (subsingleton_colouredHomology_unknot K r _ h')
  have h₂ : ¬(-b < -(r * r : ℕ) ∨ -b = -(r * r : ℕ) ∧ -a ≠ 0) :=
    fun h' => hn' (subsingleton_colouredHomology_curl K r _ h')
  have h₃ : ¬0 + c < 0 :=
    fun h' => hn (subsingleton_termwiseHomology_of_lt _ _ _ (Or.inl h') _ _)
  have h₄ : ¬-c < 0 := fun h' => hn' (subsingleton_termwiseHomology_of_lt _ _ _ (Or.inl h') _ _)
  obtain rfl : a = 0 := by omega
  obtain rfl : b = (r * r : ℕ) := by omega
  obtain rfl : c = 0 := by omega
  have h' := h i j l
  rwa [add_zero, add_zero] at h'

end Singular

end Soergel
