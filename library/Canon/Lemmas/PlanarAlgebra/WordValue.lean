/-
Values of lists of slices in a presentation, with boxes that carry elements of the algebra.
-/
import Canon.Lemmas.PlanarAlgebra.HalfTurn

/-!
# Values of lists of slices whose boxes carry elements

In a presentation `Φ` on labels `L` a list of slices whose boxes carry elements of the algebras
has a value: each element is written as a combination of tangles on `L`, which are put into
its box, multilinearly.  This is Jones's Proposition 1.13.

## Main definitions

* `PlanarAlgebraB.Presentation.wordValue`: the value of a list of slices on the labels.
* `PlanarAlgebraB.Presentation.slotWords`: the lists that are put in the place of a slice.
* `PlanarAlgebraB.Presentation.expand`: the value of a list of slices carrying elements.
-/

namespace PlanarAlgebraB

universe u v w

variable {L : ℕ → Type u} {K : Type w} [CommRing K] {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- The number of end points on the upper side of a slice of a given kind. -/
def kindTop (κ : Bool ⊕ Sigma P) : ℕ :=
  Slice.top ((0, κ) : Slice P)

/-- The number of end points on the lower side of a slice of a given kind. -/
def kindBot (κ : Bool ⊕ Sigma P) : ℕ :=
  Slice.bot ((0, κ) : Slice P)

namespace Presentation

variable (Φ : Presentation K L P incl)

/-- The value in `Φ` of a list of slices; zero if it is not a `k`-tangle. -/
noncomputable def wordValue (k : ℕ) (w : List (Slice L)) : P k :=
  if h : Valid false k w k then Φ.toFun k (MonoidAlgebra.of K _ (TangleB.ofWord w h)) else 0

/-- The value of a list of slices that fits is the value of its tangle. -/
theorem wordValue_of_valid {k : ℕ} {w : List (Slice L)} (h : Valid false k w k) :
    Φ.wordValue k w = Φ.toFun k (MonoidAlgebra.of K _ (TangleB.ofWord w h)) :=
  dif_pos h

/-- Isotopic lists of slices have the same value. -/
theorem wordValue_eq_of_isotopic {k : ℕ} {w w' : List (Slice L)}
    (h : IsotopicB false k k w w') : Φ.wordValue k w = Φ.wordValue k w' := by
  by_cases hw : Valid false k w k
  · rw [Φ.wordValue_of_valid hw, Φ.wordValue_of_valid (h.valid_iff.1 hw), h.ofWord_eq hw]
  · rw [wordValue, wordValue, dif_neg hw, dif_neg (mt h.valid_iff.2 hw)]

/-- The empty list has the value `1`. -/
theorem wordValue_nil (k : ℕ) : Φ.wordValue k [] = 1 := by
  rw [Φ.wordValue_of_valid (show Valid false k ([] : List (Slice L)) k from rfl)]
  exact map_one _

/-- Stacking multiplies values. -/
theorem wordValue_append {k : ℕ} {w w' : List (Slice L)} (h : Valid false k w k)
    (h' : Valid false k w' k) :
    Φ.wordValue k (w ++ w') = Φ.wordValue k w * Φ.wordValue k w' := by
  rw [Φ.wordValue_of_valid h, Φ.wordValue_of_valid h', Φ.wordValue_of_valid (h.append h'),
    ← map_mul, ← map_mul]
  rfl

/-- Lists of slices above and below a place with an unshaded region on its left act linearly on
the values of what is put into the place. -/
theorem exists_context {i j k c : ℕ} {U V : List (Slice L)} (hU : Valid false k U c)
    (hi : i + j ≤ c) (hs : shade false i = false) (hV : Valid false c V k) :
    ∃ F : P j →ₗ[K] P k, ∀ t : List (Slice L), Valid false j t j →
      F (Φ.wordValue j t) = Φ.wordValue k (U ++ t.map (Slice.shift i) ++ V) := by
  have hv : Valid (L := Holed L) false k
      (U.map Slice.unholed ++ (i, Sum.inr ⟨j, none⟩) :: V.map Slice.unholed) k ∧
      holes (U.map Slice.unholed ++ (i, Sum.inr ⟨j, none⟩) :: V.map Slice.unholed) = [j] := by
    constructor
    · refine hU.map_unholed.append ⟨⟨hi, hs⟩, ?_⟩
      have e : c - j + j = c := by omega
      show Valid false (c - j + j) (V.map Slice.unholed) k
      rw [e]
      exact hV.map_unholed
    · rw [holes_append, holes_cons, holes_map_unholed, holes_map_unholed]
      rfl
  set A := AnnularTangle.ofWord _ hv
  let G : MonoidAlgebra K (TangleB L false j j) →ₗ[K] P k :=
    (Φ.toFun k).toLinearMap ∘ₗ MonoidAlgebra.mapDomainLinearMap K K A.act
  have hker : LinearMap.ker (Φ.toFun j).toLinearMap ≤ LinearMap.ker G :=
    fun x hx => Φ.annular j k A x hx
  let e := LinearMap.quotKerEquivOfSurjective (Φ.toFun j).toLinearMap (Φ.surjective j)
  refine ⟨(LinearMap.ker (Φ.toFun j).toLinearMap).liftQ G hker ∘ₗ e.symm.toLinearMap,
    fun t ht => ?_⟩
  rw [Φ.wordValue_of_valid ht]
  have he : e.symm (Φ.toFun j (MonoidAlgebra.of K _ (TangleB.ofWord t ht))) =
      Submodule.Quotient.mk (MonoidAlgebra.of K _ (TangleB.ofWord t ht)) :=
    LinearEquiv.symm_apply_eq _ |>.2 rfl
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, he, Submodule.liftQ_apply]
  have hfill : fill t (U.map Slice.unholed ++ (i, Sum.inr ⟨j, none⟩) :: V.map Slice.unholed) =
      U ++ t.map (Slice.shift i) ++ V := by
    rw [fill_append, fill_cons, fill_map_unholed, fill_map_unholed, List.append_assoc]
    rfl
  have hUV : Valid false k (U ++ t.map (Slice.shift i) ++ V) k :=
    (hU.append (valid_map_shift hs hi ht)).append hV
  rw [Φ.wordValue_of_valid hUV]
  change Φ.toFun k (MonoidAlgebra.mapDomain A.act (MonoidAlgebra.single _ 1)) = _
  rw [MonoidAlgebra.mapDomain_single, AnnularTangle.act_ofWord]
  exact congrArg (fun T => Φ.toFun k (MonoidAlgebra.of K _ T)) (TangleB.ofWord_congr hfill _ _)

/-- A list of slices for a tangle. -/
noncomputable def chosenWord {j : ℕ} (T : TangleB L false j j) : List (Slice L) :=
  T.exists_ofWord.choose

/-- The chosen list fits. -/
theorem valid_chosenWord {j : ℕ} (T : TangleB L false j j) : Valid false j (chosenWord T) j :=
  T.exists_ofWord.choose_spec.choose

/-- The tangle of the chosen list is the tangle. -/
theorem wordValue_chosenWord {j : ℕ} (T : TangleB L false j j) :
    Φ.wordValue j (chosenWord T) = Φ.toFun j (MonoidAlgebra.of K _ T) := by
  rw [Φ.wordValue_of_valid (valid_chosenWord T)]
  exact congrArg (fun S => Φ.toFun j (MonoidAlgebra.of K _ S))
    T.exists_ofWord.choose_spec.choose_spec.symm

/-- What is put in the place of a slice: a cup or a cap stays, and a box carrying an element
becomes a combination of lists of slices with that value. -/
noncomputable def slotWords : Bool ⊕ Sigma P → (List (Slice L) →₀ K)
  | Sum.inl c => Finsupp.single [(0, Sum.inl c)] 1
  | Sum.inr ⟨j, x⟩ => Finsupp.mapDomain chosenWord (Φ.surjective j x).choose.coeff

/-- What is put in the place of a slice has its end points. -/
theorem valid_slotWords {κ : Bool ⊕ Sigma P} {w : List (Slice L)}
    (hw : w ∈ (Φ.slotWords κ).support) {s : Bool} {i c c' : ℕ}
    (h : Valid s c [((i, κ) : Slice P)] c') :
    Valid (shade s i) (kindTop κ) w (kindBot κ) := by
  classical
  rcases κ with (_ | _) | ⟨j, x⟩
  · rw [slotWords] at hw
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hw)
    exact ⟨le_refl 2, rfl⟩
  · rw [slotWords] at hw
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hw)
    exact ⟨le_refl 0, rfl⟩
  · obtain ⟨T, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hw)
    rw [show shade s i = false from h.1.2]
    exact valid_chosenWord T

/-- What is put in the place of a slice fits where the slice fits. -/
theorem valid_shift_slotWords {κ : Bool ⊕ Sigma P} {w : List (Slice L)}
    (hw : w ∈ (Φ.slotWords κ).support) {s : Bool} {i c c' : ℕ}
    (h : Valid s c [((i, κ) : Slice P)] c') : Valid s c (w.map (Slice.shift i)) c' := by
  have hfit := h.1.pos_add_top_le
  have hc : c - Slice.top ((i, κ) : Slice P) + Slice.bot ((i, κ) : Slice P) = c' := h.2
  have := (Φ.valid_slotWords hw h).shift (c - (i + kindTop κ))
  rcases κ with (_ | _) | ⟨j, x⟩ <;>
    refine this.cast ?_ ?_ <;>
    simp only [kindTop, kindBot, Slice.top, Slice.bot, Slice.pos] at hfit hc ⊢ <;> omega

/-- An element is the combination of the values of what is put in the place of its box. -/
theorem sum_slotWords_box {j : ℕ} (x : P j) {M : Type*} [AddCommGroup M] [Module K M]
    (F : P j →ₗ[K] M) :
    ((Φ.slotWords (Sum.inr ⟨j, x⟩)).sum fun w a => a • F (Φ.wordValue j w)) = F x := by
  have key : ∀ y : MonoidAlgebra K (TangleB L false j j),
      (y.coeff.sum fun T a => a • F (Φ.toFun j (MonoidAlgebra.of K _ T))) = F (Φ.toFun j y) := by
    intro y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index' (by simp) (by intros; rw [add_smul]),
        hf, hg, map_add, map_add]
    | single T a =>
      rw [show MonoidAlgebra.single T a = a • MonoidAlgebra.of K (TangleB L false j j) T by simp,
        map_smul, map_smul]
      simp
  rw [slotWords, Finsupp.sum_mapDomain_index (by simp) (by intros; rw [add_smul])]
  simp only [Φ.wordValue_chosenWord]
  rw [key, (Φ.surjective j x).choose_spec]

/-- The value of a list of slices carrying elements, below a list of slices on the labels: every
slice is replaced, linearly, by what is put in its place. -/
noncomputable def expand (k : ℕ) : List (Slice P) → List (Slice L) → P k
  | [], u => Φ.wordValue k u
  | (i, κ) :: v, u =>
    (Φ.slotWords κ).sum fun w a => a • expand k v (u ++ w.map (Slice.shift i))

end Presentation

end PlanarAlgebraB
