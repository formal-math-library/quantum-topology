import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Graph.SectionCoefficients
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# The matrices of the loops of a chart

The classes of `y tⁱ e_c`, `-a ≤ i < a`, and of chosen `y tⁱ e_c`, `i ≥ a`, for the loop `y` of
a point of a chart are regular matrices; projecting those with `i ≥ 0` to the universal subspace
changes nothing at the points of loops.

## Main definitions

* `LanglandsSatake.sectionUpper`, `LanglandsSatake.sectionFrame`: the matrices `X` and `Y`.

## Main results

* `LanglandsSatake.eval_sectionUpper`, `LanglandsSatake.eval_sectionFrame`: their values.
* `LanglandsSatake.eval_sectionRow_zero`: the values at the centre.
* `LanglandsSatake.linearIndependent_classes`: the rows are independent.
* `LanglandsSatake.exists_upperBasis`: chosen multiples of columns.
* `LanglandsSatake.span_eq_upperImage`: a frame of the classes of `y tᵃ Λ₀`.
-/

noncomputable section

open Matrix LaurentSeries LanglandsStatement MvPolynomial

open AlgebraicGeometry (LoopGroup)

universe u

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  {b : ℕ} {d : ρ.AmbientDim b} (J : ∀ j, Fin (d j) → ρ.Slots j b)
  (G : ∀ j, Matrix.GeneralLinearGroup (ρ.Slots j b) k) (j : Fin ρ.count)
  {g : LoopGroup k H k} {N : ℕ} (hg : ρ.IsBounded N g) (hN : N ≤ b) (a : ℕ)

/-- The slots of non-negative degree. -/
abbrev UpperSlots : Type u := {q : ρ.Slots j a // a ≤ q.down.2.1}

/-- The classes of `y tⁱ e_c`, `-a ≤ i < a`. -/
def sectionUpper : Matrix (ρ.Slots j a) (ρ.Slots j b) (ChartRing ρ J) :=
  Matrix.of fun q => if a ≤ q.down.2.1 then
    chartProjection ρ J G j (sectionRow ρ J G j hg hN q.down.1 ((q.down.2.1 : ℤ) - a))
    else sectionRow ρ J G j hg hN q.down.1 ((q.down.2.1 : ℤ) - a)

/-- The classes of chosen multiples of the columns. -/
def sectionFrame {e : ℕ} (s : Fin e → Fin (ρ.size j) × ℤ) :
    Matrix (Fin e) (ρ.Slots j b) (ChartRing ρ J) :=
  Matrix.of fun i => chartProjection ρ J G j (sectionRow ρ J G j hg hN (s i).1 (s i).2)

variable {ρ J G j a}

/-- The class of `tⁱ e_c` lies among those of `tᵐ Λ₀` for `m ≤ i`. -/
theorem translateClass_mem_upperImage (y : LoopGroup k H k) {m : ℕ} (c : Fin (ρ.size j)) {i : ℤ}
    (hi : (m : ℤ) ≤ i) :
    translateClass ρ y j b (Pi.single c (HahnSeries.single i 1)) ∈ upperImage ρ y j m b := by
  refine Submodule.mem_map_of_mem fun r => ?_
  rcases eq_or_ne r c with rfl | hr
  · rw [Pi.single_eq_same]
    exact degreeGE_anti hi (single_mem_degreeGE _ _)
  · rw [Pi.single_eq_of_ne hr]
    exact zero_mem _

/-- A combination of the classes of `tⁱ e_c`. -/
theorem translateClass_windowVec {y : LoopGroup k H k} (c : ρ.Slots j a → k) :
    translateClass ρ y j b (windowVec a fun q => c ⟨q⟩) = ∑ q, c q • translateClass ρ y j b
      (Pi.single q.down.1 (HahnSeries.single ((q.down.2.1 : ℤ) - a) 1)) := by
  rw [windowVec_eq_sum, map_sum, ← Equiv.ulift.symm.sum_comp]
  exact Finset.sum_congr rfl fun q _ => map_smul _ _ _

/-- The classes of `tⁱ e_c`, `-a ≤ i < a`, and independent classes of `tᵃ Λ₀` are independent. -/
theorem linearIndependent_classes {y : LoopGroup k H k} (hy : ρ.IsBounded N y) (hab : a + N ≤ b)
    {κ : Type*} [Fintype κ] {v : κ → ρ.Slots j b → k} (hv : LinearIndependent k v)
    (hmem : ∀ i, v i ∈ upperImage ρ y j a b) :
    LinearIndependent k (Sum.elim (fun q : ρ.Slots j a => translateClass ρ y j b
      (Pi.single q.down.1 (HahnSeries.single ((q.down.2.1 : ℤ) - a) 1))) v) := by
  refine Fintype.linearIndependent_iff.2 fun c hc => ?_
  rw [Fintype.sum_sum_type] at hc
  simp only [Sum.elim_inl, Sum.elim_inr] at hc
  have h0 : (fun q => c (.inl ⟨q⟩)) = (0 : Fin (ρ.size j) × Fin (2 * a) → k) := by
    refine eq_zero_of_translateClass_mem_upperImage (ρ := ρ) (y := y) j hy hab ?_
    rw [translateClass_windowVec (fun q => c (.inl q)), eq_neg_of_add_eq_zero_left hc]
    exact neg_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (hmem i))
  have h1 : ∀ q, c (.inl q) = 0 := fun q => congrFun h0 q.down
  rw [Finset.sum_eq_zero fun q _ => by rw [h1, zero_smul], zero_add] at hc
  rintro (q | i)
  exacts [h1 q, Fintype.linearIndependent_iff.1 hv _ hc i]

/-- Chosen multiples of the columns give a basis of the classes of `tᵃ Λ₀`. -/
theorem exists_upperBasis {y : LoopGroup k H k} (hy : ρ.IsBounded N y) (hab : a + N ≤ b) :
    ∃ (e : ℕ) (s : Fin e → Fin (ρ.size j) × ℤ), (∀ i, (a : ℤ) ≤ (s i).2) ∧
      LinearIndependent k (fun i => translateClass ρ y j b
        (Pi.single (s i).1 (HahnSeries.single (s i).2 1))) ∧
      Submodule.span k (Set.range fun i => translateClass ρ y j b
        (Pi.single (s i).1 (HahnSeries.single (s i).2 1))) = upperImage ρ y j a b := by
  obtain ⟨κ, t, ht, hspan, hli⟩ := exists_linearIndependent' k
    fun q : {q : Fin (ρ.size j) × Fin (2 * (b + N)) // (a : ℤ) ≤ (q.2.1 : ℤ) - (b + N : ℕ)} =>
      translateClass ρ y j b
        (Pi.single q.1.1 (HahnSeries.single ((q.1.2.1 : ℤ) - (b + N : ℕ)) 1))
  have : Finite κ := Finite.of_injective t ht
  obtain ⟨e, ⟨σ⟩⟩ := Finite.exists_equiv_fin κ
  refine ⟨e, fun i => ((t (σ.symm i)).1.1, ((t (σ.symm i)).1.2.1 : ℤ) - (b + N : ℕ)),
    fun i => (t (σ.symm i)).2, hli.comp _ σ.symm.injective, ?_⟩
  rw [upperImage_eq_span (ρ := ρ) (y := y) j hy hab, ← hspan]
  congr 1
  exact σ.symm.surjective.range_comp
    (fun i : κ => translateClass ρ y j b (Pi.single (t i).1.1
      (HahnSeries.single (((t i).1.2.1 : ℤ) - (b + N : ℕ)) 1)))

variable (hJ : ∀ j, Function.Injective (J j))
  (hG : ∀ j w, w ∈ oppositeClasses ρ g b j ↔
    ∀ i, (w ᵥ* (↑(G j)⁻¹ : Matrix (ρ.Slots j b) (ρ.Slots j b) k)) (J j i) = 0)
  {x : Grassmannian.ProductVariables J → k} {y : LoopGroup k H k}

include hJ hG in
/-- At the point of a loop the projection fixes the classes of non-negative degree. -/
theorem eval_chartProjection_sectionRow (hy : ρ.IsBounded N y)
    (hx : ρ.window b y j = Submodule.span k
      (Set.range (ρ.pointMatrix J x j * (G j : Matrix (ρ.Slots j b) (ρ.Slots j b) k)).row))
    {c : Fin (ρ.size j)} {i : ℤ} (hi : 0 ≤ i)
    (hrow : eval x ∘ sectionRow ρ J G j hg hN c i =
      translateClass ρ y j b (Pi.single c (HahnSeries.single i 1))) :
    eval x ∘ chartProjection ρ J G j (sectionRow ρ J G j hg hN c i) =
      translateClass ρ y j b (Pi.single c (HahnSeries.single i 1)) := by
  rw [eval_chartProjection, hrow]
  refine (frameProjection_spec (hG j) (ρ.pointMatrix_submatrix hJ x j) _).2.2 ?_
  rw [← hx, window_eq_sup (ρ := ρ) (y := y) (a := 0) j hy (by omega)]
  exact Submodule.mem_sup_right (translateClass_mem_upperImage y c (by simpa using hi))

include hJ hG in
/-- The values of `X` at the point of a loop. -/
theorem eval_sectionUpper (hy : ρ.IsBounded N y)
    (hx : ρ.window b y j = Submodule.span k
      (Set.range (ρ.pointMatrix J x j * (G j : Matrix (ρ.Slots j b) (ρ.Slots j b) k)).row))
    (hrow : ∀ c i, eval x ∘ sectionRow ρ J G j hg hN c i =
      translateClass ρ y j b (Pi.single c (HahnSeries.single i 1))) (q : ρ.Slots j a) :
    eval x ∘ sectionUpper ρ J G j hg hN a q = translateClass ρ y j b
      (Pi.single q.down.1 (HahnSeries.single ((q.down.2.1 : ℤ) - a) 1)) := by
  by_cases hq : a ≤ q.down.2.1
  · refine (congrArg (fun v => eval x ∘ v) (if_pos hq)).trans ?_
    exact eval_chartProjection_sectionRow hg hN hJ hG hy hx (by omega) (hrow _ _)
  · refine (congrArg (fun v => eval x ∘ v) (if_neg hq)).trans ?_
    exact hrow _ _

include hJ hG in
/-- The values of `Y` at the point of a loop. -/
theorem eval_sectionFrame (hy : ρ.IsBounded N y)
    (hx : ρ.window b y j = Submodule.span k
      (Set.range (ρ.pointMatrix J x j * (G j : Matrix (ρ.Slots j b) (ρ.Slots j b) k)).row))
    (hrow : ∀ c i, eval x ∘ sectionRow ρ J G j hg hN c i =
      translateClass ρ y j b (Pi.single c (HahnSeries.single i 1))) {e : ℕ}
    (s : Fin e → Fin (ρ.size j) × ℤ) (i : Fin e) (hs : 0 ≤ (s i).2) :
    eval x ∘ sectionFrame ρ J G j hg hN s i = translateClass ρ y j b
      (Pi.single (s i).1 (HahnSeries.single (s i).2 1)) :=
  eval_chartProjection_sectionRow hg hN hJ hG hy hx hs (hrow _ _)

include hJ hG in
/-- At the centre the loop is the given one. -/
theorem eval_sectionRow_zero
    (h0 : ρ.window b g j = Submodule.span k
      (Set.range (ρ.pointMatrix J 0 j * (G j : Matrix (ρ.Slots j b) (ρ.Slots j b) k)).row))
    (c : Fin (ρ.size j)) (i : ℤ) :
    eval 0 ∘ sectionRow ρ J G j hg hN c i =
      translateClass ρ g j b (Pi.single c (HahnSeries.single i 1)) := funext fun q => by
  have hz : frameProjection (J j) (↑(G j)⁻¹ : Matrix (ρ.Slots j b) (ρ.Slots j b) k)
      (ρ.pointMatrix J 0 j * (G j : Matrix (ρ.Slots j b) (ρ.Slots j b) k))
      (windowClass ρ b j fun i => ρ.matrix g j i c) =
        windowClass ρ b j fun i => ρ.matrix g j i c := by
    refine (frameProjection_spec (hG j) (ρ.pointMatrix_submatrix hJ 0 j) _).2.2 ?_
    rw [← h0]
    refine (windowClass_mem_window_iff ρ j (fun j a c m hm => hg j a c m (by omega))
      fun r => degreeGE_anti (by omega) ((matrix_mem_degreeGE ρ hg j).1 r c)).2 fun r => ?_
    have e : (ρ.matrix g⁻¹ j *ᵥ fun i => ρ.matrix g j i c) r =
        (ρ.matrix g⁻¹ j * ρ.matrix g j) r c := rfl
    rw [e, (matrix_mul_inv ρ g j).2, Matrix.one_apply]
    split_ifs
    · simpa using LaurentSeries.algebraMap_mem_degreeGE (1 : k)
    · exact zero_mem _
  rw [translateClass_single, Function.comp_apply, sectionRow, columnCoefficient, map_sub, eval_C,
    map_sum, Finset.sum_eq_zero fun r _ => ?_, sub_zero]
  rw [map_mul, map_sub, eval_C, show eval 0 (chartProjection ρ J G j _ r) = _ from
    congrFun (eval_chartProjection ρ J G j 0 _) r,
    show (eval 0 ∘ (C : k →+* ChartRing ρ J) ∘ windowClass ρ b j fun i => ρ.matrix g j i c) = _
      from funext fun p => eval_C _, hz, sub_self, zero_mul]

/-- Independent rows in the classes of `tᵃ Λ₀` that with those of `0 ≤ i < a` span the window
span the classes of `tᵃ Λ₀`. -/
theorem span_eq_upperImage (hy : ρ.IsBounded N y) (hab : a + N ≤ b) {e : ℕ}
    {Yx : Matrix (Fin e) (ρ.Slots j b) k} (hY : ∀ i, Yx i ∈ upperImage ρ y j a b)
    {Xx : Matrix (ρ.Slots j a) (ρ.Slots j b) k}
    (hX : ∀ q, Xx q = translateClass ρ y j b
      (Pi.single q.down.1 (HahnSeries.single ((q.down.2.1 : ℤ) - a) 1)))
    (hspan : ρ.window b y j ≤ Submodule.span k
      (Set.range (Matrix.fromRows (Xx.submatrix (Subtype.val : UpperSlots ρ j a → _) id) Yx).row)) :
    upperImage ρ y j a b = Submodule.span k (Set.range Yx.row) := by
  have hle : Submodule.span k (Set.range Yx.row) ≤ upperImage ρ y j a b :=
    Submodule.span_le.2 fun v ⟨i, hi⟩ => hi ▸ hY i
  refine le_antisymm (fun u hu => ?_) hle
  have hu' : u ∈ ρ.window b y j := by
    rw [window_eq_sup (ρ := ρ) (y := y) j hy hab]
    exact Submodule.mem_sup_right hu
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (hspan hu')
  rw [Fintype.sum_sum_type] at hc
  have hYu : ∑ i, c (.inr i) • Yx i ∈ Submodule.span k (Set.range Yx.row) :=
    sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let cc : ρ.Slots j a → k := fun q => if h : a ≤ q.down.2.1 then c (.inl ⟨q, h⟩) else 0
  have hhigh : ∑ q : UpperSlots ρ j a, c (.inl q) • Xx q.1 =
      translateClass ρ y j b (windowVec a fun q => cc ⟨q⟩) := by
    rw [translateClass_windowVec cc]
    simp only [← hX]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter
        fun q : ρ.Slots j a => a ≤ q.down.2.1)) fun q _ hq => by
          rw [show cc q = 0 from dif_neg (by simpa using hq), zero_smul],
      Finset.sum_subtype (p := fun q : ρ.Slots j a => a ≤ q.down.2.1) _ (by simp)]
    exact Finset.sum_congr rfl fun q _ => by rw [show cc q.1 = c (.inl q) from dif_pos q.2]
  have hu2 : u = ∑ q : UpperSlots ρ j a, c (.inl q) • Xx q.1 + ∑ i, c (.inr i) • Yx i := hc.symm
  have h0 : translateClass ρ y j b (windowVec a fun q => cc ⟨q⟩) ∈ upperImage ρ y j a b := by
    rw [← hhigh, show ∑ q : UpperSlots ρ j a, c (.inl q) • Xx q.1 =
      u - ∑ i, c (.inr i) • Yx i by rw [hu2, add_sub_cancel_right]]
    exact sub_mem hu (hle hYu)
  rw [eq_zero_of_translateClass_mem_upperImage (ρ := ρ) (y := y) j hy hab h0, map_zero,
    map_zero] at hhigh
  rw [hu2, hhigh, zero_add]
  exact hYu

end SatakePackage.LanglandsSatake
