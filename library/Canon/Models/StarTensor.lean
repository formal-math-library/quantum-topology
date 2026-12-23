import Canon.Lemmas.Planar.MarkOrder
import Canon.Skein.Planar.Algebra
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Order.IntermediateValue

noncomputable section TensorModel

open Set Metric

namespace PlanarAlgebra.StarTensor

open PlanarAlgebra

/-- Re-indexing a product over the discs of a composite `T ∘ᵢ S`. -/
lemma prod_insert_aux {A : Type*} [CommMonoid A] {a b c : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hia : i ≤ a)
    (hc : c + 1 = a + b) (x : Fin c → A) (y : Fin a → A) (w : Fin b → A)
    (h1 : ∀ (j : Fin a) (r : Fin c), (j : ℕ) + 1 ≠ i →
      (r : ℕ) + 1 = (if (j : ℕ) + 1 < i then (j : ℕ) + 1 else j + b) → x r = y j)
    (h2 : ∀ (j : Fin b) (r : Fin c), (r : ℕ) + 1 = i + j → x r = w j)
    (h3 : ∀ j : Fin a, (j : ℕ) + 1 = i → y j = ∏ k, w k) : ∏ r, x r = ∏ j, y j := by
  classical
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, a = i' + 1 + m := ⟨a - (i' + 1), by omega⟩
  obtain rfl : c = i' + b + m := by omega
  let X : ℕ → A := fun r => if h : r < i' + b + m then x ⟨r, h⟩ else 1
  let Y : ℕ → A := fun r => if h : r < i' + 1 + m then y ⟨r, h⟩ else 1
  let W : ℕ → A := fun r => if h : r < b then w ⟨r, h⟩ else 1
  have ex : ∏ r, x r = ∏ r ∈ Finset.range (i' + b + m), X r := by
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun r _ => by simp only [X, dif_pos r.isLt]
  have ey : ∏ r, y r = ∏ r ∈ Finset.range (i' + 1 + m), Y r := by
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun r _ => by simp only [Y, dif_pos r.isLt]
  have ew : ∏ r, w r = ∏ r ∈ Finset.range b, W r := by
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun r _ => by simp only [W, dif_pos r.isLt]
  rw [ex, ey, Finset.prod_range_add, Finset.prod_range_add, Finset.prod_range_add,
    Finset.prod_range_add, Finset.prod_range_one]
  have e1 : ∏ r ∈ Finset.range i', X r = ∏ r ∈ Finset.range i', Y r := by
    refine Finset.prod_congr rfl fun r hr => ?_
    have hr := Finset.mem_range.1 hr
    simp only [X, Y, dif_pos (show r < i' + b + m by omega), dif_pos (show r < i' + 1 + m by omega)]
    exact h1 ⟨r, by omega⟩ ⟨r, by omega⟩ (by dsimp only; omega) (by dsimp only; split_ifs <;> omega)
  have e2 : ∏ k ∈ Finset.range b, X (i' + k) = Y (i' + 0) := by
    simp only [Y, add_zero, dif_pos (show i' < i' + 1 + m by omega)]
    rw [h3 ⟨i', by omega⟩ rfl, ew]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    simp only [X, W, dif_pos (show i' + k < i' + b + m by omega), dif_pos hk]
    exact h2 ⟨k, hk⟩ ⟨i' + k, by omega⟩ (by dsimp only; omega)
  have e3 : ∏ k ∈ Finset.range m, X (i' + b + k) = ∏ k ∈ Finset.range m, Y (i' + 1 + k) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    simp only [X, Y, dif_pos (show i' + b + k < i' + b + m by omega),
      dif_pos (show i' + 1 + k < i' + 1 + m by omega)]
    exact h1 ⟨i' + 1 + k, by omega⟩ ⟨i' + b + k, by omega⟩ (by dsimp only; omega)
      (by dsimp only; split_ifs <;> omega)
  rw [e1, e2, e3]

/-- Half the number of marks of a colour: `pos k ↦ k + 1`, `zero _ ↦ 0`. -/
def colNum : Colour → ℕ
  | .pos k => k + 1
  | .zero _ => 0

/-- The space of colour `c`: functions of the colours `Fin n` at the `2 c` marks. -/
abbrev TSpace (n : ℕ) (c : Colour) : Type := (Fin (2 * colNum c) → Fin n) → ℂ

/-- Auxiliary fact of the tensor model: `colNum_discColour`. -/
lemma colNum_discColour (T : PlanarTangle) (i : Fin (T.diagram.n + 1)) :
    colNum (T.discColour i) = T.diagram.colour i := by
  unfold PlanarTangle.discColour
  split <;> simp_all [colNum]

/-- The strings of `T`, as a subset of the plane. -/
abbrev supp (T : PlanarTangle) : Set ℂ := T.diagram.curves.support

/-- Auxiliary fact of the tensor model: `isCompact_support`. -/
lemma isCompact_support (C : CurveSystem) : IsCompact C.support :=
  isCompact_iUnion fun s => isCompact_Icc.image (C.smooth s).continuous

/-- Auxiliary fact of the tensor model: `curve_mem_support`. -/
lemma curve_mem_support (C : CurveSystem) (s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    C.curve s t ∈ C.support :=
  mem_iUnion.2 ⟨s, t, ht, rfl⟩

/-- Auxiliary fact of the tensor model: `endpoint_mem_support`. -/
lemma endpoint_mem_support (C : CurveSystem) (x : Fin C.m × Bool) :
    C.endpoint x ∈ C.support := by
  unfold CurveSystem.endpoint
  refine curve_mem_support C _ ?_
  cases x.2 <;> simp

/-- Auxiliary fact of the tensor model: `mark_mem_supp`. -/
lemma mark_mem_supp (T : PlanarTangle) {i : Fin (T.diagram.n + 1)} {p : ℂ}
    (hp : p ∈ T.diagram.marks i) : p ∈ supp T := by
  obtain ⟨x, -, rfl⟩ :=
    T.diagram.ends.2.2 (show p ∈ {p | ∃ i, p ∈ T.diagram.marks i} from ⟨i, hp⟩)
  exact endpoint_mem_support _ x

/-- The colourings of the strings of `T` by `{0, …, n-1}`: locally constant on the strings,
`0` off them. -/
def Col (n : ℕ) (T : PlanarTangle) : Set (ℂ → ℕ) :=
  {c | ContinuousOn c (supp T) ∧ (∀ z ∈ supp T, c z < n) ∧ ∀ z ∉ supp T, c z = 0}

/-- Auxiliary fact of the tensor model: `col_curve`. -/
lemma col_curve {n : ℕ} {T : PlanarTangle} {c : ℂ → ℕ} (hc : c ∈ Col n T) {z : ℂ} (s)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hz : T.diagram.curves.curve s t = z) :
    c z = c (T.diagram.curves.curve s 0) := by
  have hsub : T.diagram.curves.curve s '' Icc 0 1 ⊆ supp T := subset_iUnion (fun s =>
    T.diagram.curves.curve s '' Icc 0 1) s
  exact (isPreconnected_Icc.image _ (T.diagram.curves.smooth s).continuous.continuousOn).constant
    (hc.1.mono hsub) ⟨t, ht, hz⟩ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩

/-- The colourings of the strings of a tangle form a finite type. -/
scoped instance finite_col (n : ℕ) (T : PlanarTangle) : Finite (Col n T) := by
  refine Finite.of_injective (β := Fin T.diagram.curves.m ⊕ Fin T.diagram.curves.l → Fin n)
    (fun c s => ⟨c.1 (T.diagram.curves.curve s 0),
      c.2.2.1 _ (curve_mem_support _ s ⟨le_rfl, zero_le_one⟩)⟩) ?_
  intro c c' h
  apply Subtype.ext
  funext z
  by_cases hz : z ∈ supp T
  · obtain ⟨s, t, ht, hzt⟩ := mem_iUnion.1 hz
    rw [col_curve c.2 s ht hzt, col_curve c'.2 s ht hzt]
    exact congrArg Fin.val (congrFun h s)
  · rw [c.2.2.2 z hz, c'.2.2.2 z hz]

/-- The colourings of the strings of a tangle form a finite type. -/
noncomputable scoped instance (n : ℕ) (T : PlanarTangle) : Fintype (Col n T) := Fintype.ofFinite _

open Classical in
/-- The colours read at the marks of `∂Dᵢ` in order (`0` past the last mark). -/
def read (T : PlanarTangle) (c : ℂ → ℕ) (i : Fin (T.diagram.n + 1)) : ℕ → ℕ :=
  fun a => if a < 2 * T.diagram.colour i then c (markPt T i a) else 0

open Classical in
/-- The partition function: colourings reading `σ` on `∂D₀`, weighted by the labels. -/
def eval (n : ℕ) (T : PlanarTangle) (X : Fin T.diagram.n → (ℕ → ℕ) → ℂ) (σ : ℕ → ℕ) : ℂ :=
  ∑ c : Col n T, if read T c.1 0 = σ then ∏ i, X i (read T c.1 i.succ) else 0

/-- A vector of `TSpace n c` as a function of colour sequences (`0` off `{0, …, n-1}`). -/
def liftX {n : ℕ} {c : Colour} (x : TSpace n c) (τ : ℕ → ℕ) : ℂ :=
  if h : ∀ a : Fin (2 * colNum c), τ a < n then x (fun a => ⟨τ a, h a⟩) else 0

/-- `liftX · τ` as a linear map. -/
def liftL {n : ℕ} {c : Colour} (τ : ℕ → ℕ) : TSpace n c →ₗ[ℂ] ℂ :=
  if h : ∀ a : Fin (2 * colNum c), τ a < n then LinearMap.proj (fun a => ⟨τ a, h a⟩) else 0

/-- Auxiliary fact of the tensor model: `liftL_apply`. -/
lemma liftL_apply {n : ℕ} {c : Colour} (τ : ℕ → ℕ) (x : TSpace n c) :
    liftL τ x = liftX x τ := by
  unfold liftL liftX; split_ifs <;> rfl

/-- Extend a colouring of the marks of `∂D₀` by `0`. -/
def ext {n k : ℕ} (σ : Fin k → Fin n) : ℕ → ℕ := fun a => if h : a < k then σ ⟨a, h⟩ else 0

open Classical in
/-- The action of a tangle: `Z T x σ₀ = ∑_c [c reads σ₀ on ∂D₀] ∏ᵢ xᵢ (c read on ∂Dᵢ)`. -/
def ZT (n : ℕ) (T : PlanarTangle) : MultilinearMap ℂ
    (fun i : Fin T.diagram.n => TSpace n (T.discColour i.succ)) (TSpace n (T.discColour 0)) :=
  MultilinearMap.pi fun σ₀ => ∑ c : Col n T, (if read T c.1 0 = ext σ₀ then (1 : ℂ) else 0) •
    (MultilinearMap.mkPiAlgebra ℂ (Fin T.diagram.n) ℂ).compLinearMap
      fun i => liftL (read T c.1 i.succ)

/-- Auxiliary fact of the tensor model: `ZT_apply`. -/
lemma ZT_apply (n : ℕ) (T : PlanarTangle) (x) (σ₀) :
    ZT n T x σ₀ = eval n T (fun i => liftX (x i)) (ext σ₀) := by
  unfold ZT eval
  rw [MultilinearMap.pi_apply, sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> simp [liftL_apply]

/-- Auxiliary fact of the tensor model: `liftX_congr_aux`. -/
lemma liftX_congr_aux {n k k' : ℕ} (hk : k = k') {x : (Fin (2 * k) → Fin n) → ℂ}
    {y : (Fin (2 * k') → Fin n) → ℂ} (h : x ≍ y) :
    (fun τ : ℕ → ℕ => if h : ∀ a : Fin (2 * k), τ a < n then x (fun a => ⟨τ a, h a⟩) else 0) =
    fun τ => if h : ∀ a : Fin (2 * k'), τ a < n then y (fun a => ⟨τ a, h a⟩) else 0 := by
  subst hk; obtain rfl := eq_of_heq h; rfl

/-- Auxiliary fact of the tensor model: `liftX_congr`. -/
lemma liftX_congr {n : ℕ} {c c' : Colour} (hc : colNum c = colNum c') {x : TSpace n c}
    {y : TSpace n c'} (h : x ≍ y) : liftX x = liftX y :=
  liftX_congr_aux hc h

/-- Auxiliary fact of the tensor model: `heq_of_apply_aux`. -/
lemma heq_of_apply_aux {n k k' : ℕ} (hk : k = k') {f : (Fin (2 * k) → Fin n) → ℂ}
    {g : (Fin (2 * k') → Fin n) → ℂ} (h : ∀ σ : Fin (2 * k) → Fin n,
      f σ = g (fun a => σ (Fin.cast (by rw [hk]) a))) : f ≍ g := by
  subst hk; exact heq_of_eq (funext fun σ => h σ)

/-- Auxiliary fact of the tensor model: `ext_cast`. -/
lemma ext_cast {n k k' : ℕ} (hk : k = k') (σ : Fin k → Fin n) :
    ext (fun a : Fin k' => σ (Fin.cast hk.symm a)) = ext σ := by
  subst hk; rfl

/-- Two values of `Z` are `HEq` when the colours of `∂D₀` agree and the partition functions agree
on every colour sequence. -/
lemma ZT_heq {n : ℕ} {T S : PlanarTangle} (hc : T.diagram.colour 0 = S.diagram.colour 0)
    (x : ∀ i : Fin T.diagram.n, TSpace n (T.discColour i.succ))
    (y : ∀ i : Fin S.diagram.n, TSpace n (S.discColour i.succ))
    (h : ∀ σ, eval n T (fun i => liftX (x i)) σ = eval n S (fun i => liftX (y i)) σ) :
    ZT n T x ≍ ZT n S y := by
  have hk : colNum (T.discColour 0) = colNum (S.discColour 0) := by
    rw [colNum_discColour, colNum_discColour, hc]
  refine heq_of_apply_aux hk fun σ => ?_
  rw [ZT_apply, ZT_apply, h]
  exact congrArg _ (ext_cast (by rw [hk]) σ).symm

/-- Transport of colourings along a homeomorphism carrying the strings onto the strings. -/
def colMap (n : ℕ) {T S : PlanarTangle} (φ : ℂ ≃ₜ ℂ) (hs : φ '' supp T = supp S)
    (c : Col n T) : Col n S := by
  classical
  refine ⟨fun z => if z ∈ supp S then c.1 (φ.symm z) else 0, ?_, ?_, ?_⟩
  · have hmaps : MapsTo φ.symm (supp S) (supp T) := by
      intro z hz
      rw [← hs] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      simpa using hw
    exact (c.2.1.comp φ.symm.continuous.continuousOn hmaps).congr fun z hz => if_pos hz
  · intro z hz
    dsimp only
    rw [if_pos hz]
    rw [← hs] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    simpa using c.2.2.1 w hw
  · intro z hz; dsimp only; rw [if_neg hz]

/-- Auxiliary fact of the tensor model: `colMap_apply`. -/
lemma colMap_apply {n : ℕ} {T S : PlanarTangle} (φ : ℂ ≃ₜ ℂ) (hs : φ '' supp T = supp S)
    (c : Col n T) {z : ℂ} (hz : z ∈ supp T) : (colMap n φ hs c).1 (φ z) = c.1 z := by
  have : φ z ∈ supp S := hs ▸ mem_image_of_mem _ hz
  simp [colMap, this]

/-- Auxiliary fact of the tensor model: `colMap_symm`. -/
lemma colMap_symm {T S : PlanarTangle} (φ : ℂ ≃ₜ ℂ) (hs : φ '' supp T = supp S) :
    φ.symm '' supp S = supp T := by
  rw [← hs, ← image_comp]; simp

/-- Colourings of diffeomorphic string systems correspond. -/
def colEquiv (n : ℕ) {T S : PlanarTangle} (φ : ℂ ≃ₜ ℂ) (hs : φ '' supp T = supp S) :
    Col n T ≃ Col n S where
  toFun := colMap n φ hs
  invFun := colMap n φ.symm (colMap_symm φ hs)
  left_inv c := by
    apply Subtype.ext; funext z
    by_cases hz : z ∈ supp T
    · have := colMap_apply φ.symm (colMap_symm φ hs) (colMap n φ hs c)
        (show φ z ∈ supp S from hs ▸ mem_image_of_mem _ hz)
      rw [Homeomorph.symm_apply_apply] at this
      rw [this, colMap_apply φ hs c hz]
    · rw [c.2.2.2 z hz]; exact (colMap n φ.symm _ _).2.2.2 z hz
  right_inv c := by
    apply Subtype.ext; funext z
    by_cases hz : z ∈ supp S
    · have hz' : φ.symm z ∈ supp T := colMap_symm φ hs ▸ mem_image_of_mem _ hz
      have := colMap_apply φ hs (colMap n φ.symm (colMap_symm φ hs) c) hz'
      rw [Homeomorph.apply_symm_apply] at this
      rw [this]
      have := colMap_apply φ.symm (colMap_symm φ hs) c hz
      simpa using this
    · rw [c.2.2.2 z hz]; exact (colMap n φ hs _).2.2.2 z hz

/-- Reading the marks commutes with transport of colourings. -/
lemma read_transport {T S : PlanarTangle} {i : Fin (T.diagram.n + 1)}
    {j : Fin (S.diagram.n + 1)} {φ : ℂ ≃ₜ ℂ} (hφ : IsOrientedDiffeo φ)
    (hd : φ '' T.diagram.disc i = S.diagram.disc j)
    (hm : φ '' ↑(T.diagram.marks i) = ↑(S.diagram.marks j)) (hs : φ '' T.star i = S.star j)
    (c c' : ℂ → ℕ) (hcc : ∀ p ∈ T.diagram.marks i, c' (φ p) = c p) :
    read S c' j = read T c i := by
  funext a
  unfold read
  rw [← colour_eq_of_marks hm]
  split_ifs with ha
  · rw [← markPt_transport hφ hd hm hs ha, hcc _ (markPt_mem ha)]
  · rfl

/-- The partition function is invariant under renumbering. -/
lemma eval_renumber {n : ℕ} {T S : PlanarTangle}
    {σ' : Fin T.diagram.n ≃ Fin S.diagram.n} (h : T.IsRenumbering S σ')
    (X : Fin T.diagram.n → (ℕ → ℕ) → ℂ) (Y : Fin S.diagram.n → (ℕ → ℕ) → ℂ)
    (hXY : ∀ i, X i = Y (σ' i)) (σ : ℕ → ℕ) : eval n T X σ = eval n S Y σ := by
  obtain ⟨φ, hφ, -, hdisc, hsupp, -⟩ := h
  unfold eval
  refine Fintype.sum_equiv (colEquiv n φ hsupp) _ _ fun c => ?_
  have key : ∀ i j, (i = 0 ∧ j = 0 ∨ ∃ a, i = Fin.succ a ∧ j = (σ' a).succ) →
      read S (colEquiv n φ hsupp c).1 j = read T c.1 i := by
    intro i j hij
    obtain ⟨hd, -, hm, hs⟩ := hdisc i j hij
    exact read_transport hφ hd hm hs _ _ fun p hp =>
      colMap_apply φ hsupp c (mark_mem_supp T hp)
  rw [key 0 0 (.inl ⟨rfl, rfl⟩)]
  split_ifs
  · exact Fintype.prod_equiv σ' _ _ fun i => by rw [hXY, key _ _ (.inr ⟨i, rfl, rfl⟩)]
  · rfl

/-- Diffeomorphic tangles are renumberings of each other along `i ↦ i`. -/
lemma renumbering_of_equiv {T S : PlanarTangle} (h : T.Equiv S) :
    ∃ σ' : Fin T.diagram.n ≃ Fin S.diagram.n, (∀ a, (σ' a : ℕ) = a) ∧ T.IsRenumbering S σ' := by
  obtain ⟨φ, hφ, hb, hn, hd, hs, hbl⟩ := h
  refine ⟨finCongr hn, fun a => rfl, φ, hφ, hb, fun i j hij => hd i j ?_, hs, hbl⟩
  rcases hij with ⟨rfl, rfl⟩ | ⟨a, rfl, rfl⟩
  · rfl
  · simp

/-- Auxiliary fact of the tensor model: `colour_of_renumbering`. -/
lemma colour_of_renumbering {T S : PlanarTangle} {σ' : Fin T.diagram.n ≃ Fin S.diagram.n}
    (h : T.IsRenumbering S σ') (i j) (hij : i = 0 ∧ j = 0 ∨ ∃ a, i = Fin.succ a ∧ j = (σ' a).succ) :
    T.diagram.colour i = S.diagram.colour j := by
  obtain ⟨φ, -, -, hdisc, -⟩ := h
  exact (hdisc i j hij).2.1

/-- Renumbering law for `Z`. -/
lemma ZT_renumber (n : ℕ) (T S : PlanarTangle)
    (σ' : Fin T.diagram.n ≃ Fin S.diagram.n) (h : T.IsRenumbering S σ')
    (x : ∀ i : Fin T.diagram.n, TSpace n (T.discColour i.succ))
    (y : ∀ i : Fin S.diagram.n, TSpace n (S.discColour i.succ)) (hxy : ∀ i, x i ≍ y (σ' i)) :
    ZT n T x ≍ ZT n S y := by
  refine ZT_heq (colour_of_renumbering h 0 0 (.inl ⟨rfl, rfl⟩)) x y fun σ =>
    eval_renumber h _ _ (fun i => liftX_congr ?_ (hxy i)) σ
  rw [colNum_discColour, colNum_discColour]
  exact colour_of_renumbering h _ _ (.inr ⟨i, rfl, rfl⟩)

/-- Diffeomorphism law for `Z`. -/
lemma ZT_equiv (n : ℕ) (T S : PlanarTangle) (h : T.Equiv S)
    (x : ∀ i : Fin T.diagram.n, TSpace n (T.discColour i.succ))
    (y : ∀ i : Fin S.diagram.n, TSpace n (S.discColour i.succ))
    (hxy : ∀ (i : Fin T.diagram.n) (j : Fin S.diagram.n), (i : ℕ) = j → x i ≍ y j) :
    ZT n T x ≍ ZT n S y := by
  obtain ⟨σ', hσ, hr⟩ := renumbering_of_equiv h
  exact ZT_renumber n T S σ' hr x y fun i => hxy i (σ' i) (hσ i).symm

/-- Auxiliary fact of the tensor model: `norm_mark_zero`. -/
lemma norm_mark_zero (T : PlanarTangle) {p : ℂ} (hp : p ∈ T.diagram.marks 0) : ‖p‖ = 1 := by
  have := T.diagram.marks_sub 0 hp
  rw [T.diagram.chart_zero] at this
  simpa using this

/-- Auxiliary fact of the tensor model: `norm_mark_succ`. -/
lemma norm_mark_succ (T : PlanarTangle) (i : Fin T.diagram.n) {p : ℂ}
    (hp : p ∈ T.diagram.marks i.succ) : ‖p‖ < 1 := by
  have h1 := T.diagram.marks_sub i.succ hp
  have h2 : p ∈ ball (0 : ℂ) 1 :=
    T.diagram.inside i (image_mono sphere_subset_closedBall h1)
  simpa using h2

/-- Auxiliary fact of the tensor model: `col_endpoint`. -/
lemma col_endpoint {n : ℕ} {T : PlanarTangle} {c : ℂ → ℕ} (hc : c ∈ Col n T)
    (s : Fin T.diagram.curves.m) (b b' : Bool) :
    c (T.diagram.curves.endpoint (s, b)) = c (T.diagram.curves.endpoint (s, b')) := by
  obtain ⟨t, ht, e⟩ := endpoint_mem_arc T.diagram.curves s b
  obtain ⟨t', ht', e'⟩ := endpoint_mem_arc T.diagram.curves s b'
  rw [← e, ← e', col_curve hc _ ht rfl, col_curve hc _ ht' rfl]

section Identity

variable {n : ℕ} {E : PlanarTangle} (hE : E.IsIdentity)
include hE

/-- The identity law for the partition function. -/
lemma eval_identity (X : Fin E.diagram.n → (ℕ → ℕ) → ℂ) (σ : ℕ → ℕ)
    (hσ : ∀ a < 2 * E.diagram.colour 0, σ a < n) (hσ' : ∀ a, 2 * E.diagram.colour 0 ≤ a → σ a = 0)
    (i : Fin E.diagram.n) : eval n E X σ = X i σ := by
  classical
  obtain ⟨hn, hl, hcol, -, hj⟩ := hE
  have hn : E.diagram.n = 1 := hn
  have hsub : Subsingleton (Fin E.diagram.n) := by rw [hn]; infer_instance
  have h1 : (1 : Fin (E.diagram.n + 1)) = i.succ := by
    apply Fin.ext
    rw [Fin.val_succ, Subsingleton.elim i ⟨0, by omega⟩]
    simp [hn]
  rw [h1] at hj hcol
  set k := E.diagram.colour 0
  choose s b hs using hj
  have e0 : ∀ a (ha : a < 2 * k), markPt E 0 a = E.diagram.curves.endpoint (s a ha, b a ha) :=
    fun a ha => markPt_eq (hs a ha).1
  have e1 : ∀ a (ha : a < 2 * k),
      markPt E i.succ a = E.diagram.curves.endpoint (s a ha, !b a ha) :=
    fun a ha => markPt_eq (hs a ha).2
  let arc : Fin E.diagram.curves.m → Set ℂ := fun s => E.diagram.curves.curve (.inl s) '' Icc 0 1
  have hinj : ∀ a ha a' ha', s a ha = s a' ha' → a = a' := by
    intro a ha a' ha' h
    have f0 := e0 a ha
    have f0' := e0 a' ha'
    have f1 := e1 a ha
    rw [← h] at f0'
    cases hb : b a ha <;> cases hb' : b a' ha' <;> rw [hb] at f0 f1 <;> rw [hb'] at f0' <;>
      first
      | exact markPt_injOn ha ha' (f0.trans f0'.symm)
      | (have m1 := norm_mark_succ E i (f1 ▸ markPt_mem (T := E) (i := i.succ) (hcol ▸ ha))
         have m0 := norm_mark_zero E (f0' ▸ markPt_mem (T := E) (i := 0) ha')
         simp only [Bool.not_true, Bool.not_false] at m1
         linarith)
  have every : ∀ z ∈ supp E, ∃ a, ∃ ha : a < 2 * k, z ∈ arc (s a ha) := by
    intro z hz
    obtain ⟨r, t, ht, rfl⟩ := mem_iUnion.1 hz
    rcases r with s' | c'
    · obtain ⟨j, hj⟩ := E.diagram.ends.1 (mem_univ (s', false))
      have hend : ∀ a ha, E.diagram.curves.endpoint (s', false) =
          E.diagram.curves.endpoint (s a ha, b a ha) ∨ E.diagram.curves.endpoint (s', false) =
          E.diagram.curves.endpoint (s a ha, !b a ha) → s' = s a ha := by
        intro a ha h
        rcases h with h | h
        · exact congrArg Prod.fst (E.diagram.ends.2.1 (mem_univ _) (mem_univ _) h)
        · exact congrArg Prod.fst (E.diagram.ends.2.1 (mem_univ _) (mem_univ _) h)
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · obtain ⟨a, ha, he⟩ := exists_markPt hj
        exact ⟨a, ha, hend a ha (.inl (he.symm.trans (e0 a ha))) ▸ ⟨t, ht, rfl⟩⟩
      · rw [Subsingleton.elim j' i] at hj
        obtain ⟨a, ha, he⟩ := exists_markPt hj
        rw [hcol] at ha
        exact ⟨a, ha, hend a ha (.inr (he.symm.trans (e1 a ha))) ▸ ⟨t, ht, rfl⟩⟩
    · exact (Fin.cast hl c').elim0
  have same : ∀ c ∈ Col n E, ∀ a (ha : a < 2 * k), ∀ z ∈ arc (s a ha), c z = c (markPt E 0 a) := by
    intro c hc a ha z ⟨t, ht, hz⟩
    rw [col_curve hc _ ht hz, e0 a ha]
    obtain ⟨t', ht', e'⟩ := endpoint_mem_arc E.diagram.curves (s a ha) (b a ha)
    rw [← e', col_curve hc _ ht' rfl]
  have h10 : ∀ c ∈ Col n E, read E c i.succ = read E c 0 := by
    intro c hc
    funext a
    unfold read
    rw [hcol]
    split_ifs with ha
    · rw [e1 a ha, e0 a ha, col_endpoint hc]
    · rfl
  let c₀ : ℂ → ℕ := fun z => if h : ∃ a, ∃ ha : a < 2 * k, z ∈ arc (s a ha) then σ h.choose else 0
  have c₀_eq : ∀ a (ha : a < 2 * k), ∀ z ∈ arc (s a ha), c₀ z = σ a := by
    intro a ha z hz
    have h : ∃ a, ∃ ha : a < 2 * k, z ∈ arc (s a ha) := ⟨a, ha, hz⟩
    simp only [c₀, dif_pos h]
    obtain ⟨ha', hz'⟩ := h.choose_spec
    rw [hinj _ ha' a ha (Sum.inl_injective (curve_eq_of_mem _ hz' hz))]
  have hc₀ : c₀ ∈ Col n E := by
    refine ⟨?_, fun z hz => ?_, fun z hz => ?_⟩
    · refine LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _)
        (fun r => (isCompact_Icc.image (E.diagram.curves.smooth r).continuous).isClosed)
        fun r => ?_
      by_cases hr : ∃ a, ∃ ha : a < 2 * k, Sum.inl (s a ha) = r
      · obtain ⟨a, ha, rfl⟩ := hr
        exact continuousOn_const.congr fun z hz => c₀_eq a ha z hz
      · refine (continuousOn_const (c := 0)).congr fun z hz => ?_
        have : ¬∃ a, ∃ ha : a < 2 * k, z ∈ arc (s a ha) := fun ⟨a, ha, h⟩ =>
          hr ⟨a, ha, curve_eq_of_mem _ h hz⟩
        show c₀ z = 0
        simp only [c₀, dif_neg this]
    · obtain ⟨a, ha, h⟩ := every z hz
      rw [c₀_eq a ha z h]; exact hσ a ha
    · have : ¬∃ a, ∃ ha : a < 2 * k, z ∈ arc (s a ha) := fun ⟨a, ha, h⟩ =>
        hz (mem_iUnion.2 ⟨_, h⟩)
      simp only [c₀, dif_neg this]
  have hread : read E c₀ 0 = σ := by
    funext a
    unfold read
    split_ifs with ha
    · rw [e0 a ha]; exact c₀_eq a ha _ (endpoint_mem_arc _ _ _)
    · exact (hσ' a (not_lt.1 ha)).symm
  have huniq : ∀ c : Col n E, read E c.1 0 = σ → c = ⟨c₀, hc₀⟩ := by
    intro c hc
    apply Subtype.ext
    funext z
    by_cases hz : z ∈ supp E
    · obtain ⟨a, ha, h⟩ := every z hz
      show c.1 z = c₀ z
      rw [same c.1 c.2 a ha z h, c₀_eq a ha z h]
      have := congrFun hc a
      unfold read at this
      rwa [if_pos ha] at this
    · exact (c.2.2.2 z hz).trans (hc₀.2.2 z hz).symm
  unfold eval
  rw [Finset.sum_eq_single ⟨c₀, hc₀⟩ (fun c _ hne => if_neg fun h => hne (huniq c h))
    (fun h => absurd (Finset.mem_univ _) h), if_pos hread, Fintype.prod_subsingleton _ i,
    h10 c₀ hc₀, hread]

end Identity

/-- A one-string tangle without marks has `n` colourings. -/
lemma eval_loops_one {n : ℕ} {T : PlanarTangle} (hT : T.IsLoops 1)
    (X : Fin T.diagram.n → (ℕ → ℕ) → ℂ) (σ : ℕ → ℕ) (hσ : ∀ a, σ a = 0) :
    eval n T X σ = n := by
  classical
  obtain ⟨hn, hc, hm, hl⟩ := hT
  have hr : ∀ c : ℂ → ℕ, read T c 0 = σ := fun c => funext fun a => by
    simp [read, hc, hσ]
  unfold eval
  simp only [hr, if_true]
  have hX : ∀ c : Col n T, ∏ i, X i (read T c.1 i.succ) = 1 := fun c => by
    have : IsEmpty (Fin T.diagram.n) := by rw [hn]; infer_instance
    exact Finset.prod_of_isEmpty _
  simp only [hX, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  norm_cast
  let r : Fin T.diagram.curves.m ⊕ Fin T.diagram.curves.l := .inr ⟨0, by omega⟩
  have hsupp : ∀ z ∈ supp T, z ∈ T.diagram.curves.curve r '' Icc 0 1 := by
    intro z hz
    obtain ⟨r', hr'⟩ := mem_iUnion.1 hz
    have : r' = r := by
      rcases r' with s | c
      · exact absurd s.isLt (by omega)
      · exact congrArg Sum.inr (Fin.ext (by have := c.isLt; omega))
    rwa [this] at hr'
  let p₀ := T.diagram.curves.curve r 0
  have hp₀ : p₀ ∈ supp T := curve_mem_support _ r ⟨le_rfl, zero_le_one⟩
  have e : Col n T ≃ Fin n :=
    { toFun := fun c => ⟨c.1 p₀, c.2.2.1 p₀ hp₀⟩
      invFun := fun k => ⟨fun z => if z ∈ supp T then (k : ℕ) else 0,
        continuousOn_const.congr fun z hz => if_pos hz,
        fun z hz => by simp only [if_pos hz]; exact k.isLt, fun z hz => if_neg hz⟩
      left_inv := fun c => by
        apply Subtype.ext
        funext z
        by_cases hz : z ∈ supp T
        · obtain ⟨t, ht, hzt⟩ := hsupp z hz
          simp only [if_pos hz]
          rw [col_curve c.2 r ht hzt]
        · simp only [if_neg hz]; exact (c.2.2.2 z hz).symm
      right_inv := fun k => Fin.ext (by simp [hp₀]) }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- A tangle without strings has one colouring. -/
lemma eval_loops_zero {n : ℕ} {T : PlanarTangle} (hT : T.IsLoops 0)
    (X : Fin T.diagram.n → (ℕ → ℕ) → ℂ) (σ : ℕ → ℕ) (hσ : ∀ a, σ a = 0) :
    eval n T X σ = 1 := by
  classical
  obtain ⟨hn, hc, hm, hl⟩ := hT
  have hr : ∀ c : ℂ → ℕ, read T c 0 = σ := fun c => funext fun a => by
    simp [read, hc, hσ]
  unfold eval
  simp only [hr, if_true]
  have hX : ∀ c : Col n T, ∏ i, X i (read T c.1 i.succ) = 1 := fun c => by
    have : IsEmpty (Fin T.diagram.n) := by rw [hn]; infer_instance
    exact Finset.prod_of_isEmpty _
  simp only [hX, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hsupp : supp T = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨r', -⟩ := mem_iUnion.1 hz
    rcases r' with s | c
    · exact absurd s.isLt (by omega)
    · exact absurd c.isLt (by omega)
  have : Unique (Col n T) :=
    { default := ⟨fun _ => 0, by simp [hsupp], by simp [hsupp], fun _ _ => rfl⟩
      uniq := fun c => Subtype.ext (funext fun z => c.2.2.2 z (by simp [hsupp])) }
  rw [Fintype.card_unique, Nat.cast_one]

/-- Auxiliary fact of the tensor model: `isClosed_supp`. -/
lemma isClosed_supp (T : PlanarTangle) : IsClosed (supp T) :=
  (isCompact_support _).isClosed

/-- Auxiliary fact of the tensor model: `supp_sub_closedBall`. -/
lemma supp_sub_closedBall (S : PlanarTangle) : supp S ⊆ closedBall 0 1 := by
  intro z hz
  by_cases he : z ∈ range S.diagram.curves.endpoint
  · obtain ⟨x, rfl⟩ := he
    obtain ⟨j, hj⟩ := S.diagram.ends.1 (mem_univ x)
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · exact mem_closedBall_zero_iff.2 (norm_mark_zero S hj).le
    · exact mem_closedBall_zero_iff.2 (norm_mark_succ S j' hj).le
  · exact ball_subset_closedBall (S.diagram.interior ⟨hz, he⟩).1

/-- The strings of a tangle meet an internal disc only at the marks of that disc. -/
lemma supp_inter_disc (T : PlanarTangle) (t : Fin T.diagram.n) :
    supp T ∩ T.diagram.disc t.succ ⊆ ↑(T.diagram.marks t.succ) := by
  rintro z ⟨hz, hd⟩
  by_cases he : z ∈ range T.diagram.curves.endpoint
  · obtain ⟨x, rfl⟩ := he
    obtain ⟨j, hj⟩ := T.diagram.ends.1 (mem_univ x)
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · have h1 := norm_mark_zero T hj
      have h2 : _ ∈ ball (0 : ℂ) 1 := T.diagram.inside t hd
      rw [mem_ball_zero_iff] at h2
      linarith
    · by_cases hjj : j' = t
      · subst hjj; exact hj
      · have hm : T.diagram.curves.endpoint x ∈ T.diagram.disc j'.succ :=
          image_mono sphere_subset_closedBall (T.diagram.marks_sub _ hj)
        exact (Set.disjoint_left.1 (T.diagram.disjoint hjj) hm hd).elim
  · exact ((T.diagram.interior ⟨hz, he⟩).2 (mem_iUnion.2 ⟨t, hd⟩)).elim

/-- Pull a colouring back along a homeomorphism carrying the strings of `S` into those of `R`. -/
def pullCol (n : ℕ) {R S : PlanarTangle} (ψ : ℂ ≃ₜ ℂ) (h : ψ '' supp S ⊆ supp R)
    (c : Col n R) : Col n S := by
  classical
  refine ⟨fun z => if z ∈ supp S then c.1 (ψ z) else 0, ?_, ?_, ?_⟩
  · exact (c.2.1.comp ψ.continuous.continuousOn fun z hz => h (mem_image_of_mem _ hz)).congr
      fun z hz => if_pos hz
  · intro z hz; dsimp only; rw [if_pos hz]; exact c.2.2.1 _ (h (mem_image_of_mem _ hz))
  · intro z hz; dsimp only; rw [if_neg hz]

/-- The pulled-back colouring takes at a point of the strings of `S` the colour of its image. -/
lemma pullCol_apply {n : ℕ} {R S : PlanarTangle} (ψ : ℂ ≃ₜ ℂ) (h : ψ '' supp S ⊆ supp R)
    (c : Col n R) {z : ℂ} (hz : z ∈ supp S) : (pullCol n ψ h c).1 z = c.1 (ψ z) := by
  simp [pullCol, hz]

/-- Glue colourings of `T` and `S` agreeing where the strings of `T` and `ψ(S)` meet. -/
def glueCol (n : ℕ) {R T S : PlanarTangle} (ψ : ℂ ≃ₜ ℂ)
    (hsupp : supp R = supp T ∪ ψ '' supp S) (c₁ : Col n T) (c₂ : Col n S)
    (hcomp : ∀ z ∈ supp T, z ∈ ψ '' supp S → c₁.1 z = c₂.1 (ψ.symm z)) : Col n R := by
  classical
  have hB : ∀ z ∈ ψ '' supp S, ψ.symm z ∈ supp S := by
    rintro _ ⟨w, hw, rfl⟩; simpa using hw
  refine ⟨fun z => if z ∈ supp T then c₁.1 z else if z ∈ ψ '' supp S then c₂.1 (ψ.symm z)
    else 0, ?_, ?_, ?_⟩
  · rw [hsupp]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_supp T)
      ((isCompact_support _).image ψ.continuous).isClosed
    · exact c₁.2.1.congr fun z hz => if_pos hz
    · refine (c₂.2.1.comp ψ.symm.continuous.continuousOn hB).congr fun z hz => ?_
      simp only [Function.comp_apply]
      split_ifs with h
      · exact hcomp z h hz
      · rfl
  · intro z hz
    dsimp only
    rw [hsupp] at hz
    split_ifs with h h'
    · exact c₁.2.2.1 z h
    · exact c₂.2.2.1 _ (hB z h')
    · exact absurd hz (by simp [h, h'])
  · intro z hz
    dsimp only
    rw [hsupp] at hz
    rw [if_neg fun h => hz (.inl h), if_neg fun h => hz (.inr h)]

/-- The glued colouring agrees with the colouring of `T` on the strings of `T`. -/
lemma glueCol_A {n : ℕ} {R T S : PlanarTangle} (ψ : ℂ ≃ₜ ℂ)
    (hsupp : supp R = supp T ∪ ψ '' supp S) (c₁ : Col n T) (c₂ : Col n S) (hcomp)
    {z : ℂ} (hz : z ∈ supp T) : (glueCol n ψ hsupp c₁ c₂ hcomp).1 z = c₁.1 z := by
  simp [glueCol, hz]

/-- The glued colouring agrees with the colouring of `S`, read through `ψ`, on the image of the
strings of `S`. -/
lemma glueCol_B {n : ℕ} {R T S : PlanarTangle} (ψ : ℂ ≃ₜ ℂ)
    (hsupp : supp R = supp T ∪ ψ '' supp S) (c₁ : Col n T) (c₂ : Col n S) (hcomp)
    {z : ℂ} (hz : z ∈ ψ '' supp S) : (glueCol n ψ hsupp c₁ c₂ hcomp).1 z = c₂.1 (ψ.symm z) := by
  by_cases h : z ∈ supp T
  · rw [glueCol_A ψ hsupp c₁ c₂ hcomp h]; exact hcomp z h hz
  · simp [glueCol, h, hz]

/-- The outer disc of a tangle is the closed unit disc. -/
lemma disc_zero (S : PlanarTangle) : S.diagram.disc 0 = closedBall 0 1 := by
  simp [PlanarDiagram.disc, S.diagram.chart_zero]

/-- The gluing law for the partition function, for the representatives of a composite. -/
lemma eval_comp {n : ℕ} {T S R : PlanarTangle} {ψ : ℂ ≃ₜ ℂ}
    {t : Fin (T.diagram.n + 1)} {i : ℕ} (hψ : IsOrientedDiffeo ψ) (hti : (t : ℕ) = i)
    (ht0 : t ≠ 0) (hψD : ψ '' closedBall 0 1 = T.diagram.disc t)
    (hψm : ψ '' ↑(S.diagram.marks 0) = ↑(T.diagram.marks t)) (hψs : ψ '' S.star 0 = T.star t)
    (hn : R.diagram.n + 1 = T.diagram.n + S.diagram.n)
    (hTR : ∀ (j : Fin (T.diagram.n + 1)) (r : Fin (R.diagram.n + 1)), j ≠ t →
      (r : ℕ) = (if (j : ℕ) < i then (j : ℕ) else j + S.diagram.n - 1) →
      R.diagram.disc r = T.diagram.disc j ∧ R.diagram.colour r = T.diagram.colour j ∧
      R.diagram.marks r = T.diagram.marks j ∧ R.star r = T.star j)
    (hSR : ∀ (j : Fin (S.diagram.n + 1)) (r : Fin (R.diagram.n + 1)), j ≠ 0 →
      (r : ℕ) = i + j - 1 → R.diagram.disc r = ψ '' S.diagram.disc j ∧
      R.diagram.colour r = S.diagram.colour j ∧
      ↑(R.diagram.marks r) = ψ '' ↑(S.diagram.marks j) ∧ R.star r = ψ '' S.star j)
    (hsupp : supp R = supp T ∪ ψ '' supp S)
    (XR : Fin R.diagram.n → (ℕ → ℕ) → ℂ) (XT : Fin T.diagram.n → (ℕ → ℕ) → ℂ)
    (XS : Fin S.diagram.n → (ℕ → ℕ) → ℂ)
    (h1 : ∀ (j : Fin T.diagram.n) (r : Fin R.diagram.n), (j : ℕ) + 1 ≠ i →
      (r : ℕ) + 1 = (if (j : ℕ) + 1 < i then (j : ℕ) + 1 else j + S.diagram.n) → XR r = XT j)
    (h2 : ∀ (j : Fin S.diagram.n) (r : Fin R.diagram.n), (r : ℕ) + 1 = i + j → XR r = XS j)
    (h3 : ∀ j : Fin T.diagram.n, (j : ℕ) + 1 = i → ∀ τ : ℕ → ℕ,
      (∀ a, 2 * S.diagram.colour 0 ≤ a → τ a = 0) → (∀ a < 2 * S.diagram.colour 0, τ a < n) →
      XT j τ = eval n S XS τ)
    (σ : ℕ → ℕ) : eval n R XR σ = eval n T XT σ := by
  classical
  obtain ⟨t', rfl⟩ := (Fin.eq_zero_or_eq_succ t).resolve_left ht0
  have hi : i = (t' : ℕ) + 1 := by rw [← hti, Fin.val_succ]
  subst hi
  have hkS : S.diagram.colour 0 = T.diagram.colour t'.succ := colour_eq_of_marks hψm
  have hA : (Homeomorph.refl ℂ) '' supp T ⊆ supp R := by
    rintro _ ⟨w, hw, rfl⟩; rw [hsupp]; exact .inl hw
  have hB : ψ '' supp S ⊆ supp R := hsupp ▸ subset_union_right
  have hAB : ∀ z ∈ supp T, z ∈ ψ '' supp S → z ∈ T.diagram.marks t'.succ := by
    intro z hz hz'
    refine supp_inter_disc T t' ⟨hz, ?_⟩
    rw [← hψD]; exact image_mono (supp_sub_closedBall S) hz'
  have htr : ∀ a < 2 * S.diagram.colour 0, ψ (markPt S 0 a) = markPt T t'.succ a :=
    fun a ha => markPt_transport hψ (by rw [disc_zero, hψD]) hψm hψs ha
  have hcompat : ∀ (c₁ : Col n T) (c₂ : Col n S), read S c₂.1 0 = read T c₁.1 t'.succ →
      ∀ z ∈ supp T, z ∈ ψ '' supp S → c₁.1 z = c₂.1 (ψ.symm z) := by
    intro c₁ c₂ h z hz hz'
    obtain ⟨a, ha, rfl⟩ := exists_markPt (hAB z hz hz')
    have ha' : a < 2 * S.diagram.colour 0 := hkS ▸ ha
    have := congrFun h a
    unfold read at this
    rw [if_pos ha', if_pos ha] at this
    rw [← htr a ha', Homeomorph.symm_apply_apply, htr a ha']
    exact this.symm
  let split : Col n R → Col n T × Col n S := fun c =>
    (pullCol n (Homeomorph.refl ℂ) hA c, pullCol n ψ hB c)
  let P : Col n T × Col n S → Prop := fun p => read S p.2.1 0 = read T p.1.1 t'.succ
  have hread0 : ∀ c : Col n R, read R c.1 0 = read T (split c).1.1 0 := by
    intro c
    obtain ⟨hd, -, hm, hs⟩ := hTR 0 0 (Fin.succ_ne_zero t').symm (by simp)
    exact read_transport isOrientedDiffeo_refl (by simp [hd]) (by simp [hm]) (by simp [hs])
      _ _ fun p hp => (pullCol_apply _ hA c (mark_mem_supp T hp)).symm
  have hreadT : ∀ (c : Col n R) (j : Fin T.diagram.n) (r : Fin R.diagram.n),
      (j : ℕ) + 1 ≠ t' + 1 →
      (r : ℕ) + 1 = (if (j : ℕ) + 1 < t' + 1 then (j : ℕ) + 1 else j + S.diagram.n) →
      read R c.1 r.succ = read T (split c).1.1 j.succ := by
    intro c j r hj hr
    obtain ⟨hd, -, hm, hs⟩ := hTR j.succ r.succ (fun h => hj (by
      rw [← Fin.val_succ, h, Fin.val_succ])) (by
        simp only [Fin.val_succ] at hr ⊢
        split_ifs at hr ⊢ <;> omega)
    exact read_transport isOrientedDiffeo_refl (by simp [hd]) (by simp [hm]) (by simp [hs])
      _ _ fun p hp => (pullCol_apply _ hA c (mark_mem_supp T hp)).symm
  have hreadS : ∀ (c : Col n R) (k : Fin S.diagram.n) (r : Fin R.diagram.n),
      (r : ℕ) + 1 = t' + 1 + k → read R c.1 r.succ = read S (split c).2.1 k.succ := by
    intro c k r hr
    obtain ⟨hd, -, hm, hs⟩ := hSR k.succ r.succ (Fin.succ_ne_zero k) (by
      simp only [Fin.val_succ]; omega)
    exact read_transport hψ hd.symm hm.symm hs.symm _ _ fun p hp =>
      (pullCol_apply _ hB c (mark_mem_supp S hp)).symm
  let G : Col n T → Col n S → ℂ := fun c₁ c₂ => ∏ j : Fin T.diagram.n,
    if (j : ℕ) + 1 = t' + 1 then ∏ k, XS k (read S c₂.1 k.succ) else XT j (read T c₁.1 j.succ)
  have hprod : ∀ c : Col n R,
      ∏ r, XR r (read R c.1 r.succ) = G (split c).1 (split c).2 := by
    intro c
    refine prod_insert_aux (t' + 1) (by omega) (by have := t'.isLt; omega) hn _ _
      (fun k => XS k (read S (split c).2.1 k.succ)) (fun j r hj hr => ?_) (fun k r hr => ?_)
      (fun j hj => if_pos hj)
    · simp only [if_neg hj]; rw [h1 j r hj hr, hreadT c j r hj hr]
    · rw [h2 k r hr, hreadS c k r hr]
  have hL : eval n R XR σ = ∑ p ∈ Finset.univ.filter P,
      if read T p.1.1 0 = σ then G p.1 p.2 else 0 := by
    unfold eval
    refine Finset.sum_bij' (fun c _ => split c)
      (fun p hp => glueCol n ψ hsupp p.1 p.2 (hcompat p.1 p.2 (Finset.mem_filter.1 hp).2))
      (fun c _ => ?_) (fun _ _ => Finset.mem_univ _) (fun c _ => ?_) (fun p hp => ?_)
      (fun c _ => by rw [hread0 c, hprod c])
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      funext a
      unfold read
      rw [← hkS]
      split_ifs with ha
      · rw [pullCol_apply _ hB c (mark_mem_supp S (markPt_mem ha)), htr a ha]
        have hm := markPt_mem (T := T) (i := t'.succ) (a := a) (hkS ▸ ha)
        rw [pullCol_apply _ hA c (mark_mem_supp T hm)]
        rfl
      · rfl
    · apply Subtype.ext
      funext z
      by_cases hz : z ∈ supp T
      · rw [glueCol_A ψ hsupp _ _ _ hz, pullCol_apply _ hA c hz]; rfl
      · by_cases hz' : z ∈ ψ '' supp S
        · have hs : ψ.symm z ∈ supp S := by
            obtain ⟨w, hw, rfl⟩ := hz'; simpa using hw
          rw [glueCol_B ψ hsupp _ _ _ hz', pullCol_apply _ hB c hs,
            Homeomorph.apply_symm_apply]
        · have hR : z ∉ supp R := by rw [hsupp]; exact fun h => h.elim hz hz'
          rw [(glueCol n ψ hsupp _ _ _).2.2.2 z hR, c.2.2.2 z hR]
    · have hPp := (Finset.mem_filter.1 hp).2
      refine Prod.ext (Subtype.ext (funext fun z => ?_)) (Subtype.ext (funext fun z => ?_))
      · by_cases hz : z ∈ supp T
        · show (pullCol n _ hA _).1 z = p.1.1 z
          rw [pullCol_apply _ hA _ hz]
          exact glueCol_A ψ hsupp _ _ _ hz
        · exact ((pullCol n _ hA _).2.2.2 z hz).trans (p.1.2.2.2 z hz).symm
      · by_cases hz : z ∈ supp S
        · show (pullCol n _ hB _).1 z = p.2.1 z
          rw [pullCol_apply _ hB _ hz, glueCol_B ψ hsupp _ _ _ (mem_image_of_mem _ hz),
            Homeomorph.symm_apply_apply]
        · exact ((pullCol n _ hB _).2.2.2 z hz).trans (p.2.2.2.2 z hz).symm
  have hR1 : ∀ c₁ : Col n T, ∏ j, XT j (read T c₁.1 j.succ) =
      ∑ c₂ : Col n S, if P (c₁, c₂) then G c₁ c₂ else 0 := by
    intro c₁
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t')]
    rw [h3 t' rfl _ (fun a ha => by unfold read; rw [if_neg (by omega)])
      (fun a ha => by
        unfold read; rw [if_pos (by omega)]
        exact c₁.2.2.1 _ (mark_mem_supp T (markPt_mem (by omega))))]
    unfold eval
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c₂ _ => ?_
    simp only [P]
    split_ifs with h
    · simp only [G]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t'), if_pos rfl]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [if_neg]
      intro h'
      exact (Finset.mem_erase.1 hj).1 (Fin.ext (by omega))
    · exact zero_mul _
  have hR : eval n T XT σ = ∑ p ∈ Finset.univ.filter P,
      if read T p.1.1 0 = σ then G p.1 p.2 else 0 := by
    rw [Finset.sum_filter]
    unfold eval
    rw [← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    split_ifs with h
    · rw [hR1]
    · simp
  rw [hL, hR]

/-- Auxiliary fact of the tensor model: `symm_val`. -/
lemma symm_val {a b : ℕ} {e : Fin a ≃ Fin b} (he : ∀ x, (e x : ℕ) = x) (y : Fin b) :
    (e.symm y : ℕ) = y := by
  rw [← he, Equiv.apply_symm_apply]

/-- Auxiliary fact of the tensor model: `liftX_ZT`. -/
lemma liftX_ZT {n : ℕ} {S : PlanarTangle}
    (w : ∀ j : Fin S.diagram.n, TSpace n (S.discColour j.succ)) (τ : ℕ → ℕ)
    (h0 : ∀ a, 2 * S.diagram.colour 0 ≤ a → τ a = 0)
    (hn : ∀ a < 2 * S.diagram.colour 0, τ a < n) :
    liftX (ZT n S w) τ = eval n S (fun j => liftX (w j)) τ := by
  have hk := colNum_discColour S 0
  have hb : ∀ a : Fin (2 * colNum (S.discColour 0)), τ a < n := fun a =>
    hn a (by have := a.isLt; omega)
  rw [liftX, dif_pos hb, ZT_apply]
  congr 1
  funext a
  unfold ext
  split_ifs with h
  · rfl
  · exact (h0 a (by rw [hk] at h; omega)).symm

/-- The composition law for `Z`. -/
lemma ZT_comp (n : ℕ) (T S R : PlanarTangle) (i : ℕ) (hc : T.IsComposite i S R)
    (x : ∀ r : Fin R.diagram.n, TSpace n (R.discColour r.succ))
    (y : ∀ j : Fin T.diagram.n, TSpace n (T.discColour j.succ))
    (w : ∀ j : Fin S.diagram.n, TSpace n (S.discColour j.succ))
    (h1 : ∀ (j : Fin T.diagram.n) (r : Fin R.diagram.n), (j : ℕ) + 1 ≠ i →
      (r : ℕ) + 1 = (if (j : ℕ) + 1 < i then (j : ℕ) + 1 else j + S.diagram.n) → x r ≍ y j)
    (h2 : ∀ (j : Fin S.diagram.n) (r : Fin R.diagram.n), (r : ℕ) + 1 = i + j → x r ≍ w j)
    (h3 : ∀ j : Fin T.diagram.n, (j : ℕ) + 1 = i → y j ≍ ZT n S w) : ZT n R x ≍ ZT n T y := by
  obtain ⟨T', S', ψ, t, hTT, hSS, hψ, hti, ht0, hψD, hψm, hψs, hn, hTR, hSR, hsupp, -, -⟩ := hc
  obtain ⟨σT, hσT, hrT⟩ := renumbering_of_equiv hTT
  obtain ⟨σS, hσS, hrS⟩ := renumbering_of_equiv hSS
  have hSn : S.diagram.n = S'.diagram.n := by simpa using Fintype.card_congr σS
  have hi0 : 0 < i := by
    rw [← hti]; exact Nat.pos_of_ne_zero fun h => ht0 (Fin.ext h)
  have cT : ∀ a : Fin T.diagram.n, T.diagram.colour a.succ = T'.diagram.colour (σT a).succ :=
    fun a => colour_of_renumbering hrT _ _ (.inr ⟨a, rfl, rfl⟩)
  have cS : ∀ a : Fin S.diagram.n, S.diagram.colour a.succ = S'.diagram.colour (σS a).succ :=
    fun a => colour_of_renumbering hrS _ _ (.inr ⟨a, rfl, rfl⟩)
  have cT0 := colour_of_renumbering hrT 0 0 (.inl ⟨rfl, rfl⟩)
  have cS0 := colour_of_renumbering hrS 0 0 (.inl ⟨rfl, rfl⟩)
  have hR0 := hTR 0 0 (Ne.symm ht0) (by simp [hi0])
  refine ZT_heq (hR0.2.1.trans cT0.symm) x y fun σ => ?_
  rw [eval_renumber hrT (fun j => liftX (y j)) (fun j => liftX (y (σT.symm j)))
    (fun a => by rw [Equiv.symm_apply_apply]) σ]
  refine eval_comp hψ hti ht0 hψD hψm hψs hn hTR hSR hsupp _ _
    (fun k => liftX (w (σS.symm k))) (fun j r hj hr => ?_) (fun k r hr => ?_)
    (fun j hj τ h0 hb => ?_) σ
  · have hr' : (r : ℕ) + 1 = (if ((σT.symm j : Fin _) : ℕ) + 1 < i then
        ((σT.symm j : Fin _) : ℕ) + 1 else (σT.symm j : Fin _) + S.diagram.n) := by
      rw [symm_val hσT, hSn]; exact hr
    refine liftX_congr ?_ (h1 (σT.symm j) r (by rw [symm_val hσT]; exact hj) hr')
    rw [colNum_discColour, colNum_discColour, cT, Equiv.apply_symm_apply]
    refine (hTR j.succ r.succ (fun h => hj (by rw [← hti, ← h, Fin.val_succ])) ?_).2.1
    simp only [Fin.val_succ] at hr ⊢
    split_ifs at hr ⊢ <;> omega
  · refine liftX_congr ?_ (h2 (σS.symm k) r (by rw [symm_val hσS]; exact hr))
    rw [colNum_discColour, colNum_discColour, cS, Equiv.apply_symm_apply]
    exact (hSR k.succ r.succ (Fin.succ_ne_zero k) (by simp only [Fin.val_succ]; omega)).2.1
  · have hj' : j.succ = t := Fin.ext (by rw [Fin.val_succ, hj, hti])
    have hcol : T.diagram.colour (σT.symm j).succ = S.diagram.colour 0 := by
      rw [cT, Equiv.apply_symm_apply, hj', ← colour_eq_of_marks hψm, cS0]
    rw [liftX_congr (by rw [colNum_discColour, colNum_discColour, hcol])
      (h3 (σT.symm j) (by rw [symm_val hσT]; exact hj)),
      liftX_ZT w τ (by rw [cS0]; exact h0) (by rw [cS0]; exact hb)]
    exact eval_renumber hrS _ _ (fun a => by rw [Equiv.symm_apply_apply]) τ

/-- The identity law for `Z`. -/
lemma ZT_id (n : ℕ) (E : PlanarTangle) (hE : E.IsIdentity)
    (x : ∀ i : Fin E.diagram.n, TSpace n (E.discColour i.succ)) (i : Fin E.diagram.n) :
    ZT n E x ≍ x i := by
  have hn : E.diagram.n = 1 := hE.1
  have : Subsingleton (Fin E.diagram.n) := by rw [hn]; infer_instance
  have h1 : (1 : Fin (E.diagram.n + 1)) = i.succ := by
    apply Fin.ext
    rw [Fin.val_succ, Subsingleton.elim i ⟨0, by omega⟩]
    simp [hn]
  have hcol : E.diagram.colour i.succ = E.diagram.colour 0 := h1 ▸ hE.2.2.1
  have hk : colNum (E.discColour 0) = colNum (E.discColour i.succ) := by
    rw [colNum_discColour, colNum_discColour, hcol]
  have hk0 := colNum_discColour E 0
  refine heq_of_apply_aux hk fun σ => ?_
  rw [ZT_apply, eval_identity hE _ _ (fun a ha => ?_) (fun a ha => ?_) i]
  · have hb : ∀ a : Fin (2 * colNum (E.discColour i.succ)), ext σ a < n := fun a => by
      have : (a : ℕ) < 2 * colNum (E.discColour 0) := by have := a.isLt; omega
      simp only [ext, dif_pos this]
      exact Fin.isLt _
    rw [liftX, dif_pos hb]
    congr 1
    funext a
    apply Fin.ext
    have : (a : ℕ) < 2 * colNum (E.discColour 0) := by have := a.isLt; omega
    simp only [ext, dif_pos this]
    rfl
  · have ha' : a < 2 * colNum (E.discColour 0) := by rw [hk0]; exact ha
    simp only [ext, dif_pos ha']
    exact Fin.isLt _
  · have ha' : ¬a < 2 * colNum (E.discColour 0) := by rw [hk0]; omega
    simp only [ext, dif_neg ha']

/-- The tensor planar algebra on `n` colours (Jones): `P_k` the functions of the colours
`Fin n` at the `2k` marks, `Z(T)` the sum over the colourings of the strings of `T`. -/
def tensorPA (n : ℕ) : PlanarAlgebra ℂ (TSpace n) where
  Z := ZT n
  Z_equiv := ZT_equiv n
  Z_renumber := ZT_renumber n
  Z_comp := ZT_comp n
  Z_id := ZT_id n

/-- The loop value of the tensor planar algebra is `n`, for both shadings. -/
theorem tensorPA_isLoopValue (n : ℕ) (b : Bool) :
    (tensorPA n).IsLoopValue b n := by
  intro T E hT hE _ _ x y
  have hT0 : colNum (T.discColour 0) = 0 := by rw [colNum_discColour, hT.2.1]
  have hE0 : colNum (E.discColour 0) = 0 := by rw [colNum_discColour, hE.2.1]
  refine heq_of_apply_aux (hT0.trans hE0.symm) fun σ => ?_
  show ZT n T x σ = (n : ℂ) * ZT n E y _
  rw [ZT_apply, ZT_apply, eval_loops_one hT _ _ fun a => ?_, eval_loops_zero hE _ _ fun a => ?_,
    mul_one]
  · unfold ext; exact dif_neg (by omega)
  · unfold ext; exact dif_neg (by omega)

end PlanarAlgebra.StarTensor

end TensorModel

noncomputable section ReflectModel

open Set Metric

namespace PlanarAlgebra.StarTensor

open PlanarAlgebra Complex

/-- Complex conjugation as a homeomorphism of the plane. -/
def conjH : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph

/-- Auxiliary fact of the tensor model: `conjH_coe`. -/
lemma conjH_coe : ⇑conjH = starRingEnd ℂ := funext fun _ => rfl

/-- `a ↦ m - 1 - a` below `m`, the identity from `m` on. -/
def revN (m a : ℕ) : ℕ := if a < m then m - 1 - a else a

/-- Auxiliary fact of the tensor model: `revN_revN`. -/
lemma revN_revN (m a : ℕ) : revN m (revN m a) = a := by
  unfold revN; split_ifs <;> omega

/-- Auxiliary fact of the tensor model: `toIcoMod_arg_conj`. -/
lemma toIcoMod_arg_conj {z : ℂ} (hz : arg z ≠ 0) :
    toIcoMod Real.two_pi_pos 0 (arg ((starRingEnd ℂ) z)) =
      2 * Real.pi - toIcoMod Real.two_pi_pos 0 (arg z) := by
  have hπ := Real.pi_pos
  have h1 := neg_pi_lt_arg z
  have h2 := arg_le_pi z
  rw [arg_conj]
  split_ifs with hp
  · rw [hp, (toIcoMod_eq_self _).2 ⟨hπ.le, by linarith⟩]; ring
  · rcases lt_or_gt_of_ne hz with h | h
    · have e1 : toIcoMod Real.two_pi_pos 0 (-arg z) = -arg z :=
        (toIcoMod_eq_self _).2 ⟨by linarith, by linarith⟩
      have e2 : toIcoMod Real.two_pi_pos 0 (arg z) = arg z + 2 * Real.pi :=
        (toIcoMod_eq_iff _).2 ⟨⟨by linarith, by linarith⟩, -1, by rw [neg_smul, one_smul]; ring⟩
      rw [e1, e2]; ring
    · have e1 : toIcoMod Real.two_pi_pos 0 (-arg z) = -arg z + 2 * Real.pi :=
        (toIcoMod_eq_iff _).2 ⟨⟨by linarith, by linarith⟩, -1, by rw [neg_smul, one_smul]; ring⟩
      have e2 : toIcoMod Real.two_pi_pos 0 (arg z) = arg z :=
        (toIcoMod_eq_self _).2 ⟨h.le, by linarith⟩
      rw [e1, e2]; ring

/-- Auxiliary fact of the tensor model: `arg_ne_zero_of`. -/
lemma arg_ne_zero_of {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : v ≠ u) : arg (u / v) ≠ 0 := by
  intro h
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have hn : ‖u / v‖ = 1 := by rw [norm_div, hu, hv, div_one]
  have e := norm_mul_exp_arg_mul_I (u / v)
  rw [h, hn] at e
  simp only [ofReal_one, ofReal_zero, zero_mul, exp_zero, mul_one] at e
  exact hne ((div_eq_one_iff_eq hv0).1 e.symm).symm

/-- The orientation-preserving chart transition of a mirror pair of discs:
`z ↦ (chart j)⁻¹ (conj (chart i (conj z)))`. -/
def mirrorTrans (T S : PlanarTangle) (i : Fin (T.diagram.n + 1)) (j : Fin (S.diagram.n + 1)) :
    ℂ ≃ₜ ℂ :=
  conjH.trans (chartTrans T S i j conjH)

variable {T S : PlanarTangle} {i : Fin (T.diagram.n + 1)} {j : Fin (S.diagram.n + 1)}

/-- Auxiliary fact of the tensor model: `mirrorTrans_apply`. -/
lemma mirrorTrans_apply (z : ℂ) : mirrorTrans T S i j z =
    (S.diagram.chart j).symm (starRingEnd ℂ (T.diagram.chart i (starRingEnd ℂ z))) := rfl

/-- Auxiliary fact of the tensor model: `mirrorTrans_image`. -/
lemma mirrorTrans_image (hd : starRingEnd ℂ '' T.diagram.disc i = S.diagram.disc j) :
    mirrorTrans T S i j '' closedBall 0 1 = closedBall 0 1 := by
  have e : (mirrorTrans T S i j : ℂ → ℂ) = chartTrans T S i j conjH ∘ conjH := rfl
  have hc : conjH '' closedBall (0 : ℂ) 1 = closedBall 0 1 := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩; simpa [conjH_coe, mem_closedBall_zero_iff] using hw
    · intro hz
      exact ⟨starRingEnd ℂ z, by simpa [mem_closedBall_zero_iff] using hz, by simp [conjH_coe]⟩
  rw [e, image_comp, hc]
  exact chartTrans_image (by rw [conjH_coe]; exact hd)

/-- Auxiliary fact of the tensor model: `mirrorTrans_differentiableAt`. -/
lemma mirrorTrans_differentiableAt (z : ℂ) : DifferentiableAt ℝ (mirrorTrans T S i j) z := by
  have hc : ∀ z, DifferentiableAt ℝ (conjH : ℂ → ℂ) z := fun z =>
    Complex.conjCLE.differentiableAt
  exact (diffeo_differentiableAt_symm (S.diagram.chart_diffeo j) _).comp z
    ((hc _).comp z ((diffeo_differentiableAt (T.diagram.chart_diffeo i) _).comp z (hc z)))

/-- Auxiliary fact of the tensor model: `mirrorTrans_det_pos`. -/
lemma mirrorTrans_det_pos (z : ℂ) :
    0 < LinearMap.det (fderiv ℝ (mirrorTrans T S i j) z : ℂ →ₗ[ℝ] ℂ) := by
  have e : (mirrorTrans T S i j : ℂ → ℂ) =
      (S.diagram.chart j).symm ∘ (conjH ∘ (T.diagram.chart i ∘ conjH)) := rfl
  have hc : ∀ z, DifferentiableAt ℝ (conjH : ℂ → ℂ) z := fun z =>
    Complex.conjCLE.differentiableAt
  have hfc : ∀ z, fderiv ℝ (conjH : ℂ → ℂ) z = (Complex.conjCLE : ℂ →L[ℝ] ℂ) := fun z =>
    Complex.conjCLE.fderiv
  have hdc : LinearMap.det ((Complex.conjCLE : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = -1 :=
    Complex.det_conjAe
  have hT := diffeo_differentiableAt (T.diagram.chart_diffeo i) (conjH z)
  rw [e, fderiv_comp z (diffeo_differentiableAt_symm (S.diagram.chart_diffeo j) _)
    ((hc _).comp z (hT.comp z (hc z))), fderiv_comp z (hc _) (hT.comp z (hc z)),
    fderiv_comp z hT (hc z), hfc, hfc,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, hdc]
  have h1 : 0 < LinearMap.det (fderiv ℝ (⇑(S.diagram.chart j).symm)
      ((⇑conjH ∘ ⇑(T.diagram.chart i) ∘ ⇑conjH) z) : ℂ →ₗ[ℝ] ℂ) :=
    diffeo_det_symm_pos (S.diagram.chart_diffeo j) _
  have h2 := (T.diagram.chart_diffeo i).2.2 (conjH z)
  have e2 : ∀ a b : ℝ, a * (-1 * (b * -1)) = a * b := fun a b => by ring
  rw [e2]
  exact mul_pos h1 h2

/-- The clockwise angle from `w` to a point `q ≠ w` of the boundary of a disc lies in `(0, 2π)`,
and on the mirror disc the angle from `conj w` to `conj q` is the image of `2π` minus it under
the clockwise angle of the mirror's chart transition. -/
lemma theta_reflect {w q : ℂ} (hw : w ∈ T.diagram.chart i '' sphere 0 1)
    (hq : q ∈ T.diagram.chart i '' sphere 0 1) (hne : q ≠ w) :
    theta T i w q ∈ Ioo 0 (2 * Real.pi) ∧
      theta S j (starRingEnd ℂ w) (starRingEnd ℂ q) =
        cw (mirrorTrans T S i j) (starRingEnd ℂ ((T.diagram.chart i).symm w))
          (2 * Real.pi - theta T i w q) := by
  obtain ⟨u, hu, rfl⟩ := hw
  obtain ⟨v, hv, rfl⟩ := hq
  have hne' : v ≠ u := fun h => hne (h ▸ rfl)
  have hu1 : ‖u‖ = 1 := by simpa using hu
  have hv1 : ‖v‖ = 1 := by simpa using hv
  simp only [Homeomorph.symm_apply_apply, theta]
  obtain ⟨h1, -⟩ := rot_of_norm hu1 hv1 hne'
  refine ⟨h1, ?_⟩
  have hcu : ‖starRingEnd ℂ u‖ = 1 := by rw [Complex.norm_conj]; exact hu1
  have hcv : ‖starRingEnd ℂ v‖ = 1 := by rw [Complex.norm_conj]; exact hv1
  obtain ⟨-, h3⟩ := rot_of_norm hcu hcv fun h => hne' ((starRingEnd ℂ).injective h)
  rw [← map_div₀, toIcoMod_arg_conj (arg_ne_zero_of hu1 hv1 hne')] at h3
  rw [cw, quot, ← h3, mirrorTrans_apply, mirrorTrans_apply, Complex.conj_conj,
    Complex.conj_conj]

/-- Complex conjugation reverses the order of the marks: the rank of `conj p` seen from `conj w`
and the rank of `p` seen from `w` add up to `2c - 1`, `c` the colour of the disc. -/
lemma rank_reflect (hd : starRingEnd ℂ '' T.diagram.disc i = S.diagram.disc j)
    (hm : starRingEnd ℂ '' ↑(T.diagram.marks i) = ↑(S.diagram.marks j)) {w p : ℂ}
    (hw : w ∈ T.star i) (hp : p ∈ T.diagram.marks i) :
    rank S j (starRingEnd ℂ w) (starRingEnd ℂ p) + rank T i w p + 1 =
      2 * T.diagram.colour i := by
  have hw' := star_sub hw
  have hb := mirrorTrans_image (T := T) (S := S) (i := i) (j := j) hd
  obtain ⟨u, hu, hwu⟩ := hw'.1
  have hu' : ‖starRingEnd ℂ ((T.diagram.chart i).symm w)‖ = 1 := by
    rw [Complex.norm_conj, ← hwu]; simpa using hu
  have hmono := cw_strictMonoOn hb (mirrorTrans_differentiableAt _) (mirrorTrans_det_pos _) hu'
  have hqw : ∀ {q}, q ∈ T.diagram.marks i → q ≠ w := fun hq h => hw'.2 (h ▸ hq)
  have key : ∀ q ∈ T.diagram.marks i,
      (theta S j (starRingEnd ℂ w) (starRingEnd ℂ q) <
        theta S j (starRingEnd ℂ w) (starRingEnd ℂ p) ↔ theta T i w p < theta T i w q) := by
    intro q hq
    obtain ⟨hq1, hq2⟩ := theta_reflect (S := S) (j := j) hw'.1 (T.diagram.marks_sub i hq) (hqw hq)
    obtain ⟨hp1, hp2⟩ := theta_reflect (S := S) (j := j) hw'.1 (T.diagram.marks_sub i hp) (hqw hp)
    rw [hq2, hp2, hmono.lt_iff_lt ⟨by linarith [hq1.2], by linarith [hq1.1]⟩
      ⟨by linarith [hp1.2], by linarith [hp1.1]⟩]
    constructor <;> intro h <;> linarith
  classical
  have e1 : rank S j (starRingEnd ℂ w) (starRingEnd ℂ p) =
      ((T.diagram.marks i).filter fun q => theta T i w p < theta T i w q).card := by
    unfold rank
    symm
    refine Finset.card_bij (fun q _ => starRingEnd ℂ q) (fun q hq => ?_)
      (fun q _ q' _ h => (starRingEnd ℂ).injective h) (fun q hq => ?_)
    · rw [Finset.mem_filter] at hq ⊢
      refine ⟨?_, (key q hq.1).2 hq.2⟩
      have : starRingEnd ℂ q ∈ (↑(S.diagram.marks j) : Set ℂ) := hm ▸ mem_image_of_mem _ hq.1
      exact this
    · rw [Finset.mem_filter] at hq
      have : q ∈ starRingEnd ℂ '' ↑(T.diagram.marks i) := hm ▸ hq.1
      obtain ⟨a, ha, rfl⟩ := this
      exact ⟨a, Finset.mem_filter.2 ⟨ha, (key a ha).1 hq.2⟩, rfl⟩
  have e2 : (T.diagram.marks i).filter (fun q => ¬theta T i w q < theta T i w p) =
      insert p ((T.diagram.marks i).filter fun q => theta T i w p < theta T i w q) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert, not_lt]
    constructor
    · rintro ⟨hq, h⟩
      rcases h.lt_or_eq with h | h
      · exact Or.inr ⟨hq, h⟩
      · exact Or.inl (theta_injOn hw hq hp h.symm)
    · rintro (rfl | ⟨hq, h⟩)
      · exact ⟨hp, le_rfl⟩
      · exact ⟨hq, h.le⟩
  have e3 := Finset.card_filter_add_card_filter_not
    (s := T.diagram.marks i) (fun q => theta T i w q < theta T i w p)
  rw [e2, Finset.card_insert_of_notMem (by simp), T.diagram.card_marks i] at e3
  rw [e1]
  unfold rank
  omega

/-- Conjugation reverses the numbering of the marks: the `a`-th mark of the mirror disc is the
conjugate of the `(2c - 1 - a)`-th mark of the original disc. -/
lemma markPt_reflect (hd : starRingEnd ℂ '' T.diagram.disc i = S.diagram.disc j)
    (hc : T.diagram.colour i = S.diagram.colour j)
    (hm : starRingEnd ℂ '' ↑(T.diagram.marks i) = ↑(S.diagram.marks j))
    (hs : starRingEnd ℂ '' T.star i = S.star j) {a : ℕ} (ha : a < 2 * T.diagram.colour i) :
    markPt S j a = starRingEnd ℂ (markPt T i (2 * T.diagram.colour i - 1 - a)) := by
  have hb : 2 * T.diagram.colour i - 1 - a < 2 * T.diagram.colour i := by omega
  obtain ⟨w, hw⟩ := star_nonempty (T := T) (i := i) (by omega)
  have hp := markPt_mem hb
  have hr := ((isMark_iff_rank hw).1 (isMark_markPt hb)).2
  have hrr := rank_reflect hd hm hw hp
  refine markPt_eq (isMark_iff.2 ⟨?_, starRingEnd ℂ w, hs ▸ mem_image_of_mem _ hw, by omega⟩)
  have : starRingEnd ℂ (markPt T i (2 * T.diagram.colour i - 1 - a)) ∈
      (↑(S.diagram.marks j) : Set ℂ) := hm ▸ mem_image_of_mem _ hp
  exact this

/-- A colouring of the strings carried to the mirror by conjugation reads, on the mirror disc, the
sequence that it reads on the original disc, backwards. -/
lemma read_reflect {n : ℕ} (hsupp : starRingEnd ℂ '' supp T = supp S)
    (hd : starRingEnd ℂ '' T.diagram.disc i = S.diagram.disc j)
    (hc : T.diagram.colour i = S.diagram.colour j)
    (hm : starRingEnd ℂ '' ↑(T.diagram.marks i) = ↑(S.diagram.marks j))
    (hs : starRingEnd ℂ '' T.star i = S.star j) (c : Col n T) :
    read S (colMap n conjH (by rw [conjH_coe]; exact hsupp) c).1 j =
      read T c.1 i ∘ revN (2 * T.diagram.colour i) := by
  funext a
  simp only [Function.comp_apply, read, revN, ← hc]
  split_ifs with h1 h2
  · rw [markPt_reflect hd hc hm hs h1]
    exact colMap_apply conjH _ c (mark_mem_supp T (markPt_mem (by omega)))
  · omega
  · rfl

/-- `x*(s) = conj (x (s reversed))`: the conjugate of the coefficient of the colour sequence
read backwards. -/
def starT (n : ℕ) (c : Colour) : TSpace n c →ₗ⋆[ℂ] TSpace n c where
  toFun x σ := starRingEnd ℂ (x fun a => σ (Fin.rev a))
  map_add' x y := funext fun σ => map_add _ _ _
  map_smul' a x := funext fun σ => by simp

/-- Auxiliary fact of the tensor model: `starT_apply`. -/
lemma starT_apply (n : ℕ) (c : Colour) (x : TSpace n c) (σ : Fin (2 * colNum c) → Fin n) :
    starT n c x σ = starRingEnd ℂ (x fun a => σ (Fin.rev a)) := rfl

/-- The involution is an involution. -/
theorem starT_starT (n : ℕ) (c : Colour) (x : TSpace n c) : starT n c (starT n c x) = x := by
  funext σ; simp [starT_apply, Fin.rev_rev]

/-- Auxiliary fact of the tensor model: `revN_fin`. -/
lemma revN_fin {m : ℕ} (a : Fin m) : revN m a = (Fin.rev a : ℕ) := by
  rw [revN, if_pos a.isLt, Fin.val_rev]; omega

/-- Auxiliary fact of the tensor model: `revN_rev`. -/
lemma revN_rev {m : ℕ} (a : Fin m) : revN m (Fin.rev a : ℕ) = a := by
  rw [revN_fin, Fin.rev_rev]

/-- Auxiliary fact of the tensor model: `liftX_starT`. -/
lemma liftX_starT {n : ℕ} {c : Colour} (x : TSpace n c) (τ : ℕ → ℕ) :
    liftX (starT n c x) (τ ∘ revN (2 * colNum c)) = starRingEnd ℂ (liftX x τ) := by
  unfold liftX
  by_cases h1 : ∀ a : Fin (2 * colNum c), τ a < n
  · have h2 : ∀ a : Fin (2 * colNum c), (τ ∘ revN (2 * colNum c)) a < n := fun a => by
      simp only [Function.comp_apply, revN_fin]; exact h1 _
    rw [dif_pos h1, dif_pos h2, starT_apply]
    congr 2; funext a; apply Fin.ext; simp only [Function.comp_apply, revN_rev]
  · have h2 : ¬∀ a : Fin (2 * colNum c), (τ ∘ revN (2 * colNum c)) a < n := fun h =>
      h1 fun a => by
        have := h (Fin.rev a); simp only [Function.comp_apply, revN_rev] at this; exact this
    rw [dif_neg h1, dif_neg h2, map_zero]

variable {T S : PlanarTangle}

/-- The mirror law of the state sum: if the labels of the mirror tangle are the conjugates of the
original labels read backwards, the value of the mirror at `σ` is the conjugate of the value of
the original at `σ` read backwards. -/
lemma eval_reflect {n : ℕ} (hn : T.diagram.n = S.diagram.n)
    (hd : ∀ (i : Fin (T.diagram.n + 1)) (j : Fin (S.diagram.n + 1)), (i : ℕ) = j →
      starRingEnd ℂ '' T.diagram.disc i = S.diagram.disc j ∧
        T.diagram.colour i = S.diagram.colour j ∧
        starRingEnd ℂ '' ↑(T.diagram.marks i) = ↑(S.diagram.marks j) ∧
        starRingEnd ℂ '' T.star i = S.star j)
    (hsupp : starRingEnd ℂ '' supp T = supp S)
    (X : Fin T.diagram.n → (ℕ → ℕ) → ℂ) (Y : Fin S.diagram.n → (ℕ → ℕ) → ℂ)
    (hXY : ∀ (i : Fin T.diagram.n) (j : Fin S.diagram.n), (i : ℕ) = j → ∀ τ,
      Y j (τ ∘ revN (2 * T.diagram.colour i.succ)) = starRingEnd ℂ (X i τ)) (σ : ℕ → ℕ) :
    eval n S Y σ = starRingEnd ℂ (eval n T X (σ ∘ revN (2 * T.diagram.colour 0))) := by
  have hs' : conjH '' supp T = supp S := by rw [conjH_coe]; exact hsupp
  unfold eval
  rw [map_sum]
  symm
  refine Fintype.sum_equiv (colEquiv n conjH hs') _ _ fun c => ?_
  have key : ∀ (i : Fin (T.diagram.n + 1)) (j : Fin (S.diagram.n + 1)), (i : ℕ) = j →
      read S (colEquiv n conjH hs' c).1 j = read T c.1 i ∘ revN (2 * T.diagram.colour i) :=
    fun i j h => by
    obtain ⟨hd', hc, hm, hs⟩ := hd i j h
    exact read_reflect hsupp hd' hc hm hs c
  rw [key 0 0 rfl]
  have hiff : (read T c.1 0 ∘ revN (2 * T.diagram.colour 0) = σ) ↔
      (read T c.1 0 = σ ∘ revN (2 * T.diagram.colour 0)) := by
    constructor
    · rintro rfl; funext a; simp [revN_revN]
    · rintro h; rw [h]; funext a; simp [revN_revN]
  by_cases h : read T c.1 0 = σ ∘ revN (2 * T.diagram.colour 0)
  · rw [if_pos h, if_pos (hiff.2 h), map_prod]
    refine Fintype.prod_equiv (finCongr hn) _ _ fun i => ?_
    rw [key i.succ (finCongr hn i).succ (by simp), hXY i _ (by simp)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.1 h')), map_zero]

/-- The mirror law of the tensor planar algebra, in the spelling of the field `Z_star` of a
planar `*`-algebra with the reflection `T*` unfolded: `Z(T*)(x*) = Z(T)(x)*`. -/
theorem ZT_star (n : ℕ) (T S : PlanarTangle) (hn : T.diagram.n = S.diagram.n)
    (hd : ∀ (i : Fin (T.diagram.n + 1)) (j : Fin (S.diagram.n + 1)), (i : ℕ) = j →
      starRingEnd ℂ '' T.diagram.disc i = S.diagram.disc j ∧
        T.diagram.colour i = S.diagram.colour j ∧
        starRingEnd ℂ '' ↑(T.diagram.marks i) = ↑(S.diagram.marks j) ∧
        starRingEnd ℂ '' T.star i = S.star j)
    (hsupp : starRingEnd ℂ '' T.diagram.curves.support = S.diagram.curves.support)
    (x : ∀ i : Fin T.diagram.n, TSpace n (T.discColour i.succ))
    (y : ∀ i : Fin S.diagram.n, TSpace n (S.discColour i.succ))
    (hxy : ∀ (i : Fin T.diagram.n) (j : Fin S.diagram.n), (i : ℕ) = j →
      y j ≍ starT n _ (x i)) :
    ZT n S y ≍ starT n _ (ZT n T x) := by
  have h0 := hd 0 0 rfl
  have hS : colNum (S.discColour 0) = T.diagram.colour 0 := by
    rw [colNum_discColour]; exact h0.2.1.symm
  have hT := colNum_discColour T 0
  refine heq_of_apply_aux (hS.trans hT.symm) fun σ => ?_
  rw [ZT_apply, starT_apply, ZT_apply, eval_reflect hn hd hsupp _ _ ?_]
  · congr 2
    funext a
    simp only [Function.comp_apply]
    by_cases ha : a < 2 * T.diagram.colour 0
    · rw [revN, if_pos ha]
      unfold ext
      rw [dif_pos (by rw [hS]; omega), dif_pos (by rw [hT]; omega)]
      apply congrArg (fun b => (σ b : ℕ))
      apply Fin.ext
      simp only [Fin.val_cast, Fin.val_rev]
      omega
    · rw [revN, if_neg ha]
      unfold ext
      rw [dif_neg (by rw [hS]; omega), dif_neg (by rw [hT]; omega)]
  · intro i j hij τ
    have hc : colNum (S.discColour j.succ) = colNum (T.discColour i.succ) := by
      rw [colNum_discColour, colNum_discColour]
      exact ((hd i.succ j.succ (by simp [hij])).2.1).symm
    rw [liftX_congr hc (hxy i j hij), ← colNum_discColour T i.succ]
    exact liftX_starT (x i) τ

end PlanarAlgebra.StarTensor

end ReflectModel
