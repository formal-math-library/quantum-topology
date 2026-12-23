/-
Gluings with cochains and charges, for tests of cocycles and integral charges.
-/
import Canon.Lemmas.TuraevViro.EdgewiseGluing
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.Tactic.LinearCombination

/-!
# Cochains and charges on small gluings

* `SpineCalculus.turnedDouble`: the doubled tetrahedron with the numbers of the vertices of one
  tetrahedron turned by one place, so that its gluing maps have order four.
* `SpineCalculus.translation`: the translations by integers in `PSL(2, ℂ)`.
* The edges of `TuraevViro.eightTetrahedra`, a translation on each of them that is given by the
  heights, and two functions on the edges of its tetrahedra with the totals of a charge for the
  square `0 1 2 3` of the first tetrahedron: along normal loops one is even, the other is not.
-/

noncomputable section

open TuraevViro Finset

namespace SpineCalculus

/-- The sides of the turned double: side `f` of one tetrahedron and side `f + 1` of the other. -/
def turnedSide : Fin 4 × Bool ≃ Bool × Fin 4 where
  toFun x := (x.2, if x.2 then x.1 + 1 else x.1)
  invFun y := (if y.1 then y.2 - 1 else y.2, y.1)
  left_inv := by decide
  right_inv := by decide

/-- The doubled tetrahedron, the vertex `a` of one tetrahedron glued to `a + 1` of the other. -/
@[reducible] def turnedDouble :
    GluedTetrahedra (GluedSpace turnedSide (fun _ => Equiv.addRight 1) fun _ _ => False) where
  Tet := Bool
  Face := Fin 4
  side := turnedSide
  perm _ := Equiv.addRight 1
  perm_apex := by decide
  ideal _ _ := False
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- The translation by an integer, as a matrix. -/
def translationMatrix (n : ℤ) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![1, (n : ℂ); 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The translation by an integer. -/
def translation (n : ℤ) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ :=
  QuotientGroup.mk (translationMatrix n)

/-- Translations add. -/
theorem translation_add (m n : ℤ) : translation (m + n) = translation m * translation n := by
  refine (congrArg QuotientGroup.mk ?_).trans (QuotientGroup.mk_mul _ _ _)
  refine Subtype.ext ?_
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [translationMatrix, Matrix.mul_apply, add_comm]

/-- The translation by zero is the identity. -/
theorem translation_zero : translation 0 = 1 :=
  left_eq_mul.1 ((congrArg translation (add_zero 0).symm).trans (translation_add 0 0))

/-- Different integers give different translations. -/
theorem translation_eq_iff {m n : ℤ} : translation m = translation n ↔ m = n := by
  refine ⟨fun h => ?_, congrArg _⟩
  have h0 : translation (n - m) = 1 := by
    have e := translation_add m (n - m)
    rw [add_sub_cancel, ← h] at e
    exact left_eq_mul.1 e
  obtain ⟨r, -, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1
    ((QuotientGroup.eq_one_iff _).1 h0)
  have := congrFun (congrFun hr 0) 1
  simp [translationMatrix, Matrix.scalar_apply] at this
  exact (sub_eq_zero.1 (by exact_mod_cast this.symm : n - m = 0)).symm

/-- The translation from the height of `a` to that of `b`. -/
def heightCochain (t : Fin 8) (a b : Fin 4) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ :=
  translation (eightHeight t b - eightHeight t a)

/-- The tetrahedra at the edge `s` of `t` of the eight tetrahedra, found in `n` steps. -/
def edgeMates (s : TetEdge) (t : Fin 8) : ℕ → Finset (Fin 8)
  | 0 => {t}
  | n + 1 => edgeMates s t n ∪
      (edgeMates s t n ×ˢ univ.filter fun i => i ∉ s.1).image fun p => eightPartner p.2 p.1

/-- A function of the edges of the eight tetrahedra that agrees across every face is a function
of the edges of the gluing. -/
theorem apply_eq_of_eight_edge_eq {β : Type*} (F : TetEdge → Fin 8 → β)
    (key : ∀ (f : Fin 4 × Fin 4) (s : TetEdge), f.1 ∉ s.1 →
      F s (eightEnd (f, false)) = F s (eightEnd (f, true))) {t u : Fin 8} {s r : TetEdge}
    (h : eightTetrahedra.edge t s = eightTetrahedra.edge u r) : F s t = F r u :=
  QuotInvariant.apply_eq_of_mk_eq (r := eightTetrahedra.EdgeStep) (f := fun x => F x.2 x.1)
    (fun x y ⟨f, hx, hs, hy, he⟩ => by
      have hs' : y.2 = x.2 := Subtype.ext (he.trans Finset.image_id)
      rw [hx, hy, hs']
      exact key f x.2 hs) h

/-- Two edges of the eight tetrahedra are glued exactly if they have the same numbers and their
tetrahedra are found from each other. -/
theorem eight_edge_eq_iff (t u : Fin 8) (s r : TetEdge) :
    eightTetrahedra.edge t s = eightTetrahedra.edge u r ↔ s = r ∧ u ∈ edgeMates s t 4 := by
  constructor
  · intro h
    obtain rfl := GluedTetrahedra.tetEdge_eq_of_edge_eq (fun _ => rfl) h
    have key : ∀ (f : Fin 4 × Fin 4) (s : TetEdge), f.1 ∉ s.1 →
        edgeMates s (eightEnd (f, false)) 4 = edgeMates s (eightEnd (f, true)) 4 := by
      decide +kernel
    have hu : ∀ (u : Fin 8) (s : TetEdge), u ∈ edgeMates s u 4 := by decide +kernel
    have e : edgeMates s t 4 = edgeMates s u 4 :=
      apply_eq_of_eight_edge_eq (fun r v => edgeMates r v 4) key h
    refine ⟨rfl, ?_⟩
    rw [e]
    exact hu u s
  · rintro ⟨rfl, h⟩
    have step : ∀ (i : Fin 4) (v : Fin 8), i ∉ s.1 →
        eightTetrahedra.edge v s = eightTetrahedra.edge (eightPartner i v) s := by
      intro i v hi
      have hk : ∀ i v, ∃ k, (eightEnd ((i, k), false) = v ∧
          eightEnd ((i, k), true) = eightPartner i v) ∨
          (eightEnd ((i, k), false) = eightPartner i v ∧ eightEnd ((i, k), true) = v) := by decide
      obtain ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hk i v
      · exact Quot.sound ⟨(i, k), h1.symm, hi, h2.symm, Finset.image_id.symm⟩
      · exact (Quot.sound ⟨(i, k), h1.symm, hi, h2.symm, Finset.image_id.symm⟩).symm
    have main : ∀ n, ∀ v ∈ edgeMates s t n,
        eightTetrahedra.edge t s = eightTetrahedra.edge v s := by
      intro n
      induction n with
      | zero => intro v hv; rw [Finset.mem_singleton.1 hv]
      | succ n ih =>
        intro v hv
        rcases Finset.mem_union.1 hv with hv | hv
        · exact ih v hv
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
          obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
          exact (ih p.1 h1).trans (step p.2 p.1 (Finset.mem_filter.1 h2).2)
    exact main 4 u h

/-- The edge `s` of `t` is one of the square exactly if it is glued to one in the tetrahedron
`0`. -/
theorem eight_mem_square_iff (t : Fin 8) (s : TetEdge) :
    eightTetrahedra.edge t s ∈ eightTetrahedra.cyclicEdges (0 : Fin 8) ↔
      (s.1 = {0, 1} ∨ s.1 = {1, 2} ∨ s.1 = {2, 3} ∨ s.1 = {0, 3}) ∧ 0 ∈ edgeMates s t 4 := by
  constructor
  · rintro ⟨r, hr, h⟩
    obtain ⟨rfl, h0⟩ := (eight_edge_eq_iff t 0 s r).1 h.symm
    exact ⟨hr, h0⟩
  · rintro ⟨hs, h0⟩
    exact ⟨s, hs, ((eight_edge_eq_iff t 0 s s).2 ⟨rfl, h0⟩).symm⟩

/-- The three values `v` on the pairs `01|23`, `02|13`, `03|12` of opposite edges. -/
def pairValue (v : Fin 3 → ℤ) (s : TetEdge) : ℤ :=
  if s.1 = {0, 1} ∨ s.1 = {2, 3} then v 0 else if s.1 = {0, 2} ∨ s.1 = {1, 3} then v 1 else v 2

/-- Values on the eight tetrahedra that are even along normal loops. -/
def evenCharge (t : Fin 8) (s : TetEdge) : ℤ :=
  pairValue (![![0, 1, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, 1], ![2, 0, -1], ![0, 0, 1],
    ![0, 2, -1], ![0, 0, 1]] t) s

/-- Values with the same totals that are odd along a loop around the circle. -/
def oddCharge (t : Fin 8) (s : TetEdge) : ℤ :=
  pairValue (![![0, 1, 0], ![0, 1, 0], ![0, 0, 1], ![0, 0, 1], ![1, 1, -1], ![0, 0, 1],
    ![1, 1, -1], ![0, 0, 1]] t) s

/-- A function with the totals of a charge has, at each edge of the eight tetrahedra, total `0`
on the square and `2` off it, once the finite table says so. -/
theorem eight_sum_eq (c : Fin 8 → TetEdge → ℤ)
    (h : ∀ (t : Fin 8) (s : TetEdge), ∑ u ∈ edgeMates s t 4, c u s =
      if (s.1 = {0, 1} ∨ s.1 = {1, 2} ∨ s.1 = {2, 3} ∨ s.1 = {0, 3}) ∧ 0 ∈ edgeMates s t 4
        then 0 else 2)
    (e : eightTetrahedra.Edge)
    [DecidablePred fun x : Fin 8 × TetEdge => eightTetrahedra.edge x.1 x.2 = e]
    [Decidable (e ∈ eightTetrahedra.cyclicEdges (0 : Fin 8))] :
    ∑ x ∈ univ.filter (fun x : Fin 8 × TetEdge => eightTetrahedra.edge x.1 x.2 = e), c x.1 x.2 =
      if e ∈ eightTetrahedra.cyclicEdges (0 : Fin 8) then 0 else 2 := by
  classical
  obtain ⟨⟨t, s⟩, rfl⟩ := Quot.exists_rep e
  have he : Quot.mk eightTetrahedra.EdgeStep (t, s) = eightTetrahedra.edge t s := rfl
  simp only [he]
  have hf : univ.filter (fun x : Fin 8 × TetEdge =>
      eightTetrahedra.edge x.1 x.2 = eightTetrahedra.edge t s) =
      (edgeMates s t 4).image fun u => (u, s) := by
    ext ⟨u, r⟩
    simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
    refine eq_comm.trans ((eight_edge_eq_iff t u s r).trans ?_)
    exact ⟨fun ⟨hr, hu⟩ => ⟨u, hu, rfl, hr⟩, fun ⟨_, hv, rfl, hr⟩ => ⟨hr, hv⟩⟩
  rw [hf, sum_image fun a _ b _ hab => congrArg Prod.fst hab, h t s]
  simp only [eight_mem_square_iff]

/-- The totals of the even values around the edges: `0` on the square of the first tetrahedron, `2`
elsewhere. -/
theorem evenCharge_totals : ∀ (t : Fin 8) (s : TetEdge), ∑ u ∈ edgeMates s t 4, evenCharge u s =
    if (s.1 = {0, 1} ∨ s.1 = {1, 2} ∨ s.1 = {2, 3} ∨ s.1 = {0, 3}) ∧ 0 ∈ edgeMates s t 4
      then 0 else 2 := by
  decide +kernel

/-- The totals of the odd values around the edges: `0` on the square of the first tetrahedron, `2`
elsewhere. -/
theorem oddCharge_totals : ∀ (t : Fin 8) (s : TetEdge), ∑ u ∈ edgeMates s t 4, oddCharge u s =
    if (s.1 = {0, 1} ∨ s.1 = {1, 2} ∨ s.1 = {2, 3} ∨ s.1 = {0, 3}) ∧ 0 ∈ edgeMates s t 4
      then 0 else 2 := by
  decide +kernel

end SpineCalculus
