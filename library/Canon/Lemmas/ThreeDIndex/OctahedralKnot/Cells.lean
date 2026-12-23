/-
The cells of the one-component octahedral link.
-/
import Canon.Lemmas.ThreeDIndex.OctahedralKnot.Lattice
import Canon.Lemmas.ThreeDIndex.SimplicialCells
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Minkowski

/-!
# The octahedra as cells

With integral coordinates in each frame, a linear form takes values at least one at the placed
vertices, with equality exactly at the six corners of the octahedron of the frame.  Every linear
form that is at least one at all of them, with four independent equalities, is one of these forms,
as a combination of the four vertices lies in some placed tetrahedron.

## Main definitions

* `FundamentalShadowLink.OneComponent.IsOctahedralPlacement`: placed octahedra.
* `FundamentalShadowLink.OneComponent.cornerSet`: the ideal vertices of an octahedron.

## Main results

* `FundamentalShadowLink.OneComponent.IsOctahedralPlacement.one_le_height`,
  `FundamentalShadowLink.OneComponent.IsOctahedralPlacement.exists_cell_eq`: the facets.
* `FundamentalShadowLink.OneComponent.isOctahedralPlacement_reflected`: the example.
-/

noncomputable section

open Set Matrix
open UpperHalfSpace (minkowskiPairing minkowskiPairing_comm minkowskiPairing_smul_left
  minkowskiPairing_smul_right minkowskiPairing_sum_left minkowskiPairing_add_left
  minkowskiPairing_add_right)
open Hyperbolic Hyperbolic.UpperHalfSpace
open TuraevViro TuraevViro.GluedTetrahedra TuraevViro.IdealDeveloping
open scoped OnePoint

namespace Hyperbolic

/-- The point at infinity of a null vector of the future. -/
def idealPoint (v : Fin 4 → ℝ) : OnePoint ℂ :=
  if v 0 = v 3 then ∞ else ((⟨v 1 / (v 0 - v 3), v 2 / (v 0 - v 3)⟩ : ℂ) : OnePoint ℂ)

/-- A null vector of the future is a positive multiple of that of its point. -/
theorem exists_eq_smul_nullVector {v : Fin 4 → ℝ} (h : minkowskiPairing v v = 0) (h0 : 0 < v 0) :
    ∃ κ : ℝ, 0 < κ ∧ v = κ • nullVector (idealPoint v) := by
  simp only [minkowskiPairing] at h
  rcases eq_or_ne (v 0) (v 3) with e | e
  · refine ⟨2 * v 0, by linarith, ?_⟩
    have e12 : v 1 * v 1 + v 2 * v 2 = 0 := by
      rw [← e] at h
      linarith
    have e1 : v 1 = 0 := by nlinarith [mul_self_nonneg (v 2), mul_self_nonneg (v 1)]
    have e2 : v 2 = 0 := by nlinarith [mul_self_nonneg (v 2), mul_self_nonneg (v 1)]
    rw [idealPoint, if_pos e, nullVector_infty]
    funext i
    fin_cases i <;> simp [e1, e2, ← e] <;> ring
  · have hle : v 3 < v 0 := by
      refine lt_of_le_of_ne ?_ e.symm
      nlinarith [mul_self_nonneg (v 1), mul_self_nonneg (v 2)]
    refine ⟨v 0 - v 3, sub_pos.2 hle, ?_⟩
    have hne : v 0 - v 3 ≠ 0 := sub_ne_zero.2 e
    rw [idealPoint, if_neg e, nullVector_coe]
    funext i
    fin_cases i <;> simp [Complex.normSq_apply] <;> field_simp <;> linear_combination h

/-- The point of the Klein model of a null vector of the future. -/
theorem kleinPoint_idealPoint {v : Fin 4 → ℝ} (h : minkowskiPairing v v = 0) (h0 : 0 < v 0) :
    kleinPoint (idealPoint v) = (v 0)⁻¹ • ![v 1, v 2, v 3] := by
  obtain ⟨κ, hκ, e⟩ := exists_eq_smul_nullVector h h0
  have hv : ∀ i, v i = κ * nullVector (idealPoint v) i := fun i => congrFun e i
  have hn := nullVector_zero_pos (idealPoint v)
  rw [hv 0, hv 1, hv 2, hv 3]
  simp only [nullVector, unherm, kleinPoint]
  funext i
  simp only [nullVector, unherm] at hn
  fin_cases i <;> simp at hn ⊢ <;> field_simp

/-- Proportional vectors have one point. -/
theorem idealPoint_eq_of_smul {v : Fin 4 → ℝ} {κ : ℝ} (hκ : 0 < κ) {p : OnePoint ℂ}
    (e : v = κ • nullVector p) : idealPoint v = p := by
  have h0 : 0 < v 0 := e ▸ mul_pos hκ (nullVector_zero_pos p)
  obtain ⟨κ', hκ', e'⟩ := exists_eq_smul_nullVector
    (by rw [e, minkowskiPairing_smul_left, minkowskiPairing_smul_right,
      minkowskiPairing_nullVector_self, mul_zero, mul_zero]) h0
  refine eq_of_nullVector_eq_smul (c := κ'⁻¹ * κ) ?_
  rw [mul_smul, ← e]
  conv_rhs => rw [e', smul_smul, inv_mul_cancel₀ hκ'.ne', one_smul]

/-- An isometry carries null vectors of the future to such vectors. -/
theorem linearOf_zero_pos (f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
    {v : Fin 4 → ℝ} (h : minkowskiPairing v v = 0) (h0 : 0 < v 0) : 0 < linearOf f v 0 := by
  set X := Hyperbolic.UpperHalfSpace.mk 0 1 one_pos
  have hX : sheetVector X = ![1, 0, 0, 0] := by
    show ![((0 : ℂ).re ^ 2 + (0 : ℂ).im ^ 2 + 1 ^ 2 + 1) / (2 * 1), (0 : ℂ).re / 1,
      (0 : ℂ).im / 1, ((0 : ℂ).re ^ 2 + (0 : ℂ).im ^ 2 + 1 ^ 2 - 1) / (2 * 1)] = _
    funext i
    fin_cases i <;> norm_num
  have hfX : minkowskiPairing (sheetVector (f X)) (sheetVector (f X)) = 1 ∧
      0 < sheetVector (f X) 0 := ⟨sheetVector_self _, sheetVector_zero_pos _⟩
  set w := linearOf f v with hw
  have hw0 : minkowskiPairing w w = 0 := by rw [hw, minkowskiPairing_linearOf, h]
  have hpair : minkowskiPairing w (sheetVector (f X)) = v 0 := by
    rw [hw, ← linearOf_sheetVector, minkowskiPairing_linearOf, hX]
    simp [minkowskiPairing]
  rcases lt_trichotomy (w 0) 0 with hneg | hz | hpos
  · have := _root_.UpperHalfSpace.minkowskiPairing_pos (x := -w)
      (by simp only [minkowskiPairing, Pi.neg_apply] at hw0 ⊢; linarith) (by simpa using hneg)
      (hfX.1 ▸ one_pos) hfX.2
    simp only [minkowskiPairing, Pi.neg_apply] at this hpair
    linarith
  · simp only [minkowskiPairing, hz] at hw0
    have e : w 1 * w 1 = 0 ∧ w 2 * w 2 = 0 ∧ w 3 * w 3 = 0 := by
      refine ⟨?_, ?_, ?_⟩ <;>
        nlinarith [mul_self_nonneg (w 1), mul_self_nonneg (w 2), mul_self_nonneg (w 3)]
    simp only [mul_self_eq_zero] at e
    simp only [minkowskiPairing, hz, e.1, e.2.1, e.2.2] at hpair
    linarith
  · exact hpos

end Hyperbolic

namespace FundamentalShadowLink.OneComponent

variable (F : FittedDecoration triangulation fun _ => (1 + Complex.I) / 2)
  (G : triangulation.Tet → Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)

/-- The vector at a vertex of a translate of a tetrahedron. -/
def placed (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) (t : Bool × Fin 4)
    (a : Fin 4) : Fin 4 → ℝ :=
  linearOf g (linearOf (G t) (F.vec t a))

/-- The centre of the octahedron of a layer in a translate. -/
def centre (γ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) (l : Bool) : Fin 4 → ℝ :=
  linearOf γ (frame F G (l, 0) ![1, 0, 0, 0])

/-- The corners of the octahedron of a layer in a translate. -/
def corner (γ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) (l : Bool) (n : Fin 6) :
    Fin 4 → ℝ :=
  linearOf γ (frame F G (l, 0) (axisVector n))

/-- The ideal vertices of the octahedron. -/
def cornerSet (γ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) (l : Bool) :
    Set (OnePoint ℂ) :=
  range fun n => idealPoint (corner F G γ l n)

/-- Placed straightened tetrahedra that make up octahedra with integral coordinates, with the
orientation of the Klein model. -/
structure IsOctahedralPlacement (S : CompleteStructure (InteriorSpace triangulation)) : Prop where
  /-- The tetrahedra lie over the interior. -/
  isPlacement : IsPlacement isOrientedIdeal.1 F S G
  /-- The pairings are those of the octahedron. -/
  pairing_vec : ∀ t a b, minkowskiPairing (F.vec t a) (F.vec t b) =
    Octahedron.octPairing (strands t a) (strands t b)
  /-- The group preserves the orientation. -/
  group_le : S.Γ ≤ orientationPreserving
  /-- The tetrahedra are positive. -/
  det_pos : ∀ g ∈ S.Γ, ∀ t, 0 < (Matrix.of fun a => placed F G g t a).det
  /-- The coordinates are integral. -/
  exists_coord : ∀ g ∈ S.Γ, ∀ g' ∈ S.Γ, ∀ t t' a, ∃ z : Fin 4 → ℤ,
    intPairing z z = 0 ∧ 0 < z 0 ∧
      linearOf g (frame F G t fun i => (z i : ℝ)) = placed F G g' t' a
  /-- The tetrahedra of a layer have one frame. -/
  exists_sameFrame : ∀ l k, ∃ γ ∈ S.Γ, linearOf γ ∘ₗ frame F G (l, k) = frame F G (l, 0)

variable {F G}

/-- Every strand is at a vertex of a tetrahedron of each layer. -/
theorem exists_label : ∀ (l : Bool) (n : Fin 6), ∃ k a, label (l, k) a = n := by
  decide +kernel

theorem intVertex_zero : ∀ n, intVertex n 0 = 1 := by decide

namespace IsOctahedralPlacement

variable {S : CompleteStructure (InteriorSpace triangulation)} (hO : IsOctahedralPlacement F G S)
  {g γ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}

include hO

/-- The height of a vector in a frame. -/
theorem two_mul_pairing_centre (γ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
    (l : Bool) (x : Fin 4 → ℝ) :
    2 * minkowskiPairing (linearOf γ (frame F G (l, 0) x)) (centre F G γ l) = x 0 := by
  rw [centre, minkowskiPairing_linearOf, minkowskiPairing_frame hO.pairing_vec]
  simp [minkowskiPairing]

theorem height_corner (γ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) (l : Bool)
    (n : Fin 6) : 2 * minkowskiPairing (corner F G γ l n) (centre F G γ l) = 1 := by
  rw [corner, hO.two_mul_pairing_centre, axisVector, intVertex_zero, Int.cast_one]

/-- The corners are vertices of translates of the tetrahedra of the layer. -/
theorem exists_placed_eq_corner (hγ : γ ∈ S.Γ) (l : Bool) (n : Fin 6) :
    ∃ g ∈ S.Γ, ∃ k a, placed F G g (l, k) a = corner F G γ l n := by
  obtain ⟨k, a, rfl⟩ := exists_label l n
  obtain ⟨δ, hδ, e⟩ := hO.exists_sameFrame l k
  refine ⟨γ * δ, S.Γ.mul_mem hγ hδ, k, a, ?_⟩
  rw [placed, corner, ← e, LinearMap.comp_apply, frame_axisVector, linearOf_mul,
    LinearMap.comp_apply]

/-- The vertices of a translate of a tetrahedron are corners of one octahedron. -/
theorem exists_forall_placed_eq (hg : g ∈ S.Γ) (t : Bool × Fin 4) :
    ∃ γ ∈ S.Γ, linearOf γ ∘ₗ frame F G (t.1, 0) = linearOf g ∘ₗ frame F G t ∧
      ∀ a, placed F G g t a = corner F G γ t.1 (label t a) := by
  obtain ⟨δ, hδ, e⟩ := hO.exists_sameFrame t.1 t.2
  have h : linearOf (g * δ⁻¹) ∘ₗ frame F G (t.1, 0) = linearOf g ∘ₗ frame F G t := by
    rw [← e, ← LinearMap.comp_assoc, ← linearOf_mul, inv_mul_cancel_right]
  exact ⟨g * δ⁻¹, S.Γ.mul_mem hg (S.Γ.inv_mem hδ), h, fun a => by
    rw [placed, corner, ← LinearMap.comp_apply (linearOf (g * δ⁻¹)), h, LinearMap.comp_apply,
      frame_axisVector]⟩

omit hO in
theorem placed_null (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
    (t : Bool × Fin 4) (a : Fin 4) :
    minkowskiPairing (placed F G g t a) (placed F G g t a) = 0 := by
  rw [placed, minkowskiPairing_linearOf, minkowskiPairing_linearOf, (F.isDecoration t).null]

omit hO in
theorem placed_zero_pos (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
    (t : Bool × Fin 4) (a : Fin 4) : 0 < placed F G g t a 0 := by
  rw [placed]
  exact linearOf_zero_pos g (by rw [minkowskiPairing_linearOf, (F.isDecoration t).null])
    (linearOf_zero_pos (G t) ((F.isDecoration t).null a) ((F.isDecoration t).future a))

theorem corner_null (hγ : γ ∈ S.Γ) (l : Bool) (n : Fin 6) :
    minkowskiPairing (corner F G γ l n) (corner F G γ l n) = 0 ∧ 0 < corner F G γ l n 0 := by
  obtain ⟨g, -, k, a, e⟩ := hO.exists_placed_eq_corner hγ l n
  exact ⟨e ▸ placed_null g _ a, e ▸ placed_zero_pos g _ a⟩

/-- **The octahedron supports the placed vertices**: the height is at least one, and one only
at its corners. -/
theorem one_le_height (hγ : γ ∈ S.Γ) (l : Bool) (hg : g ∈ S.Γ) (t : Bool × Fin 4) (a : Fin 4) :
    1 ≤ 2 * minkowskiPairing (placed F G g t a) (centre F G γ l) ∧
      (2 * minkowskiPairing (placed F G g t a) (centre F G γ l) = 1 →
        ∃ n, placed F G g t a = corner F G γ l n) := by
  obtain ⟨z, hz, hz0, e⟩ := hO.exists_coord γ hγ g hg (l, 0) t a
  rw [← e, hO.two_mul_pairing_centre]
  refine ⟨by exact_mod_cast hz0, fun h => ?_⟩
  obtain ⟨n, rfl⟩ := eq_intVertex_of_height_one hz (by exact_mod_cast h)
  exact ⟨n, rfl⟩

omit hO in
/-- Four vectors over affinely independent points are linearly independent. -/
theorem linearIndependent_of_klein {v : Fin 4 → Fin 4 → ℝ}
    (hv : ∀ i, minkowskiPairing (v i) (v i) = 0) (hv0 : ∀ i, 0 < v i 0)
    (h : AffineIndependent ℝ fun i => kleinPoint (idealPoint (v i))) :
    LinearIndependent ℝ v := by
  refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
  have hj : ∀ j, ∑ i, c i * v i j = 0 := fun j => by
    simpa [Finset.sum_apply] using congrFun hc j
  have h' := affineIndependent_iff.1 h Finset.univ (fun i => c i * v i 0) (hj 0) ?_ i
    (Finset.mem_univ i)
  · exact (mul_eq_zero.1 h').resolve_right (hv0 i).ne'
  · funext j
    have hk : ∀ i, c i * v i 0 * kleinPoint (idealPoint (v i)) j = c i * v i j.succ := fun i => by
      rw [kleinPoint_idealPoint (hv i) (hv0 i), Pi.smul_apply, smul_eq_mul]
      have := (hv0 i).ne'
      fin_cases j <;> simp <;> field_simp
    rw [Finset.sum_apply, Pi.zero_apply]
    simp only [Pi.smul_apply, smul_eq_mul, hk]
    exact hj j.succ

/-- The vertices of a translate are affinely independent in the Klein model, positively. -/
theorem isPositive_placed (hg : g ∈ S.Γ) (t : Bool × Fin 4) :
    IsPositiveTetrahedron fun a => idealPoint (placed F G g t a) := by
  have hk : ∀ a, kleinPoint (idealPoint (placed F G g t a)) =
      (placed F G g t a 0)⁻¹ • ![placed F G g t a 1, placed F G g t a 2, placed F G g t a 3] :=
    fun a => kleinPoint_idealPoint (placed_null g t a) (placed_zero_pos g t a)
  have h := hO.det_pos g hg t
  set p := placed F G g t
  have h0 : ∀ a, 0 < p a 0 := placed_zero_pos g t
  have key : (Matrix.of fun (i j : Fin 3) =>
      kleinPoint (idealPoint (p i.succ)) j - kleinPoint (idealPoint (p 0)) j).det *
        ∏ a, p a 0 = (Matrix.of fun a => p a).det := by
    have := (h0 0).ne'
    have := (h0 1).ne'
    have := (h0 2).ne'
    have := (h0 3).ne'
    simp only [hk, Matrix.det_fin_three, Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_four,
      Fin.prod_univ_four]
    simp [Fin.succAbove]
    field_simp
    ring
  rw [← key] at h
  exact pos_of_mul_pos_left h (Finset.prod_nonneg fun a _ => (h0 a).le)

/-- The corners are not in one plane. -/
theorem affineSpan_cornerSet (hγ : γ ∈ S.Γ) (l : Bool) :
    affineSpan ℝ (kleinPoint '' cornerSet F G γ l) = ⊤ := by
  obtain ⟨δ, hδ, e⟩ := hO.exists_sameFrame l 0
  have h := affineIndependent_of_isPositiveTetrahedron
    (hO.isPositive_placed (S.Γ.mul_mem hγ hδ) (l, 0))
  refine eq_top_iff.2 (le_trans (h.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)).ge
    (affineSpan_mono ℝ ?_))
  rintro _ ⟨a, rfl⟩
  refine ⟨_, ⟨label (l, 0) a, rfl⟩, ?_⟩
  show kleinPoint (idealPoint (corner F G γ l (label (l, 0) a))) =
    kleinPoint (idealPoint (placed F G (γ * δ) (l, 0) a))
  rw [placed, corner, ← e, LinearMap.comp_apply, frame_axisVector, linearOf_mul,
    LinearMap.comp_apply]

/-- **Completeness**: a linear form that is at least one at all placed vertices, and one at those
over four affinely independent points, is one exactly at the corners of an octahedron. -/
theorem exists_cell_eq (Λ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ)
    (hΛ : ∀ g ∈ S.Γ, ∀ t a, 1 ≤ Λ (placed F G g t a)) {P : Set (OnePoint ℂ)}
    (hP : P = {p | ∃ g ∈ S.Γ, ∃ t a, Λ (placed F G g t a) = 1 ∧
      idealPoint (placed F G g t a) = p})
    (hspan : affineSpan ℝ (kleinPoint '' P) = ⊤) :
    ∃ γ ∈ S.Γ, ∃ l, P = cornerSet F G γ l := by
  obtain ⟨s, hs, hss, hsi⟩ := exists_affineIndependent ℝ (Fin 3 → ℝ) (kleinPoint '' P)
  rw [hspan] at hss
  have hfin : s.Finite := finite_set_of_fin_dim_affineIndependent ℝ hsi
  have : Fintype s := hfin.fintype
  have hcard : Fintype.card s = 4 := by
    rw [hsi.affineSpan_eq_top_iff_card_eq_finrank_add_one.1 (by rwa [Subtype.range_coe])]
    simp
  let e : Fin 4 ≃ s := (finCongr hcard.symm).trans (Fintype.equivFin s).symm
  have hu : ∀ i, ∃ g ∈ S.Γ, ∃ t a, Λ (placed F G g t a) = 1 ∧
      kleinPoint (idealPoint (placed F G g t a)) = e i := fun i => by
    obtain ⟨p, hp, hpe⟩ := hs (e i).2
    rw [hP] at hp
    obtain ⟨g, hg, t, a, h1, rfl⟩ := hp
    exact ⟨g, hg, t, a, h1, hpe⟩
  choose g hg t a hu1 hu2 using hu
  set u := fun i => placed F G (g i) (t i) (a i)
  have hli : LinearIndependent ℝ u := linearIndependent_of_klein
    (fun i => placed_null _ _ _) (fun i => placed_zero_pos _ _ _) (by
      have e' : (fun i => kleinPoint (idealPoint (u i))) = fun i => (e i : Fin 3 → ℝ) :=
        funext hu2
      rw [e']
      exact hsi.comp_embedding e.toEmbedding)
  -- the sum lies in a placed tetrahedron
  set w := ∑ i, u i
  have hdec : IsDecoration u := by
    refine ⟨fun i => placed_null _ _ _, fun i => placed_zero_pos _ _ _, fun i j hij => ?_⟩
    obtain ⟨κ, hκ, hi⟩ := exists_eq_smul_nullVector (placed_null (g i) (t i) (a i))
      (placed_zero_pos (g i) (t i) (a i))
    obtain ⟨μ, hμ, hj⟩ := exists_eq_smul_nullVector (placed_null (g j) (t j) (a j))
      (placed_zero_pos (g j) (t j) (a j))
    show 0 < minkowskiPairing (placed F G (g i) (t i) (a i)) (placed F G (g j) (t j) (a j))
    rw [hi, hj, minkowskiPairing_smul_left, minkowskiPairing_smul_right]
    refine mul_pos hκ (mul_pos hμ (minkowskiPairing_nullVector_pos fun h => hij (e.injective
      (Subtype.ext ?_))))
    rw [← hu2, ← hu2, h]
  have hw : 0 < minkowskiPairing w w := by
    have := hdec.sq_pos (c := fun _ => 1) (fun _ => zero_le_one) (a := 0) (b := 1) (by decide)
      one_pos one_pos
    simpa [w] using this
  have hw0 : 0 < w 0 := by
    have := hdec.sum_zero_pos (c := fun _ => 1) (fun _ => zero_le_one) (a := 0) one_pos
    simpa [w] using this
  obtain ⟨Y, hY⟩ : ∃ Y, sheetVector Y = (√(minkowskiPairing w w))⁻¹ • w :=
    exists_sheetVector_eq (by
      rw [minkowskiPairing_smul_left, minkowskiPairing_smul_right]
      field_simp
      rw [Real.sq_sqrt hw.le]) (mul_pos (inv_pos.2 (Real.sqrt_pos.2 hw)) hw0)
  obtain ⟨h, hh, r, x, hx⟩ := exists_translate hO.isPlacement Y
  obtain ⟨γ, hγ, -, hcorner⟩ := hO.exists_forall_placed_eq hh r
  set E := F.vec r
  have hc : linearOf h (linearOf (G r) (combination E x)) =
      ∑ b, weight x b • placed F G h r b := by
    simp [combination, placed, E]
  have hprop : ∃ μ : ℝ, 0 < μ ∧ w = μ • ∑ b, weight x b • placed F G h r b := by
    refine ⟨√(minkowskiPairing w w) * (√(minkowskiPairing (combination E x) (combination E x)))⁻¹,
      mul_pos (Real.sqrt_pos.2 hw)
        (inv_pos.2 (Real.sqrt_pos.2 (combination_sq_pos (F.isDecoration r) x))), ?_⟩
    rw [← hc, mul_smul, ← map_smul (linearOf h), ← map_smul (linearOf (G r)), ← sheetVector_straighten (F.isDecoration r),
      linearOf_sheetVector, linearOf_sheetVector, hx, hY, smul_inv_smul₀ (Real.sqrt_pos.2 hw).ne']
  obtain ⟨μ, hμ, hwμ⟩ := hprop
  let Φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => 2 * minkowskiPairing v (centre F G γ r.1)
      map_add' := fun v v' => by rw [minkowskiPairing_add_left, mul_add]
      map_smul' := fun c v => by
        rw [minkowskiPairing_smul_left, RingHom.id_apply, smul_eq_mul]; ring }
  have hΦu : ∀ i, 1 ≤ Φ (u i) := fun i => (hO.one_le_height hγ r.1 (hg i) (t i) (a i)).1
  have hle : Φ w ≤ Λ w := by
    rw [hwμ, map_smul, map_smul]
    refine mul_le_mul_of_nonneg_left ?_ hμ.le
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (weight_nonneg x b)
    show 2 * minkowskiPairing _ _ ≤ _
    rw [hcorner, hO.height_corner, ← hcorner]
    exact hΛ h hh r b
  have hsum : ∑ i, Φ (u i) = ∑ _i : Fin 4, (1 : ℝ) := by
    refine le_antisymm (le_trans (by rw [← map_sum]) (hle.trans_eq ?_))
      (Finset.sum_le_sum fun i _ => hΦu i)
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => hu1 i
  have hΦ1 : ∀ i, Φ (u i) = 1 := fun i =>
    ((Finset.sum_eq_sum_iff_of_le fun i _ => hΦu i).1 hsum.symm i (Finset.mem_univ i)).symm
  have hΦΛ : Φ = Λ := (basisOfLinearIndependentOfCardEqFinrank hli (by simp)).ext fun i => by
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    exact (hΦ1 i).trans (hu1 i).symm
  refine ⟨γ, hγ, r.1, hP.trans (Set.ext fun p => ⟨?_, ?_⟩)⟩
  · rintro ⟨g, hg, t, a, h1, rfl⟩
    rw [← hΦΛ] at h1
    obtain ⟨n, hn⟩ := (hO.one_le_height hγ r.1 hg t a).2 h1
    exact ⟨n, by rw [hn]⟩
  · rintro ⟨n, rfl⟩
    obtain ⟨g, hg, k, a, hn⟩ := hO.exists_placed_eq_corner hγ r.1 n
    refine ⟨g, hg, _, a, ?_, by rw [hn]⟩
    rw [← hΦΛ, hn]
    exact hO.height_corner γ r.1 n

end IsOctahedralPlacement

/-- **The reflected development is a placement of octahedra.** -/
theorem isOctahedralPlacement_reflected {S S' : CompleteStructure (InteriorSpace triangulation)}
    (hD : IsDevelopment isOrientedIdeal.1 F S G)
    (hp : ∀ t a b, minkowskiPairing (F.vec t a) (F.vec t b) =
      Octahedron.octPairing (strands t a) (strands t b))
    (hΓ : S'.Γ = S.Γ.map (MulAut.conj Hyperbolic.reflection).toMonoidHom)
    (hproj : ∀ p, S'.proj (Hyperbolic.reflection p) = S.proj p) :
    IsOctahedralPlacement F (fun t => Hyperbolic.reflection * G t) S' := by
  set R := Hyperbolic.reflection
  set G' : triangulation.Tet → Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace :=
    fun t => R * G t
  have hdet : LinearMap.det (linearOf R) = -1 := by
    rw [linearMap_ext_sheetVector (L := linearOf R) (L' := reflectionLinear) fun X => by
      rw [linearOf_sheetVector, reflectionLinear_sheetVector], det_reflectionLinear]
  have hframe : ∀ t, frame F G' t = linearOf R ∘ₗ frame F G t := fun t =>
    (axisBasis t).ext fun a => by
      rw [axisBasis_apply, LinearMap.comp_apply, frame_axisVector, frame_axisVector,
        ← LinearMap.comp_apply, ← linearOf_mul]
  have hmap : ∀ g ∈ S'.Γ, ∃ γ ∈ S.Γ, g = R * γ * R⁻¹ := fun g hg => by
    rw [hΓ] at hg
    obtain ⟨γ, hγ, rfl⟩ := hg
    exact ⟨γ, hγ, rfl⟩
  have hconj : ∀ γ t x, linearOf (R * γ * R⁻¹) (frame F G' t x) =
      linearOf R (linearOf γ (frame F G t x)) := fun γ t x => by
    rw [hframe, ← LinearMap.comp_apply (linearOf (R * γ * R⁻¹)), ← LinearMap.comp_assoc,
      ← linearOf_mul, inv_mul_cancel_right, linearOf_mul]
    rfl
  refine ⟨fun t x => (hproj _).trans (hD.isPlacement t x), hp, ?_, fun g hg t => ?_,
    fun g hg g' hg' t t' a => ?_, fun l k => ?_⟩
  · rintro g hg
    obtain ⟨γ, hγ, rfl⟩ := hmap g hg
    simp only [mul_mem_orientationPreserving_iff, inv_mem_iff]
    have := hD.group_le hγ
    tauto
  · obtain ⟨γ, hγ, rfl⟩ := hmap g hg
    have e : (fun a => placed F G' (R * γ * R⁻¹) t a) =
        fun a => (linearOf R ∘ₗ linearOf γ ∘ₗ linearOf (G t)) (F.vec t a) := funext fun a => by
      rw [placed, ← LinearMap.comp_apply, ← linearOf_mul, ← linearOf_mul, ← linearOf_mul]
      simp [G', mul_assoc]
    rw [e, det_of_map, LinearMap.det_comp, LinearMap.det_comp, hdet]
    have h1 := (det_linearOf_pos_iff γ).2 (hD.group_le hγ)
    have h2 := (det_linearOf_pos_iff (G t)).2 (hD.mem t)
    nlinarith [F.det_vec_neg t, mul_pos h1 h2]
  · obtain ⟨γ, hγ, rfl⟩ := hmap g hg
    obtain ⟨γ', hγ', rfl⟩ := hmap g' hg'
    obtain ⟨z, hz, hz0, e⟩ := exists_coord hD hp hγ hγ' t t' a
    refine ⟨z, hz, hz0, ?_⟩
    rw [hconj, e, placed, ← frame_axisVector F G' t' a, hconj, frame_axisVector]
  · obtain ⟨γ, hγ, e⟩ := exists_sameFrame hD hp l k
    refine ⟨R * γ * R⁻¹, hΓ ▸ ⟨γ, hγ, rfl⟩, LinearMap.ext fun x => ?_⟩
    rw [LinearMap.comp_apply, hconj, hframe, LinearMap.comp_apply, ← e, LinearMap.comp_apply]

end FundamentalShadowLink.OneComponent

end
