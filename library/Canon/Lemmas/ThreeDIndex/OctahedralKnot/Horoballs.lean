/-
The horoball neighbourhood of the cusp of the developed octahedra.
-/
import Canon.Hyperbolic.CanonicalDecomposition
import Canon.Lemmas.Hyperbolic.CommutingPair
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.Hyperbolic.CuspidalHalfSpace
import Canon.Lemmas.KnotResurgence.IdealDeveloping.CuspLabel
import Canon.Lemmas.ThreeDIndex.OctahedralKnot.Lattice
import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# The horoball at the vertices of the developed octahedra

The complex has one cusp, so all placed null vectors at the vertices are translates of one of
them.  In the frame of an octahedron they have integral coordinates, so two different translates
of the double of this vector have a pairing of at least two, while the vectors of two meeting
closed horoballs have a pairing of at most one half.  The horoball of the doubled vector is
therefore precisely invariant under the translations that fix it, a lattice of rank two, and the
straightened tetrahedra outside these horoballs are compact.

## Main definitions

* `FundamentalShadowLink.OneComponent.cuspVector`: the vector of the horoball.

## Main results

* `FundamentalShadowLink.OneComponent.exists_cuspCoordinate`,
  `exists_cuspCoordinate_reflected`: coordinates of the horoball and of its mirror image.
* `FundamentalShadowLink.OneComponent.isEqualVolumeSystem`: it is an equal volume system.
* `FundamentalShadowLink.OneComponent.isEqualVolumeSystem_reflected`: so is its mirror image, for
  the reflected structure.
-/

noncomputable section

open Set Topology Matrix
open UpperHalfSpace (minkowskiPairing minkowskiPairing_comm minkowskiPairing_smul_left
  minkowskiPairing_smul_right minkowskiPairing_add_left minkowskiPairing_add_right
  minkowskiPairing_sub_left minkowskiPairing_sub_right minkowskiPairing_sum_left
  minkowskiPairing_self_neg)
open Hyperbolic Hyperbolic.UpperHalfSpace
open TuraevViro TuraevViro.IdealDeveloping
open scoped MatrixGroups OnePoint ComplexConjugate

namespace FundamentalShadowLink.OneComponent

/-! ### Horoballs and their vectors -/

/-- The pairing with the vector of a coordinate is half the reciprocal of the height. -/
theorem minkowskiPairing_sheetVector_smul (g : SL(2, ℂ)) (p : Hyperbolic.UpperHalfSpace) :
    minkowskiPairing (sheetVector (g • p)) (moebiusLinear g (nullVector ∞)) = 1 / (2 * p.t) := by
  rw [← moebiusLinear_sheetVector, minkowskiPairing_moebiusLinear]
  have h := planeWeight_eq (sheetVector p)
  rw [(planeWeight_sheetVector p).1] at h
  rw [eq_div_iff (by have := p.t_pos; positivity)]
  have ht : (1 / p.t) * p.t = 1 := one_div_mul_cancel p.t_pos.ne'
  rw [h] at ht
  linarith

/-- The closed horoball in terms of its vector. -/
theorem mem_closedHoroball_iff (g : SL(2, ℂ)) (p : Hyperbolic.UpperHalfSpace) :
    p ∈ closedHoroball g ↔
      minkowskiPairing (sheetVector p) (moebiusLinear g (nullVector ∞)) ≤ 1 / 2 := by
  obtain ⟨q, rfl⟩ : ∃ q, g • q = p := ⟨g⁻¹ • p, smul_inv_smul g p⟩
  rw [minkowskiPairing_sheetVector_smul, closedHoroball,
    (MulAction.injective g).mem_set_image]
  rw [mem_ofPred_eq, one_div_le_one_div (by have := q.t_pos; positivity) two_pos]
  constructor <;> intro h <;> linarith

/-- The open horoball in terms of its vector. -/
theorem mem_horoball_iff (g : SL(2, ℂ)) (p : Hyperbolic.UpperHalfSpace) :
    p ∈ horoball g ↔
      minkowskiPairing (sheetVector p) (moebiusLinear g (nullVector ∞)) < 1 / 2 := by
  obtain ⟨q, rfl⟩ : ∃ q, g • q = p := ⟨g⁻¹ • p, smul_inv_smul g p⟩
  rw [minkowskiPairing_sheetVector_smul, horoball, (MulAction.injective g).mem_set_image]
  rw [mem_ofPred_eq, one_div_lt_one_div (by have := q.t_pos; positivity) two_pos]
  constructor <;> intro h <;> linarith

/-- The pairing of two null vectors is at most twice the product of their pairings with a point
of the sheet. -/
theorem minkowskiPairing_le_two_mul {X W W' : Fin 4 → ℝ} (hX : minkowskiPairing X X = 1)
    (hW : minkowskiPairing W W = 0) (hW' : minkowskiPairing W' W' = 0)
    (ha : 0 < minkowskiPairing X W) (hb : 0 < minkowskiPairing X W') :
    minkowskiPairing W W' ≤ 2 * minkowskiPairing X W * minkowskiPairing X W' := by
  set a := minkowskiPairing X W
  set b := minkowskiPairing X W'
  set Z := b • W + a • W' - (2 * a * b) • X with hZ
  have hZX : minkowskiPairing Z X = 0 := by
    simp only [hZ, minkowskiPairing_sub_left, minkowskiPairing_add_left,
      minkowskiPairing_smul_left, hX, minkowskiPairing_comm W X, minkowskiPairing_comm W' X]
    ring
  have hZZ : minkowskiPairing Z Z = 2 * a * b * (minkowskiPairing W W' - 2 * a * b) := by
    simp only [hZ, minkowskiPairing_sub_left, minkowskiPairing_sub_right,
      minkowskiPairing_add_left, minkowskiPairing_add_right, minkowskiPairing_smul_left,
      minkowskiPairing_smul_right, hX, hW, hW', minkowskiPairing_comm W X,
      minkowskiPairing_comm W' X, minkowskiPairing_comm W' W]
    ring
  by_contra h
  push Not at h
  have hpos : 0 < minkowskiPairing Z Z := by
    rw [hZZ]
    exact mul_pos (by positivity) (sub_pos.2 h)
  rcases eq_or_ne Z 0 with e | e
  · simp [e, minkowskiPairing] at hpos
  · exact hpos.not_gt (minkowskiPairing_self_neg e (by rw [hX]; exact one_pos) hZX)

/-- A positive multiple of a null vector has a coordinate. -/
theorem exists_moebiusLinear_eq (p : OnePoint ℂ) {c : ℝ} (hc : 0 < c) :
    ∃ g : SL(2, ℂ), moebiusLinear g (nullVector ∞) = c • nullVector p := by
  obtain ⟨Q, rfl⟩ := exists_moebiusAtInfinity_infty_eq p
  obtain ⟨κ, hκ, e⟩ := exists_smul_nullVector Q ∞
  have hd : moebiusLinear (dilationMatrix (c / κ) (div_pos hc hκ)) (nullVector ∞) =
      (c / κ) • nullVector ∞ := by
    have hsq : ((√(c / κ) : ℝ) : ℂ) * (√(c / κ) : ℝ) = (c : ℂ) / κ := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_pos hc hκ).le, Complex.ofReal_div]
    refine Turnover.herm_injective ?_
    rw [herm_moebiusLinear, nullVector_infty]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dilationMatrix, Turnover.herm, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply]
    linear_combination hsq
  refine ⟨Q * dilationMatrix (c / κ) (div_pos hc hκ), ?_⟩
  rw [← linearOf_moebius, map_mul, linearOf_mul, LinearMap.comp_apply, linearOf_moebius,
    linearOf_moebius, hd, map_smul, e, smul_smul, div_mul_cancel₀ c hκ.ne']

/-- **A discrete group of complex numbers with a bounded fundamental domain has a basis of two
numbers independent over `ℝ`.** -/
theorem exists_lattice_basis {Λ : AddSubgroup ℂ} (hΛd : DiscreteTopology Λ) {R : ℝ}
    (hR : ∀ w : ℂ, ∃ l ∈ Λ, ‖w - l‖ ≤ R) :
    ∃ a ∈ Λ, ∃ b ∈ Λ, LinearIndependent ℝ ![a, b] ∧ ∀ l ∈ Λ, ∃ x y : ℤ, l = x * a + y * b := by
  let L : Submodule ℤ ℂ := Λ.toIntSubmodule
  have : DiscreteTopology L := hΛd
  have hspan : Submodule.span ℝ (L : Set ℂ) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    obtain ⟨z, hz⟩ : ∃ z, f z ≠ 0 := by
      by_contra hall
      exact hf (LinearMap.ext fun z => not_not.1 fun e => hall ⟨z, e⟩)
    obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : ℂ) R).image
      f.continuous_of_finiteDimensional).isBounded.exists_norm_le
    obtain ⟨l, hl, hlR⟩ := hR (((|B| + 1) / f z) • z)
    have hfl : f l = 0 := hker (Submodule.subset_span hl)
    have := hB _ ⟨_, (mem_closedBall_zero_iff).2 hlR, rfl⟩
    simp only [map_sub, map_smul, hfl, sub_zero, smul_eq_mul, div_mul_cancel₀ _ hz,
      Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ |B| + 1 by positivity)] at this
    linarith [le_abs_self B]
  have : IsZLattice ℝ L := ⟨hspan⟩
  have : Module.Free ℤ L := ZLattice.module_free ℝ L
  have : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  let e := Module.finBasisOfFinrankEq ℤ L
    (show Module.finrank ℤ L = 2 by rw [ZLattice.rank ℝ L, Complex.finrank_real_complex])
  refine ⟨e 0, (e 0).2, e 1, (e 1).2, ?_, fun l hl => ⟨e.repr ⟨l, hl⟩ 0, e.repr ⟨l, hl⟩ 1, ?_⟩⟩
  · have h := (e.ofZLatticeBasis ℝ L).linearIndependent
    rw [show ⇑(e.ofZLatticeBasis ℝ L) = ![(e 0 : ℂ), (e 1 : ℂ)] from funext fun i => by
      fin_cases i <;> simp] at h
    exact h
  · have h := e.sum_repr ⟨l, hl⟩
    rw [Fin.sum_univ_two] at h
    have h' := congrArg (Subtype.val : L → ℂ) h
    simpa using h'.symm

/-! ### The reflection -/

/-- The homomorphism that conjugates the entries of a matrix. -/
abbrev conjMatrix : SL(2, ℂ) →* SL(2, ℂ) := SpecialLinearGroup.map (starRingEnd ℂ)

theorem conjMatrix_conjMatrix (g : SL(2, ℂ)) : conjMatrix (conjMatrix g) = g :=
  Subtype.ext (Matrix.ext fun i j => Complex.conj_conj (g i j))

theorem reflection_smul (g : SL(2, ℂ)) (p : Hyperbolic.UpperHalfSpace) :
    reflection (g • p) = conjMatrix g • reflection p := by
  have h := DFunLike.congr_fun (reflection_mul_moebius_mul_reflection g) (reflection p)
  simp only [IsometryEquiv.mul_apply] at h
  rw [show reflection (reflection p) = p from
    DFunLike.congr_fun reflection_mul_reflection p] at h
  exact h

theorem reflection_shift (w : ℂ) (p : Hyperbolic.UpperHalfSpace) :
    reflection (shift w p) = shift (conj w) (reflection p) :=
  Hyperbolic.UpperHalfSpace.ext (by simp [shift, reflection_apply_z]) rfl

theorem image_reflection_horoball (g : SL(2, ℂ)) :
    reflection '' horoball g = horoball (conjMatrix g) := by
  have hr : ∀ p, reflection (reflection p) = p := DFunLike.congr_fun reflection_mul_reflection
  ext q
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨reflection p, hp, (reflection_smul g p).symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨g • reflection p, ⟨reflection p, hp, rfl⟩, by rw [reflection_smul, hr]⟩

theorem image_reflection_closedHoroball (g : SL(2, ℂ)) :
    reflection '' closedHoroball g = closedHoroball (conjMatrix g) := by
  have hr : ∀ p, reflection (reflection p) = p := DFunLike.congr_fun reflection_mul_reflection
  ext q
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨reflection p, hp, (reflection_smul g p).symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨g • reflection p, ⟨reflection p, hp, rfl⟩, by rw [reflection_smul, hr]⟩

/-- The reflection fixes the null vector of `∞`. -/
theorem linearOf_reflection_infty : linearOf reflection (nullVector ∞) = nullVector ∞ := by
  rw [show linearOf reflection = reflectionLinear from linearMap_ext_sheetVector fun X => by
    rw [linearOf_sheetVector, reflectionLinear_sheetVector], nullVector_infty]
  funext i
  fin_cases i <;> simp [reflectionLinear, Matrix.mulVec_diagonal]

/-- The vector of the coordinate with the conjugate entries. -/
theorem moebiusLinear_conjMatrix (g : SL(2, ℂ)) :
    moebiusLinear (conjMatrix g) (nullVector ∞) =
      linearOf reflection (moebiusLinear g (nullVector ∞)) := by
  have h : reflection * moebius g = moebius (conjMatrix g) * reflection := by
    rw [← reflection_mul_moebius_mul_reflection, mul_assoc, reflection_mul_reflection, mul_one]
  rw [← linearOf_moebius g, ← LinearMap.comp_apply (linearOf reflection), ← linearOf_mul, h,
    linearOf_mul, LinearMap.comp_apply, linearOf_reflection_infty, linearOf_moebius]

/-- The mirror image of a one-cusped equal volume system is one. -/
theorem isEqualVolumeSystem_conjMatrix {X : Type*} [TopologicalSpace X]
    {S S' : CompleteStructure X} (hΓ : S'.Γ = S.Γ.map (MulAut.conj reflection).toMonoidHom)
    {g : Fin 1 → SL(2, ℂ)} (hg : S.IsEqualVolumeSystem g) :
    S'.IsEqualVolumeSystem fun i => conjMatrix (g i) := by
  obtain ⟨⟨B, h1, h2, h3⟩, -⟩ := hg
  have hr : ∀ p, reflection (reflection p) = p := DFunLike.congr_fun reflection_mul_reflection
  have hinv : (reflection : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)⁻¹ = reflection :=
    inv_eq_of_mul_eq_one_right reflection_mul_reflection
  have hmem : ∀ {γ}, γ ∈ S.Γ → reflection * γ * reflection ∈ S'.Γ := fun {γ} hγ => by
    rw [hΓ]
    exact ⟨γ, hγ, by simp [hinv]⟩
  have hshift : ∀ {γ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace} {G : SL(2, ℂ)}
      {w : ℂ}, (∀ p, γ (G • p) = G • shift w p) →
      ∀ p, (reflection * γ * reflection) (conjMatrix G • p) = conjMatrix G • shift (conj w) p := by
    intro γ G w hw p
    have e : reflection (conjMatrix G • p) = G • reflection p := by
      rw [reflection_smul, conjMatrix_conjMatrix]
    simp only [IsometryEquiv.mul_apply]
    rw [e, hw, reflection_smul, reflection_shift, hr]
  have hind : ∀ {a b : ℂ}, LinearIndependent ℝ ![a, b] →
      LinearIndependent ℝ ![conj a, conj b] := fun {a b} h => by
    rw [LinearIndependent.pair_iff] at h ⊢
    intro x y hxy
    refine h x y ((starRingEnd ℂ).injective ?_)
    simpa [Complex.real_smul] using hxy
  let m : Fin 1 → S'.Γ := fun i => ⟨_, hmem (B.meridian i).2⟩
  let l : Fin 1 → S'.Γ := fun i => ⟨_, hmem (B.longitude i).2⟩
  have hsep : ∀ (g₀ : Fin 1 → SL(2, ℂ)) (H : SL(2, ℂ) → Set Hyperbolic.UpperHalfSpace),
      (∀ G, reflection '' H G = H (conjMatrix G)) →
      (∀ i j, ∀ γ ∈ S.Γ, (γ '' H (g₀ i) ∩ H (g₀ j)).Nonempty → i = j ∧ γ ∈ Subgroup.closure
        {(B.meridian i : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace),
          (B.longitude i : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)}) →
      ∀ i j, ∀ δ ∈ S'.Γ, (δ '' H (conjMatrix (g₀ i)) ∩ H (conjMatrix (g₀ j))).Nonempty →
        i = j ∧ δ ∈ Subgroup.closure
          {(m i : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace),
            (l i : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)} := by
    intro g₀ H hH h i j δ hδ hne
    rw [hΓ] at hδ
    obtain ⟨γ, hγ, rfl⟩ := hδ
    rw [← hH, ← hH] at hne
    obtain ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, q, hq, hqe⟩ := hne
    have hqe' : γ p = q := by
      have e := congrArg reflection hqe
      simp [hinv, IsometryEquiv.mul_apply, hr] at e
      exact e.symm
    obtain ⟨hij, hcl⟩ := h i j γ hγ ⟨q, ⟨p, hp, hqe'⟩, hq⟩
    refine ⟨hij, ?_⟩
    have := Subgroup.mem_map_of_mem (MulAut.conj reflection).toMonoidHom hcl
    rw [MonoidHom.map_closure, image_pair] at this
    simpa [m, l, hinv] using this
  have hcov : ∀ (g₀ : Fin 1 → SL(2, ℂ)), (∃ K : Set Hyperbolic.UpperHalfSpace, IsCompact K ∧
        ∀ p, ∃ γ ∈ S.Γ, γ p ∈ K ∪ ⋃ i, horoball (g₀ i)) →
      ∃ K : Set Hyperbolic.UpperHalfSpace, IsCompact K ∧
        ∀ p, ∃ γ ∈ S'.Γ, γ p ∈ K ∪ ⋃ i, horoball (conjMatrix (g₀ i)) := by
    rintro g₀ ⟨K, hK, h⟩
    refine ⟨reflection '' K, hK.image reflection.continuous, fun p => ?_⟩
    obtain ⟨γ, hγ, hp⟩ := h (reflection p)
    refine ⟨_, hmem hγ, hp.imp (fun e => mem_image_of_mem _ e) fun e => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 e
    exact mem_iUnion.2 ⟨i, image_reflection_horoball (g₀ i) ▸ mem_image_of_mem _ hi⟩
  have hB : S'.IsCuspBasis m l := by
    obtain ⟨g₀, a, b, hab, hm, hl, hs, hc⟩ := B.isCuspBasis
    exact ⟨fun i => conjMatrix (g₀ i), fun i => conj (a i), fun i => conj (b i),
      fun i => hind (hab i), fun i => hshift (hm i), fun i => hshift (hl i),
      hsep g₀ horoball image_reflection_horoball hs, hcov g₀ hc⟩
  refine ⟨⟨⟨m, l, hB⟩, fun i => ?_, hsep g closedHoroball image_reflection_closedHoroball h2,
    hcov g h3⟩, fun i j => by rw [Subsingleton.elim i j]⟩
  obtain ⟨a, b, hab, hm, hl⟩ := h1 i
  exact ⟨_, _, hind hab, hshift hm, hshift hl⟩

/-! ### The cusp of the octahedra -/

/-- The vector of the horoball: twice a placed null vector. -/
def cuspVector (F : FittedDecoration triangulation fun _ => (1 + Complex.I) / 2)
    (G : triangulation.Tet → Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) :
    Fin 4 → ℝ :=
  (2 : ℝ) • linearOf (G (false, 0)) (F.vec (false, 0) 0)

variable {F : FittedDecoration triangulation fun _ => (1 + Complex.I) / 2}
  {S : CompleteStructure (InteriorSpace triangulation)}
  {G : triangulation.Tet → Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}

variable (hD : IsDevelopment isOrientedIdeal.1 F S G)
include hD

/-- The horoball has a coordinate. -/
theorem exists_cuspCoordinate :
    ∃ g : SL(2, ℂ), moebiusLinear g (nullVector ∞) = cuspVector F G := by
  obtain ⟨A, hA⟩ := hD.mem (false, 0)
  obtain ⟨κ, hκ, e⟩ :=
    exists_smul_nullVector A (GluedTetrahedra.idealVertices ((1 + Complex.I) / 2) 0)
  obtain ⟨g, hg⟩ := exists_moebiusLinear_eq
    (moebiusAtInfinity A (GluedTetrahedra.idealVertices ((1 + Complex.I) / 2) 0))
    (mul_pos two_pos (mul_pos (F.scale_pos (false, 0) 0) hκ))
  refine ⟨g, hg.trans ?_⟩
  rw [cuspVector, ← hA, linearOf_moebius, FittedDecoration.vec, map_smul, e, smul_smul, smul_smul,
    mul_assoc]

/-- The mirror image of the horoball has a coordinate. -/
theorem exists_cuspCoordinate_reflected :
    ∃ g : SL(2, ℂ), moebiusLinear g (nullVector ∞) = linearOf reflection (cuspVector F G) := by
  obtain ⟨g, hg⟩ := exists_cuspCoordinate hD
  exact ⟨conjMatrix g, by rw [moebiusLinear_conjMatrix, hg]⟩

/-- Every vertex is carried onto the first one. -/
theorem exists_carry_first (t : Bool × Fin 4) (a : Fin 4) :
    ∃ k ∈ S.Γ, linearOf (k * G t) (F.vec t a) = linearOf (G (false, 0)) (F.vec (false, 0) 0) :=
  hD.isPlacement.exists_carry isOrientedIdeal.2 (Subsingleton.elim _ _)

omit hD in
/-- A placed point at a vertex at `∞` lies horizontally within a bound. -/
theorem norm_horizontalPoint_le {V : Fin 4 → Fin 4 → ℝ} {w : Fin 4 → ℝ} {R : ℝ}
    (hw : ∀ b, 0 ≤ w b) (hden : 0 < ∑ b, w b * planeWeight (V b))
    (hR : ∀ b, ‖planeMoment (V b)‖ ≤ R * planeWeight (V b)) : ‖horizontalPoint V w‖ ≤ R := by
  rw [horizontalPoint, norm_div, Complex.norm_real, Real.norm_of_nonneg hden.le,
    div_le_iff₀ hden, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw b)]
  calc w b * ‖planeMoment (V b)‖ ≤ w b * (R * planeWeight (V b)) :=
        mul_le_mul_of_nonneg_left (hR b) (hw b)
    _ = _ := by ring

/-- **The translations of a development with the vertex at `∞` are cocompact.** -/
theorem exists_near_translation {c : ℝ} (hc : 0 < c)
    (hU : linearOf (G (false, 0)) (F.vec (false, 0) 0) = c • nullVector ∞) :
    ∃ R : ℝ, ∀ w : ℂ, ∃ l ∈ translationLattice S, ‖w - l‖ ≤ R := by
  obtain ⟨H₀, hH₀, hlab⟩ := hD.exists_isCollarLabel isOrientedIdeal hc hU
  choose k hk hkU using fun t a => exists_carry_first hD t a
  have hka : ∀ t a, linearOf (k t a * G t) (F.vec t a) = c • nullVector ∞ :=
    fun t a => (hkU t a).trans hU
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ x : (Bool × Fin 4) × Fin 4 × Fin 4,
      ‖planeMoment (linearOf (k x.1 x.2.1 * G x.1) (F.vec x.1 x.2.2))‖ /
        planeWeight (linearOf (k x.1 x.2.1 * G x.1) (F.vec x.1 x.2.2)) ≤ R :=
    Finite.exists_le _
  refine ⟨R, fun w => ?_⟩
  have hH : H₀ < H₀ + 1 := lt_add_one H₀
  obtain ⟨γ, hγ, t, x, a, -, hX, -, hγU⟩ :=
    hlab (Hyperbolic.UpperHalfSpace.mk w (H₀ + 1) (hH₀.trans hH)) hH
  have hfix : linearOf (γ * (k t a)⁻¹) (c • nullVector ∞) = c • nullVector ∞ := by
    rw [← hka t a, ← LinearMap.comp_apply, ← linearOf_mul, mul_assoc, inv_mul_cancel_left, hγU,
      hka]
  obtain ⟨l, hl, el⟩ := exists_translation_eq S hD.group_le
    (S.Γ.mul_mem hγ (S.Γ.inv_mem (hk t a))) hc.ne' hfix
  refine ⟨l, hl, ?_⟩
  have e : translation l ((k t a * G t) (straighten (F.isDecoration t) x)) =
      Hyperbolic.UpperHalfSpace.mk w (H₀ + 1) (hH₀.trans hH) := by
    rw [← hX, ← el]
    simp [IsometryEquiv.mul_apply]
  have ew := congrArg Hyperbolic.UpperHalfSpace.z e
  rw [(IdealDeveloping.translation_apply _ _).1, straighten_z] at ew
  rw [show w - l = horizontalPoint (fun b => linearOf (k t a * G t) (F.vec t b)) (weight x) from
    sub_eq_of_eq_add (Eq.symm ew)]
  obtain ⟨b₀, hb₀, hb₀'⟩ : ∃ b ≠ a, 0 < weight x b := by
    obtain ⟨b, d, hbd, hb, hd⟩ := exists_two_weight_pos x
    rcases eq_or_ne b a with rfl | e'
    · exact ⟨d, hbd.symm, hd⟩
    · exact ⟨b, e', hb⟩
  refine norm_horizontalPoint_le (weight_nonneg x)
    (sum_planeWeight_pos hc (hka t a) (weight_nonneg x) hb₀ hb₀') fun b => ?_
  rcases eq_or_ne b a with rfl | hb
  · simp [hka, planeWeight_infty, planeMoment_infty]
  · exact (div_le_iff₀ (planeWeight_pos hc (hka t a) hb)).1 (hR (t, a, b))

/-- The translations that fix the horoball: a discrete lattice with bounded fundamental domain,
which gives all elements of the group that fix its vector. -/
theorem exists_cuspLattice {g : SL(2, ℂ)}
    (hg : moebiusLinear g (nullVector ∞) = cuspVector F G) :
    ∃ Λ : AddSubgroup ℂ, DiscreteTopology Λ ∧
      (∀ l ∈ Λ, moebius g * translation l * (moebius g)⁻¹ ∈ S.Γ) ∧
      (∀ γ ∈ S.Γ, linearOf γ (cuspVector F G) = cuspVector F G →
        ∃ l ∈ Λ, γ = moebius g * translation l * (moebius g)⁻¹) ∧
      ∃ R : ℝ, ∀ w : ℂ, ∃ l ∈ Λ, ‖w - l‖ ≤ R := by
  obtain ⟨S', hΓ, -, hproj⟩ := exists_conjugate_structure S (moebius g⁻¹)
  have hmem : ∀ {γ}, γ ∈ S'.Γ ↔ moebius g * γ * (moebius g)⁻¹ ∈ S.Γ := fun {γ} => by
    rw [hΓ, Subgroup.mem_map_equiv, MulAut.conj_symm_apply, map_inv, inv_inv]
  have hS' : S'.Γ ≤ orientationPreserving := by
    rw [hΓ]
    rintro _ ⟨γ, hγ, rfl⟩
    exact mul_mem (mul_mem ⟨_, rfl⟩ (hD.group_le hγ)) (inv_mem ⟨_, rfl⟩)
  have hD' : IsDevelopment isOrientedIdeal.1 F S' fun t => moebius g⁻¹ * G t :=
    ⟨fun t x => (hproj _).trans (hD.isPlacement t x), hS', fun t => mul_mem ⟨_, rfl⟩ (hD.mem t)⟩
  have hU : linearOf (moebius g⁻¹ * G (false, 0)) (F.vec (false, 0) 0) =
      (1 / 2 : ℝ) • nullVector ∞ := by
    refine linearOf_injective (moebius g) ?_
    rw [← LinearMap.comp_apply, ← linearOf_mul, map_inv, mul_inv_cancel_left, map_smul,
      linearOf_moebius, hg, cuspVector, smul_smul]
    norm_num
  refine ⟨translationLattice S', discreteTopology_translationLattice S',
    fun l hl => hmem.1 hl, fun γ hγ hfix => ?_,
    exists_near_translation hD' (by norm_num : (0 : ℝ) < 1 / 2) hU⟩
  have hγ' : (moebius g)⁻¹ * γ * moebius g ∈ S'.Γ := hmem.2 (by simpa [mul_assoc] using hγ)
  have h1 : linearOf ((moebius g)⁻¹ * γ * moebius g) ((1 : ℝ) • nullVector ∞) =
      (1 : ℝ) • nullVector ∞ := by
    rw [one_smul]
    refine linearOf_injective (moebius g) ?_
    rw [← LinearMap.comp_apply, ← linearOf_mul, ← mul_assoc, mul_inv_cancel_left, linearOf_mul,
      LinearMap.comp_apply, linearOf_moebius, hg, hfix]
  obtain ⟨l, hl, e⟩ := exists_translation_eq S' hS' hγ' one_ne_zero h1
  exact ⟨l, hl, by rw [← e]; group⟩

variable (hp : ∀ t a b, minkowskiPairing (F.vec t a) (F.vec t b) =
    Octahedron.octPairing (strands t a) (strands t b))
include hp

/-- A translate of the first vertex vector that pairs to less than one half with it is equal to
it. -/
theorem linearOf_eq_of_pairing_lt
    {γ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace} (hγ : γ ∈ S.Γ)
    (h : minkowskiPairing (linearOf γ (linearOf (G (false, 0)) (F.vec (false, 0) 0)))
        (linearOf (G (false, 0)) (F.vec (false, 0) 0)) < 1 / 2) :
    linearOf γ (linearOf (G (false, 0)) (F.vec (false, 0) 0)) =
      linearOf (G (false, 0)) (F.vec (false, 0) 0) := by
  set V := linearOf (G (false, 0)) (F.vec (false, 0) 0)
  have hV : frame F G (false, 0) (fun i => (intVertex 0 i : ℝ)) = V := by
    have := frame_axisVector F G (false, 0) 0
    rwa [show label (false, 0) 0 = 0 from by decide] at this
  have hV0 : 0 < V 0 := by
    simpa [linearOf_one, V] using placedVector_zero_pos hD S.Γ.one_mem (false, 0) 0
  -- a translate pairing to less than one half is a multiple by a natural number
  have key : ∀ δ ∈ S.Γ, minkowskiPairing (linearOf δ V) V < 1 / 2 →
      ∃ n : ℤ, 0 < n ∧ linearOf δ V = (n : ℝ) • V := by
    intro δ hδ hlt
    obtain ⟨z, hzz, hz0, hz⟩ := exists_coord hD hp S.Γ.one_mem hδ (false, 0) (false, 0) 0
    rw [linearOf_one, LinearMap.id_apply] at hz
    rw [← hz, ← hV, minkowskiPairing_frame hp, minkowskiPairing_intCast] at hlt
    have h1 : intPairing z (intVertex 0) ≤ 0 := by
      have : (intPairing z (intVertex 0) : ℝ) < (1 : ℤ) := by push_cast; linarith
      have := Int.cast_lt.1 this
      omega
    have hzr : z = z 0 • intVertex 0 := by
      simp [intPairing, intVertex] at h1 hzz
      have e1 : z 0 = z 1 := by nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
      have e2 : z 2 = 0 := by nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
      have e3 : z 3 = 0 := by nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
      funext i
      fin_cases i <;> simp [intVertex, ← e1, e2, e3]
    refine ⟨z 0, hz0, ?_⟩
    rw [← hz, ← hV, ← map_smul]
    congr 1
    funext i
    conv_lhs => rw [hzr]
    simp
  obtain ⟨n, hn, e⟩ := key γ hγ h
  obtain ⟨m, hm, e'⟩ := key γ⁻¹ (S.Γ.inv_mem hγ) (by
    rw [← minkowskiPairing_linearOf γ, ← LinearMap.comp_apply, ← linearOf_mul, mul_inv_cancel,
      linearOf_one, LinearMap.id_apply, minkowskiPairing_comm]
    exact h)
  have h1 : ((n : ℝ) * m) • V = V := by
    conv_rhs => rw [← LinearMap.id_apply (R := ℝ) V, ← linearOf_one, ← inv_mul_cancel γ,
      linearOf_mul, LinearMap.comp_apply, e, map_smul, e', smul_smul]
  have hnm : (n : ℝ) * m = 1 := by
    have := congrFun h1 0
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact (mul_eq_right₀ hV0.ne').1 this
  have : n = 1 := Int.eq_one_of_mul_eq_one_right hn.le (by exact_mod_cast hnm)
  rw [e, this, Int.cast_one, one_smul]

omit hD in
/-- A point of a straightened tetrahedron near a vertex lies deep in its horoball. -/
theorem pairing_straighten_lt (t : Bool × Fin 4) {x : OpenTruncated} {a : Fin 4}
    (ha : 397 / 600 < x.1 a) :
    minkowskiPairing (sheetVector (straighten (F.isDecoration t) x)) (F.vec t a) < 1 / 4 := by
  set w := weight x
  set C := combination (F.vec t) x
  have hP : ∀ b d, 0 ≤ minkowskiPairing (F.vec t b) (F.vec t d) ∧
      minkowskiPairing (F.vec t b) (F.vec t d) ≤ 1 := fun b d => by
    rw [hp, Octahedron.octPairing]
    split_ifs <;> norm_num
  have hPa : minkowskiPairing (F.vec t a) (F.vec t a) = 0 := by
    rw [hp, Octahedron.octPairing, if_pos rfl]
  have hw : ∀ b, 0 ≤ w b := weight_nonneg x
  have hC : ∀ y, minkowskiPairing C y = ∑ b, w b * minkowskiPairing (F.vec t b) y := fun y => by
    simp only [C, combination, minkowskiPairing_sum_left, minkowskiPairing_smul_left, w]
  set s := minkowskiPairing C (F.vec t a) with hs
  have hsum : s = ∑ b ∈ Finset.univ.erase a, w b * minkowskiPairing (F.vec t b) (F.vec t a) := by
    rw [hs, hC, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), hPa, mul_zero, zero_add]
  have hs0 : 0 ≤ s := hsum ▸ Finset.sum_nonneg fun b _ => mul_nonneg (hw b) (hP b a).1
  have hs9 : s ≤ 9 := by
    have h3 : ∀ b ∈ Finset.univ.erase a, w b * minkowskiPairing (F.vec t b) (F.vec t a) ≤ 3 := by
      intro b hb
      have hx : x.1 b + x.1 a ≤ 1 := by
        rw [← Finset.sum_pair (Finset.ne_of_mem_erase hb)]
        exact (Finset.sum_le_univ_sum_of_nonneg (fun d => x.2.1.1 d)).trans_eq x.2.1.2
      refine (mul_le_of_le_one_right (hw b) (hP b a).2).trans ?_
      show x.1 b / (2 / 3 - x.1 b) ≤ 3
      rw [div_le_iff₀ (by linarith)]
      linarith
    have := Finset.sum_le_card_nsmul _ _ _ h3
    rw [← hsum, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
      Fintype.card_fin] at this
    norm_num at this
    linarith
  have hwa : 100 ≤ w a := by
    show 100 ≤ x.1 a / (2 / 3 - x.1 a)
    rw [le_div_iff₀ (by linarith [x.2.2 a])]
    linarith
  have hB : 2 * w a * s ≤ minkowskiPairing C C := by
    have h1 : ∀ b, w a * minkowskiPairing (F.vec t a) (F.vec t b) ≤
        minkowskiPairing C (F.vec t b) := fun b => by
      rw [hC]
      exact Finset.single_le_sum (f := fun d => w d * minkowskiPairing (F.vec t d) (F.vec t b))
        (fun d _ => mul_nonneg (hw d) (hP d b).1) (Finset.mem_univ a)
    rw [hC, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), minkowskiPairing_comm (F.vec t a) C,
      ← hs]
    have h2 : w a * s ≤ ∑ b ∈ Finset.univ.erase a, w b * minkowskiPairing (F.vec t b) C := by
      rw [hsum, Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      rw [minkowskiPairing_comm (F.vec t b) C, minkowskiPairing_comm (F.vec t b) (F.vec t a),
        mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h1 b) (hw b)
    linarith
  have hpos := combination_sq_pos (F.isDecoration t) x
  rw [sheetVector_straighten, minkowskiPairing_smul_left, inv_mul_lt_iff₀ (Real.sqrt_pos.2 hpos)]
  show s < √(minkowskiPairing C C) * (1 / 4)
  rw [← div_lt_iff₀ (by norm_num : (0 : ℝ) < 1 / 4), Real.lt_sqrt (by positivity)]
  rcases hs0.eq_or_lt with e | e
  · rw [← e, zero_div, zero_pow two_ne_zero]
    exact hpos
  · nlinarith [mul_le_mul_of_nonneg_right hs9 e.le, mul_le_mul_of_nonneg_right hwa e.le]

/-- Away from the horoballs the translates of a compact set cover space. -/
theorem exists_compact_cover {g : SL(2, ℂ)}
    (hg : moebiusLinear g (nullVector ∞) = cuspVector F G) :
    ∃ K : Set Hyperbolic.UpperHalfSpace, IsCompact K ∧
      ∀ p, ∃ γ ∈ S.Γ, γ p ∈ K ∪ horoball g := by
  refine ⟨⋃ t : Bool × Fin 4, (fun x => G t (straighten (F.isDecoration t) x)) ''
    {x : OpenTruncated | ∀ a, x.1 a ≤ 397 / 600}, isCompact_iUnion fun t => ?_, fun p => ?_⟩
  · refine IsCompact.image ?_ ((G t).continuous.comp (continuous_straighten _))
    rw [IsInducing.subtypeVal.isCompact_iff]
    have e : Subtype.val '' {x : OpenTruncated | ∀ a, x.1 a ≤ 397 / 600} =
        stdSimplex ℝ (Fin 4) ∩ {p | ∀ a, p a ≤ 397 / 600} := by
      ext q
      refine ⟨?_, fun hq => ⟨⟨q, hq.1, fun a => (hq.2 a).trans_lt (by norm_num)⟩, hq.2, rfl⟩⟩
      rintro ⟨x, hx, rfl⟩
      exact ⟨x.2.1, hx⟩
    rw [e]
    refine (isCompact_stdSimplex ℝ (Fin 4)).inter_right ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_le (continuous_apply a) continuous_const
  · obtain ⟨γ, hγ, t, x, rfl⟩ := exists_translate hD.isPlacement p
    by_cases hx : ∀ a, x.1 a ≤ 397 / 600
    · exact ⟨γ⁻¹, S.Γ.inv_mem hγ, Or.inl (mem_iUnion.2 ⟨t, x, hx, by
        rw [IsometryEquiv.inv_apply_self]⟩)⟩
    push Not at hx
    obtain ⟨a, ha⟩ := hx
    obtain ⟨k, hk, hkV⟩ := exists_carry_first hD t a
    refine ⟨k * γ⁻¹, S.Γ.mul_mem hk (S.Γ.inv_mem hγ), Or.inr ?_⟩
    rw [mem_horoball_iff, hg, cuspVector, minkowskiPairing_smul_right, IsometryEquiv.mul_apply,
      IsometryEquiv.inv_apply_self, ← hkV, ← IsometryEquiv.mul_apply, ← linearOf_sheetVector,
      minkowskiPairing_linearOf]
    linarith [pairing_straighten_lt hp t ha]

/-- An element of the group that maps a point of the closed horoball into it fixes its vector. -/
theorem linearOf_eq_of_meets {g : SL(2, ℂ)}
    (hg : moebiusLinear g (nullVector ∞) = cuspVector F G)
    {γ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace} (hγ : γ ∈ S.Γ)
    (hne : (γ '' closedHoroball g ∩ closedHoroball g).Nonempty) :
    linearOf γ (cuspVector F G) = cuspVector F G := by
  obtain ⟨_, ⟨q, hq, rfl⟩, hγq⟩ := hne
  rw [mem_closedHoroball_iff, hg] at hq hγq
  rw [← minkowskiPairing_linearOf γ, linearOf_sheetVector] at hq
  have hW : minkowskiPairing (cuspVector F G) (cuspVector F G) = 0 := by
    rw [← hg, minkowskiPairing_moebiusLinear, minkowskiPairing_nullVector_self]
  have hpos : ∀ r, 0 < minkowskiPairing (sheetVector r) (cuspVector F G) := fun r => by
    obtain ⟨r', rfl⟩ : ∃ r', g • r' = r := ⟨g⁻¹ • r, smul_inv_smul g r⟩
    rw [← hg, minkowskiPairing_sheetVector_smul]
    have := r'.t_pos
    positivity
  have hb0 : 0 < minkowskiPairing (sheetVector (γ q)) (linearOf γ (cuspVector F G)) := by
    rw [← linearOf_sheetVector, minkowskiPairing_linearOf]
    exact hpos q
  have hle := minkowskiPairing_le_two_mul (sheetVector_self (γ q))
    (show minkowskiPairing (linearOf γ (cuspVector F G)) (linearOf γ (cuspVector F G)) = 0 by
      rw [minkowskiPairing_linearOf, hW]) hW hb0 (hpos _)
  have hlt : minkowskiPairing (linearOf γ (linearOf (G (false, 0)) (F.vec (false, 0) 0)))
      (linearOf (G (false, 0)) (F.vec (false, 0) 0)) < 1 / 2 := by
    have h4 : minkowskiPairing (linearOf γ (cuspVector F G)) (cuspVector F G) ≤ 1 / 2 :=
      hle.trans (by nlinarith [hpos (γ q)])
    simp only [cuspVector, map_smul, minkowskiPairing_smul_left,
      minkowskiPairing_smul_right] at h4
    linarith
  rw [cuspVector, map_smul, linearOf_eq_of_pairing_lt hD hp hγ hlt]

/-- **The horoball of the doubled vertex vector is an equal volume system.** -/
theorem isEqualVolumeSystem {g : SL(2, ℂ)}
    (hg : moebiusLinear g (nullVector ∞) = cuspVector F G) :
    S.IsEqualVolumeSystem fun _ : Fin 1 => g := by
  obtain ⟨Λ, hΛd, hΛ, hstab, R, hR⟩ := exists_cuspLattice hD hg
  obtain ⟨a, ha, b, hb, hab, hcomb⟩ := exists_lattice_basis hΛd hR
  set m : S.Γ := ⟨_, hΛ a ha⟩
  set l : S.Γ := ⟨_, hΛ b hb⟩
  have hshift : ∀ (w : ℂ) (p : Hyperbolic.UpperHalfSpace),
      (moebius g * translation w * (moebius g)⁻¹) (g • p) = g • shift w p := fun w p => by
    show moebius g (translation w ((moebius g)⁻¹ (moebius g p))) = _
    rw [show (moebius g)⁻¹ (moebius g p) = p from (moebius g).symm_apply_apply p]
    rfl
  have hsep : ∀ γ ∈ S.Γ, (γ '' closedHoroball g ∩ closedHoroball g).Nonempty →
      γ ∈ Subgroup.closure {(m : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace),
        (l : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)} := by
    intro γ hγ hne
    have hfix := linearOf_eq_of_meets hD hp hg hγ hne
    obtain ⟨w, hw, rfl⟩ := hstab γ hγ hfix
    obtain ⟨x, y, rfl⟩ := hcomb w hw
    have : moebius g * translation (x * a + y * b) * (moebius g)⁻¹ =
        (m : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) ^ x *
          (l : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) ^ y := by
      show _ = (moebius g * translation a * (moebius g)⁻¹) ^ x *
        (moebius g * translation b * (moebius g)⁻¹) ^ y
      rw [conj_zpow, conj_zpow, translation_zpow, translation_zpow, translation_add]
      group
    rw [this]
    have hm' := Subgroup.subset_closure (k := {(m : Hyperbolic.UpperHalfSpace ≃ᵢ _),
      (l : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)}) (mem_insert _ _)
    have hl' := Subgroup.subset_closure (k := {(m : Hyperbolic.UpperHalfSpace ≃ᵢ _),
      (l : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)})
      (mem_insert_of_mem _ (mem_singleton _))
    exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ hm' x) (Subgroup.zpow_mem _ hl' y)
  have hcov : ∃ K : Set Hyperbolic.UpperHalfSpace, IsCompact K ∧
      ∀ p, ∃ γ ∈ S.Γ, γ p ∈ K ∪ ⋃ _ : Fin 1, horoball g := by
    simpa only [iUnion_const] using exists_compact_cover hD hp hg
  have hsub : horoball g ⊆ closedHoroball g :=
    image_mono fun p (hp : 1 < p.t) => show 1 ≤ p.t from hp.le
  have hB : S.IsCuspBasis (fun _ : Fin 1 => m) (fun _ => l) :=
    ⟨fun _ => g, fun _ => a, fun _ => b, fun _ => hab, fun _ => hshift a, fun _ => hshift b,
      fun i j γ hγ hne => ⟨Subsingleton.elim i j, hsep γ hγ (hne.mono
        (inter_subset_inter (image_mono hsub) hsub))⟩, hcov⟩
  exact ⟨⟨⟨_, _, hB⟩, fun _ => ⟨a, b, hab, hshift a, hshift b⟩,
    fun i j γ hγ hne => ⟨Subsingleton.elim i j, hsep γ hγ hne⟩, hcov⟩, fun _ _ => rfl⟩

/-- **The mirror image of the horoball is an equal volume system of the reflected structure.** -/
theorem isEqualVolumeSystem_reflected {S' : CompleteStructure (InteriorSpace triangulation)}
    (hΓ : S'.Γ = S.Γ.map (MulAut.conj reflection).toMonoidHom) {g : SL(2, ℂ)}
    (hg : moebiusLinear g (nullVector ∞) = linearOf reflection (cuspVector F G)) :
    S'.IsEqualVolumeSystem fun _ : Fin 1 => g := by
  have h : moebiusLinear (conjMatrix g) (nullVector ∞) = cuspVector F G := by
    rw [moebiusLinear_conjMatrix, hg, ← LinearMap.comp_apply, ← linearOf_mul,
      reflection_mul_reflection, linearOf_one, LinearMap.id_apply]
  have := isEqualVolumeSystem_conjMatrix hΓ (isEqualVolumeSystem hD hp h)
  simpa only [conjMatrix_conjMatrix] using this

end FundamentalShadowLink.OneComponent

end
