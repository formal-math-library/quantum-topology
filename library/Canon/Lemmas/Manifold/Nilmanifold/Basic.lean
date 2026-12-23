import Canon.Lemmas.Manifold.Nilmanifold.Frame
import Canon.Lemmas.Manifold.Orientation.EuclideanDet
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold.QuotientManifold
import Mathlib.Algebra.Group.MinimalAxioms

/-!
# The Heisenberg nilmanifold

The quotient of the Heisenberg group `ℝ³` by the left translations by the triples of integers: a
closed three-manifold, a circle bundle over the torus.

## Main definitions

* `Manifold.Nilmanifold.Lattice`: the integral Heisenberg group, acting on `ℝ³` by the left
  translations `Manifold.Nilmanifold.translate`.
* `Manifold.Nilmanifold`: the nilmanifold, compact and Hausdorff, with instances
  `ChartedSpace (EuclideanSpace ℝ (Fin 3))` and `IsManifold (𝓡 3) ∞`.
* `Manifold.Nilmanifold.proj`: the projection from `ℝ³`.
* `Manifold.Nilmanifold.orientation`: the orientation to which the projection carries the standard
  orientation of `ℝ³`.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- Euclidean space of dimension three. -/
private abbrev V : Type := EuclideanSpace ℝ (Fin 3)

namespace Nilmanifold

/-- The integral Heisenberg group: the triples of integers with the product
`(k, l, m) (k', l', m') = (k + k', l + l', m + m' + k l')`. -/
@[ext]
structure Lattice where
  /-- The first entry. -/
  fst : ℤ
  /-- The second entry. -/
  snd : ℤ
  /-- The third entry. -/
  thd : ℤ

namespace Lattice

instance : One Lattice := ⟨⟨0, 0, 0⟩⟩

instance : Mul Lattice :=
  ⟨fun g h => ⟨g.fst + h.fst, g.snd + h.snd, g.thd + h.thd + g.fst * h.snd⟩⟩

instance : Inv Lattice := ⟨fun g => ⟨-g.fst, -g.snd, -g.thd + g.fst * g.snd⟩⟩

instance : Group Lattice :=
  Group.ofLeftAxioms
    (fun a b c => by
      ext
      · exact add_assoc _ _ _
      · exact add_assoc _ _ _
      · change a.thd + b.thd + a.fst * b.snd + c.thd + (a.fst + b.fst) * c.snd =
          a.thd + (b.thd + c.thd + b.fst * c.snd) + a.fst * (b.snd + c.snd)
        ring)
    (fun a => by
      ext
      · exact zero_add _
      · exact zero_add _
      · change 0 + a.thd + 0 * a.snd = a.thd
        ring)
    (fun a => by
      ext
      · exact neg_add_cancel _
      · exact neg_add_cancel _
      · change -a.thd + a.fst * a.snd + a.thd + -a.fst * a.snd = 0
        ring)

instance : MulAction Lattice V where
  smul g p := translate g.fst g.snd g.thd p
  one_smul p := by
    change translate ((0 : ℤ) : ℝ) ((0 : ℤ) : ℝ) ((0 : ℤ) : ℝ) p = p
    ext i
    fin_cases i <;> simp [translate]
  mul_smul g h p := by
    change translate ((g.fst + h.fst : ℤ) : ℝ) ((g.snd + h.snd : ℤ) : ℝ)
      ((g.thd + h.thd + g.fst * h.snd : ℤ) : ℝ) p =
        translate g.fst g.snd g.thd (translate h.fst h.snd h.thd p)
    ext i
    fin_cases i <;> simp [translate] <;> ring

/-- The lattice acts by left translations. -/
theorem smul_eq (g : Lattice) (p : V) : g • p = translate g.fst g.snd g.thd p :=
  rfl

/-- The lattice acts smoothly. -/
theorem contDiff_smul (g : Lattice) : ContDiff ℝ ∞ fun p : V => g • p := by
  have h : (fun p : V => g • p) = fun p => translateDeriv g.fst p + !₂[(g.fst : ℝ), g.snd, g.thd] :=
    funext (translate_eq _ _ _)
  rw [h]
  exact (translateDeriv _).contDiff.add contDiff_const

instance : ContinuousConstSMul Lattice V := ⟨fun g => g.contDiff_smul.continuous⟩

instance : IsCancelSMul Lattice V where
  left_cancel' g p q h := by
    have := congrArg (g⁻¹ • ·) h
    simpa using this
  right_cancel' g h p hgh := by
    have h0 := congrArg (fun q : V => q 0) hgh
    have h1 := congrArg (fun q : V => q 1) hgh
    have h2 := congrArg (fun q : V => q 2) hgh
    simp only [smul_eq, translate] at h0 h1 h2
    have e0 : g.fst = h.fst := by simpa using h0
    have e1 : g.snd = h.snd := by simpa using h1
    refine Lattice.ext e0 e1 ?_
    simpa [e0] using h2

instance : ProperlyDiscontinuousSMul Lattice V where
  finite_disjoint_inter_image {K L} hK hL := by
    obtain ⟨C, hC⟩ := (hK.union hL).isBounded.exists_norm_le
    have hC' : ∀ p ∈ K ∪ L, ∀ i, |p i| ≤ C := fun p hp i =>
      (PiLp.norm_apply_le p i).trans (hC p hp)
    obtain ⟨N, hN⟩ := exists_nat_ge (2 * C + 2 * C * C)
    refine ((finite_Icc (-(N : ℤ)) N).prod ((finite_Icc (-(N : ℤ)) N).prod
      (finite_Icc (-(N : ℤ)) N))).preimage (f := fun g : Lattice => (g.fst, g.snd, g.thd))
      (fun g _ h _ hgh => ?_) |>.subset ?_
    · simpa [Lattice.ext_iff] using hgh
    · rintro g ⟨_, ⟨p, hp, rfl⟩, hq⟩
      have hp' := hC' p (Or.inl hp)
      have hq' := hC' _ (Or.inr hq)
      have hC0 : 0 ≤ C := (abs_nonneg _).trans (hp' 0)
      have h0 : |p 0 + g.fst| ≤ C := hq' 0
      have h1 : |p 1 + g.snd| ≤ C := hq' 1
      have h2 : |p 2 + g.thd + g.fst * p 1| ≤ C := hq' 2
      have e0 : |(g.fst : ℝ)| ≤ 2 * C := by
        have := abs_sub (p 0 + g.fst) (p 0)
        rw [add_sub_cancel_left] at this
        linarith [hp' 0]
      have e1 : |(g.snd : ℝ)| ≤ 2 * C := by
        have := abs_sub (p 1 + g.snd) (p 1)
        rw [add_sub_cancel_left] at this
        linarith [hp' 1]
      have e2 : |(g.thd : ℝ)| ≤ 2 * C + 2 * C * C := by
        have h3 : |(g.fst : ℝ) * p 1| ≤ 2 * C * C := by
          rw [abs_mul]
          exact mul_le_mul e0 (hp' 1) (abs_nonneg _) (by linarith)
        have h4 := abs_sub (p 2 + g.thd + g.fst * p 1) (p 2 + g.fst * p 1)
        have h5 := abs_add_le (p 2) (g.fst * p 1)
        rw [show p 2 + g.thd + g.fst * p 1 - (p 2 + g.fst * p 1) = g.thd by ring] at h4
        linarith [hp' 2]
      have key : ∀ k : ℤ, |(k : ℝ)| ≤ 2 * C + 2 * C * C → k ∈ Icc (-(N : ℤ)) N := fun k hk => by
        have h := abs_le.1 (hk.trans hN)
        exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
      have hCC : 0 ≤ 2 * C * C := by positivity
      exact ⟨key _ (by linarith), key _ (by linarith), key _ e2⟩

/-- Every point of `ℝ³` is carried into the unit cube by the lattice. -/
theorem exists_smul_mem_cube (p : V) : ∃ g : Lattice, ∀ i, (g • p) i ∈ Icc (0 : ℝ) 1 := by
  refine ⟨⟨-⌊p 0⌋, -⌊p 1⌋, -⌊p 2 - ⌊p 0⌋ * p 1⌋⟩, fun i => ?_⟩
  have h : ∀ t : ℝ, t - ⌊t⌋ ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨sub_nonneg.2 (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩
  fin_cases i
  · have := h (p 0)
    simpa [smul_eq, translate, ← sub_eq_add_neg] using this
  · have := h (p 1)
    simpa [smul_eq, translate, ← sub_eq_add_neg] using this
  · have := h (p 2 - ⌊p 0⌋ * p 1)
    have e : (p 2 - ⌊p 0⌋ * p 1 - ⌊p 2 - ⌊p 0⌋ * p 1⌋ : ℝ) =
        p 2 + ((-⌊p 2 - ⌊p 0⌋ * p 1⌋ : ℤ) : ℝ) + ((-⌊p 0⌋ : ℤ) : ℝ) * p 1 := by
      push_cast
      ring
    rw [e] at this
    exact this

/-- The lattice preserves the standard orientation of `ℝ³`. -/
theorem preserves_smul (g : Lattice) :
    (Orientation.euclidean 3).Preserves (Orientation.euclidean 3) fun p : V => g • p := fun p => by
  rw [Orientation.euclidean_preservesAt_iff_fderiv_det_pos]
  have h : fderiv ℝ (fun p : V => g • p) p = translateDeriv g.fst :=
    (hasFDerivAt_translate _ _ _ p).fderiv
  rw [h, ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, translateDeriv]

end Lattice

end Nilmanifold

/-- The Heisenberg nilmanifold: the quotient of `ℝ³` by the left translations of the Heisenberg
group by the triples of integers. -/
def Nilmanifold : Type :=
  MulAction.orbitRel.Quotient Nilmanifold.Lattice (EuclideanSpace ℝ (Fin 3))

namespace Nilmanifold

instance : TopologicalSpace Nilmanifold :=
  inferInstanceAs (TopologicalSpace (MulAction.orbitRel.Quotient Lattice V))

instance : T2Space Nilmanifold :=
  inferInstanceAs (T2Space (Quotient (MulAction.orbitRel Lattice V)))

/-- The projection of `ℝ³` onto the nilmanifold. -/
def proj (p : V) : Nilmanifold := Quotient.mk (MulAction.orbitRel Lattice V) p

/-- The projection onto the nilmanifold is surjective. -/
theorem surjective_proj : Function.Surjective proj :=
  Quotient.mk_surjective

/-- Two points of `ℝ³` have the same image in the nilmanifold exactly if an element of the lattice
carries one to the other. -/
theorem proj_eq_proj_iff {p q : V} : proj p = proj q ↔ ∃ g : Lattice, g • q = p :=
  Quotient.eq''

/-- The lattice does not change the image in the nilmanifold. -/
theorem proj_smul (g : Lattice) (p : V) : proj (g • p) = proj p :=
  proj_eq_proj_iff.2 ⟨g, rfl⟩

/-- The projection onto the nilmanifold is a covering map. -/
theorem isCoveringMap_proj : IsCoveringMap proj :=
  (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := Lattice)
    (E := V)).isCoveringMap

instance : CompactSpace Nilmanifold where
  isCompact_univ := by
    have h : IsCompact (WithLp.toLp 2 '' Icc (0 : Fin 3 → ℝ) 1 : Set V) :=
      isCompact_Icc.image (PiLp.continuous_toLp 2 _)
    refine (h.image isCoveringMap_proj.continuous).of_isClosed_subset isClosed_univ fun x _ => ?_
    obtain ⟨p, rfl⟩ := surjective_proj x
    obtain ⟨g, hg⟩ := Lattice.exists_smul_mem_cube p
    exact ⟨g • p, ⟨_, ⟨fun i => (hg i).1, fun i => (hg i).2⟩, rfl⟩, proj_smul g p⟩

instance : ConnectedSpace Nilmanifold :=
  inferInstanceAs (ConnectedSpace (Quotient (MulAction.orbitRel Lattice V)))

instance : ChartedSpace V Nilmanifold :=
  inferInstanceAs (ChartedSpace V (MulAction.orbitRel.Quotient Lattice V))

instance : IsManifold (𝓡 3) ∞ Nilmanifold :=
  MulAction.isManifold_orbitRelQuotient (G := Lattice) (M := V)
    fun g => g.contDiff_smul.contMDiff

/-- The projection onto the nilmanifold is a local diffeomorphism. -/
theorem isLocalDiffeomorph_proj : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ proj :=
  MulAction.isLocalDiffeomorph_quotientMk (G := Lattice) (M := V)
    fun g => g.contDiff_smul.contMDiff

/-- There is one orientation of the nilmanifold to which the projection carries the standard
orientation of `ℝ³`. -/
theorem existsUnique_preserves_proj :
    ∃! o : Orientation (𝓡 3) Nilmanifold, (Orientation.euclidean 3).Preserves o proj := by
  refine Orientation.existsUnique_preserves_of_isLocalDiffeomorph (n := ∞) (by simp) _
    isLocalDiffeomorph_proj surjective_proj fun x y hxy => ?_
  obtain ⟨g, rfl⟩ := proj_eq_proj_iff.1 hxy.symm
  exact ⟨fun p => g • p, rfl, Eventually.of_forall fun p => proj_smul g p,
    (g.contDiff_smul.contMDiff x).mdifferentiableAt (by simp), g.preserves_smul x⟩

/-- The orientation of the nilmanifold to which the projection carries the standard orientation of
`ℝ³`. -/
def orientation : Orientation (𝓡 3) Nilmanifold :=
  existsUnique_preserves_proj.choose

/-- The projection onto the nilmanifold preserves orientation. -/
theorem preserves_proj : (Orientation.euclidean 3).Preserves orientation proj :=
  existsUnique_preserves_proj.choose_spec.1

end Nilmanifold

end Manifold
