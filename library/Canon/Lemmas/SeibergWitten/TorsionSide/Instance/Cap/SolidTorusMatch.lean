/-
Regular data on the solid torus of a filling with given coordinates.
-/
import Canon.Lemmas.Manifold.CircleLattice.FirstBetti.Basic
import Canon.Lemmas.Manifold.PeriodLift
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.SolidTorusDatum
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Transport.Basis

/-!
# Matched data on a solid torus

Let linear coordinates of the end of the solid torus of a filling carry a real class.  The
meridian vanishes in the solid torus, so their second coordinate does not turn about the core,
and the value of the class on the core is the inverse of their turn about it, in particular not
zero.  So they are the coordinates of a regular datum of that class at every strength.

## Main results

* `SeibergWitten.TorsionSide.TorusFilling.classMap_torus_solidPiece`: the classes of the torus.
* `SeibergWitten.TorsionSide.TorusFilling.exists_basis_solidPieceCore`: the basis of the core.
* `SeibergWitten.TorsionSide.TorusFilling.exists_data_of_isClassCoord`: the datum.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Manifold AlgebraicTopology SingularHomology SeibergWitten.Cylinder

noncomputable section

namespace SeibergWitten.TorsionSide.TorusFilling

attribute [local instance] finrank_real_complex_fact'

variable {E N : TorusManifold} (f : TorusFilling E N)

/-- **The classes of the torus in the piece**: the windings about the core. -/
theorem classMap_torus_solidPiece (i : Fin f.solidPiece.numEnds) {p : integralH1 Torus →+ ℤ}
    (hp : IsWindingHom (fun z : Torus => (z.1 : ℂ)) p) (c : integralH1 Torus) :
    f.solidPiece.classMap (integralH1.map (f.solidPiece.torus i) c) = p c • f.solidPieceCore := by
  obtain ⟨α, hα⟩ := exists_addEquiv_isWindingHom_circle
  let π : C(Torus, Circle) := ⟨Prod.fst, continuous_fst⟩
  have hdiv := isWindingHom_div hp (hα.comp_continuousMap π)
  have hpα : p = α.toAddMonoidHom.comp (integralH1.map π).toAddMonoidHom :=
    sub_eq_zero.1 (hdiv.eq_zero_of_forall_eq fun x y => by simp [π])
  obtain ⟨k, hk⟩ := integralH1.exists_zsmul_circleGenerator (integralH1.map π c)
  have hpc : p c = k := by
    rw [hpα]
    show α (integralH1.map π c) = k
    rw [hk, map_zsmul, show α integralH1.circleGenerator = 1 from hα.apply_circleGenerator]
    simp
  rw [hpc, show f.solidPiece.torus i =
      f.solidPieceMap.comp (awayCoordinates.comp (zeroSection Torus ℝ)) from rfl,
    integralH1.map_eq_of_homotopic ((ContinuousMap.Homotopic.refl f.solidPieceMap).comp
      (homotopic_zeroSection _)), ← ContinuousMap.comp_assoc, integralH1.map_comp_apply,
    show ContinuousMap.fst.comp (awayCoordinates.comp (zeroSection Torus ℝ)) = π from rfl, hk,
    map_zsmul, map_zsmul]
  rfl

/-- The core is a basis of the first homology of the piece. -/
theorem exists_basis_solidPieceCore :
    ∃ b₀ : Basis (Fin 1) ℤ f.solidPiece.H, b₀ 0 = f.solidPieceCore := by
  let φ : ℤ ≃+ f.solidPiece.H := AddEquiv.ofBijective (zmultiplesHom _ f.solidPieceCore)
    ((Function.bijective_iff_existsUnique _).2 fun c =>
      (f.existsUnique_zsmul_solidPieceCore c).imp fun _ => id)
  exact ⟨(Basis.singleton (Fin 1) ℤ).map φ.toIntLinearEquiv, by simp [φ]⟩

variable {e : Fin 3 → f.solidPiece.Field}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {n : ℕ}
  {b : Basis (Fin n) ℤ f.solidPiece.H} {x : Fin n → ℝ} {i : Fin f.solidPiece.numEnds}
  {A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}

/-- Coordinates which carry a class are those of the cap, and they give its value on the core. -/
theorem isCapCoordinates_of_isClassCoord (hA : f.solidPiece.IsClassCoord he b x i A) :
    IsCapCoordinates A ∧ b.constr ℤ x f.solidPieceCore = (A (Pi.single 0 1) 0)⁻¹ := by
  obtain ⟨p, q, c₁, c₂, hp, hq, h1, h2, h3, h4⟩ := exists_torus_classes
  have e1 := hA.periods_eq p q hp hq c₁
  have e2 := hA.periods_eq p q hp hq c₂
  rw [f.classMap_torus_solidPiece i hp, h1, h2, one_smul] at e1
  rw [f.classMap_torus_solidPiece i hp, h3, h4, zero_smul, map_zero] at e2
  push_cast at e1 e2
  set u := A.symm ![(1 : ℝ), 0, 0] with hu
  set v := A.symm ![(0 : ℝ), 1, 0] with hv
  have hu' : A u = ![(1 : ℝ), 0, 0] := A.apply_symm_apply _
  have hv' : A v = ![(0 : ℝ), 1, 0] := A.apply_symm_apply _
  have hu2 : u 2 = 0 := by rw [← hA.apply_two u, hu']; rfl
  have hv2 : v 2 = 0 := by rw [← hA.apply_two v, hv']; rfl
  have hv0 := coord_apply_eq A v 0
  have hv1 := coord_apply_eq A v 1
  rw [hv', ← e2, hv2] at hv0 hv1
  simp at hv0 hv1
  have hs : A (Pi.single 1 1) 0 = 0 := by
    rcases hv0 with h | h
    · exact h
    · rw [h, mul_zero] at hv1
      exact absurd hv1 one_ne_zero
  refine ⟨⟨hA.apply_two, hs, hA.dense⟩, eq_inv_of_mul_eq_one_left ?_⟩
  have hu0 := coord_apply_eq A u 0
  rw [hu', hu2, hs, ← e1] at hu0
  generalize b.constr ℤ x f.solidPieceCore = t at hu0 ⊢
  simp at hu0
  rw [mul_comm]
  exact hu0.symm

/-- Coordinates which carry a class are positive. -/
theorem isPositiveCoordinates_of_isClassCoord
    (ho : ∀ z, ((he.toBasisAt (mem_univ z)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation =
        f.solidPiece.orientation.toFun z)
    (hA : f.solidPiece.IsClassCoord he b x i A) : f.IsPositiveCoordinates A := by
  set y : Fin 3 → ℝ := Pi.single 2 (1 / 2)
  have hy : y ∈ slab 1 := by
    rw [mem_slab]
    norm_num [y]
  set z := f.solidPiece.endMap i A y
  set B := he.toBasisAt (mem_univ z)
  set v : Fin 3 → TangentSpace (𝓡 3) z := fun k =>
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (f.solidPiece.endMap i A) y (Pi.single k 1)
  have hdet : 0 < B.det v := by
    refine lt_of_lt_of_eq (hA.det_pos y hy) ?_
    rw [Basis.det_apply, ← Matrix.det_transpose]
    refine congrArg Matrix.det (Matrix.ext fun j k => ?_)
    rw [Matrix.transpose_apply, Basis.toMatrix_apply]
    simp [collarMatrix, IsLocalFrameOn.coeff, v, B]
  obtain ⟨hli, hsp⟩ := (Basis.is_basis_iff_det B).2 hdet.ne'.isUnit
  refine ⟨i, y, Basis.mk hli hsp.ge, by norm_num [y], fun k => Basis.mk_apply hli hsp.ge k,
    ?_⟩
  refine Eq.trans (Eq.symm ((Basis.orientation_eq_iff_det_pos _ _).2 ?_)) (ho z)
  rw [Basis.det_reindex]
  refine lt_of_lt_of_eq hdet (congrArg B.det (funext fun k => ?_))
  simp

/-- The periods of the datum of the coordinates in another basis: the class with that value on
the core. -/
theorem periods_changeBasis_capData (hA : IsCapCoordinates A) (hpos : f.IsPositiveCoordinates A)
    {r : ℝ} (hr : 0 < r) {b₀ : Basis (Fin 1) ℤ f.solidPiece.H} (hb₀ : b₀ 0 = f.solidPieceCore)
    (hx : b.constr ℤ x f.solidPieceCore = (A (Pi.single 0 1) 0)⁻¹) :
    ((f.capData hA hpos hr b₀ hb₀).changeBasis b).periods = x := by
  funext l
  show ∑ j, (A (Pi.single 0 1) 0)⁻¹ * (b₀.coord j (b l) : ℝ) = x l
  rw [Fin.sum_univ_one, ← hx]
  conv_rhs => rw [← b.constr_basis ℤ x l, ← b₀.sum_repr (b l), Fin.sum_univ_one, hb₀,
    map_zsmul, zsmul_eq_mul]
  exact mul_comm _ _

/-- **The datum.**  Coordinates which carry a class are those of a regular datum of that class
at every strength. -/
theorem exists_data_of_isClassCoord
    (ho : ∀ z, ((he.toBasisAt (mem_univ z)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation =
        f.solidPiece.orientation.toFun z)
    (hA : f.solidPiece.IsClassCoord he b x i A) {r : ℝ} (hr : 0 < r) :
    ∃ d : f.solidPiece.Data b, d.periods = x ∧ d.strength = r ∧ d.endCoord i = A := by
  obtain ⟨hcap, hval⟩ := f.isCapCoordinates_of_isClassCoord hA
  obtain ⟨b₀, hb₀⟩ := f.exists_basis_solidPieceCore
  have hpos := f.isPositiveCoordinates_of_isClassCoord ho hA
  exact ⟨_, f.periods_changeBasis_capData hcap hpos hr hb₀ hval, rfl, rfl⟩

end SeibergWitten.TorsionSide.TorusFilling

end
