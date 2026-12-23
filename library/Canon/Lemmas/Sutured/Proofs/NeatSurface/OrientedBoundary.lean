/-
The boundary curves of an oriented surface in a sutured manifold.
-/
import Canon.Lemmas.Manifold.Orientation.Coorientation
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Sutured.Proofs.TraceClass.BoundaryLoop

/-!
# Boundary curves of oriented surfaces

The boundary of an oriented surface runs so that an outward vector and the velocity are a positive
basis.  If the surface lies in an oriented 3-manifold with a product neighbourhood that respects the
orientations, this direction is that of `Sutured.IsBoundaryLoop`.

## Main definitions

* `Sutured.IsOrientedBoundaryLoop oS b`: the loop `b` runs once round a component of the boundary of
  the oriented surface, in the direction of the boundary.
* `Sutured.IsOrientedBoundaryCurve oS f l`: the closed curve `l` is the image of such a loop under
  the embedding `f`.

## Main results

* `Sutured.isBoundaryCurve_iff`: the direction is that given by the product neighbourhood.
-/

open Set Function Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Sutured

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section LinearAlgebra

variable {w₂ : _root_.Orientation ℝ E2 (Fin (finrank ℝ E2))}
  {w₃ : _root_.Orientation ℝ E3 (Fin (finrank ℝ E3))} {D : E2 × ℝ →L[ℝ] E3} {u v : E2}

/-- The basis `1` of the line. -/
private def lineBasis : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ :=
  (Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)

/-- A positive basis of the plane, followed by the positive direction of the line, is mapped to a
positive basis. -/
private theorem exists_basis_of_carriesOrientation
    (h : Manifold.CarriesOrientation (E := E2 × ℝ) (E' := E3)
      (_root_.Orientation.prod w₂ lineBasis.orientation) w₃ D)
    {B : Basis (Fin (finrank ℝ E2)) ℝ E2}
    (hB : ∀ i, B i = ![u, v] (Fin.cast finrank_euclideanSpace_fin i)) (hw : B.orientation = w₂) :
    ∃ b : Basis (Fin (finrank ℝ E3)) ℝ E3,
      (∀ i, b i = ![D (u, 0), D (v, 0), D (0, 1)] (Fin.cast finrank_euclideanSpace_fin i)) ∧
        b.orientation = w₃ := by
  obtain ⟨A, hA, hAw⟩ := h
  let P := (B.prod lineBasis).reindex (_root_.Orientation.finSumFinrankEquiv ℝ E2 ℝ)
  have hP : P.orientation = _root_.Orientation.prod w₂ lineBasis.orientation := by
    rw [← hw]
    exact (_root_.Orientation.prod_basis_orientation B lineBasis).symm
  have h2 : finrank ℝ E2 = 2 := finrank_euclideanSpace_fin
  have h1 : finrank ℝ ℝ = 1 := finrank_self ℝ
  have key (j : Fin (finrank ℝ E2) ⊕ Fin (finrank ℝ ℝ)) (i : Fin (finrank ℝ E3))
      (hij : (finCongr A.finrank_eq) (_root_.Orientation.finSumFinrankEquiv ℝ E2 ℝ j) = i) :
      (P.map A).reindex (finCongr A.finrank_eq) i = D ((B.prod lineBasis) j) := by
    subst hij
    rw [Basis.reindex_apply, Equiv.symm_apply_apply, Basis.map_apply, Basis.reindex_apply,
      Equiv.symm_apply_apply, hA]
  refine ⟨(P.map A).reindex (finCongr A.finrank_eq), fun i => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm).surjective i
    fin_cases k
    · refine (key (Sum.inl (Fin.cast h2.symm 0)) _ rfl).trans ?_
      rw [Basis.prod_apply]
      simp [hB]
    · refine (key (Sum.inl (Fin.cast h2.symm 1)) _ rfl).trans ?_
      rw [Basis.prod_apply]
      simp [hB]
    · refine (key (Sum.inr (Fin.cast h1.symm 0)) _ (Fin.ext
        (by simp [_root_.Orientation.finSumFinrankEquiv]))).trans ?_
      rw [Basis.prod_apply]
      simp [lineBasis]
  · rw [Basis.orientation_reindex, Basis.orientation_map, hP, hAw]

/-- If a basis of the plane, followed by the positive direction of the line, is mapped to a positive
basis, it is positive. -/
private theorem exists_basis_of_image
    (h : Manifold.CarriesOrientation (E := E2 × ℝ) (E' := E3)
      (_root_.Orientation.prod w₂ lineBasis.orientation) w₃ D)
    {b : Basis (Fin (finrank ℝ E3)) ℝ E3}
    (hb : ∀ i, b i = ![D (u, 0), D (v, 0), D (0, 1)] (Fin.cast finrank_euclideanSpace_fin i))
    (hw : b.orientation = w₃) :
    ∃ B : Basis (Fin (finrank ℝ E2)) ℝ E2,
      (∀ i, B i = ![u, v] (Fin.cast finrank_euclideanSpace_fin i)) ∧ B.orientation = w₂ := by
  have h2 : finrank ℝ E2 = 2 := finrank_euclideanSpace_fin
  have h3 : finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  have hli : LinearIndependent ℝ ![u, v] := by
    refine LinearIndependent.of_comp (D.comp (ContinuousLinearMap.inl ℝ E2 ℝ)).toLinearMap ?_
    have h4 := b.linearIndependent.comp ![Fin.cast h3.symm 0, Fin.cast h3.symm 1] (by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [Fin.ext_iff])
    convert h4 using 1
    funext i
    fin_cases i <;> simp [hb]
  let B := (basisOfLinearIndependentOfCardEqFinrank hli (by simp)).reindex (finCongr h2.symm)
  have hB : ∀ i, B i = ![u, v] (Fin.cast finrank_euclideanSpace_fin i) := fun i => by
    rw [Basis.reindex_apply, coe_basisOfLinearIndependentOfCardEqFinrank]
    rfl
  refine ⟨B, hB, (_root_.Orientation.eq_or_eq_neg B.orientation w₂
    (Fintype.card_fin _)).resolve_right fun hB' => ?_⟩
  obtain ⟨b', hb', hw'⟩ := exists_basis_of_carriesOrientation (w₂ := -w₂) (w₃ := -w₃)
    (by rw [_root_.Orientation.prod_neg_left]; exact h.neg) hB hB'
  obtain rfl : b' = b := Basis.eq_of_apply_eq fun i => (hb' i).trans (hb i).symm
  exact Module.Ray.ne_neg_self _ (hw.symm.trans hw')

end LinearAlgebra

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- The pair `(u, v)` of tangent vectors at the point `x` of the oriented surface `S` is a positive
basis. -/
def IsPositivePair (oS : Manifold.Orientation (𝓡∂ 2) S) (x : S) (u v : TangentSpace (𝓡∂ 2) x) :
    Prop :=
  ∃ B : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡∂ 2) x),
    (∀ i, B i = ![u, v] (Fin.cast finrank_euclideanSpace_fin i)) ∧ B.orientation = oS.toFun x

/-- The loop `b` runs once round a component of the boundary of the oriented surface `S`, in the
direction of the boundary: an outward vector and the velocity of the loop are a positive basis. -/
structure IsOrientedBoundaryLoop (oS : Manifold.Orientation (𝓡∂ 2) S) (b : Circle → S) : Prop where
  /-- The loop is smooth. -/
  contMDiff : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ b
  /-- It runs once. -/
  injective : Injective b
  /-- It runs in the boundary. -/
  mem_boundary : ∀ z, b z ∈ (𝓡∂ 2).boundary S
  /-- It runs in the direction of the boundary. -/
  positive : ∀ (z : Circle) ν, Manifold.IsOutwardPointing (𝓡∂ 2) (b z) ν →
    IsPositivePair oS (b z) ν
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s : ℝ => b (z * Circle.exp s)) 0 (1 : ℝ))

/-- The closed curve `l` in the subset `A` of `M` is a component of the boundary of the oriented
surface `S`, embedded by `f`, with its orientation as a boundary. -/
def IsOrientedBoundaryCurve (oS : Manifold.Orientation (𝓡∂ 2) S) (f : S → M) {A : Set M}
    (l : C(Circle, A)) : Prop :=
  ∃ b, IsOrientedBoundaryLoop oS b ∧ ∀ z, (l z : M) = f (b z)

/-- A map of `S × ℝ` that preserves orientation carries positive pairs, followed by the positive
direction of the line, to positive frames, and no others. -/
theorem isPositiveFrame_iff_isPositivePair {oS : Manifold.Orientation (𝓡∂ 2) S} {c : S × ℝ → M}
    {x : S} (hc : (oS.prod Manifold.lineOrientation).PreservesAt o c (x, 0))
    (u v : EuclideanSpace ℝ (Fin 2)) :
    let D : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) c (x, 0)
    IsPositiveFrame o (c (x, 0)) ![D (u, 0), D (v, 0), D (0, 1)] ↔ IsPositivePair oS x u v :=
  ⟨fun ⟨_, hb, hw⟩ => exists_basis_of_image hc hb hw,
    fun ⟨_, hB, hw⟩ => exists_basis_of_carriesOrientation hc hB hw⟩

section Tube

variable {c : S × ℝ → M} (hc : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ c)
include hc

omit [IsManifold (𝓡∂ 3) ∞ M] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The velocity of a curve in a product neighbourhood. -/
private theorem mfderiv_tube {p : S × ℝ} {β : ℝ → S} {τ : ℝ → ℝ} {a : ℝ}
    (hβ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) β 0) (hτ : HasDerivAt τ a 0) (hp : (β 0, τ 0) = p) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s => c (β s, τ s)) 0 (1 : ℝ) : E3) =
      mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) c p
        ((mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) β 0 (1 : ℝ), a) : E2 × ℝ) := by
  subst hp
  have h := ((hc (β 0, τ 0)).mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ)
    (hβ.hasMFDerivAt.prodMk hτ.hasFDerivAt.hasMFDerivAt)
  have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s => c (β s, τ s)) 0 = _ := h.mfderiv
  rw [h1]
  exact congrArg (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) c (β 0, τ 0))
    (Prod.ext rfl (one_smul ℝ a))

variable {oS : Manifold.Orientation (𝓡∂ 2) S}
  (hcb : ∀ x ∈ (𝓡∂ 2).boundary S, ∀ t, c (x, t) ∈ (𝓡∂ 3).boundary M)
  (ho : (oS.prod Manifold.lineOrientation).Preserves o c)
include hcb ho

/-- **The direction of the boundary** of an oriented surface is that given by a product
neighbourhood that preserves orientation. -/
theorem isBoundaryLoop_iff {b : Circle → S} :
    IsBoundaryLoop o c b ↔ IsOrientedBoundaryLoop oS b := by
  have key (hb : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ b) (hbd : ∀ z, b z ∈ (𝓡∂ 2).boundary S) (z : Circle) :
      (∀ ν, Manifold.IsOutwardPointing (𝓡∂ 3) (c (b z, 0)) ν → IsPositiveFrame o (c (b z, 0))
        ![ν, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => c (b (z * Circle.exp s), 0)) 0 (1 : ℝ),
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun t : ℝ => c (b z, t)) 0 (1 : ℝ)]) ↔
      ∀ ν, Manifold.IsOutwardPointing (𝓡∂ 2) (b z) ν → IsPositivePair oS (b z) ν
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s : ℝ => b (z * Circle.exp s)) 0 (1 : ℝ)) := by
    let D : E2 × ℝ →L[ℝ] E3 := mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) c (b z, 0)
    let w : E2 := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s : ℝ => b (z * Circle.exp s)) 0 (1 : ℝ)
    have hβ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun s : ℝ => b (z * Circle.exp s) :=
      hb.comp (contMDiff_const.mul contMDiff_circleExp)
    have h1 : (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => c (b (z * Circle.exp s), 0)) 0 (1 : ℝ) : E3) =
        D (w, 0) :=
      mfderiv_tube hc ((hβ 0).mdifferentiableAt (by simp)) (hasDerivAt_const 0 0) (by simp)
    have h2 : (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun t : ℝ => c (b z, t)) 0 (1 : ℝ) : E3) = D (0, 1) := by
      refine (mfderiv_tube hc mdifferentiableAt_const (hasDerivAt_id 0) rfl).trans ?_
      rw [mfderiv_const]
      rfl
    have hF (ν : E3) : IsPositiveFrame o (c (b z, 0))
        ![ν, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => c (b (z * Circle.exp s), 0)) 0 (1 : ℝ),
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun t : ℝ => c (b z, t)) 0 (1 : ℝ)] ↔
        IsPositiveFrame o (c (b z, 0)) ![ν, D (w, 0), D (0, 1)] :=
      iff_of_eq (congrArg₂ (fun a e : E3 => IsPositiveFrame o (c (b z, 0)) ![ν, a, e]) h1 h2)
    have hbz : (𝓡∂ 3).IsBoundaryPoint (c (b z, 0)) := hcb _ (hbd z) 0
    have hw : D (w, 0) 0 = 0 := by
      rw [← h1]
      exact Manifold.mfderiv_apply_zero_eq_zero ((hc.comp (hβ.prodMk contMDiff_const) 0)
        |>.mdifferentiableAt (by simp)) BoundarylessManifold.isInteriorPoint
        (by simpa using hbz) (1 : ℝ)
    have hv : D (0, 1) 0 = 0 := by
      rw [← h2]
      exact Manifold.mfderiv_apply_zero_eq_zero ((hc.comp (contMDiff_const.prodMk contMDiff_id) 0)
        |>.mdifferentiableAt (by simp)) BoundarylessManifold.isInteriorPoint hbz (1 : ℝ)
    have hout (ν : E2) (hν : Manifold.IsOutwardPointing (𝓡∂ 2) (b z) ν) :
        Manifold.IsOutwardPointing (𝓡∂ 3) (c (b z, 0)) (D (ν, 0)) := by
      obtain ⟨-, ε, hε, h⟩ := hν
      refine Manifold.IsOutwardPointing.map_mfderiv (I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (p := (b z, 0))
        (v := ((ν, 0) : E2 × ℝ)) ((hc _).mdifferentiableAt (by simp)) ?_ hbz
        ⟨?_, ε, hε, fun t h0 h2 => ?_⟩
      · obtain ⟨A, hA, -⟩ := ho (b z, 0)
        rw [show ⇑(mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) c (b z, 0)) = A from
          funext fun v => (hA v).symm]
        exact A.bijective
      · change (b z, (0 : ℝ)) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ)
        rw [ModelWithCorners.boundary_of_boundaryless_right]
        exact ⟨hbd z, mem_univ _⟩
      · rw [extChartAt_prod, modelWithCorners_prod_coe, range_prodMap, interior_prod_eq]
        exact ⟨h t h0 h2, by simp⟩
    constructor
    · exact fun h ν hν => (isPositiveFrame_iff_isPositivePair (ho (b z, 0)) ν w).1
        ((hF _).1 (h _ (hout ν hν)))
    · intro h ν hν
      obtain ⟨η, hη⟩ := Manifold.exists_isOutwardPointing (I := 𝓡∂ 2) (hbd z)
      exact (hF ν).2 (isPositiveFrame_congr_outward
        ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 (hout η hη)).2
        ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 hν).2 hw hv
        ((isPositiveFrame_iff_isPositivePair (ho (b z, 0)) η w).2 (h η hη)))
  exact ⟨fun h => ⟨h.contMDiff, h.injective, h.mem_boundary, fun z =>
      (key h.contMDiff h.mem_boundary z).1 (h.positive z)⟩,
    fun h => ⟨h.contMDiff, h.injective, h.mem_boundary, fun z =>
      (key h.contMDiff h.mem_boundary z).2 (h.positive z)⟩⟩

/-- A closed curve is an oriented boundary curve of the surface for the product neighbourhood
exactly when it is one for the orientation of the surface. -/
theorem isBoundaryCurve_iff {A : Set M} {l : C(Circle, A)} :
    IsBoundaryCurve o c l ↔ IsOrientedBoundaryCurve oS (fun x => c (x, 0)) l :=
  exists_congr fun _ => and_congr_left' (isBoundaryLoop_iff hc hcb ho)

end Tube

end Sutured
