import Canon.Lemmas.QuantumTrace.Classical.PieceValues
import Canon.Lemmas.QuantumTrace.Classical.PieceArcs
import Canon.Lemmas.QuantumTrace.Classical.Heights
import Canon.Lemmas.QuantumTrace.Classical.PeelProduct

/-!
# The skein side of the classical limit of the quantum trace

For a closed curve `γ` on a triangulated surface without boundary, cut by the triangulation
into pieces, and for heights `η` along it, the vertical band over `γ` is a framed knot `K`.
This file evaluates a face trace at the parameter `1` on the class of `K`:

* `Surface.IdealTriangulation.IsCutStructure.triangleTrace_mk_ofParam_cutArc`: in one face,
  the bands over the pieces of the curve, with the states of an assignment of a sign to every
  crossing, have as triangle trace the monomial of their sums of states times the product of
  the entries of the turn matrices of the pieces.  At the parameter `1` a separated family of
  vertical bands is the product of its members, and every member is one vertical arc, whose
  triangle trace is an entry of a turn matrix;
* `Skein.IsFaceTrace.shearEval_mk_eq_itineraryTrace`: the evaluation of the face trace of `K` at
  positive numbers on the edges is the itinerary trace of the curve, the trace of the product
  of the matrices of its crossings and of its pieces.  The lifts of `K` to the faces are the
  assignments of a sign to every crossing, each once, and the sum over them of the values
  above is the state sum of that trace of a product.
-/

open scoped Manifold ContDiff
open MulOpposite Set Surface Skein

noncomputable section

universe u v w

namespace Surface.IdealTriangulation.IsCutStructure

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type w}
  {lam : IdealTriangulation S F E} {χ : F → ModelTriangle.{u} → S}
  {γ : ℝ → S} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}
  {η : ℝ → ℝ} {ρ : ℝ}

open Classical Teichmuller in
/-- **The triangle trace of the piece of a lift.**  For pieces `j₀` of a cut curve in one face
whose arcs, with the heights of the curve, are a separated family of vertical bands of the
model triangle, and for the states of an assignment `ε` of a sign to every crossing, the
triangle trace at the parameter `1` of the stated tangle of these bands is the monomial of its
sums of states times the product, over the pieces, of the entries of their turn matrices
between the states at their two ends. -/
theorem triangleTrace_mk_ofParam_cutArc [NeZero m] (hlam : lam.IsSmooth (𝓡∂ 2) o)
    (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ)
    (hc : lam.IsCutStructure γ m t f a b y) (hρ : 0 < ρ)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ) (hγ' : ∀ s, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ s ≠ 0)
    (hη : ContDiff ℝ ∞ η)
    {ψ : TriangleAlgebra ℂ (1 : ℂˣ)⁻¹ ≃ₐ[ℂ]
      StatedSkein ModelTriangle.orientation.{u} ℂ (1 : ℂˣ)⁻¹}
    (hψ : IsCornerArcPresentation (1 : ℂˣ)⁻¹ ψ)
    {n : ℕ} {j₀ : Fin n → Fin m} {below : Fin n → Fin n → Prop}
    (hsep : IsSeparatedArcs (fun k => cutArc.{u} t y (j₀ k))
      (fun k τ => η (t (j₀ k) + τ * (t (j₀ k + 1) - t (j₀ k)))) ρ below)
    (hpar : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary ModelTriangle.{u})
      (fun i : Fin 0 => i.elim0) fun k => verticalBand (cutArc.{u} t y (j₀ k))
        (fun τ => η (t (j₀ k) + τ * (t (j₀ k + 1) - t (j₀ k)))) ρ)
    (ε : Fin m → Fin 2) :
    triangleTrace (1 : ℂˣ) ψ (StatedSkein.mk ModelTriangle.orientation.{u} ℂ (1 : ℂˣ)⁻¹
        (StatedTangle.ofParam hpar fun k e =>
          (if ε (bif e then j₀ k + 1 else j₀ k) = 0 then 1 else -1 : ℤˣ))) =
      (∏ k, ((turnMatrix (a (j₀ k)) (b (j₀ k))
          (y (j₀ k) (t (j₀ k)) (a (j₀ k) + 1) < y (j₀ k) (t (j₀ k + 1)) (a (j₀ k) + 1))
          (ε (j₀ k)) (ε (j₀ k + 1)) : ℝ) : ℂ)) •
        ChekhovFock.monomial (1 : ℂˣ) ModelTriangle.triangulation.{u}.side fun e =>
          (StatedTangle.ofParam hpar fun k e =>
            (if ε (bif e then j₀ k + 1 else j₀ k) = 0 then 1 else -1 : ℤˣ)).stateSum
              (ModelTriangle.triangulation.{u}.edgeSet e) := by
  have := ModelTriangle.triangulation.{u}.t2Space
  set τ := ModelTriangle.triangulation.{u} with hτ
  have hs : Function.Injective (τ.side ()) := IdealTriangulation.side_unit_injective τ
  set σ : Fin n → Bool → ℤˣ := fun k e =>
    if ε (bif e then j₀ k + 1 else j₀ k) = 0 then 1 else -1 with hσ
  set T : StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u} := StatedTangle.ofParam hpar σ with hT
  -- the triangle trace of a stated tangle is a multiple of the monomial of its sums of states
  obtain ⟨c', hc'⟩ : ∃ c' : ℂ, triangleTrace (1 : ℂˣ) ψ
      (StatedSkein.mk ModelTriangle.orientation.{u} ℂ (1 : ℂˣ)⁻¹ T) =
        c' • ChekhovFock.monomial (1 : ℂˣ) τ.side fun e => T.stateSum (τ.edgeSet e) :=
    StatedSkein.exists_cornerHom_op_symm_mk_of_isVerticalArc 1 hs ψ hψ
      (fun k ε ε' => exists_isVerticalArc_mem_edgeSet ModelTriangle.isSmooth_triangulation k ε ε')
      T
  -- the sum of the coefficients of the triangle trace is multiplicative
  have hx1 : ∀ e : Fin 3, (0 : ℝ) < (fun _ : Fin 3 => (1 : ℝ)) e := fun _ => one_pos
  let Φ : StatedSkein ModelTriangle.orientation.{u} ℂ (1 : ℂˣ)⁻¹ →* ℂ :=
    { toFun := fun z => shearEval 1 τ.side (fun _ => 1) (triangleTrace (1 : ℂˣ) ψ z)
      map_one' := by rw [triangleTrace_one, shearEval_one]
      map_mul' := fun z z' => by rw [triangleTrace_mul, shearEval_mul τ.side hx1, mul_comm] }
  have hΦ : ∀ (c : ℂ) (v : Fin 3 → ℤ)
      (z : StatedSkein ModelTriangle.orientation.{u} ℂ (1 : ℂˣ)⁻¹),
      triangleTrace (1 : ℂˣ) ψ z = c • ChekhovFock.monomial (1 : ℂˣ) τ.side v → Φ z = c := by
    intro c v z hz
    show shearEval 1 τ.side (fun _ => 1) (triangleTrace (1 : ℂˣ) ψ z) = c
    rw [hz, map_smul, shearEval_monomial, smul_eq_mul]
    simp
  -- so the coefficient of the family is the product of the coefficients of its members
  have h3 := StatedSkein.map_mk_verticalBand_eq_prod_of_isSeparatedArcs
    ModelTriangle.isSmooth_triangulation.{u} () hs ℂ (1 : ℂˣ)⁻¹ (by simp) hρ
    (fun k => hc.contMDiffOn_cutArc _)
    (fun k τ' hτ' => hc.mfderivWithin_cutArc_ne hlam hχ hγ hγ' _ hτ')
    (fun k => (hη.comp (by fun_prop)).contDiffOn) hsep hpar
    (by
      rintro ⟨k, _ | _⟩
      · exact hc.isTransverseEnd_cutArc_zero _
      · exact hc.isTransverseEnd_cutArc_one _) σ Φ
  rw [hc', ← hΦ c' _ _ hc', h3]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  -- and every member is one vertical arc between two sides
  refine hΦ _ (Pi.single (a (j₀ k)) ((σ k false : ℤˣ) : ℤ) +
    Pi.single (b (j₀ k)) ((σ k true : ℤˣ) : ℤ)) _ ?_
  have hK := StatedTangle.isVerticalArc_ofParam_verticalBand hρ (hsep.injOn k)
    (hpar.reindex (e := id) Function.injective_id (e' := fun _ : Fin 1 => k)
      fun i i' _ => Subsingleton.elim i i') (σ k)
  have h4 := triangleTrace_mk_of_isVerticalArc_one hψ hK (hc.isSidePoint_cutArc_zero (j₀ k))
    (hc.isSidePoint_cutArc_one (j₀ k))
    (first := y (j₀ k) (t (j₀ k)) (a (j₀ k) + 1) < y (j₀ k) (t (j₀ k + 1)) (a (j₀ k) + 1))
    (fun hb => by rw [hb])
  rw [h4]
  simp only [hσ, cond_false, cond_true, stateIndex_ite]
  rfl

end Surface.IdealTriangulation.IsCutStructure

namespace Skein

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type w}
  [Fintype F] [Fintype E] {lam : IdealTriangulation S F E}
  {γ : ℝ → S} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}
  {η : ℝ → ℝ} {ρ : ℝ}

open Teichmuller in
/-- **The face trace of a vertical knot over a cut curve is its itinerary trace.**  Let `T` be a
face trace at the parameter `1` of a smooth ideal triangulation of a surface without boundary,
and let `K` be the stated tangle swept out by the vertical band of half-width `ρ` over a closed
curve `γ` which the triangulation cuts into pieces, with heights `η` such that

* the heights at two different crossings of the edges are further apart than the width,
* two pieces which meet, at times which do not differ by an integer, are wholly separated in
  height, and
* `K` is vertically transverse to all the edges at once.

Then the evaluation of `T [K]` at positive numbers on the edges is the itinerary trace of the
curve: the trace of the product of the matrices of its crossings and of its pieces. -/
theorem IsFaceTrace.shearEval_mk_eq_itineraryTrace [BoundarylessManifold (𝓡∂ 2) S]
    {T : (CoarseStatedSkein o ℂ ((1 : ℂˣ)⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
      ChekhovFock.balanced (R := ℂ) (1 : ℂˣ) lam.side}
    (hT : IsFaceTrace (1 : ℂˣ) o lam T) (hlam : lam.IsSmooth (𝓡∂ 2) o)
    (hc : lam.IsCutStructure γ m t f a b y) (hρ : 0 < ρ)
    (hpar : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) (fun _ : Fin 1 => verticalBand γ η ρ)
      (fun j : Fin 0 => j.elim0))
    (hcross : ∀ j j' : ℤ, (¬ ∃ n : ℤ, j' = j + n * m) → 2 * ρ < |η (t j) - η (t j')|)
    (hsep : ∀ j j' : ℤ, ∀ s ∈ Icc (t j) (t (j + 1)), ∀ s' ∈ Icc (t j') (t (j' + 1)),
      γ s = γ s' → (∃ n : ℤ, s' = s + n) ∨
        (∀ u ∈ Icc (t j) (t (j + 1)), ∀ u' ∈ Icc (t j') (t (j' + 1)), η u + 2 * ρ < η u') ∨
        (∀ u ∈ Icc (t j) (t (j + 1)), ∀ u' ∈ Icc (t j') (t (j' + 1)), η u' + 2 * ρ < η u))
    {K : StatedSurfaceTangle (𝓡∂ 2) S}
    (hK : K.1.1 = bandSet (fun _ : Fin 1 => verticalBand γ η ρ))
    (hKt : K.IsJointlyVerticallyTransverse lam.edgeSet)
    {x : E → ℝ} (hx : ∀ e, 0 < x e) :
    shearEval (1 : ℂˣ) lam.side x
        (T (op (CoarseStatedSkein.mk o ℂ _ K)) : ChekhovFock ℂ (1 : ℂˣ) lam.side) =
      ((itineraryTrace lam x m t f a b y : ℝ) : ℂ) := by
  classical
  have := lam.t2Space
  have : NeZero m := ⟨hc.pos.ne'⟩
  obtain ⟨-, ψ, ⟨-, -, χ, hχ, -, -⟩, hψ, -⟩ := id hT
  have hb := hpar.1.1
  have hγ := VerticalBandFamily.contMDiff_curve hb
  have hγ' := VerticalBandFamily.mfderiv_curve_ne_zero hb
  have hγp := VerticalBandFamily.periodic_curve hb
  have hηs := VerticalBandFamily.contDiff_height hb
  have hηp := VerticalBandFamily.periodic_height hb
  -- the pieces of every face, listed
  have hidx : ∀ φ : F, ∃ (n : ℕ) (j₀ : Fin n → Fin m), Function.Injective j₀ ∧
      (∀ k, f (j₀ k) = φ) ∧ ∀ j : Fin m, f j = φ → ∃ k, j₀ k = j := by
    intro φ
    let e := Fintype.equivFin {j : Fin m // f j = φ}
    exact ⟨_, fun k => (e.symm k).1, fun k k' h => e.symm.injective (Subtype.ext h),
      fun k => (e.symm k).2, fun j hj => ⟨e ⟨j, hj⟩, by simp⟩⟩
  choose n j₀ hinj hf hsurj using hidx
  have hJ : ∀ φ k k', (∃ N : ℤ, ((j₀ φ k' : ℕ) : ℤ) = ((j₀ φ k : ℕ) : ℤ) + N * m) → k = k' :=
    fun φ k k' ⟨N, hN⟩ => hinj φ (Fin.eq_of_coe_eq_add_mul hN)
  have hsepφ := fun φ => hc.isSeparatedArcs_cutArc hχ hρ hsep (hJ φ) (hf φ)
  have hparφ := fun φ => hc.isTangleParam_cutArc hlam hχ hρ hpar hcross hsep (hJ φ) (hf φ)
  -- the lifts of the knot are the assignments of a sign to every crossing
  have hbij := hc.bijOn_lifts_cutArc hχ hρ hγp hηp hcross hK hf hsurj hparφ
  refine hT.shearEval_eq_itineraryTrace_of_lifts hψ hχ
    ((StatedTangle.isJointlyVerticallyTransverse_congr hχ.range_cut).2
      (hKt.comp fun e : {e : E // ¬ lam.IsBoundaryEdge e} => e.1)) hx t f a b y hbij
    (fun ε φ => ?_) fun ε φ s =>
      hc.stateSum_ofParam_cutArc (hinj φ) (hf φ) (hsurj φ) (hparφ φ) ε s
  rw [hc.triangleTrace_mk_ofParam_cutArc hlam hχ hρ hγ hγ' hηs hψ (hsepφ φ) (hparφ φ) ε]
  congr 1
  -- a product over the pieces of the face is a product over all the pieces
  rw [← Finset.prod_filter, ← Finset.prod_image (s := Finset.univ) (g := j₀ φ)
    (f := fun j : Fin m => ((turnMatrix (a j) (b j)
      (y j (t j) (a j + 1) < y j (t (j + 1)) (a j + 1)) (ε j) (ε (j + 1)) : ℝ) : ℂ))
    fun k _ k' _ h => hinj φ h]
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  exact ⟨fun ⟨k, hk⟩ => hk ▸ hf φ k, fun h => hsurj φ j h⟩

end Skein
