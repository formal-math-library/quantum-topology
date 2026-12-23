/-
The framed link of a curve with boundary on a brane.
-/
import Canon.Lemmas.Skein.FieldBands
import Canon.Lemmas.Skein.OrientedSides
import Canon.Lemmas.SkeinCount.Bands.Boundary

/-!
# The boundary of a curve as a framed link

The boundary of a transverse embedded curve is one framed link of the Lagrangian, whatever bands are
chosen along the field.

## Main results

* `SkeinsOnBranes.NodalMap.IsBoundaryBand.linkClass_eq`: all bands framing the boundary of a curve
  have one class.
* `SkeinsOnBranes.NodalMap.IsTransverse.exists_isBoundaryBand`: there are such bands.
-/

open Set Function Skein
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M} {u : NodalMap E X} {s : ℝ}

/-- Any two families of bands framing the boundary of one curve have one class. -/
theorem NodalMap.IsBoundaryBand.linkClass_eq [T2Space M] {n n' : ℕ} {b : Fin n → ℝ × ℝ → M}
    {b' : Fin n' → ℝ × ℝ → M} (h : u.IsBoundaryBand B s b)
    (h' : u.IsBoundaryBand B s b') :
    OrientedLinkClass.mk b h.1 = OrientedLinkClass.mk b' h'.1 := by
  obtain ⟨hb, γ, hγ, hγu, hcore⟩ := h
  obtain ⟨hb', γ', hγ', hγu', hcore'⟩ := h'
  refine OrientedLinkClass.mk_eq_of_sides B.orientation B.finrank_eq_three hb hb' ?_
    fun i j θ θ' heq => ?_
  · refine Subset.antisymm (iUnion_subset fun i => ?_) (iUnion_subset fun j => ?_)
    · rintro _ ⟨θ, rfl⟩
      obtain ⟨⟨j, θ'⟩, ⟨-, hj⟩, -⟩ := hγu' _ ((hγ i).2 θ).2.1
      exact mem_iUnion.2 ⟨j, θ', B.injective_map s ((hcore' j θ').1.trans
        ((congrArg u.toFun hj).trans (hcore i θ).1.symm))⟩
    · rintro _ ⟨θ, rfl⟩
      obtain ⟨⟨i, θ'⟩, ⟨-, hi⟩, -⟩ := hγu _ ((hγ' j).2 θ).2.1
      exact mem_iUnion.2 ⟨i, θ', B.injective_map s ((hcore i θ').1.trans
        ((congrArg u.toFun hi).trans (hcore' j θ).1.symm))⟩
  · -- the common point comes from one point of the boundary
    have hp : γ i θ = γ' j θ' := by
      obtain ⟨⟨k, τ⟩, ⟨-, hk⟩, -⟩ := hγu' _ ((hγ i).2 θ).2.1
      have e : b' k (τ, 0) = b' j (θ', 0) := heq ▸ B.injective_map s ((hcore' k τ).1.trans
        ((congrArg u.toFun hk).trans (hcore i θ).1.symm))
      obtain ⟨rfl, -, m, rfl⟩ := hb'.2.2.2.1 k j τ 0 θ' 0 (by simp) (by simp) e
      have hP : Periodic (γ' k) 1 := fun x => ((hγ' k).2 x).1
      simpa using hk.symm.trans (hP.int_mul m τ).symm
    let DB : F →L[ℝ] E := mfderiv IM 𝓘(ℝ, E) (B.map s) (b i (θ, 0))
    let D : ℝ × ℝ →L[ℝ] F := mfderiv 𝓘(ℝ, ℝ × ℝ) IM (b i) (θ, 0)
    let D' : ℝ × ℝ →L[ℝ] F := mfderiv 𝓘(ℝ, ℝ × ℝ) IM (b' j) (θ', 0)
    have hc : 0 < BorderedRiemannSurface.boundarySpeed (γ i) univ θ := ((hγ i).2 θ).2.2
    have hc' : 0 < BorderedRiemannSurface.boundarySpeed (γ' j) univ θ' := ((hγ' j).2 θ').2.2
    have e : DB (D (1, 0)) = BorderedRiemannSurface.boundarySpeed (γ i) univ θ •
        u.partialDeriv (γ i θ) 1 := u.mfderiv_map_core B (hb.1 i) (hγ i).1
      (fun x => ((hγ i).2 x).2.1) (fun x => (hcore i x).1) θ
    have e' : DB (D' (1, 0)) = BorderedRiemannSurface.boundarySpeed (γ' j) univ θ' •
        u.partialDeriv (γ i θ) 1 := by
      have h := u.mfderiv_map_core B (hb'.1 j) (hγ' j).1 (fun x => ((hγ' j).2 x).2.1)
        (fun x => (hcore' j x).1) θ'
      rw [← hp, ← heq] at h
      exact h
    obtain ⟨r, q, hr, hv⟩ := (hcore i θ).2
    obtain ⟨r', q', -, hv'⟩ := (hcore' j θ').2
    set c := BorderedRiemannSurface.boundarySpeed (γ i) univ θ
    set c' := BorderedRiemannSurface.boundarySpeed (γ' j) univ θ'
    have h1 : D' (1, 0) = (c' / c) • D (1, 0) := (B.isLagrangian s).1.injective_mfderiv _ <| by
      change DB _ = DB _
      rw [map_smul, e, e', smul_smul, div_mul_cancel₀ _ hc.ne']
    let ξ : F := B.vectorField s (b i (θ, 0))
    have h2 : D (0, 1) = r • ξ + q • D (1, 0) := hv
    have h3 : D' (0, 1) = r' • ξ + q' • D' (1, 0) :=
      hv'.trans (congrArg (fun m => r' • (show F from B.vectorField s m) + q' • D' (1, 0)) heq.symm)
    refine ⟨c' / c, q' * (c' / c) - r' / r * q, r' / r, div_pos hc' hc, h1, ?_⟩
    change D' (0, 1) = (q' * (c' / c) - r' / r * q) • D (1, 0) + (r' / r) • D (0, 1)
    rw [h3, h2, h1, smul_add, smul_smul (r' / r), div_mul_cancel₀ _ hr.ne']
    module

/-- The velocity of a curve in `L` along the boundary of a curve, carried to `X`. -/
theorem NodalMap.mfderiv_map_curve (B : BraneFamily σ IM M) (u : NodalMap E X) {s : ℝ}
    {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) IM ∞ c) {γ : ℝ → u.carrier}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ) (hγb : ∀ θ, γ θ ∈ (𝓡∂ 2).boundary u.carrier)
    (h : ∀ θ, B.map s (c θ) = u.toFun (γ θ)) (θ : ℝ) :
    (show F →L[ℝ] E from mfderiv IM 𝓘(ℝ, E) (B.map s) (c θ)) (mfderiv 𝓘(ℝ, ℝ) IM c θ (1 : ℝ)) =
      BorderedRiemannSurface.boundarySpeed γ univ θ • u.partialDeriv (γ θ) 1 := by
  have h1 := ((B.isLagrangian s).1.contMDiff.mdifferentiableAt (by simp)
    (x := c θ)).hasMFDerivAt.comp θ (hc.mdifferentiableAt (by simp) (x := θ)).hasMFDerivAt
  have h2 := (u.contMDiff_toFun.mdifferentiableAt (by simp) (x := γ θ)).hasMFDerivAt.comp θ
    (hγ.mdifferentiableAt (by simp) (x := θ)).hasMFDerivAt
  have e : B.map s ∘ c = u.toFun ∘ γ := funext h
  rw [e] at h1
  have h3 := DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) (1 : ℝ)
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun (γ θ)
  exact h3.trans ((congrArg D (mfderiv_boundary_curve hγ hγb θ)).trans (map_smul D _ _))

/-- An embedded curve transverse to the brane has bands framing its boundary. -/
theorem NodalMap.IsTransverse.exists_isBoundaryBand [T2Space X] [BoundarylessManifold IM M]
    (ht : u.IsTransverse B s) (hu : u.IsEmbedded) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M), u.IsBoundaryBand B s b := by
  have : T2Space M := (B.isLagrangian s).1.isEmbedding.t2Space
  obtain ⟨n, γ, hγ⟩ := exists_isBoundaryLoops u.orientation u.orientation_eq
  obtain ⟨-, hinj, -⟩ := hu
  choose c hc using fun k θ => ht.1 ((hγ.1 k).2 θ).2.1
  have hcs (k : Fin n) : ContMDiff 𝓘(ℝ, ℝ) IM ∞ (c k) := by
    have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (u.toFun ∘ γ k) := u.contMDiff_toFun.comp (hγ.1 k).1
    have he : B.map s ∘ c k = u.toFun ∘ γ k := funext (hc k)
    refine Manifold.contMDiff_of_comp_immersion (B.isLagrangian s).1.contMDiff
      (B.isLagrangian s).1.injective_mfderiv ?_ (he ▸ hs)
    exact (B.isLagrangian s).1.isEmbedding.continuous_iff.2 (he ▸ hs.continuous)
  have hlin (k : Fin n) (θ : ℝ) : LinearIndependent ℝ
      ![(show F from mfderiv 𝓘(ℝ, ℝ) IM (c k) θ (1 : ℝ)),
        (show F from B.vectorField s (c k θ))] := by
    have hp := ((hγ.1 k).2 θ).2.1
    have h := u.mfderiv_map_curve B (hcs k) (hγ.1 k).1 (fun x => ((hγ.1 k).2 x).2.1) (hc k) θ
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    let DB : F →L[ℝ] E := mfderiv IM 𝓘(ℝ, E) (B.map s) (c k θ)
    have h0 := congrArg DB hxy
    rw [map_add, map_smul, map_smul, map_zero] at h0
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 ((ht.2.1 _ ⟨hp, notMem_empty _⟩).2 _ (hc k θ))
      (x * BorderedRiemannSurface.boundarySpeed (γ k) univ θ) y
      ((congrArg (· + _) ((mul_smul _ _ _).trans (congrArg (x • ·) h.symm))).trans h0)
    exact ⟨(mul_eq_zero.1 h1).resolve_right ((hγ.1 k).2 θ).2.2.ne', h2⟩
  have hcore : Fibred.IsCoreSystem IM c := by
    refine ⟨hcs, fun k θ => B.injective_map s (by rw [hc, hc, ((hγ.1 k).2 θ).1]), fun k θ => ?_,
      fun i j θ θ' h => ?_, fun _ _ => BoundarylessManifold.isInteriorPoint⟩
    · refine (injective_iff_map_eq_zero _).2 fun (x : ℝ) hx => ?_
      let D : ℝ →L[ℝ] F := mfderiv 𝓘(ℝ, ℝ) IM (c k) θ
      have h1 : x • D 1 = 0 := by
        rw [← map_smul, smul_eq_mul, mul_one]
        exact hx
      exact (smul_eq_zero.1 h1).resolve_right ((hlin k θ).ne_zero 0)
    · obtain ⟨hij, m, hm⟩ := hγ.eq_iff (hinj ((hc i θ).symm.trans (h ▸ hc j θ')))
      exact ⟨hij, -m, by push_cast; linarith⟩
  obtain ⟨b, ε, hε, hb, hbc, hbv⟩ := hcore.exists_isBandFamily_of_field
    (B.contMDiff_vectorField.comp (contMDiff_const.prodMk contMDiff_id)) hlin
  refine ⟨n, b, hb, γ, hγ.1, hγ.2, fun k θ => ⟨?_, ε, 0, hε, ?_⟩⟩
  · rw [hbc, hc]
  · refine (hbv k θ).trans ?_
    rw [zero_smul, add_zero, hbc]
    rfl

end SkeinsOnBranes
