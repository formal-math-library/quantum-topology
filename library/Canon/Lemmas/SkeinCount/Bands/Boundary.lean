/-
Lemmas only: bands framing the boundary of a curve on a solid torus brane.
-/
import Canon.Lemmas.Manifold.ImmersionComposite
import Canon.Lemmas.SkeinCount.Bands.Loops
import Canon.Lemmas.SkeinCount.Bands.TwoSystems
import Canon.Lemmas.SkeinCount.BraneFamily
import Canon.Lemmas.SkeinCount.Invariance.Term

/-!
# Boundary bands

On branes on `Circle × ℂ`:

* `SkeinsOnBranes.NodalMap.HasLink.unique`: all bands framing the boundary of a curve have one
  class.
* `SkeinsOnBranes.NodalMap.exists_hasLink`: a transverse embedded curve has such bands.
-/

open Set Filter Topology Skein
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

/-- The velocity of a band along the boundary of a curve, carried to `X`. -/
theorem NodalMap.mfderiv_map_core (B : BraneFamily σ IM M) (u : NodalMap E X) {s : ℝ}
    {b : ℝ × ℝ → M} (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) IM ∞ b) {γ : ℝ → u.carrier}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ) (hγb : ∀ θ, γ θ ∈ (𝓡∂ 2).boundary u.carrier)
    (h : ∀ θ, B.map s (b (θ, 0)) = u.toFun (γ θ)) (θ : ℝ) :
    (show F →L[ℝ] E from mfderiv IM 𝓘(ℝ, E) (B.map s) (b (θ, 0)))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) IM b (θ, 0) (1, 0)) =
      BorderedRiemannSurface.boundarySpeed γ univ θ • u.partialDeriv (γ θ) 1 := by
  have hl : HasFDerivAt (fun x : ℝ => (x, (0 : ℝ))) (ContinuousLinearMap.inl ℝ ℝ ℝ) θ :=
    (hasFDerivAt_id θ).prodMk (hasFDerivAt_const 0 θ)
  have h1 := ((B.isLagrangian s).1.contMDiff.mdifferentiableAt (by simp)
    (x := b (θ, 0))).hasMFDerivAt.comp θ
      ((hb.mdifferentiableAt (by simp) (x := (θ, 0))).hasMFDerivAt.comp θ hl.hasMFDerivAt)
  have h2 := (u.contMDiff_toFun.mdifferentiableAt (by simp) (x := γ θ)).hasMFDerivAt.comp θ
    (hγ.mdifferentiableAt (by simp) (x := θ)).hasMFDerivAt
  have e : (B.map s ∘ b ∘ fun x : ℝ => (x, (0 : ℝ))) = u.toFun ∘ γ := funext h
  rw [e] at h1
  have h3 := DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) (1 : ℝ)
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun (γ θ)
  exact h3.trans ((congrArg D (mfderiv_boundary_curve hγ hγb θ)).trans (map_smul D _ _))

section SolidTorus

variable {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)} {u : NodalMap E X} {s : ℝ}

/-- Any two families of bands framing the boundary of one curve have one class. -/
theorem NodalMap.IsBoundaryBand.mk_eq {n n' : ℕ} {b : Fin n → ℝ × ℝ → Circle × ℂ}
    {b' : Fin n' → ℝ × ℝ → Circle × ℂ} (h : u.IsBoundaryBand B s b)
    (h' : u.IsBoundaryBand B s b') :
    OrientedLinkClass.mk b h.1 = OrientedLinkClass.mk b' h'.1 := by
  obtain ⟨hb, γ, hγ, hγu, hcore⟩ := h
  obtain ⟨hb', γ', hγ', hγu', hcore'⟩ := h'
  have hmatch : ∀ i θ j θ', b i (θ, 0) = b' j (θ', 0) → γ i θ = γ' j θ' := by
    intro i θ j θ' heq
    obtain ⟨⟨k, τ⟩, ⟨-, hkτ⟩, -⟩ := hγu' _ ((hγ i).2 θ).2.1
    simp only at hkτ
    have e : b' k (τ, 0) = b' j (θ', 0) := by
      rw [← heq]
      exact B.injective_map s ((hcore' k τ).1.trans ((hkτ ▸ (hcore i θ).1).symm))
    obtain ⟨rfl, -, m, hm⟩ := hb'.2.2.2.1 k j τ 0 θ' 0 (by simp) (by simp) e
    have hp : Function.Periodic (γ' k) 1 := fun x => ((hγ' k).2 x).1
    have := hp.int_mul m τ
    rw [mul_one, ← hm] at this
    rw [this, hkτ]
  refine SolidTorus.mk_eq_of_framed hb hb' (fun i θ => ?_) (fun j => ?_) (fun i θ j θ' heq => ?_)
    (fun m => (show EuclideanSpace ℝ (Fin 1) × ℂ from B.vectorField s m)) (fun i θ => (hcore i θ).2)
    fun j θ => (hcore' j θ).2
  · obtain ⟨⟨j, θ'⟩, ⟨-, hj⟩, -⟩ := hγu' _ ((hγ i).2 θ).2.1
    simp only at hj
    exact ⟨j, θ', B.injective_map s ((hcore i θ).1.trans (hj ▸ (hcore' j θ').1).symm)⟩
  · obtain ⟨⟨i, θ⟩, ⟨-, hi⟩, -⟩ := hγu _ ((hγ' j).2 0).2.1
    simp only at hi
    exact ⟨i, θ, 0, B.injective_map s ((hcore i θ).1.trans (hi ▸ (hcore' j 0).1.symm))⟩
  · have hp := hmatch i θ j θ' heq
    have e := u.mfderiv_map_core B (hb.1 i) (hγ i).1 (fun x => ((hγ i).2 x).2.1)
      (fun x => (hcore i x).1) θ
    have e' := u.mfderiv_map_core B (hb'.1 j) (hγ' j).1 (fun x => ((hγ' j).2 x).2.1)
      (fun x => (hcore' j x).1) θ'
    rw [← hp] at e'
    have hD := congrArg (fun m => (show EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] E from
      mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) (B.map s) m)) heq
    have hc : 0 < BorderedRiemannSurface.boundarySpeed (γ i) univ θ := ((hγ i).2 θ).2.2
    have hc' : 0 < BorderedRiemannSurface.boundarySpeed (γ' j) univ θ' := ((hγ' j).2 θ').2.2
    set c := BorderedRiemannSurface.boundarySpeed (γ i) univ θ
    set c' := BorderedRiemannSurface.boundarySpeed (γ' j) univ θ'
    refine ⟨c / c', div_pos hc hc', ((B.isLagrangian s).1.injective_mfderiv (b i (θ, 0))) ?_⟩
    let D : EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] E :=
      mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) (B.map s) (b i (θ, 0))
    refine e.trans (Eq.trans ?_ (map_smul D (c / c') _).symm)
    rw [show c • u.partialDeriv (γ i θ) 1 = (c / c') • (c' • u.partialDeriv (γ i θ) 1) by
      rw [smul_smul, div_mul_cancel₀ _ hc'.ne'], ← e']
    exact congrArg (fun D : EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] E => (c / c') •
      D (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (b' j) (θ', 0) (1, 0))) hD.symm

/-- The class of the framed boundary is unique. -/
theorem NodalMap.HasLink.unique {L L' : OrientedLinkClass ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}
    (h : u.HasLink B s L) (h' : u.HasLink B s L') : L = L' := by
  obtain ⟨n, b, hb, hub, rfl⟩ := h
  obtain ⟨n', b', hb', hub', rfl⟩ := h'
  exact hub.mk_eq hub'

/-- An embedded curve whose boundary is nowhere tangent to the vector field has bands framing it. -/
theorem NodalMap.exists_isBoundaryBand [T2Space X] (hu : u.IsEmbedded)
    (hmaps : MapsTo u.toFun ((𝓡∂ 2).boundary u.carrier) (range (B.map s)))
    (hind : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, ∀ m, B.map s m = u.toFun p →
      LinearIndependent ℝ ![u.partialDeriv p 1,
        (show E from mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) (B.map s) m (B.vectorField s m))]) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → Circle × ℂ), u.IsBoundaryBand B s b := by
  obtain ⟨n, γ, hγ⟩ := exists_isBoundaryLoops u.orientation u.orientation_eq
  obtain ⟨-, hinj, -⟩ := hu
  choose c hc using fun k θ => hmaps ((hγ.1 k).2 θ).2.1
  have hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (c k) := fun k => by
    have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (u.toFun ∘ γ k) := u.contMDiff_toFun.comp (hγ.1 k).1
    have he : B.map s ∘ c k = u.toFun ∘ γ k := funext (hc k)
    refine Manifold.contMDiff_of_comp_immersion (B.isLagrangian s).1.contMDiff
      (B.isLagrangian s).1.injective_mfderiv ?_ (he ▸ hs)
    exact (B.isLagrangian s).1.isEmbedding.continuous_iff.2 (he ▸ hs.continuous)
  have hcper : ∀ k θ, c k (θ + 1) = c k θ := fun k θ => B.injective_map s (by
    rw [hc, hc, ((hγ.1 k).2 θ).1])
  -- the cores and the field upstairs
  choose g hg hgc using fun k => SolidTorus.exists_lift ((hcs k).comp contDiff_fst.contMDiff)
  let a : Fin n → ℝ → ℝ × ℂ := fun k θ => g k (θ, 0)
  have ha : ∀ k, ContDiff ℝ ∞ (a k) := fun k => (hg k).comp (contDiff_id.prodMk contDiff_const)
  have hac : ∀ k θ, SolidTorus.cover (a k θ) = c k θ := fun k θ => hgc k (θ, 0)
  choose v hv hvξ using fun k => SolidTorus.exists_lift_field (ha k)
    (fun θ => (show EuclideanSpace ℝ (Fin 1) × ℂ from B.vectorField s (c k θ))) (by
      have h := B.contMDiff_vectorField.comp
        ((contMDiff_const (c := s)).prodMk (hcs k) :
          ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) ∞ fun θ => (s, c k θ))
      exact h.congr fun θ => Bundle.TotalSpace.ext (hac k θ) (heq_of_eq rfl))
  have hπ := SolidTorus.isLatticeCover_cover
  have hshift : ∀ k θ, a k (θ + 1) - a k θ ∈ SolidTorus.deck := fun k θ =>
    (hπ.2.2.2 _ _).1 (by rw [hac, hac, hcper])
  have hvper : ∀ k θ, v k (θ + 1) = v k θ := fun k θ => by
    refine (SolidTorus.bijective_mfderiv_cover (a k θ)).1 ?_
    have h1 := SolidTorus.mfderiv_cover_eq_of_sub_mem (hshift k θ)
    have h2 := congrArg (fun m => (show EuclideanSpace ℝ (Fin 1) × ℂ from B.vectorField s m))
      (hcper k θ)
    exact ((congrArg (fun D : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ => D (v k (θ + 1)))
      h1).symm.trans (hvξ k (θ + 1))).trans (h2.trans (hvξ k θ).symm)
  let f : ℝ → Fin n → ℝ × ℝ → ℝ × ℂ := fun w k p => a k p.1 + (w * p.2) • v k p.1
  have hf : ∀ w k, ContDiff ℝ ∞ (f w k) := fun w k =>
    ((ha k).comp contDiff_fst).add ((contDiff_const.mul contDiff_snd).smul
      ((hv k).comp contDiff_fst))
  have hf0 : ∀ w k θ, f w k (θ, 0) = a k θ := fun w k θ => by simp [f]
  have hsnd : ∀ w k θ, fderiv ℝ (f w k) (θ, 0) (0, 1) = w • v k θ := fun w k θ => by
    refine ((hasDerivAt_snd_of_contDiff (hf w k) θ 0).unique ?_)
    simpa [f] using (((hasDerivAt_id (0 : ℝ)).const_mul w).smul_const (v k θ)).const_add (a k θ)
  have hξ : ∀ w k θ, (show EuclideanSpace ℝ (Fin 1) × ℂ from mfderiv 𝓘(ℝ, ℝ × ℝ)
      ((𝓡 1).prod 𝓘(ℝ, ℂ)) (fun p => SolidTorus.cover (f w k p)) (θ, 0) (0, 1)) =
      w • (show EuclideanSpace ℝ (Fin 1) × ℂ from B.vectorField s (c k θ)) := fun w k θ => by
    let D : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ :=
      mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover (a k θ)
    rw [SolidTorus.mfderiv_cover_comp ((hf w k).differentiable (by simp) _), hf0]
    exact (congrArg D (hsnd w k θ)).trans ((map_smul D _ _).trans (congrArg (w • ·) (hvξ k θ)))
  have hgerm : IsBandGermMod SolidTorus.deck (f 1) := by
    refine ⟨hf 1, fun k θ t => ?_, fun k θ => ?_, fun i j θ θ' h => ?_⟩
    · have e : f 1 k (θ + 1, t) - f 1 k (θ, t) = a k (θ + 1) - a k θ := by simp [f, hvper k θ]
      rw [e]
      exact hshift k θ
    · refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      set bb : ℝ × ℝ → Circle × ℂ := fun p => SolidTorus.cover (f 1 k p) with hbb
      let D : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ :=
        mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) bb (θ, 0)
      have hD : D x = 0 := by
        refine (SolidTorus.mfderiv_cover_comp ((hf 1 k).differentiable (by simp) _) x).trans ?_
        rw [hx]
        exact map_zero (show (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℂ from
          mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover (f 1 k (θ, 0)))
      have hbc : ∀ y, bb (y, 0) = c k y := fun y => by rw [hbb, ← hac k y, ← hf0 1 k y]
      have hcore := u.mfderiv_map_core B (s := s)
        (SolidTorus.contMDiff_cover.comp (hf 1 k).contMDiff)
        (hγ.1 k).1 (fun y => ((hγ.1 k).2 y).2.1)
        (fun y => by rw [← hc k y, ← hbc y]; rfl) θ
      let DB : EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] E :=
        mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) (B.map s) (c k θ)
      have hDB : DB (D (1, 0)) = BorderedRiemannSurface.boundarySpeed (γ k) univ θ •
          u.partialDeriv (γ k θ) 1 := by
        refine Eq.trans ?_ hcore
        exact congrArg (fun m => (show EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] E from
          mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) (B.map s) m) (D (1, 0))) (hbc θ).symm
      have hD01 : D (0, 1) = (show EuclideanSpace ℝ (Fin 1) × ℂ from B.vectorField s (c k θ)) :=
        (hξ 1 k θ).trans (one_smul ℝ _)
      have hx' : x.1 • D (1, 0) + x.2 • D (0, 1) = 0 := by
        rw [← map_smul, ← map_smul, ← map_add]
        convert hD using 2
        ext <;> simp
      have h0 := congrArg DB hx'
      rw [map_add, map_smul, map_smul, hDB, hD01, map_zero, smul_smul] at h0
      obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1
        (hind _ ((hγ.1 k).2 θ).2.1 _ (hc k θ)) _ _
        h0
      exact Prod.ext ((mul_eq_zero.1 h1).resolve_right ((hγ.1 k).2 θ).2.2.ne') h2
    · have h1 : c i θ = c j θ' := by
        rw [← hac, ← hac, ← hf0 1, ← hf0 1 j]
        exact (hπ.2.2.2 _ _).2 h
      obtain ⟨hij, m, hm⟩ := hγ.eq_iff (hinj ((hc i θ).symm.trans ((h1 ▸ hc j θ' :) )))
      exact ⟨hij, -m, by push_cast; linarith⟩
  obtain ⟨ε, hε, hfam⟩ := exists_pos_forall_isBandFamily_thinBand
    (Φ := fun _ k p => SolidTorus.cover (f 1 k p))
    (fun k => (SolidTorus.contMDiff_cover.comp (hf 1 k).contMDiff).comp
      (contDiff_snd.contMDiff)) fun _ _ => hπ.isBandGerm hgerm
  have hthin : thinBand ε (fun k p => SolidTorus.cover (f 1 k p)) =
      fun k p => SolidTorus.cover (f ε k p) := by
    funext k p
    obtain ⟨x, t⟩ := p
    simp [thinBand_apply, f]
  refine ⟨n, fun k p => SolidTorus.cover (f ε k p),
    hthin ▸ hfam 0 (left_mem_Icc.2 zero_le_one) ε hε le_rfl, γ, hγ.1, hγ.2, fun k θ =>
    ⟨?_, ε, 0, hε, ?_⟩⟩
  · simp only [hf0, hac, hc]
  · refine ((hξ ε k θ).trans (congrArg
      (fun m => ε • (show EuclideanSpace ℝ (Fin 1) × ℂ from B.vectorField s m))
      ((hac k θ).symm.trans (congrArg SolidTorus.cover (hf0 ε k θ).symm)))).trans ?_
    exact ((congrArg (_ + ·) (zero_smul ℝ _)).trans (add_zero _)).symm

/-- An embedded curve transverse along its boundary has a framed boundary. -/
theorem NodalMap.exists_hasLink_of_transverseOff [T2Space X] (hu : u.IsEmbedded) {Z : Set u.carrier}
    (ht : u.IsTransverseOff B s Z) (hZ : Disjoint ((𝓡∂ 2).boundary u.carrier) Z) :
    ∃ L, u.HasLink B s L :=
  let ⟨n, b, hb⟩ := u.exists_isBoundaryBand hu ht.1 fun p hp =>
    (ht.2.1 p ⟨hp, hZ.notMem_of_mem_left hp⟩).2
  ⟨_, n, b, hb.1, hb, rfl⟩

/-- A transverse embedded curve has a framed boundary. -/
theorem NodalMap.exists_hasLink [T2Space X] (hu : u.IsEmbedded) (ht : u.IsTransverse B s) :
    ∃ L, u.HasLink B s L :=
  u.exists_hasLink_of_transverseOff hu ht (disjoint_empty _)

end SolidTorus

end SkeinsOnBranes
