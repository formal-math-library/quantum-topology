/-
Neighbourhoods of Lagrangian submanifolds in their cotangent bundles.
-/
import Canon.Lemmas.FurtherTheory.VectorBundleCharts
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.OpenRetraction
import Canon.Lemmas.Manifold.SymplecticSharp
import Canon.Lemmas.SkeinCount.SingularBrane
import Canon.Lemmas.SkeinCount.SingularBrane.TubeDerivative
import Canon.Lemmas.Topology.ProperNeighbourhood

/-!
# Neighbourhoods of Lagrangian submanifolds

A closed Lagrangian submanifold has a neighbourhood which is one of the zero section of its
cotangent bundle.

## Main results

* `SkeinsOnBranes.nonempty_cotangentTube`
-/

open Set Module Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [T2Space X] [SigmaCompactSpace X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]
  {σ : SymplecticForm 𝓘(ℝ, E) X}

/-- A map of the cotangent bundle of a Lagrangian submanifold which is a local diffeomorphism along
the zero section, and along the fibres dual to the tangent spaces. -/
theorem exists_tubeMap [Nonempty M] {i : M → X} (h : σ.IsLagrangianEmbedding 𝓘(ℝ, F) i) :
    ∃ Φ : Manifold.CotangentBundle 𝓘(ℝ, F) M → X, (∀ m, Φ ⟨m, 0⟩ = i m) ∧
      (∀ m, IsLocalDiffeomorphAt (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ, E) ∞ Φ ⟨m, 0⟩) ∧
      ∀ (m : M) (α : TangentSpace 𝓘(ℝ, F) m →L[ℝ] ℝ) (w : TangentSpace 𝓘(ℝ, F) m),
        σ.toFun (i m) ![mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i m w,
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => Φ ⟨m, t • α⟩) 0 (1 : ℝ)] = α w := by
  have : Nonempty X := ‹Nonempty M›.map i
  obtain ⟨K, e, O, ρ, he, hec, hed, hO, hρ, heO, hρe⟩ :=
    Manifold.exists_retraction_of_sigmaCompact (E := E) X
  let V := EuclideanSpace ℝ (Fin K)
  have hρ' (y : V) (hy : y ∈ O) : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ ρ y :=
    hρ.contMDiffAt (hO.mem_nhds hy)
  obtain ⟨N, hN⟩ := σ.exists_sharp he (fun x => hρ' _ (heO x)) hρe
  let j : M → V := e ∘ i
  have hj : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, F) 𝓘(ℝ, V) j := by
    refine ⟨hec.isEmbedding.comp h.1.isEmbedding, he.comp h.1.contMDiff, fun m => ?_⟩
    rw [mfderiv_comp m (he.mdifferentiable (by simp) _) (h.1.contMDiff.mdifferentiable (by simp) _)]
    exact (hed _).comp (h.1.injective_mfderiv m)
  obtain ⟨O', r, hO', hr, hjO', hrj⟩ := BareCurves.exists_retraction_of_isEmbeddedSubmanifold hj
  have hr' (m : M) : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, F) ∞ r (j m) :=
    hr.contMDiffAt (hO'.mem_nhds (hjO' m))
  let S (p : Manifold.CotangentBundle 𝓘(ℝ, F) M) : V →L[ℝ] ℝ :=
    (show F →L[ℝ] ℝ from p.2).comp (show V →L[ℝ] F from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, F) r (j p.1))
  have hS := Manifold.contMDiff_covector_comp_mfderiv hj.contMDiff hr' hrj
  let n (p : Manifold.CotangentBundle 𝓘(ℝ, F) M) : V := j p.1 + N (j p.1) (S p)
  have hn : ContMDiff (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ, V) ∞ n := by
    intro p
    have h1 : ContMDiffAt (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ, V) ∞
        (fun p : Manifold.CotangentBundle 𝓘(ℝ, F) M => j p.1) p :=
      hj.contMDiff.contMDiffAt.comp p (Bundle.contMDiffAt_proj _)
    exact h1.add (((hN (i p.1)).1.contMDiffAt.comp p h1).clm_apply (hS p))
  have hn0 (m : M) : n ⟨m, 0⟩ = j m := by
    have h1 : S ⟨m, 0⟩ = 0 := ContinuousLinearMap.zero_comp _
    change j m + N (j m) (S ⟨m, 0⟩) = j m
    rw [h1, map_zero, add_zero]
  let Φ (p : Manifold.CotangentBundle 𝓘(ℝ, F) M) : X := ρ (n p)
  have hΦ0 (m : M) : Φ ⟨m, 0⟩ = i m := (congrArg ρ (hn0 m)).trans (hρe _)
  have hΦ (m : M) : ∀ᶠ p in 𝓝 (⟨m, 0⟩ : Manifold.CotangentBundle 𝓘(ℝ, F) M),
      ContMDiffAt (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ, E) ∞ Φ p := by
    filter_upwards [hn.continuous.continuousAt.preimage_mem_nhds
      (hO.mem_nhds ((hn0 m).symm ▸ heO (i m) : n ⟨m, 0⟩ ∈ O))] with p hp
    exact (hρ' _ hp).comp p (hn p)
  let u (m : M) (α : F →L[ℝ] ℝ) : E := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ρ (j m) (N (j m) (S ⟨m, α⟩))
  have hfib (m : M) (α : F →L[ℝ] ℝ) : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
      (fun t : ℝ => Φ ⟨m, t • α⟩) 0 (.toSpanSingleton ℝ (u m α)) := by
    let v : V := N (j m) (S ⟨m, α⟩)
    have h1 (t : ℝ) : n ⟨m, t • α⟩ = j m + t • v := by
      have h2 : S ⟨m, t • α⟩ = t • S ⟨m, α⟩ := ContinuousLinearMap.smul_comp _ _ _
      change j m + N (j m) (S ⟨m, t • α⟩) = _
      rw [h2, map_smul]
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (fun t : ℝ => n ⟨m, t • α⟩) 0
        (.toSpanSingleton ℝ v) := by
      refine (funext h1 ▸ ?_ : HasFDerivAt _ _ _).hasMFDerivAt
      exact (one_smul ℝ v ▸ ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (j m)).hasFDerivAt
    have h3 : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, E) ρ (n ⟨m, (0 : ℝ) • α⟩)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ρ (j m)) := by
      rw [h1, zero_smul, add_zero]
      exact ((hρ' _ (heO (i m))).mdifferentiableAt (by simp)).hasMFDerivAt
    exact (h3.comp (0 : ℝ) h2).congr_mfderiv (ContinuousLinearMap.ext fun t : ℝ =>
      map_smul (show V →L[ℝ] E from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) ρ (j m)) t v)
  have hpair (m : M) (α : F →L[ℝ] ℝ) (w : F) : (σ.toFun (i m) : E [⋀^Fin 2]→L[ℝ] ℝ)
      ![mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i m w, u m α] = α w := by
    refine ((hN (i m)).2 (S ⟨m, α⟩) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i m w)).trans ?_
    have h1 := ((hr' m).mdifferentiableAt (by simp)).hasMFDerivAt.comp m
      ((he.mdifferentiable (by simp) (i m)).hasMFDerivAt.comp m
        (h.1.contMDiff.mdifferentiable (by simp) m).hasMFDerivAt)
    have h2 := h1.mfderiv
    rw [show r ∘ e ∘ i = id from funext hrj, mfderiv_id] at h2
    exact (congrArg α (DFunLike.congr_fun h2 w)).symm
  have hdual (m : M) (α : F →L[ℝ] ℝ) (w : TangentSpace 𝓘(ℝ, F) m) :
      σ.toFun (i m) ![mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i m w,
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => Φ ⟨m, t • α⟩) 0 (1 : ℝ)] = α w :=
    (congrArg (fun a : E => (σ.toFun (i m) : E [⋀^Fin 2]→L[ℝ] ℝ)
      ![mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i m w, a]) ((DFunLike.congr_fun (hfib m α).mfderiv (1 : ℝ)).trans
        (one_smul ℝ (u m α)))).trans (hpair m α w)
  exact ⟨Φ, hΦ0, fun m => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (hΦ m) (bijective_mfderiv_of_dual h
      ((hΦ m).self_of_nhds.mdifferentiableAt (by simp)) hΦ0 (hdual m)), hdual⟩

/-- **A neighbourhood of a closed Lagrangian submanifold is one of the zero section** of its
cotangent bundle. -/
theorem nonempty_cotangentTube {i : M → X} (hi : IsClosedEmbedding i)
    (h : σ.IsLagrangianEmbedding 𝓘(ℝ, F) i) : Nonempty (CotangentTube σ 𝓘(ℝ, F) i) := by
  rcases isEmpty_or_nonempty M with hM | hM
  · have : IsEmpty (Manifold.CotangentBundle 𝓘(ℝ, F) M) := ⟨fun p => hM.false p.1⟩
    exact ⟨⟨isEmptyElim, univ, isOpen_univ, isEmptyElim, fun p => isEmptyElim p,
      fun p => isEmptyElim p.1, isEmptyElim, isEmptyElim⟩⟩
  obtain ⟨Φ, h0, hΦ, hd⟩ := exists_tubeMap h
  have : T2Space M := hi.t2Space
  have : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  let T := Manifold.CotangentBundle 𝓘(ℝ, F) M
  have : LocallyCompactSpace T := Manifold.locallyCompact_of_finiteDimensional
    (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] ℝ))
  have : T2Space T := FurtherTheory.VectorBundleCharts.t2Space_totalSpace _ _
  let U : Set T := {p | IsLocalDiffeomorphAt (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ, E) ∞ Φ p}
  have hU : IsOpen U := isOpen_iff_forall_mem_open.2 fun p ⟨Ψ, hp, he⟩ =>
    ⟨Ψ.source, fun q hq => ⟨Ψ, hq, he⟩, Ψ.open_source, hp⟩
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  have hc : Continuous fun p : U => Φ p := continuous_iff_continuousAt.2 fun p =>
    p.2.contMDiffAt.continuousAt.comp continuousAt_subtype_val
  let K : Set U := {p | p.1.2 = 0}
  have hK (p : K) : (p.1.1 : T) = ⟨p.1.1.1, 0⟩ := congrArg (Bundle.TotalSpace.mk _) p.2
  have hKi (p : K) : Φ p.1.1 = i p.1.1.1 := (congrArg Φ (hK p)).trans (h0 _)
  have hKp : IsProperMap fun p : K => Φ p.1 := by
    let z : M ≃ₜ K :=
      { toFun m := ⟨⟨⟨m, 0⟩, hΦ m⟩, rfl⟩
        invFun p := p.1.1.1
        left_inv _ := rfl
        right_inv p := Subtype.ext (Subtype.ext (hK p).symm)
        continuous_toFun :=
          (ComplementaryLemmas.contMDiff_cotangent_zeroSection.continuous.subtype_mk _).subtype_mk _
        continuous_invFun := (FiberBundle.continuous_proj _ _).comp
          (continuous_subtype_val.comp continuous_subtype_val) }
    exact (funext hKi : (fun p : K => Φ p.1) = i ∘ z.symm) ▸ hi.isProperMap.comp z.symm.isProperMap
  obtain ⟨N, hN, hKN, -, hinj⟩ := exists_isOpen_isProperMap_closure (p := fun p : U => Φ p) (K := K)
    (f := fun p : U => Φ p) (q := id) hc hKp hc (fun _ => rfl) (fun p => by
      obtain ⟨Ψ, hp, he⟩ := p.2
      exact ⟨_, continuousAt_subtype_val.preimage_mem_nhds (Ψ.open_source.mem_nhds hp),
        fun a ha b hb hab => Subtype.ext (Ψ.injOn ha hb ((he ha).symm.trans (hab.trans (he hb))))⟩)
    fun a ha b hb hab => Subtype.ext ((hK ⟨a, ha⟩).trans ((congrArg (fun m => (⟨m, 0⟩ : T))
      (hi.injective ((hKi ⟨a, ha⟩).symm.trans (hab.trans (hKi ⟨b, hb⟩))))).trans (hK ⟨b, hb⟩).symm))
  refine ⟨⟨Φ, Subtype.val '' N, hU.isOpenMap_subtype_val _ hN,
    fun m => ⟨⟨⟨m, 0⟩, hΦ m⟩, hKN rfl, rfl⟩, ?_, ?_, h0, hd⟩⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact congrArg Subtype.val (hinj ha hb hab)
  · rintro ⟨_, a, ha, rfl⟩
    exact a.2

end SkeinsOnBranes
