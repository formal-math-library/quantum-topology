/-
The four-chain of a brane near its boundary.
-/
import Canon.Lemmas.Geometry.Conifold.ChartForms
import Canon.Lemmas.Manifold.SectionSheets
import Canon.Lemmas.SkeinCount.SingularBrane
import Canon.Lemmas.SkeinCount.SingularBrane.SheetCoordinates

/-!
# The chain of a brane near its boundary

Let a neighbourhood of a Lagrangian `L` be identified with one of the zero section of `T*L`, and let
`α` be a one-form on `L` with transverse zeros, such as the dual of a vector field.  A collar of two
copies of `L` is mapped to the multiples of `α`, the positive ones on the first copy and the
negative ones on the second.

## Main results

* `SkeinsOnBranes.exists_sheet`: the map of the collar.  It starts along the rays, and off the
  boundary it is transverse to `L`.
-/

open Function Manifold Set Topology
open scoped ContDiff

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] [Nonempty M]
  {σ : SymplecticForm 𝓘(ℝ, E) X} {i : M → X} {α : ∀ m : M, TangentSpace IM m →L[ℝ] ℝ}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]

/-- **The chain of a brane near its boundary.** -/
theorem exists_sheet (hi : σ.IsLagrangianEmbedding IM i) (T : CotangentTube σ IM i)
    (hα : ContMDiff IM (IM.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞ fun m => (⟨m, α m⟩ : CotangentBundle IM M))
    (ht : Transverse IM IM (IM.prod 𝓘(ℝ, F →L[ℝ] ℝ)) (fun m => (⟨m, α m⟩ : CotangentBundle IM M))
      fun m => ⟨m, 0⟩)
    {c : EuclideanHalfSpace 1 × (M ⊕ M) → W}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod IM) (𝓡∂ 4) ∞ c) (hinj : Injective c) :
    ∃ (f : W → X) (V : Set W), IsOpen V ∧ (∀ b, c (halfLineMk 0, b) ∈ V) ∧
      (∀ s b, f (c (s, b)) = T.toFun
        ⟨Sum.elim id id b, (sheetSign b * halfLineCoord s) • α (Sum.elim id id b)⟩) ∧
      ContMDiffOn (𝓡∂ 4) 𝓘(ℝ, E) ∞ f V ∧
      StartsAlongCovectors σ i α f (fun b => c (halfLineMk 0, b)) ∧
      ∀ w ∈ V, w ∉ range (fun b => c (halfLineMk 0, b)) → ∀ m, f w = i m →
        α m = 0 ∧ Surjective (sumDeriv (𝓡∂ 4) IM 𝓘(ℝ, E) f i w m) := by
  obtain ⟨τ, q, hτ, hq, hs, hs', hν⟩ := exists_sheetCoordinates hc hinj
  have ho : IsOpen (range c) := hc.isOpen_range
  -- the multiples of the form
  let ψ : ℝ × M → CotangentBundle IM M := fun p => ⟨p.2, p.1 • α p.2⟩
  have hψ : ContMDiff (𝓘(ℝ, ℝ).prod IM) (IM.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞ ψ := fun p =>
    contMDiffAt_smul_section (hα p.2)
  let k : W → ℝ × M := fun w => (τ w, q w)
  have hk0 (b) : k (c (halfLineMk 0, b)) = (0, Sum.elim id id b) := by
    simp only [k, hτ, hq, halfLineCoord_mk_of_nonneg le_rfl, mul_zero]
  have hψ0 (m) : ψ (0, m) = ⟨m, 0⟩ := congrArg (Bundle.TotalSpace.mk m) (zero_smul ℝ _)
  have hk (b) : MDifferentiableAt (𝓡∂ 4) (𝓘(ℝ, ℝ).prod IM) k (c b) :=
    (hs.contMDiffAt (ho.mem_nhds (mem_range_self b))).mdifferentiableAt (by simp)
  have hΦ (m) : IsLocalDiffeomorphAt (IM.prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ, E) ∞ T.toFun ⟨m, 0⟩ :=
    T.isLocalDiffeomorphOn ⟨_, T.zero_mem_domain m⟩
  refine ⟨fun w => T.toFun (ψ (k w)), range c ∩ (fun w => ψ (k w)) ⁻¹' T.domain,
    (hψ.comp_contMDiffOn hs).continuousOn.isOpen_inter_preimage ho
      T.isOpen_domain,
    fun b => ⟨mem_range_self _, ?_⟩, fun s b => ?_, T.isLocalDiffeomorphOn.contMDiffOn.comp
      ((hψ.comp_contMDiffOn hs).mono inter_subset_left) inter_subset_right, fun b ν hb => ?_, ?_⟩
  · rw [mem_preimage, hk0, hψ0]
    exact T.zero_mem_domain _
  · simp only [k, ψ, hτ, hq]
  · obtain ⟨r, hr, hr'⟩ := hν b ν hb
    refine ⟨r, hr, ?_⟩
    set m : M := Sum.elim id id b with hm
    intro w
    let h : ℝ × M → X := T.toFun ∘ ψ
    have hh : MDifferentiableAt (𝓘(ℝ, ℝ).prod IM) 𝓘(ℝ, E) h (0, m) :=
      MDifferentiableAt.comp (0, m) (g := T.toFun)
        ((hψ0 m).symm ▸ (hΦ m).mdifferentiableAt (by simp)) (hψ.mdifferentiableAt (by simp))
    let D : ℝ × F →L[ℝ] E := mfderiv (𝓘(ℝ, ℝ).prod IM) 𝓘(ℝ, E) h (0, m)
    let N : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => T.toFun ⟨m, t • α m⟩) 0
    let Di : F →L[ℝ] E := mfderiv IM 𝓘(ℝ, E) i m
    have h1 (a : ℝ) (u : F) : D (a, u) = a • N 1 + Di u := by
      have h2 : (fun y => h (0, y)) = i :=
        funext fun y => (congrArg T.toFun (hψ0 y)).trans (T.apply_zero y)
      refine (mfderiv_prod_eq_add_apply hh).trans ?_
      refine congrArg₂ (fun v w : E => v + w) ?_ (h2 ▸ rfl)
      exact (congrArg N (mul_one a).symm).trans (N.map_smul a 1)
    obtain ⟨u, hu⟩ : ∃ u : F, mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (fun w => T.toFun (ψ (k w)))
        (c (halfLineMk 0, b)) ν = D (-(sheetSign b * r), u) := by
      have h2 := (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := IM) (k (c (halfLineMk 0, b)))).comp _
        (hk (halfLineMk 0, b)).hasMFDerivAt
      have h3 : ∀ p, k (c (halfLineMk 0, b)) = p → MDifferentiableAt (𝓘(ℝ, ℝ).prod IM) 𝓘(ℝ, E) h p →
          mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (h ∘ k) (c (halfLineMk 0, b)) ν =
            (show ℝ × F →L[ℝ] E from mfderiv (𝓘(ℝ, ℝ).prod IM) 𝓘(ℝ, E) h p)
              (mfderiv (𝓡∂ 4) (𝓘(ℝ, ℝ).prod IM) k (c (halfLineMk 0, b)) ν) := by
        rintro _ rfl hp
        exact DFunLike.congr_fun (mfderiv_comp _ hp (hk _)) ν
      refine ⟨(mfderiv (𝓡∂ 4) (𝓘(ℝ, ℝ).prod IM) k (c (halfLineMk 0, b)) ν).2,
        (h3 _ (hk0 b) hh).trans (congrArg D (Prod.ext ?_ rfl))⟩
      exact (DFunLike.congr_fun h2.mfderiv ν).symm.trans hr'
    let B := ConifoldTransition.pullbackBilinear (.id ℝ E) (σ.toFun (i m))
    have hB (v w : E) : B v w = σ.toFun (i m) ![v, w] :=
      ConifoldTransition.pullbackBilinear_apply (.id ℝ E) _ _ _
    have h2 : B (Di w) (N 1) = α m w := (hB _ _).trans (T.pairing m _ w)
    have h3 : B (Di w) (Di u) = 0 := (hB _ _).trans (hi.2.2 m w u)
    refine (hB _ _).symm.trans
      ((congrArg (fun v : E => B (Di w) (-v)) (hu.trans (h1 _ _))).trans ?_)
    simp only [map_neg, map_add, map_smul, h2, h3, smul_eq_mul]
    ring
  · rintro _ ⟨⟨⟨s, b⟩, rfl⟩, hw⟩ hsb m hm
    have hs0 : τ (c (s, b)) ≠ 0 := by
      rw [hτ]
      refine mul_ne_zero (by rcases b with b | b <;> simp [sheetSign]) fun h => hsb ⟨b, ?_⟩
      simp only [← h, halfLineMk_coord]
    obtain ⟨rfl, h1⟩ := Bundle.TotalSpace.mk.inj (T.injOn hw (T.zero_mem_domain m)
      (hm.trans (T.apply_zero m).symm))
    have h2 : α (q (c (s, b))) = 0 := (smul_eq_zero.1 (eq_of_heq h1)).resolve_left hs0
    refine ⟨h2, ?_⟩
    have h3 := surjective_sumDeriv_sheet (IW := 𝓡∂ 4) (s := α) (b := q (c (s, b))) h2
      ((hα _).of_le (by simp)) (ht _ _ (congrArg (Bundle.TotalSpace.mk _) h2))
      ((hΦ _).mdifferentiableAt (by simp))
      ((hΦ _).mfderivToContinuousLinearEquiv (by simp)).surjective rfl hs0 (hk _) (hs' _)
    rwa [show (fun x => T.toFun ⟨x, 0⟩) = i from funext T.apply_zero] at h3

end SkeinsOnBranes
