/-
Families of polar kernels with values on the diagonal.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Stokes.ColourLimit
import Canon.Lemmas.StatementNotions.AxelrodSinger.DiagonalPart

/-!
# Polar families with diagonal values

For graphs with edges from a vertex to itself a family of kernels is also read at one point, where
it is to be its diagonal part.  No contraction of the diagonal part is asked to vanish.  The
negative of such a family is a polar family for the negative of the inner product, for which the
condition on the contraction is void as there is no orthonormal basis.

A component of the family pulled back by two smooth points that stay apart, or by one smooth point
taken twice, is smooth and closed.

## Main definitions

* `StatementNotions.AxelrodSinger.IsLoopFamily`: the families.
* `StatementNotions.AxelrodSinger.diagonalPairForm`: the diagonal part seen at the first point.

## Main results

* `StatementNotions.AxelrodSinger.IsLoopFamily.familyPull_self`: the pull-back by one point taken
  twice.
* `StatementNotions.AxelrodSinger.IsLoopFamily.familyPull_component`: the pull-backs are smooth and
  closed.

This file contains lemmas and auxiliary definitions only.
-/

open MulOpposite Set Filter Manifold Gauge Gauge.AxelrodSinger
open scoped Manifold ContDiff Topology
open Manifold3.KKT (familyModel familyPull)

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of the parameter and the points. -/
private abbrev J₁ : ModelWithCorners ℝ (ℝ × E₃) (ModelProd ℝ E₃) := 𝓘(ℝ, ℝ).prod (𝓡 3)

section Pull

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {Ω Ω' : (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}

/-- The pull-back by one point taken twice only sees the values on the diagonal. -/
theorem familyPull_self_congr (h : ∀ (t : ℝ) (x : M) (v : Fin 2 → ℝ × E₃),
      Ω (t, x, x) (fun i => ((v i).1, (v i).2, (v i).2)) =
        Ω' (t, x, x) fun i => ((v i).1, (v i).2, (v i).2)) (X : W → M) :
    familyPull Ω X X = familyPull Ω' X X := by
  funext w
  set f : ℝ × W → ℝ × (M × M) := fun v => (v.1, X v.2, X v.2)
  set L : ℝ × W →L[ℝ] ℝ × E₃ × E₃ := mfderiv 𝓘(ℝ, ℝ × W) familyModel f w
  have hL : ∀ u, L u = ((L u).1, (L u).2.1, (L u).2.1) := fun u => by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    by_cases hf : MDifferentiableAt 𝓘(ℝ, ℝ × W) familyModel f w
    · have h1 := ((hasMFDerivAt_fst (I := 𝓡 3) (I' := 𝓡 3) (f w).2).comp (f w)
        (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := (𝓡 3).prod (𝓡 3)) (f w))).comp w hf.hasMFDerivAt
      have h2 := ((hasMFDerivAt_snd (I := 𝓡 3) (I' := 𝓡 3) (f w).2).comp (f w)
        (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := (𝓡 3).prod (𝓡 3)) (f w))).comp w hf.hasMFDerivAt
      exact congrArg (fun T : ℝ × W →L[ℝ] E₃ => T u) (h2.mfderiv.symm.trans h1.mfderiv)
    · have h0 : L = 0 := mfderiv_zero_of_not_mdifferentiableAt hf
      rw [h0]
      rfl
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hv : (fun i => L (v i)) = fun i => ((L (v i)).1, (L (v i)).2.1, (L (v i)).2.1) :=
    funext fun i => hL (v i)
  refine (pullback_apply f Ω w v).trans (Eq.trans ?_ (pullback_apply f Ω' w v).symm)
  exact (congrArg (Ω (f w)) hv).trans ((h w.1 (X w.2) fun i => ((L (v i)).1, (L (v i)).2.1)).trans
    (congrArg (Ω' (f w)) hv).symm)

end Pull

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} (Θ : P.flatConnections I I' hP)

/-- The two-form `Ω` is a **polar family with diagonal values**: equivariant, smooth, closed and odd
at pairs of distinct points, with the boundary value `ρ` less `B` times the angular form, and with
the value `ρ` at one point. -/
structure IsLoopFamily (B : LinearMap.BilinForm ℝ E)
    (τ : ℝ → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    (α : ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (Ω : ℝ → P.E → P.E → (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))
    (ρ : ℝ × P.E → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) :
    Prop where
  /-- The negative is a polar family for the negative form. -/
  polar : IsPolarFamily Θ (-B) τ α (-Ω) (-ρ)
  /-- The values at one point. -/
  diagonal : ∀ (t : ℝ) (p : P.E) (v : Fin 2 → ℝ × EuclideanSpace ℝ (Fin 3)) (ξ ζ : E),
    Ω t p p (fun i => ((v i).1, (v i).2, (v i).2)) ξ ζ = ρ (t, p) v ξ ζ

/-- The diagonal part as a form on the parameter and the pairs of points, seen at the first
point. -/
def diagonalPairForm
    (ρ : ℝ × P.E → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ))
    (s : M → P.E) (ξ ζ : E) :
    (z : ℝ × (M × M)) → TangentSpace familyModel z [⋀^Fin 2]→L[ℝ] ℝ :=
  Manifold.pullback familyModel (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun z => (z.1, z.2.1))
    (familyDiagComponent ρ s ξ ζ)

variable {Θ} {B : LinearMap.BilinForm ℝ E} {o : Manifold.Orientation (𝓡 3) M}
  {τ : ℝ → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {α : ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
  {Ω : ℝ → P.E → P.E → (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
  {ρ : ℝ × P.E → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
  {U : Set M} {s : M → P.E}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The components of the negative at the negative of a colour. -/
theorem familyComponent_neg (ξ ζ : E) :
    familyComponent (-Ω) s (-ξ) ζ = familyComponent Ω s ξ ζ := by
  refine funext fun z => ContinuousAlternatingMap.ext fun v => ?_
  show -Ω z.1 (s z.2.1) (s z.2.2) v (-ξ) ζ = Ω z.1 (s z.2.1) (s z.2.2) v ξ ζ
  simp

omit [IsManifold (𝓡 3) ∞ M] in
/-- The diagonal part seen at the first point, on vectors. -/
theorem diagonalPairForm_apply (ξ ζ : E) (z : ℝ × (M × M)) (v : Fin 2 → ℝ × E₃ × E₃) :
    diagonalPairForm ρ s ξ ζ z v = ρ (z.1, s z.2.1) (fun i => ((v i).1, (v i).2.1)) ξ ζ := by
  have hf : HasMFDerivAt familyModel J₁ (fun z : ℝ × (M × M) => (z.1, z.2.1)) z _ :=
    (hasMFDerivAt_fst z).prodMk ((hasMFDerivAt_fst z.2).comp z (hasMFDerivAt_snd z))
  refine (pullback_apply (I := familyModel) (I' := J₁) (fun z : ℝ × (M × M) => (z.1, z.2.1))
    (familyDiagComponent ρ s ξ ζ) z v).trans ?_
  rw [hf.mfderiv]
  rfl

namespace IsLoopFamily

/-- The family is equivariant in both points. -/
theorem equivariant (h : IsLoopFamily Θ B τ α Ω ρ) (t : ℝ) (a b : G) (p q : P.E)
    (v : Fin 2 → ℝ × E₃ × E₃) (ξ ζ : E) :
    Ω t (op a • p) (op b • q) v ξ ζ =
      Ω t p q v (LieGroup.adjoint I G a ξ) (LieGroup.adjoint I G b ζ) :=
  neg_injective (h.polar.equivariant t a b p q v ξ ζ)

/-- The family is odd under the exchange of the points with their indices. -/
theorem antisymm (h : IsLoopFamily Θ B τ α Ω ρ) (t : ℝ) (p q : P.E) (hpq : P.proj p ≠ P.proj q)
    (v : Fin 2 → ℝ × E₃ × E₃) (ξ ζ : E) :
    Ω t q p (fun i => ((v i).1, (v i).2.swap)) ζ ξ = -Ω t p q v ξ ζ :=
  neg_injective (h.polar.antisymm t p q hpq v ξ ζ)

/-- The diagonal part is antisymmetric in the indices. -/
theorem antisymm_rho (h : IsLoopFamily Θ B τ α Ω ρ) (x : ℝ × P.E) (v : Fin 2 → ℝ × E₃) (ξ ζ : E) :
    ρ x v ζ ξ = -ρ x v ξ ζ :=
  neg_injective (h.polar.antisymm_rho x v ξ ζ)

/-- The pull-back of a component by one point taken twice is that of the diagonal part. -/
theorem familyPull_self (h : IsLoopFamily Θ B τ α Ω ρ) (ξ ζ : E) {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (X : W → M) :
    familyPull (familyComponent Ω s ξ ζ) X X = familyPull (diagonalPairForm ρ s ξ ζ) X X :=
  familyPull_self_congr (fun t x v => (h.diagonal t (s x) v ξ ζ).trans
    (diagonalPairForm_apply ξ ζ (t, x, x) fun i => ((v i).1, (v i).2, (v i).2)).symm) X

variable [T2Space M]

/-- The diagonal part seen at the first point is smooth and closed. -/
theorem diagonalPairForm_smooth_closed (h : IsLoopFamily Θ B τ α Ω ρ) (hd : IsFamilyData o τ α)
    (hs : IsParallelSection Θ U s) (ξ ζ : E) :
    Manifold.IsSmoothFormOn familyModel {z : ℝ × (M × M) | z.2.1 ∈ U} (diagonalPairForm ρ s ξ ζ) ∧
      ∀ z ∈ {z : ℝ × (M × M) | z.2.1 ∈ U},
        Manifold.extDeriv familyModel (diagonalPairForm ρ s ξ ζ) z = 0 := by
  have hρ : familyDiagComponent (-ρ) s (-ξ) ζ = familyDiagComponent ρ s ξ ζ := by
    refine funext fun y => ContinuousAlternatingMap.ext fun v => ?_
    show -ρ (y.1, s y.2) v (-ξ) ζ = ρ (y.1, s y.2) v ξ ζ
    simp
  obtain ⟨h1, h2⟩ := isSmoothFormOn_familyDiagComponent h.polar hd hs (-ξ) ζ
  rw [hρ] at h1 h2
  have hopen : IsOpen {z : ℝ × (M × M) | z.2.1 ∈ U} :=
    hs.1.preimage (continuous_fst.comp continuous_snd)
  have hf : ContMDiff familyModel J₁ ∞ fun z : ℝ × (M × M) => (z.1, z.2.1) :=
    contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)
  have hmaps : MapsTo (fun z : ℝ × (M × M) => (z.1, z.2.1)) {z : ℝ × (M × M) | z.2.1 ∈ U}
      ((univ : Set ℝ) ×ˢ U) := fun z hz => ⟨mem_univ _, hz⟩
  refine ⟨h1.pullback hopen (fun z _ => hf z) hmaps, fun z hz => ?_⟩
  refine (h1.extDeriv_pullback hopen (fun z _ => hf z) hmaps hz).trans ?_
  rw [pullback_apply_congr (f := fun z : ℝ × (M × M) => (z.1, z.2.1)) (η' := 0)
    (h2 _ (hmaps hz)), Manifold.pullback_zero]
  rfl

/-- **The pull-back of a component** by two smooth points in the domain of the section, apart or
one taken twice, is smooth and closed. -/
theorem familyPull_component (h : IsLoopFamily Θ B τ α Ω ρ) (hd : IsFamilyData o τ α)
    (hs : IsParallelSection Θ U s) (ξ ζ : E) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {X Y : W → M} {w : ℝ × W}
    (hev : ∀ᶠ v in 𝓝 w.2, ContMDiffAt 𝓘(ℝ, W) (𝓡 3) ∞ X v ∧ ContMDiffAt 𝓘(ℝ, W) (𝓡 3) ∞ Y v)
    (hX : X w.2 ∈ U) (hY : Y w.2 ∈ U) (hne : X w.2 ≠ Y w.2 ∨ X = Y) :
    ContDiffAt ℝ ∞ (familyPull (familyComponent Ω s ξ ζ) X Y) w ∧
      _root_.extDeriv (familyPull (familyComponent Ω s ξ ζ) X Y) w = 0 := by
  rcases hne with hne | rfl
  · have h1 := h.polar.familyPull_component hs (-ξ) ζ hev hX hY hne
    rwa [familyComponent_neg] at h1
  rw [h.familyPull_self]
  obtain ⟨h1, h2⟩ := h.diagonalPairForm_smooth_closed hd hs ξ ζ
  obtain ⟨V, hV, hVo, hwV⟩ := eventually_nhds_iff.1 (hev.and
    (hev.self_of_nhds.1.continuousAt.eventually_mem (hs.1.mem_nhds hX)))
  set O : Set (ℝ × W) := univ ×ˢ V
  have hO : IsOpen O := isOpen_univ.prod hVo
  have hF : ∀ v ∈ O, ContMDiffAt 𝓘(ℝ, ℝ × W) familyModel ∞
      (fun v : ℝ × W => (v.1, X v.2, X v.2)) v := fun v hv =>
    contDiff_fst.contMDiff.contMDiffAt.prodMk
      (((hV _ hv.2).1.1.comp v contDiff_snd.contMDiff.contMDiffAt).prodMk
        ((hV _ hv.2).1.2.comp v contDiff_snd.contMDiff.contMDiffAt))
  have hmaps : MapsTo (fun v : ℝ × W => (v.1, X v.2, X v.2)) O {z : ℝ × (M × M) | z.2.1 ∈ U} :=
    fun v hv => (hV _ hv.2).2
  have hw : w ∈ O := ⟨mem_univ _, hwV⟩
  refine ⟨(contDiffOn_of_isSmoothFormOn (h1.pullback hO hF hmaps)).contDiffAt (hO.mem_nhds hw), ?_⟩
  refine (congrFun (extDeriv_self (E := ℝ × W) _) w).symm.trans
    ((h1.extDeriv_pullback hO hF hmaps hw).trans ?_)
  rw [pullback_apply_congr (f := fun v : ℝ × W => (v.1, X v.2, X v.2)) (η' := 0)
    (h2 _ (hmaps hw)), Manifold.pullback_zero]
  rfl

end IsLoopFamily

end StatementNotions.AxelrodSinger

end
