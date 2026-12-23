/-
Closed forms on a manifold cut along a hypersurface, and their descent to the glued manifold.
-/
import Canon.Lemmas.Manifold.CutAlongForms
import Canon.Lemmas.Manifold.LocalCohomology.CollarNormalForm
import Canon.Lemmas.Manifold.SubmanifoldRetraction

/-!
# Descent of closed forms along a gluing

Let `g : Z → X` be the gluing map from a compact manifold `Z`, obtained by cutting `X` along a
closed hypersurface `S`, so that `Z` contains two copies `j₀, j₁` of `S`.  A closed form on `Z`
with equal restrictions to the two copies is the pull-back of a closed form on `X`, up to a term
`dβ` where `β` lives near the copies and vanishes tangentially on them.  In the long exact sequence
of the gluing this is the surjectivity statement.

## Main results

* `Manifold.IsCutAlong.exists_closed_pullback_add_extDeriv`: forms of positive degree.
* `Manifold.IsCutAlong.exists_closed_pullback_eq_of_zero`: functions, where no correction is needed.
-/

open Set Filter Function Module
open scoped Topology ContDiff Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

/-- Pull-back is functorial at each point: to pull back by `g ∘ f`, pull back by `g` and then
by `f`. -/
theorem pullback_comp_apply
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
    {I : ModelWithCorners ℝ E₁ H₁} {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
    {I' : ModelWithCorners ℝ E₂ H₂} {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] {H₃ : Type*} [TopologicalSpace H₃]
    {I'' : ModelWithCorners ℝ E₃ H₃} {M₃ : Type*} [TopologicalSpace M₃] [ChartedSpace H₃ M₃]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {f : M₁ → M₂} {g : M₂ → M₃} {x : M₁}
    (dg : MDifferentiableAt I' I'' g (f x)) (df : MDifferentiableAt I I' f x)
    (τ : (b : M₃) → TangentSpace I'' b [⋀^Fin n]→L[ℝ] F) :
    pullback I I'' (g ∘ f) τ x = pullback I I' f (pullback I' I'' g τ) x := by
  ext ws
  rw [pullback_apply, mfderiv_comp x dg df]
  rfl

namespace IsCutAlong

variable {d : ℕ}
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin d)) S]
  [IsManifold (𝓡 d) ∞ S] [CompactSpace S] [T2Space S]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (d + 1)) X]
  [IsManifold (𝓡∂ (d + 1)) ∞ X] [CompactSpace X] [T2Space X]
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanHalfSpace (d + 1)) Z]
  [IsManifold (𝓡∂ (d + 1)) ∞ Z] [CompactSpace Z] [T2Space Z]
  {i : S → X} {g : Z → X} {j₀ j₁ : S → Z} {m : ℕ}

omit [IsManifold (𝓡 d) ∞ S] [T2Space S] [CompactSpace X] [T2Space X]
  [IsManifold (𝓡∂ (d + 1)) ∞ Z] [CompactSpace Z] in
/-- The union of the two copies is closed, lies in the boundary of the cut manifold, and is open
relative to that boundary. -/
theorem copies_clopen
    (hcut : IsCutAlong (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) (𝓡 d) i g j₀ j₁) :
    IsClosed (range j₀ ∪ range j₁) ∧ range j₀ ∪ range j₁ ⊆ (𝓡∂ (d + 1)).boundary Z ∧
      ∀ z ∈ range j₀ ∪ range j₁, ∀ᶠ w in 𝓝 z,
        w ∈ (𝓡∂ (d + 1)).boundary Z → w ∈ range j₀ ∪ range j₁ := by
  obtain ⟨-, ⟨_, -, -, inn⟩, ⟨s₀, -, -⟩, ⟨s₁, -, -⟩, -, ⟨sg, -, -, -⟩, ⟨-, -, fib, -⟩,
    bdry⟩ := hcut
  refine ⟨?_, fun z hz => ?_, fun z hz => ?_⟩
  · exact IsClosed.union (isCompact_range s₀.continuous).isClosed
      (isCompact_range s₁.continuous).isClosed
  · exact (Set.ext_iff.1 bdry z).2 (Or.inr hz)
  · -- points near `z` are sent to interior points, so they are not old boundary points
    have openInt : IsOpen ((𝓡∂ (d + 1)).interior X) := ModelWithCorners.isOpen_interior
      (n := ∞) (by simp)
    have gz : g z ∈ (𝓡∂ (d + 1)).interior X := inn ((Set.ext_iff.1 fib z).2 hz)
    filter_upwards [(openInt.preimage sg.continuous).mem_nhds gz] with w hw hwb
    rcases (Set.ext_iff.1 bdry w).1 hwb with old | copy
    · exact False.elim
        (((𝓡∂ (d + 1)).isInteriorPoint_iff_not_isBoundaryPoint (g w)).1 hw old)
    · exact copy

omit [CompactSpace Z] [IsManifold (𝓡∂ (d + 1)) ∞ Z] in
/-- Inside any open set containing the copies there is a smaller one with a smooth map fixing the
copies, which locally is a retraction `ρ` onto the hypersurface downstairs, composed with the
gluing map and followed by one of the two embeddings. -/
theorem exists_retraction
    [Nonempty S] (hcut : IsCutAlong (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) (𝓡 d) i g j₀ j₁)
    {G : Set Z} (openG : IsOpen G) (RG : range j₀ ∪ range j₁ ⊆ G) :
    ∃ (U : Set X) (ρ : X → S) (A : Set Z) (φ : Z → Z),
      IsOpen U ∧ range i ⊆ U ∧ ContMDiffOn (𝓡∂ (d + 1)) (𝓡 d) ∞ ρ U ∧
      (∀ y, ρ (i y) = y) ∧ IsOpen A ∧ range j₀ ∪ range j₁ ⊆ A ∧ A ⊆ G ∧ A ⊆ g ⁻¹' U ∧
      (∀ z ∈ A, ContMDiffAt (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) ∞ φ z) ∧
      (∀ z ∈ range j₀ ∪ range j₁, φ z = z) ∧
      ∀ z ∈ A, ∃ j, (j = j₀ ∨ j = j₁) ∧ φ =ᶠ[𝓝 z] (j ∘ (ρ ∘ g)) := by
  classical
  obtain ⟨-, ⟨si, emb, imm, -⟩, ⟨s₀, -, -⟩, ⟨s₁, -, -⟩, apart, ⟨sg, -, -, -⟩,
    ⟨g₀, g₁, -, -⟩, -⟩ := hcut
  have over₀ : ∀ y, g (j₀ y) = i y := fun y => congrFun g₀ y
  have over₁ : ∀ y, g (j₁ y) = i y := fun y => congrFun g₁ y
  obtain ⟨U, ρ, openU, iU, smρ, retr⟩ :=
    exists_retraction_of_injective_immersion si emb.injective imm
  have cpt₀ := isCompact_range s₀.continuous
  have cpt₁ := isCompact_range s₁.continuous
  obtain ⟨P, Q, openP, openQ, inP, inQ, PQ⟩ :=
    SeparatedNhds.of_isCompact_isCompact cpt₀ cpt₁ apart
  -- the map, prescribed separately around each copy
  obtain ⟨φ, onP, onQ⟩ : ∃ φ : Z → Z,
      (∀ z ∈ P, φ z = j₀ (ρ (g z))) ∧ ∀ z ∈ Q, φ z = j₁ (ρ (g z)) :=
    ⟨fun z => if z ∈ P then j₀ (ρ (g z)) else j₁ (ρ (g z)), fun z hz => if_pos hz,
      fun z hz => if_neg (Set.disjoint_right.1 PQ hz)⟩
  have near : ∀ z ∈ P ∪ Q, ∃ j : S → Z, (j = j₀ ∨ j = j₁) ∧ φ =ᶠ[𝓝 z] (j ∘ (ρ ∘ g)) := by
    rintro z (hz | hz)
    · refine ⟨j₀, Or.inl rfl, ?_⟩
      filter_upwards [openP.mem_nhds hz] with w hw using onP w hw
    · refine ⟨j₁, Or.inr rfl, ?_⟩
      filter_upwards [openQ.mem_nhds hz] with w hw using onQ w hw
  have fixed : ∀ z ∈ range j₀ ∪ range j₁, φ z = z := by
    rintro _ (⟨y, rfl⟩ | ⟨y, rfl⟩)
    · rw [onP (j₀ y) (inP ⟨y, rfl⟩), over₀, retr]
    · rw [onQ (j₁ y) (inQ ⟨y, rfl⟩), over₁, retr]
  have covers : range j₀ ∪ range j₁ ⊆ (P ∪ Q) ∩ (g ⁻¹' U ∩ G) := by
    refine Set.subset_inter (Set.union_subset_union inP inQ) (Set.subset_inter ?_ RG)
    rintro _ (⟨y, rfl⟩ | ⟨y, rfl⟩)
    · rw [Set.mem_preimage, over₀]
      exact iU ⟨y, rfl⟩
    · rw [Set.mem_preimage, over₁]
      exact iU ⟨y, rfl⟩
  refine ⟨U, ρ, (P ∪ Q) ∩ (g ⁻¹' U ∩ G), φ, openU, iU, smρ, retr,
    (openP.union openQ).inter ((openU.preimage sg.continuous).inter openG), covers,
    fun z hz => hz.2.2, fun z hz => hz.2.1, ?_, fixed, fun z hz => near z hz.1⟩
  -- smoothness follows from the local description
  intro z hz
  have gz : g z ∈ U := hz.2.1
  obtain ⟨j, which, eqj⟩ := near z hz.1
  have smj : ContMDiff (𝓡 d) (𝓡∂ (d + 1)) ∞ j := by
    rcases which with rfl | rfl
    · exact s₀
    · exact s₁
  have smρg : ContMDiffAt (𝓡∂ (d + 1)) (𝓡 d) ∞ (ρ ∘ g) z :=
    (smρ.contMDiffAt (openU.mem_nhds gz)).comp z (sg z)
  exact (smj.contMDiffAt.comp z smρg).congr_of_eventuallyEq eqj

omit [IsManifold (𝓡 d) ∞ S] [CompactSpace S] [T2Space S]
  [IsManifold (𝓡∂ (d + 1)) ∞ X] [CompactSpace X] [T2Space X]
  [IsManifold (𝓡∂ (d + 1)) ∞ Z] [CompactSpace Z] [T2Space Z] in
/-- Let `τ` restrict to one and the same form `s` on both copies.  Where `φ` has the local
description above, `φ^* τ` equals `g^* (ρ^* s)`, so it comes from the glued manifold. -/
theorem pullback_retraction_eq
    (hcut : IsCutAlong (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) (𝓡 d) i g j₀ j₁)
    {τ : (z : Z) → TangentSpace (𝓡∂ (d + 1)) z [⋀^Fin m]→L[ℝ] ℝ}
    (agree : pullback (𝓡 d) (𝓡∂ (d + 1)) j₀ τ = pullback (𝓡 d) (𝓡∂ (d + 1)) j₁ τ)
    {U : Set X} {ρ : X → S} (openU : IsOpen U)
    (smρ : ContMDiffOn (𝓡∂ (d + 1)) (𝓡 d) ∞ ρ U) {φ : Z → Z} {z : Z} (gz : g z ∈ U)
    (near : ∃ j, (j = j₀ ∨ j = j₁) ∧ φ =ᶠ[𝓝 z] (j ∘ (ρ ∘ g))) :
    pullback (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) φ τ z = pullback (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) g
      (pullback (𝓡∂ (d + 1)) (𝓡 d) ρ (pullback (𝓡 d) (𝓡∂ (d + 1)) j₀ τ)) z := by
  obtain ⟨-, -, ⟨s₀, -, -⟩, ⟨s₁, -, -⟩, -, ⟨sg, -, -, -⟩, -, -⟩ := hcut
  obtain ⟨j, which, eqj⟩ := near
  -- only the values at equal points matter, after forgetting the base point of the tangent space
  have transport : ∀ a b : Z, a = b → ∀ w : Fin m → EuclideanSpace ℝ (Fin (d + 1)),
      (show EuclideanSpace ℝ (Fin (d + 1)) [⋀^Fin m]→L[ℝ] ℝ from τ a) w =
        (show EuclideanSpace ℝ (Fin (d + 1)) [⋀^Fin m]→L[ℝ] ℝ from τ b) w := by
    rintro a _ rfl w
    rfl
  have dg : MDifferentiableAt (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) g z :=
    (sg z).mdifferentiableAt (by simp)
  have dρ : MDifferentiableAt (𝓡∂ (d + 1)) (𝓡 d) ρ (g z) :=
    (smρ.contMDiffAt (openU.mem_nhds gz)).mdifferentiableAt (by simp)
  have dρg : MDifferentiableAt (𝓡∂ (d + 1)) (𝓡 d) (ρ ∘ g) z := dρ.comp z dg
  obtain ⟨dj, same⟩ : MDifferentiableAt (𝓡 d) (𝓡∂ (d + 1)) j ((ρ ∘ g) z) ∧
      pullback (𝓡 d) (𝓡∂ (d + 1)) j τ = pullback (𝓡 d) (𝓡∂ (d + 1)) j₀ τ := by
    rcases which with rfl | rfl
    · exact ⟨(s₀ _).mdifferentiableAt (by simp), rfl⟩
    · exact ⟨(s₁ _).mdifferentiableAt (by simp), agree.symm⟩
  rw [← pullback_comp_apply dρ dg, ← same, ← pullback_comp_apply dj dρg]
  ext ws
  rw [pullback_apply, pullback_apply, eqj.mfderiv_eq]
  exact transport _ _ eqj.self_of_nhds _

/-- **Closed forms glue, up to an exact correction.**  Take a closed form of positive degree on
the cut manifold whose restrictions to the two copies agree.  It is the sum of the pull-back of a
closed form and of `dβ`, with `β` zero off a given open neighbourhood of the copies and
tangentially zero along them. -/
theorem exists_closed_pullback_add_extDeriv
    [Nonempty S] (hcut : IsCutAlong (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) (𝓡 d) i g j₀ j₁)
    {τ : (z : Z) → TangentSpace (𝓡∂ (d + 1)) z [⋀^Fin (m + 1)]→L[ℝ] ℝ}
    (smτ : IsSmoothForm (𝓡∂ (d + 1)) τ) (dτ : Manifold.extDeriv (𝓡∂ (d + 1)) τ = 0)
    (agree : pullback (𝓡 d) (𝓡∂ (d + 1)) j₀ τ = pullback (𝓡 d) (𝓡∂ (d + 1)) j₁ τ)
    {G : Set Z} (openG : IsOpen G) (RG : range j₀ ∪ range j₁ ⊆ G) :
    ∃ η : (x : X) → TangentSpace (𝓡∂ (d + 1)) x [⋀^Fin (m + 1)]→L[ℝ] ℝ,
      IsSmoothForm (𝓡∂ (d + 1)) η ∧ Manifold.extDeriv (𝓡∂ (d + 1)) η = 0 ∧
      ∃ β : (z : Z) → TangentSpace (𝓡∂ (d + 1)) z [⋀^Fin m]→L[ℝ] ℝ,
        IsSmoothForm (𝓡∂ (d + 1)) β ∧ (∀ z ∉ G, β z = 0) ∧
        (∀ z, β z ∈ LocalCohomology.tangentialZero (range j₀ ∪ range j₁) m z) ∧
        τ = pullback (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) g η + Manifold.extDeriv (𝓡∂ (d + 1)) β := by
  obtain ⟨clR, bdR, opR⟩ := hcut.copies_clopen
  obtain ⟨U, ρ, A, φ, openU, iU, smρ, -, openA, RA, AG, -, smφ, fixed, near⟩ :=
    hcut.exists_retraction openG RG
  obtain ⟨β, smβ, βR, βoff, V, openV, RV, VA, onV⟩ :=
    LocalCohomology.exists_extDeriv_add_eventuallyEq_pullback clR bdR opR openA RA smφ fixed smτ
      (fun _ _ => by rw [dτ, pullback_zero])
  have hcopy := hcut
  obtain ⟨-, ⟨si, -, -, -⟩, ⟨s₀, -, -⟩, -, -, ⟨sg, -, -, -⟩, ⟨-, -, fib, -⟩, -⟩ := hcopy
  -- a neighbourhood of the hypersurface whose whole preimage lies in `V`
  obtain ⟨O, openO, iO, OU, OV⟩ : ∃ O : Set X, IsOpen O ∧ range i ⊆ O ∧
      (∀ x ∈ O, x ∈ U) ∧ ∀ z, g z ∈ O → z ∈ V := by
    have clo : IsClosed (g '' Vᶜ) :=
      (openV.isClosed_compl.isCompact.image sg.continuous).isClosed
    refine ⟨U ∩ (g '' Vᶜ)ᶜ, openU.inter clo.isOpen_compl, ?_, fun x hx => hx.1, ?_⟩
    · intro x hx
      refine ⟨iU hx, ?_⟩
      rintro ⟨z, hz, rfl⟩
      exact hz (RV ((Set.ext_iff.1 fib z).1 hx))
    · rintro z ⟨-, off⟩
      by_contra out
      exact off ⟨z, out, rfl⟩
  -- the corrected form, which descends
  set ξ := τ - Manifold.extDeriv (𝓡∂ (d + 1)) β
  have ξeq : ξ =
      τ + (-1 : ℝ) • Manifold.extDeriv (𝓡∂ (d + 1)) β := by rw [neg_one_smul, ← sub_eq_add_neg]
  have smξ : IsSmoothForm (𝓡∂ (d + 1)) ξ := by
    rw [ξeq]
    exact smτ.add (smβ.extDeriv.const_smul _)
  have smα : ∀ x ∈ O, ContDiffWithinAt ℝ ∞
      (formInChartB (𝓡∂ (d + 1)) x
        (pullback (𝓡∂ (d + 1)) (𝓡 d) ρ (pullback (𝓡 d) (𝓡∂ (d + 1)) j₀ τ)))
      (range (𝓡∂ (d + 1))) (extChartAt (𝓡∂ (d + 1)) x x) := by
    intro x hx
    refine contDiffWithinAt_formInChart_pullback ?_ ((smτ.pullback s₀).contDiffWithinAt _)
    filter_upwards [openU.mem_nhds (OU x hx)] with y hy
    exact smρ.contMDiffAt (openU.mem_nhds hy)
  obtain ⟨η, smη, gη, -⟩ := hcut.exists_pullback_eq
    (isCompact_range si.continuous).isClosed smξ openO iO smα fun z hz => by
      have inV : z ∈ V := OV z hz
      change τ z - Manifold.extDeriv (𝓡∂ (d + 1)) β z = _
      rw [onV z inV, add_sub_cancel_left]
      exact hcut.pullback_retraction_eq agree openU smρ (OU (g z) hz) (near z (VA inV))
  have dη : Manifold.extDeriv (𝓡∂ (d + 1)) η = 0 := by
    refine hcut.pullback_injective ?_
    rw [pullback_zero, ← extDeriv_pullback smη sg, gη, ξeq]
    rw [extDeriv_add smτ (smβ.extDeriv.const_smul _), dτ]
    rw [extDeriv_smul, extDeriv_extDeriv smβ, smul_zero, add_zero]
  refine ⟨η, smη, dη, β, smβ, fun z hz => βoff z fun inA => hz (AG inA), βR, ?_⟩
  rw [gη]
  exact (sub_add_cancel τ _).symm

/-- In degree zero no correction is needed: a closed function on the cut manifold which agrees on
the two copies is the pull-back of a closed function. -/
theorem exists_closed_pullback_eq_of_zero
    [Nonempty S] (hcut : IsCutAlong (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) (𝓡 d) i g j₀ j₁)
    {τ : (z : Z) → TangentSpace (𝓡∂ (d + 1)) z [⋀^Fin 0]→L[ℝ] ℝ}
    (smτ : IsSmoothForm (𝓡∂ (d + 1)) τ) (dτ : Manifold.extDeriv (𝓡∂ (d + 1)) τ = 0)
    (agree : pullback (𝓡 d) (𝓡∂ (d + 1)) j₀ τ = pullback (𝓡 d) (𝓡∂ (d + 1)) j₁ τ) :
    ∃ η : (x : X) → TangentSpace (𝓡∂ (d + 1)) x [⋀^Fin 0]→L[ℝ] ℝ,
      IsSmoothForm (𝓡∂ (d + 1)) η ∧ Manifold.extDeriv (𝓡∂ (d + 1)) η = 0 ∧
        τ = pullback (𝓡∂ (d + 1)) (𝓡∂ (d + 1)) g η := by
  obtain ⟨clR, bdR, opR⟩ := hcut.copies_clopen
  obtain ⟨U, ρ, A, φ, openU, iU, smρ, -, openA, RA, -, -, smφ, fixed, near⟩ :=
    hcut.exists_retraction (isOpen_univ (X := Z)) (subset_univ _)
  obtain ⟨V, openV, RV, VA, onV⟩ :=
    LocalCohomology.eventually_eq_pullback_of_zero clR bdR opR openA RA smφ fixed smτ
      (fun _ _ => by rw [dτ, pullback_zero])
  have hcopy := hcut
  obtain ⟨-, ⟨si, -, -, -⟩, ⟨s₀, -, -⟩, -, -, ⟨sg, -, -, -⟩, ⟨-, -, fib, -⟩, -⟩ := hcopy
  -- as before, a neighbourhood of the hypersurface whose whole preimage lies in `V`
  obtain ⟨O, openO, iO, OU, OV⟩ : ∃ O : Set X, IsOpen O ∧ range i ⊆ O ∧
      (∀ x ∈ O, x ∈ U) ∧ ∀ z, g z ∈ O → z ∈ V := by
    have clo : IsClosed (g '' Vᶜ) :=
      (openV.isClosed_compl.isCompact.image sg.continuous).isClosed
    refine ⟨U ∩ (g '' Vᶜ)ᶜ, openU.inter clo.isOpen_compl, ?_, fun x hx => hx.1, ?_⟩
    · intro x hx
      refine ⟨iU hx, ?_⟩
      rintro ⟨z, hz, rfl⟩
      exact hz (RV ((Set.ext_iff.1 fib z).1 hx))
    · rintro z ⟨-, off⟩
      by_contra out
      exact off ⟨z, out, rfl⟩
  obtain ⟨η, smη, gη, -⟩ := hcut.exists_pullback_eq
    (isCompact_range si.continuous).isClosed smτ openO iO
    (α := pullback (𝓡∂ (d + 1)) (𝓡 d) ρ (pullback (𝓡 d) (𝓡∂ (d + 1)) j₀ τ))
    (fun x hx => by
      refine contDiffWithinAt_formInChart_pullback ?_ ((smτ.pullback s₀).contDiffWithinAt _)
      filter_upwards [openU.mem_nhds (OU x hx)] with y hy
      exact smρ.contMDiffAt (openU.mem_nhds hy))
    fun z hz => by
      have inV : z ∈ V := OV z hz
      rw [onV z inV]
      exact hcut.pullback_retraction_eq agree openU smρ (OU (g z) hz) (near z (VA inV))
  refine ⟨η, smη, ?_, gη.symm⟩
  refine hcut.pullback_injective ?_
  rw [pullback_zero, ← extDeriv_pullback smη sg, gη, dτ]

end IsCutAlong

end Manifold
