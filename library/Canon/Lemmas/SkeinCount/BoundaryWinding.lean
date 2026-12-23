/-
The winding of the framed boundary of a curve depends only on its class.
-/
import Canon.Geometry.SkeinCount.Scheme
import Canon.Lemmas.SkeinCount.BoundaryTurn

/-!
# The winding of boundaries

For a map `π` of the Lagrangian to the circle the centre lines of the boundary bands of a curve of
class `A` turn as the boundary of `A` does under `π`.

* `SkeinsOnBranes.NodalMap.HasClass.sum_turns_eq`: the turns of the bands are those of the class.
* `SkeinsOnBranes.PerturbationScheme.HasCoefficientsWith.hasWinding_boundary`: counts in the solid
  torus wind as the boundary of their class turns.
-/

open Set Topology AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

/-- **The boundary of a class winds as the bands do.**  The winding is read by a homomorphism
`k₀` giving the turns of the classes of the track. -/
theorem NodalMap.HasClass.sum_turns_eq {B : BraneFamily σ IM M} {u : NodalMap E X} {s : ℝ}
    {A : B.RelativeClass} (hA : u.HasClass B s A) (π : C(M, Circle)) (p : C(track B.map, M))
    (hp : ∀ (s : ℝ) (m : M) (h : (B.map s m, s) ∈ track B.map), p ⟨(B.map s m, s), h⟩ = m)
    (k₀ : B.BoundaryGroup →+ ℤ) (hk₀ : ∀ x, turn (π.comp p) x = 2 * Real.pi * k₀ x)
    (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hbd : u.IsBoundaryBand B s b) (g : Fin n → ℝ → ℝ)
    (hg : ∀ i, Continuous (g i) ∧ ∀ θ, Circle.exp (g i θ) = π (b i (θ, 0))) :
    ∑ i, (g i 1 - g i 0) = 2 * Real.pi * k₀ (B.boundaryClass A) := by
  obtain ⟨z, h, hloc, rfl⟩ := hA
  obtain ⟨-, γ, hγ1, hγ2, hband⟩ := hbd
  have hγ : IsBoundaryLoops γ := ⟨hγ1, hγ2⟩
  let F₀ : C(u.carrier, X × ℝ) :=
    ⟨fun q => (u.toFun q, s), u.contMDiff_toFun.continuous.prodMk continuous_const⟩
  show ∑ i, (g i 1 - g i 0) = 2 * Real.pi * k₀ ((relativeHomology.boundary ℤ univ (track B.map)
    (subset_univ _) 1).hom ((relativeHomology.map ℤ F₀ (subset_univ _) (subset_univ _)
      (mapsTo_univ _ _) h 2).hom z))
  have hnat : (HomologicalComplex.homologyMap (singularChainMap ℤ (restrictPair F₀ h)) 1).hom
      ((relativeHomology.boundary ℤ univ ((𝓡∂ 2).boundary u.carrier) (subset_univ _) 1).hom z) =
      (relativeHomology.boundary ℤ univ (track B.map) (subset_univ _) 1).hom
        ((relativeHomology.map ℤ F₀ (subset_univ _) (subset_univ _) (mapsTo_univ _ _) h 2).hom z) :=
    congrArg (fun g => g.hom z) (relativeHomology.boundary_naturality (R := ℤ) F₀
      (subset_univ _) (subset_univ _) (mapsTo_univ _ univ) h 1)
  rw [← hk₀, ← hnat, turn_map, turn_boundary_eq_sum z hloc hγ _ g fun i => ⟨(hg i).1, fun θ => ?_⟩]
  rw [(hg i).2]
  show π (b i (θ, 0)) = π (p ⟨(u.toFun (γ i θ), s), _⟩)
  refine congrArg π ?_
  have hb := (hband i θ).1
  have hmem : (B.map s (b i (θ, 0)), s) ∈ track B.map := ⟨_, rfl⟩
  refine (hp s _ hmem).symm.trans (congrArg p (Subtype.ext ?_))
  exact Prod.ext hb rfl

/-- A coefficient of a count is supported on the links of its curves. -/
theorem PerturbationScheme.HasCoefficientsWith.support_subset {B : BraneFamily σ IM M}
    {A : B.RelativeClass} {S : PerturbationScheme B A} {w : S.Param → S.Point → ℤ} {l : S.Param}
    {k : S.Point → ConnectedComponents M →₀ ℤ}
    {f : SeriesSpace IM M} (hf : S.HasCoefficientsWith k w l f.coeff) {m : ℤ}
    {x : Skein.OrientedLinkClass IM M}
    (hx : x ∈ (f.coeff m).support) :
    ∃ c ∈ S.moduli l, ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (hb : Skein.IsBandFamily IM b),
      (S.curve c).IsBoundaryBand B (S.time l) b ∧ Skein.OrientedLinkClass.mk b hb = x := by
  obtain ⟨link, hlink, hf⟩ := hf
  rw [Finsupp.mem_support_iff, hf m] at hx
  by_contra hne
  push Not at hne
  refine hx ?_
  refine finsum_mem_induction (fun y : Skein.OrientedLinkClass IM M →₀ FramingRing M => y x = 0)
    (by simp) (fun y y' hy hy' => by simp [hy, hy']) fun c hc => ?_
  obtain ⟨n, b, hb, hband, hcb⟩ := hlink c hc.1
  have : x ≠ link c := fun hxc => hne c hc.1 n b hb hband (hcb.symm.trans hxc.symm)
  exact Finsupp.single_eq_of_ne this

/-- In `S¹ × ℂ` the winding number of a count is the turn of the boundary of its class. -/
theorem PerturbationScheme.HasCoefficientsWith.hasWinding_boundary
    {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)} {A : B.RelativeClass}
    {S : PerturbationScheme B A} {w : S.Param → S.Point → ℤ} {l : S.Param}
    {k : S.Point → ConnectedComponents (Circle × ℂ) →₀ ℤ}
    {f : SeriesSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)} (hf : S.HasCoefficientsWith k w l f.coeff)
    (p : C(track B.map, Circle × ℂ))
    (hp : ∀ (s : ℝ) (m : Circle × ℂ) (h : (B.map s m, s) ∈ track B.map),
      p ⟨(B.map s m, s), h⟩ = m)
    (k₀ : B.BoundaryGroup →+ ℤ)
    (hk₀ : ∀ x, turn (ContinuousMap.fst.comp p) x = 2 * Real.pi * k₀ x) :
    f.HasWinding (k₀ (B.boundaryClass A)) := by
  intro m x hx
  obtain ⟨c, hc, n, b, hb, hband, hbx⟩ := hf.support_subset hx
  choose g hgc hg using fun i => Skein.exists_lift (fun θ => (b i (θ, 0)).1)
    (continuous_fst.comp ((hb.1 i).continuous.comp (continuous_id.prodMk continuous_const)))
  exact ⟨n, b, hb, g, hbx, fun i => ⟨hgc i, hg i⟩,
    (S.isCurveAt_time l c hc).2.sum_turns_eq _ p hp k₀ hk₀ n b hband g fun i => ⟨hgc i, hg i⟩⟩

end SkeinsOnBranes
