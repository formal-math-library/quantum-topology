/-
The homology of the outer generators is the sum of the outer summands.
-/
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FloerAnalysis.SURG.ClassSplitting
import Canon.Lemmas.Sutured.Decomposition.Outer.OuterCriterion
import Canon.Lemmas.Sutured.DiagramCircles
import Canon.Lemmas.Sutured.FloerDataExists
import Canon.Sutured.FloerModTwo

/-!
# Outer summands

When no counted disk joins generators of different `Spin^c` structures, the homology modulo two
of a set of generators that is a union of structures is the sum of the summands of these.  For a
diagram adapted to a decomposing surface the generators without a point in the region form such a
set, the union of the outer structures.

## Main results

* `Sutured.BalancedDiagram.nonempty_homologyModTwoOn_equiv_directSum`: a union of structures.
* `Sutured.BalancedDiagram.IsAdaptedTo.nonempty_outer_equiv_directSum`: the outer generators.
-/

open scoped Manifold ContDiff DirectSum
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace Sutured.BalancedDiagram

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]

/-- The entry of a column given by counts on a finite type. -/
private theorem finsum_single_apply {ι : Type*} [Finite ι] (f : ι → ZMod 2) (z : ι) :
    (∑ᶠ y, Finsupp.single y (f y)) z = f z := by
  classical
  have : Fintype ι := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

/-- The homology of an empty set of generators is zero. -/
private theorem subsingleton_homologyModTwoOn
    (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (J : T.Path) {G : Set D.Generator}
    (h : G = ∅) : Subsingleton (D.homologyModTwoOn T J G) := by
  subst h
  refine ⟨fun a b => ?_⟩
  obtain ⟨v, rfl⟩ := homologyMk_surjective _ a
  obtain ⟨w, rfl⟩ := homologyMk_surjective _ b
  exact congrArg _ (Subtype.ext (Finsupp.ext fun x => absurd x.2 (notMem_empty _)))

/-- **A union of structures.**  When counted disks keep the structure and `G` consists of the
generators whose structure satisfies `P`, the homology of `G` is the sum of the summands of
these structures. -/
theorem nonempty_homologyModTwoOn_equiv_directSum
    (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (J : T.Path)
    (hsame : ∀ x y φ s, D.IsCounted x y φ → (D.IsGeneratorSpinc x s ↔ D.IsGeneratorSpinc y s))
    (G : Set D.Generator) (P : γ.Spinc → Prop)
    (hG : ∀ x s, D.IsGeneratorSpinc x s → (x ∈ G ↔ P s)) :
    Nonempty (D.homologyModTwoOn T J G ≃ₗ[ZMod 2]
      ⨁ s : {s : γ.Spinc // P s}, D.spincHomologyModTwo T J s.1) := by
  classical
  have := D.t2Space_surface
  have : Finite D.Generator := (FloerAnalysis.finite_generators D.isCurveFamily_lower
    D.isCurveFamily_upper D.transverse).to_subtype
  have hspin : ∀ x, ∃ s, D.IsGeneratorSpinc x s := fun x =>
    (D.existsUnique_isGeneratorSpinc x).exists
  choose cls hcls using hspin
  have huniq : ∀ {x s}, D.IsGeneratorSpinc x s → cls x = s := fun h =>
    (D.existsUnique_isGeneratorSpinc _).unique (hcls _) h
  -- the structures that occur
  let ι := {s : {s : γ.Spinc // P s} // ∃ x, cls x = s.1}
  have : Finite ι := Finite.of_injective (fun s : ι => s.2.choose) fun s t h =>
    Subtype.ext <| Subtype.ext <| s.2.choose_spec.symm.trans
      ((congrArg cls h).trans t.2.choose_spec)
  have : Fintype ι := Fintype.ofFinite ι
  let α : ι → Type := fun s => ↥{x | D.IsGeneratorSpinc x s.1.1}
  let e : (Σ s : ι, α s) ≃ ↥G :=
    { toFun := fun p => ⟨p.2.1, (hG _ _ p.2.2).2 p.1.1.2⟩
      invFun := fun x => ⟨⟨⟨cls x.1, (hG _ _ (hcls x.1)).1 x.2⟩, x.1, rfl⟩, x.1, hcls x.1⟩
      left_inv := by
        rintro ⟨⟨⟨s, hs⟩, hs'⟩, x, hx⟩
        obtain rfl := huniq hx
        rfl
      right_inv := fun x => rfl }
  let φ : ∀ s : ι, (α s →₀ ZMod 2) →ₗ[ZMod 2] α s →₀ ZMod 2 := fun s =>
    Finsupp.linearCombination (ZMod 2) fun x => ∑ᶠ y : α s, Finsupp.single y
      (diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J.1
        ((x.1 : D.Generator) : D.SymProduct) ((y.1 : D.Generator) : D.SymProduct)
        (D.IsCounted x.1 y.1))
  let δ : (↥G →₀ ZMod 2) →ₗ[ZMod 2] ↥G →₀ ZMod 2 :=
    Finsupp.linearCombination (ZMod 2) fun x => ∑ᶠ y : ↥G, Finsupp.single y
      (diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J.1
        ((x : D.Generator) : D.SymProduct) ((y : D.Generator) : D.SymProduct) (D.IsCounted x y))
  have hconj : (Finsupp.domLCongr (R := ZMod 2) e).toLinearMap ∘ₗ LabelledSum.sum φ =
      δ ∘ₗ (Finsupp.domLCongr (R := ZMod 2) e).toLinearMap := by
    refine Counts.ext_entries fun q y => ?_
    obtain ⟨s, x⟩ := q
    obtain ⟨⟨t, z⟩, rfl⟩ := e.surjective y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.domLCongr_apply,
      Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_single,
      Equiv.symm_apply_apply]
    rw [show Finsupp.single (⟨s, x⟩ : Σ s, α s) (1 : ZMod 2) =
      LabelledSum.incl α s (Finsupp.single x 1) by simp [LabelledSum.incl], LabelledSum.sum_incl]
    by_cases hts : t = s
    · subst hts
      rw [LabelledSum.incl_apply]
      simp only [φ, δ, Finsupp.linearCombination_single, one_smul, finsum_single_apply]
      rfl
    · rw [LabelledSum.incl_apply_of_ne hts]
      simp only [δ, Finsupp.linearCombination_single, one_smul, finsum_single_apply]
      symm
      refine finsum_eq_zero_of_forall_eq_zero fun ψ => if_neg fun hψ => hts ?_
      exact Subtype.ext (Subtype.ext
        ((huniq z.2).symm.trans (huniq ((hsame _ _ _ _ hψ.2).1 x.2))))
  obtain ⟨Φ⟩ := Surgery.nonempty_differentialHomology_sum_equiv φ
  -- the other structures have no summand
  let N : {s : γ.Spinc // P s} → Type _ := fun s => D.spincHomologyModTwo T J s.1
  let up : (⨁ s : {s : γ.Spinc // P s}, N s) →ₗ[ZMod 2] ⨁ s : ι, N s.1 :=
    DirectSum.toModule _ _ _ fun s => if h : ∃ x, cls x = s.1 then
      DirectSum.lof (ZMod 2) ι (fun s => N s.1) ⟨s, h⟩ else 0
  let down : (⨁ s : ι, N s.1) →ₗ[ZMod 2] ⨁ s : {s : γ.Spinc // P s}, N s :=
    DirectSum.toModule _ _ _ fun s => DirectSum.lof (ZMod 2) _ N s.1
  have hdown : down ∘ₗ up = LinearMap.id := by
    refine DirectSum.linearMap_ext _ fun s => LinearMap.ext fun v => ?_
    simp only [up, LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.id_apply]
    split_ifs with h
    · simp only [down, DirectSum.toModule_lof]
    · have : Subsingleton (D.spincHomologyModTwo T J s.1) :=
        subsingleton_homologyModTwoOn T J (eq_empty_of_forall_notMem fun x hx => h ⟨x, huniq hx⟩)
      rw [Subsingleton.elim v 0]
      simp
  have hup : up ∘ₗ down = LinearMap.id := by
    refine DirectSum.linearMap_ext _ fun s => LinearMap.ext fun v => ?_
    simp only [down, up, LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.id_apply]
    rw [dif_pos s.2]
  let Ψ : (⨁ s : ι, N s.1) ≃ₗ[ZMod 2] ⨁ s : {s : γ.Spinc // P s}, N s :=
    { down with
      invFun := up
      left_inv := fun v => LinearMap.congr_fun hup v
      right_inv := fun v => LinearMap.congr_fun hdown v }
  exact ⟨(homologyEquivOfEquiv (Finsupp.domLCongr e) hconj).symm.trans
    (Φ.trans ((DirectSum.linearEquivFunOnFintype (ZMod 2) ι fun s => N s.1).symm.trans Ψ))⟩

/-- **The outer generators.**  For a diagram adapted to a decomposing surface the homology of the
generators without a point in the region is the sum of the outer summands. -/
theorem IsAdaptedTo.nonempty_outer_equiv_directSum {C : SurfaceCut D.Surface}
    {S : DecomposingSurface γ} (ha : D.IsAdaptedTo C S)
    (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (J : T.Path)
    (hsame : ∀ x y φ s, D.IsCounted x y φ → (D.IsGeneratorSpinc x s ↔ D.IsGeneratorSpinc y s)) :
    Nonempty (D.homologyModTwoOn T J
        {x | ∀ p ∈ SymmetricProductSpace.points (x : D.SymProduct), p ∉ C.region} ≃ₗ[ZMod 2]
      ⨁ s : {s : γ.Spinc // S.IsOuter s}, D.spincHomologyModTwo T J s.1) :=
  nonempty_homologyModTwoOn_equiv_directSum T J hsame _ S.IsOuter fun _ _ hs =>
    (isOuter_iff_of_isAdaptedTo ha hs).symm

end Sutured.BalancedDiagram
