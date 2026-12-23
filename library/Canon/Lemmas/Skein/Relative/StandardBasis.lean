/-
Freeness and the basis of the relative skein module of an interval bundle, from the basis
theorem for framed points in standard position.
-/
import Canon.Lemmas.Skein.Relative.StandardPosition
import Canon.Surface.SmoothRelMulticurve

/-!
# From standard position to all framed points

Let `W` be an oriented bundle of intervals with zero section `s` over a surface `F` every
component of which meets the boundary.  The relative skein module of any system of framed points
on the boundary of `W` is linearly equivalent to that of a system in standard position
(`Skein.exists_linearEquiv_isStandardEnds`), and if the centres lie on the zero section over the
boundary of `F` the equivalence can be chosen so that it keeps the centres and carries framings of
the curve systems `s '' C` to framings of the same curve systems
(`Skein.exists_linearEquiv_isStandardEnds_centres`).  This file draws the consequence: if, for
framed points in standard position, the classes of framings of the smooth relative multicurves of
`F`, one for each isotopy class which has a framing, form a basis of the relative skein module,
then for all framed points the module is free, and for centres on the zero section the classes of
any framings of the members of the isotopy classes form a basis.

## Main results

* `Skein.exists_cast_smoothRelMulticurveClass`: isotopy classes of smooth relative multicurves
  with equal sets of end points correspond.
* `Skein.free_and_basis_of_isStandardEnds`: freeness and the basis for all framed points, from the
  basis for framed points in standard position.
-/

open scoped Manifold ContDiff Topology

open Set

universe u

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {F : Type u} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {p : W → F} {s : F → W}

/-- Isotopy classes of smooth relative multicurves with end points `P` are isotopy classes of
smooth relative multicurves with end points `P'` when the two sets of end points are equal: there
is an injective map of the classes which keeps the members. -/
theorem exists_cast_smoothRelMulticurveClass {P P' : Set F} (h : P = P') :
    ∃ cls : Surface.SmoothRelMulticurveClass P → Surface.SmoothRelMulticurveClass P',
      Function.Injective cls ∧ ∀ c (C : Set F), C ∈ cls c ↔ C ∈ c := by
  subst h
  exact ⟨id, Function.injective_id, fun _ _ => Iff.rfl⟩

/-- **Freeness and the basis, from the basis in standard position.**  Let `W`, of dimension `3`,
be an oriented bundle of intervals with zero section `s` over a surface `F` every component of
which meets the boundary.  Suppose that for every system `ξ` of `k` framed points in standard
position, with charts so small that the zero section over the domain of each of them lies in
the domain of one chart of `W`, the following holds: whenever `cls` is an injective family of
isotopy classes of smooth relative multicurves of `F` with end points under the centres,
containing the class of every multicurve `C` for which `s '' C` has a framing, and `L i` is a
framing of `s '' C` for a member `C` of `cls i`, the classes of the links `L i` are linearly
independent and span the relative skein module.  Then for every system of `k` framed points on the
boundary of `W` the relative skein module is free; and if the centres lie on the zero section over
the boundary of `F`, then for every choice of a framing `L c` of `s '' C`, `C` a member of `c`, for
each isotopy class `c`, the classes of the links `L c` are linearly independent and span the
module. -/
theorem free_and_basis_of_isStandardEnds {k : ℕ} (hI : Module.finrank ℝ E = 3)
    (o : Manifold.Orientation I W) (hps : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    (hF : ∀ x : F, ∃ y ∈ connectedComponent x, y ∈ (𝓡∂ 2).boundary F)
    (R : Type*) [CommRing R] (A : Rˣ)
    (hA : ∀ (ξ : Fin k → ℝ → W) (χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)),
      IsFramedPoints I univ ξ → RelFibred.IsStandardEnds s ξ χ →
      (∀ i, ∃ x₀ : W, s '' (χ i).source ⊆ (chartAt H x₀).source) →
      ∀ (ι : Type u) (cls : ι → Surface.SmoothRelMulticurveClass {x : F | ∃ i, s x = ξ i 0})
        (L : ι → Set W), Function.Injective cls →
        (∀ i, ∃ C ∈ cls i, Directed.IsRelFramingOf I univ ξ (L i) (s '' C)) →
        (∀ (C : Set F) (L' : Set W),
          Surface.IsSmoothRelMulticurve {x : F | ∃ i, s x = ξ i 0} C →
          Directed.IsRelFramingOf I univ ξ L' (s '' C) → ∃ i, C ∈ cls i) →
        LinearIndependent R (fun i => Directed.RelSkeinModule.mk o univ ξ R A (L i)) ∧
        Submodule.span R (range fun i => Directed.RelSkeinModule.mk o univ ξ R A (L i)) = ⊤)
    {ξ : Fin k → ℝ → W} (hξ : IsFramedPoints I univ ξ) :
    Module.Free R (Directed.RelSkeinModule o univ ξ R A) ∧
      ((∀ i, ξ i 0 ∈ s '' (𝓡∂ 2).boundary F) →
        ∀ L : Surface.SmoothRelMulticurveClass {x : F | ∃ i, s x = ξ i 0} → Set W,
          (∀ c, ∃ C ∈ c, Directed.IsRelFramingOf I univ ξ (L c) (s '' C)) →
          LinearIndependent R (fun c => Directed.RelSkeinModule.mk o univ ξ R A (L c)) ∧
          Submodule.span R (range fun c => Directed.RelSkeinModule.mk o univ ξ R A (L c)) = ⊤) := by
  constructor
  · -- freeness: a basis in standard position, indexed by the classes which have a framing
    obtain ⟨ξ', χ, hξ', hst, ⟨e⟩, hcol⟩ := exists_linearEquiv_isStandardEnds o hps hF R A hξ
    have hex : ∀ c : {c : Surface.SmoothRelMulticurveClass {x : F | ∃ i, s x = ξ' i 0} //
        ∃ C ∈ c, ∃ L', Directed.IsRelFramingOf I univ ξ' L' (s '' C)},
        ∃ L', ∃ C ∈ c.1, Directed.IsRelFramingOf I univ ξ' L' (s '' C) := fun c => by
      obtain ⟨C, hC, L', hL'⟩ := c.2
      exact ⟨L', C, hC, hL'⟩
    choose L hL using hex
    obtain ⟨hli, hsp⟩ := hA ξ' χ hξ' hst hcol _ Subtype.val L Subtype.val_injective hL
      fun C L' hC hL' => ⟨⟨Surface.SmoothRelMulticurveClass.mk C hC, C, ⟨hC, rfl⟩, L', hL'⟩,
        ⟨hC, rfl⟩⟩
    have : Module.Free R (Directed.RelSkeinModule o univ ξ' R A) :=
      Module.Free.of_basis (Module.Basis.mk hli hsp.ge)
    exact Module.Free.of_equiv e.symm
  · -- the basis: carry the chosen framings to standard position with the same centres
    intro hc L hL
    obtain ⟨ξ', χ, hξ', hst, hcen, ⟨e, he⟩, hcol⟩ :=
      exists_linearEquiv_isStandardEnds_centres hI o hps R A hξ hc
    have hP : {x : F | ∃ i, s x = ξ i 0} = {x : F | ∃ i, s x = ξ' i 0} := by
      ext x
      simp only [mem_ofPred_eq, hcen]
    obtain ⟨cls, hclsinj, hclsmem⟩ := exists_cast_smoothRelMulticurveClass hP
    have hex : ∀ c : Surface.SmoothRelMulticurveClass {x : F | ∃ i, s x = ξ i 0},
        ∃ L', (∃ C ∈ c, Directed.IsRelFramingOf I univ ξ' L' (s '' C)) ∧
          e (Directed.RelSkeinModule.mk o univ ξ R A (L c)) =
            Directed.RelSkeinModule.mk o univ ξ' R A L' := by
      intro c
      obtain ⟨C, hC, hfr⟩ := hL c
      obtain ⟨L', hL', hL'e⟩ := he C (L c) hC.1 hfr
      exact ⟨L', ⟨C, hC, hL'⟩, hL'e⟩
    choose L' hL' hL'e using hex
    obtain ⟨hli, hsp⟩ := hA ξ' χ hξ' hst hcol _ cls L' hclsinj
      (fun c => by
        obtain ⟨C, hC, hfr⟩ := hL' c
        exact ⟨C, (hclsmem c C).2 hC, hfr⟩)
      fun C L'' hC hL'' => by
        have hC' : Surface.IsSmoothRelMulticurve {x : F | ∃ i, s x = ξ i 0} C := by
          rw [hP]
          exact hC
        exact ⟨Surface.SmoothRelMulticurveClass.mk C hC', (hclsmem _ C).2 ⟨hC', rfl⟩⟩
    have hcomp : (fun c => Directed.RelSkeinModule.mk o univ ξ' R A (L' c)) =
        e ∘ fun c => Directed.RelSkeinModule.mk o univ ξ R A (L c) := funext fun c => (hL'e c).symm
    rw [hcomp] at hli hsp
    refine ⟨LinearIndependent.of_comp e.toLinearMap hli, ?_⟩
    have hmap : Submodule.map e.toLinearMap
        (Submodule.span R (range fun c => Directed.RelSkeinModule.mk o univ ξ R A (L c))) = ⊤ := by
      rw [Submodule.map_span, ← range_comp]
      exact hsp
    refine Submodule.map_injective_of_injective e.injective ?_
    rw [hmap, Submodule.map_top, LinearMap.range_eq_top.2 e.surjective]

end Skein
