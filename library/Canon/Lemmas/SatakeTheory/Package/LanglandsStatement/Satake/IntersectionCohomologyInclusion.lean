import Canon.Lemmas.LanglandsStatement.Satake.AmbientInclusion
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.CellIntersectionCohomology
import Canon.Lemmas.SatakeTheory.Package.SatakeCategory.PushforwardIntermediate

/-!
# Intersection cohomology modules in higher levels

Once `t^l` has level `N`, so has each point of the closure of its orbit, so the inclusion of the
ambient of level `N` in that of level `N + 1` carries the Schubert cell onto that of the next
level, and the direct image carries `IC_l` to `IC_l`.

## Main results

* `MatrixRealisation.schubertCell_succ`
* `MatrixRealisation.IsIntersectionCohomology.pushforwardDModule`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands

namespace SatakePackage.LanglandsStatement.MatrixRealisation

open _root_.LanglandsStatement

open SatakePackage

attribute [local instance] zariskiTopologyPoints

section Level

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}

/-- A loop of some level has every higher level. -/
theorem IsBounded.mono {N M : ℕ} {g : LoopGroup k H k} (h : ρ.IsBounded N g) (hNM : N ≤ M) :
    ρ.IsBounded M g :=
  fun j a b n hn => h j a b n (by omega)

variable (ρ) in
/-- Every loop has some level. -/
theorem exists_isBounded (g : LoopGroup k H k) : ∃ N, ρ.IsBounded N g := by
  obtain ⟨N, hN⟩ := Finset.exists_le (Finset.univ.image fun p : Σ j : Fin ρ.count,
    Fin (ρ.size j) × Fin (ρ.size j) => max
      (-(g.val.ofConv (ρ.coeff p.1 p.2.1 p.2.2)).order).toNat
      (-(g.val.ofConv (HopfAlgebra.antipode k (ρ.coeff p.1 p.2.1 p.2.2))).order).toNat)
  refine ⟨N, fun j a b n hn => ?_⟩
  have h := hN _ (Finset.mem_image.2 ⟨⟨j, a, b⟩, Finset.mem_univ _, rfl⟩)
  dsimp only at h
  exact ⟨HahnSeries.coeff_eq_zero_of_lt_order (by omega),
    HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩

end Level

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ} {l : X →+ ℤ}

include hG

/-- When `t^l` has level `N`, the inclusion carries the points of level `N` in the closure of its
orbit onto those of level `N + 1`. -/
theorem levelPoints_succ (hl : ρ.IsBounded N (P.loopPoint l))
    {s : Set ((loopQuotient k H).obj (CommAlgCat.of k k))} (hs : s ⊆ closure (P.arcOrbit l)) :
    ρ.levelPoints (N + 1) s = (ρ.ambientInclusion N k).left '' ρ.levelPoints N s := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨g, ⟨hg, hgs⟩, rfl⟩
    obtain ⟨g', hg', he⟩ := ρ.exists_isBounded_of_mem_closure hG P
      ((ρ.schubertPoints_nonempty_iff P).2 hl) (hs hgs)
    refine ⟨_, ⟨g', ⟨hg', he ▸ hgs⟩, rfl⟩, ?_⟩
    rw [ρ.ambientInclusion_loopClosedPoint N hg']
    exact (ρ.loopClosedPoint_eq_iff_class hG P (hg'.mono (by omega)) hg).2 he
  · rintro _ ⟨_, ⟨g, ⟨hg, hgs⟩, rfl⟩, rfl⟩
    exact ⟨g, ⟨hg.mono (by omega), hgs⟩, (ρ.ambientInclusion_loopClosedPoint N hg).symm⟩

/-- **The inclusion carries a Schubert cell onto that of the next level.** -/
theorem schubertCell_succ (hl : ρ.IsBounded N (P.loopPoint l)) :
    ρ.schubertCell P (N + 1) l = (ρ.ambientInclusion N k).left '' ρ.schubertCell P N l := by
  have := ρ.isClosedImmersion_ambientInclusion N k
  have hemb := (ρ.ambientInclusion N k).left.isClosedEmbedding
  change closure (ρ.levelPoints (N + 1) (P.arcOrbit l)) \
      closure (ρ.levelPoints (N + 1) (closure (P.arcOrbit l) \ P.arcOrbit l)) =
    (ρ.ambientInclusion N k).left '' (closure (ρ.levelPoints N (P.arcOrbit l)) \
      closure (ρ.levelPoints N (closure (P.arcOrbit l) \ P.arcOrbit l)))
  rw [ρ.levelPoints_succ hG P hl subset_closure, ρ.levelPoints_succ hG P hl Set.sdiff_subset,
    hemb.closure_image_eq, hemb.closure_image_eq, Set.image_sdiff hemb.injective]

variable {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}

/-- **The direct image of `IC_l` in the next level is `IC_l`.** -/
theorem IsIntersectionCohomology.pushforwardDModule (hM : ρ.IsIntersectionCohomology P N l M) :
    ρ.IsIntersectionCohomology P (N + 1) l
      ((ClassicalLanglands.pushforwardDModule (ρ.ambientInclusion N k)).obj M) := by
  have := ρ.isClosedImmersion_ambientInclusion N k
  refine ⟨hM.1.mono (by omega), ?_⟩
  rw [ρ.schubertCell_succ hG P hM.1]
  exact hM.2.pushforwardDModule _ (ρ.isLocallyClosed_schubertCell P l)

end SatakePackage.LanglandsStatement.MatrixRealisation

end
