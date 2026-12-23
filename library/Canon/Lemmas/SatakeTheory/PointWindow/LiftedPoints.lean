import Canon.Lemmas.LanglandsStatement.Satake.CellStrata
import Canon.Lemmas.SatakeTheory.PointWindow.LocalLoops

/-!
# Points of the part of a level come from loops locally

The points of loops of level `N` of a connected reductive group over the ground field are the
closed points of a closed part of the lattice ambient.  A point of this part with values in a
reduced algebra is Zariski locally the point of a loop of level `N`.

## Main results

* `SatakeTheory.OneLabel.exists_loop_of_closedPoints`, `SatakeTheory.OneLabel.exists_loop_of_point`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement HopfAlgebra

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {N b : ℕ} {R : Type u} [CommRing R] [Algebra k R]
  [_root_.IsReduced R]

/-- **Points of a closed part come from loops locally** if its closed points are those of loops. -/
theorem exists_loop_of_closedPoints {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ)
    (hN : N ≤ b) {T : Set (ρ.latticeAmbient b k).left} (hT : IsClosed T)
    (hTg : T ∩ closedPoints _ ⊆ ρ.loopClosedPoint b '' {g | ρ.IsBounded N g})
    {a : Spec (.of R) ⟶ (ρ.latticeAmbient b k).left}
    (ha : a ≫ (ρ.latticeAmbient b k).hom = Spec.map (CommRingCat.ofHom (algebraMap k R)))
    (haT : Set.range a ⊆ T) (p : PrimeSpectrum R) :
    ∃ f ∉ p.asIdeal, ∃ (g : LoopGroup k H (Localization.Away f)) (hg : HasLevel ρ N g),
      windowPoint (hg.mono hN) =
        Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))) ≫ a := by
  have := jacobsonSpace_latticeAmbient ρ (N := b)
  obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints (Z := closure {a p}) ⟨_, subset_closure rfl⟩
    isClosed_closure.isLocallyClosed
  obtain ⟨g, hg, rfl⟩ := hTg ⟨hT.closure_subset_iff.2
    (Set.singleton_subset_iff.2 (haT ⟨p, rfl⟩)) hz, hzc⟩
  obtain ⟨A, _, _, c, _, hc, hcg, h⟩ := exists_chart_loops hμ hg hN hT hTg
  have hp : p ∈ a ⁻¹' Set.range c :=
    (specializes_iff_mem_closure.2 hz).mem_open c.isOpenEmbedding.isOpen_range hcg
  obtain ⟨_, ⟨f, rfl⟩, hf, hfc⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens
    |>.exists_subset_of_mem_open hp (c.isOpenEmbedding.isOpen_range.preimage a.continuous)
  refine ⟨f, hf, ?_⟩
  let l := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f)))
  have hl : Set.range (l ≫ a) ⊆ Set.range c := by
    rintro _ ⟨q, rfl⟩
    refine hfc ?_
    have := (PrimeSpectrum.localization_away_comap_range (Localization.Away f) f).le ⟨q, rfl⟩
    exact this
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (IsOpenImmersion.lift c (l ≫ a) hl)
  have hφc : Spec.map φ ≫ c = l ≫ a := by rw [hφ, IsOpenImmersion.lift_fac]
  have hk : CommRingCat.ofHom (algebraMap k A) ≫ φ =
      CommRingCat.ofHom (algebraMap k (Localization.Away f)) := by
    refine Spec.map_injective ?_
    rw [Spec.map_comp, ← hc, ← Category.assoc, hφc, Category.assoc, ha, ← Spec.map_comp]
    rfl
  let φ' : A →ₐ[k] Localization.Away f :=
    { φ.hom with commutes' := fun r => RingHom.congr_fun (congrArg CommRingCat.Hom.hom hk) r }
  have : _root_.IsReduced (Localization.Away f) := inferInstance
  obtain ⟨y, hy, e⟩ := h (Localization.Away f) φ' (by
    refine Set.Subset.trans ?_ haT
    rw [show Spec.map (CommRingCat.ofHom φ'.toRingHom) ≫ c = l ≫ a from hφc]
    rintro _ ⟨q, rfl⟩
    exact ⟨l q, rfl⟩)
  exact ⟨y, hy, e.trans hφc⟩

/-- **Points of the part of level `N` come from loops locally.** -/
theorem exists_loop_of_point [CharZero k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] (hH : IsReductive k H) (P : BorelTorus k H X)
    {a : Spec (.of R) ⟶ (ρ.latticeAmbient N k).left}
    (ha : a ≫ (ρ.latticeAmbient N k).hom = Spec.map (CommRingCat.ofHom (algebraMap k R)))
    (hT : Set.range a ⊆ closure (ρ.levelPoints N Set.univ)) (p : PrimeSpectrum R) :
    ∃ f ∉ p.asIdeal, ∃ (g : LoopGroup k H (Localization.Away f)) (hg : HasLevel ρ N g),
      windowPoint hg = Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))) ≫ a := by
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  refine exists_loop_of_closedPoints hμ le_rfl isClosed_closure ?_ ha hT p
  let := zariskiTopologyPoints (F := loopQuotient k H)
  rw [ρ.closure_levelPoints_inter_closedPoints_eq hH P isClosed_univ]
  exact Set.image_mono fun g hg => hg.1

end SatakeTheory.OneLabel

end
