import Canon.Models.CofiberSpectra.Collapse

namespace LevelCarriers

universe u

/-- The level carriers are compactly generated weak Hausdorff spaces. -/
theorem levelCGWH : CofiberSpectra.LevelCGWHStatement.{u} :=
  SuspensionCarrierCGWH.levelCGWH_of_mappingCone_wh fun _ _ _ _ _ _ _ _ f a₀ =>
    MappingConeClasses.weakHausdorffSpace_mappingCone f a₀

/-- The statement proved, unfolded: it is the one stated. -/
theorem levelCGWH_unfolded (A B : Type u) [TopologicalSpace A] [TopologicalSpace B]
    [CompactlyGeneratedSpace A] [CompactlyGeneratedSpace B] [WeakHausdorffSpace.{u} A]
    [WeakHausdorffSpace.{u} B] (f : C(A, B)) (a₀ : A) :
    (CompactlyGeneratedSpace (CofiberSpectra.SuspCarrier a₀) ∧
      WeakHausdorffSpace.{u} (CofiberSpectra.SuspCarrier a₀)) ∧
    (CompactlyGeneratedSpace (ContinuousMap.ReducedCone f a₀) ∧
      WeakHausdorffSpace.{u} (ContinuousMap.ReducedCone f a₀)) :=
  levelCGWH A B f a₀

/-- At one-point spaces the statement gives what the trivial case asks. -/
example (f : C(PUnit.{u + 1}, PUnit.{u + 1})) :
    WeakHausdorffSpace.{u} (ContinuousMap.ReducedCone f PUnit.unit) := by
  have : CompactlyGeneratedSpace PUnit.{u + 1} := inferInstance
  have : WeakHausdorffSpace.{u} PUnit.{u + 1} :=
    ⟨fun _ _ => (Set.subsingleton_of_subsingleton).isClosed⟩
  exact (levelCGWH PUnit PUnit f PUnit.unit).2.2

end LevelCarriers

namespace KificationLemmas

open CategoryTheory Topology TopologicalSpace

universe u

/-- The identity from the k-ification `k(X)` to `X` is continuous. -/
theorem continuous_toSpace (X : TopCat.{u}) :
    @Continuous X X (compactlyGenerated.{u} X) X.str id :=
  @continuous_from_compactlyGenerated X X X.str X.str id fun _ g => g.continuous

/-- A continuous map from a compact Hausdorff space into `X` is continuous into `k(X)`. -/
theorem continuous_toKification (X : TopCat.{u}) (S : CompHaus.{u}) (g : C(S, X)) :
    @Continuous S X _ (compactlyGenerated.{u} X) g := by
  have hF : Continuous[_, compactlyGenerated.{u} X]
      (fun x : (Σ i : (S : CompHaus.{u}) × C(S, X), i.1) => x.1.2 x.2) :=
    continuous_coinduced_rng
  have hσ := continuous_sigmaMk
    (σ := fun i : (S : CompHaus.{u}) × C(S, X) => (i.1 : Type u)) (i := ⟨S, g⟩)
  let : TopologicalSpace X := compactlyGenerated.{u} X
  exact hF.comp hσ

/-- A continuous map from a compact Hausdorff space `K` in universe `u` into `X` is continuous
into `k(X)`, stated for a plain type `K`. -/
theorem continuous_toKification' (X : TopCat.{u}) {K : Type u} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] {g : K → X} (hg : Continuous g) :
    @Continuous K X _ (compactlyGenerated.{u} X) g :=
  continuous_toKification X (CompHaus.of K) ⟨g, hg⟩

end KificationLemmas

namespace CofiberSpectra

open CategoryTheory Topology TopologicalSpace unitInterval KificationLemmas

universe u

/-- The k-ified based loop space of a weak Hausdorff space is weak Hausdorff. -/
theorem loopWH : LoopWHStatement.{u} := by
  intro A _ _ a
  let P := TopCat.of (Path a a)
  refine ⟨fun K g => ?_⟩
  refine UCompactlyGeneratedSpace.isClosed fun L h => ?_
  let g₀ : K → Path a a := fun k => g k
  let h₀ : L → Path a a := fun l => h l
  have hg₀ : Continuous g₀ :=
    @Continuous.comp _ _ _ _ (compactlyGenerated.{u} P) _ _ _ (continuous_toSpace P) g.continuous
  have hh₀ : Continuous h₀ :=
    @Continuous.comp _ _ _ _ (compactlyGenerated.{u} P) _ _ _ (continuous_toSpace P) h.continuous
  let E : Set (K × L) := {p | g₀ p.1 = h₀ p.2}
  have hE : IsClosed E := by
    have e : E = ⋂ s : I, {p : K × L | g₀ p.1 s = h₀ p.2 s} := by
      ext p
      simp only [Set.mem_iInter]
      exact ⟨fun hp s => congrArg (fun q : Path a a => q s) hp, fun hp => Path.ext (funext hp)⟩
    rw [e]
    refine isClosed_iInter fun s => ?_
    exact WeakHausdorffSpace.isClosed_eq'
      ⟨fun p : K × L => g₀ p.1 s, (Path.continuous_uncurry_iff.mpr hg₀).comp
        ((continuous_fst.prodMk continuous_const))⟩
      ⟨fun p : K × L => h₀ p.2 s, (Path.continuous_uncurry_iff.mpr hh₀).comp
        ((continuous_snd.prodMk continuous_const))⟩
  have e : h ⁻¹' Set.range g = Prod.snd '' E := by
    ext l
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨(k, l), congrArg (fun x : TopCat.toCompactlyGenerated.{u, u}.obj P => (x : P)) hk,
        rfl⟩
    · rintro ⟨⟨k, l'⟩, hkl, rfl⟩
      exact ⟨k, hkl⟩
  rw [e]
  exact isClosedMap_snd_of_compactSpace _ hE

end CofiberSpectra
