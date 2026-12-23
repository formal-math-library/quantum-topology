/-
The stable Madsen–Tillmann spectrum as a colimit of closed embeddings.
-/
import Canon.AlgebraicTopology.StableHomotopy.StableMadsenTillmann
import Canon.Lemmas.MilnorJoin.ClosedEmbedding
import Canon.Lemmas.StableHomotopy.ColimitCompact
import Canon.Lemmas.StableHomotopy.FiberComposite
import Canon.Lemmas.StableHomotopy.ThomClosedMap

/-!
# Connectivity of the maps into the stable Madsen–Tillmann spectrum

The equivariant stabilisation maps `Σᵐ MTH_m^β → Σᵐ⁺¹ MTH_{m+1}^β` are closed embeddings of T1
spaces, so the homotopy groups of `MTH^β` are the colimits of those of the stages.  Hence the
fibre of `Σᵐ MTH_m^β → MTH^β` has trivial `π_j` when the fibres of all later stabilisation maps
do, and `π_j` of the fibre of the `m`-th stabilisation map maps onto it when only the fibre of
`Σᵐ⁺¹ MTH_{m+1}^β → MTH^β` has.
-/

open CategoryTheory Matrix StiefelThom Topology

namespace GSpectrum

variable {G : Type} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  (F : ℕ → GSpectrum.{0} G) (f : ∀ m, F m ⟶ F (m + 1))

/-- For a sequence of closed embeddings of T1 spaces, the fibre of the map of a stage into the
colimit has trivial `π_j` when the fibres of all later maps of the sequence do. -/
theorem subsingleton_homotopyGroup_fiber_colimitIncl
    (hf : ∀ m q, IsClosedEmbedding (SequentialSpectrum.Hom.app (f m).hom q))
    (hT : ∀ m q, T1Space ((F m).space q)) (k : ℕ) (j : ℤ)
    (h : ∀ l, k ≤ l → Subsingleton ((SequentialSpectrum.fiber (f l).hom).homotopyGroup j)) :
    Subsingleton ((SequentialSpectrum.fiber (colimitIncl F f k).hom).homotopyGroup j) :=
  SequentialSpectrum.subsingleton_homotopyGroup_fiber_colimitIncl
    (fun m => (F m).toSequentialSpectrum) (fun m => (f m).hom) hf hT k j h

/-- The maps into the colimit are compatible, for the underlying maps of spectra. -/
theorem hom_comp_colimitIncl_hom (k : ℕ) :
    (f k).hom ≫ (colimitIncl F f (k + 1)).hom = 𝟙 _ ≫ (colimitIncl F f k).hom :=
  (SequentialSpectrum.colimitIncl_comp (fun m => (F m).toSequentialSpectrum)
    (fun m => (f m).hom) k).trans (Category.id_comp _).symm

end GSpectrum

namespace SymmetryType.Stabilization

variable {n : ℕ} [NeZero n] {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType n H}
  (T : S.Stabilization)

omit [NeZero n] in
/-- The action on the universal bundle with signs is continuous. -/
theorem continuous_smul_reflectionJoin (k : ℕ) :
    Continuous fun p : T.extendedGroup k ×
      ReflectionJoin (sign (T.extendedRep k)) (T.extendedEmbedding k).toMonoidHom =>
        p.1 • p.2 := by
  refine Continuous.prodMk ?_ ?_
  · exact ((T.continuous_extendedIncl k).comp continuous_fst).smul
      (continuous_fst.comp continuous_snd)
  · exact ((continuous_fst.comp (T.continuous_extendedHom k)).comp continuous_fst).mul
      (continuous_snd.comp continuous_snd)

/-- The spaces of the stages of the sequence are T1. -/
theorem t1Space_equivariantMadsenTillmannSuspension_space (k q : ℕ) :
    T1Space ((T.equivariantMadsenTillmannSuspension k).space q) := by
  have : T2Space (MilnorJoin.Point (T.extendedGroup (k + 1))) := MilnorJoin.t2Space_point
  have : T2Space (ReflectionJoin (sign (T.extendedRep k)) (T.extendedEmbedding k).toMonoidHom) :=
    inferInstanceAs (T2Space (MilnorJoin.Point (T.extendedGroup (k + 1)) × ℤˣ))
  exact Space.t1Space (continuous_snd.comp (T.continuous_extendedHom k))
    (T.continuous_smul_reflectionJoin k)

omit [NeZero n] in
/-- The equivariant stabilisation maps are closed embeddings on every space. -/
theorem isClosedEmbedding_equivariantSuspensionMap_app (k q : ℕ) :
    IsClosedEmbedding (SequentialSpectrum.Hom.app (T.equivariantSuspensionMap k).hom q) := by
  have hι : IsClosedEmbedding (MilnorJoin.mapFun (T.extendedIncl (k + 1))) := by
    refine MilnorJoin.isClosedEmbedding_mapFun ?_
    exact (T.continuous_extendedIncl (k + 1)).isClosedEmbedding
      (T.extendedIncl_injective (k + 1))
  have hf : IsClosedEmbedding (ReflectionJoin.map (sign (T.extendedRep k))
      (T.extendedEmbedding k).toMonoidHom (sign (T.extendedRep (k + 1)))
      (T.extendedEmbedding (k + 1)).toMonoidHom (T.extendedEmbedding (k + 1)).toMonoidHom) :=
    hι.prodMap IsClosedEmbedding.id
  exact Space.isClosedEmbedding_stab (ρ := rotation (T.extendedRep k))
    (ρ' := rotation (T.extendedRep (k + 1))) (φ := T.extendedIncl k) (fun _ => rfl)
    (ReflectionJoin.map_smul (fun _ => rfl) (fun _ => rfl)) hf
    (continuous_snd.comp (T.continuous_extendedHom (k + 1)))
    (T.continuous_smul_reflectionJoin (k + 1))
    (Space.stab_injective_of_apply_zero (fun _ => rfl) _ hf.injective fun γ' h =>
      MonoidHom.mem_range.1 (T.mem_range_extendedIncl k γ' h))

/-- When the fibres of all the stabilisation maps from the stage `k` on have trivial `π_j`, so
has the fibre of the map of the stage `k` into `MTH^β`. -/
theorem subsingleton_homotopyGroup_fiber_toEquivariantMadsenTillmann (j : ℤ) (k : ℕ)
    (h : ∀ l, k ≤ l → Subsingleton
      ((SequentialSpectrum.fiber (T.equivariantSuspensionMap l).hom).homotopyGroup j)) :
    Subsingleton
      ((SequentialSpectrum.fiber (T.toEquivariantMadsenTillmann k).hom).homotopyGroup j) :=
  GSpectrum.subsingleton_homotopyGroup_fiber_colimitIncl
    T.equivariantMadsenTillmannSuspension T.equivariantSuspensionMap
    T.isClosedEmbedding_equivariantSuspensionMap_app
    T.t1Space_equivariantMadsenTillmannSuspension_space k j h

/-- The stabilisation map and the map into `MTH^β` form a commutative square over the stage
`k`. -/
theorem equivariantSuspensionMap_hom_comp_toEquivariantMadsenTillmann (k : ℕ) :
    (T.equivariantSuspensionMap k).hom ≫ (T.toEquivariantMadsenTillmann (k + 1)).hom =
      𝟙 _ ≫ (T.toEquivariantMadsenTillmann k).hom :=
  GSpectrum.hom_comp_colimitIncl_hom T.equivariantMadsenTillmannSuspension
    T.equivariantSuspensionMap k

/-- When the fibre of the next map into `MTH^β` has trivial `π_j`, the group `π_j` of the fibre
of the stabilisation map maps onto that of the fibre of the map into `MTH^β`. -/
theorem surjective_homotopyGroupMap_fiberMap_toEquivariantMadsenTillmann (j : ℤ) (k : ℕ)
    (h : Subsingleton
      ((SequentialSpectrum.fiber (T.toEquivariantMadsenTillmann (k + 1)).hom).homotopyGroup j)) :
    Function.Surjective (SequentialSpectrum.Hom.homotopyGroupMap
      (SequentialSpectrum.fiberMap (𝟙 _) (T.toEquivariantMadsenTillmann (k + 1)).hom
        (T.equivariantSuspensionMap_hom_comp_toEquivariantMadsenTillmann k)) j) :=
  SequentialSpectrum.surjective_homotopyGroupMap_fiberMap_of_subsingleton_fiber
    (T.equivariantSuspensionMap k).hom j (T.toEquivariantMadsenTillmann (k + 1)).hom
    (T.toEquivariantMadsenTillmann k).hom
    (T.equivariantSuspensionMap_hom_comp_toEquivariantMadsenTillmann k) h

end SymmetryType.Stabilization
