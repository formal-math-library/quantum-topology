import Canon.Lemmas.DerivedGeometry.BaseChange.PointSlice
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.LeftAnodyneFactorisation
import Canon.Lemmas.InfinityCat.LeftStraighten.VerticalPaths

/-!
# Paths in the fibres of a map of prestacks

For a left fibration `P ⟶ V` of prestacks the paths in `P` over constant paths of `V` form a
prestack. Both ends of the paths are equivalences with `P`.

## Main definitions

* `SatakeTheory.MainEquivalence.verticalPaths`, with the two ends and the constant paths.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack

noncomputable section

/-- An edge over an identity is a vertical path. -/
theorem SSet.VerticalPath.exists_of_edge {E B : SSet.{u}} {p : E ⟶ B} {a b : E _⦋0⦌}
    (e : Edge a b) {v : B _⦋0⦌} (he : p.app _ e.edge = B.σ 0 v) :
    ∃ y : (VerticalPath p) _⦋0⦌, (VerticalPath.source p).app _ y = a ∧
      (VerticalPath.target p).app _ y = b := by
  have hs : SSet.yonedaEquiv.symm (B.σ 0 v) = SSet.const (X := Δ[1]) v :=
    SSet.yonedaEquiv.symm_apply_eq.2 (congrArg (fun ψ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ =>
      B.map ψ.op v) (SimplexCategory.eq_const_to_zero _))
  have hE : (snd Δ[0] Δ[1] ≫ SSet.yonedaEquiv.symm e.edge) ≫ p = fst _ _ ≫ SSet.const v := by
    rw [Category.assoc, SSet.comp_const]
    refine (congrArg (snd _ _ ≫ ·) ?_).trans (SSet.comp_const (snd Δ[0] Δ[1]) v)
    refine Eq.trans ?_ hs
    rw [← he]
    exact SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_comp]; simp)
  refine ⟨(VerticalPath.curry p _ hE).app _ (SSet.yonedaEquiv (𝟙 Δ[0])), ?_, ?_⟩
  · have h := VerticalPath.comp_source p (VerticalPath.curry p _ hE)
    rw [VerticalPath.whiskerRight_curry_ev, ι₀_snd_yonedaEquiv_symm, e.src_eq] at h
    exact (congrArg (fun f => f.app _ (SSet.yonedaEquiv (𝟙 Δ[0]))) h).trans (yonedaEquiv_const a)
  · have h := VerticalPath.comp_target p (VerticalPath.curry p _ hE)
    rw [VerticalPath.whiskerRight_curry_ev, ι₁_snd_yonedaEquiv_symm, e.tgt_eq] at h
    exact (congrArg (fun f => f.app _ (SSet.yonedaEquiv (𝟙 Δ[0]))) h).trans (yonedaEquiv_const b)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {V P : Prestack k} (π : P ⟶ V)
  (hπ : leftFibrations (Hom.points π))

/-- The paths in a prestack over constant paths of another one. -/
def verticalPaths : Prestack k :=
  ⟨Over.mk (VerticalPath.source (Hom.points π) ≫ P.proj),
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
      (MorphismProperty.antitone_rlp (fun _ _ i hi => leftAnodyne_le_monomorphisms i
        (leftHornInclusions_le_leftAnodyne i hi)) _ hπ.rlp_monomorphisms_source) P.property⟩

/-- The start of a path. -/
def verticalPaths.start : verticalPaths π hπ ⟶ P :=
  ObjectProperty.homMk (Over.homMk (VerticalPath.source (Hom.points π)) rfl)

/-- The end of a path. -/
def verticalPaths.finish : verticalPaths π hπ ⟶ P :=
  ObjectProperty.homMk (Over.homMk (VerticalPath.target (Hom.points π)) (by
    change VerticalPath.target (Hom.points π) ≫ P.proj =
      VerticalPath.source (Hom.points π) ≫ P.proj
    rw [← Hom.points_proj π, VerticalPath.target_comp_assoc, VerticalPath.source_comp_assoc]))

/-- The constant paths. -/
def verticalPaths.refl : P ⟶ verticalPaths π hπ :=
  ObjectProperty.homMk (Over.homMk (VerticalPath.refl (Hom.points π))
    (VerticalPath.refl_source_assoc _ _))

theorem verticalPaths.start_comp : start π hπ ≫ π = finish π hπ ≫ π :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    ((VerticalPath.source_comp _).trans (VerticalPath.target_comp _).symm))

theorem verticalPaths.refl_start : refl π hπ ≫ start π hπ = 𝟙 P :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (VerticalPath.refl_source _))

theorem verticalPaths.refl_finish : refl π hπ ≫ finish π hπ = 𝟙 P :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (VerticalPath.refl_target _))

theorem verticalPaths.isEquivalence_start :
    InfinityCat.IsEquivalence (Hom.points (start π hπ)) := by
  have := pointSlice.quasicategory_base P
  have := pointSlice.quasicategory_base (verticalPaths π hπ)
  exact isEquivalence_of_trivialFibration _ fun n =>
    hπ.rlp_monomorphisms_source _ (MorphismProperty.monomorphisms.infer_property _)

end SatakeTheory.MainEquivalence

end
