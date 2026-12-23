import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologyInclusion
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LevelDetection
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SatakeInvariance
import Canon.Lemmas.SatakeTheory.OpenWindow.ClassLevel
import Canon.Lemmas.SatakeTheory.PointWindow.LoopWindows

/-!
# Levels of loops with lattices in a variety

If the point of a cocharacter has a level, then so do all loops whose lattice lies in the variety of
the cocharacter.

## Main results

* `SatakeTheory.HeckeSlices.hasLevel_of_range_subset`
* `SatakeTheory.HeckeSlices.disjoint_windowPoint_of_avoiding`: lattices off the level.
* `SatakeTheory.HeckeSlices.exists_isIntersectionCohomology_of_le`: modules in higher levels.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry HopfAlgebra LanglandsTheory
  LanglandsStatement
open SatakeTheory.OneLabel (HasLevel ambientSmooth map_windowPoint windowPoint)
open SatakeTheory.OpenWindow (NaturalClass)

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (T : BorelTorus k H Λ) {ρ : MatrixRealisation k H} {N M : ℕ} {l : Λ →+ ℤ}
  (hH : IsReductive k H)

include hH

/-- The intersection cohomology of a weight exists in the higher levels. -/
theorem exists_isIntersectionCohomology_of_le {I : DModule (ambientSmooth ρ N).obj}
    (hI : ρ.IsIntersectionCohomology T N l I.obj) (hM : N ≤ M) :
    ∃ I' : DModule (ambientSmooth ρ M).obj, ρ.IsIntersectionCohomology T M l I'.obj := by
  induction M, hM using Nat.le_induction with
  | base => exact ⟨I, hI⟩
  | succ M hM ih =>
    obtain ⟨I', hI'⟩ := ih
    have h := hI'.pushforwardDModule hH T
    exact ⟨⟨_, h.2.1.1.1⟩, h⟩

attribute [local instance] zariskiTopologyPoints

/-- **Loops with a lattice in the variety of a weight** have the levels of the weight. -/
theorem hasLevel_of_range_subset {R : CommAlgCat.{u} k} [_root_.IsReduced R]
    (hb : ρ.IsBounded N (T.loopPoint l)) {g : LoopGroup k H R} (hM : N ≤ M) (hg : HasLevel ρ M g)
    (h : Set.range (windowPoint hg) ⊆ ρ.schubertVariety T M l) : HasLevel ρ N g := by
  induction M, hM using Nat.le_induction with
  | base => exact hg
  | succ M hM ih =>
    have := ρ.isClosedImmersion_ambientInclusion M k
    have hι := (ρ.ambientInclusion M k).left.isClosedEmbedding
    have hs : ρ.schubertVariety T (M + 1) l =
        (ρ.ambientInclusion M k).left '' ρ.schubertVariety T M l := by
      change closure (ρ.levelPoints (M + 1) _) = _ '' closure (ρ.levelPoints M _)
      rw [ρ.levelPoints_succ hH T (hb.mono hM) subset_closure, hι.closure_image_eq]
    rw [hs] at h
    obtain ⟨x, hx⟩ := exists_lift_of_range_subset (ρ.ambientInclusion M k).left (windowPoint hg)
      (h.trans (Set.image_subset_range _ _))
    have hg' := HasLevel.of_ambientInclusion hg hx
    refine ih hg' ?_
    rintro _ ⟨s, rfl⟩
    obtain ⟨y, hy, hys⟩ := h ⟨s, rfl⟩
    have he := congrArg (fun m => m.left s) (OneLabel.loopPointOver_ambientInclusion hg')
    exact hι.injective (hys.trans he.symm) ▸ hy

/-- **Modifications that avoid a level** have lattices off the varieties of its weights. -/
theorem disjoint_windowPoint_of_avoiding [Algebra.FinitePresentation k H] {V : ClassicalPrestack k}
    (c : NaturalClass H V) {z : V.obj} (hz : z ∈ Kashiwara.avoiding V {z | c.level ρ N z})
    {g : LoopGroup k H (V.p.obj z)} (hg : loopTorsorClass k H _ g = c.cls z)
    (hb : ρ.IsBounded N (T.loopPoint l)) (hM : N ≤ M) (hg' : HasLevel ρ M g⁻¹) :
    Disjoint (Set.range (windowPoint hg')) (ρ.schubertVariety T M l) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨(s : PrimeSpectrum (V.p.obj z)), rfl⟩ hs
  obtain ⟨K, f, hK, hK', hf⟩ : ∃ (K : CommAlgCat.{u} k) (f : V.p.obj z ⟶ K), Nontrivial K ∧
      _root_.IsReduced K ∧ ∀ t, PrimeSpectrum.comap f.hom.toRingHom t = s := by
    refine ⟨.of k s.asIdeal.ResidueField, CommAlgCat.ofHom (IsScalarTower.toAlgHom k _ _),
      inferInstanceAs (Nontrivial s.asIdeal.ResidueField),
      inferInstanceAs (_root_.IsReduced s.asIdeal.ResidueField), fun t => PrimeSpectrum.ext ?_⟩
    change t.asIdeal.comap (algebraMap _ s.asIdeal.ResidueField) = _
    rw [(Ideal.eq_bot_or_top t.asIdeal).resolve_right t.isPrime.ne_top]
    exact s.asIdeal.ker_algebraMap_residueField
  obtain ⟨b, φ, hφ⟩ := V.exists_lift z f
  obtain rfl := IsHomLift.codomain_eq V.p f φ
  obtain rfl := IsHomLift.eq_of_isHomLift V.p f φ
  have h := hasLevel_of_range_subset T hH hb hM (hg'.map (V.p.map φ).hom) (by
    rw [← map_windowPoint]
    rintro _ ⟨t, rfl⟩
    exact (hf t).symm ▸ hs)
  rw [map_inv] at h
  have h' := h.2
  rw [inv_inv] at h'
  refine hz b φ hK ⟨_, ⟨h', h.1⟩, ?_⟩
  rw [← c.map_cls φ, ← hg]
  exact (map_loopTorsorClass k H _ g).symm

end SatakeTheory.HeckeSlices

end
