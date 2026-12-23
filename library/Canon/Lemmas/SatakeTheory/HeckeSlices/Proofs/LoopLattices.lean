import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.InverseLattices
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.LatticeVariety
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.LoopSlice

/-!
# Modifications by loops and their lattices

Smooth locally a modification is by a loop.  If the lattice of the loop lies in a variety of
lattices, then it is a point of this variety.

## Main results

* `SatakeTheory.HeckeSlices.holdsSmoothLocally_isLoopModification`: modifications by loops.
* `SatakeTheory.HeckeSlices.disjoint_windowPoint_inv`: the lattice of the inverse loop.
* `SatakeTheory.HeckeSlices.exists_comp_schubertι_eq`: points of a variety of lattices.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
open LanglandsStatement.PuncturedDiscData
open SatakeTheory.CoarseFunctor SatakeTheory.Transforms
open SatakeTheory.OneLabel (HasLevel HoldsSmoothLocally IsLoopClass classWindow classWindow_left
  windowPoint)

namespace SatakeTheory.HeckeSlices

section Lattices

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ}
  {ρ : MatrixRealisation k H} {N : ℕ} {l : Λ →+ ℤ}

/-- The lattice of a loop over a field lies in a variety of lattices, or that of the inverse loop
lies off the variety of the opposite weight. -/
theorem disjoint_windowPoint_inv [CharZero k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] {K : Type u} [Field K] [Algebra k K] {R : CommAlgCat.{u} k}
    (hR : R = .of k K) {g : LoopGroup k H R} (hg : HasLevel ρ N g) (hg' : HasLevel ρ N g⁻¹)
    (hH : IsReductive k H) (hb : ρ.IsBounded N (T.loopPoint l))
    (h : ¬ Set.range (windowPoint hg) ⊆ ρ.schubertVariety T N (-l)) :
    Disjoint (Set.range (windowPoint hg')) (ρ.schubertVariety T N l) := by
  subst hR
  rw [← range_windowPoint_inv_subset_variety T hg hg' hH hb] at h
  have : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨s, rfl⟩ hs
  refine h ?_
  rintro _ ⟨t, rfl⟩
  exact Subsingleton.elim s t ▸ hs

variable [Algebra.FinitePresentation k H] {R : CommAlgCat.{u} k} {g : LoopGroup k H R}
  (hg : HasLevel ρ N g)

omit [IsAlgClosed k] in
/-- The points of the lattice of the class of a loop. -/
theorem range_comp_classWindow_subset {S : CommAlgCat.{u} k}
    (h : IsLoopClass ρ N (loopTorsorClass k H R g)) (f : R ⟶ S) :
    Set.range (testHom f ≫ classWindow h).left ⊆ Set.range (windowPoint hg) := by
  rintro _ ⟨s, rfl⟩
  exact ⟨(testHom f).left s, (congrArg (fun m : (testScheme R).left ⟶ _ => m ((testHom f).left s))
    (classWindow_left h hg rfl)).symm⟩

/-- **Lattices in a variety of lattices are points of it.** -/
theorem exists_comp_schubertι_eq (hR : _root_.IsReduced R)
    {c : (torsorGrassmannian (hopfGroup k H)).obj R} (h : IsLoopClass ρ N c)
    (hc : loopTorsorClass k H R g = c)
    (hl : Set.range (windowPoint hg) ⊆ ρ.schubertVariety T N l) :
    ∃ u : testScheme R ⟶ openPart (⊤ : (schubertScheme T ρ N l).left.Opens),
      u ≫ openPartι ⊤ ≫ schubertι T ρ N l = classWindow h := by
  have : AlgebraicGeometry.IsReduced (testScheme R).left :=
    inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (.of R)))
  have : IsClosedImmersion (schubertι T ρ N l).left :=
    inferInstanceAs (IsClosedImmersion (schubertIdeal T ρ N l).subschemeι)
  obtain ⟨u, hu⟩ := exists_lift_over_of_range_subset (schubertι T ρ N l) (classWindow h) (by
    rw [classWindow_left h hg hc]
    exact hl.trans (range_schubertι T ρ N l).ge)
  have : IsOpenImmersion (openPartι (⊤ : (schubertScheme T ρ N l).left.Opens)).left :=
    inferInstanceAs (IsOpenImmersion (⊤ : (schubertScheme T ρ N l).left.Opens).ι)
  obtain ⟨u', hu'⟩ := exists_lift_over_of_range_subset
    (openPartι (⊤ : (schubertScheme T ρ N l).left.Opens)) u (by simp)
  exact ⟨u', by rw [reassoc_of% hu', hu]⟩

end Lattices

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V}
  {hs : IsCoordinate X.hom s} {b : BunPoint X (hopfGroup k H)} {x : specOver b.algebra ⟶ X}
  {hx : ⊤ ≤ x.left ⁻¹ᵁ V} (σ : DiscFrame hV hs hx b.torsor)

/-- **Modifications are by loops, smooth locally.** -/
theorem holdsSmoothLocally_isLoopModification : HoldsSmoothLocally (IsLoopModification σ) :=
  fun z p => by
    obtain ⟨B, f, g, hf, hf', hg⟩ := exists_smooth_modificationClass
      (A := (Hecke.targetSlice b (oneTuple x)).p.obj z) σ (Hecke.modification z)
    obtain ⟨z', m, hm⟩ := (Hecke.targetSlice b (oneTuple x)).exists_lift z f
    obtain rfl := IsHomLift.codomain_eq (Hecke.targetSlice b (oneTuple x)).p f m
    obtain rfl := IsHomLift.eq_of_isHomLift (Hecke.targetSlice b (oneTuple x)).p f m
    exact ⟨z', m, ⟨g, hg.symm.trans ((sliceClass σ).map_cls m)⟩, hf, hf' p⟩

end SatakeTheory.HeckeSlices

end
