import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Chain
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.Assembly
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.GradedMovieMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ColumnAbsorption
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.LayeredWindowGenerator
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.MovieSteps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.OuterStretch
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SmallDecomposition
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.WindowValue
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence

/-!
# Movies of isotopic cobordisms have equal formal maps up to homotopy and sign

Fine surfaces have values by small columns, and these absorb. Shared values stay shared apart
from windows and Morse windows have generators, so a window step of fine surfaces keeps values.
The steps of movies have their formal maps as stable values. So movies of isotopic cobordisms
have equal formal maps up to homotopy and sign: their surfaces are, after small shifts, joined by
fine surfaces changing in one window at a time. Moreover every movie has a formal map.

## Main results

* `Canon.LinkCobordism.toKobUpToSign_map_eq_of_isIsotopicRelBoundary`;
* `Canon.LinkHomology.Movie.exists_isFormalMovieMap`.
-/

noncomputable section

open Set

namespace Canon

open CategoryTheory BarNatan LinkHomology

namespace LinkHomology.Movie

variable {k : Type*} [CommRing k] {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}

/-- Every movie has a formal map. -/
theorem exists_isFormalMovieMap {D D' : LinkDiagram} {L L' : Link} {a b : ℝ} {V : D.Drawing L}
    {V' : D'.Drawing L'} (J : Movie T a V b V')
    (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar) :
    ∃ φ, J.IsFormalMovieMap k hD hD' φ :=
  (J.exists_isFormalMovieMap_isHomogeneousMap
    (fun _ _ hD hD' s => s.exists_isFormalStepMap_isHomogeneousMap k hD hD') hD hD').imp
      fun _ h => h.1

end LinkHomology.Movie

/-- The class of the formal map of a movie is the composite of those of its steps. -/
theorem LinkHomology.Movie.IsFormalMovieMap.isMovieValue {L₀ L₁ : Link}
    {T : LinkCobordism L₀ L₁} {D D' : LinkDiagram} {L L' : Link} {a b : ℝ} {V : D.Drawing L}
    {V' : D'.Drawing L'} {J : Movie T a V b V'} {φ : _}
    (hφ : J.IsFormalMovieMap ℤ V.isPlanar_ofLinkDiagram V'.isPlanar_ofLinkDiagram φ) :
    LinkCobordism.formalKhTheory.IsMovieValue T (fun X Y step ψ => ∃ χ,
      step.IsFormalStepMap ℤ X.drawing.isPlanar_ofLinkDiagram Y.drawing.isPlanar_ofLinkDiagram χ ∧
        ψ = (toKobUpToSign ℤ).map χ) J ((toKobUpToSign ℤ).map φ) := by
  induction J with
  | nil =>
    simp only [Movie.IsFormalMovieMap] at hφ
    rw [hφ]
    refine (LinkCobordism.ColumnTheory.IsMovieValue.eq_1 ..).mpr ?_
    exact (toKobUpToSign ℤ).map_id _
  | cons init step lt hs hsw ih =>
    simp only [Movie.IsFormalMovieMap] at hφ
    obtain ⟨hE, ψ, χ, hψ, hχ, rfl⟩ := hφ
    refine (LinkCobordism.ColumnTheory.IsMovieValue.eq_2 ..).mpr ?_
    exact ⟨_, _, ih hψ, ⟨χ, hχ, rfl⟩, (toKobUpToSign ℤ).map_comp _ _⟩

namespace LinkCobordism

/-- Movies of cobordisms isotopic relative to their ends have equal formal maps up to homotopy
and sign. -/
theorem toKobUpToSign_map_eq_of_isIsotopicRelBoundary (X Y : DrawnDiagram)
    (hX : (VirtualTangleDiagram.ofLinkDiagram X.diagram).IsPlanar)
    (hY : (VirtualTangleDiagram.ofLinkDiagram Y.diagram).IsPlanar)
    (T T' : LinkCobordism X.link Y.link) (h : T.IsIsotopicRelBoundary T')
    (J : Movie T 0 X.drawing 1 Y.drawing) (J' : Movie T' 0 X.drawing 1 Y.drawing) (φ φ' : _)
    (hφ : J.IsFormalMovieMap ℤ hX hY φ) (hφ' : J'.IsFormalMovieMap ℤ hX hY φ') :
    (toKobUpToSign ℤ).map φ = (toKobUpToSign ℤ).map φ' := by
  have := ColumnTheory.IsMovieValue.eq_of_local isLawful_formalKhTheory
    (fun _ _ G hG => IsFine.hasSmallValues hG) (fun _ _ G hG => IsFine.columnsAbsorb hG)
    (fun _ _ G G' hG hG' hs _ _ hψ hψ' => hs.value_eq hG hG' (IsFine.hasSmallValues hG)
      (IsFine.columnsAbsorb hG) (IsFine.hasSmallValues hG') (IsFine.columnsAbsorb hG')
      (IsFine.sharesApart hG hG') (hasMorseGenerators _) hψ hψ')
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ hab hsub hL hL' hswept ⟨_, hχ, e⟩ =>
      e ▸ hswept.isStableValue hab hsub hL hL' hχ)
    hφ.isMovieValue (ColumnTheory.HasValueWithin.refl (X := X) T.slice_zero)
    (ColumnTheory.HasValueWithin.refl (X := Y) T.slice_one) h hφ'.isMovieValue
    (ColumnTheory.HasValueWithin.refl (X := X) T'.slice_zero)
    (ColumnTheory.HasValueWithin.refl (X := Y) T'.slice_one)
  exact (((Category.id_comp _).trans (Category.comp_id _)).symm.trans this).trans
    ((Category.id_comp _).trans (Category.comp_id _))

end LinkCobordism

end Canon

end
