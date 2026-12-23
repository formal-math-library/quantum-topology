import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StratumParts
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-!
# Maps between perverse complexes

Let `K` and `L` be complexes on the stack of a closed braid. For every stratum with the inclusion
`i` let `i^* K` have cohomology in degrees up to a number `d`, and `i^! L` in degrees from `d` on.
This holds for perverse complexes. Then there are no maps from `K` to a negative shift of `L`. The
maps from `K` to `L` are torsion, if the maps between the cohomology sheaves of `i^* K` and `i^! L`
in degree `d` are torsion.

## Main results

* `WebsterWilliamson.eq_zero_of_isLE_of_isGE`: maps of negative degrees.
* `WebsterWilliamson.exists_isTorsionBetween_of_homology`: maps between perverse complexes.
-/

open CategoryTheory Limits DerivedCategory Triangulated StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open Charts

/-- A map from an object in degrees up to `d` to an object in degrees from `d` on vanishes, if its
cohomology in degree `d` does. -/
theorem eq_zero_of_homology_map {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    {X Y : DerivedCategory A} (d : ℤ) [hX : X.IsLE d] [hY : Y.IsGE d] {f : X ⟶ Y}
    (h : (homologyFunctor A d).map f = 0) : f = 0 := by
  let t : TStructure (DerivedCategory A) := TStructure.t
  have : t.IsLE X d := hX
  have : t.IsGE Y d := hY
  let g := t.liftTruncLE (t.descTruncGE f d) d
  have hg : (t.truncGEπ d).app X ≫ g ≫ (t.truncLEι d).app Y = f := by simp [g]
  have h₁ : Epi ((homologyFunctor A d).map ((t.truncGEπ d).app X)) :=
    (HomologySequence.epi_homologyMap_mor₂_iff _ (t.triangleLTGE_distinguished d X) d (d + 1)).2
      ((((t.truncLT d).obj X).isZero_of_isLE (d - 1) (d + 1) (by lia)
        (hX := inferInstanceAs (t.IsLE ((t.truncLT d).obj X) (d - 1)))).eq_of_tgt _ _)
  have h₂ : Mono ((homologyFunctor A d).map ((t.truncLEι d).app Y)) :=
    (HomologySequence.mono_homologyMap_mor₁_iff _ (t.triangleLEGT_distinguished d Y) (d - 1) d).2
      ((((t.truncGT d).obj Y).isZero_of_isGE (d + 1) (d - 1) (by lia)
        (hX := inferInstanceAs (t.IsGE ((t.truncGE (d + 1)).obj Y) (d + 1)))).eq_of_src _ _)
  have h₃ : (homologyFunctor A d).map g = 0 := by
    rw [← cancel_epi ((homologyFunctor A d).map ((t.truncGEπ d).app X)),
      ← cancel_mono ((homologyFunctor A d).map ((t.truncLEι d).app Y)), Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp, hg, h]
    simp
  obtain ⟨M, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE ((t.truncGE d).obj X) d
  obtain ⟨N, ⟨e'⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE ((t.truncLE d).obj Y) d
  obtain ⟨u, hu⟩ := (singleFunctor A d).map_surjective (e.inv ≫ g ≫ e'.hom)
  have hu₀ : u = 0 := by
    have h₄ := (singleFunctorCompHomologyFunctorIso A d).hom.naturality u
    have h₅ : (singleFunctor A d ⋙ homologyFunctor A d).map u = 0 := by simp [hu, h₃]
    rw [h₅, zero_comp] at h₄
    exact (cancel_epi _).1 (h₄.symm.trans comp_zero.symm)
  have hg₀ : g = 0 := by
    rw [hu₀, Functor.map_zero] at hu
    rw [← cancel_epi e.inv, ← cancel_mono e'.hom, Category.assoc, ← hu]
    simp
  rw [← hg, hg₀, zero_comp, comp_zero]

open QuotientStack

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {O : Type} [CommRing O] {ℓ : ℕ}

variable {K K' K'' L L' : DerivedCategory.Plus (WeilSheaf (braidStack w k) F O)}

/-- Powers of `ℓ` kill the maps between two complexes, if they kill the maps between their parts on
the strata. -/
theorem exists_isTorsionBetween_of_stratumPart
    (h : ∀ J, ∃ m, IsTorsionBetween ℓ m (stratumPart J false K) (stratumPart J false K')
      (stratumPart J false K'') (stratumPart J true L) (stratumPart J true L')) :
    ∃ m, IsTorsionBetween ℓ m K K' K'' L L' :=
  QuotientStack.exists_isTorsionBetween_of_partOn (List.nodup_finRange _) h

theorem nonempty_stratumPart_shift_iso (J : Finset (Fin w.length)) (m : ℤ) :
    Nonempty (stratumPart J true (L⟦m⟧) ≅ (stratumPart J true L)⟦m⟧) :=
  let _ (G : WeilSheaf (braidStack w k) F O ⥤ WeilSheaf (braidStack w k) F O) [G.Additive] :=
    G.rightDerivedPlusCommShift
  let c := braidStack.letter w k
  nonempty_partOn_shift_iso
    (U := fun a ↦ (restriction F O (c a).openPart ⋙
      extensionByZero F O (c a).openPart).rightDerivedFunctorPlus)
    (C := fun a ↦ (kernel (restrictionAdjunction F O (c a).openPart).unit).rightDerivedFunctorPlus)
    (List.finRange w.length) J L m

variable {d : Finset (Fin w.length) → ℤ} (hK : ∀ J, (stratumPart J false K).IsLE (d J))
  (hL : ∀ J, (stratumPart J true L).IsGE (d J))

include hK hL

/-- There are no maps of negative degree between perverse complexes. -/
theorem eq_zero_of_isLE_of_isGE {m : ℤ} (hm : m < 0) (f : K ⟶ L⟦m⟧) : f = 0 := by
  have key (J) (f : stratumPart J false K ⟶ stratumPart J true (L⟦m⟧)) : f = 0 := by
    obtain ⟨e⟩ := nonempty_stratumPart_shift_iso (L := L) J m
    have := hK J
    have := hL J
    have := Plus.TStructure.t.isGE_shift (stratumPart J true L) (d J) m (d J - m)
    have h : f ≫ e.hom = 0 := Plus.TStructure.t.zero _ (d J) (d J - m) (by lia)
    exact (cancel_mono e.hom).1 (h.trans zero_comp.symm)
  obtain ⟨_, h⟩ := exists_isTorsionBetween_of_stratumPart (ℓ := 1) (K' := K) (K'' := K) (L' := L⟦m⟧)
    fun J ↦ ⟨0, fun _ _ _ _ f ↦ ⟨0, by rw [key J f, zero_comp, comp_zero, smul_zero]⟩⟩
  simpa using h.exists_smul_eq_zero f

/-- The maps between perverse complexes are torsion, if the maps between the cohomology sheaves of
other complexes on the strata are torsion, and endomorphisms factor through these complexes. -/
theorem exists_isTorsionBetween_of_homology
    (h : ∀ J, ∀ (f : (Plus.homologyFunctor _ (d J)).obj (stratumPart J false K') ⟶
        (Plus.homologyFunctor _ (d J)).obj (stratumPart J false K''))
      (g : (Plus.homologyFunctor _ (d J)).obj (stratumPart J false K'') ⟶
        (Plus.homologyFunctor _ (d J)).obj (stratumPart J true L')), ∃ N : ℕ, ℓ ^ N • (f ≫ g) = 0) :
    ∃ m, IsTorsionBetween ℓ m K K' K'' L L' := by
  refine exists_isTorsionBetween_of_stratumPart fun J ↦ ⟨1, isTorsionBetween_one fun a f g b ↦ ?_⟩
  have := hK J
  have := hL J
  obtain ⟨N, hN⟩ := h J ((Plus.homologyFunctor _ _).map f) ((Plus.homologyFunctor _ _).map g)
  have h₁ : (Plus.homologyFunctor _ (d J)).map (ℓ ^ N • (a ≫ f ≫ g ≫ b)) = 0 := by
    rw [← Category.assoc f, ← Preadditive.comp_nsmul, ← Preadditive.nsmul_comp, Functor.map_comp,
      Functor.map_comp, Functor.map_nsmul, Functor.map_comp, hN, zero_comp, comp_zero]
  exact ⟨N, Plus.ι.map_injective ((eq_zero_of_homology_map (d J) h₁).trans
    (Functor.map_zero _ _ _).symm)⟩

end WebsterWilliamson
