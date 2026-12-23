import Canon.Lemmas.MainEquivalence.Covectors.FormBaseChange
import Canon.Lemmas.MainEquivalence.Uniformisation.ArcForms
import Canon.Lemmas.MainEquivalence.Uniformisation.DiscCentre

/-!
# Images of covectors of bundles changed by loops

A map of bundles respects their frames on the disc.  It gives a map of the bundles changed by a loop
and its image, and a covector that is moved to the first of them has for image the one that is moved
to the second.

## Main results

* `SatakeTheory.MainEquivalence.IsMoved.isMap`, `SatakeTheory.MainEquivalence.IsMoved.of_isMap`: images
  of moved covectors.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DerivedGeometry
  ClassicalLanglands HopfAlgebra LanglandsStatement LaurentSeries Opposite
open DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor
open scoped LaurentSeries PowerSeries

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t} {E E' : BunPoint X (hopfGroup k H)} {r : DiscFrame ht E}
  {r' : DiscFrame ht E'} {u : E ⟶ E'}
  (hu : r'.hom ≫ u.torsor.hom = (pointCover ht).disc.map u.map.op ≫ r.hom)

omit [Algebra.FiniteType k H] hu in
/-- A factor of a map of bundles that respects the frames on the disc respects them. -/
theorem comp_torsor_hom_eq_of_comp {E'' : BunPoint X (hopfGroup k H)} {r'' : DiscFrame ht E''}
    {v : E' ⟶ E''} {w : E ⟶ E''} (h : u ≫ v = w)
    (hu : r'.hom ≫ u.torsor.hom = (pointCover ht).disc.map u.map.op ≫ r.hom)
    (hw : r''.hom ≫ w.torsor.hom = (pointCover ht).disc.map w.map.op ≫ r.hom) :
    r''.hom ≫ v.torsor.hom = (pointCover ht).disc.map v.map.op ≫ r'.hom := by
  subst h
  let d := (pointCover ht).disc
  refine u.torsor.isPullback.hom_ext ?_ ?_
  · exact (Category.assoc _ _ _).trans (hw.trans ((congrArg (· ≫ r.hom)
      (d.map_comp v.map.op u.map.op)).trans ((Category.assoc _ _ _).trans
        ((congrArg (d.map v.map.op ≫ ·) hu).symm.trans (Category.assoc _ _ _).symm))))
  · exact (Category.assoc _ _ _).trans ((congrArg (r''.hom ≫ ·) v.torsor.isPullback.w).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) r''.hom_proj).trans
        (((pointCover ht).discMap.naturality v.map.op).symm.trans
          ((congrArg (d.map v.map.op ≫ ·) r'.hom_proj).symm.trans (Category.assoc _ _ _).symm)))))

/-- The restriction of a map of bundles that respects the frames on the disc. -/
abbrev restrictOff : r.offPoint ⟶ r'.offPoint :=
  (Glueing.ofFrame (C := pointCover ht) E r.hom r.hom_proj).restrictHom
    (Glueing.ofFrame (C := pointCover ht) E' r'.hom r'.hom_proj) u hu

variable {g : LoopGroup k H E.algebra} {g' : LoopGroup k H E'.algebra}
  (hg : pointsMap k H (mapCoeffAlgHom u.map.hom) g = g')

/-- The restriction of a map of bundles, with both bundles changed by a loop. -/
def moveOff : r.offPoint.move (loopSection k H E.algebra g) ⟶
    r'.offPoint.move (loopSection k H E'.algebra g') :=
  OffPoint.moveHom (restrictOff hu)
    ((puncturedDiscOverMap_loopSection (k := k) (H := H) u.map g).trans (congrArg _ hg))

variable {F : Glueing (r.offPoint.move (loopSection k H E.algebra g))}
  {F' : Glueing (r'.offPoint.move (loopSection k H E'.algebra g'))}
  {ξ : Covector (X := bunStack X (hopfGroup k H)) E}
  {ξ' : Covector (X := bunStack X (hopfGroup k H)) E'}
  {ζ : Covector (X := bunStack X (hopfGroup k H)) F.toBun}
  {ζ' : Covector (X := bunStack X (hopfGroup k H)) F'.toBun}

/-- **Images of moved covectors**: a covector of a bundle changed by a loop has for image the one
that is moved in the same way. -/
theorem IsMoved.isMap [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    {ι Λ Y : Type*} [AddCommGroup Λ] [AddCommGroup Y] (D : CellDatum k H ι Λ Y) [Finite ι]
    [Module.Finite ℤ Λ] (h : ξ.IsMap u ξ') (hζ : IsMoved r ξ g ζ) (hζ' : IsMoved r' ξ' g' ζ') :
    ζ.IsMap (F.hom F' (moveOff hu hg)) ζ' := by
  have : Algebra.Smooth k H := hH.1
  have : AlgebraicGeometry.IsIntegral X.left := CurveBridge.isIntegral X.hom
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  obtain ⟨ζ₁, h₁, -⟩ := existsUnique_isMap_bunStack hμ ζ (F.hom F' (moveOff hu hg))
  let f := mapCoeffAlgHom u.map.hom
  have key (v : tangentSpace k H E.algebra⸨X⸩) :
      F'.loopForm ζ₁ (tangentBaseChange f v) = F'.loopForm ζ' (tangentBaseChange f v) := by
    have hv : tangentAdjoint g' (tangentBaseChange f v) =
        tangentBaseChange f (tangentAdjoint g v) :=
      (congrArg (tangentAdjoint · (tangentBaseChange f v)) hg.symm).trans
        (tangentMap_tangentAdjoint f g v).symm
    have h₂ := (loopForm_discFrame F' ζ' (tangentBaseChange f v)).symm.trans
      ((hζ' _).trans (congrArg (loopForm r' ξ') hv))
    refine (Glueing.loopForm_of_isMap h₁ v).trans (Eq.trans ?_
      (h₂.trans (loopForm_of_isMap_of_frame hu h _)).symm)
    exact congrArg u.map.hom ((loopForm_discFrame F ζ v).symm.trans (hζ v))
  obtain rfl : ζ₁ = ζ' := Glueing.eq_of_loopForm_eq hH fun v => DFunLike.congr_fun
    (D.eq_of_forall_single (θ := F'.loopForm ζ₁) (θ' := F'.loopForm ζ') (F'.loopForm_smul ζ₁)
      (F'.loopForm_smul ζ') (F'.loopForm_integral ζ₁) (F'.loopForm_integral ζ') fun n v => by
        have e := key ((HahnSeries.single n 1 : E.algebra⸨X⸩) •
          tangentBaseChange (Algebra.ofId k E.algebra⸨X⸩) v)
        have e₁ : f (HahnSeries.single n 1) = HahnSeries.single n 1 :=
          (HahnSeries.map_single u.map.hom.toRingHom.toAddMonoidHom.toZeroHom).trans
            (congrArg _ (map_one u.map.hom))
        have e₂ : f.comp (Algebra.ofId k E.algebra⸨X⸩) = Algebra.ofId k E'.algebra⸨X⸩ :=
          Subsingleton.elim _ _
        rw [tangentBaseChange_smul, tangentBaseChange_comp, e₁, e₂] at e
        exact e) v
  exact h₁

/-- **Images of moved covectors are moved.** -/
theorem IsMoved.of_isMap [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    {ι Λ Y : Type*} [AddCommGroup Λ] [AddCommGroup Y] (D : CellDatum k H ι Λ Y) [Finite ι]
    [Module.Finite ℤ Λ] (h : ξ.IsMap u ξ') (hζ : IsMoved r ξ g ζ)
    (h' : ζ.IsMap (F.hom F' (moveOff hu hg)) ζ') : IsMoved r' ξ' g' ζ' := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  obtain ⟨ζ₁, h₁⟩ := exists_isMoved r' ξ' g' F' fun v => by
    suffices key : ∀ p : E'.algebra⟦X⟧, loopForm r' ξ' (tangentAdjoint g' (integral (p • v))) = 0 by
      simpa using key 1
    have hv := (D.span_tangentBaseChange E'.algebra⟦X⟧).ge (Submodule.mem_top (x := v))
    induction hv using Submodule.span_induction with
    | zero =>
      have h₀ : integral (0 : tangentSpace k H E'.algebra⟦X⟧) = 0 := by
        simpa using (smul_integral (0 : E'.algebra⟦X⟧) (0 : tangentSpace k H E'.algebra⟦X⟧)).symm
      exact fun p => by rw [smul_zero, h₀, map_zero, map_zero]
    | add x y _ _ hx hy =>
      exact fun p => by
        rw [smul_add, integral, tangentBaseChange_add, map_add, map_add, hx, hy, add_zero]
    | smul f x _ hx => exact fun p => by rw [smul_smul]; exact hx _
    | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      intro p
      have h₁ : tangentAdjoint g' (tangentBaseChange (Algebra.ofId k E'.algebra⸨X⸩) v) =
          tangentBaseChange (mapCoeffAlgHom u.map.hom)
            (tangentAdjoint g (tangentBaseChange (Algebra.ofId k E.algebra⸨X⸩) v)) := by
        rw [tangentMap_tangentAdjoint, tangentBaseChange_comp]
        exact congrArg₂ (fun a b => tangentAdjoint a (tangentBaseChange b v)) hg.symm
          (Subsingleton.elim _ _)
      rw [integral_smul_ofId, map_smul, h₁]
      let G := Glueing.ofFrame (C := pointCover ht) E' r'.hom r'.hom_proj
      exact D.baseChange_eq_zero u.map.hom (θ := loopForm r ξ) (θ' := loopForm r' ξ')
        (G.loopForm_smul ξ') (G.loopForm_integral ξ') (loopForm_of_isMap_of_frame hu h) (fun q => by
          rw [← map_smul, ← integral_smul_ofId]
          exact hζ.loopForm_eq_zero _) p
  rwa [(existsUnique_isMap_bunStack hμ ζ (F.hom F' (moveOff hu hg))).unique h'
    (hζ.isMap hu hg hH D h h₁)]

end SatakeTheory.MainEquivalence

end
