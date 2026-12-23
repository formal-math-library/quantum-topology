import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.DegreeIdempotents
import Canon.Lemmas.MainEquivalence.Lines.PointModification
import Canon.Lemmas.MainEquivalence.Uniformisation.Glueing
import Canon.Lemmas.MainEquivalence.Uniformisation.PointCover
import Canon.Lemmas.StatementNotions.InducedBundle.AssociatedBundle
import Canon.Lemmas.StatementNotions.RankOne

/-!
# The degree of a line changed by a loop

A loop of a torus at a rational point of a curve changes a torsor with a section on the disc into
another one.  If a character has the value `t ^ n` at the loop, then the degree of the line of the
character goes down by `n`.

## Main results

* `SatakeTheory.MainEquivalence.hasFibreDegree_of_forall`: degrees are determined over fields.
* `SatakeTheory.MainEquivalence.exists_hasFibreDegree`: over a field there is a degree.
* `SatakeTheory.MainEquivalence.hasFibreDegree_move`: **the degree of the changed line.**
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands HopfAlgebra LanglandsStatement LanglandsSpectral
open ClassicalLanglands.Picard (exists_algHom_of_point specOver specOverMap)
open SatakeTheory.Tori (characterTorsor)
open scoped TensorProduct

namespace SatakeTheory.MainEquivalence

section Fields

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {R : Type u} [CommRing R]
  [Algebra k R] {L : (X ⊗ specOver k R).left.Modules}

/-- A line on a family of curves has a degree if it has this degree over all fields. -/
theorem hasFibreDegree_of_forall {d : ℤ}
    (h : ∀ (K : Type u) [Field K] [Algebra k K] (φ : R →ₐ[k] K),
      HasFibreDegree ((Scheme.Modules.pullback (X ◁ specOverMap φ).left).obj L) d) :
    HasFibreDegree L d := by
  intro K _ b s
  obtain ⟨alg, φ, hφ⟩ := exists_algHom_of_point (k := k) (R := R) s.left
  have hb : b = Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
    rw [← show s.left ≫ (specOver k R).hom = b from Over.w s, ← hφ]
    exact Over.w (specOverMap φ)
  subst hb
  obtain rfl : s = specOverMap φ := Over.OverMorphism.ext hφ.symm
  refine (h K φ K _ (𝟙 _)).of_iso ((Scheme.Modules.pullbackComp _ _).app L ≪≫
    (Scheme.Modules.pullbackCongr ?_).app L)
  rw [← Over.comp_left, ← whiskerLeft_comp, Category.id_comp]

/-- A line on a curve over a field has a degree. -/
theorem exists_hasFibreDegree [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
    (hL : L.IsInvertible) {K : Type u} [Field K] [Algebra k K] (φ : R →ₐ[k] K) :
    ∃ d, HasFibreDegree ((Scheme.Modules.pullback (X ◁ specOverMap φ).left).obj L) d := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨n, e, d, he, hd⟩ := C.exists_degree_idempotents (R := R) ⟨L, hL⟩
  obtain ⟨i, hi⟩ : ∃ i, φ (e i) ≠ 0 := by
    by_contra! h
    simpa [h] using congrArg φ he.complete
  exact ⟨d i, hd i K φ
    ((IsIdempotentElem.iff_eq_zero_or_one.1 ((he.idem i).map φ)).resolve_left hi)⟩

end Fields

section Torus

variable {k : Type u} [Field k] {Λ : Type u} [AddCommGroup Λ]

/-- The character of the multiplicative group goes to a given character of a torus. -/
theorem mapDomainBialgHom_zmultiples (χ : Λ) :
    AddMonoidAlgebra.mapDomainBialgHom k (zmultiplesHom Λ χ) (AddMonoidAlgebra.single 1 1) =
      AddMonoidAlgebra.single χ 1 :=
  (AddMonoidAlgebra.mapDomainBialgHom_single _ _ _).trans
    (congrArg (AddMonoidAlgebra.single · 1) (one_zsmul χ))

/-- The line of a character of a torus is that of the torsor of the multiplicative group. -/
theorem nonempty_characterLine_iso {Y : Over (Spec (CommRingCat.of k))}
    (P : SchemeTorsor (hopfGroup k (AddMonoidAlgebra k Λ)) Y) (χ : Λ) :
    Nonempty ((characterTorsor (AddMonoidAlgebra.mapDomainBialgHom k (zmultiplesHom Λ χ))
      P).characterLine ≅ P.associatedBundle (FDComod.character k χ)) := by
  let π := AddMonoidAlgebra.mapDomainBialgHom k (zmultiplesHom Λ χ)
  have : IsAffineHom (hopfGroup k (AddMonoidAlgebra k ℤ)).hom :=
    inferInstanceAs (IsAffineHom (Spec.map _))
  have := HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec π
  obtain ⟨e⟩ :=
    StatementNotions.nonempty_associatedBundle_inducedAlong π P (FDComod.character k (1 : ℤ))
  have i : (FDComod.character k (1 : ℤ)).restrict π.toCoalgHom ≅ FDComod.character k χ :=
    FDComod.isoOfBijective (FDComod.ofHom LinearMap.id (LinearMap.ext fun c =>
      congrArg (c ⊗ₜ[k] ·) (mapDomainBialgHom_zmultiples χ).symm)) Function.bijective_id
  exact ⟨e ≪≫ (associatedBundleFunctor Y.hom P.proj.left P.schemeAct P.schemeAct_proj).mapIso i⟩

end Torus

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t) {Λ : Type u}
  [AddCommGroup Λ] [Module.Finite ℤ Λ]

/-- **The degree of a line changed by a loop** goes down by the order of the character. -/
theorem hasFibreDegree_move {Q : OffPoint (hopfGroup k (AddMonoidAlgebra k Λ)) (pointCover ht)}
    (Y : Glueing Q) {γ : LoopGroup k (AddMonoidAlgebra k Λ) Q.algebra} {χ : Λ} {n : ℤ}
    (hγ : γ.val.ofConv (AddMonoidAlgebra.single χ 1) = HahnSeries.single n 1)
    (Y' : Glueing (Q.move (loopSection k (AddMonoidAlgebra k Λ) Q.algebra γ))) {d : ℤ}
    (h : HasFibreDegree (Y.torsor.associatedBundle (FDComod.character k χ)) d) :
    HasFibreDegree (Y'.torsor.associatedBundle (FDComod.character k χ)) (d - n) := by
  refine hasFibreDegree_of_forall fun K _ _ φ => ?_
  obtain ⟨d', h'⟩ := exists_hasFibreDegree (StatementNotions.isInvertible_of_rank_one
    (Module.finrank_self k ▸ Y'.torsor.isTorsorAction.isLocallyFreeOfRank_associatedBundle
      (FDComod.character k χ))) φ
  -- the glued bundles over the field
  let f : Q.algebra ⟶ .of k K := CommAlgCat.ofHom φ
  let E := Q.push f
  let γ' := (loopGroupPresheaf k (AddMonoidAlgebra k Λ)).map f γ
  let π := AddMonoidAlgebra.mapDomainBialgHom k (zmultiplesHom Λ χ)
  have : AddMonoid.FG Λ := AddGroup.fg_iff_addMonoid_fg.1 (Module.Finite.iff_addGroup_fg.1 ‹_›)
  obtain ⟨Z⟩ := Glueing.nonempty E
  obtain ⟨Z'⟩ := Glueing.nonempty (E.move (loopSection k _ (.of k K) γ'))
  let m := (Y.hom Z (Q.toPush f)).torsor
  let m' := (Y'.hom Z' (OffPoint.moveHom (Q.toPush f)
    (puncturedDiscOverMap_loopSection k _ f γ))).torsor
  obtain ⟨i⟩ := nonempty_characterLine_iso Z.torsor χ
  obtain ⟨i'⟩ := nonempty_characterLine_iso Z'.torsor χ
  have hZ : HasFibreDegree (characterTorsor π Z.torsor).characterLine d :=
    ((h.pullback _).of_iso (@asIso _ _ _ _ (pullbackComparison m _)
      (isIso_pullbackComparison m _))).of_iso i.symm
  have hZ' : HasFibreDegree (characterTorsor π Z'.torsor).characterLine d' :=
    (h'.of_iso (@asIso _ _ _ _ (pullbackComparison m' _)
      (isIso_pullbackComparison m' _))).of_iso i'.symm
  have : IsOpenImmersion ((pointCover ht).offMap.app (op (.of k K))).left :=
    inferInstanceAs (IsOpenImmersion (punctureAt x _).ι)
  have key : d = d' + n := by
    refine degree_eq_add_of_discMapOver (ht := ht) π
      (Subtype.range_coe.trans (Set.ext fun y => ?_)) Z.off Z'.off hZ hZ' rfl Z.frame_proj
      Z'.frame_proj rfl Z.comm Z'.comm ?_
    · exact not_congr (IsUniformizerAt.fst_eq_iff_mem_range x K y)
    · refine (congrArg (fun a => a (π (AddMonoidAlgebra.single 1 1)))
        (algHomEquivSpec.symm_apply_apply γ'.val.ofConv)).trans ?_
      refine (congrArg _ (mapDomainBialgHom_zmultiples χ)).trans
        ((congrArg (LaurentSeries.mapCoeffAlgHom φ) hγ).trans (HahnSeries.ext (funext fun m => ?_)))
      rw [LaurentSeries.coeff_mapCoeffAlgHom, HahnSeries.coeff_single, HahnSeries.coeff_single]
      split_ifs <;> simp
  rwa [key, add_sub_cancel_right]

end SatakeTheory.MainEquivalence

end
