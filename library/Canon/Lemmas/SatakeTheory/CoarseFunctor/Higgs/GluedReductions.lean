import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelPoints
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.InducedExists
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Reductions

/-!
# Reductions of glued torsors

A torsor glued from an open and a disc is a reduction of another one to a subgroup if it is so on
the open, and the frames on the disc correspond up to a point of the group on the disc.

## Main results

* `SatakeTheory.CoarseFunctor.DiscCover.Glued.exists_torsorMapAlong`
* `SatakeTheory.CoarseFunctor.DiscCover.Glued.along_ext`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open LanglandsSpectral (TorsorMapAlong)
open scoped MonObj

namespace SatakeTheory.CoarseFunctor.DiscCover

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'} {Y Y' : Over (Spec (CommRingCat.of k))}
  [Algebra.FinitePresentation k H]

variable (π) in
/-- Induced torsors exist. -/
theorem exists_induced (E : SchemeTorsor (hopfGroup k H') Y) :
    ∃ I : SchemeTorsor (hopfGroup k H) Y,
      Nonempty (TorsorMapAlong π E I) := by
  have := flat_hopfGroup (k := k) (H := H)
  have := locallyOfFinitePresentation_hopfGroup (k := k) (H := H)
  have : IsAffineHom (hopfGroup k H).hom :=
    inferInstanceAs (IsAffineHom (Spec.map _))
  have := BorelTorus.isMonHom_algHomEquivSpec π
  obtain ⟨I, t, ht, ht'⟩ := E.exists_induced_of_monHom (algHomEquivSpec (π : H →ₐ[k] H'))
  exact ⟨I, ⟨t, ht, ht'⟩⟩

/-- **Reductions of glued torsors**: a map along a homomorphism of groups on the open extends if
it takes the frame to a translate of the other one by a point of the group on the disc. -/
theorem Glued.exists_torsorMapAlong {C : DiscCover Y}
    {P : SchemeTorsor (hopfGroup k H') C.off} {τ : C.punctured ⟶ P.tot}
    (E : C.Glued P τ) (hτ : τ ≫ P.proj = C.toOff)
    {O : SchemeTorsor (hopfGroup k H) C.off} {τ' : C.punctured ⟶ O.tot}
    (N : C.Glued O τ') (m : TorsorMapAlong π P O)
    (c : C.disc ⟶ hopfGroup k H)
    (hm : τ ≫ m.hom = lift τ' (C.toDisc ≫ c) ≫ O.act) :
    ∃ n : TorsorMapAlong π E.torsor N.torsor, E.off.hom ≫ n.hom = m.hom ≫ N.off.hom ∧
      E.frame ≫ n.hom = lift N.frame c ≫ N.torsor.act := by
  obtain ⟨I, ⟨t⟩⟩ := exists_induced π E.torsor
  have hσ : (E.frame ≫ t.hom) ≫ I.proj = C.discι := by
    rw [Category.assoc, t.hom_proj, E.frame_proj]
  obtain ⟨t₀, ht₀⟩ := exists_torsorMapAlong_comp t E.off (MapOver.ofPullback I C.offι)
  obtain ⟨m₁, hm₁⟩ := exists_mapOver_along t₀ m (MapOver.idMap P rfl)
  replace hm₁ : t₀.hom ≫ m₁.hom = m.hom := hm₁.trans (Category.id_comp _)
  have hτ₀ : C.puncturedFrame I hσ = τ ≫ t₀.hom := by
    refine (I.isPullback_pullbackFst C.offι).hom_ext ?_ ?_
    · refine (IsPullback.lift_fst _ _ _ _).trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (τ ≫ ·) ht₀).symm
      rw [reassoc_of% E.comp_off]
    · rw [puncturedFrame_proj, Category.assoc, t₀.hom_proj, hτ]
  obtain ⟨n, hn, hn'⟩ : ∃ n : MapOver (𝟙 Y) I N.torsor,
      I.pullbackFst C.offι ≫ n.hom = m₁.hom ≫ N.off.hom ∧
        (E.frame ≫ t.hom) ≫ n.hom = lift (𝟙 _ ≫ N.frame) c ≫ N.torsor.act :=
    N.exists_map (f := 𝟙 Y) ⟨𝟙 _, 𝟙 _, 𝟙 _, by simp, by simp, by simp, by simp⟩
      (.ofFrame C I hσ) m₁ c (by rw [hτ₀, Category.assoc, hm₁, hm, Category.id_comp])
      (C.puncturedFrame_proj I hσ)
  refine ⟨⟨t.hom ≫ n.hom, ?_, ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, n.isPullback.w, Category.comp_id, t.hom_proj]
  · rw [reassoc_of% t.act_hom, n.act_hom, comp_lift_assoc]
    simp
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ n.hom) ht₀.symm).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (t₀.hom ≫ ·) hn).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ N.off.hom) hm₁)
  · exact (Category.assoc _ _ _).symm.trans (hn'.trans
      (congrArg (fun x => lift x c ≫ N.torsor.act) (Category.id_comp N.frame)))

omit [Algebra.FinitePresentation k H] in
/-- **Reductions of a glued torsor are determined on the open.** -/
theorem Glued.along_ext {C : DiscCover Y'}
    {P : SchemeTorsor (hopfGroup k H') C.off} {τ : C.punctured ⟶ P.tot}
    (E : C.Glued P τ) {f : Y' ⟶ Y} {N : SchemeTorsor (hopfGroup k H) Y}
    {T T' : SchemeTorsor (hopfGroup k H) Y'}
    (z : TorsorMapAlong π E.torsor T) (m : MapOver f T N)
    (z' : TorsorMapAlong π E.torsor T') (m' : MapOver f T' N)
    (h : E.off.hom ≫ z.hom ≫ m.hom = E.off.hom ≫ z'.hom ≫ m'.hom) :
    z.hom ≫ m.hom = z'.hom ≫ m'.hom := by
  obtain ⟨j, hj⟩ := exists_mapOver_along z z' (MapOver.idMap E.torsor rfl)
  replace hj : z.hom ≫ j.hom = z'.hom := hj.trans (Category.id_comp _)
  obtain ⟨z₀, hz₀⟩ := exists_torsorMapAlong_comp z E.off (MapOver.ofPullback T C.offι)
  replace hz₀ : z₀.hom ≫ T.pullbackFst C.offι = E.off.hom ≫ z.hom := hz₀
  let m₁ : MapOver f T N := j.compOver m' (Category.id_comp f)
  have hm₁ : z.hom ≫ m₁.hom = z'.hom ≫ m'.hom := by
    rw [← hj]
    exact (Category.assoc _ _ _).symm
  refine Eq.trans (congrArg (fun n : MapOver f T N => z.hom ≫ n.hom) ?_) hm₁
  refine LanglandsSpectral.mapOver_eq_of_hasGlueCharts C.hasGlueCharts (.ofPullback T C.offι) ?_
  refine hom_eq_of_along z₀ (n := (MapOver.ofPullback T C.offι).comp m)
    (n' := (MapOver.ofPullback T C.offι).comp m₁) ?_
  change z₀.hom ≫ T.pullbackFst C.offι ≫ m.hom = z₀.hom ≫ T.pullbackFst C.offι ≫ m₁.hom
  rw [reassoc_of% hz₀, reassoc_of% hz₀, hm₁, h]

omit [Algebra.FinitePresentation k H] in
/-- A square of torsors and reductions commutes if it does on the open. -/
theorem Glued.along_comp_ext {C : DiscCover Y'} {P : SchemeTorsor (hopfGroup k H') C.off}
    {τ : C.punctured ⟶ P.tot} (E : C.Glued P τ) {f : Y' ⟶ Y} {N : SchemeTorsor (hopfGroup k H) Y}
    {T : SchemeTorsor (hopfGroup k H) Y'} (z : TorsorMapAlong π E.torsor T) (n : MapOver f T N)
    {W : SchemeTorsor (hopfGroup k H') Y} (m : MapOver f E.torsor W) (w : TorsorMapAlong π W N)
    (h : E.off.hom ≫ z.hom ≫ n.hom = E.off.hom ≫ m.hom ≫ w.hom) :
    z.hom ≫ n.hom = m.hom ≫ w.hom := by
  obtain ⟨w₁, hw₁⟩ := exists_torsorMapAlong_comp w m (MapOver.ofPullback N f)
  exact (E.along_ext z n w₁ (.ofPullback N f) (h.trans (congrArg _ hw₁.symm))).trans hw₁

end SatakeTheory.CoarseFunctor.DiscCover

end
