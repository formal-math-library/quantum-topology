import Canon.Lemmas.DerivedGeometry.QCohTensorColimits
import Canon.Lemmas.DerivedGeometry.SectionPointValues
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.MarkedDescent.ValuedSections
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionClasses
import Canon.Lemmas.InfinityCat.SectionArrowsFibre
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.DiscreteSections

/-!
# Morphisms of families of modules with discrete mapping spaces

For algebras varying over a simplicial set two morphisms of coCartesian sections of the family of
modules are equal as soon as their values are, when the mapping spaces between the values of source
and target have no higher homotopy groups.

## Main results

* `SatakeTheory.Tori.sectionHom_ext`: the statement.
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
  Limits DerivedGeometry

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {K : SSet.{u + 1}} {a : K ⟶ DGAlgebra k} {g : K ⊗ NFin.{u + 1} ⟶ DGAlgebra k ⊗ NFin.{u + 1}}
  (hg : a ▷ NFin.{u + 1} = g)
  {M N : (sectionsAt (moduleFamilyProj k) g (NFin.pt.{u + 1} 1) : SSet.{u + 1}) _⦋0⦌}

/-- The value of a section, as a module. -/
theorem value_app_eq_incl {y : K _⦋0⦌} (hy : a.app _ y = algebraVertex R) :
    (sectionsAt.value (moduleFamilyProj k) g (NFin.pt 1) M).app _ y =
      (moduleCategoryIncl R).app _ ((sectionPointValue hg hy).app _ M) := by
  rw [← NatTrans.comp_app_apply, sectionPointValue_incl, MarkedPair.value_app_eq,
    NatTrans.comp_app_apply]
  exact congrArg (fun z => (MarkedPair.sectionFamily (moduleFamilyProj k) g
    (NFin.pt 1)).app _ z) (Prod.ext (const_app_zero y M).symm rfl)

omit hg in
/-- The modules over an algebra lie over its point. -/
theorem moduleCategoryIncl_comp_proj :
    moduleCategoryIncl R ≫ moduleFamilyProj k = SSet.const (modulePoint R) := by
  rw [← modulePointIso_inv_ι, Category.assoc, fibre_ι_comp, comp_const]

omit hg in
/-- The inclusion of the modules over an algebra is a monomorphism. -/
instance mono_moduleCategoryIncl : Mono (moduleCategoryIncl R) := by
  rw [← modulePointIso_inv_ι]
  infer_instance

/-- The arrows between two sections over a vertex are the mapping space of the values. -/
theorem exists_mapSpace_iso {y : K _⦋0⦌} (hy : a.app _ y = algebraVertex R) :
    ∃ κ : SSet.mapSpace (moduleCategory R) ((sectionPointValue hg hy).app _ M)
        ((sectionPointValue hg hy).app _ N) ⟶
      pullback (sectionArrows.proj (moduleFamilyProj k)
        (sectionsAt.value (moduleFamilyProj k) g (NFin.pt 1) M)
        (sectionsAt.value (moduleFamilyProj k) g (NFin.pt 1) N)) (SSet.const (X := Δ[0]) y), IsIso κ ∧
      ∀ {L : SSet.{u + 1}} (φ : L ⟶ SSet.mapSpace (moduleCategory R) _ _),
        sectionArrows.arrow (φ ≫ κ ≫ pullback.fst _ _) =
          (β_ _ _).hom ≫ MapSpace.family φ ≫ moduleCategoryIncl R := by
  have hM := value_app_eq_incl hg (M := M) hy
  have h : (moduleFamilyProj k).app _ ((sectionsAt.value (moduleFamilyProj k) g (NFin.pt 1)
      M).app _ y) = modulePoint R := by
    rw [hM, ← NatTrans.comp_app_apply, moduleCategoryIncl_comp_proj, SSet.const_app_vertex]
  refine sectionArrows.exists_mapSpace_iso_fibre (moduleCategoryIncl R) _ _ y hM
    (value_app_eq_incl hg hy) (by rw [h, moduleCategoryIncl_comp_proj]) fun l hl => ?_
  rw [h] at hl
  exact ⟨Subcomplex.lift l (range_le_fibre _ _ _ hl) ≫ (modulePointIso R).hom, by
    rw [Category.assoc, modulePointIso_hom_incl, Subcomplex.lift_ι]⟩

/-- **Morphisms of sections are determined by their values** when the mapping spaces between the
values are discrete. -/
theorem sectionHom_ext
    [Quasicategory (sectionsAt (moduleFamilyProj k) g (NFin.pt.{u + 1} 1) : SSet.{u + 1})]
    (hq : IsCoCartesianFibration (moduleFamilyProj k))
    (hfill : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (y : K _⦋0⦌)
      (hy : a.app _ y = algebraVertex R) (n : ℕ)
      (β : (∂Δ[n + 2] : SSet.{u + 1}) ⟶ SSet.mapSpace (moduleCategory R)
        ((sectionPointValue hg hy).app _ M) ((sectionPointValue hg hy).app _ N)),
      ∃ σ : Δ[n + 2] ⟶ _, ∂Δ[n + 2].ι ≫ σ = β)
    {f f' : hoObj M ⟶ hoObj N}
    (h : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (y : K _⦋0⦌)
      (hy : a.app _ y = algebraVertex R),
      (hoFunctor.map (sectionPointValue hg hy)).toFunctor.map f =
        (hoFunctor.map (sectionPointValue hg hy)).toFunctor.map f') : f = f' := by
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
  obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq f'
  obtain ⟨m, hm⟩ := sectionsAt.exists_section e
  obtain ⟨m', hm'⟩ := sectionsAt.exists_section e'
  have hp := sectionArrows.leftFibrations_proj hq
    ((sectionsAt.value_comp M).trans (sectionsAt.value_comp N).symm)
    (sectionsAt.isCoCartesianEdge_value M) (sectionsAt.isCoCartesianEdge_value N)
  suffices ∃ H, H ≫ sectionArrows.proj _ _ _ = fst _ _ ∧ ι₀ ≫ H = m ∧ ι₁ ≫ H = m' by
    obtain ⟨H, hH, h₀, h₁⟩ := this
    exact sectionsAt.homMk_eq_of_homotopy hm hm' H hH h₀ h₁
  refine exists_section_homotopy hp (fun y n u hu => ?_) hm.1 hm'.1 fun y => ?_
  · obtain ⟨R, hR⟩ := exists_algebraVertex_eq (a.app _ y)
    obtain ⟨κ, hκ, -⟩ := exists_mapSpace_iso hg (M := M) (N := N) hR.symm
    obtain ⟨σ, hσ⟩ := hfill R y hR.symm n (pullback.lift u (stdSimplex.isTerminalObj₀.from _)
      (hu.trans (comp_const _ _).symm) ≫ inv κ)
    refine ⟨σ ≫ κ ≫ pullback.fst _ _, ?_, ?_⟩
    · rw [reassoc_of% hσ, IsIso.inv_hom_id_assoc, pullback.lift_fst]
    · rw [Category.assoc, Category.assoc, pullback.condition, comp_const, comp_const, comp_const]
  · obtain ⟨R, hR⟩ := exists_algebraVertex_eq (a.app _ y)
    obtain ⟨κ, hκ, hκ'⟩ := exists_mapSpace_iso hg (M := M) (N := N) hR.symm
    have key : ∀ {d : Edge M N} {l} (hl : sectionsAt.IsSectionOf l d),
        ∃ φ : Δ[0] ⟶ SSet.mapSpace (moduleCategory R) ((sectionPointValue hg hR.symm).app _ M)
          ((sectionPointValue hg hR.symm).app _ N),
          φ ≫ κ ≫ pullback.fst _ _ = SSet.const (l.app _ y) ∧
          MapSpace.family φ = snd _ _ ≫
            yonedaEquiv.symm (d.map (sectionPointValue hg hR.symm)).edge := by
      intro d l hl
      obtain ⟨φ, hφ⟩ := MapSpace.exists_family_eq (M := Δ[0])
        (snd _ _ ≫ yonedaEquiv.symm (d.map (sectionPointValue hg hR.symm)).edge)
        (ι₀_snd_edge _ _) (ι₁_snd_edge _ _)
      have hc : SSet.const (l.app _ y) = (SSet.const y : Δ[0] ⟶ K) ≫ l := (const_comp _ _).symm
      refine ⟨φ, sectionArrows.hom_ext ?_ ?_, hφ⟩
      · rw [hc, Category.assoc, Category.assoc, Category.assoc, pullback.condition, hl.1,
          Category.comp_id, comp_const, comp_const, comp_const]
      · rw [hκ', hc, sectionArrows.arrow_comp, hl.2, hφ]
        change _ ≫ (_ ≫ yonedaEquiv.symm ((sectionPointValue hg hR.symm).app _ d.edge)) ≫ _ = _
        rw [← yonedaEquiv_symm_comp, Category.assoc, Category.assoc, sectionPointValue_incl,
          MarkedPair.sectionFamily_eq_family]
        simp only [← Category.assoc]
        refine congrArg (· ≫ sectionsAt.family (moduleFamilyProj k) g (NFin.pt 1)) ?_
        apply CartesianMonoidalCategory.hom_ext <;> simp [comp_const]
    have := quasicategory_moduleCategory R
    have hcls : ∀ {φ : Δ[0] ⟶ SSet.mapSpace (moduleCategory R)
        ((sectionPointValue hg hR.symm).app _ M) ((sectionPointValue hg hR.symm).app _ N)}
        {d : Edge M N}, MapSpace.family φ = snd _ _ ≫
          yonedaEquiv.symm (d.map (sectionPointValue hg hR.symm)).edge →
        MapSpace.cls φ = constCls Δ[0] (d.map (sectionPointValue hg hR.symm)) := fun h => by
      unfold MapSpace.cls constCls
      congr 1
    obtain ⟨φ, hφ, hφe⟩ := key hm
    obtain ⟨φ', hφ', hφe'⟩ := key hm'
    obtain ⟨G⟩ := (MapSpace.nonempty_homotopy_iff φ' φ).2 ((hcls hφe').trans
      ((constCls_eq_of_homMk_eq _ (h R y hR.symm).symm).trans (hcls hφe).symm))
    let z : Δ[1] ⟶ sectionArrows (moduleFamilyProj k) _ _ :=
      lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ G.h ≫ κ ≫ pullback.fst _ _
    have hz : ∀ (i : Fin 2) {x}, lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ G.h ≫ κ ≫
        pullback.fst _ _ = SSet.const x → z.app _ (stdSimplex.obj₀Equiv.symm i) = x := fun i x hx => by
      have e : (SSet.const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]) ≫ z = SSet.const x := by
        rw [← hx]
        simp only [z, ← Category.assoc]
        congr 3
        exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
          (by simp)
      rw [const_comp] at e
      simpa only [yonedaEquiv_const] using congrArg SSet.yonedaEquiv e
    have hz₀ := hz 0 ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) G.h₀).trans hφ'))
    have hz₁ := hz 1 ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) G.h₁).trans hφ))
    have hzp : z ≫ sectionArrows.proj _ _ _ = SSet.const y := by
      simp only [z, Category.assoc, pullback.condition, comp_const]
    refine ⟨(edgeOfHom z).ofEq hz₀ hz₁, (yonedaEquiv_comp _ _).symm.trans ((congrArg yonedaEquiv
      hzp).trans ((InfinityCat.const_app_edge y (yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})))).trans
        (congrArg (K.σ 0) ?_)))⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hm'.1 (op ⦋0⦌)) y).symm

end SatakeTheory.Tori
