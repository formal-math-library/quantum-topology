/-
Intertwiners as 3-morphisms of a dicategory object of conformal nets.
-/
import Canon.Lemmas.ConformalNet.Intertwiners
import Canon.Lemmas.StatementNotions.ConformalNets.FusionClasses
import Canon.Lemmas.StatementNotions.Dicategory.TwoCells
import Canon.Lemmas.FieldTheoryResults.ConformalNets.RealisedFusion
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Vertical
import Canon.StatementNotions.Dicategory.HomBicategory

/-!
# Intertwiners as 3-morphisms of a dicategory object of conformal nets

Maps of the bimodules of two sectors are 3-morphisms of a dicategory object of conformal nets. Its
vertical composition, with its units and its associator, is realised Connes fusion.
-/

open CategoryTheory FieldTheoryResults FieldTheoryResults.ConformalNets FieldTheoryResults.Dicategory ConformalNet
  VonNeumannAlgebra StatementNotions.CellClasses

noncomputable section

namespace StatementNotions.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open BiInterval (standard isUpper_standard isLower_standard_reverse)

variable {A B : FiniteNet} {D E F G : Defect A B}

/-- The morphism of sectors, over identities, of a map of their bimodules. -/
def bimoduleHom {H L : DefectSector D E} (f : H.sector.toBimodule ⟶ L.sector.toBimodule) :
    (⟨A, B, D, E, H⟩ : SectorObj) ⟶ ⟨A, B, D, E, L⟩ :=
  have h := Sector.exists_hom A.isConformal B.isConformal D.isDefect E.isDefect f
  ⟨NetIso.id A.net, NetIso.id B.net, DefectIsoOver.id D.net, DefectIsoOver.id E.net, f.toCLM,
    h.choose_spec ▸ h.choose.comm_white, h.choose_spec ▸ h.choose.comm_black,
    h.choose_spec ▸ h.choose.comm_upper, h.choose_spec ▸ h.choose.comm_lower⟩

/-- A morphism of sectors over identities is determined by its map. -/
theorem eq_bimoduleHom {H L : DefectSector D E} (f : H.sector.toBimodule ⟶ L.sector.toBimodule)
    (g : (⟨A, B, D, E, H⟩ : SectorObj) ⟶ ⟨A, B, D, E, L⟩)
    (hu : SectorObj.upperFunctor.map g = 𝟙 _) (hl : SectorObj.lowerFunctor.map g = 𝟙 _)
    (h : SectorHom.toCLM g = f.toCLM) : g = bimoduleHom f :=
  SectorHom.ext (congrArg DefectHom.src hu) (congrArg DefectHom.tgt hu)
    (fun I x => congrArg (fun k : DefectHom ⟨A, B, D⟩ ⟨A, B, D⟩ => k.iso.hom I x) hu)
    (fun I x => congrArg (fun k : DefectHom ⟨A, B, E⟩ ⟨A, B, E⟩ => k.iso.hom I x) hl) h

variable (O : FieldTheoryResults.ConformalNets.Operations)

/-- The chosen vertical fusion of two sectors as a realised Connes fusion. -/
def verticalReal (H : DefectSector D E) (L : DefectSector E F) :
    Realisation (O.standard E) H.sector.toBimodule L.sector.toBimodule
      (O.vertical H L).sector.toBimodule :=
  ⟨(O.verticalFusion H L).product, Bimodule.isoOfUnitary (O.verticalFusion H L).iso
    (O.verticalFusion H L).isBimoduleUnitary.1 (O.verticalFusion H L).isBimoduleUnitary.2⟩

/-- The chosen vacuum sector as a standard bimodule. -/
def vacuumReal (D : Defect A B) :
    (O.standard D).toBimodule ≅ (O.vacuum D).sector.toBimodule :=
  Bimodule.isoOfUnitary (O.vacuumIso D) (O.isBimoduleUnitary_vacuumIso D).1
    (O.isBimoduleUnitary_vacuumIso D).2

/-- A morphism of sectors over identities as a map of bimodules. -/
def mapOfHom {H L : DefectSector D E} (g : (⟨A, B, D, E, H⟩ : SectorObj) ⟶ ⟨A, B, D, E, L⟩)
    (hu : SectorObj.upperFunctor.map g = 𝟙 _) (hl : SectorObj.lowerFunctor.map g = 𝟙 _) :
    H.sector.toBimodule ⟶ L.sector.toBimodule where
  toCLM := SectorHom.toCLM g
  comp_left x := (SectorHom.comm_left g x).trans (congrArg
    (fun k : DefectHom ⟨A, B, D⟩ ⟨A, B, D⟩ =>
      L.sector.toBimodule.left (k.iso.hom standard x) ∘L SectorHom.toCLM g) hu)
  comp_right y := (SectorHom.comm_right g y).trans (congrArg
    (fun k : DefectHom ⟨A, B, E⟩ ⟨A, B, E⟩ =>
      (L.sector.toBimodule.right (k.iso.hom standard y)).unop ∘L SectorHom.toCLM g) hl)

section Determined

universe u

variable {H K L G : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}
  {Q : VonNeumannAlgebra G} {S : StandardForm N} {T : StandardForm P}
  {X : Bimodule M N} {Y : Bimodule N P} {Z : Bimodule P Q}

/-- The associator of realised fusions is determined on elementary tensors. -/
theorem eq_assoc_hom {V : Bimodule M P} {V' : Bimodule N Q} {W W' : Bimodule M Q}
    (xy : Realisation S X Y V) (xy_z : Realisation T V Z W) (yz : Realisation T Y Z V')
    (x_yz : Realisation S X V' W') {g : W ⟶ W'}
    (hg : ∀ (ξ : S.boundedVectors X) (η : T.boundedVectors Y) (θ : T.boundedVectors V) ζ,
      (∀ v, θ.1 v = xy.iso.hom.toCLM (xy.product.tmul ξ (η.1 v))) →
        g.toCLM (xy_z.iso.hom.toCLM (xy_z.product.tmul θ ζ)) =
          x_yz.iso.hom.toCLM (x_yz.product.tmul ξ (yz.iso.hom.toCLM (yz.product.tmul η ζ)))) :
    g = (Realisation.assoc xy xy_z yz x_yz).hom := by
  let F := VonNeumannAlgebra.ConnesFusion.fusion T xy.product.toBimodule Z
  let F' := VonNeumannAlgebra.ConnesFusion.fusion S X yz.product.toBimodule
  refine (cancel_epi (fuseIso F xy_z.product xy.iso (Iso.refl Z) ≪≫ xy_z.iso).hom).1 ?_
  simp only [Iso.trans_hom, fuseIso_hom, Iso.refl_hom, Category.assoc]
  rw [Realisation.fuse_comp_assoc xy xy_z yz x_yz F F']
  refine hom_ext_tmul_tmul xy.product F fun ξ η ζ => ?_
  simp only [comp_toCLM, ContinuousLinearMap.comp_apply]
  rw [fuseHom_tmul, fuseAssoc_tmul, fuseHom_tmul]
  refine (hg ξ η _ _ fun v => rfl).trans ?_
  exact congrArg (fun t => x_yz.iso.hom.toCLM (x_yz.product.tmul t _))
    (Subtype.ext (ContinuousLinearMap.id_comp ξ.1).symm)

/-- The left unitor of a realised fusion is determined on elementary tensors. -/
theorem eq_leftUnit_hom {V : Bimodule N N} {W : Bimodule N P} (r : Realisation S V Y W)
    (u : S.toBimodule ≅ V) {g : W ⟶ Y}
    (hg : ∀ (ξ : S.boundedVectors V) n η, (∀ v, ξ.1 v = u.hom.toCLM (S.rep n v)) →
      g.toCLM (r.iso.hom.toCLM (r.product.tmul ξ η)) = Y.left n η) : g = (r.leftUnit u).hom := by
  let F := VonNeumannAlgebra.ConnesFusion.fusion S S.toBimodule Y
  refine (cancel_epi (fuseIso F r.product u (Iso.refl Y) ≪≫ r.iso).hom).1 ?_
  simp only [Iso.trans_hom, fuseIso_hom, Iso.refl_hom, Category.assoc]
  rw [Realisation.leftUnit_hom r u F]
  refine hom_ext_tmul F fun ξ η => ?_
  obtain ⟨n, hn⟩ := ConnesFusion.exists_rep_eq ξ
  simp only [comp_toCLM, ContinuousLinearMap.comp_apply]
  rw [fuseHom_tmul, fuseLeftUnit_tmul F ξ n η hn]
  exact hg _ n _ fun v => congrArg u.hom.toCLM (DFunLike.congr_fun hn v).symm

/-- The right unitor of a realised fusion is determined on elementary tensors. -/
theorem eq_rightUnit_hom {V : Bimodule N N} {W : Bimodule M N} (r : Realisation S X V W)
    (u : S.toBimodule ≅ V) {g : W ⟶ X}
    (hg : ∀ (ξ : S.boundedVectors X) v,
      g.toCLM (r.iso.hom.toCLM (r.product.tmul ξ (u.hom.toCLM v))) = ξ.1 v) :
    g = (r.rightUnit u).hom := by
  let F := VonNeumannAlgebra.ConnesFusion.fusion S X S.toBimodule
  refine (cancel_epi (fuseIso F r.product (Iso.refl X) u ≪≫ r.iso).hom).1 ?_
  simp only [Iso.trans_hom, fuseIso_hom, Iso.refl_hom, Category.assoc]
  rw [Realisation.rightUnit_hom r u F]
  refine hom_ext_tmul F fun ξ v => ?_
  simp only [comp_toCLM, ContinuousLinearMap.comp_apply]
  rw [fuseHom_tmul, fuseRightUnit_tmul F ξ v]
  refine Eq.trans ?_ (hg ξ v)
  exact congrArg (fun t => g.toCLM (r.iso.hom.toCLM (r.product.tmul t _)))
    (Subtype.ext (ContinuousLinearMap.id_comp ξ.1))

end Determined

variable {O} {C : Dicategory ConcreteTwoCategory.smc.{1, 0}}
  (h : IsNetsDicategory O C.toTransformations)

/-- The morphism of 2-cells of a map of bimodules. -/
abbrev mapOf {H L : DefectSector D E} (f : H.sector.toBimodule ⟶ L.sector.toBimodule) :
    sectorOf h H ⟶ sectorOf h L :=
  (sectorCell h.operations.cells).map (bimoduleHom f)

/-- **Vertical composition of intertwiners is their fusion.** -/
theorem isEqUpTo_vcomp {H H' : DefectSector D E} {L L' : DefectSector E F}
    (f : H.sector.toBimodule ⟶ H'.sector.toBimodule)
    (g : L.sector.toBimodule ⟶ L'.sector.toBimodule)
    (e : C.tgt₁ (sectorOf h H) = C.src₁ (sectorOf h L))
    (e' : C.tgt₁ (sectorOf h H') = C.src₁ (sectorOf h L')) (w) :
    IsEqUpTo (C.vcomp.toFunctor.map (X := ⟨sectorOf h H, sectorOf h L, e⟩)
      (Y := ⟨sectorOf h H', sectorOf h L', e'⟩) ⟨mapOf h f, mapOf h g, w⟩)
      (mapOf h ((verticalReal O H L).map (verticalReal O H' L') f g)) := by
  obtain ⟨P, hP, hO⟩ := h.operations.vcomp
  obtain ⟨k, hX, hY, hk, hu, hl, hT⟩ := hO.map_eq (bimoduleHom f) (bimoduleHom g) rfl
  have hk' : k = bimoduleHom ((verticalReal O H L).map (verticalReal O H' L') f g) := by
    refine eq_bimoduleHom _ k hu hl (hT.unique
      ⟨_, Function.bijective_id, isCanonicalUnitary_id _, f.comp_right, g.comp_left,
        fun ξ ξ' η w => ?_⟩)
    have h₁ := DFunLike.congr_fun (congrArg Bimodule.Hom.toCLM
      (Realisation.iso_hom_map (verticalReal O H L) (verticalReal O H' L') f g))
        ((O.verticalFusion H L).product.tmul ξ η)
    refine (O.verticalFusion H' L').iso.injective
      (((O.verticalFusion H' L').iso.apply_symm_apply _).trans (h₁.trans ?_))
    refine (congrArg (O.verticalFusion H' L').iso (fuseHom_tmul
      (O.verticalFusion H L).product (O.verticalFusion H' L').product f g ξ η)).trans ?_
    rw [show pushVec _ f ξ = ξ' from
      Subtype.ext (ContinuousLinearMap.ext fun v => (w v).symm)]
    rfl
  refine (functorOfEq_pair_map h.operations.cells.eq.1.2.2 h.operations.cells.eq.1.2.1
    h.operations.cells.eq.1.2.2 h.operations.cells.eq.1.2.2 h.operations.cells.eq.2.2.2.2
    h.operations.cells.eq.2.2.2.1 hP (p := ⟨⟨A, B, D, E, H⟩, ⟨A, B, E, F, L⟩, rfl⟩)
    (q := ⟨⟨A, B, D, E, H'⟩, ⟨A, B, E, F, L'⟩, rfl⟩)
    { fst := bimoduleHom f
      snd := bimoduleHom g
      w := (Category.comp_id _).trans (Category.id_comp _).symm } _ _ _).trans ?_
  refine IsEqUpTo.map ?_ (sectorCell h.operations.cells)
  refine ⟨hX, hY.symm, ?_⟩
  rw [← hk']
  have hm := congrArg (· ≫ eqToHom hY.symm) hk
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hm
  exact hm

/-- A morphism of 2-cells of sectors equal to one of sectors over identities. -/
theorem isEqUpTo_mapOf {H L : DefectSector D E} {x y : C.C₂.carrier} {m : x ⟶ y}
    {k : (⟨A, B, D, E, H⟩ : SectorObj) ⟶ ⟨A, B, D, E, L⟩} (hx : x = sectorOf h H)
    (hy : y = sectorOf h L) (hm : HEq m k) {f : H.sector.toBimodule ⟶ L.sector.toBimodule}
    (hk : k = bimoduleHom f) : IsEqUpTo m (mapOf h f) := by
  subst hk
  exact isEqUpTo_of_heq hx hy (hm.trans (functorOfEq_map_heq _ _).symm)

/-- **The vertical associator is that of realised fusion.** -/
theorem isEqUpTo_vassoc (H : DefectSector D E) (L : DefectSector E F) (M : DefectSector F G)
    (e : C.tgt₁ (sectorOf h H) = C.src₁ (sectorOf h L))
    (e' : C.tgt₁ (sectorOf h L) = C.src₁ (sectorOf h M)) :
    IsEqUpTo (C.vassoc (sectorOf h H) (sectorOf h L) (sectorOf h M) e e').hom
      (mapOf h (Realisation.assoc (verticalReal O H L) (verticalReal O (O.vertical H L) M)
        (verticalReal O L M) (verticalReal O H (O.vertical L M))).hom) := by
  obtain ⟨f, hf, hu, hl, hT⟩ := h.vassoc H L M _ _ _ e e' (functorOfEq_obj_heq _ _)
    (functorOfEq_obj_heq _ _) (functorOfEq_obj_heq _ _)
  refine isEqUpTo_mapOf h ?_ ?_ hf (eq_bimoduleHom _ f hu hl (congrArg Bimodule.Hom.toCLM
    (eq_assoc_hom (verticalReal O H L) (verticalReal O (O.vertical H L) M)
      (verticalReal O L M) (verticalReal O H (O.vertical L M)) (g := mapOfHom f hu hl)
      fun ξ η θ ζ hθ => ?_)))
  · simp only [sectorOf, compV_sectorCell h.operations]
  · simp only [sectorOf, compV_sectorCell h.operations]
  · exact (O.verticalFusion H (O.vertical L M)).iso.symm.injective
      ((hT.map_tmul ξ η θ ζ hθ).trans
        ((O.verticalFusion H (O.vertical L M)).iso.symm_apply_apply _).symm)

/-- **The unit above is the left unitor of realised fusion.** -/
theorem isEqUpTo_topId (H : DefectSector D E) :
    IsEqUpTo (C.topId (sectorOf h H)).hom
      (mapOf h ((verticalReal O (O.vacuum D) H).leftUnit (vacuumReal O D)).hom) := by
  obtain ⟨f, hf, hu, hl, hT⟩ := h.topId H (sectorOf h H) (functorOfEq_obj_heq _ _)
  refine isEqUpTo_mapOf h ?_ rfl hf (eq_bimoduleHom _ f hu hl (congrArg Bimodule.Hom.toCLM
    (eq_leftUnit_hom (verticalReal O (O.vacuum D) H) (vacuumReal O D) (g := mapOfHom f hu hl)
      hT.map_tmul)))
  simp only [sectorOf, Operations.src₁, src_sectorCell, idCell₂_defectCell h.operations,
    compV_sectorCell h.operations]

/-- **The unit below is the right unitor of realised fusion.** -/
theorem isEqUpTo_bottomId (H : DefectSector D E) :
    IsEqUpTo (C.bottomId (sectorOf h H)).hom
      (mapOf h ((verticalReal O H (O.vacuum E)).rightUnit (vacuumReal O E)).hom) := by
  obtain ⟨f, hf, hu, hl, hT⟩ := h.bottomId H (sectorOf h H) (functorOfEq_obj_heq _ _)
  refine isEqUpTo_mapOf h ?_ rfl hf (eq_bimoduleHom _ f hu hl (congrArg Bimodule.Hom.toCLM
    (eq_rightUnit_hom (verticalReal O H (O.vacuum E)) (vacuumReal O E) (g := mapOfHom f hu hl)
      hT.map_tmul)))
  simp only [sectorOf, Operations.tgt₁, tgt_sectorCell, idCell₂_defectCell h.operations,
    compV_sectorCell h.operations]

end StatementNotions.ConformalNets
