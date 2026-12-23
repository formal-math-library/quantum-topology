import Canon.Other.Proofs.Lemmas.FactorizationHomology.RepLocalSystem.Transport
import Canon.Other.Proofs.Lemmas.FactorizationHomology.RepLocalSystem.StandardSystem

/-!
# Normal forms of systems of discs

Along chosen paths every functor of a system of discs is the diagonal restriction followed by the
value at the base point, and the isomorphism of an inclusion becomes the monodromy of its loops.
-/

open CategoryTheory TopologicalSpace

noncomputable section

namespace Canon

universe v w u

open AlgebraicRep

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {n : ℕ} {M : Type u}
  [TopologicalSpace M] {I J : Type u} {E : Type w} [Category.{v} E] (T : DiscSystem G n M E)
  [IsHausdorffLocallyEuclidean n M]

namespace DiscPaths

/-- Paths inside discs are the simply connected components' path classes, so any choice of spokes
gives paths for comparing unions of discs with the base point. -/
def ofSpokes {x₀ : M} (spoke : ∀ y, FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk y) :
    DiscPaths n M x₀ where
  spoke := spoke
  inner U a b hab :=
    DiscOpens.pathIn (DiscOpens.mem_component_mk a.2)
        (DiscOpens.mem_component_iff.2 ⟨b.2, hab.symm⟩)
  inner_self U a := by
    exact (DiscOpens.mk_eq_pathIn (Path.refl a.1)
        (fun _ => DiscOpens.mem_component_mk a.2) _ _).symm
  inner_comp U a b c hab hbc := by
    have ha := DiscOpens.mem_component_mk (U := U) a.2
    have hb : b.1 ∈ U.component (ConnectedComponents.mk ⟨a.1, a.2⟩) :=
      DiscOpens.mem_component_iff.2 ⟨b.2, hab.symm⟩
    have hc : c.1 ∈ U.component (ConnectedComponents.mk ⟨a.1, a.2⟩) :=
      DiscOpens.mem_component_iff.2 ⟨c.2, (hab.trans hbc).symm⟩
    obtain ⟨p, hp⟩ := DiscOpens.exists_path_mem_component ha hb
    obtain ⟨q, hq⟩ := DiscOpens.exists_path_mem_component hb hc
    rw [← DiscOpens.mk_eq_pathIn p hp, ← DiscOpens.mk_eq_pathIn q
      (fun t => hab ▸ hq t)]
    refine Eq.trans ?_ (DiscOpens.mk_eq_pathIn (p.trans q) (fun t => ?_) ha hc)
    · exact (Path.Homotopic.Quotient.mk_trans p q).symm
    · simp only [Path.trans_apply]
      split
      exacts [hp _, hq _]
  inner_mono {U V} h a b hab := by
    obtain ⟨p, hp⟩ := DiscOpens.exists_path_mem_component (DiscOpens.mem_component_mk (U := U) a.2)
      (DiscOpens.mem_component_iff.2 ⟨b.2, hab.symm⟩)
    exact (DiscOpens.mk_eq_pathIn p hp _ _).symm.trans
      (DiscOpens.mk_eq_pathIn p (fun t => DiscOpens.component_le_componentsMap h (hp t)) _ _)

end DiscPaths

namespace DiscSystem

variable [Finite I] [Finite J] {x₀ : M} (sp : ∀ y,
    FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk y)

omit [Finite J] in
/-- The points of a box are carried to one another by the chosen paths in its discs. -/
theorem germ_inner (b : DiscBox n M I) (x y : I → (b.disc.toOpens : Set M))
    (hxy : ∀ i, ConnectedComponents.mk (x i) = ConnectedComponents.mk (y i))
    (hx : (fun i => (x i).1) ∈ b.box) (hy : (fun i => (y i).1) ∈ b.box) :
    ((T.localSystem I).germ b _ hx).hom ≫ (T.localSystem I).functor.map
        (familyPath fun i => (DiscPaths.ofSpokes sp).inner b.disc (x i) (y i) (hxy i)) =
      ((T.localSystem I).germ b _ hy).hom := by
  obtain ⟨p, hp⟩ := DiscBox.exists_path_mem_box hx hy
  have e : Path.Homotopic.Quotient.mk p =
      familyPath fun i => (DiscPaths.ofSpokes sp).inner b.disc (x i) (y i) (hxy i) := by
    rw [← Path.Homotopic.pi_proj (Path.Homotopic.Quotient.mk p)]
    refine congrArg Path.Homotopic.pi (funext fun i => ?_)
    refine DiscOpens.mk_eq_pathIn (p.map (continuous_apply i)) (fun t => ?_)
      (DiscOpens.mem_component_mk (x i).2)
      (DiscOpens.mem_component_iff.2 ⟨(y i).2, (hxy i).symm⟩)
    exact (DiscOpens.mem_component_iff.1 (DiscBox.mem_box.1 hx i)).2.symm ▸
      DiscBox.mem_box.1 (hp t) i
  rw [← e]
  exact (T.localSystem I).germ_map b p hx hy hp

omit [IsHausdorffLocallyEuclidean n M] in
/-- The chosen points of a union of discs lie in its box. -/
theorem mem_box_point (U : DiscOpens n M) :
    (fun c => (DiscPaths.point c).1) ∈ DiscBox.box (⟨U, id⟩ : DiscBox n M U.components) :=
  DiscBox.mem_box.2 fun c =>
    DiscOpens.mem_component_iff.2 ⟨(DiscPaths.point c).2, DiscPaths.mk_point c⟩

/-- The functor at a union of discs is the diagonal restriction followed by the base functor, along
the chosen paths. -/
def normalForm (U : DiscOpens n M) :
    T.app U ≅ restrict (powerDiag G U.components) ⋙ T.baseFunctor x₀ :=
  (T.localSystem U.components).germ ⟨U, id⟩ _ (mem_box_point U) ≪≫
    (T.localSystem U.components).functor.mapIso
      (asIso (familyPath fun c => Groupoid.inv (sp (DiscPaths.point c).1))) ≪≫
        T.baseIso x₀ U.components

/-- The normal form on components. -/
theorem normalForm_app (U : DiscOpens n M) (W : AlgebraicRep (groupFunctorPi k G U.components)) :
    (T.normalForm sp U).hom.app W =
      ((T.localSystem U.components).germ ⟨U, id⟩ _ (mem_box_point U)).hom.app W ≫
        ((T.localSystem U.components).functor.map
          (familyPath fun c => Groupoid.inv (sp (DiscPaths.point c).1))).app W ≫
            (T.baseIso x₀ U.components).hom.app W := rfl

/-- The normal form pulled back along a map of index types, on families of points. -/
theorem normalForm_pull (V : DiscOpens n M) (f : I → V.components)
    (W : AlgebraicRep (groupFunctorPi k G I)) :
    (T.normalForm sp V).hom.app ((restrict (groupFunctorPiMap G f)).obj W) =
      ((T.localSystem I).germ (DiscBox.reindex f ⟨V, id⟩) _
          (DiscBox.mem_box_reindex f (mem_box_point V))).hom.app W ≫
        ((T.localSystem I).functor.map
          (familyPath fun i => Groupoid.inv (sp (DiscPaths.point (f i)).1))).app W ≫
            (T.baseIso x₀ I).hom.app W := by
  rw [normalForm_app, ← T.germ_pullAt f ⟨V, id⟩ _ (mem_box_point V) W]
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (T.baseIso_pullAt x₀ f W)).symm
  refine ((Category.assoc _ _ _).symm.trans ?_).trans (Category.assoc _ _ _)
  refine congrArg (· ≫ _) ?_
  refine (NatTrans.congr_app ((T.pullIso f).hom.naturality
    (familyPath fun c => Groupoid.inv (sp (DiscPaths.point c).1))) W).symm.trans ?_
  exact congrArg (· ≫ _)
    (NatTrans.congr_app (congrArg (T.localSystem I).functor.map (map_familyPath f _)) W)

/-- An inclusion acts in the normal forms as the monodromy of its loops. -/
theorem iso_normalForm {U V : DiscOpens n M} (h : U ≤ V)
    (W : AlgebraicRep (groupFunctorPi k G U.components)) :
    (T.iso h).hom.app W ≫ (T.normalForm sp U).hom.app W =
      (T.normalForm sp V).hom.app ((discRestrict G n M h).obj W) ≫
        ((T.monodromy x₀).hom U.components ((DiscPaths.ofSpokes sp).loop h)).hom.app W := by
  let cm := DiscOpens.componentsMap h
  let A := (T.localSystem U.components).functor
  have hle : (⟨U, id⟩ : DiscBox n M U.components) ≤ DiscBox.reindex cm ⟨V, id⟩ := ⟨h, rfl⟩
  have hU : (fun c : U.components => (DiscPaths.point c).1) ∈
      (DiscBox.reindex cm (⟨V, id⟩ : DiscBox n M V.components)).box :=
    DiscBox.mem_box.2 fun c => DiscOpens.mem_component_iff.2
      ⟨h (DiscPaths.point c).2, congrArg cm (DiscPaths.mk_point c)⟩
  have hV := DiscBox.mem_box_reindex cm (mem_box_point V)
  have e₁ := NatTrans.congr_app
    ((T.localSystem U.components).map_germ hle _ (mem_box_point U) hU) W
  rw [NatTrans.comp_app] at e₁
  have e₂ := NatTrans.congr_app (T.germ_inner sp (DiscBox.reindex cm ⟨V, id⟩)
    (fun c => ⟨(DiscPaths.point (cm c)).1, (DiscPaths.point (cm c)).2⟩)
    (fun c => ⟨(DiscPaths.point c).1, h (DiscPaths.point c).2⟩)
    (DiscPaths.mk_point_componentsMap h) hV hU) W
  rw [T.normalForm_app, monodromy_hom_app]
  refine Eq.trans ?_ (congrArg (· ≫ _) (T.normalForm_pull sp V cm W)).symm
  have e₃ : (T.iso h).hom.app W ≫
      ((T.localSystem U.components).germ ⟨U, id⟩ _ (mem_box_point U)).hom.app W =
        ((T.localSystem U.components).germ (DiscBox.reindex cm ⟨V, id⟩) _ hU).hom.app W := by
    refine ((congrArg (_ ≫ ·) e₁.symm).trans ?_)
    refine (congrArg (fun z => _ ≫ z ≫ _) (T.boxMap_app hle W)).trans ?_
    refine (congrArg (fun z => _ ≫ z ≫ _) (Category.comp_id _)).trans ?_
    exact (T.iso h).hom_inv_id_app_assoc _ _
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₃).trans ?_)
  refine (congrArg (· ≫ _) e₂.symm).trans ?_
  refine cancel_mid ((T.baseIso x₀ U.components).app W) ?_
  refine ((NatTrans.congr_app (A.map_comp _ _) W).symm.trans ?_).trans
    (NatTrans.congr_app (A.map_comp _ _) W)
  refine NatTrans.congr_app (congrArg A.map ?_) W
  rw [familyPath_comp, familyPath_comp]
  refine congrArg familyPath (funext fun c => ?_)
  simp only [DiscPaths.loop, Groupoid.inv_eq_inv]
  exact (IsIso.inv_hom_id_assoc _ _).symm

end DiscSystem

end Canon

end
