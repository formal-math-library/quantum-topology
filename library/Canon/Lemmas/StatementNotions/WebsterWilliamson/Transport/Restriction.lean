import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SystemEquivalence
import Canon.StatementNotions.WebsterWilliamson.Charts.OpenSubstack
import Canon.StatementNotions.WebsterWilliamson.Restriction

/-!
# The restriction of Weil sheaves to an open substack, on charts and as systems

The charts of an open substack are the charts of the whole stack that lie in it. So the restriction
of sheaves on the charts is the restriction of projective systems with a Frobenius isomorphism.

## Main definitions

* `WebsterWilliamson.restrictionIso F R U`
-/

open CategoryTheory Functor

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack LisseEtale

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (R : Type) [CommRing R] (U : OpenPart S)

/-- The charts of the open substack as a stack of its own are the charts of the whole stack that lie
in it. -/
def openCharts : Chart (Weil.openSubstack U) F ⥤ (openSubstack F U).FullSubcategory where
  obj p := ⟨.mk p.ring p.point.1 (Weil.isSmooth_val p.isSmooth) p.level, p.point.2⟩
  map f := ObjectProperty.homMk (.mk f.algHom f.power f.algHom_frobenius f.translation
    (congrArg Subtype.val f.translation_smul) f.level_le)

instance : (openCharts F U).Faithful where
  map_injective h := Chart.Hom.ext (congrArg (fun f ↦ Chart.Hom.algHom f.hom) h :)
    (congrArg (fun f ↦ Chart.Hom.power f.hom) h :)
    (congrArg (fun f ↦ Chart.Hom.translation f.hom) h :)

instance : (openCharts F U).Full where
  map_surjective {p q} f := ⟨Chart.Hom.mk (p := p) (q := q) f.hom.algHom f.hom.power
    f.hom.algHom_frobenius f.hom.translation (Subtype.ext f.hom.translation_smul) f.hom.level_le,
    rfl⟩

instance : (openCharts F U).EssSurj where
  mem_essImage p := ⟨.mk p.obj.ring ⟨p.obj.point, p.property⟩
    (Weil.isSmooth_mk p.obj.isSmooth p.property) p.obj.level, ⟨Iso.refl _⟩⟩

instance : (openCharts F U).IsEquivalence where

instance : (openCharts F U).IsDenseSubsite (etaleTopology (Weil.openSubstack U) F)
    (openTopology F U) where
  functorPushforward_mem_iff {p T} := by
    rw [Functor.mem_restrictedTopology_iff, ← Sieve.functorPushforward_comp]
    refine ⟨fun h P ↦ ?_, fun h P ↦ ?_⟩
    · obtain ⟨q, f, hf, hf', Q, hQ⟩ := h P
      let q' : Chart (Weil.openSubstack U) F := .mk q.ring
        ⟨q.point, openSubstack_of_hom F U f p.point.2⟩ (Weil.isSmooth_mk q.isSmooth _) q.level
      let f' : q' ⟶ p := Chart.Hom.mk (p := q') (q := p) f.algHom f.power f.algHom_frobenius
        f.translation (Subtype.ext f.translation_smul) f.level_le
      refine ⟨q', f', ?_, hf', Q, hQ⟩
      rw [← (Sieve.fullyFaithfulFunctorGaloisCoinsertion (openCharts F U ⋙ ObjectProperty.ι _)
        p).u_l_eq T]
      exact hf
    · obtain ⟨q, f, hf, hf', Q, hQ⟩ := h P
      exact ⟨_, _, Sieve.image_mem_functorPushforward _ T hf, hf', Q, hQ⟩

/-- Sheaves on the charts that lie in the open substack are sheaves on the charts of the open
substack as a stack of its own. -/
def openSheaves :
    Sheaf (openTopology F U) (ModuleCat.{0} R) ⥤ WeilSheaf (Weil.openSubstack U) F R :=
  (openCharts F U).sheafPushforwardContinuous _ _ _

instance : (openSheaves F R U).IsEquivalence := by
  let e := (openCharts F U).asEquivalence.symm
  have : e.inverse.IsDenseSubsite (etaleTopology (Weil.openSubstack U) F) (openTopology F U) :=
    inferInstanceAs ((openCharts F U).IsDenseSubsite _ _)
  exact inferInstanceAs (e.sheafCongr (openTopology F U) (etaleTopology (Weil.openSubstack U) F)
    (ModuleCat.{0} R)).functor.IsEquivalence

variable {F R U} {p q : LisseEtale (Weil.openSubstack U) F}

/-- A smooth scheme over the open substack gives the same chart in two ways. -/
def openChart (p : LisseEtale (Weil.openSubstack U) F) (m : ℕ) :
    ((Weil.openInclusion F U).obj p).toChart m ⟶ ((openCharts F U).obj (p.toChart m)).obj :=
  .mk (p := ((Weil.openInclusion F U).obj p).toChart m)
    (q := ((openCharts F U).obj (p.toChart m)).obj) (AlgHom.id k p.ring) 0 (fun _ ↦ rfl) 1
    ((one_smul _ _).trans (mapPoint_id _).symm) le_rfl

instance (m : ℕ) : IsIso (openChart p m) := by
  have h₁ : (AlgHom.id k p.ring).comp (AlgHom.id k p.ring) = AlgHom.id k p.ring := rfl
  have h₂ : (0 : ℤ) + 0 = 0 := rfl
  have h₃ : (mapGroup (AlgHom.id k p.ring) 1 : S.Group p.ring) * 1 = 1 := by rw [map_one, mul_one]
  let g : ((openCharts F U).obj (p.toChart m)).obj ⟶ ((Weil.openInclusion F U).obj p).toChart m :=
    .mk (p := ((openCharts F U).obj (p.toChart m)).obj)
      (q := ((Weil.openInclusion F U).obj p).toChart m) (AlgHom.id k p.ring) 0 (fun _ ↦ rfl) 1
      ((one_smul _ _).trans (mapPoint_id _).symm) le_rfl
  exact ⟨g, Chart.Hom.ext h₁ h₂ h₃, Chart.Hom.ext h₁ h₂ h₃⟩

theorem openChart_comp (f : p ⟶ q) {m n : ℕ} (h : m ≤ n) :
    openChart p m ≫ ((openCharts F U).map (chartMap f h)).hom =
      chartMap ((Weil.openInclusion F U).map f) h ≫ openChart q n := by
  have h₁ : (AlgHom.id k p.ring).comp f.algHom = f.algHom.comp (AlgHom.id k q.ring) := rfl
  have h₂ : (0 : ℤ) + 0 = 0 + 0 := rfl
  have h₃ : mapGroup (AlgHom.id k p.ring) f.translation * 1 =
      mapGroup f.algHom 1 * f.translation := by
    rw [mapGroup_id, map_one, mul_one, one_mul]
  exact Chart.Hom.ext h₁ h₂ h₃

theorem openChart_comp_conj (p : LisseEtale (Weil.openSubstack U) F) (m : ℕ) :
    openChart p m ≫ ((openCharts F U).map (p.chartConj m)).hom =
      ((Weil.openInclusion F U).obj p).chartConj m ≫
        openChart ((conj (Chart.frobenius k F).symm).obj p) m := by
  have h₁ : (AlgHom.id k p.ring).comp (AlgHom.id k p.ring) = AlgHom.id k p.ring := rfl
  have h₂ : (0 : ℤ) + 1 = 1 + 0 := rfl
  have h₃ : (mapGroup (AlgHom.id k p.ring) 1 : S.Group p.ring) * 1 =
    mapGroup (AlgHom.id k p.ring) 1 * 1 := rfl
  exact Chart.Hom.ext h₁ h₂ h₃

variable (M : WeilSheaf S F R)

theorem map_openChart_comp (f : p ⟶ q) {m n : ℕ} (h : m ≤ n) :
    M.obj.map ((openCharts F U).map (chartMap f h)).hom.op ≫ M.obj.map (openChart p m).op =
      M.obj.map (openChart q n).op ≫ M.obj.map (chartMap ((Weil.openInclusion F U).map f) h).op :=
  (M.obj.map_comp _ _).symm.trans ((congrArg (fun g ↦ M.obj.map g.op) (openChart_comp f h)).trans
    (M.obj.map_comp _ _))

theorem map_openChart_comp_conj (p : LisseEtale (Weil.openSubstack U) F) (m : ℕ) :
    M.obj.map ((openCharts F U).map (p.chartConj m)).hom.op ≫ M.obj.map (openChart p m).op =
      M.obj.map (openChart ((conj (Chart.frobenius k F).symm).obj p) m).op ≫
        M.obj.map (((Weil.openInclusion F U).obj p).chartConj m).op :=
  (M.obj.map_comp _ _).symm.trans ((congrArg (fun g ↦ M.obj.map g.op)
    (openChart_comp_conj p m)).trans (M.obj.map_comp _ _))

variable (U) in
/-- The map between the two restrictions of a sheaf on the charts to a system on the open substack.
-/
def restrictionMap :
    (restriction F R U ⋙ openSheaves F R U ⋙ toSystem (Weil.openSubstack U) F R).obj M ⟶
      (toSystem S F R ⋙ Weil.restriction F U R).obj M :=
  ObjectProperty.homMk
    { f :=
        { app m := ObjectProperty.homMk
            { app p := M.obj.map (openChart p.unop m.unop).op
              naturality _ _ f := map_openChart_comp M f.unop le_rfl }
          naturality _ _ h := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦
            map_openChart_comp M (𝟙 p.unop) h.unop.le)) }
      h := NatTrans.ext (funext fun m ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦
        (congrArg (M.obj.map (openChart ((conj _).obj p.unop) m.unop).op ≫ ·)
          (Category.id_comp _)).trans (map_openChart_comp_conj M p.unop m.unop).symm))) }

theorem isIso_of_isIso_app {T : QuotientStack k} {V W : WeilSystem T F R} (f : V ⟶ W)
    (h : ∀ m p, IsIso ((f.hom.f.app m).hom.app p)) : IsIso f := by
  have (m : ℕᵒᵖ) : IsIso (f.hom.f.app m) := by
    have : IsIso ((sheafToPresheaf _ _).map (f.hom.f.app m)) :=
      @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (h m)
    exact isIso_of_reflects_iso _ (sheafToPresheaf _ _)
  have : IsIso ((Endofunctor.Algebra.forget _).map f.hom) := NatIso.isIso_of_isIso_app f.hom.f
  have : IsIso f.hom := isIso_of_reflects_iso f.hom (Endofunctor.Algebra.forget _)
  exact (ObjectProperty.isoMk _ (asIso f.hom) : V ≅ W).isIso_hom

instance : IsIso (restrictionMap U M) :=
  isIso_of_isIso_app _ fun m p ↦ inferInstanceAs (IsIso (M.obj.map (openChart p.unop m.unop).op))

variable (F R U)

/-- The restriction of sheaves on the charts is the restriction of systems. -/
def restrictionIso : restriction F R U ⋙ openSheaves F R U ⋙ toSystem (Weil.openSubstack U) F R ≅
    toSystem S F R ⋙ Weil.restriction F U R :=
  NatIso.ofComponents (fun M ↦ asIso (restrictionMap U M)) fun φ ↦ ObjectProperty.hom_ext _
    (Endofunctor.Algebra.Hom.ext (NatTrans.ext (funext fun m ↦ ObjectProperty.hom_ext _
      (NatTrans.ext (funext fun p ↦ (φ.hom.naturality (openChart p.unop m.unop).op).symm)))))

instance : (Weil.restriction F U R).IsLeftAdjoint := by
  have : (restriction F R U).IsLeftAdjoint := (restrictionAdjunction F R U).isLeftAdjoint
  have := isLeftAdjoint_of_iso (restrictionIso F R U)
  exact isLeftAdjoint_of_iso (F := (toSystem S F R).inv ⋙ toSystem S F R ⋙ Weil.restriction F U R)
    ((toSystem S F R).asEquivalence.invFunIdAssoc _)

instance : (Weil.restriction F U R).IsRightAdjoint := by
  have : (restriction F R U).IsRightAdjoint := (extensionByZeroAdjunction F R U).isRightAdjoint
  have := isRightAdjoint_of_iso (restrictionIso F R U)
  exact isRightAdjoint_of_iso (F := (toSystem S F R).inv ⋙ toSystem S F R ⋙ Weil.restriction F U R)
    ((toSystem S F R).asEquivalence.invFunIdAssoc _)

end WebsterWilliamson
