import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SchemeContinuous

/-!
# The projective system of a sheaf on the charts

A sheaf on the charts of a quotient stack gives a projective system of sheaves on the lisse-étale
site, one for every level, with a Frobenius isomorphism.
-/

open CategoryTheory Opposite

noncomputable section

namespace WebsterWilliamson

open Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

open QuotientStack QuotientStack.LisseEtale

variable {R : Type} [CommRing R]

theorem isSheaf_charts_comp (M : WeilSheaf S F R) (i : ℕ) :
    Presheaf.IsSheaf (lisseEtaleTopology S F) ((charts S F i).op ⋙ M.obj) :=
  (charts S F i).op_comp_isSheaf _ _ M

/-- The sheaf on the lisse-étale site that a sheaf on the charts gives on the charts of level
`i`. -/
def levelSheaf (M : WeilSheaf S F R) (i : ℕ) : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R) :=
  ⟨(charts S F i).op ⋙ M.obj, isSheaf_charts_comp M i⟩

theorem map_chartMap_comp (M : WeilSheaf S F R) {p q r : LisseEtale S F} {l m n : ℕ} (f : p ⟶ q)
    (g : q ⟶ r) (h : l ≤ m) (h' : m ≤ n) : M.obj.map (chartMap g h').op ≫
      M.obj.map (chartMap f h).op = M.obj.map (chartMap (f ≫ g) (h.trans h')).op :=
  (M.obj.map_comp _ _).symm.trans (congrArg (fun g ↦ M.obj.map g.op) (chartMap_comp f g h h'))

/-- The projective system of the sheaves on the charts of all levels. -/
def levelSystem (M : WeilSheaf S F R) : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R) where
  obj i := levelSheaf M i.unop
  map h := ObjectProperty.homMk
    { app p := M.obj.map (chartMap (𝟙 p.unop) h.unop.le).op
      naturality p q f := by
        refine (map_chartMap_comp M (𝟙 q.unop) f.unop h.unop.le le_rfl).trans
          (Eq.trans ?_ (map_chartMap_comp M f.unop (𝟙 p.unop) le_rfl h.unop.le).symm)
        rw [Category.id_comp, Category.comp_id] }
  map_id i := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ M.obj.map_id _))
  map_comp f g := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ by
    refine Eq.trans ?_ (map_chartMap_comp M (𝟙 p.unop) (𝟙 p.unop) g.unop.le f.unop.le).symm
    rw [Category.comp_id]
    rfl))

/-- The Frobenius map of the projective system. -/
def levelFrobenius (M : WeilSheaf S F R) :
    (frobeniusPullback S F R).obj (levelSystem M) ⟶ levelSystem M where
  app i := ObjectProperty.homMk
    { app p := M.obj.map (p.unop.chartConj i.unop).op
      naturality p q f := by
        refine (M.obj.map_comp _ _).symm.trans (Eq.trans ?_ (M.obj.map_comp _ _))
        exact congrArg (fun g ↦ M.obj.map g.op) (chartConj_comp f.unop le_rfl) }
  naturality i j h := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ by
    refine (M.obj.map_comp _ _).symm.trans (Eq.trans ?_ (M.obj.map_comp _ _))
    exact congrArg (fun g ↦ M.obj.map g.op) (chartConj_comp (𝟙 p.unop) h.unop.le)))

theorem isIso_chartConj (p : LisseEtale S F) (i : ℕ) : IsIso (p.chartConj i) := by
  have e₁ : (AlgHom.id k p.ring).comp (AlgHom.id k p.ring) = AlgHom.id k p.ring := rfl
  have e₂ : mapGroup (AlgHom.id k p.ring) (1 : S.Group p.ring) * 1 = 1 :=
    (mul_one _).trans (map_one _)
  have e₃ : (1 : S.Group p.ring) • p.point = mapPoint (AlgHom.id k p.ring) p.point :=
    (one_smul _ _).trans (mapPoint_id _).symm
  let q := (conj (Chart.frobenius k F).symm).obj p
  let g : q.toChart i ⟶ p.toChart i :=
    .mk (p := q.toChart i) (q := p.toChart i) (AlgHom.id k p.ring) (-1) (fun c ↦ by
      have : (Chart.frobenius k F ^ (-1 : ℤ)) = (Chart.frobenius k F).symm := zpow_neg_one _
      exact congrArg (fun σ : F ≃ₐ[k] F ↦ p.structureMap (σ c)) this) 1 e₃ le_rfl
  exact ⟨g, Chart.Hom.ext e₁ (add_neg_cancel 1) e₂, Chart.Hom.ext e₁ (neg_add_cancel 1) e₂⟩

instance (M : WeilSheaf S F R) : IsIso (levelFrobenius M) := by
  have h (i : ℕᵒᵖ) (p : (LisseEtale S F)ᵒᵖ) : IsIso (((levelFrobenius M).app i).hom.app p) := by
    have := isIso_chartConj p.unop i.unop
    exact inferInstanceAs (IsIso (M.obj.map (p.unop.chartConj i.unop).op))
  have (i : ℕᵒᵖ) : IsIso ((levelFrobenius M).app i) := by
    have : IsIso ((sheafToPresheaf _ _).map ((levelFrobenius M).app i)) :=
      @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (h i)
    exact isIso_of_reflects_iso _ (sheafToPresheaf _ _)
  exact NatIso.isIso_of_isIso_app _

variable (S F R) in
/-- The projective system, with its Frobenius map, that belongs to a sheaf on the charts. -/
def toSystem : WeilSheaf S F R ⥤ WeilSystem S F R where
  obj M := ⟨⟨levelSystem M, levelFrobenius M⟩, inferInstance⟩
  map φ := ObjectProperty.homMk
    { f := { app i := ObjectProperty.homMk
              { app p := φ.hom.app (op (p.unop.toChart i.unop))
                naturality _ _ f := φ.hom.naturality (chartMap f.unop le_rfl).op }
             naturality i j h := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦
               φ.hom.naturality (chartMap (𝟙 p.unop) h.unop.le).op)) }
      h := NatTrans.ext (funext fun i ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦
        (φ.hom.naturality (p.unop.chartConj i.unop).op).symm))) }

end WebsterWilliamson
