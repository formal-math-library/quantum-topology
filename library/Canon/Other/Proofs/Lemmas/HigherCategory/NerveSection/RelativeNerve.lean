import Canon.Other.Proofs.HigherCategory.Quasicategory.RelativeNerve
import Canon.Other.Proofs.HigherCategory.Quasicategory.Section.Basic

/-!
# Sections and maps into the relative nerve

A section over the nerve of a category is the same as a map over that nerve into the relative
nerve: at a simplex it records the component at the last vertex.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon.RelativeNerve

variable {I : Type} [SmallCategory I] {F : I ⥤ SSet.{u}}

/-- Transporting twice along equalities is transporting once. -/
theorem map_eqToHom_map_eqToHom {a b c : I} (h : a = b) (h' : b = c) {m : SimplexCategoryᵒᵖ}
    (z : (F.obj a).obj m) :
    (F.map (eqToHom h')).app m ((F.map (eqToHom h)).app m z) =
      (F.map (eqToHom (h.trans h'))).app m z := by
  subst h h'
  simp

/-- A simplex with given base and components equal to the transported ones of another is that
simplex. -/
theorem simplex_eq_of_transport {m : ℕ} (t : Simplex F m) {b : ComposableArrows I m} (h : t.base =
    b)
    (f : ∀ j : Fin (m + 1), (F.obj (b.obj j)).obj (op ⦋(j : ℕ)⦌))
    (hf : ∀ j, f j = (F.map (eqToHom (Functor.congr_obj h j))).app _ (t.fibre j))
    (hc : ∀ (i j : Fin (m + 1)) (hij : i ≤ j),
      (F.map (b.map (homOfLE hij))).app _ (f i) = (F.obj (b.obj j)).map (initialIncl hij).op (f j))
          :
    (⟨b, f, hc⟩ : Simplex F m) = t := by
  subst h
  refine Simplex.ext rfl (heq_of_eq (funext fun j ↦ ?_))
  simpa using hf j

/-- The component of a simplex at its last vertex, transported to an equal object. -/
def lastValue {m : ℕ} (t : Simplex F m) {c : I} (h : t.base.obj (Fin.last m) = c) :
    (F.obj c).obj (op ⦋m⦌) :=
  (F.map (eqToHom h)).app _ (t.fibre (Fin.last m))

theorem lastValue_congr {m : ℕ} {t t' : Simplex F m} (e : t = t') {c : I}
    (h : t.base.obj (Fin.last m) = c) (h' : t'.base.obj (Fin.last m) = c) :
    lastValue t h = lastValue t' h' := by
  subst e; rfl

/-- Restricting a simplex restricts its last component, pushed forward to the last vertex. -/
theorem map_lastValue_pull {a b : SimplexCategory} (g : a ⟶ b) (t : Simplex F b.len) {B :
    ComposableArrows I b.len}
    (hB : t.base = B) {c : I} (hc : (t.pull g).base.obj (Fin.last a.len) = c) (φ : c ⟶ B.right)
    (hφ : φ = eqToHom (hc.symm.trans (Functor.congr_obj hB (g.toOrderHom (Fin.last a.len)))) ≫
      B.map (homOfLE (Fin.le_last _))) :
    (F.map φ).app _ (lastValue (t.pull g) hc) =
      (F.obj B.right).map g.op (lastValue t (Functor.congr_obj hB _)) := by
  subst hB hc hφ
  show (F.map (𝟙 (t.base.obj (g.toOrderHom (Fin.last a.len))) ≫
      t.base.map (homOfLE (Fin.le_last (g.toOrderHom (Fin.last a.len)))))).app _
    ((F.map (𝟙 (t.base.obj (g.toOrderHom (Fin.last a.len))))).app _
      ((F.obj _).map (initialRestrict g (Fin.last a.len)).op
        (t.fibre (g.toOrderHom (Fin.last a.len))))) =
    (F.obj (t.base.obj (Fin.last b.len))).map g.op
      ((F.map (𝟙 (t.base.obj (Fin.last b.len)))).app _ (t.fibre (Fin.last b.len)))
  simp only [Category.id_comp, CategoryTheory.Functor.map_id]
  show (F.map (t.base.map _)).app _ ((F.obj _).map _ (t.fibre _)) =
    (F.obj (t.base.obj (Fin.last b.len))).map g.op (t.fibre (Fin.last b.len))
  refine (NatTrans.naturality_apply (F.map (t.base.map (homOfLE (Fin.le_last _))))
    (initialRestrict g (Fin.last a.len)).op _).trans ?_
  refine (congrArg _ (t.compat _ (Fin.last b.len) (Fin.le_last _))).trans ?_
  refine ((F.obj _).map_comp_apply (initialIncl (Fin.le_last _)).op
    (initialRestrict g (Fin.last a.len)).op (t.fibre (Fin.last b.len))).symm.trans ?_
  congr 3
  exact Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))

variable {X : SSet.{0}} {p : X ⟶ nerve I}

/-- Transported values of a section at equal simplices agree. -/
theorem transport_app (s : NerveSection p F) {m : SimplexCategoryᵒᵖ} {y z : X.obj m} (h : y = z)
    {c : I} (hy : (NerveSection.chain p y).right = c) (hz : (NerveSection.chain p z).right = c) :
    (F.map (eqToHom hy)).app m (s.app y) = (F.map (eqToHom hz)).app m (s.app z) := by
  subst h; rfl

/-- The simplices of the relative nerve given by a section. -/
def ofSectionApp (s : NerveSection p F) {m : SimplexCategoryᵒᵖ} (x : X.obj m) :
    Simplex F m.unop.len where
  base := NerveSection.chain p x
  fibre j := (F.map (eqToHom (NerveSection.right_chain_map p (initialSegment j).op x))).app _
    (s.app (X.map (initialSegment j).op x))
  compat i j hij := by
    have key : ∀ (y : X.obj (op ⦋(i : ℕ)⦌))
        (hy : X.map (initialIncl hij).op (X.map (initialSegment j).op x) = y)
        (φ : (NerveSection.chain p y).right ⟶ (NerveSection.chain p x).obj j),
        φ = eqToHom (congrArg (fun z ↦ (NerveSection.chain p z).right) hy.symm) ≫
            NerveSection.lastHom p (initialIncl hij).op (X.map (initialSegment j).op x) ≫
            eqToHom (NerveSection.right_chain_map p (initialSegment j).op x) →
          (F.map φ).app _ (s.app y) = (F.obj _).map (initialIncl hij).op
            ((F.map (eqToHom (NerveSection.right_chain_map p (initialSegment j).op x))).app _
              (s.app (X.map (initialSegment j).op x))) := by
      rintro y rfl φ rfl
      simp only [eqToHom_refl, Category.id_comp]
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp _ _) _) _).trans ?_
      exact (congrArg
        ((F.map (eqToHom (NerveSection.right_chain_map p (initialSegment j).op x))).app _)
        (s.compat (initialIncl hij).op (X.map (initialSegment j).op x))).trans
        (NatTrans.naturality_apply
          (F.map (eqToHom (NerveSection.right_chain_map p (initialSegment j).op x)))
          (initialIncl hij).op (s.app (X.map (initialSegment j).op x)))
    refine Eq.trans ?_ (key (X.map (initialSegment i).op x)
      (X.map_comp_apply (initialSegment j).op (initialIncl hij).op x).symm
      (eqToHom (NerveSection.right_chain_map p (initialSegment i).op x) ≫
        (NerveSection.chain p x).map (homOfLE hij)) ?_)
    · rw [Functor.map_comp]
      rfl
    · have hn : NerveSection.chain p (X.map (initialSegment j).op x) =
          (NerveSection.chain p x).whiskerLeft (initialSegment j).toOrderHom.monotone.functor :=
        NatTrans.naturality_apply p (initialSegment j).op x
      simp only [NerveSection.lastHom]
      rw [Functor.congr_hom hn]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      refine congrArg (eqToHom _ ≫ ·) ?_
      exact (Category.comp_id _).symm

/-- A section is a map to the relative nerve over the nerve. -/
def sectionEquiv : NerveSection p F ≃
    {σ : SSet.uliftFunctor.{u, 0}.obj X ⟶ relativeNerve F //
      ∀ m (x : (SSet.uliftFunctor.{u, 0}.obj X).obj m),
        (σ.app m x).base = NerveSection.chain p x.down} where
  toFun s := ⟨
    { app := fun m ↦ ↾fun x ↦ ofSectionApp s x.down
      naturality := fun m m' g ↦ ConcreteCategory.hom_ext _ _ fun ⟨x⟩ ↦ by
        have hn : NerveSection.chain p (X.map g x) =
            (NerveSection.chain p x).whiskerLeft g.unop.toOrderHom.monotone.functor :=
          NatTrans.naturality_apply p g x
        refine Eq.symm (simplex_eq_of_transport (ofSectionApp s (X.map g x)) hn _ (fun j ↦ ?_) _)
        have hx : X.map (initialSegment j).op (X.map g x) =
            X.map (initialRestrict g.unop j).op
              (X.map (initialSegment (g.unop.toOrderHom j)).op x) := by
          refine (X.map_comp_apply _ _ x).symm.trans
            (Eq.trans ?_ (X.map_comp_apply _ _ x))
          exact congrArg (fun k ↦ X.map k x) (Quiver.Hom.unop_inj
            (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)))
        have h₁ : NerveSection.lastHom p (initialRestrict g.unop j).op
            (X.map (initialSegment (g.unop.toOrderHom j)).op x) =
              eqToHom (NerveSection.right_chain_map p _ _) :=
          (congrArg (eqToHom _ ≫ ·) ((NerveSection.chain p _).map_id (Fin.last _))).trans
            (Category.comp_id _)
        refine ((NatTrans.naturality_apply
          (F.map (eqToHom (NerveSection.right_chain_map p
            (initialSegment (g.unop.toOrderHom j)).op x)))
          (initialRestrict g.unop j).op
          (s.app (X.map (initialSegment (g.unop.toOrderHom j)).op x))).symm).trans ?_
        refine (congrArg
          ((F.map (eqToHom (NerveSection.right_chain_map p
            (initialSegment (g.unop.toOrderHom j)).op x))).app _)
          (s.compat (initialRestrict g.unop j).op
            (X.map (initialSegment (g.unop.toOrderHom j)).op x)).symm).trans ?_
        rw [h₁]
        refine (map_eqToHom_map_eqToHom _ _ _).trans ?_
        exact (transport_app s hx.symm _ _).trans (map_eqToHom_map_eqToHom _ _ _).symm }, fun _ _ ↦
            rfl⟩
  invFun σ :=
    { app := fun {m} x ↦ lastValue (σ.1.app m ⟨x⟩) (Functor.congr_obj (σ.2 m ⟨x⟩) _)
      compat := fun {m m'} g x ↦ by
        have e : σ.1.app m' ⟨X.map g x⟩ = (σ.1.app m ⟨x⟩).pull g.unop :=
          NatTrans.naturality_apply σ.1 g ⟨x⟩
        have hc := (congrArg (fun t : Simplex F _ ↦ t.base.obj (Fin.last m'.unop.len)) e).symm.trans
          (Functor.congr_obj (σ.2 m' ⟨X.map g x⟩) _)
        rw [lastValue_congr e _ hc]
        exact map_lastValue_pull g.unop (σ.1.app m ⟨x⟩) (σ.2 m ⟨x⟩) hc _ rfl }
  left_inv s := by
    refine NerveSection.ext (funext fun {m} ↦ funext fun x ↦ ?_)
    show (F.map (eqToHom rfl)).app _ ((F.map (eqToHom _)).app _ (s.app _)) = s.app x
    have hx : X.map (initialSegment (Fin.last m.unop.len)).op x = x := X.map_id_apply _ x
    refine (map_eqToHom_map_eqToHom _ _ _).trans ((transport_app s hx _ rfl).trans ?_)
    simp
  right_inv σ := by
    refine Subtype.ext (NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨x⟩ ↦ ?_))
    refine simplex_eq_of_transport (σ.1.app m ⟨x⟩) (σ.2 m ⟨x⟩) _ (fun j ↦ ?_) _
    have e : σ.1.app _ ⟨X.map (initialSegment j).op x⟩ =
        (σ.1.app m ⟨x⟩).pull (initialSegment j) :=
      NatTrans.naturality_apply σ.1 (initialSegment j).op ⟨x⟩
    have hr := (congrArg (fun t : Simplex F _ ↦ t.base.obj (Fin.last (j : ℕ))) e).symm.trans
      (Functor.congr_obj (σ.2 _ ⟨X.map (initialSegment j).op x⟩) _)
    show (F.map (eqToHom _)).app _ (lastValue (σ.1.app _ ⟨X.map (initialSegment j).op x⟩) _) = _
    rw [lastValue_congr e _ hr]
    refine (map_eqToHom_map_eqToHom _ _ _).trans ?_
    refine congrArg ((F.map (eqToHom _)).app _) ?_
    exact (F.obj _).map_id_apply _ ((σ.1.app m ⟨x⟩).fibre j)

end Canon.RelativeNerve
