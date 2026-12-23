import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.FamilySpace
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.LeftExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoreKan
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceTriangle

/-!
# Families of left extended sections

Restriction of families of left extended sections to families on a full subcategory lifts against
every inclusion of a subcomplex into a simplex, when the latter families form a Kan complex. That
the edges of a lift are equivalences follows by extending horn fillers among the families on the
subcategory.

## Main results

* `Canon.NerveSection.exists_extension_of_leftExtended`
* `Canon.NerveSection.exists_lift_familyMap_leftExtended`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon.NerveSection

variable {I D D₀ : Type} [SmallCategory I] [SmallCategory D] [SmallCategory D₀]
  {G : D ⥤ I} {F : I ⥤ SSet.{u}} {L B : SSet.{0}}

/-- The part of a family of sections at a point of the parameters, over the category. -/
abbrev atPoint (s : NerveSection (fst (nerve D) L ≫ nerveMap G) F) (l : L _⦋0⦌) :
    NerveSection (nerveMap G) F :=
  s.pullback (lift (𝟙 _) (SSet.const l))

variable {j : D₀ ⥤ D} {P : NerveSection (fst (nerve D) L ≫ nerveMap G) F → Prop}
  {P₀ : NerveSection (nerveMap j ▷ L ≫ fst (nerve D) L ≫ nerveMap G) F → Prop}

/-- A section with a property is left extended at every point, a section with the property on the
subcategory has at every point a left extension, and conversely left extensions have the
property. -/
structure LeftExtensionData (j : D₀ ⥤ D)
    (P : NerveSection (fst (nerve D) L ≫ nerveMap G) F → Prop)
    (P₀ : NerveSection (nerveMap j ▷ L ≫ fst (nerve D) L ≫ nerveMap G) F → Prop) : Prop where
  restrict : ∀ s, P s → P₀ (s.pullback (nerveMap j ▷ L))
  leftExtended : ∀ s, P s → ∀ l, (atPoint s l).IsLeftExtended j
  of_leftExtended : ∀ s, P₀ (s.pullback (nerveMap j ▷ L)) →
    (∀ l, (atPoint s l).IsLeftExtended j) → P s
  exists_extension : ∀ s₀, P₀ s₀ → ∀ l : L _⦋0⦌, ∃ t : NerveSection (nerveMap G) F,
    t.IsLeftExtended j ∧ ∀ {m} (x : (nerve D₀).obj m), HEq (t.app ((nerveMap j).app m x))
      (s₀.app ((lift (𝟙 _) (SSet.const l) : nerve D₀ ⟶ nerve D₀ ⊗ L).app m x))

variable (hD : LeftExtensionData j P P₀) (hF : ∀ i, SSet.Quasicategory (F.obj i))
  [j.Full] [j.Faithful] (hj : Function.Injective j.obj)

include hD hF hj in
/-- Families of left extended sections over some parameters and of sections on the subcategory
over more extend to a left extended section at every parameter. -/
theorem exists_extension_of_leftExtended {K : B.Subcomplex}
    (u : NerveSection (fst (nerve D ⊗ L) (K : SSet.{0}) ≫ fst (nerve D) L ≫ nerveMap G) F)
    (v : NerveSection (fst (nerve D₀ ⊗ L) B ≫ nerveMap j ▷ L ≫ fst (nerve D) L ≫ nerveMap G) F)
    (hu : ∀ b, P (u.atParam b)) (hv : ∀ b, P₀ (v.atParam b))
    (h : ∀ {k} (x : (nerve D₀ ⊗ L).obj k) (b : (K : SSet.{0}).obj k),
      u.app (((nerveMap j ▷ L).app k x, b) : ((nerve D ⊗ L) ⊗ (K : SSet.{0})).obj k) =
        v.app ((x, b.1) : ((nerve D₀ ⊗ L) ⊗ B).obj k)) :
    ∃ t : NerveSection (fst (nerve D ⊗ L) B ≫ fst (nerve D) L ≫ nerveMap G) F,
      (∀ b, P (t.atParam b)) ∧ t.along K.ι = u ∧ t.restrictBase (nerveMap j ▷ L) = v := by
  let sA : NerveSection (fst (nerve D) (L ⊗ (K : SSet.{0})) ≫ nerveMap G) F :=
    { app := fun {k} x ↦ u.app (((x.1, x.2.1), x.2.2) :
        ((nerve D ⊗ L) ⊗ (K : SSet.{0})).obj k)
      compat := fun {k k'} g x ↦ u.compat g (((x.1, x.2.1), x.2.2) :
        ((nerve D ⊗ L) ⊗ (K : SSet.{0})).obj k) }
  let sB : NerveSection ((nerveMap j ▷ (L ⊗ B)) ≫ fst (nerve D) (L ⊗ B) ≫ nerveMap G) F :=
    { app := fun {k} x ↦ v.app (((x.1, x.2.1), x.2.2) : ((nerve D₀ ⊗ L) ⊗ B).obj k)
      compat := fun {k k'} g x ↦ v.compat g (((x.1, x.2.1), x.2.2) :
        ((nerve D₀ ⊗ L) ⊗ B).obj k) }
  have : ∀ m, Mono ((L ◁ K.ι).app m) := fun m ↦ (mono_iff_injective _).2 fun a b e ↦
    Prod.ext (congrArg Prod.fst e :) (Subtype.ext (congrArg Prod.snd e :))
  have : Mono (L ◁ K.ι) := NatTrans.mono_of_mono_app _
  obtain ⟨s, hsA, hsB, hs⟩ := exists_leftExtension hF j hj (L ◁ K.ι) sA sB
    (fun {m} x ↦ heq_of_eq (h (x.1, x.2.1) x.2.2))
    (fun a ↦ hD.leftExtended _ (hu a.2) a.1)
    (fun b ↦ hD.exists_extension _ (hv b.2) b.1)
  let t : NerveSection (fst (nerve D ⊗ L) B ≫ fst (nerve D) L ≫ nerveMap G) F :=
    { app := fun {k} x ↦ s.app ((x.1.1, (x.1.2, x.2)) : (nerve D ⊗ (L ⊗ B)).obj k)
      compat := fun {k k'} g x ↦ s.compat g
        ((x.1.1, (x.1.2, x.2)) : (nerve D ⊗ (L ⊗ B)).obj k) }
  have htv : t.restrictBase (nerveMap j ▷ L) = v :=
    NerveSection.ext (funext fun k ↦ funext fun x ↦ eq_of_heq (hsB (x.1.1, (x.1.2, x.2))))
  refine ⟨t, fun b ↦ hD.of_leftExtended _ ?_ fun l ↦ hs (l, b),
    NerveSection.ext (funext fun k ↦ funext fun x ↦ eq_of_heq (hsA (x.1.1, (x.1.2, x.2)))), htv⟩
  exact (congrArg P₀ (show (t.atParam b).pullback (nerveMap j ▷ L) = v.atParam b by
    rw [← htv]; rfl)).mpr (hv b)

/-- An edge of a family gives a triangle of families, with it as last face and an identity. -/
theorem exists_triangle_family {X : SSet.{0}} {p : X ⟶ nerve I} {P : NerveSection p F → Prop}
    [SSet.KanComplex (familySpace p F P)] (v : (familySpace p F P) _⦋1⦌) :
    ∃ w : (familySpace p F P) _⦋2⦌, (familySpace p F P).δ 2 w = v ∧
      (familySpace p F P).δ 1 w = (familySpace p F P).σ 0 ((familySpace p F P).δ 1 v) := by
  let Z := familySpace p F P
  let f : ∀ (j : Fin 3) (_ : j ≠ 0), (Δ[1] : SSet.{u}) ⟶ Z := fun j _ ↦
    if j = 2 then SSet.yonedaEquiv.symm v else SSet.yonedaEquiv.symm (Z.σ 0 (Z.δ 1 v))
  obtain ⟨φ, hφ⟩ := SSet.horn.IsCompatible.exists_lift_of_kanComplex (n := 1) (i := 0) (f := f)
    ((SSet.horn.isCompatible_iff f).2 fun j k hj hk hjk ↦ by
      obtain ⟨rfl, rfl⟩ : j = 1 ∧ k = 2 := by fin_cases j <;> fin_cases k <;> simp_all
      refine (SSet.stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (Eq.trans ?_
        (SSet.stdSimplex.δ_comp_yonedaEquiv_symm _ _).symm)
      exact congrArg SSet.yonedaEquiv.symm
        (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_succ Z (i := 0)) (Z.δ 1 v)))
  refine ⟨SSet.yonedaEquiv φ, ?_, ?_⟩
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hφ 2 (by decide)]
    exact Equiv.apply_symm_apply _ _
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hφ 1 (by decide)]
    exact Equiv.apply_symm_apply _ _

/-- The value of a section at a point of the base, as a function of the parameters. -/
abbrev pointValue {X B : SSet.{0}} {p : X ⟶ nerve I} (t : NerveSection (fst X B ≫ p) F)
    (a : X _⦋0⦌) {k : SimplexCategoryᵒᵖ} (b : B.obj k) : (F.obj (chain p a).right).obj k :=
  (cellMap t a).app k ⟨(SSet.stdSimplex.const 0 0 k, b)⟩

theorem pointValue_map {X B : SSet.{0}} {p : X ⟶ nerve I} (t : NerveSection (fst X B ≫ p) F)
    (a : X _⦋0⦌) {k k' : SimplexCategoryᵒᵖ} (g : k ⟶ k') (b : B.obj k) :
    pointValue t a (B.map g b) = (F.obj _).map g (pointValue t a b) := by
  have e : ((SSet.stdSimplex.const 0 0 k', B.map g b) : ((Δ[0] : SSet.{0}) ⊗ B).obj k') =
      ((Δ[0] : SSet.{0}) ⊗ B).map g (SSet.stdSimplex.const 0 0 k, b) :=
    Prod.ext (SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)) rfl
  have h := NatTrans.naturality_apply (cellMap t a) g ⟨(SSet.stdSimplex.const 0 0 k, b)⟩
  refine Eq.trans ?_ h
  rw [pointValue, e]
  rfl

theorem isEquivalenceEdge_pointValue {X B : SSet.{0}} {p : X ⟶ nerve I}
    (t : NerveSection (fst X B ≫ p) F) (a : X _⦋0⦌) (b : B _⦋1⦌)
    (e : (X ⊗ B) _⦋1⦌) (he : e = (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a, b))
    (h : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (pointValue t a b))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app (m := op ⦋1⦌) e)) := by
  have key : ∀ {c c' : I} (e : c = c') (z : (F.obj c) _⦋1⦌) (φ : c ⟶ c'), φ = eqToHom e →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((F.map φ).app (op ⦋1⦌) z)) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' z) := by
    rintro c _ rfl z φ rfl h
    rwa [eqToHom_refl, CategoryTheory.Functor.map_id] at h
  subst he
  have hs : Function.Surjective (SSet.stdSimplex.objEquiv
      (SSet.stdSimplex.const 0 0 (op ⦋1⦌))).toOrderHom :=
    fun i ↦ ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩
  let y : ((Δ[0] : SSet.{0}) ⊗ B) _⦋1⦌ := (SSet.stdSimplex.const 0 0 (op ⦋1⦌), b)
  obtain ⟨he', hc⟩ := cellArrow_eq_eqToHom (p := p) a y hs
  have hy : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((F.map (cellArrow p a y)).app (op ⦋1⦌)
      (t.app ((cellHom B a).app (op ⦋1⦌) y)))) := by
    rw [← cellMap_app t a y]; exact h
  have heq : ∀ z z' : (X ⊗ B) _⦋1⦌, z = z' →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app z)) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app z')) := by
    rintro z _ rfl hz
    exact hz
  refine heq ((cellHom B a).app (op ⦋1⦌) y) _ ?_ (key he' _ _ hc hy)
  refine Prod.ext ?_ rfl
  exact congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ ↦ X.map g.op a) (SimplexCategory.isTerminalZero.hom_ext _ _)

theorem atParam_along {X B B' : SSet.{0}} {p : X ⟶ nerve I} (t : NerveSection (fst X B ≫ p) F)
    (ψ : B' ⟶ B) (b : B' _⦋0⦌) : (t.along ψ).atParam b = t.atParam (ψ.app _ b) := by
  symm
  refine NerveSection.ext (funext fun k ↦ funext fun x ↦ eq_of_heq
    (app_congr_heq t (Prod.ext rfl ?_)))
  exact (NatTrans.naturality_apply ψ (SimplexCategory.const k.unop ⦋0⦌ 0).op b).symm

theorem pointValue_along {X B B' : SSet.{0}} {p : X ⟶ nerve I}
    (t : NerveSection (fst X B ≫ p) F) (ψ : B' ⟶ B) (a : X _⦋0⦌) {k : SimplexCategoryᵒᵖ}
    (b : B'.obj k) : pointValue (t.along ψ) a b = pointValue t a (ψ.app k b) :=
  rfl

/-- A simplex of the first horn of a triangle lies on the face at one of the other vertices. -/
theorem exists_face_of_mem_horn {k : SimplexCategoryᵒᵖ}
    {x : (SSet.stdSimplex.{0}.obj ⦋2⦌).obj k} (hx : x ∈ (Λ[2, 0] : SSet.Subcomplex _).obj k) :
    ∃ (o : Bool) (y : (SSet.stdSimplex.{0}.obj ⦋1⦌).obj k),
      (SSet.stdSimplex.δ (cond o 2 1)).app k y = x := by
  obtain ⟨⟨m⟩⟩ := k
  obtain ⟨f, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective x
  obtain ⟨i, hi, hi'⟩ := (SSet.mem_horn_iff_notMem_range _ _).1 hx
  refine ⟨decide (i = 2), SSet.stdSimplex.objEquiv.symm (SimplexCategory.factor_δ f i), ?_⟩
  have e : ∀ i : Fin 3, i ≠ 0 → cond (decide (i = 2)) 2 1 = i := by decide
  rw [e i hi]
  exact SSet.stdSimplex.objEquiv.injective
    (SimplexCategory.factor_δ_spec f i fun l hl ↦ hi' ⟨l, hl⟩)

/-- Where the last two faces of a triangle meet, both are constant at the first vertex. -/
theorem eq_of_δ_eq {k : SimplexCategoryᵒᵖ} {y y' : (SSet.stdSimplex.{0}.obj ⦋1⦌).obj k}
    (h : (SSet.stdSimplex.δ (2 : Fin 3)).app k y = (SSet.stdSimplex.δ (1 : Fin 3)).app k y') :
    y = (SSet.stdSimplex.σ 0 ≫ SSet.stdSimplex.δ (n := 0) 1).app k y' := by
  refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun l ↦ ?_)))
  have key : ∀ a b : Fin 2, (2 : Fin 3).succAbove a = (1 : Fin 3).succAbove b → a = 0 := by
    decide
  refine (key _ _ (congrArg (fun z ↦ (SSet.stdSimplex.objEquiv z).toOrderHom l) h)).trans ?_
  show 0 = (1 : Fin 2).succAbove ((0 : Fin 1).predAbove _)
  exact (congrArg (Fin.succAbove 1) (Subsingleton.elim (α := Fin 1) _ 0)).symm

/-- A section with the property at every parameter, which restricts to a family on the
subcategory, bounds a triangle of such sections with an identity. -/
theorem exists_triangle_leftExtended (hD : LeftExtensionData j P P₀)
    (hF : ∀ i, SSet.Quasicategory (F.obj i)) (hj : Function.Injective j.obj)
    [SSet.KanComplex (familySpace (nerveMap j ▷ L ≫ fst (nerve D) L ≫ nerveMap G) F P₀)]
    (t : NerveSection
      (fst (nerve D ⊗ L) (SSet.stdSimplex.obj ⦋1⦌) ≫ fst (nerve D) L ≫ nerveMap G) F)
    (ht : ∀ b, P (t.atParam b)) (ht' : IsFamily P₀ (t.restrictBase (nerveMap j ▷ L))) :
    ∃ T : NerveSection
        (fst (nerve D ⊗ L) (SSet.stdSimplex.obj ⦋2⦌) ≫ fst (nerve D) L ≫ nerveMap G) F,
      (∀ b, P (T.atParam b)) ∧ IsFamily P₀ (T.restrictBase (nerveMap j ▷ L)) ∧
      T.along (SSet.stdSimplex.δ 2) = t ∧
      T.along (SSet.stdSimplex.δ 1) =
        t.along (SSet.stdSimplex.σ 0 ≫ SSet.stdSimplex.δ (n := 0) 1) := by
  obtain ⟨w, hw₂, hw₁⟩ := exists_triangle_family (P := P₀) ⟨_, ht'⟩
  let s : Bool → NerveSection
      (fst (nerve D ⊗ L) (SSet.stdSimplex.obj ⦋1⦌) ≫ fst (nerve D) L ≫ nerveMap G) F :=
    fun o ↦ cond o t (t.along (SSet.stdSimplex.σ 0 ≫ SSet.stdSimplex.δ (n := 0) 1))
  let ψ : ∀ _ : Bool, (nerve D ⊗ L) ⊗ SSet.stdSimplex.obj ⦋1⦌ ⟶
      (nerve D ⊗ L) ⊗ SSet.stdSimplex.obj ⦋2⦌ :=
    fun o ↦ _ ◁ SSet.stdSimplex.δ (cond o 2 1)
  let K : (SSet.stdSimplex.{0}.obj ⦋2⦌).Subcomplex := Λ[2, 0]
  have hmem : ∀ o {k} (y : (SSet.stdSimplex.{0}.obj ⦋1⦌).obj k),
      (SSet.stdSimplex.δ (cond o 2 1)).app k y ∈ K.obj k := fun o k y ↦ by
    rw [← SSet.horn.ι_ι (0 : Fin 3) (cond o 2 1) (by cases o <;> decide)]
    exact ((SSet.horn.ι _ _ _).app k y).2
  obtain ⟨u, hu⟩ := exists_of_cover (p := fst (nerve D ⊗ L) (SSet.stdSimplex.obj ⦋2⦌) ≫
      fst (nerve D) L ≫ nerveMap G) (F := F) ψ (Q := (⊤ : (nerve D ⊗ L).Subcomplex).prod K)
    (fun o {k} y ↦ ⟨trivial, hmem o y.2⟩)
    (fun {k} x hx ↦ by
      obtain ⟨o, y, hy⟩ := exists_face_of_mem_horn hx.2
      exact ⟨o, (x.1, y), Prod.ext rfl hy⟩)
    s
    (fun o o' {k} y y' e ↦ by
      have e₁ : y.1 = y'.1 := (congrArg Prod.fst e :)
      have e₂ := (congrArg Prod.snd e :)
      rcases o <;> rcases o'
      case true.true => exact app_congr_heq t (Prod.ext e₁ ((mono_iff_injective
          ((SSet.stdSimplex.δ (2 : Fin 3)).app k)).1 inferInstance e₂))
      case false.false => exact app_congr_heq (s false) (Prod.ext e₁ ((mono_iff_injective
          ((SSet.stdSimplex.δ (1 : Fin 3)).app k)).1 inferInstance e₂))
      case true.false => exact app_congr_heq t (Prod.ext e₁ (eq_of_δ_eq e₂))
      case false.true => exact (app_congr_heq t (x := y')
          (y := (y.1, (SSet.stdSimplex.σ 0 ≫ SSet.stdSimplex.δ (n := 0) 1).app k y.2))
          (Prod.ext e₁.symm (eq_of_δ_eq e₂.symm))).symm)
  let u' : NerveSection (fst (nerve D ⊗ L) (K : SSet.{0}) ≫ fst (nerve D) L ≫ nerveMap G) F :=
    { app := fun {k} x ↦ u.app ⟨(x.1, x.2.1), trivial, x.2.2⟩
      compat := fun {k k'} g x ↦ u.compat g ⟨(x.1, x.2.1), trivial, x.2.2⟩ }
  have hu' : ∀ o, u'.along (SSet.Subcomplex.lift (SSet.stdSimplex.δ (cond o 2 1))
      (by rintro k _ ⟨y, rfl⟩; exact hmem o y)) = s o := fun o ↦
    NerveSection.ext (funext fun k ↦ funext fun x ↦ hu o x)
  have hlift : ∀ {k} (b : (K : SSet.{0}).obj k), ∃ o y, b =
      (SSet.Subcomplex.lift (SSet.stdSimplex.δ (cond o 2 1))
        (by rintro k _ ⟨y, rfl⟩; exact hmem o y) : _ ⟶ (K : SSet.{0})).app k y := fun b ↦ by
    obtain ⟨o, y, hy⟩ := exists_face_of_mem_horn b.2
    exact ⟨o, y, Subtype.ext hy.symm⟩
  obtain ⟨T, hT, hTu, hTv⟩ := exists_extension_of_leftExtended hD hF hj u' w.1
    (fun b ↦ by
      obtain ⟨o, y, rfl⟩ := hlift b
      rw [← atParam_along, hu' o]
      cases o
      · exact (atParam_along t _ y).symm ▸ ht _
      · exact ht y)
    w.2.1 (fun {k} x b ↦ by
      obtain ⟨o, y, rfl⟩ := hlift b
      refine (hu o ((nerveMap j ▷ L).app k x, y)).trans ?_
      cases o
      · exact (congrArg (fun v : (familySpace _ F P₀) _⦋1⦌ ↦ v.1.app (x, y)) hw₁).symm
      · exact (congrArg (fun v : (familySpace _ F P₀) _⦋1⦌ ↦ v.1.app (x, y)) hw₂).symm)
  refine ⟨T, hT, hTv.symm ▸ w.2, ?_, ?_⟩
  · refine Eq.trans ?_ (hu' true)
    rw [← hTu]
    rfl
  · refine Eq.trans ?_ (hu' false)
    rw [← hTu]
    rfl

/-- A section with the property at every parameter which restricts to a family on the subcategory
is a family. -/
theorem isFamily_of_leftExtended (hD : LeftExtensionData j P P₀)
    (hF : ∀ i, SSet.Quasicategory (F.obj i)) (hj : Function.Injective j.obj)
    [SSet.KanComplex (familySpace (nerveMap j ▷ L ≫ fst (nerve D) L ≫ nerveMap G) F P₀)]
    (t : NerveSection (fst (nerve D ⊗ L) B ≫ fst (nerve D) L ≫ nerveMap G) F)
    (ht : ∀ b, P (t.atParam b)) (ht' : IsFamily P₀ (t.restrictBase (nerveMap j ▷ L))) :
    IsFamily P t := by
  refine ⟨ht, fun e ⟨a, ha⟩ ↦
    isEquivalenceEdge_pointValue t a e.2 e (Prod.ext ha rfl) ?_⟩
  let ι : ∀ n, (SSet.stdSimplex.{0}.obj ⦋n⦌) _⦋n⦌ := fun n ↦
    SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)
  let ψ : SSet.stdSimplex.obj ⦋1⦌ ⟶ B := SSet.yonedaEquiv.symm e.2
  have hψ : ψ.app _ (ι 1) = e.2 := SSet.yonedaEquiv.apply_symm_apply e.2
  have ht₁ : ∀ b, P ((t.along ψ).atParam b) := fun b ↦ by
    rw [atParam_along]
    exact ht _
  obtain ⟨T, hT, hT', hT₂, hT₁⟩ := exists_triangle_leftExtended hD hF hj (t.along ψ) ht₁
    (ht'.along ψ)
  obtain ⟨T', -, -, hT'₂, hT'₁⟩ := exists_triangle_leftExtended hD hF hj
    (T.along (SSet.stdSimplex.δ 0)) (fun b ↦ by rw [atParam_along]; exact hT _)
    (hT'.along (SSet.stdSimplex.δ 0))
  have face : ∀ (S : NerveSection
      (fst (nerve D ⊗ L) (SSet.stdSimplex.obj ⦋2⦌) ≫ fst (nerve D) L ≫ nerveMap G) F) i,
      pointValue (S.along (SSet.stdSimplex.δ i)) a (ι 1) =
        SimplicialObject.δ (F.obj _) i (pointValue S a (ι 2)) := fun S i ↦ by
    rw [pointValue_along]
    exact (congrArg (pointValue S a) (SSet.stdSimplex.objEquiv.injective
      ((Category.id_comp _).trans (Category.comp_id _).symm))).trans (pointValue_map S a _ _)
  have degenerate : ∀ S : NerveSection
      (fst (nerve D ⊗ L) (SSet.stdSimplex.obj ⦋1⦌) ≫ fst (nerve D) L ≫ nerveMap G) F,
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (pointValue
        (S.along (SSet.stdSimplex.σ 0 ≫ SSet.stdSimplex.δ (n := 0) 1)) a (ι 1))) := fun S ↦ by
    let l : (SSet.stdSimplex.{0}.obj ⦋1⦌) _⦋0⦌ :=
      (SSet.stdSimplex.δ (n := 0) 1).app _ (ι 0)
    refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.id (pointValue S a l))
      (Eq.trans ?_ (pointValue_along _ _ _ _).symm) ⟨SSet.Edge.InvStruct.invStructId _⟩
    refine Eq.trans ?_ ((pointValue_map S a (SimplexCategory.σ 0).op l).symm.trans
      (congrArg (pointValue S a) ?_))
    · exact SSet.Edge.id_edge _
    · exact SSet.stdSimplex.objEquiv.injective rfl
  have := hF (chain (fst (nerve D) L ≫ nerveMap G) a).right
  have hT₁' : SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
      (SimplicialObject.δ (F.obj _) 1 (pointValue T a (ι 2)))) := by
    rw [← face, hT₁]; exact degenerate _
  have h₀ := SSet.isEquivalenceEdge_of_triangles (pointValue T' a (ι 2)) (pointValue T a (ι 2))
    (by rw [← face, ← face, hT'₂]) (by rw [← face, hT'₁]; exact degenerate _) hT₁'
  rw [← face, hT'₂, face] at h₀
  have key := (isEquivalenceEdge_triangle _ h₀).2 hT₁'
  rwa [← face, hT₂, pointValue_along, hψ] at key

include hD hj in
/-- Restriction of families of left extended sections to families on the subcategory lifts against
every inclusion of a subcomplex into a simplex. -/
theorem exists_lift_familyMap_leftExtended (hF : ∀ i, SSet.Quasicategory (F.obj i))
    [SSet.KanComplex (familySpace (nerveMap j ▷ L ≫ fst (nerve D) L ≫ nerveMap G) F P₀)]
    {q : SimplexCategory} {Q : (SSet.stdSimplex.{u}.obj q).Subcomplex}
    (f : (Q : SSet.{u}) ⟶ familySpace (fst (nerve D) L ≫ nerveMap G) F P)
    (v : SSet.stdSimplex.obj q ⟶
      familySpace (nerveMap j ▷ L ≫ fst (nerve D) L ≫ nerveMap G) F P₀)
    (w : f ≫ familyMap (nerveMap j ▷ L) hD.restrict = Q.ι ≫ v) :
    ∃ g : SSet.stdSimplex.obj q ⟶ familySpace (fst (nerve D) L ≫ nerveMap G) F P,
      Q.ι ≫ g = f ∧ g ≫ familyMap (nerveMap j ▷ L) hD.restrict = v :=
  exists_lift_familyMap hD.restrict f v w fun u v hu hv h ↦ by
    obtain ⟨t, ht, htu, htv⟩ := exists_extension_of_leftExtended hD hF hj u v hu.1 hv.1 h
    exact ⟨t, isFamily_of_leftExtended hD hF hj t ht (htv.symm ▸ hv), htu, htv⟩

end Canon.NerveSection
