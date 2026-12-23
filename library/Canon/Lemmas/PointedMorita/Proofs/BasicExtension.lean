import Canon.Lemmas.InfinityCat.KanExtension.LeftExists
import Canon.Lemmas.InfinityCat.OperadMapOfRho
import Canon.Lemmas.InfinityCat.Proofs.JointlyCofinal.ColimitCone
import Canon.Lemmas.InfinityCat.Proofs.JointlyCofinal.MemberCone
import Canon.Lemmas.InfinityCat.Proofs.JointlyCofinal.Points
import Canon.Lemmas.InfinityCat.UnitalLifts.Basic
import Canon.Lemmas.PointedMorita.BasicCells
import Canon.Lemmas.PointedMorita.FamilyAlgebra
import Canon.Lemmas.PointedMorita.Proofs.MembersCofinal

/-!
# Extension from aligned families to all tuples of basic boxes

Let `q` be symmetric monoidal and `M` an algebra on families of basic cells.  Read on aligned
families of basic boxes it has a left Kan extension to all tuples of basic boxes, relative to the
tuples of opens.  This extension is an algebra, and every algebra that agrees with `M` on the
aligned families is equivalent to it.

## Main results

* `FactorizationHomology.BoxTuple.exists_extension`: the left Kan extension.
* `FactorizationHomology.BoxTuple.exists_isOperadMap_of_aligned`: it is an algebra.
* `FactorizationHomology.BoxTuple.isColimitOver_of_aligned`: algebras that agree with `M` on the
  aligned families are left Kan extensions.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace FactorizationHomology.BoxTuple

variable {n : ℕ} {K : Fin n → SimplexCategory} {s : ∀ d, Fin (K d).len → ℝ} {Q : Type u}
  [Category.{0} Q] (e : Q ⥤ BoxTuple n)

/-- The map of pointed finite sets of the arrow to a box. -/
theorem edge_eq_rho {b c : Q} {r : b ⟶ c} {j : Fin (e.obj b).card}
    {h : (indexOf.{u} e).obj c = FinPtd.of 1}
    (hr : (indexOf.{u} e).map r ≫ eqToHom h = FinPtd.rho.{u} (e.obj b).card j) :
    (nerveMap (indexOf.{u} e)).app (op ⦋1⦌) (ComposableArrows.mk₁ r) = (NFin.rho _ j).edge := by
  rw [InfinityCat.nerveMap_app_mk₁]
  refine ComposableArrows.ext₁ rfl h (Eq.trans ?_ (Category.id_comp _).symm)
  exact ((congrArg (· ≫ eqToHom h.symm) hr.symm).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id _)))).symm

/-- Arrows of aligned families with a section over inert maps go to coCartesian edges. -/
theorem isCoCartesianEdge_of_aligned (hb : ∀ b, IsBasic s (e.obj b)) {V : SSet.{u}}
    {q : V ⟶ NFin.{u}} (hq : IsSymmetricMonoidal q)
    {M : nerve (CellFamily.IsBasic.{u} (K := K)).FullSubcategory ⟶ V}
    (hM : CellFamily.IsAlgebra q M) {F : nerve Q ⟶ V}
    (hF : nerveMap (IsAligned.inverseImage e).ι ≫ F = nerveMap (alignedCells e hb) ≫ M) {b c : Q}
    (hbY : IsAligned (e.obj b)) (hcY : IsAligned (e.obj c)) {r : b ⟶ c} {i : c ⟶ b}
    (h : i ≫ r = 𝟙 c) (hr : FinPtd.IsInert ((indexOf.{u} e).map r)) :
    IsCoCartesianEdge q (F.app (op ⦋1⦌) (ComposableArrows.mk₁ r)) := by
  let r' : (⟨b, hbY⟩ : (IsAligned.inverseImage e).FullSubcategory) ⟶ ⟨c, hcY⟩ := ⟨r⟩
  let i' : (⟨c, hcY⟩ : (IsAligned.inverseImage e).FullSubcategory) ⟶ ⟨b, hbY⟩ := ⟨i⟩
  have hi (k : Fin (e.obj c).card) : ∃ a, (e.map i).1 k = some a ∧ (e.map r).1 a = some k :=
    Option.bind_eq_some_iff.1 (congrFun (congrArg Subtype.val
      ((e.map_comp i r).symm.trans ((congrArg e.map h).trans (e.map_id c)))) k)
  have key := hM.isCoCartesianEdge hq (fun p hp m j => hp.restrict j)
    (f := (alignedCells e hb).map r') (s := (alignedCells e hb).map i')
    ⟨fun k => Option.isSome_iff_exists.2 ((hi k).imp fun _ => And.left), fun a k => ?_⟩
  · have e₁ := congrArg (fun φ => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ r')) hF
    refine Eq.mp (congrArg (IsCoCartesianEdge q) (Eq.trans ?_ (e₁.symm.trans ?_))) key
    · exact congrArg (M.app _) (InfinityCat.nerveMap_app_mk₁ _ _).symm
    · exact congrArg (F.app _) (InfinityCat.nerveMap_app_mk₁ _ _)
  · obtain ⟨a', ha', hk⟩ := hi k
    exact ⟨fun ha => ha'.trans (congrArg some ((hr k).unique hk ha)),
      fun ha => Option.some_injective _ (ha'.symm.trans ha) ▸ hk⟩

variable [e.Full] [e.Faithful] (hb : ∀ b, IsBasic s (e.obj b))
  (he : ∀ T, IsBasic s T → ∃ b, e.obj b = T)

include hb he in
/-- The aligned families over a tuple are jointly cofinal in disjoint members. -/
theorem isCofinal_member (b : Q) {ι : Type} [Finite ι] (j : ι → Fin (e.obj b).card)
    (hj : Pairwise fun i i' => Disjoint ((e.obj b).box (j i)).set ((e.obj b).box (j i')).set) :
    InfinityCat.IsCofinal
      (nerveMap (Functor.pi' fun i => toAlignedOver e b ⋙ member.{u} s (j i))) :=
  have := essSurj_toAlignedOver e (hb b) he
  have : (toAlignedOver e b).IsEquivalence := { }
  isCofinal_nerveMap_member (toAlignedOver e b) (fun i => hb b (j i)) hj

include hb he in
/-- The aligned families over a tuple are cofinal in every member. -/
theorem isCofinal_member_single (b : Q) (j : Fin (e.obj b).card) :
    InfinityCat.IsCofinal (nerveMap (toAlignedOver e b ⋙ member.{u} s j)) :=
  (isCofinal_member e hb he b (fun _ : Unit => j) fun _ _ h => absurd rfl h).comp_iso
    ⟨nerveMap (Pi.eval _ ()), nerveMap (Functor.pi' fun _ => 𝟭 _), rfl, rfl⟩

variable {V X : SSet.{u}} {q : V ⟶ NFin.{u}} [hq : IsSymmetricMonoidal q]
  {M : nerve (CellFamily.IsBasic.{u} (K := K)).FullSubcategory ⟶ V} (hM : CellFamily.IsAlgebra q M)
  {top : X ⟶ V} {p : X ⟶ nerve (OpenFam (ULift.{u} (Fin n → ℝ)))}
  (sq : IsPullback top p q (OpenFam.proj _))

include he hM sq in
/-- The maps from aligned families that forget no box have a colimit cone. -/
theorem exists_isColimitOver_total (b : Q)
    {D : nerve (IsAligned.inverseImage e).FullSubcategory ⟶ X}
    (hDt : D ≫ top = nerveMap (alignedCells e hb) ≫ M)
    (hDp : D ≫ p = nerveMap ((IsAligned.inverseImage e).ι ⋙ e ⋙ toOpenFam n)) :
    ∃ F : nerve (Join (totalBelow e b).FullSubcategory (Fin 1)) ⟶ X,
      nerveMap (Join.inclLeft _ (Fin 1)) ≫ F =
          nerveMap ((totalBelow e b).ι ⋙ CostructuredArrow.proj _ _) ≫ D ∧
        F ≫ p = nerveMap (Reflective.inclFull (totalBelow e b) 0 ⋙
          KanExtension.cone _ (ComposableArrows.mk₀ b) ⋙ e ⋙ toOpenFam n) ∧
        NerveCone.IsColimitOver p F := by
  refine exists_isColimitOver_of_jointlyCofinal (g := OpenFam.index _) sq
    (Reflective.inclFull (totalBelow e b) 0 ⋙ KanExtension.cone _ (ComposableArrows.mk₀ b) ⋙
      e ⋙ toOpenFam n)
    ?_ (P := fun j => Over (memberCell.{u} s (T := e.obj b) j)) (t := fun j => Over.mk (𝟙 _))
    (fun j => Over.mkIdTerminal) (fun j => toAlignedOver e b ⋙ member s j)
    (v := fun j => overToBasic (hb b j) ⋙ ObjectProperty.ι _ ⋙ CellFamily.index K)
    (θ := fun j => nerveMap (overToBasic (hb b j)) ≫ M) (fun j => ?_)
    (fun j => { app := fun x => (CellFamily.index K).map x.hom.1, naturality := fun _ _ f => ?_ })
    (fun j => Functor.whiskerRight (toMember e hb b j) (ObjectProperty.ι _ ⋙ CellFamily.index K))
    (fun j k => ?_)
    (e := fun j => nerveHomotopy (toMember e hb b j) ≫ M)
    (fun j => ?_) (fun j => ?_) (fun j => ?_) (fun j k => ?_) (fun j => ?_) (fun {c} φ i => ?_)
  · rw [Category.assoc, hDp]
    rfl
  · rw [Category.assoc, hM.comp_eq]
    rfl
  · exact ((CellFamily.index K).map_comp _ _).symm.trans
      ((congrArg (fun h => (CellFamily.index K).map h.1) (Over.w f)).trans
        (Category.comp_id _).symm)
  · exact (congrArg (fun f => (indexOf.{u} e).map f ≫ FinPtd.rho _ j)
      (Category.comp_id k.obj.hom)).trans (index_map_rho ((toAlignedOver e b).obj k) j)
  · rw [Category.assoc, hM.comp_eq]
    exact nerveHomotopy_whiskerRight _ _
  · rw [ι₀_nerveHomotopy_assoc, Category.assoc, hDt]
    rfl
  · rw [ι₁_nerveHomotopy_assoc]
    rfl
  · obtain ⟨k, rfl⟩ := nerveEquiv.symm.surjective k
    rw [← Category.assoc, SSet.yonedaEquiv_comp, component_nerveHomotopy]
    exact hM.isCoCartesianEdge_proj ((alignedCells e hb).obj k.obj.left)
      (memberEmb ((toAlignedOver e b).obj k) j) _
  · exact isCofinal_member_single e hb he b j
  · refine isCofinal_member e hb he b (fun j : {j // (OpenFam.index _).map φ j = some i} => j.1)
      fun j j' h => ?_
    have hd := φ.2.2 _ _ i j.2 j'.2 fun h' => h (Subtype.ext h')
    exact Set.disjoint_left.2 fun x hx hx' => (Set.disjoint_left.1 hd) (a := ULift.up x) hx hx'

include he hM sq in
/-- A left Kan extension sends the arrows from a tuple to its boxes to coCartesian edges. -/
theorem isCoCartesianEdge_toBox {F : nerve Q ⟶ X}
    (hFM : nerveMap (IsAligned.inverseImage e).ι ≫ F ≫ top = nerveMap (alignedCells e hb) ≫ M)
    {b : Q} (hF : NerveCone.IsColimitOver p
      (nerveMap (KanExtension.cone (IsAligned.inverseImage e) (ComposableArrows.mk₀ b)) ≫ F))
    (j : Fin (e.obj b).card) {c : Q} (r : b ⟶ c) (hc : e.obj c = (single ((e.obj b).box j)).obj)
    (hr : ∀ h : (indexOf.{u} e).obj c = FinPtd.of 1,
      (indexOf.{u} e).map r ≫ eqToHom h = FinPtd.rho.{u} (e.obj b).card j) :
    IsCoCartesianEdge q ((F ≫ top).app (op ⦋1⦌) (ComposableArrows.mk₁ r)) := by
  have hp : IsCoCartesianFibration p := hq.isCoCartesianFibration.of_isPullback sq
  have := hp.1
  have hcY : IsAligned (e.obj c) := hc ▸ (single _).property
  let Γ := Reflective.inclFull (totalBelow e b) 0 ⋙
    KanExtension.cone (IsAligned.inverseImage e) (ComposableArrows.mk₀ b)
  -- the cone over the aligned families with apex `c`
  let α : (totalBelow e b).ι ⋙ CostructuredArrow.proj _ _ ⟶
      (Functor.const _).obj (⟨c, hcY⟩ : (IsAligned.inverseImage e).FullSubcategory) :=
    { app := fun k => ObjectProperty.homMk (k.obj.hom ≫ r)
      naturality := fun k k' f => ObjectProperty.hom_ext _ ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ r) (CostructuredArrow.w f.hom)).trans (Category.comp_id _).symm)) }
  have hΓ : NerveCone.coneOfCocone (NerveCone.coconeOfJoin Γ ≫ (Functor.const _).map r) =
      NerveCone.coneOfCocone α ⋙ ObjectProperty.ι _ :=
    CategoryTheory.Functor.hext (fun a => by cases a <;> rfl) fun _ _ g => by
      cases g using Join.homInduction with
      | edge k _ => exact heq_of_eq (congrArg (· ≫ r) (Category.comp_id k.obj.hom))
      | _ => rfl
  refine (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq.isCoCartesianFibration sq _).2
    (NerveCone.isCoCartesianEdge_of_isColimitOver hp Γ r F (Reflective.isColimitOver_restrict
      (hasReflections_totalBelow e hb he) hF) (.of_isPullback sq ?_))
  have hcone : (nerveMap (NerveCone.coneOfCocone (NerveCone.coconeOfJoin Γ ≫
      (Functor.const _).map r)) ≫ F) ≫ top =
        nerveMap (NerveCone.coneOfCocone α ⋙ alignedCells e hb) ≫ M := by
    rw [hΓ, Category.assoc]
    exact congrArg (nerveMap (NerveCone.coneOfCocone α) ≫ ·) hFM
  rw [hcone]
  have hcell : (alignedCells e hb).obj ⟨c, hcY⟩ = (overToBasic (hb b j)).obj (Over.mk (𝟙 _)) :=
    ObjectProperty.FullSubcategory.ext
      (congrArg (toCellFamily s).obj (ObjectProperty.FullSubcategory.ext hc))
  let f : (NerveCone.coneOfCocone α ⋙ alignedCells e hb).obj (.right 0) ⟶
    (overToBasic (hb b j)).obj (Over.mk (𝟙 _)) := eqToHom hcell
  have : IsIso f := inferInstanceAs (IsIso (eqToHom hcell))
  let I : (CellFamily.IsBasic.{u} (K := K)).FullSubcategory ⥤ FinPtd.{u} :=
    ObjectProperty.ι _ ⋙ CellFamily.index K
  refine NerveCone.isColimitOver_of_cofinal hq.isCoCartesianFibration
    (NerveCone.coneOfCocone α ⋙ alignedCells e hb) (Ψ := toAlignedOver e b ⋙ member.{u} s j)
    (isCofinal_member_single e hb he b j) Over.mkIdTerminal (G := overToBasic (hb b j))
    (toMember e hb b j) f (fun k => I.map_injective ?_) M fun k => hM.isCoCartesianEdge_proj
      ((alignedCells e hb).obj k.obj.left) (memberEmb ((toAlignedOver e b).obj k) j) _
  have h₂ : I.map f = eqToHom (congrArg I.obj hcell) := eqToHom_map _ _
  have h₃ := Over.w (Over.mkIdTerminal.from ((member.{u} s j).obj ((toAlignedOver e b).obj k)))
  rw [I.map_comp, h₂]
  refine Eq.trans ?_ (I.map_comp _ _).symm
  refine ((congrArg (· ≫ eqToHom _) ((indexOf.{u} e).map_comp k.obj.hom r)).trans
    (Category.assoc _ _ _)).trans ((congrArg (_ ≫ ·) (hr _)).trans
      ((index_map_rho (s := s) ((toAlignedOver e b).obj k) j).trans (congrArg (_ ≫ ·) ?_)))
  exact congrArg (fun g => (CellFamily.index K).map g.1) (h₃.symm.trans (Category.comp_id _))

include he hM sq in
/-- **The left Kan extension from aligned families to all tuples of basic boxes.** -/
theorem exists_extension :
    ∃ F : nerve Q ⟶ X, F ≫ p = nerveMap (e ⋙ toOpenFam n) ∧
      nerveMap (IsAligned.inverseImage e).ι ≫ F ≫ top = nerveMap (alignedCells e hb) ≫ M ∧
      ∀ b, ¬ IsAligned.inverseImage e b → NerveCone.IsColimitOver p
        (nerveMap (KanExtension.cone (IsAligned.inverseImage e) (ComposableArrows.mk₀ b)) ≫ F) := by
  have := (hq.isCoCartesianFibration.of_isPullback sq).1
  let D := sq.lift (nerveMap (alignedCells e hb) ≫ M)
    (nerveMap ((IsAligned.inverseImage e).ι ⋙ e ⋙ toOpenFam n))
    (by rw [Category.assoc, hM.comp_eq]; rfl)
  have hDt : D ≫ top = _ := sq.lift_fst _ _ _
  have hDp : D ≫ p = _ := sq.lift_snd _ _ _
  obtain ⟨F, hF, hFp, hFc⟩ := KanExtension.exists_leftKanExtension
    (v := nerveMap (e ⋙ toOpenFam n)) hDp fun b _ => by
      obtain ⟨F₁, h, hp, hc⟩ := exists_isColimitOver_total e hb he hM sq b hDt hDp
      obtain ⟨F, -, hF, hFp, hFc⟩ := Reflective.exists_isColimitOver_extension
        (hasReflections_totalBelow e hb he) F₁ (nerveMap (CostructuredArrow.proj _ b) ≫ D)
        (nerveMap (KanExtension.cone _ (ComposableArrows.mk₀ b) ⋙ e ⋙ toOpenFam n)) hp
        (by rw [Category.assoc, hDp]; rfl) h.symm hc
      exact ⟨F, hF, hFp, hFc⟩
  exact ⟨F, hFp, by rw [← hDt, ← hF, Category.assoc], hFc⟩

include he hM in
/-- **Algebras extend from aligned families to all tuples of basic boxes.** -/
theorem exists_isOperadMap_of_aligned :
    ∃ F : nerve Q ⟶ V, IsOperadMap (nerveMap (indexOf.{u} e)) q F ∧
      nerveMap (IsAligned.inverseImage e).ι ≫ F = nerveMap (alignedCells e hb) ≫ M := by
  have sq := IsPullback.of_hasPullback q (OpenFam.proj (ULift.{u} (Fin n → ℝ)))
  obtain ⟨F, hFp, hFM, hF⟩ := exists_extension e hb he hM sq
  refine ⟨F ≫ _, hq.isOperadMap_of_rho ?_ fun b j => ?_, hFM⟩
  · rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, hFp]
    rfl
  obtain ⟨c, r, i, hir, hc, h, hr⟩ := exists_toBox e he (hb b) j
  refine ⟨c, r, edge_eq_rho e hr, isCoCartesianEdge_of_comp_eq_id (indexOf.{u} e) hir, ?_⟩
  by_cases hbY : IsAligned.inverseImage e b
  · exact isCoCartesianEdge_of_aligned e hb hq hM hFM hbY (hc ▸ (single _).property) hir
      ((congrArg NFin.IsInertEdge (edge_eq_rho e hr)).mpr (NFin.isInertEdge_rho _ j))
  · exact isCoCartesianEdge_toBox e hb he hM sq hFM (hF b hbY) j r hc fun _ => hr

include he hM sq in
/-- The left Kan extension is equivalent to every algebra that agrees with it on the aligned
families. -/
theorem areNaturallyEquivalentOver_of_extension {G : nerve Q ⟶ X}
    (hGp : G ≫ p = nerveMap (e ⋙ toOpenFam n))
    (hGM : nerveMap (IsAligned.inverseImage e).ι ≫ G ≫ top = nerveMap (alignedCells e hb) ≫ M)
    (hG : ∀ b, ¬ IsAligned.inverseImage e b → NerveCone.IsColimitOver p
      (nerveMap (KanExtension.cone (IsAligned.inverseImage e) (ComposableArrows.mk₀ b)) ≫ G))
    {F : nerve Q ⟶ V} (hF : IsOperadMap (nerveMap (indexOf.{u} e)) q F)
    (h : AreNaturallyEquivalentOver q (nerveMap (IsAligned.inverseImage e).ι ≫ F)
      (nerveMap (alignedCells e hb) ≫ M)) : AreNaturallyEquivalentOver q (G ≫ top) F := by
  let F₀ : nerve Q ⟶ X := sq.lift F (nerveMap (e ⋙ toOpenFam n)) hF.1
  have hF₀ : F₀ ≫ top = F := sq.lift_fst _ _ _
  have hq₀ {d} (x : (nerve Q).obj d) : q.app d ((F₀ ≫ top).app d x) =
      (nerveMap (indexOf.{u} e)).app d x := hF₀ ▸ congrArg (fun φ => φ.app d x) hF.1
  rw [← hF₀]
  refine KanExtension.areNaturallyEquivalentOver_of_points (g := OpenFam.index _) hq sq
    ((sq.lift_snd _ _ _).trans hGp.symm) hG (fun b hbY => ⟨(e.obj b).card, ?_, fun j => ?_⟩) ?_
  · exact (hq₀ _).trans (ComposableArrows.ext₀ rfl)
  · obtain ⟨c, r, i, hir, hc, h, hr⟩ := exists_toBox e he (hb b) j
    refine ⟨c, r, (hc ▸ (single _).property : IsAligned (e.obj c)),
      (hq₀ _).trans (edge_eq_rho e hr),
      isCoCartesianEdge_toBox e hb he hM sq hGM (hG b hbY) j r hc fun _ => hr, ?_⟩
    rw [hF₀]
    exact (hF.2 _ ⟨(congrArg NFin.IsInertEdge (edge_eq_rho e hr)).mpr (NFin.isInertEdge_rho _ j),
      isCoCartesianEdge_of_comp_eq_id (indexOf.{u} e) hir⟩).2
  · rw [hGM, hF₀]
    exact CatTransfer.areNaturallyEquivalentOver_symm hq.isCoCartesianFibration h

include he hM sq in
/-- **Algebras on tuples of basic boxes are left Kan extensions from the aligned families**,
relative to the tuples of opens, if their restrictions to these depend on the cells only. -/
theorem isColimitOver_of_aligned {E : nerve Q ⟶ X} (hEp : E ≫ p = nerveMap (e ⋙ toOpenFam n))
    (hE : IsOperadMap (nerveMap (indexOf.{u} e)) q (E ≫ top))
    (h : AreNaturallyEquivalentOver q (nerveMap (IsAligned.inverseImage e).ι ≫ E ≫ top)
      (nerveMap (alignedCells e hb) ≫ M)) {b : Q} (hbY : ¬ IsAligned.inverseImage e b) :
    NerveCone.IsColimitOver p
      (nerveMap (KanExtension.cone (IsAligned.inverseImage e) (ComposableArrows.mk₀ b)) ≫ E) := by
  obtain ⟨G, hGp, hGM, hG⟩ := exists_extension e hb he hM sq
  have hp := (hq.isCoCartesianFibration.of_isPullback sq).1
  have : Quasicategory X := quasicategory_of_innerFibration p
  have hGE : AreNaturallyEquivalentOver p G E := .of_isPullback sq (hGp.trans hEp.symm)
    (areNaturallyEquivalentOver_of_extension e hb he hM sq hGp hGM hG hE h)
  obtain ⟨Φ, h₀, h₁, -, hΦ⟩ := areNaturallyEquivalentOver_iff.1 hGE
  rw [← h₁]
  exact NerveCone.IsColimitOver.comp_transformation Φ (fun k =>
    isCoCartesianEdge_of_isInvertibleEdge hp _ ((isInvertibleEdge_iff_edge _).1 (hΦ k)))
      (h₀ ▸ hG b hbY)

end FactorizationHomology.BoxTuple
