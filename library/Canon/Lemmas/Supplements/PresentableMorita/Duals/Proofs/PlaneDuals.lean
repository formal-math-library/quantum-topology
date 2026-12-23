import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.DeletionPaths
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.ReversedHomotopy
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Transfer.CompositeZigzags
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.NamedZigzags

/-!
# Duals of algebras with their cap and cup

The four strands of a 4-simplex of the plane of duals present an adjunction between an algebra and
its reversal whose unit is the cup and whose counit is the cap.

## Main results

* `HigherCat.Bridge.exists_unitCounitCellOf_strandSimplex`
* `HigherCat.Bridge.π₀_edgeOf_strandSimplex_false`, `π₀_edgeOf_strandSimplex_true`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

open DualsShapes
open Canon.Planar (Curve)

variable {S : Canon.SymmetricMonoidalQuasicategory.{u}} {n : ℕ} (hn : 1 ≤ n)
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn n)) (f : ZeroAlgebra S n)

/-- The cells that are that of a cup beside a straight strand after an invertible cell. -/
def IsCupCell (o : Bool) (x y : Option (Fin 1)) {e e' : levelPoint (moritaPlane S n) 1}
    (u : (isPinned_moritaPlane S hn hgood).Cell e e') : Prop :=
  ∃ (s : levelPoint (moritaPlane S n) 1) (a : (isPinned_moritaPlane S hn hgood).Cell e s)
    (hs : edgeSource ((moritaPlane S n) _⦋1⦌)
      (planeEdge hn hgood f (cupSide o x y none) (isValid_cupSide o x y none)) = s)
    (ht : edgeTarget ((moritaPlane S n) _⦋1⦌)
      (planeEdge hn hgood f (cupSide o x y none) (isValid_cupSide o x y none)) = e'),
    IsIso a ∧ u = a ≫ planeHom hn hgood (isValid_cupSide o x y none) hs ht

/-- The cells that are that of a cap beside a straight strand before an invertible cell. -/
def IsCapCell (o : Bool) (x y : Option (Fin 1)) {e e' : levelPoint (moritaPlane S n) 1}
    (u : (isPinned_moritaPlane S hn hgood).Cell e e') : Prop :=
  ∃ (t : levelPoint (moritaPlane S n) 1) (a : (isPinned_moritaPlane S hn hgood).Cell t e')
    (hs : edgeSource ((moritaPlane S n) _⦋1⦌)
      (planeEdge hn hgood f (capSide o x y none) (isValid_capSide o x y none)) = e)
    (ht : edgeTarget ((moritaPlane S n) _⦋1⦌)
      (planeEdge hn hgood f (capSide o x y none) (isValid_capSide o x y none)) = t),
    IsIso a ∧ u = planeHom hn hgood (isValid_capSide o x y none) hs ht ≫ a

variable {f}

/-- **A snake beside a straight strand**: the horizontal composites of the halves compose to an
invertible cell. -/
theorem isIso_hcomp_of_isCupCell {o : Bool} {x y : Option (Fin 2)} {x₂ y₂ x₀ y₀ : Option (Fin 1)}
    (hx₂ : x.bind (Canon.SegalGamma.ofSimplexHom (SimplexCategory.δ (2 : Fin 3))).toFun = x₂)
    (hy₂ : y.bind (Canon.SegalGamma.ofSimplexHom (SimplexCategory.δ (2 : Fin 3))).toFun = y₂)
    (hx₀ : x.bind (Canon.SegalGamma.ofSimplexHom (SimplexCategory.δ (0 : Fin 3))).toFun = x₀)
    (hy₀ : y.bind (Canon.SegalGamma.ofSimplexHom (SimplexCategory.δ (0 : Fin 3))).toFun = y₀)
    (hx₁ : x.bind (Canon.SegalGamma.ofSimplexHom (SimplexCategory.δ (1 : Fin 3))).toFun = some 0)
    (hy₁ : y.bind (Canon.SegalGamma.ofSimplexHom (SimplexCategory.δ (1 : Fin 3))).toFun = some 0)
    {N : ℕ} {ω : levelPoint (moritaPlane S n) N} {i j k i' j' k' l p q r : Fin (N + 1)}
    (hij : i ≤ j) (hjk : j ≤ k) (hij' : i' ≤ j') (hjk' : j' ≤ k') (hil : i' ≤ l) (hlk : l ≤ k')
    (hpq : p ≤ q) (hqr : q ≤ r)
    (ht : triangleOf _ ω i' j' k' = planePoint hn hgood f (strandsOf (cupTags o x y none))
      (isValid_strandsOf _))
    (hs : triangleOf _ ω i' l k' = planePoint hn hgood f (strandsOf (capTags o x y none))
      (isValid_strandsOf _))
    {u : (isPinned_moritaPlane S hn hgood).Cell (edgeOf _ ω i j) (edgeOf _ ω i' j')}
    {v : (isPinned_moritaPlane S hn hgood).Cell (edgeOf _ ω j k) (edgeOf _ ω j' k')}
    {u' : (isPinned_moritaPlane S hn hgood).Cell (edgeOf _ ω i' l) (edgeOf _ ω p q)}
    {v' : (isPinned_moritaPlane S hn hgood).Cell (edgeOf _ ω l k') (edgeOf _ ω q r)}
    (hu : IsCupCell hn hgood f o x₂ y₂ u) (hv : IsCupCell hn hgood f o x₀ y₀ v)
    (hu' : IsCapCell hn hgood f o x₂ y₂ u') (hv' : IsCapCell hn hgood f o x₀ y₀ v') :
    IsIso ((isPinned_moritaPlane S hn hgood).hcomp hij hjk hij' hjk' u v ≫
      (isPinned_moritaPlane S hn hgood).hcomp hil hlk hpq hqr u' v') := by
  obtain ⟨s₂, a, hs₂, ht₂, ha, rfl⟩ := hu
  obtain ⟨s₀, b, hs₀, ht₀, hb, rfl⟩ := hv
  obtain ⟨t₂, a', hs₂', ht₂', ha', rfl⟩ := hu'
  obtain ⟨t₀, b', hs₀', ht₀', hb', rfl⟩ := hv'
  have hC := isValid_cupSide o x y none
  have hA := isValid_capSide o x y none
  have hT : edgeTarget _ (planeEdge hn hgood f (cupSide o x y none) hC) = triangleOf _ ω i' j' k' :=
    (planeEdge_end hn hgood hC _ _ (cupTarget o x y none)).trans ht.symm
  have hB : edgeSource _ (planeEdge hn hgood f (capSide o x y none) hA) = triangleOf _ ω i' l k' :=
    (planeEdge_end hn hgood hA _ _ (capSource o x y none)).trans hs.symm
  have R₂ := cupPush (o := o) hx₂ hy₂ (z := none) rfl
  have R₀ := cupPush (o := o) hx₀ hy₀ (z := none) rfl
  have R₁ := cupPush (o := o) hx₁ hy₁ (z := none) rfl
  have R₂' := capPush (o := o) hx₂ hy₂ (z := none) rfl
  have R₀' := capPush (o := o) hx₀ hy₀ (z := none) rfl
  have R₁' := capPush (o := o) hx₁ hy₁ (z := none) rfl
  have key := (isPinned_moritaPlane S hn hgood).isIso_hcomp_comp_hcomp hij hjk hij' hjk' hil hlk
    hpq hqr ((levelMap_source_planeEdge hn hgood hC (isValid_cupSide _ _ _ _) _ R₂).trans hs₂)
    ((levelMap_source_planeEdge hn hgood hC (isValid_cupSide _ _ _ _) _ R₀).trans hs₀)
    (levelMap_source_planeEdge hn hgood hC (isValid_cupSide _ _ _ _) _ R₁)
    ((levelMap_target_planeEdge hn hgood hA (isValid_capSide _ _ _ _) _ R₂').trans ht₂')
    ((levelMap_target_planeEdge hn hgood hA (isValid_capSide _ _ _ _) _ R₀').trans ht₀')
    (levelMap_target_planeEdge hn hgood hA (isValid_capSide _ _ _ _) _ R₁')
    (planeHom hn hgood hC rfl hT) (planeHom hn hgood hA hB rfl) ?_ a b a' b'
  · rwa [face_planeHom hn hgood _ _ R₂ _ _ hs₂ ht₂, face_planeHom hn hgood _ _ R₀ _ _ hs₀ ht₀,
      face_planeHom hn hgood _ _ R₂' _ _ hs₂' ht₂', face_planeHom hn hgood _ _ R₀' _ _ hs₀' ht₀']
      at key
  · rw [face_planeHom hn hgood _ _ R₁ _ _ rfl
        ((levelMap_target_planeEdge hn hgood hC _ _ R₁).symm.trans
          ((congrArg _ hT).trans (IsPinned.levelMap_δ_one ω hij' hjk'))),
      face_planeHom hn hgood _ _ R₁' _ _
        ((levelMap_source_planeEdge hn hgood hA _ _ R₁').symm.trans
          ((congrArg _ hB).trans (IsPinned.levelMap_δ_one ω hil hlk))) rfl]
    exact isIso_planeHom_zigzag hn hgood (hasCompositeZigzags hn f) o

/-- The identity of an edge above a cup without tag comes from that cup. -/
theorem isCupCell_id {o : Bool} {e : levelPoint (moritaPlane S n) 1}
    (h : e = planePoint hn hgood f (strandsOf (cupTags o (some 0) none none))
      (isValid_strandsOf _)) :
    IsCupCell hn hgood f o (some 0) none (𝟙 (⟨e⟩ :
      HoPoint ((isPinned_moritaPlane S hn hgood).segal 1))) := by
  let α : (isPinned_moritaPlane S hn hgood).Cell _ e :=
    planeHom hn hgood (isValid_cupSide o (some (0 : Fin 1)) none none) rfl
      ((planeEdge_end hn hgood _ _ _ (cupTarget o _ _ _)).trans h.symm)
  have : IsIso α := isIso_planeHom_of_deletes hn hgood (isValid_straightSide o _ _)
    (cupDeletes o _ _) (isValid_outer o _ _) (straightSideDegenerate o _ _)
  exact ⟨_, inv α, rfl, _, inferInstance, (IsIso.inv_hom_id α).symm⟩

/-- The identity of an edge below a cap without tag comes from that cap. -/
theorem isCapCell_id {o : Bool} {e : levelPoint (moritaPlane S n) 1}
    (h : e = planePoint hn hgood f (strandsOf (capTags o none (some 0) none))
      (isValid_strandsOf _)) :
    IsCapCell hn hgood f o none (some 0) (𝟙 (⟨e⟩ :
      HoPoint ((isPinned_moritaPlane S hn hgood).segal 1))) := by
  let β : (isPinned_moritaPlane S hn hgood).Cell e _ :=
    planeHom hn hgood (isValid_capSide o none (some (0 : Fin 1)) none)
      ((planeEdge_end hn hgood _ _ _ (capSource o _ _ _)).trans h.symm) rfl
  have : IsIso β := isIso_planeHom_of_deletes hn hgood (isValid_straightSide o _ _)
    (capDeletes o _ _) (isValid_outer o _ _) (straightSideDegenerate o _ _)
  exact ⟨_, inv β, _, rfl, inferInstance, (IsIso.hom_inv_id β).symm⟩

/-- A cup between strands tagged by the base point deletes to the cup. -/
def cupDeletesSides {a : ℕ} (y : Option (Fin a)) :
    Curve.Deletes (Curve.cup (tag y)) (cupSide true none y none) := by
  refine deletesMk (![2, 3] : Fin 2 → Fin 6) (show StrictMono (![2, 3] : Fin 2 → Fin 6) by decide)
    (fun t => by fin_cases t <;> rfl) fun s h => ?_
  fin_cases s
  exacts [rfl, rfl, (h (0 : Fin 2) rfl).elim, (h (1 : Fin 2) rfl).elim, rfl, rfl]

/-- A cap beside strands tagged by the base point deletes to the cap. -/
def capDeletesSides (o : Bool) {a : ℕ} (x : Option (Fin a)) :
    Curve.Deletes (Curve.cap (tag x)) (capSide o x none none) := by
  cases o
  · refine deletesMk (![4, 5] : Fin 2 → Fin 6)
      (show StrictMono (![4, 5] : Fin 2 → Fin 6) by decide) (fun t => by fin_cases t <;> rfl)
      fun (s : Fin 6) h => ?_
    fin_cases s
    exacts [rfl, rfl, rfl, rfl, (h (0 : Fin 2) rfl).elim, (h (1 : Fin 2) rfl).elim]
  · refine deletesMk (![0, 1] : Fin 2 → Fin 6)
      (show StrictMono (![0, 1] : Fin 2 → Fin 6) by decide) (fun t => by fin_cases t <;> rfl)
      fun (s : Fin 6) h => ?_
    fin_cases s
    exacts [(h (0 : Fin 2) rfl).elim, (h (1 : Fin 2) rfl).elim, rfl, rfl, rfl, rfl]

variable (f) in
/-- Points of curves tagged by the base point lie in one component. -/
theorem π₀_planePoint_of_empty {a : ℕ} {C D : PlaneCurve a ⦋0⦌} (hC : C.IsValid) (hD : D.IsValid)
    (hc : ∀ t, (C.visit t).tag.toFun 0 = none) (hd : ∀ t, (D.visit t).tag.toFun 0 = none) :
    SSet.π₀.mk (planePoint hn hgood f C hC) = SSet.π₀.mk (planePoint hn hgood f D hD) :=
  (π₀_planePoint_of_deletes hn hgood hC (Curve.isValid_empty _) (emptyDeletes C hc)).trans
    (π₀_planePoint_of_deletes hn hgood hD (Curve.isValid_empty _) (emptyDeletes D hd)).symm

variable (f) in
/-- **The cup and the cap present the adjunction** of the four strands. -/
theorem exists_unitCounitCellOf_strandSimplex (o : Bool) :
    ∃ η ε, UnitCounitCellOf (moritaPlane S n) (strandSimplex hn hgood f o) η ε ∧
      η.edgeClass = SSet.π₀.mk (planeEdge hn hgood f (Curve.cup (tag (some 0)))
        (Curve.isValid_cup _)) ∧
      ε.edgeClass = SSet.π₀.mk (planeEdge hn hgood f (Curve.cap (tag (some 0)))
        (Curve.isValid_cap _)) := by
  let hW := isPinned_moritaPlane S hn hgood
  let ω := strandSimplex hn hgood f o
  have face : ∀ {a : ℕ} (θ : ⦋a⦌ ⟶ ⦋4⦌) {π : Fin 4 → Option (Fin a)},
      (fun t : Fin 4 => (some (bif o then t else t.rev) : Option (Fin 4)).bind
        (Canon.SegalGamma.ofSimplexHom θ).toFun) = π →
      levelMap θ ω = planePoint hn hgood f (strandsOf π) (isValid_strandsOf π) :=
    fun θ _ h => levelMap_strandSimplex hn hgood θ _ h
  -- the unit
  have hmid := isValid_cupSide true (none : Option (Fin 1)) (some 0) none
  have h₁₃ : edgeTarget _ (planeEdge hn hgood f _ hmid) = edgeOf _ ω 1 3 :=
    (planeEdge_end hn hgood hmid _ _ (cupTarget _ _ _ _)).trans
      (face _ (by cases o <;> decide)).symm
  obtain ⟨K, hK, hK', -⟩ := HoPoint.exists_isIso_edgeClass (hZ := hW.segal 1)
    (p := ⟨edgeOf _ ω 1 1⟩) (q := ⟨edgeSource _ (planeEdge hn hgood f _ hmid)⟩)
    ((congrArg SSet.π₀.mk (face _ (π := fun _ => none) (by cases o <;> decide))).trans
      ((π₀_planePoint_of_empty hn hgood f _ (isValid_outer true none none) (fun _ => rfl)
        fun t => by fin_cases t <;> rfl).trans (congrArg SSet.π₀.mk
          (planeEdge_end hn hgood hmid _ _ (cupSource true none (some 0) none))).symm))
  let η : hW.Cell (edgeOf _ ω 1 1) (edgeOf _ ω 1 3) := K ≫ planeHom hn hgood hmid rfl h₁₃
  have hη : ∀ (q : Bool) {e : levelPoint (moritaPlane S n) 1} (a : hW.Cell e (edgeOf _ ω 1 1)),
      IsIso a → IsCupCell hn hgood f q none (some 0) (a ≫ η) := by
    rintro (_ | _) e a ha <;>
      exact ⟨_, a ≫ K, rfl, h₁₃, inferInstance, (Category.assoc _ _ _).symm⟩
  -- the counits
  have counit : ∀ (q : Bool) {e : levelPoint (moritaPlane S n) 1},
      e = planePoint hn hgood f (strandsOf (capTags q (some 0) none none)) (isValid_strandsOf _) →
        ∃ ε : hW.Cell e (edgeOf _ ω 2 2), IsCapCell hn hgood f q (some 0) none ε ∧
          (HoPoint.arrow ε).edgeClass = SSet.π₀.mk (planeEdge hn hgood f (Curve.cap (tag (some 0)))
            (Curve.isValid_cap _)) := by
    intro q e he
    have hcap := isValid_capSide q (some (0 : Fin 1)) none none
    obtain ⟨L, hL, -, hL'⟩ := HoPoint.exists_isIso_edgeClass (hZ := hW.segal 1)
      (p := ⟨edgeTarget _ (planeEdge hn hgood f _ hcap)⟩) (q := ⟨edgeOf _ ω 2 2⟩)
      ((congrArg SSet.π₀.mk (planeEdge_end hn hgood hcap _ _ (capTarget q _ none none))).trans
        ((π₀_planePoint_of_empty hn hgood f (isValid_outer q none none) _
          (fun t => by cases q <;> fin_cases t <;> rfl) fun _ => rfl).trans (congrArg SSet.π₀.mk
            (face _ (π := fun _ => none) (by cases o <;> decide))).symm))
    refine ⟨planeHom hn hgood hcap ((planeEdge_end hn hgood hcap _ _
      (capSource q _ none none)).trans he.symm) rfl ≫ L, ⟨_, L, _, rfl, hL, rfl⟩, ?_⟩
    refine (hL' _).trans ((congrArg HoArrow.edgeClass (HoPoint.arrow_edgeHom _ _ _)).trans
      ((HoArrow.edgeClass_ofEdge _).trans ?_))
    exact π₀_planeEdge_of_deletes hn hgood hcap _ (capDeletesSides q _)
  obtain ⟨ε, hε, hε₁⟩ := counit o (face _ (by cases o <;> decide) : edgeOf _ ω 0 2 = _)
  obtain ⟨ε', hε', -⟩ := counit (!o) (face _ (by cases o <;> decide) : edgeOf _ ω 2 4 = _)
  -- the two snakes
  obtain ⟨⟨κ⟩, ⟨κ'⟩⟩ : Nonempty (hW.Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 3) ω)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 1) ω)) ∧
      Nonempty (hW.Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 1) ω)
        (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ 3) ω)) := by
    rw [face _ (π := fun _ => none) (by cases o <;> decide),
      face (SimplexCategory.const ⦋0⦌ ⦋4⦌ 1) (π := fun _ => none) (by cases o <;> decide)]
    exact ⟨⟨𝟙 _⟩, ⟨𝟙 _⟩⟩
  have hκ : IsIso (hW.degenerateCell 3 1 κ) := ⟨hW.degenerateCell 1 3 κ',
    hW.degenerateCell_comp 3 1 κ κ', hW.degenerateCell_comp 1 3 κ' κ⟩
  obtain ⟨a, b, _, _, h⟩ := hW.exists_isTriangleData_of_isIso_zigzags η ε ε' κ
    (HoPoint.nonempty_iso_of_π₀_eq (by
      cases o
      · exact (π₀_edge_strandSimplex hn hgood false _ 3 (by decide) (Curve.isValid_reversed _)
          rfl).trans (π₀_edge_strandSimplex hn hgood false _ 1 (by decide) _ rfl).symm
      · exact (π₀_edge_strandSimplex hn hgood true _ 0 (by decide) (Curve.isValid_straight _)
          rfl).trans (π₀_edge_strandSimplex hn hgood true _ 2 (by decide) _ rfl).symm))
    (isIso_hcomp_of_isCupCell hn hgood (o := o) (x := some 0) (y := some 1) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _ _ _ _ _ _
      (face _ (by cases o <;> decide)) (face _ (by cases o <;> decide))
      (isCupCell_id hn hgood (face _ (by cases o <;> decide)))
      (Category.id_comp η ▸ hη o (𝟙 _) inferInstance) hε
      (isCapCell_id hn hgood (face _ (by cases o <;> decide))))
    (isIso_hcomp_of_isCupCell hn hgood (o := !o) (x := some 1) (y := some 0) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _ _ _ _ _ _
      (face _ (by cases o <;> decide)) (face _ (by cases o <;> decide)) (hη _ _ hκ)
      (isCupCell_id hn hgood (face _ (by cases o <;> decide)))
      (isCapCell_id hn hgood (face _ (by cases o <;> decide))) hε')
  refine ⟨_, _, hW.unitCounitCellOf_of_isTriangleData a b η ε h, ?_, hε₁⟩
  refine (hK' _).trans ((congrArg HoArrow.edgeClass (HoPoint.arrow_edgeHom _ _ _)).trans
    ((HoArrow.edgeClass_ofEdge _).trans ?_))
  exact π₀_planeEdge_of_deletes hn hgood hmid _ (cupDeletesSides _)

variable (n) in
/-- The projection of the zero index is the identity. -/
theorem planeConst_zero : planeConst n ⦋0⦌ = 𝟙 _ := by
  rw [planeConst, show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from
    SimplexCategory.isTerminalZero.hom_ext _ _, CategoryTheory.Functor.map_id]

variable (f) in
/-- The upward strand has the class of the algebra. -/
theorem π₀_planePoint_straight :
    SSet.π₀.mk (planePoint hn hgood f (Curve.straight (tag (some 0))) (Curve.isValid_straight _)) =
      SSet.π₀.mk f := by
  refine (Canon.Planar.π₀_mk_curveVertex_straight _ _ _ _ (fun _ => Subsingleton.elim
    (α := Fin 1) _ _) hgood (fun _ => len_planeIndex_le (Nat.zero_le _) _) f).trans
      (congrArg SSet.π₀.mk ?_)
  have h := (S.moritaGamma n).map_id (Canon.SegalGamma.mk 1, op (planeIndex n ⦋0⦌))
  show (((S.moritaGamma n).map (Prod.mkHom (tag (some (0 : Fin 1))) (planeConst n ⦋0⦌).op :
    (Canon.SegalGamma.mk 1, op (planeIndex n ⦋0⦌)) ⟶ _)).app _ f) = f
  rw [show tag (some (0 : Fin 1)) = 𝟙 (Canon.SegalGamma.mk 1) from tag_ext rfl, planeConst_zero]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) f

variable (f) in
/-- The downward strand has the class of the algebra reversed in the first direction. -/
theorem π₀_planePoint_reversed :
    SSet.π₀.mk (planePoint hn hgood f (Curve.reversed (tag (some 0))) (Curve.isValid_reversed _)) =
      SSet.π₀.mk ((S.revLevel (Canon.Planar.reversedPlace (planeDirection hn))
        (Canon.Planar.reversedPlace_last _) _ _).app (op ⦋0⦌) f) := by
  have hv : ∀ i : Fin n, (planeIndex n ⦋0⦌ i.castSucc).len ≤ 1 := fun _ =>
    len_planeIndex_le (Nat.zero_le _) _
  have h := π₀_mk_intervalVertex_comp (Canon.Planar.homotopyAt (Canon.Planar.reversedHomotopy
    (Canon.SegalGamma.mk 1) (planeDirection hn) hgood hv rfl (𝟙 ⦋0⦌)) f) 0 1
  rw [Canon.Planar.homotopyAt_zero, Canon.Planar.homotopyAt_one, SSet.yonedaEquiv_const,
    SSet.yonedaEquiv_const] at h
  have key : ∀ {φ : Canon.SegalGamma.mk 1 ⟶ Canon.SegalGamma.mk 1}
      {r : planeIndex n ⦋0⦌ ⟶ planeIndex n ⦋0⦌}, φ = 𝟙 _ → r = 𝟙 _ →
        Canon.Planar.curveVertex (Curve.reversed φ) (Curve.isValid_reversed φ) r
            (planeDirection hn) (𝟙 ⦋0⦌) hgood hv f =
          Canon.Planar.curveVertex (Curve.reversed (𝟙 _)) (Curve.isValid_reversed _) (𝟙 _)
            (planeDirection hn) (𝟙 ⦋0⦌) hgood hv f := by
    rintro _ _ rfl rfl
    rfl
  exact (congrArg SSet.π₀.mk
    (key (φ := tag (some (0 : Fin 1))) (tag_ext rfl) (planeConst_zero n))).trans h

variable (f) in
/-- The second and the third edge of the simplex of four strands are, in one order, the algebra and
its reversal. -/
theorem π₀_edgeOf_strandSimplex_false :
    SSet.π₀.mk (edgeOf _ (strandSimplex hn hgood f false) 1 2) = SSet.π₀.mk f ∧
      SSet.π₀.mk (edgeOf _ (strandSimplex hn hgood f false) 2 3) =
        SSet.π₀.mk ((S.revLevel (Canon.Planar.reversedPlace (planeDirection hn))
          (Canon.Planar.reversedPlace_last _) _ _).app (op ⦋0⦌) f) :=
  ⟨(π₀_edge_strandSimplex hn hgood false _ 2 (by decide) (Curve.isValid_straight _) rfl).trans
      (π₀_planePoint_straight hn hgood f),
    (π₀_edge_strandSimplex hn hgood false _ 1 (by decide) (Curve.isValid_reversed _) rfl).trans
      (π₀_planePoint_reversed hn hgood f)⟩

variable (f) in
/-- In the other order they are the reversal and the algebra. -/
theorem π₀_edgeOf_strandSimplex_true :
    SSet.π₀.mk (edgeOf _ (strandSimplex hn hgood f true) 2 3) = SSet.π₀.mk f ∧
      SSet.π₀.mk (edgeOf _ (strandSimplex hn hgood f true) 1 2) =
        SSet.π₀.mk ((S.revLevel (Canon.Planar.reversedPlace (planeDirection hn))
          (Canon.Planar.reversedPlace_last _) _ _).app (op ⦋0⦌) f) :=
  ⟨(π₀_edge_strandSimplex hn hgood true _ 2 (by decide) (Curve.isValid_straight _) rfl).trans
      (π₀_planePoint_straight hn hgood f),
    (π₀_edge_strandSimplex hn hgood true _ 1 (by decide) (Curve.isValid_reversed _) rfl).trans
      (π₀_planePoint_reversed hn hgood f)⟩

end HigherCat.Bridge
