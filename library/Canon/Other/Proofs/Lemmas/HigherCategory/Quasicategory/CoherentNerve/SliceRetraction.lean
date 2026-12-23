import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.Retraction
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.SliceFactor
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Right

/-!
# Retracting slices of coherent nerves

Let a coherent nerve lie over an ordinary category and let the objects over a vertex, each with
the arrow under it to that vertex, have retracts on which that arrow is fixed, natural in the maps
over the vertex. Then retracting the vertices one after the other deforms a full part of the slice
over the vertex into the simplices whose arrows to the vertex are fixed, so the inclusion of these
is right anodyne: a reflective part is final.

## Main results

* `Canon.coherentNerve.SliceRetraction.rightAnodyne_fixedSlice`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace Canon.CoherentProjection

variable {C : Type} [EnrichedCategory SSet.{0} C] {D : Type} [Category.{0} D]
  (P : CoherentProjection C D) {m : SimplexCategoryᵒᵖ}
  (σ : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj m)

/-- All paths between two vertices lie over one arrow. -/
theorem ofPath_eq {i j : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1)))} (p q : i ⟶ j) :
    P.ofPath σ p = P.ofPath σ q := by
  let r : i ⟶ j :=
    { I := p.I ∪ q.I
      left := Or.inl p.left
      right := Or.inl p.right
      left_le := fun k hk ↦ hk.elim (p.left_le k) (q.left_le k)
      le_right := fun k hk ↦ hk.elim (p.le_right k) (q.le_right k) }
  exact (P.ofPath_eq_of_hom σ (show p ⟶ r from ⟨⟨⟨fun _ h ↦ Or.inl h⟩⟩⟩)).trans
    (P.ofPath_eq_of_hom σ (show q ⟶ r from ⟨⟨⟨fun _ h ↦ Or.inr h⟩⟩⟩)).symm

/-- Every simplex of maps of a simplex lies over the arrow under the paths. -/
theorem map_map_app {i j : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1)))}
    {L : SimplexCategoryᵒᵖ} (p : (CategoryTheory.nerve (i ⟶ j)).obj L) (q : i ⟶ j) :
    P.map ((σ.map i j).app L p) = P.ofPath σ q := by
  refine (P.map_restrict (SimplexCategory.const ⦋0⦌ L.unop 0).op _).symm.trans ?_
  refine Eq.trans ?_ (P.ofPath_eq σ (p.obj 0) q)
  refine congrArg P.map ((NatTrans.naturality_apply (σ.map i j) _ p).symm.trans ?_)
  exact congrArg ((σ.map i j).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

end Canon.CoherentProjection

namespace Canon.coherentNerve

variable {C : Type} [EnrichedCategory SSet.{0} C] {D : Type} [Category.{0} D]
  (P : CoherentProjection C D) {m m' : SimplexCategoryᵒᵖ}
  {v : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋0⦌)}

/-- The last vertex of a simplex of the slice. -/
abbrev coneVertex (m : SimplexCategoryᵒᵖ) :
    SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1))) :=
  ⟨⟨Fin.last _⟩⟩

/-- The arrow from a vertex of a simplex of the slice to the vertex of the slice. -/
noncomputable def arrowToPoint (x : (SSet.overVertex v).obj m)
    (z : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1)))) :
    P.obj (objAt x.1 z) ⟶ P.obj (point v) :=
  P.ofPath x.1 (CoherentProjection.twoPointPath z (coneVertex m) (Fin.le_last _)) ≫
    eqToHom (congrArg P.obj (point_eq x (coneVertex m) rfl).symm)

/-- The arrow to the vertex of the slice is that of any path to the last vertex. -/
theorem arrowToPoint_eq (x : (SSet.overVertex v).obj m)
    {z w : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1)))}
    (hw : w.as.down = Fin.last _) (p : z ⟶ w) :
    arrowToPoint P x z =
      P.ofPath x.1 p ≫ eqToHom (congrArg P.obj (point_eq x w hw).symm) := by
  obtain ⟨⟨w⟩⟩ := w
  obtain rfl : w = Fin.last _ := hw
  exact congrArg (· ≫ _) (P.ofPath_eq x.1 _ p)

/-- The arrows to the vertex of the slice are compatible with the maps of the simplex. -/
theorem map_comp_arrowToPoint (x : (SSet.overVertex v).obj m)
    {z w : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1)))}
    {L : SimplexCategoryᵒᵖ} (p : (nerve (z ⟶ w)).obj L) :
    P.map ((x.1.map z w).app L p) ≫ arrowToPoint P x w = arrowToPoint P x z := by
  rw [P.map_map_app x.1 p (p.obj 0), arrowToPoint_eq P x (w := coneVertex m) rfl
    (p.obj 0 ≫ CoherentProjection.twoPointPath w (coneVertex m) (Fin.le_last _)),
    P.ofPath_comp, Category.assoc]
  rfl

/-- At the last vertex the arrow is the identity. -/
theorem arrowToPoint_of_eq_last (x : (SSet.overVertex v).obj m)
    {w : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1)))}
    (hw : w.as.down = Fin.last _) :
    arrowToPoint P x w = eqToHom (congrArg P.obj (point_eq x w hw).symm) := by
  rw [arrowToPoint_eq P x hw (𝟙 w), P.ofPath_id]
  exact Category.id_comp _

/-- Restriction keeps the arrows to the vertex of the slice. -/
theorem arrowToPoint_map (g : m ⟶ m') (x : (SSet.overVertex v).obj m)
    (z : SimplicialThickening (ULift.{0} (Fin (m'.unop.len + 1 + 1)))) :
    arrowToPoint P ((SSet.overVertex v).map g x) z = arrowToPoint P x
      ((SimplicialThickening.functor
        (SSet.overVertex.extendLast g.unop).toOrderHom.uliftMap).obj z) := by
  let F := SimplicialThickening.functor (SSet.overVertex.extendLast g.unop).toOrderHom.uliftMap
  have hw : (F.obj (coneVertex m')).as.down = Fin.last _ :=
    SSet.overVertex.extendLast_last g.unop
  have hp : (F.obj z).as ≤ (F.obj (coneVertex m')).as :=
    (Fin.le_last (F.obj z).as.down).trans hw.ge
  rw [arrowToPoint_eq P x hw (CoherentProjection.twoPointPath _ _ hp)]
  exact congrArg (· ≫ eqToHom _) (P.map_map_app x.1 _ _)

/-- Retracts of the objects with an arrow to the vertex, on which that arrow is fixed, and natural
in the simplices of maps over the vertex. -/
structure SliceRetraction (v : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋0⦌)) where
  /-- The arrows which are fixed. -/
  Fixed : ∀ {B : C}, (P.obj B ⟶ P.obj (point v)) → Prop
  /-- The retract at an arrow. -/
  retract : ∀ {B : C}, (P.obj B ⟶ P.obj (point v)) → Retract B
  retract_eq_refl : ∀ {B : C} {φ : P.obj B ⟶ P.obj (point v)}, Fixed φ →
    retract φ = Retract.refl B
  fixed_retract : ∀ {B : C} (φ : P.obj B ⟶ P.obj (point v)),
    Fixed (P.map (retract φ).incl ≫ φ)
  fixed_point : Fixed (𝟙 (P.obj (point v)))
  absorb : ∀ {A B : C} {L : SimplexCategoryᵒᵖ} (f : (A ⟶[SSet.{0}] B).obj L)
    (φ : P.obj B ⟶ P.obj (point v)),
      compAt ((retract (P.map f ≫ φ)).idem L) (compAt f (constAt (retract φ).proj L)) =
        compAt f (constAt (retract φ).proj L)

/-- The vertices of a simplex of the slice which have been moved: the last one and those at which
the switch is `1`. -/
def Moved {a : SimplexCategory} (θ : a ⟶ ⦋1⦌) (i : Fin (a.len + 1 + 1)) : Prop :=
  ∀ h : i ≠ Fin.last _, θ.toOrderHom (i.castPred h) = 1

theorem Moved.mono {a : SimplexCategory} {θ : a ⟶ ⦋1⦌} {i j : Fin (a.len + 1 + 1)}
    (hi : Moved θ i) (h : i ≤ j) : Moved θ j := fun hj ↦
  le_antisymm (Fin.le_last _)
    ((hi fun e ↦ hj (Fin.last_le_iff.1 (e ▸ h))).symm.le.trans (θ.toOrderHom.monotone h))

theorem moved_comp_iff {a b : SimplexCategory} (g : a ⟶ b) (θ : b ⟶ ⦋1⦌)
    (i : Fin (a.len + 1 + 1)) :
    Moved (g ≫ θ) i ↔ Moved θ ((SSet.overVertex.extendLast g).toOrderHom i) := by
  induction i using Fin.lastCases with
  | last =>
    rw [SSet.overVertex.extendLast_last]
    exact ⟨fun _ h ↦ absurd rfl h, fun _ h ↦ absurd rfl h⟩
  | cast i =>
    rw [SSet.overVertex.extendLast_castSucc]
    exact ⟨fun h _ ↦ h (Fin.castSucc_lt_last i).ne, fun h _ ↦ h (Fin.castSucc_lt_last _).ne⟩

namespace SliceRetraction

variable {P} (R : SliceRetraction P v)

theorem retract_eqToHom {B : C} (e : B = point v) :
    R.retract (eqToHom (congrArg P.obj e)) = Retract.refl B := by
  subst e
  exact R.retract_eq_refl R.fixed_point

open scoped Classical in
/-- The retracts at the objects of a simplex of the slice: at the moved vertices those given. -/
noncomputable def retractAt (x : (SSet.overVertex v).obj m) (θ : m.unop ⟶ ⦋1⦌)
    (z : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1)))) : Retract (objAt x.1 z) :=
  if Moved θ z.as.down then R.retract (arrowToPoint P x z) else Retract.refl _

theorem retractAt_last (x : (SSet.overVertex v).obj m) (θ : m.unop ⟶ ⦋1⦌)
    {z : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1)))}
    (hz : z.as.down = Fin.last _) : R.retractAt x θ z = Retract.refl _ := by
  refine (if_pos fun h ↦ absurd hz h).trans ?_
  exact (congrArg R.retract (arrowToPoint_of_eq_last P x hz)).trans
    (R.retract_eqToHom (point_eq x z hz).symm)

theorem retractAt_map (g : m ⟶ m') (x : (SSet.overVertex v).obj m) (θ : m.unop ⟶ ⦋1⦌)
    (z : SimplicialThickening (ULift.{0} (Fin (m'.unop.len + 1 + 1)))) :
    R.retractAt ((SSet.overVertex v).map g x) (g.unop ≫ θ) z = R.retractAt x θ
      ((SimplicialThickening.functor
        (SSet.overVertex.extendLast g.unop).toOrderHom.uliftMap).obj z) := by
  by_cases h : Moved (g.unop ≫ θ) z.as.down
  · exact (if_pos h).trans ((congrArg R.retract (arrowToPoint_map P g x z)).trans
      (if_pos ((moved_comp_iff g.unop θ z.as.down).1 h)).symm)
  · exact (if_neg h).trans (if_neg (mt (moved_comp_iff g.unop θ z.as.down).2 h)).symm

theorem absorbs_retractAt (x : (SSet.overVertex v).obj m) (θ : m.unop ⟶ ⦋1⦌) :
    Absorbs x.1 (R.retractAt x θ) := fun z w L p ↦ by
  by_cases hz : Moved θ z.as.down
  · have hw : Moved θ w.as.down :=
      hz.mono (SimplicialThickening.Path.le (i := z.as) (j := w.as) (p.obj 0))
    rw [show R.retractAt x θ z = _ from if_pos hz, show R.retractAt x θ w = _ from if_pos hw,
      ← map_comp_arrowToPoint P x p]
    exact R.absorb _ _
  · rw [show R.retractAt x θ z = Retract.refl _ from if_neg hz, Retract.idem_refl]
    exact coherentTriangle.eId_comp_apply _

/-- Retracting keeps the vertex of the slice. -/
theorem retractSimplex_last (x : (SSet.overVertex v).obj m) (θ : m.unop ⟶ ⦋1⦌) :
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map
      (SimplexCategory.const ⦋0⦌ ⦋m.unop.len + 1⦌ (Fin.last _)).op
      (retractSimplex x.1 (R.retractAt x θ) (R.absorbs_retractAt x θ)) = v := by
  rw [map_retractSimplex]
  refine (retractSimplex_congr
    (σ' := (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map
      (SimplexCategory.const ⦋0⦌ ⦋m.unop.len + 1⦌ (Fin.last _)).op x.1)
    (D' := fun z ↦ Retract.refl _) rfl (fun z ↦ heq_of_eq (R.retractAt_last x θ
      (z := (SimplicialThickening.functor (SimplexCategory.const ⦋0⦌ ⦋m.unop.len + 1⦌
        (Fin.last _)).toOrderHom.uliftMap).obj z) rfl)) _ fun z w L p ↦ ?_).trans
      ((retractSimplex_refl _).trans x.2)
  rw [Retract.idem_refl]
  exact coherentTriangle.eId_comp_apply _

/-- The deformation of the slice: the vertices past the switch are retracted. -/
noncomputable def deformation : SSet.overVertex v ⊗ Δ[1] ⟶ SSet.overVertex v where
  app _ := ↾fun p ↦ ⟨retractSimplex p.1.1 (R.retractAt p.1 (SSet.stdSimplex.objEquiv p.2))
    (R.absorbs_retractAt _ _), R.retractSimplex_last _ _⟩
  naturality m _ g := ConcreteCategory.hom_ext _ _
    fun (p : (SSet.overVertex v ⊗ Δ[1]).obj m) ↦ Subtype.ext <|
      (retractSimplex_congr
        (σ' := (SimplicialNerve (ForgetEnrichment SSet.{0} C)).map
          (SSet.overVertex.extendLast g.unop).op p.1.1)
        (D := R.retractAt ((SSet.overVertex v).map g p.1)
          (g.unop ≫ SSet.stdSimplex.objEquiv p.2))
        (D' := restrictRetract (SSet.overVertex.extendLast g.unop).op
          (R.retractAt p.1 (SSet.stdSimplex.objEquiv p.2)))
        rfl (fun z ↦ heq_of_eq (R.retractAt_map g p.1 (SSet.stdSimplex.objEquiv p.2) z))
        (R.absorbs_retractAt _ _) ((R.absorbs_retractAt _ _).restrict _)).trans
        (map_retractSimplex (SSet.overVertex.extendLast g.unop).op
          (R.absorbs_retractAt p.1 (SSet.stdSimplex.objEquiv p.2))).symm

/-- The deformation starts at the identity. -/
theorem ι₀_deformation : SSet.ι₀ ≫ R.deformation = 𝟙 _ :=
  SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext <| by
    refine (retractSimplex_congr (D' := fun z ↦ Retract.refl _) rfl (fun z ↦ heq_of_eq ?_)
      (R.absorbs_retractAt _ _) fun z w L p ↦ ?_).trans (retractSimplex_refl _)
    · by_cases hz : z.as.down = Fin.last _
      · exact R.retractAt_last _ _ hz
      · exact if_neg fun h ↦ absurd (h hz) (show ¬ (0 : Fin 2) = 1 by decide)
    · rw [Retract.idem_refl]
      exact coherentTriangle.eId_comp_apply _

variable {Q : C → Prop}

/-- The vertices of the slice whose object has the property. -/
abbrev objSlice (Q : C → Prop)
    (v : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋0⦌)) :
    (SSet.overVertex v).Subcomplex :=
  (SSet.overVertex v).fullSubcomplex_o fun w ↦
    Q (objAt ((SSet.overVertex.forget v).app _ w) ⟨⟨0⟩⟩)

/-- The vertices of the slice whose object has the property and whose arrow is fixed. -/
abbrev fixedSlice (Q : C → Prop) : (SSet.overVertex v).Subcomplex :=
  (SSet.overVertex v).fullSubcomplex_o fun w ↦
    Q (objAt ((SSet.overVertex.forget v).app _ w) ⟨⟨0⟩⟩) ∧
      R.Fixed (arrowToPoint P w ⟨⟨0⟩⟩)

theorem fixedSlice_le : R.fixedSlice Q ≤ objSlice Q v := fun _ _ h i ↦ (h i).1

theorem mem_objSlice_iff (x : (SSet.overVertex v).obj m) :
    x ∈ (objSlice Q v).obj m ↔ ∀ i : Fin (m.unop.len + 1), Q (objAt x.1 ⟨⟨i.castSucc⟩⟩) :=
  forall_congr' fun i ↦ Iff.of_eq (congrArg (fun j ↦ Q (objAt x.1 ⟨⟨j⟩⟩))
    (SSet.overVertex.extendLast_castSucc (SimplexCategory.const ⦋0⦌ m.unop i) 0))

theorem mem_fixedSlice_iff (x : (SSet.overVertex v).obj m) :
    x ∈ (R.fixedSlice Q).obj m ↔ ∀ i : Fin (m.unop.len + 1),
      Q (objAt x.1 ⟨⟨i.castSucc⟩⟩) ∧ R.Fixed (arrowToPoint P x ⟨⟨i.castSucc⟩⟩) :=
  forall_congr' fun i ↦ and_congr
    (Iff.of_eq (congrArg (fun j ↦ Q (objAt x.1 ⟨⟨j⟩⟩))
      (SSet.overVertex.extendLast_castSucc (SimplexCategory.const ⦋0⦌ m.unop i) 0)))
    ((Iff.of_eq (congrArg R.Fixed (arrowToPoint_map P
      (SimplexCategory.const ⦋0⦌ m.unop i).op x ⟨⟨0⟩⟩))).trans
      (Iff.of_eq (congrArg (fun j ↦ R.Fixed (arrowToPoint P x ⟨⟨j⟩⟩))
        (SSet.overVertex.extendLast_castSucc (SimplexCategory.const ⦋0⦌ m.unop i) 0))))

/-- The arrow of the retract to the vertex is the given one after the inclusion. -/
theorem arrowToPoint_deformation (p : (SSet.overVertex v ⊗ Δ[1]).obj m)
    (z : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1 + 1)))) :
    arrowToPoint P (R.deformation.app m p) z =
      P.map (R.retractAt p.1 (SSet.stdSimplex.objEquiv p.2) z).incl ≫ arrowToPoint P p.1 z := by
  have key : ∀ {B : C} (E : Retract B) (_ : E = Retract.refl B) {T : D} (e : P.obj E.obj = T)
      (e' : P.obj B = T), P.map E.proj ≫ eqToHom e = eqToHom e' := by
    rintro B _ rfl T e rfl
    exact (congrArg (· ≫ _) (P.map_id B _)).trans (Category.id_comp _)
  show P.map (compAt _ (compAt _ _)) ≫ _ = P.map _ ≫ P.map _ ≫ _
  refine (congrArg (· ≫ _) ((P.map_comp _ _).trans (congrArg₂ (· ≫ ·) (P.map_restrict _ _)
    ((P.map_comp _ _).trans (congrArg (_ ≫ ·) (P.map_restrict _ _)))))).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ?_))
  exact congrArg (_ ≫ ·) (key _ (R.retractAt_last _ _ rfl) _ _)

/-- The fixed part of a full part of the slice is right anodyne in it. -/
theorem rightAnodyne_fixedSlice
    (hQ : ∀ {B : C} (φ : P.obj B ⟶ P.obj (point v)), Q B → Q (R.retract φ).obj) :
    SSet.rightAnodyne (SSet.Subcomplex.homOfLE (R.fixedSlice_le (Q := Q))) := by
  let W : (SSet.overVertex v).Subcomplex := objSlice Q v
  let C₀ : (W : SSet).Subcomplex :=
    SSet.Subcomplex.range (SSet.Subcomplex.homOfLE (R.fixedSlice_le (Q := Q)))
  have hmem : ∀ {k : SimplexCategoryᵒᵖ} (p : (SSet.overVertex v ⊗ Δ[1]).obj k),
      p.1 ∈ W.obj k → R.deformation.app k p ∈ W.obj k := fun {k} p hp ↦
    (mem_objSlice_iff _).2 fun i ↦ by
      show Q (R.retractAt p.1 (SSet.stdSimplex.objEquiv p.2) _).obj
      unfold retractAt
      split_ifs
      · exact hQ _ ((mem_objSlice_iff _).1 hp i)
      · exact (mem_objSlice_iff _).1 hp i
  let H : (W : SSet) ⊗ Δ[1] ⟶ W := Subfunctor.lift (W.ι ▷ _ ≫ R.deformation) (by
    rintro k - ⟨x, rfl⟩
    exact hmem _ x.1.2)
  have hH : H ≫ W.ι = W.ι ▷ _ ≫ R.deformation := rfl
  have h : SSet.rightAnodyne C₀.ι := by
    refine SSet.rightAnodyne_of_deformation C₀ H ?_ ?_
    · exact (cancel_mono W.ι).1 (by
        rw [Category.assoc, hH, SSet.ι₀_comp_assoc, R.ι₀_deformation]
        simp)
    rintro k ⟨x, e⟩ (⟨-, he⟩ | ⟨⟨w, hw⟩, -⟩)
    · refine ⟨⟨R.deformation.app k (x.1, e), (R.mem_fixedSlice_iff _).2 fun i ↦
        ⟨(mem_objSlice_iff _).1 (hmem _ x.2) i, ?_⟩⟩, Subtype.ext rfl⟩
      refine (congrArg R.Fixed
        (R.arrowToPoint_deformation (x.1, e) ⟨⟨i.castSucc⟩⟩)).mpr ?_
      have hi : Moved (SSet.stdSimplex.objEquiv e) i.castSucc := fun _ ↦ by
        by_contra hne
        refine he (Set.eq_univ_of_forall fun j ↦ ?_)
        fin_cases j
        · exact Or.inl ⟨i, ((Fin.exists_fin_two.1 ⟨_, rfl⟩).resolve_right hne).trans rfl⟩
        · exact Or.inr rfl
      have key : ∀ (E : Retract (objAt x.1.1 ⟨⟨i.castSucc⟩⟩))
          (_ : E = R.retract (arrowToPoint P x.1 ⟨⟨i.castSucc⟩⟩)),
          R.Fixed (P.map E.incl ≫ arrowToPoint P x.1 ⟨⟨i.castSucc⟩⟩) := by
        rintro _ rfl
        exact R.fixed_retract _
      exact key _ (if_pos hi)
    · subst hw
      refine ⟨w, Subtype.ext ?_⟩
      refine (Subtype.ext ?_).symm
      refine (retractSimplex_congr (D' := fun z ↦ Retract.refl _) rfl (fun z ↦ heq_of_eq ?_)
        (R.absorbs_retractAt _ _) fun z w L p ↦ ?_).trans (retractSimplex_refl _)
      · by_cases hz : z.as.down = Fin.last _
        · exact R.retractAt_last _ _ hz
        unfold retractAt
        split_ifs
        · refine R.retract_eq_refl ?_
          obtain ⟨⟨j⟩⟩ := z
          obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (show j ≠ Fin.last _ from hz)
          exact ((R.mem_fixedSlice_iff _).1 w.2 i).2
        · rfl
      · rw [Retract.idem_refl]
        exact coherentTriangle.eId_comp_apply _
  rw [← SSet.Subcomplex.toRange_ι (SSet.Subcomplex.homOfLE (R.fixedSlice_le (Q := Q)))]
  exact SSet.rightAnodyne.comp_mem _ _ (MorphismProperty.of_isIso _ _) h

end SliceRetraction

end Canon.coherentNerve
