import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.CrystalOperations

/-!
# Colours read on spaces with points

Let the objects over operators of Hecke actions without Hecke colours, with labels, be read as
tuples of sheaves on spaces with points.  Let their colours be read there too, such that colours of
crystals are read as the pullbacks of the crystals, and let the readings of the objects select those
of their colours.  Then base colours are read as crystals.

## Main definitions

* `SatakeTheory.MainEquivalence.ColourRead`: such readings of colours.
* `SatakeTheory.MainEquivalence.ColourRead.crystalOps`: base colours are read as crystals.
-/

universe u

open CategoryTheory SSet DerivedGeometry InfinityCat LanglandsStatement AlgebraicGeometry
  InfinityCat.Operators LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
  SatakeTheory.ModuleFibre
open DerivedGeometry.Prestack (isSymMonFunctor_pullback pullbackColourMap qcohMonoidal)
open LanglandsTheory.RanTuples (Labels)
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}

section Crystals

theorem pullPoints_app {Y Y' : Prestack k} (g : Y' ⟶ Y) (B : ColoursQCoh hm Y) :
    ((pullPoints hm g).app B).1 = eqToHom (Functor.congr_obj (congrArg OperatorMap.functor
      (toPointwise_comp_pullPointTuples hm g)) B.1) := by
  have h := congrArg Subtype.val (colourFunctorCongr_app (isOperatorCategory_homotopyIndex _)
    (isOperatorCategory_homotopyIndex _) (toPointwise_comp_pullPointTuples hm g) B)
  refine (Category.id_comp _).trans ((Category.comp_id _).trans (h.trans ?_))
  exact eqToHom_map Functor.Fiber.fiberInclusion _


private theorem heq_map {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {a b a' b' : C}
    {f : a ⟶ b} {f' : a' ⟶ b'} (ha : a = a') (hb : b = b') (h : HEq f f') :
    HEq (F.map f) (F.map f') := by
  subst ha hb
  rw [eq_of_heq h]

private theorem push_comp_eqToHom {A A' C C' : Type*} [Category* A] [Category* A'] [Category* C]
    [Category* C'] {P : C ⥤ FinPtd.{u}} {P' : C' ⥤ FinPtd.{u}} {hP : IsOperatorCategory P}
    {hP' : IsOperatorCategory P'} {Q : OperatorMap P P'} {G : A ⥤ Colours hP}
    {G' : A' ⥤ Colours hP'} {F : A ⥤ A'} {e : G ⋙ colourFunctor hP hP' Q ⟶ F ⋙ G'} {a : C}
    {x : A} {f : OpTo G a x} {b : C'} (h : b = Q.functor.obj a) (ha : a = (G.obj x).1)
    (hf : f = eqToHom ha) (he : Q.functor.obj (G.obj x).1 = (G'.obj (F.obj x)).1)
    (he' : (e.app x).1 = eqToHom he) (h' : b = (G'.obj (F.obj x)).1) :
    (OpTo.push Q e f).comp (eqToHom h) = eqToHom h' := by
  subst ha hf h
  refine (Category.id_comp _).trans ((congrArg₂ (· ≫ ·) (Q.functor.map_id _) he').trans ?_)
  exact Category.id_comp _

private theorem heq_of_comp_eq_map {A C : Type*} [Category* A] [Category* C] {P : C ⥤ FinPtd.{u}}
    {hP : IsOperatorCategory P} {G : A ⥤ Colours hP} {a b : C} {x y : A} {p : b ⟶ a}
    {v : OpTo G a x} (ha : a = (G.obj x).1) (hv : v = eqToHom ha) {w : OpTo G b y}
    (hb : b = (G.obj y).1) (hw : w = eqToHom hb) {s : y ⟶ x} (h : v.comp p = w.map s) :
    HEq p (G.map s).1 := by
  subst ha hb hv hw
  exact heq_of_eq ((Category.comp_id p).symm.trans (h.trans (Category.id_comp _)))

variable {m n : ℕ} {φ : Fin (m + 1) → Fin (n + 1)}
  {A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} m))}
  {B : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))}

theorem read_relabel_crystalPoint (φ : Fin (m + 1) → Fin (n + 1))
    (A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} m))) :
    (crystalRead X n hm).obj ((relabelObjects φ).obj ((crystalPoint X m hm).obj A)) =
      ((pointReadings hm _).obj ((crystalRelabel X hm φ).obj A)).1 :=
  (Functor.congr_obj (relabelObjects_crystalReading X hm φ) _).trans
    ((congrArg (pullPointTuples hm _).functor.obj
      (Functor.congr_obj (crystalPoint_read X m hm) A)).trans
      (Functor.congr_obj (congrArg OperatorMap.functor (toPointwise_comp_pullPointTuples hm
        (tuplesDiagonal X fun i : Labels m => ULift.up (φ i.down)))) A.1))

theorem relabel_crystalOp (φ : Fin (m + 1) → Fin (n + 1))
    (A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} m))) :
    CrystalOp.relabel φ (crystalOp hm A) = eqToHom (read_relabel_crystalPoint φ A) :=
  push_comp_eqToHom (Functor.congr_obj (relabelObjects_crystalReading X hm φ) _)
    (Functor.congr_obj (crystalPoint_read X m hm) A) rfl _ (pullPoints_app _ A) _

theorem heq_crystalRead_map
    {ψ : (relabelObjects φ).obj ((crystalPoint X m hm).obj A) ⟶ (crystalPoint X n hm).obj B}
    {f : (crystalRelabel X hm φ).obj A ⟶ B}
    (h : (crystalOp hm B).comp ((crystalRead X n hm).map ψ) =
      (CrystalOp.relabel φ (crystalOp hm A)).map f) :
    HEq ((crystalRead X n hm).map ψ) ((pointReadings hm _).map f).1 :=
  heq_of_comp_eq_map (Functor.congr_obj (crystalPoint_read X n hm) B) rfl
    (read_relabel_crystalPoint φ A) (relabel_crystalOp φ A) h

end Crystals

variable {G : PointedSpaces X} {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}}
  {ℰ ℳ : ℕ → Type*} [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} [∀ n, Category* (ℳ n)]
  {I : ∀ n, ℳ n ⥤ sheafColours (G.space n)} (T : BundleRead G P Z I) {E : SSet.{u + 1}}
  {p : E ⟶ nerve FactorisationOperad.{u + 1}} {g : tupleFamily X ⟶ E}
  (hg : g ≫ p = tupleFamily.proj X) {c : 𝒴 ⥤ hoFunctor.obj E}

/-- **Colours are read on spaces with points**, those of crystals as the pullbacks of the crystals,
and the readings of objects select those of their colours. -/
structure ColourRead (hm) (hc : KeepsLifts P (indexFunctor p) HeckeActionOperad.algebraPart c) where
  /-- The reading of the colours. -/
  read (n : ℕ) : BaseChange (CommonLabels.forget.{u + 1} (Fin (n + 1))) (indexFunctor p) ⥤
    ℰ (n + 1)
  read_comp (n : ℕ) : read n ⋙ Z (n + 1) =
    BaseChange.toBase _ _ ⋙ CommonLabels.forget _ ⋙ FactorisationOperad.toFinPtd
  isUniversalArrow_read {n : ℕ}
    {x y : BaseChange (CommonLabels.forget.{u + 1} (Fin (n + 1))) (indexFunctor p)} {γ : x ⟶ y}
    (_ : IsIso γ.total) : IsUniversalArrow (Z (n + 1)) ((read n).map γ)
  relabel_read {m n : ℕ} (φ : Fin (m + 1) → Fin (n + 1)) :
    relabelObjects φ ⋙ read n = read m ⋙ (T.pull φ).functor
  /-- Pullback of crystals to the space with points. -/
  pull (n : ℕ) : OperatorMap (homotopyIndex (valueTuples hm (tuplesDeRham X (Labels.{u} n))).proj)
    (Z (n + 1))
  sheaf_pull (n : ℕ) : (homotopyMap (C := qcohMonoidal hm (tuplesDeRham X (Labels.{u} n)))
      (D := valueTuples hm (tuplesDeRham X (Labels.{u} n)))
        (isSymMonFunctor_toPointwise hm _)).functor ⋙ (pull n).functor =
    (ofSymMon (C := qcohMonoidal hm (tuplesDeRham X (Labels.{u} n)))
      (D := qcohMonoidal hm (G.space (n + 1)))
        (isSymMonFunctor_pullback hm (G.tuple (n + 1)))).functor ⋙ (T.sheaf (n + 1)).functor
  /-- Colours of crystals are read as the pullbacks of the crystals. -/
  mapObjects_read (n : ℕ) : mapObjects (CommonLabels.forget.{u + 1} (Fin (n + 1))) hg ⋙ read n =
    crystalRead X n hm ⋙ (pull n).functor
  /-- The readings of the colours are parts of those of the objects. -/
  select (n : ℕ) : T.read (n + 1) ⟶ baseColours hc (n + 1) ⋙ read n
  isUniversalArrow_select {n : ℕ} (x) : IsUniversalArrow (Z (n + 1)) ((select n).app x)
  map_select {n : ℕ} (x) : (Z (n + 1)).map ((select n).app x) =
    eqToHom (Functor.congr_obj (T.read_comp (n + 1)) x) ≫
      (CommonSlots.colourPositions.{u} (Fin (n + 1))).forgetOthers.app x.base.obj ≫
        eqToHom (Functor.congr_obj (read_comp n) ((baseColours hc (n + 1)).obj x)).symm
  select_relabel {m n : ℕ} (φ : Fin (m + 1) → Fin (n + 1)) (x) :
    (select n).app ((BaseSlots.relabelObjects P φ).obj x) =
      eqToHom (Functor.congr_obj (T.relabel_read φ) x) ≫ (T.pull φ).functor.map ((select m).app x) ≫
        eqToHom (Functor.congr_obj (relabel_read φ) ((baseColours hc (m + 1)).obj x)).symm

namespace ColourRead

variable {T hg} {hc : KeepsLifts P (indexFunctor p) HeckeActionOperad.algebraPart c}
  (K : ColourRead T hg hm hc) {n : ℕ}

/-- The colour of a crystal is read as its pullback. -/
theorem crystalPoint_read (n : ℕ) : crystalPoint X n hm ⋙
    mapObjects (CommonLabels.forget.{u + 1} (Fin (n + 1))) hg ⋙ K.read n =
      pullbackColourMap hm (G.tuple (n + 1)) ⋙ Functor.Fiber.fiberInclusion ⋙
        (T.sheaf (n + 1)).functor :=
  (congrArg (crystalPoint X n hm ⋙ ·) (K.mapObjects_read n)).trans
    ((congrArg (· ⋙ (K.pull n).functor) (MainEquivalence.crystalPoint_read X n hm)).trans
      (congrArg (Functor.Fiber.fiberInclusion ⋙ ·) (K.sheaf_pull n)))

/-- The reading of the colour of a crystal. -/
theorem read_crystal (A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))) :
    (K.read n).obj ((mapObjects (CommonLabels.forget.{u + 1} (Fin (n + 1))) hg).obj
        ((crystalPoint X n hm).obj A)) =
      ((T.readings (n + 1)).obj ((pullbackColourMap hm (G.tuple (n + 1))).obj A)).1 :=
  Functor.congr_obj (K.crystalPoint_read n) A

variable {x y : BaseChange (BaseSlots.forget.{u} (Fin (n + 1))) P}
  {A B : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))}

/-- The crystal of a base colour as an operation. -/
def op (γ : (baseColours hc (n + 1)).obj x ⟶
      (mapObjects (CommonLabels.forget _) hg).obj ((crystalPoint X n hm).obj A)) :
    T.Op x ((pullbackColourMap hm (G.tuple (n + 1))).obj A) :=
  (K.select n).app x ≫ (K.read n).map γ ≫ eqToHom (K.read_crystal A)

private theorem selection_comp_comp {C : Type*} [Category* C] {Q : C ⥤ FinPtd.{u + 1}} {a b c : C}
    {d : Colour Q} (s : a ⟶ b) (f : b ⟶ c) (h : c = d.1) :
    selection (P := Q) (x := d) (s ≫ f ≫ eqToHom h) =
      Q.map s ≫ Q.map f ≫ eqToHom ((congrArg Q.obj h).trans d.2) := by
  subst h
  simp [selection]

private theorem comp_conj_comp {C : Type*} [Category* C] {a b c d e b' : C} (h : a = b) (f : b ⟶ c)
    (h₁ : c = d) (h₂ : d = c) (g : c ⟶ e) (h₃ : e = b') (h₄ : b' = e) :
    (eqToHom h ≫ f ≫ eqToHom h₁) ≫ (eqToHom h₂ ≫ g ≫ eqToHom h₃) ≫ eqToHom h₄ =
      eqToHom h ≫ f ≫ g := by
  subst h₁ h₃ h
  simp

theorem positions_op (γ : (baseColours hc (n + 1)).obj x ⟶
    (mapObjects (CommonLabels.forget _) hg).obj ((crystalPoint X n hm).obj A)) :
    (K.op γ).positions = eqToHom (Functor.congr_obj (T.read_comp (n + 1)) x) ≫
      (CommonSlots.colourPositions.{u} (Fin (n + 1))).forgetOthers.app x.base.obj ≫
        FactorisationOperad.toFinPtd.map γ.base.1 := by
  refine (selection_comp_comp _ _ (K.read_crystal A)).trans ?_
  have h₁ := K.map_select x
  have h₂ := Functor.congr_hom (K.read_comp n) γ
  refine (congrArg₂ (· ≫ · ≫ eqToHom _) h₁ h₂).trans ?_
  exact comp_conj_comp _ _ _ _ _ _ _

theorem isUniversalArrow_op {γ : (baseColours hc (n + 1)).obj x ⟶
    (mapObjects (CommonLabels.forget _) hg).obj ((crystalPoint X n hm).obj A)}
    (h : IsIso γ.total) : IsUniversalArrow (Z (n + 1)) (K.op γ) :=
  (K.isUniversalArrow_select x).comp ((K.isUniversalArrow_read h).comp
    (isUniversalArrow_of_isIso _))

theorem op_comp (h : y ⟶ x) (γ : (baseColours hc (n + 1)).obj x ⟶
    (mapObjects (CommonLabels.forget _) hg).obj ((crystalPoint X n hm).obj A)) :
    K.op ((baseColours hc (n + 1)).map h ≫ γ) = OpTo.comp ((T.read (n + 1)).map h) (K.op γ) := by
  have e := (K.select n).naturality h
  refine (congrArg (fun f => _ ≫ f ≫ eqToHom _) ((K.read n).map_comp _ _)).trans ?_
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact (congrArg (· ≫ _) e.symm).trans (Category.assoc _ _ _)

private theorem comp_comp_conj {C : Type*} [Category* C] {a b c d c' d' : C} (s : a ⟶ b) (f : b ⟶ c)
    (g : c ⟶ d) (h : d = d') (h' : c = c') (g' : c' ⟶ d') (e : g ≫ eqToHom h = eqToHom h' ≫ g') :
    s ≫ (f ≫ g) ≫ eqToHom h = (s ≫ f ≫ eqToHom h') ≫ g' := by
  simp only [Category.assoc, e]

/-- Equal functors agree on maps. -/
private theorem map_comp_eqToHom {C D : Type*} [Category* C] [Category* D] {F F' : C ⥤ D}
    (h : F = F') {a b : C} (f : a ⟶ b) : F.map f ≫ eqToHom (Functor.congr_obj h b) =
      eqToHom (Functor.congr_obj h a) ≫ F'.map f := by
  subst h
  simp

theorem op_map (s : A ⟶ B) (γ : (baseColours hc (n + 1)).obj x ⟶
    (mapObjects (CommonLabels.forget _) hg).obj ((crystalPoint X n hm).obj A)) :
    K.op (γ ≫ (mapObjects (CommonLabels.forget _) hg).map ((crystalPoint X n hm).map s)) =
      OpTo.map (K.op γ) ((pullbackColourMap hm (G.tuple (n + 1))).map s) :=
  (congrArg (fun f => _ ≫ f ≫ eqToHom _) ((K.read n).map_comp _ _)).trans
    (comp_comp_conj _ _ _ _ _ _ (map_comp_eqToHom (K.crystalPoint_read n) s))

variable {m : ℕ} {φ : Fin (m + 1) → Fin (n + 1)}

theorem heq_read_map {A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} m))}
    {ψ : (relabelObjects φ).obj ((crystalPoint X m hm).obj A) ⟶ (crystalPoint X n hm).obj B}
    {f : (crystalRelabel X hm φ).obj A ⟶ B}
    (h : (crystalOp hm B).comp ((crystalRead X n hm).map ψ) =
      (CrystalOp.relabel φ (crystalOp hm A)).map f) :
    HEq ((K.read n).map ((mapObjects (CommonLabels.forget.{u + 1} (Fin (n + 1))) hg).map ψ))
      ((T.readings (n + 1)).map ((pullbackColourMap hm (G.tuple (n + 1))).map f)).1 := by
  refine (Functor.hcongr_hom (K.mapObjects_read n) ψ).trans (HEq.trans ?_
    (Functor.hcongr_hom (K.sheaf_pull n) f.1))
  exact heq_map (K.pull n).functor (read_relabel_crystalPoint φ A)
    (Functor.congr_obj (MainEquivalence.crystalPoint_read X n hm) B) (heq_crystalRead_map h)

private theorem comp_eq_of_heq {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {a b c d : C} {s : a ⟶ b} {r : b ⟶ c} (h : c = d) {a' b' c' d' e e' e'' : D} {s' : a' ⟶ b'}
    {ha : a' = F.obj a} {hb : F.obj b = b'} (hs : s' = eqToHom ha ≫ F.map s ≫ eqToHom hb)
    {r' : b' ⟶ c'} {hc : F.obj c = c'} (hr : r' = eqToHom hb.symm ≫ F.map r ≫ eqToHom hc)
    {v : c' ⟶ e} {w : e' ⟶ e''} (hv : HEq v w) (he : e = e'') {i : F.obj d ⟶ d'}
    {hd : F.obj d = d'} (hi : i = eqToHom hd) (h' : d' = e') :
    s' ≫ (r' ≫ v) ≫ eqToHom he = ((eqToHom ha ≫ F.map (s ≫ r ≫ eqToHom h) ≫ i) ≫ eqToHom h') ≫
      w := by
  subst h ha hb hc hd h' he
  rw [hs, hr, hi, eq_of_heq hv]
  simp

theorem op_relabel {x : BaseChange (BaseSlots.forget.{u} (Fin (m + 1))) P}
    {A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} m))}
    (γ : (baseColours hc (m + 1)).obj x ⟶
      (mapObjects (CommonLabels.forget _) hg).obj ((crystalPoint X m hm).obj A))
    {ψ : (relabelObjects φ).obj ((crystalPoint X m hm).obj A) ⟶ (crystalPoint X n hm).obj B}
    {f : (crystalRelabel X hm φ).obj A ⟶ B}
    (h : (crystalOp hm B).comp ((crystalRead X n hm).map ψ) =
      (CrystalOp.relabel φ (crystalOp hm A)).map f) :
    K.op (x := (BaseSlots.relabelObjects P φ).obj x)
        ((relabelObjects φ).map γ ≫ (mapObjects (CommonLabels.forget _) hg).map ψ) =
      OpTo.map (T.relabel φ (K.op γ)) (eqToHom (G.relabel_pullCrystals φ A) ≫
        (pullbackColourMap hm (G.tuple (n + 1))).map f) := by
  refine Eq.trans ?_ ((OpTo.map_comp _ _ _).trans (congrArg (OpTo.map · _)
    (OpTo.map_eqToHom _ (G.relabel_pullCrystals φ A)))).symm
  refine (congrArg (fun u => _ ≫ u ≫ eqToHom _) ((K.read n).map_comp _ _)).trans ?_
  exact comp_eq_of_heq (T.pull φ).functor (K.read_crystal A) (K.select_relabel φ x)
    (Functor.congr_hom (K.relabel_read φ) γ) (K.heq_read_map h) (K.read_crystal B)
      (T.pullReadings_app φ _) _

/-- **Base colours are read as crystals.** -/
def crystalOps : CrystalOps T hg hm hc where
  op := K.op
  positions_op := K.positions_op
  isUniversalArrow_op := K.isUniversalArrow_op
  op_comp := K.op_comp
  op_map := K.op_map
  op_relabel _ _ _ _ γ _ _ h := K.op_relabel γ h

end ColourRead

end SatakeTheory.MainEquivalence
