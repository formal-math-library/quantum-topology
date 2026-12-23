import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SystemOperations

/-!
# Operations to sheaves on local systems, at other labels and from colours

Operations to sheaves on local systems with points are pulled back along maps of labels, and those
of the colours are restricted to the neighbourhoods of the points.  Both keep tensor products, and
they commute.

## Main results

* `SatakeTheory.MainEquivalence.SystemOp.relabel_tensor`: tensor products at other labels.
* `SatakeTheory.MainEquivalence.SystemOp.ofColours_tensor`: tensor products of colours.
* `SatakeTheory.MainEquivalence.SystemOp.relabel_ofColours`: colours at other labels.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement InfinityCat
  InfinityCat.Operators LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open CategoryTheory.Functor.LaxMonoidal
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)

noncomputable section

namespace SatakeTheory.MainEquivalence.SystemOp

open CommonSlots

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒳 𝒴 : Type*} [Category* 𝒳] [Category* 𝒴] {P' : 𝒳 ⥤ FactorisationOperad.{u + 1}}
  {𝒞 : ℕ → Type*} [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}}
  {R : SheafReading hm X W P' O} {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}} {c : 𝒴 ⥤ 𝒳} {ℰ : ℕ → Type*}
  [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} (T : SystemReading R P c Z) {m n : ℕ}

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
/-- Equal functors agree on maps. -/
private theorem map_comp_eqToHom {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} (h : F = G)
    {a b : C} (f : a ⟶ b) : F.map f ≫ eqToHom (Functor.congr_obj h b) =
      eqToHom (Functor.congr_obj h a) ≫ G.map f := by
  subst h
  simp

/-- The comparisons at other labels are identifications. -/
theorem pullSystems_app (φ : Fin m → Fin n)
    (A : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin m)))) :
    ((pullSystems T φ).app A).1 = eqToHom (Functor.congr_obj (T.sheaf_pull φ) A.1) := by
  have h := congrArg Subtype.val (colourFunctorCongr_app (isOperatorCategory_homotopyIndex _)
    (T.isOperatorCategory n) (OperatorMap.ext' (T.sheaf_pull φ) : (T.sheaf m).comp (T.pull φ) =
      (systemTuples.relabel hm X W φ).comp (T.sheaf n)) A)
  refine (Category.id_comp _).trans ((Category.comp_id _).trans (h.trans ?_))
  exact eqToHom_map Functor.Fiber.fiberInclusion _

/-- The comparisons of restrictions are identifications. -/
theorem restrictReadings_app (n : ℕ) (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))) :
    ((restrictReadings T n).app A).1 = eqToHom (Functor.congr_obj (T.sheaf_restrict n) A.1) := by
  have h := congrArg Subtype.val (colourFunctorCongr_app (isOperatorCategory_homotopyIndex _)
    (T.isOperatorCategory (n + 1)) (OperatorMap.ext' (T.sheaf_restrict n) :
      (R.sheaf n).comp (T.restrict n) =
        (systemTuples.restrict hm X W n).comp (T.sheaf (n + 1))) A)
  refine (Category.id_comp _).trans ((Category.comp_id _).trans (h.trans ?_))
  exact eqToHom_map Functor.Fiber.fiberInclusion _

section Labels

variable {x y : BaseChange (forget.{u + 1} (Fin m)) P}
  {A B : ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin m)))} (φ : Fin m → Fin n)

theorem relabel_comp (p : y ⟶ x) (u : SystemOp T x A) :
    relabel T φ (OpTo.comp ((T.read m).map ((levelObjects P 0 m).map p)) u) =
      (relabel T φ u).comp
        ((T.read n).map ((levelObjects P 0 n).map ((relabelModules P φ).map p))) := by
  refine (congrArg (_ ≫ ·) (OpTo.push_comp _ _ _ u)).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (map_comp_eqToHom (T.relabel_read φ)
    ((levelObjects P 0 m).map p)).symm).trans (Category.assoc _ _ _))

theorem disjoint_relabel {u : SystemOp T x A} {v : SystemOp T x B}
    (H : Operators.Disjoint u.positions v.positions) :
    Operators.Disjoint (relabel T φ u).positions (relabel T φ v).positions :=
  OpTo.disjoint_comp _ (OpTo.disjoint_push _ _ H)

theorem relabel_tensor {u : SystemOp T x A} {v : SystemOp T x B}
    (H : Operators.Disjoint u.positions v.positions) :
    relabel T φ (OpTo.tensor u v H) =
      ((relabel T φ u).tensor (relabel T φ v) (disjoint_relabel T φ H)).map
        (μ (systemRelabel φ) A B) := by
  refine (congrArg (_ ≫ ·) (OpTo.push_tensor _ _ H)).trans ?_
  exact (OpTo.comp_map _ _ _).symm.trans (congrArg (OpTo.map · _) (OpTo.comp_tensor _ _))

end Labels

section Colours

variable {x y : BaseChange (forget.{u + 1} (Fin (n + 1))) P}
  {A B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))}

variable (x) in
/-- Only the colours are read. -/
abbrev readColours : (T.read (n + 1)).obj ((levelObjects P 0 (n + 1)).obj x) ⟶
    (T.restrict n).functor.obj ((R.read n).obj ((colourObjects T.keepsLifts (n + 1)).obj x)) :=
  (T.read (n + 1)).map ((keepColours P (n + 1)).app x) ≫
    eqToHom (Functor.congr_obj (T.colours_read n) x)

theorem readColours_naturality (p : y ⟶ x) : readColours T y ≫ (T.restrict n).functor.map
      ((R.read n).map ((colourObjects T.keepsLifts (n + 1)).map p)) =
    (T.read (n + 1)).map ((levelObjects P 0 (n + 1)).map p) ≫ readColours T x := by
  have h := map_comp_eqToHom (T.colours_read n) p
  have h' := congrArg (T.read (n + 1)).map ((keepColours P (n + 1)).naturality p)
  rw [Functor.map_comp, Functor.map_comp] at h'
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h.symm).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h'.symm).trans (Category.assoc _ _ _))

theorem ofColours_comp (p : y ⟶ x) (u : SheafOp R ((colourObjects T.keepsLifts (n + 1)).obj x) A) :
    ofColours T (OpTo.comp ((R.read n).map ((colourObjects T.keepsLifts (n + 1)).map p)) u) =
      (ofColours T u).comp ((T.read (n + 1)).map ((levelObjects P 0 (n + 1)).map p)) := by
  refine (congrArg (_ ≫ ·) (OpTo.push_comp _ _ _ u)).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (readColours_naturality T p)).trans
    (Category.assoc _ _ _))

theorem disjoint_ofColours {u : SheafOp R ((colourObjects T.keepsLifts (n + 1)).obj x) A}
    {v : SheafOp R ((colourObjects T.keepsLifts (n + 1)).obj x) B}
    (H : Operators.Disjoint u.positions v.positions) :
    Operators.Disjoint (ofColours T u).positions (ofColours T v).positions :=
  OpTo.disjoint_comp _ (OpTo.disjoint_push _ _ H)

theorem ofColours_tensor {u : SheafOp R ((colourObjects T.keepsLifts (n + 1)).obj x) A}
    {v : SheafOp R ((colourObjects T.keepsLifts (n + 1)).obj x) B}
    (H : Operators.Disjoint u.positions v.positions) :
    ofColours T (OpTo.tensor u v H) =
      ((ofColours T u).tensor (ofColours T v) (disjoint_ofColours T H)).map
        (μ (systemRestrict hm X W n) A B) := by
  refine (congrArg (_ ≫ ·) (OpTo.push_tensor _ _ H)).trans ?_
  exact (OpTo.comp_map _ _ _).symm.trans (congrArg (OpTo.map · _) (OpTo.comp_tensor _ _))

instance : IsIso (restrictReadings T n) :=
  inferInstanceAs (IsIso ((colourFunctorComp (isOperatorCategory_homotopyIndex _)
    (R.isOperatorCategory n) (T.isOperatorCategory (n + 1)) (R.sheaf n) (T.restrict n)).inv ≫
    (colourFunctorCongr _ _ (OperatorMap.ext' (T.sheaf_restrict n) :
      (R.sheaf n).comp (T.restrict n) =
        (systemTuples.restrict hm X W n).comp (T.sheaf (n + 1)))).hom ≫
      (colourFunctorComp (isOperatorCategory_homotopyIndex _) (isOperatorCategory_homotopyIndex _)
        (T.isOperatorCategory (n + 1)) (systemTuples.restrict hm X W n) (T.sheaf (n + 1))).hom))

/-- Only the colours are read: this is universal. -/
theorem isUniversalArrow_readColours : IsUniversalArrow (Z (n + 1)) (readColours T x) := by
  have : P.IsHomLift (𝟙 x.base.operator) (𝟙 x.total) := IsHomLift.id x.obj_total
  exact (T.isUniversalArrow_read ((keepColours P (n + 1)).app x)
    (.of_isIso P (𝟙 x.base.operator) (𝟙 x.total))).comp (isUniversalArrow_of_isIso _)

theorem isUniversalArrow_ofColours {u : SheafOp R ((colourObjects T.keepsLifts (n + 1)).obj x) A}
    (hu : IsUniversalArrow (O n) u) : IsUniversalArrow (Z (n + 1)) (ofColours T u) :=
  have : IsIso ((restrictReadings T n).app A).1 :=
    ⟨(inv ((restrictReadings T n).app A)).1, congrArg Subtype.val
      (IsIso.hom_inv_id ((restrictReadings T n).app A)), congrArg Subtype.val
        (IsIso.inv_hom_id ((restrictReadings T n).app A))⟩
  (isUniversalArrow_readColours T).comp (((T.restrict n).preservesUniversal u hu).comp
    (isUniversalArrow_of_isIso ((restrictReadings T n).app A).1))

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
private theorem map_conj_eqToHom {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (F : C ⥤ E) (G : D ⥤ E) {a b c d e : C} {p : a ⟶ b} (hb : b = c) {q : c ⟶ d} (hd : d = e)
    {c' d' e' f' : D} {q' : d' ⟶ e'} {a' b' z w : E} {p' : a' ⟶ b'} (hc' : c' = d') (he' : e' = f')
    (ha : a' = F.obj a) (hp : ∃ h, p' ≫ eqToHom h = eqToHom ha ≫ F.map p)
    (hq : ∃ h h', G.map q' ≫ eqToHom h = eqToHom h' ≫ F.map q) (hz : F.obj e = z)
    (hb' : b' = G.obj c') (hw : G.obj f' = w) (hwz : w = z) :
    eqToHom ha ≫ F.map ((p ≫ eqToHom hb) ≫ q ≫ eqToHom hd) ≫ eqToHom hz =
      ((p' ≫ eqToHom hb') ≫ G.map (eqToHom hc' ≫ q' ≫ eqToHom he') ≫ eqToHom hw) ≫
        eqToHom hwz := by
  obtain ⟨h₁, hp⟩ := hp
  obtain ⟨h₂, h₃, hq⟩ := hq
  subst hb hd hc' he' ha hz hw hb'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp, Functor.map_comp] at hp hq ⊢
  rw [← hp, Category.assoc, Category.assoc, hq]

/-- The restriction of a pullback. -/
theorem relabel_restrict (φ : Fin (m + 1) → Fin (n + 1))
    (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} m))) :
    (systemRestrict hm X W n).obj ((sheafRelabel φ).obj A) =
      (systemRelabel φ).obj ((systemRestrict hm X W m).obj A) :=
  (Functor.congr_obj (pullbackColourMap_comp hm rfl) A).trans
    (Functor.congr_obj (pullbackColourMap_comp hm (restrictToTuple_spreadDiagonal X W _).symm)
      A).symm

theorem relabel_ofColours (φ : Fin (m + 1) → Fin (n + 1))
    {x : BaseChange (forget.{u + 1} (Fin (m + 1))) P}
    {A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} m))}
    (u : SheafOp R ((colourObjects T.keepsLifts (m + 1)).obj x) A) :
    relabel T φ (ofColours T u) = (ofColours T (x := (relabelModules P φ).obj x)
      (SheafOp.relabel R φ u)).map (eqToHom (relabel_restrict φ A)) := by
  refine (congrArg (eqToHom _ ≫ ·) (congrArg₂ (· ≫ ·) (congrArg (T.pull φ).functor.map
    (congrArg (readColours T x ≫ ·) (congrArg ((T.restrict m).functor.map u ≫ ·)
      (restrictReadings_app T m A)))) (pullSystems_app T φ _))).trans ?_
  have e : (SheafOp.relabel R φ u : _) = eqToHom _ ≫ (R.pull φ).functor.map u ≫ eqToHom _ :=
    congrArg (eqToHom _ ≫ ·) (congrArg (_ ≫ ·) (pullReadings_app R φ A))
  refine (map_conj_eqToHom (T.pull φ).functor (T.restrict n).functor _ _
    (Functor.congr_obj (R.relabel_read φ) _) (Functor.congr_obj (R.sheaf_pull φ) A.1) _
    ⟨_, map_comp_eqToHom (T.relabel_read φ) ((keepColours P (m + 1)).app x)⟩
    ⟨_, _, map_comp_eqToHom (T.restrict_pull φ) u⟩ _
    (Functor.congr_obj (T.colours_read n) ((relabelModules P φ).obj x))
    (Functor.congr_obj (T.sheaf_restrict n) ((sheafRelabel φ).obj A).1)
    (congrArg (fun z => ((systemReadings T (n + 1)).obj z).1) (relabel_restrict φ A))).trans
      (Eq.symm ?_)
  refine (OpTo.map_eqToHom _ _).trans (congrArg (· ≫ eqToHom _) ?_)
  exact congrArg (readColours T _ ≫ ·) (congrArg₂ (· ≫ ·) (congrArg (T.restrict n).functor.map e)
    (restrictReadings_app T n _))

end Colours

end SatakeTheory.MainEquivalence.SystemOp

end
