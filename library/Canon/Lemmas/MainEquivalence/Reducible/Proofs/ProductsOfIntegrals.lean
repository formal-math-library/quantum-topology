import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.PowersOfIntegrals
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LabelWords

/-!
# Products of integrals

The product of the integrals of several sheaves over a proper curve is the integral, over the tuples
of points, of the product of the values of the sheaves at the entries.

## Main results

* `SatakeTheory.MainEquivalence.isTensorUniversal_tupleMap`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne MonoidalCategory
  SatakeTheory.CoarseFunctor SatakeTheory.Tori Functor.LaxMonoidal _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

/-- An isomorphism put before both sides of an equality. -/
theorem trans_hom_comp_eq {C : Type*} [Category* C] {a b b' c d d₁ e : C} (i : a ≅ b) {s : b = b'}
    {f : b' ⟶ c} {g : c ⟶ e} {x : b ⟶ d} {t : d ⟶ d₁} {v v' : d₁ ⟶ e}
    (h : eqToHom s ≫ f ≫ g = x ≫ t ≫ v) (h' : v' = v) :
    (i ≪≫ eqToIso s).hom ≫ f ≫ g = (i.hom ≫ x ≫ t) ≫ v' := by
  rw [h', Iso.trans_hom, eqToIso.hom, Category.assoc, h, Category.assoc, Category.assoc]

section Formal

variable {C D D' : Type*} [Category* C] [Category* D] [Category* D'] [MonoidalCategory C]
  [MonoidalCategory D] [MonoidalCategory D'] [BraidedCategory C] [BraidedCategory D']
  {q : D ⥤ D'} [q.Monoidal] {r : D' ⥤ C} [r.Braided] {N : D'} {X Y : D} {θ : N ⟶ q.obj X}
  (hθ : IsTensorUniversal q θ)

include hθ

/-- Products of arrows that are universal along two functors. -/
theorem isTensorUniversal_comp_arrowMul {B : C} {y : B ⟶ r.obj (q.obj Y)}
    (hy : IsTensorUniversal r y) : IsTensorUniversal (q ⋙ r) (arrowMul (q ⋙ r) (r.map θ) y) := by
  have h := arrowMul_comp (F := r) (a := 𝟙 (r.obj N)) (b := y) θ (𝟙 (q.obj Y))
  rw [Category.id_comp, r.map_id, Category.comp_id] at h
  rw [h]
  exact ((hy.tensorLeft N).comp_iff _).2 (hθ.tensor Y)

/-- One factor more in the product of a tuple of arrows. -/
theorem isTensorUniversal_arrowMul_tupleMap {p : D ⥤ C} [p.Monoidal] (e : q ⋙ r ≅ p)
    [NatTrans.IsMonoidal e.hom] {a₀ : C} (i : a₀ ≅ r.obj N) {n : ℕ} {a : Fin n → C} {X' : Fin n → D}
    (y : ∀ j, a j ⟶ p.obj (X' j))
    (hy : IsTensorUniversal r (tupleMap r fun j => y j ≫ e.inv.app (X' j))) :
    IsTensorUniversal p (arrowMul p (i.hom ≫ r.map θ ≫ e.hom.app X) (tupleMap p y)) := by
  have h₁ := tupleMap_app e.inv y
  have h₂ := tupleMap_map q r (fun j => y j ≫ e.inv.app (X' j)) fun j => 𝟙 (q.obj (X' j))
  simp only [CategoryTheory.Functor.map_id, Category.comp_id] at h₂
  have := isIso_tupleMap q fun j => 𝟙 (q.obj (X' j))
  have hb : IsTensorUniversal r (tupleMap p y ≫ e.inv.app _) :=
    hy.of_iso (Iso.refl _) (asIso (tupleMap q fun j => 𝟙 _))
      (by rw [h₁, ← h₂, Iso.refl_hom, Category.id_comp, asIso_hom])
  have h₃ := (isTensorUniversal_comp_arrowMul hθ hb).of_iso (i ⊗ᵢ Iso.refl _) (Iso.refl _)
    (a' := arrowMul (q ⋙ r) (i.hom ≫ r.map θ) (tupleMap p y ≫ e.inv.app _)) (by
      rw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id, tensorIso_hom,
        Iso.refl_hom, ← comp_arrowMul, Category.id_comp])
  have h₄ := (IsTensorUniversal.comp_app_iff e).2 h₃
  rwa [← arrowMul_comp_app, Category.assoc, Category.assoc, Iso.inv_hom_id_app,
    Category.comp_id] at h₄

end Formal

/-- There is one tuple without labels. -/
theorem isIso_proj_tuplesDeRham {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))
    (κ : Type u) [IsEmpty κ] : IsIso (tuplesDeRham X κ).proj := by
  have h (c : CommAlgCat.{u} k) (x y : (tupleFunctor X κ).obj c) : x = y :=
    ULift.ext _ _ (funext isEmptyElim)
  refine (NatTrans.isIso_iff_isIso_app _).2 fun ⟨n⟩ => (isIso_iff_bijective _).2 ⟨?_, fun σ => ?_⟩
  · intro x y hxy
    obtain ⟨σ, x, rfl⟩ := exists_elementsOverMk (animatedAlgebras.reducedPiZero k) x
    obtain ⟨τ, y, rfl⟩ := exists_elementsOverMk (animatedAlgebras.reducedPiZero k) y
    obtain rfl : σ = τ :=
      (fst_elementsOverMk _ σ x).symm.trans (hxy.trans (fst_elementsOverMk _ τ y))
    exact congrArg (elementsOverMk _ _ σ) (h _ _ _)
  · exact ⟨elementsOverMk _ _ σ ⟨isEmptyElim⟩, fst_elementsOverMk _ σ _⟩

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

/-- Arrows that are universal along a map stay universal after tensoring. -/
theorem isTensorUniversal_of_isUniversalArrowTo {S Z : Prestack k} {q : S ⟶ Z}
    (hq : IsUniversallyLeftAdjointable q) {A : sheafColours S} {C : sheafColours Z}
    {θ : A ⟶ (colourPullback q).obj C} (hθ : (colourPullback q).IsUniversalArrowTo θ) :
    IsTensorUniversal (colourPullback q) θ := fun K => by
  have := quasicategory_dgAlgebra k
  rw [arrowMul, tensorHom_id]
  exact isUniversalArrowTo_whiskerRight_colourPullback (isCoCartesianFamily_moduleFamilyProj k) hq
    hθ K

/-- Pullback along a composite. -/
theorem exists_colourPullback_triangle {S Z T : Prestack k} {q : S ⟶ Z} {r : T ⟶ S} {p : T ⟶ Z}
    (w : r ≫ q = p) : ∃ e : colourPullback q ⋙ colourPullback r ≅ colourPullback p,
      NatTrans.IsMonoidal e.hom ∧ ∀ A, ∃ h, e.hom.app A = eqToHom h := by
  subst w
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  exact ⟨pullbackColourMapComp hm r q, inferInstance, exists_pullbackColourMapComp_app hm r q⟩

/-- Restrictions of arrows, in two steps. -/
theorem map_arrowAlong {P R S D T : Prestack k} {s : P ⟶ R} {q : R ⟶ S} {t : P ⟶ D} {p : D ⟶ S}
    (w : s ≫ q = t ≫ p) {M : sheafColours R} {C : sheafColours S}
    (x : M ⟶ (colourPullback q).obj C) {u' : T ⟶ P} {u : T ⟶ R} (hu : u' ≫ s = u) {r : T ⟶ D}
    (hr : u' ≫ t = r) {v : T ⟶ S} (hv : u ≫ q = v) (hv' : r ≫ p = v) :
    eqToHom (colourPullback_obj_of_comp hu M) ≫ (colourPullback u').map (arrowAlong w x) ≫
        eqToHom (colourPullback_obj_of_comp hr _).symm =
      (colourPullback u).map x ≫ eqToHom (colourPullback_obj_of_comp hv C).symm ≫
        eqToHom (colourPullback_obj_of_comp hv' C) := by
  refine eq_of_heq ((eqToHom_comp_heq _ _).trans ((CategoryTheory.comp_eqToHom_heq _ _).trans ?_))
  rw [eqToHom_trans]
  refine HEq.trans ?_ (CategoryTheory.comp_eqToHom_heq _ _).symm
  exact (map_heq _ rfl (colourPullback_obj_eq w C).symm (arrowAlong_heq w x)).trans
    (colourPullback_map_heq hu x)

omit [CharZero k] in
/-- A tuple with one entry more over `Z` is a tuple over the product of `Z` with the curve. -/
theorem isPullback_tuple_succ {Z T : Prestack k} {n : ℕ} {p : T ⟶ Z} {y : T ⟶ pointTuples X (n + 1)}
    (sq : IsPullback (Hom.points p) (Hom.points y) Z.proj (pointTuples X (n + 1)).proj) :
    IsPullback (Hom.points (prod.lift p (y ≫ entryPoint X ⟨0⟩)))
      (Hom.points (y ≫ tuplesDiagonal X fun j : ULift.{u} (Fin n) => ⟨j.down.succ⟩))
      (prod Z (schemeDeRham X)).proj (pointTuples X n).proj := by
  let φ (_ : PUnit.{u + 1}) : ULift.{u} (Fin (n + 1)) := ⟨0⟩
  let ψ (j : ULift.{u} (Fin n)) : ULift.{u} (Fin (n + 1)) := ⟨j.down.succ⟩
  have hφ : Function.Bijective (Sum.elim φ ψ) := by
    refine ⟨?_, fun ⟨j⟩ => j.cases ⟨.inl ⟨⟩, rfl⟩ fun j => ⟨.inr ⟨j⟩, rfl⟩⟩
    rintro (_ | ⟨a⟩) (_ | ⟨b⟩) h
    · rfl
    · cases (Fin.succ_ne_zero _) (congrArg ULift.down h).symm
    · cases (Fin.succ_ne_zero _) (congrArg ULift.down h)
    · exact congrArg Sum.inr (ULift.ext _ _ (Fin.succ_injective _ (congrArg ULift.down h)))
  have : IsIso (entryPoint X PUnit.unit.{u + 1}) := isIso_entryPoint X
  have : IsIso (Hom.points (entryPoint X PUnit.unit.{u + 1})) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map (entryPoint X _)))
  have h₁ := (isPullback_tuplesDiagonal_of_bijective X hφ).paste_horiz (IsPullback.of_horiz_isIso
    (fst := Hom.points (entryPoint X PUnit.unit.{u + 1}))
    (snd := (tuplesDeRham X PUnit.{u + 1}).proj) (f := (schemeDeRham X).proj) (g := 𝟙 _)
    ⟨(Hom.points_proj _).trans (Category.comp_id _).symm⟩)
  have e₀ : Hom.points (tuplesDiagonal X φ) ≫ Hom.points (entryPoint X PUnit.unit) =
      Hom.points (entryPoint X (φ ⟨⟩)) := congrArg Hom.points (tuplesDiagonal_comp_entryPoint φ ⟨⟩)
  rw [Category.comp_id, e₀] at h₁
  have e₁ : Hom.points (prod.lift p (y ≫ entryPoint X ⟨0⟩)) ≫
      Hom.points (prod.fst Z (schemeDeRham X)) = Hom.points p :=
    congrArg Hom.points (prod.lift_fst _ _)
  have e₂ : Hom.points (prod.lift p (y ≫ entryPoint X ⟨0⟩)) ≫
      Hom.points (prod.snd Z (schemeDeRham X)) = Hom.points y ≫ Hom.points (entryPoint X ⟨0⟩) :=
    congrArg Hom.points (prod.lift_snd p (y ≫ entryPoint X ⟨0⟩))
  have h₂ : IsPullback (Hom.points (prod.fst Z (schemeDeRham X)))
      (Hom.points (prod.snd Z (schemeDeRham X))) Z.proj (schemeDeRham X).proj :=
    IsPullback.of_hasPullback _ _
  have h₃ : IsPullback (Hom.points (prod.lift p (y ≫ entryPoint X ⟨0⟩))) (Hom.points y)
      (Hom.points (prod.snd Z (schemeDeRham X))) (Hom.points (entryPoint X ⟨0⟩)) := by
    refine IsPullback.of_right ?_ e₂ h₂
    rw [e₁, Hom.points_proj]
    exact sq
  have h₄ := h₃.paste_vert h₁
  have e₃ : Hom.points (prod.snd Z (schemeDeRham X)) ≫ (schemeDeRham X).proj =
      (prod Z (schemeDeRham X)).proj := Hom.points_proj _
  rw [e₃] at h₄
  exact h₄

variable [IsProper X.hom]

/-- **Products of integrals**, over the tuples of points. -/
theorem isTensorUniversal_tupleMap_of_isPullback {n : ℕ} {Z T : Prestack k} {p : T ⟶ Z}
    {y : T ⟶ pointTuples X n}
    (sq : IsPullback (Hom.points p) (Hom.points y) Z.proj (pointTuples X n).proj)
    {A : Fin n → sheafColours (prod Z (schemeDeRham X))} {C : Fin n → sheafColours Z}
    {η : ∀ j, A j ⟶ (colourPullback (prod.fst Z (schemeDeRham X))).obj (C j)}
    (hη : ∀ j, (colourPullback _).IsUniversalArrowTo (η j)) {a : Fin n → sheafColours T}
    (i : ∀ j, a j ≅ (colourPullback (prod.lift p (y ≫ entryPoint X ⟨j⟩))).obj (A j)) :
    IsTensorUniversal (colourPullback p) (tupleMap (colourPullback p) fun j => (i j).hom ≫
      (colourPullback (prod.lift p (y ≫ entryPoint X ⟨j⟩))).map (η j) ≫
        eqToHom (colourPullback_obj_of_comp (prod.lift_fst _ _) (C j)).symm) := by
  induction n generalizing Z T with
  | zero =>
    have := isIso_proj_tuplesDeRham X (ULift.{u} (Fin 0))
    have hp : IsIso ((Over.forget _).map p.hom) := sq.isIso_fst_of_isIso
    have : IsIso p.hom := isIso_of_reflects_iso _ (Over.forget _)
    have : IsIso ((ObjectProperty.ι _).map p) := inferInstanceAs (IsIso p.hom)
    have : IsIso p := isIso_of_reflects_iso _ (ObjectProperty.ι _)
    have := Tori.isEquivalence_colourPullback (isPointwiseEquivalence_of_isIso p)
    exact IsTensorUniversal.of_isIso (ε (colourPullback p))
  | succ n ih =>
    have w := prod.lift_fst p (y ≫ entryPoint X ⟨0⟩)
    obtain ⟨e, _, he⟩ := exists_colourPullback_triangle w
    have he (A) : e.hom.app A = eqToHom (colourPullback_obj_of_comp w A).symm := (he A).choose_spec
    have he' (A) : e.inv.app A = eqToHom (colourPullback_obj_of_comp w A) := by
      rw [← cancel_epi (e.hom.app A), Iso.hom_inv_id_app, he, eqToHom_trans, eqToHom_refl]
    have hθ := isTensorUniversal_of_isUniversalArrowTo
      (isUniversallyLeftAdjointable_prodFst_schemeDeRham X Z) (hη 0)
    have key := isTensorUniversal_arrowMul_tupleMap hθ e (i 0) (fun j => (i j.succ).hom ≫
      (colourPullback (prod.lift p (y ≫ entryPoint X ⟨j.succ⟩))).map (η j.succ) ≫
        eqToHom (colourPullback_obj_of_comp (prod.lift_fst _ _) (C j.succ)).symm) ?_
    · rw [he] at key
      exact key
    let m : prod (prod Z (schemeDeRham X)) (schemeDeRham X) ⟶ prod Z (schemeDeRham X) :=
      prod.map (prod.fst Z (schemeDeRham X)) (𝟙 _)
    have wm : m ≫ prod.fst _ _ = prod.fst _ _ ≫ prod.fst _ _ := prod.map_fst _ _
    have hm (j : Fin n) := (isTensorUniversal_arrowAlong wm
      (isUniversallyLeftAdjointable_prodFst_schemeDeRham X Z) (leftFibrations_prodFst Z _)
        (isPullback_prodMap_fst (prod.fst Z (schemeDeRham X)) (schemeDeRham X))
          (hη j.succ)).isUniversalArrowTo
    have hu (j : Fin n) : prod.lift (prod.lift p (y ≫ entryPoint X ⟨0⟩))
        ((y ≫ tuplesDiagonal X fun j : ULift.{u} (Fin n) => ⟨j.down.succ⟩) ≫ entryPoint X ⟨j⟩) ≫ m =
          prod.lift p (y ≫ entryPoint X ⟨j.succ⟩) := by
      refine prod.hom_ext ?_ ?_
      · rw [Category.assoc, wm, ← Category.assoc, prod.lift_fst, prod.lift_fst, prod.lift_fst]
      · rw [Category.assoc, prod.map_snd, Category.comp_id, prod.lift_snd, prod.lift_snd,
          Category.assoc, tuplesDiagonal_comp_entryPoint]
    have key := ih (isPullback_tuple_succ sq) hm
      fun j => i j.succ ≪≫ eqToIso (colourPullback_obj_of_comp (hu j) _)
    refine (congrArg (fun k => IsTensorUniversal _ (tupleMap _ k)) (funext fun j => ?_)).mp key
    exact trans_hom_comp_eq (i j.succ)
      (map_arrowAlong wm (η j.succ) (hu j) (prod.lift_fst _ _) (prod.lift_fst _ _) w) (he' _)

/-- **Products of integrals.** The product of the integrals of several sheaves over a proper curve
is the integral, over the tuples of points, of the product of their values at the entries. -/
theorem isTensorUniversal_tupleMap {Z T : Prestack k} {n : ℕ} {p : T ⟶ Z} {y : T ⟶ pointTuples X n}
    [IsIso (prod.lift p y)] {A : Fin n → sheafColours (prod Z (schemeDeRham X))}
    {C : Fin n → sheafColours Z}
    {η : ∀ j, A j ⟶ (colourPullback (prod.fst Z (schemeDeRham X))).obj (C j)}
    (hη : ∀ j, (colourPullback _).IsUniversalArrowTo (η j)) {a : Fin n → sheafColours T}
    (i : ∀ j, a j ≅ (colourPullback (prod.lift p (y ≫ entryPoint X ⟨j⟩))).obj (A j)) :
    IsTensorUniversal (colourPullback p) (tupleMap (colourPullback p) fun j => (i j).hom ≫
      (colourPullback (prod.lift p (y ≫ entryPoint X ⟨j⟩))).map (η j) ≫
        eqToHom (colourPullback_obj_of_comp (prod.lift_fst _ _) (C j)).symm) := by
  have : IsIso (Hom.points (prod.lift p y)) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map (prod.lift p y)))
  have sq : IsPullback (Hom.points (prod.fst Z (pointTuples X n)))
      (Hom.points (prod.snd Z (pointTuples X n))) Z.proj (pointTuples X n).proj :=
    IsPullback.of_hasPullback _ _
  refine isTensorUniversal_tupleMap_of_isPullback
    (sq.of_iso (asIso (Hom.points (prod.lift p y))).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ?_ ?_ (by simp) (by simp)) hη i
  · rw [Iso.symm_hom, Iso.eq_inv_comp, Iso.refl_hom, Category.comp_id]
    exact congrArg Hom.points (prod.lift_fst p y)
  · rw [Iso.symm_hom, Iso.eq_inv_comp, Iso.refl_hom, Category.comp_id]
    exact congrArg Hom.points (prod.lift_snd p y)

end SatakeTheory.MainEquivalence

end
