import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.CharacterAdjoints
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.NewModules
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.TransformUnit
import Canon.Lemmas.SatakeTheory.Tori.Proofs.ColourValues

/-!
# Sheaves on local systems are detected by characters at tuples of points

A family whose modules are the sheaves on local systems with tuples of points, and in which the
orbit of colours gives families of characters their restrictions, embeds in the sections of colours.
So isomorphisms of sheaves on local systems are detected by the morphisms from these restrictions to
the pullbacks to all tuples of points.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.Tori.exists_adjoints_of_characterValues`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement SSet LanglandsSpectral DerivedGeometry.Prestack
  LanglandsTheory.ModuleLabels SymmetricMonoidalInfinityCategory
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace CategoryTheory

/-- A right adjoint of a functor followed by an equivalence gives one of the functor. -/
def Adjunction.ofCompEquivalence {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F : C ⥤ D} {e : D ⥤ E} [e.IsEquivalence] {G : E ⥤ C} (adj : F ⋙ e ⊣ G) : F ⊣ e ⋙ G :=
  (adj.comp e.asEquivalence.symm.toAdjunction).ofNatIsoLeft
    (Functor.isoWhiskerLeft F e.asEquivalence.unitIso.symm ≪≫ F.rightUnitor)

end CategoryTheory

namespace InfinityCat

/-- A left adjoint that factors through an equivalence on homotopy categories. -/
theorem exists_adjunction_of_equivalence {A B C D : SSet.QCat.{u}} {F : A ⟶ B} {E : B ⟶ C}
    {R : C ⟶ A} {O : C ⟶ D} {G : D ⟶ C} (a : Nonempty (InfinityCat.Adjunction (F ≫ E) R))
    (a' : Nonempty (InfinityCat.Adjunction O G)) {N : SSet.{u}} {p : B.obj ⟶ N} {M : N ⟶ D.obj}
    (hM : IsEquivalence M) {χ : hoFunctor.obj A.obj ⥤ hoFunctor.obj B.obj}
    (i : Nonempty ((hoFunctor.map F.hom).toFunctor ≅ χ))
    (j : Nonempty (χ ⋙ (hoFunctor.map (E.hom ≫ O.hom)).toFunctor ≅
      χ ⋙ (hoFunctor.map (p ≫ M)).toFunctor)) {K : hoFunctor.obj B.obj ⥤ hoFunctor.obj N}
    (hK : K = (hoFunctor.map p).toFunctor) :
    Nonempty (χ ⋙ K ⊣ (hoFunctor.map (M ≫ G.hom ≫ R.hom)).toFunctor) := by
  subst hK
  obtain ⟨a⟩ := a
  obtain ⟨a'⟩ := a'
  obtain ⟨c⟩ := a.nonempty_comp a'
  obtain ⟨i⟩ := i
  obtain ⟨j⟩ := j
  have e : (hoFunctor.map (F.hom ≫ E.hom ≫ O.hom)).toFunctor ≅
      (χ ⋙ (hoFunctor.map p).toFunctor) ⋙ (hoFunctor.map M).toFunctor :=
    eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)) ≪≫
      Functor.isoWhiskerRight i _ ≪≫ j ≪≫ Functor.isoWhiskerLeft χ
        (eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)))
  exact ⟨(@Adjunction.ofCompEquivalence _ _ _ _ _ _ _ _ (isEquivalence_hoFunctor_map hM) _
    (c.homotopyCategoryAdjunction.ofNatIsoLeft e)).ofNatIsoRight
      (eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm)⟩

/-- Isomorphisms are detected by functors that factor up to equivalence. -/
theorem isIso_of_factorisations {S A B : SSet.{u}} [Quasicategory S] {i : S ⟶ A}
    (hi : IsEquivalence i) {y : A ⟶ B} {ι : Type*} {J : ι → Type*} {D T U V : ι → SSet.{u}}
    [∀ m, Quasicategory (D m)] [∀ m, Quasicategory (V m)] {v : ∀ m, B ⟶ U m}
    {r : ∀ m, J m → (U m ⟶ V m)} (hr : ∀ {x z : A _⦋0⦌} (e : Edge x z),
      (∀ m l, IsInvertibleEdge (e.map (y ≫ v m ≫ r m l))) → IsInvertibleEdge e)
    {w : ∀ m, A ⟶ D m} {g : ∀ m, D m ⟶ U m} (h : ∀ m, y ≫ v m = w m ≫ g m) {p : ∀ m, S ⟶ T m}
    {M : ∀ m, T m ⟶ D m} (h' : ∀ m, AreNaturallyEquivalent (i ≫ w m) (p m ≫ M m))
    {K : ∀ m, hoFunctor.obj S ⥤ hoFunctor.obj (T m)}
    (hK : ∀ m, K m = (hoFunctor.map (p m)).toFunctor) {x z : hoFunctor.obj S} (f : x ⟶ z)
    (hf : ∀ m l, IsIso ((hoFunctor.map (M m ≫ g m ≫ r m l)).toFunctor.map ((K m).map f))) :
    IsIso f := by
  obtain rfl : K = fun m => (hoFunctor.map (p m)).toFunctor := funext hK
  refine isIso_of_forall_isIso_hoFunctor (ι := Σ m, J m) (G := fun t => i ≫ y ≫ v t.1 ≫ r t.1 t.2)
    (fun {x z} e he => hi.isInvertibleEdge_of_map e (hr _ fun m l => he ⟨m, l⟩)) f fun ⟨m, l⟩ => ?_
  have e : i ≫ y ≫ v m ≫ r m l = (i ≫ w m) ≫ g m ≫ r m l := by
    rw [reassoc_of% h m, Category.assoc]
  have h₂ : AreNaturallyEquivalent (p m ≫ M m ≫ g m ≫ r m l) ((i ≫ w m) ≫ g m ≫ r m l) :=
    (congrArg (AreNaturallyEquivalent · _) (Category.assoc _ _ _)).mp
      ((h' m).symm.comp_right (g m ≫ r m l))
  obtain ⟨a⟩ := h₂.nonempty_iso_comp
  dsimp only
  rw [e]
  exact (NatIso.isIso_map_iff a f).1 (hf m l)

end InfinityCat

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} {Λ : Type u} [AddCommGroup Λ]
  {ψ : Multiplicative Λ →* (SheafClasses BG)ˣ}
  {A : SSet.{u + 1}} {Q : A ⟶ nerve HeckeActionOperad.{u + 1}}
  {D : ∀ n, (QCoh (localSystemsWithTuples X BG (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
    fibre Q (nerveEquiv.symm (HeckeActionOperad.moduleObject n))}
  {colA : plainPart Q ⟶ representationFamily X BG}
  {Y : ColourEmbedding (plainProj Q) (representationFamily.proj X BG) colA}

/-- **Isomorphisms of sheaves on local systems are detected by characters** at tuples of points. -/
theorem exists_adjoints_of_characterValues (hη : IsClassifyingStack k Hd η)
    (hHd : HopfAlgebra.IsReductive k Hd)
    (hψ : HasWeights BG fun l : Λ => (ψ (.ofAdd l) : SheafClasses BG))
    (hQ : IsCoCartesianFibration Q) (hD : ∀ n, IsEquivalence (D n))
    (hDc : ∀ {m n} (f : HeckeActionOperad.moduleObject m ⟶ HeckeActionOperad.moduleObject n),
      Carries Q f (D m) (underlyingPullback
        (tupleChange X BG fun i : ULift.{u} (Fin m) => ULift.up (f.label i.down)) ≫ D n))
    (hY : InfinityCat.IsFullyFaithful
      (fibreMap Y.map Y.map_proj (nerveEquiv.symm (PlainOperator.moduleObject 0))))
    (hV : HasCharacterValues ψ D Y) :
    ∃ R : ∀ m, (Labels.{u} m → Λ) → qcohHo.obj (op (localSystemsWithTuples X BG (Labels m))) ⥤
        qcohHo.obj (op (tuplesDeRham X (Labels m))),
      (∀ m l, Nonempty (characterFunctor X ψ l ⋙ sheafPullback (restrictToTuple X BG (Labels m)) ⊣
        R m l)) ∧
      ∀ {x y : qcohHo.obj (op (localSystems X BG))} (f : x ⟶ y),
        (∀ m l, IsIso ((R m l).map ((sheafPullback (forgetTuple X BG (Labels m))).map f))) →
          IsIso f := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have : InnerFibration (plainProj Q) :=
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _) hQ).1
  have hr := (isCoCartesianFibration_representationFamily X BG).1
  have : InnerFibration (pullback.snd (representationFamily.proj X BG)
      (nerveMap LabelledOperator.colours)) :=
    ⟨MorphismProperty.pullback_snd _ _ hr.mem⟩
  have : InnerFibration (pullback.snd (plainProj Q) (nerveMap LabelledOperator.relabel)) :=
    ⟨MorphismProperty.pullback_snd _ _ InnerFibration.mem⟩
  have := fun Z : Prestack k => quasicategory_qcoh Z
  choose T hT using fun m : ℕ => Operators.exists_tensorProduct
    (qcohMonoidal hq (spreadPrestack X BG (Labels.{u} m)))
  choose O hO using fun (m : ℕ) (l : Labels.{u} m → Λ) => exists_sheafClass_eq
    (characterClass X ψ (Labels m) (.ofAdd l) : SheafClasses (spreadPrestack X BG (Labels m)))
  choose E hE hE' using fun m : ℕ =>
    exists_newColours_of_spreadSheaves X BG (Fin.elim0 : Fin 0 → Fin (m + 1))
  obtain ⟨i, hi, hi'⟩ := exists_moduleSheaves hD
  choose M hM hMD hiM using fun m : ℕ =>
    exists_newModuleSheaves hD hQ hDc Y hi' m
  obtain ⟨P, hP, hP'⟩ := exists_characterValues hq Y hη hHd hψ hY hT hO (F := E) hE
  let G (m : ℕ) := fibreMap Y.adjoint Y.isOver.2.1 ((fibre _ _).ι.app _ (newLabels m))
  refine ⟨_, fun m l => exists_adjunction_of_equivalence
    (p := underlyingPullback (restrictToTuple X BG (Labels m)).op.unop) (hP m l)
    (Y.isOver.exists_fibreAdjunction ((fibre _ _).ι.app _ (newLabels m))) (hM m)
      (nonempty_twistedPullback_iso_characterFunctor X ψ hq (hT m) (hO m l))
        (hV.nonempty_iso hD Fin.elim0 (hE' m) (hMD m) l) rfl, fun f hf =>
    isIso_of_factorisations (p := fun m => underlyingPullback (forgetTuple X BG (Labels m)).op.unop)
      hi hP' (fun m => Y.fibreMap_map_fibreValue (newLabels m)) hiM (fun _ => rfl) f hf⟩

end SatakeTheory.Tori

end
