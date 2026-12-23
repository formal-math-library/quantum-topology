import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.FunctionsByDegrees

/-!
# The functions of degree zero near finite subsets

Let `W' ⟶ V × T` be an affine family whose functions of weight `0` over `V` are the constants.  The
constants form the part of degree `0` of the functions near finite subsets: near distinct points
they are the part of weight `0` at all points.

See more: Beilinson and Drinfeld, *Chiral algebras*, Section 3.4.

## Main definitions

* `MainEquivalence.fixedObject`: objects with the trivial action.
* `MainEquivalence.constantSymmetricSheaf`: the structure sheaf at tuples of points.
* `MainEquivalence.constantArrow`: its arrows to the functions near finite subsets.

## Main results

* `MainEquivalence.exists_isDegreeArrow_of_isEmpty`: the arrow of degree zero.
-/

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  AlgebraicGeometry FurtherNotions
open Limits (Fan IsLimit terminal)

attribute [local instance] hasFiniteProducts_prestack

noncomputable section

namespace MainEquivalence

section Fixed

variable {C B : Type*} [Category* C] [Category* B] {L : Type*} [Group L] {P : L → C ⥤ C}
  {hP : ∀ σ τ, P τ ⋙ P σ = P (σ * τ)} {c : C} (h : ∀ σ, (P σ).obj c = c)

variable (hP) in
/-- An object that functors fix, with the trivial action. -/
def fixedObject : ActedObject P hP where
  obj := c
  move σ := eqToIso (h σ).symm
  move_mul σ τ := by simp [restrictArrow, eqToHom_map]

/-- The trivial action keeps equalities. -/
theorem map_fixedObject_move {F : C ⥤ B} {O : B} (hO : F.obj c = O) {P' : L → B ⥤ B}
    (e : ∀ σ, F ⋙ P' σ = P σ ⋙ F) (hO' : ∀ σ, (P' σ).obj O = O) (σ : L) :
    F.map ((fixedObject hP h).move σ).hom ≫ squareArrow (e σ) (hO' σ) (eqToHom hO) =
      eqToHom hO := by
  simp only [fixedObject, squareArrow, eqToHom_map, eqToIso.hom]
  exact (congrArg _ ((congrArg _ (eqToHom_trans _ _)).trans (eqToHom_trans _ _))).trans
    (eqToHom_trans _ _)

end Fixed

variable {k : Type u} [Field k] [CharZero k]

/-- The trivial action on the structure sheaf keeps the functions. -/
theorem map_fixedObject_move_pullFunctions {L : Type*} [Group L] {P' P : Prestack k} {g : P' ⟶ P}
    {α : L → (P ⟶ P)} {α' : L → (P' ⟶ P')} (hα : ∀ σ τ, α σ ≫ α τ = α (σ * τ))
    (sg : ∀ σ, α' σ ≫ g = g ≫ α σ) (σ : L) :
    (sheafPullback g).map ((fixedObject (fun σ τ => sheafPullback_of_comp (hα σ τ))
      fun σ => sheafPullback_unitSheaf (α σ)).move σ).hom ≫ pullFunctions (sg σ)
        (eqToHom (sheafPullback_unitSheaf g)) = eqToHom (sheafPullback_unitSheaf g) :=
  (congrArg (_ ≫ ·) (pullFunctions_eq (sg σ) _)).trans
    (map_fixedObject_move (P' := fun σ => sheafPullback (α' σ)) _ (sheafPullback_unitSheaf g)
      (fun σ => sheafPullback_square (sg σ)) (fun σ => sheafPullback_unitSheaf (α' σ)) σ)

/-- Pullbacks of isomorphisms to the functions. -/
theorem isIso_pullFunctions {Y' Y Y₀' Y₀ : Prestack k} {f : Y' ⟶ Y} {t' : Y₀' ⟶ Y'} {f₀ : Y₀' ⟶ Y₀}
    {t : Y₀ ⟶ Y} (sq : t' ≫ f = f₀ ≫ t) {c : qcohHo.obj (op Y)}
    (w : (sheafPullback f).obj c ⟶ Tori.unitSheaf Y') [IsIso w] : IsIso (pullFunctions sq w) := by
  rw [pullFunctions]
  infer_instance

/-- Isomorphisms to the functions, along equivalences. -/
theorem isDegreePart_of_isIso {Y' Y D : Prestack k} {f : Y' ⟶ Y} {p : Y ⟶ D}
    [(sheafPullback f).IsEquivalence] [(sheafPullback p).IsEquivalence] (ℓ : (SheafClasses Y)ˣ)
    {c : qcohHo.obj (op Y)} (w : (sheafPullback f).obj c ⟶ Tori.unitSheaf Y') [IsIso w] :
    IsDegreePart f p (ℓ : SheafClasses Y) w := by
  have := isEquivalence_tensorClass ℓ
  let Q := sheafPullback p ⋙ tensorClass (ℓ : SheafClasses Y)
  refine ⟨Q.objPreimage c, Q.objObjPreimageIso c, fun N => ?_⟩
  have h : Function.Bijective fun y : Q.obj N ⟶ c => (sheafPullback f).map y ≫ w :=
    (Iso.homToEquiv (asIso w)).bijective.comp
      ⟨(sheafPullback f).map_injective, (sheafPullback f).map_surjective⟩
  exact h.comp ((Iso.homToEquiv (Q.objObjPreimageIso c)).bijective.comp
    ⟨Q.map_injective, Q.map_surjective⟩)

/-- Near no points all maps of targets are equivalences. -/
theorem isPointwiseEquivalence_distinctSpreadMap (X : Over (Spec (CommRingCat.of k)))
    [IsSeparated X.hom] {W' W : Prestack k} (hW' : IsDerivedStack W'.obj)
    (hW : IsDerivedStack W.obj) (f : W' ⟶ W) (κ : Type u) [IsEmpty κ] :
    IsPointwiseEquivalence (distinctSpreadMap X f κ) := by
  have hB (B : Prestack k) :
      IsLimit (Fan.mk (⊤_ (Prestack k)) (isEmptyElim : κ → (⊤_ (Prestack k) ⟶ B))) :=
    Fan.IsLimit.mk _ (fun s => terminal.from _) (fun _ i => isEmptyElim i)
      fun _ _ _ => terminal.hom_ext _ _
  refine (isPointwiseEquivalence_distinctSpread (X := X) hW (hB W)).of_comp_right ?_
  refine Eq.mp (congrArg IsPointwiseEquivalence (prod.hom_ext (terminal.hom_ext _ _) ?_))
    (isPointwiseEquivalence_distinctSpread (X := X) hW' (hB W'))
  exact (prod.lift_snd _ _).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (prod.lift_snd _ _)).trans (distinctSpreadMap_proj X f κ))).symm

section Constants

variable (X : Over (Spec (CommRingCat.of k))) (W : Prestack k) (ι : Type u)

/-- The structure sheaf at tuples of points, with the trivial action of the permutations. -/
def constantSymmetricSheaf : SymmetricSheaf (localSystems X W) X ι :=
  symmetricValues X (α := fun _ => 𝟙 (⊤_ (Prestack k))) (fun _ _ => Category.comp_id _)
    (fixedObject _ fun _ => sheafPullback_unitSheaf _) (a := terminal.from _)
      fun _ => terminal.hom_ext _ _

variable {X W ι}

/-- The values at local systems of a section near finite subsets with marks. -/
def constantArrow {b : qcohHo.obj (op (ranSpread X W))}
    (ω : (sheafPullback (terminal.from _)).obj (Tori.unitSheaf (⊤_ (Prestack k))) ⟶
      (sheafPullback (spreadOver.toRan X W
        (familyMap X (SubsetFamily.markedSubsets X ι).subset))).obj b) :
    (constantSymmetricSheaf X W ι).marked.obj ⟶
      (sheafPullback (prod.map (𝟙 _) (markedRan.subset X ι))).obj
        ((sheafPullback (ranEvaluation X W)).obj b) :=
  changePull (terminal.hom_ext _ _) (familyEvaluation_marked_toRan X W) ω

end Constants

variable {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] {W' V T : Prestack k}
  {f : W' ⟶ prod V T} (c : (SheafClasses T)ˣ) {b : qcohHo.obj (op (ranSpread X (prod V T)))}
  (β : (sheafPullback (ranSpreadMap X f)).obj b ⟶ Tori.unitSheaf (ranSpread X W')) {ι : Type u}
  (ha : IsAffineMorphism (Hom.points f)) (hW' : IsDerivedStack W'.obj)
  (hV : IsDerivedStack V.obj) (hT : IsDerivedStack T.obj) (hT' : IsPerfectArtinStack T)
  (hF : ∀ Z : Prestack k, Nonempty
    (sheafPullback (prod.map (𝟙 Z) (f ≫ prod.fst V T))).FullyFaithful)
  (hp : HasPerfectFibres (ranSpreadMap X f))
  (hβ : ∀ N, Function.Bijective fun x : N ⟶ b => (sheafPullback (ranSpreadMap X f)).map x ≫ β)

include ha hW' hV hT hT' hF hp hβ in
/-- **The arrow of degree zero** to the functions near finite subsets. -/
theorem exists_isDegreeArrow_of_isEmpty [Fintype ι] [IsEmpty ι] :
    ∃ ω : (sheafPullback (terminal.from _)).obj (Tori.unitSheaf (⊤_ (Prestack k))) ⟶
        (sheafPullback (spreadOver.toRan X (prod V T) _)).obj b,
      (sheafPullback (spreadOverMap X f (.markedSubsets X ι))).map ω ≫
        pullFunctions (spreadOverMap_toRan X f (.markedSubsets X ι)).symm β =
          pullFunctions (terminal.hom_ext (terminal.from _ ≫ 𝟙 _) _)
            (eqToHom (sheafPullback_unitSheaf _)) ∧
      IsDegreeArrow c β (constantSymmetricSheaf X (prod V T) ι) (constantArrow ω) := by
  let P := ⊤_ (Prestack k)
  have hα (σ τ : Equiv.Perm ι) : 𝟙 P ≫ 𝟙 P = 𝟙 P := Category.comp_id _
  obtain ⟨ω, hω, hi⟩ := exists_isInvariant_changePull X (f := f) (β := β) (g := 𝟙 P)
    (r' := terminal.from _) (r := terminal.from _) (terminal.hom_ext _ _) hα
    (fun σ => terminal.hom_ext _ _) (fun σ => terminal.hom_ext _ _) (fun σ => rfl) _
    (map_fixedObject_move_pullFunctions (α' := fun _ => 𝟙 P) hα fun _ => rfl)
    (a := terminal.from _) (fun σ => terminal.hom_ext _ _) (terminal.hom_ext _ _) hp hβ
  refine ⟨ω, hω, hi, fun {κ} _ _ _ v e he => ?_⟩
  obtain ⟨y, h, h', H, H'⟩ := exists_pullArrow_distinctMarked X (terminal.hom_ext _ _) hα _
    (terminal.hom_ext _ _) hω v he (γ := terminal.from _) (terminal.hom_ext _ _)
    (γ' := terminal.from _) (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  refine ⟨_, y, h, h', H, ?_⟩
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have hB := LanglandsTheory.isDerivedStack_baseProd hV hT
  have : (sheafPullback (distinctSpreadMap X f ι)).IsEquivalence :=
    (isPointwiseEquivalence_distinctSpreadMap X hW' hB f ι).isEquivalence_qcohHo_map
  have : (sheafPullback (distinctSpreadMap X (prod.fst V T) ι)).IsEquivalence :=
    (isPointwiseEquivalence_distinctSpreadMap X hB hV (prod.fst V T) ι).isEquivalence_qcohHo_map
  have := isIso_pullFunctions (terminal.hom_ext (terminal.from (distinctSpread X W' ι) ≫ 𝟙 P)
    (distinctSpreadMap X f ι ≫ terminal.from (distinctSpread X (prod V T) ι)))
      (eqToHom (sheafPullback_unitSheaf (𝟙 P)))
  have h₁ := isDegreePart_of_isIso (p := distinctSpreadMap X (prod.fst V T) ι)
    (Units.map (pullbackClass (terminal.from _)) 1) (pullFunctions (terminal.hom_ext
      (terminal.from (distinctSpread X W' ι) ≫ 𝟙 P) (distinctSpreadMap X f ι ≫
        terminal.from (distinctSpread X (prod V T) ι))) (eqToHom (sheafPullback_unitSheaf (𝟙 P))))
  have h₂ := IsDegreePart.forget X (κ := κ) (i := v) (Function.injective_of_subsingleton v) ha hW'
    hV hT hT' hF _ h₁
  have h₃ := h₂.of_comp (terminal.hom_ext _ (terminal.from _))
    (terminal.hom_ext _ (terminal.from _)) (terminal.hom_ext _ _)
  have h₄ : distinctPower X V c (fun j => (Finset.card {i | v i = j} : ℤ)) =
      pullbackClass (terminal.from (distinctSpread X (prod V T) κ))
        ((1 : (SheafClasses P)ˣ) : SheafClasses P) := by
    simp [distinctPower, spreadClass]
  rw [H', h₄]
  exact h₃

end MainEquivalence
