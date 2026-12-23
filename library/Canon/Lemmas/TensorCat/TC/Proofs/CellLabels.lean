import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Cells.Presentation
import Canon.Lemmas.HigherCat.Proofs.StrictArrow
import Canon.Lemmas.HigherCat.UnderlyingSegalStrings
import Canon.Lemmas.TensorCat.TC.IsTCTarget
import Canon.Lemmas.TensorCat.TC.Proofs.FibrantCompletion
import Canon.Lemmas.TensorCat.TC.Proofs.ImageLabels

/-!
# Presentations with given objects and 1-morphisms

Let the cells of a functor from Segal's category `Γ` be labelled by finite tensor categories, finite
bimodule categories, their functors and the transformations of these.  If its symmetric monoidal
completion is the 3-category of finite tensor categories, then this has a presentation in which the
object of a finite tensor category is, up to equivalence, the one with this label, and so is the
1-morphism of a finite bimodule category.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.bimoduleVertex`: the string of a finite bimodule category.
* `ComparisonTheorems.TCPresentation.IsLabelling.exists_keepsLabels`: the completion is labelled.
* `ComparisonTheorems.TCPresentation.IsLabelling.exists_cellPresentation`: the presentation.
-/

universe w v

noncomputable section

open CategoryTheory Simplicial Opposite Canon Canon.MultiSimplicialSpace Canon.GammaSpace
open HigherCat (underlyingSegal underlyingSegalCounit NUpleSimplicialSpace consFunctor sliceIso
  sliceMap_comp_sliceIso zeroIndex IsSymmetricMonoidalComplete)
open HigherCat.NUpleSimplicialSpace (objMap)
open HigherCat.Bridge
open TensorCat (FinTensorCat FinBimodCat)
open TensorCat.TCPresentation (homSpaceArrow)
open BraidedDualizability.BrTensModel (completionMap globularGamma globularToUnderlying
  globularToUnderlying_counit)
open BraidedDualizability.BrTensModel.Small (UTrans)

namespace ComparisonTheorems.TCPresentation

variable {k : Type w} [Field k] {P : TensorMoritaDiagram.{w}} {d : TensorMoritaCellData k P}

section Globular

variable {X Z : GammaSpace.{v} 3} {K : (MultiSimplex 3)ᵒᵖ}

/-- The map from the globular part to the underlying fold Segal space, on vertices. -/
def underlyingVertex (g : ((globularGamma X).obj (SegalGamma.mk 1, K)) _⦋0⦌) :
    (((underlyingSegal 3).obj ((ofGammaSpace X).obj (1 : ℕ))).obj K) _⦋0⦌ :=
  (((globularToUnderlying 3).app ((ofGammaSpace X).obj (1 : ℕ))).app K).app (op ⦋0⦌) g

/-- The vertices of the underlying fold Segal space lie over those of the globular part. -/
theorem counit_underlyingVertex (g : ((globularGamma X).obj (SegalGamma.mk 1, K)) _⦋0⦌) :
    (((underlyingSegalCounit 3).app ((ofGammaSpace X).obj (1 : ℕ))).app K).app (op ⦋0⦌)
      (underlyingVertex g) = g.1 :=
  congrArg (fun u ↦ (u.app K).app (op ⦋0⦌) g)
    (globularToUnderlying_counit 3 ((ofGammaSpace X).obj (1 : ℕ)))

/-- The map out of the globular part given by one out of the underlying fold Segal spaces, on
vertices. -/
theorem fromGlobular_app_vertex (i : ofGammaSpace X ⋙ underlyingSegal 3 ⟶ ofGammaSpace Z)
    (g : ((globularGamma X).obj (SegalGamma.mk 1, K)) _⦋0⦌) :
    ((fromGlobular i).app (SegalGamma.mk 1, K)).app (op ⦋0⦌) g =
      ((i.app (1 : ℕ)).app K).app (op ⦋0⦌) (underlyingVertex g) :=
  congrArg (fun t ↦ (t.app K).app (op ⦋0⦌) g) (curry_map_ofNatural_app (completionMap i) 1)

variable (i : ofGammaSpace X ⋙ underlyingSegal 3 ⟶ ofGammaSpace Z) {S : GammaSpace.{w} 3}
  (W : UTrans S.anchored X) (x : (S.anchored.obj (SegalGamma.mk 1, K)) _⦋0⦌)

/-- The vertex of the globular part that a labelling of `X` gives. -/
def globularVertex : ((globularGamma X).obj (SegalGamma.mk 1, K)) _⦋0⦌ :=
  ((globularTrans W).app (SegalGamma.mk 1, K)).app (op ⦋0⦌) x

omit i in
/-- A family followed by a map out of the globular part has the values of this map. -/
theorem compTrans_app_vertex_of_eq {F : globularGamma X ⟶ Z}
    {y : (Z.obj (SegalGamma.mk 1, K)) _⦋0⦌}
    (h : (F.app (SegalGamma.mk 1, K)).app (op ⦋0⦌) (globularVertex W x) = y) :
    ((compTrans (globularTrans W) (ofHom F)).app (SegalGamma.mk 1, K)).app (op ⦋0⦌) x = y :=
  h

/-- The family that a labelling of `X` gives on a completion, on vertices. -/
theorem completed_app_vertex :
    ((compTrans (globularTrans W) (ofHom (fromGlobular i))).app (SegalGamma.mk 1, K)).app
        (op ⦋0⦌) x =
      ((i.app (1 : ℕ)).app K).app (op ⦋0⦌) (underlyingVertex (globularVertex W x)) :=
  compTrans_app_vertex_of_eq W x (fromGlobular_app_vertex i (globularVertex W x))

end Globular

section Completion

/-- Let `j` be a map from the fold Segal spaces underlying `T` to `C`.  The map `r` from `C` to `D`
*keeps the labels* at the levels `K` with the property `S`: a vertex of the underlying fold Segal
space that lies over the component of the label `f K x` of `T` goes to the component of the label
`g K x` of `D`. -/
def KeepsLabels {n : ℕ} {T C D : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{v} n}
    (j : T ⋙ underlyingSegal n ⟶ C) (r : C ⟶ D) (S : (Fin n → SimplexCategory)ᵒᵖ → Prop)
    {X : (Fin n → SimplexCategory)ᵒᵖ → Type*} (f : ∀ K, X K → ((T.obj (1 : ℕ)).obj K) _⦋0⦌)
    (g : ∀ K, X K → ((D.obj (1 : ℕ)).obj K) _⦋0⦌) : Prop :=
  ∀ K, S K → ∀ (x : X K) (z : (((underlyingSegal n).obj (T.obj (1 : ℕ))).obj K) _⦋0⦌),
    SSet.π₀.mk ((((underlyingSegalCounit n).app (T.obj (1 : ℕ))).app K).app (op ⦋0⦌) z) =
        SSet.π₀.mk (f K x) →
      SSet.π₀.mk (((r.app (1 : ℕ)).app K).app (op ⦋0⦌)
        (((j.app (1 : ℕ)).app K).app (op ⦋0⦌) z)) = SSet.π₀.mk (g K x)

/-- The levels of the objects and of the strings of 1-morphisms. -/
abbrev IsStringLevel (K : (Fin 3 → SimplexCategory)ᵒᵖ) : Prop :=
  (fun i : Fin 2 ↦ K.unop i.succ) = zeroIndex 2

variable {T C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{v} 3}
  {U : UTrans P.stringSpace.anchored (toGammaSpace T)}

/-- A labelling of `T` gives one of an injectively fibrant model of the completion of `T`, with the
same labels. -/
theorem IsLabelling.exists_keepsLabels (hU : IsLabelling d U)
    (kT : ∀ m K, SSet.KanComplex ((T.obj m).obj K)) (j : T ⋙ underlyingSegal 3 ⟶ C)
    (hj : ∀ m, HigherCat.IsCompletion (j.app m)) (hC : IsSymmetricMonoidalComplete C) :
    ∃ (Z : GammaSpace.{v} 3) (V : UTrans P.stringSpace.anchored Z) (r : C ⟶ ofGammaSpace Z),
      IsInjectivelyFibrant Z ∧ Z.IsSymmetricMonoidalCompleteNFoldSegalSpace ∧ IsLabelling d V ∧
        (∀ m K, HigherCat.IsWeakEquivalence ((r.app m).app K)) ∧
          KeepsLabels j r IsStringLevel (fun K ↦ (U.app (SegalGamma.mk 1, K)).app (op ⦋0⦌))
            fun K ↦ (V.app (SegalGamma.mk 1, K)).app (op ⦋0⦌) := by
  obtain ⟨Z, r, hr, hZ, hsym⟩ := TensorCat.exists_fibrantModel hC
  obtain ⟨X, η, -, hX, hη⟩ := InjectiveReplacement.exists_replacement (Y := toGammaSpace T)
    fun p ↦ kT _ p.2
  let t : T ⟶ ofGammaSpace X := CobordismLurie.Completion.toDiagramAndBack T ≫
    Functor.whiskerLeft toCanonGamma (Functor.curry.map η)
  have ht : ∀ m K, HigherCat.IsWeakEquivalence ((t.app m).app K) := fun m K ↦
    (HigherCat.isWeakEquivalence_of_isIso ((toGammaSpaceLevel T m).inv.app K)).comp
      ((isWeakEquivalence_iff _).1 (hη (SegalGamma.mk m, K)))
  have kZ : ∀ m K, SSet.KanComplex (((ofGammaSpace Z).obj m).obj K) := fun m K ↦
    hZ.kanComplex_obj _
  have kX : ∀ m K, SSet.KanComplex (((ofGammaSpace X).obj m).obj K) := fun m K ↦
    hX.kanComplex_obj _
  obtain ⟨i, hi, hi'⟩ := HigherCat.exists_completion_of_levelwise hZ
    (Functor.whiskerRight t (underlyingSegal 3))
    (fun m ↦ HigherCat.kanComplex_underlyingSegal_obj 3 _ (kX m))
    (fun m ↦ HigherCat.isWeakEquivalence_underlyingSegal_map_app 3 _ _ (t.app m) (kT m) (kX m)
      (ht m)) (j ≫ r) fun m ↦ isCompletion_comp (hj m) (kZ m) (hr m)
  have hU' := hU.comp_ofHom (fun p ↦ kT (fromCanonGamma.obj p.1) p.2) hX hη
  refine ⟨Z, _, r, hZ, hsym, hU'.completed hX hZ i hi, hr, fun K hK x z hz ↦ ?_⟩
  let g := globularVertex (compTrans U (ofHom η)) x
  have key : SSet.π₀.mk ((((underlyingSegal 3).map (t.app (1 : ℕ))).app K).app (op ⦋0⦌) z) =
      SSet.π₀.mk (underlyingVertex g) := by
    refine (HigherCat.isWeakEquivalence_underlyingSegalCounit_app_strings _
      (kX (1 : ℕ)) K hK).bijective_mapπ₀.1 ?_
    refine (SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm)
    have e := congrArg (fun u ↦ (u.app K).app (op ⦋0⦌) z)
      ((underlyingSegalCounit 3).naturality (t.app (1 : ℕ)))
    refine (congrArg SSet.π₀.mk e).trans (Eq.trans ?_
      (congrArg SSet.π₀.mk (counit_underlyingVertex g)).symm)
    exact (SSet.mapπ₀_mk ((t.app (1 : ℕ)).app K) _).symm.trans
      ((congrArg _ hz).trans (SSet.mapπ₀_mk _ _))
  refine (hi' (1 : ℕ) _ z).symm.trans ?_
  refine (SSet.mapπ₀_mk ((i.app (1 : ℕ)).app K) _).symm.trans
    ((congrArg _ key).trans ((SSet.mapπ₀_mk _ _).trans ?_))
  exact congrArg SSet.π₀.mk (completed_app_vertex i (compTrans U (ofHom η)) x).symm

end Completion

/-- The level of the 1-morphisms. -/
abbrev edgeLevel : (Fin 3 → SimplexCategory)ᵒᵖ :=
  op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2))

variable (d) in
/-- The string of a finite bimodule category, as a 1-morphism. -/
def bimoduleVertex {C D : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k C D) :
    (P.stringSpace.anchored.obj (SegalGamma.mk 1, edgeLevel)) _⦋0⦌ :=
  (((sliceIso (P.stringSpace.anchored.level 1)).hom.app (op ⦋1⦌)).app (op (zeroIndex 2))).app
    (op ⦋0⦌) (d.cells.anchor.bimodule M.toOther).1

variable [PerfectField k] {A : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}

/-- If the lift of the 3-category of finite tensor categories is weakly equivalent to an injectively
fibrant symmetric monoidal complete fold Segal space with a labelling, then it has a presentation in
which the objects and the 1-morphisms have the labels of the labelling. -/
theorem IsLabelling.exists_cellPresentation {Z : GammaSpace.{max w v} 3}
    {V : UTrans P.stringSpace.anchored Z} (hV : IsLabelling d V) (hZ : IsInjectivelyFibrant Z)
    (hsym : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace) (h : P.IsStringDiagram)
    (hd : ∀ {C C' Q : FiniteTensorCat.{w, w, w + 1} k} (e : FiniteTensorCat.ExternalProduct C C' Q),
      (P.restrGamma exchangePoints 0 0).obj (d.objProd e) = d.objProd e.flip)
    (hA : IsTC k A)
    (b : A ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{v} ⟶ ofGammaSpace Z)
    (hb : ∀ m K, HigherCat.IsWeakEquivalence ((b.app m).app K)) :
    ∃ Q : TensorCat.TCPresentation k A, (∀ D : FinTensorCat.{w, w, w + 1} k,
      SSet.π₀.mk (objMap (b.app (1 : ℕ)) (ULift.up (Q.obj D))) =
        SSet.π₀.mk (onObject (levelTrans V 1) (d.cells.anchor.obj D.toOther))) ∧
      ∀ {C D : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k C D),
        SSet.π₀.mk (((b.app (1 : ℕ)).app edgeLevel).app (op ⦋0⦌)
            (ULift.up (objMap (homSpaceArrow _ (Q.obj C) (Q.obj D)) (Q.one M)))) =
          SSet.π₀.mk (X := ((ofGammaSpace Z).obj (1 : ℕ)).obj edgeLevel)
            ((V.app (SegalGamma.mk 1, edgeLevel)).app (op ⦋0⦌) (bimoduleVertex d M)) := by
  obtain ⟨Z₀, F, hZ₀, hsym₀, hE, hF, s, hs, hsF⟩ := hV.exists_smallCellLabelling.{w, v} hZ hsym
  obtain ⟨φ, hφ⟩ := ((SSet.Ulift.fullyFaithful.{v}.whiskeringRight
    (Fin 3 → SimplexCategory)ᵒᵖ).whiskeringRight HigherCat.SegalGamma).map_surjective (b ≫ s)
  have hφ' m K : SSet.uliftFunctor.{v}.map ((φ.app m).app K) = (b.app m).app K ≫ (s.app m).app K :=
    congrArg (fun t ↦ (t.app m).app K) hφ
  have hφw : ∀ m K, HigherCat.IsWeakEquivalence ((φ.app m).app K) := fun m K ↦ by
    rw [← SSet.Ulift.isWeakEquivalence_iff_higherCat, ← SSet.Ulift.isWeakEquivalence_map_iff.{v},
      SSet.Ulift.isWeakEquivalence_iff_higherCat, hφ']
    exact (hb m K).comp (hs m K)
  let M := d.modelOfMap h hZ₀ hsym₀ hF hE
  let P₀ : TensorCat.TCPresentation k (ofGammaSpace Z₀) :=
    M.presentation (pairsOfExchange hd M F rfl)
      (hA.target φ hφw fun m K ↦ hZ₀.kanComplex_obj _)
  obtain ⟨E, i, p, q, hip, hiq, kE, hp, hq⟩ :=
    FusionFieldTheory.exists_trivialFibration_factorisation φ hφw hA.1 fun m K ↦
      hZ₀.kanComplex_obj _
  obtain ⟨Q₀, hQ₀⟩ := FusionFieldTheory.exists_isImage_of_fibration hq
    (BraidedDualizability.Transport.isSymmetricMonoidalComplete_of_levelwise q kE
      (fun m ↦ (hq m).isWeakEquivalence_app) P₀.monoidal) P₀
  obtain ⟨Q, hQ⟩ := FusionFieldTheory.exists_isImage (φ := p)
    (fun K ↦ (hp _).isWeakEquivalence_app K)
    (BraidedDualizability.Transport.isSymmetricMonoidalComplete_of_levelwise φ hA.1 hφw P₀.monoidal)
    Q₀
  have key (K) (e : ((E.obj (1 : ℕ)).obj K) _⦋0⦌) (x) (he : ((q.app (1 : ℕ)).app K).app (op ⦋0⦌) e =
      (F.app (SegalGamma.mk 1, K)).app _ x) :
      SSet.π₀.mk (((b.app (1 : ℕ)).app K).app (op ⦋0⦌)
          (ULift.up (((p.app (1 : ℕ)).app K).app (op ⦋0⦌) e))) =
        SSet.π₀.mk (X := ((ofGammaSpace Z).obj (1 : ℕ)).obj K)
          ((V.app (SegalGamma.mk 1, K)).app (op ⦋0⦌) x) := by
    have h₁ : SSet.π₀.mk (((i.app (1 : ℕ)).app K).app (op ⦋0⦌)
        (((p.app (1 : ℕ)).app K).app (op ⦋0⦌) e)) = SSet.π₀.mk e := by
      refine ((hp (1 : ℕ)).isWeakEquivalence_app K).bijective_mapπ₀.1 ?_
      refine (SSet.mapπ₀_mk _ _).trans (Eq.trans (congrArg SSet.π₀.mk ?_) (SSet.mapπ₀_mk _ _).symm)
      exact congrArg (fun t : A ⟶ A ↦ ((t.app (1 : ℕ)).app K).app (op ⦋0⦌)
        (((p.app (1 : ℕ)).app K).app (op ⦋0⦌) e)) hip
    have h₂ : SSet.π₀.mk (((φ.app (1 : ℕ)).app K).app (op ⦋0⦌)
        (((p.app (1 : ℕ)).app K).app (op ⦋0⦌) e)) =
          SSet.π₀.mk ((F.app (SegalGamma.mk 1, K)).app _ x) := by
      refine (congrArg (fun t : A ⟶ _ ↦ SSet.π₀.mk (((t.app (1 : ℕ)).app K).app (op ⦋0⦌)
        (((p.app (1 : ℕ)).app K).app (op ⦋0⦌) e))) hiq.symm).trans ?_
      exact (SSet.mapπ₀_mk ((q.app (1 : ℕ)).app K) _).symm.trans
        ((congrArg _ h₁).trans ((SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk he)))
    refine (hs (1 : ℕ) K).bijective_mapπ₀.1 ?_
    refine (SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm)
    refine Eq.trans ?_ ((((toUliftDiagram.{w, v} Z₀).app (SegalGamma.mk 1, K)).π₀_mk_eq rfl rfl
      h₂).trans (congrArg SSet.π₀.mk (hsF K x).symm))
    exact congrArg (fun t ↦ SSet.π₀.mk (t.app (op ⦋0⦌)
      (ULift.up (((p.app (1 : ℕ)).app K).app (op ⦋0⦌) e)))) (hφ' (1 : ℕ) K).symm
  refine ⟨Q, fun D ↦ ?_, fun {C D} M ↦ ?_⟩
  · rw [← hQ.obj D]
    exact key _ (Q₀.obj D) (d.cells.anchor.obj D.toOther) (hQ₀.obj D)
  · rw [← hQ.homSpaceArrow M]
    refine key _ _ (bimoduleVertex d M) ((hQ₀.homSpaceArrow M).trans ?_)
    exact (objMap_homSpaceArrow_homTo _ _ _ _).trans
      (congrArg (fun t => objMap t (d.cells.anchor.bimodule M.toOther).1)
        (sliceMap_comp_sliceIso (TensorMoritaCells.mapLevel F 1) (op ⦋1⦌)))

end ComparisonTheorems.TCPresentation
