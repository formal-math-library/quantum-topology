import Canon.InfinityCat.EnvelopingAlgebra.Commutative
import Canon.Lemmas.InfinityCat.CommutativeModules.Values
import Canon.Lemmas.InfinityCat.JoinFamiliesModules
import Canon.Lemmas.InfinityCat.ModuleCategory.AlgebraOfMap
import Canon.Lemmas.InfinityCat.ModuleCategory.BaseAlgebra
import Canon.Lemmas.InfinityCat.PullbackHomotopyIndex
import Canon.Lemmas.InfinityCat.SpanDiagram.InertEdges
import Canon.Lemmas.InfinityCat.Witnesses.CommutativeMonoidAlgebras
import Canon.Models.FurtherNotions.EnvelopingAlgebra.CommutativePowerSets

/-!
# The subsets of a commutative monoid, linear over those of another

A homomorphism `φ : L →* M` of commutative monoids makes the subsets of `M` a symmetric monoidal
infinity-category over the subsets of `L`.  Both are commutative algebras among the presentable
infinity-categories.  So the subsets of `M` are a commutative algebra among the presentable
infinity-categories that are linear over the subsets of `L`, and its unit is the functor that sends
a subset of `L` to its image under `φ`.

A module over a commutative algebra is given on the semi-inert maps of pointed finite sets.  Here
the points in the image of such a map carry the subsets of `M` and the others those of `L`.

## Main results

* `FurtherNotions.LinearPowerSets.exists_isAlgebraOver`: the subsets of `M` are a commutative algebra
  over the subsets of `L`.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open InfinityCat
open SSet (ι₀ ι₁ ι₀_fst ι₁_fst)
open FurtherNotions.CommutativePowerSets (homTrans imageFunctor isAssociatedMap_imageFunctor)
open scoped Pointwise

noncomputable section

namespace FurtherNotions.LinearPowerSets

variable {L M : Type} [CommMonoid L] [CommMonoid M] (φ : L →* M)

variable (L M) in
/-- The monoid at a label: `L` without a mark and `M` with one. -/
def Member (b : Bool) : Type :=
  match b with
  | false => L
  | true => M

instance (b : Bool) : CommMonoid (Member L M b) :=
  match b with
  | false => ‹CommMonoid L›
  | true => ‹CommMonoid M›

/-- The homomorphism when a mark is added. -/
def transition {b c : Bool} (h : b ≤ c) : Member L M b →* Member L M c :=
  match b, c, h with
  | false, false, _ => MonoidHom.id L
  | false, true, _ => φ
  | true, true, _ => MonoidHom.id M

/-- Nothing changes when no mark is added. -/
theorem transition_refl (b : Bool) (h : b ≤ b) (x : Member L M b) : transition φ h x = x := by
  cases b <;> rfl

/-- Marks can be added one after the other. -/
theorem transition_trans {b c d : Bool} (h : b ≤ c) (h' : c ≤ d) (x : Member L M b) :
    transition φ h' (transition φ h x) = transition φ (h.trans h') x := by
  cases b <;> cases c <;> cases d <;> try rfl
  all_goals exact absurd ‹true ≤ false› (by decide)

/-- Finite sets with marks. -/
abbrev Marked : Type 1 := JoinFam (ULift.{1} Bool)

/-- The families of monoids. -/
def families : Marked ⥤ TypeProd where
  obj X := ⟨X.card, fun i => Member L M (X.mem i).down⟩
  map {X Y} f := ⟨f.1, fun j x => ∏ i, if h : f.1 i = some j then transition φ (f.2 i j h) (x i h)
    else 1⟩
  map_id X := TypeProd.hom_ext rfl fun j x => by
    refine (Finset.prod_eq_single j (fun i _ hne => dif_neg fun h => hne ?_)
      fun h => absurd (Finset.mem_univ j) h).trans ((dif_pos rfl).trans (transition_refl φ _ _ _))
    exact Option.some.inj h
  map_comp {X Y Z} f g := TypeProd.hom_ext rfl fun k x => by
    have hc {i j} (h : f.1 i = some j ∧ g.1 j = some k) : (f ≫ g).1 i = some k :=
      (congrArg (·.bind g.1) h.1).trans h.2
    change (∏ i, if h : (f ≫ g).1 i = some k then transition φ ((f ≫ g).2 i k h) (x i h) else 1) =
      ∏ j, if h : g.1 j = some k then transition φ (g.2 j k h) (∏ i, if h' : f.1 i = some j then
        transition φ (f.2 i j h') (x i (hc ⟨h', h⟩)) else 1) else 1
    refine Eq.trans ?_ (Eq.symm (Finset.prod_congr rfl (g := fun j => ∏ i,
      if h : f.1 i = some j ∧ g.1 j = some k then
        transition φ ((f ≫ g).2 i k (hc h)) (x i (hc h)) else 1) fun j _ => ?_))
    · rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases h : (f ≫ g).1 i = some k
      · obtain ⟨j, hj, hjk⟩ := Option.bind_eq_some_iff.1 h
        exact (dif_pos h).trans (Eq.symm ((Finset.prod_eq_single j (fun j' _ hne => dif_neg
          fun h' => hne (Option.some.inj (h'.1.symm.trans hj))) fun h' =>
            absurd (Finset.mem_univ j) h').trans (dif_pos ⟨hj, hjk⟩)))
      · exact (dif_neg h).trans (Eq.symm (Finset.prod_eq_one fun j _ => dif_neg fun h' =>
          h (hc h')))
    · by_cases hj : g.1 j = some k
      · refine (dif_pos hj).trans ((map_prod (transition φ _) _ _).trans
          (Finset.prod_congr rfl fun i _ => ?_))
        by_cases hi : f.1 i = some j
        · rw [dif_pos hi, dif_pos ⟨hi, hj⟩, transition_trans]
        · rw [dif_neg hi, dif_neg fun h => hi h.1, map_one]
      · exact (dif_neg hj).trans (Finset.prod_eq_one fun i _ => dif_neg fun h => hj h.2).symm

/-- Without marks. -/
def plain : FinPtd.{1} ⥤ Marked where
  obj a := ⟨a.card, fun _ => ⟨false⟩⟩
  map f := ⟨f, fun _ _ _ => le_rfl⟩

/-- With all marks. -/
def full : FinPtd.{1} ⥤ Marked where
  obj a := ⟨a.card, fun _ => ⟨true⟩⟩
  map f := ⟨f, fun _ _ _ => le_rfl⟩

/-- With marks at the image of a semi-inert map. -/
def imageMarks : FinPtd.SemiInertArrow.{1} ⥤ Marked where
  obj s := ⟨s.obj.right.card, fun j => ⟨decide (∃ i, s.obj.hom i = some j)⟩⟩
  map {s s'} r := ⟨r.hom.right, fun j j' h => ULift.up_le.2 (Bool.le_iff_imp.2 fun hj => by
    obtain ⟨i, hi⟩ := of_decide_eq_true hj
    have hw : (r.hom.left i).bind s'.obj.hom = (s.obj.hom i).bind r.hom.right :=
      congrFun r.hom.w i
    rw [hi] at hw
    obtain ⟨i', -, hi'⟩ := Option.bind_eq_some_iff.1 (hw.trans h)
    exact decide_eq_true ⟨i', hi'⟩)⟩

/-- The marks are added. -/
def addMarks : (ObjectProperty.ι _ ⋙ Arrow.rightFunc) ⋙ plain ⟶ imageMarks where
  app _ := ⟨some, fun _ _ _ => ULift.up_le.2 (Bool.false_le _)⟩
  naturality _ _ f := (JoinFam.index _).map_injective
    ((Category.comp_id (f.hom.right)).trans (Category.id_comp _).symm)

/-- All marks are added. -/
def addAll : plain ⟶ full where
  app _ := ⟨some, fun _ _ _ => ULift.up_le.2 (Bool.false_le _)⟩
  naturality _ _ f := (JoinFam.index _).map_injective
    ((Category.comp_id f).trans (Category.id_comp f).symm)

/-- When all marks are added, the members change by the homomorphism. -/
theorem whiskerRight_addAll :
    Functor.whiskerRight addAll (families φ) = homTrans φ := by
  ext a : 2
  refine TypeProd.hom_ext rfl fun (j : Fin a.card) x => ?_
  change (∏ i : Fin a.card, if h : some i = some j then φ (x i h) else (1 : M)) = φ (x j rfl)
  exact (Finset.prod_eq_single j (fun i _ hne => dif_neg fun h => hne (Option.some.inj h))
    fun h => absurd (Finset.mem_univ j) h).trans (dif_pos rfl)

/-- The marks on the targets of semi-inert maps. -/
def marks : semiInertArrows.{1} ⊗ Δ[1] ⟶ nerve Marked :=
  nerveHomotopy addMarks

/-- The marks are on the targets. -/
theorem marks_proj : marks ≫ JoinFam.proj _ = fst _ _ ≫ semiInertArrows.target :=
  (nerveHomotopy_comp_nerveMap_eq_whiskerRight addMarks (JoinFam.index _)).trans
    (nerveHomotopy_id _)

/-- There are no marks on the target of a null map. -/
theorem obj_of_isNull (b : Fin 2) {s : FinPtd.SemiInertArrow.{1}} (hs : FinPtd.IsNull s.obj.hom) :
    (transformationFunctor addMarks).obj (b, s) = plain.obj s.obj.right := by
  fin_cases b
  · rfl
  · refine congrArg (JoinFam.mk _) (funext fun j => congrArg ULift.up (decide_eq_false ?_))
    rintro ⟨i, hi⟩
    exact nomatch (hs i).symm.trans hi

/-- All marks are added at an identity. -/
theorem obj_of_id (b : Fin 2) (a : FinPtd.{1}) :
    (transformationFunctor addMarks).obj (b, ⟨Arrow.mk (𝟙 a), FinPtd.isSemiInert_id a⟩) =
      (transformationFunctor addAll).obj (b, a) := by
  fin_cases b
  · rfl
  · exact congrArg (JoinFam.mk _) (funext fun j => congrArg ULift.up (decide_eq_true ⟨j, rfl⟩))

/-- Marks change nothing on the pointed sets. -/
theorem plain_proj : nerveMap plain ≫ JoinFam.proj _ = 𝟙 _ := rfl

/-- There are no marks on the targets of null maps. -/
theorem marks_null {Δ : SimplexCategoryᵒᵖ} (p : (semiInertArrows.{1} ⊗ Δ[1] : SSet.{1}).obj Δ)
    (hp : p.1 ∈ semiInertArrows.null.obj Δ) :
    marks.app Δ p = (nerveMap plain).app Δ (semiInertArrows.target.app Δ p.1) := by
  have h : (JoinFam.proj _).app Δ (marks.app Δ p) =
      (JoinFam.proj _).app Δ ((nerveMap plain).app Δ (semiInertArrows.target.app Δ p.1)) := by
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app marks_proj Δ) p
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app plain_proj Δ)
      (semiInertArrows.target.app Δ p.1)
    exact h₁.trans h₂.symm
  exact ModFam.eq_of_comp_index h fun i => obj_of_isNull _ (hp i)

/-- All marks are added at the identities. -/
theorem diagonal_marks : semiInertArrows.diagonal ▷ Δ[1] ≫ marks = nerveHomotopy addAll := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
  have h : (JoinFam.proj _).app n ((semiInertArrows.diagonal ▷ Δ[1] ≫ marks).app n x) =
      (JoinFam.proj _).app n ((nerveHomotopy addAll).app n x) := by
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app marks_proj n)
      ((semiInertArrows.diagonal ▷ Δ[1]).app n x)
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app
      ((nerveHomotopy_comp_nerveMap_eq_whiskerRight addAll (JoinFam.index _)).trans
        (nerveHomotopy_id _)) n) x
    exact h₁.trans h₂.symm
  exact ModFam.eq_of_comp_index h fun i => obj_of_id _ _

/-- Where the sources of semi-inert maps are covered and the map of the targets is inert, marks go
to marks only. -/
theorem mem_imageMarks {s s' : FinPtd.SemiInertArrow.{1}} (r : s ⟶ s')
    (hl : ∀ i', ∃ i, r.hom.left i = some i') (hr : FinPtd.IsInert r.hom.right) {j j'}
    (h : r.hom.right j = some j') : (imageMarks.obj s).mem j = (imageMarks.obj s').mem j' := by
  refine le_antisymm ((imageMarks.map r).2 j j' h) (ULift.up_le.2 (Bool.le_iff_imp.2 fun hj => ?_))
  obtain ⟨i', hi'⟩ := of_decide_eq_true hj
  obtain ⟨i, hi⟩ := hl i'
  have hw : (r.hom.left i).bind s'.obj.hom = (s.obj.hom i).bind r.hom.right := congrFun r.hom.w i
  rw [hi] at hw
  obtain ⟨k, hk, hk'⟩ := Option.bind_eq_some_iff.1 (hw.symm.trans hi')
  obtain rfl := (hr j').unique hk' h
  exact decide_eq_true ⟨i, hk⟩

/-- The subsets of the members of families of monoids. -/
abbrev subsets : nerve Marked ⟶ PrLTensor.{0, 0} :=
  nerveMap (families φ) ≫ PowerSets.map

/-- Where no mark is added, the homomorphism is bijective. -/
theorem bijective_transition {b c : Bool} (h : b ≤ c) (e : b = c) :
    Function.Bijective (transition φ h) := by
  subst e
  have : ⇑(transition φ h) = id := funext fun x => transition_refl φ b h x
  rw [this]
  exact Function.bijective_id

/-- Inert maps that keep the marks go to coCartesian edges. -/
theorem isCoCartesianEdge_subsets {X Y : Marked} (f : X ⟶ Y)
    (hf : FinPtd.IsInert ((JoinFam.index _).map f))
    (hm : ∀ i j, f.1 i = some j → X.mem i = Y.mem j) :
    IsCoCartesianEdge PrLTensor.proj ((subsets φ).app _ (ComposableArrows.mk₁ f)) := by
  refine (PowerSets.isOperadMap_map.2 _ ⟨?_, ?_⟩).2
  · exact (congrArg (fun e => NFin.IsInertEdge (TypeProd.proj.app _ e))
      (InfinityCat.nerveMap_app_mk₁ (families φ) f)).mpr ((congrArg NFin.IsInertEdge
        (InfinityCat.nerveMap_app_mk₁ TypeProd.index ((families φ).map f))).mpr hf)
  refine (congrArg (IsCoCartesianEdge TypeProd.proj)
    (InfinityCat.nerveMap_app_mk₁ (families φ) f)).mpr
      ((TypeProd.isCoCartesianEdge_mk₁_iff _).2 fun (j : Fin Y.card) => ?_)
  obtain ⟨i, hi, hu⟩ := hf j
  have hb := bijective_transition φ (f.2 i j hi) (congrArg ULift.down (hm i j hi))
  have key (x : ∀ i', f.1 i' = some j → Member L M (X.mem i').down) :
      (show Member L M (Y.mem j).down from ((families φ).map f).map j x) =
        transition φ (f.2 i j hi) (x i hi) :=
    (Finset.prod_eq_single i (fun i' _ hne => dif_neg fun h => hne (hu i' h))
      fun h => absurd (Finset.mem_univ i) h).trans (dif_pos hi)
  refine ⟨fun x y hxy => funext fun i' => funext fun hi' => ?_, fun a => ?_⟩
  · obtain rfl := hu i' hi'
    exact hb.1 ((key x).symm.trans (hxy.trans (key y)))
  · obtain ⟨b, hb⟩ := hb.2 a
    exact ⟨fun i' hi' => hu i' hi' ▸ b, (key _).trans hb⟩

/-- The edge of a map of semi-inert maps. -/
abbrev arrowEdge {s s' : FinPtd.SemiInertArrow.{1}} (r : s ⟶ s') : semiInertArrows.{1} _⦋1⦌ :=
  ComposableArrows.mk₁ r

/-- Where the sources are covered and the map of the targets is inert, the values form a coCartesian
edge. -/
theorem isCoCartesianEdge_marks {s s' : FinPtd.SemiInertArrow.{1}} (r : s ⟶ s')
    (hl : ∀ i', ∃ i, r.hom.left i = some i') (hr : FinPtd.IsInert r.hom.right)
    (t : (Δ[1] : SSet.{1}) _⦋0⦌) : IsCoCartesianEdge PrLTensor.proj
      ((marks ≫ subsets φ).app _ (arrowEdge r, (Δ[1] : SSet.{1}).σ 0 t)) := by
  obtain ⟨b, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective t
  fin_cases b
  · have h : marks.app _ (arrowEdge r, (Δ[1] : SSet.{1}).σ 0 (SSet.stdSimplex.obj₀Equiv.symm 0)) =
        ComposableArrows.mk₁ (plain.map r.hom.right) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app (ι₀_nerveHomotopy addMarks) _)
        (arrowEdge r)).trans (InfinityCat.nerveMap_app_mk₁ _ r)
    exact (congrArg (fun e => IsCoCartesianEdge PrLTensor.proj ((subsets φ).app _ e)) h).mpr
      (isCoCartesianEdge_subsets φ _ hr fun _ _ _ => rfl)
  · have h : marks.app _ (arrowEdge r, (Δ[1] : SSet.{1}).σ 0 (SSet.stdSimplex.obj₀Equiv.symm 1)) =
        ComposableArrows.mk₁ (imageMarks.map r) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app (ι₁_nerveHomotopy addMarks) _)
        (arrowEdge r)).trans (InfinityCat.nerveMap_app_mk₁ _ r)
    exact (congrArg (fun e => IsCoCartesianEdge PrLTensor.proj ((subsets φ).app _ e)) h).mpr
      (isCoCartesianEdge_subsets φ _ hr fun _ _ => mem_imageMarks r hl hr)

variable (L) in
/-- The subsets of a commutative monoid are a commutative algebra among the presentable
infinity-categories. -/
theorem isOperadMap_base : IsOperadMap (𝟙 NFin.{1}) PrLTensor.proj.{0, 0}
    (nerveMap (TypeProd.commMonoidFunctor L) ≫ PowerSets.map) :=
  ⟨(congrArg (_ ≫ ·) PowerSets.map_proj).trans (TypeProd.isOperadMap_commMonoidFunctor L).1,
    fun e he => PowerSets.isOperadMap_map.2 _ ((TypeProd.isOperadMap_commMonoidFunctor L).2 e he)⟩

variable (L) in
/-- The base: the symmetric monoidal infinity-category of the subsets of `L`. -/
abbrev base : (commutativeAlgebras PrLTensor.proj.{0, 0}) _⦋0⦌ :=
  algebraOfOperadMap (isOperadMap_base L)

/-- The values of the modules: at a semi-inert map the subsets of `M` at the points of its image and
those of `L` at the others. -/
def values : (matchedPairs (fst NFin.{1} Δ[1]) semiInertArrows.source : SSet.{1}) ⟶
    PrLTensor.{0, 0} :=
  (matchedPairs _ _).ι ≫ lift (snd _ _) (fst _ _ ≫ snd _ _) ≫ marks ≫ subsets φ

/-- The values lie over the targets of the semi-inert maps. -/
theorem values_proj : values φ ≫ PrLTensor.proj =
    (matchedPairs (fst NFin.{1} Δ[1]) semiInertArrows.source).ι ≫ snd _ _ ≫
      semiInertArrows.target := by
  have h : subsets φ ≫ PrLTensor.proj = JoinFam.proj _ :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) PowerSets.map_proj)
  unfold values
  rw [Category.assoc, Category.assoc, Category.assoc, h, marks_proj, lift_fst_assoc]

/-- On null maps the values are those of the base. -/
theorem values_null (Δ) (p : (matchedPairs (fst NFin.{1} Δ[1]) semiInertArrows.source :
    SSet.{1}).obj Δ) (hp : p.1.2 ∈ semiInertArrows.null.obj Δ) : (values φ).app Δ p =
      (nerveMap (TypeProd.commMonoidFunctor L) ≫ PowerSets.map).app Δ
        (semiInertArrows.target.app Δ p.1.2) :=
  congrArg ((subsets φ).app Δ) (marks_null (p.1.2, p.1.1.2) hp)

/-- At each module the values carry inert maps of the targets to coCartesian edges. -/
theorem values_inert (x : (NFin.{1} ⊗ Δ[1] : SSet.{1}) _⦋0⦌)
    (p : (matchedPairs (fst NFin.{1} Δ[1]) semiInertArrows.source : SSet.{1}) _⦋1⦌)
    (hx : p.1.1 = (NFin.{1} ⊗ Δ[1]).σ 0 x)
    (hp : NFin.IsInertEdge (semiInertArrows.target.app _ p.1.2)) :
    IsCoCartesianEdge PrLTensor.proj ((values φ).app _ p) := by
  obtain ⟨⟨⟨a, t⟩, e⟩, he⟩ := p
  obtain ⟨s, s', r, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
  refine isCoCartesianEdge_marks φ r ?_ hp x.2
  obtain ⟨h, h'⟩ := ModFam.map_eq_some_of_eq_σ _ _ he.symm (homOfLE zero_le_one)
  exact fun i' => ⟨Fin.cast h.symm i', h' _⟩

/-- The modules over the subsets of `L`: those of `L` itself and those of `M`. -/
def toModules : NFin.{1} ⊗ Δ[1] ⟶ (commutativeModulesOver PrLTensor.proj (base L) : SSet.{1}) :=
  commutativeModules.ofValues (isOperadMap_base L) (values φ) (values_proj φ) (values_null φ)
    (values_inert φ)

/-- They lie over the pointed sets. -/
theorem toModules_proj : toModules φ ≫ commutativeModulesOver.proj PrLTensor.proj (base L) =
    fst _ _ :=
  commutativeModules.ofValues_proj _ _ _ _ _

/-- **The underlying infinity-categories** of the modules are those of the homomorphism. -/
theorem toModules_forget : toModules φ ≫ FurtherTheory.forgetLinear (base L) =
    nerveHomotopy (homTrans φ) ≫ PowerSets.map := by
  refine (commutativeModules.ofValues_forget (isOperadMap_base L) (values φ) (values_proj φ)
    (values_null φ) (values_inert φ)).trans ?_
  have h : semiInertArrows.diagonal ▷ Δ[1] ≫ marks ≫ nerveMap (families φ) =
      nerveHomotopy (homTrans φ) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap (families φ)) diagonal_marks).trans
      ((nerveHomotopy_comp_nerveMap_eq_whiskerRight addAll (families φ)).trans
        (congrArg nerveHomotopy (whiskerRight_addAll φ))))
  exact congrArg (· ≫ PowerSets.map) h

/-- The first ones are the base as a module over itself. -/
theorem ι₀_toModules : ι₀ ≫ toModules φ = regularAlgebra PrLTensor.proj (base L) := by
  rw [← cancel_mono (commutativeModulesOver PrLTensor.proj (base L)).ι]
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun a => ?_
  have e : SSet.yonedaEquiv.symm (ι₀.app n a : (NFin.{1} ⊗ Δ[1] : SSet.{1}).obj n) =
      SSet.yonedaEquiv.symm a ≫ ι₀ := (SSet.yonedaEquiv_symm_comp a ι₀).symm
  refine CommutativeModuleSimplex.ext ?_ rfl fun Δ p p' h => ?_
  · change SSet.yonedaEquiv.symm (ι₀.app n a : (NFin.{1} ⊗ Δ[1] : SSet.{1}).obj n) ≫ fst _ _ =
      SSet.yonedaEquiv.symm a
    rw [e, Category.assoc, ι₀_fst, Category.comp_id]
  · obtain ⟨⟨θ, s⟩, hp⟩ := p
    obtain ⟨p', hp'⟩ := p'
    obtain rfl : (θ, s) = p' := h
    have h₁ : marks.app Δ (s, ((SSet.yonedaEquiv.symm (ι₀.app n a :
        (NFin.{1} ⊗ Δ[1] : SSet.{1}).obj n)).app Δ θ).2) =
          (nerveMap plain).app Δ (semiInertArrows.target.app Δ s) := by
      rw [e]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (ι₀_nerveHomotopy addMarks) Δ) s
    exact (congrArg ((subsets φ).app Δ) h₁).trans (congrArg (fun ψ : NFin.{1} ⟶ _ =>
      ψ.app Δ (semiInertArrows.target.app Δ s))
        (algebraSection_algebraOfOperadMap (isOperadMap_base L))).symm

/-- Inert maps of the pointed sets go to coCartesian edges at the end. -/
theorem isCoCartesianEdge_toModules (e : NFin.{1} _⦋1⦌) (he : NFin.IsInertEdge e) :
    IsCoCartesianEdge (commutativeModulesOver.proj PrLTensor.proj (base L))
      ((toModules φ).app _ (ι₁.app _ e)) := by
  have := PrLTensor.innerFibration_proj.{0, 0}
  refine commutativeModules.isCoCartesianEdge_ofValues _ _ _ _ _ _ he fun t ht ⟨T, hT⟩ => ?_
  obtain ⟨s, s', r, rfl⟩ := ComposableArrows.mk₁_surjective t
  refine isCoCartesianEdge_marks φ r (fun i' => ?_) ?_ (SSet.stdSimplex.obj₀Equiv.symm 1)
  · have h : NFin.IsInertEdge (semiInertArrows.source.app _ (arrowEdge r)) := ht ▸ he
    exact (h i').exists
  · have h : NFin.IsInertEdge (semiInertArrows.target.app _ (arrowEdge r)) := by
      rw [hT]
      change FinPtd.IsInert ((T : ComposableArrows FinPtd.{1} 0).map (𝟙 0))
      exact (congrArg FinPtd.IsInert ((T : ComposableArrows FinPtd.{1} 0).map_id (0 : Fin 1))).mpr
        (FinPtd.isInert_id _)
    exact h

/-- **The modules at the end are a commutative algebra.** -/
theorem isOperadMap_toModules : IsOperadMap (𝟙 NFin.{1})
    (commutativeModulesOver.proj PrLTensor.proj (base L)) (ι₁ ≫ toModules φ) := by
  have hp : (ι₁ ≫ toModules φ) ≫ commutativeModulesOver.proj PrLTensor.proj (base L) = 𝟙 _ := by
    rw [Category.assoc, toModules_proj, ι₁_fst]
  refine ⟨hp, fun e he => ⟨?_, isCoCartesianEdge_toModules φ e he.1⟩⟩
  rw [← NatTrans.comp_app_apply, hp]
  exact he.1

/-- **The subsets of `M` are an algebra over the subsets of `L`**: the functor sends a subset to its
image. -/
theorem exists_isAlgebraOver : ∃ c H,
    IsClassifyingEquivalence (PrLTensor.algebraDiagram (base L)) (OrderedMonoidModule.proj (Set L))
      c ∧ FurtherTheory.IsAlgebraOver (base L) H (OrderedMonoidModule.proj (Set M))
        (c ≫ nerveMap (imageFunctor φ)) := by
  obtain ⟨H, hH⟩ := FurtherTheory.exists_algebraSection_eq (isOperadMap_toModules φ)
  have h := isAssociatedMap_imageFunctor φ
  have e := congrArg (fun ψ => (LeftStraighten.Family.uliftTensorIso NFin.{0} ⦋1⦌).inv ≫
    NFin.ofULift ▷ Δ[1] ≫ ψ ≫ PrLTensor.inclusion ≫ CatInftyTimes.product) (toModules_forget φ)
  have h' : IsAssociatedMap (catElements.proj (FurtherTheory.mapDiagram
      (FurtherTheory.forgetLinear (base L)) (toModules φ))) (OrderedMonoidModule.proj (Set M))
        (nerveMap (imageFunctor φ)) :=
    (congrArg (fun ψ => IsAssociatedMap (catElements.proj ψ) (OrderedMonoidModule.proj (Set M))
      (nerveMap (imageFunctor φ))) e).mpr h
  obtain ⟨c, hc, hc'⟩ := FurtherTheory.exists_isMapOfEnds (isCoCartesianFibration_catElementsProj _)
    (FurtherTheory.isPullback_firstPart (FurtherTheory.algebraDiagram_eq (ι₀_toModules φ))) h'
  exact ⟨c, H, ⟨h'.isCoCartesianFibration_comp (isCoCartesianFibration_catElementsProj _), hc⟩,
    toModules φ, toModules_proj φ, ι₀_toModules φ, hH.symm,
    FurtherTheory.algebraDiagram_eq (ι₀_toModules φ), hc'⟩

end FurtherNotions.LinearPowerSets
