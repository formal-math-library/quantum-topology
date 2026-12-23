import Canon.Lemmas.MainEquivalence.Families.Proofs.BundleMaps
import Canon.Lemmas.MainEquivalence.Families.Proofs.PairChains
import Canon.Lemmas.MainEquivalence.Families.SelectedImages

/-!
# Images of acted chains at a cut

A group acts on chains on the curve and on the bundles of these chains at a cut.  Then the chains
have images over all operations of the action such that at operations by which no Hecke colour acts,
with the module as output and this cut as start, the images are the chains of these bundles.

## Main definitions and results

* `SatakeTheory.MainEquivalence.moduleOf`: operations with the module as output.
* `SatakeTheory.MainEquivalence.IsPlaced`: the operations that start at a cut.
* `SatakeTheory.MainEquivalence.exists_placedImages`: the images.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
  SSet InfinityCat ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry
  LanglandsTheory LanglandsTheory.Hecke
open SatakeTheory.ModuleFibre

namespace SatakeTheory.MainEquivalence

/-- The operations with the module as output. -/
def moduleOf : Operation HeckeActionOperad.toFinPtd.{u + 1} ⥤ ModuleOperation.{u + 1} where
  obj ρ := ⟨ρ.src, ρ.tgt, ρ.hom⟩
  map {ρ ρ'} f := (⟨f.pre, f.post, f.fac, ModuleOperation.positionsMap_modulePosition f.post⟩ :
    Operation.Hom (ModuleOperation.toOperationObj ⟨ρ.src, ρ.tgt, ρ.hom⟩)
      (ModuleOperation.toOperationObj ⟨ρ'.src, ρ'.tgt, ρ'.hom⟩))

/-- Maps over pairs of maps. -/
theorem isHomLift_mkHom {A B C : Type*} [Category* A] [Category* B] [Category* C] {p : C ⥤ A × B}
    {a b : C} {φ : a ⟶ b} {R R' : A} {T T' : B} {f : R ⟶ R'} {g : T ⟶ T'} (h₁ : (p.obj a).1 = R)
    (h₂ : (p.obj b).1 = R') (h₃ : (p.obj a).2 = T) (h₄ : (p.obj b).2 = T')
    (h : (p.map φ).1 = eqToHom h₁ ≫ f ≫ eqToHom h₂.symm)
    (h' : (p.map φ).2 = eqToHom h₃ ≫ g ≫ eqToHom h₄.symm) : p.IsHomLift (Prod.mkHom f g) φ := by
  subst h₁ h₂ h₃ h₄
  refine IsHomLift.of_fac' p _ φ rfl rfl (Prod.ext ?_ ?_)
  · simpa using h
  · simpa using h'

section

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {L : StackLine (bunStack X G)}

/-- Cuts at identified operations. -/
theorem lift_eqToHom_eq {a b ρ : ModuleOperation.{u}} (e : a = ρ) (e' : b = ρ) {w : ρ ⟶ ρ}
    {D : GlobalCut ρ} (hD : D = D.lift w) {f : a ⟶ b} (hf : f = eqToHom e ≫ w ≫ eqToHom e'.symm) :
    D.lift (eqToHom e) = (D.lift (eqToHom e')).lift f := by
  subst e e' hf
  rw [eqToHom_refl, lift_id, Category.id_comp, Category.comp_id]
  exact hD

/-- Composites with identifications. -/
theorem comp_eqToHom_eq {C : Type*} [Category* C] {a b c d : C} (e : a = c) (m : c ⟶ c)
    (e' : b = c) (n : c ⟶ d) (e'' : d = d) : (eqToHom e ≫ m ≫ eqToHom e'.symm) ≫
      (eqToHom e' ≫ n) ≫ eqToHom e'' = eqToHom e ≫ m ≫ n := by
  subst e e'
  simp

/-- Composites between identified objects. -/
theorem comp_comp_eqToHom {C : Type*} [Category* C] {a a' b b' d d' f : C} {m : a ⟶ b} {n : b ⟶ d}
    {p : a = a'} {q : b = b'} {s : a' ⟶ b'} {v : b' ⟶ d'} {e : d = d'} {e' : d' = f} {t : d' ⟶ f}
    (hm : m = eqToHom p ≫ s ≫ eqToHom q.symm) (hn : n ≫ eqToHom e = eqToHom q ≫ v)
    (ht : eqToHom e' = t) : (m ≫ n) ≫ eqToHom (e.trans e') = eqToHom p ≫ s ≫ v ≫ t := by
  subst p q e e'
  obtain rfl : n = v := by simpa using hn
  subst hm ht
  simp

omit [IsProper X.hom] in
/-- The bundles of identified tuples. -/
theorem root_eqToHom {t t' : IdleTuple L} (e : t = t') :
    IdleTuple.Hom.root (eqToHom e) = eqToHom (congrArg IdleTuple.root e) := by
  subst e
  rfl

/-- The operations of the chains of identified tuples. -/
theorem operation_map_eqToHom {t t' : IdleTuple L} (e : t = t') :
    ((IdleTuple.chains L).map (eqToHom e)).chain.operation =
      eqToHom (congrArg IdleTuple.operation e) := by
  subst e
  exact congrArg (fun f => GlobalChain.Hom.operation (RootedGlobalChain.Hom.chain f))
    ((IdleTuple.chains L).map_id t)

end

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : Type} [Group S] {S₀ : Type (u + 1)} [Category.{0} S₀] {F : S₀ ⥤ HeckeActionOperad.{u + 1}}
  {h : Deck.Action S F} {e₀ e₁ : S₀} {he₀ : IsInitial e₀} {he₁ : IsTerminal e₁}
  {hr : ∀ (σ : S) (e : S₀) (r : Fin (HeckeActionOperad.toFinPtd.obj (F.obj e)).card),
    positionMap HeckeActionOperad.toFinPtd ((h.act σ).app e ≫ F.map (he₁.from e)) r =
      some (ModuleOperation.modulePosition (F.obj e₁))}

variable (he₀ he₁ hr) in
/-- The operations with the module as output by which no Hecke colour acts and that start at a cut
of the whole. -/
structure IsPlaced (D : GlobalCut (moduleWhole F e₁ he₀))
    (b : Deck.BaseOperation HeckeActionOperad.toFinPtd h) : Prop where
  root : b.root = ModuleOperation.modulePosition (F.obj b.tgt)
  isIdle : IsIdle (moduleOf.obj b.value)
  cut : D = (GlobalCut.start _).lift (moduleOf.map (b.map he₀ he₁ hr))

variable {P : ClassicalPrestack k}
  {K : P.toBasedCategory ⥤ᵇ (rootedCurveFibre L (moduleWhole F e₁ he₀)).toBasedCategory}
  {D : GlobalCut (moduleWhole F e₁ he₀)}
  {Y : P.toBasedCategory ⥤ᵇ ((squareRootGerbe L).prod
    (pointsStack X (ULift.{u} (Fin (F.obj e₁).size)))).toBasedCategory}
  (α : K.comp (cutTuple L D) ⟶ Y)

/-- The maps of chains over placed operations. -/
theorem exists_placedMap {b : Deck.BaseOperation HeckeActionOperad.toFinPtd h}
    (hb : IsPlaced he₀ he₁ hr D b) (x : P.obj) :
    ∃ φ : (K.obj x).1 ⟶ (IdleTuple.ofPoint hb.isIdle
        (ModuleOperation.labelMap (moduleOf.map (b.map he₀ he₁ hr))) (Y.obj x)).chain,
      φ.chain.operation = eqToHom (K.obj x).2 ≫ moduleOf.map (b.map he₀ he₁ hr) ∧
        (HeckeChain.toBase χ hχ).IsHomLift (Prod.mkHom (b.map he₀ he₁ hr) (𝟙 (P.p.obj x)))
          (Collage.inclLeft.map φ) ∧
        IsBundleMap (D := cutAt ((forgetCurveRoots L _).obj (K.obj x)) D) φ (α.app x).fst := by
  obtain ⟨φ, h₁, h₂, h₃⟩ := exists_isBundleMap (K.obj x) hb.isIdle
    (moduleOf.map (b.map he₀ he₁ hr)) hb.cut (α.app x)
  refine ⟨φ, h₁, ?_, h₃⟩
  obtain ⟨src, tgt, elem, hom, root⟩ := b
  obtain rfl : root = ModuleOperation.modulePosition (F.obj tgt) := hb.root
  refine isHomLift_mkHom (congrArg ModuleOperation.toOperation.obj (K.obj x).2) rfl (K.w_obj x)
    (Y.w_obj x) ?_ (h₂.trans ((map_basedNatTrans_app α x).trans
      ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm))
  refine (congrArg (fun f => ModuleOperation.toOperation.map f) h₁).trans
    ((ModuleOperation.toOperation.map_comp _ _).trans ?_)
  exact congrArg₂ (· ≫ ·) (eqToHom_map ModuleOperation.toOperation (K.obj x).2)
    (Category.comp_id _).symm

/-- Operations with the module as output are their own. -/
theorem comp_moduleOf {I : Type*} [Category* I]
    {Γ : I ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1}}
    (hΓ : ∀ i, (Γ.obj i).root = ModuleOperation.modulePosition (Γ.obj i).tgt) :
    (Γ ⋙ moduleOf) ⋙ ModuleOperation.toOperation = Γ := by
  have key : ∀ {a b : Operation HeckeActionOperad.toFinPtd.{u + 1}} (f : a ⟶ b)
      (_ : a.root = ModuleOperation.modulePosition a.tgt)
      (_ : b.root = ModuleOperation.modulePosition b.tgt),
      ModuleOperation.toOperation.obj (moduleOf.obj a) = a ∧
        HEq (ModuleOperation.toOperation.map (moduleOf.map f)) f := by
    rintro ⟨a₁, a₂, a₃, a₄⟩ ⟨b₁, b₂, b₃, b₄⟩ f ha hb
    obtain rfl : a₄ = ModuleOperation.modulePosition a₂ := ha
    obtain rfl : b₄ = ModuleOperation.modulePosition b₂ := hb
    exact ⟨rfl, HEq.rfl⟩
  exact CategoryTheory.Functor.hext (fun i => (key (𝟙 (Γ.obj i)) (hΓ i) (hΓ i)).1)
    fun i j f => (key (Γ.map f) (hΓ i) (hΓ j)).2

variable (h he₀ he₁ hr) in
/-- The whole operation maps to all operations with the module as output. -/
def placedCone {I : Type*} [Category* I]
    (T : I ⥤ Operation (Deck.functor h ⋙ HeckeActionOperad.toFinPtd)) :
    (Functor.const I).obj (moduleWhole F e₁ he₀) ⟶
      (T ⋙ Operation.along (Deck.functor h) HeckeActionOperad.toFinPtd) ⋙ moduleOf where
  app i := moduleOf.map ((Deck.wholeCone h he₀ he₁ hr).app (T.obj i))
  naturality _ _ f := (Category.id_comp _).trans ((congrArg (fun f => moduleOf.map f)
    ((Category.id_comp _).symm.trans ((Deck.wholeCone h he₀ he₁ hr).naturality (T.map f)))).trans
      (moduleOf.map_comp _ _))

section Functors

variable {I : Type (u + 1)} [Category.{0} I] {m : ℕ} {Λ : IdleLabels.{u} I m}
  {Y : P.toBasedCategory ⥤ᵇ
    ((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin m)))).toBasedCategory}

variable (χ hχ) in
/-- The chains of bundles of a prestack lie over the operations. -/
theorem comp_chains_comp {Γ : I ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1}}
    (h : Λ.operation ⋙ ModuleOperation.toOperation = Γ) :
    ((𝟭 I).prod Y.toFunctor ⋙ Λ.chains χ hχ) ⋙ HeckeChain.toBase χ hχ = Γ.prod P.p :=
  (congrArg ((𝟭 I).prod Y.toFunctor ⋙ ·) (Λ.chains_comp χ hχ)).trans
    (congrArg₂ (fun A B => A.prod B) h Y.w)

/-- Maps of chains that are natural are natural for all outputs. -/
theorem inclLeft_comp_map {K : P.obj ⥤ RootedGlobalChain.{u, u + 1} L}
    {w : ∀ i x, K.obj x ⟶ (IdleTuple.chains L).obj ((Λ.tuples L).obj (i, Y.obj x))}
    (hw : ∀ {i j : I} {x y : P.obj} (f : i ⟶ j) (g : x ⟶ y), w i x ≫
      (IdleTuple.chains L).map ((Λ.tuples L).map (f, Y.map g)) = K.map g ≫ w j y)
    {C : P.obj ⥤ HeckeChain χ hχ} (hC : C = K ⋙ Collage.inclLeft) {z z' : I × P.obj} (φ : z ⟶ z') :
    (eqToHom (CategoryTheory.Functor.congr_obj hC z.2) ≫ Collage.inclLeft.map (w z.1 z.2)) ≫
        ((𝟭 I).prod Y.toFunctor ⋙ Λ.chains χ hχ).map φ =
      C.map φ.2 ≫ eqToHom (CategoryTheory.Functor.congr_obj hC z'.2) ≫
        Collage.inclLeft.map (w z'.1 z'.2) := by
  subst hC
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp]
  exact congrArg (fun f => (Collage.inclLeft (P := partMaps χ hχ)).map f) (hw φ.1 φ.2)

end Functors

variable {c : Deck.ActedChains he₀ he₁ hr (HeckeChain.toBase χ hχ) P.p}
  (hK : c.chain = (K.toFunctor ⋙ Functor.Fiber.fiberInclusion) ⋙ Collage.inclLeft)
  {s : ∀ σ x, (K.obj x).1 ⟶ (K.obj ((c.point σ).obj x)).1}
  (hs : ∀ σ x, (c.move σ).app x = eqToHom (CategoryTheory.Functor.congr_obj hK x) ≫
    Collage.inclLeft.map (s σ x) ≫ eqToHom (CategoryTheory.Functor.congr_obj hK _).symm)
  (hY : ∀ σ x, Y.obj ((c.point σ).obj x) =
    (relabel L (labels (moduleMove h he₀ he₁ hr σ))).obj (Y.obj x))
  (hD : ∀ σ, D = D.lift (moduleMove h he₀ he₁ hr σ))
  (hα : ∀ σ x e, (s σ x).root (D := cutAt ((forgetCurveRoots L _).obj (K.obj x)) D)
      (c := cutAt ((forgetCurveRoots L _).obj (K.obj ((c.point σ).obj x))) D) e ≫
        (α.app ((c.point σ).obj x)).fst = (α.app x).fst ≫ (eqToHom (hY σ x).symm).fst)
  (hp : ∀ {a b : HeckeChain χ hχ} (φ : a ⟶ b),
    (HeckeChain.toBase χ hχ).IsStronglyCocartesian ((HeckeChain.toBase χ hχ).map φ) φ)

include hs in
/-- The operations of the moves. -/
theorem operation_move (σ : S) (x : P.obj) : (s σ x).chain.operation =
    eqToHom (K.obj x).2 ≫ moduleMove h he₀ he₁ hr σ ≫
      eqToHom (K.obj ((c.point σ).obj x)).2.symm := by
  have h₁ := c.isHomLift_move σ x
  rw [hs] at h₁
  have h₂ : (HeckeChain.toBase χ hχ).IsHomLift
      (Prod.mkHom (Deck.wholeMap h he₀ he₁ hr σ) (𝟙 (P.p.obj x)))
      (Collage.inclLeft.map (s σ x)) :=
    (IsHomLift.eqToHom_comp_lift_iff _ _ _ _).1 ((IsHomLift.comp_eqToHom_lift_iff _ _ _ _).1 h₁)
  have h₃ := congrArg Prod.fst (IsHomLift.fac' (HeckeChain.toBase χ hχ) (Prod.mkHom
    (Deck.wholeMap h he₀ he₁ hr σ) (𝟙 (P.p.obj x))) (Collage.inclLeft.map (s σ x)))
  let R := ModuleOperation.toOperation.{u + 1}
  have h₄ (a b c d : ModuleOperation.{u + 1}) (e : a = b) (m : b ⟶ c) (e' : c = d) :
      R.map (eqToHom e ≫ m ≫ eqToHom e') =
        eqToHom (congrArg R.obj e) ≫ R.map m ≫ eqToHom (congrArg R.obj e') := by
    subst e e'
    simp
  refine Eq.trans (b := _) (h₃.trans ?_) (h₄ _ _ _ _ (K.obj x).2 (moduleMove h he₀ he₁ hr σ)
    (K.obj ((c.point σ).obj x)).2.symm).symm
  rw [prod_comp_fst, prod_comp_fst, CategoryTheory.eqToHom_fst, CategoryTheory.eqToHom_fst]
  rfl

include hK hs hY hD hα in
/-- **Images at a cut.** -/
theorem exists_placedImages (E₀ : Deck.BaseImages c) : ∃ E : Deck.BaseImages c,
    (∀ b x, ¬ IsPlaced he₀ he₁ hr D b →
      ∃ e : E.obj b x = E₀.obj b x, E.hom b x ≫ eqToHom e = E₀.hom b x) ∧
    ∀ {I : Type (u + 1)} [Category.{0} I]
      (T : I ⥤ Operation (Deck.functor h ⋙ HeckeActionOperad.toFinPtd))
      (hT : ∀ i, IsPlaced he₀ he₁ hr D (Deck.toBase (T.obj i))),
      T.prod (𝟭 P.obj) ⋙ E.acted.functor hp c.chain_comp = (𝟭 I).prod Y.toFunctor ⋙
        (IdleLabels.ofCone (fun i => (hT i).isIdle) (placedCone h he₀ he₁ hr T)).chains χ hχ := by
  choose v hv₁ hv₂ hv₃ using fun b (hb : IsPlaced he₀ he₁ hr D b) x =>
    exists_placedMap (χ := χ) (hχ := hχ) α hb x
  obtain ⟨E, h₁, h₂⟩ := Deck.exists_baseImages E₀ (IsPlaced he₀ he₁ hr D)
    (fun b hb x => Collage.inclLeft.obj (IdleTuple.ofPoint hb.isIdle _ (Y.obj x)).chain)
    (fun b hb x => eqToHom (CategoryTheory.Functor.congr_obj hK x) ≫
      Collage.inclLeft.map (v b hb x)) fun b hb x => by
        have := hv₂ b hb x
        exact (IsHomLift.comp_eqToHom_lift_iff _ _ _ _).2 this
  refine ⟨E, h₁, fun {I} _ T hT => ?_⟩
  let Λ := IdleLabels.ofCone (fun i => (hT i).isIdle) (placedCone h he₀ he₁ hr T)
  have hc (i : I) (σ : S) (e : (T.obj i).src.1.elem = σ) :
      (placedCone h he₀ he₁ hr T).app i = moduleMove h he₀ he₁ hr σ ≫
        moduleOf.map ((Deck.toBase (T.obj i)).map he₀ he₁ hr) := by
    subst e
    exact congrArg (fun f => moduleOf.map f) (Deck.wholeCone_app he₀ he₁ hr (T.obj i))
  obtain ⟨w, hw, hw'⟩ := exists_bundleMaps K α (fun i => (hT i).isIdle)
    (placedCone h he₀ he₁ hr T) fun i => by
      rw [hc i _ rfl]
      exact (hD _).trans ((congrArg _ (hT i).cut).trans (lift_lift _ _ _))
  have key (i : I) (x : P.obj) : ∃ e : E.acted.obj (T.obj i) x =
      Collage.inclLeft.obj ((IdleTuple.chains L).obj ((Λ.tuples L).obj (i, Y.obj x))),
      E.acted.hom (T.obj i) x ≫ eqToHom e =
        eqToHom (CategoryTheory.Functor.congr_obj hK x) ≫ Collage.inclLeft.map (w i x) := by
    let σ := (T.obj i).src.1.elem
    let b := Deck.toBase (T.obj i)
    obtain ⟨e, he⟩ := h₂ b (hT i) ((c.point σ).obj x)
    let o := moduleOf.map (b.map he₀ he₁ hr)
    have τ : IdleTuple.ofPoint (hT i).isIdle (ModuleOperation.labelMap o)
        (Y.obj ((c.point σ).obj x)) = (Λ.tuples L).obj (i, Y.obj x) :=
      (congrArg (IdleTuple.ofPoint (hT i).isIdle (ModuleOperation.labelMap o)) (hY σ x)).trans
        ((IdleTuple.ofPoint_relabel (hT i).isIdle (ModuleOperation.labelMap o)
          (ModuleOperation.labelMap (moduleMove h he₀ he₁ hr σ)) (Y.obj x)).trans
            (congrArg (fun o => IdleTuple.ofPoint (L := L) (hT i).isIdle
              (ModuleOperation.labelMap o) (Y.obj x)) (hc i σ rfl).symm))
    refine ⟨e.trans (congrArg (fun t => Collage.inclLeft.obj t.chain) τ), ?_⟩
    have h₄ : cutAt ((forgetCurveRoots L _).obj (K.obj x)) D =
        (cutAt ((forgetCurveRoots L _).obj (K.obj ((c.point σ).obj x))) D).lift
          (s σ x).chain.operation := by
      exact lift_eqToHom_eq (K.obj x).2 (K.obj ((c.point σ).obj x)).2 (hD σ)
        (operation_move hK hs σ x)
    have h₅ := (IsBundleMap.comp_map (hv₃ b (hT i) ((c.point σ).obj x))
      (eqToHom τ)).comp_left (s σ x) h₄
    have h₆ : (s σ x).root h₄ ≫ (α.app ((c.point σ).obj x)).fst ≫ IdleTuple.Hom.root (eqToHom τ) =
        (α.app x).fst := by
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hα σ x h₄)).trans ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _))
      exact (congrArg₂ (· ≫ ·) (fst_eqToHom _) (root_eqToHom τ)).trans (eqToHom_trans _ _)
    have h₇ : s σ x ≫ v b (hT i) ((c.point σ).obj x) ≫ (IdleTuple.chains L).map (eqToHom τ) =
        w i x := by
      refine IsBundleMap.unique (t := (Λ.tuples L).obj (i, Y.obj x)) h₅ (h₆ ▸ (hw i x).2.2) ?_
      refine (congrArg₂ (· ≫ ·) (operation_move hK hs σ x) (congrArg₂ (· ≫ ·)
        (hv₁ b (hT i) ((c.point σ).obj x)) (operation_map_eqToHom τ))).trans
          (Eq.trans ?_ ((hw i x).1.trans (congrArg (_ ≫ ·) (hc i σ rfl))).symm)
      exact comp_eqToHom_eq _ _ _ _ _
    have h₈ : eqToHom (congrArg (fun t => (Collage.inclLeft.obj t.chain : HeckeChain χ hχ)) τ) =
        Collage.inclLeft.map ((IdleTuple.chains L).map (eqToHom τ)) :=
      (eqToHom_map (IdleTuple.chains L ⋙ Collage.inclLeft) τ).symm
    exact (comp_comp_eqToHom (hs σ x) he h₈).trans
      (congrArg (fun f => _ ≫ Collage.inclLeft.map f) h₇)
  have i₁ := comp_chains_comp (Λ := Λ) (Y := Y) χ hχ (comp_moduleOf fun i => (hT i).root)
  have i₂ := fun {z z' : I × P.obj} (φ : z ⟶ z') =>
    inclLeft_comp_map (Λ := Λ) (Y := Y) (χ := χ) (hχ := hχ) (w := w) hw' hK φ
  have i₃ := fun z : I × P.obj => key z.1 z.2
  have i₄ := fun m => E.acted.comp_functor_eq hp c.chain_comp T (m := m) i₁
  have i₅ := i₄ _ i₂
  exact i₅ i₃

end SatakeTheory.MainEquivalence
