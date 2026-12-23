/-
Basics over the cone of a decomposition deform to basics over the summands.
-/
import Canon.Lemmas.StratifiedFactorization.MfldExtension
import Canon.Lemmas.StratifiedFactorization.StarSimplex

/-!
# Basics over the cone of a decomposition

Let the embeddings of singular manifolds `X i` in `Y` form a decomposition.  A simplex of
basics over the cone of these embeddings, with parameters, lands in one summand `i`; pulling it
back along the embedding deforms it to one over `X i`, with the basic kept.  So structures on
the summands extend to the cone, relative to any parameters.

## Main results

* `BManifold.extendsOver_forget_of_isDecomposition`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
open SimplicialCategory
  SSet Topology InfinityCat CoherentNerve

noncomputable section

namespace BManifold

open SetBelowChain

variable {S : Type 1} (Φ : SetBelowChain S 0 ⥤ SnglrInfty)

/-- The diagram of the cone as a map to singular manifolds. -/
def coneMap : nerve (SetBelowChain S 0) ⟶ snglrNerve where
  app m := ↾fun x => (CoherentNerve.ofNerve SnglrInfty).app m (x ⋙ Φ)
  naturality _ _ θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact NatTrans.naturality_apply (CoherentNerve.ofNerve SnglrInfty) θ (x ⋙ Φ)

variable {Φ} {Z : SSet.{1}} {M M' d d' : SimplexCategoryᵒᵖ}

/-- The simplex of a cylinder with the given vertices. -/
def cylSimplex (f : Fin (d.unop.len + 1) →o Fin (M.unop.len + 1) × Fin 2) :
    (SSet.stdSimplex.obj M.unop ⊗ Δ[1] : SSet.{1}).obj d :=
  (stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk (OrderHom.fst.comp f)),
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk (OrderHom.snd.comp f)))

variable (w : (basicsOver (fst (nerve (SetBelowChain S 0)) Z ≫ coneMap Φ)).obj M)

/-- The value of the homotopy of a simplex of basics. -/
def simp (f : Fin (d.unop.len + 1) →o Fin (M.unop.len + 1) × Fin 2) :
    EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin (d.unop.len + 1))))
      SnglrInfty :=
  (Subtype.val w).2.2.app d (cylSimplex f)

/-- The vertices in the cone under a simplex of a cylinder. -/
def vert (f : Fin (d.unop.len + 1) →o Fin (M.unop.len + 1) × Fin 2) :
    ULift.{0} (Fin (d.unop.len + 1)) →o SetBelowChain S 0 where
  toFun j := ((Subtype.val w).2.1.app d (cylSimplex f).1).1.obj j.down
  monotone' _ _ h := leOfHom (((Subtype.val w).2.1.app d (cylSimplex f).1).1.map (homOfLE h))

/-- The sides of the vertices of a simplex of a cylinder. -/
def side (f : Fin (d.unop.len + 1) →o Fin (M.unop.len + 1) × Fin 2) :
    ULift.{0} (Fin (d.unop.len + 1)) →o Fin 2 where
  toFun j := (f j.down).2
  monotone' _ _ h := (f.monotone h).2

theorem simp_comp (f : Fin (d.unop.len + 1) →o Fin (M.unop.len + 1) × Fin 2)
    (g : d'.unop ⟶ d.unop) :
    simp w (f.comp g.toOrderHom) =
      (SimplicialThickening.functor g.toOrderHom.uliftMap).comp SSet (simp w f) :=
  NatTrans.naturality_apply (Subtype.val w).2.2 g.op (cylSimplex f)

theorem vert_comp (f : Fin (d.unop.len + 1) →o Fin (M.unop.len + 1) × Fin 2)
    (g : d'.unop ⟶ d.unop) :
    vert w (f.comp g.toOrderHom) = (vert w f).comp g.toOrderHom.uliftMap :=
  OrderHom.ext _ _ (funext fun j => congrArg (fun x => x.1.obj j.down)
    (NatTrans.naturality_apply (Subtype.val w).2.1 g.op (cylSimplex f).1))

theorem landsAt_simp_comp (hΦ : IsDecomposition Φ) {i : S}
    (f : Fin (d.unop.len + 1) →o Fin (M.unop.len + 1) × Fin 2) (g : d'.unop ⟶ d.unop)
    (a b : Fin (d'.unop.len + 1)) (hab : a ≤ b)
    (ha : ((simp w f).obj ⟨⟨g.toOrderHom a⟩⟩).space.IsBasic) :
    LandsAt Φ (simp w (f.comp g.toOrderHom)) (vert w (f.comp g.toOrderHom)) ⟨a⟩ ⟨b⟩ i ↔
      LandsAt Φ (simp w f) (vert w f) ⟨g.toOrderHom a⟩ ⟨g.toOrderHom b⟩ i := by
  rw [simp_comp, vert_comp]
  exact landsAt_comap g.toOrderHom.uliftMap hΦ ha hab

/-- Over the side `1` the homotopy is the diagram. -/
theorem simp_of_side_one (f : Fin (d.unop.len + 1) →o Fin (M.unop.len + 1) × Fin 2)
    (hf : ∀ j, (f j).2 = 1) :
    simp w f = ofOrderFunctor ((vert w f).monotone.functor ⋙ Φ) := by
  have e : cylSimplex f = (ι₁ (X := SSet.stdSimplex.obj M.unop)).app d (cylSimplex f).1 := by
    refine Prod.ext rfl (stdSimplex.objEquiv.injective ?_)
    ext j : 3
    exact hf j
  refine ((congrArg ((Subtype.val w).2.2.app d) e).trans (ConcreteCategory.congr_hom
    (congr_app (Subtype.property w).2 d) (cylSimplex f).1)).trans ?_
  exact congrArg (fun F : ULift.{0} (Fin (d.unop.len + 1)) ⥤ SetBelowChain S 0 =>
      ofOrderFunctor (F ⋙ Φ))
    (CategoryTheory.Functor.ext (F := CoherentNerve.down _ ⋙
      ((Subtype.val w).2.1.app d (cylSimplex f).1).1) (G := (vert w f).monotone.functor)
      (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _)

/-- The vertices over the side `0` are basics. -/
theorem isBasic_simp_obj (f : Fin (d.unop.len + 1) →o Fin (M.unop.len + 1) × Fin 2)
    (j : Fin (d.unop.len + 1)) (hj : (f j).2 = 0) :
    ((simp w f).obj ⟨⟨j⟩⟩).space.IsBasic := by
  let g : ⦋0⦌ ⟶ d.unop := SimplexCategory.const ⦋0⦌ d.unop j
  have e : (simp w (f.comp g.toOrderHom) : EnrichedFunctor SSet.{0}
      (SimplicialThickening (ULift.{0} (Fin (0 + 1)))) SnglrInfty) =
        bscNerveι.app (op ⦋0⦌) ((Subtype.val w).1.app (op ⦋0⦌)
          (cylSimplex (d := op ⦋0⦌) (f.comp g.toOrderHom)).1) := by
    have e' : cylSimplex (d := op ⦋0⦌) (f.comp g.toOrderHom) =
        (ι₀ (X := SSet.stdSimplex.obj M.unop)).app (op ⦋0⦌)
          (cylSimplex (d := op ⦋0⦌) (f.comp g.toOrderHom)).1 := by
      refine Prod.ext rfl (stdSimplex.objEquiv.injective ?_)
      ext k : 3
      exact hj
    exact (congrArg ((Subtype.val w).2.2.app (op ⦋0⦌)) e').trans
      (ConcreteCategory.congr_hom (congr_app (Subtype.property w).1 (op ⦋0⦌)) _)
  rw [show (simp w f).obj ⟨⟨j⟩⟩ = ((SimplicialThickening.functor g.toOrderHom.uliftMap).comp SSet
    (simp w f)).obj ⟨⟨0⟩⟩ from rfl, ← simp_comp, e]
  exact ((Subtype.val w).1.app (op ⦋0⦌) _).obj ⟨⟨0⟩⟩ |>.2

/-- The monotone map that moves every vertex to at least `a`. -/
def atLeast {n : ℕ} (a : Fin (n + 1)) : Fin (n + 1) →o Fin (n + 1) where
  toFun j := max j a
  monotone' _ _ h := max_le_max h le_rfl

/-- Over the side `1` the objects are those of the diagram and the values its maps. -/
theorem simp_obj_side_one (f : Fin (d.unop.len + 1) →o Fin (M.unop.len + 1) × Fin 2)
    (a : ULift.{0} (Fin (d.unop.len + 1))) (ha : side f a = 1) :
    (simp w f).obj ⟨a⟩ = Φ.obj (vert w f a) := by
  let g : d.unop ⟶ d.unop := SimplexCategory.Hom.mk (atLeast a.down)
  have h := simp_of_side_one w (f.comp g.toOrderHom)
    fun j => le_antisymm (Fin.le_last _) (ha.ge.trans (f.monotone (le_max_right j a.down)).2)
  rw [simp_comp, vert_comp] at h
  have e := congrArg (fun G : EnrichedFunctor SSet.{0} _ SnglrInfty => G.obj ⟨a⟩) h
  have hga : g.toOrderHom.uliftMap a = a := ULift.ext _ _ (max_self a.down)
  change (simp w f).obj ⟨g.toOrderHom.uliftMap a⟩ =
    Φ.obj (vert w f (g.toOrderHom.uliftMap a)) at e
  rwa [hga] at e

theorem simp_map_side_one (f : Fin (d.unop.len + 1) →o Fin (M.unop.len + 1) × Fin 2)
    (a b : ULift.{0} (Fin (d.unop.len + 1))) (ha : side f a = 1) (hb : side f b = 1) (hab : a ≤ b)
    (d₁ : SimplexCategoryᵒᵖ) (v : (Chains a b).obj d₁) :
    ((simp w f).map ⟨a⟩ ⟨b⟩).app d₁ v = constSimplex (eqToHom (simp_obj_side_one w f a ha) ≫
      Φ.map (homOfLE ((vert w f).monotone hab)) ≫
        eqToHom (simp_obj_side_one w f b hb).symm) d₁ := by
  let g : d.unop ⟶ d.unop := SimplexCategory.Hom.mk (atLeast a.down)
  have h := simp_of_side_one w (f.comp g.toOrderHom)
    fun j => le_antisymm (Fin.le_last _) (ha.ge.trans (f.monotone (le_max_right j a.down)).2)
  rw [simp_comp, vert_comp] at h
  have key : ∀ (G G' : EnrichedFunctor SSet.{0} (SimplicialThickening
      (ULift.{0} (Fin (d.unop.len + 1)))) SnglrInfty) (e : G = G')
      (ea : G.obj ⟨a⟩ = G'.obj ⟨a⟩) (eb : G'.obj ⟨b⟩ = G.obj ⟨b⟩),
      (G.map ⟨a⟩ ⟨b⟩).app d₁ v = sComp (constSimplex (eqToHom ea) d₁)
        (sComp ((G'.map ⟨a⟩ ⟨b⟩).app d₁ v) (constSimplex (eqToHom eb) d₁)) := by
    rintro G _ rfl ea eb
    rw [eqToHom_refl, eqToHom_refl, constSimplex_id, constSimplex_id, sId_comp, sComp_id]
  have hga : g.toOrderHom.uliftMap a = a := ULift.ext _ _ (max_self a.down)
  have hgb : g.toOrderHom.uliftMap b = b := ULift.ext _ _ (max_eq_left hab)
  have e := key _ _ h
  have cast : ∀ (a' b' : ULift.{0} (Fin (d.unop.len + 1))) (ea : a' = a) (eb : b' = b)
      (v' : (Chains a' b').obj d₁), (∀ k, (v'.obj k).I = (v.obj k).I) →
      ∀ (ha' : (simp w f).obj ⟨a'⟩ = Φ.obj (vert w f a'))
        (hb' : (simp w f).obj ⟨b'⟩ = Φ.obj (vert w f b')) (hab' : a' ≤ b'),
      ((simp w f).map ⟨a'⟩ ⟨b'⟩).app d₁ v' = sComp (constSimplex (eqToHom ha') d₁)
        (sComp (constSimplex (Φ.map (homOfLE ((vert w f).monotone hab'))) d₁)
          (constSimplex (eqToHom hb'.symm) d₁)) →
      ((simp w f).map ⟨a⟩ ⟨b⟩).app d₁ v = constSimplex (eqToHom (simp_obj_side_one w f a ha) ≫
        Φ.map (homOfLE ((vert w f).monotone hab)) ≫
          eqToHom (simp_obj_side_one w f b hb).symm) d₁ := by
    intro a' b' ea eb v' hv ha' hb' hab' e'
    subst ea eb
    obtain rfl := Chains.ext hv
    rw [e', sComp_constSimplex, sComp_constSimplex]
  refine cast _ _ hga hgb (Chains.push g.toOrderHom.uliftMap v) (fun k => ?_)
    (by rw [hga]; exact simp_obj_side_one w f a ha) (by rw [hgb]; exact simp_obj_side_one w f b hb)
    (g.toOrderHom.uliftMap.monotone hab)
    (e _ _)
  rw [Chains.push_obj]
  refine (Set.image_congr fun x hx => ?_).trans (Set.image_id _)
  exact ULift.ext _ _ (max_eq_left ((v.obj k).left_le x hx))

/-- The index of a simplex of basics over the cone. -/
def Good (i : S) : Prop :=
  ∀ (d : SimplexCategoryᵒᵖ) (f : Fin (d.unop.len + 1) →o Fin (M.unop.len + 1) × Fin 2),
    StarSimplex Φ (simp w f) (vert w f) (side f) i

/-- The triangle with the given vertices. -/
def triangle (x y z : Fin (M.unop.len + 1) × Fin 2) (hxy : x ≤ y) (hyz : y ≤ z) :
    Fin 3 →o Fin (M.unop.len + 1) × Fin 2 where
  toFun := ![x, y, z]
  monotone' := Fin.monotone_iff_le_succ.2 fun j => by fin_cases j <;> assumption

/-- The edge with the given vertices. -/
def segment (x y : Fin (M.unop.len + 1) × Fin 2) (hxy : x ≤ y) :
    Fin 2 →o Fin (M.unop.len + 1) × Fin 2 where
  toFun := ![x, y]
  monotone' := Fin.monotone_iff_le_succ.2 fun j => by fin_cases j; assumption

/-- Landing in a summand on one edge from the side `0` to the side `1`. -/
def LandsOn (i : S) (x y : Fin (M.unop.len + 1) × Fin 2) (hxy : x ≤ y) : Prop :=
  LandsAt Φ (simp w (d := op ⦋1⦌) (segment x y hxy)) (vert w (d := op ⦋1⦌) (segment x y hxy))
    ⟨0⟩ ⟨1⟩ i

/-- Landing is seen on edges. -/
theorem landsAt_iff_landsOn (hΦ : IsDecomposition Φ) {i : S}
    (f : Fin (d.unop.len + 1) →o Fin (M.unop.len + 1) × Fin 2)
    (a b : Fin (d.unop.len + 1)) (hab : a ≤ b) (ha : (f a).2 = 0) :
    LandsAt Φ (simp w f) (vert w f) ⟨a⟩ ⟨b⟩ i ↔ LandsOn w i (f a) (f b) (f.monotone hab) := by
  let g : ⦋1⦌ ⟶ d.unop := SimplexCategory.Hom.mk
    ⟨![a, b], Fin.monotone_iff_le_succ.2 fun j => by fin_cases j; exact hab⟩
  have e : f.comp g.toOrderHom = segment (f a) (f b) (f.monotone hab) :=
    OrderHom.ext _ _ (funext fun j => by fin_cases j <;> rfl)
  refine ((landsAt_simp_comp w hΦ (d' := op ⦋1⦌) f g 0 1 (Fin.zero_le _)
    (isBasic_simp_obj w f a ha)).symm).trans ?_
  rw [e]
  exact Iff.rfl

/-- The index at the source passes to an earlier basic. -/
theorem LandsOn.of_source (hΦ : IsDecomposition Φ) {i : S} {x y z : Fin (M.unop.len + 1) × Fin 2}
    {hxy : x ≤ y} {hyz : y ≤ z} (hy : y.2 = 0) (h : LandsOn w i y z hyz) :
    LandsOn w i x z (hxy.trans hyz) := by
  have hx : x.2 = 0 := le_antisymm (hxy.2.trans hy.le) (Fin.zero_le _)
  have h' := (landsAt_iff_landsOn w hΦ (d := op ⦋2⦌) (triangle x y z hxy hyz) 1 2
    (by decide) hy).2 h
  exact (landsAt_iff_landsOn w hΦ (d := op ⦋2⦌) (triangle x y z hxy hyz) 0 2 (by decide) hx).1
    (h'.of_source hΦ (isBasic_simp_obj w (d := op ⦋2⦌) (triangle x y z hxy hyz) 0 hx)
      (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide))

/-- The index at the target passes along the side `1`. -/
theorem LandsOn.of_target (hΦ : IsDecomposition Φ) {i : S} {x y z : Fin (M.unop.len + 1) × Fin 2}
    {hxy : x ≤ y} {hyz : y ≤ z} (hx : x.2 = 0) (hy : y.2 = 1) (h : LandsOn w i x y hxy) :
    LandsOn w i x z (hxy.trans hyz) := by
  have hz : z.2 = 1 := le_antisymm (Fin.le_last _) (hy.ge.trans hyz.2)
  let f : Fin ((op ⦋2⦌ : SimplexCategoryᵒᵖ).unop.len + 1) →o Fin (M.unop.len + 1) × Fin 2 :=
    triangle x y z hxy hyz
  have h' := (landsAt_iff_landsOn w hΦ f 0 1 (by decide) hx).2 h
  refine (landsAt_iff_landsOn w hΦ f 0 2 (by decide) hx).1
    (h'.of_target hΦ (isBasic_simp_obj w f 0 hx) (c := ⟨1⟩)
      (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide)
      (simp_obj_side_one w f ⟨2⟩ hz) fun hc d₁ v => ?_)
  unfold toTipSimplex
  rw [simp_map_side_one w f ⟨1⟩ ⟨2⟩ hy hz (show (1 : Fin 3) ≤ 2 by decide) d₁ v,
    sComp_constSimplex]
  refine congrArg (constSimplex · d₁) ?_
  rw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    map_toTip]

theorem LandsOn.unique (hΦ : IsDecomposition Φ) {i j : S} {x y : Fin (M.unop.len + 1) × Fin 2}
    {hxy : x ≤ y} (hx : x.2 = 0) (h : LandsOn w i x y hxy) (h' : LandsOn w j x y hxy) : i = j :=
  LandsAt.unique hΦ (isBasic_simp_obj w (d := op ⦋1⦌) (segment x y hxy) 0 hx)
    (show (0 : Fin 2) ≤ 1 by decide) h h'

theorem exists_landsOn (hΦ : IsDecomposition Φ) {x y : Fin (M.unop.len + 1) × Fin 2}
    (hxy : x ≤ y) (hx : x.2 = 0) (hy : y.2 = 1) : ∃ i, LandsOn w i x y hxy :=
  (exists_index hΦ (isBasic_simp_obj w (d := op ⦋1⦌) (segment x y hxy) 0 hx)
    (simp_obj_side_one w (d := op ⦋1⦌) (segment x y hxy) ⟨1⟩ hy)
    (show (0 : Fin 2) ≤ 1 by decide)).imp fun _ h => h.1

/-- Every simplex of basics over the cone has an index. -/
theorem exists_good (hΦ : IsDecomposition Φ) : ∃ i, Good w i := by
  obtain ⟨i, hi⟩ := exists_landsOn w hΦ (x := (0, 0)) (y := (0, 1)) ⟨le_rfl, Fin.zero_le _⟩ rfl rfl
  have all : ∀ (k l : Fin (M.unop.len + 1)) (hkl : k ≤ l),
      LandsOn w i (k, 0) (l, 1) ⟨hkl, Fin.zero_le _⟩ := by
    intro k l hkl
    obtain ⟨j, hj⟩ := exists_landsOn w hΦ (x := (k, 0)) (y := (l, 1))
      ⟨hkl, Fin.zero_le _⟩ rfl rfl
    obtain rfl := LandsOn.unique w hΦ rfl
      (hj.of_source w hΦ (x := ((0 : Fin (M.unop.len + 1)), (0 : Fin 2))) (y := (k, 0)) rfl
        (hxy := ⟨Fin.zero_le _, le_rfl⟩))
      (hi.of_target w hΦ (y := ((0 : Fin (M.unop.len + 1)), (1 : Fin 2))) (z := (l, 1)) rfl rfl
        (hyz := ⟨Fin.zero_le _, le_rfl⟩))
    exact hj
  refine ⟨i, fun d f => ⟨fun a ha => simp_obj_side_one w f a ha,
    fun a b ha hb hab d₁ v => simp_map_side_one w f a b ha hb hab d₁ v, fun a b hab ha hb => ?_,
    fun a ha => ?_⟩⟩
  · refine (landsAt_iff_landsOn w hΦ f a.down b.down hab ha).2 ?_
    have hfa : f a.down = ((f a.down).1, 0) := Prod.ext rfl ha
    have hfb : f b.down = ((f b.down).1, 1) := Prod.ext rfl hb
    convert all (f a.down).1 (f b.down).1 (f.monotone hab).1
  · match hp : vert w f a with
    | Sum.inr _ => exact trivial
    | Sum.inl s =>
      have hf : f a.down = ((f a.down).1, 1) := Prod.ext rfl ha
      have hle : ((f a.down).1, (0 : Fin 2)) ≤ f a.down := ⟨le_rfl, Fin.zero_le _⟩
      let e : Fin ((op ⦋1⦌ : SimplexCategoryᵒᵖ).unop.len + 1) →o Fin (M.unop.len + 1) × Fin 2 :=
        segment _ _ hle
      have hv : vert w e ⟨1⟩ = src s := by
        let g : ⦋0⦌ ⟶ d.unop := SimplexCategory.const ⦋0⦌ d.unop a.down
        let g' : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.const ⦋0⦌ ⦋1⦌ 1
        have eg : f.comp g.toOrderHom = e.comp g'.toOrderHom :=
          OrderHom.ext _ _ (funext fun j => rfl)
        have := congrArg (fun q => vert w (d := op ⦋0⦌) q ⟨0⟩) eg
        simp only [vert_comp] at this
        exact this.symm.trans hp
      have hbas := isBasic_simp_obj w e 0 (show (e 0).2 = 0 from rfl)
      have hobj := simp_obj_side_one w e ⟨1⟩ ha
      obtain rfl : s = i := by
        have h := all (f a.down).1 (f a.down).1 le_rfl
        have hfac : LandsAt Φ (simp w e) (vert w e) ⟨0⟩ ⟨1⟩ s := by
          refine landsAt_of_factors hΦ hbas hobj (show (0 : Fin 2) ≤ 1 by decide)
            (edgeChain (show (⟨0⟩ : ULift.{0} (Fin 2)) ≤ ⟨1⟩ from Fin.zero_le _)) ?_
          unfold toTipSimplex
          generalize vert w e ⟨1⟩ = q at hobj hv
          subst hv
          refine ⟨sComp (((simp w e).map _ _).app _ (edgeChain
            (show (⟨0⟩ : ULift.{0} (Fin 2)) ≤ ⟨1⟩ from Fin.zero_le _)))
              (constSimplex (eqToHom hobj) _), ?_⟩
          rw [sComp_assoc, sComp_constSimplex]
        refine LandsOn.unique w hΦ (x := ((f a.down).1, 0)) (y := f a.down) (hxy := hle) rfl
          hfac ?_
        convert h
      exact le_refl _

theorem Good.unique (hΦ : IsDecomposition Φ) {i j : S} (h : Good w i) (h' : Good w j) : i = j :=
  LandsAt.unique hΦ
    (isBasic_simp_obj w (d := op ⦋1⦌)
      (segment (0, 0) (0, 1) ⟨le_rfl, Fin.zero_le _⟩) 0 rfl)
    (show (0 : Fin 2) ≤ 1 by decide)
    ((h _ _).lands ⟨0⟩ ⟨1⟩ (show (0 : Fin 2) ≤ 1 by decide) rfl rfl)
    ((h' _ _).lands ⟨0⟩ ⟨1⟩ (show (0 : Fin 2) ≤ 1 by decide) rfl rfl)

theorem Good.map {i : S} (h : Good w i) (θ : M ⟶ M') :
    Good ((basicsOver (fst (nerve (SetBelowChain S 0)) Z ≫ coneMap Φ)).map θ w) i :=
  fun d f => h d ((OrderHom.prodMap θ.unop.toOrderHom OrderHom.id).comp f)

variable (hΦ : IsDecomposition Φ)

/-- The index. -/
def index : S :=
  (exists_good w hΦ).choose

theorem good_index : Good w (index w hΦ) :=
  (exists_good w hΦ).choose_spec

theorem index_map (θ : M ⟶ M') :
    index ((basicsOver (fst (nerve (SetBelowChain S 0)) Z ≫ coneMap Φ)).map θ w) hΦ =
      index w hΦ :=
  Good.unique _ hΦ (good_index _ hΦ) ((good_index w hΦ).map w θ)

/-- The simplex of a cylinder over all vertices at the given sides. -/
def overSide (t : (Δ[1] : SSet.{1}).obj M) :
    Fin (M.unop.len + 1) →o Fin (M.unop.len + 1) × Fin 2 where
  toFun j := (j, (stdSimplex.objEquiv t).toOrderHom j)
  monotone' _ _ h := ⟨h, (stdSimplex.objEquiv t).toOrderHom.monotone h⟩

/-- The times of the vertices. -/
def times (s : (Δ[1] : SSet.{1}).obj M) : ULift.{0} (Fin (M.unop.len + 1)) →o Fin 2 :=
  (stdSimplex.objEquiv s).toOrderHom.comp ⟨ULift.down, fun _ _ h => h⟩

/-- The moved vertices. -/
def movedVertex (s : (Δ[1] : SSet.{1}).obj M) :
    ULift.{0} (Fin (M.unop.len + 1)) →o SetBelowChain S 0 where
  toFun j := if times s j = 0 then src (index w hΦ) else vert w (overSide s) j
  monotone' a b hab := by
    dsimp only
    split_ifs with ha hb hb
    · exact le_refl _
    · exact (((good_index w hΦ) M
          (OrderHom.prod OrderHom.id (OrderHom.const _ 1))).below a rfl).trans
        ((vert w (overSide s)).monotone hab)
    · exact absurd (le_antisymm (((times s).monotone hab).trans hb.le) (Fin.zero_le _)) ha
    · exact (vert w (overSide s)).monotone hab

theorem vert_overSide (s t : (Δ[1] : SSet.{1}).obj M) :
    vert w (overSide s) = vert w (overSide t) :=
  rfl

/-- The pullback of the homotopy at a simplex of the square. -/
def pulled (s t : (Δ[1] : SSet.{1}).obj M) :
    EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin (M.unop.len + 1))))
      SnglrInfty :=
  ((good_index w hΦ M (overSide t)).data (times s)).functor

theorem pulled_map (s t : (Δ[1] : SSet.{1}).obj M) (θ : M ⟶ M') :
    pulled ((basicsOver (fst (nerve (SetBelowChain S 0)) Z ≫ coneMap Φ)).map θ w) hΦ
        ((Δ[1] : SSet.{1}).map θ s) ((Δ[1] : SSet.{1}).map θ t) =
      (SimplicialThickening.functor θ.unop.toOrderHom.uliftMap).comp SSet (pulled w hΦ s t) := by
  have key : ∀ (σ σ' : EnrichedFunctor SSet.{0} (SimplicialThickening
      (ULift.{0} (Fin (M'.unop.len + 1)))) SnglrInfty)
      (p p' : ULift.{0} (Fin (M'.unop.len + 1)) →o SetBelowChain S 0)
      (t' t'' : ULift.{0} (Fin (M'.unop.len + 1)) →o Fin 2) (i i' : S)
      (τ : ULift.{0} (Fin (M'.unop.len + 1)) →o Fin 2)
      (h : StarSimplex Φ σ p t' i) (h' : StarSimplex Φ σ' p' t'' i'),
      σ = σ' → p = p' → t' = t'' → i = i' → (h.data τ).functor = (h'.data τ).functor := by
    rintro σ _ p _ t' _ i _ τ h h' rfl rfl rfl rfl
    rfl
  unfold pulled
  rw [← FactorData.functor_comap]
  refine key _ _ _ _ _ _ _ _ _ _ ((good_index w hΦ M (overSide t)).comap
    θ.unop.toOrderHom.uliftMap) ?_ ?_ ?_ (index_map w hΦ θ)
  · exact simp_comp w (overSide t) θ.unop
  · exact vert_comp w (overSide t) θ.unop
  · rfl

section Deformation

variable (Z) (Φ)

/-- The moved points. -/
def moved : (basicsOver (fst (nerve (SetBelowChain S 0)) Z ≫ coneMap Φ)) ⊗ Δ[1] ⟶
    nerve (SetBelowChain S 0) ⊗ Z where
  app m := ↾fun x => (Monotone.functor (f := fun j => movedVertex x.1 hΦ x.2 ⟨j⟩)
    fun _ _ h => (movedVertex x.1 hΦ x.2).monotone h, ((basicsOver.base _).app m x.1).2)
  naturality m l θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine Prod.ext (nerve_ext fun j => ?_) ?_
    · change (if times ((Δ[1] : SSet.{1}).map θ x.2) ⟨j⟩ = 0 then
          src (index ((basicsOver (fst (nerve (SetBelowChain S 0)) Z ≫ coneMap Φ)).map θ x.1) hΦ)
          else vert ((basicsOver (fst (nerve (SetBelowChain S 0)) Z ≫ coneMap Φ)).map θ x.1)
            (overSide ((Δ[1] : SSet.{1}).map θ x.2)) ⟨j⟩) =
        if times x.2 ⟨θ.unop.toOrderHom j⟩ = 0 then src (index x.1 hΦ)
          else vert x.1 (overSide x.2) ⟨θ.unop.toOrderHom j⟩
      rw [index_map]
      refine ite_congr rfl (fun _ => rfl) fun _ => ?_
      exact congrArg (fun p => p ⟨j⟩) (vert_comp x.1 (overSide x.2) θ.unop)
    · have h := NatTrans.naturality_apply (basicsOver.base _) θ x.1
      have h' := congrArg (fun q : (nerve (SetBelowChain S 0) ⊗ Z).obj l => q.2) h
      exact h'

/-- The pulled back homotopies. -/
def pulledHomotopy : ((basicsOver (fst (nerve (SetBelowChain S 0)) Z ≫ coneMap Φ)) ⊗ Δ[1]) ⊗ Δ[1] ⟶
    snglrNerve where
  app m := ↾fun x => pulled x.1.1 hΦ x.1.2 x.2
  naturality _ _ θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact pulled_map x.1.1 hΦ x.1.2 x.2 θ

theorem homotopy_app_eq_simp {M : SimplexCategoryᵒᵖ}
    (w : (basicsOver (fst (nerve (SetBelowChain S 0)) Z ≫ coneMap Φ)).obj M)
    (t : (Δ[1] : SSet.{1}).obj M) :
    (basicsOver.homotopy _).app M (w, t) = simp w (overSide t) :=
  congrArg ((Subtype.val w).2.2.app M) (Prod.ext
    (stdSimplex.objEquiv.injective (by ext j : 3; rfl))
    (stdSimplex.objEquiv.injective (by ext j : 3; rfl)))

/-- The deformation pulling back simplices of basics to the summands. -/
theorem exists_deformation :
    ∃ H : (basicsOver (fst (nerve (SetBelowChain S 0)) Z ≫ coneMap Φ)) ⊗ Δ[1] ⟶
        (basicsOver (fst (nerve (SetBelowChain S 0)) Z ≫ coneMap Φ)),
      ι₁ ≫ H = 𝟙 _ ∧ H ≫ basicsOver.toBsc _ = fst _ _ ≫ basicsOver.toBsc _ ∧
      H ≫ basicsOver.base _ = moved Φ Z hΦ := by
  have h₀ : ι₀ ≫ pulledHomotopy Φ Z hΦ = (fst _ _ ≫ basicsOver.toBsc _) ≫ bscNerveι := by
    apply NatTrans.ext
    funext m
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine (StarSimplex.data_functor_eq_self _ _
      fun a h => absurd h.1 (show (0 : Fin 2) ≠ 1 by decide)).trans ?_
    refine (homotopy_app_eq_simp Φ Z x.1 _).symm.trans ?_
    exact ConcreteCategory.congr_hom (congr_app (basicsOver.ι₀_homotopy _) m) x.1
  have h₁ : ι₁ ≫ pulledHomotopy Φ Z hΦ = moved Φ Z hΦ ≫ fst _ _ ≫ coneMap Φ := by
    apply NatTrans.ext
    funext m
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine (StarSimplex.data_functor_eq_diagram _ _ (fun _ => rfl) (movedVertex x.1 hΦ x.2)
      fun a => rfl).trans ?_
    exact congrArg (fun F : ULift.{0} (Fin (m.unop.len + 1)) ⥤ SetBelowChain S 0 =>
      ofOrderFunctor (F ⋙ Φ)) (CategoryTheory.Functor.ext (fun _ => rfl)
        fun _ _ _ => Subsingleton.elim _ _)
  refine ⟨basicsOver.pack _ _ _ _ h₀ h₁, ?_, basicsOver.pack_toBsc _ _ _ h₀ h₁,
    basicsOver.pack_base _ _ _ h₀ h₁⟩
  refine basicsOver.comp_pack_eq_id _ _ _ h₀ h₁ ι₁ (by rw [ι₁_fst_assoc]) ?_ fun m x t => ?_
  · apply NatTrans.ext
    funext m
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine Prod.ext (nerve_ext fun j => ?_) rfl
    change (if (1 : Fin 2) = 0 then src (index x hΦ) else
      vert x (overSide
        ((ι₁ (X := (basicsOver (fst (nerve (SetBelowChain S 0)) Z ≫ coneMap Φ)))).app m x).2)
        ⟨j⟩) = _
    rw [if_neg (show (1 : Fin 2) ≠ 0 by decide)]
    change ((Subtype.val x).2.1.app m (cylSimplex (overSide _)).1).1.obj j = _
    refine congrArg (fun y : (nerve (SetBelowChain S 0) ⊗ Z).obj m => y.1.obj j) ?_
    refine congrArg ((Subtype.val x).2.1.app m) (stdSimplex.objEquiv.injective ?_)
    rfl
  · refine (StarSimplex.data_functor_eq_self _ _ fun a h => absurd h.2
      (show (1 : Fin 2) ≠ 0 by decide)).trans ?_
    exact (homotopy_app_eq_simp Φ Z x t).symm

end Deformation

/-- Structures extend from the summands of a decomposition to its cone, relative to any
parameters. -/
theorem extendsOver_forget_of_isDecomposition (B : CategoryOfBasics) (hΦ : IsDecomposition Φ) :
    ExtendsOver (forget B) (coneMap Φ) := by
  intro Z C a ha
  let K₀ := (chainBoundary S 0).unionProd C
  obtain ⟨H, hH₁, hHb, hHa⟩ := exists_deformation Φ Z hΦ
  have hstay : ∀ d x (t : (Δ[1] : SSet.{1}).obj d),
      x ∈ (K₀.preimage (basicsOver.base _)).obj d →
        H.app d (x, t) ∈ (K₀.preimage (basicsOver.base _)).obj d := fun d x t hx => by
    change (H ≫ basicsOver.base _).app d (x, t) ∈ K₀.obj d
    rw [hHa]
    refine (Subcomplex.mem_unionProd_iff _ _ _).2 ?_
    obtain hz | ⟨i, hi⟩ := (Subcomplex.mem_unionProd_iff _ _ _).1 hx
    · exact Or.inl hz
    · refine Or.inr ⟨i, fun j => ?_⟩
      change (if times t ⟨j⟩ = 0 then src (index x hΦ) else vert x (overSide t) ⟨j⟩) ≠ level i
      split_ifs
      · exact src_ne_level _ _
      · intro e
        refine hi j (Eq.trans (congrArg (fun y : (nerve (SetBelowChain S 0) ⊗ Z).obj d =>
          y.1.obj j) (congrArg ((Subtype.val x).2.1.app d) (stdSimplex.objEquiv.injective ?_))) e)
        rfl
  have hend : ∀ d x, (ι₀ ≫ H).app d x ∈ (K₀.preimage (basicsOver.base _)).obj d := fun d x => by
    change (H ≫ basicsOver.base _).app d ((ι₀ (X := _)).app d x) ∈ K₀.obj d
    rw [hHa]
    refine (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ⟨0, fun j => ?_⟩)
    change (if times ((ι₀ (X := basicsOver (fst (nerve (SetBelowChain S 0)) Z ≫ coneMap Φ))).app d
      x).2 ⟨j⟩ = 0 then src (index x hΦ) else vert x (overSide
        ((ι₀ (X := basicsOver (fst (nerve (SetBelowChain S 0)) Z ≫ coneMap Φ))).app d x).2) ⟨j⟩) ≠
      level 0
    rw [if_pos (show times
      ((ι₀ (X := basicsOver (fst (nerve (SetBelowChain S 0)) Z ≫ coneMap Φ))).app
      d x).2 ⟨j⟩ = 0 from rfl)]
    exact src_ne_level _ _
  obtain ⟨G, hG, hG'⟩ := exists_extension_of_pull H hstay B.isRightFibration hH₁ hend hHb
    (value_toBsc (B := B) (fst _ _ ≫ coneMap Φ) K₀ a ha)
  exact exists_extension_of_value _ K₀ a ha G hG hG'

end BManifold
