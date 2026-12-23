import Canon.Lemmas.InfinityCat.CatElements.TopFillings
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.Straightening.Extension
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.Straightening.StepA
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.Straightening.TransportData

/-!
# The transports of a coCartesian fibration

Systems of transports on the restrictions of a coCartesian fibration to the simplices of its
base form, as forgetting systems is a trivial fibration, a diagram of infinity-categories with a
family of transports to the fibration.

## Main results

* `InfinityCat.DiagramTransports.ofSystems`: the transports of systems on the restrictions of a
  family.
* `InfinityCat.SystemTransports.exists_isSystemsOn_extension`: such systems extend along
  monomorphisms.
* `InfinityCat.exists_diagramTransports`: every coCartesian fibration has such a diagram and
  such a family; it is bijective over the vertices and takes invertible edges to coCartesian
  edges.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet CoherentNerve
open InfinityCat.LeftStraighten InfinityCat.Straightening
  SatakeTheory.RankOne.InfinityCat.Straightening

namespace SatakeTheory.RankOne.InfinityCat

open _root_.InfinityCat

variable {K X : SSet.{u}}

namespace SystemTransports

variable {n m : SimplexCategory} (E : LeftStraighten.Family K)

/-- A simplex of a family cut out of a family over the base, in the total object of that family. -/
def readMap (Q : SystemSimplex (Δ[0] : SSet.{u}) n) (g : (Δ[0] : SSet.{u}) ⊗ Δ[n.len] ⟶ K)
    (h : Q.family = E.pull g) : Q.family.total ⟶ E.total :=
  eqToHom (congrArg Family.total h) ≫ E.pullMap g

/-- Reading lies over the base. -/
theorem readMap_proj (Q : SystemSimplex (Δ[0] : SSet.{u}) n)
    (g : (Δ[0] : SSet.{u}) ⊗ Δ[n.len] ⟶ K) (h : Q.family = E.pull g) :
    readMap E Q g h ≫ E.proj = Q.family.proj ≫ g := by
  obtain ⟨f, Y, σ⟩ := Q
  obtain rfl : f = E.pull g := h
  rfl

/-- Reading the transports of a restricted system. -/
theorem readMap_restrict (θ : m ⟶ n) {Q : SystemSimplex (Δ[0] : SSet.{u}) n}
    {Q' : SystemSimplex (Δ[0] : SSet.{u}) m} (hQ : Q' = Q.restrict θ)
    {g : (Δ[0] : SSet.{u}) ⊗ Δ[n.len] ⟶ K} {g' : (Δ[0] : SSet.{u}) ⊗ Δ[m.len] ⟶ K}
    (h : Q.family = E.pull g) (h' : Q'.family = E.pull g')
    (hg : g' = (Δ[0] : SSet.{u}) ◁ SSet.stdSimplex.map θ ≫ g) (a : Fin (m.len + 1))
    {d : SimplexCategoryᵒᵖ} {x : (Q'.obj a).left.obj d}
    {x' : (Q.obj (θ.toOrderHom a)).left.obj d} (hx : HEq x x') (I : (out.{u} a).obj d) :
    (readMap E Q' g' h').app d ((Q'.system.map a).app d (x, I)) =
      (readMap E Q g h).app d ((Q.system.map (θ.toOrderHom a)).app d
        (x', (out.image θ.toOrderHom a).app d I)) := by
  subst hQ hg
  obtain rfl := eq_of_heq hx
  obtain ⟨f, Y, σ⟩ := Q
  obtain rfl : f = E.pull g := h
  exact congrArg ((E.pullMap g).app d) (σ.restrictMap_pullMap θ a x I)

/-- Reading is bijective onto the simplices over the image of a vertex. -/
theorem existsUnique_readMap {Q : SystemSimplex (Δ[0] : SSet.{u}) n}
    {g : (Δ[0] : SSet.{u}) ⊗ Δ[n.len] ⟶ K} (h : Q.family = E.pull g)
    (c : Fin (n.len + 1)) {d : SimplexCategoryᵒᵖ} (y : E.total.obj d)
    (hy : y.1 = g.app d (stdSimplex.const 0 0 d, stdSimplex.const n.len c d)) :
    ∃! x, (readMap E Q g h).app d ((Q.system.map c).app d (x, out.single c d)) = y := by
  obtain ⟨f, Y, σ⟩ := Q
  obtain rfl : f = E.pull g := h
  obtain ⟨b, v⟩ := y
  obtain rfl : b = _ := hy
  obtain ⟨x, hx, hxu⟩ := σ.existsUnique c
    (⟨(stdSimplex.const 0 0 d, stdSimplex.const n.len c d), v⟩ : (E.pull g).total.obj d) rfl
  refine ⟨x, congrArg ((E.pullMap g).app d) hx, fun x' hx' => hxu x' (E.pull_total_ext g ?_ hx')⟩
  rw [σ.proj_app]
  exact Prod.ext (out.stdSimplex_ext fun _ => Subsingleton.elim (α := Fin 1) _ _)
    (out.maxMap_single c)

/-- Transported invertible edges are read as coCartesian edges. -/
theorem isCoCartesianEdge_readMap (hE : IsCoCartesianFamily E)
    {Q : SystemSimplex (Δ[0] : SSet.{u}) n} (hQ : IsCoCartesianSimplex n Q)
    {g : (Δ[0] : SSet.{u}) ⊗ Δ[n.len] ⟶ K} (h : Q.family = E.pull g)
    (c : Fin (n.len + 1)) (x : (Q.obj c).left _⦋1⦌) (hx : (Q.obj c).left.IsInvertibleEdge x)
    (I : (out.{u} c) _⦋1⦌) :
    IsCoCartesianEdge E.proj ((readMap E Q g h).app _ ((Q.system.map c).app _ (x, I))) := by
  have hx' : IsCoCartesianEdge (Q.obj c).hom x := by
    have : Quasicategory (Δ[0] : SSet.{u}) := SSet.ChainColimit.quasicategory_stdSimplex 0
    exact isCoCartesianEdge_of_isInvertibleEdge (hQ.obj c).1 (SSet.Edge.mk' x) hx
  have hp := hQ.preserves c (x, I) hx'
  obtain ⟨f, Y, σ⟩ := Q
  obtain rfl : f = E.pull g := h
  exact (isCoCartesianEdge_app_iff_of_isPullback hE (isPullback_pullMap E g) _).2 hp

/-- The value of a diagram of systems acts by transport. -/
theorem act_systemsToCatInfty {e : SimplexCategoryᵒᵖ}
    (Q : (coCartesianSystems (Δ[0] : SSet.{u})).obj e) {a b : Idx.{u} e}
    {d : SimplexCategoryᵒᵖ} (w : (Chains a b).obj d) (x : (Q.1.obj a.down).left.obj d) :
    CatObj.act
      (((show EnrichedFunctor SSet.{u} (SimplicialThickening (Idx.{u} e)) CatObj.{u} from
        systemsToCatInfty.app e Q).map ⟨a⟩ ⟨b⟩).app d w) x =
      Q.1.system.along w x := by
  exact congrArg (fun w' => Q.1.system.along w' x) (Functor.map_id_apply (Chains a b) d w)

/-- The restrictions of a family to the simplices, as families over a point times simplices. -/
def restrictions {E : LeftStraighten.Family K} (hE : IsCoCartesianFamily E) :
    SSet.uliftFunctor.{u + 1, u}.obj K ⟶
      Family.familyCategory (fun _ e => IsCoCartesianFamily e) (Δ[0] : SSet.{u}) where
  app n := ↾fun b => ⟨E.pull (snd _ _ ≫ SSet.yonedaEquiv.symm b.down),
    (onSimplices_isCoCartesianFamily_iff _).2 (hE.pull _)⟩
  naturality n m θ := ConcreteCategory.hom_ext _ _ fun b => Subtype.ext <| by
    change E.pull (snd _ _ ≫ SSet.yonedaEquiv.symm (K.map θ b.down)) =
      (E.pull (snd _ _ ≫ SSet.yonedaEquiv.symm b.down)).pull
        ((Δ[0] : SSet.{u}) ◁ SSet.stdSimplex.map θ.unop)
    rw [Family.pull_pull, whiskerLeft_snd_assoc]
    exact congrArg (fun f => E.pull (snd _ _ ≫ f))
      (SSet.yonedaEquiv_symm_naturality_left θ.unop b.down).symm

/-- Systems of transports on the restrictions of a family to the simplices. -/
def IsSystemsOn (E : LeftStraighten.Family K)
    (L : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ coCartesianSystems (Δ[0] : SSet.{u})) : Prop :=
  ∀ (e : SimplexCategoryᵒᵖ) (b : K.obj e),
    (L.app e ⟨b⟩).1.family = E.pull (snd _ _ ≫ SSet.yonedaEquiv.symm b)

/-- The lift of a monomorphism to the next universe is a monomorphism. -/
theorem mono_uliftFunctor_map {A : SSet.{u}} (i : A ⟶ K) [Mono i] :
    Mono (SSet.uliftFunctor.{u + 1, u}.map i) :=
  have : ∀ d, Mono ((SSet.uliftFunctor.{u + 1, u}.map i).app d) := fun d =>
    (mono_iff_injective _).2 fun _ _ h => ULift.ext _ _
      ((mono_iff_injective (i.app d)).1 inferInstance (congrArg ULift.down h))
  NatTrans.mono_of_mono_app _

/-- Systems on the restrictions of a coCartesian family extend along monomorphisms. -/
theorem exists_isSystemsOn_extension {A : SSet.{u}} (i : A ⟶ K) [Mono i]
    {E : LeftStraighten.Family K}
    (hE : IsCoCartesianFamily E)
    {L₀ : SSet.uliftFunctor.{u + 1, u}.obj A ⟶ coCartesianSystems (Δ[0] : SSet.{u})}
    (h₀ : IsSystemsOn (E.pull i) L₀) :
    ∃ L, SSet.uliftFunctor.{u + 1, u}.map i ≫ L = L₀ ∧ IsSystemsOn E L := by
  have := mono_uliftFunctor_map i
  have sq : CommSq L₀ (SSet.uliftFunctor.{u + 1, u}.map i)
      (coCartesianSystemsToFamilies (Δ[0] : SSet.{u})) (restrictions hE) :=
    ⟨SSet.hom_ext fun e => ConcreteCategory.hom_ext _ _ fun a => Subtype.ext <| by
      refine (h₀ e a.down).trans ((Family.pull_pull E _ _).trans (congrArg E.pull ?_))
      rw [Category.assoc, SSet.yonedaEquiv_symm_comp]
      rfl⟩
  have := trivialFibrations_coCartesianSystemsToFamilies (S := (Δ[0] : SSet.{u}))
    (SSet.uliftFunctor.{u + 1, u}.map i) (MorphismProperty.monomorphisms.infer_property _)
  exact ⟨sq.lift, sq.fac_left,
    fun e b => congrArg (fun ψ => (ψ.app e ⟨b⟩).1) sq.fac_right⟩

end SystemTransports

open SatakeTheory.RankOne.InfinityCat.SystemTransports

variable {E : LeftStraighten.Family K} {L : SSet.uliftFunctor.{u + 1, u}.obj K ⟶
  coCartesianSystems (Δ[0] : SSet.{u})} (hfam : IsSystemsOn E L)

/-- The transports of systems on the restrictions of a family. -/
def DiagramTransports.ofSystems : DiagramTransports (L ≫ systemsToCatInfty) E.proj where
  map {e} b c {d} x I := (readMap E (L.app e ⟨b⟩).1 _ (hfam e b)).app d
    (((L.app e ⟨b⟩).1.system.map c.down).app d (x, I))
  map_operator {e} b c {d d'} θ x I := by
    refine Eq.trans ?_ (NatTrans.naturality_apply (readMap E (L.app e ⟨b⟩).1 _ (hfam e b)) θ _)
    exact congrArg ((readMap E (L.app e ⟨b⟩).1 _ (hfam e b)).app d')
      ((L.app e ⟨b⟩).1.system.app_map c.down θ x I)
  map_proj {e} b c {d} x I := by
    refine (congrArg (fun ψ => ψ.app d (((L.app e ⟨b⟩).1.system.map c.down).app d (x, I)))
      (readMap_proj E _ _ (hfam e b))).trans ?_
    exact congrArg (fun t => (snd _ _ ≫ SSet.yonedaEquiv.symm b).app d t)
      ((L.app e ⟨b⟩).1.system.proj_app c.down x I)
  restrict {e e'} φ b c {d} x x' h I := by
    have hnat : (L.app e' ⟨K.map φ b⟩).1 = (L.app e ⟨b⟩).1.restrict φ.unop :=
      congrArg Subtype.val (NatTrans.naturality_apply L φ
        (⟨b⟩ : (SSet.uliftFunctor.{u + 1, u}.obj K).obj _))
    exact readMap_restrict E φ.unop hnat (hfam e b) (hfam e' _) (by
      rw [whiskerLeft_snd_assoc]
      exact congrArg (snd _ _ ≫ ·)
        (SSet.yonedaEquiv_symm_naturality_left φ.unop b).symm) c.down
      (Sigma.mk.inj_iff.1 h).2 I
  split {e} b {c c'} h {d} x I hI := by
    refine congrArg ((readMap E (L.app e ⟨b⟩).1 _ (hfam e b)).app d) ?_
    refine (congrArg (fun y => ((L.app e ⟨b⟩).1.system.map c'.down).app d (y, _))
      (act_systemsToCatInfty (L.app e ⟨b⟩) _ x)).trans ?_
    refine (L.app e ⟨b⟩).1.system.split h x I _ hI ?_
    refine ((L.app e ⟨b⟩).1.system.map_point c'.down _ _).trans ?_
    exact congrArg (fun J => ((L.app e ⟨b⟩).1.system.map c.down).app d (x, J))
      (out.ofPath_toPath h I)

namespace DiagramTransports

/-- The transports of systems take invertible edges to coCartesian edges. -/
theorem isCoCartesianEdge_ofSystems (hE : IsCoCartesianFamily E) (e : SimplexCategoryᵒᵖ)
    (b : K.obj e) (c : Idx.{u} e)
    (x : ((simplexValue (L ≫ systemsToCatInfty) b).obj ⟨c⟩).carrier _⦋1⦌)
    (I : (out.{u} c.down) _⦋1⦌)
    (hx : ((simplexValue (L ≫ systemsToCatInfty) b).obj ⟨c⟩).carrier.IsInvertibleEdge x) :
    IsCoCartesianEdge E.proj ((ofSystems hfam).map b c x I) :=
  isCoCartesianEdge_readMap E hE (L.app e ⟨b⟩).2 (hfam e b) c.down x hx I

/-- The transports of systems are bijective over the vertices. -/
theorem existsUnique_ofSystems (e : SimplexCategoryᵒᵖ) (b : K.obj e) (c : Idx.{u} e)
    (d : SimplexCategoryᵒᵖ) (y : E.total.obj d)
    (hy : E.proj.app d y =
      (SSet.yonedaEquiv.symm b).app d (stdSimplex.const e.unop.len c.down d)) :
    ∃! x, (ofSystems hfam).map b c x (out.single c.down d) = y :=
  existsUnique_readMap E (hfam e b) c.down y hy

end DiagramTransports

omit hfam in
/-- **Every coCartesian fibration has a diagram with a family of transports to it**, bijective
over the vertices and taking invertible edges to coCartesian edges. -/
theorem exists_diagramTransports {q : X ⟶ K} (hq : IsCoCartesianFibration q) :
    ∃ (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}) (T : DiagramTransports p q),
      (∀ (e : SimplexCategoryᵒᵖ) (b : K.obj e) (c : Idx.{u} e)
        (x : ((simplexValue p b).obj ⟨c⟩).carrier _⦋1⦌) (I : (out.{u} c.down) _⦋1⦌),
        ((simplexValue p b).obj ⟨c⟩).carrier.IsInvertibleEdge x →
          IsCoCartesianEdge q (T.map b c x I)) ∧
      ∀ (e : SimplexCategoryᵒᵖ) (b : K.obj e) (c : Idx.{u} e) (d : SimplexCategoryᵒᵖ)
        (y : X.obj d), q.app d y =
            (SSet.yonedaEquiv.symm b).app d (stdSimplex.const e.unop.len c.down d) →
          ∃! x, T.map b c x (out.single c.down d) = y := by
  let A : SSet.{u} := (⊥ : K.Subcomplex)
  let z : SSet.uliftFunctor.{u + 1, u}.obj A ⟶ coCartesianSystems (Δ[0] : SSet.{u}) :=
    { app := fun d => ↾fun t => t.down.2.elim
      naturality := fun d d' θ => by ext t; exact t.down.2.elim }
  have hE := isCoCartesianFamily_ofMap hq
  obtain ⟨L, -, hfam⟩ := exists_isSystemsOn_extension (⊥ : K.Subcomplex).ι hE (L₀ := z)
    fun e b => b.2.elim
  let T := DiagramTransports.ofSystems hfam
  let φ : (Family.ofMap q).total ⟶ X := (Family.ofMapIso q).hom
  have hφ : φ ≫ q = (Family.ofMap q).proj := Family.ofMapIso_hom_comp q
  refine ⟨L ≫ systemsToCatInfty,
    { map := fun {e} b c {d} x I => φ.app d (T.map b c x I)
      map_operator := fun {e} b c {d d'} θ x I =>
        (congrArg (φ.app d') (T.map_operator b c θ x I)).trans (NatTrans.naturality_apply φ θ _)
      map_proj := fun {e} b c {d} x I =>
        (ConcreteCategory.congr_hom (NatTrans.congr_app hφ d) _).trans (T.map_proj b c x I)
      restrict := fun {e e'} θ b c {d} x x' h I => congrArg (φ.app d) (T.restrict θ b c x x' h I)
      split := fun {e} b {c c'} h {d} x I hI => congrArg (φ.app d) (T.split b h x I hI) },
    fun e b c x I hx => ?_, fun e b c d y hy => ?_⟩
  · have sq : IsPullback φ (Family.ofMap q).proj q (𝟙 K) :=
      IsPullback.of_horiz_isIso ⟨hφ.trans (Category.comp_id _).symm⟩
    exact (isCoCartesianEdge_app_iff_of_isPullback hq sq _).2
      (DiagramTransports.isCoCartesianEdge_ofSystems hfam hE e b c x I hx)
  · obtain ⟨x, hx, hu⟩ := DiagramTransports.existsUnique_ofSystems hfam e b c d
      ((Family.ofMapIso q).inv.app d y) hy
    refine ⟨x, ?_, fun x' hx' => hu x' ?_⟩
    · exact (congrArg (φ.app d) hx).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (Family.ofMapIso q).inv_hom_id d) y)
    · refine ((ConcreteCategory.congr_hom (NatTrans.congr_app
        (Family.ofMapIso q).hom_inv_id d) _).symm).trans ?_
      exact congrArg ((Family.ofMapIso q).inv.app d) hx'

end SatakeTheory.RankOne.InfinityCat
