import Canon.Lemmas.InfinityCat.CatElements.FibreEquivalence
import Canon.Lemmas.InfinityCat.CatElements.TransportEdges
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.CatElements.SystemTransports

/-!
# Every coCartesian fibration is classified by a diagram

A section of forgetting fillings makes the elements of a diagram with a family of transports to a
coCartesian fibration map to that fibration.  When the transports are bijective over the vertices
the map is an equivalence on fibres, and when they take invertible edges to coCartesian edges it
takes transport edges to coCartesian edges: it is then an equivalence over the base.

## Main results

* `InfinityCat.DiagramTransports.toFibration`: the map from the elements, with
  `isClassifyingEquivalence_toFibration`.
* `InfinityCat.DiagramTransports.exists_isClassifyingEquivalence`
* `InfinityCat.exists_isClassifyingEquivalence`.
-/

universe u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet CoherentNerve
open MorphismProperty
open InfinityCat.LeftStraighten

namespace SatakeTheory.RankOne.InfinityCat

open SatakeTheory.RankOne _root_.InfinityCat

variable {K X : SSet.{u}} {p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}} {q : X ⟶ K}

namespace DiagramTransports

open _root_.InfinityCat.DiagramTransports

variable (T : DiagramTransports p q) {k : K _⦋0⦌} {e e' d d' : SimplexCategoryᵒᵖ}

variable (k) in
/-- The transport of the value at a vertex, as a map to the fibration. -/
noncomputable def vertexMap : (vertexValue p k).carrier ⟶ X where
  app d := ↾fun x => T.map k (⟨(0 : Fin 1)⟩ : Idx.{u} (Opposite.op ⦋0⦌)) x (out.single 0 d)
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x =>
    T.map_operator k (⟨(0 : Fin 1)⟩ : Idx.{u} (Opposite.op ⦋0⦌)) θ x (out.single 0 _)

variable (k) in
/-- The transport of the value at a vertex lies over the vertex. -/
theorem vertexMap_proj : T.vertexMap k ≫ q = SSet.const k :=
  SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x =>
    (T.map_proj k (⟨(0 : Fin 1)⟩ : Idx.{u} (Opposite.op ⦋0⦌)) x (out.single 0 d)).trans
      ((congrArg ((SSet.yonedaEquiv.symm k).app d) (out.maxMap_single (0 : Fin 1))).trans
        (congrArg (fun φ : d.unop ⟶ ⦋0⦌ => K.map φ.op k) (Subsingleton.elim _ _)))

variable (k) in
/-- The transport of the value at a vertex, as a map to the fibre. -/
noncomputable def toFibre : (vertexValue p k).carrier ⟶ (fibre q k : SSet.{u}) :=
  Subcomplex.lift (T.vertexMap k) (range_le_fibre q k _ (T.vertexMap_proj k))

variable (k) in
/-- Transports that are bijective over the vertices give the fibres. -/
theorem isIso_toFibre
    (hT : ∀ (d : SimplexCategoryᵒᵖ) (y : X.obj d),
      q.app d y = (SSet.yonedaEquiv.symm k).app d (stdSimplex.const 0 0 d) →
        ∃! x, T.map k (⟨(0 : Fin 1)⟩ : Idx.{u} (Opposite.op ⦋0⦌)) x (out.single 0 d) = y) :
    IsIso (T.toFibre k) :=
  Straightening.isIso_lift_of_existsUnique _ _ fun d y hy => hT d y
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp q k) d)
      (⟨y, hy⟩ : (fibre q k : SSet.{u}).obj d)).trans
        (congrArg (fun φ : d.unop ⟶ ⦋0⦌ => K.map φ.op k) (Subsingleton.elim _ _)))

/-- The filling of a simplex of a value: its transports at the first vertices of the stages. -/
noncomputable def valueFilling (x : (vertexValue p k).carrier.obj e) : T.Filling e where
  element := elements.ofValue CatObj.forget p k x
  hom :=
    { app := fun d => ↾fun v => (T.vertexMap k).app d
        ((vertexValue p k).carrier.map (TopStages.firstOperator v) x)
      naturality := fun d d' θ => ConcreteCategory.hom_ext _ _ fun v =>
        (congrArg ((T.vertexMap k).app d')
          (Functor.map_comp_apply (vertexValue p k).carrier (TopStages.firstOperator v) θ x)).trans
            (NatTrans.naturality_apply (T.vertexMap k) θ _) }
  hom_proj d v :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (T.vertexMap_proj k) d) _).trans
      ((congrArg (fun φ : d.unop ⟶ ⦋0⦌ => K.map φ.op k) (Subsingleton.elim _ _)).trans
        (Functor.map_comp_apply K (e.unop.const ⦋0⦌ 0 ≫ 𝟙 _).op (TopStages.maxOperator v) k))
  hom_through d v c h := by
    let φ : Opposite.op ⦋0⦌ ⟶ e := (e.unop.const ⦋0⦌ 0 ≫ 𝟙 _).op
    let y : (catElements p).obj e := elements.ofValue CatObj.forget p k x
    have hy : (⟨_, catValue y c (TopStages.left h)⟩ : Σ Y : CatObj.{u}, Y.carrier.obj d) =
        ⟨vertexValue p k, (vertexValue p k).carrier.map (TopStages.firstOperator v) x⟩ :=
      (sigma_diagram_congr (c' := ElementCone.ofValue _ x) (simplexValue_map p φ k)
        (eqRec_heq _ _) c (TopStages.left h)).trans rfl
    refine Eq.trans ?_ (T.restrict φ k c (catValue y c (TopStages.left h))
      ((vertexValue p k).carrier.map (TopStages.firstOperator v) x) hy (TopStages.right h)).symm
    exact congrArg
      (T.map k (⟨(0 : Fin 1)⟩ : Idx.{u} (Opposite.op ⦋0⦌))
        ((vertexValue p k).carrier.map (TopStages.firstOperator v) x))
      (out.eq_single _ fun _ => Subsingleton.elim (α := Fin 1) _ _).symm

/-- The fillings of the simplices of a value are natural. -/
theorem valueFilling_map (φ : e ⟶ e') (x : (vertexValue p k).carrier.obj e) :
    T.valueFilling ((vertexValue p k).carrier.map φ x) = (T.valueFilling x).map φ := by
  refine Filling.ext ?_ (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun v => ?_)
  · exact congrArg Subtype.val
      (NatTrans.naturality_apply (elements.fibreInclusion CatObj.forget p k) φ x)
  · refine congrArg ((T.vertexMap k).app d) ?_
    rw [← Functor.map_comp_apply, ← TopStages.firstOperator_push]
    rfl

variable (k) in
/-- The fillings of the value at a vertex, as a map to the fibre of the fillings. -/
noncomputable def valueFillings : (vertexValue p k).carrier ⟶
    (fibre (fillings.toElements T ≫ catElements.proj p) k : SSet.{u}) where
  app e := ↾fun x => ⟨T.valueFilling x,
    ((elements.fibreInclusion CatObj.forget p k).app e x).2⟩
  naturality _ _ φ := ConcreteCategory.hom_ext _ _ fun x =>
    Subtype.ext (T.valueFilling_map φ x)

/-- Forgetting the fillings of a value gives the inclusion of the value. -/
theorem valueFillings_toElements :
    T.valueFillings k ≫ fibreMap (fillings.toElements T) rfl k =
      elements.fibreInclusion CatObj.forget p k :=
  rfl

/-- The simplices of the fillings of a value are its transports. -/
theorem valueFillings_toTotal :
    T.valueFillings k ≫ fibreMap (fillings.toTotal T) (fillings.toTotal_proj T) k =
      T.toFibre k :=
  SSet.hom_ext fun e => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext <|
    congrArg ((T.vertexMap k).app e)
      ((congrArg (fun ψ => (vertexValue p k).carrier.map ψ x)
        (TopStages.firstOperator_vertices e)).trans
          (Functor.map_id_apply (vertexValue p k).carrier e x))

/-- A section of forgetting fillings gives equivalences on fibres when the transports at the
vertices are equivalences onto the fibres. -/
theorem isEquivalence_fibreMap [InnerFibration q] (s : catElements p ⟶ T.fillings)
    (hs : s ≫ fillings.toElements T = 𝟙 _) (f : catElements p ⟶ X)
    (hsf : s ≫ fillings.toTotal T = f) (hf : f ≫ q = catElements.proj p)
    (hT : IsEquivalence (T.toFibre k)) : IsEquivalence (fibreMap f hf k) := by
  have := innerFibration_catElementsProj p
  let r := fillings.toElements T ≫ catElements.proj p
  let P : (fibre r k : SSet.{u}) ⟶ fibre (catElements.proj p) k :=
    fibreMap (fillings.toElements T) rfl k
  have hP : ∀ n : ℕ, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι P := fun n =>
    ⟨fun {σ τ} sq => by
      have := T.trivialFibrations_toElements _
        (MorphismProperty.monomorphisms.infer_property (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι)
      have sq' : CommSq (σ ≫ (fibre r k).ι) ∂Δ[n].ι (fillings.toElements T)
          (τ ≫ (fibre (catElements.proj p) k).ι) :=
        ⟨by rw [Category.assoc, ← Category.assoc ∂Δ[n].ι τ, ← sq.w]; rfl⟩
      refine ⟨⟨⟨Subcomplex.lift sq'.lift (range_le_fibre r k _ ?_), ?_, ?_⟩⟩⟩
      · rw [reassoc_of% sq'.fac_right, fibre_ι_comp, comp_const]
      · rw [← cancel_mono (fibre r k).ι, Category.assoc, Subcomplex.lift_ι, sq'.fac_left]
      · rw [← cancel_mono (fibre (catElements.proj p) k).ι, Category.assoc]
        exact sq'.fac_right⟩
  have : InnerFibration P := ⟨fun _ _ j hj => by
    obtain ⟨_, _, _⟩ := hj
    have hmono : (monomorphisms SSet.{u}).rlp P := by
      rw [rlp_monomorphisms]
      rintro _ _ _ ⟨n⟩
      exact hP n
    exact hmono _ (MorphismProperty.monomorphisms.infer_property _)⟩
  have : Quasicategory (fibre r k : SSet.{u}) := quasicategory_of_innerFibration P
  have hPe : IsEquivalence P := isEquivalence_of_trivialFibration P hP
  have hJ : IsEquivalence (T.valueFillings k) := IsEquivalence.of_comp_right hPe
    (T.valueFillings_toElements ▸ isEquivalence_fibreInclusion p k)
  have : Quasicategory (vertexValue p k).carrier := hJ.1
  have hF : IsEquivalence (fibreMap (fillings.toTotal T) (fillings.toTotal_proj T) k) :=
    hJ.of_comp_left (T.valueFillings_toTotal (k := k) ▸ hT)
  have hsr : s ≫ fillings.toElements T ≫ catElements.proj p = catElements.proj p := by
    rw [reassoc_of% hs]
  have hS : IsEquivalence (fibreMap s hsr k) := IsEquivalence.of_comp_right hPe (by
    have : fibreMap s hsr k ≫ P = 𝟙 _ := SSet.hom_ext fun e => ConcreteCategory.hom_ext _ _
      fun x => Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app hs e) x.1)
    rw [this]
    exact isEquivalence_of_isIso (𝟙 _))
  subst hsf
  exact hS.comp hF

/-- The chain of stages of an edge from its start through both vertices to its end. -/
def middleStages : (TopStages.{u} (Opposite.op ⦋1⦌)).obj (Opposite.op ⦋2⦌) :=
  ⟨Monotone.functor (f := ![TopStages.vertexStage (e := Opposite.op ⦋1⦌) ⟨(0 : Fin 2)⟩,
      ⟨⟨((⟨(0 : Fin 2)⟩ : Idx.{u} (Opposite.op ⦋1⦌)) : WithTop (Idx.{u} (Opposite.op ⦋1⦌)))⟩,
        { I := Set.univ
          left := trivial
          right := trivial
          left_le := fun x _ => by
            cases x with
            | top => exact le_top
            | coe x => exact WithTop.coe_le_coe.2 (ULift.up_le.2 (Fin.zero_le _))
          le_right := fun _ _ => le_top }⟩,
      TopStages.vertexStage (e := Opposite.op ⦋1⦌) ⟨(1 : Fin 2)⟩])
    (Fin.monotone_iff_le_succ.2 fun i => by
      fin_cases i
      · exact ⟨le_rfl, fun _ _ _ => trivial⟩
      · refine ⟨WithTop.coe_le_coe.2 (ULift.up_le.2 (Fin.zero_le _)), fun t _ ht => ?_⟩
        cases t with
        | top => exact Or.inr rfl
        | coe t =>
          exact Or.inl (congrArg WithTop.some (ULift.ext _ _
            (le_antisymm (Fin.le_last (n := 1) _) (ULift.up_le.1 (WithTop.coe_le_coe.1 ht))))) ), by
    rintro _ ⟨k, rfl⟩
    fin_cases k <;> exact WithTop.coe_lt_top _⟩

/-- A filling of a transport edge gives a coCartesian edge. -/
theorem isCoCartesianEdge_toTotal (hq : IsCoCartesianFibration q)
    (hT : ∀ (b : K _⦋1⦌) (c : Idx.{u} (Opposite.op ⦋1⦌))
      (x : ((simplexValue p b).obj ⟨c⟩).carrier _⦋1⦌) (I : (out.{u} c.down) _⦋1⦌),
      ((simplexValue p b).obj ⟨c⟩).carrier.IsInvertibleEdge x →
        IsCoCartesianEdge q (T.map b c x I))
    (z : T.Filling (Opposite.op ⦋1⦌)) (hz : IsTransportEdge CatObj.forget p z.element) :
    IsCoCartesianEdge q ((fillings.toTotal T).app _ z) := by
  let t := middleStages.{u}
  have hside : ∀ (v : (TopStages.{u} (Opposite.op ⦋1⦌)) _⦋1⦌) (c : Idx.{u} (Opposite.op ⦋1⦌))
      (h : TopStages.Through c v), IsCoCartesianEdge q (z.hom.app _ v) := fun v c h => by
    rw [z.hom_through _ v c h]
    exact hT _ c _ _ (isInvertibleEdge_catValue_edge hz (TopStages.left h))
  have h₂ : TopStages.Through (⟨(0 : Fin 2)⟩ : Idx.{u} (Opposite.op ⦋1⦌))
      ((TopStages.{u} (Opposite.op ⦋1⦌)).δ 2 t) := fun k => by
    fin_cases k
    · exact Or.inl rfl
    · trivial
  have h₀ : TopStages.Through (⟨(1 : Fin 2)⟩ : Idx.{u} (Opposite.op ⦋1⦌))
      ((TopStages.{u} (Opposite.op ⦋1⦌)).δ 0 t) := fun k => by
    fin_cases k
    · trivial
    · exact Or.inl rfl
  have h₁ : (TopStages.{u} (Opposite.op ⦋1⦌)).δ 1 t = TopStages.vertices (Opposite.op ⦋1⦌) :=
    TopStages.ext fun k x => by fin_cases k <;> rfl
  change IsCoCartesianEdge q (z.hom.app _ (TopStages.vertices _))
  rw [← h₁, δ_naturality_apply]
  refine Straightening.isCoCartesianEdge_long hq (z.hom.app _ t) ?_ ?_
  · rw [← δ_naturality_apply]
    exact hside _ _ h₂
  · rw [← δ_naturality_apply]
    exact hside _ _ h₀

end DiagramTransports

/-- A map over the base to a coCartesian fibration that keeps coCartesian edges and is an
equivalence on fibres is an equivalence over the base. -/
theorem isEquivalenceOver_of_fibreMap {M : SSet.{u}} [Quasicategory K] {r : M ⟶ K}
    (hq : IsCoCartesianFibration q) (hr : IsCoCartesianFibration r) {f : M ⟶ X} (hf : f ≫ q = r)
    (hpres : ∀ c, IsCoCartesianEdge r c → IsCoCartesianEdge q (f.app _ c))
    (hfib : ∀ s, IsEquivalence (fibreMap f hf s)) : IsEquivalenceOver r q f := by
  subst hf
  exact (isEquivalence_of_fibrewise hq hr hpres hfib).isEquivalenceOver hr hq rfl

namespace DiagramTransports

open _root_.InfinityCat.DiagramTransports

variable [InnerFibration q] (T : DiagramTransports p q)

theorem exists_fillingsSection :
    ∃ s : catElements p ⟶ T.fillings, s ≫ fillings.toElements T = 𝟙 _ := by
  have ht : trivialFibrations (fillings.toElements T) := T.trivialFibrations_toElements
  obtain ⟨s, -, hs, -⟩ := exists_section_homotopy_over (fillings.toElements T)
    fun n => ht _
      (MorphismProperty.monomorphisms.infer_property (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι)
  exact ⟨s, hs⟩

/-- A choice of fillings of all elements.  Any two choices are naturally equivalent over the
elements (`areNaturallyEquivalentOver_toTotal`). -/
noncomputable def fillingsSection : catElements p ⟶ T.fillings :=
  T.exists_fillingsSection.choose

theorem fillingsSection_toElements : T.fillingsSection ≫ fillings.toElements T = 𝟙 _ :=
  T.exists_fillingsSection.choose_spec

/-- The map from the elements to the fibration given by a choice of fillings. -/
noncomputable def toFibration : catElements p ⟶ X :=
  T.fillingsSection ≫ fillings.toTotal T

/-- The map to the fibration lies over the base. -/
theorem toFibration_proj : T.toFibration ≫ q = catElements.proj p := by
  rw [toFibration, Category.assoc, fillings.toTotal_proj,
    reassoc_of% T.fillingsSection_toElements]

/-- Two families of fillings of the same elements give maps to the fibration that are naturally
equivalent over the base. -/
theorem areNaturallyEquivalentOver_toTotal {A : SSet.{u}} {v w : A ⟶ T.fillings}
    (h : v ≫ fillings.toElements T = w ≫ fillings.toElements T) :
    AreNaturallyEquivalentOver q (v ≫ fillings.toTotal T) (w ≫ fillings.toTotal T) := by
  obtain ⟨H, h₀, h₁, hH, hHi⟩ :=
    exists_invertibleTransformation_of_comp_eq T.trivialFibrations_toElements h
  refine areNaturallyEquivalentOver_of_transformation (H ≫ fillings.toTotal T)
    (by rw [reassoc_of% h₀]) (by rw [reassoc_of% h₁]) ?_ fun z => ?_
  · simp only [Category.assoc, fillings.toTotal_proj]
    rw [reassoc_of% hH]
  · refine isInvertibleEdge_of_edge_eq (f := (Edge.mk' _).map (fillings.toTotal T)) ?_
      ((hHi z).map (fillings.toTotal T))
    exact (SSet.yonedaEquiv_comp (CartesianMonoidalCategory.lift (SSet.const z) (𝟙 _) ≫ H)
      (fillings.toTotal T)).symm.trans (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))

/-- At a vertex the map to the fibration is the transport of the value. -/
theorem areNaturallyEquivalentOver_inclusion_toFibration (k : K _⦋0⦌) :
    AreNaturallyEquivalentOver q (T.vertexMap k)
      (catElements.inclusion p k ≫ T.toFibration) := by
  let v : (vertexValue p k).carrier ⟶ T.fillings :=
    T.valueFillings k ≫ (fibre (fillings.toElements T ≫ catElements.proj p) k).ι
  have hv : v ≫ fillings.toTotal T = T.vertexMap k :=
    congrArg (· ≫ (fibre q k).ι) (T.valueFillings_toTotal (k := k))
  let i : (vertexValue p k).carrier ⟶ catElements p := catElements.inclusion p k
  have hi : v ≫ fillings.toElements T = (i ≫ T.fillingsSection) ≫ fillings.toElements T :=
    (congrArg (· ≫ (fibre (catElements.proj p) k).ι) (T.valueFillings_toElements (k := k))).trans
      (((congrArg (i ≫ ·) T.fillingsSection_toElements).trans (Category.comp_id i)).symm.trans
        (Category.assoc _ _ _).symm)
  exact hv ▸ (Category.assoc _ _ _).subst (motive := fun m => AreNaturallyEquivalentOver q _ m)
    (T.areNaturallyEquivalentOver_toTotal hi)

variable (hq : IsCoCartesianFibration q)
  (hTc : ∀ (b : K _⦋1⦌) (c : Idx.{u} (Opposite.op ⦋1⦌))
    (x : ((simplexValue p b).obj ⟨c⟩).carrier _⦋1⦌) (I : (out.{u} c.down) _⦋1⦌),
    ((simplexValue p b).obj ⟨c⟩).carrier.IsInvertibleEdge x →
      IsCoCartesianEdge q (T.map b c x I))

include hq hTc in
/-- Transports that take invertible edges to coCartesian edges give a map that keeps coCartesian
edges. -/
theorem isCoCartesianEdge_toFibration [Quasicategory K] {c : (catElements p) _⦋1⦌}
    (hc : IsCoCartesianEdge (catElements.proj p) c) :
    IsCoCartesianEdge q (T.toFibration.app _ c) := by
  refine T.isCoCartesianEdge_toTotal hq hTc (T.fillingsSection.app _ c) ?_
  change IsTransportEdge CatObj.forget p
    ((T.fillingsSection ≫ fillings.toElements T).app (Opposite.op ⦋1⦌) c)
  rw [T.fillingsSection_toElements]
  exact (isCoCartesianEdge_iff_isTransportEdge p).1 hc

include hq hTc in
/-- Transports that are moreover equivalences onto the fibres at the vertices exhibit the
fibration as classified by the diagram. -/
theorem isClassifyingEquivalence_toFibration [Quasicategory K]
    (hTu : ∀ k, IsEquivalence (T.toFibre k)) :
    IsClassifyingEquivalence p q T.toFibration :=
  ⟨hq, isEquivalenceOver_of_fibreMap hq (isCoCartesianFibration_catElementsProj p)
    T.toFibration_proj (fun _ hc => T.isCoCartesianEdge_toFibration hq hTc hc)
    fun k => T.isEquivalence_fibreMap T.fillingsSection T.fillingsSection_toElements _ rfl
      T.toFibration_proj (hTu k)⟩

end DiagramTransports

/-- A family of transports that are equivalences onto the fibres at the vertices and take
invertible edges to coCartesian edges exhibits the fibration as classified by its diagram,
compatibly with the
transports of the values at the vertices. -/
theorem DiagramTransports.exists_isClassifyingEquivalence [Quasicategory K]
    (hq : IsCoCartesianFibration q) (T : DiagramTransports p q)
    (hTc : ∀ (b : K _⦋1⦌) (c : Idx.{u} (Opposite.op ⦋1⦌))
      (x : ((simplexValue p b).obj ⟨c⟩).carrier _⦋1⦌) (I : (out.{u} c.down) _⦋1⦌),
      ((simplexValue p b).obj ⟨c⟩).carrier.IsInvertibleEdge x →
        IsCoCartesianEdge q (T.map b c x I))
    (hTu : ∀ k, IsEquivalence (T.toFibre k)) :
    ∃ f : catElements p ⟶ X, IsClassifyingEquivalence p q f ∧ ∀ k : K _⦋0⦌,
      AreNaturallyEquivalentOver q (T.vertexMap k) (catElements.inclusion p k ≫ f) :=
  have := hq.1
  ⟨T.toFibration, T.isClassifyingEquivalence_toFibration hq hTc hTu,
    T.areNaturallyEquivalentOver_inclusion_toFibration⟩

/-- **Every coCartesian fibration over an infinity-category is classified by a diagram.** -/
theorem exists_isClassifyingEquivalence [Quasicategory K] (hq : IsCoCartesianFibration q) :
    ∃ (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}) (f : catElements p ⟶ X),
      IsClassifyingEquivalence p q f := by
  obtain ⟨p, T, hTc, hTu⟩ := exists_diagramTransports hq
  obtain ⟨f, hf, -⟩ := T.exists_isClassifyingEquivalence hq (hTc (Opposite.op ⦋1⦌))
    fun k =>
      have := T.isIso_toFibre k (hTu (Opposite.op ⦋0⦌) k ⟨(0 : Fin 1)⟩)
      have : Quasicategory (fibre q k : SSet.{u}) := have := hq.1; quasicategory_fibre q k
      isEquivalence_of_isIso (T.toFibre k)
  exact ⟨p, f, hf⟩

end SatakeTheory.RankOne.InfinityCat
