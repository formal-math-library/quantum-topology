/-
Simplices of families of singular manifolds over a pointed set and their members.
-/
import Canon.Lemmas.InfinityCat.CoherentHorn
import Canon.Lemmas.InfinityCat.OperadicNerveFibreOver
import Canon.Lemmas.Topology.Conical.FamilyMember

/-!
# Simplices of families over a pointed set

A simplex of families of singular manifolds lies over the degenerate simplices at the pointed set
`⟨m⟩` when its families have `m` members and its index maps are identities.  Conjugating it by
the retractions to members gives its simplices of members, which determine it; and any `m`
simplices over `⟨1⟩` are the members of one over `⟨m⟩`.

## Main results

* `Topology.SnglrFam.IsOverPt`, `Topology.SnglrFam.isOverPt_of_mem`,
  `Topology.SnglrFam.mem_of_isOverPt`.
* `Topology.SnglrFam.cylData`, `Topology.SnglrFam.memberSimplex`.
* `Topology.SnglrFam.eq_of_memberSimplex_eq`, `Topology.SnglrFam.exists_memberSimplex_eq`.
-/

open CategoryTheory Opposite Simplicial SimplicialCategory SSet Set InfinityCat

noncomputable section

namespace Topology.SnglrFam

variable {m : ℕ} {J : Type} [LinearOrder J]

/-- The simplicial functor `σ` has families with `m` members and identities as index maps. -/
def IsOverPt (m : ℕ) (σ : EnrichedFunctor SSet.{0} (SimplicialThickening J) SnglrFam) : Prop :=
  ∃ card : ∀ a : J, (σ.obj ⟨a⟩).card = m,
    ∀ (a b : J) (d : SimplexCategoryᵒᵖ) (v : (CoherentNerve.Chains a b).obj d)
      (i : Fin (σ.obj ⟨a⟩).card),
      HomSimplex.index ((σ.map ⟨a⟩ ⟨b⟩).app d v) i =
        some (Fin.cast ((card a).trans (card b).symm) i)

variable {σ : EnrichedFunctor SSet.{0} (SimplicialThickening J) SnglrFam}

theorem IsOverPt.card (h : IsOverPt m σ) (a : J) : (σ.obj ⟨a⟩).card = m :=
  h.1 a

theorem IsOverPt.index (h : IsOverPt m σ) (a b : J) (d : SimplexCategoryᵒᵖ)
    (v : (CoherentNerve.Chains a b).obj d) (i : Fin (σ.obj ⟨a⟩).card) :
    HomSimplex.index ((σ.map ⟨a⟩ ⟨b⟩).app d v) i =
      some (Fin.cast ((h.card a).trans (h.card b).symm) i) :=
  h.2 a b d v i

/-- A restriction of a functor over `⟨m⟩` is over `⟨m⟩`. -/
theorem IsOverPt.comap (h : IsOverPt m σ) {K : Type} [LinearOrder K] (f : K →o J) :
    IsOverPt m ((SimplicialThickening.functor f).comp SSet σ) :=
  ⟨fun k => h.card (f k),
    fun a b d v i => h.index (f a) (f b) d (CoherentNerve.Chains.push f v) i⟩

/-- All simplices of morphisms between two vertices have the index map of the direct path. -/
theorem index_app_eq_orderFunctor_map {a b : J} (hab : a ≤ b) (d : SimplexCategoryᵒᵖ)
    (v : (CoherentNerve.Chains a b).obj d) :
    HomSimplex.index ((σ.map ⟨a⟩ ⟨b⟩).app d v) =
      (CoherentNerve.orderFunctor isConstantOnEdges_indexFunctor σ).map (homOfLE hab) := by
  have h1 : HomSimplex.index ((σ.map ⟨a⟩ ⟨b⟩).app (op ⦋0⦌)
      ((CoherentNerve.Chains a b).map (SimplexCategory.const ⦋0⦌ d.unop 0).op v)) =
        HomSimplex.index ((σ.map ⟨a⟩ ⟨b⟩).app d v) :=
    congrArg HomSimplex.index
      (NatTrans.naturality_apply (σ.map ⟨a⟩ ⟨b⟩) (SimplexCategory.const ⦋0⦌ d.unop 0).op v)
  obtain ⟨p, hp⟩ := (homEquiv' (SimplicialThickening.mk a) (SimplicialThickening.mk b)).surjective
    ((CoherentNerve.Chains a b).map (SimplexCategory.const ⦋0⦌ d.unop 0).op v)
  rw [← h1, ← hp]
  have h2 : HomSimplex.index ((σ.map ⟨a⟩ ⟨b⟩).app (op ⦋0⦌) (homEquiv' _ _ p)) =
      indexFunctor.map ((CoherentNerve.underlying σ).map p) := by
    rw [CoherentNerve.underlying_map]
    rfl
  refine h2.trans (CoherentNerve.map_underlying_eq_of_hom isConstantOnEdges_indexFunctor σ
    (p := CoherentNerve.edgePath a b hab) (q := p) ⟨⟨⟨?_⟩⟩⟩).symm
  intro k hk
  rcases hk with rfl | rfl
  · exact p.left
  · exact p.right

/-- A simplex in the fibre over `⟨m⟩` has identities as index maps. -/
theorem isOverPt_of_mem {d : SimplexCategoryᵒᵖ} {x : snglrTensorNerve.obj d}
    (h : snglrTensorNerve.proj.app d x ∈ (SSet.Subcomplex.ofSimplex (NFin.pt.{1} m)).obj d) :
    IsOverPt m x := by
  obtain ⟨f, hf⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 h
  obtain ⟨hobj, hmap⟩ := (OperadicNerve.nFin_map_pt_eq_iff f _).1 hf
  have hcard : ∀ a : ULift.{0} (Fin (d.unop.len + 1)), (x.obj ⟨a⟩).card = m := fun a =>
    congrArg ULift.down (hobj a.down)
  refine ⟨hcard, fun a b d' v i => ?_⟩
  have hab : a ≤ b := SimplicialThickening.Path.le (v.obj 0)
  refine (congrFun (index_app_eq_orderFunctor_map (σ := x) hab d' v) i).trans ?_
  exact (congrFun (hmap a.down b.down (homOfLE hab)) i).trans
    (OperadicNerve.finPtd_eqToHom_apply.{0} ((hcard a).trans (hcard b).symm) i)

/-- A simplex with identities as index maps is in the fibre. -/
theorem mem_of_isOverPt {d : SimplexCategoryᵒᵖ} {x : snglrTensorNerve.obj d}
    (h : IsOverPt m x) :
    snglrTensorNerve.proj.app d x ∈ (SSet.Subcomplex.ofSimplex (NFin.pt.{1} m)).obj d := by
  refine (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const d.unop ⦋0⦌ 0, ?_⟩
  refine (OperadicNerve.nFin_map_pt_eq_iff _ _).2
    ⟨fun i => congrArg FinPtd.of (h.card ⟨i⟩), fun i j g => ?_⟩
  have hab : (ULift.up i : ULift.{0} (Fin (d.unop.len + 1))) ≤ ULift.up j :=
    ULift.up_le.2 (leOfHom g)
  have h1 := index_app_eq_orderFunctor_map (σ := x) hab (op ⦋0⦌)
    (CoherentNerve.Chains.edge _ _ hab (op ⦋0⦌))
  refine Eq.trans ?_ (h1.symm.trans ?_)
  · rfl
  · funext k
    exact (h.index _ _ _ _ k).trans
      (OperadicNerve.finPtd_eqToHom_apply.{0} ((h.card ⟨i⟩).trans (h.card ⟨j⟩).symm) k).symm

/-! ### Conjugation by the retractions to members -/

/-- A family, or the one-member family of one of its members. -/
def cylObj (ε : Fin 2) (x : SnglrFam) (j : Fin x.card) : SnglrFam :=
  match ε with
  | 0 => x
  | 1 => single (x.mem j)

/-- The identity, or the inclusion of a member. -/
def cylIncl (ε : Fin 2) (x : SnglrFam) (j : Fin x.card) : cylObj ε x j ⟶ x :=
  match ε with
  | 0 => 𝟙 x
  | 1 => memberIncl x j

/-- The identity, or the morphism to a member. -/
def cylProj (ε : Fin 2) (x : SnglrFam) (j : Fin x.card) : x ⟶ cylObj ε x j :=
  match ε with
  | 0 => 𝟙 x
  | 1 => memberHom x j

theorem cylIncl_comp_cylProj (ε : Fin 2) (x : SnglrFam) (j : Fin x.card) :
    cylIncl ε x j ≫ cylProj ε x j = 𝟙 _ := by
  fin_cases ε
  · exact Category.id_comp _
  · exact memberIncl_comp_memberHom x j

theorem sComp_cylProj_absorb {y z : SnglrFam} {d : SimplexCategoryᵒᵖ}
    (w : (sHom y z).obj d) (ε ε' : Fin 2) (hε : ε ≤ ε') (jy : Fin y.card) (jz : Fin z.card)
    (hw : ∀ i, HomSimplex.index w i = some jz ↔ i = jy) :
    CoherentNerve.sComp (CoherentNerve.constSimplex (cylProj ε y jy ≫ cylIncl ε y jy) d)
        (CoherentNerve.sComp w (CoherentNerve.constSimplex (cylProj ε' z jz) d)) =
      CoherentNerve.sComp w (CoherentNerve.constSimplex (cylProj ε' z jz) d) := by
  fin_cases ε
  · change CoherentNerve.sComp (CoherentNerve.constSimplex (𝟙 y ≫ 𝟙 y) d) _ = _
    rw [Category.comp_id, CoherentNerve.constSimplex_id, CoherentNerve.sId_comp]
  · fin_cases ε'
    · exact absurd hε (by decide)
    · exact sComp_memberHom_absorb w jy jz hw

/-- The retract data of an index and a monotone map to `{0, 1}`: the family where the map is `0`,
the member where it is `1`. -/
def cylData (hσ : IsOverPt m σ) (i : Fin m) (t : J →o Fin 2) : CoherentNerve.RetractData σ where
  obj a := cylObj (t a) (σ.obj ⟨a⟩) (Fin.cast (hσ.card a).symm i)
  incl a := cylIncl (t a) (σ.obj ⟨a⟩) (Fin.cast (hσ.card a).symm i)
  proj a := cylProj (t a) (σ.obj ⟨a⟩) (Fin.cast (hσ.card a).symm i)
  incl_proj a := cylIncl_comp_cylProj _ _ _
  absorb a b d v := by
    refine sComp_cylProj_absorb _ (t a) (t b)
      (t.monotone (SimplicialThickening.Path.le ((v : ComposableArrows _ _).obj 0))) _ _
      fun j => ?_
    rw [hσ.index a b d v j, Option.some_inj]
    constructor
    · intro h
      exact Fin.ext (by simpa using congrArg Fin.val h)
    · rintro rfl
      rfl

theorem cylData_functor_zero (hσ : IsOverPt m σ) (i : Fin m) :
    (cylData hσ i (OrderHom.const J 0)).functor = σ :=
  CoherentNerve.RetractData.functor_eq_self _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- The simplicial functor of the members of index `i`. -/
def memberSimplex (hσ : IsOverPt m σ) (i : Fin m) :
    EnrichedFunctor SSet.{0} (SimplicialThickening J) SnglrFam :=
  (cylData hσ i (OrderHom.const J 1)).functor

theorem isOverPt_memberSimplex (hσ : IsOverPt m σ) (i : Fin m) :
    IsOverPt 1 (memberSimplex hσ i) := by
  refine ⟨fun _ => rfl, fun a b d v j => ?_⟩
  change HomSimplex.index (CoherentNerve.sComp
    (CoherentNerve.constSimplex (memberIncl (σ.obj ⟨a⟩) (Fin.cast (hσ.card a).symm i)) d)
    (CoherentNerve.sComp ((σ.map ⟨a⟩ ⟨b⟩).app d v) (CoherentNerve.constSimplex
      (memberHom (σ.obj ⟨b⟩) (Fin.cast (hσ.card b).symm i)) d))) j = _
  rw [constSimplex_memberIncl, constSimplex_memberHom]
  change (some (Fin.cast (hσ.card a).symm i)).bind (fun k =>
    (HomSimplex.index ((σ.map ⟨a⟩ ⟨b⟩).app d v) k).bind
      (memberIndex (σ.obj ⟨b⟩) (Fin.cast (hσ.card b).symm i))) = _
  rw [Option.bind_some, hσ.index a b d v, Option.bind_some]
  exact (if_pos (Fin.ext rfl)).trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))

/-- Two simplices over the identity agree when their members agree. -/
theorem sHom_ext_of_members {d : SimplexCategoryᵒᵖ} {M N : Fin m → SnglrInfty}
    (W W' : (sHom (ofFn M) (ofFn N)).obj d)
    (hW : ∀ i, HomSimplex.index W i = some i) (hW' : ∀ i, HomSimplex.index W' i = some i)
    (h : ∀ i, CoherentNerve.sComp (CoherentNerve.constSimplex (memberIncl (ofFn M) i) d)
        (CoherentNerve.sComp W (CoherentNerve.constSimplex (memberHom (ofFn N) i) d)) =
      CoherentNerve.sComp (CoherentNerve.constSimplex (memberIncl (ofFn M) i) d)
        (CoherentNerve.sComp W' (CoherentNerve.constSimplex (memberHom (ofFn N) i) d))) :
    W = W' := by
  refine sHom_ext_memberHom W W' fun j => ?_
  have a := sComp_memberHom_absorb W j j fun i => by
    rw [hW i]
    exact Option.some_inj
  have a' := sComp_memberHom_absorb W' j j fun i => by
    rw [hW' i]
    exact Option.some_inj
  rw [← a, ← a', ← CoherentNerve.sComp_constSimplex, CoherentNerve.sComp_assoc,
    CoherentNerve.sComp_assoc, h j]

/-- A family with one member is the one-member family of this member. -/
theorem eq_single_of_card_eq_one (x : SnglrFam) (h : x.card = 1) :
    x = single (x.mem (Fin.cast h.symm 0)) := by
  obtain ⟨k, M⟩ := x
  obtain rfl : k = 1 := h
  exact congrArg (Sigma.mk 1) (funext fun j => congrArg M (Subsingleton.elim _ _))

/-- A family is given by its members. -/
theorem eq_ofFn (x : SnglrFam) (h : x.card = m) :
    x = ofFn fun i => x.mem (Fin.cast h.symm i) := by
  subst h
  rfl

/-- The index map of the constant simplex at an identification of families. -/
theorem index_constSimplex_eqToHom {x y : SnglrFam} (h : x = y) (d : SimplexCategoryᵒᵖ)
    (i : Fin x.card) :
    HomSimplex.index (CoherentNerve.constSimplex (eqToHom h) d) i =
      some (Fin.cast (congrArg Sigma.fst h) i) := by
  subst h
  rw [constSimplex_eq]
  rfl

/-- A functor over `⟨1⟩` is given by a coherent diagram of one-member families. -/
theorem exists_diagram_single_of_isOverPt
    (τ : EnrichedFunctor SSet.{0} (SimplicialThickening J) SnglrFam) (hτ : IsOverPt 1 τ) :
    ∃ (M : J → SnglrInfty)
      (D : CoherentNerve.Diagram fun a => single (M a)),
      (∀ (a b : J) (d : SimplexCategoryᵒᵖ) (v : (CoherentNerve.Chains a b).obj d) (j : Fin 1),
        HomSimplex.index (D.app a b d v) j = some j) ∧ D.toFunctor = τ := by
  have hobj : ∀ a, single ((τ.obj ⟨a⟩).mem (Fin.cast (hτ.card a).symm 0)) = τ.obj ⟨a⟩ :=
    fun a => (eq_single_of_card_eq_one _ (hτ.card a)).symm
  let R : CoherentNerve.RetractData τ :=
    { obj := fun a => single ((τ.obj ⟨a⟩).mem (Fin.cast (hτ.card a).symm 0))
      incl := fun a => eqToHom (hobj a)
      proj := fun a => eqToHom (hobj a).symm
      incl_proj := fun a => by rw [eqToHom_trans, eqToHom_refl]
      absorb := fun a b d v => by
        rw [eqToHom_trans, eqToHom_refl, CoherentNerve.constSimplex_id,
          CoherentNerve.sId_comp] }
  refine ⟨fun a => (τ.obj ⟨a⟩).mem (Fin.cast (hτ.card a).symm 0), R.diagram,
    fun a b d v j => ?_,
    R.functor_eq_self hobj (fun _ => rfl) (fun _ => rfl)⟩
  change HomSimplex.index (compSimplex
    (show HomSimplex _ _ d from CoherentNerve.constSimplex (eqToHom (hobj a)) d)
    (compSimplex (show HomSimplex _ _ d from (τ.map ⟨a⟩ ⟨b⟩).app d v)
      (CoherentNerve.constSimplex (eqToHom (hobj b).symm) d))) j = _
  change (HomSimplex.index (CoherentNerve.constSimplex (eqToHom (hobj a)) d) j).bind (fun k =>
    (HomSimplex.index ((τ.map ⟨a⟩ ⟨b⟩).app d v) k).bind
      (HomSimplex.index (CoherentNerve.constSimplex (eqToHom (hobj b).symm) d))) = _
  refine (congrArg (fun o => Option.bind o _)
    (index_constSimplex_eqToHom (hobj a) d _)).trans ?_
  refine (congrArg (fun o => Option.bind o _) (hτ.index a b d v _)).trans ?_
  exact (index_constSimplex_eqToHom (hobj b).symm d _).trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))

/-- A functor over `⟨m⟩` is given by a coherent diagram of families of `m` members. -/
theorem exists_diagram_ofFn_of_isOverPt (hσ : IsOverPt m σ) :
    ∃ (M : Fin m → J → SnglrInfty)
      (E : CoherentNerve.Diagram fun a => ofFn fun i => M i a),
      (∀ (a b : J) (d : SimplexCategoryᵒᵖ) (v : (CoherentNerve.Chains a b).obj d) (i : Fin m),
        HomSimplex.index (E.app a b d v) i = some i) ∧ E.toFunctor = σ := by
  have hobj : ∀ a, (ofFn fun i => (σ.obj ⟨a⟩).mem (Fin.cast (hσ.card a).symm i)) = σ.obj ⟨a⟩ :=
    fun a => (eq_ofFn _ (hσ.card a)).symm
  let R : CoherentNerve.RetractData σ :=
    { obj := fun a => ofFn fun i => (σ.obj ⟨a⟩).mem (Fin.cast (hσ.card a).symm i)
      incl := fun a => eqToHom (hobj a)
      proj := fun a => eqToHom (hobj a).symm
      incl_proj := fun a => by rw [eqToHom_trans, eqToHom_refl]
      absorb := fun a b d v => by
        rw [eqToHom_trans, eqToHom_refl, CoherentNerve.constSimplex_id,
          CoherentNerve.sId_comp] }
  refine ⟨fun i a => (σ.obj ⟨a⟩).mem (Fin.cast (hσ.card a).symm i), R.diagram,
    fun a b d v i => ?_, R.functor_eq_self hobj (fun _ => rfl) (fun _ => rfl)⟩
  change (HomSimplex.index (CoherentNerve.constSimplex (eqToHom (hobj a)) d) i).bind (fun k =>
    (HomSimplex.index ((σ.map ⟨a⟩ ⟨b⟩).app d v) k).bind
      (HomSimplex.index (CoherentNerve.constSimplex (eqToHom (hobj b).symm) d))) = _
  refine (congrArg (fun o => Option.bind o _)
    (index_constSimplex_eqToHom (hobj a) d _)).trans ?_
  refine (congrArg (fun o => Option.bind o _) (hσ.index a b d v _)).trans ?_
  exact (index_constSimplex_eqToHom (hobj b).symm d _).trans (congrArg some (Fin.ext rfl))

/-- A functor over `⟨m⟩` is determined by its functors of members. -/
theorem eq_of_memberSimplex_eq
    {σ' : EnrichedFunctor SSet.{0} (SimplicialThickening J) SnglrFam}
    (hσ : IsOverPt m σ) (hσ' : IsOverPt m σ')
    (h : ∀ i, memberSimplex hσ i = memberSimplex hσ' i) : σ = σ' := by
  obtain ⟨M, E, hE, rfl⟩ := exists_diagram_ofFn_of_isOverPt hσ
  obtain ⟨M', E', hE', rfl⟩ := exists_diagram_ofFn_of_isOverPt hσ'
  obtain rfl : M = M' := by
    funext i a
    have h1 := congrArg (fun F : EnrichedFunctor SSet.{0} (SimplicialThickening J) SnglrFam =>
      F.obj ⟨a⟩) (h i)
    have h2 : single (M i a) = single (M' i a) := h1
    exact congrFun (eq_of_heq (Sigma.mk.inj h2).2) (0 : Fin 1)
  refine CoherentNerve.enrichedFunctor_ext_of_sigma fun a b d v => ?_
  have hEE : E.app a.as b.as d v = E'.app a.as b.as d v :=
    sHom_ext_of_members _ _ (hE _ _ _ _) (hE' _ _ _ _) fun i => by
      have h1 := congrArg (fun F : EnrichedFunctor SSet.{0} (SimplicialThickening J) SnglrFam =>
        (⟨F.obj a, F.obj b, (F.map a b).app d v⟩ : Σ X Y : SnglrFam, (sHom X Y).obj d)) (h i)
      exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h1).2)).2
  exact congrArg (fun w => (⟨_, _, w⟩ : Σ X Y : SnglrFam, (sHom X Y).obj d)) hEE

/-- Functors over `⟨1⟩` are the members of one over `⟨m⟩`. -/
theorem exists_memberSimplex_eq
    (τ : Fin m → EnrichedFunctor SSet.{0} (SimplicialThickening J) SnglrFam)
    (hτ : ∀ i, IsOverPt 1 (τ i)) :
    ∃ (σ : EnrichedFunctor SSet.{0} (SimplicialThickening J) SnglrFam)
      (hσ : IsOverPt m σ), ∀ i, memberSimplex hσ i = τ i := by
  choose M D hD hDτ using fun i => exists_diagram_single_of_isOverPt (τ i) (hτ i)
  choose W hW1 hW2 using fun (a b : J) (d : SimplexCategoryᵒᵖ)
      (v : (CoherentNerve.Chains a b).obj d) =>
    exists_sHom_of_members (fun i => M i a) (fun i => M i b)
      (fun i => (D i).app a b d v) (fun i j => hD i a b d v j)
  let E : CoherentNerve.Diagram fun a => ofFn fun i => M i a :=
    { app := W
      app_map := fun a b d d' θ s => by
        refine sHom_ext_of_members _ _ (hW1 a b d' _) (fun i => hW1 a b d s i) fun i => ?_
        rw [hW2, (D i).app_map, ← hW2 a b d s i, CoherentNerve.sComp_map,
          CoherentNerve.sComp_map, CoherentNerve.map_constSimplex,
          CoherentNerve.map_constSimplex]
      app_id := fun a d => by
        refine sHom_ext_of_members _ _ (hW1 a a d _) (fun i => rfl) fun i => ?_
        rw [hW2, (D i).app_id, CoherentNerve.sId_comp, CoherentNerve.sComp_constSimplex,
          memberIncl_comp_memberHom, CoherentNerve.constSimplex_id]
      app_comp := fun a c b d s t => by
        refine sHom_ext_of_members _ _ (hW1 a b d _) (fun i => ?_) fun i => ?_
        · change (HomSimplex.index (W a c d s) i).bind (HomSimplex.index (W c b d t)) = _
          rw [hW1 a c d s i, Option.bind_some, hW1 c b d t i]
        · have ab := sComp_memberHom_absorb (W c b d t) i i fun k => by
            rw [hW1 c b d t k]
            exact Option.some_inj
          rw [hW2, (D i).app_comp, ← hW2 a c d s i, ← hW2 c b d t i]
          conv_rhs => rw [CoherentNerve.sComp_assoc (W a c d s), ← ab,
            ← CoherentNerve.sComp_constSimplex]
          simp only [CoherentNerve.sComp_assoc] }
  refine ⟨E.toFunctor, ⟨fun _ => rfl, fun a b d v i => hW1 a b d v i⟩, fun i => ?_⟩
  rw [← hDτ i]
  refine EnrichedFunctor.ext _ (fun _ => rfl) (fun a b => ?_)
  refine (Category.comp_id _).trans ?_
  ext d v
  exact hW2 a.as b.as d v i

end Topology.SnglrFam
