import Canon.Lemmas.SSet.SpacesNerve.EdgeValues
import Canon.Lemmas.SSet.SpacesNerve.KanPart
import Canon.Lemmas.SSet.HomSpaceEdgeHomotopy

/-!
# Edges at a vertex of the Kan part of the coherent nerve of simplicial sets

An endomap of a Kan complex is the value of an edge from its vertex to itself, and two edges
from a vertex to itself with contractible space of maps act alike on the components of its
value. So a final vertex has a connected value.

## Main results

* `NerveComponents.image_eq_of_trivialFibrations`.
* `NerveComponents.subsingleton_π₀_of_isHomTerminal`.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Limits Opposite SSet CoherentNerve

noncomputable section

namespace NerveComponents

/-- A vertex of the coherent nerve is the vertex of its object. -/
theorem eq_vertexOf (v : (SimplicialNerve SSet.{u}) _⦋0⦌) : v = vertexOf (v.obj ⟨⟨0⟩⟩) := by
  have : Subsingleton (ULift.{u} (Fin 1)) := ⟨fun a b => ULift.ext _ _ (Subsingleton.elim _ _)⟩
  refine enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ d w => ?_
  obtain rfl : i = ⟨0⟩ := Subsingleton.elim _ _
  obtain rfl : j = ⟨0⟩ := Subsingleton.elim _ _
  obtain rfl : w = Chains.id _ d := Chains.ext fun k => by
    rw [Chains.id_obj]
    ext z
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim ⟨0⟩ z ▸ (w.obj k).left⟩
  exact (congrArg (fun z => (⟨_, _, z⟩ : Σ A B : SSet.{u}, (sHom A B).obj d))
    (map_app_id v _ d)).trans (vertexOf_sigma _ _ _ (Chains.id _ d)).symm

/-- The value of a degenerate edge at the vertex of an object is the identity. -/
theorem edgeValue_degenerate (m : SSet.{u}) (θ : ⦋1⦌ ⟶ ⦋0⦌) :
    edgeValue ((SimplicialNerve SSet.{u}).map θ.op (vertexOf m)) = ⟨m, m, sId m _⟩ :=
  vertexOf_sigma m _ _ (Chains.push θ.toOrderHom.uliftMap
    (Chains.edge (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (ULift.up_le.2 (Fin.zero_le _)) (op ⦋0⦌)))

/-- The value of a vertex of the Kan part. -/
abbrev value (x : (SpacesNerve.KanPart.{u} : SSet.{u + 1}) _⦋0⦌) : SSet.{u} :=
  x.1.obj ⟨⟨0⟩⟩

/-- The vertex of a one-point mapping value evaluated under a transfer is the composite with
the endomap. -/
theorem sigma_apexApp_id {Y : SSet.{u}} (g : Y ⟶ Y) {A B : SSet.{u}} {ε ε' : Fin 2} (hε : ε = 0)
    (hε' : ε' = 1) (hle : ε ≤ ε') (hx : ε = 0 → (ApexTransfer.postcomp g).P A)
    (hy : ε' = 1 → B = Y) (w : (sHom A B).obj (op ⦋0⦌))
    (hw : (⟨A, B, w⟩ : Σ A B : SSet.{u}, (sHom A B).obj (op ⦋0⦌)) = ⟨Y, Y, sId Y _⟩) :
    (⟨_, _, (ApexTransfer.postcomp g).apexApp ε ε' hle hx hy w⟩ :
      Σ A B : SSet.{u}, (sHom A B).obj (op ⦋0⦌)) = ⟨Y, Y, constSimplex g _⟩ := by
  subst hε hε'
  obtain rfl : A = Y := congrArg Sigma.fst hw
  obtain rfl : B = A := congrArg (fun s : Σ A B : SSet.{u}, (sHom A B).obj (op ⦋0⦌) => s.2.1) hw
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at hw
  subst hw
  exact congrArg (fun z => (⟨_, _, z⟩ : Σ A B : SSet.{u}, (sHom A B).obj (op ⦋0⦌))) (sId_comp _)

/-- A map with a new apex only depends on the map and the marking. -/
theorem nerveMap_congr {L : SSet.{u + 1}} {Y : SSet.{u}} (T : ApexTransfer Y Y)
    {h₁ h₂ : L ⟶ SimplicialNerve SSet.{u}} {t₁ t₂ : L ⟶ Δ[1]}
    (H₁ : T.IsConstantAtOne h₁ t₁) (H₂ : T.IsConstantAtOne h₂ t₂) (hh : h₁ = h₂) (ht : t₁ = t₂) :
    T.nerveMap h₁ t₁ H₁ = T.nerveMap h₂ t₂ H₂ := by
  subst hh ht
  rfl

/-- A map with a new apex takes values in Kan complexes when the given map and the apex do. -/
theorem kanComplex_nerveMap {L : SSet.{u + 1}} {Y : SSet.{u}} (hY : KanComplex Y)
    (T : ApexTransfer Y Y) {h : L ⟶ SimplicialNerve SSet.{u}} {τ : L ⟶ Δ[1]}
    (H : T.IsConstantAtOne h τ)
    (hk : ∀ (d : SimplexCategoryᵒᵖ) (x : L.obj d) i, KanComplex ((h.app d x).obj ⟨i⟩))
    (d : SimplexCategoryᵒᵖ) (x : L.obj d) (i : ULift.{u} (Fin (d.unop.len + 1))) :
    KanComplex (((T.nerveMap h τ H).app d x).obj ⟨i⟩) := by
  change KanComplex (ApexTransfer.apexObj Y (thr.{u} τ x i) ((h.app d x).obj ⟨i⟩))
  generalize thr.{u} τ x i = ε
  match ε with
  | 0 => exact hk d x i
  | 1 => exact hY

/-- A map to the coherent nerve with values in Kan complexes, as a map to the Kan part. -/
def liftKan {L : SSet.{u + 1}} (φ : L ⟶ SimplicialNerve SSet.{u})
    (h : ∀ (d : SimplexCategoryᵒᵖ) (x : L.obj d) i, KanComplex ((φ.app d x).obj ⟨i⟩)) :
    L ⟶ (SpacesNerve.KanPart.{u} : SSet.{u + 1}) where
  app d := ↾fun x ↦ ⟨φ.app d x, fun v => h d x ⟨v.toOrderHom 0⟩⟩
  naturality d d' θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    exact ConcreteCategory.congr_hom (φ.naturality θ) x

variable (v : (SpacesNerve.KanPart.{u} : SSet.{u + 1}) _⦋0⦌)

/-- The map from the point at a vertex, in the coherent nerve of simplicial sets. -/
def vertexMap : (Δ[0] : SSet.{u + 1}) ⟶ SimplicialNerve SSet.{u} :=
  yonedaEquiv.symm v ≫ (SpacesNerve.KanPart.{u}).ι

/-- The map at a vertex takes the value of the vertex. -/
theorem vertexMap_app {d : SimplexCategoryᵒᵖ} (z : (Δ[0] : SSet.{u + 1}).obj d) :
    (vertexMap v).app d z = (SimplicialNerve SSet.{u}).map
      (SimplexCategory.const d.unop ⦋0⦌ 0).op (vertexOf (value v)) := by
  have e : (vertexMap v).app d z = (SimplicialNerve SSet.{u}).map
      (SimplexCategory.const d.unop ⦋0⦌ 0).op v.1 := by
    rw [vertexMap, yonedaEquiv_symm_zero]
    rfl
  exact e.trans (congrArg _ (eq_vertexOf _))

/-- The constant edge at a vertex. -/
abbrev constEdge : (Δ[1] : SSet.{u + 1}) ⟶ SimplicialNerve SSet.{u} :=
  stdSimplex.isTerminalObj₀.from Δ[1] ≫ vertexMap v

variable (g : value v ⟶ value v)

/-- The constant edge at a vertex is constant at its value. -/
theorem isConstantAtOne_constEdge :
    (ApexTransfer.postcomp g).IsConstantAtOne (constEdge v) (𝟙 _) :=
  ⟨fun _ _ => trivial, fun _ _ _ => vertexMap_app v _⟩

/-- The values of the constant edge are Kan complexes. -/
theorem kanComplex_constEdge {d : SimplexCategoryᵒᵖ} (x : (Δ[1] : SSet.{u + 1}).obj d)
    (i : ULift.{u} (Fin (d.unop.len + 1))) : KanComplex (((constEdge v).app d x).obj ⟨i⟩) := by
  have h : (constEdge v).app d x = (SimplicialNerve SSet.{u}).map
      (SimplexCategory.const d.unop ⦋0⦌ 0).op (vertexOf (value v)) := vertexMap_app v _
  exact (congrArg (fun σ : (SimplicialNerve SSet.{u}).obj d => σ.obj ⟨i⟩) h).symm ▸
    SpacesNerve.kanComplex_obj v ⟨0⟩

/-- The edge at a vertex given by an endomap of its value. -/
def twistEdge : (Δ[1] : SSet.{u + 1}) ⟶ (SpacesNerve.KanPart.{u} : SSet.{u + 1}) :=
  liftKan ((ApexTransfer.postcomp g).nerveMap _ _ (isConstantAtOne_constEdge v g))
    (kanComplex_nerveMap (SpacesNerve.kanComplex_obj v ⟨0⟩) _ _
      fun _ x i => kanComplex_constEdge v x i)

/-- The value of the edge given by an endomap is the endomap. -/
theorem edgeValue_twistEdge :
    edgeValue ((twistEdge v g ≫ (SpacesNerve.KanPart.{u}).ι).app _
      (SSet.yonedaEquiv (𝟙 Δ[1]))) = ⟨value v, value v, constSimplex g _⟩ := by
  let E₀₁ : (Δ[1] : SSet.{u + 1}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 Δ[1])
  change edgeValue (((ApexTransfer.postcomp g).nerveMap _ _
    (isConstantAtOne_constEdge v g)).app _ E₀₁) = _
  have hc0 : (constEdge v).app _ E₀₁ = (SimplicialNerve SSet.{u}).map
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (vertexOf (value v)) := vertexMap_app v _
  refine ((ApexTransfer.postcomp g).functor_sigma ((isConstantAtOne_constEdge v g).isApexed E₀₁)
    ⟨0⟩ ⟨1⟩ (Fin.zero_le _) _).trans ?_
  refine sigma_apexApp_id g rfl rfl _ _ _ _ ?_
  change edgeValue ((constEdge v).app _ E₀₁) = _
  rw [hc0]
  exact edgeValue_degenerate _ _

/-- The edge given by an endomap, as an edge from the vertex to itself. -/
theorem exists_edge_value : ∃ E : Edge v v,
    edgeValue E.edge.1 = ⟨value v, value v, constSimplex g _⟩ := by
  have hend : ∀ i : Fin 2, (twistEdge v g).app _ (stdSimplex.obj₀Equiv.symm i) = v := by
    intro i
    refine Subtype.ext (Eq.trans ?_ (eq_vertexOf v.1).symm)
    have h0 : (constEdge v).app _ (stdSimplex.obj₀Equiv.symm i) = vertexOf (value v) := by
      refine (vertexMap_app v _).trans ?_
      rw [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from
        Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _), Functor.map_id_apply]
    fin_cases i
    · exact ((ApexTransfer.postcomp g).nerveMap_app_of_zero (isConstantAtOne_constEdge v g) _
        fun a => rfl).trans h0
    · refine ((ApexTransfer.postcomp g).nerveMap_app_of_one (isConstantAtOne_constEdge v g) _
        fun a => rfl).trans ?_
      rw [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from
        Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _), Functor.map_id_apply]
  let E₀₁ : (Δ[1] : SSet.{u + 1}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 Δ[1])
  refine ⟨Edge.mk ((twistEdge v g).app _ E₀₁) ?_ ?_, edgeValue_twistEdge v g⟩
  · refine (NatTrans.naturality_apply (twistEdge v g) (SimplexCategory.δ 1).op E₀₁).symm.trans ?_
    refine Eq.trans ?_ (hend 0)
    exact congrArg ((twistEdge v g).app _) (stdSimplex.obj₀Equiv.injective rfl)
  · refine (NatTrans.naturality_apply (twistEdge v g) (SimplexCategory.δ 0).op E₀₁).symm.trans ?_
    refine Eq.trans ?_ (hend 1)
    exact congrArg ((twistEdge v g).app _) (stdSimplex.obj₀Equiv.injective rfl)

/-- Two edges from a vertex to itself with a contractible space of maps act alike on the
components of its value, under a map to the coherent nerve of simplicial sets. -/
theorem image_eq_of_trivialFibrations {X : SSet.{u + 1}} {c : X _⦋0⦌}
    (hc : trivialFibrations (toUnit (homSpace X c c))) (φ : X ⟶ SimplicialNerve SSet.{u})
    {Y : SSet.{u}} (hY : φ.app _ c = vertexOf Y) (E : Edge c c) (g : Y ⟶ Y)
    (hE : edgeValue (φ.app _ E.edge) = ⟨Y, Y, constSimplex g _⟩) (y : Y _⦋0⦌) :
    image (constSimplex g (op ⦋0⦌)) y = π₀.mk y := by
  obtain ⟨Dg, ⟨cA⟩, ⟨cB⟩⟩ :=
    exists_compStruct_of_trivialFibrations_toUnit_homSpace hc (Edge.id c) E
  obtain ⟨dY, hdY⟩ : ∃ w : (sHom Y Y).obj (op ⦋0⦌),
      edgeValue (φ.app _ Dg.edge) = ⟨Y, Y, w⟩ := by
    have key : ∀ s : (Σ A B : SSet.{u}, (sHom A B).obj (op ⦋0⦌)), s.1 = Y → s.2.1 = Y →
        ∃ w, s = ⟨Y, Y, w⟩ := by
      rintro ⟨A, B, w⟩ (h : A = Y) (h' : B = Y)
      subst h h'
      exact ⟨w, rfl⟩
    have h0 : ((SimplicialNerve SSet.{u}).map (SimplexCategory.δ 1).op
        (φ.app _ Dg.edge)).obj ⟨⟨0⟩⟩ = (φ.app _ c).obj ⟨⟨0⟩⟩ := congrArg (fun v => v.obj ⟨⟨0⟩⟩)
      ((NatTrans.naturality_apply φ (SimplexCategory.δ 1).op Dg.edge).symm.trans
        (congrArg (φ.app _) Dg.src_eq))
    have h1 : ((SimplicialNerve SSet.{u}).map (SimplexCategory.δ 0).op
        (φ.app _ Dg.edge)).obj ⟨⟨0⟩⟩ = (φ.app _ c).obj ⟨⟨0⟩⟩ := congrArg (fun v => v.obj ⟨⟨0⟩⟩)
      ((NatTrans.naturality_apply φ (SimplexCategory.δ 0).op Dg.edge).symm.trans
        (congrArg (φ.app _) Dg.tgt_eq))
    rw [hY] at h0 h1
    exact key _ h0 h1
  have hid : edgeValue (φ.app _ (Edge.id c).edge) = ⟨Y, Y, sId Y _⟩ := by
    rw [Edge.id_edge]
    refine (congrArg edgeValue (NatTrans.naturality_apply φ (SimplexCategory.σ 0).op c)).trans ?_
    rw [hY]
    exact edgeValue_degenerate _ _
  have tri : ∀ {e₁ e₂ e₃ : Edge c c} (s : Edge.CompStruct e₁ e₂ e₃)
      {a b d : (sHom Y Y).obj (op ⦋0⦌)}, edgeValue (φ.app _ e₁.edge) = ⟨Y, Y, a⟩ →
      edgeValue (φ.app _ e₂.edge) = ⟨Y, Y, b⟩ → edgeValue (φ.app _ e₃.edge) = ⟨Y, Y, d⟩ →
      image d y = image (sComp a b) y := by
    intro e₁ e₂ e₃ s a b d ha hb hd
    refine image_eq_of_triangle (φ.app _ s.simplex) ?_ ?_ ?_ y
    · rw [← ha, ← s.d₂]
      exact (congrArg edgeValue (NatTrans.naturality_apply φ _ _)).symm
    · rw [← hb, ← s.d₀]
      exact (congrArg edgeValue (NatTrans.naturality_apply φ _ _)).symm
    · rw [← hd, ← s.d₁]
      exact (congrArg edgeValue (NatTrans.naturality_apply φ _ _)).symm
  have hA := tri cA hid hE hdY
  have hB := tri cB hid hid hdY
  rw [sId_comp] at hA hB
  refine (hA.symm.trans hB).trans ?_
  change comp Y (Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y) = _
  rw [comp_map, comp_vertex]

/-- The value of a final vertex has at most one component. -/
theorem subsingleton_π₀_of_isHomTerminal
    (hv : IsHomTerminal (SpacesNerve.KanPart.{u} : SSet.{u + 1}) v) :
    Subsingleton (π₀ (value v)) := by
  refine ⟨fun q q' => ?_⟩
  obtain ⟨y, rfl⟩ := π₀.mk_surjective q
  obtain ⟨y', rfl⟩ := π₀.mk_surjective q'
  obtain ⟨E, hE⟩ := exists_edge_value v (SSet.const y')
  have h := image_eq_of_trivialFibrations (hv v) (SpacesNerve.KanPart.{u}).ι
    (eq_vertexOf v.1) E (SSet.const y') hE y
  refine h.symm.trans ?_
  change comp _ ((value v).map _ y') = _
  rw [comp_map, comp_vertex]

end NerveComponents

end
