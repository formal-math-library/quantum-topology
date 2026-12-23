/-
The flow category of a Khovanov functor is a Khovanov flow category.
-/
import Canon.Khovanov.BurnsideFunctor
import Canon.Lemmas.Links3.Khovanov.CubeCover
import Canon.Lemmas.StatementNotions.FlowCategory.Laws
import Canon.Lemmas.StatementNotions.KhovanovFlow.PermutohedronFaces
import Canon.Lemmas.StatementNotions.KhovanovFlow.Source

/-!
# The flow category of a Khovanov functor

The flow category of a diagram on the cube in the Burnside category, with the functor to the cube
flow category, is a cubical flow category.  If the diagram is a Khovanov functor of a link diagram,
then it is a Khovanov flow category of the link diagram.

## Main results

* `StatementNotions.isCubicalFlowCategory_toCube`: the flow category of a diagram is cubical.
* `StatementNotions.exists_isKhovanovFlowCategory_toCube`: the flow category of a Khovanov functor is
  a Khovanov flow category.
-/

universe u

open CategoryTheory Diagram KhovanovB Finset

namespace StatementNotions

open FlowCategory

section Cubical

variable {n : ℕ}
  (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube n)) Burnside.FiniteSet.{u})

/-- **The flow category of a diagram on the cube is a cubical flow category.** -/
theorem isCubicalFlowCategory_toCube : IsCubicalFlowCategory (toCube F) where
  finite := inferInstance
  compactSpace := inferInstance
  continuous_comp x y z := (eComp TopCat.{u} x y z).hom.continuous
  eq_id {x y} f h := (eq_id_or_weight_lt f).resolve_right fun h' =>
    h'.ne (congrArg (fun z : CubeFlowCategory n => z.vertex.weight) h).symm
  isCoveringMap x y := ((Published3.isFlowCover_toCube F).2 x y).1
  existsUnique_comp {x y} f w g h e := by
    obtain ⟨z, k, k', hz, rfl⟩ := exists_comp_eq_of_toCube f g h e
    refine ⟨⟨z, k, k'⟩, ⟨Sigma.ext hz HEq.rfl, rfl⟩, ?_⟩
    rintro ⟨z', l, l'⟩ ⟨hz', hl⟩
    refine comp_inj l l' k k' ?_ hl
    rw [hz]
    exact congrArg (fun z : CubeFlowCategory n => z.vertex.weight) hz'

end Cubical

section Khovanov

variable {D : PD} {o : D.Orientation} {J : Set ℤ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
    Burnside.FiniteSet.{0}}

/-- The objects of the flow category of a functor whose sets are the sets of the Khovanov generators
over the vertices are the Khovanov generators. -/
def generatorEquiv (e : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃
      {l : D.Circle s → Bool //
        (EnhancedState.mk s l).qDegree + (univ.filter fun c => D.sign o c = 1).card -
          2 * (univ.filter fun c => D.sign o c = -1).card ∈ J}) :
    FlowCategory F ≃ KhovanovGenerator D o J where
  toFun x := ⟨⟨x.vertex.vertex, (e _ x.element).1⟩, (e _ x.element).2⟩
  invFun x := .mk ⟨x.1.state⟩ ((e x.1.state).symm ⟨x.1.label, x.2⟩)
  left_inv x := Sigma.ext rfl (heq_of_eq ((e _).symm_apply_apply x.element))
  right_inv x := by
    ext1
    dsimp only
    rw [Equiv.apply_symm_apply]

/-- The permutohedron on one coordinate is a point. -/
theorem subsingleton_permutohedron {ι : Type*} (i : ι) : Subsingleton (permutohedron {i}) := by
  refine ⟨fun p q => Subtype.ext (funext fun j => ?_)⟩
  by_cases hj : j = i
  · have hp := p.2.2.1
    have hq := q.2.2.1
    rw [sum_singleton] at hp hq
    rw [hj, hp, hq]
  · rw [p.2.1 j (notMem_singleton.2 hj), q.2.1 j (notMem_singleton.2 hj)]

/-- **The flow category of a Khovanov functor is a Khovanov flow category.** -/
theorem exists_isKhovanovFlowCategory_toCube (hF : IsBurnsideFunctor D o J F) :
    ∃ e : FlowCategory F ≃ KhovanovGenerator D o J, IsKhovanovFlowCategory D o J (toCube F) e := by
  obtain ⟨e, hedge, hface⟩ := hF
  -- the number of sheets over an edge
  have card (x y : FlowCategory F) (c : D.Crossing) (hc : y.vertex.vertex c = false)
      (hx : x.vertex.vertex = Function.update y.vertex.vertex c true) (f : x.vertex ⟶ y.vertex) :
      Nat.card {t : (F.map f.toLoc).carrier //
        (F.map f.toLoc).source t = x.element ∧ (F.map f.toLoc).target t = y.element} =
          if differentialCoeff D (generatorEquiv e x).1 (generatorEquiv e y).1 = 0 then 0
          else 1 := by
    obtain ⟨⟨s'⟩, a⟩ := x
    obtain ⟨⟨s⟩, b⟩ := y
    obtain rfl : s' = Function.update s c true := hx
    exact hedge s c hc f.toLoc a b
  refine ⟨generatorEquiv e, { isCubicalFlowCategory_toCube F with
    vertex_eq := fun _ => rfl
    hom_edge := fun {x y c} hc hx => ?_
    isFlowInterval := ?_ }⟩
  · change y.vertex.vertex c = false at hc
    change x.vertex.vertex = Function.update y.vertex.vertex c true at hx
    have f : x.vertex ⟶ y.vertex := ⟨⟨fun i => by
      rw [hx]
      by_cases hi : i = c
      · rw [hi, Function.update_self]
        exact Bool.le_true _
      · rw [Function.update_of_ne hi]⟩⟩
    have hd : dropped x.vertex y.vertex = {c} := by
      ext i
      rw [dropped, mem_filter, hx, mem_singleton]
      by_cases hi : i = c
      · simp [hi, hc]
      · simp [hi]
    have hp : Subsingleton (permutohedron (dropped x.vertex y.vertex)) :=
      hd ▸ subsingleton_permutohedron c
    let q : permutohedron (dropped x.vertex y.vertex) :=
      ⟨_, KhovanovFlow.faceCenter_mem (empty_subset _)⟩
    have h := card x y c hc hx f
    have := (F.map f.toLoc).finite
    obtain ⟨⟨f⟩⟩ := f
    let E : (x ⟶ y) ≃ {t : (F.map (Quiver.Hom.toLoc ⟨⟨f⟩⟩)).carrier //
        (F.map _).source t = x.element ∧ (F.map _).target t = y.element} :=
      ⟨fun s => s.1.2, fun a => (⟨⟨⟨f⟩⟩, a⟩, q), fun _ => Prod.ext rfl (Subsingleton.elim _ _),
        fun _ => rfl⟩
    rw [E.subsingleton_congr, E.nonempty_congr, ← Finite.card_le_one_iff_subsingleton,
      ← Finite.card_pos_iff, h]
    split_ifs with h0 <;> simp [h0]
  · intro s a b hab ha hb w l l' x z z' y hx hz hz' hy f g f' g' h
    -- composites in one component have the same sheet
    have hs : (f ≫ g).1 = (f' ≫ g').1 :=
      (isPreconnected_connectedComponent (x := f ≫ g)).constant
        (f := (Prod.fst : (x.Sheet y) × permutohedron (dropped x.vertex y.vertex) → x.Sheet y))
        continuous_fst.continuousOn mem_connectedComponent (h ▸ mem_connectedComponent)
    -- a morphism over an edge
    have edge {x y : FlowCategory F} {c : D.Crossing} (hc : y.vertex.vertex c = false)
        (hx : x.vertex.vertex = Function.update y.vertex.vertex c true) (f : x ⟶ y) :
        differentialCoeff D (generatorEquiv e x).1 (generatorEquiv e y).1 ≠ 0 := fun h0 => by
      have h₁ := card x y c hc hx f.1.1
      have := (F.map f.1.1.toLoc).finite
      rw [if_pos h0, Nat.card_eq_zero] at h₁
      exact h₁.elim (fun h => h.false f.1.2) fun h => h.not_finite inferInstance
    obtain ⟨⟨r⟩, x⟩ := x
    obtain rfl : r = Function.update (Function.update s a true) b true := hx
    obtain ⟨⟨r⟩, z⟩ := z
    obtain rfl : r = Function.update s a true := congrArg EnhancedState.state hz
    obtain rfl : (e _ z).1 = l := eq_of_heq (EnhancedState.mk.inj hz).2
    obtain ⟨⟨r⟩, z'⟩ := z'
    obtain rfl : r = Function.update s b true := congrArg EnhancedState.state hz'
    obtain rfl : (e _ z').1 = l' := eq_of_heq (EnhancedState.mk.inj hz').2
    obtain ⟨⟨r⟩, y⟩ := y
    obtain rfl : r = s := congrArg EnhancedState.state hy
    obtain rfl : (e _ y).1 = w := eq_of_heq (EnhancedState.mk.inj hy).2
    have h₁ := edge ha rfl g
    have h₂ := edge hb rfl g'
    have h₃ := edge ((Function.update_of_ne hab.symm _ _).trans hb) rfl f
    have h₄ := edge ((Function.update_of_ne hab _ _).trans ha) (Function.update_comm hab _ _ _) f'
    refine ⟨hab, ⟨h₁, h₃⟩, ⟨h₂, h₄⟩, fun hL Z₁ Z₂ hZ => ?_⟩
    have h₁ := hface r a b hL f.1.1.toLoc g.1.1.toLoc f'.1.1.toLoc g'.1.1.toLoc
      ⟨(g.1.2.1, f.1.2.1), f.1.2.2.2.trans g.1.2.2.1.symm⟩
      ⟨(g'.1.2.1, f'.1.2.1), f'.1.2.2.2.trans g'.1.2.2.1.symm⟩
      (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hs).2)) Z₁ Z₂ hZ
    rw [f.1.2.2.2, f'.1.2.2.2] at h₁
    exact h₁

end Khovanov

end StatementNotions
