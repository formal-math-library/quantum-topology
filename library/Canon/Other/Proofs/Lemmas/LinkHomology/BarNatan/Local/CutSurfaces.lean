import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.CircleChainMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FilledTargetReaching
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ClosedPoints
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Refinement

/-!
# Surfaces of linked points in cut diagrams

In diagrams cut along one arc diagram, linking each point to its image spans the filled renaming of
the circles in the pieces. Linking across an edge of the cube, taken either way and away from the
circles that are split off after it, spans the filled saddle with a disc on each of these circles.

## Main results

* `Canon.BarNatan.Cut.pointSurface_eq_relabel_fill`;
* `Canon.BarNatan.Cut.spanned_components_step_discs`,
  `Canon.BarNatan.Cut.spanned_components_fillStep_flip`;
* `Canon.BarNatan.Cut.spanned_components_saddle_discs`.
-/

noncomputable section

namespace Canon.BarNatan.Cobordism

open Sum

variable {n : ℕ} {S S' T : Smoothing n}

/-- Renaming circles before a cobordism renames the circles of its source. -/
theorem relabel_comp_components (ε : S.Circle ≃ S'.Circle) (hm : S'.matching = S.matching)
    (g : Cobordism S' T) :
    ((relabel ε hm).comp g).components =
      g.components.map (ComponentData.map (atomMap (S := S) (T := T) ε.symm id id)) := by
  have hid : (relabel ε hm).components = (idComponents S').map
      (ComponentData.map (atomMap (S := S) (T := S') ε.symm id id)) := by
    rw [relabel_components, idComponents_map ε hm, Multiset.map_map]
    refine Multiset.map_congr rfl fun p _ => ?_
    rw [Function.comp_apply, ComponentData.map_map]
    congr 1
    funext a
    rcases a with c | c | i <;> simp [atomMap]
  have hg : g.components =
      g.components.map (ComponentData.map (atomMap (S := S') (T := T) id id id)) := by
    conv_lhs => rw [← Multiset.map_id' g.components]
    refine Multiset.map_congr rfl fun p _ => ComponentData.ext ?_ rfl rfl
    simp [atomMap]
  rw [comp_components, hid]
  conv_lhs => rw [hg]
  rw [compComponents_map ε.symm.injective Function.injective_id Function.injective_id
    Function.injective_id, compComponents_id_left]

end Canon.BarNatan.Cobordism

namespace Canon.BarNatan.Cut

open BarNatan BarNatan.Smoothing UnorientedVirtualTangleDiagram ArcCode Sum
open scoped Classical

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0} {T T' : ∀ i, VirtualTangleDiagram (k i)}
  {D D' : LinkDiagram} (c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D))
  (c' : Cut A T' (VirtualTangleDiagram.ofLinkDiagram D'))
  (hT : ∀ i, (T i).IsPlanar) (hT' : ∀ i, (T' i).IsPlanar)
  (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)

/-- A point of the pieces of one cut as a point of those of another, along maps of their points. -/
def mapSpot (π : ∀ i, (c'.pieces i).Spot → (c.pieces i).Spot) :
    (A.FillSpot fun i => (c'.pieces i).Spot) → A.FillSpot fun i => (c.pieces i).Spot :=
  Sum.map (Sum.map (fun p => ⟨p.1, π p.1 p.2⟩) id) id

/-- A point keeps its circle from one cut to the other when its image in the pieces does. -/
def FollowsPoints (B : ∀ i, Finset (Fin (T i).numCrossings))
    (π : ∀ i, (c'.pieces i).Spot → (c.pieces i).Spot)
    (φ : LinkHomology.MarkedPoint D.toUnorientedDiagram →
      LinkHomology.MarkedPoint D'.toUnorientedDiagram) : Prop :=
  ∀ p, fillCircle c.pieces hT A B (c.mapSpot c' π (c'.closedPoint (φ p))) =
    fillCircle c.pieces hT A B (c.closedPoint p)

/-- Every point follows itself. -/
theorem followsPoints_id (B : ∀ i, Finset (Fin (T i).numCrossings)) :
    c.FollowsPoints c hT B (fun _ => id) id := fun p => by
  rcases h : c.closedPoint p with (x | x) | x <;> simp [mapSpot, h]

/-- The circles of the filling read the circle through a marked point. -/
theorem circleEquiv_markedPoint (B : ∀ i, Finset (Fin (T i).numCrossings))
    (p : LinkHomology.MarkedPoint D.toUnorientedDiagram) :
    c.circleEquiv hT hD B (fillCircle c.pieces hT A B (c.closedPoint p)) =
      closedCircleOf hD (c.state B) p :=
  c.circleEquiv_fillCircle hT hD B p

/-- The circle through a slot of a piece that lies on a circle inside the piece. -/
theorem closedCircleOf_crossing_slot
    (B : ∀ i, Finset (Fin (T i).numCrossings)) (i : Fin d) (z : Fin (T i).numCrossings) (q : Fin 4)
    {K : (stateSmoothing (hT i) (B i)).Circle}
    (hK : stateComponent (hT i) (B i) (inl (inl (z, q))) = Smoothing.circleComponent K) :
    closedCircleOf hD (c.state B) (inl (c.crossing ⟨i, z⟩, q)) =
      c.circleEquiv hT hD B (inl ⟨i, K⟩) := by
  refine (c.circleEquiv_markedPoint hT hD B (inl (c.crossing ⟨i, z⟩, q))).symm.trans
    (congrArg _ ?_)
  show Smoothing.Component.toCircle (A.pieceComponent c.pieces hT B
    (c.spot (inl (inl (c.crossing ⟨i, z⟩, q))))) = _
  rw [c.spot_crossing]
  show Smoothing.Component.toCircle (A.holeComponent (ArcCode.stateFamily c.pieces hT B) i
    (stateComponent (hT i) (B i) (inl (inl (z, q))))) = _
  rw [hK]
  rfl

variable {B : ∀ i, Finset (Fin (T i).numCrossings)} {B' : ∀ i, Finset (Fin (T' i).numCrossings)}
  (θ : ∀ i, (stateFamily c.pieces hT B i).Circle ≃ (stateFamily c'.pieces hT' B' i).Circle)
  (hm : ∀ i, (stateFamily c'.pieces hT' B' i).matching = (stateFamily c.pieces hT B i).matching)

/-- The circles of a state of one cut diagram as those of a state of the other, by renamings in
the pieces. -/
def renameCircle :
    (stateSmoothing hD (c.state B)).Circle ≃ (stateSmoothing hD' (c'.state B')).Circle :=
  (c.circleEquiv hT hD B).symm.trans ((A.circleEquiv θ hm).trans (c'.circleEquiv hT' hD' B'))

variable {π : ∀ i, (c'.pieces i).Spot → (c.pieces i).Spot}
  (hπ : ∀ i q, Component.map (θ i) (hm i) (stateComponent (hT i) (B i) (π i q)) =
    stateComponent (hT' i) (B' i) q)
  {φ : LinkHomology.MarkedPoint D.toUnorientedDiagram →
    LinkHomology.MarkedPoint D'.toUnorientedDiagram}
  (hφ : c.FollowsPoints c' hT B π φ)

include hπ hφ in
/-- The renaming carries the circle through a point to that through its image. -/
theorem renameCircle_closedCircleOf (p : LinkHomology.MarkedPoint D.toUnorientedDiagram) :
    c.renameCircle c' hT hT' hD hD' θ hm (closedCircleOf hD (c.state B) p) =
      closedCircleOf hD' (c'.state B') (φ p) := by
  rw [← c.circleEquiv_markedPoint hT hD B p, ← c'.circleEquiv_markedPoint hT' hD' B' (φ p),
    renameCircle,
    Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
  congr 1
  rw [← hφ p, fillCircle, fillCircle,
    ← Component.toCircle_map _ (A.fillSmoothing_matching_eq hm)]
  congr 1
  exact A.fillComponent_relabel θ hm _ _ π hπ (c'.closedPoint (φ p))

include hπ hφ in
/-- Linking each point with its image spans the filled renaming. -/
theorem pointSurface_eq_relabel_fill (R : Type*) [CommRing R] :
    LinkHomology.pointSurface R hD hD' (c.state B) (c'.state B') (fun p q => q = φ p) =
      UndottedCob.ofCobordism
        (Cobordism.relabel (c.renameCircle c' hT hT' hD hD' θ hm)
            (Cobordism.matching_eq_of_isEmpty _ _))
        (UndottedCob.isUndotted_relabel _ _) :=
  LinkHomology.pointSurface_eq_relabel R hD hD' φ _ _
    (c.renameCircle_closedCircleOf c' hT hT' hD hD' θ hm hπ hφ)

section Inject

variable (g : ∀ i, (stateFamily c.pieces hT B i).Circle → (stateFamily c'.pieces hT' B' i).Circle)
  (hmg : ∀ i, (stateFamily c'.pieces hT' B' i).matching = (stateFamily c.pieces hT B i).matching)

/-- The circles of a state of one cut diagram as circles of a state of the other, by injections in
the pieces. -/
def injectCircle :
    (stateSmoothing hD (c.state B)).Circle → (stateSmoothing hD' (c'.state B')).Circle :=
  c'.circleEquiv hT' hD' B' ∘ A.circleMap g hmg ∘ (c.circleEquiv hT hD B).symm

theorem injectCircle_injective (hg : ∀ i, Function.Injective (g i)) :
    Function.Injective (c.injectCircle c' hT hT' hD hD' g hmg) :=
  (Equiv.injective _).comp ((A.circleMap_injective hg).comp (Equiv.injective _))

include hφ in
/-- Off the circles that are not reached, the injection carries the circle through a point to that
through its image. -/
theorem injectCircle_closedCircleOf
    (hoff : ∀ i w, (∃ κ, Component.rename (g i) (hmg i) κ = stateComponent (hT' i) (B' i) w) →
      Component.rename (g i) (hmg i) (stateComponent (hT i) (B i) (π i w)) =
        stateComponent (hT' i) (B' i) w)
    (p : LinkHomology.MarkedPoint D.toUnorientedDiagram)
    (hp : closedCircleOf hD' (c'.state B') (φ p) ∈
      Set.range (c.injectCircle c' hT hT' hD hD' g hmg)) :
    c.injectCircle c' hT hT' hD hD' g hmg (closedCircleOf hD (c.state B) p) =
      closedCircleOf hD' (c'.state B') (φ p) := by
  obtain ⟨X, hX⟩ := hp
  rw [← c'.circleEquiv_markedPoint hT' hD' B' (φ p)] at hX
  have hX' : A.circleMap g hmg ((c.circleEquiv hT hD B).symm X) =
      fillCircle c'.pieces hT' A B' (c'.closedPoint (φ p)) := (Equiv.injective _) hX
  rw [injectCircle, Function.comp_apply, Function.comp_apply,
    ← c.circleEquiv_markedPoint hT hD B p, ← c'.circleEquiv_markedPoint hT' hD' B' (φ p),
    Equiv.symm_apply_apply, ← hφ p]
  congr 1
  generalize c'.closedPoint (φ p) = s at hX' ⊢
  rw [fillCircle, ← Component.toCircle_rename (A.circleMap g hmg) (A.fillSmoothing_matching_eq hmg)]
  congr 1
  rcases s with (⟨i, w⟩ | a) | o
  · refine (A.rename_holeComponent g hmg i _).trans
      (congrArg (A.holeComponent _ i) (hoff i w ?_))
    change _ = Component.toCircle
      (A.holeComponent (stateFamily c'.pieces hT' B') i (stateComponent (hT' i) (B' i) w)) at hX'
    revert hX'
    generalize stateComponent (hT' i) (B' i) w = κ
    intro hX'
    induction κ using Quot.ind with
    | mk x =>
      rcases x with x | o
      · change _ = inl (⟨i, x⟩ : Σ j, (stateFamily c'.pieces hT' B' j).Circle) at hX'
        revert hX'
        generalize (c.circleEquiv hT hD B).symm X = z
        intro hX'
        rcases z with ⟨j, y⟩ | L
        · obtain ⟨rfl, e⟩ := Sigma.mk.inj (inl_injective hX')
          exact ⟨circleComponent y, congrArg circleComponent (eq_of_heq e)⟩
        · exact absurd hX' inr_ne_inl
      · exact ⟨endComponent o, rfl⟩
  · exact A.rename_pointComponent g hmg a
  · rfl

/-- The discs on the circles of the pieces that are not reached lie on the circles of the diagram
that are not reached. -/
theorem bind_discs_injectCircle {S₀ : ∀ i, Smoothing (k i)} {U : Smoothing 0}
    (ε : (A.fillSmoothing S₀).Circle → U.Circle) :
    ((Finset.univ : Finset (Fin d)).val.bind fun i => (({X | X ∉ Set.range (g i)} :
        Finset (stateFamily c'.pieces hT' B' i).Circle).val.map fun X =>
          (⟨{X}, 1, 0⟩ : ComponentData _)).map
            (ComponentData.map (A.targetCircle (S := S₀) i))).map
        (ComponentData.map (atomMap (S := U) (T := stateSmoothing hD' (c'.state B')) ε
          (c'.circleEquiv hT' hD' B') id)) =
      ({X | X ∉ Set.range (c.injectCircle c' hT hT' hD hD' g hmg)} :
          Finset (stateSmoothing hD' (c'.state B')).Circle).val.map
        fun X => ⟨{inr (inl X)}, 1, 0⟩ := by
  simp only [Multiset.map_bind, Multiset.map_map]
  have hfin : ({X | X ∉ Set.range (c.injectCircle c' hT hT' hD hD' g hmg)} :
      Finset (stateSmoothing hD' (c'.state B')).Circle) =
      ((Finset.univ.sigma fun i => ({X | X ∉ Set.range (g i)} :
        Finset (stateFamily c'.pieces hT' B' i).Circle)).map Function.Embedding.inl).map
          (c'.circleEquiv hT' hD' B').toEmbedding := by
    ext X
    obtain ⟨X, rfl⟩ := (c'.circleEquiv hT' hD' B').surjective X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      Equiv.symm_apply_apply, injectCircle, Set.range_comp, Equiv.range_eq_univ,
      Set.image_univ, (c'.circleEquiv hT' hD' B').injective.mem_set_image]
    rcases X with ⟨i, x⟩ | L | o
    · simp [ArcCode.circleMap, Sigma.map, Set.mem_range]
    · simp [ArcCode.circleMap, Set.mem_range, (A.holeLoopEquiv hmg).surjective L]
    · simp [ArcCode.circleMap, Set.mem_range]
  rw [hfin, Finset.map_val, Finset.map_val, Multiset.map_map, Multiset.map_map]
  unfold Finset.sigma Multiset.sigma
  rw [Multiset.map_bind]
  refine Multiset.bind_congr fun i _ => ?_
  rw [Multiset.map_map]
  refine Multiset.map_congr rfl fun x _ => ComponentData.ext ?_ rfl rfl
  simp [ArcCode.targetCircle, atomMap]

/-- Filling renamed products beside discs gives the renamed product beside discs on the circles
that are not reached. -/
theorem fillCobordism_components_inject (hg : ∀ i, Function.Injective (g i))
    (f : ∀ i, Cobordism (stateFamily c.pieces hT B i) (stateFamily c'.pieces hT' B' i))
    (hf : ∀ i, (f i).components = (Cobordism.idComponents (stateFamily c.pieces hT B i)).map
        (ComponentData.map (atomMap (S := stateFamily c.pieces hT B i)
          (T := stateFamily c'.pieces hT' B' i) id (g i) id)) +
      ({X | X ∉ Set.range (g i)} : Finset (stateFamily c'.pieces hT' B' i).Circle).val.map
        fun X => ⟨{inr (inl X)}, 1, 0⟩) :
    (A.fillCobordism f).components.map (ComponentData.map
        (atomMap (S := stateSmoothing hD (c.state B)) (T := stateSmoothing hD' (c'.state B'))
          (c.circleEquiv hT hD B) (c'.circleEquiv hT' hD' B') id)) =
      (Cobordism.idComponents (stateSmoothing hD (c.state B))).map (ComponentData.map
          (atomMap (S := stateSmoothing hD (c.state B)) (T := stateSmoothing hD' (c'.state B'))
            id (c.injectCircle c' hT hT' hD hD' g hmg) id)) +
        ({X | X ∉ Set.range (c.injectCircle c' hT hT' hD hD' g hmg)} :
          Finset (stateSmoothing hD' (c'.state B')).Circle).val.map
            fun X => ⟨{inr (inl X)}, 1, 0⟩ := by
  rw [A.fillCobordism_components_circleMap (fun i => Cobordism.id _) f g hmg hg
    (fun i => ({X | X ∉ Set.range (g i)} :
      Finset (stateFamily c'.pieces hT' B' i).Circle).val.map fun X => ⟨{X}, 1, 0⟩)
    (fun i p hp x hx => ?_) (fun i => ?_), ArcCode.fillCobordism_id, Multiset.map_add,
    c.bind_discs_injectCircle c' hT hT' hD hD' g hmg]
  · congr 1
    rw [Cobordism.idComponents_map (c.circleEquiv hT hD B) (c.matching_eq hT hD B),
      Cobordism.id_components, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun p _ => ?_
    simp only [Function.comp_apply, ComponentData.map_map]
    congr 1
    funext a
    rcases a with x | x | x <;> simp [injectCircle, atomMap]
  · obtain ⟨X, hX, rfl⟩ := Multiset.mem_map.1 hp
    obtain rfl := Finset.mem_singleton.1 hx
    exact (Finset.mem_filter.1 hX).2
  · rw [hf i, Multiset.map_map]
    rfl

/-- Renamings onto all circles outside one hole with one circle miss that circle only. -/
theorem mem_range_injectCircle_iff {i₀ : Fin d}
    [Subsingleton (stateSmoothing (hT' i₀) (B' i₀)).Circle]
    (hrange : ∀ i X, X ∈ Set.range (g i) ↔ i ≠ i₀) (K : (stateSmoothing (hT' i₀) (B' i₀)).Circle)
    (X : (stateSmoothing hD' (c'.state B')).Circle) :
    X ∈ Set.range (c.injectCircle c' hT hT' hD hD' g hmg) ↔
      X ≠ c'.circleEquiv hT' hD' B' (inl ⟨i₀, K⟩) := by
  obtain ⟨Z, rfl⟩ := (c'.circleEquiv hT' hD' B').surjective X
  rw [(Equiv.injective _).ne_iff]
  suffices Z ∈ Set.range (A.circleMap g hmg) ↔ Z ≠ inl ⟨i₀, K⟩ from
    Iff.trans ⟨fun ⟨W, hW⟩ => ⟨_, (Equiv.injective _) hW⟩, fun ⟨W, hW⟩ =>
      ⟨c.circleEquiv hT hD B W, (congrArg (c'.circleEquiv hT' hD' B' ∘ A.circleMap g hmg)
        (Equiv.symm_apply_apply _ _)).trans (congrArg (c'.circleEquiv hT' hD' B') hW)⟩⟩ this
  rcases Z with ⟨i, z⟩ | L | o
  · rcases eq_or_ne i i₀ with rfl | h
    · obtain rfl : z = K := Subsingleton.elim _ _
      simp only [ne_eq, not_true_eq_false, iff_false]
      rintro ⟨⟨j, z'⟩ | Lz, hz⟩
      · obtain ⟨rfl, e'⟩ := Sigma.mk.inj (inl_injective hz)
        exact (hrange _ _).1 ⟨z', eq_of_heq e'⟩ rfl
      · exact inr_ne_inl hz
    · obtain ⟨z', hz'⟩ := (hrange i z).2 h
      exact iff_of_true ⟨inl ⟨i, z'⟩, congrArg (fun u => inl (Sigma.mk i u)) hz'⟩
        fun e => h (congrArg Sigma.fst (inl_injective e))
  · exact iff_of_true ⟨inr (inl ((A.holeLoopEquiv hmg).symm L)),
      congrArg (inr ∘ inl) ((A.holeLoopEquiv hmg).apply_symm_apply L)⟩ inr_ne_inl
  · exact iff_of_true ⟨inr (inr o), rfl⟩ inr_ne_inl

end Inject

section FillStep

variable {Bₛ B₂ : ∀ i, Finset (Fin (T' i).numCrossings)}

/-- Linking each point with itself across an edge spans the filled step of the pieces. -/
theorem spanned_components_fillStep (h : ∀ i, Bₛ i = B₂ i ∨ Bₛ i ⋖ B₂ i)
    (hJ : A.joinedState c'.pieces Bₛ ⋖ A.joinedState c'.pieces B₂) :
    (Cobordism.spanned (fun C X => ∃ p q, p = q ∧ closedCircleOf hD' (c'.state Bₛ) p = C ∧
        closedCircleOf hD' (c'.state B₂) q = X) fun _ => 0).components =
      (A.fillCobordism fun i => stepCobordism (hT' i) (h i)).components.map (ComponentData.map
        (atomMap (S := stateSmoothing hD' (c'.state Bₛ)) (T := stateSmoothing hD' (c'.state B₂))
          (c'.circleEquiv hT' hD' Bₛ) (c'.circleEquiv hT' hD' B₂) id)) := by
  have hcov : c'.state Bₛ ⋖ c'.state B₂ := by
    obtain ⟨a, ha, e⟩ := Finset.covBy_iff_exists_insert.1 hJ
    refine Finset.covBy_iff_exists_insert.2 ⟨c'.renumber a, by simpa using ha, ?_⟩
    show _ = (A.joinedState c'.pieces B₂).map _
    rw [← e, Finset.map_insert]
    rfl
  rw [← c'.sweepComponents_eq hT' hD' _ (fun i => rfl) hJ]
  refine Eq.trans ?_ (LinkHomology.spanned_components_stateSaddle hD' hcov)
  refine congrArg (fun hh => (Cobordism.spanned _ hh).components) (funext fun a => ?_)
  rcases a with a | a | a
  · rfl
  · simp
  · rfl

/-- Linking each point with itself down an edge spans the filled steps turned upside down. -/
theorem spanned_components_fillStep_flip (h : ∀ i, B₂ i = Bₛ i ∨ B₂ i ⋖ Bₛ i)
    (hJ : A.joinedState c'.pieces B₂ ⋖ A.joinedState c'.pieces Bₛ) :
    (Cobordism.spanned (fun C X => ∃ p q, p = q ∧ closedCircleOf hD' (c'.state Bₛ) p = C ∧
        closedCircleOf hD' (c'.state B₂) q = X) fun _ => 0).components =
      (A.fillCobordism fun i => (stepCobordism (hT' i) (h i)).flip).components.map
        (ComponentData.map
          (atomMap (S := stateSmoothing hD' (c'.state Bₛ)) (T := stateSmoothing hD' (c'.state B₂))
            (c'.circleEquiv hT' hD' Bₛ) (c'.circleEquiv hT' hD' B₂) id)) := by
  rw [← ArcCode.flip_fillCobordism, Cobordism.flip_components, Multiset.map_map]
  refine Eq.trans ?_ (Eq.trans (congrArg (Multiset.map (ComponentData.map flipAtom))
    (c'.spanned_components_fillStep hT' hD' h hJ)) ?_)
  · rw [← Cobordism.flip_components, Cobordism.flip_spanned]
    refine congrArg (fun L => (Cobordism.spanned L _).components) (funext₂ fun C X => propext ?_)
    exact ⟨fun ⟨p, q, e, e₁, e₂⟩ => ⟨q, p, e.symm, e₂, e₁⟩,
      fun ⟨p, q, e, e₁, e₂⟩ => ⟨q, p, e.symm, e₂, e₁⟩⟩
  · rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun p _ => ?_
    simp only [Function.comp_apply, ComponentData.map_map]
    congr 1
    funext a
    rcases a with x | x | x <;> rfl

end FillStep

section Saddle

variable {Bₛ B₂ : ∀ i, Finset (Fin (T' i).numCrossings)}
  (g : ∀ i, (stateFamily c'.pieces hT' B₂ i).Circle → (stateFamily c'.pieces hT' B' i).Circle)
  (hmg : ∀ i, (stateFamily c'.pieces hT' B' i).matching =
    (stateFamily c'.pieces hT' B₂ i).matching)

variable (hoff : ∀ i w, (∃ κ, Component.rename (g i) (hmg i) κ = stateComponent (hT' i) (B' i) w) →
  Component.rename (g i) (hmg i) (stateComponent (hT' i) (B₂ i) w) =
    stateComponent (hT' i) (B' i) w)

variable (hcover : ∀ i w, ∃ w',
  stateComponent (hT' i) (Bₛ i) w' = stateComponent (hT' i) (Bₛ i) w ∧
  stateComponent (hT' i) (B₂ i) w' = stateComponent (hT' i) (B₂ i) w ∧
  Component.rename (g i) (hmg i) (stateComponent (hT' i) (B₂ i) w') =
    stateComponent (hT' i) (B' i) w')

include hcover in
/-- Every point has one off the circles split off with its circles before and after the edge. -/
theorem exists_closedCircleOf_off (q : LinkHomology.MarkedPoint D'.toUnorientedDiagram) :
    ∃ q', closedCircleOf hD' (c'.state Bₛ) q' = closedCircleOf hD' (c'.state Bₛ) q ∧
      closedCircleOf hD' (c'.state B₂) q' = closedCircleOf hD' (c'.state B₂) q ∧
      c'.injectCircle c' hT' hT' hD' hD' g hmg (closedCircleOf hD' (c'.state B₂) q') =
        closedCircleOf hD' (c'.state B') q' := by
  obtain ⟨s, h₁, h₂, h₃⟩ : ∃ s,
      fillCircle c'.pieces hT' A Bₛ s = fillCircle c'.pieces hT' A Bₛ (c'.closedPoint q) ∧
      fillCircle c'.pieces hT' A B₂ s = fillCircle c'.pieces hT' A B₂ (c'.closedPoint q) ∧
      A.circleMap g hmg (fillCircle c'.pieces hT' A B₂ s) = fillCircle c'.pieces hT' A B' s := by
    rcases c'.closedPoint q with (⟨i, w⟩ | a) | f
    · obtain ⟨w', e₁, e₂, e₃⟩ := hcover i w
      refine ⟨inl (inl ⟨i, w'⟩), congrArg (Component.toCircle ∘ A.holeComponent _ i) e₁,
        congrArg (Component.toCircle ∘ A.holeComponent _ i) e₂, ?_⟩
      rw [fillCircle,
        ← Component.toCircle_rename (A.circleMap g hmg) (A.fillSmoothing_matching_eq hmg)]
      exact congrArg Component.toCircle ((A.rename_holeComponent g hmg i _).trans
        (congrArg (A.holeComponent _ i) e₃))
    all_goals
      refine ⟨_, rfl, rfl, ?_⟩
      rw [fillCircle,
        ← Component.toCircle_rename (A.circleMap g hmg) (A.fillSmoothing_matching_eq hmg)]
      refine congrArg Component.toCircle (A.rename_fillComponent g hmg _ _ _ ?_)
      intro i w e
      cases e
  obtain ⟨q', hq'⟩ : ∃ q' : LinkHomology.MarkedPoint D'.toUnorientedDiagram, ∀ B,
      fillCircle c'.pieces hT' A B (c'.closedPoint q') = fillCircle c'.pieces hT' A B s :=
    c'.exists_closedPoint hT' s
  refine ⟨q', ?_, ?_, ?_⟩
  · rw [← c'.circleEquiv_markedPoint hT' hD' Bₛ q', ← c'.circleEquiv_markedPoint hT' hD' Bₛ q,
      hq', h₁]
  · rw [← c'.circleEquiv_markedPoint hT' hD' B₂ q', ← c'.circleEquiv_markedPoint hT' hD' B₂ q,
      hq', h₂]
  · rw [← c'.circleEquiv_markedPoint hT' hD' B₂ q', ← c'.circleEquiv_markedPoint hT' hD' B' q',
      injectCircle, Function.comp_apply, Function.comp_apply, Equiv.symm_apply_apply, hq', hq', h₃]

variable (θ' : ∀ i, (stateFamily c.pieces hT B i).Circle ≃ (stateFamily c'.pieces hT' Bₛ i).Circle)
  (hm' : ∀ i, (stateFamily c'.pieces hT' Bₛ i).matching = (stateFamily c.pieces hT B i).matching)
  (hπ' : ∀ i q, Component.map (θ' i) (hm' i) (stateComponent (hT i) (B i) (π i q)) =
    stateComponent (hT' i) (Bₛ i) q)

include hoff hcover hπ' hφ in
/-- Points linked across a step between two states, away from the circles split off after it,
span the filled step with a disc on each of these circles. -/
theorem spanned_components_step_discs (hg : ∀ i, Function.Injective (g i))
    (step : ∀ i, Cobordism (stateFamily c'.pieces hT' Bₛ i) (stateFamily c'.pieces hT' B₂ i))
    (hstep : (Cobordism.spanned (fun C X => ∃ p q, p = q ∧ closedCircleOf hD' (c'.state Bₛ) p = C ∧
        closedCircleOf hD' (c'.state B₂) q = X) fun _ => 0).components =
      (A.fillCobordism step).components.map (ComponentData.map
        (atomMap (S := stateSmoothing hD' (c'.state Bₛ)) (T := stateSmoothing hD' (c'.state B₂))
          (c'.circleEquiv hT' hD' Bₛ) (c'.circleEquiv hT' hD' B₂) id)))
    (f : ∀ i, Cobordism (stateFamily c.pieces hT B i) (stateFamily c'.pieces hT' B' i))
    (hf : ∀ i, (f i).components =
      (step i).components.map (ComponentData.map
          (atomMap (S := stateFamily c.pieces hT B i) (T := stateFamily c'.pieces hT' B' i)
            (θ' i).symm (g i) id)) +
        ({X | X ∉ Set.range (g i)} : Finset (stateFamily c'.pieces hT' B' i).Circle).val.map
          fun X => ⟨{inr (inl X)}, 1, 0⟩)
    (L : (stateSmoothing hD (c.state B)).Circle → (stateSmoothing hD' (c'.state B')).Circle → Prop)
    (hL : ∀ C X, L C X ↔ ∃ p q, closedCircleOf hD' (c'.state Bₛ) (φ p) =
        closedCircleOf hD' (c'.state Bₛ) q ∧
      closedCircleOf hD' (c'.state B') q ∈ Set.range (c'.injectCircle c' hT' hT' hD' hD' g hmg) ∧
      closedCircleOf hD (c.state B) p = C ∧ closedCircleOf hD' (c'.state B') q = X)
    (handles : Atom (stateSmoothing hD (c.state B)) (stateSmoothing hD' (c'.state B')) → ℕ)
    (hh : ∀ a, handles a = 0) :
    (Cobordism.spanned L handles).components =
      (A.fillCobordism f).components.map (ComponentData.map
        (atomMap (S := stateSmoothing hD (c.state B)) (T := stateSmoothing hD' (c'.state B'))
          (c.circleEquiv hT hD B) (c'.circleEquiv hT' hD' B') id)) := by
  let L' : (stateSmoothing hD' (c'.state Bₛ)).Circle →
      (stateSmoothing hD' (c'.state B₂)).Circle → Prop := fun C X => ∃ p q, p = q ∧
    closedCircleOf hD' (c'.state Bₛ) p = C ∧ closedCircleOf hD' (c'.state B₂) q = X
  let η := (c.renameCircle c' hT hT' hD hD' θ' hm').symm
  have hη : ∀ p, η (closedCircleOf hD' (c'.state Bₛ) (φ p)) = closedCircleOf hD (c.state B) p :=
    fun p => (Equiv.symm_apply_eq _).2
      (c.renameCircle_closedCircleOf c' hT hT' hD hD' θ' hm' hπ' hφ p).symm
  have hlink : ∀ C X, L C X ↔
      ∃ C' X', η C' = C ∧ c'.injectCircle c' hT' hT' hD' hD' g hmg X' = X ∧ L' C' X' := by
    intro C X
    rw [hL]
    constructor
    · rintro ⟨p, q, hs, hr, rfl, rfl⟩
      exact ⟨_, _, by rw [← hs, hη],
        c'.injectCircle_closedCircleOf c' hT' hT' hD' hD' (π := fun _ => id)
        (c'.followsPoints_id hT' B₂) g hmg hoff q hr,
        q, q, rfl, rfl, rfl⟩
    · rintro ⟨_, _, rfl, rfl, q, _, rfl, rfl, rfl⟩
      obtain ⟨q', e₁, e₂, e₃⟩ := c'.exists_closedCircleOf_off hT' hD' g hmg hcover q
      obtain ⟨p, hp⟩ := closedCircleOf_surjective hD (η (closedCircleOf hD' (c'.state Bₛ) q))
      refine ⟨p, q', ?_, ⟨_, e₃⟩, hp, by rw [← e₂, e₃]⟩
      exact η.injective ((hη p).trans (hp.trans (congrArg η e₁.symm)))
  rw [Cobordism.spanned_components_extend L' L η _
    (c'.injectCircle_injective c' hT' hT' hD' hD' g hmg hg) hlink handles]
  rw [show (handles ∘ atomMap η (c'.injectCircle c' hT' hT' hD' hD' g hmg) id) = fun _ => 0 from
      funext fun a => hh _, hstep, Multiset.map_map]
  -- the filled pieces
  rw [A.fillCobordism_components_circleMap
    (fun i => (Cobordism.relabel (θ' i) (hm' i)).comp (step i)) f g hmg hg
    (fun i => ({X | X ∉ Set.range (g i)} :
      Finset (stateFamily c'.pieces hT' B' i).Circle).val.map fun X => ⟨{X}, 1, 0⟩)
    (fun i p hp x hx => ?_) (fun i => ?_), A.fillCobordism_comp, A.fillCobordism_relabel,
    Cobordism.relabel_comp_components, Multiset.map_add, Multiset.map_map, Multiset.map_map]
  · congr 1
    · refine Multiset.map_congr rfl fun p _ => ?_
      simp only [Function.comp_apply, ComponentData.map_map]
      congr 1
      funext a
      rcases a with x | x | x
      · simp [η, renameCircle, atomMap]
      · simp [injectCircle, atomMap]
      · exact x.elim0
    · simp only [hh, Nat.cast_zero, mul_zero, sub_zero]
      exact (c'.bind_discs_injectCircle c' hT' hT' hD' hD' g hmg _).symm
  · obtain ⟨X, hX, rfl⟩ := Multiset.mem_map.1 hp
    obtain rfl := Finset.mem_singleton.1 hx
    exact (Finset.mem_filter.1 hX).2
  · rw [hf i, Cobordism.relabel_comp_components, Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun p _ => ?_
    simp only [Function.comp_apply, ComponentData.map_map]
    congr 1
    funext a
    rcases a with x | x | x <;> rfl

include hoff hcover hπ' hφ in
/-- Points linked across an edge, away from the circles split off after it, span the filled saddle
with a disc on each of these circles. -/
theorem spanned_components_saddle_discs (hg : ∀ i, Function.Injective (g i))
    (h : ∀ i, Bₛ i = B₂ i ∨ Bₛ i ⋖ B₂ i)
    (hJ : A.joinedState c'.pieces Bₛ ⋖ A.joinedState c'.pieces B₂)
    (f : ∀ i, Cobordism (stateFamily c.pieces hT B i) (stateFamily c'.pieces hT' B' i))
    (hf : ∀ i, (f i).components =
      (sweepComponents (hT' i) (Bₛ i) (B₂ i)).map (ComponentData.map
          (atomMap (S := stateFamily c.pieces hT B i) (T := stateFamily c'.pieces hT' B' i)
            (θ' i).symm (g i) id)) +
        ({X | X ∉ Set.range (g i)} : Finset (stateFamily c'.pieces hT' B' i).Circle).val.map
          fun X => ⟨{inr (inl X)}, 1, 0⟩)
    (L : (stateSmoothing hD (c.state B)).Circle → (stateSmoothing hD' (c'.state B')).Circle → Prop)
    (hL : ∀ C X, L C X ↔ ∃ p q, closedCircleOf hD' (c'.state Bₛ) (φ p) =
        closedCircleOf hD' (c'.state Bₛ) q ∧
      closedCircleOf hD' (c'.state B') q ∈ Set.range (c'.injectCircle c' hT' hT' hD' hD' g hmg) ∧
      closedCircleOf hD (c.state B) p = C ∧ closedCircleOf hD' (c'.state B') q = X)
    (handles : Atom (stateSmoothing hD (c.state B)) (stateSmoothing hD' (c'.state B')) → ℕ)
    (hh : ∀ a, handles a = 0) :
    (Cobordism.spanned L handles).components =
      (A.fillCobordism f).components.map (ComponentData.map
        (atomMap (S := stateSmoothing hD (c.state B)) (T := stateSmoothing hD' (c'.state B'))
          (c.circleEquiv hT hD B) (c'.circleEquiv hT' hD' B') id)) :=
  c.spanned_components_step_discs c' hT hT' hD hD' hφ g hmg hoff hcover θ' hm' hπ' hg
    (fun i => stepCobordism (hT' i) (h i)) (c'.spanned_components_fillStep hT' hD' h hJ) f hf L hL
    handles hh

end Saddle

end Canon.BarNatan.Cut

end
