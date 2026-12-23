/-
The weight of a tetrahedron of a layer as the scalar of its triangle under a loop.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.LegOff
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.TriangleLoop
import Canon.Lemmas.ShortProofs.TuraevViro.Staircase.LayerStates

/-!
# A tetrahedron of a layer and a triangle under a loop

With the states of the vertical triangles as the pairs that absorb a loop around `p`, coloured by
an object isomorphic to the colour of the vertical edge, the scalar of a triangle at `p` is the
weight of the tetrahedron over it.

## Main results

* `ShortProofs.TuraevViroExtended.exists_loopPair_edge`: pairs for an edge from either side.
* `ShortProofs.TuraevViroExtended.triangleEntry_eq_tetrahedronWeight`: the weight.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StateSum TensorNetwork StringNet
  PreAbstractSimplicialComplex
open _root_.TuraevViro (DiscClosure label modelBasis)
open _root_.TuraevViro.RelativeComplex (LabelledState mapEdge mapTriangle)
open ShortProofs.TuraevViroRelative (StateIndex stateIndex)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {v : ι → Fin n} (S : DiscClosure K P v) (p : Fin n) (κ : C)

omit [IsAlgClosed k] in
/-- An edge at `p` has a dual pair that absorbs the loop from the dart towards `p`. -/
theorem exists_loopPair_edge (l l' : K.OrdEdge → SimpleClass C) {w : Fin n} (hw : w ≠ p)
    {d : K.Dart} (hd : d.1 = (w, p)) {e₀ : K.OrdEdge} (he : Dart.edge d = e₀)
    {c c' : SimpleClass C} (hc : l e₀ = c) (hc' : l' e₀ = c') {J : Type*} [Fintype J]
    (inj : J → (starObj p w c ⊗ κ ⟶ starObj p w c'))
    (proj : J → (starObj p w c' ⟶ starObj p w c ⊗ κ))
    (h : IsDualPair (tracePairing (scalarTraceForm k) (starObj p w c ⊗ κ) (starObj p w c'))
      inj proj) :
    ∃ (b : J → (loopColour S.orientation (loopAt p κ) (fun e => (l e).out) e₀ ⟶ (l' e₀).out))
      (b' : J → ((l' e₀).out ⟶ loopColour S.orientation (loopAt p κ) (fun e => (l e).out) e₀)),
      IsDualPair (tracePairing (scalarTraceForm k)
        (loopColour S.orientation (loopAt p κ) (fun e => (l e).out) e₀) (l' e₀).out) b b' ∧
      ∀ i β γ, β e₀ = b i → γ e₀ = b' i → ∀ d' : K.Dart, d'.1 = (w, p) →
        IsLoopPair S p κ l l' β γ (d := d') (d' := d'.swap) (inj i) (proj i) := by
  subst he hc hc'
  obtain ⟨b, b', hb, hbi⟩ := exists_loopPair k S p κ l l' hw hd inj proj h
  refine ⟨b, b', hb, fun i β γ hβ hγ d' hd' => ?_⟩
  obtain rfl : d' = d := Subtype.ext (hd'.trans hd.symm)
  exact hbi i β γ hβ hγ

variable {p} {κ}

open Classical in
/-- **The scalar of a triangle at `p` is the weight of the tetrahedron over it**, when the
pairs at `p` are the states of the vertical triangles and off `p` nothing acts. -/
theorem triangleEntry_eq_tetrahedronWeight [Fintype (SimpleClass C)] (Y : ι → Center C)
    (z : LabelledState k C (layerPre K p))
    (φ : κ ≅ ((pairLabels k z (highCopy p p) (lowCopy p p)).outᘁ : C))
    (β : ∀ e, loopColour S.orientation (loopAt p κ) (fun e => ((lowState k z).1 e).out) e ⟶
      ((highState k z).1 e).out)
    (γ : ∀ e, ((highState k z).1 e).out ⟶
      loopColour S.orientation (loopAt p κ) (fun e => ((lowState k z).1 e).out) e)
    (hpair : ∀ (e : {e : K.OrdEdge // e.1.1 = p ∨ e.1.2 = p}) (d : K.Dart),
      d.1 = (edgeEnd p e.1, p) →
      IsLoopPair S p κ (lowState k z).1 (highState k z).1 β γ (d := d) (d' := d.swap)
        (starObj p (edgeEnd p e.1) (pairLabels k (lowState k z) p (edgeEnd p e.1)) ◁ φ.hom ≫
          verticalInj k (edgeEnd_ne e) (pairLabels k z (highCopy p p) (lowCopy p p))
            (pairLabels k (lowState k z) p (edgeEnd p e.1))
            (pairLabels k (highState k z) p (edgeEnd p e.1))
            (stateIndex k z.1 (verticalTriangle e) (z.2 _)))
        (verticalProj k (edgeEnd_ne e) (pairLabels k z (highCopy p p) (lowCopy p p))
            (pairLabels k (lowState k z) p (edgeEnd p e.1))
            (pairLabels k (highState k z) p (edgeEnd p e.1))
            (stateIndex k z.1 (verticalTriangle e) (z.2 _)) ≫
          starObj p (edgeEnd p e.1) (pairLabels k (lowState k z) p (edgeEnd p e.1)) ◁ φ.inv))
    (hoff : ∀ e : K.OrdEdge, ¬(e.1.1 = p ∨ e.1.2 = p) →
      β e = offLoopHom S.orientation (loopAt p κ) (fun e => ((lowState k z).1 e).out)
          (fun e => ((highState k z).1 e).out) e ∧
        γ e = offLoopInv S.orientation (loopAt p κ) (fun e => ((lowState k z).1 e).out)
          (fun e => ((highState k z).1 e).out) e)
    (t : {t : K.OrdTriangle // t.1.1 = p ∨ t.1.2.1 = p ∨ t.1.2.2 = p}) :
    triangleEntry k S Y (loopAt p κ) (lowState k z).1 (highState k z).1 β γ t.1
        ((lowState k z).2 t.1) ((highState k z).2 t.1) =
      (categoryModel k C).tetrahedronWeight (fun a b c => modelBasis k a b c)
        (stairSigns (Finset.univ.erase p) K P)ᶜ (fun e => label k (z.1 e)) z.2
        (layerTetrahedron t) := by
  obtain ⟨u, x, hu, hx, hux, hset, ⟨τ, hτ, hsign⟩, d₀, d₁, d₂, h₀, h₁, h₂, s₀, s₁, hface⟩ :=
    exists_negativeCorners S t
  have hmem : ∀ a ∈ ({p, u, x} : Set (Fin n)), a ∈ ({t.1.1.1, t.1.1.2.1, t.1.1.2.2} : Set _) :=
    fun a ha => hset ▸ ha
  obtain ⟨eu, rfl⟩ :=
    exists_edgeEnd_eq hu (pair_mem_faces t.1 (hmem p (by simp)) (hmem u (by simp)))
  obtain ⟨ex, rfl⟩ :=
    exists_edgeEnd_eq hx (pair_mem_faces t.1 (hmem p (by simp)) (hmem x (by simp)))
  have hoffedge : ∀ e : K.OrdEdge, ¬(e.1.1 = p ∨ e.1.2 = p) →
      (lowState k z).1 e = (highState k z).1 e := by
    intro e he
    rw [← pairLabels_edge k (lowState k z) e (Or.inl rfl),
      ← pairLabels_edge k (highState k z) e (Or.inl rfl)]
    exact (pairLabels_highState k z (fun h => he (Or.inl h)) (fun h => he (Or.inr h)) e.2.1.ne
      e.2.2).symm
  have hl : ∀ e : K.OrdEdge, (lowState k z).1 e = starLabels p (pairLabels k (lowState k z))
      (pairLabels k (lowState k z) p) e.1.1 e.1.2 := by
    intro e
    rw [← pairLabels_edge k (lowState k z) e (Or.inl rfl), starLabels]
    split_ifs with h h'
    · rw [h]
    · rw [h', pairLabels_comm]
    · rfl
  have hl' : ∀ e : K.OrdEdge, (highState k z).1 e = starLabels p (pairLabels k (lowState k z))
      (pairLabels k (highState k z) p) e.1.1 e.1.2 := by
    intro e
    rw [starLabels]
    split_ifs with h h'
    · rw [← pairLabels_edge k (highState k z) e (Or.inl rfl), h]
    · rw [← pairLabels_edge k (highState k z) e (Or.inr rfl), h']
    · rw [pairLabels_edge k (lowState k z) e (Or.inl rfl)]
      exact (hoffedge e (not_or.2 ⟨h, h'⟩)).symm
  have hX := hpair ex d₂.swap (congrArg Prod.swap h₂)
  rw [triangleEntry_loopAt k S p κ (lowState k z).1 (highState k z).1
    (pairLabels k (lowState k z)) (anyStates k) Y hl hl' hu hx hux h₀ h₁ h₂ s₀ s₁ hface β γ
    (hpair eu d₁ h₁) hX ?_,
    layerTetrahedron_weight k z t hu hx hux hset τ hτ hsign eu ex rfl rfl]
  · refine congrArg (scalarTraceForm k _) ?_
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    rw [whisker_exchange_assoc, associator_naturality_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp,
      φ.inv_hom_id, MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  · intro hH hT e
    have hd : ¬((Dart.edge d₀).1.1 = p ∨ (Dart.edge d₀).1.2 = p) := by
      have he : (Dart.edge d₀).1 = d₀.1 ∨ (Dart.edge d₀).1 = d₀.1.swap := by
        unfold Dart.edge
        by_cases h : d₀.1.1 < d₀.1.2
        · exact Or.inl (congrArg Subtype.val (dif_pos h))
        · exact Or.inr (congrArg Subtype.val (dif_neg h))
      rcases he with he | he <;> rw [he, h₀] <;> simp [hu.symm, hx.symm]
    exact legMap_offLoop S.orientation (loopAt p κ) β γ
      (congrArg (fun c : SimpleClass C => c.out) (hoffedge _ hd))
      (hoff _ hd).1 (hoff _ hd).2 hH hT e

end ShortProofs.TuraevViroExtended
