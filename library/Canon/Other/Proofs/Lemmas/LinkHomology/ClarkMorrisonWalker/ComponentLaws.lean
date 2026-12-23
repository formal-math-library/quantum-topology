import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.LinkedComponents
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.LinearCobordism

/-!
# The laws of components

Components are unchanged by homeomorphisms, follow relabellings and add up for surfaces side by
side. In a closed surface no component has an Euler characteristic above two, so the local change
of one piece in a composite can be followed on the components.

## Main results

* `Canon.ClarkMorrisonWalker.DisorientedSurface.degree_le_eight_of_closed`;
* `Canon.ClarkMorrisonWalker.DisorientedSurface.components_glued`: a picture glued between two
  surfaces is one more family of components.
-/

namespace Canon.ClarkMorrisonWalker

open BarNatan Sum ComponentData

variable {S T U S' T' M : DisorientedSmoothing}

namespace DisorientedSurface

/-- Homeomorphic surfaces have the same components. -/
theorem IsHomeomorphic.components_eq {Y Y' : DisorientedSurface S T} (h : Y.IsHomeomorphic Y') :
    Y.components = Y'.components := by
  classical
  obtain ⟨e, he, hreg⟩ := h
  have hinj : Function.Injective (renameSeams (S := S) (T := T) e) :=
    Function.injective_id.sumMap
      (Function.injective_id.sumMap (e.injective.prodMap Function.injective_id))
  have hlinks : Y'.seamLinks = Y.seamLinks.map (ComponentData.map (renameSeams e)) := by
    rw [seamLinks, seamLinks, Multiset.map_map,
      ← Finset.map_univ_equiv e, Finset.map_val, Multiset.map_map]
    exact Multiset.map_congr rfl fun z _ => ComponentData.ext (by simp [renameSeams]) rfl rfl
  rw [components, components, linked, linked, ← hreg, hlinks, ← Multiset.map_add,
    amalgamate_map hinj, Multiset.map_map]
  refine Multiset.map_congr rfl fun Q _ => ComponentData.ext (Finset.ext fun l => ?_) rfl rfl
  have hl : Y'.labelAtom l = renameSeams e (Y.labelAtom l) := by
    rcases l with (c | m) | (c | m) <;>
      simp [labelAtom, renameSeams, he]
  simp [hl, hinj.eq_iff]

/-- The labels of the left surface of a juxtaposition. -/
def leftLabel : EndLabel S T → EndLabel (DisorientedSmoothing.disjointUnion S S')
    (DisorientedSmoothing.disjointUnion T T') :=
  Sum.map (Sum.map inl inl) (Sum.map inl inl)

/-- The labels of the right surface of a juxtaposition. -/
def rightLabel : EndLabel S' T' → EndLabel (DisorientedSmoothing.disjointUnion S S')
    (DisorientedSmoothing.disjointUnion T T') :=
  Sum.map (Sum.map inr inr) (Sum.map inr inr)

/-- The components of two surfaces side by side are those of both. -/
theorem components_sideBySide (Y : DisorientedSurface S T) (Y' : DisorientedSurface S' T') :
    (Y.sideBySide Y').components = Y.components.map (ComponentData.map leftLabel) +
      Y'.components.map (ComponentData.map rightLabel) := by
  classical
  have hl : Function.Injective (leftAtom (S := S) (T := T) (S' := S') (T' := T')
      (Z := Y.Seam) (Z' := Y'.Seam)) :=
    inl_injective.sumMap (inl_injective.sumMap (inl_injective.prodMap Function.injective_id))
  have hr : Function.Injective (rightAtom (S := S) (T := T) (S' := S') (T' := T')
      (Z := Y.Seam) (Z' := Y'.Seam)) :=
    inr_injective.sumMap (inr_injective.sumMap (inr_injective.prodMap Function.injective_id))
  have hne : ∀ a b, leftAtom (S' := S') (T' := T') (Z := Y.Seam) (Z' := Y'.Seam) a ≠
      rightAtom (S := S) (T := T) b := by
    rintro (a | a | ⟨a, i⟩) (b | b | ⟨b, j⟩) <;> simp [leftAtom, rightAtom]
  have hlinks : (Y.sideBySide Y').seamLinks =
      Y.seamLinks.map (ComponentData.map leftAtom) +
        Y'.seamLinks.map (ComponentData.map rightAtom) := by
    show ((Finset.univ : Finset (Y.Seam ⊕ Y'.Seam)).val.map fun z =>
      (⟨{inr (inr (z, true)), inr (inr (z, false))}, 0, 0⟩ : ComponentData (SurfaceAtom
        (DisorientedSmoothing.disjointUnion S S') (DisorientedSmoothing.disjointUnion T T')
        (Y.Seam ⊕ Y'.Seam)))) = _
    rw [show (Finset.univ : Finset (Y.Seam ⊕ Y'.Seam)).val =
      (Finset.univ : Finset Y.Seam).val.map inl + (Finset.univ : Finset Y'.Seam).val.map inr from
      rfl, seamLinks, seamLinks, Multiset.map_add, Multiset.map_map, Multiset.map_map,
      Multiset.map_map, Multiset.map_map]
    exact congrArg₂ (· + ·)
      (Multiset.map_congr rfl fun z _ => ComponentData.ext (by simp [leftAtom]) rfl rfl)
      (Multiset.map_congr rfl fun z _ => ComponentData.ext (by simp [rightAtom]) rfl rfl)
  have hlink : (Y.sideBySide Y').linked = Y.linked.map (ComponentData.map leftAtom) +
      Y'.linked.map (ComponentData.map rightAtom) := by
    show amalgamate ((Y.regions.map (ComponentData.map leftAtom) +
      Y'.regions.map (ComponentData.map rightAtom)) + (Y.sideBySide Y').seamLinks) = _
    rw [hlinks, linked, linked, ← amalgamate_map hl, ← amalgamate_map hr, Multiset.map_add,
      Multiset.map_add]
    refine (congrArg amalgamate (add_add_add_comm _ _ _ _)).trans
      (amalgamate_add_of_not_meets ?_)
    · intro p hp q hq hpq
      obtain ⟨a, ha, hb⟩ := meets_iff.1 hpq
      rcases Multiset.mem_add.1 hp with hp | hp <;> rcases Multiset.mem_add.1 hq with hq | hq <;>
        obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 hp <;>
        obtain ⟨q, -, rfl⟩ := Multiset.mem_map.1 hq
      all_goals
      obtain ⟨a₁, -, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨a₂, -, e⟩ := Finset.mem_image.1 hb
      exact hne a₁ a₂ e.symm
  rw [components, hlink, components, components]
  refine (Multiset.map_add _ _ _).trans (congrArg₂ (· + ·)
    (((Multiset.map_map _ _ _).trans (Multiset.map_congr rfl fun Q _ => ?_)).trans
      (Multiset.map_map _ _ _).symm)
    (((Multiset.map_map _ _ _).trans (Multiset.map_congr rfl fun Q _ => ?_)).trans
      (Multiset.map_map _ _ _).symm)) <;>
  · refine ComponentData.ext (Finset.ext fun l => ?_) rfl rfl
    refine (mem_comap_boundary _).trans (Finset.mem_image.trans
      (Iff.trans ?_ Finset.mem_image.symm))
    simp only [mem_comap_boundary]
    constructor
    · rintro ⟨a, ha, e⟩
      rcases l with ((c | c) | (m | m)) | ((c | c) | (m | m)) <;>
        rcases a with a | a | ⟨a, i⟩ <;>
        simp [labelAtom, leftAtom, rightAtom, sideBySide] at e
      all_goals first
        | (obtain rfl := e; exact ⟨inl (inl _), ha, rfl⟩)
        | (obtain rfl := e; exact ⟨inr (inl _), ha, rfl⟩)
        | (obtain ⟨rfl, rfl⟩ := e; exact ⟨inl (inr _), ha, rfl⟩)
        | (obtain ⟨rfl, rfl⟩ := e; exact ⟨inr (inr _), ha, rfl⟩)
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, ha, by rcases a with (a | a) | (a | a) <;> rfl⟩

/-- The labels after a relabelling of both ends. -/
def relabelLabel (α : Relabelling S S') (β : Relabelling T T') : EndLabel S T → EndLabel S' T' :=
  Sum.map (Sum.map α.circle α.mark) (Sum.map β.circle β.mark)

/-- The components of a relabelled surface are relabelled. -/
theorem components_relabel (Y : DisorientedSurface S T) (α : Relabelling S S')
    (β : Relabelling T T') :
    (Y.relabel α β).components = Y.components.map (ComponentData.map (relabelLabel α β)) := by
  classical
  let φ : SurfaceAtom S T Y.Seam → SurfaceAtom S' T' Y.Seam :=
    Sum.map α.circle (Sum.map β.circle id)
  have hφ : Function.Injective φ :=
    α.circle.injective.sumMap (β.circle.injective.sumMap Function.injective_id)
  have hlinks : ((Y.relabel α β).seamLinks :
      Multiset (ComponentData (SurfaceAtom S' T' Y.Seam))) =
        Y.seamLinks.map (ComponentData.map φ) := by
    show ((Finset.univ : Finset Y.Seam).val.map fun z =>
      (⟨{inr (inr (z, true)), inr (inr (z, false))}, 0, 0⟩ :
        ComponentData (SurfaceAtom S' T' Y.Seam))) = _
    rw [seamLinks, Multiset.map_map]
    exact Multiset.map_congr rfl fun z _ => ComponentData.ext (by simp [φ]) rfl rfl
  have hlink : (Y.relabel α β).linked = Y.linked.map (ComponentData.map φ) := by
    refine Eq.trans ?_ (amalgamate_map hφ _)
    rw [Multiset.map_add, ← hlinks]
    rfl
  rw [components, hlink, components]
  refine (Multiset.map_map _ _ _).trans (Eq.trans (Multiset.map_congr rfl fun Q _ => ?_)
    (Multiset.map_map (ComponentData.map (relabelLabel α β)) (comap Y.labelAtom) Y.linked).symm)
  refine ComponentData.ext (Finset.ext fun l => ?_) rfl rfl
  have hl : ∀ l, (Y.relabel α β).labelAtom (relabelLabel α β l) = φ (Y.labelAtom l) := by
    rintro ((c | m) | (c | m)) <;> simp [labelAtom, relabelLabel, relabel, φ]
  obtain ⟨l, rfl⟩ : ∃ l₀, relabelLabel α β l₀ = l :=
    ((α.circle.surjective.sumMap α.mark.surjective).sumMap
      (β.circle.surjective.sumMap β.mark.surjective)) l
  refine (mem_comap_boundary _).trans (Iff.trans ?_ Finset.mem_image.symm)
  constructor
  · intro h
    obtain ⟨a, ha, e⟩ := Finset.mem_image.1 h
    have e' : a = Y.labelAtom l := hφ (e.trans (hl l))
    exact ⟨l, (mem_comap_boundary _).2 (e' ▸ ha), rfl⟩
  · rintro ⟨l', hl', e⟩
    exact Finset.mem_image.2 ⟨Y.labelAtom l', (mem_comap_boundary _).1 hl',
      (hl l').symm.trans (congrArg _ e)⟩

/-- A component of a closed surface has Euler characteristic at most two. -/
theorem degree_le_eight_of_closed
    (Y : DisorientedSurface DisorientedSmoothing.empty DisorientedSmoothing.empty)
    {p : ComponentData (EndLabel DisorientedSmoothing.empty DisorientedSmoothing.empty)}
    (hp : p ∈ Y.components) : p.degree ≤ 8 := by
  classical
  obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hp
  rw [comap_degree]
  obtain ⟨D, hjoin, hsum, hconn⟩ := exists_grouping (Y.regions + Y.seamLinks)
  rw [linked, hsum] at hQ
  obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.1 hQ
  have hPX : P ≤ Y.regions + Y.seamLinks := by
    rw [← hjoin]
    obtain ⟨D', rfl⟩ := Multiset.exists_cons_of_mem hP
    rw [Multiset.join_cons]
    exact Multiset.le_add_right _ _
  -- a piece has degree at most eight less four for each atom
  have hpiece : ∀ q ∈ P, q.degree + 4 * (q.boundary.card : ℤ) ≤ 8 := by
    intro q hq
    rcases Multiset.mem_add.1 (Multiset.mem_of_le hPX hq) with hr | hl
    · obtain ⟨-, g, hg⟩ := Y.isRegion q hr
      have hs : regionSides Y.seamOf q = ∅ := Finset.eq_empty_of_isEmpty _
      have hc : (q.boundary.image (boundaryCurve Y.seamOf)).card = q.boundary.card := by
        refine Finset.card_image_of_injective _ fun a b h => ?_
        have h' := boundaryCurve_eq_iff.1 h
        clear h
        induction h' with
        | rel a b hab => obtain ⟨x, -, -⟩ := hab; exact isEmptyElim x
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
      rw [hs, hc, Finset.card_empty] at hg
      omega
    · obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hl
      have := Finset.card_le_two (a := (inr (inr (z, true)) : SurfaceAtom
        DisorientedSmoothing.empty DisorientedSmoothing.empty Y.Seam)) (b := inr (inr (z, false)))
      simp only
      omega
  have hdeg : ∀ P' ≤ P, P'.sum.degree + 4 * ((P'.map fun q => q.boundary.card).sum : ℕ) ≤
      8 * (Multiset.card P' : ℤ) := by
    intro P'
    induction P' using Multiset.induction with
    | empty => simp
    | cons q P' ih =>
      intro hle
      have := ih ((Multiset.le_cons_self _ _).trans hle)
      have := hpiece q (Multiset.mem_of_le hle (Multiset.mem_cons_self _ _))
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, add_degree,
        Nat.cast_add, Nat.cast_one]
      omega
  have hcard := hconn P hP (id : SurfaceAtom DisorientedSmoothing.empty
    DisorientedSmoothing.empty Y.Seam → _)
  simp only [Finset.image_id] at hcard
  have hW : (P.map fun q => q.boundary.card).sum ≤ 2 * P.sum.boundary.card := by
    rw [sum_card_eq_sum_countP P (fun q => q.boundary) P.sum.boundary fun q hq a ha =>
      mem_boundary_sum.2 ⟨q, hq, ha⟩, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun a _ => (Multiset.countP_le_of_le _ hPX).trans ?_
    rw [Multiset.countP_add, Y.countP_eq_one]
    have : Y.seamLinks.countP (fun q => a ∈ q.boundary) ≤ 1 := by
      rw [seamLinks, Multiset.countP_map, ← Finset.filter_val, ← Finset.card_def,
        Finset.card_le_one]
      intro z hz w hw
      rcases a with a | a | ⟨v, b⟩
      · exact isEmptyElim a
      · exact isEmptyElim a
      · simp at hz hw
        rcases hz with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
    omega
  have := hdeg P le_rfl
  omega

/-- The degree and dots of a component. -/
def componentType {A : Type*} (p : ComponentData A) : ℤ × ℕ :=
  (p.degree, p.dots)

theorem componentType_comap {A B : Type*} [DecidableEq A] [Fintype B] (φ : B → A)
    (F : Multiset (ComponentData A)) :
    (F.map (comap φ)).map componentType = F.map componentType := by
  rw [Multiset.map_map]; rfl

/-- A picture glued beside a diagram and between two surfaces adds its components, carried to the
labels of the levels, to fixed ones. -/
theorem components_glued
    (a : DisorientedSurface DisorientedSmoothing.empty (DisorientedSmoothing.disjointUnion U M))
    (b : DisorientedSurface U DisorientedSmoothing.empty) :
    ∃ (W : Type) (_ : DecidableEq W) (_ : Fintype W) (K : Multiset (ComponentData W))
      (ρ : EndLabel M DisorientedSmoothing.empty → W),
      ∀ Q : DisorientedSurface M DisorientedSmoothing.empty,
        (a.stack ((insertPicture U Q).stack b)).components.map componentType =
          (amalgamate (K + Q.components.map (ComponentData.map ρ))).map componentType := by
  classical
  let UM := DisorientedSmoothing.disjointUnion U M
  let E := DisorientedSmoothing.empty
  let W := SmoothingLabel E ⊕ StackLabel UM U E
  let ι : EndLabel UM U → W := inr ∘ lowerLabel
  let φ : EndLabel (DisorientedSmoothing.disjointUnion U M)
      (DisorientedSmoothing.disjointUnion U E) → EndLabel UM U :=
    relabelLabel (Relabelling.refl _) (Relabelling.sumEmpty U)
  let low : EndLabel E UM → W := Sum.map id inl
  let out : StackLabel E UM E → W := Sum.map id outerLabel
  refine ⟨W, inferInstance, inferInstance,
    a.components.map (ComponentData.map low) +
      (((DisorientedSurface.refl U).components.map (ComponentData.map (ι ∘ φ ∘ leftLabel))) +
        b.components.map (ComponentData.map (inr ∘ upperLabel))),
    ι ∘ φ ∘ rightLabel, fun Q => ?_⟩
  set X := (insertPicture U Q).components.map (ComponentData.map (lowerLabel (U := E))) +
    b.components.map (ComponentData.map (upperLabel (S := UM))) with hX
  have hout : Function.Injective out :=
    Function.injective_id.sumMap (Function.injective_id.sumMap inr_injective)
  have hA : a.components.map (ComponentData.map (lowerLabel (U := E))) =
      (a.components.map (ComponentData.map low)).map (comap out) := by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun p _ => ?_
    rw [Function.comp_apply, ← comap_map out (p := p.map lowerLabel) hout, ComponentData.map_map]
    congr 2
    funext l; rcases l with l | (l | l) <;> rfl
  have hI : ((amalgamate X).map (comap outerLabel)).map (ComponentData.map (upperLabel (S := E))) =
      ((amalgamate X).map (ComponentData.map inr)).map (comap out) := by
    simp only [Multiset.map_map]
    refine Multiset.map_congr rfl fun p _ => ?_
    refine map_comap_of_pullback outerLabel (h := inr) (g := upperLabel) (f' := out)
      (fun x => rfl) ?_ p
    rintro c (l | l | l) h
    · simp [out] at h
    · exact ⟨inl l, by simpa [out] using h.symm, rfl⟩
    · exact ⟨inr l, by simpa [out] using h.symm, rfl⟩
  have hforget : ∀ x, x ∉ Set.range out → Multiset.countP (fun p => x ∈ p.boundary)
      (a.components.map (ComponentData.map low) + (amalgamate X).map (ComponentData.map inr)) ≤
        1 := by
    rintro (l | l | l | l) hx
    · exact absurd ⟨inl l, rfl⟩ hx
    · exact absurd ⟨inr (inl l), rfl⟩ hx
    · rw [Multiset.countP_add, countP_map_eq_zero low fun y hy => ?_, zero_add,
        countP_map_of_iff inr (d := inr (inl l)) fun y => by simp]
      · exact isSeparated_amalgamate X _
      · rcases y with y | (y | y) <;> exact nomatch hy
    · exact absurd ⟨inr (inr l), rfl⟩ hx
  rw [components_stack, componentType_comap, components_stack (insertPicture U Q) b, ← hX, hI, hA,
    ← Multiset.map_add, amalgamate_map_comap_of_forgotten out hforget, componentType_comap,
    add_comm, amalgamate_map_amalgamate_add, hX, insertPicture_eq_relabel, components_relabel,
    components_sideBySide]
  simp only [ι, φ, Multiset.map_add, Multiset.map_map, Function.comp_def, ComponentData.map_map]
  refine congrArg (fun Z => (amalgamate Z).map componentType) ?_
  abel

end DisorientedSurface

end Canon.ClarkMorrisonWalker
