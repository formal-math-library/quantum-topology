import Canon.PlanarAlgebra.AnnularTL.Compose
import Canon.Lemmas.PlanarAlgebra.Annular.Winding.Trace
import Canon.Lemmas.PlanarAlgebra.Annular.Structure.Basic

/-!
# Laws of the composition of annular diagrams

Composition is associative in the diagrams and in the numbers of erased circles, the radial
diagram is a unit, reflection reverses composites, and Dehn twists can be moved out of a
composite.

## Main results

* `AnnularTL.Diagram.comp_assoc`, `AnnularTL.Diagram.circles_assoc`.
* `AnnularTL.Diagram.id_comp`, `AnnularTL.Diagram.comp_id`.
* `AnnularTL.Diagram.adjoint_comp`, `AnnularTL.Diagram.circles_adjoint`.
* `AnnularTL.Diagram.LooselyEquivalent.comp`.
-/

namespace AnnularTL

open Sum

namespace Winding

variable {n p s : ℕ}

/-- A diagram is determined by its windings and its number of closed curves. -/
theorem diagram_ext {D D' : Diagram n p} (h : wind D = wind D') (hl : D.loops = D'.loops) :
    D = D' := by
  refine Diagram.ext (funext fun b => ?_) hl
  rw [← lift_split b, arc_lift, arc_lift, h]

/-- The windings of a composite are the glued windings. -/
theorem wind_comp (E : Diagram p s) (D : Diagram n p) :
    wind (E.comp D) = (glue (wind D) (wind E)).1 := by
  funext x
  show split (Gluing.arc E D (lift 0 x)) = _
  rw [arc_eq, split_lift, zero_add]

/-- A gluing does not depend on the order within a pair. -/
theorem glueStep_symm {W : Type*} [DecidableEq W] {σ : W → W × ℤ} {S : Set W}
    (h : IsPartial σ S) {c e : ℕ} {y y' : W} (hne : y ≠ y') :
    glueStep (σ, c, e) (y', y) = glueStep (σ, c, e) (y, y') := by
  have h1 := h.symm y
  have h2 := h.symm y'
  refine Prod.ext (funext fun z => ?_) ?_
  · have h3 := h.symm z
    simp only [glueStep, glueArc]
    grind
  · simp only [glueStep]
    grind

/-- Gluing a list of pairs does not depend on the order within the pairs. -/
theorem glueList_symm {W : Type*} [DecidableEq W] (l : List (W × W)) :
    ∀ {σ : W → W × ℤ} {S : Set W}, IsPartial σ S → (ends l).Nodup → (∀ x ∈ ends l, x ∉ S) →
      ∀ c e, glueList (σ, c, e) (l.map Prod.swap) = glueList (σ, c, e) l := by
  induction l with
  | nil => intros; rfl
  | cons a l ih =>
    intro σ S h hl hS c e
    obtain ⟨y, y'⟩ := a
    simp only [ends_cons, List.nodup_cons, List.mem_cons, not_or, forall_eq_or_imp] at hl hS
    rw [List.map_cons, glueList_cons, glueList_cons, Prod.swap_prod_mk, glueStep_symm h hl.1.1]
    exact ih (h.glueArc hS.1 hS.2.1 hl.1.1) hl.2.2 (fun x hx => by
      simp only [Set.mem_insert_iff, not_or]
      exact ⟨fun e => hl.1.2 (e ▸ hx), fun e => hl.2.1 (e ▸ hx), hS.2.2 x hx⟩) _ _

/-- The pairing with windings in which the two circles have changed places. -/
def flipped (a : Fin n ⊕ Fin p → (Fin n ⊕ Fin p) × ℤ) (x : Fin p ⊕ Fin n) :
    (Fin p ⊕ Fin n) × ℤ :=
  pushArc Sum.swap (a x.swap)

/-- The windings of a reflected diagram. -/
theorem wind_adjoint (D : Diagram n p) : wind D.adjoint = flipped (wind D) := by
  funext x
  show split (D.arc (lift 0 x).swap).swap = _
  rw [show (lift 0 x).swap = lift 0 x.swap by rcases x with x | x <;> rfl, arc_lift, zero_add]
  generalize hv : wind D x.swap = v
  obtain ⟨v | v, w⟩ := v <;> simp [flipped, hv, pushArc, lift, split]

/-- Gluing the reflected windings in the other order reflects the glued windings. -/
theorem glue_flipped {a : Fin n ⊕ Fin p → (Fin n ⊕ Fin p) × ℤ}
    {b : Fin p ⊕ Fin s → (Fin p ⊕ Fin s) × ℤ} (ha : IsPartial a ∅) (hb : IsPartial b ∅) :
    glue (flipped b) (flipped a) = (flipped (glue a b).1, (glue a b).2) := by
  let g : (Fin n ⊕ Fin p) ⊕ (Fin p ⊕ Fin s) → (Fin s ⊕ Fin p) ⊕ (Fin p ⊕ Fin n) :=
    Sum.elim (fun u => inr u.swap) (fun u => inl u.swap)
  have hg : Function.Injective g := by
    rintro (u | u) (u' | u') h <;> simpa [g, Sum.swap_leftInverse.injective.eq_iff] using h
  have hc : ∀ v, joinArcs (flipped b) (flipped a) (g v) = pushArc g (joinArcs a b v) := by
    rintro (u | u) <;> simp [g, joinArcs, flipped, pushArc]
  obtain ⟨h1, h2, -⟩ := glueList_map hg hc (midPairs n p s) 0 0
  have hl : (midPairs n p s).map (Prod.map g g) = (midPairs s p n).map Prod.swap := by
    simp [midPairs, g, Function.comp_def]
  rw [hl] at h1 h2
  have hfb : IsPartial (flipped b) ∅ := by
    refine ⟨fun x => ?_, fun x => ?_⟩
    · simp [flipped, pushArc, hb.symm]
    · simp only [flipped, pushArc, Set.mem_empty_iff_false, iff_false]
      intro h
      exact Set.notMem_empty _ ((hb.fixed x.swap).1 (by simpa using congrArg Sum.swap h))
  have hfa : IsPartial (flipped a) ∅ := by
    refine ⟨fun x => ?_, fun x => ?_⟩
    · simp [flipped, pushArc, ha.symm]
    · simp only [flipped, pushArc, Set.mem_empty_iff_false, iff_false]
      intro h
      exact Set.notMem_empty _ ((ha.fixed x.swap).1 (by simpa using congrArg Sum.swap h))
  rw [glueList_symm _ (isPartial_joinArcs hfb hfa) nodup_ends_midPairs (fun x _ => by simp)]
    at h1 h2
  refine Prod.ext (funext fun x => ?_) h2
  have e := h1 (Sum.map inl inr x.swap)
  rw [show g (Sum.map inl inr x.swap) = Sum.map inl inr x by rcases x with x | x <;> rfl,
    glue_spec ha hb, glue_spec hfb hfa] at e
  simp only [pushArc, flipped, Prod.ext_iff] at e ⊢
  refine ⟨?_, e.2⟩
  have e1 := e.1
  revert e1
  rcases ((glue (flipped b) (flipped a)).1 x).1 with t | t <;>
    rcases ((glue a b).1 x.swap).1 with t' | t' <;> simp [g]

/-- A change of the periods of the points: the winding of a curve changes by the difference at
its two ends. -/
def regauge {W : Type*} (χ : W → ℤ) (σ : W → W × ℤ) (x : W) : W × ℤ :=
  ((σ x).1, (σ x).2 + χ (σ x).1 - χ x)

/-- Gluing commutes with a change of periods that is the same at the points of each pair. -/
theorem glueList_regauge {W : Type*} [DecidableEq W] (χ : W → ℤ) (l : List (W × W))
    (hχ : ∀ yy ∈ l, χ yy.1 = χ yy.2) : ∀ (σ : W → W × ℤ) (c e : ℕ),
      glueList (regauge χ σ, c, e) l =
        (regauge χ (glueList (σ, c, e) l).1, (glueList (σ, c, e) l).2) := by
  induction l with
  | nil => intros; rfl
  | cons a l ih =>
    intro σ c e
    have h := hχ a (by simp)
    have hstep : glueStep (regauge χ σ, c, e) a =
        (regauge χ (glueStep (σ, c, e) a).1, (glueStep (σ, c, e) a).2) := by
      refine Prod.ext (funext fun z => ?_) ?_
      · simp only [glueStep, glueArc, regauge]
        grind
      · simp only [glueStep, regauge]
        split_ifs <;> simp_all
    rw [glueList_cons, glueList_cons, hstep]
    exact ih (fun yy hy => hχ yy (List.mem_cons_of_mem _ hy)) _ _ _

/-- Gluing commutes with changes of periods that agree on the middle circle. -/
theorem glue_regauge {a : Fin n ⊕ Fin p → (Fin n ⊕ Fin p) × ℤ}
    {b : Fin p ⊕ Fin s → (Fin p ⊕ Fin s) × ℤ} (ha : IsPartial a ∅) (hb : IsPartial b ∅)
    (χ : Fin n ⊕ Fin p → ℤ) (χ' : Fin p ⊕ Fin s → ℤ) (hχ : ∀ j, χ (inr j) = χ' (inl j)) :
    glue (regauge χ a) (regauge χ' b) =
      (regauge (Sum.elim (χ ∘ inl) (χ' ∘ inr)) (glue a b).1, (glue a b).2) := by
  have hj : joinArcs (regauge χ a) (regauge χ' b) = regauge (Sum.elim χ χ') (joinArcs a b) := by
    funext x
    rcases x with x | x <;> simp [joinArcs, regauge, pushArc]
  have h := glueList_regauge (Sum.elim χ χ') (midPairs n p s)
    (by simp [midPairs, hχ]) (joinArcs a b) 0 0
  refine Prod.ext (funext fun x => ?_) (by simp only [glue, hj, h])
  have hs := glue_spec ha hb x
  show pushArc _ ((glueList (joinArcs (regauge χ a) (regauge χ' b), 0, 0) (midPairs n p s)).1
    (Sum.map inl inr x)) = regauge _ (glue a b).1 x
  rw [hj, h]
  simp only [regauge, hs, pushArc]
  rcases x with x | x <;> rcases ((glue a b).1 _).1 with t | t <;> simp

/-- The windings of a twisted diagram. -/
theorem wind_twist (c : ℤ) (D : Diagram n p) :
    wind (D.twist c) = regauge (Sum.elim (fun _ => -c) fun _ => 0) (wind D) := by
  funext x
  show split ((D.arc ((lift 0 x).shiftInner (c * n))).shiftInner (-(c * n))) = _
  obtain ⟨v, w, hv⟩ : ∃ v w, wind D x = (v, w) := ⟨_, _, rfl⟩
  have e : (lift 0 x).shiftInner (c * n) = lift (Sum.elim (fun _ => c) (fun _ => 0) x) x := by
    rcases x with x | x <;>
      simp [lift, Boundary.shiftInner, Point.shift_mul_eq_translate, Point.translate]
  have hneg : ∀ u : Point n, u.shift (-(c * n)) = u.translate (-c) := fun u => by
    rw [← neg_mul, Point.shift_mul_eq_translate]
  rw [e, arc_lift, hv]
  rcases x with x | x <;> rcases v with v | v <;>
    simp [lift, Boundary.shiftInner, hneg, Point.translate, split, regauge, hv] <;> ring

/-- A change of periods by the same amount everywhere changes nothing. -/
theorem regauge_add_const {W : Type*} (χ : W → ℤ) (a : ℤ) (σ : W → W × ℤ) :
    regauge (fun x => χ x + a) σ = regauge χ σ :=
  funext fun x => by simp only [regauge]; congr 1; ring

/-- A change of periods by zero changes nothing. -/
theorem regauge_zero {W : Type*} (σ : W → W × ℤ) : regauge (fun _ => 0) σ = σ :=
  funext fun x => by simp [regauge]

end Winding

namespace Diagram

open Winding

variable {n p s q : ℕ}

/-- Composition of annular diagrams is associative. -/
theorem comp_assoc (F : Diagram s q) (E : Diagram p s) (D : Diagram n p) :
    (F.comp E).comp D = F.comp (E.comp D) := by
  obtain ⟨h1, h2⟩ := glue_assoc (isPartial_wind D) (isPartial_wind E) (isPartial_wind F)
  refine diagram_ext ?_ ?_
  · rw [wind_comp, wind_comp, wind_comp, wind_comp, h1]
  · rw [← wind_comp E D, ← wind_comp F E, circles_eq, circles_eq, circles_eq, circles_eq] at h2
    have := congrArg Prod.snd h2
    simp only [Prod.snd_add] at this
    simp only [Diagram.comp] at this ⊢
    omega

/-- The numbers of erased circles in the two ways of composing three diagrams agree. -/
theorem circles_assoc (F : Diagram s q) (E : Diagram p s) (D : Diagram n p) :
    E.circles D + F.circles (E.comp D) = F.circles E + (F.comp E).circles D := by
  obtain ⟨-, h2⟩ := glue_assoc (isPartial_wind D) (isPartial_wind E) (isPartial_wind F)
  rw [← wind_comp E D, ← wind_comp F E, circles_eq, circles_eq, circles_eq, circles_eq] at h2
  exact congrArg Prod.fst h2

/-- Reflection reverses composites. -/
theorem adjoint_comp (E : Diagram p s) (D : Diagram n p) :
    (E.comp D).adjoint = D.adjoint.comp E.adjoint := by
  have h := glue_flipped (isPartial_wind D) (isPartial_wind E)
  refine diagram_ext ?_ ?_
  · rw [wind_adjoint, wind_comp, wind_comp, wind_adjoint, wind_adjoint, h]
  · rw [← wind_adjoint, ← wind_adjoint, circles_eq] at h
    have h' := congrArg (fun z => z.2.2) h
    rw [circles_eq] at h'
    simp only [Diagram.comp, Diagram.adjoint] at h' ⊢
    omega

/-- Reflection keeps the number of erased circles. -/
theorem circles_adjoint (E : Diagram p s) (D : Diagram n p) :
    D.adjoint.circles E.adjoint = E.circles D := by
  have h := congrArg (fun z => z.2) (glue_flipped (isPartial_wind D) (isPartial_wind E))
  simp only [← wind_adjoint, circles_eq, Prod.ext_iff] at h
  exact h.1

/-- Reflecting twice gives the diagram back. -/
theorem adjoint_adjoint (D : Diagram n p) : D.adjoint.adjoint = D := by
  refine Diagram.ext (funext fun x => ?_) rfl
  simp [Diagram.adjoint]

/-- The radial diagram is its own reflection. -/
theorem adjoint_id (n : ℕ) : (Diagram.id n).adjoint = Diagram.id n := by
  refine Diagram.ext (funext fun x => ?_) rfl
  simp [Diagram.adjoint, Diagram.id]

/-- Curves through the radial diagram on the outside pass straight on. -/
theorem walk_id_inr (D : Diagram n p) (u : Point p) :
    Gluing.walk (Diagram.id p) D 1 (Sum.inr (u, true)) = Sum.inl (Sum.inr u) := rfl

/-- The radial diagram is a left unit, and erases no circle. -/
theorem id_comp' (D : Diagram n p) :
    (Diagram.id p).comp D = D ∧ (Diagram.id p).circles D = 0 := by
  have hopen : ∀ i : Fin p, ¬ Gluing.IsClosedAt (Diagram.id p) D i := fun i h => by
    rw [Gluing.IsClosedAt, walk_eq_of_inl _ _ (walk_id_inr D (0, i))] at h
    simp at h
  have he : Gluing.essentialCircles (Diagram.id p) D = 0 := by
    simp [Gluing.essentialCircles, hopen]
  refine ⟨Diagram.ext (funext fun x => ?_) (by
    show D.loops + 0 + Gluing.essentialCircles (Diagram.id p) D = D.loops
    rw [he]; rfl), ?_⟩
  · show Gluing.arc (Diagram.id p) D x = D.arc x
    rcases x with b | t
    · rcases hb : D.arc (Sum.inl b) with b' | v
      · have hs : Gluing.start (Diagram.id p) D (Sum.inl b) = Sum.inl (Sum.inl b') := by
          simp [Gluing.start, hb]
        rw [Gluing.arc, hs, walk_inl]; rfl
      · have hs : Gluing.start (Diagram.id p) D (Sum.inl b) = Sum.inr (v, true) := by
          simp [Gluing.start, hb]
        rw [Gluing.arc, hs, walk_eq_of_inl _ _ (walk_id_inr D v)]; rfl
    · have hs : Gluing.start (Diagram.id p) D (Sum.inr t) = Sum.inr (t, false) := rfl
      rcases hb : D.arc (Sum.inr t) with b' | v
      · have h1 : Gluing.walk (Diagram.id p) D 1 (Sum.inr (t, false)) =
            Sum.inl (Sum.inl b') := by
          simp [Gluing.walk, Gluing.step, hb]
        rw [Gluing.arc, hs, walk_eq_of_inl _ _ h1]; rfl
      · have h1 : Gluing.walk (Diagram.id p) D (1 + 1) (Sum.inr (t, false)) =
            Sum.inl (Sum.inr v) := by
          rw [walk_succ_inr]
          simp [Gluing.walk, Gluing.step, hb, Diagram.id]
        rw [Gluing.arc, hs, walk_eq_of_inl _ _ h1]; rfl
  · simp [Diagram.circles, Gluing.contractibleCircles, hopen]

/-- The radial diagram is a left unit. -/
theorem id_comp (D : Diagram n p) : (Diagram.id p).comp D = D :=
  (id_comp' D).1

/-- Composing with the radial diagram on the outside erases no circle. -/
theorem circles_id_left (D : Diagram n p) : (Diagram.id p).circles D = 0 :=
  (id_comp' D).2

/-- The radial diagram is a right unit. -/
theorem comp_id (D : Diagram n p) : D.comp (Diagram.id n) = D := by
  have h := congrArg Diagram.adjoint (id_comp D.adjoint)
  rwa [adjoint_comp, adjoint_adjoint, adjoint_id] at h

/-- Composing with the radial diagram on the inside erases no circle. -/
theorem circles_id_right (D : Diagram n p) : D.circles (Diagram.id n) = 0 := by
  have h := circles_adjoint D (Diagram.id n)
  rw [adjoint_id, circles_id_left] at h
  exact h.symm

/-- A Dehn twist of the inner diagram is a Dehn twist of the composite. -/
theorem comp_twist (E : Diagram p s) (D : Diagram n p) (c : ℤ) :
    E.comp (D.twist c) = (E.comp D).twist c ∧ E.circles (D.twist c) = E.circles D := by
  have h := glue_regauge (isPartial_wind D) (isPartial_wind E)
    (Sum.elim (fun _ => -c) fun _ => 0) (fun _ => 0) (fun _ => rfl)
  rw [regauge_zero, ← wind_twist] at h
  have h2 := congrArg Prod.snd h
  rw [circles_eq, circles_eq] at h2
  simp only [Prod.ext_iff] at h2
  refine ⟨diagram_ext ?_ ?_, h2.1⟩
  · rw [wind_comp, h, wind_twist, wind_comp]
    show regauge _ _ = regauge _ _
    congr 1
  · simp only [Diagram.comp, Diagram.twist, Diagram.shiftInner] at h2 ⊢
    omega

/-- A Dehn twist of the outer diagram is a Dehn twist of the composite. -/
theorem twist_comp (E : Diagram p s) (D : Diagram n p) (c : ℤ) :
    (E.twist c).comp D = (E.comp D).twist c ∧ (E.twist c).circles D = E.circles D := by
  have h := glue_regauge (isPartial_wind D) (isPartial_wind E)
    (fun _ => 0) (fun x => Sum.elim (fun _ => -c) (fun _ => 0) x + c)
    (fun _ => by simp)
  rw [regauge_zero, regauge_add_const, ← wind_twist] at h
  have h2 := congrArg Prod.snd h
  rw [circles_eq, circles_eq] at h2
  simp only [Prod.ext_iff] at h2
  refine ⟨diagram_ext ?_ ?_, h2.1⟩
  · rw [wind_comp, h, wind_twist, wind_comp]
    show regauge _ _ = regauge _ _
    rw [← regauge_add_const (Sum.elim (fun _ : Fin n => -c) fun _ : Fin s => 0) c]
    congr 1
    funext x
    rcases x with x | x <;> simp
  · simp only [Diagram.comp, Diagram.twist, Diagram.shiftInner] at h2 ⊢
    omega

/-- No whole turn changes nothing. -/
theorem twist_zero (D : Diagram n p) : D.twist 0 = D := by
  refine diagram_ext ?_ rfl
  rw [wind_twist]
  conv_rhs => rw [← regauge_zero (wind D)]
  congr 1
  funext x
  rcases x with x | x <;> simp

/-- Whole turns add up. -/
theorem twist_twist (a b : ℤ) (D : Diagram n p) : (D.twist a).twist b = D.twist (a + b) := by
  refine diagram_ext ?_ rfl
  rw [wind_twist, wind_twist, wind_twist]
  funext x
  simp only [regauge]
  generalize wind D x = v
  rcases x with x | x <;> obtain ⟨v | v, w⟩ := v <;> simp <;> ring

/-- The reflection of a twisted diagram is the twisted reflection, turned the other way. -/
theorem adjoint_twist (c : ℤ) (D : Diagram n p) : (D.twist c).adjoint = D.adjoint.twist (-c) := by
  refine diagram_ext ?_ rfl
  rw [wind_adjoint, wind_twist, wind_twist, wind_adjoint]
  funext x
  rcases x with x | x <;> simp only [flipped, regauge, pushArc, Sum.swap_inl, Sum.swap_inr] <;>
    rcases (wind D _).1 with v | v <;> simp <;> ring

/-- Every diagram is loosely equivalent to itself. -/
theorem LooselyEquivalent.refl (D : Diagram n p) : D.LooselyEquivalent D :=
  ⟨0, D.twist_zero⟩

/-- Loose equivalence is symmetric. -/
theorem LooselyEquivalent.symm {D D' : Diagram n p} (h : D.LooselyEquivalent D') :
    D'.LooselyEquivalent D := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨-c, by rw [twist_twist, add_neg_cancel, twist_zero]⟩

/-- Loose equivalence is transitive. -/
theorem LooselyEquivalent.trans {D D' D'' : Diagram n p} (h : D.LooselyEquivalent D')
    (h' : D'.LooselyEquivalent D'') : D.LooselyEquivalent D'' := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨c', rfl⟩ := h'
  exact ⟨c + c', (twist_twist c c' D).symm⟩

/-- Composites of loosely equivalent diagrams are loosely equivalent and erase as many
circles. -/
theorem LooselyEquivalent.comp {E E' : Diagram p s} {D D' : Diagram n p}
    (hE : E.LooselyEquivalent E') (hD : D.LooselyEquivalent D') :
    (E.comp D).LooselyEquivalent (E'.comp D') ∧ E'.circles D' = E.circles D := by
  obtain ⟨a, rfl⟩ := hE
  obtain ⟨b, rfl⟩ := hD
  obtain ⟨h1, h2⟩ := twist_comp E (D.twist b) a
  obtain ⟨h3, h4⟩ := comp_twist E D b
  exact ⟨⟨b + a, by rw [h1, h3, twist_twist]⟩, by rw [h2, h4]⟩

/-- Reflections of loosely equivalent diagrams are loosely equivalent. -/
theorem LooselyEquivalent.adjoint {D D' : Diagram n p} (h : D.LooselyEquivalent D') :
    D.adjoint.LooselyEquivalent D'.adjoint := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨-c, (adjoint_twist c D).symm⟩

end Diagram

end AnnularTL
