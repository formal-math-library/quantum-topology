/-
Renumbering, reversal and isotopy of marked diagrams: the laws used by the proof of Reidemeister's
theorem for marked diagrams on a surface.
-/
import Canon.Lemmas.Diagram.MarkedChart
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants
import Canon.Lemmas.Knot.SmoothAmbientIsotopic
import Canon.Lemmas.Skein.MarkedReidemeister.TaitChain

/-!
# Renumbering, reversal and isotopy of marked diagrams

An isotopy of marked diagrams (`Diagram.MarkedDiagram.IsotopicVia`) is an isotopy which keeps
the numbering and the directions of the curves (`Diagram.MarkedDiagram.OrientedIsotopic`) onto
the second diagram renumbered and with some of its components reversed
(`Diagram.MarkedDiagram.isotopicVia_iff`).  So the laws of isotopies follow from the laws of
renumbering and reversal and from the fact that the isotopies which keep the numbering and the
directions can be composed, renumbered and reversed.

## Main results

* `Diagram.MarkedDiagram.reindex_refl'`, `Diagram.MarkedDiagram.reindex_reindex'`,
  `Diagram.MarkedDiagram.reorient_false'`, `Diagram.MarkedDiagram.reindex_reorient'`,
  `Diagram.MarkedDiagram.reorient_reorient_xor`, `Diagram.MarkedDiagram.reorient_reorient'`,
  `Diagram.MarkedDiagram.reorient_reindex_symm_reorient_reindex`: the laws of renumbering and
  reversal.
* `Diagram.MarkedDiagram.OrientedIsotopic.trans`, `Diagram.MarkedDiagram.OrientedIsotopic.reindex`,
  `Diagram.MarkedDiagram.OrientedIsotopic.reorient`.
* `Diagram.MarkedDiagram.isotopicVia_reindex'`, `Diagram.MarkedDiagram.isotopicVia_reorient'`,
  `Diagram.MarkedDiagram.IsotopicVia.trans'`, `Diagram.MarkedDiagram.IsotopicVia.of_reorient`.
* `Diagram.MarkedDiagram.MoveEquivalentVia.trans'`: sequences of isotopies and moves compose.
* `Diagram.MarkedDiagram.tait_reindex'`, `Diagram.MarkedDiagram.tait_reorient'`: the Tait numbers
  follow the renumbering and do not depend on the directions.

The primed statements are also proved among the tests of the definitions, which the library
files do not import.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace MarkedDiagram

open PlaneDiagram (flipParam)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {l m n n' n'' : ℕ}

/-! ### Renumbering -/

/-- Renumbering along the identity does nothing. -/
theorem reindex_refl' (D : MarkedDiagram J F n) : D.reindex (Equiv.refl (Fin n)) = D :=
  ext (fun _ _ => rfl) fun _ _ => Iff.rfl

/-- Renumbering twice is renumbering along the composite. -/
theorem reindex_reindex' (D : MarkedDiagram J F n) (e : Fin m ≃ Fin n) (e' : Fin l ≃ Fin m) :
    (D.reindex e).reindex e' = D.reindex (e'.trans e) :=
  ext (fun _ _ => rfl) fun _ _ => Iff.rfl

/-- The vertices of a renumbered diagram are the vertices of the diagram. -/
theorem reindex_vertex_iff (D : MarkedDiagram J F n) (e : Fin m ≃ Fin n) (i : Fin m) (s : ℝ) :
    (∃ k u, D.reindex e i s = D.reindex e k u ∧ ¬ SameParam i k s u) ↔
      ∃ k u, D (e i) s = D k u ∧ ¬ SameParam (e i) k s u := by
  refine ⟨fun ⟨k, u, h, hne⟩ => ⟨e k, u, h, fun h' => hne ⟨e.injective h'.1, h'.2⟩⟩,
    fun ⟨k, u, h, hne⟩ => ⟨e.symm k, u, ?_, fun h' => hne ⟨?_, h'.2⟩⟩⟩
  · show D (e i) s = D (e (e.symm k)) u
    rw [e.apply_symm_apply]
    exact h
  · rw [h'.1, e.apply_symm_apply]

/-- The Tait numbers follow the renumbering of the components. -/
theorem tait_reindex' (D : MarkedDiagram J F n) (e : Fin m ≃ Fin n) (i : Fin m) :
    (D.reindex e).tait i = D.tait (e i) := by
  classical
  have hs : ∀ s t : ℝ, SameParam i i s t ↔ SameParam (e i) (e i) s t := fun s t =>
    and_congr (iff_of_true rfl rfl) Iff.rfl
  unfold tait
  refine finsum_congr fun x => ?_
  unfold selfSign
  exact if_congr (exists₂_congr fun s t => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_left' (not_congr (hs s t))) rfl
    (if_congr (exists₂_congr fun s t => and_congr_right fun _ => and_congr_right fun _ =>
      not_congr (hs s t)) rfl rfl)

/-! ### Reversal -/

/-- The marks of a diagram with reversed components: at the parameter of a vertex, the mark of
the diagram at the corresponding parameter, negated on the reversed components. -/
theorem reorient_isAhead_iff (D : MarkedDiagram J F n) (ε : Fin n → Bool) (i : Fin n) (s : ℝ) :
    (D.reorient ε).IsAhead i s ↔
      (∃ k u, D i (flipParam (ε i) s) = D k u ∧ ¬ SameParam i k (flipParam (ε i) s) u) ∧
        (D.IsAhead i (flipParam (ε i) s) ↔ ε i = false) :=
  Iff.rfl

/-- The vertices of a diagram with reversed components are the vertices of the diagram, at the
corresponding parameters. -/
theorem reorient_vertex_iff (D : MarkedDiagram J F n) (ε : Fin n → Bool) (i : Fin n) (s : ℝ) :
    (∃ k u, D.reorient ε i s = D.reorient ε k u ∧ ¬ SameParam i k s u) ↔
      ∃ k u, D i (flipParam (ε i) s) = D k u ∧ ¬ SameParam i k (flipParam (ε i) s) u := by
  refine ⟨fun ⟨k, u, h, hne⟩ => ⟨k, flipParam (ε k) u, h, fun h' =>
      hne ((PlaneDiagram.sameParam_flipParam ε).1 h')⟩,
    fun ⟨k, u, h, hne⟩ => ⟨k, flipParam (ε k) u, ?_, fun h' => hne ?_⟩⟩
  · show D i (flipParam (ε i) s) = D k (flipParam (ε k) (flipParam (ε k) u))
    rw [PlaneDiagram.flipParam_involutive]
    exact h
  · have h2 := (PlaneDiagram.sameParam_flipParam ε).2 h'
    rwa [PlaneDiagram.flipParam_involutive] at h2

/-- Reversing no component does nothing. -/
theorem reorient_false' (D : MarkedDiagram J F n) : (D.reorient fun _ => false) = D :=
  ext (fun _ _ => rfl) fun _ _ =>
    ⟨fun h => h.2.2 rfl, fun h => ⟨D.isAhead_crossing h, fun _ => rfl, fun _ => h⟩⟩

/-- Renumbering and reversal commute: the reversed diagram renumbered along `e` is the
renumbered diagram with the components reversed whose old numbers were to be reversed. -/
theorem reindex_reorient' (D : MarkedDiagram J F n) (e : Fin m ≃ Fin n) (ε : Fin n → Bool) :
    (D.reorient ε).reindex e = (D.reindex e).reorient fun i => ε (e i) :=
  ext (fun _ _ => rfl) fun i t =>
    and_congr_left fun _ => (reindex_vertex_iff D e i (flipParam (ε (e i)) t)).symm

/-- Two reversals one after the other reverse the components which exactly one of them
reverses. -/
theorem reorient_reorient_xor (D : MarkedDiagram J F n) (ε ε' : Fin n → Bool) :
    (D.reorient ε).reorient ε' = D.reorient fun i => xor (ε i) (ε' i) := by
  have hflip : ∀ (a b : Bool) (t : ℝ), flipParam a (flipParam b t) = flipParam (xor a b) t := by
    intro a b t
    cases a <;> cases b <;> simp [flipParam]
  have key : ∀ (V A : Prop) (a b : Bool),
      (V ∧ ((V ∧ (A ↔ a = false)) ↔ b = false)) ↔ (V ∧ (A ↔ xor a b = false)) := by
    intro V A a b
    cases a <;> cases b <;> simp <;> tauto
  refine ext (fun i t => ?_) fun i t => ?_
  · show D i (flipParam (ε i) (flipParam (ε' i) t)) = D i (flipParam (xor (ε i) (ε' i)) t)
    rw [hflip]
  · rw [reorient_isAhead_iff, reorient_vertex_iff, reorient_isAhead_iff, reorient_isAhead_iff,
      hflip]
    exact key _ _ _ _

/-- Reversal is an involution. -/
theorem reorient_reorient' (D : MarkedDiagram J F n) (ε : Fin n → Bool) :
    (D.reorient ε).reorient ε = D := by
  rw [reorient_reorient_xor]
  have h : (fun i => xor (ε i) (ε i)) = fun _ => false := funext fun i => Bool.xor_self (ε i)
  rw [h, reorient_false']

/-- Renumbering and reversing a diagram, then numbering it back and reversing the same
components again, gives the diagram back. -/
theorem reorient_reindex_symm_reorient_reindex (D : MarkedDiagram J F n') (e : Fin n ≃ Fin n')
    (ε : Fin n → Bool) :
    (((D.reindex e).reorient ε).reindex e.symm).reorient (fun j => ε (e.symm j)) = D := by
  rw [reindex_reorient', reindex_reindex', Equiv.symm_trans_self, reindex_refl',
    reorient_reorient']

/-- At a vertex which a component passes twice, the two marks of the diagram with reversed
components agree exactly if the two marks of the diagram do. -/
theorem reorient_isAhead_iff_isAhead (D : MarkedDiagram J F n) (ε : Fin n → Bool) {i : Fin n}
    {s t : ℝ} (h : D i (flipParam (ε i) s) = D i (flipParam (ε i) t)) :
    ((D.reorient ε).IsAhead i s ↔ (D.reorient ε).IsAhead i t) ↔
      (D.IsAhead i (flipParam (ε i) s) ↔ D.IsAhead i (flipParam (ε i) t)) := by
  by_cases hst : SameParam i i (flipParam (ε i) s) (flipParam (ε i) t)
  · exact iff_of_true
      ((D.reorient ε).isAhead_iff_of_sameParam ((PlaneDiagram.sameParam_flipParam ε).1 hst))
      (D.isAhead_iff_of_sameParam hst)
  · rw [reorient_isAhead_iff, reorient_isAhead_iff,
      and_iff_right (⟨i, _, h, hst⟩ : ∃ k u, D i (flipParam (ε i) s) = D k u ∧
        ¬ SameParam i k (flipParam (ε i) s) u),
      and_iff_right (⟨i, _, h.symm, fun h' => hst h'.symm⟩ :
        ∃ k u, D i (flipParam (ε i) t) = D k u ∧ ¬ SameParam i k (flipParam (ε i) t) u)]
    tauto

/-- The Tait numbers do not depend on the directions of the components. -/
theorem tait_reorient' (D : MarkedDiagram J F n) (ε : Fin n → Bool) (i : Fin n) :
    (D.reorient ε).tait i = D.tait i := by
  have hinv : ∀ x : ℝ, flipParam (ε i) (flipParam (ε i) x) = x :=
    PlaneDiagram.flipParam_involutive (ε i)
  rw [← mixedTait_self, ← mixedTait_self]
  refine finsum_congr fun P =>
    mixedSign_eq_of_forall_exists (fun s t hs ht => ?_) (fun s t hs ht => ?_)
  · exact ⟨flipParam (ε i) s, flipParam (ε i) t, hs, ht, (PlaneDiagram.sameParam_flipParam ε).1,
      (reorient_isAhead_iff_isAhead D ε (hs.trans ht.symm)).1⟩
  · have hs' : D i (flipParam (ε i) (flipParam (ε i) s)) = P := by rw [hinv, hs]
    have ht' : D i (flipParam (ε i) (flipParam (ε i) t)) = P := by rw [hinv, ht]
    refine ⟨flipParam (ε i) s, flipParam (ε i) t, hs', ht',
      (PlaneDiagram.sameParam_flipParam ε).1, fun hiff => ?_⟩
    refine (reorient_isAhead_iff_isAhead D ε (hs'.trans ht'.symm)).2 ?_
    rw [hinv, hinv]
    exact hiff

/-! ### Isotopies which keep the numbering and the directions -/

/-- A diffeomorphism of the surface and changes of parameter carry vertices to vertices: if the
curves of `D'` are the images of the reparametrised curves of `D` under the end of an isotopy,
then the point at the parameter `s` of the `i`-th curve of `D'` is a vertex exactly if the
point at the parameter `φ i s` of the `i`-th curve of `D` is one. -/
theorem vertex_iff_of_smoothAmbientIsotopic {D D' : MarkedDiagram J F n} {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ i, IsCircleReparam (φ i))
    (hiso : Knot.SmoothAmbientIsotopic J (fun x : Fin n × ℝ => D x.1 (φ x.1 x.2))
      (fun x : Fin n × ℝ => D' x.1 x.2)) (i : Fin n) (s : ℝ) :
    (∃ k u, D' i s = D' k u ∧ ¬ SameParam i k s u) ↔
      ∃ k u, D i (φ i s) = D k u ∧ ¬ SameParam i k (φ i s) u := by
  have key : ∀ (k : Fin n) (u : ℝ), D' i s = D' k u ↔ D i (φ i s) = D k (φ k u) :=
    fun k u => hiso.apply_eq_iff (x := (i, s)) (y := (k, u))
  refine ⟨fun ⟨k, u, h, hne⟩ => ⟨k, φ k u, (key k u).1 h, fun h' =>
    hne ((sameParam_reparam_iff hφ).1 h')⟩, fun ⟨k, u, h, hne⟩ => ?_⟩
  obtain ⟨u', rfl⟩ := (hφ k).surjective u
  exact ⟨k, u', (key k u').2 h, fun h' => hne ((sameParam_reparam_iff hφ).2 h')⟩

/-- Isotopies which keep the numbering and the directions of the curves can be composed. -/
theorem OrientedIsotopic.trans {D D' D'' : MarkedDiagram J F n} (h : D.OrientedIsotopic D')
    (h' : D'.OrientedIsotopic D'') : D.OrientedIsotopic D'' := by
  obtain ⟨φ, hφ, hiso, hmark⟩ := h
  obtain ⟨φ', hφ', hiso', hmark'⟩ := h'
  exact ⟨fun i => φ i ∘ φ' i, fun i => (hφ i).comp (hφ' i),
    (hiso.comp_right fun x : Fin n × ℝ => (x.1, φ' x.1 x.2)).trans hiso',
    fun i t => (hmark' i t).trans (hmark i (φ' i t))⟩

/-- An isotopy which keeps the numbering and the directions of the curves is one of the
renumbered diagrams. -/
theorem OrientedIsotopic.reindex {D D' : MarkedDiagram J F n} (h : D.OrientedIsotopic D')
    (e : Fin m ≃ Fin n) : (D.reindex e).OrientedIsotopic (D'.reindex e) := by
  obtain ⟨φ, hφ, hiso, hmark⟩ := h
  exact ⟨fun i => φ (e i), fun i => hφ (e i), hiso.comp_right fun x : Fin m × ℝ => (e x.1, x.2),
    fun i t => hmark (e i) t⟩

/-- An isotopy which keeps the numbering and the directions of the curves is one of the
diagrams with the same components reversed; along these the changes of parameter are
conjugated by the reversal of the circle. -/
theorem OrientedIsotopic.reorient {D D' : MarkedDiagram J F n} (h : D.OrientedIsotopic D')
    (ε : Fin n → Bool) : (D.reorient ε).OrientedIsotopic (D'.reorient ε) := by
  obtain ⟨φ, hφ, hiso, hmark⟩ := h
  refine ⟨fun i t => flipParam (ε i) (φ i (flipParam (ε i) t)), fun i => ?_, ?_, fun i t => ?_⟩
  · show IsCircleReparam fun t => flipParam (ε i) (φ i (flipParam (ε i) t))
    cases ε i
    · exact hφ i
    · exact (hφ i).neg_comp_neg
  · have h1 := hiso.comp_right fun x : Fin n × ℝ => (x.1, flipParam (ε x.1) x.2)
    have h2 : (fun x : Fin n × ℝ =>
        D.reorient ε x.1 (flipParam (ε x.1) (φ x.1 (flipParam (ε x.1) x.2)))) =
        (fun x : Fin n × ℝ => D x.1 (φ x.1 x.2)) ∘ fun x : Fin n × ℝ =>
          (x.1, flipParam (ε x.1) x.2) := by
      funext x
      show D x.1 (flipParam (ε x.1) (flipParam (ε x.1) (φ x.1 (flipParam (ε x.1) x.2)))) = _
      rw [PlaneDiagram.flipParam_involutive]
      rfl
    rw [h2]
    exact h1
  · rw [reorient_isAhead_iff, reorient_isAhead_iff, PlaneDiagram.flipParam_involutive,
      vertex_iff_of_smoothAmbientIsotopic hφ hiso, hmark]

/-! ### Isotopies -/

/-- An isotopy of marked diagrams is an isotopy which keeps the numbering and the directions of
the curves onto the second diagram, renumbered and with some components reversed. -/
theorem isotopicVia_iff {D : MarkedDiagram J F n} {D' : MarkedDiagram J F n'}
    {e : Fin n ≃ Fin n'} :
    D.IsotopicVia e D' ↔ ∃ ε : Fin n → Bool, D.OrientedIsotopic ((D'.reindex e).reorient ε) :=
  Iff.rfl

/-- On a Hausdorff smooth surface, a diagram with its components renumbered along `e` is carried
onto the diagram by the constant isotopy, the `i`-th component onto the `e i`-th. -/
theorem isotopicVia_reindex' [IsManifold J ∞ F] [T2Space F] (D : MarkedDiagram J F n')
    (e : Fin n ≃ Fin n') : (D.reindex e).IsotopicVia e D := by
  refine isotopicVia_iff.2 ⟨fun _ => false, ?_⟩
  rw [reorient_false']
  exact OrientedIsotopic.refl _

/-- A marked diagram on a Hausdorff smooth surface is isotopic to the diagram with some of its
components reversed, each component staying in place. -/
theorem isotopicVia_reorient' [IsManifold J ∞ F] [T2Space F] (D : MarkedDiagram J F n)
    (ε : Fin n → Bool) : D.IsotopicVia (Equiv.refl (Fin n)) (D.reorient ε) := by
  refine isotopicVia_iff.2 ⟨ε, ?_⟩
  rw [reindex_refl', reorient_reorient']
  exact OrientedIsotopic.refl _

/-- Isotopies can be composed, and the correspondences of components are composed. -/
theorem IsotopicVia.trans' {D : MarkedDiagram J F n} {D' : MarkedDiagram J F n'}
    {D'' : MarkedDiagram J F n''} {e : Fin n ≃ Fin n'} {e' : Fin n' ≃ Fin n''}
    (h : D.IsotopicVia e D') (h' : D'.IsotopicVia e' D'') : D.IsotopicVia (e.trans e') D'' := by
  obtain ⟨ε, h⟩ := isotopicVia_iff.1 h
  obtain ⟨ε', h'⟩ := isotopicVia_iff.1 h'
  have h2 := (h'.reindex e).reorient ε
  rw [reindex_reorient', reindex_reindex', reorient_reorient_xor] at h2
  exact isotopicVia_iff.2 ⟨_, h.trans h2⟩

/-- The diagrams have no directions: if an isotopy carries `D` onto `D'`, then an isotopy
carries `D` with some components reversed onto `D'`, with the same correspondence of
components. -/
theorem IsotopicVia.of_reorient {D : MarkedDiagram J F n} {D' : MarkedDiagram J F n'}
    {e : Fin n ≃ Fin n'} (h : D.IsotopicVia e D') (ε : Fin n → Bool) :
    (D.reorient ε).IsotopicVia e D' := by
  obtain ⟨_, _⟩ : IsManifold J ∞ F ∧ T2Space F := by
    obtain ⟨_, _, _, hiso, _⟩ := h
    exact ⟨hiso.isManifold, hiso.t2Space⟩
  have h0 := isotopicVia_reorient' (D.reorient ε) ε
  rw [reorient_reorient'] at h0
  have h1 := h0.trans' h
  rwa [Equiv.refl_trans] at h1

/-! ### Sequences of isotopies and moves -/

/-- Sequences of isotopies and moves can be put one after the other, and the correspondences of
components are composed. -/
theorem MoveEquivalentVia.trans' {D : MarkedDiagram J F n} {X : MarkedDiagram J F n'}
    {Y : MarkedDiagram J F n''} {e : Fin n ≃ Fin n'} {e' : Fin n' ≃ Fin n''}
    (h : D.MoveEquivalentVia e X) (h' : X.MoveEquivalentVia e' Y) :
    D.MoveEquivalentVia (e.trans e') Y := by
  induction h' with
  | refl => exact h
  | isotopy _ hiso ih => exact Equiv.trans_assoc e _ _ ▸ MoveEquivalentVia.isotopy ih hiso
  | move1 _ hm ih => exact MoveEquivalentVia.move1 ih hm
  | move2 _ hm ih => exact MoveEquivalentVia.move2 ih hm
  | move3 _ hm ih => exact MoveEquivalentVia.move3 ih hm

end MarkedDiagram

end Diagram
