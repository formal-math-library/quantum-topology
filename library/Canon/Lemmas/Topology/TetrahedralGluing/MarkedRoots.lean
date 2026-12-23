/-
Marked gluings as gluings with roots.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.FaceSubdivision
import Canon.Lemmas.Topology.TetrahedralGluing.RootedMoves

/-!
# Marks and roots

Marks that are the same across every glued face single out a set of vertices, the roots.  The four
moves keeping marks keep this property in both directions and carry the roots along.
-/

open Equiv

namespace TetrahedralGluing

/-- The vertices at marked corners. -/
def markRoots {σ : Type} (K : TetrahedralGluing σ) (m : σ × Fin 4 → Prop) : Set K.EndPair :=
  {v | ∃ c, m c ∧ K.cornerClass c = v}

/-- Marks are the same across glued faces exactly when identified end pairs start alike. -/
theorem respectsGluing_iff {σ : Type} {K : TetrahedralGluing σ} {m : σ × Fin 4 → Prop} :
    K.RespectsGluing m ↔
      ∀ x y, K.PairGlued x y → (m (x.1, x.2.1) ↔ m (y.1, y.2.1)) := by
  refine ⟨fun h x y hxy => ?_, fun h t a c hac => (h (t, c, c) _ ⟨a, hac, hac, rfl⟩).symm⟩
  obtain ⟨a, hi, -, rfl⟩ := hxy
  exact (h _ a _ hi).symm

/-- All corners marked: every vertex is a root. -/
theorem markRoots_true {σ : Type} (K : TetrahedralGluing σ) :
    markRoots K (fun _ => True) = {v | K.tail v = v} := by
  ext v
  refine ⟨fun ⟨c, _, h⟩ => h ▸ K.tail_cornerClass c, fun h => ?_⟩
  obtain ⟨c, hc⟩ := exists_cornerClass h
  exact ⟨c, trivial, hc⟩

/-- With respected marks a corner is at a root exactly when it is marked. -/
theorem cornerClass_mem_markRoots_iff {σ : Type} {K : TetrahedralGluing σ}
    {m : σ × Fin 4 → Prop} (hm : K.RespectsGluing m) (c : σ × Fin 4) :
    K.cornerClass c ∈ markRoots K m ↔ m c := by
  refine ⟨fun ⟨c', hc', he⟩ => ?_, fun h => ⟨c, h, rfl⟩⟩
  exact (congrArg (Quot.lift (fun x : σ × Fin 4 × Fin 4 => m (x.1, x.2.1))
    fun x y h => propext (respectsGluing_iff.1 hm x y h)) he).mp hc'

namespace Patch

variable {α α' B τ ι : Type}

/-- The marks do not change across the inner faces. -/
def RespectsInner (P : Patch α B) (μ : α × Fin 4 → Prop) : Prop :=
  ∀ x, ∀ y ∈ P.innerNext x, (μ (y.1, y.2.1) ↔ μ (x.1, x.2.1))

/-- Marks of patches that agree at the ports respect one assembled gluing if the other. -/
theorem respectsGluing_exchange {P : Patch α B} {Q : Patch α' B} {μ : α × Fin 4 → Prop}
    {ν : α' × Fin 4 → Prop} (C : Context τ B) (m : τ × Fin 4 → Prop) (hQ : Q.RespectsInner ν)
    (hport : ∀ b c, c ≠ 3 → (ν ((Q.portFace b).1, Q.map (.inr b) c) ↔
      μ ((P.portFace b).1, P.map (.inr b) c)))
    (h : (P.assemble C).RespectsGluing (P.withMarks C m μ).mark) :
    (Q.assemble C).RespectsGluing (Q.withMarks C m ν).mark := by
  refine respectsGluing_iff.2 fun x y hxy => Eq.to_iff ?_
  refine Q.pairGlued_cases C (fun x => (Q.withMarks C m ν).mark (x.1, x.2.1))
    (fun u v hv => propext (hQ u v hv)) (fun z i j hi hj => propext ?_) hxy
  have agree : ∀ (z : τ × Fin 4 ⊕ B) i, portLabel z ≠ i →
      ((Q.withMarks C m ν).mark ((Q.embed z).1.1, (Q.embed z).2 i) ↔
        (P.withMarks C m μ).mark ((P.embed z).1.1, (P.embed z).2 i)) := by
    rintro (f | b) i hi
    · exact Iff.rfl
    · exact hport b i hi.symm
  have hz : portLabel (C.partner z) ≠ C.map z i := by
    rw [← C.map_self]
    exact (C.map z).injective.ne hi
  have := h (P.embed z).1.1 (P.embed z).1.2 ((P.embed z).2 i)
    (by rw [← P.embed_label z]; exact (P.embed z).2.injective.ne hi)
  obtain ⟨h1, h2⟩ := P.assemble_embed C z
  rw [h1, h2] at this
  simp only [Perm.coe_mul, Function.comp_apply, Perm.coe_inv, Equiv.symm_apply_apply] at this
  exact (agree _ _ hz).trans (this.trans (agree z i hi).symm)

variable [DecidableEq α] {P : Patch α B} {Q : Patch α' B} (Rep : Replacement P Q ι)

/-- A replacement that carries marks to marks carries the roots to the roots. -/
theorem markRoots_replace (C : Context τ B) (m : τ × Fin 4 → Prop) {μ : α × Fin 4 → Prop}
    {ν : α' × Fin 4 → Prop}
    (hfwd : ∀ r : α × Fin 4, μ r → ν ((Rep.fwd (r.1, r.2, r.2)).1, (Rep.fwd (r.1, r.2, r.2)).2.1))
    (hback : ∀ d, ν d → ∃ r : α × Fin 4, μ r ∧
      Q.InnerNear Rep.depth (Rep.fwd (r.1, r.2, r.2)) (d.1, d.2, d.2)) :
    markRoots (Q.assemble C) (Q.withMarks C m ν).mark =
      Rep.oldClass C '' markRoots (P.assemble C) (P.withMarks C m μ).mark := by
  ext v
  constructor
  · rintro ⟨⟨t | d, i⟩, hd, rfl⟩
    · exact ⟨_, ⟨(.inl t, i), hd, rfl⟩, rfl⟩
    · obtain ⟨r, hr, hnear⟩ := hback (d, i) hd
      exact ⟨_, ⟨(.inr r.1, r.2), hr, rfl⟩, hnear.innerPair_eq C⟩
  · rintro ⟨_, ⟨⟨t | s, i⟩, hs, rfl⟩, rfl⟩
    · exact ⟨(.inl t, i), hs, rfl⟩
    · exact ⟨(.inr (Rep.fwd (s, i, i)).1, (Rep.fwd (s, i, i)).2.1), hfwd (s, i) hs,
        ((Rep.fwd_tail (s, i, i)).innerPair_eq C).symm⟩

end Patch

open Patch

/-- A marked gluing with respected marks, as a gluing with roots. -/
def MarkedGluing.rooted (X : MarkedGluing) : Rooted :=
  ⟨_, X.gluing, markRoots X.gluing X.mark⟩

/-- A step keeps respected marks in both directions and is then a step of roots. -/
theorem MarkedStep.rootedEquivalent {X Y : MarkedGluing} (h : MarkedStep X Y) :
    (X.gluing.RespectsGluing X.mark ↔ Y.gluing.RespectsGluing Y.mark) ∧
      (X.gluing.RespectsGluing X.mark → RootedEquivalent X.rooted Y.rooted) := by
  cases h with
  | @relabel σ σ' K m e π m' h =>
    refine ⟨?_, fun _ => ?_⟩
    · simp only [RespectsGluing]
      constructor
      · intro hK s a c hac
        obtain ⟨t, rfl⟩ := e.surjective s
        obtain ⟨a, rfl⟩ := (π t).surjective a
        obtain ⟨c, rfl⟩ := (π t).surjective c
        have := hK t a c fun e' => hac (by rw [e'])
        rw [← h (t, c), ← h ((K.partner (t, a)).1, K.vertexMap (t, a) c)] at this
        simpa [TetrahedralGluing.relabel] using this
      · intro hL t a c hac
        have := hL (e t) (π t a) (π t c) ((π t).injective.ne hac)
        simp only [TetrahedralGluing.relabel, e.symm_apply_apply, Perm.coe_inv,
          Equiv.symm_apply_apply, Perm.coe_mul, Function.comp_apply] at this
        rwa [h (t, c), h ((K.partner (t, a)).1, K.vertexMap (t, a) c)] at this
    · have hroots : markRoots (K.relabel e π) m' = K.relabelEndPair e π '' markRoots K m := by
        ext v
        constructor
        · rintro ⟨⟨s, i⟩, hm, rfl⟩
          obtain ⟨t, rfl⟩ := e.surjective s
          obtain ⟨i, rfl⟩ := (π t).surjective i
          exact ⟨_, ⟨(t, i), (h _).1 hm, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨c, hm, rfl⟩, rfl⟩
          exact ⟨_, (h c).2 hm, cornerClass_relabel K e π c⟩
      refine Relation.EqvGen.rel _ _ ?_
      change RootedStep ⟨_, K, _⟩ ⟨_, _, markRoots (K.relabel e π) m'⟩
      rw [hroots]
      exact .relabel K _ e π
  | @twoThree τ C m μ =>
    have hport : ∀ b c, c ≠ 3 →
        threeVertex ((threeBipyramid.portFace b).1, threeBipyramid.map (.inr b) c) =
          twoVertex ((twoBipyramid.portFace b).1, twoBipyramid.map (.inr b) c) := by
      decide +kernel
    have htwo : ∀ x, ∀ y ∈ twoBipyramid.innerNext x,
        twoVertex (y.1, y.2.1) = twoVertex (x.1, x.2.1) := by decide +kernel
    have hthree : ∀ x, ∀ y ∈ threeBipyramid.innerNext x,
        threeVertex (y.1, y.2.1) = threeVertex (x.1, x.2.1) := by decide +kernel
    have hfwd : ∀ r : Fin 2 × Fin 4, threeVertex ((bipyramidReplacement.fwd (r.1, r.2, r.2)).1,
        (bipyramidReplacement.fwd (r.1, r.2, r.2)).2.1) = twoVertex r := by decide +kernel
    have hback : ∀ d : Fin 3 × Fin 4, ∃ r : Fin 2 × Fin 4, twoVertex r = threeVertex d ∧
        threeBipyramid.InnerNear bipyramidReplacement.depth
          (bipyramidReplacement.fwd (r.1, r.2, r.2)) (d.1, d.2, d.2) := by decide +kernel
    refine ⟨⟨respectsGluing_exchange C m (fun x y hy => by simp [hthree x y hy])
        fun b c hc => by simp [hport b c hc],
      respectsGluing_exchange C m (fun x y hy => by simp [htwo x y hy])
        fun b c hc => by simp [hport b c hc]⟩, fun _ => Relation.EqvGen.rel _ _ ?_⟩
    change RootedStep ⟨_, twoBipyramid.assemble C, _⟩ ⟨_, threeBipyramid.assemble C,
      markRoots (threeBipyramid.assemble C) (threeBipyramid.withMarks C m (μ ∘ threeVertex)).mark⟩
    rw [markRoots_replace bipyramidReplacement C m (μ := μ ∘ twoVertex)
      (fun r hr => by simpa [hfwd r] using hr) fun d hd => ?_]
    · exact .move C _
    · obtain ⟨r, hr, hn⟩ := hback d
      exact ⟨r, by simpa [hr] using hd, hn⟩
  | @oneFour τ _ C m μ hμ =>
    have hport : ∀ b c, c ≠ 3 →
        fourVertex ((coneTetrahedra.portFace b).1, coneTetrahedra.map (.inr b) c) =
          oneVertex ((tetrahedron.portFace b).1, tetrahedron.map (.inr b) c) := by
      decide +kernel
    have hone : ∀ x, ∀ y ∈ tetrahedron.innerNext x,
        oneVertex (y.1, y.2.1) = oneVertex (x.1, x.2.1) := by decide +kernel
    have hfour : ∀ x, ∀ y ∈ coneTetrahedra.innerNext x,
        fourVertex (y.1, y.2.1) = fourVertex (x.1, x.2.1) := by decide +kernel
    have hfwd : ∀ r : Fin 1 × Fin 4, fourVertex ((coneReplacement.fwd (r.1, r.2, r.2)).1,
        (coneReplacement.fwd (r.1, r.2, r.2)).2.1) = oneVertex r := by decide +kernel
    have hback : ∀ d : Fin 4 × Fin 4, fourVertex d = 4 ∨ ∃ r : Fin 1 × Fin 4,
        oneVertex r = fourVertex d ∧ coneTetrahedra.InnerNear coneReplacement.depth
          (coneReplacement.fwd (r.1, r.2, r.2)) (d.1, d.2, d.2) := by decide +kernel
    refine ⟨⟨respectsGluing_exchange C m (fun x y hy => by simp [hfour x y hy])
        fun b c hc => by simp [hport b c hc],
      respectsGluing_exchange C m (fun x y hy => by simp [hone x y hy])
        fun b c hc => by simp [hport b c hc]⟩, fun _ => Relation.EqvGen.rel _ _ ?_⟩
    change RootedStep ⟨_, tetrahedron.assemble C, _⟩ ⟨_, coneTetrahedra.assemble C,
      markRoots (coneTetrahedra.assemble C) (coneTetrahedra.withMarks C m (μ ∘ fourVertex)).mark⟩
    rw [markRoots_replace coneReplacement C m (μ := μ ∘ oneVertex)
      (fun r hr => by simpa [hfwd r] using hr) fun d hd => ?_]
    · exact .cone C _
    · rcases hback d with h | ⟨r, hr, hn⟩
      · exact absurd hd (by simpa [h] using hμ)
      · exact ⟨r, by simpa [hr] using hd, hn⟩

/-- Gluings with respected marks joined by moves keeping marks are joined as gluings with roots,
and both respect their marks if one does. -/
theorem MarkedEquivalent.rootedEquivalent_of_respectsGluing {X Y : MarkedGluing}
    (h : MarkedEquivalent X Y) :
    (X.gluing.RespectsGluing X.mark ↔ Y.gluing.RespectsGluing Y.mark) ∧
      (X.gluing.RespectsGluing X.mark → RootedEquivalent X.rooted Y.rooted) := by
  induction h with
  | rel X Y h => exact h.rootedEquivalent
  | refl X => exact ⟨Iff.rfl, fun _ => Relation.EqvGen.refl _⟩
  | symm X Y _ ih => exact ⟨ih.1.symm, fun h => Relation.EqvGen.symm _ _ (ih.2 (ih.1.2 h))⟩
  | trans X Y Z _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun h => Relation.EqvGen.trans _ _ _ (ih.2 h) (ih'.2 (ih.1.1 h))⟩

end TetrahedralGluing
