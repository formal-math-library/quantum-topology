import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.Reindex
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.UpperFacet

/-!
# Cube functors with bijective spans along one coordinate

A cube functor whose spans along one coordinate have bijective legs is isomorphic to the prism on
a facet, so its realisations are contractible.
-/

noncomputable section

namespace Canon.LinkHomology

open Function

variable {n : ℕ}

namespace BurnsideCubeFunctor

namespace DiagramHom

variable {F : BurnsideCubeFunctor n} {u v w : CubeVertex n}

/-- Composition with the unique label starting at a given generator. -/
def postEquiv (hvu : v ≤ u) (hwv : w ≤ v)
    (hq : Bijective (DiagramHom.src : DiagramHom F v w → F.obj v)) :
    DiagramHom F u v ≃ DiagramHom F u w :=
  Equiv.ofBijective (fun p => compose (surjInv hq.2 p.tgt) p (surjInv_eq hq.2 _)) <| by
    let f : DiagramHom F u v → {x : DiagramHom F v w × DiagramHom F u v // x.1.src = x.2.tgt} :=
      fun p => ⟨(surjInv hq.2 p.tgt, p), surjInv_eq hq.2 _⟩
    refine (bijective_compose hvu hwv).comp (f := f)
      ⟨fun _ _ h => congrArg (fun x => x.1.2) h,
        fun x => ⟨x.1.2, Subtype.ext (Prod.ext ?_ rfl)⟩⟩
    exact hq.1 ((surjInv_eq hq.2 _).trans x.2.symm)

/-- Composition with the unique label ending at a given generator. -/
def preEquiv (hvu : v ≤ u) (hwv : w ≤ v)
    (hp : Bijective (DiagramHom.tgt : DiagramHom F u v → F.obj v)) :
    DiagramHom F v w ≃ DiagramHom F u w :=
  Equiv.ofBijective (fun q => compose q (surjInv hp.2 q.src) (surjInv_eq hp.2 _).symm) <| by
    let f : DiagramHom F v w → {x : DiagramHom F v w × DiagramHom F u v // x.1.src = x.2.tgt} :=
      fun q => ⟨(q, surjInv hp.2 q.src), (surjInv_eq hp.2 _).symm⟩
    refine (bijective_compose hvu hwv).comp (f := f)
      ⟨fun _ _ h => congrArg (fun x => x.1.1) h,
        fun x => ⟨x.1.1, Subtype.ext (Prod.ext rfl ?_)⟩⟩
    exact hp.1 ((surjInv_eq hp.2 _).trans x.2)

theorem postEquiv_eq (hvu : v ≤ u) (hwv : w ≤ v)
    (hq : Bijective (DiagramHom.src : DiagramHom F v w → F.obj v)) (p : DiagramHom F u v)
    (q : DiagramHom F v w) (e : q.src = p.tgt) : postEquiv hvu hwv hq p = compose q p e := by
  cases hq.1 (e.trans (surjInv_eq hq.2 p.tgt).symm)
  rfl

theorem preEquiv_eq (hvu : v ≤ u) (hwv : w ≤ v)
    (hp : Bijective (DiagramHom.tgt : DiagramHom F u v → F.obj v)) (q : DiagramHom F v w)
    (p : DiagramHom F u v) (e : q.src = p.tgt) : preEquiv hvu hwv hp q = compose q p e := by
  cases hp.1 (e.symm.trans (surjInv_eq hp.2 q.src).symm)
  rfl

theorem stepEquiv_compose (h : v < u) (h' : w < v) (q : DiagramHom F v w) (p : DiagramHom F u v)
    (e : q.src = p.tgt) (e' : F.src (stepEquiv h' q) = F.tgt (stepEquiv h p)) :
    stepEquiv (h'.trans h) (compose q p e) =
      F.comp h h' ⟨(stepEquiv h' q, stepEquiv h p), e'⟩ := by
  cases q with
  | id g _ => exact absurd g h'.ne
  | step _ b =>
    cases p with
    | id g _ => exact absurd g h.ne
    | step _ a => rfl

theorem src_stepEquiv (h : v < u) (p : DiagramHom F u v) : F.src (stepEquiv h p) = p.src := by
  cases p with
  | id g _ => exact absurd g h.ne
  | step _ a => rfl

theorem tgt_stepEquiv (h : v < u) (p : DiagramHom F u v) : F.tgt (stepEquiv h p) = p.tgt := by
  cases p with
  | id g _ => exact absurd g h.ne
  | step _ a => rfl

theorem bijective_src_self : Bijective (DiagramHom.src : DiagramHom F u u → F.obj u) :=
  ⟨fun p q h => by
    cases p with
    | step g _ => exact absurd g (lt_irrefl _)
    | id _ a =>
      cases q with
      | step g _ => exact absurd g (lt_irrefl _)
      | id _ b => cases (show a = b from h); rfl,
  fun a => ⟨.id rfl a, rfl⟩⟩

theorem bijective_tgt_self : Bijective (DiagramHom.tgt : DiagramHom F u u → F.obj u) :=
  ⟨fun p q h => by
    cases p with
    | step g _ => exact absurd g (lt_irrefl _)
    | id _ a =>
      cases q with
      | step g _ => exact absurd g (lt_irrefl _)
      | id _ b => cases (show a = b from h); rfl,
  fun a => ⟨.id rfl a, rfl⟩⟩

end DiagramHom

variable (F : BurnsideCubeFunctor (n + 1))

/-- The labels of a facet are those of the functor between the vertices of the facet. -/
def facetHomEquiv (b : Bool) (u v : CubeVertex n) :
    DiagramHom (F.facet b) u v ≃ DiagramHom F (Fin.cons b u) (Fin.cons b v) where
  toFun
    | .id h a => .id (congrArg (fun x : CubeVertex n => (Fin.cons b x : CubeVertex (n + 1))) h) a
    | .step h a => .step (CubeVertex.strictMono_cons b h) a
  invFun
    | .id h a => .id (Fin.cons_right_injective (α := fun _ => Bool) b h) a
    | .step h a => .step (lt_of_cons_lt_cons h) a
  left_inv p := by cases p <;> rfl
  right_inv p := by cases p <;> rfl

theorem facetHomEquiv_src (b : Bool) {u v : CubeVertex n} (p : DiagramHom (F.facet b) u v) :
    (F.facetHomEquiv b u v p).src = p.src := by
  cases p <;> rfl

theorem facetHomEquiv_tgt (b : Bool) {u v : CubeVertex n} (p : DiagramHom (F.facet b) u v) :
    (F.facetHomEquiv b u v p).tgt = p.tgt := by
  cases p with
  | id h a => cases h; rfl
  | step h a => rfl

theorem facetHomEquiv_compose (b : Bool) {u v w : CubeVertex n}
    (q : DiagramHom (F.facet b) v w) (p : DiagramHom (F.facet b) u v) (e : q.src = p.tgt) :
    F.facetHomEquiv b u w (DiagramHom.compose q p e) =
      DiagramHom.compose (F.facetHomEquiv b v w q) (F.facetHomEquiv b u v p)
        ((facetHomEquiv_src F b q).trans (e.trans (facetHomEquiv_tgt F b p).symm)) := by
  cases q with
  | id h x => cases h; rfl
  | step h x =>
    cases p with
    | id h' y => cases h'; rfl
    | step h' y => rfl

/-- The vertex above or equal to a given one in the facet where the first coordinate is `1`. -/
abbrev topFirst (w : CubeVertex (n + 1)) : CubeVertex (n + 1) := Fin.cons true (Fin.tail w)

theorem le_topFirst (w : CubeVertex (n + 1)) : w ≤ topFirst w :=
  Fin.cases (by simp [topFirst]) fun i => by simp [topFirst, Fin.tail]

theorem topFirst_le_topFirst {u w : CubeVertex (n + 1)} (h : w ≤ u) : topFirst w ≤ topFirst u :=
  Fin.cons_le_cons.2 ⟨le_rfl, tail_le_tail h⟩

/-- Both legs of the spans along the first coordinate are bijective. -/
def HasBijectiveEdges : Prop :=
  ∀ (v : CubeVertex n) (h : (Fin.cons false v : CubeVertex (n + 1)) < Fin.cons true v),
    Bijective (fun a : F.hom _ _ h => F.src a) ∧ Bijective (fun a : F.hom _ _ h => F.tgt a)

variable {F} (hF : F.HasBijectiveEdges)

theorem cons_false_lt_cons_true (v : CubeVertex n) :
    (Fin.cons false v : CubeVertex (n + 1)) < Fin.cons true v :=
  lt_of_le_of_ne (Fin.cons_le_cons.2 ⟨Bool.false_le _, le_rfl⟩)
    fun h => Bool.noConfusion (congrFun h 0)

include hF in
theorem bijective_legs (w : CubeVertex (n + 1)) :
    Bijective (DiagramHom.src : DiagramHom F (topFirst w) w → F.obj (topFirst w)) ∧
      Bijective (DiagramHom.tgt : DiagramHom F (topFirst w) w → F.obj w) := by
  obtain ⟨b, v, rfl⟩ : ∃ b x, Fin.cons b x = w := ⟨w 0, Fin.tail w, Fin.cons_self_tail w⟩
  rw [show topFirst (Fin.cons b v) = Fin.cons true v by simp [topFirst]]
  cases b
  · have h := cons_false_lt_cons_true v
    constructor
    · rw [show (DiagramHom.src : DiagramHom F _ _ → F.obj _) =
        (fun a => F.src a) ∘ DiagramHom.stepEquiv h from
          funext fun p => (DiagramHom.src_stepEquiv h p).symm]
      exact (hF v h).1.comp (DiagramHom.stepEquiv h).bijective
    · rw [show (DiagramHom.tgt : DiagramHom F _ _ → F.obj _) =
        (fun a => F.tgt a) ∘ DiagramHom.stepEquiv h from
          funext fun p => (DiagramHom.tgt_stepEquiv h p).symm]
      exact (hF v h).2.comp (DiagramHom.stepEquiv h).bijective
  · exact ⟨DiagramHom.bijective_src_self, DiagramHom.bijective_tgt_self⟩

/-- The bijection of generators along the first coordinate. -/
def edgeObj (w : CubeVertex (n + 1)) : F.obj (topFirst w) ≃ F.obj w :=
  (Equiv.ofBijective _ (bijective_legs hF w).1).symm.trans
    (Equiv.ofBijective _ (bijective_legs hF w).2)

theorem edgeObj_src {w : CubeVertex (n + 1)} (p : DiagramHom F (topFirst w) w) :
    edgeObj hF w p.src = p.tgt :=
  congrArg DiagramHom.tgt ((Equiv.ofBijective _ (bijective_legs hF w).1).symm_apply_apply p)

/-- The bijection of labels along the first coordinate. -/
def edgeHom {u w : CubeVertex (n + 1)} (h : w ≤ u) :
    DiagramHom F (topFirst u) (topFirst w) ≃ DiagramHom F u w :=
  (DiagramHom.postEquiv (topFirst_le_topFirst h) (le_topFirst w) (bijective_legs hF w).1).trans
    (DiagramHom.preEquiv (le_topFirst u) h (bijective_legs hF u).2).symm

theorem compose_edgeHom {u w : CubeVertex (n + 1)} (h : w ≤ u)
    (p : DiagramHom F (topFirst u) (topFirst w)) (eu : DiagramHom F (topFirst u) u)
    (ew : DiagramHom F (topFirst w) w) (hu : (edgeHom hF h p).src = eu.tgt) (hw : ew.src = p.tgt) :
    DiagramHom.compose (edgeHom hF h p) eu hu = DiagramHom.compose ew p hw := by
  rw [← DiagramHom.preEquiv_eq (le_topFirst u) h (bijective_legs hF u).2 _ eu hu,
    ← DiagramHom.postEquiv_eq (topFirst_le_topFirst h) (le_topFirst w) (bijective_legs hF w).1
      p ew hw]
  exact Equiv.apply_symm_apply _ _

theorem edgeHom_src {u w : CubeVertex (n + 1)} (h : w ≤ u)
    (p : DiagramHom F (topFirst u) (topFirst w)) : (edgeHom hF h p).src = edgeObj hF u p.src := by
  obtain ⟨eu, hu⟩ := (bijective_legs hF u).2.2 (edgeHom hF h p).src
  obtain ⟨ew, hw⟩ := (bijective_legs hF w).1.2 p.tgt
  have := congrArg DiagramHom.src (compose_edgeHom hF h p eu ew hu.symm hw)
  rw [DiagramHom.src_compose, DiagramHom.src_compose] at this
  rw [← this, edgeObj_src, hu]

theorem edgeHom_tgt {u w : CubeVertex (n + 1)} (h : w ≤ u)
    (p : DiagramHom F (topFirst u) (topFirst w)) : (edgeHom hF h p).tgt = edgeObj hF w p.tgt := by
  obtain ⟨eu, hu⟩ := (bijective_legs hF u).2.2 (edgeHom hF h p).src
  obtain ⟨ew, hw⟩ := (bijective_legs hF w).1.2 p.tgt
  have := congrArg DiagramHom.tgt (compose_edgeHom hF h p eu ew hu.symm hw)
  rw [DiagramHom.tgt_compose, DiagramHom.tgt_compose] at this
  rw [this, ← hw, edgeObj_src]

theorem edgeHom_compose {u v w : CubeVertex (n + 1)} (huv : v ≤ u) (hvw : w ≤ v)
    (q : DiagramHom F (topFirst v) (topFirst w)) (p : DiagramHom F (topFirst u) (topFirst v))
    (e : q.src = p.tgt)
    (e' : (edgeHom hF hvw q).src = (edgeHom hF huv p).tgt) :
    edgeHom hF (hvw.trans huv) (DiagramHom.compose q p e) =
      DiagramHom.compose (edgeHom hF hvw q) (edgeHom hF huv p) e' := by
  obtain ⟨eu, hu⟩ := (bijective_legs hF u).2.2 (edgeHom hF huv p).src
  obtain ⟨ev, hv⟩ := (bijective_legs hF v).1.2 p.tgt
  obtain ⟨ew, hw⟩ := (bijective_legs hF w).1.2 q.tgt
  have hv' : (edgeHom hF hvw q).src = ev.tgt := by rw [edgeHom_src, e, ← hv, edgeObj_src]
  have h₁ := compose_edgeHom hF huv p eu ev hu.symm hv
  have h₂ := compose_edgeHom hF hvw q ev ew hv' hw
  rw [edgeHom, Equiv.trans_apply, Equiv.symm_apply_eq]
  rw [DiagramHom.preEquiv_eq _ _ _ _ eu (by rw [DiagramHom.src_compose, hu]),
    DiagramHom.postEquiv_eq _ _ _ _ ew (by rw [DiagramHom.tgt_compose, hw]),
    DiagramHom.compose_assoc _ _ _ hu.symm e']
  simp only [h₁]
  rw [← DiagramHom.compose_assoc _ _ _ hv hv']
  simp only [h₂]
  rw [DiagramHom.compose_assoc _ _ _ e hw]

/-- A functor with bijective spans along the first coordinate is the prism on a facet. -/
def prismFacetIso : Iso (F.facet true).prism F where
  obj := edgeObj hF
  hom {u w} h := (F.facetHomEquiv true (Fin.tail u) (Fin.tail w)).trans
    ((edgeHom hF h.le).trans (DiagramHom.stepEquiv h))
  src_hom h a :=
    (DiagramHom.src_stepEquiv h _).trans ((edgeHom_src hF h.le _).trans
      (congrArg _ (facetHomEquiv_src F true a)))
  tgt_hom h a :=
    (DiagramHom.tgt_stepEquiv h _).trans ((edgeHom_tgt hF h.le _).trans
      (congrArg _ (facetHomEquiv_tgt F true a)))
  comp_hom {u v w} huv hvw a b hab := by
    refine (congrArg _ ((congrArg _ (facetHomEquiv_compose F true b a hab)).trans
      (edgeHom_compose hF huv.le hvw.le _ _ _ ?_))).trans
      (DiagramHom.stepEquiv_compose huv hvw _ _ _ _)
    rw [edgeHom_src, edgeHom_tgt]
    exact congrArg _ ((facetHomEquiv_src F true b).trans
      (hab.trans (facetHomEquiv_tgt F true a).symm))

end BurnsideCubeFunctor

namespace SpatialRefinement

variable {k : ℕ}

/-- If the spans along the first coordinate have bijective legs, every realisation in a high
dimension is contractible. -/
theorem isBasedContractible_realization_of_hasBijectiveEdges {F : BurnsideCubeFunctor (n + 1)}
    (hk : n + 1 < k) (hF : F.HasBijectiveEdges) (r : SpatialRefinement F k) :
    IsBasedContractible (Realization.basePoint r) := by
  let p := (r.facet true).prism
  obtain ⟨e, he⟩ := exists_realization_homeomorph (BurnsideCubeFunctor.prismFacetIso hF) p
  exact IsBasedContractible.of_equiv
    ((areBasedHomotopyEquivalent_hocolim hk r _).trans
      (AreBasedHomotopyEquivalent.of_homeomorph e he).symm)
    (r.facet true).isBasedContractible_prism_realization

/-- If the spans along some coordinate have bijective legs, every realisation in a high dimension
is contractible. -/
theorem isBasedContractible_realization_of_bijective_edge {F : BurnsideCubeFunctor n}
    (hk : n < k) (r : SpatialRefinement F k) (a : Fin n)
    (hF : ∀ v, v a = false → ∀ h : v < Function.update v a true,
      Bijective (fun x : F.hom _ _ h => F.src x) ∧ Bijective (fun x : F.hom _ _ h => F.tgt x)) :
    IsBasedContractible (Realization.basePoint r) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_add_one_of_ne_zero fun h => by
    subst h; exact a.elim0
  let e : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap a 0
  refine IsBasedContractible.of_equiv (areBasedHomotopyEquivalent_reindex r e).symm
    (isBasedContractible_realization_of_hasBijectiveEdges hk (fun v h => ?_) _)
  have key : ∀ u, u = Function.update ((Fin.cons false v : CubeVertex (m + 1)) ∘ e) a true →
      ∀ h : (Fin.cons false v : CubeVertex (m + 1)) ∘ e < u,
      Bijective (fun x : F.hom _ _ h => F.src x) ∧ Bijective (fun x : F.hom _ _ h => F.tgt x) := by
    rintro _ rfl
    exact hF _ (by simp [e])
  refine key ((Fin.cons true v : CubeVertex (m + 1)) ∘ e) (funext fun i => ?_)
    ((reindexVertex e).strictMono h)
  rcases eq_or_ne i a with rfl | hi
  · simp [e]
  · obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2
      (fun h0 : e i = 0 => hi (e.injective (h0.trans (Equiv.swap_apply_left a 0).symm)))
    simp [Function.update_of_ne hi, ← hj]

end SpatialRefinement

end Canon.LinkHomology

end
