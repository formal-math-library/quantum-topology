import Canon.Other.Proofs.Lemmas.Knot.Tangle.CodeIso
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NestedGluing

/-!
# Filling up to isomorphism of codes

Isomorphic fillings give isomorphic results, and filling a composite is the same as filling the
inner diagrams and then the outer one.
-/

namespace Canon.ArcCode

open Function Sum UnorientedVirtualTangleDiagram

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ}

section Transport

variable {A A' : Fin d → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  [∀ i, Fintype (A' i)] [∀ i, DecidableEq (A' i)] (D : ArcCode k l) (f : ∀ i, A i ≃ A' i)
  {e : ∀ i, Equiv.Perm (A i ⊕ Fin (k i))} {e' : ∀ i, Equiv.Perm (A' i ⊕ Fin (k i))}
  (he : ∀ i x, e i (e i x) = x) (he' : ∀ i x, e' i (e' i x) = x)
  (hf : ∀ i x, e' i ((f i).sumCongr (Equiv.refl _) x) = (f i).sumCongr (Equiv.refl _) (e i x))

/-- A renaming of the points inside the holes, on all places. -/
def placeMap : GluePlace k l A ≃ GluePlace k l A' :=
  (Equiv.sigmaCongrRight fun i => (f i).sumCongr (Equiv.refl _)).sumCongr (Equiv.refl _)

/-- A renaming of the points inside the holes, on the remaining points. -/
def remainingMap (l : ℕ) : Remaining l A ≃ Remaining l A' :=
  (Equiv.sigmaCongrRight f).sumCongr (Equiv.refl _)

omit [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Fintype (A' i)]
  [∀ i, DecidableEq (A' i)] in
theorem remainingIncl_remainingMap (a : Remaining l A) :
    remainingIncl k (remainingMap f l a) = placeMap f (remainingIncl k a) := by
  rcases a with a | o <;> rfl

omit [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Fintype (A' i)]
  [∀ i, DecidableEq (A' i)] in
include hf in
theorem glueSetoid_placeMap {x y : GluePlace k l A} :
    D.glueSetoid e' (placeMap f x) (placeMap f y) ↔ D.glueSetoid e x y := by
  have harc : ∀ x, D.glueArc e' (placeMap f x) = placeMap f (D.glueArc e x) := by
    rintro (⟨i, z⟩ | z)
    · exact congrArg (fun w => (inl ⟨i, w⟩ : GluePlace k l A')) (hf i z)
    · rfl
  have hswap : ∀ x : GluePlace k l A, glueSwap (placeMap f x) = placeMap f (glueSwap x) := by
    rintro (⟨i, a | j⟩ | ⟨i, j⟩ | o) <;> rfl
  constructor
  · intro h
    have := (Setoid.eqvGen_le (s := (D.glueSetoid e).comap (placeMap f).symm) ?_ :
      D.glueSetoid e' ≤ _) h
    · simpa [Setoid.comap_rel] using this
    rintro a b (rfl | rfl)
    · obtain ⟨a, rfl⟩ := (placeMap f).surjective a
      rw [harc, Setoid.comap_rel, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact .rel _ _ (.inl rfl)
    · obtain ⟨a, rfl⟩ := (placeMap f).surjective a
      rw [hswap, Setoid.comap_rel, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact .rel _ _ (.inr rfl)
  · refine fun h => (Setoid.eqvGen_le (s := (D.glueSetoid e').comap (placeMap f)) ?_ :
      D.glueSetoid e ≤ _) h
    rintro a b (rfl | rfl)
    · exact .rel _ _ (.inl (harc a))
    · exact .rel _ _ (.inr (hswap a))

include hf in
theorem pathPartner_remainingMap (hne : ∀ i x, e i x ≠ x) (hne' : ∀ i x, e' i x ≠ x)
    (a : Remaining l A) :
    D.pathPartner he' hne' (remainingMap f l a) = remainingMap f l (D.pathPartner he hne a) := by
  obtain ⟨h₁, h₂⟩ := D.pathJoins_pathPartner he hne a
  refine (D.pathPartner_eq_iff he' hne').2
    ⟨fun h => h₁ ((remainingMap f l).injective h), (D.mem_glueClass_iff he').2 ?_⟩
  rw [remainingIncl_remainingMap, remainingIncl_remainingMap, D.glueSetoid_placeMap f hf]
  exact (D.mem_glueClass_iff he).1 h₂

include hf he he' in
theorem card_loops_placeMap : (D.loops e').card = (D.loops e).card := by
  rw [D.card_loops_eq he', D.card_loops_eq he]
  exact (Gluing.card_congr (placeMap f) (remainingMap f l)
    (fun x y => (D.glueSetoid_placeMap f hf).symm)
    fun a => (remainingIncl_remainingMap f a).symm).symm

end Transport

/-- The slots of the crossings of the pieces as slots of one code. -/
def fillSlotEquiv (n : Fin d → ℕ) :
    (Σ i, Fin (n i) × Fin 4) ≃ Fin (∑ i, n i) × Fin 4 :=
  (Equiv.sigmaProdDistrib _ _).symm.trans (finSigmaFinEquiv.prodCongr (Equiv.refl _))

/-- Isomorphic fillings give isomorphic results. -/
theorem fill_isIso (D : ArcCode k l) {T T' : ∀ i, UnorientedVirtualTangleDiagram (k i)}
    (h : ∀ i, (T i).IsIso (T' i)) : (D.fill T).IsIso (D.fill T') := by
  choose hfree e r hedge using fun i => isIso_iff.1 (h i)
  let f : ∀ i, Fin (T i).numCrossings × Fin 4 ≃ Fin (T' i).numCrossings × Fin 4 := fun i =>
    Equiv.prodShear (e i) fun c => Equiv.addRight (if r i c then 2 else 0)
  have hf : ∀ i x, (T' i).edge ((f i).sumCongr (Equiv.refl _) x) =
      (f i).sumCongr (Equiv.refl _) ((T i).edge x) := by
    intro i x
    have key : ∀ z, (f i).sumCongr (Equiv.refl _) z = placeEquiv (e i) (r i) z := by
      rintro (⟨c, s⟩ | o) <;> rfl
    rw [key, key, hedge i x]
  let n := fun i => (T i).numCrossings
  let n' := fun i => (T' i).numCrossings
  refine isIso_iff.2 ⟨?_, finSigmaFinEquiv.symm.trans ((Equiv.sigmaCongrRight e).trans finSigmaFinEquiv),
    fun c => r (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2, fun x => ?_⟩
  · show _ + _ + _ = _ + _ + _
    rw [D.card_loops_placeMap f (fun i => (T i).edge_edge) (fun i => (T' i).edge_edge) hf,
      Finset.sum_congr rfl fun i _ => hfree i]
  obtain ⟨a, rfl⟩ := (fillPlaceEquiv n l).surjective x
  have key : ∀ a, placeEquiv (D := D.fill T) (D' := D.fill T')
      (finSigmaFinEquiv.symm.trans ((Equiv.sigmaCongrRight e).trans finSigmaFinEquiv))
      (fun c => r (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2)
      (fillPlaceEquiv n l a) = fillPlaceEquiv n' l (remainingMap f l a) := by
    rintro (⟨i, c, s⟩ | o)
    · have := finSigmaFinEquiv.symm_apply_apply (⟨i, c⟩ : Σ i, Fin (n i))
      show inl (finSigmaFinEquiv (Equiv.sigmaCongrRight e
          (finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨i, c⟩ : Σ i, Fin (n i))))),
        s + if r (finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨i, c⟩ : Σ i, Fin (n i)))).1
          (finSigmaFinEquiv.symm (finSigmaFinEquiv (⟨i, c⟩ : Σ i, Fin (n i)))).2 then 2 else 0) = _
      rw [this]
      rfl
    · rfl
  rw [show (D.fill T).edge (fillPlaceEquiv n l a) = _ from D.fillEdge_apply T a, key, key,
    show (D.fill T').edge (fillPlaceEquiv n' l _) = _ from D.fillEdge_apply T' _,
    D.pathPartner_remainingMap f (fun i => (T i).edge_edge) (fun i => (T' i).edge_edge) hf]

variable {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ}

/-- The crossings of the fillings of a composite as those of the fillings in two steps. -/
def fillCompEquiv (n : ∀ i, Fin (d' i) → ℕ) :
    Fin (∑ p : Fin (∑ i, d' i), n (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) ≃
      Fin (∑ i, ∑ j, n i j) :=
  finSigmaFinEquiv.symm.trans (((Equiv.sigmaCongrLeft
    (β := fun q : Σ i, Fin (d' i) => Fin (n q.1 q.2)) finSigmaFinEquiv.symm).trans
    ((Equiv.sigmaAssoc fun i j => Fin (n i j)).trans
      (Equiv.sigmaCongrRight fun i => finSigmaFinEquiv))).trans finSigmaFinEquiv)

/-- Filling a composite gives the circles and, crossing by crossing, the edges of filling the inner
diagrams and then the outer one. -/
theorem fill_comp_edge (D : ArcCode k l) (E : ∀ i, ArcCode (k' i) (k i))
    (T : ∀ i j, UnorientedVirtualTangleDiagram (k' i j)) :
    let C := (D.comp E).fill fun p => T (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2
    let C' := D.fill fun i => (E i).fill (T i)
    C.numFreeCircles = C'.numFreeCircles ∧
      ∀ x, placeEquiv (D' := C') (fillCompEquiv fun i j => (T i j).numCrossings) (fun _ => false)
          (C.edge x) =
        C'.edge (placeEquiv (D := C) (D' := C')
          (fillCompEquiv fun i j => (T i j).numCrossings) (fun _ => false) x) := by
  let n := fun i j => (T i j).numCrossings
  let g := fun i => fillSlotEquiv (n i)
  let B := fun i j => Fin (n i j) × Fin 4
  have he : ∀ i j (x : B i j ⊕ _), (T i j).edge ((T i j).edge x) = x := fun i j => (T i j).edge_edge
  have hne : ∀ i j (x : B i j ⊕ _), (T i j).edge x ≠ x := fun i j => (T i j).edge_ne
  have he' : ∀ i x, innerPaths E (e := fun i j => (T i j).edge) he hne i
      (innerPaths E (e := fun i j => (T i j).edge) he hne i x) = x := fun i =>
    (E i).pathPartner_pathPartner (he i) (hne i)
  have hg : ∀ i x, ((E i).fill (T i)).edge ((g i).sumCongr (Equiv.refl _) x) =
      (g i).sumCongr (Equiv.refl _) (innerPaths E (e := fun i j => (T i j).edge) he hne i x) :=
    fun i x => (E i).fillEdge_apply (T i) x
  intro C C'
  let ε := fillCompEquiv n
  refine ⟨?_, fun x => ?_⟩
  · show D.numFreeCircles + ∑ i, (E i).numFreeCircles + _ + _ + _ = D.numFreeCircles + _ + _
    have hsum : ∑ p : Fin (∑ i, d' i), (T (finSigmaFinEquiv.symm p).1
        (finSigmaFinEquiv.symm p).2).numFreeCircles = ∑ i, ∑ j, (T i j).numFreeCircles := by
      rw [← Fintype.sum_sigma']
      exact (finSigmaFinEquiv.symm).sum_comp fun q => (T q.1 q.2).numFreeCircles
    have h := D.card_loops_comp E (e := fun i j => (T i j).edge) he hne
    have hl := D.card_loops_placeMap g he' (fun i => ((E i).fill (T i)).edge_edge) hg
    have hfill : ∀ i, ((E i).fill (T i)).numFreeCircles = (E i).numFreeCircles +
        ∑ j, (T i j).numFreeCircles + ((E i).loops fun j => (T i j).edge).card := fun i => rfl
    rw [hsum, Finset.sum_congr rfl fun i _ => hfill i, Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    have gen : ∀ {D₀ E₀ T₀ p q r s u : ℕ}, p + q = r + s → u = s →
        D₀ + E₀ + p + T₀ + q = D₀ + (E₀ + T₀ + r) + u := by intros; omega
    exact gen h hl
  obtain ⟨a, rfl⟩ := (fillPlaceEquiv _ l).surjective x
  have key : ∀ a, placeEquiv
      (D := (D.comp E).fill fun p => T (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2)
      (D' := D.fill fun i => (E i).fill (T i)) ε (fun _ => false) (fillPlaceEquiv _ l a) =
      fillPlaceEquiv (fun i => ∑ j, n i j) l (remainingMap g l (compEnd (B := B) a)) := by
    rintro (⟨p, c, s⟩ | o)
    · show inl (ε (finSigmaFinEquiv ⟨p, c⟩), s + 0) = _
      simp only [ε, fillCompEquiv, Equiv.trans_apply, Equiv.symm_apply_apply, add_zero]
      rfl
    · rfl
  rw [show ((D.comp E).fill fun p => T (finSigmaFinEquiv.symm p).1
      (finSigmaFinEquiv.symm p).2).edge (fillPlaceEquiv _ l a) = _ from fillEdge_apply _ _ a,
    key, key,
    show (D.fill fun i => (E i).fill (T i)).edge
        (fillPlaceEquiv (fun i => ∑ j, n i j) l (remainingMap g l (compEnd (B := B) a))) =
      fillPlaceEquiv (fun i => ∑ j, n i j) l _ from fillEdge_apply _ _ _]
  refine Eq.trans ?_ (congrArg (fillPlaceEquiv (fun i => ∑ j, n i j) l)
    (D.pathPartner_remainingMap g he' (fun i => ((E i).fill (T i)).edge_edge) hg
      (fun i => (E i).pathPartner_ne (he i) (hne i)) (fun i => ((E i).fill (T i)).edge_ne) _)).symm
  exact congrArg (fun b => fillPlaceEquiv (fun i => ∑ j, n i j) l (remainingMap g l b))
    (D.pathPartner_comp E (e := fun i j => (T i j).edge) he hne a)

/-- Filling a composite is filling the inner diagrams and then the outer one. -/
theorem fill_comp_isIso (D : ArcCode k l) (E : ∀ i, ArcCode (k' i) (k i))
    (T : ∀ i j, UnorientedVirtualTangleDiagram (k' i j)) :
    ((D.comp E).fill fun p => T (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2).IsIso
      (D.fill fun i => (E i).fill (T i)) :=
  isIso_iff.2 ⟨(D.fill_comp_edge E T).1, _, _, (D.fill_comp_edge E T).2⟩

end Canon.ArcCode
