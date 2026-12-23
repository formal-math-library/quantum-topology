import Canon.Other.Proofs.Lemmas.Knot.Reidemeister
import Canon.Other.Proofs.Knot.LinkingNumber.Diagram

/-!
# Counts that the Reidemeister equivalences keep

The number of components is kept by all three equivalences, the writhe by the regular and the
framed one, and the total linking number by oriented Reidemeister equivalence.
-/

namespace Canon

open UnorientedDiagram (IsErasure)

namespace UnorientedDiagram

/-- The relation of lying on one component. -/
abbrev componentSetoid (D : UnorientedDiagram) : Setoid (Fin D.numCrossings × Fin 4) :=
  generatedSetoid D.edge D.opposite

variable {D D' : UnorientedDiagram}

theorem componentSetoid_opposite (x : Fin D.numCrossings × Fin 4) :
    D.componentSetoid x (D.opposite x) := .rel _ _ (Or.inr rfl)

theorem componentSetoid_next (c : Fin D.numCrossings) (r : Fin 4) :
    D.componentSetoid (c, r) (c, r + 1) ↔ D.componentSetoid (c, 0) (c, 1) := by
  have key : ∀ q, D.componentSetoid (c, q) (c, q + 2) := fun q => componentSetoid_opposite (c, q)
  have step : ∀ q, D.componentSetoid (c, q) (c, q + 1) ↔
      D.componentSetoid (c, q + 1) (c, q + 1 + 1) := by
    intro q
    have h : D.componentSetoid (c, q) (c, q + 1 + 1) := by
      rw [show q + 1 + 1 = q + 2 by revert q; decide]; exact key q
    exact ⟨fun hq => .trans _ _ _ (.symm _ _ hq) h, fun hq => .trans _ _ _ h (.symm _ _ hq)⟩
  match r with
  | 0 => rfl
  | 1 => exact (step 0).symm
  | 2 => exact ((step 0).trans (step 1)).symm
  | 3 => exact ((step 0).trans ((step 1).trans (step 2))).symm

theorem mem_closureUnder_opposite_iff (x y : Fin D.numCrossings × Fin 4) :
    y ∈ closureUnder D.edge D.opposite x ↔ D.componentSetoid x y :=
  mem_closureUnder_iff D.edge.injective D.opposite_involutive.injective

theorem IsErasure.componentSetoid_iff {S : Finset (Fin D.numCrossings)}
    {e : Fin D'.numCrossings → Fin D.numCrossings} (h : D.IsErasure S D' e)
    (x y : Fin D'.numCrossings × Fin 4) :
    D.componentSetoid (Prod.map e id x) (Prod.map e id y) ↔ D'.componentSetoid x y :=
  h.isStopAt.rel_iff h.map_injective D.edge_edge D.edge_ne D.opposite_involutive D.opposite_ne
    h.rel D'.edge_ne (fun _ => rfl) x y

/-- A count that is the same on isomorphic codes and on the two sides of each move is the same on
equivalent diagrams. -/
theorem eqvGen_planarStep_invariant {α : Type*} (f : UnorientedDiagram → α)
    {R : UnorientedDiagram → UnorientedDiagram → Prop}
    (hiso : ∀ D D', D.IsIso D' → f D = f D') (hR : ∀ D D', R D D' → f D = f D')
    (h : Relation.EqvGen (fun E E' => E.IsIso E' ∨ PlanarStep R E E') D D') : f D = f D' := by
  induction h with
  | rel x y r =>
    rcases r with h | ⟨x', y', h1, h2, -, -, h | h⟩
    · exact hiso _ _ h
    · rw [hiso _ _ h1, hiso _ _ h2, hR _ _ h]
    · rw [hiso _ _ h1, hiso _ _ h2, hR _ _ h]
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

theorem ReidemeisterEquiv.numComponents_eq (h : D.ReidemeisterEquiv D') :
    D.numComponents = D'.numComponents :=
  eqvGen_planarStep_invariant numComponents (fun _ _ h => h.numComponents_eq)
    (fun _ _ h => by
      rcases h with h | h | h <;> exact h.numComponents_eq.symm) h

theorem RegularEquiv.numComponents_eq (h : D.RegularEquiv D') :
    D.numComponents = D'.numComponents :=
  eqvGen_planarStep_invariant numComponents (fun _ _ h => h.numComponents_eq)
    (fun _ _ h => by rcases h with h | h <;> exact h.numComponents_eq.symm) h

/-- Planar codes that are isomorphic or related by a second or third move are regularly
isotopic. -/
theorem RegularEquiv.of_move (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (h : D.IsIso D' ∨ D.IsReidemeisterTwo D' ∨ D.IsReidemeisterThree D') : D.RegularEquiv D' :=
  .rel _ _ (h.imp_right fun r => ⟨D, D', isIso_refl D, isIso_refl D', hD, hD', Or.inl r⟩)

theorem FramedReidemeisterEquiv.numComponents_eq (h : D.FramedReidemeisterEquiv D') :
    D.numComponents = D'.numComponents :=
  eqvGen_planarStep_invariant numComponents (fun _ _ h => h.numComponents_eq)
    (fun _ _ h => by rcases h with h | h | h <;> exact h.numComponents_eq.symm) h

end UnorientedDiagram

namespace LinkDiagram

variable {D D' : LinkDiagram}

theorem eqvGen_planarStep_invariant {α : Type*} (f : LinkDiagram → α)
    {R : LinkDiagram → LinkDiagram → Prop}
    (hiso : ∀ D D', D.IsIso D' → f D = f D') (hR : ∀ D D', R D D' → f D = f D')
    (h : Relation.EqvGen (fun E E' => E.IsIso E' ∨ PlanarStep R E E') D D') : f D = f D' := by
  induction h with
  | rel x y r =>
    rcases r with h | ⟨x', y', h1, h2, -, -, h | h⟩
    · exact hiso _ _ h
    · rw [hiso _ _ h1, hiso _ _ h2, hR _ _ h]
    · rw [hiso _ _ h1, hiso _ _ h2, hR _ _ h]
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

theorem RegularEquiv.writhe_eq (h : D.RegularEquiv D') : D.writhe = D'.writhe :=
  eqvGen_planarStep_invariant writhe (fun _ _ h => h.writhe_eq)
    (fun _ _ h => by rcases h with h | h <;> exact h.writhe_eq) h

theorem FramedReidemeisterEquiv.writhe_eq (h : D.FramedReidemeisterEquiv D') :
    D.writhe = D'.writhe :=
  eqvGen_planarStep_invariant writhe (fun _ _ h => h.writhe_eq)
    (fun _ _ h => by rcases h with h | h | h <;> exact h.writhe_eq) h

/-- The local writhe at a crossing of two different components, and zero elsewhere. -/
noncomputable def mixedSign (D : LinkDiagram) (c : Fin D.numCrossings) : ℤ :=
  open Classical in if D.componentSetoid (c, 0) (c, 1) then 0 else D.sign c

theorem totalLinkingNumber_eq_sum (D : LinkDiagram) :
    D.totalLinkingNumber = ((∑ c, D.mixedSign c : ℤ) : ℚ) / 2 := by
  classical
  rw [totalLinkingNumber, Finset.sum_filter]
  simp only [UnorientedDiagram.mem_closureUnder_opposite_iff, mixedSign, ite_not]

theorem IsIso.sum_mixedSign_eq (h : D.IsIso D') : ∑ c, D.mixedSign c = ∑ c, D'.mixedSign c := by
  classical
  obtain ⟨-, e, hsign, hedge⟩ := h
  refine Fintype.sum_equiv e _ _ fun c => ?_
  have hiff : D'.componentSetoid (e c, 0) (e c, 1) ↔ D.componentSetoid (c, 0) (c, 1) := by
    let φ := Equiv.prodCongr e (Equiv.refl (Fin 4))
    have he : ∀ x, φ (D.edge x) = D'.edge (φ x) := fun x => hedge x
    constructor
    · intro hc
      have := generatedSetoid_map (f := D'.edge) (g := D'.opposite) (f' := D.edge)
        (g' := D.opposite) φ.symm (fun y => .rel _ _ (Or.inl (φ.eq_symm_apply.2 (by
          rw [he, φ.apply_symm_apply])))) (fun y => .rel _ _ (Or.inr rfl)) hc
      simpa [φ] using this
    · exact fun hc => generatedSetoid_map φ (fun x => .rel _ _ (Or.inl (he x).symm))
        (fun x => .rel _ _ (Or.inr rfl)) hc
  simp only [mixedSign, hiff, sign, hsign c]

theorem sum_mixedSign_of_isErasure {S : Finset (Fin D.numCrossings)}
    {e : Fin D'.numCrossings → Fin D.numCrossings}
    (h : D.IsErasure S D'.toUnorientedDiagram e)
    (hsign : ∀ x, D'.isPositive x = D.isPositive (e x)) (hzero : ∑ c ∈ S, D.mixedSign c = 0) :
    ∑ c, D.mixedSign c = ∑ c, D'.mixedSign c := by
  classical
  have hS : Sᶜ = Finset.univ.image e := by
    ext c
    simpa [eq_comm] using (h.mem_range c).symm
  rw [← Finset.sum_compl_add_sum S, hzero, add_zero, hS,
    Finset.sum_image fun x _ y _ hxy => h.injective hxy]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hiff : D.componentSetoid (e x, 0) (e x, 1) ↔ D'.componentSetoid (x, 0) (x, 1) :=
    h.componentSetoid_iff (x, 0) (x, 1)
  simp only [mixedSign, hiff, sign, hsign x]

theorem mixedSign_of_isKink {c : Fin D.numCrossings} {s : Fin 4} (h : D.IsKink c s) :
    D.mixedSign c = 0 :=
  if_pos ((UnorientedDiagram.componentSetoid_next c s).1 (.rel _ _ (Or.inl h)))

theorem IsReidemeisterOne.sum_mixedSign_eq (h : D.IsReidemeisterOne D') :
    ∑ c, D.mixedSign c = ∑ c, D'.mixedSign c := by
  obtain ⟨c, s, e, hk, he, hsign⟩ := h
  exact sum_mixedSign_of_isErasure he hsign (by simp [mixedSign_of_isKink hk])

theorem IsFramedReidemeisterOne.sum_mixedSign_eq (h : D.IsFramedReidemeisterOne D') :
    ∑ c, D.mixedSign c = ∑ c, D'.mixedSign c := by
  obtain ⟨c, d, s, t, e, hne, hc, hd, -, -, he, hsign⟩ := h
  exact sum_mixedSign_of_isErasure he hsign
    (by simp [Finset.sum_pair hne, mixedSign_of_isKink hc, mixedSign_of_isKink hd])

theorem IsReidemeisterTwo.sum_mixedSign_eq (h : D.IsReidemeisterTwo D') :
    ∑ c, D.mixedSign c = ∑ c, D'.mixedSign c := by
  classical
  obtain ⟨c, d, s, t, e, hb, he, hsign⟩ := h
  have hpos := isPositive_of_isBigon hb
  obtain ⟨hne, h1, h2, -⟩ := hb
  refine sum_mixedSign_of_isErasure he hsign ?_
  have a : D.componentSetoid (c, s) (d, t) := .rel _ _ (Or.inl h1)
  have b : D.componentSetoid (c, s + 1) (d, t + 1) := by
    refine .trans _ _ _ ?_ (.rel _ _ (Or.inl h2))
    have := UnorientedDiagram.componentSetoid_opposite (D := D.toUnorientedDiagram) (c, s + 1)
    rwa [show D.opposite (c, s + 1) = (c, s + 3) from
      Prod.ext rfl (by simp only [UnorientedDiagram.opposite]; clear h1 h2 a this; revert s; decide)]
      at this
  have hiff : D.componentSetoid (c, 0) (c, 1) ↔ D.componentSetoid (d, 0) (d, 1) := by
    rw [← UnorientedDiagram.componentSetoid_next c s, ← UnorientedDiagram.componentSetoid_next d t]
    exact ⟨fun h => .trans _ _ _ (.symm _ _ a) (.trans _ _ _ h b),
      fun h => .trans _ _ _ a (.trans _ _ _ h (.symm _ _ b))⟩
  rw [Finset.sum_pair hne]
  simp only [mixedSign, hiff, sign, hpos]
  cases D.isPositive c <;> split_ifs <;> simp_all

theorem IsReidemeisterThree.sum_mixedSign_eq (h : D.IsReidemeisterThree D') :
    ∑ c, D.mixedSign c = ∑ c, D'.mixedSign c := by
  classical
  obtain ⟨-, a, b, c, s, t, u, e, ⟨hab, hbc, hca, h1, h2, h3, -⟩, hsign, hedge⟩ := h
  have hopp := UnorientedDiagram.triangleSlide_opposite (D := D.toUnorientedDiagram) hab hbc hca s t u
  have hpair : ∀ {p q : Fin D.numCrossings} {i j : Fin 4}, D.edge (p, i) = (q, j) → ∀ x,
      D.componentSetoid ((Equiv.swap (p, i + 2) (q, j) * Equiv.swap (p, i) (q, j + 2)) x) x := by
    intro p q i j hpq x
    have A : D.componentSetoid (p, i) (q, j) := .rel _ _ (Or.inl hpq)
    have P : D.componentSetoid (p, i) (p, i + 2) := UnorientedDiagram.componentSetoid_opposite _
    have Q : D.componentSetoid (q, j) (q, j + 2) := UnorientedDiagram.componentSetoid_opposite _
    have swap_rel : ∀ (y z : Fin D.numCrossings × Fin 4), D.componentSetoid y z →
        ∀ w, D.componentSetoid (Equiv.swap y z w) w := by
      intro y z hyz w
      rw [Equiv.swap_apply_def]
      split_ifs with hy hz
      exacts [hy ▸ .symm _ _ hyz, hz ▸ hyz, .refl _]
    rw [Equiv.Perm.mul_apply]
    exact .trans _ _ _ (swap_rel _ _ (.trans _ _ _ (.symm _ _ P) A) _)
      (swap_rel _ _ (.trans _ _ _ A Q) x)
  have e2 : ∀ r : Fin 4, r + 1 + 2 = r + 3 ∧ r + 3 + 2 = r + 1 := by decide
  have p2 := hpair h2
  have p3 := hpair h3
  simp only [e2] at p2 p3
  simp only [Equiv.Perm.mul_apply] at p2 p3
  have p1 := hpair h1
  simp only [Equiv.Perm.mul_apply] at p1
  have hself : ∀ x, D.componentSetoid (D.triangleSlide a b c s t u x) x := by
    intro x
    simp only [UnorientedDiagram.triangleSlide, Equiv.Perm.mul_apply]
    exact .trans _ _ _ (p1 _) (.trans _ _ _ (p2 _) (p3 x))
  generalize D.triangleSlide a b c s t u = σ at hedge hopp hself
  refine Fintype.sum_equiv e _ _ fun k => ?_
  let φ := σ.trans (Equiv.prodCongr e (Equiv.refl (Fin 4)))
  have he : ∀ x, φ (D.edge x) = D'.edge (φ x) := fun x => hedge x
  have ho : ∀ x, φ (D.opposite x) = D'.opposite (φ x) := fun x =>
    congrArg (Prod.map e id) (hopp x)
  have hφ : ∀ r, φ (σ.symm (k, r)) = (e k, r) := fun r => by simp [φ]
  have pre : ∀ r, D.componentSetoid (k, r) (σ.symm (k, r)) := fun r => by
    simpa using hself (σ.symm (k, r))
  have hiff : D'.componentSetoid (e k, 0) (e k, 1) ↔ D.componentSetoid (k, 0) (k, 1) := by
    constructor
    · intro hk
      have := generatedSetoid_map (f := D'.edge) (g := D'.opposite) (f' := D.edge)
        (g' := D.opposite) φ.symm (fun y => .rel _ _ (Or.inl (φ.eq_symm_apply.2 (by
          rw [he, φ.apply_symm_apply]))))
        (fun y => .rel _ _ (Or.inr (φ.eq_symm_apply.2 (by rw [ho, φ.apply_symm_apply])))) hk
      rw [← hφ 0, ← hφ 1, φ.symm_apply_apply, φ.symm_apply_apply] at this
      exact .trans _ _ _ (pre 0) (.trans _ _ _ this (.symm _ _ (pre 1)))
    · intro hk
      rw [← hφ 0, ← hφ 1]
      exact generatedSetoid_map φ (fun x => .rel _ _ (Or.inl (he x).symm))
        (fun x => .rel _ _ (Or.inr (ho x).symm))
        (.trans _ _ _ (.symm _ _ (pre 0)) (.trans _ _ _ hk (pre 1)))
  simp only [mixedSign, hiff, sign, hsign k]

/-- Oriented Reidemeister equivalence keeps the total linking number. -/
theorem ReidemeisterEquiv.totalLinkingNumber_eq (h : D.ReidemeisterEquiv D') :
    D.totalLinkingNumber = D'.totalLinkingNumber := by
  rw [totalLinkingNumber_eq_sum, totalLinkingNumber_eq_sum,
    eqvGen_planarStep_invariant (fun E => ∑ c, E.mixedSign c) (fun _ _ h => h.sum_mixedSign_eq)
      (fun _ _ h => by rcases h with h | h | h <;> exact h.sum_mixedSign_eq) h]

theorem ReidemeisterEquiv.numComponents_eq (h : D.ReidemeisterEquiv D') :
    D.numComponents = D'.numComponents :=
  eqvGen_planarStep_invariant (fun E => E.numComponents) (fun _ _ h => h.toUnoriented.numComponents_eq)
    (fun _ _ h => by rcases h with h | h | h <;> exact h.toUnoriented.numComponents_eq.symm) h

end LinkDiagram

end Canon
