/-
Boundary chains through every oriented lift of a finite family of arcs.
-/
import Canon.Lemmas.Surface.CurveGraph.ChainRegion
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Following the boundary of the regions

When every cusp is fixed by some element other than the identity and chords have finitely many
crossing translates, an oriented lift of a finite family of arcs has one successor on the
boundary of the region to its left. The successor permutes the finitely many orbits of oriented
lifts, and its iterates are boundary chains.

* `FareySet.IsNext`, `exists_isNext`, `IsNext.unique`, `exists_nextPerm`.
* `FareySet.OrientedArcs`, `card_orientedArcs_le`.
-/

namespace FareySet

variable {G C : Type*} [Group G] [CircularOrder C] [MulAction G C] {A : Set (ArcOrbit C G)}

/-- The lift `t` follows the lift `s` on the boundary of a region. -/
def IsNext (A : Set (ArcOrbit C G)) (s t : C × C) : Prop :=
  t.1 = s.2 ∧ IsFamilyLift A t ∧ SBtw.sbtw s.2 s.1 t.2 ∧
    ∀ u, IsFamilyLift A (s.2, u) → ¬ SBtw.sbtw s.1 u t.2

/-- The successor is unique. -/
theorem IsNext.unique {s t t' : C × C} (h : IsNext A s t) (h' : IsNext A s t') : t = t' := by
  obtain ⟨e, hl, hs, hn⟩ := h
  obtain ⟨e', hl', hs', hn'⟩ := h'
  refine Prod.ext (e.trans e'.symm) ?_
  have k := hn t'.2 (by rw [← e']; exact hl')
  have k' := hn' t.2 (by rw [← e]; exact hl)
  obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw s.2
  simp only [hL] at *
  grind

/-- The predecessor is unique. -/
theorem IsNext.unique_left {s s' t : C × C} (hs₀ : IsFamilyLift A s) (hs₁ : IsFamilyLift A s')
    (h : IsNext A s t) (h' : IsNext A s' t) : s = s' := by
  obtain ⟨e, hl, hs, hn⟩ := h
  obtain ⟨e', hl', hs', hn'⟩ := h'
  have e2 : s'.2 = s.2 := e'.symm.trans e
  rw [e2] at hs' hn'
  refine Prod.ext ?_ e2.symm
  have k := hn s'.1 (by rw [← e2]; exact hs₁.swap)
  have k' := hn' s.1 hs₀.swap
  obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw s.2
  simp only [hL] at *
  grind

/-- The successor relation is kept by the group. -/
theorem IsNext.smul [IsFareyAction G C] {s t : C × C} (h : IsNext A s t) (g : G) :
    IsNext A (g • s) (g • t) := by
  obtain ⟨e, hl, hs, hn⟩ := h
  refine ⟨by simp [e], hl.smul g, (sbtw_smul_iff g).2 hs, fun u hu hb => ?_⟩
  have := hu.smul g⁻¹
  rw [Prod.smul_mk, Prod.smul_snd, inv_smul_smul] at this
  refine hn _ this ?_
  rw [← sbtw_smul_iff g, smul_inv_smul]
  exact hb

/-- The oriented lifts of a family. -/
def familyLifts (A : Set (ArcOrbit C G)) : SubMulAction G (C × C) where
  carrier := {s | IsFamilyLift A s}
  smul_mem' g _ h := IsFamilyLift.smul h g

/-- The oriented arcs of a family: the orbits of its oriented lifts. -/
abbrev OrientedArcs (A : Set (ArcOrbit C G)) : Type _ :=
  MulAction.orbitRel.Quotient G (familyLifts A)

variable (G C) in
/-- Every cusp is fixed by an element other than the identity and two chords have finitely many
crossing translates. -/
structure IsCusped : Prop where
  exists_fixing : ∀ y : C, ∃ h : G, h ≠ 1 ∧ h • y = y
  finite_cr : ∀ s t : C × C, {g : G | Cr s (g • t)}.Finite

section Card

/-- Each arc of a family gives two oriented arcs, and there are no others. -/
theorem exists_surjective_orientedArcs (A : Set (ArcOrbit C G)) :
    ∃ f : A × Bool → OrientedArcs A, Function.Surjective f := by
  choose rep hrep using fun q : A => exists_isLift q.1
  let r : A → familyLifts A := fun q => ⟨rep q, q.1, q.2, hrep q⟩
  refine ⟨fun p => if p.2 then Quotient.mk _ (r p.1) else
    Quotient.mk _ ⟨(rep p.1).swap, IsFamilyLift.swap (r p.1).2⟩, fun x => ?_⟩
  induction x using Quotient.inductionOn with
  | _ s =>
    obtain ⟨s, q, hq, hs⟩ := s
    obtain ⟨g, -, h | h⟩ := (hrep ⟨q, hq⟩).exists_smul hs
    · refine ⟨(⟨q, hq⟩, true), (Quotient.sound (s := MulAction.orbitRel G (familyLifts A)) ?_).symm⟩
      exact MulAction.mem_orbit_iff.2 ⟨g, Subtype.ext h.symm⟩
    · refine ⟨(⟨q, hq⟩, false),
        (Quotient.sound (s := MulAction.orbitRel G (familyLifts A)) ?_).symm⟩
      exact MulAction.mem_orbit_iff.2 ⟨g, Subtype.ext h.symm⟩

/-- A finite family has finitely many oriented arcs. -/
theorem finite_orientedArcs (hA : A.Finite) : Finite (OrientedArcs A) := by
  have : Finite A := hA
  obtain ⟨f, hf⟩ := exists_surjective_orientedArcs A
  exact Finite.of_surjective f hf

/-- A family has at most two oriented arcs for each of its arcs. -/
theorem card_orientedArcs_le (hA : A.Finite) : Nat.card (OrientedArcs A) ≤ 2 * A.ncard := by
  have : Finite A := hA
  obtain ⟨f, hf⟩ := exists_surjective_orientedArcs A
  refine (Nat.card_le_card_of_surjective f hf).trans ?_
  rw [Nat.card_prod, Nat.card_coe_set_eq, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, mul_comm]

end Card

variable [IsFareyAction G C] (hC : IsCusped G C) (hA : A.Finite)
include hC hA

/-- Every lift of a finite family has a successor. -/
theorem exists_isNext {s : C × C} (hs : IsFamilyLift A s) : ∃ t, IsNext A s t := by
  obtain ⟨x, y⟩ := s
  have hxy : x ≠ y := fun e => by
    obtain ⟨q, -, hq⟩ := hs
    exact hq.isSimplePair.1 (by simp [e])
  obtain ⟨h, hh1, hhy⟩ := hC.exists_fixing y
  have hne : ∀ {k : G}, k ≠ 1 → k • y = y → k • x ≠ x := fun hk hky e =>
    hk (IsFareyAction.eq_one_of_smul_eq _ _ _ hxy e hky)
  -- choose the sense of the element fixing the vertex
  obtain ⟨h, hhy, hb⟩ : ∃ h : G, h • y = y ∧ SBtw.sbtw y x (h • x) := by
    have hy2 : y ≠ h • x := fun e => hxy
      (MulAction.injective h (e.symm.trans hhy.symm))
    rcases sbtw_or_sbtw hxy.symm hy2 (hne hh1 hhy).symm with h' | h'
    · exact ⟨h, hhy, h'⟩
    · refine ⟨h⁻¹, inv_smul_eq_iff.2 hhy.symm, ?_⟩
      rw [← sbtw_smul_iff h, smul_inv_smul, hhy]
      exact h'
  have hhx : IsFamilyLift A (y, h • x) := by
    have := (hs.swap).smul h
    simpa [hhy] using this
  -- the candidates are finitely many
  have hfin : {u | IsFamilyLift A (y, u) ∧ SBtw.sbtw x u (h • x)}.Finite := by
    choose rep hrep using fun q : A => exists_isLift q.1
    have : Finite A := hA
    refine (Set.finite_iUnion fun q : A =>
      (((hC.finite_cr (x, h • x) (rep q)).image (fun g => (g • rep q).1)).union
        ((hC.finite_cr (x, h • x) (rep q)).image (fun g => (g • rep q).2)))).subset ?_
    rintro u ⟨⟨q, hq, hu⟩, hux⟩
    obtain ⟨g, hp, h'⟩ := (hrep ⟨q, hq⟩).exists_smul hu
    have hcr : g ∈ {g : G | Cr (x, h • x) (g • rep ⟨q, hq⟩)} := by
      show Crosses s(x, h • x) s((g • rep ⟨q, hq⟩).1, (g • rep ⟨q, hq⟩).2)
      rw [← (hp : s(y, u) = _), crosses_iff]
      exact Or.inr ⟨hux, sbtw_cyclic_left (sbtw_cyclic_left (sbtw_cyclic_left
        (sbtw_cyclic_right hb)))⟩
    refine Set.mem_iUnion.2 ⟨⟨q, hq⟩, ?_⟩
    rcases h' with h' | h'
    · exact Or.inr ⟨g, hcr, (congrArg Prod.snd h').symm⟩
    · exact Or.inl ⟨g, hcr, (congrArg Prod.snd h').symm⟩
  -- the first one
  obtain ⟨u, hmem, hmin⟩ := (hfin.insert (h • x)).exists_minimalFor
    (fun u => {w | IsFamilyLift A (y, w) ∧ SBtw.sbtw x w u}.ncard) _ ⟨h • x, Set.mem_insert _ _⟩
  obtain ⟨hu, hu'⟩ : IsFamilyLift A (y, u) ∧ (u = h • x ∨ SBtw.sbtw x u (h • x)) := by
    rcases hmem with rfl | h'
    · exact ⟨hhx, Or.inl rfl⟩
    · exact ⟨h'.1, Or.inr h'.2⟩
  have hub : SBtw.sbtw y x u := by
    rcases hu' with rfl | hu'
    · exact hb
    obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw x
    simp only [hL] at *
    grind
  refine ⟨(y, u), rfl, hu, hub, fun v hv hvu => ?_⟩
  have hv' : SBtw.sbtw x v (h • x) := by
    rcases hu' with rfl | hu'
    · exact hvu
    exact sbtw_trans_right hvu hu'
  have hsub : {w | IsFamilyLift A (y, w) ∧ SBtw.sbtw x w v} ⊂
      {w | IsFamilyLift A (y, w) ∧ SBtw.sbtw x w u} :=
    ⟨fun w hw => ⟨hw.1, sbtw_trans_right hw.2 hvu⟩,
      fun hss => sbtw_irrefl_right (hss ⟨hv, hvu⟩).2⟩
  have hfin' : {w | IsFamilyLift A (y, w) ∧ SBtw.sbtw x w u}.Finite :=
    hfin.subset fun w hw => ⟨hw.1, by
      rcases hu' with rfl | hu'
      · exact hw.2
      exact sbtw_trans_right hw.2 hu'⟩
  have hlt := Set.ncard_lt_ncard hsub hfin'
  exact (hmin (Set.mem_insert_of_mem _ ⟨hv, hv'⟩) hlt.le).not_gt hlt

/-- The successor as an equivariant permutation of the lifts. -/
theorem exists_nextPerm : ∃ E : Equiv.Perm (familyLifts A),
    (∀ s : familyLifts A, IsNext A (s : C × C) (E s : C × C)) ∧
      ∀ (g : G) (s : familyLifts A), E (g • s) = g • E s := by
  have : Finite (OrientedArcs A) := finite_orientedArcs hA
  choose f hf using fun s : familyLifts A => exists_isNext hC hA s.2
  let F : familyLifts A → familyLifts A := fun s => ⟨f s, (hf s).2.1⟩
  have hF : ∀ (g : G) s, F (g • s) = g • F s := fun g s =>
    Subtype.ext ((hf (g • s)).unique (by simpa using (hf s).smul g))
  have hinj : Function.Injective F := fun s s' e => Subtype.ext
    (IsNext.unique_left s.2 s'.2 (hf s) (by
      rw [show f s = f s' from congrArg Subtype.val e]
      exact hf s'))
  have hsurj : Function.Surjective F := by
    let σ : OrientedArcs A → OrientedArcs A :=
      Quotient.map F fun s t ⟨g, h⟩ => ⟨g, by rw [← h, hF]⟩
    have hσ : Function.Injective σ := by
      intro p q
      induction p using Quotient.inductionOn with
      | _ s =>
        induction q using Quotient.inductionOn with
        | _ t =>
          intro h
          obtain ⟨g, hg⟩ := Quotient.exact h
          exact Quotient.sound ⟨g, hinj (by rw [hF]; exact hg)⟩
    intro t
    obtain ⟨q, hq⟩ := Finite.surjective_of_injective hσ (Quotient.mk _ t)
    induction q using Quotient.inductionOn with
    | _ s =>
      obtain ⟨g, hg⟩ := Quotient.exact hq
      exact ⟨g⁻¹ • s, by rw [hF, inv_smul_eq_iff]; exact hg.symm⟩
  exact ⟨Equiv.ofBijective F ⟨hinj, hsurj⟩, fun s => hf s, hF⟩

end FareySet
