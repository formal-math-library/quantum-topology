import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.InverseComposite
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.InverseEquivalence
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepScalars
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.ValueFaithful
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.BigonSurfaces
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.MovieComparison
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.SquareZero
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.ThirdMoveScalars

/-!
# The maps of second moves

Let a comparison make the two formal entries of a second move at each state units times the
surfaces of the move. The units at the oriented resolutions of the new crossings agree along old
edges, since both kinds of entries commute with them, and at each state the other unit is fixed by
the square of the two new crossings, since only zero kills a formal entry followed by an edge of
it. So the move has exactly one map, a unit times the lift of the formal one, of degree zero and
with a homotopy inverse of degree zero.

## Main results

* `ClarkMorrisonWalker.FormalComparison.exists_moveMap_two_of_bigonEntries`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology UnorientedVirtualTangleDiagram
open VirtualTangleDiagram (ofLinkDiagram)

variable {R : Type} [CommRing R] {ω : Rˣ} {D D' : LinkDiagram} (M : ReidemeisterTwoData D D')
  {h : IsSquareZero R ω D} {h' : IsSquareZero R ω D'}

/-- The entries into the two states over each old one are all that can be nonzero. -/
def IsBigonSupported (φ : disorientedComplex D h ⟶ disorientedComplex D' h') : Prop :=
  ∀ A B', (∀ x, x = M.crossingA ∨ x = M.crossingB → B' ≠ insert x (A.image M.old)) →
    mapEntry φ A B' = 0

/-- A map of the move is supported there. -/
theorem isBigonSupported_of_isDisorientedMoveMap
    {φ : disorientedComplex D h ⟶ disorientedComplex D' h'}
    (hφ : (ReidemeisterMove.two M).IsDisorientedMoveMap φ) : IsBigonSupported M φ :=
  fun A B' hne => by
    have := hφ.2 A B'
    rw [IsBigonEntry, if_neg fun e => e.elim (hne _ (.inr rfl)) (hne _ (.inl rfl))] at this
    exact this

namespace IsBigonSupported

variable {M} {φ : disorientedComplex D h ⟶ disorientedComplex D' h'} (hφ : IsBigonSupported M φ)
include hφ

/-- The square of the two new crossings at a state. -/
theorem add_eq_zero (B : Finset (Fin D.numCrossings)) :
    mapEntry φ B (insert M.crossingA (B.image M.old)) ≫
        edgeMap ω D' _ (insert M.crossingA (insert M.crossingB (B.image M.old))) +
      mapEntry φ B (insert M.crossingB (B.image M.old)) ≫
        edgeMap ω D' _ (insert M.crossingA (insert M.crossingB (B.image M.old))) = 0 := by
  have hab := M.crossingA_ne_crossingB
  have hsum := sum_mapEntry_comp_edgeMap φ B
    (insert M.crossingA (insert M.crossingB (B.image M.old)))
  rw [Finset.sum_eq_add (insert M.crossingA (B.image M.old))
      (insert M.crossingB (B.image M.old))
      (fun e => hab (bigonState_injective M (.inl rfl) (.inr rfl) e).1)
      (fun B' _ hne => by
        rw [hφ B B' fun x hx => by rcases hx with rfl | rfl; exacts [hne.1, hne.2],
          Limits.zero_comp])
      (fun hn => absurd (Finset.mem_univ _) hn) (fun hn => absurd (Finset.mem_univ _) hn),
    Finset.sum_eq_zero fun A _ => by
      rw [hφ A _ fun x hx e => ?_, Limits.comp_zero]
      have ha : M.crossingA ∈ insert x (A.image M.old) := e ▸ Finset.mem_insert_self _ _
      have hb : M.crossingB ∈ insert x (A.image M.old) :=
        e ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      rcases hx with rfl | rfl
      · simp [M.old_ne_crossingB, hab.symm] at hb
      · simp [M.old_ne_crossingA, hab] at ha] at hsum
  exact hsum

/-- The square of a new and an old crossing at a state. -/
theorem comp_edgeMap_eq {B : Finset (Fin D.numCrossings)} {c : Fin D.numCrossings}
    (x : Fin D'.numCrossings) (hx : x = M.crossingA ∨ x = M.crossingB) :
    mapEntry φ B (insert x (B.image M.old)) ≫
        edgeMap ω D' _ (insert x ((insert c B).image M.old)) =
      edgeMap ω D B (insert c B) ≫
        mapEntry φ (insert c B) (insert x ((insert c B).image M.old)) := by
  have hsum := sum_mapEntry_comp_edgeMap φ B (insert x ((insert c B).image M.old))
  rwa [Finset.sum_eq_single (insert x (B.image M.old))
      (fun B' _ hne => by
        by_cases hB' : ∀ y, y = M.crossingA ∨ y = M.crossingB → B' ≠ insert y (B.image M.old)
        · rw [hφ B B' hB', Limits.zero_comp]
        push Not at hB'
        obtain ⟨y, hy, rfl⟩ := hB'
        rw [edgeMap, if_neg, Limits.comp_zero]
        rintro ⟨hsub, -⟩
        have := hsub (Finset.mem_insert_self _ _)
        simp only [Finset.mem_insert, Finset.mem_image] at this
        rcases this with e | ⟨d, -, e⟩
        · exact hne (by rw [e])
        · exact hy.elim (fun h => M.old_ne_crossingA d (e.trans h))
            fun h => M.old_ne_crossingB d (e.trans h))
      (fun hn => absurd (Finset.mem_univ _) hn),
    Finset.sum_eq_single (insert c B)
      (fun A _ hne => by
        rw [hφ A _ fun y hy e => hne (bigonState_injective M hx hy e).2.symm,
          Limits.comp_zero])
      (fun hn => absurd (Finset.mem_univ _) hn)] at hsum

end IsBigonSupported

variable {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}

/-- The formal entries out of a state lie at two states. -/
theorem formalEntry_two_eq_zero {B : Finset (Fin D.numCrossings)}
    {B' : Finset (Fin D'.numCrossings)}
    (h : ∀ x, x = M.crossingA ∨ x = M.crossingB → B' ≠ insert x (B.image M.old)) :
    M.formalEntry R hD hD' B B' = 0 := by
  rw [ReidemeisterTwoData.formalEntry]
  simp only [if_neg (h _ (.inr rfl)), if_neg (h _ (.inl rfl))]

/-- Into the resolution where the strands pass through, the formal entry is an isomorphism. -/
theorem isIso_formalEntry_through (B : Finset (Fin D.numCrossings)) :
    IsIso (M.formalEntry R hD hD' B (insert M.crossingB (B.image M.old))) := by
  obtain ⟨ε, hε⟩ := exists_circleEquiv_of_agree hD hD'
    ((M.liftState_eq B) ▸ M.circlesAgree_identify B) fun q => (M.exists_identify q).imp fun p hp =>
      hp _ (M.liftState_eq B ▸ M.crossingA_not_mem_liftState B)
        (Finset.mem_insert_self _ _)
  rw [ReidemeisterTwoData.formalEntry]
  simp only [if_true]
  rw [show mapPoint M.old M.freeCircle = M.identify from rfl,
    pointSurface_eq_relabel R hD hD' _ ε (BarNatan.Cobordism.matching_eq_of_isEmpty _ _) hε]
  exact Iso.isIso_hom (BarNatan.UndottedCob.relabelIso (k := R) ε
    (BarNatan.Cobordism.matching_eq_of_isEmpty _ _))

namespace FormalComparison

variable {G : BarNatan.UndottedCob R 0 ⥤ UndottedDisorientedCob R ω} [G.Additive] [G.Linear R]
  [BarNatan.IsValueFaithful G] (κ : FormalComparison G hD) (κ' : FormalComparison G hD')

section lift

variable {φ₀ : (ofLinkDiagram D).bracket R hD ⟶ (ofLinkDiagram D').bracket R hD'}
  (hφ₀ : (ReidemeisterMove.two M).IsFormalMoveMap R hD hD' φ₀)
include hφ₀

omit [G.Linear R] [BarNatan.IsValueFaithful G] in
/-- The entries of the lift of a formal map of the move. -/
theorem mapEntry_lift_two {B : Finset (Fin D.numCrossings)} {x : Fin D'.numCrossings}
    (hx : x = M.crossingA ∨ x = M.crossingB) :
    mapEntry (κ.lift κ' (h := h) (h' := h') φ₀) B (insert x (B.image M.old)) =
      κ.entry κ' (M.formalEntry R hD hD' B (insert x (B.image M.old))) :=
  (dif_pos (stateHeight_bigonState M hx B)).trans ((κ.lift_f_apply κ' φ₀ _ _ _).trans
    (congrArg (κ.entry κ') (hφ₀ _ ⟨B, rfl⟩ ⟨_, stateHeight_bigonState M hx B⟩)))

omit [G.Linear R] [BarNatan.IsValueFaithful G] in
/-- The lift of a formal map of the move is supported at the two states over each old one. -/
theorem isBigonSupported_lift : IsBigonSupported M (κ.lift κ' (h := h) (h' := h') φ₀) :=
  fun B B' hne => by
    by_cases hr : stateHeight D' B' = stateHeight D B
    · refine (dif_pos hr).trans ((κ.lift_f_apply κ' φ₀ _ _ _).trans ?_)
      exact (congrArg (κ.entry κ') ((hφ₀ _ ⟨B, rfl⟩ ⟨B', hr⟩).trans
        (formalEntry_two_eq_zero M hne))).trans (κ.entry_zero κ')
    · exact mapEntry_eq_zero _ hr

end lift

omit [G.Additive] in
/-- Only zero kills the formal entry into the resolution through followed by an edge, or by two
edges. -/
theorem eq_zero_of_smul_through (h2 : ∀ c : R, 2 * c = 0 → c = 0)
    {B : Finset (Fin D.numCrossings)} {C : Finset (Fin D'.numCrossings)}
    (hBC : insert M.crossingB (B.image M.old) ⋖ C) (c : R) :
    (c • (κ.entry κ' (M.formalEntry R hD hD' B (insert M.crossingB (B.image M.old))) ≫
      edgeMap ω D' _ C) = 0 → c = 0) ∧
    ∀ E, C ⋖ E →
      c • (κ.entry κ' (M.formalEntry R hD hD' B (insert M.crossingB (B.image M.old))) ≫
        edgeMap ω D' _ C ≫ edgeMap ω D' C E) = 0 → c = 0 := by
  have := isIso_formalEntry_through (R := R) (hD := hD) (hD' := hD') M B
  refine ⟨fun hc => ?_, fun E hCE hc => ?_⟩
  · rw [← κ'.entry_edgeMatrix, ← entry_comp] at hc
    have hc' := κ.map_smul_eq_zero_of_smul_entry κ' hc
    rw [← Linear.comp_smul, G.map_comp, Preadditive.IsIso.comp_left_eq_zero] at hc'
    exact eq_zero_of_smul_edgeEntry R hBC (BarNatan.IsValueFaithful.localValue_eq_zero _ hc')
  · rw [← κ'.entry_edgeMatrix, ← κ'.entry_edgeMatrix, ← entry_comp, ← entry_comp] at hc
    have hc' := κ.map_smul_eq_zero_of_smul_entry κ' hc
    rw [← Linear.comp_smul, G.map_comp, Preadditive.IsIso.comp_left_eq_zero] at hc'
    exact eq_zero_of_smul_edgeEntry_comp h2 hBC hCE
      (BarNatan.IsValueFaithful.localValue_eq_zero _ hc')

/-- Only zero kills an entry of the lift at a new crossing followed by the edge of the other,
and an old edge followed by an entry. -/
theorem eq_zero_of_smul_bigon (h2 : ∀ c : R, 2 * c = 0 → c = 0)
    {φ₀ : (ofLinkDiagram D).bracket R hD ⟶ (ofLinkDiagram D').bracket R hD'}
    (hφ₀ : (ReidemeisterMove.two M).IsFormalMoveMap R hD hD' φ₀)
    (B : Finset (Fin D.numCrossings)) {x : Fin D'.numCrossings}
    (hx : x = M.crossingA ∨ x = M.crossingB) (c : R) :
    (c • (κ.entry κ' (M.formalEntry R hD hD' B (insert x (B.image M.old))) ≫
      edgeMap ω D' _ (insert M.crossingA (insert M.crossingB (B.image M.old)))) = 0 → c = 0) ∧
    ∀ a ∉ B, c • (edgeMap ω D B (insert a B) ≫
      κ.entry κ' (M.formalEntry R hD hD' (insert a B)
        (insert x ((insert a B).image M.old)))) = 0 → c = 0 := by
  have hab := M.crossingA_ne_crossingB
  have hsup := κ.isBigonSupported_lift M κ' (h := isSquareZero R ω D)
      (h' := isSquareZero R ω D') hφ₀
  have hcov : ∀ A : Finset (Fin D.numCrossings), insert M.crossingB (A.image M.old) ⋖
      insert M.crossingA (insert M.crossingB (A.image M.old)) := fun A =>
    Finset.covBy_insert (by simp [M.old_ne_crossingA, hab])
  have hswap : ∀ A : Finset (Fin D.numCrossings),
      κ.entry κ' (M.formalEntry R hD hD' A (insert M.crossingB (A.image M.old))) ≫
          edgeMap ω D' _ (insert M.crossingA (insert M.crossingB (A.image M.old))) =
        -(κ.entry κ' (M.formalEntry R hD hD' A (insert M.crossingA (A.image M.old))) ≫
          edgeMap ω D' _ (insert M.crossingA (insert M.crossingB (A.image M.old)))) := fun A => by
    have e := eq_neg_of_add_eq_zero_right (hsup.add_eq_zero A)
    rwa [κ.mapEntry_lift_two M κ' hφ₀ (.inr rfl),
      κ.mapEntry_lift_two M κ' hφ₀ (.inl rfl)] at e
  constructor
  · intro hc
    refine (κ.eq_zero_of_smul_through M κ' h2 (hcov B) c).1 ?_
    rcases hx with rfl | rfl
    · rw [hswap, smul_neg, hc, neg_zero]
    · exact hc
  · intro a ha hc
    have hcov₁ : insert M.crossingB (B.image M.old) ⋖
        insert M.crossingB ((insert a B).image M.old) := by
      rw [Finset.image_insert, Finset.insert_comm M.crossingB (M.old a)]
      exact Finset.covBy_insert fun h => ha ((old_mem_bigonState_iff M (.inr rfl) a).1 h)
    refine (κ.eq_zero_of_smul_through M κ' h2 hcov₁ c).2 _ (hcov _) ?_
    have e := hsup.comp_edgeMap_eq (B := B) (c := a) M.crossingB (.inr rfl)
    rw [κ.mapEntry_lift_two M κ' hφ₀ (.inr rfl), κ.mapEntry_lift_two M κ' hφ₀ (.inr rfl)] at e
    rw [← Category.assoc, e, Category.assoc]
    rcases hx with rfl | rfl
    · rw [hswap, Preadditive.comp_neg, smul_neg, ← Category.assoc, ← Linear.smul_comp, hc,
        Limits.zero_comp, neg_zero]
    · rw [← Category.assoc, ← Linear.smul_comp, hc, Limits.zero_comp]

/-- A second move has exactly one map, of degree zero and with a homotopy inverse of degree zero,
and it is a unit times the lift of the formal one, if at each state the two formal entries are
made units times the surfaces of the move, of Euler characteristic zero at the oriented
resolution. -/
theorem exists_moveMap_two_of_bigonEntries (h2 : ∀ c : R, 2 * c = 0 → c = 0)
    (hω : (ω : R) ^ 2 = -1)
    (hG : ∀ (X Y : BarNatan.UndottedCob R 0) (n : ℤ) (x : X ⟶ Y),
      x ∈ BarNatan.UndottedCob.homDegree R n X Y →
        G.map x ∈ UndottedDisorientedCob.ofEulerChar R ω n _ _)
    (hchi : ∀ B, (stateSurface (isSeamPairing_bigonMate M B
      (insert (orientedCrossing M) (B.image M.old))) (bigonJoin M)).eulerChar = 0)
    (hentry : ∀ B x, x = M.crossingA ∨ x = M.crossingB → ∃ u : Rˣ,
      κ.entry κ' (M.formalEntry R hD hD' B (insert x (B.image M.old))) =
        (u : R) • bigonHom M B x R ω) :
    ∃ φ : disorientedComplex D h ⟶ disorientedComplex D' h',
      (ReidemeisterMove.two M).IsDisorientedMoveMap φ ∧ IsHomogeneous φ 0 ∧
      (∃ ψ : disorientedComplex D' h' ⟶ disorientedComplex D h,
        (ReidemeisterMove.two M).IsDisorientedInverseMoveMap ψ ∧ IsHomogeneous ψ 0) ∧
      (∀ φ' : disorientedComplex D h ⟶ disorientedComplex D' h',
        (ReidemeisterMove.two M).IsDisorientedMoveMap φ' → φ' = φ) ∧
      ∃ (v : Rˣ) (φ₀ : _), (ReidemeisterMove.two M).IsFormalMoveMap R hD hD' φ₀ ∧
        φ = κ.lift (κ'.scale v) φ₀ := by
  obtain ⟨⟨φ₀, hφ₀, hdeg⟩, ψ₀, hψ₀, hdeg'⟩ :=
    (ReidemeisterMove.two M).exists_isFormalMoveMap R hD hD'
  have ho := orientedCrossing_eq_or M
  choose u hu using fun B => hentry B _ ho
  -- the units at the ends of an old edge agree
  have hstep : ∀ B a, a ∉ B → u (insert a B) = u B := fun B a ha => by
    have e := (κ.isBigonSupported_lift M κ' (h := h) (h' := h') hφ₀).comp_edgeMap_eq
      (B := B) (c := a) _ ho
    rw [κ.mapEntry_lift_two M κ' hφ₀ ho, κ.mapEntry_lift_two M κ' hφ₀ ho, hu, hu,
      Linear.smul_comp, bigonHom_comp_edgeMap M ha ((hchi B).trans (hchi _).symm),
      ← Linear.comp_smul, ← sub_eq_zero, ← Preadditive.comp_sub, ← sub_smul,
      Linear.comp_smul] at e
    refine (Units.ext (sub_eq_zero.1 ?_)).symm
    refine (κ.eq_zero_of_smul_bigon M κ' h2 hφ₀ B ho _).2 a ha ?_
    rw [hu, Linear.comp_smul, smul_smul, mul_comm, ← smul_smul, e, smul_zero]
  have hconst : ∀ B, u B = u ∅ := fun B => by
    induction B using Finset.induction_on with
    | empty => rfl
    | insert a B ha ih => rw [hstep B a ha, ih]
  let v : Rˣ := (u ∅)⁻¹
  have hsup := κ.isBigonSupported_lift M (κ'.scale v) (h := h) (h' := h') hφ₀
  have hentries : ∀ B x, x = M.crossingA ∨ x = M.crossingB → ∃ w : Rˣ,
      mapEntry (κ.lift (κ'.scale v) (h := h) (h' := h') φ₀) B (insert x (B.image M.old)) =
          (w : R) • bigonHom M B x R ω ∧
        (D'.isPositive x = false → w = 1) := by
    intro B x hx
    rw [κ.mapEntry_lift_two M _ hφ₀ hx, κ.entry_scale κ']
    by_cases hp : D'.isPositive x = false
    · have hxo : x = orientedCrossing M := by
        have hab' := isPositive_crossingB M
        unfold orientedCrossing
        cases hA : D'.isPositive M.crossingA <;> rcases hx with rfl | rfl <;>
          simp [hA, hab'] at hp ⊢
      subst hxo
      exact ⟨1, by rw [hu, hconst, smul_smul, ← Units.val_mul, inv_mul_cancel], fun _ => rfl⟩
    · obtain ⟨w, hw⟩ := hentry B x hx
      exact ⟨v * w, by rw [hw, smul_smul, Units.val_mul], fun h => absurd h hp⟩
  have hmove : (ReidemeisterMove.two M).IsDisorientedMoveMap
      (κ.lift (κ'.scale v) (h := h) (h' := h') φ₀) := by
    refine ⟨hω, fun B B' => ?_⟩
    by_cases hB' : ∀ x, x = M.crossingA ∨ x = M.crossingB → B' ≠ insert x (B.image M.old)
    · rw [IsBigonEntry, if_neg fun e => e.elim (hB' _ (.inr rfl)) (hB' _ (.inl rfl))]
      exact hsup B B' hB'
    push Not at hB'
    obtain ⟨x, hx, rfl⟩ := hB'
    obtain ⟨w, hw, hw1⟩ := hentries B x hx
    rw [hw]
    exact isBigonEntry_bigonHom M B R ω hx w.isUnit fun hp => by rw [hw1 hp, Units.val_one]
  obtain ⟨H₁⟩ := ReidemeisterMove.IsFormalMoveMap.nonempty_homotopy_comp (m := .two M) hφ₀ hψ₀
  obtain ⟨H₂⟩ :=
    ReidemeisterMove.IsFormalMoveMap.nonempty_homotopy_inverse_comp_two (M := M) hφ₀ hψ₀
  obtain ⟨ψ, hψ, K₁, K₂⟩ := κ.exists_homotopy_inverse (κ'.scale v) (h := h) (h' := h')
    ⟨φ₀, ψ₀, H₁, H₂⟩
  refine ⟨_, hmove, κ.isHomogeneous_lift_of_isHomogeneousMap _ hG (by rwa [add_zero]),
    ⟨ψ, ⟨_, hmove, K₁, K₂⟩, hψ ▸
      (κ'.scale v).isHomogeneous_lift_of_isHomogeneousMap κ hG (by rwa [add_zero])⟩,
    fun φ' hφ' => hom_ext_mapEntry fun B B' => ?_, v, φ₀, hφ₀, rfl⟩
  have hsup' := isBigonSupported_of_isDisorientedMoveMap M hφ'
  by_cases hB' : ∀ x, x = M.crossingA ∨ x = M.crossingB → B' ≠ insert x (B.image M.old)
  · exact (hsup' B B' hB').trans (hsup B B' hB').symm
  push Not at hB'
  obtain ⟨x, hx, rfl⟩ := hB'
  -- where both new crossings are oriented the two maps agree
  have horiented : ∀ y, y = M.crossingA ∨ y = M.crossingB → D'.isPositive y = false →
      mapEntry φ' B (insert y (B.image M.old)) =
        mapEntry (κ.lift (κ'.scale v) (h := h) (h' := h') φ₀) B (insert y (B.image M.old)) := by
    intro y hy hp
    obtain ⟨u', hu', hu'1⟩ := exists_unit_of_isBigonEntry M B hy (hφ'.2 B _)
    obtain ⟨w, hw, hw1⟩ := hentries B y hy
    rw [hu', hw, hu'1 hp, hw1 hp]
  by_cases hp : D'.isPositive x = false
  · exact horiented x hx hp
  obtain ⟨u', hu', -⟩ := exists_unit_of_isBigonEntry M B hx (hφ'.2 B _)
  obtain ⟨w, hw, -⟩ := hentries B x hx
  -- the other unit is fixed by the square of the new crossings
  have hdiff : (mapEntry φ' B (insert x (B.image M.old)) -
      mapEntry (κ.lift (κ'.scale v) (h := h) (h' := h') φ₀) B (insert x (B.image M.old))) ≫
      edgeMap ω D' _ (insert M.crossingA (insert M.crossingB (B.image M.old))) = 0 := by
    have e₁ := hsup'.add_eq_zero B
    have e₂ := hsup.add_eq_zero B
    have hab' := isPositive_crossingB M
    rw [Preadditive.sub_comp, sub_eq_zero]
    rcases hx with rfl | rfl
    · rw [horiented _ (.inr rfl) (by simpa [hab'] using hp)] at e₁
      exact add_right_cancel (e₁.trans e₂.symm)
    · rw [horiented _ (.inl rfl) (by simpa [hab'] using hp)] at e₁
      exact add_left_cancel (e₁.trans e₂.symm)
  obtain ⟨w₀, hw₀⟩ := hentry B x hx
  rw [hu', hw, ← sub_smul, Linear.smul_comp] at hdiff
  rw [hu', hw, show (u' : R) = w from sub_eq_zero.1 ((κ.eq_zero_of_smul_bigon M κ' h2 hφ₀ B hx _).1
    (by rw [hw₀, Linear.smul_comp, smul_comm, hdiff, smul_zero]))]

end FormalComparison

end Canon.ClarkMorrisonWalker

end
