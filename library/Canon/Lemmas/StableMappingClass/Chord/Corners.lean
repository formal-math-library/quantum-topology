/-
Orbits of corners of a chord system and the counts of faces and arcs.
-/
import Canon.Lemmas.StableMappingClass.Chord.Walk
import Canon.Lemmas.StableMappingClass.Chord.CycleCount
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Fin

/-!
# Corners of a system up to the group

Modulo the group a chord system has finitely many corners and the turn is a permutation of them.
Its cycles are the faces.  For two systems `E ⊆ E'` the turn of `E'` is the turn of `E` spliced
into the new corners, times one transposition for each new arc; this compares the numbers of
faces.

## Main definitions

* `faceCount`, `arcCount`, `boundaryChords`.

## Main results

* `faceCount_le_add`, `faceCount_parity`, `faceCount_add_le`.
-/

open Equiv Equiv.Perm

namespace StableMappingClass.Chord

variable {π P : Type*} [Group π] [MulAction π P] [LinearOrder P]
variable (H : Subgroup π) (Q : Set P) (E E' : Set (Sym2 P))

/-- The chords from a point to the next one. -/
def boundaryChords : Set (Sym2 P) :=
  {c | ∃ x y, c = s(x, y) ∧ IsNext Q x y}

/-- Two corners are translates of each other. -/
def CornerRel (c d : {c : P × P // IsCorner Q E c}) : Prop :=
  ∃ g ∈ H, (g • c.1.1, g • c.1.2) = d.1

/-- The corners up to the group. -/
abbrev CornerOrbit : Type _ :=
  Quot (CornerRel H Q E)

/-- Two corners follow each other in a face, up to the group. -/
def FaceStep (p q : CornerOrbit H Q E) : Prop :=
  ∃ c d, Quot.mk _ c = p ∧ Quot.mk _ d = q ∧ Turn E c.1 d.1

/-- The number of faces of a system up to the group. -/
noncomputable def faceCount : ℕ :=
  Nat.card (Quot (FaceStep H Q E))

/-- Two chords are translates of each other. -/
def ChordRel (c d : {c : Sym2 P // c ∈ E ∧ IsEssential Q c}) : Prop :=
  ∃ g ∈ H, translate g c.1 = d.1

/-- The arcs of a system up to the group. -/
abbrev ArcOrbit : Type _ :=
  Quot (ChordRel H Q E)

/-- The number of arcs of a system up to the group. -/
noncomputable def arcCount : ℕ :=
  Nat.card (ArcOrbit H Q E)

variable {H Q E E'}

/-- Equal orbits of corners come from translates. -/
theorem cornerOrbit_mk_eq_iff {c d : {c : P × P // IsCorner Q E c}} :
    (Quot.mk _ c : CornerOrbit H Q E) = Quot.mk _ d ↔ CornerRel H Q E c d := by
  refine ⟨fun h => ?_, Quot.sound⟩
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel _ _ h => exact h
  | refl c => exact ⟨1, H.one_mem, by simp⟩
  | symm c d _ ih =>
    obtain ⟨g, hg, e⟩ := ih
    exact ⟨g⁻¹, H.inv_mem hg, by rw [← e]; simp⟩
  | trans c d e _ _ ih ih' =>
    obtain ⟨g, hg, h⟩ := ih
    obtain ⟨k, hk, h'⟩ := ih'
    refine ⟨k * g, H.mul_mem hk hg, ?_⟩
    rw [← h', ← h]
    simp [mul_smul]

/-- Equal orbits of arcs come from translates. -/
theorem arcOrbit_mk_eq_iff {c d : {c : Sym2 P // c ∈ E ∧ IsEssential Q c}} :
    (Quot.mk _ c : ArcOrbit H Q E) = Quot.mk _ d ↔ ChordRel H Q E c d := by
  refine ⟨fun h => ?_, Quot.sound⟩
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel _ _ h => exact h
  | refl c => exact ⟨1, H.one_mem, by simp⟩
  | symm c d _ ih =>
    obtain ⟨g, hg, e⟩ := ih
    exact ⟨g⁻¹, H.inv_mem hg, by rw [← e]; simp⟩
  | trans c d e _ _ ih ih' =>
    obtain ⟨g, hg, h⟩ := ih
    obtain ⟨k, hk, h'⟩ := ih'
    exact ⟨k * g, H.mul_mem hk hg, by rw [translate_mul, h, h']⟩

section Setting

variable (hA : IsActing H Q) (hE : IsSystem H Q E)

include hA hE

/-- Translates of neighbouring chords are chords of the same kind. -/
theorem isCorner_smul {g : π} (hg : g ∈ H) {c : P × P} (hc : IsCorner Q E c) :
    IsCorner Q E (g • c.1, g • c.2) := by
  refine ⟨hE.translate_mem g hg _ hc.1, fun h => hc.2 ⟨hE.mem _ _ hc.1, hE.mem_right hc.1,
    hE.ne _ _ hc.1, fun z hz k => h.2.2.2 (g • z) (hA.smul_mem g hg z hz)
      (hA.between_smul g hg _ (hE.mem _ _ hc.1) z hz _ (hE.mem_right hc.1) k)⟩⟩

/-- There are finitely many corners up to the group. -/
theorem finite_cornerOrbit : Finite (CornerOrbit H Q E) := by
  classical
  obtain ⟨F, hF⟩ := hE.finite_orbits
  let S : Set {c : P × P // IsCorner Q E c} := {c | s(c.1.1, c.1.2) ∈ F}
  have hS : S.Finite := by
    refine ((F.finite_toSet.biUnion fun d _ =>
      (d.toFinset ×ˢ d.toFinset).finite_toSet).preimage Subtype.val_injective.injOn).subset ?_
    exact fun c hc => Set.mem_biUnion hc (by simp)
  refine Set.finite_univ_iff.mp ((hS.image (Quot.mk (CornerRel H Q E))).subset ?_)
  rintro ⟨c⟩ -
  obtain ⟨g, hg, d, hd, hgd⟩ := hF _ c.2.1
  have hd' : s(g⁻¹ • c.1.1, g⁻¹ • c.1.2) = d := by
    rw [← translate_mk, ← hgd, translate_inv_translate]
  refine ⟨⟨_, isCorner_smul hA hE (H.inv_mem hg) c.2⟩, ?_, Quot.sound ⟨g, hg, by simp⟩⟩
  exact (hd'.symm ▸ hd : s(g⁻¹ • c.1.1, g⁻¹ • c.1.2) ∈ F)

/-- There are finitely many arcs up to the group. -/
theorem finite_arcOrbit : Finite (ArcOrbit H Q E) := by
  obtain ⟨F, hF⟩ := hE.finite_orbits
  refine Set.finite_univ_iff.mp (((F.finite_toSet.preimage Subtype.val_injective.injOn).image
    (Quot.mk (ChordRel H Q E))).subset ?_)
  rintro ⟨c⟩ -
  obtain ⟨g, hg, d, hd, hgd⟩ := hF _ c.2.1
  have hd' : d = translate g⁻¹ c.1 := by rw [← hgd, translate_inv_translate]
  refine ⟨⟨d, hd' ▸ hE.translate_mem _ (H.inv_mem hg) _ c.2.1, ?_⟩, hd,
    Quot.sound ⟨g, hg, hgd⟩⟩
  intro x y hxy
  have hc : c.1 = s(g • x, g • y) := by rw [← hgd, hxy, translate_mk]
  obtain ⟨z, hz, hb⟩ := c.2.2 _ _ hc
  have hxyE : s(g • x, g • y) ∈ E := hc ▸ c.2.1
  refine ⟨g⁻¹ • z, hA.smul_mem _ (H.inv_mem hg) z hz, ?_⟩
  simpa using hA.between_smul _ (H.inv_mem hg) _ (hE.mem _ _ hxyE) _ hz _ (hE.mem_right hxyE) hb

/-- The turn as a map on orbits of corners. -/
theorem existsUnique_turnOrbit (hB : HasBoundary Q E) (p : CornerOrbit H Q E) :
    ∃! q, FaceStep H Q E p q := by
  induction p using Quot.ind with
  | mk c =>
    obtain ⟨d, hd⟩ := exists_turn hA hE hB c.2
    refine ⟨Quot.mk _ ⟨d, hd.isCorner hE⟩, ⟨c, _, rfl, rfl, hd⟩, ?_⟩
    rintro _ ⟨c', d', hc', rfl, hd'⟩
    obtain ⟨g, hg, e⟩ := cornerOrbit_mk_eq_iff.mp hc'.symm
    have := hd.smul hA hE hg
    rw [e] at this
    exact Quot.sound (show CornerRel H Q E d' ⟨d, _⟩ from
      ⟨g⁻¹, H.inv_mem hg, by rw [← this.right_unique hd']; simp⟩)

/-- Two orbits with the same turn are equal. -/
theorem faceStep_left_unique {p p' q : CornerOrbit H Q E} (h : FaceStep H Q E p q)
    (h' : FaceStep H Q E p' q) : p = p' := by
  obtain ⟨c, d, rfl, rfl, hd⟩ := h
  obtain ⟨c', d', rfl, hq, hd'⟩ := h'
  obtain ⟨g, hg, e⟩ := cornerOrbit_mk_eq_iff.mp hq.symm
  have := hd.smul hA hE hg
  rw [e] at this
  exact Quot.sound ⟨g, hg, this.left_unique hd'⟩

/-- The turn permutes the orbits of corners. -/
theorem exists_turnPerm (hB : HasBoundary Q E) :
    ∃ τ : Perm (CornerOrbit H Q E), ∀ p, FaceStep H Q E p (τ p) := by
  choose f hf using fun p => (existsUnique_turnOrbit hA hE hB p).exists
  have := finite_cornerOrbit hA hE
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun p p' e =>
    faceStep_left_unique hA hE (hf p) (e ▸ hf p')), hf⟩

/-- The faces are the cycles of the turn. -/
theorem faceCount_eq_cycleCount (hB : HasBoundary Q E) {τ : Perm (CornerOrbit H Q E)}
    (hτ : ∀ p, FaceStep H Q E p (τ p)) : faceCount H Q E = cycleCount τ := by
  have huniq : ∀ p q, FaceStep H Q E p q → τ p = q := fun p q h =>
    (existsUnique_turnOrbit hA hE hB p).unique (hτ p) h
  refine Nat.card_congr (Quot.congrRight fun p q => Iff.rfl) |>.trans (Nat.card_congr
    { toFun := Quot.lift (Quotient.mk (SameCycle.setoid τ)) fun p q h =>
        Quotient.sound (huniq p q h ▸ sameCycle_apply_right.2 (SameCycle.refl τ p))
      invFun := Quotient.lift (Quot.mk _) fun p q h => ?_
      left_inv := by rintro ⟨p⟩; rfl
      right_inv := by rintro ⟨p⟩; rfl })
  have := finite_cornerOrbit hA hE
  obtain ⟨n, rfl⟩ := SameCycle.exists_nat_pow_eq h
  clear h
  induction n with
  | zero => rfl
  | succ n ih => exact ih.trans (Quot.sound (by rw [pow_succ', Perm.mul_apply]; exact hτ _))

end Setting

/-- An involution is a product of the transpositions of its moved pairs. -/
theorem exists_swapProd_involution {β : Type*} [Finite β] [DecidableEq β] (ε : Perm β)
    (hε : ∀ x, ε (ε x) = x) :
    ∃ l : List (β × β), swapProd l = ε ∧ (∀ p ∈ l, p.1 ≠ p.2 ∧ ε p.1 = p.2) ∧
      2 * l.length = {x | ε x ≠ x}.ncard := by
  obtain ⟨n, hn⟩ : ∃ n, {x | ε x ≠ x}.ncard = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing ε with
  | _ n ih =>
    subst hn
    by_cases hall : ∀ x, ε x = x
    · refine ⟨[], ?_, by simp, ?_⟩
      · ext x
        simp [swapProd, hall]
      · simp [hall]
    push Not at hall
    obtain ⟨a, ha⟩ := hall
    have hset : {x | (swap a (ε a) * ε) x ≠ x} = {x | ε x ≠ x} \ {a, ε a} := by
      ext x
      have := hε a
      have := hε x
      simp only [ne_eq, Perm.mul_apply, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_insert_iff,
        Set.mem_singleton_iff, swap_apply_def]
      grind
    have hcard : ({x | ε x ≠ x} \ {a, ε a}).ncard + 2 = {x | ε x ≠ x}.ncard := by
      have hsub : ({a, ε a} : Set β) ⊆ {x | ε x ≠ x} := by
        rintro x (rfl | rfl)
        · exact ha
        · simpa [hε a] using Ne.symm ha
      rw [← Set.ncard_pair (Ne.symm ha), Set.ncard_sdiff_add_ncard_of_subset hsub]
    obtain ⟨l, hl, hl', hlen⟩ := ih _ (by rw [hset]; omega) (swap a (ε a) * ε) (fun x => by
      have := hε a
      have := hε x
      simp only [Perm.mul_apply, swap_apply_def]
      grind) rfl
    refine ⟨(a, ε a) :: l, by rw [swapProd_cons, hl, ← mul_assoc, swap_mul_self, one_mul], ?_, ?_⟩
    · rintro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨Ne.symm ha, rfl⟩
      · obtain ⟨h1, h2⟩ := hl' p hp
        refine ⟨h1, ?_⟩
        have := hε a
        simp only [Perm.mul_apply, swap_apply_def] at h2
        grind
    · rw [List.length_cons, ← hcard, mul_add, hlen, hset]

section Pair

variable (hA : IsActing H Q) (hE : IsSystem H Q E) (hE' : IsSystem H Q E')
  (hB : HasBoundary Q E) (hsub : E ⊆ E')

/-- The corner of the smaller system whose gap contains a corner of the larger one. -/
def Coarsens (E : Set (Sym2 P)) (c d : P × P) : Prop :=
  d.1 = c.1 ∧ s(c.1, d.2) ∈ E ∧ (d.2 = c.2 ∨ (s(c.1, c.2) ∉ E ∧ Between c.1 c.2 d.2 ∧
    ∀ z, s(c.1, z) ∈ E → ¬Between c.2 z d.2))

omit [Group π] [MulAction π P] in
/-- The coarsening of a corner is unique. -/
theorem Coarsens.unique {c d d' : P × P} (h : Coarsens E c d) (h' : Coarsens E c d') : d = d' := by
  obtain ⟨e, h1, h2⟩ := h
  obtain ⟨e', h1', h2'⟩ := h'
  refine Prod.ext (e.trans e'.symm) ?_
  grind [Between]

include hA hE hE' hB hsub

omit hsub in
/-- Every corner of a larger system has a coarsening. -/
theorem exists_coarsens {c : P × P} (hc : IsCorner Q E' c) :
    ∃ d, Coarsens E c d ∧ IsCorner Q E d := by
  by_cases h : s(c.1, c.2) ∈ E
  · exact ⟨c, ⟨rfl, h, Or.inl rfl⟩, h, hc.2⟩
  have h1 := hE'.mem _ _ hc.1
  have h2 := hE'.mem_right hc.1
  have h3 := hE'.ne _ _ hc.1
  obtain ⟨w, hw, hwE⟩ := hB.exists_prev _ h1 _ h2 h3.symm
  have hw' : s(c.1, w) ∈ E := Sym2.eq_swap ▸ hwE
  have hb : Between c.1 c.2 w := by
    have := hw.2.2.2 _ h2
    have := hw.2.2.1
    have : c.2 ≠ w := fun e => h (e ▸ hw')
    grind [Between]
  obtain ⟨y, hy, hby, hmin⟩ := exists_first_neighbour hA hE hw' hb
  exact ⟨(c.1, y), ⟨rfl, hy, Or.inr ⟨h, hby, hmin⟩⟩, hy, fun hn => hn.2.2.2 _ h2 hby⟩

omit [Group π] [MulAction π P] hA hE hE' hB in
/-- A corner is its own coarsening. -/
theorem coarsens_self {c : P × P} (hc : IsCorner Q E c) :
    IsCorner Q E' c ∧ Coarsens E c c :=
  ⟨⟨hsub hc.1, hc.2⟩, rfl, hc.1, Or.inl rfl⟩

omit hB hsub in
/-- Coarsening commutes with translations. -/
theorem Coarsens.smul {g : π} (hg : g ∈ H) {c d : P × P} (hc : IsCorner Q E' c)
    (h : Coarsens E c d) : Coarsens E (g • c.1, g • c.2) (g • d.1, g • d.2) := by
  obtain ⟨e, h1, h2⟩ := h
  refine ⟨congrArg (g • ·) e, hE.translate_mem g hg _ h1,
    h2.imp (congrArg (g • ·)) fun ⟨k1, k2, k3⟩ =>
    ⟨fun k => k1 ?_, hA.between_smul g hg _ (hE'.mem _ _ hc.1) _ (hE'.mem_right hc.1) _
      (hE.mem_right h1) k2, fun z hz k => ?_⟩⟩
  · simpa using hE.translate_mem g⁻¹ (H.inv_mem hg) _ k
  · have hz' : s(c.1, g⁻¹ • z) ∈ E := by
      simpa using hE.translate_mem g⁻¹ (H.inv_mem hg) _ hz
    exact k3 _ hz' ((hA.between_smul_iff hg (hE'.mem_right hc.1) (hE.mem_right hz')
      (hE.mem_right h1)).1 (by rwa [smul_inv_smul]))

omit [Group π] [MulAction π P] hA hE hE' hB in
/-- The turn in the larger system either reaches a new chord inside the same gap or is the turn
of the smaller system. -/
theorem turn_cases {c d d' : P × P} (ht : Turn E' c d) (hv : Coarsens E c d') :
    (s(c.1, d.1) ∉ E ∧ Coarsens E (c.1, d.1) d') ∨
      (s(c.1, d.1) ∈ E ∧ Turn E d' d) := by
  obtain ⟨e, h1, h2, h3, h4⟩ := ht
  obtain ⟨e', k1, k2⟩ := hv
  by_cases h : s(c.1, d.1) ∈ E
  · refine Or.inr ⟨h, e.trans e'.symm, ?_⟩
    rw [IsBefore, e']
    refine ⟨h, k1, ?_, fun z hz k => ?_⟩
    · grind [Between]
    · have := h4 z (hsub hz)
      have : z = c.2 → s(c.1, c.2) ∈ E := fun e => e ▸ hz
      have := k2.imp id fun h => h.2.2 z hz
      grind [Between]
  · refine Or.inl ⟨h, e', k1, Or.inr ⟨h, ?_, fun z hz k => ?_⟩⟩
    · have := h4 _ (hsub k1)
      grind [Between]
    · have := h4 z (hsub hz)
      have : z = c.2 → s(c.1, c.2) ∈ E := fun e => e ▸ hz
      have := k2.imp id fun h => h.2.2 z hz
      grind [Between]

omit hA hE hsub in
/-- The new chords are essential. -/
theorem isEssential_of_notMem {x y : P} (h : s(x, y) ∈ E') (h' : s(x, y) ∉ E) :
    IsEssential Q s(x, y) := by
  intro u v e
  have hu : s(u, v) ∈ E' := e ▸ h
  have hu' : s(u, v) ∉ E := e ▸ h'
  by_contra hcon
  push Not at hcon
  obtain ⟨w, hw, hwE⟩ := hB.exists_next u (hE'.mem _ _ hu) v (hE'.mem_right hu) (hE'.ne _ _ hu).symm
  exact hu' (hw.right_unique ⟨hE'.mem _ _ hu, hE'.mem_right hu, hE'.ne _ _ hu, hcon⟩ ▸ hwE)

omit hA hE hsub in
/-- A new chord gives a corner at each end. -/
theorem isCorner_of_notMem {x y : P} (h : s(x, y) ∈ E') (h' : s(x, y) ∉ E) :
    IsCorner Q E' (x, y) := by
  refine ⟨h, fun hn => ?_⟩
  obtain ⟨z, hz, hb⟩ := isEssential_of_notMem hE' hB h h' x y rfl
  exact hn.2.2.2 z hz hb

/-- **Comparison of faces.**  With `k` new arcs, the permutation of the corners of `E'` is a
product of `k` transpositions with one that has as many cycles as `E` has faces. -/
theorem exists_comparison :
    ∃ (σ τ : Perm (CornerOrbit H Q E')) (l : List (CornerOrbit H Q E' × CornerOrbit H Q E')),
      (haveI := Classical.decEq (CornerOrbit H Q E'); swapProd l * σ) = τ ∧
      cycleCount τ = faceCount H Q E' ∧ cycleCount σ = faceCount H Q E ∧
      (∀ p, FaceStep H Q E' p (τ p)) ∧ (∀ p ∈ l, p.1 ≠ p.2) ∧
      l.length + arcCount H Q E = arcCount H Q E' ∧
      ∀ (c : {c : P × P // IsCorner Q E' c}) (hc : IsCorner Q E' (c.1.2, c.1.1)),
        s(c.1.1, c.1.2) ∉ E →
          (haveI := Classical.decEq (CornerOrbit H Q E'); swapProd l (Quot.mk _ c)) =
            Quot.mk _ ⟨(c.1.2, c.1.1), hc⟩ := by
  classical
  have := finite_cornerOrbit hA hE'
  have := finite_cornerOrbit hA hE
  obtain ⟨τ, hτ⟩ := exists_turnPerm hA hE' (hB.mono hsub)
  obtain ⟨t, ht⟩ := exists_turnPerm hA hE hB
  let i : CornerOrbit H Q E → CornerOrbit H Q E' :=
    Quot.map (fun c => ⟨c.1, (coarsens_self hsub c.2).1⟩) fun _ _ h => h
  have hi : Function.Injective i := by
    rintro ⟨c⟩ ⟨d⟩ h
    exact Quot.sound ((cornerOrbit_mk_eq_iff (E := E') (c := ⟨c.1, _⟩) (d := ⟨d.1, _⟩)).mp h)
  have hmk : ∀ {c d : {c : P × P // IsCorner Q E c}}, c.1 = d.1 →
      (Quot.mk _ c : CornerOrbit H Q E) = Quot.mk _ d := fun h => congrArg _ (Subtype.ext h)
  choose f hf hf' using fun c : {c : P × P // IsCorner Q E' c} =>
    exists_coarsens hA hE hE' hB c.2
  let v : CornerOrbit H Q E' → CornerOrbit H Q E := Quot.lift (fun c => Quot.mk _ ⟨f c, hf' c⟩)
    (by
      rintro c d ⟨g, hg, h⟩
      have := (hf c).smul hA hE hE' hg c.2
      rw [h] at this
      exact Quot.sound ⟨g, hg, this.unique (hf d)⟩)
  have hv : ∀ (c : {c : P × P // IsCorner Q E' c}) (d : {c : P × P // IsCorner Q E c}),
      Coarsens E c.1 d.1 → v (Quot.mk _ c) = Quot.mk _ d := fun c d h =>
    hmk ((hf c).unique h)
  have hvi : ∀ p, v (i p) = p := by
    rintro ⟨c⟩
    exact hv _ _ (coarsens_self hsub c.2).2
  let flip : {c : P × P // IsCorner Q E' c} → {c : P × P // IsCorner Q E' c} := fun c =>
    if h : s(c.1.1, c.1.2) ∈ E then c else
      ⟨(c.1.2, c.1.1), isCorner_of_notMem hE' hB (Sym2.eq_swap ▸ c.2.1)
        (Sym2.eq_swap ▸ h)⟩
  have hmemE : ∀ {g : π}, g ∈ H → ∀ {x y : P}, s(x, y) ∈ E → s(g • x, g • y) ∈ E :=
    fun hg _ _ h => hE.translate_mem _ hg _ h
  let εf : CornerOrbit H Q E' → CornerOrbit H Q E' := Quot.map flip (by
    rintro c d ⟨g, hg, h⟩
    refine ⟨g, hg, ?_⟩
    have hiff : s(d.1.1, d.1.2) ∈ E ↔ s(c.1.1, c.1.2) ∈ E := by
      rw [← h]
      exact ⟨fun k => by simpa using hmemE (H.inv_mem hg) k, hmemE hg⟩
    by_cases hc : s(c.1.1, c.1.2) ∈ E
    · simp [flip, hc, hiff.mpr hc, h]
    · simp only [flip, hc, mt hiff.mp hc, dif_neg, not_false_eq_true]
      rw [← h])
  have hεε : Function.Involutive εf := by
    rintro ⟨c⟩
    refine congrArg (Quot.mk _) ?_
    by_cases hc : s(c.1.1, c.1.2) ∈ E
    · simp [flip, hc]
    · have hc' : s(c.1.2, c.1.1) ∉ E := Sym2.eq_swap ▸ hc
      simp [flip, hc, hc']
  let ε : Perm (CornerOrbit H Q E') := hεε.toPerm
  have hε : ∀ c : {c : P × P // IsCorner Q E' c}, s(c.1.1, c.1.2) ∈ E →
      ε (Quot.mk _ c) = Quot.mk _ c := fun c hc =>
    congrArg (Quot.mk _) (show flip c = c from dif_pos hc)
  have hε' : ∀ (c : {c : P × P // IsCorner Q E' c}) (hc : IsCorner Q E' (c.1.2, c.1.1)),
      s(c.1.1, c.1.2) ∉ E → ε (Quot.mk _ c) = Quot.mk _ ⟨(c.1.2, c.1.1), hc⟩ := fun c _ hc =>
    congrArg (Quot.mk _) (show flip c = _ from dif_neg hc)
  let e : Perm (CornerOrbit H Q E') := t.extendDomain (Equiv.ofInjective i hi)
  have he : ∀ p, e (i p) = i (t p) := fun p =>
    extendDomain_apply_image t (Equiv.ofInjective i hi) p
  have he' : ∀ x, (∀ p, i p ≠ x) → e x = x := fun x hx =>
    extendDomain_apply_not_subtype t (Equiv.ofInjective i hi) (by simpa using hx)
  have hnotrange : ∀ c : {c : P × P // IsCorner Q E' c}, s(c.1.1, c.1.2) ∉ E →
      ∀ p, i p ≠ Quot.mk _ c := by
    rintro c hc ⟨d⟩ h
    obtain ⟨g, hg, h⟩ := cornerOrbit_mk_eq_iff.mp h
    have := hmemE hg d.2.1
    exact hc (by rw [← h]; exact this)
  let ν : Perm (CornerOrbit H Q E') := e⁻¹ * (ε * τ)
  have hν : ∀ c : {c : P × P // IsCorner Q E' c}, ∀ d, ∀ hd : Turn E' c.1 d,
      (s(c.1.1, d.1) ∈ E ∧ ν (Quot.mk _ c) = i (v (Quot.mk _ c))) ∨
      ∃ h : IsCorner Q E' (c.1.1, d.1), s(c.1.1, d.1) ∉ E ∧
        ν (Quot.mk _ c) = Quot.mk _ ⟨(c.1.1, d.1), h⟩ ∧
        v (Quot.mk _ ⟨(c.1.1, d.1), h⟩) = v (Quot.mk _ c) := by
    intro c d hd
    have hdc : IsCorner Q E' d := hd.isCorner hE'
    have hτc : τ (Quot.mk _ c) = Quot.mk _ ⟨d, hdc⟩ :=
      (existsUnique_turnOrbit hA hE' (hB.mono hsub) _).unique (hτ _) ⟨c, ⟨d, hdc⟩, rfl, rfl, hd⟩
    rcases turn_cases hsub hd (hf c) with ⟨h, hco⟩ | ⟨h, htu⟩
    · have hnew : IsCorner Q E' (c.1.1, d.1) :=
        isCorner_of_notMem hE' hB hd.2.1 h
      refine Or.inr ⟨hnew, h, ?_, hv _ ⟨f c, hf' c⟩ hco⟩
      have h1 : s(d.1, d.2) ∉ E := by rwa [hd.1, Sym2.eq_swap]
      have h2 : IsCorner Q E' (d.2, d.1) := by rwa [hd.1]
      rw [Perm.mul_apply, Perm.mul_apply, hτc, hε' ⟨d, hdc⟩ h2 h1, Perm.inv_eq_iff_eq,
        he' _ (hnotrange _ h)]
      exact congrArg (Quot.mk _) (Subtype.ext (by simp [hd.1]))
    · refine Or.inl ⟨h, ?_⟩
      have h1 : s(d.1, d.2) ∈ E := by rwa [hd.1, Sym2.eq_swap]
      have htd : t (v (Quot.mk _ c)) = Quot.mk _ ⟨d, htu.isCorner hE⟩ :=
        (existsUnique_turnOrbit hA hE hB _).unique (ht _) ⟨⟨f c, hf' c⟩, _, rfl, rfl, htu⟩
      rw [Perm.mul_apply, Perm.mul_apply, hτc, hε ⟨d, hdc⟩ h1, Perm.inv_eq_iff_eq, he, htd]
      rfl
  have hνv : ∀ x, v (ν x) = v x := by
    rintro ⟨c⟩
    obtain ⟨d, hd⟩ := exists_turn hA hE' (hB.mono hsub) c.2
    rcases hν c d hd with ⟨-, h⟩ | ⟨_, -, h, h'⟩
    · exact (congrArg v h).trans (hvi (v (Quot.mk _ c)))
    · exact (congrArg v h).trans h'
  have hconn : ∀ x, SameCycle ν x (i (v x)) := by
    rintro ⟨c⟩
    obtain ⟨n, hn⟩ : ∃ n, {z | s(c.1.1, z) ∈ E' ∧ Between c.1.1 z c.1.2}.ncard = n := ⟨_, rfl⟩
    induction n using Nat.strong_induction_on generalizing c with
    | _ n ih =>
      subst hn
      obtain ⟨d, hd⟩ := exists_turn hA hE' (hB.mono hsub) c.2
      rcases hν c d hd with ⟨-, h⟩ | ⟨h, -, hν', hv'⟩
      · exact ⟨1, by simpa using h⟩
      · have hlt : {z | s(c.1.1, z) ∈ E' ∧ Between c.1.1 z d.1}.ncard <
            {z | s(c.1.1, z) ∈ E' ∧ Between c.1.1 z c.1.2}.ncard := by
          refine Set.ncard_lt_ncard (Set.ssubset_iff_exists.mpr
            ⟨fun z hz => ⟨hz.1, hz.2.trans hd.2.2.2.1⟩, d.1, ⟨hd.2.1, hd.2.2.2.1⟩,
              fun k => k.2.ne_right rfl⟩) ((hE'.finite_setOf_mem hA _).subset fun _ k => k.1)
        have := ih _ hlt ⟨_, h⟩ rfl
        rw [hv'] at this
        exact SameCycle.trans ⟨1, by simpa using hν'⟩ this
  have hcount : cycleCount (e * ν) = faceCount H Q E :=
    (cycleCount_splice ν e t v i hvi hνv hconn he he').trans
      (faceCount_eq_cycleCount hA hE hB ht).symm
  obtain ⟨l, hl, hl', hlen⟩ := exists_swapProd_involution ε hεε
  refine ⟨e * ν, τ, l, ?_, (faceCount_eq_cycleCount hA hE' (hB.mono hsub) hτ).symm, hcount, hτ,
    fun p hp => (hl' p hp).1, ?_, fun c hc h => by rw [hl]; exact hε' c hc h⟩
  · rw [show ν = e⁻¹ * (ε * τ) from rfl, mul_inv_cancel_left, hl]
    ext x
    exact hεε _
  have := finite_arcOrbit hA hE
  have := finite_arcOrbit hA hE'
  let ι : ArcOrbit H Q E → ArcOrbit H Q E' :=
    Quot.map (fun c => ⟨c.1, hsub c.2.1, c.2.2⟩) fun _ _ h => h
  have hι : Function.Injective ι := by
    rintro ⟨c⟩ ⟨d⟩ h
    exact Quot.sound ((arcOrbit_mk_eq_iff (E := E') (c := ⟨c.1, _⟩) (d := ⟨d.1, _⟩)).mp h)
  let N : Set (ArcOrbit H Q E') := (Set.range ι)ᶜ
  have hN : N.ncard + arcCount H Q E = arcCount H Q E' := by
    rw [arcCount, arcCount, add_comm, ← Set.ncard_range_of_injective hι,
      Set.ncard_add_ncard_compl]
  suffices {x | ε x ≠ x}.ncard = 2 * N.ncard by omega
  let μ : {x | ε x ≠ x} → N := fun x => Quot.hrecOn (motive := fun q => ε q ≠ q → N) x.1
    (fun c hc => ⟨Quot.mk _ ⟨s(c.1.1, c.1.2), c.2.1,
        isEssential_of_notMem hE' hB c.2.1 fun k => hc (hε c k)⟩, by
      rintro ⟨⟨d⟩, hd⟩
      obtain ⟨g, hg, h⟩ := arcOrbit_mk_eq_iff.mp hd
      exact hc (hε c (by have := hE.translate_mem g hg _ d.2.1; rwa [h] at this))⟩)
    (fun c d hcd => Function.hfunext (by rw [Quot.sound hcd]) fun _ _ _ => heq_of_eq (Subtype.ext
      (Quot.sound (by
        obtain ⟨g, hg, h⟩ := hcd
        exact ⟨g, hg, congrArg (fun p : P × P => s(p.1, p.2)) h⟩)))) x.2
  have hne : ∀ c : {c : P × P // IsCorner Q E' c}, s(c.1.1, c.1.2) ∉ E →
      ε (Quot.mk _ c) ≠ Quot.mk _ c := fun c hc h => by
    rw [hε' c (isCorner_of_notMem hE' hB (Sym2.eq_swap ▸ c.2.1)
      (Sym2.eq_swap ▸ hc)) hc, cornerOrbit_mk_eq_iff] at h
    obtain ⟨g, hg, h⟩ := h
    simp only [Prod.ext_iff] at h
    have h2 : (g * g) • c.1.2 = c.1.2 := by rw [mul_smul, h.1, h.2]
    have hg1 := hA.eq_one_of_pow_eq_one g hg 2 two_ne_zero (by
      rw [sq]
      exact hA.eq_one_of_smul_eq _ (H.mul_mem hg hg) _ (hE'.mem_right c.2.1) h2)
    exact hE'.ne _ _ c.2.1 (by simpa [hg1] using h.1.symm)
  have hμ : ∀ y : N, {x | μ x = y}.ncard = 2 := by
    rintro ⟨⟨⟨d, hdE, hdes⟩⟩, hdN⟩
    induction d using Sym2.ind with
    | h a b =>
      have hab : s(a, b) ∉ E := fun h => hdN ⟨Quot.mk _ ⟨s(a, b), h, hdes⟩, rfl⟩
      have hc : IsCorner Q E' (a, b) := isCorner_of_notMem hE' hB hdE hab
      have hc' : IsCorner Q E' (b, a) := isCorner_of_notMem hE' hB
        (Sym2.eq_swap ▸ hdE) (Sym2.eq_swap ▸ hab)
      refine Set.ncard_eq_two.mpr ⟨⟨Quot.mk _ ⟨(a, b), hc⟩, hne _ hab⟩,
        ⟨Quot.mk _ ⟨(b, a), hc'⟩, hne _ (Sym2.eq_swap ▸ hab)⟩, fun k => hne _ hab
          ((hε' ⟨(a, b), hc⟩ hc' hab).trans (congrArg Subtype.val k).symm), ?_⟩
      ext ⟨x, hx⟩
      induction x using Quot.ind with
      | mk c =>
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff,
          μ]
        constructor
        · intro h
          obtain ⟨g, hg, h⟩ := arcOrbit_mk_eq_iff.mp h
          simp only [translate_mk, Sym2.eq_iff] at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl (Quot.sound ⟨g, hg, Prod.ext h1 h2⟩)
          · exact Or.inr (Quot.sound ⟨g, hg, Prod.ext h1 h2⟩)
        · rintro (h | h) <;> obtain ⟨g, hg, h⟩ := cornerOrbit_mk_eq_iff.mp h <;>
            refine Quot.sound ⟨g, hg, ?_⟩ <;> simp only [Prod.ext_iff] at h <;>
            simp [h.1, h.2, Sym2.eq_swap]
  have : Fintype {x | ε x ≠ x} := Fintype.ofFinite _
  have : Fintype N := Fintype.ofFinite _
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_congr (Equiv.sigmaFiberEquiv μ).symm,
    Nat.card_sigma, Finset.sum_congr rfl fun y _ => show Nat.card {x // μ x = y} = 2 from
    (Nat.card_coe_set_eq {x | μ x = y}).trans (hμ y)]
  simp [Nat.card_eq_fintype_card, mul_comm]

/-- Each new arc adds at most one face. -/
theorem faceCount_le_add :
    faceCount H Q E' + arcCount H Q E ≤ faceCount H Q E + arcCount H Q E' := by
  obtain ⟨σ, τ, l, h, hτ, hσ, -, -, hl, -⟩ := exists_comparison hA hE hE' hB hsub
  have := finite_cornerOrbit hA hE'
  let := Classical.decEq (CornerOrbit H Q E')
  have := cycleCount_swapProd_le σ l
  rw [h, hτ, hσ] at this
  omega

/-- The numbers of faces and arcs change with the same parity. -/
theorem faceCount_parity :
    Even (faceCount H Q E' + arcCount H Q E' + (faceCount H Q E + arcCount H Q E)) := by
  obtain ⟨σ, τ, l, h, hτ, hσ, -, hne, hl, -⟩ := exists_comparison hA hE hE' hB hsub
  have := finite_cornerOrbit hA hE'
  let := Classical.decEq (CornerOrbit H Q E')
  obtain ⟨m, hm⟩ := cycleCount_swapProd_parity σ l hne
  rw [h, hτ, hσ] at hm
  exact ⟨m + arcCount H Q E, by omega⟩

/-- **The genus inequality**, when turns, translations and reversals of the new chords connect
all corners. -/
theorem faceCount_add_le
    (hconn : ∀ R : Setoid {c : P × P // IsCorner Q E' c},
      (∀ c d, Turn E' c.1 d.1 → R.r c d) → (∀ c d, CornerRel H Q E' c d → R.r c d) →
      (∀ c d, s(c.1.1, c.1.2) ∉ E → d.1 = (c.1.2, c.1.1) → R.r c d) → ∀ c d, R.r c d) :
    faceCount H Q E' + faceCount H Q E + arcCount H Q E ≤ arcCount H Q E' + 2 := by
  obtain ⟨σ, τ, l, h, hτ, hσ, hstep, -, hl, hrev⟩ := exists_comparison hA hE hE' hB hsub
  have := finite_cornerOrbit hA hE'
  let := Classical.decEq (CornerOrbit H Q E')
  have key := cycleCount_swapProd_add_le σ l
  rw [h, hτ, hσ] at key
  suffices Nat.card (Quotient (joinList σ l)) ≤ 1 by omega
  let J := joinList σ l
  have hl2 : ∀ (l' : List (CornerOrbit H Q E' × CornerOrbit H Q E')) x,
      (joinList σ l').r (swapProd l' x) x := by
    intro l'
    induction l' with
    | nil => exact fun x => (joinList σ []).refl' _
    | cons p l' ih =>
      intro x
      rw [swapProd_cons, Perm.mul_apply, joinList]
      refine (joinPair _ _ _).trans' ?_ (Or.inl (ih x))
      rw [swap_apply_def]
      split_ifs with h1 h2
      · rw [h1]
        exact (joinPair _ _ _).symm' (joinPair_rel _ _ _)
      · rw [h2]
        exact joinPair_rel _ _ _
      · exact (joinPair _ _ _).refl' _
  have hall : ∀ p q, J.r p q := by
    rintro ⟨c⟩ ⟨d⟩
    refine hconn (J.comap (Quot.mk _)) (fun a b hab => ?_) (fun a b hab => ?_)
      (fun a b ha hb => ?_) c d
    · have : τ (Quot.mk _ a) = Quot.mk _ b :=
        (existsUnique_turnOrbit hA hE' (hB.mono hsub) _).unique (hstep _) ⟨a, b, rfl, rfl, hab⟩
      exact sameCycle_swapProd_le σ l (h.symm ▸ this ▸ sameCycle_apply_right.2 (SameCycle.refl τ _))
    · change J.r _ _
      rw [Quot.sound hab]
    · obtain ⟨b, hb'⟩ := b
      subst hb
      change J.r _ _
      rw [← hrev a hb' ha]
      exact J.symm' (hl2 l _)
  have : Subsingleton (Quotient J) := ⟨fun p q => Quotient.inductionOn₂ p q fun a b =>
    Quotient.sound (hall a b)⟩
  exact Finite.card_le_one_iff_subsingleton.mpr this

end Pair

end StableMappingClass.Chord
