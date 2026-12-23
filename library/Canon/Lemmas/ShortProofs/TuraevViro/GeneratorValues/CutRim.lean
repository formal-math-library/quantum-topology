/-
The rim of a spine exists, and along a connected spine of a sphere it is one cycle.
-/
import Canon.Lemmas.CombinatorialMap.FirstReturn
import Canon.Lemmas.CombinatorialMap.GenusZeroGluing
import Canon.Lemmas.CombinatorialMap.SubmapCount
import Canon.Lemmas.CombinatorialMap.SurfaceMoves
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CutMap

/-!
# The rim of a spine

Turning to the first spine edge gives the rim of any spine.  A vertex of the cut decomposition
over a vertex of the spine has exactly one root side, and a vertex off the spine is not split.  In
a sphere, a connected spine that has, with the outside cells counted, one vertex more than edges
has one rim cycle.

## Main definitions

* `OnSpine M Γ v`: an edge of the spine is at `v`.
* `spineFlip M Γ`: the flip of the spine alone.

## Main results

* `exists_isCutRim`: the rim.
* `IsCutRim.vert_inr_injective`, `IsCutRim.exists_vert_inr`: the vertices over the spine.
* `IsCutRim.natCard_cutMap_vertices`: their number.
* `IsCutRim.natCard_onSpine_add_rim_cycles`, `IsCutRim.natCard_rim_cycles`: the rim cycles.
-/

universe t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open Equiv CombinatorialMapB

variable {D V E F Rm : Type t} [Finite D] {M : CombinatorialMapB D V E F} {A : Set F} {Γ : Set E}

/-- An edge of the spine is at the vertex. -/
def OnSpine (M : CombinatorialMapB D V E F) (Γ : Set E) (v : V) : Prop :=
  ∃ d, M.vert d = v ∧ M.edge d ∈ Γ

/-- Turning from a dart at a vertex on the spine reaches a spine edge a first time. -/
theorem exists_first_turn {d : D} (hd : OnSpine M Γ (M.vert d)) :
    ∃ n, M.edge (M.rot^[n + 1] d) ∈ Γ ∧ ∀ m < n, M.edge (M.rot^[m + 1] d) ∉ Γ := by
  classical
  have hex : ∃ n, M.edge (M.rot^[n + 1] d) ∈ Γ := by
    obtain ⟨e, he, heΓ⟩ := hd
    obtain ⟨i, hi, -, rfl⟩ := (((M.vert_eq_iff e d).1 he).symm).exists_pow_eq''
    exact ⟨i - 1, by rwa [Nat.sub_add_cancel hi, Perm.iterate_eq_pow]⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun m => Nat.find_min hex⟩

/-- Turning back from a dart at a vertex on the spine reaches a spine edge a first time. -/
theorem exists_last_turn {d : D} (hd : OnSpine M Γ (M.vert d)) (he : M.edge d ∉ Γ) :
    ∃ e n, M.edge e ∈ Γ ∧ M.rot^[n] e = d ∧ ∀ m < n, M.edge (M.rot^[m + 1] e) ∉ Γ := by
  classical
  have hex : ∃ n e, M.edge e ∈ Γ ∧ M.rot^[n] e = d := by
    obtain ⟨e, h1, h2⟩ := hd
    obtain ⟨i, hi⟩ := ((M.vert_eq_iff e d).1 h1).exists_nat_pow_eq
    exact ⟨i, e, h2, by rw [Perm.iterate_eq_pow, hi]⟩
  obtain ⟨e, he', hed⟩ := Nat.find_spec hex
  refine ⟨e, Nat.find hex, he', hed, fun m hm hm' => ?_⟩
  obtain h | h := Nat.eq_or_lt_of_le (show m + 1 ≤ Nat.find hex by omega)
  · exact he (hed ▸ h ▸ hm')
  · refine Nat.find_min hex (show Nat.find hex - (m + 1) < Nat.find hex by omega)
      ⟨_, hm', ?_⟩
    rw [← Function.iterate_add_apply, show Nat.find hex - (m + 1) + (m + 1) = Nat.find hex by omega]
    exact hed

theorem face_flip_rot (M : CombinatorialMapB D V E F) (d : D) :
    M.face (M.flip (M.rot d)) = M.face d := by
  have h := face_next M (M.flip (M.rot d))
  rw [Perm.mul_apply, M.flip_flip, Perm.inv_def, Equiv.symm_apply_apply] at h
  exact h.symm

/-- The cell before the first spine edge is kept. -/
theorem face_flip_iterate_mem (hA : ∀ d, M.edge d ∉ Γ → M.face d ∈ A) {d : D}
    (hd : M.face d ∈ A) {n : ℕ} (hn : ∀ m < n, M.edge (M.rot^[m + 1] d) ∉ Γ) :
    M.face (M.flip (M.rot^[n + 1] d)) ∈ A := by
  rw [Function.iterate_succ_apply', face_flip_rot]
  cases n with
  | zero => exact hd
  | succ n => exact hA _ (hn n (Nat.lt_succ_self n))

/-- **Every spine has a rim.** -/
theorem exists_isCutRim (hA : ∀ d, M.edge d ∉ Γ → M.face d ∈ A) :
    ∃ ν : Perm {d // M.face d ∈ A ∧ M.edge d ∈ Γ}, IsCutRim M A Γ Subtype.val ν := by
  have hfirst : ∀ b : {d // M.face d ∈ A ∧ M.edge d ∈ Γ}, ∃ n,
      M.edge (M.rot^[n + 1] b.1) ∈ Γ ∧ ∀ m < n, M.edge (M.rot^[m + 1] b.1) ∉ Γ :=
    fun b => exists_first_turn ⟨b.1, rfl, b.2.2⟩
  choose n hn hmin using hfirst
  let g : {d // M.face d ∈ A ∧ M.edge d ∈ Γ} → {d // M.face d ∈ A ∧ M.edge d ∈ Γ} := fun b =>
    ⟨M.flip (M.rot^[n b + 1] b.1), face_flip_iterate_mem hA b.2.1 (hmin b),
      by rw [M.edge_flip_eq]; exact hn b⟩
  have key : ∀ b b', n b ≤ n b' → g b = g b' → b = b' := fun b b' hle hg => by
    have e : M.rot^[n b + 1] b.1 = M.rot^[n b' + 1] b'.1 :=
      M.flip.injective (congrArg Subtype.val hg)
    have e' : b.1 = M.rot^[n b' - n b] b'.1 := M.rot.injective.iterate (n b + 1) (by
      rw [← Function.iterate_add_apply, show n b + 1 + (n b' - n b) = n b' + 1 by omega]
      exact e)
    obtain h | h := Nat.eq_or_lt_of_le hle
    · exact Subtype.ext (by rw [e', h, Nat.sub_self]; rfl)
    · refine absurd ?_ (hmin b' (n b' - n b - 1) (by omega))
      rw [Nat.sub_add_cancel (by omega), ← e']
      exact b.2.2
  have hinj : Function.Injective g := fun b b' hg =>
    (Nat.le_total (n b) (n b')).elim (key b b' · hg) fun h => (key b' b h hg.symm).symm
  exact ⟨Equiv.ofBijective g hinj.bijective_of_finite, Subtype.val_injective,
    Subtype.range_coe_subtype, hA, fun b => ⟨n b, M.flip_flip _, hmin b⟩⟩

namespace IsCutRim

variable {j : Rm → D} {ν : Perm Rm} (h : IsCutRim M A Γ j ν)

include h

theorem onSpine_cutProj_inr (b : Rm) : OnSpine M Γ (M.vert (cutProj M A j (.inr b))) :=
  ⟨M.flip (j b), rfl, by rw [M.edge_flip_eq]; exact h.edge_rim b⟩

variable [Finite Rm]

/-- The turns before a spine edge stay in the kept cells. -/
theorem rot_iterate_inl (d : {d : D // M.face d ∈ A}) :
    ∀ {n : ℕ}, (∀ m < n, M.edge (M.rot^[m + 1] d.1) ∉ Γ) →
      ∃ hm, h.cutMap.rot^[n] (.inl d) = .inl ⟨M.rot^[n] d.1, hm⟩
  | 0, _ => ⟨d.2, rfl⟩
  | n + 1, hn => by
    obtain ⟨hm, e⟩ := rot_iterate_inl d (n := n) fun m hm => hn m (by omega)
    have hne : M.edge (M.rot (M.rot^[n] d.1)) ∉ Γ := by
      rw [← Function.iterate_succ_apply' M.rot]
      exact hn n (Nat.lt_succ_self n)
    refine ⟨h.face_mem _ (hn n (Nat.lt_succ_self n)), ?_⟩
    rw [Function.iterate_succ_apply', e]
    refine eq_of_cutProj_eq h ?_ (h.isLeft_rot_inl_of_notMem _ hne)
    exact (h.cutProj_rot_inl _).trans (Function.iterate_succ_apply' M.rot n d.1).symm

/-- Turning from a kept dart at a vertex on the spine reaches a root side. -/
theorem exists_rot_iterate_eq_inr (d : {d : D // M.face d ∈ A})
    (hv : OnSpine M Γ (M.vert d.1)) :
    ∃ n b, h.cutMap.rot^[n + 1] (.inl d) = .inr b ∧ M.flip (j b) = M.rot^[n + 1] d.1 ∧
      ∀ m < n, M.edge (M.rot^[m + 1] d.1) ∉ Γ := by
  obtain ⟨n, hn, hmin⟩ := exists_first_turn hv
  obtain ⟨hm, e⟩ := h.rot_iterate_inl d hmin
  have hl := h.isLeft_rot_inl_of_mem ⟨M.rot^[n] d.1, hm⟩
    (by rw [← Function.iterate_succ_apply' M.rot]; exact hn)
  have hp := h.cutProj_rot_inl ⟨M.rot^[n] d.1, hm⟩
  rw [← e, ← Function.iterate_succ_apply' h.cutMap.rot] at hl hp
  rcases hx : h.cutMap.rot^[n + 1] (.inl d) with x | b
  · rw [hx] at hl
    simp at hl
  · rw [hx, cutProj_inr, ← Function.iterate_succ_apply' M.rot] at hp
    exact ⟨n, b, hx, hp, hmin⟩

/-- A kept dart over the spine is at the vertex of a root side. -/
theorem exists_vert_inr (d : {d : D // M.face d ∈ A}) (hv : OnSpine M Γ (M.vert d.1)) :
    ∃ b, h.cutMap.vert (.inl d) = h.cutMap.vert (.inr b) := by
  obtain ⟨n, b, e, -, -⟩ := h.exists_rot_iterate_eq_inr d hv
  exact ⟨b, by rw [← e, vert_iterate_rot]⟩

/-- A rim side starts at the vertex of the next root side. -/
theorem vert_inl_rim (c : Rm) :
    h.cutMap.vert (.inl ⟨j c, h.face_rim c⟩) = h.cutMap.vert (.inr (ν c)) := by
  rw [← vert_rot_eq h.cutMap (.inr (ν c)), h.rot_inr]
  congr 3
  simp

/-- The turns after a root side: the kept darts up to the one before the next spine edge, and back
to the root side. -/
theorem rot_iterate_inr (b : Rm) : ∃ n, h.cutMap.rot^[n + 2] (.inr b) = .inr b ∧
    M.flip (j b) = M.rot^[n + 1] (j (ν⁻¹ b)) ∧
    ∀ m ≤ n, ∃ hm, h.cutMap.rot^[m + 1] (.inr b) = .inl ⟨M.rot^[m] (j (ν⁻¹ b)), hm⟩ := by
  obtain ⟨n, hn, hmin⟩ := h.next (ν⁻¹ b)
  rw [show ν (ν⁻¹ b) = b from ν.apply_symm_apply b] at hn
  have hin : ∀ m ≤ n, ∃ hm, h.cutMap.rot^[m + 1] (.inr b) =
      .inl ⟨M.rot^[m] (j (ν⁻¹ b)), hm⟩ := fun m hm => by
    obtain ⟨hm', e⟩ := h.rot_iterate_inl ⟨j (ν⁻¹ b), h.face_rim _⟩ (n := m)
      fun i hi => hmin i (by omega)
    exact ⟨hm', by rw [Function.iterate_succ_apply, h.rot_inr, e]⟩
  refine ⟨n, ?_, hn, hin⟩
  obtain ⟨hm, e⟩ := hin n le_rfl
  rw [Function.iterate_succ_apply', e]
  refine eq_of_cutProj_eq h ?_ (h.isLeft_rot_inl_of_mem _ ?_)
  · rw [h.cutProj_rot_inl, cutProj_inr, hn, Function.iterate_succ_apply']
  · rw [← Function.iterate_succ_apply' M.rot, ← hn, M.edge_flip_eq]
    exact h.edge_rim b

/-- **A vertex of the cut decomposition has at most one root side.** -/
theorem vert_inr_injective : Function.Injective fun b => h.cutMap.vert (.inr b) := by
  intro b b' e
  have hs := (h.cutMap.vert_eq_iff _ _).1 e
  refine Perm.sameCycle_one.1 ((sameCycle_iff_of_firstReturn h.cutMap.rot 1 Sum.inr
    Sum.inr_injective (fun x => ?_) b b').2 hs)
  obtain ⟨n, hn, -, hin⟩ := h.rot_iterate_inr x
  refine ⟨n + 1, hn.symm, fun m hm => ?_⟩
  obtain ⟨hm', e⟩ := hin m (by omega)
  rw [e]
  simp

/-- A vertex off the spine is not split. -/
theorem vert_inl_eq_of_not_onSpine (d d' : {d : D // M.face d ∈ A})
    (e : M.vert d.1 = M.vert d'.1) (hv : ¬OnSpine M Γ (M.vert d.1)) :
    h.cutMap.vert (.inl d) = h.cutMap.vert (.inl d') := by
  obtain ⟨k, hk⟩ := ((M.vert_eq_iff _ _).1 e).exists_nat_pow_eq
  obtain ⟨hm, e'⟩ := h.rot_iterate_inl d (n := k) fun m _ hm =>
    hv ⟨_, vert_iterate_rot M d.1 (m + 1), hm⟩
  rw [← vert_iterate_rot h.cutMap (.inl d) k, e']
  congr 2
  exact Subtype.ext (by simp only [Perm.iterate_eq_pow, hk])

/-- The vertices of the cut decomposition are the root sides and the vertices off the spine. -/
theorem natCard_cutMap_vertices :
    Nat.card (Quotient (Perm.SameCycle.setoid (h.cutFlip * (cutStep M A ν)⁻¹))) =
      Nat.card Rm + Nat.card {v // ¬OnSpine M Γ v} := by
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  rw [← Nat.card_sum]
  have hd : ∀ v : {v // ¬OnSpine M Γ v}, ∃ d : {d : D // M.face d ∈ A}, M.vert d.1 = v.1 := by
    rintro ⟨v, hv⟩
    obtain ⟨d, rfl⟩ := M.vert_surjective v
    exact ⟨⟨d, h.face_mem _ fun e => hv ⟨d, rfl, e⟩⟩, rfl⟩
  choose r hr using hd
  refine (Nat.card_congr (Equiv.ofBijective
    (Sum.elim (fun b => h.cutMap.vert (.inr b)) fun v => h.cutMap.vert (.inl (r v))) ⟨?_, ?_⟩)).symm
  · have hne : ∀ b v, h.cutMap.vert (.inr b) ≠ h.cutMap.vert (.inl (r v)) := fun b v e => by
      have := h.vert_cutProj_eq e
      rw [cutProj_inl, hr] at this
      exact v.2 (this ▸ h.onSpine_cutProj_inr b)
    rintro (b | v) (b' | v') e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e
    · exact congrArg Sum.inl (h.vert_inr_injective e)
    · exact absurd e (hne b v')
    · exact absurd e.symm (hne b' v)
    · refine congrArg Sum.inr (Subtype.ext ?_)
      have := h.vert_cutProj_eq e
      rwa [cutProj_inl, cutProj_inl, hr, hr] at this
  · intro q
    obtain ⟨x, rfl⟩ := h.cutMap.vert_surjective q
    rcases x with d | b
    · by_cases hv : OnSpine M Γ (M.vert d.1)
      · obtain ⟨b, hb⟩ := h.exists_vert_inr d hv
        exact ⟨.inl b, hb.symm⟩
      · exact ⟨.inr ⟨_, hv⟩, h.vert_inl_eq_of_not_onSpine _ _ (hr _) (by rw [hr]; exact hv)⟩
    · exact ⟨.inl b, rfl⟩

end IsCutRim

/-- The vertices are the cycles of the rotation read backwards. -/
theorem numOrbits_rot_inv (M : CombinatorialMapB D V E F) :
    numOrbits ({M.rot⁻¹} : Set (Perm D)) = Nat.card V :=
  numOrbits_singleton_eq_card_of_classifier _ M.vert
    (fun d => ((M.vert_eq_iff _ _).2 ⟨1, by simp⟩)) M.vert_surjective
    fun d d' e => Perm.sameCycle_inv.2 ((M.vert_eq_iff d d').1 e)

/-- A connected map of Euler characteristic two has genus zero. -/
theorem isGenusZero_of_componentEulerChar {d₀ : D} (hconn : ∀ d, M.component d = M.component d₀)
    (hχ : M.componentEulerChar (M.component d₀) = 2) : IsGenusZero M.rot⁻¹ M.flip := by
  classical
  have := Fintype.ofFinite D
  have hE : numOrbits ({M.flip} : Set (Perm D)) = Nat.card E :=
    numOrbits_singleton_eq_card_of_classifier _ M.edge (fun d => M.edge_flip_eq d)
      M.edge_surjective fun d d' e => by
        rcases (M.edge_eq_iff d d').1 e with rfl | rfl
        exacts [Perm.SameCycle.refl _ _, ⟨1, by simp⟩]
  have hF : numOrbits ({M.rot⁻¹ * M.flip} : Set (Perm D)) = Nat.card F :=
    numOrbits_singleton_eq_card_of_classifier _ M.face (fun d => face_next M d)
      M.face_surjective fun d d' e => (M.face_eq_iff d d').1 e
  have hC : numOrbits ({M.rot⁻¹, M.flip} : Set (Perm D)) = 1 := by
    rw [numOrbits_eq_card_of_classifier (K := Unit) (fun _ => ()) (fun _ _ _ => rfl)
      (fun _ => ⟨d₀, rfl⟩) fun d d' _ => ?_, Nat.card_unique]
    have hle : Subgroup.closure {M.rot, M.flip} ≤ Subgroup.closure {M.rot⁻¹, M.flip} :=
      (Subgroup.closure_le _).2 (by
        rintro g (rfl | rfl)
        · exact inv_inv M.rot ▸ inv_mem (Subgroup.subset_closure (Set.mem_insert _ _))
        · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))
    obtain ⟨⟨g, hg⟩, e⟩ := Quotient.exact' ((hconn d).trans (hconn d').symm)
    rw [MulAction.orbitRel_apply]
    exact ⟨⟨g, hle hg⟩, e⟩
  have hD := card_eq_two_mul_numOrbits M.flip_flip M.flip_ne
  have huniv : {e | M.component e = M.component d₀} = Set.univ := Set.eq_univ_of_forall hconn
  rw [componentEulerChar, huniv, Set.image_univ, Set.image_univ, Set.image_univ,
    M.vert_surjective.range_eq, M.edge_surjective.range_eq, M.face_surjective.range_eq,
    Set.ncard_univ, Set.ncard_univ, Set.ncard_univ] at hχ
  rw [IsGenusZero, numOrbits_rot_inv, hE, hF, hC, Nat.card_eq_fintype_card (α := D)]
  omega

/-- A set of edges has twice as many darts. -/
theorem natCard_darts_mem (M : CombinatorialMapB D V E F) (S : Set E) :
    Nat.card {d // M.edge d ∈ S} = 2 * Nat.card S := by
  classical
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  have : Fintype E := Fintype.ofFinite E
  have h := card_subtype_mem_eq_two_mul M.flip_flip M.flip_ne M.edge_flip_eq
    (fun d d' e => (M.edge_eq_iff d d').1 e.symm) M.edge_surjective S.toFinset
  rw [← Nat.card_eq_card_toFinset] at h
  exact (Nat.card_congr (Equiv.subtypeEquivRight fun d => by simp)).trans h

open Classical in
/-- The flip on the darts of the spine, the identity on the others. -/
def spineFlip (M : CombinatorialMapB D V E F) (Γ : Set E) : Perm D :=
  Function.Involutive.toPerm (fun d => if M.edge d ∈ Γ then M.flip d else d) fun d => by
    by_cases e : M.edge d ∈ Γ <;> simp [e, M.edge_flip_eq, M.flip_flip]

open Classical in
theorem spineFlip_of_mem {d : D} (e : M.edge d ∈ Γ) : spineFlip M Γ d = M.flip d :=
  if_pos e

open Classical in
theorem spineFlip_of_notMem {d : D} (e : M.edge d ∉ Γ) : spineFlip M Γ d = d :=
  if_neg e

/-- Before a spine edge the boundary of the spine turns back round the vertex. -/
theorem sameCycle_spineFlip_iterate {d : D} : ∀ {n : ℕ},
    (∀ m < n, M.edge (M.rot^[m + 1] d) ∉ Γ) →
      (M.rot⁻¹ * spineFlip M Γ).SameCycle (M.rot^[n] d) d
  | 0, _ => Perm.SameCycle.refl _ _
  | n + 1, hn => by
    refine Perm.SameCycle.trans ⟨1, ?_⟩
      (sameCycle_spineFlip_iterate (n := n) fun m hm => hn m (by omega))
    rw [zpow_one, Perm.mul_apply, spineFlip_of_notMem (hn n (Nat.lt_succ_self n)),
      Function.iterate_succ_apply', Perm.inv_def, Equiv.symm_apply_apply]

open Classical in
/-- A connected spine is one component of its sub-map, every vertex off it another. -/
theorem numOrbits_rot_spineFlip (hne : Γ.Nonempty)
    (hΓ : ∀ v w, OnSpine M Γ v → OnSpine M Γ w → Relation.ReflTransGen
      (fun a b => ∃ d, M.edge d ∈ Γ ∧ M.vert d = a ∧ M.vert (M.flip d) = b) v w) :
    numOrbits ({M.rot⁻¹, spineFlip M Γ} : Set (Perm D)) =
      Nat.card {v // ¬OnSpine M Γ v} + 1 := by
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  rw [← Finite.card_option]
  let c : D → Option {v // ¬OnSpine M Γ v} := fun d =>
    if hv : OnSpine M Γ (M.vert d) then none else some ⟨M.vert d, hv⟩
  have hc : ∀ x y, M.vert x = M.vert y → c x = c y := fun x y e => by
    simp only [c]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (e ▸ h1) h2
    · exact absurd (e ▸ h2) h1
    · exact congrArg some (Subtype.ext e)
  have hvert : ∀ x y, M.vert x = M.vert y →
      MulAction.orbitRel (Subgroup.closure {M.rot⁻¹, spineFlip M Γ}) D x y := fun x y e => by
    obtain ⟨i, rfl⟩ := (Perm.sameCycle_inv.2 ((M.vert_eq_iff x y).1 e)).exists_nat_pow_eq
    refine Setoid.symm' _ ?_
    rw [MulAction.orbitRel_apply]
    exact ⟨⟨_, pow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) i⟩, rfl⟩
  refine numOrbits_eq_card_of_classifier c ?_ ?_ ?_
  · rintro g (rfl | rfl) d
    · exact hc _ _ ((M.vert_eq_iff _ _).2 ⟨1, by simp⟩)
    · by_cases e : M.edge d ∈ Γ
      · have h1 : OnSpine M Γ (M.vert d) := ⟨d, rfl, e⟩
        have h2 : OnSpine M Γ (M.vert (spineFlip M Γ d)) :=
          ⟨_, rfl, by rw [spineFlip_of_mem e, M.edge_flip_eq]; exact e⟩
        simp [c, h1, h2]
      · rw [spineFlip_of_notMem e]
  · rintro (_ | ⟨v, hv⟩)
    · obtain ⟨e, he⟩ := hne
      obtain ⟨d, rfl⟩ := M.edge_surjective e
      exact ⟨d, dif_pos ⟨d, rfl, he⟩⟩
    · obtain ⟨d, rfl⟩ := M.vert_surjective v
      exact ⟨d, dif_neg hv⟩
  · intro x y e
    by_cases hx : OnSpine M Γ (M.vert x)
    · have hy : OnSpine M Γ (M.vert y) := by
        by_contra hy
        simp [c, hx, hy] at e
      suffices ∀ v, Relation.ReflTransGen
          (fun a b => ∃ d, M.edge d ∈ Γ ∧ M.vert d = a ∧ M.vert (M.flip d) = b) (M.vert x) v →
          ∀ z, M.vert z = v →
            MulAction.orbitRel (Subgroup.closure {M.rot⁻¹, spineFlip M Γ}) D x z from
        this _ (hΓ _ _ hx hy) y rfl
      intro v hv
      induction hv with
      | refl => exact fun z hz => hvert _ _ hz.symm
      | tail _ hstep ih =>
        obtain ⟨d, hd, hda, hdb⟩ := hstep
        intro z hz
        refine Setoid.trans' _ (ih d hda) (Setoid.trans' _
          (Setoid.symm' _ (orbitRel_closure_of_mem
            (Set.mem_insert_of_mem _ (Set.mem_singleton (spineFlip M Γ))) d)) ?_)
        exact hvert _ _ (by rw [spineFlip_of_mem hd, hdb, hz])
    · have hy : ¬OnSpine M Γ (M.vert y) := fun hy => by simp [c, hx, hy] at e
      simp only [c, dif_neg hx, dif_neg hy, Option.some.injEq, Subtype.mk.injEq] at e
      exact hvert _ _ e

namespace IsCutRim

variable {j : Rm → D} {ν : Perm Rm} (h : IsCutRim M A Γ j ν)

include h

theorem edge_mem_of_face_notMem {d : D} (hd : M.face d ∉ A) : M.edge d ∈ Γ :=
  by_contra fun e => hd (h.face_mem d e)

/-- The rim read backwards is the first return of the boundary of the spine to it. -/
theorem firstReturn_spineFlip (b : Rm) :
    ∃ n : ℕ, j (ν⁻¹ b) = (M.rot⁻¹ * spineFlip M Γ)^[n + 1] (j b) ∧
      ∀ m < n, (M.rot⁻¹ * spineFlip M Γ)^[m + 1] (j b) ∉ Set.range j := by
  obtain ⟨n, hn, hmin⟩ := h.next (ν⁻¹ b)
  rw [show ν (ν⁻¹ b) = b from ν.apply_symm_apply b] at hn
  have hit : ∀ m ≤ n, (M.rot⁻¹ * spineFlip M Γ)^[m + 1] (j b) =
      M.rot^[n - m] (j (ν⁻¹ b)) := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [Function.iterate_one, Perm.mul_apply, spineFlip_of_mem (h.edge_rim b), hn,
        Function.iterate_succ_apply', Nat.sub_zero, Perm.inv_def, Equiv.symm_apply_apply]
    | succ m ih =>
      intro hm
      rw [Function.iterate_succ_apply', ih (by omega), show n - m = n - (m + 1) + 1 by omega,
        Perm.mul_apply, spineFlip_of_notMem (hmin _ (by omega)), Function.iterate_succ_apply',
        Perm.inv_def, Equiv.symm_apply_apply]
  refine ⟨n, by rw [hit n le_rfl, Nat.sub_self]; rfl, fun m hm ⟨c, hc⟩ => ?_⟩
  rw [hit m hm.le, show n - m = n - m - 1 + 1 by omega] at hc
  exact hmin (n - m - 1) (by omega) (hc ▸ h.edge_rim c)

/-- The cycle of an outside cell stays at it. -/
theorem face_spineFlip_iff {f : F} (hf : f ∉ A) (x : D) :
    M.face ((M.rot⁻¹ * spineFlip M Γ) x) = f ↔ M.face x = f := by
  have hto : ∀ x, M.face x = f → (M.rot⁻¹ * spineFlip M Γ) x = (M.rot⁻¹ * M.flip) x :=
    fun x hx => by
      rw [Perm.mul_apply, Perm.mul_apply,
        spineFlip_of_mem (h.edge_mem_of_face_notMem (hx ▸ hf))]
  refine ⟨fun hx => ?_, fun hx => by rw [hto x hx, face_next, hx]⟩
  obtain ⟨y, hy⟩ := (M.rot⁻¹ * M.flip).surjective ((M.rot⁻¹ * spineFlip M Γ) x)
  have hfy : M.face y = f := by rw [← face_next M y, hy, hx]
  rw [← hto y hfy] at hy
  rw [← (M.rot⁻¹ * spineFlip M Γ).injective hy, hfy]

omit h in
/-- The cycle of a vertex off the spine stays at it. -/
theorem vert_spineFlip_iff {v : V} (hv : ¬OnSpine M Γ v) (x : D) :
    M.vert ((M.rot⁻¹ * spineFlip M Γ) x) = v ↔ M.vert x = v := by
  have hr : M.vert ((M.rot⁻¹ * spineFlip M Γ) x) = M.vert (spineFlip M Γ x) :=
    (M.vert_eq_iff _ _).2 ⟨1, by simp [Perm.mul_apply]⟩
  rw [hr]
  by_cases e : M.edge x ∈ Γ
  · exact ⟨fun hx => absurd ⟨spineFlip M Γ x, hx,
      by rw [spineFlip_of_mem e, M.edge_flip_eq]; exact e⟩ hv,
      fun hx => absurd ⟨x, hx, e⟩ hv⟩
  · rw [spineFlip_of_notMem e]

variable [Finite Rm]

/-- The boundary cycles of the spine: the rim cycles, the outside cells and the vertices off
it. -/
theorem numOrbits_spine_boundary :
    numOrbits ({M.rot⁻¹ * spineFlip M Γ} : Set (Perm D)) =
      Nat.card (Quotient (Perm.SameCycle.setoid ν)) + Nat.card {f // f ∉ A} +
        Nat.card {v // ¬OnSpine M Γ v} := by
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have hdv : ∀ v, ∃ d, M.vert d = v := M.vert_surjective
  have hdf : ∀ f, ∃ d, M.face d = f := M.face_surjective
  choose rv hrv using hdv
  choose rf hrf using hdf
  have hret := fun b b' => sameCycle_iff_of_firstReturn (M.rot⁻¹ * spineFlip M Γ) ν⁻¹ j
    h.injective h.firstReturn_spineFlip b b'
  let G : (Quotient (Perm.SameCycle.setoid ν) ⊕ {f // f ∉ A}) ⊕ {v // ¬OnSpine M Γ v} →
      Quotient (Perm.SameCycle.setoid (M.rot⁻¹ * spineFlip M Γ)) :=
    Sum.elim (Sum.elim (Quotient.lift (fun b => Quotient.mk _ (j b)) fun b b' e =>
      Quotient.sound ((hret b b').1 (Perm.sameCycle_inv.2 e)))
      fun f => Quotient.mk _ (rf f.1)) fun v => Quotient.mk _ (rv v.1)
  have hG : Function.Bijective G := by
    constructor
    · have hf' : ∀ {x y}, (M.rot⁻¹ * spineFlip M Γ).SameCycle x y → ∀ f, f ∉ A →
          (M.face x = f ↔ M.face y = f) := fun {x y} hs f hf =>
        iff_of_eq (sameCycle_setoid_le_ker (P := fun z => M.face z = f)
          (h.face_spineFlip_iff hf) hs)
      have hv' : ∀ {x y}, (M.rot⁻¹ * spineFlip M Γ).SameCycle x y → ∀ v, ¬OnSpine M Γ v →
          (M.vert x = v ↔ M.vert y = v) := fun {x y} hs v hv =>
        iff_of_eq (sameCycle_setoid_le_ker (P := fun z => M.vert z = v)
          (vert_spineFlip_iff hv) hs)
      have rimf : ∀ b (f : {f // f ∉ A}),
          ¬(M.rot⁻¹ * spineFlip M Γ).SameCycle (j b) (rf f.1) := fun b f hs =>
        f.2 (((hf' hs f.1 f.2).2 (hrf _)) ▸ h.face_rim b)
      have rimv : ∀ b (v : {v // ¬OnSpine M Γ v}),
          ¬(M.rot⁻¹ * spineFlip M Γ).SameCycle (j b) (rv v.1) :=
        fun b v hs => v.2 ⟨j b, (hv' hs v.1 v.2).2 (hrv _), h.edge_rim b⟩
      have fv : ∀ (f : {f // f ∉ A}) (v : {v // ¬OnSpine M Γ v}),
          ¬(M.rot⁻¹ * spineFlip M Γ).SameCycle (rf f.1) (rv v.1) := fun f v hs =>
        v.2 ⟨rf f.1, (hv' hs v.1 v.2).2 (hrv _),
          h.edge_mem_of_face_notMem (by rw [hrf]; exact f.2)⟩
      rintro ((q | f) | v) ((q' | f') | v') e
      all_goals simp only [G, Sum.elim_inl, Sum.elim_inr] at e
      · induction q using Quotient.inductionOn with
        | h b =>
          induction q' using Quotient.inductionOn with
          | h b' =>
            exact congrArg (Sum.inl ∘ Sum.inl) (Quotient.sound (Perm.sameCycle_inv.1
              ((hret b b').2 (Quotient.exact e))))
      · induction q using Quotient.inductionOn with
        | h b => exact absurd (Quotient.exact e) (rimf b f')
      · induction q using Quotient.inductionOn with
        | h b => exact absurd (Quotient.exact e) (rimv b v')
      · induction q' using Quotient.inductionOn with
        | h b => exact absurd (Perm.SameCycle.symm (Quotient.exact e)) (rimf b f)
      · exact congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext
          (((hf' (Quotient.exact e) f.1 f.2).1 (hrf _)).symm.trans (hrf f'.1)))
      · exact absurd (Quotient.exact e) (fv f v')
      · induction q' using Quotient.inductionOn with
        | h b => exact absurd (Perm.SameCycle.symm (Quotient.exact e)) (rimv b v)
      · exact absurd (Perm.SameCycle.symm (Quotient.exact e)) (fv f' v)
      · exact congrArg Sum.inr (Subtype.ext
          (((hv' (Quotient.exact e) v.1 v.2).1 (hrv _)).symm.trans (hrv v'.1)))
    · intro q
      induction q using Quotient.inductionOn with
      | h d =>
        have hedge : ∀ x, M.edge x ∈ Γ → ∃ z, G z = Quotient.mk _ x := fun x e => by
          by_cases hf : M.face x ∈ A
          · obtain ⟨b, rfl⟩ := h.mem_range.2 ⟨hf, e⟩
            exact ⟨.inl (.inl (Quotient.mk _ b)), rfl⟩
          · refine ⟨.inl (.inr ⟨M.face x, hf⟩), Quotient.sound ?_⟩
            obtain ⟨i, hi⟩ := ((M.face_eq_iff x (rf (M.face x))).1 (hrf _).symm).exists_nat_pow_eq
            refine Perm.SameCycle.symm ⟨i, ?_⟩
            rw [zpow_natCast, ← hi]
            clear hi
            suffices ((M.rot⁻¹ * spineFlip M Γ) ^ i) x = ((M.rot⁻¹ * M.flip) ^ i) x ∧
                M.face (((M.rot⁻¹ * M.flip) ^ i) x) = M.face x from this.1
            induction i with
            | zero => exact ⟨rfl, rfl⟩
            | succ i ih =>
              rw [pow_succ', pow_succ', Perm.mul_apply, ih.1]
              refine ⟨?_, by rw [Perm.mul_apply, face_next, ih.2]⟩
              rw [Perm.mul_apply, Perm.mul_apply,
                spineFlip_of_mem (h.edge_mem_of_face_notMem (by rw [ih.2]; exact hf))]
              rfl
        by_cases e : M.edge d ∈ Γ
        · exact hedge d e
        by_cases hv : OnSpine M Γ (M.vert d)
        · obtain ⟨y, n, hy, rfl, hmin⟩ := exists_last_turn hv e
          obtain ⟨z, hz⟩ := hedge y hy
          exact ⟨z, hz.trans (Quotient.sound (sameCycle_spineFlip_iterate hmin).symm)⟩
        · refine ⟨.inr ⟨_, hv⟩, Quotient.sound ?_⟩
          obtain ⟨k, hk⟩ := ((M.vert_eq_iff d (rv (M.vert d))).1 (hrv _).symm).exists_nat_pow_eq
          show (M.rot⁻¹ * spineFlip M Γ).SameCycle (rv (M.vert d)) d
          rw [← hk, ← Perm.iterate_eq_pow]
          exact sameCycle_spineFlip_iterate fun m _ hm =>
            hv ⟨_, vert_iterate_rot M d (m + 1), hm⟩
  rw [numOrbits_singleton, ← Nat.card_congr (Equiv.ofBijective G hG), Nat.card_sum, Nat.card_sum]

/-- **The rim cycles of a connected spine of a sphere are counted by its vertices, the outside
cells and its edges.** -/
theorem natCard_onSpine_add_rim_cycles {d₀ : D} (hconn : ∀ d, M.component d = M.component d₀)
    (hχ : M.componentEulerChar (M.component d₀) = 2) (hne : Γ.Nonempty)
    (hΓ : ∀ v w, OnSpine M Γ v → OnSpine M Γ w → Relation.ReflTransGen
      (fun a b => ∃ d, M.edge d ∈ Γ ∧ M.vert d = a ∧ M.vert (M.flip d) = b) v w) :
    Nat.card {v // OnSpine M Γ v} + Nat.card {f // f ∉ A} +
      Nat.card (Quotient (Perm.SameCycle.setoid ν)) = Nat.card Γ + 2 := by
  classical
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  have hg := (isGenusZero_of_componentEulerChar hconn hχ).of_forall_apply_eq_or M.flip_flip
    (β := spineFlip M Γ) fun d =>
      (em (M.edge d ∈ Γ)).imp spineFlip_of_mem spineFlip_of_notMem
  have hm : Nat.card {d // spineFlip M Γ d ≠ d} = 2 * Nat.card Γ := by
    rw [← natCard_darts_mem M Γ]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun d => ⟨fun hd => ?_, fun e => ?_⟩)
    · exact by_contra fun e => hd (spineFlip_of_notMem e)
    · rw [spineFlip_of_mem e]
      exact M.flip_ne d
  have h1 := hg.numOrbits_add_numOrbits_mul
    (fun d => Function.Involutive.toPerm_involutive _ d) hm
  rw [numOrbits_rot_inv, numOrbits_rot_spineFlip hne hΓ, h.numOrbits_spine_boundary] at h1
  have h2 : Nat.card V = Nat.card {v // OnSpine M Γ v} + Nat.card {v // ¬OnSpine M Γ v} := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl fun v => OnSpine M Γ v).symm
  omega

/-- **On a sphere, a connected spine with one vertex more than edges, the outside cells counted as
vertices, has one rim cycle.** -/
theorem natCard_rim_cycles {d₀ : D} (hconn : ∀ d, M.component d = M.component d₀)
    (hχ : M.componentEulerChar (M.component d₀) = 2) (hne : Γ.Nonempty)
    (hΓ : ∀ v w, OnSpine M Γ v → OnSpine M Γ w → Relation.ReflTransGen
      (fun a b => ∃ d, M.edge d ∈ Γ ∧ M.vert d = a ∧ M.vert (M.flip d) = b) v w)
    (hcount : Nat.card {v // OnSpine M Γ v} + Nat.card {f // f ∉ A} = Nat.card Γ + 1) :
    Nat.card (Quotient (Perm.SameCycle.setoid ν)) = 1 := by
  have := h.natCard_onSpine_add_rim_cycles hconn hχ hne hΓ
  omega

end IsCutRim

end ShortProofs.TuraevViroExtended
