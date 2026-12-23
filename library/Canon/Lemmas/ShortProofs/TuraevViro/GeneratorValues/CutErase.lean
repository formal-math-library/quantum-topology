/-
The erasure of an edge off the spine of a decomposition that is cut along it.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CutMap
import Canon.Lemmas.StringNet.EdgeErase

/-!
# Cutting commutes with the erasure of an edge off the spine

When an edge off the spine is erased the rim is unchanged, and the cut decomposition of the new
map is the cut decomposition of the old one with the edge over the erased one erased.

## Main results

* `IsCutRim.exists_erase`, `IsCutRim.of_erase`: the rim passes both ways through the erasure.
* `IsCutRim.eraseCompatible_cutMap`: the erasure of the edge above.
-/

universe t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open Equiv StringNet

variable {D V E F Rm D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {A : Set F} {Γ : Set E} {A' : Set F'} {Γ' : Set E'} {j : Rm → D} {j' : Rm → D'} {ν : Perm Rm}

/-- The cells and spine edges after an erasure are those before. -/
structure KeepsSpine (he : M.IsEdgeErasure M' ι d) (A : Set F) (Γ : Set E) (A' : Set F')
    (Γ' : Set E') : Prop where
  edge_notMem : M.edge d ∉ Γ
  face_erased : M.face d ∈ A
  mem_cells : ∀ f, he.faceMap f ∈ A' ↔ f ∈ A
  mem_spine : ∀ e, e ∈ Γ' ↔ he.edgeMap e ∈ Γ

namespace KeepsSpine

variable {he : M.IsEdgeErasure M' ι d} (hk : KeepsSpine he A Γ A' Γ')

include hk

theorem face_mem_iff (x : D') : M'.face x ∈ A' ↔ M.face (ι x) ∈ A := by
  rw [← he.faceMap_face, hk.mem_cells]

theorem edge_mem_iff (x : D') : M'.edge x ∈ Γ' ↔ M.edge (ι x) ∈ Γ := by
  rw [hk.mem_spine, he.edgeMap_edge]

theorem edge_notMem_of_mem {y : D} (hy : y ∈ ({d, M.flip d} : Set D)) : M.edge y ∉ Γ := by
  rcases hy with rfl | rfl
  · exact hk.edge_notMem
  · rw [M.edge_flip_eq]
    exact hk.edge_notMem

theorem mem_range_of_mem {y : D} (hy : M.edge y ∈ Γ) : ∃ x, ι x = y :=
  he.exists_eq (fun e => hk.edge_notMem (e ▸ hy))
    fun e => hk.edge_notMem_of_mem (Or.inr e) hy

/-- Turning in the new map up to the spine is turning in the old one. -/
theorem exists_first_of_new : ∀ (n : ℕ) (x : D'),
    (∀ m < n, M'.edge (M'.rot^[m + 1] x) ∉ Γ') →
      ∃ N, ι (M'.rot^[n + 1] x) = M.rot^[N + 1] (ι x) ∧
        ∀ m < N, M.edge (M.rot^[m + 1] (ι x)) ∉ Γ
  | 0, x, _ => by
    obtain ⟨N, hN, hm⟩ := he.rot_apply x
    exact ⟨N, hN, fun m h => hk.edge_notMem_of_mem (hm m h)⟩
  | n + 1, x, hn => by
    obtain ⟨N₁, hN₁, hm₁⟩ := he.rot_apply x
    obtain ⟨N₂, hN₂, hm₂⟩ := exists_first_of_new n (M'.rot x) fun m hm => by
      have := hn (m + 1) (Nat.succ_lt_succ hm)
      rwa [Function.iterate_succ_apply] at this
    have hshift : ∀ p, M.rot^[p] (ι (M'.rot x)) = M.rot^[p + (N₁ + 1)] (ι x) := fun p => by
      rw [Function.iterate_add_apply, ← hN₁]
    refine ⟨N₂ + (N₁ + 1), ?_, fun m hm => ?_⟩
    · rw [Function.iterate_succ_apply, hN₂, hshift,
        show N₂ + 1 + (N₁ + 1) = N₂ + (N₁ + 1) + 1 by omega]
    · rcases lt_trichotomy m N₁ with h | rfl | h
      · exact hk.edge_notMem_of_mem (hm₁ m h)
      · rw [← hN₁, ← hk.edge_mem_iff]
        exact hn 0 n.succ_pos
      · have := hm₂ (m - (N₁ + 1)) (by omega)
        rwa [hshift, show m - (N₁ + 1) + 1 + (N₁ + 1) = m + 1 by omega] at this

/-- Turning in the old map up to the spine is turning in the new one. -/
theorem exists_first_of_old : ∀ (N : ℕ) (x : D'), M.edge (M.rot^[N + 1] (ι x)) ∈ Γ →
    (∀ m < N, M.edge (M.rot^[m + 1] (ι x)) ∉ Γ) →
      ∃ n, ι (M'.rot^[n + 1] x) = M.rot^[N + 1] (ι x) ∧
        ∀ m < n, M'.edge (M'.rot^[m + 1] x) ∉ Γ' := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro x hhit hlow
    obtain ⟨N₁, hN₁, hm₁⟩ := he.rot_apply x
    have hle : N₁ ≤ N := by
      by_contra h
      exact hk.edge_notMem_of_mem (hm₁ N (by omega)) hhit
    rcases hle.eq_or_lt with rfl | hlt
    · exact ⟨0, hN₁, fun m hm => absurd hm m.not_lt_zero⟩
    have hshift : ∀ p, M.rot^[p] (ι (M'.rot x)) = M.rot^[p + (N₁ + 1)] (ι x) := fun p => by
      rw [Function.iterate_add_apply, ← hN₁]
    have hN : N - (N₁ + 1) + 1 + (N₁ + 1) = N + 1 := by omega
    obtain ⟨n, hn, hnlow⟩ := ih (N - (N₁ + 1)) (by omega) (M'.rot x)
      (by rw [hshift, hN]; exact hhit) fun m hm => by
        rw [hshift, show m + 1 + (N₁ + 1) = m + (N₁ + 1) + 1 by omega]
        exact hlow _ (by omega)
    refine ⟨n + 1, ?_, fun m hm => ?_⟩
    · rw [Function.iterate_succ_apply, hn, hshift, hN]
    · cases m with
      | zero =>
        rw [Function.iterate_one, hk.edge_mem_iff, hN₁]
        exact hlow _ hlt
      | succ m =>
        rw [Function.iterate_succ_apply]
        exact hnlow m (by omega)

end KeepsSpine

namespace IsCutRim

variable {he : M.IsEdgeErasure M' ι d}

/-- **The rim of the old map is that of the new one.** -/
theorem exists_erase (h : IsCutRim M A Γ j ν) (hk : KeepsSpine he A Γ A' Γ') :
    ∃ j' : Rm → D', (∀ b, ι (j' b) = j b) ∧ IsCutRim M' A' Γ' j' ν := by
  choose j' hj' using fun b => hk.mem_range_of_mem (h.edge_rim b)
  refine ⟨j', hj', ⟨fun a b e => h.injective ?_, Set.ext fun x => ⟨?_, ?_⟩,
    fun x hx => ?_, fun b => ?_⟩⟩
  · rw [← hj', ← hj', e]
  · rintro ⟨b, rfl⟩
    exact ⟨(hk.face_mem_iff _).2 (hj' b ▸ h.face_rim b),
      (hk.edge_mem_iff _).2 (hj' b ▸ h.edge_rim b)⟩
  · rintro ⟨hA, hΓ⟩
    obtain ⟨b, hb⟩ := h.mem_range.2 ⟨(hk.face_mem_iff x).1 hA, (hk.edge_mem_iff x).1 hΓ⟩
    exact ⟨b, he.injective ((hj' b).trans hb)⟩
  · rw [hk.edge_mem_iff] at hx
    exact (hk.face_mem_iff x).2 (h.face_mem _ hx)
  · obtain ⟨N, hN, hlow⟩ := h.next b
    rw [← hj' b] at hN hlow
    obtain ⟨n, hn, hnlow⟩ := hk.exists_first_of_old N (j' b)
      (by rw [← hN, M.edge_flip_eq]; exact h.edge_rim _) hlow
    exact ⟨n, he.injective (by rw [hn, he.flip_apply, hj', hN]), hnlow⟩

/-- **The rim of the new map is one of the old one.** -/
theorem of_erase (h' : IsCutRim M' A' Γ' j' ν) (hk : KeepsSpine he A Γ A' Γ') :
    IsCutRim M A Γ (fun b => ι (j' b)) ν := by
  refine ⟨fun a b e => h'.injective (he.injective e), Set.ext fun y => ⟨?_, ?_⟩,
    fun y hy => ?_, fun b => ?_⟩
  · rintro ⟨b, rfl⟩
    exact ⟨(hk.face_mem_iff _).1 (h'.face_rim b), (hk.edge_mem_iff _).1 (h'.edge_rim b)⟩
  · rintro ⟨hA, hΓ⟩
    obtain ⟨x, rfl⟩ := hk.mem_range_of_mem hΓ
    obtain ⟨b, rfl⟩ := h'.mem_range.2 ⟨(hk.face_mem_iff x).2 hA, (hk.edge_mem_iff x).2 hΓ⟩
    exact ⟨b, rfl⟩
  · by_cases hd : y ∈ Set.range ι
    · obtain ⟨x, rfl⟩ := hd
      rw [← hk.edge_mem_iff] at hy
      exact (hk.face_mem_iff x).1 (h'.face_mem _ hy)
    · rcases he.mem_of_notMem_range hd with rfl | rfl
      · exact hk.face_erased
      · rw [← hk.mem_cells, (he.faceMap_eq_iff _ _).2 (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩),
          hk.mem_cells]
        exact hk.face_erased
  · obtain ⟨n, hn, hnlow⟩ := h'.next b
    obtain ⟨N, hN, hlow⟩ := hk.exists_first_of_new n (j' b) hnlow
    exact ⟨N, by rw [← hN, ← hn, he.flip_apply], hlow⟩

/-- The darts of the cut new map in the cut old map. -/
def cutIota (hk : KeepsSpine he A Γ A' Γ') : CutDart M' A' Rm → CutDart M A Rm :=
  Sum.map (fun x => ⟨ι x.1, (hk.face_mem_iff _).1 x.2⟩) id

variable (h : IsCutRim M A Γ j ν) (h' : IsCutRim M' A' Γ' j' ν) (hk : KeepsSpine he A Γ A' Γ')
  (hj : ∀ b, ι (j' b) = j b) [Finite Rm]

include hj

omit [Finite Rm] in
theorem cutProj_cutIota (x : CutDart M' A' Rm) :
    cutProj M A j (cutIota hk x) = ι (cutProj M' A' j' x) := by
  rcases x with x | b
  · rfl
  · exact ((he.flip_apply _).trans (congrArg M.flip (hj b))).symm

omit [Finite Rm] in
theorem cutFlip_cutIota (x : CutDart M' A' Rm) :
    cutIota hk (h'.cutFlip x) = h.cutFlip (cutIota hk x) := by
  rcases x with x | b
  · by_cases e : M'.edge x.1 ∈ Γ'
    · obtain ⟨b, hb⟩ := h'.mem_range.2 ⟨x.2, e⟩
      rw [h'.cutFlip_inl_rim hb]
      exact (h.cutFlip_inl_rim (show j b = ι x.1 by rw [← hj, hb])).symm
    · refine Eq.trans ?_ (h.cutFlip_inl_inner (d := ⟨ι x.1, _⟩) (mt (hk.edge_mem_iff _).2 e)).symm
      rw [h'.cutFlip_inl_inner e]
      exact congrArg Sum.inl (Subtype.ext (he.flip_apply _))
  · exact congrArg Sum.inl (Subtype.ext (hj b))

/-- **The cut new map is the cut old map with the edge over the erased one erased.** -/
theorem isEdgeErasure_cutMap :
    h.cutMap.IsEdgeErasure h'.cutMap (cutIota hk) (.inl ⟨d, hk.face_erased⟩) := by
  have hflip : M.face (M.flip d) ∈ A :=
    h.face_mem _ (hk.edge_notMem_of_mem (Or.inr rfl))
  have hfd : h.cutMap.flip (.inl ⟨d, hk.face_erased⟩) = .inl ⟨M.flip d, hflip⟩ :=
    h.cutFlip_inl_inner hk.edge_notMem
  refine ⟨fun e => he.vert_ne (?_ : _), fun e => he.face_ne ?_, ?_, Set.ext fun y => ?_,
    h.cutFlip_cutIota h' hk hj, fun x => ?_⟩
  · have := h.vert_cutProj_eq e
    rwa [hfd] at this
  · rw [hfd] at e
    exact congrArg Subtype.val (Sum.inl.inj e)
  · exact Sum.map_injective.2
      ⟨fun a b e => Subtype.ext (he.injective (congrArg Subtype.val e)), fun _ _ e => e⟩
  · rw [hfd]
    constructor
    · rintro ⟨x | b, rfl⟩ hy <;> simp [cutIota, he.ne_left, he.ne_right] at hy
    · intro hy
      rcases y with ⟨y, hy'⟩ | b
      · obtain ⟨x, rfl⟩ := he.exists_eq (fun e => hy (Or.inl (congrArg Sum.inl (Subtype.ext e))))
          fun e => hy (Or.inr (congrArg Sum.inl (Subtype.ext e)))
        exact ⟨.inl ⟨x, (hk.face_mem_iff x).2 hy'⟩, rfl⟩
      · exact ⟨.inr b, rfl⟩
  · rcases x with x | b
    · obtain ⟨n, hn, hm⟩ := he.rot_apply x.1
      have inner : ∀ y, M.edge (M.rot y) ∉ Γ → ∀ hy : M.face y ∈ A,
          ∃ hy', h.cutMap.rot (.inl ⟨y, hy⟩) = .inl ⟨M.rot y, hy'⟩ := fun y hy hA =>
        ⟨h.face_mem _ hy, h.eq_of_cutProj_eq (h.cutProj_rot_inl ⟨y, hA⟩)
          (h.isLeft_rot_inl_of_notMem ⟨y, hA⟩ hy)⟩
      have walkUp : ∀ m ≤ n, ∃ hm', h.cutMap.rot^[m] (cutIota hk (.inl x)) =
          .inl ⟨M.rot^[m] (ι x.1), hm'⟩ := by
        intro m
        induction m with
        | zero => exact fun _ => ⟨_, rfl⟩
        | succ m ih =>
          intro hle
          obtain ⟨h₁, h₂⟩ := ih (by omega)
          obtain ⟨h₃, h₄⟩ := inner _ (by
            rw [← Function.iterate_succ_apply' M.rot]
            exact hk.edge_notMem_of_mem (hm m hle)) h₁
          refine ⟨by rw [Function.iterate_succ_apply']; exact h₃, ?_⟩
          rw [Function.iterate_succ_apply', h₂, h₄]
          exact congrArg Sum.inl (Subtype.ext (Function.iterate_succ_apply' ..).symm)
      obtain ⟨h₁, h₂⟩ := walkUp n le_rfl
      refine ⟨n, ?_, fun m hmn => ?_⟩
      · rw [Function.iterate_succ_apply', h₂]
        have hp' := congrArg ι (h'.cutProj_rot_inl x)
        rw [← cutProj_cutIota hk hj, hn, Function.iterate_succ_apply', ← h.cutProj_rot_inl ⟨_, h₁⟩]
          at hp'
        refine h.eq_of_cutProj_eq hp' ?_
        rw [show ∀ z : CutDart M' A' Rm, (cutIota hk z).isLeft = z.isLeft by rintro (z | b) <;> rfl]
        by_cases hΓ : M'.edge (M'.rot x.1) ∈ Γ'
        · rw [h'.isLeft_rot_inl_of_mem x hΓ, h.isLeft_rot_inl_of_mem ⟨_, h₁⟩]
          rwa [← Function.iterate_succ_apply' M.rot, ← hn, ← hk.edge_mem_iff]
        · rw [h'.isLeft_rot_inl_of_notMem x hΓ, h.isLeft_rot_inl_of_notMem ⟨_, h₁⟩]
          rwa [← Function.iterate_succ_apply' M.rot, ← hn, ← hk.edge_mem_iff]
      · obtain ⟨h₃, h₄⟩ := walkUp (m + 1) hmn
        rw [h₄, hfd]
        rcases hm m hmn with e | e
        exacts [Or.inl (congrArg Sum.inl (Subtype.ext e)),
          Or.inr (congrArg Sum.inl (Subtype.ext e))]
    · refine ⟨0, ?_, fun m hm => absurd hm m.not_lt_zero⟩
      rw [Function.iterate_one, h'.rot_inr, show cutIota hk (.inr b) = .inr b from rfl, h.rot_inr]
      exact congrArg Sum.inl (Subtype.ext (hj _))

omit hj in
/-- The side after the erased one in the cut decomposition. -/
theorem cutMap_next_erased :
    (h.cutMap.rot⁻¹ * h.cutMap.flip) (.inl ⟨d, hk.face_erased⟩) =
      .inl ⟨(M.rot⁻¹ * M.flip) d, by rw [face_next]; exact hk.face_erased⟩ := by
  rw [h.cutMap_next, cutStep_inl]

/-- **Compatible erasures stay compatible after cutting.** -/
theorem eraseCompatible_cutMap {o : Orientation M} {o' : Orientation M'}
    {base : {b : F → D // ∀ f, M.face (b f) = f}}
    {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
    (hc : EraseCompatible M M' ι d o o' base.1 base'.1) :
    EraseCompatible h.cutMap h'.cutMap (cutIota hk) (.inl ⟨d, hk.face_erased⟩)
      (h.cutOrientation o) (h'.cutOrientation o') (h.cutBase base).1 (h'.cutBase base').1 := by
  refine ⟨h.isEdgeErasure_cutMap h' hk hj, fun x => ?_, ?_, ?_, (h'.cutBase base').2, fun f => ?_⟩
  · rw [cutOrientation_apply, cutOrientation_apply, cutProj_cutIota hk hj, hc.2.1]
  · exact congrArg Sum.inl (Subtype.ext hc.2.2.1)
  · show (h.cutBase base).1 (h.cutMap.face (h.cutFlip (.inl ⟨d, hk.face_erased⟩))) =
      h.cutFlip (.inl ⟨d, hk.face_erased⟩)
    rw [h.cutFlip_inl_inner hk.edge_notMem]
    exact congrArg Sum.inl (Subtype.ext hc.2.2.2.1)
  · rcases f with ⟨f, hf⟩ | q
    · rcases hc.2.2.2.2.2 f with e | e
      · left
        rw [h.cutMap_next_erased hk]
        exact congrArg Sum.inl (Subtype.ext e)
      · exact Or.inr (congrArg Sum.inl (Subtype.ext e))
    · exact Or.inr (congrArg Sum.inr (congrArg Quotient.out (Quotient.out_eq q)))

end IsCutRim

end ShortProofs.TuraevViroExtended
