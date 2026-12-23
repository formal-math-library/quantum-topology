/-
The data of a trisection code as lists of numbered intersections.
-/
import Canon.Trisection.Code

/-!
# Trisection codes as lists of intersections

A trisection datum may be given by one list of signs for all intersections and, for every curve of
the three colours, by the list of the intersections on it.  Such lists come from a code exactly if
every intersection occurs twice in all, on two curves of different colours.

## Main results

* `Trisection.exists_code_iff_count`: the lists that belong to a code.
-/

namespace Trisection

/-- In a family of lists everything occurs exactly once. -/
private theorem once_iff {X : Type*} [DecidableEq X] {g : ℕ} (L : Fin g → List X) :
    ((List.ofFn L).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn L).flatten) ↔
      ∀ x, ∑ i, (L i).count x = 1 := by
  have h : ∀ x, (List.ofFn L).flatten.count x = ∑ i, (L i).count x := fun x => by
    rw [List.count_flatten, List.map_ofFn, List.sum_ofFn]
    rfl
  simp only [List.nodup_iff_count_le_one, ← List.count_pos_iff, h]
  exact ⟨fun ⟨h₁, h₂⟩ x => le_antisymm (h₁ x) (h₂ x), fun h' => ⟨fun x => (h' x).le, fun x =>
    (h' x).ge⟩⟩

open Classical in
/-- Lists in which everything occurs once, renamed injectively: what has a name occurs once. -/
private theorem sum_count_map {X Y : Type*} [DecidableEq X] [DecidableEq Y] {g : ℕ} {f : X → Y}
    (hf : Function.Injective f) {L : Fin g → List X} (hL : ∀ x, ∑ i, (L i).count x = 1) (y : Y) :
    ∑ i, ((L i).map f).count y = if ∃ x, f x = y then 1 else 0 := by
  split_ifs with h
  · obtain ⟨x, rfl⟩ := h
    simp only [List.count_map_of_injective _ f hf, hL]
  · exact Finset.sum_eq_zero fun i _ => List.count_eq_zero.2 fun hy =>
      h ((List.mem_map.1 hy).imp fun _ hx => hx.2)

/-- Lists of names in which every name occurs once are renamed lists in which everything does. -/
private theorem exists_map_eq {X Y : Type*} [DecidableEq X] [DecidableEq Y] {g : ℕ} {f : X → Y}
    (hf : Function.Injective f) {L : Fin g → List Y}
    (hL : ∀ y, ∑ i, (L i).count y ≤ 1) (h : ∀ y, 0 < ∑ i, (L i).count y ↔ ∃ x, f x = y) :
    ∃ K : Fin g → List X, ((List.ofFn K).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn K).flatten) ∧
      L = fun i => (K i).map f := by
  have hK : ∀ i, L i ∈ Set.range (List.map f) := fun i => by
    rw [Set.range_list_map]
    exact fun y hy => (h y).1 ((List.count_pos_iff.2 hy).trans_le
      (Finset.single_le_sum (f := fun i => (L i).count y) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)))
  choose K hK using hK
  obtain rfl : L = fun i => (K i).map f := funext fun i => (hK i).symm
  refine ⟨K, (once_iff K).2 fun x => ?_, rfl⟩
  have h₁ := hL (f x)
  have h₂ := (h (f x)).2 ⟨x, rfl⟩
  simp only [List.count_map_of_injective _ f hf] at h₁ h₂
  exact le_antisymm h₁ h₂

/-- **The lists of a trisection datum.** Signs `σ` of `N` intersections and lists `I` of the
intersections on the `g` curves of each of three colours are those of a `Trisection.Code` exactly if
every intersection stands on two curves in all, once on each, and these have different colours. -/
theorem exists_code_iff_count {g N : ℕ} (σ : Fin N → ℤˣ) (I : Fin 3 → Fin g → List (Fin N)) :
    (∃ (D : Code g) (e : Fin D.numAB ⊕ Fin D.numBC ⊕ Fin D.numCA ≃ Fin N),
      I = ![fun i => (D.curveA i).map (e ∘ Sum.map id Sum.inr),
        fun i => (D.curveB i).map (e ∘ Sum.map id Sum.inl),
        fun i => (D.curveC i).map (e ∘ Sum.inr)] ∧
      σ ∘ e = Sum.elim D.signAB (Sum.elim D.signBC D.signCA)) ↔
    ∀ x, ∑ c, ∑ i, (I c i).count x = 2 ∧ ∀ c, ∑ i, (I c i).count x ≤ 1 := by
  classical
  constructor
  · rintro ⟨D, e, rfl, -⟩ x
    obtain ⟨y, rfl⟩ := e.surjective x
    have hA := sum_count_map (f := e ∘ Sum.map id Sum.inr)
      (e.injective.comp (Function.injective_id.sumMap Sum.inr_injective))
      ((once_iff _).1 D.curveA_once) (e y)
    have hB := sum_count_map (f := e ∘ Sum.map id Sum.inl)
      (e.injective.comp (Function.injective_id.sumMap Sum.inl_injective))
      ((once_iff _).1 D.curveB_once) (e y)
    have hC := sum_count_map (f := e ∘ Sum.inr) (e.injective.comp Sum.inr_injective)
      ((once_iff _).1 D.curveC_once) (e y)
    simp only [Function.comp_apply, e.apply_eq_iff_eq, Sum.exists, Sum.map_inl, Sum.map_inr]
      at hA hB hC
    simp only [Fin.sum_univ_three, Fin.forall_fin_succ]
    obtain y | y | y := y <;> simp_all
  · intro h
    have h' : ∀ x, ∑ i, (I 0 i).count x + ∑ i, (I 1 i).count x + ∑ i, (I 2 i).count x = 2 ∧
        ∑ i, (I 0 i).count x ≤ 1 ∧ ∑ i, (I 1 i).count x ≤ 1 ∧ ∑ i, (I 2 i).count x ≤ 1 := fun x =>
      ⟨(Fin.sum_univ_three _).symm.trans (h x).1, (h x).2 0, (h x).2 1, (h x).2 2⟩
    let T : Fin 3 → Type := fun c => {x : Fin N // ∑ i, (I c i).count x = 0}
    let ε : ∀ c, Fin (Fintype.card (T c)) ≃ T c := fun c => (Fintype.equivFin _).symm
    let f : Fin (Fintype.card (T 2)) ⊕ Fin (Fintype.card (T 0)) ⊕ Fin (Fintype.card (T 1)) →
        Fin N :=
      Sum.elim (fun a => (ε 2 a).1) (Sum.elim (fun a => (ε 0 a).1) fun a => (ε 1 a).1)
    have hT : ∀ c x, (∃ a, (ε c a).1 = x) ↔ ∑ i, (I c i).count x = 0 := fun c x =>
      ⟨fun ⟨a, ha⟩ => ha ▸ (ε c a).2, fun hx => ⟨(ε c).symm ⟨x, hx⟩, by simp⟩⟩
    have hne : ∀ {c d} (a b), c ≠ d → (ε c a).1 ≠ (ε d b).1 := fun {c d} a b hcd he => by
      have hc := (hT c _).1 ⟨a, rfl⟩
      have hd := (hT d _).1 ⟨b, he.symm⟩
      have hx := h' (ε c a).1
      obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      all_goals obtain rfl | rfl | rfl : d = 0 ∨ d = 1 ∨ d = 2 := by omega
      all_goals first | exact hcd rfl | omega
    have hf : Function.Bijective f := by
      refine ⟨((Subtype.val_injective.comp (ε 2).injective).sumElim
        ((Subtype.val_injective.comp (ε 0).injective).sumElim
          (Subtype.val_injective.comp (ε 1).injective) fun a b => hne a b (by decide)) ?_),
        fun x => ?_⟩
      · rintro a (b | b)
        · exact hne a b (by decide)
        · exact hne a b (by decide)
      · have := h' x
        obtain hx | hx | hx : ∑ i, (I 2 i).count x = 0 ∨ ∑ i, (I 0 i).count x = 0 ∨
            ∑ i, (I 1 i).count x = 0 := by omega
        · exact ((hT 2 x).2 hx).imp' Sum.inl fun _ h => h
        · exact ((hT 0 x).2 hx).imp' (Sum.inr ∘ Sum.inl) fun _ h => h
        · exact ((hT 1 x).2 hx).imp' (Sum.inr ∘ Sum.inr) fun _ h => h
    have hpos : ∀ x, (0 < ∑ i, (I 0 i).count x ↔ ∑ i, (I 2 i).count x = 0 ∨
        ∑ i, (I 1 i).count x = 0) ∧ (0 < ∑ i, (I 1 i).count x ↔ ∑ i, (I 2 i).count x = 0 ∨
        ∑ i, (I 0 i).count x = 0) ∧ (0 < ∑ i, (I 2 i).count x ↔ ∑ i, (I 0 i).count x = 0 ∨
        ∑ i, (I 1 i).count x = 0) := fun x => by
      have := h' x
      omega
    obtain ⟨A, hA, hIA⟩ := exists_map_eq (f := f ∘ Sum.map id Sum.inr)
      (hf.1.comp (Function.injective_id.sumMap Sum.inr_injective)) (fun x => (h x).2 0) fun x => by
        rw [(hpos x).1, ← hT, ← hT, Sum.exists]
        rfl
    obtain ⟨B, hB, hIB⟩ := exists_map_eq (f := f ∘ Sum.map id Sum.inl)
      (hf.1.comp (Function.injective_id.sumMap Sum.inl_injective)) (fun x => (h x).2 1) fun x => by
        rw [(hpos x).2.1, ← hT, ← hT, Sum.exists]
        rfl
    obtain ⟨C, hC, hIC⟩ := exists_map_eq (f := f ∘ Sum.inr) (hf.1.comp Sum.inr_injective)
      (fun x => (h x).2 2) fun x => by
        rw [(hpos x).2.2, ← hT, ← hT, Sum.exists]
        rfl
    refine ⟨⟨_, _, _, A, B, C, σ ∘ f ∘ Sum.inl, σ ∘ f ∘ Sum.inr ∘ Sum.inl,
      σ ∘ f ∘ Sum.inr ∘ Sum.inr, hA, hB, hC⟩, Equiv.ofBijective f hf, ?_, ?_⟩
    · funext c
      obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      exacts [hIA, hIB, hIC]
    · funext y
      obtain y | y | y := y <;> rfl

end Trisection
