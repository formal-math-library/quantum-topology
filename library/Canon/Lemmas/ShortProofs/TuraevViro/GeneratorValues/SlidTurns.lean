/-
The turns along a rim after one of its arcs is slid onto a chord.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandPoints

/-!
# The turns after a slide

A cyclic list of darts follows the turns of a spine, and a chord joins the start of a segment `AP`
of it to the end of the segment `AQ` that comes next, on their side.  In the spine with the chord
and without `AQ` the chord, out and back, and `AP` take the places of `AP` and `AQ`.

## Main results

* `IsNextIn.left_unique`, `IsNextIn.of_pair`, `IsNextIn.next_or`: next darts of spines.
* `isChain_slid`: **the turns after the slide.**
-/

universe t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open StringNet

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {Γ Γ₁ Γ₂ : Set E}

/-- The dart before the next one is unique. -/
theorem IsNextIn.left_unique {x y z : D} (hx : IsNextIn M Γ x z) (hy : IsNextIn M Γ y z)
    (hxΓ : M.edge x ∈ Γ) (hyΓ : M.edge y ∈ Γ) : x = y := by
  have key : ∀ {a b : D} {n m : ℕ}, M.rot^[n + 1] a = z → M.rot^[m + 1] b = z → n < m →
      a = M.rot^[(m - n - 1) + 1] b := fun {a b n m} e e' h =>
    M.rot.injective.iterate (n + 1) (by
      rw [e, ← e', ← Function.iterate_add_apply]
      congr 1
      omega)
  obtain ⟨n, hn, hn'⟩ := hx
  obtain ⟨m, hm, hm'⟩ := hy
  rcases lt_trichotomy n m with h | rfl | h
  · exact absurd (key hn hm h ▸ hxΓ) (hm' _ (by omega))
  · exact M.rot.injective.iterate (n + 1) (hn.trans hm.symm)
  · exact absurd (key hm hn h ▸ hyΓ) (hn' _ (by omega))

/-- At a point with two spine darts each is next to the other. -/
theorem IsNextIn.of_pair {x y : D} (he : M.vert y = M.vert x) (hne : x ≠ y)
    (honly : ∀ z, M.vert z = M.vert x → M.edge z ∈ Γ → z = x ∨ z = y) : IsNextIn M Γ x y := by
  classical
  have hex : ∃ n, M.rot^[n + 1] x = y := by
    obtain ⟨m, hm⟩ := ((M.vert_eq_iff _ _).1 he.symm).exists_nat_pow_eq
    rw [← Equiv.Perm.iterate_eq_pow] at hm
    rcases m with _ | m
    exacts [absurd hm hne, ⟨m, hm⟩]
  refine ⟨Nat.find hex, Nat.find_spec hex, fun i hi hmem => ?_⟩
  have hv : ∀ i, M.vert (M.rot^[i] x) = M.vert x := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', M.vert_rot_eq, ih]
  rcases honly _ (hv _) hmem with e | e
  · refine Nat.find_min hex (m := Nat.find hex - (i + 1)) (by omega) ?_
    have := Nat.find_spec hex
    rw [show Nat.find hex + 1 = (Nat.find hex - (i + 1) + 1) + (i + 1) by omega,
      Function.iterate_add_apply, e] at this
    exact this
  · exact Nat.find_min hex hi e

/-- In a larger spine a next dart is still next, or a new dart comes between. -/
theorem IsNextIn.next_or {y z : D} (h : IsNextIn M Γ₁ y z) :
    IsNextIn M Γ y z ∨ ∃ e, IsNextIn M Γ y e ∧ M.edge e ∈ Γ ∧ M.edge e ∉ Γ₁ ∧
      M.vert e = M.vert y ∧ IsNextIn M Γ₁ e z := by
  classical
  obtain ⟨n, hn, hoff⟩ := h
  by_cases hex : ∃ m, m < n ∧ M.edge (M.rot^[m + 1] y) ∈ Γ
  · have hnext : IsNextIn M Γ y (M.rot^[Nat.find hex + 1] y) := ⟨Nat.find hex, rfl,
      fun i hi hmem => Nat.find_min hex hi ⟨lt_trans hi (Nat.find_spec hex).1, hmem⟩⟩
    have hlt := (Nat.find_spec hex).1
    refine Or.inr ⟨_, hnext, (Nat.find_spec hex).2, hoff _ hlt, hnext.vert_eq,
      n - Nat.find hex - 1, ?_, fun i hi => ?_⟩
    · rw [← Function.iterate_add_apply, ← hn]
      congr 1
      omega
    · rw [← Function.iterate_add_apply,
        show i + 1 + (Nat.find hex + 1) = (i + Nat.find hex + 1) + 1 by omega]
      exact hoff _ (by omega)
  · exact Or.inl ⟨n, hn, fun i hi hmem => hex ⟨i, hi, hmem⟩⟩

/-- A chain of two nonempty lists. -/
theorem isChain_append_iff_of_ne {X : Type*} {R : X → X → Prop} {A B : List X} (hA : A ≠ [])
    (hB : B ≠ []) :
    (A ++ B).IsChain R ↔ A.IsChain R ∧ B.IsChain R ∧ R (A.getLast hA) (B.head hB) := by
  rw [List.isChain_append, List.getLast?_eq_some_getLast hA, List.head?_eq_some_head hB]
  simp

variable {qf AP AQ af rf Z ch : List D} {d₀ : D}

/-- **The turns after the slide.**  The new darts at the old spine are the ends of the chord, and
at the corners of the triangle its sides follow each other. -/
theorem isChain_slid (hsub₁ : Γ₁ ⊆ Γ) (hsub₂ : Γ₂ ⊆ Γ) (hq : qf ≠ []) (hP : AP ≠ [])
    (hQ : AQ ≠ []) (ha : af ≠ []) (hr : rf ≠ []) (hL : ch ≠ []) (hd₀ : d₀ ∈ qf)
    (hnd : (qf ++ AP ++ AQ ++ af ++ (AQ.map M.flip).reverse ++ rf ++ Z).Nodup)
    (hmem : ∀ x ∈ qf ++ AP ++ AQ ++ af ++ (AQ.map M.flip).reverse ++ rf ++ Z, M.edge x ∈ Γ₁)
    (hchain : (qf ++ AP ++ AQ ++ af ++ (AQ.map M.flip).reverse ++ rf ++ Z ++ [d₀]).IsChain
      fun x y => IsNextIn M Γ₁ y (M.flip x))
    (hchΓ : ∀ x ∈ ch, M.edge x ∈ Γ ∧ M.edge x ∉ Γ₁)
    (hnew : ∀ e, M.edge e ∈ Γ → M.edge e ∉ Γ₁ → OnSpine M Γ₁ (M.vert e) →
      e = ch.head hL ∨ e = M.flip (ch.getLast hL))
    (hends : M.vert (ch.head hL) ≠ M.vert (M.flip (ch.getLast hL)))
    (hjP : IsNextIn M Γ (AP.head hP) (ch.head hL))
    (hjL : IsNextIn M Γ (M.flip (ch.getLast hL)) (M.flip (AQ.getLast hQ)))
    (hoff : ∀ x ∈ AQ, M.edge x ∉ Γ₂)
    (hint : ch.IsChain fun x y => IsNextIn M Γ y (M.flip x) ∧ IsNextIn M Γ (M.flip x) y) :
    (qf ++ ch ++ af ++ (ch.map M.flip).reverse ++ AP ++ rf ++ Z ++ [d₀]).IsChain
      fun x y => IsNextIn M Γ₂ y (M.flip x) := by
  set P := AP.head hP
  set L := ch.head hL
  set L' := M.flip (ch.getLast hL)
  set Q' := M.flip (AQ.getLast hQ)
  have hQb : (AQ.map M.flip).reverse ≠ [] := by simp [hQ]
  have hLb : (ch.map M.flip).reverse ≠ [] := by simp [hL]
  have hZ' : Z ++ [d₀] ≠ [] := by simp
  have hP' : P ∈ AP := List.head_mem hP
  have hQ' : AQ.getLast hQ ∈ AQ := List.getLast_mem hQ
  have hmemQ : ∀ x ∈ (AQ.map M.flip).reverse,
      x ∈ qf ++ AP ++ AQ ++ af ++ (AQ.map M.flip).reverse ++ rf ++ Z := fun x hx => by
    simp only [List.mem_append]
    tauto
  have hPQ : (∀ y ∈ qf, y ≠ P ∧ y ≠ AQ.getLast hQ) ∧
      (∀ y ∈ af, y ≠ P ∧ y ≠ AQ.getLast hQ) ∧ (∀ y ∈ rf, y ≠ P ∧ y ≠ AQ.getLast hQ) ∧
      (∀ y ∈ Z ++ [d₀], y ≠ P ∧ y ≠ AQ.getLast hQ) ∧ (∀ y ∈ AP, y ≠ AQ.getLast hQ) ∧
      (∀ y ∈ AQ, y ≠ P) ∧
      ∀ y ∈ (AQ.map M.flip).reverse, y ≠ P ∧ y ≠ AQ.getLast hQ := by
    simp only [List.nodup_append, List.mem_append] at hnd
    obtain ⟨⟨⟨⟨⟨⟨-, -, dP⟩, -, dQ⟩, -, da⟩, -, db⟩, -, dr⟩, -, dZ⟩ := hnd
    refine ⟨fun y hy => ⟨dP y hy P hP', dQ y (Or.inl hy) _ hQ'⟩,
      fun y hy => ⟨(da P (Or.inl (Or.inr hP')) y hy).symm, (da _ (Or.inr hQ') y hy).symm⟩,
      fun y hy => ⟨(dr P (Or.inl (Or.inl (Or.inl (Or.inr hP')))) y hy).symm,
        (dr _ (Or.inl (Or.inl (Or.inr hQ'))) y hy).symm⟩, fun y hy => ?_,
      fun y hy => dQ y (Or.inr hy) _ hQ', fun y hy => (dQ P (Or.inr hP') y hy).symm,
      fun y hy => ⟨(db P (Or.inl (Or.inl (Or.inr hP'))) y hy).symm,
        (db _ (Or.inl (Or.inr hQ')) y hy).symm⟩⟩
    rcases List.mem_append.1 hy with hy | hy
    · exact ⟨(dZ P (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hP'))))) y hy).symm,
        (dZ _ (Or.inl (Or.inl (Or.inl (Or.inr hQ')))) y hy).symm⟩
    · rw [List.mem_singleton.1 hy]
      exact ⟨dP _ hd₀ P hP', dQ _ (Or.inl hd₀) _ hQ'⟩
  obtain ⟨hqd, had, hrd, hZd, hPd, hQd, hQbd⟩ := hPQ
  have hmemZ : ∀ x ∈ Z ++ [d₀], M.edge x ∈ Γ₁ := fun x hx => by
    refine hmem x ?_
    simp only [List.mem_append, List.mem_singleton] at hx ⊢
    rcases hx with hx | rfl <;> tauto
  have hLΓ := hchΓ _ (List.head_mem hL)
  have hL'Γ : M.edge L' ∈ Γ ∧ M.edge L' ∉ Γ₁ := by
    simpa only [L', M.edge_flip_eq] using hchΓ _ (List.getLast_mem hL)
  have hQΓ : M.edge Q' ∈ Γ₁ := by
    simpa only [Q', M.edge_flip_eq] using hmem _ (by simp only [List.mem_append]; tauto)
  have hPΓ : M.edge P ∈ Γ₁ := hmem _ (by simp only [List.mem_append]; tauto)
  -- only the corners change
  have hinh : ∀ {x y}, M.edge x ∈ Γ₁ → M.edge y ∈ Γ₁ → y ≠ P → x ≠ AQ.getLast hQ →
      IsNextIn M Γ₁ y (M.flip x) → IsNextIn M Γ y (M.flip x) := by
    intro x y hx hy hyP hxQ h
    refine (h.next_or (Γ := Γ)).resolve_right ?_
    rintro ⟨e, he, heΓ, he₁, hev, hez⟩
    rcases hnew e heΓ he₁ ⟨y, hev.symm, hy⟩ with rfl | rfl
    · exact hyP (he.left_unique hjP (hsub₁ hy) (hsub₁ hPΓ))
    · exact hxQ (M.flip.injective
        (hez.unique (hjL.mono hsub₁) (by rwa [M.edge_flip_eq]) hQΓ))
  have hkeep : ∀ {A : List D}, (∀ x ∈ A, M.edge x ∈ Γ₁ ∧ x ≠ AQ.getLast hQ) →
      (∀ x ∈ A, x ≠ P) → A.IsChain (fun x y => IsNextIn M Γ₁ y (M.flip x)) →
      A.IsChain fun x y => IsNextIn M Γ₂ y (M.flip x) := fun hA hA' h =>
    h.imp_of_mem_imp fun x y hx hy e =>
      (hinh (hA x hx).1 (hA y hy).1 (hA' y hy) (hA x hx).2 e).mono hsub₂
  -- the parts of the old rim
  simp only [List.append_assoc] at hchain
  obtain ⟨hq₁, hchain, jqP⟩ := (isChain_append_iff_of_ne hq (by simp [hP])).1 hchain
  obtain ⟨hP₁, hchain, jPQ⟩ := (isChain_append_iff_of_ne hP (by simp [hQ])).1 hchain
  obtain ⟨-, hchain, jQa⟩ := (isChain_append_iff_of_ne hQ (by simp [ha])).1 hchain
  obtain ⟨ha₁, hchain, jaQ⟩ := (isChain_append_iff_of_ne ha (by simp [hQ])).1 hchain
  obtain ⟨-, hchain, jQr⟩ := (isChain_append_iff_of_ne hQb (by simp [hr])).1 hchain
  obtain ⟨hr₁, hZ₁, jrZ⟩ := (isChain_append_iff_of_ne hr hZ').1 hchain
  simp only [List.head_append_of_ne_nil hP, List.head_append_of_ne_nil hQ,
    List.head_append_of_ne_nil ha, List.head_append_of_ne_nil hQb,
    List.head_append_of_ne_nil hr] at jqP jPQ jQa jaQ jQr
  have eQ : (AQ.map M.flip).reverse.head hQb = Q' ∧
      (AQ.map M.flip).reverse.getLast hQb = M.flip (AQ.head hQ) := by
    simp [Q', List.head_reverse, List.getLast_map, List.getLast_reverse]
  have eL : (ch.map M.flip).reverse.head hLb = L' ∧
      (ch.map M.flip).reverse.getLast hLb = M.flip L := by
    simp [L, L', List.head_reverse, List.getLast_map, List.getLast_reverse]
  rw [eQ.1] at jaQ
  rw [eQ.2, M.flip_flip] at jQr
  -- the junctions
  have hjq : IsNextIn M Γ L (M.flip (qf.getLast hq)) := by
    have hz : M.edge (M.flip (qf.getLast hq)) ∈ Γ₁ := by
      rw [M.edge_flip_eq]
      exact hmem _ (by simp [List.getLast_mem hq])
    have hvL : OnSpine M Γ₁ (M.vert L) := ⟨P, hjP.vert_eq.symm, hPΓ⟩
    rcases jqP.next_or (Γ := Γ) with h | ⟨e, he, heΓ, -, -, hez⟩
    · have e : L = _ := hjP.unique h hLΓ.1 (hsub₁ hz)
      exact absurd (by rwa [e] : M.edge L ∈ Γ₁) hLΓ.2
    · obtain rfl := hjP.unique he hLΓ.1 heΓ
      refine (hez.next_or (Γ := Γ)).resolve_right ?_
      rintro ⟨e, he', heΓ', he₁', hev, -⟩
      rcases hnew e heΓ' he₁' (hev ▸ hvL) with rfl | rfl
      · have e : P = L := hjP.left_unique he' (hsub₁ hPΓ) hLΓ.1
        exact hLΓ.2 (show M.edge L ∈ Γ₁ by rwa [← e])
      · exact hends hev.symm
  have hja : IsNextIn M Γ (af.head ha) L' := by
    have hy : M.edge (af.head ha) ∈ Γ₁ := hmem _ (by simp [List.head_mem ha])
    rcases jQa.next_or (Γ := Γ) with h | ⟨e, he, heΓ, he₁, hev, -⟩
    · exact absurd (h.left_unique hjL (hsub₁ hy) hL'Γ.1 ▸ hy) hL'Γ.2
    · rcases hnew e heΓ he₁ ⟨_, hev.symm, hy⟩ with rfl | rfl
      · exact absurd (hev.trans (jQa.vert_eq.symm.trans hjL.vert_eq)) hends
      · exact he
  have hQoff : M.edge (AQ.head hQ) ∉ Γ₂ ∧ M.edge Q' ∉ Γ₂ := by
    refine ⟨hoff _ (List.head_mem hQ), ?_⟩
    simpa only [Q', M.edge_flip_eq] using hoff _ hQ'
  have hjb : IsNextIn M Γ₂ L' (M.flip (af.getLast ha)) := by
    refine hjL.trans hsub₂ hQoff.2 (hinh ?_ hQΓ ?_ (had _ (List.getLast_mem ha)).2 jaQ)
    · exact hmem _ (by simp [List.getLast_mem ha])
    · exact (hQbd _ (eQ.1 ▸ List.head_mem hQb)).1
  have hjPr : IsNextIn M Γ₂ (rf.head hr) (M.flip (AP.getLast hP)) := by
    refine IsNextIn.trans hsub₂ (z := AQ.head hQ) ?_ hQoff.1 ?_
    · have := hinh (x := M.flip (AQ.head hQ)) (y := rf.head hr)
        (hmem _ (hmemQ _ (eQ.2 ▸ List.getLast_mem hQb)))
        (hmem _ (by simp [List.head_mem hr])) (hrd _ (List.head_mem hr)).1
        (hQbd _ (eQ.2 ▸ List.getLast_mem hQb)).2 (by rwa [M.flip_flip])
      rwa [M.flip_flip] at this
    · exact hinh (hmem _ (by simp [List.getLast_mem hP])) (hmem _ (by simp [List.head_mem hQ]))
        (hQd _ (List.head_mem hQ)) (hPd _ (List.getLast_mem hP)) jPQ
  have hjrZ : IsNextIn M Γ₂ ((Z ++ [d₀]).head hZ') (M.flip (rf.getLast hr)) :=
    (hinh (hmem _ (by simp [List.getLast_mem hr])) (hmemZ _ (List.head_mem hZ'))
      (hZd _ (List.head_mem hZ')).1 (hrd _ (List.getLast_mem hr)).2 jrZ).mono hsub₂
  -- the parts of the new rim
  have hPc : AP.IsChain fun x y => IsNextIn M Γ₂ y (M.flip x) := by
    rcases AP with _ | ⟨p, _ | ⟨p', as⟩⟩
    · exact absurd rfl hP
    · exact List.isChain_singleton _
    · obtain ⟨h₁, h₂⟩ := List.isChain_cons_cons.1 hP₁
      have hn : p ∉ p' :: as := by
        simp only [List.nodup_append, List.nodup_cons] at hnd
        grind
      have hmem' : ∀ x ∈ p :: p' :: as, M.edge x ∈ Γ₁ := fun x hx =>
        hmem x (by simp only [List.mem_append]; tauto)
      exact List.isChain_cons_cons.2 ⟨(hinh (hmem' _ (by simp)) (hmem' _ (by simp))
          (fun e => hn (by rw [show p = P from rfl, ← e]; simp)) (hPd _ (by simp)) h₁).mono hsub₂,
        hkeep (fun x hx => ⟨hmem' x (List.mem_cons_of_mem _ hx), hPd x (List.mem_cons_of_mem _ hx)⟩)
          (fun x hx e => hn (by rwa [show p = P from rfl, ← e])) h₂⟩
  simp only [List.append_assoc]
  refine (isChain_append_iff_of_ne hq (by simp [hL])).2 ⟨?_, ?_, ?_⟩
  · exact hkeep (fun x hx => ⟨hmem x (by simp [hx]), (hqd x hx).2⟩) (fun x hx => (hqd x hx).1) hq₁
  swap
  · rw [List.head_append_of_ne_nil hL]
    exact hjq.mono hsub₂
  refine (isChain_append_iff_of_ne hL (by simp [ha])).2 ⟨?_, ?_, ?_⟩
  · exact hint.imp fun x y e => e.1.mono hsub₂
  swap
  · rw [List.head_append_of_ne_nil ha]
    exact hja.mono hsub₂
  refine (isChain_append_iff_of_ne ha (by simp [hL])).2 ⟨?_, ?_, ?_⟩
  · exact hkeep (fun x hx => ⟨hmem x (by simp [hx]), (had x hx).2⟩) (fun x hx => (had x hx).1) ha₁
  swap
  · rwa [List.head_append_of_ne_nil hLb, eL.1]
  refine (isChain_append_iff_of_ne hLb (by simp [hP])).2 ⟨?_, ?_, ?_⟩
  · rw [List.isChain_reverse, List.isChain_map]
    refine hint.imp fun x y e => ?_
    rw [M.flip_flip]
    exact e.2.mono hsub₂
  swap
  · rw [List.head_append_of_ne_nil hP, eL.2, M.flip_flip]
    exact hjP.mono hsub₂
  refine (isChain_append_iff_of_ne hP (by simp [hr])).2 ⟨hPc, ?_, ?_⟩
  swap
  · rwa [List.head_append_of_ne_nil hr]
  refine (isChain_append_iff_of_ne hr hZ').2 ⟨?_, ?_, hjrZ⟩
  · exact hkeep (fun x hx => ⟨hmem x (by simp [hx]), (hrd x hx).2⟩) (fun x hx => (hrd x hx).1) hr₁
  · exact hkeep (fun x hx => ⟨hmemZ x hx, (hZd x hx).2⟩) (fun x hx => (hZd x hx).1) hZ₁

end ShortProofs.TuraevViroExtended

end
