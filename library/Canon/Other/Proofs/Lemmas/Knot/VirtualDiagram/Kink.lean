import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Exchange
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.FaceFlows
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Passes

/-!
# Kinks

The short edge of a kink bounds a face by itself. So flat labels give it label one, and with
label one nothing changes when the crossing is erased: neither flatness, nor fitting, nor the
complexity.
-/

noncomputable section

open Function

namespace Canon.PairedPoints

section Reduce

variable {Q : Type*} {D : PairedPoints Q} {T : Equiv.Perm Q} {p : Q → Prop} [DecidablePred p]
  {hp : ∀ q, p (D.mate q) ↔ p q} {M : Set Q}

open Classical in
/-- A flow changed on the edges that leave the points in `M` so as to run straight into them. -/
def unkink (T : Equiv.Perm Q) (M : Set Q) : (Q →₀ ℚ) →ₗ[ℚ] (Q →₀ ℚ) where
  toFun z := z - (z - Finsupp.mapDomain T z).filter (· ∈ M)
  map_add' a b := by
    ext q
    simp [Finsupp.filter_apply, Finsupp.mapDomain_equiv_apply]
    split_ifs <;> ring
  map_smul' r a := by
    ext q
    simp [Finsupp.filter_apply, Finsupp.mapDomain_equiv_apply]
    split_ifs <;> ring

omit [DecidablePred p] in
open Classical in
/-- The values of a flow without kinks. -/
lemma unkink_apply (z : Q →₀ ℚ) (q : Q) :
    unkink T M z q = if q ∈ M then z (T.symm q) else z q := by
  by_cases hq : q ∈ M <;> simp [unkink, Finsupp.mapDomain_equiv_apply, hq]

/-- Removing kinks at the points in `M` changes cycles by flows round monogons only, which meet
no cycle. -/
lemma unkink_spec (hmate : ∀ m ∈ M, D.mate m = T m ∧ T m ≠ m ∧ T m ∉ M)
    (hM : ∀ q, ¬ p q ↔ q ∈ M ∨ D.mate q ∈ M) {z : Q →₀ ℚ} (hz : z ∈ D.cycles T) :
    unkink T M z ∈ (D.keep p hp).cycles T ∧
      ∀ y ∈ D.cycles T, D.inter T (unkink T M z) y = D.inter T z y := by
  classical
  let n : Q →₀ ℚ := (z - Finsupp.mapDomain T z).filter (· ∈ M)
  have hn : ∀ q, n q = if q ∈ M then z q - z (T.symm q) else 0 := fun q => by
    by_cases hq : q ∈ M <;> simp [n, Finsupp.mapDomain_equiv_apply, hq]
  let N : Submodule ℚ (Q →₀ ℚ) := D.cycles T ⊓ ⨅ y : D.cycles T, LinearMap.ker ((D.inter T).flip y)
  have hunit : ∀ m ∈ M, Finsupp.single m (1 : ℚ) ∈ N := by
    intro m hm
    obtain ⟨e, hne, -⟩ := hmate m hm
    obtain ⟨s, hs, hc⟩ : ∃ s, D.face T s = s ∧
        (edgeChain T s = Finsupp.single m 1 ∨ edgeChain T s = -Finsupp.single m 1) := by
      have hmm : D.mate m ≠ m := by rwa [e]
      by_cases hf : D.flips m = true
      · refine ⟨(T m, false), ?_, Or.inr (by simp [edgeChain])⟩
        rw [face_apply, edgeEnd_false, Equiv.symm_apply_apply, turn, if_neg hmm, e, hf]
        rfl
      · refine ⟨(m, true), ?_, Or.inl (by simp [edgeChain])⟩
        have hf' : D.flips (T m) = true := by
          rw [← e, D.flips_mate hmm]; simpa using hf
        rw [face_apply, edgeEnd_true, turn]
        have : D.mate (T m) ≠ T m := by rw [← e, D.mate_mate]; exact hmm.symm
        rw [if_neg this, hf', ← e, D.mate_mate]
        rfl
    obtain ⟨h₁, h₂⟩ := D.faceFlow_mem T (v := Finsupp.single s 1) fun r => by
      have : s = D.face T r ↔ s = r := by
        conv_lhs => rw [← hs]
        exact (D.face T).apply_eq_iff_eq
      simp only [Finsupp.single_apply, this]
    have h₃ : edgeChain T s ∈ N :=
      ⟨by simpa using h₁, (Submodule.mem_iInf _).2 fun y =>
        LinearMap.mem_ker.2 (by simpa using h₂ y y.2)⟩
    rcases hc with hc | hc <;> rw [hc] at h₃
    · exact h₃
    · exact neg_mem_iff.1 h₃
  have hnN : n ∈ N := by
    rw [← n.sum_single, Finsupp.sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    rw [← Finsupp.smul_single_one]
    refine N.smul_mem _ (hunit m ?_)
    rw [Finsupp.mem_support_iff, hn] at hm
    by_contra hc
    exact hm (if_neg hc)
  rw [show unkink T M z = z - n from rfl]
  refine ⟨(mem_cycles_keep _ _).2 ⟨(D.cycles T).sub_mem hz hnN.1, fun q hq => ?_⟩,
    fun y hy => ?_⟩
  · rw [deficit_apply, Finsupp.sub_apply, Finsupp.sub_apply, hn, hn]
    rcases (hM q).1 hq with hq | hq
    · have hprev : T.symm q ∉ M := fun h' => by
        obtain ⟨-, -, hnot⟩ := hmate _ h'
        rw [Equiv.apply_symm_apply] at hnot
        exact hnot hq
      rw [if_pos hq, if_neg hprev]
      ring
    · obtain ⟨e, -, hnot⟩ := hmate _ hq
      rw [D.mate_mate] at e
      have hqM : q ∉ M := e ▸ hnot
      have hs : T.symm q = D.mate q := (Equiv.symm_apply_eq T).2 e
      rw [if_neg hqM, hs, if_pos hq]
      have := (D.mem_cycles T).1 hz q
      rw [netFlow_apply, hs] at this
      linarith
  · have h₀ := LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hnN.2 ⟨y, hy⟩)
    simp only [LinearMap.flip_apply] at h₀
    rw [map_sub, LinearMap.sub_apply, h₀, sub_zero]

/-- Cycles without the kinks keep their intersection numbers. -/
lemma inter_keep_of_kinks (hmate : ∀ m ∈ M, D.mate m = T m ∧ T m ≠ m ∧ T m ∉ M)
    (hM : ∀ q, ¬ p q ↔ q ∈ M ∨ D.mate q ∈ M) {a b : Q →₀ ℚ}
    (ha : a ∈ (D.keep p hp).cycles T) (hb : b ∈ (D.keep p hp).cycles T) :
    D.inter T a b = (D.keep p hp).inter T a b := by
  refine inter_keep_of_adjacent_mates (fun q hq => ?_) ha hb
  rcases (hM q).1 hq with hq | hq
  · exact Or.inl (hmate q hq).1.symm
  · have := (hmate _ hq).1
    rw [D.mate_mate] at this
    exact Or.inr this.symm

end Reduce

namespace KinkData

variable {P : Type*} [DecidableEq P] {G G' : PairedPoints P} {τ : Equiv.Perm P} {t : P}
  (h : G.KinkData G' τ t)

include h

/-- The crossing of a kink is a crossing. -/
lemma mate_ne : G.mate t ≠ t := h.mate_eq ▸ h.next_ne

/-- The two visits of a kink. -/
lemma mem_visits {q : P} : q ∈ ({t, τ t} : Finset P) ↔ q = t ∨ G.mate q = t := by
  simp only [Finset.mem_insert, Finset.mem_singleton, ← h.mate_eq]
  refine or_congr Iff.rfl ⟨fun e => by rw [e, G.mate_mate], fun e => by rw [← e, G.mate_mate]⟩

/-- A kink move erases the crossing. -/
lemma eq_keep : G' = G.keep (fun q => q ∉ ({t, τ t} : Finset P))
    (fun q => not_congr (h.erases.mate_mem q)) := by
  ext q : 2
  · rw [h.erases.mate_eq, keep_mate]
    by_cases hq : q ∈ ({t, τ t} : Finset P)
    · rw [if_pos hq, if_neg (not_not.2 hq)]
    · rw [if_neg hq, if_pos hq]
  · rw [h.erases.over_eq]; rfl
  · rw [h.erases.positive_eq]; rfl

/-- Turning after the move passes straight at the kink and is unchanged elsewhere. -/
lemma turn_eq (s : P × Bool) :
    G'.turn s = if s.1 = t ∨ G.mate s.1 = t then (s.1, !s.2) else G.turn s := by
  rw [h.eq_keep, keep_turn]
  by_cases hs : s.1 = t ∨ G.mate s.1 = t
  · rw [if_pos hs, if_neg (not_not.2 (h.mem_visits.2 hs))]
  · rw [if_neg hs, if_pos (mt h.mem_visits.1 hs)]

/-- Turning at the kink. -/
lemma turn_kink (o : Bool) : G.turn (t, o) = (τ t, xor o (G.flips t)) ∧
    G.turn (τ t, o) = (t, xor o (!G.flips t)) := by
  have hn : G.mate (τ t) ≠ τ t := by rw [← h.mate_eq, G.mate_mate]; exact h.mate_ne.symm
  constructor
  · rw [turn, if_neg h.mate_ne, h.mate_eq]
  · rw [turn, if_neg hn, ← h.mate_eq, G.flips_mate h.mate_ne, G.mate_mate]

section Labels

variable {Γ : Type*} [Group Γ] {ℓ : P → Γ}

/-- Flat labels are one on the short edge of a kink. -/
lemma label_eq_one (hf : G.IsFlat τ ℓ) : ℓ t = 1 := by
  obtain ⟨H, hH⟩ := hf
  cases hfl : G.flips t
  · have := hH (t, true)
    rw [face_apply, edgeEnd_true, (h.turn_kink false).2, hfl] at this
    simpa [endLabel] using this
  · have := hH (τ t, false)
    rw [face_apply, edgeEnd_false, Equiv.symm_apply_apply, (h.turn_kink true).1, hfl] at this
    simpa [endLabel] using this

/-- A gauge makes the label of an erased kink one. -/
lemma exists_gauge (ℓ : P → Γ) :
    ∃ g : P → Γ, (∀ p, g (G'.mate p) = g p) ∧ gaugeLabel τ ℓ g t = 1 := by
  have hn : G'.mate (τ t) = τ t := by
    rw [h.erases.mate_eq, if_pos (by simp)]
  refine ⟨update 1 (τ t) (ℓ t)⁻¹, fun p => ?_, ?_⟩
  · by_cases hp : p = τ t
    · rw [hp, hn]
    · have : G'.mate p ≠ τ t := fun e => hp (by rw [← G'.mate_mate p, e, hn])
      simp [hp, this]
  · simp [gaugeLabel, h.next_ne.symm]

/-- With label one on its short edge, a kink keeps flatness. -/
lemma isFlat_iff (hone : ℓ t = 1) : G'.IsFlat τ ℓ ↔ G.IsFlat τ ℓ := by
  classical
  have hne := h.next_ne
  have hfin : ∀ e, edgeEnd τ e ∈ ({(t, true), (τ t, false)} : Set (P × Bool)) ↔
      e ∈ ({(t, true), (τ t, false)} : Set (P × Bool)) := fun e => by
    rw [show (τ t, false) = edgeEnd τ (t, true) from rfl]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, (edgeEnd τ).apply_eq_iff_eq]
    rw [← (edgeEnd τ).apply_eq_iff_eq (x := edgeEnd τ e), edgeEnd_edgeEnd]
    exact or_comm
  have hlab : ∀ e ∈ ({(t, true), (τ t, false)} : Set (P × Bool)), endLabel τ ℓ e = 1 := by
    rintro _ (rfl | rfl) <;> simp [endLabel, hone]
  have t₁ := fun o => (h.turn_kink o).1
  have t₂ := fun o => (h.turn_kink o).2
  have u₁ : ∀ o, G'.turn (t, o) = (t, !o) := fun o => by simp [h.turn_eq]
  have u₂ : ∀ o, G'.turn (τ t, o) = (τ t, !o) := fun o => by
    rw [h.turn_eq, if_pos (Or.inr (by rw [← h.mate_eq, G.mate_mate]))]
  have hoff : ∀ {e : P × Bool}, e.1 ≠ t → e.1 ≠ τ t →
      G'.turn e = G.turn e ∧ (G.turn e).1 ≠ t ∧ (G.turn e).1 ≠ τ t := fun {e} h₁ h₂ => by
    have hm : G.mate e.1 ≠ t := fun he => h₂ (by rw [← G.mate_mate e.1, he, h.mate_eq])
    refine ⟨by rw [h.turn_eq, if_neg (not_or.2 ⟨h₁, hm⟩)], ?_⟩
    rw [turn_fst]
    exact ⟨hm, fun he => h₁ (by rw [← G.mate_mate e.1, he, ← h.mate_eq, G.mate_mate])⟩
  constructor
  · rintro ⟨H, hH⟩
    have r₁ : H (t, true) = H (τ t, true) := by
      have := hH (t, true)
      rw [face_apply, edgeEnd_true, u₂, hlab _ (Or.inl rfl), one_mul] at this
      exact this.symm
    have r₂ : H (τ t, false) = H (t, false) := by
      have := hH (τ t, false)
      rw [face_apply, edgeEnd_false, Equiv.symm_apply_apply, u₁, hlab _ (Or.inr rfl), one_mul] at this
      exact this.symm
    let k : P × Bool → Γ := if G.flips t then update H (t, true) (H (t, false))
      else update H (τ t, false) (H (τ t, true))
    refine isFlat_of_inner hH k _ hfin (fun e he => ?_) fun e he => ⟨hlab e he, ?_⟩
    · obtain ⟨q, o⟩ := e
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, not_or, not_and] at he
      by_cases hq : q = t
      · subst hq
        obtain rfl : o = false := by simpa using he.1 rfl
        rw [t₁, u₁]
        cases hfl : G.flips q <;> simp [k, hfl, Prod.ext_iff, hne, hne.symm, r₁]
      by_cases hq' : q = τ t
      · subst hq'
        obtain rfl : o = true := by simpa using he.2 rfl
        rw [t₂, u₂]
        cases hfl : G.flips t <;> simp [k, hfl, Prod.ext_iff, hne, hne.symm, r₂]
      obtain ⟨e₁, e₂, e₃⟩ := hoff (e := (q, o)) hq hq'
      rw [e₁]
      cases hfl : G.flips t <;>
        simp [k, hfl, hq, hq', e₂, e₃, Prod.ext_iff]
    · rcases he with rfl | rfl
      · rw [face_apply, edgeEnd_true, t₂]
        cases hfl : G.flips t <;> simp [k, hfl, hne.symm]
      · rw [face_apply, edgeEnd_false, Equiv.symm_apply_apply, t₁]
        cases hfl : G.flips t <;> simp [k, hfl, hne]
  · rintro ⟨H, hH⟩
    have r₁ := hH (t, true)
    have r₂ := hH (τ t, false)
    rw [face_apply, edgeEnd_true, t₂, hlab _ (Or.inl rfl), one_mul] at r₁
    rw [face_apply, edgeEnd_false, Equiv.symm_apply_apply, t₁, hlab _ (Or.inr rfl), one_mul] at r₂
    refine isFlat_of_inner hH (update (update H (t, true) (H (τ t, true))) (τ t, false) (H (t, false)))
      _ hfin (fun e he => ?_) fun e he => ⟨hlab e he, ?_⟩
    · obtain ⟨q, o⟩ := e
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, not_or, not_and] at he
      by_cases hq : q = t
      · subst hq
        obtain rfl : o = false := by simpa using he.1 rfl
        rw [t₁, u₁]
        cases hfl : G.flips q <;> simp [hfl] at r₁ r₂ ⊢ <;> simp [hne.symm, r₁, r₂]
      by_cases hq' : q = τ t
      · subst hq'
        obtain rfl : o = true := by simpa using he.2 rfl
        rw [t₂, u₂]
        cases hfl : G.flips t <;> simp [hfl] at r₁ r₂ ⊢ <;> simp [hne, r₁, r₂]
      obtain ⟨e₁, e₂, e₃⟩ := hoff (e := (q, o)) hq hq'
      rw [e₁]
      simp [hq, hq', e₂, e₃, Prod.ext_iff]
    · rcases he with rfl | rfl
      · rw [face_apply, edgeEnd_true, u₂]
        simp [hne, hne.symm]
      · rw [face_apply, edgeEnd_false, Equiv.symm_apply_apply, u₁]
        simp [hne.symm]

variable {Ω A : Type*} [MulAction Γ Ω] [AddCommGroup A] [Module ℚ A]

/-- With label one on its short edge, a kink keeps fitting. -/
lemma fits_iff (hone : ℓ t = 1) {Φ : Γ → Ω → A} (hΦ : IsActionCocycle Φ)
    {B : A →ₗ[ℚ] A →ₗ[ℚ] ℚ} : G'.Fits τ ℓ Φ B ↔ G.Fits τ ℓ Φ B := by
  classical
  have hk := h.eq_keep
  set T := coverNext τ ℓ Ω
  have hmate : ∀ x ∈ ({x | x.1 = t} : Set (P × Ω)),
      (G.cover Ω).mate x = T x ∧ T x ≠ x ∧ T x ∉ ({x | x.1 = t} : Set (P × Ω)) := by
    rintro ⟨q, ω⟩ (rfl : q = t)
    simp [T, hone, h.mate_eq, h.next_ne]
  have hM : ∀ x : P × Ω, ¬ x.1 ∉ ({t, τ t} : Finset P) ↔
      x ∈ ({x | x.1 = t} : Set (P × Ω)) ∨ (G.cover Ω).mate x ∈ ({x | x.1 = t} : Set (P × Ω)) :=
    fun x => not_not.trans h.mem_visits
  rw [hk]
  simp only [Fits, cover_keep]
  constructor <;> intro hf a ha b hb
  · obtain ⟨ha', ia⟩ := unkink_spec (hp := fun x : P × Ω => not_congr (h.erases.mate_mem x.1))
      hmate hM ha
    obtain ⟨hb', ib⟩ := unkink_spec (hp := fun x : P × Ω => not_congr (h.erases.mate_mem x.1))
      hmate hM hb
    have hval : ∀ c : P × Ω →₀ ℚ,
        coverValue ℓ Φ (unkink T {x | x.1 = t} c) = coverValue ℓ Φ c := fun c => by
      rw [← sub_eq_zero, ← map_sub, coverValue, Finsupp.linearCombination_apply]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finsupp.mem_support_iff, Finsupp.sub_apply, unkink_apply, sub_ne_zero] at hx
      have hx' : x.1 = t := by
        by_contra hc'
        exact hx (if_neg hc')
      simp [hx', hone, hΦ.one]
    rw [← ia b hb, inter_swap, ← ib _ ((mem_cycles_keep _ _).1 ha').1, ← inter_swap,
      inter_keep_of_kinks hmate hM ha' hb', hf _ ha' _ hb', hval, hval]
  · rw [← inter_keep_of_kinks hmate hM ha hb]
    exact hf a ((mem_cycles_keep _ _).1 ha).1 b ((mem_cycles_keep _ _).1 hb).1

end Labels

/-- A kink keeps the pieces. -/
lemma pieceSetoid_eq : G'.pieceSetoid τ = G.pieceSetoid τ := by
  refine le_antisymm (pieceSetoid_le _ τ (fun q => Relation.EqvGen.rel _ _ (Or.inl rfl)) fun q => ?_)
    (pieceSetoid_le _ τ (fun q => Relation.EqvGen.rel _ _ (Or.inl rfl)) fun q => ?_)
  · rw [h.erases.mate_eq]
    split
    · exact (G.pieceSetoid τ).refl q
    · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
  · by_cases hq : q ∈ ({t, τ t} : Finset P)
    · have htn : G'.pieceSetoid τ t (τ t) := Relation.EqvGen.rel _ _ (Or.inl rfl)
      rcases h.mem_visits.1 hq with rfl | e
      · rwa [h.mate_eq]
      · obtain rfl : q = τ t := by rw [← h.mate_eq, ← e, G.mate_mate]
        rw [e]
        exact (G'.pieceSetoid τ).symm htn
    · exact Relation.EqvGen.rel _ _ (Or.inr (by rw [h.erases.mate_eq, if_neg hq]))

/-- A kink keeps the complexity. -/
lemma complexity_eq [Finite P] : G'.complexity τ = G.complexity τ := by
  classical
  have hmate : ∀ m ∈ ({t} : Set P), G.mate m = τ m ∧ τ m ≠ m ∧ τ m ∉ ({t} : Set P) := by
    rintro _ rfl
    exact ⟨h.mate_eq, h.next_ne, h.next_ne⟩
  have hM : ∀ q, ¬ q ∉ ({t, τ t} : Finset P) ↔ q ∈ ({t} : Set P) ∨ G.mate q ∈ ({t} : Set P) :=
    fun q => not_not.trans h.mem_visits
  rw [complexity, complexity, numPieces, numPieces, h.pieceSetoid_eq, h.eq_keep]
  congr 2
  refine le_antisymm (formRank_le_of_inter_eq (G.cycles_keep_le τ _ _)
    fun a ha b hb => inter_keep_of_kinks hmate hM ha hb) ?_
  let K := G.keep (fun q => q ∉ ({t, τ t} : Finset P)) fun q => not_congr (h.erases.mate_mem q)
  have hφ : ∀ a : G.cycles τ, unkink τ {t} a.1 ∈ K.cycles τ ∧
      ∀ y ∈ G.cycles τ, G.inter τ (unkink τ {t} a.1) y = G.inter τ a y := fun a =>
    unkink_spec hmate hM a.2
  refine finrank_range_le_of_factor (K.inter τ) _ _ ((unkink τ {t}).comp (G.cycles τ).subtype)
    (K.cycles τ).subtype (fun a b => ?_) (fun _ _ => rfl) ?_
  · show G.inter τ a b = K.inter τ (unkink τ {t} a.1) (unkink τ {t} b.1)
    rw [← inter_keep_of_kinks hmate hM (hφ a).1 (hφ b).1,
      (hφ a).2 _ (G.cycles_keep_le τ _ _ (hφ b).1), G.inter_swap τ (unkink τ {t} b.1) a.1,
      (hφ b).2 _ a.2, ← inter_swap]
  · rintro _ ⟨a, rfl⟩
    exact ⟨⟨_, (hφ a).1⟩, rfl⟩

end KinkData

end Canon.PairedPoints
