/-
The faces that survive: one edge between two vertices, and the whole graph in one block.
-/
import Canon.Lemmas.Manifold3.KKT.Stokes.SlotShape
import Canon.Lemmas.Manifold3.KKT.Stokes.IHX

/-!
# The surviving faces

For a connected graph without loops the integral of a face vanishes unless the face is a pair of
vertices joined by exactly one edge or the one finite block of all vertices.  An exchange at the
ends of the single edge reverses the face of the pair.

## Main definitions

* `Manifold3.KKT.BlockMap.IsPairFace`: the one block is a pair of vertices.
* `Manifold3.KKT.BlockMap.IsFullFace`: all vertices form one finite block.

## Main results

* `Manifold3.KKT.BlockMap.faceDensity_exchange`
* `Manifold3.KKT.BlockMap.integral_faceDensity_eq_zero`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter Jacobi Jacobi.PointClusters Jacobi.Diagram

noncomputable section

namespace Manifold3.KKT

namespace BlockMap

variable {m : ℕ} {ι : Type*} [DecidableEq ι] {cl : Option (Fin m) → ι} (f : BlockMap cl)

/-- The only block with more than one member consists of the vertices `v` and `w`, `v` first. -/
def IsPairFace (v w : Fin m) : Prop :=
  v ≠ w ∧ f.first (some w) = some v ∧ ∀ a, f.first a ≠ a → a = some w

/-- All vertices form one block, the point at infinity outside. -/
def IsFullFace : Prop :=
  ∃ v, ∀ u, f.first (some u) = some v

omit [DecidableEq ι] in
theorem IsPairFace.first_eq {v w : Fin m} (h : f.IsPairFace v w) (u : Fin m) :
    f.first (some u) = if u = w then some v else some u := by
  split_ifs with e
  · rw [e]; exact h.2.1
  · by_contra hne
    exact e (Option.some_inj.1 (h.2.2 _ hne))

variable {γ : Fin m → Fin m → ℝ × (Fin m → R3) →
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
  {I : Set ℝ} {U : Set (Fin m → R3)} {t : ℝ}

/-- The flux changes sign under a renaming by one transposition that keeps every form. -/
theorem faceDensity_swap {p p' : Fin m × Fin 3 → Fin m × Fin 3} {T T' : Finset (Fin m × Fin 3)}
    (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T) (hp' : Function.Involutive p')
    (hT' : ∀ h, h ∈ T' ↔ p' h ∉ T') (hloop' : ∀ h, (p' h).1 ≠ h.1)
    (hγ : f.HasFaceShape γ I U) (ht : t ∈ I) {W : (Fin m → R3) → ℝ} {q : Fin m → R3}
    (hq : q ∈ f.genericSet U) {a b : Fin m × Fin 3} (hab : a ≠ b)
    (hσ : ∀ h, p' (Equiv.swap a b h) = Equiv.swap a b (p h))
    (hsame : ∀ h ∈ T, ∀ x y,
      γ (Equiv.swap a b h).1 (Equiv.swap a b (p h)).1 (t, q) x y = γ h.1 (p h).1 (t, q) x y) :
    f.faceDensity hp' hT' W (pairForms p' γ) t q =
      -f.faceDensity hp hT W (pairForms p γ) t q := by
  have hsym : ∀ h x y, formsAt (pairForms p' γ) (t, q) (p' h) x y =
      formsAt (pairForms p' γ) (t, q) h y x := fun h x y => by
    simp only [formsAt_apply, pairForms, hp' h]
    exact hγ.symm t ht q hq h.1 (p' h).1 (hloop' h).symm x y
  simp only [faceDensity, fluxDensity]
  rw [fluxForm_perm hp hT hp' hT' (Equiv.swap a b) hσ _ hsym, Equiv.Perm.sign_swap hab,
    fluxForm_congr hp hT (B' := formsAt (pairForms p γ) (t, q)) _ fun h hh => ?_]
  · simp
  · refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    simp only [formsAt_apply, pairForms, hσ h]
    exact hsame h hh x y

/-- **An exchange at the ends of a single edge reverses the face of the pair.** -/
theorem faceDensity_exchange {D : Diagram (Fin m) Empty} {v w : Fin m} (hf : f.IsPairFace v w)
    (hD : D.IsLoopFree) (hone : IsSingleEdge D v w) {x y : Fin 3}
    (hx : (D.slotPair (v, x)).1 ≠ w) (hy : (D.slotPair (w, y)).1 ≠ v)
    {T T' : Finset (Fin m × Fin 3)} (hp : Function.Involutive D.slotPair)
    (hT : ∀ h, h ∈ T ↔ D.slotPair h ∉ T)
    (hp' : Function.Involutive (exchange D (v, x) (w, y)).slotPair)
    (hT' : ∀ h, h ∈ T' ↔ (exchange D (v, x) (w, y)).slotPair h ∉ T')
    (hγ : f.HasFaceShape γ I U) (ht : t ∈ I) {W : (Fin m → R3) → ℝ} (hWU : tsupport W ⊆ U) :
    f.faceDensity hp' hT' W (pairForms (exchange D (v, x) (w, y)).slotPair γ) t =ᵐ[volume]
      fun q => -f.faceDensity hp hT W (pairForms D.slotPair γ) t q := by
  have hvw := hf.1
  have hfree := (Vacuum.isLoopFree_iff D).1 hD
  have hfree' := (Vacuum.isLoopFree_iff _).1 (exchange_mem hvw hD hone hx hy).1
  filter_upwards [ae_cross_ne f, f.ae_block_ne] with q hc hb
  by_cases hW0 : W (f.scaleMap 0 q) = 0
  · simp [faceDensity, hW0]
  have hq : q ∈ f.genericSet U := ⟨hWU (subset_tsupport _ hW0), hb, hc⟩
  refine f.faceDensity_swap hp hT hp' hT' hfree' hγ ht hq
    (fun e => hvw (congrArg Prod.fst e)) (slotPair_exchange D _ _) fun h _ ξ η => ?_
  have hblock : ∀ k, f.first (some (Equiv.swap (v, x) (w, y) k).1) = f.first (some k.1) := by
    intro k
    rcases eq_or_ne k (v, x) with rfl | h1
    · rw [Equiv.swap_apply_left, hf.first_eq f w, hf.first_eq f v, if_pos rfl, if_neg hvw]
    rcases eq_or_ne k (w, y) with rfl | h2
    · rw [Equiv.swap_apply_right, hf.first_eq f w, hf.first_eq f v, if_pos rfl, if_neg hvw]
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hfin : ∀ u, f.first (some u) ≠ none := fun u => by
    rw [hf.first_eq f u]; split_ifs <;> simp
  by_cases hin : f.first (some h.1) = f.first (some (D.slotPair h).1)
  · -- only the single edge is inside
    have hfix : ∀ k, f.first (some k.1) = f.first (some (D.slotPair k).1) →
        k ≠ (v, x) ∧ k ≠ (w, y) := by
      intro k hk
      refine ⟨fun e => ?_, fun e => ?_⟩ <;> subst e <;>
        simp only [hf.first_eq f, if_true, if_neg hvw] at hk <;> split_ifs at hk with h1
      · exact hx h1
      · exact hfree _ (Option.some_inj.1 hk).symm
      · exact hfree (w, y) h1
      · exact hy (Option.some_inj.1 hk).symm
    have h1 := hfix h hin
    have h2 := hfix (D.slotPair h) (by rw [Vacuum.slotPair_slotPair]; exact hin.symm)
    rw [Equiv.swap_apply_of_ne_of_ne h1.1 h1.2, Equiv.swap_apply_of_ne_of_ne h2.1 h2.2]
  · exact hγ.cross t ht h.1 (D.slotPair h).1 _ _ hin (hfin _) (hfin _) (hblock h)
      (hblock (D.slotPair h)) (ContinuousLinearMap.id ℝ _) (fun _ => ⟨rfl, rfl⟩) q hq
      (by simpa using hq) ξ η

/-- The integrand vanishes almost everywhere if the flux vanishes at generic offsets. -/
theorem faceDensity_eq_zero_ae {p : Fin m × Fin 3 → Fin m × Fin 3} {T : Finset (Fin m × Fin 3)}
    (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T) {W : (Fin m → R3) → ℝ}
    (hWU : tsupport W ⊆ U)
    (h : ∀ q ∈ f.genericSet U, ∀ ℓ, fluxDensity hp hT (pairForms p γ) (t, q) ℓ = 0) :
    ∫ q, f.faceDensity hp hT W (pairForms p γ) t q = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_cross_ne f, f.ae_block_ne] with q hc hb
  by_cases hW0 : W (f.scaleMap 0 q) = 0
  · simp [faceDensity, hW0]
  · simp [faceDensity, h q ⟨hWU (subset_tsupport _ hW0), hb, hc⟩]

/-- **The other faces vanish.** -/
theorem integral_faceDensity_eq_zero {D : Diagram (Fin m) Empty} (hD : D.IsLoopFree)
    (hconn : D.Connected) {T : Finset (Fin m × Fin 3)} (hp : Function.Involutive D.slotPair)
    (hT : ∀ h, h ∈ T ↔ D.slotPair h ∉ T) (hγ : f.HasFaceShape γ I U) (ht : t ∈ I)
    {W : (Fin m → R3) → ℝ} (hWU : tsupport W ⊆ U) (hf : f.Nontrivial) (hfull : ¬f.IsFullFace)
    (hpair : ∀ v w, f.IsPairFace v w → ¬IsSingleEdge D v w)
    (hi : Integrable (f.faceDensity hp hT W (pairForms D.slotPair γ) t)) :
    ∫ q, f.faceDensity hp hT W (pairForms D.slotPair γ) t q = 0 := by
  classical
  have hloop := (Vacuum.isLoopFree_iff D).1 hD
  have h3 : ∀ i j : Fin 3, j ≠ i → ∃ k, k ≠ i ∧ k ≠ j ∧ ∀ l, l = i ∨ l = j ∨ l = k := by decide
  by_cases hnone : ∃ u, f.first (some u) = none
  · obtain ⟨u, hu⟩ := hnone
    exact f.faceDensity_eq_zero_ae hp hT hWU fun q hq ℓ =>
      f.fluxDensity_eq_zero_of_none hp hT hloop hγ ht hq hu ℓ
  push Not at hnone
  by_cases htwo : ∃ a b, f.first a ≠ a ∧ f.first b ≠ b ∧ f.first a ≠ f.first b
  · obtain ⟨a, b, ha, hb, hab⟩ := htwo
    exact f.faceDensity_eq_zero_ae hp hT hWU fun q hq ℓ =>
      f.fluxDensity_eq_zero_of_two_blocks hp hT hloop hγ ht hq ha hb hab ℓ
  push Not at htwo
  obtain ⟨a₀, ha₀⟩ := hf
  obtain ⟨v, hv⟩ : ∃ v, f.first a₀ = some v := Option.ne_none_iff_exists'.1 fun e => by
    rcases a₀ with _ | u
    · exact ha₀ e
    · exact hnone u e
  have hvfix : f.first (some v) = some v := by rw [← hv, f.idem]
  have hmoved : ∀ u, f.first (some u) ≠ some u → f.first (some u) = some v := fun u hu =>
    (htwo _ _ hu ha₀).trans hv
  set S := Finset.univ.filter fun u => f.first (some u) = some v with hS
  have hmem : ∀ u, u ∈ S ↔ f.first (some u) = some v := fun u => by simp [hS]
  -- a vertex with one edge out
  by_cases hone : ∃ u ∈ S, ∃! i, f.first (some (D.slotPair (u, i)).1) ≠ f.first (some u)
  · obtain ⟨u, -, hu⟩ := hone
    exact f.integral_faceDensity_eq_zero_of_one_out hp hT hloop hγ ht hnone hWU hu hi
  push Not at hone
  obtain ⟨w, hwv, hw⟩ : ∃ w, w ≠ v ∧ f.first (some w) = some v := by
    rcases a₀ with _ | u
    · exact absurd (f.first_none) ha₀
    · exact ⟨u, fun e => ha₀ (e ▸ hvfix), hv⟩
  by_cases hthree : ∃ z, z ≠ v ∧ z ≠ w ∧ f.first (some z) = some v
  swap
  · -- a block of two
    push Not at hthree
    have hpf : f.IsPairFace v w := by
      refine ⟨hwv.symm, hw, fun a ha => ?_⟩
      rcases a with _ | u
      · exact absurd f.first_none ha
      · by_contra hne
        exact hthree u (fun e => ha (e ▸ hvfix)) (fun e => hne (congrArg some e)) (hmoved u ha)
    have hS2 : ∀ u, f.first (some u) = f.first (some v) → u = v ∨ u = w := fun u hu => by
      by_contra! hne
      exact hthree u hne.1 hne.2 (hu.trans hvfix)
    by_cases hedge : ∀ i, (D.slotPair (v, i)).1 ≠ w
    · exact f.faceDensity_eq_zero_ae hp hT hWU fun q hq ℓ =>
        f.fluxDensity_eq_zero_of_no_edge hp hT hloop hγ ht hnone hq hwv.symm (hw.trans hvfix.symm)
          hS2 hedge ℓ
    push Not at hedge
    obtain ⟨i, hi'⟩ := hedge
    obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ (D.slotPair (v, j)).1 = w := by
      by_contra! h
      exact hpair v w hpf ⟨i, hi', fun j hj => by_contra fun e => h j e hj⟩
    -- two edges to `w`: the third slot is the only one out, or all three are inside
    have hiff : ∀ k, f.first (some (D.slotPair (v, k)).1) = f.first (some v) ↔
        (D.slotPair (v, k)).1 = w := fun k =>
      ⟨fun h => (hS2 _ h).resolve_left (hloop (v, k)), fun h => by rw [h, hw, hvfix]⟩
    obtain ⟨k, hki, hkj, hk3⟩ := h3 i j hji
    by_cases hk : (D.slotPair (v, k)).1 = w
    swap
    · refine absurd ?_ (hone v ((hmem v).2 hvfix))
      refine ⟨k, fun h => hk ((hiff k).1 h), fun l hl => ?_⟩
      by_contra hlk
      refine hl ((hiff l).2 ?_)
      rcases hk3 l with rfl | rfl | rfl
      · exact hi'
      · exact hj
      · exact absurd rfl hlk
    -- three edges: the graph is the pair
    refine absurd ⟨v, fun u => ?_⟩ hfull
    have hall : ∀ l, (D.slotPair (v, l)).1 = w := fun l => by
      rcases hk3 l with rfl | rfl | rfl
      exacts [hi', hj, hk]
    have hback : ∀ h, (h.1 = v ∨ h.1 = w) → (D.slotPair h).1 = v ∨ (D.slotPair h).1 = w := by
      rintro ⟨u', l⟩ (rfl | rfl)
      · exact Or.inr (hall l)
      · -- the three slots of `w` are the partners of those of `v`
        left
        set P : Fin 3 → Fin 3 := fun l => (D.slotPair (v, l)).2
        have hinj : Function.Injective P := fun a b e =>
          (Prod.ext_iff.1 (hp.injective (Prod.ext ((hall a).trans (hall b).symm) e))).2
        obtain ⟨l', hl'⟩ := (Finite.injective_iff_surjective.1 hinj) l
        have : D.slotPair (v, l') = (u', l) := Prod.ext (hall l') hl'
        rw [← this, hp]
    have hlink : ∀ a, D.Linked (Sum.inl v) a → a = Sum.inl v ∨ a = Sum.inl w := by
      intro a ha
      induction ha with
      | refl => exact Or.inl rfl
      | tail _ hbc ih =>
        obtain ⟨h | e, h1, h2⟩ := hbc
        swap
        · exact e.elim
        rw [Vacuum.pair_inl] at h2
        simp only [vertexOf] at h1 h2
        rw [← h1] at ih
        simp only [Sum.inl.injEq] at ih
        rw [← h2]
        simpa using hback h ih
    rcases hlink (Sum.inl u) (hconn.2 _ _) with e | e <;>
      simp only [Sum.inl.injEq] at e <;> subst e
    exacts [hvfix, hw]
  obtain ⟨z, hzv, hzw, hz⟩ := hthree
  by_cases hall : ∀ u ∈ S, ∀ i, f.first (some (D.slotPair (u, i)).1) = f.first (some u)
  · -- no edge leaves the block
    refine absurd ⟨v, fun u => ?_⟩ hfull
    have hlink : ∀ a, D.Linked (Sum.inl v) a → ∃ u', a = Sum.inl u' ∧ f.first (some u') = some v := by
      intro a ha
      induction ha with
      | refl => exact ⟨v, rfl, hvfix⟩
      | tail _ hbc ih =>
        obtain ⟨h | e, h1, h2⟩ := hbc
        swap
        · exact e.elim
        obtain ⟨u', hu', hu''⟩ := ih
        rw [Vacuum.pair_inl] at h2
        simp only [vertexOf] at h1 h2
        rw [hu', Sum.inl.injEq] at h1
        have := hall h.1 ((hmem _).2 (h1 ▸ hu'')) h.2
        rw [Prod.mk.eta] at this
        exact ⟨_, h2.symm, this.trans (h1 ▸ hu'')⟩
    obtain ⟨u', hu', hu''⟩ := hlink (Sum.inl u) (hconn.2 _ _)
    exact (Sum.inl.inj hu') ▸ hu''
  push Not at hall
  obtain ⟨u, huS, i, hui⟩ := hall
  have hu := (hmem u).1 huS
  obtain ⟨j, hji, huj⟩ : ∃ j, j ≠ i ∧
      f.first (some (D.slotPair (u, j)).1) ≠ f.first (some u) := by
    by_contra! h
    exact hone u huS ⟨i, hui, fun j hj => by_contra fun e => hj (h j e)⟩
  -- at most one slot of `u` stays in the block
  obtain ⟨k, hki, hkj, hk3⟩ := h3 i j hji
  have hkind : ∀ l, f.first (some (D.slotPair (u, l)).1) = f.first (some u) → l = k := fun l hl => by
    rcases hk3 l with rfl | rfl | rfl
    · exact absurd hl hui
    · exact absurd hl huj
    · rfl
  set n := (D.slotPair (u, k)).1 with hn
  -- two further members, one of them the neighbour if it is in the block
  obtain ⟨a, b, hau, hbu, hba, ha, hb, hnab⟩ : ∃ a b, a ≠ u ∧ b ≠ u ∧ b ≠ a ∧
      f.first (some a) = some v ∧ f.first (some b) = some v ∧
      (f.first (some n) = some v → n = a) := by
    have hthree' : ∀ x, ∃ b, b ≠ u ∧ b ≠ x ∧ f.first (some b) = some v := fun x => by
      by_contra! h
      rcases eq_or_ne v u with e | e
      · subst e
        rcases eq_or_ne w x with e' | e'
        · exact h z hzv (e' ▸ hzw) hz
        · exact h w hwv e' hw
      · rcases eq_or_ne v x with e' | e'
        · subst e'
          rcases eq_or_ne w u with e'' | e''
          · exact h z (e'' ▸ hzw) hzv hz
          · exact h w e'' hwv hw
        · exact h v e e' hvfix
    by_cases hnS : f.first (some n) = some v
    · obtain ⟨b, hb1, hb2, hb3⟩ := hthree' n
      exact ⟨n, b, hloop (u, k), hb1, hb2, hnS, hb3, fun _ => rfl⟩
    · obtain ⟨a, ha1, -, ha3⟩ := hthree' u
      obtain ⟨b, hb1, hb2, hb3⟩ := hthree' a
      exact ⟨a, b, ha1, hb1, hb2, ha3, hb3, fun h => absurd h hnS⟩
  refine f.faceDensity_eq_zero_ae hp hT hWU fun q hq ℓ =>
    f.fluxDensity_eq_zero_of_neighbour hp hT hloop hγ ht hnone hq (ha.trans hu.symm)
      (hb.trans hu.symm) hau hbu hba (fun l hl => ?_) ℓ
  have := hkind l hl
  subst this
  exact hnab (hl.trans hu)

end BlockMap

end Manifold3.KKT

end
