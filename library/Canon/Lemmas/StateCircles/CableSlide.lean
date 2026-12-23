import Canon.Lemmas.StateCircles.CableRails
import Canon.Lemmas.StateCircles.RewirePartner
import Canon.Lemmas.TemperleyLieb.ProjectorWeight

/-!
# Turn-backs run to the next projector

A cable has some of its bundles of parallel arcs cut, each cut joined up by a pairing of its ends.
When one of them turns two neighbouring copies back, the two copies pass straight through all the
crossings up to the next cut, where they form a turn-back of the closing; weighted there by a
projector weight, the state sum vanishes
(`StateCircles.Cable.sum_weight_mul_stateSumAt_eq_zero`).
-/

namespace StateCircles

/-- Pairings given cut by cut, as one pairing of all the ends. -/
def glueCuts {Γ P : Type*} (κs : Γ → P → P) : Γ × P → Γ × P := fun p => (p.1, κs p.1 p.2)

/-- Cuts joined up by pairings are joined up by a pairing. -/
theorem glueCuts_glueCuts {Γ P : Type*} {κs : Γ → P → P} (h : ∀ k x, κs k (κs k x) = x)
    (p : Γ × P) : glueCuts κs (glueCuts κs p) = p :=
  Prod.ext rfl (h p.1 p.2)

/-- Cuts joined up without fixed points have none. -/
theorem glueCuts_ne {Γ P : Type*} {κs : Γ → P → P} (h : ∀ k x, κs k x ≠ x) (p : Γ × P) :
    glueCuts κs p ≠ p := fun e => h p.1 p.2 (congrArg Prod.snd e)

/-- Rewiring once more at one of the cuts changes the pairing of this cut. -/
theorem rewire_rewire_cut {H Γ P : Type*} [DecidableEq Γ] (α : H → H) {att : Γ × P → H}
    (hatt : Function.Injective att) (κs : Γ → P → P) (k : Γ) (κ₀ κ : P → P) :
    rewire (rewire α att (glueCuts (Function.update κs k κ₀))) (fun x => att (k, x)) κ =
      rewire α att (glueCuts (Function.update κs k κ)) := by
  have hk : Function.Injective fun x => att (k, x) := hatt.comp (Prod.mk_right_injective k)
  funext d
  by_cases hd : ∃ x, att (k, x) = d
  · obtain ⟨x, rfl⟩ := hd
    rw [rewire_att _ hk κ x, rewire_att α hatt _ (k, x)]
    simp [glueCuts]
  · rw [rewire_of_forall_ne _ κ fun x hx => hd ⟨x, hx⟩]
    by_cases hd' : ∃ p, att p = d
    · obtain ⟨⟨k', x⟩, rfl⟩ := hd'
      have hk' : k' ≠ k := fun e => hd ⟨x, e ▸ rfl⟩
      rw [rewire_att α hatt, rewire_att α hatt]
      simp [glueCuts, hk']
    · rw [rewire_of_forall_ne α _ fun p hp => hd' ⟨p, hp⟩,
        rewire_of_forall_ne α _ fun p hp => hd' ⟨p, hp⟩]

namespace Cable

open Equiv TemperleyLiebB

variable {H : Type*} {α a b : H → H} {t : H → Bool} (h : IsBase α a b t) {m : ℕ} {out : H → Bool}
  (ho_α : ∀ d, out (α d) = !out d) (ho_ab : ∀ d, out (a (b d)) = !out d)
  {C : Type*} [DecidableEq C] [Fintype C] {cr : H × Fin m × Fin m → C}
  (hS : IsSmoothingPair (edge α a b t m) (pairA a m) (pairB b m) cr)
  {Γ : Type*} [DecidableEq Γ] {att : Γ × (Fin m ⊕ Fin m) → H × Fin m × Fin m}

include h ho_α ho_ab hS in
/-- **A turn-back runs to the next projector and is killed.**  Let the cut `k₁` join the copies
`j`, `j'` next to each other at the dart `d₁`, let the strand from there meet, before `q₀`
steps, only cuts other than `k₂` joined straight, and meet the cut `k₂` then, at the ends `u`, `v` next to each other.  Weighted by a
projector weight at `k₂`, the state sum is `0`. -/
theorem sum_weight_mul_stateSumAt_eq_zero [Finite H] {R : Type*} [CommRing R] (A : Rˣ)
    {w : (Fin m ⊕ Fin m → Fin m ⊕ Fin m) → R}
    (hw : IsProjectorWeight (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) w) (g : C → Fin 3)
    (hatt : Function.Injective att) (hside : ∀ p, ((att p).2.2 : ℕ) = 0)
    (hswap : ∀ k x, edge α a b t m (att (k, x)) = att (k, x.swap))
    {κs : Γ → Fin m ⊕ Fin m → Fin m ⊕ Fin m} (hκ : ∀ k, IsPairing (κs k) ∅)
    {k₁ k₂ : Γ} (hk : k₁ ≠ k₂) {d₁ : H} {q₀ : ℕ}
    (hinj : ∀ q q', q < q₀ + 1 → q' < q₀ + 1 →
      (baseStrandPerm h ^ q) (a (b d₁)) = (baseStrandPerm h ^ q') (a (b d₁)) → q = q')
    (havoid : ∀ q < q₀, ∀ p, (att p).1 = (baseStrandPerm h ^ q) (a (b d₁)) →
      p.1 ≠ k₂ ∧ κs p.1 = Sum.swap)
    {j j' : Fin m} (hjj' : (j' : ℕ) = j + 1) {x y : Fin m ⊕ Fin m}
    (hx : att (k₁, x) = strandDart t out m (d₁, j))
    (hy : att (k₁, y) = strandDart t out m (d₁, j')) (hxy : κs k₁ x = y)
    {u v : Fin m ⊕ Fin m} (huv : IsTurnback u v)
    (hu : att (k₂, u) = strandDart t out m ((baseStrandPerm h ^ q₀) (a (b d₁)), j))
    (hv : att (k₂, v) = strandDart t out m ((baseStrandPerm h ^ q₀) (a (b d₁)), j')) :
    ∑ κ, w κ * stateSumAt A
      (rewire (edge α a b t m) att (glueCuts (Function.update κs k₂ κ)))
      (pairA a m) (pairB b m) cr g Finset.univ = 0 := by
  classical
  have hm := j.pos
  set δ : R := -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 with hδ
  set n := (q₀ + 1) * m with hn
  set z := rail h m out d₁ j with hz
  set z' := rail h m out d₁ j' with hz'
  set α' : (Fin m ⊕ Fin m → Fin m ⊕ Fin m) → H × Fin m × Fin m → H × Fin m × Fin m := fun κ =>
    rewire (edge α a b t m) att (glueCuts (Function.update κs k₂ κ)) with hα'
  -- every closed-up cable
  have hclosed : ∀ κ, IsPairing κ ∅ → IsSmoothingPair (α' κ) (pairA a m) (pairB b m) cr := by
    intro κ hκ₂
    have hp : ∀ k, IsPairing (Function.update κs k₂ κ k) ∅ := fun k => by
      by_cases e : k = k₂
      · subst e; rwa [Function.update_self]
      · rw [Function.update_of_ne e]; exact hκ k
    exact hS.rewire hatt (fun p => ⟨(p.1, p.2.swap), hswap p.1 p.2⟩)
      (glueCuts_glueCuts fun k => (hp k).1)
      (glueCuts_ne fun k x e => (Set.notMem_empty _) (((hp k).2 x).1 e))
  -- the arcs along the two copies
  have hrail : ∀ (j₁ : Fin m) (κ) (i : ℕ), i + 1 < n →
      α' κ (rail h m out d₁ j₁ i) = pairA a m (pairB b m (rail h m out d₁ j₁ (i + 1))) := by
    intro j₁ κ i hi
    have e : α' κ (rail h m out d₁ j₁ i) = edge α a b t m (rail h m out d₁ j₁ i) := by
      by_cases hd : ∃ p, att p = rail h m out d₁ j₁ i
      · obtain ⟨p, hp⟩ := hd
        have h₀ : (m - 1 - i % m : ℕ) = 0 := by
          have := hside p
          rwa [hp] at this
        have hq : i / m < q₀ := by
          have := Nat.div_add_mod' i m
          have := Nat.mod_lt i hm
          rw [hn, Nat.add_mul, Nat.one_mul] at hi
          by_contra hcon
          have := Nat.mul_le_mul_right m (not_lt.1 hcon)
          omega
        obtain ⟨hne₂, hsw⟩ := havoid _ hq p (congrArg Prod.fst hp)
        rw [← hp]
        refine (rewire_att _ hatt _ p).trans ?_
        simp only [glueCuts, Function.update_of_ne hne₂, hsw]
        exact (hswap _ _).symm
      · exact rewire_of_forall_ne _ _ fun p hp => hd ⟨p, hp⟩
    rw [e, ← strandPerm_rail h m ho_α ho_ab, strandPerm_apply, pairA_pairB_pairA_pairB h]
  have hrung : ∀ κ i, α' κ (pairA a m (z i)) = pairB b m (z' i) ∨
      α' κ (pairB b m (z i)) = pairA a m (z' i) := by
    intro κ i
    have hne : ∀ d, (d.2.2 : ℕ) ≠ 0 → α' κ d = edge α a b t m d := fun d hd =>
      rewire_of_forall_ne _ _ fun p hp => hd (hp ▸ hside p)
    exact (edge_rung h m (out := out) d₁ j j' hjj' i).imp (fun e => (hne _ e.1).trans e.2)
      fun e => (hne _ e.1).trans e.2
  have hcap : ∀ κ, α' κ (strandDart t out m (d₁, j)) = strandDart t out m (d₁, j') := by
    intro κ
    rw [← hx, ← hy, ← hxy]
    refine (rewire_att _ hatt _ _).trans ?_
    simp [glueCuts, Function.update_of_ne hk]
  -- the two copies pass straight
  set LC := ladderCrossings cr z z' n with hLC
  have hpass : ∀ κ, w κ * stateSumAt A (α' κ) (pairA a m) (pairB b m) cr g Finset.univ =
      w κ * stateSumAt A (α' κ) (pairA a m) (pairB b m) cr (passOn g LC) (Finset.univ \ LC) := by
    intro κ
    by_cases hw₀ : w κ = 0
    · rw [hw₀, zero_mul, zero_mul]
    rw [stateSumAt_ladder A (hclosed κ (Diagram.isPairing ⟨κ, hw.isDiagram κ hw₀⟩)) (pairA_ne_pairB h m) g Finset.univ z z'
      ?_ n (fun i _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
      (fun i hi => ⟨hrail j κ i hi, hrail j' κ i hi⟩) (fun i _ => hrung κ i)
      (fun i _ => cr_rail_ne h m d₁ hS j j' (fun e => by rw [e] at hjj'; omega) i) fun i hi => ?_]
    · rw [hz, hz', rail_zero h m ho_ab, rail_zero h m ho_ab, pairA_pairB_pairA_pairB h,
        pairA_pairB_pairA_pairB h]
      exact hcap κ
    · constructor
      · intro hmem
        obtain ⟨i', hi', e | e⟩ := mem_ladderCrossings.1 hmem
        · obtain ⟨i'', hi'', e'⟩ :=
            exists_cr_rail_eq h m ho_α ho_ab d₁ hinj hS j j' j i i' hi hi' e
          exact mem_ladderCrossings.2 ⟨i'', hi'', Or.inl e'⟩
        · obtain ⟨i'', hi'', e'⟩ :=
            exists_cr_rail_eq h m ho_α ho_ab d₁ hinj hS j j' j' i i' hi hi' e
          exact mem_ladderCrossings.2 ⟨i'', hi'', Or.inr e'⟩
      · intro hmem
        obtain ⟨i', hi', e | e⟩ := mem_ladderCrossings.1 hmem
        · obtain ⟨i'', hi'', e'⟩ :=
            exists_cr_rail_eq h m ho_α ho_ab d₁ hinj hS j' j j i i' hi hi' e
          exact mem_ladderCrossings.2 ⟨i'', hi'', Or.inl e'⟩
        · obtain ⟨i'', hi'', e'⟩ :=
            exists_cr_rail_eq h m ho_α ho_ab d₁ hinj hS j' j j' i i' hi hi' e
          exact mem_ladderCrossings.2 ⟨i'', hi'', Or.inr e'⟩
  rw [Finset.sum_congr rfl fun κ _ => hpass κ]
  unfold stateSumAt
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun T _ => ?_
  set τ := triPairing (pairA a m) (pairB b m) cr
    (liveState (passOn g LC) (Finset.univ \ LC) T) with hτdef
  have hswapP : IsPairing (Sum.swap : Fin m ⊕ Fin m → Fin m ⊕ Fin m) ∅ := isPairing_idPartner m
  have hS₀ := hclosed Sum.swap hswapP
  -- the closing outside the cut `k₂`
  have hatt₂ : Function.Injective fun p => att (k₂, p) := hatt.comp (Prod.mk_right_injective k₂)
  obtain ⟨π, hπne, hππ, hπ, -⟩ := exists_rewirePartner (α := α' Sum.swap) (τ := τ)
    (att := fun p => att (k₂, p))
    hS₀.α_α hS₀.α_ne (hS₀.triPairing_triPairing _)
    (hS₀.triPairing_ne (pairA_ne_pairB h m) _) hatt₂ fun p => ⟨p.swap, by
      show α' Sum.swap (att (k₂, p)) = _
      simp only [hα']
      rw [rewire_att _ hatt]
      simp [glueCuts]⟩
  obtain ⟨c, hc⟩ := exists_numCircles_rewire hatt₂ hπ
  -- the two copies join `u` to `v`
  have hπuv : π u = v := by
    set ξ := rewire (α' Sum.swap) (fun p => att (k₂, p)) id with hξ
    set r := circleSetoid ξ τ with hr
    have hkeep : ∀ d, (∀ p, att (k₂, p) ≠ d) → r d (α' Sum.swap d) := fun d hd => by
      have e := circleSetoid_apply_left ξ τ d
      rwa [hξ, rewire_of_forall_ne _ id hd] at e
    have hstraight : ∀ d, cr d ∈ LC → r d (pairA a m (pairB b m d)) := fun d hd => by
      have e := circleSetoid_apply_right ξ τ d
      rwa [hτdef, triPairing_two (by
        rw [liveState_of_notMem_live (fun h' => (Finset.mem_sdiff.1 h').2 hd), passOn, if_pos hd])]
        at e
    have hmem : ∀ i < n, cr (z i) ∈ LC ∧ cr (z' i) ∈ LC := fun i hi =>
      ⟨mem_ladderCrossings.2 ⟨i, hi, Or.inl rfl⟩, mem_ladderCrossings.2 ⟨i, hi, Or.inr rfl⟩⟩
    have hne : ∀ (j₁ : Fin m) (i : ℕ), i + 1 < n → ∀ p, att (k₂, p) ≠ rail h m out d₁ j₁ i := by
      intro j₁ i hi p hp
      have h₀ : (m - 1 - i % m : ℕ) = 0 := by
        have := hside (k₂, p)
        rwa [hp] at this
      have hq : i / m < q₀ := by
        have := Nat.div_add_mod' i m
        rw [hn, Nat.add_mul, Nat.one_mul] at hi
        by_contra hcon
        have := Nat.mul_le_mul_right m (not_lt.1 hcon)
        omega
      exact (havoid _ hq _ (congrArg Prod.fst hp)).1 rfl
    have along : ∀ (j₁ : Fin m), (∀ i < n, cr (rail h m out d₁ j₁ i) ∈ LC) → ∀ i < n,
        r (rail h m out d₁ j₁ 0) (rail h m out d₁ j₁ i) := by
      intro j₁ hj₁ i
      induction i with
      | zero => exact fun _ => Setoid.refl' _ _
      | succ i ih =>
        intro hi
        have e₁ := hkeep _ (hne j₁ i hi)
        rw [hrail j₁ _ i hi] at e₁
        exact Setoid.trans' _ (ih (by omega))
          (Setoid.trans' _ e₁ (Setoid.symm' _ (hstraight _ (hj₁ _ hi))))
    have hn0 : 0 < n := Nat.mul_pos (Nat.succ_pos _) hm
    have start : r (z 0) (z' 0) := by
      have e₁ := hstraight _ (hmem 0 hn0).1
      have e₂ := hkeep (strandDart t out m (d₁, j)) (fun p hp => hk (congrArg Prod.fst
        (hatt (hx.trans hp.symm))))
      rw [hcap] at e₂
      have e₃ := Setoid.symm' _ (hstraight _ (hmem 0 hn0).2)
      rw [hz, hz', rail_zero h m ho_ab, rail_zero h m ho_ab] at *
      rw [pairA_pairB_pairA_pairB h] at e₁ e₃
      exact Setoid.trans' _ e₁ (Setoid.trans' _ e₂ e₃)
    have hend : ∀ j₁ : Fin m, rail h m out d₁ j₁ (n - 1) =
        strandDart t out m ((baseStrandPerm h ^ q₀) (a (b d₁)), j₁) := fun j₁ => by
      have e : n - 1 = q₀ * m + (m - 1) := by
        rw [hn, Nat.add_mul, Nat.one_mul]
        omega
      rw [e, rail_mul_add h m d₁ j₁ _ _ (by omega)]
      refine Prod.ext rfl (Prod.ext rfl (Fin.ext ?_))
      show m - 1 - (m - 1) = 0
      omega
    have huv' : r (att (k₂, u)) (att (k₂, v)) := by
      rw [hu, hv, ← hend, ← hend]
      exact Setoid.trans' _ (Setoid.symm' _ (along j (fun i hi => (hmem i hi).1) _ (by omega)))
        (Setoid.trans' _ start (along j' (fun i hi => (hmem i hi).2) _ (by omega)))
    rcases (hπ u v).1 huv' with e | e
    · exfalso
      obtain ⟨i₀, j₀, hij, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := huv <;>
        simp only [Sum.inl.injEq, Sum.inr.injEq] at e <;> subst e <;> omega
    · exact e.symm
  have hcount : ∀ κ, numCircles (α' κ) τ = numCircles κ π + c := fun κ => by
    rw [← hc κ]
    simp only [hα']
    rw [rewire_rewire_cut _ hatt κs k₂ Sum.swap κ]
  calc ∑ κ, w κ * ((A : R) ^ T.card *
        ((A⁻¹ : Rˣ) : R) ^ ((Finset.univ \ LC).card - T.card) * δ ^ numCircles (α' κ) τ)
      = ((A : R) ^ T.card * ((A⁻¹ : Rˣ) : R) ^ ((Finset.univ \ LC).card - T.card) * δ ^ c) *
          ∑ κ, w κ * δ ^ numCircles κ π := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun κ _ => ?_
        rw [hcount, pow_add]
        ring
    _ = 0 := by
        rw [hw.killed π ⟨hππ, fun p => iff_of_false (hπne p) (Set.notMem_empty p)⟩ u v huv hπuv,
          mul_zero]

end Cable

end StateCircles
