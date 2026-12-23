/-
The two-variable determinant of a signed Gauss code and the moves on codes.
-/
import Canon.Lemmas.Virtual.Alexander.TransferDet
import Mathlib.Tactic.Ring

/-!
# The two-variable determinant of a signed Gauss code

At a crossing of sign `+` the upper strand multiplies its value by a unit `a`, and the lower
strand leaves with `b` times its value plus `1 - a * b` times the upper one; at a crossing of sign
`-` the units are replaced by their inverses.  `Reidemeister.GaussCode.codeAlexander a b G` is the
determinant of this system on the edges of a code `G`, and zero when a component has no crossing.

## Main results

* `Reidemeister.GaussCode.codeAlexander_eq_of_embeds`: renamings keep the determinant.
* `Reidemeister.GaussCode.codeAlexander_of_isKink`: a kink changes it by a power of `a * b`.
* `Reidemeister.GaussCode.codeAlexander_of_isBigon`,
  `Reidemeister.GaussCode.codeAlexander_triangleFlip`: bigons and triangle moves keep it.
-/

open Matrix

namespace Reidemeister

namespace GaussCode

variable {C C₀ : Type*} [DecidableEq C] [DecidableEq C₀] {R : Type*} [CommRing R]

/-- A unit or its inverse, as told by a sign. -/
def signUnit (a : Rˣ) (s : Bool) : R := if s then (a : R) else ((a⁻¹ : Rˣ) : R)

/-- A unit to a sign times the same to the other sign is one. -/
theorem signUnit_mul_not (a : Rˣ) (s : Bool) : signUnit a s * signUnit a (!s) = 1 := by
  cases s <;> simp [signUnit]

/-- The matrix of all crossings: how the values that leave the passages depend on the values that
enter them. -/
def crossingBlocks (a b : Rˣ) (s : C → Bool) : Matrix (C × Bool) (C × Bool) R :=
  Matrix.of fun p r =>
    if p.1 = r.1 then
      if p.2 then (if r.2 then signUnit a (s p.1) else 0)
      else (if r.2 then 1 - signUnit a (s p.1) * signUnit b (s p.1) else signUnit b (s p.1))
    else 0

/-- A crossing does not feed the passages of other crossings. -/
theorem crossingBlocks_of_ne (a b : Rˣ) (s : C → Bool) {p r : C × Bool} (h : p.1 ≠ r.1) :
    crossingBlocks a b s p r = 0 := by
  simp [crossingBlocks, h]

variable [Fintype C]

/-- The value that leaves an upper passage. -/
theorem crossingBlocks_mulVec_true (a b : Rˣ) (s : C → Bool) (w : C × Bool → R) (c : C) :
    (crossingBlocks a b s *ᵥ w) (c, true) = signUnit a (s c) * w (c, true) := by
  simp [mulVec, dotProduct, crossingBlocks, Fintype.sum_prod_type, ite_mul,
    Finset.sum_ite_eq]

/-- The value that leaves a lower passage. -/
theorem crossingBlocks_mulVec_false (a b : Rˣ) (s : C → Bool) (w : C × Bool → R) (c : C) :
    (crossingBlocks a b s *ᵥ w) (c, false) =
      signUnit b (s c) * w (c, false) +
        (1 - signUnit a (s c) * signUnit b (s c)) * w (c, true) := by
  simp [mulVec, dotProduct, crossingBlocks, Fintype.sum_prod_type, ite_mul,
    Finset.sum_ite_eq, add_comm]

/-- The matrix in which the crossings of a list copy their values. -/
def copyCrossings (cs : List C) (Λ : Matrix (C × Bool) (C × Bool) R) :
    Matrix (C × Bool) (C × Bool) R :=
  Matrix.of fun p r => if p.1 ∈ cs then (if r = p then 1 else 0) else Λ p r

/-- A copying crossing hands on the values. -/
theorem copyCrossings_mulVec (cs : List C) (Λ : Matrix (C × Bool) (C × Bool) R)
    (w : C × Bool → R) (p : C × Bool) :
    (copyCrossings cs Λ *ᵥ w) p = if p.1 ∈ cs then w p else (Λ *ᵥ w) p := by
  by_cases h : p.1 ∈ cs <;> simp [mulVec, dotProduct, copyCrossings, h]

/-- The two-variable determinant of a code. -/
def codeAlexander (a b : Rˣ) (G : GaussCode C) : R :=
  if G.loops = 0 then transferDet G.nxt (crossingBlocks a b G.sgn) else 0

variable [Fintype C₀]

/-- The determinant of a code with crossings removed is that of the code in which these crossings
copy their values. -/
theorem codeAlexander_of_embeds_killList (a b : Rˣ) {G₀ : GaussCode C₀} {G : GaussCode C}
    {cs : List C} {f : C₀ → C} (hnd : cs.Nodup) (hem : G₀.Embeds (G.killList cs) f)
    (hrange : ∀ c, (∃ w, f w = c) ↔ c ∉ cs) :
    codeAlexander a b G₀ =
      if G.loops = 0 then transferDet G.nxt (copyCrossings cs (crossingBlocks a b G.sgn))
      else 0 := by
  obtain ⟨hf, hnxt, hsgn, hloops⟩ := hem
  rw [killList_loops] at hloops
  rw [killList_nxt] at hnxt
  rw [killList_sgn] at hsgn
  have hnd' : (passagesOf cs).Nodup := by
    unfold passagesOf
    rw [List.nodup_flatMap]
    refine ⟨fun c _ => by simp, hnd.imp fun {a b} hab => ?_⟩
    simp [Function.onFun, Ne.symm hab]
  have hmem : ∀ q : C × Bool, q ∈ passagesOf cs ↔ q.1 ∈ cs := by
    rintro ⟨c, β⟩
    cases β <;> simp [passagesOf]
  rw [transferDet_skipList G.nxt hnd']
  · unfold codeAlexander
    rw [hloops]
    rcases Nat.eq_zero_or_pos G.loops with hl | hl
    · rw [hl, zero_add, if_pos rfl]
      refine if_congr Iff.rfl ?_ rfl
      rw [transferDet_of_embedding (f := fun p : C₀ × Bool => (f p.1, p.2)) ?_ hnxt]
      · congr 1
        ext p r
        have hp : f p.1 ∉ cs := (hrange _).1 ⟨_, rfl⟩
        simp [eraseRows, copyCrossings, crossingBlocks, hmem, hp, hf.eq_iff, hsgn]
      · intro p hp r
        have hc : p.1 ∈ cs := by
          by_contra hc
          obtain ⟨w, hw⟩ := (hrange p.1).2 hc
          exact hp ⟨(w, p.2), by simp [hw]⟩
        simp [eraseRows, hmem, hc]
      · intro p q h
        exact Prod.ext (hf (congrArg Prod.fst h)) (congrArg Prod.snd h :)
    · rw [if_neg (by omega), if_neg (by omega)]
  · intro q hq r
    simp [copyCrossings, (hmem q).1 hq]
  · intro q hq p
    by_cases hp : p.1 ∈ cs
    · simp [copyCrossings, hp, eq_comm]
    · have hne : p.1 ≠ q.1 := fun h => hp (h ▸ (hmem q).1 hq)
      have hpq : p ≠ q := fun h => hne (congrArg Prod.fst h)
      simp [copyCrossings, hp, crossingBlocks_of_ne a b G.sgn hne, hpq]

/-- Renamings keep the determinant. -/
theorem codeAlexander_eq_of_embeds (a b : Rˣ) {G₀ : GaussCode C₀} {G : GaussCode C} {f : C₀ → C}
    (hem : G₀.Embeds G f) (hsurj : Function.Surjective f) :
    codeAlexander a b G₀ = codeAlexander a b G := by
  rw [codeAlexander_of_embeds_killList a b (G := G) (cs := []) List.nodup_nil hem
    fun c => iff_of_true (hsurj c) List.not_mem_nil]
  have h : copyCrossings [] (crossingBlocks a b G.sgn) = crossingBlocks a b G.sgn := by
    ext p r; simp [copyCrossings]
  rw [h]
  rfl

/-- A kink changes the determinant by a power of `a * b`. -/
theorem codeAlexander_of_isKink (a b : Rˣ) {G₀ : GaussCode C₀} {G : GaussCode C} {x : C}
    {f : C₀ → C} (hk : G.IsKink x) (hem : G₀.Embeds (G.killList [x]) f)
    (hrange : ∀ c, (∃ w, f w = c) ↔ c ≠ x) :
    ∃ n : ℤ, codeAlexander a b G = ((a * b) ^ n : Rˣ) * codeAlexander a b G₀ := by
  have h0 := codeAlexander_of_embeds_killList a b (List.nodup_singleton x) hem
    fun c => (hrange c).trans (by simp)
  by_cases hl : G.loops = 0
  case neg =>
    refine ⟨0, ?_⟩
    rw [h0]
    simp [codeAlexander, hl]
  rw [if_pos hl] at h0
  have ha := signUnit_mul_not a (G.sgn x)
  have hb := signUnit_mul_not b (G.sgn x)
  set αx := signUnit a (G.sgn x) with hαx
  set βx := signUnit b (G.sgn x) with hβx
  have hTF : ((x, true) : C × Bool) ≠ (x, false) := by simp
  set Λ := crossingBlocks a b G.sgn with hΛ
  rcases hk with h | h
  · have hd : (1 - innerMatrix G.nxt {(x, true)} Λ).det = 1 := by
      rw [det_one_sub_innerMatrix_singleton, h]; simp [hΛ, crossingBlocks]
    have hd' : (1 - innerMatrix G.nxt {(x, true)} (copyCrossings [x] Λ)).det = 1 := by
      rw [det_one_sub_innerMatrix_singleton, h]; simp [copyCrossings]
    refine ⟨0, ?_⟩
    have key := transferDet_mul_det_of_exits (σ := G.nxt) {(x, true)}
      (Λ := Λ) (Λ' := copyCrossings [x] Λ) (by rw [hd]; exact isUnit_one)
      (by rw [hd']; exact isUnit_one) ?_
    · rw [hd, hd', mul_one, mul_one] at key
      rw [h0, zpow_zero, Units.val_one, one_mul, codeAlexander, if_pos hl]
      exact key
    intro u v v' hv hv' p hp
    obtain ⟨c, β⟩ := p
    by_cases hc : c = x
    · subst hc
      cases β
      · have hwT : ∀ w : C × Bool → R,
            innerInput G.nxt {(c, true)} w u (c, true) = u (c, true) := fun w =>
          innerInput_free _ _ _ fun k hk => by rw [Finset.mem_singleton.1 hk, h]; exact hTF.symm
        have hwF : ∀ w : C × Bool → R,
            innerInput G.nxt {(c, true)} w u (c, false) = w (c, true) := fun w =>
          innerInput_head _ _ _ (Finset.mem_singleton_self _) h
        have e1 := congrFun hv (c, true)
        have e2 := congrFun hv (c, false)
        have e1' := congrFun hv' (c, true)
        have e2' := congrFun hv' (c, false)
        simp only [hΛ, crossingBlocks_mulVec_true, crossingBlocks_mulVec_false,
          copyCrossings_mulVec, List.mem_singleton, if_true,
          hwT, hwF, ← hαx, ← hβx] at e1 e2 e1' e2'
        grind
      · simp at hp
    · have e := congrFun hv (c, β)
      have e' := congrFun hv' (c, β)
      have hw : ∀ (w : C × Bool → R) β', innerInput G.nxt {(x, true)} w u (c, β') = u (c, β') :=
        fun w β' => innerInput_free _ _ _ fun k hk => by
          rw [Finset.mem_singleton.1 hk, h]; simp [Ne.symm hc]
      rw [e, e', copyCrossings_mulVec, if_neg (by simp [hc]), hΛ]
      cases β <;> simp [crossingBlocks_mulVec_true, crossingBlocks_mulVec_false, hw]
  · have hd : (1 - innerMatrix G.nxt {(x, false)} Λ).det = αx * βx := by
      rw [det_one_sub_innerMatrix_singleton, h]; simp [hΛ, crossingBlocks, ← hαx, ← hβx]
    have hd' : (1 - innerMatrix G.nxt {(x, false)} (copyCrossings [x] Λ)).det = 1 := by
      rw [det_one_sub_innerMatrix_singleton, h]; simp [copyCrossings]
    have hu : IsUnit (αx * βx) :=
      (IsUnit.of_mul_eq_one _ ha).mul (IsUnit.of_mul_eq_one _ hb)
    refine ⟨if G.sgn x then 1 else -1, ?_⟩
    have key := transferDet_mul_det_of_exits (σ := G.nxt) {(x, false)}
      (Λ := Λ) (Λ' := copyCrossings [x] Λ) (by rw [hd]; exact hu)
      (by rw [hd']; exact isUnit_one) ?_
    · have hab : (((a * b) ^ (if G.sgn x then 1 else -1 : ℤ) : Rˣ) : R) = αx * βx := by
        rw [hαx, hβx]
        cases G.sgn x <;> simp [signUnit, mul_comm]
      rw [hd, hd', mul_one] at key
      rw [hab, h0, codeAlexander, if_pos hl]
      exact key.trans (mul_comm _ _)
    intro u v v' hv hv' p hp
    obtain ⟨c, β⟩ := p
    by_cases hc : c = x
    · subst hc
      cases β
      · simp at hp
      · have hwT : ∀ w : C × Bool → R,
            innerInput G.nxt {(c, false)} w u (c, true) = w (c, false) := fun w =>
          innerInput_head _ _ _ (Finset.mem_singleton_self _) h
        have hwF : ∀ w : C × Bool → R,
            innerInput G.nxt {(c, false)} w u (c, false) = u (c, false) := fun w =>
          innerInput_free _ _ _ fun k hk => by rw [Finset.mem_singleton.1 hk, h]; exact hTF
        have e1 := congrFun hv (c, true)
        have e2 := congrFun hv (c, false)
        have e1' := congrFun hv' (c, true)
        have e2' := congrFun hv' (c, false)
        simp only [hΛ, crossingBlocks_mulVec_true, crossingBlocks_mulVec_false,
          copyCrossings_mulVec, List.mem_singleton, if_true,
          hwT, hwF, ← hαx, ← hβx] at e1 e2 e1' e2'
        grind
    · have e := congrFun hv (c, β)
      have e' := congrFun hv' (c, β)
      have hw : ∀ (w : C × Bool → R) β', innerInput G.nxt {(x, false)} w u (c, β') = u (c, β') :=
        fun w β' => innerInput_free _ _ _ fun k hk => by
          rw [Finset.mem_singleton.1 hk, h]; simp [Ne.symm hc]
      rw [e, e', copyCrossings_mulVec, if_neg (by simp [hc]), hΛ]
      cases β <;> simp [crossingBlocks_mulVec_true, crossingBlocks_mulVec_false, hw]

/-- A bigon keeps the determinant. -/
theorem codeAlexander_of_isBigon (a b : Rˣ) {G₀ : GaussCode C₀} {G : GaussCode C} {x y : C}
    {f : C₀ → C} (hB : G.IsBigon x y) (hem : G₀.Embeds (G.killList [x, y]) f)
    (hrange : ∀ c, (∃ w, f w = c) ↔ c ≠ x ∧ c ≠ y) :
    codeAlexander a b G = codeAlexander a b G₀ := by
  obtain ⟨hxy, hs, hup, hlow⟩ := hB
  have h0 := codeAlexander_of_embeds_killList a b (by simp [hxy]) hem
    fun c => (hrange c).trans (by simp)
  rw [h0]
  unfold codeAlexander
  refine if_congr Iff.rfl ?_ rfl
  have hsy : G.sgn y = !G.sgn x := Bool.eq_not.2 (Ne.symm hs)
  obtain ⟨l₁, l₂, hl, hlxy⟩ : ∃ l₁ l₂, G.nxt (l₁, false) = (l₂, false) ∧
      ((l₁ = x ∧ l₂ = y) ∨ (l₁ = y ∧ l₂ = x)) := by
    rcases hlow with h | h
    · exact ⟨x, y, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨y, x, h, Or.inr ⟨rfl, rfl⟩⟩
  set Λ := crossingBlocks a b G.sgn with hΛ
  set I : Finset (C × Bool) := {(x, true), (l₁, false)} with hI
  let rank : C × Bool → ℕ := fun p => if p = (x, true) then 2 else if p = (l₁, false) then 1 else 0
  have hd : ∀ M : Matrix (C × Bool) (C × Bool) R, M = Λ ∨ M = copyCrossings [x, y] Λ →
      (1 - innerMatrix G.nxt I M).det = 1 := by
    intro M hM
    refine det_one_sub_innerMatrix_eq_one rank fun p k hk hne => ?_
    simp only [hI, Finset.mem_insert, Finset.mem_singleton] at hk
    obtain ⟨c, β⟩ := p
    rcases hM with rfl | rfl <;> rcases hk with rfl | rfl <;>
      rcases hlxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [hup, hl] at hne <;> cases β <;>
      simp_all [rank, copyCrossings, crossingBlocks, Ne.symm hxy] <;> grind
  have key := transferDet_mul_det_of_exits (σ := G.nxt) I (Λ := Λ)
    (Λ' := copyCrossings [x, y] Λ) (by rw [hd _ (Or.inl rfl)]; exact isUnit_one)
    (by rw [hd _ (Or.inr rfl)]; exact isUnit_one) ?_
  · rwa [hd _ (Or.inl rfl), hd _ (Or.inr rfl), mul_one, mul_one] at key
  intro u v v' hv hv' p hp
  obtain ⟨c, β⟩ := p
  have hfree : ∀ (w : C × Bool → R) r, r ≠ (y, true) → r ≠ (l₂, false) →
      innerInput G.nxt I w u r = u r := fun w r h₁ h₂ => innerInput_free _ _ _ fun k hk => by
    simp only [hI, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · rw [hup]; exact h₁.symm
    · rw [hl]; exact h₂.symm
  by_cases hc : c = x ∨ c = y
  · have e := fun r => congrFun hv r
    have e' := fun r => congrFun hv' r
    have hyT : ∀ w, innerInput G.nxt I w u (y, true) = w (x, true) := fun w =>
      innerInput_head _ _ _ (by simp [hI]) hup
    have hlF : ∀ w, innerInput G.nxt I w u (l₂, false) = w (l₁, false) := fun w =>
      innerInput_head _ _ _ (by simp [hI]) hl
    have ha := signUnit_mul_not a (G.sgn x)
    have hb := signUnit_mul_not b (G.sgn x)
    rcases hlxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hxT := fun w => hfree w (l₁, true) (by simp [hxy]) (by simp)
      have hxF := fun w => hfree w (l₁, false) (by simp) (by simp [hxy])
      have e1 := e (l₁, true)
      have e2 := e (l₁, false)
      have e3 := e (l₂, true)
      have e4 := e (l₂, false)
      have e1' := e' (l₁, true)
      have e2' := e' (l₁, false)
      have e3' := e' (l₂, true)
      have e4' := e' (l₂, false)
      simp only [hΛ, crossingBlocks_mulVec_true, crossingBlocks_mulVec_false, hsy,
        copyCrossings_mulVec, List.mem_cons, true_or, or_true, if_true, hxT, hxF, hyT, hlF]
        at e1 e2 e3 e4 e1' e2' e3' e4'
      rcases hc with rfl | rfl <;> cases β <;> simp [hI, Ne.symm hxy] at hp <;> grind
    · have hxT := fun w => hfree w (l₂, true) (by simp [hxy]) (by simp)
      have hyF := fun w => hfree w (l₁, false) (by simp) (by simp [Ne.symm hxy])
      have e1 := e (l₂, true)
      have e2 := e (l₂, false)
      have e3 := e (l₁, true)
      have e4 := e (l₁, false)
      have e1' := e' (l₂, true)
      have e2' := e' (l₂, false)
      have e3' := e' (l₁, true)
      have e4' := e' (l₁, false)
      simp only [hΛ, crossingBlocks_mulVec_true, crossingBlocks_mulVec_false, hsy,
        copyCrossings_mulVec, List.mem_cons, true_or, or_true, if_true, hxT, hyF, hyT, hlF]
        at e1 e2 e3 e4 e1' e2' e3' e4'
      rcases hc with rfl | rfl <;> cases β <;> simp [hI, hxy, Ne.symm hxy] at hp <;> grind
  · rw [not_or] at hc
    have hw : ∀ (w : C × Bool → R) β', innerInput G.nxt I w u (c, β') = u (c, β') := fun w β' =>
      hfree w _ (by simp [hc.2]) (by rcases hlxy with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [hc.1, hc.2])
    rw [congrFun hv (c, β), congrFun hv' (c, β), copyCrossings_mulVec,
      if_neg (by simp [hc.1, hc.2]), hΛ]
    cases β <;> simp [crossingBlocks_mulVec_true, crossingBlocks_mulVec_false, hw]

omit [Fintype C] in
/-- The six values of the exchange of a triangle. -/
theorem triangleSwap_passages {x y z : C} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    triangleSwap x y z (x, true) = (y, true) ∧ triangleSwap x y z (y, true) = (x, true) ∧
      triangleSwap x y z (x, false) = (z, true) ∧ triangleSwap x y z (z, true) = (x, false) ∧
      triangleSwap x y z (y, false) = (z, false) ∧ triangleSwap x y z (z, false) = (y, false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [triangleSwap, Equiv.swap_apply_def, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]


/-- The inner system of a triangle is triangular: top, middle, bottom. -/
theorem det_innerMatrix_triangle (a b : Rˣ) {G : GaussCode C} {x y z : C} {dT dM dB : Bool}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {fT fM fB : C × Bool}
    (hfT : fT = if dT then (y, true) else (x, true))
    (hfM : fM = if dM then (z, true) else (x, false))
    (hfB : fB = if dB then (z, false) else (y, false))
    (sT : G.nxt fT = triangleSwap x y z fT) (sM : G.nxt fM = triangleSwap x y z fM)
    (sB : G.nxt fB = triangleSwap x y z fB) {M : Matrix (C × Bool) (C × Bool) R}
    (hM' : M = (crossingBlocks a b G.sgn).submatrix (triangleSwap x y z) (triangleSwap x y z) ∨
      M = crossingBlocks a b G.sgn) :
    (1 - innerMatrix G.nxt {fT, fM, fB} M).det = 1 := by
  obtain ⟨tx, ty, mx, mz, by', bz⟩ := triangleSwap_passages hxy hxz hyz
  have hττ : ∀ q, triangleSwap x y z (triangleSwap x y z q) = q := fun q => by
    nth_rw 1 [← triangleSwap_inv hxy hxz hyz]; exact Equiv.symm_apply_apply _ q
  set τ := triangleSwap x y z
  set Λ := crossingBlocks a b G.sgn with hΛ
  have hnz : ∀ p r, Λ p r ≠ 0 → p.1 = r.1 ∧ (p.2 = true → r.2 = true) := by
    intro p r hne
    refine ⟨by_contra fun hc => hne (crossingBlocks_of_ne a b G.sgn hc), fun hp => ?_⟩
    by_contra hr
    simp [hΛ, crossingBlocks, hp, hr] at hne
  obtain ⟨hTM, hTB, hMB⟩ : fT ≠ fM ∧ fT ≠ fB ∧ fM ≠ fB := by
    refine ⟨?_, ?_, ?_⟩ <;> cases dT <;> cases dM <;> cases dB <;>
      simp [hfT, hfM, hfB, hxy, hxz, hyz, hxy.symm, hyz.symm]
  let rank : C × Bool → ℕ := fun p =>
    if p = fT then 3 else if p = fM then 2 else if p = fB then 1 else 0
  refine det_one_sub_innerMatrix_eq_one rank fun p k hk hne => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  have hσk : G.nxt k = τ k := by rcases hk with rfl | rfl | rfl <;> assumption
  rw [hσk] at hne
  have hq : (p.1 = (τ k).1 ∧ (p.2 = true → (τ k).2 = true)) ∨
      ((τ p).1 = k.1 ∧ ((τ p).2 = true → k.2 = true)) := by
    rcases hM' with rfl | rfl
    · rw [submatrix_apply, hττ] at hne
      exact Or.inr (hnz _ _ hne)
    · exact Or.inl (hnz _ _ hne)
  clear hne hM' hσk sT sM sB
  by_cases h1 : p = fT
  · exfalso
    subst h1
    rcases hk with rfl | rfl | rfl <;> cases dT <;> cases dM <;> cases dB <;>
      simp [hfT, hfM, hfB, tx, ty, mx, mz, by', bz, hxy, hxz, hyz, hxy.symm] at hq
  by_cases h2 : p = fM
  · subst h2
    rcases hk with rfl | rfl | rfl
    · simp [rank, h1]
    all_goals
      exfalso
      cases dT <;> cases dM <;> cases dB <;>
        simp [hfM, hfB, mx, mz, by', bz, hxy, hxz, hxz.symm, hyz.symm] at hq
  by_cases h3 : p = fB
  · subst h3
    rcases hk with rfl | rfl | rfl
    · simp [rank, h1, h2]
    · simp [rank, h1, h2, hTM.symm]
    · exfalso
      cases dB <;> simp [hfB, by', bz, hyz, hyz.symm] at hq
  rcases hk with rfl | rfl | rfl <;> simp [rank, h1, h2, h3, hTM.symm, hTB.symm, hMB.symm]

/-- The values that leave a triangle at its corners are the same before and after its move. -/
theorem exits_triangle (a b : Rˣ) {G : GaussCode C} {x y z : C} {dT dM dB : Bool}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hsy : (G.sgn x != G.sgn y) = (dM != dB)) (hsz : (G.sgn x != G.sgn z) = (dT != dB))
    {fT fM fB : C × Bool}
    (hfT : fT = if dT then (y, true) else (x, true))
    (hfM : fM = if dM then (z, true) else (x, false))
    (hfB : fB = if dB then (z, false) else (y, false))
    (sT : G.nxt fT = triangleSwap x y z fT) (sM : G.nxt fM = triangleSwap x y z fM)
    (sB : G.nxt fB = triangleSwap x y z fB) {u v v' : C × Bool → R}
    (hv : v = (crossingBlocks a b G.sgn).submatrix (triangleSwap x y z) (triangleSwap x y z) *ᵥ
      innerInput G.nxt {fT, fM, fB} v u)
    (hv' : v' = crossingBlocks a b G.sgn *ᵥ innerInput G.nxt {fT, fM, fB} v' u)
    {c : C} {β : Bool} (hc : c = x ∨ c = y ∨ c = z) (hp : (c, β) ∉ ({fT, fM, fB} : Finset _)) :
    v (c, β) = v' (c, β) := by
  obtain ⟨tx, ty, mx, mz, by', bz⟩ := triangleSwap_passages hxy hxz hyz
  set τ := triangleSwap x y z with hτ
  set I : Finset (C × Bool) := {fT, fM, fB} with hI
  have hmul : ∀ w p, ((crossingBlocks a b G.sgn).submatrix τ τ *ᵥ w) p =
      (crossingBlocks a b G.sgn *ᵥ (w ∘ τ)) (τ p) := fun w p => by
    have hsymm : (τ.symm : C × Bool → C × Bool) = τ := by
      funext q; exact DFunLike.congr_fun (triangleSwap_inv hxy hxz hyz) q
    rw [submatrix_mulVec_equiv, Function.comp_apply, hsymm]
  have hfree : ∀ (w : C × Bool → R) r, r ≠ τ fT → r ≠ τ fM → r ≠ τ fB →
      innerInput G.nxt I w u r = u r := fun w r h₁ h₂ h₃ => innerInput_free _ _ _ fun k hk => by
    simp only [hI, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · rw [sT]; exact h₁.symm
    · rw [sM]; exact h₂.symm
    · rw [sB]; exact h₃.symm
  have hTw : ∀ w, innerInput G.nxt I w u (τ fT) = w fT := fun w =>
    innerInput_head _ _ _ (by simp [hI]) sT
  have hMw : ∀ w, innerInput G.nxt I w u (τ fM) = w fM := fun w =>
    innerInput_head _ _ _ (by simp [hI]) sM
  have hBw : ∀ w, innerInput G.nxt I w u (τ fB) = w fB := fun w =>
    innerInput_head _ _ _ (by simp [hI]) sB
  obtain ⟨uT, uM, uB⟩ : (∀ w, innerInput G.nxt I w u fT = u fT) ∧
      (∀ w, innerInput G.nxt I w u fM = u fM) ∧ (∀ w, innerInput G.nxt I w u fB = u fB) := by
    refine ⟨fun w => ?_, fun w => ?_, fun w => ?_⟩ <;> refine hfree w _ ?_ ?_ ?_ <;>
      cases dT <;> cases dM <;> cases dB <;>
      simp [hfT, hfM, hfB, tx, ty, mx, mz, by', bz, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]
  have hsy' : G.sgn y = if dM = dB then G.sgn x else !G.sgn x := by
    revert hsy
    cases G.sgn x <;> cases G.sgn y <;> cases dM <;> cases dB <;> simp
  have hsz' : G.sgn z = if dT = dB then G.sgn x else !G.sgn x := by
    revert hsz
    cases G.sgn x <;> cases G.sgn z <;> cases dT <;> cases dB <;> simp
  have e1 := (congrFun hv (x, true)).trans (hmul _ _)
  have e2 := (congrFun hv (x, false)).trans (hmul _ _)
  have e3 := (congrFun hv (y, true)).trans (hmul _ _)
  have e4 := (congrFun hv (y, false)).trans (hmul _ _)
  have e5 := (congrFun hv (z, true)).trans (hmul _ _)
  have e6 := (congrFun hv (z, false)).trans (hmul _ _)
  have e1' := congrFun hv' (x, true)
  have e2' := congrFun hv' (x, false)
  have e3' := congrFun hv' (y, true)
  have e4' := congrFun hv' (y, false)
  have e5' := congrFun hv' (z, true)
  have e6' := congrFun hv' (z, false)
  have ha := signUnit_mul_not a (G.sgn x)
  have hb := signUnit_mul_not b (G.sgn x)
  clear hv hv' hsy hsz hmul hfree sT sM sB
  cases dT <;> cases dM <;> cases dB <;>
    simp only [hfT, hfM, hfB, if_true, if_false, Bool.false_eq_true, tx, ty, mx, mz, by', bz]
      at hTw hMw hBw uT uM uB <;>
    simp only [crossingBlocks_mulVec_true, crossingBlocks_mulVec_false,
      Function.comp_apply, tx, ty, mx, mz, by', bz, hsy', hsz', if_true, if_false,
      Bool.false_eq_true, Bool.true_eq_false, hTw, hMw, hBw, uT, uM, uB]
      at e1 e2 e3 e4 e5 e6 e1' e2' e3' e4' e5' e6' <;>
    rcases hc with rfl | rfl | rfl <;> cases β <;>
    simp [hI, hfT, hfM, hfB, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm] at hp <;>
    simp only [e1, e2, e3, e4, e5, e6, e1', e2', e3', e4', e5', e6'] <;>
    clear * - ha hb <;> grind

omit [Fintype C₀] [DecidableEq C₀] in
/-- A triangle move keeps the determinant. -/
theorem codeAlexander_triangleFlip (a b : Rˣ) {G : GaussCode C} {x y z : C} {dT dM dB : Bool}
    (h : G.IsTriangle x y z dT dM dB) :
    codeAlexander a b (G.triangleFlip x y z) = codeAlexander a b G := by
  obtain ⟨hxy, hxz, hyz, hT, hM, hB, hsy, hsz⟩ := h
  unfold codeAlexander
  refine if_congr Iff.rfl ?_ rfl
  set τ := triangleSwap x y z with hτ
  have hinv : τ⁻¹ = τ := triangleSwap_inv hxy hxz hyz
  have hconj : (G.triangleFlip x y z).nxt = τ * G.nxt * τ⁻¹ := by rw [hinv]; rfl
  change transferDet (G.triangleFlip x y z).nxt (crossingBlocks a b G.sgn) = _
  rw [hconj, transferDet_conj]
  set Λ := crossingBlocks a b G.sgn with hΛ
  obtain ⟨tx, ty, mx, mz, by', bz⟩ := triangleSwap_passages hxy hxz hyz
  have hfix : ∀ c β, c ≠ x → c ≠ y → c ≠ z → τ (c, β) = (c, β) := fun c β h1 h2 h3 => by
    simp [hτ, triangleSwap, Equiv.swap_apply_def, h1, h2, h3]
  set fT : C × Bool := if dT then (y, true) else (x, true) with hfT
  set fM : C × Bool := if dM then (z, true) else (x, false) with hfM
  set fB : C × Bool := if dB then (z, false) else (y, false) with hfB
  obtain ⟨sT, sM, sB⟩ : G.nxt fT = τ fT ∧ G.nxt fM = τ fM ∧ G.nxt fB = τ fB := by
    refine ⟨?_, ?_, ?_⟩
    · cases dT <;> simp_all
    · cases dM <;> simp_all
    · cases dB <;> simp_all
  set I : Finset (C × Bool) := {fT, fM, fB} with hI
  have hd : ∀ M : Matrix (C × Bool) (C × Bool) R, M = Λ.submatrix τ τ ∨ M = Λ →
      (1 - innerMatrix G.nxt I M).det = 1 := fun M =>
    det_innerMatrix_triangle a b hxy hxz hyz hfT hfM hfB sT sM sB
  have key := transferDet_mul_det_of_exits (σ := G.nxt) I (Λ := Λ.submatrix τ τ) (Λ' := Λ)
    (by rw [hd _ (Or.inl rfl)]; exact isUnit_one)
    (by rw [hd _ (Or.inr rfl)]; exact isUnit_one) ?_
  · rwa [hd _ (Or.inl rfl), hd _ (Or.inr rfl), mul_one, mul_one] at key
  intro u v v' hv hv' p hp
  have hmul : ∀ w p, (Λ.submatrix τ τ *ᵥ w) p = (Λ *ᵥ (w ∘ τ)) (τ p) := fun w p => by
    have hsymm : (τ.symm : C × Bool → C × Bool) = τ := by
      funext q; exact DFunLike.congr_fun hinv q
    rw [submatrix_mulVec_equiv, Function.comp_apply, hsymm]
  have hfree : ∀ (w : C × Bool → R) r, r ≠ τ fT → r ≠ τ fM → r ≠ τ fB →
      innerInput G.nxt I w u r = u r := fun w r h₁ h₂ h₃ => innerInput_free _ _ _ fun k hk => by
    simp only [hI, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · rw [sT]; exact h₁.symm
    · rw [sM]; exact h₂.symm
    · rw [sB]; exact h₃.symm
  obtain ⟨c, β⟩ := p
  by_cases hc : c = x ∨ c = y ∨ c = z
  · exact exits_triangle a b hxy hxz hyz hsy hsz hfT hfM hfB sT sM sB hv hv' hc hp
  · simp only [not_or] at hc
    have hw : ∀ (w : C × Bool → R) β', innerInput G.nxt I w u (c, β') = u (c, β') := fun w β' => by
      apply hfree <;> cases dT <;> cases dM <;> cases dB <;> simp_all
    rw [congrFun hv (c, β), congrFun hv' (c, β), hmul, hfix c β hc.1 hc.2.1 hc.2.2]
    cases β <;> simp [hΛ, crossingBlocks_mulVec_true, crossingBlocks_mulVec_false, hw,
      hfix c _ hc.1 hc.2.1 hc.2.2]

end GaussCode

end Reidemeister
