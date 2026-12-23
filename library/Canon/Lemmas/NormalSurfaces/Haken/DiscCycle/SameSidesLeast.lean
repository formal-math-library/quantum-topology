/-
The twin of a least side lies on the same sides, with as many points.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.DiscRegluing
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.InnerSides
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.LeastColour
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.LiftConnected
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.PointEnds
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.RegluingBound
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.RegluingInfinite
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.Turn
import Canon.Lemmas.NormalSurfaces.Haken.SummandChoice

/-!
# The twin of a least side

In connected least developing coordinates let a finite side of a closed trace curve be least and
have no inner trace, and take the side of the twin curve.  With more points on the latter the
regluing that removes it and copies the least side is lighter.  With as many points the two lie on
the same geometric sides, as otherwise some two twins turn back in this regluing or in the one
with the two sides exchanged.

## Main results

* `NormalSurfaces.Haken.IsLeastDeveloping.sameSides_of_isLeastSide`: the twin of a least side.
-/

open Equiv NormalSurface TetrahedralGluing FlagSurface

namespace NormalSurfaces.Haken

/-- A regluing with the layers exchanged and turned round ends where the other ends. -/
private theorem exchange_ends {τ : Type} {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ}
    {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} {N : Naming g hx}
    {u : τ → Fin 4 → ZMod 2} {R R' : N.Regluing u}
    (hswap : ∀ l (r : CellFlag x × ℕ), N.IsRegion r.1 r.2 → R'.mem l r = !R.mem (!l) r) :
    (∀ l r, N.IsTrace r.1 r.2 → jumpsIn (R.mem l) r → jumpsIn (R'.mem (!l)) r) ∧
      ∀ r, R.IsLastEnd r → R'.IsLastEnd r := by
  have hjump : ∀ l r, N.IsTrace r.1 r.2 → jumpsIn (R.mem l) r → jumpsIn (R'.mem (!l)) r :=
    fun l r hr h e => h (by
      rw [hswap _ r hr.isRegion.1, hswap _ (r.1, r.2 + 1) hr.isRegion.2, Bool.not_not] at e
      exact Bool.not_inj e)
  refine ⟨hjump, fun r hr => ?_⟩
  have htr := Naming.isTrace_of_crossesSide (a := 1) (b := 2) hr.1
  obtain ⟨ℓ₁, h₁⟩ := hr.2.1
  refine ⟨hr.1, ⟨!ℓ₁, hjump ℓ₁ r htr h₁⟩, fun h l hc hj => hr.2.2 h (!l) hc fun e => hj ?_⟩
  have ht := Naming.isTrace_of_crossesSide (a := 1) (b := 2) hc
  rw [hswap _ (r.1, h) ht.isRegion.1, hswap _ (r.1, h + 1) ht.isRegion.2, e]

namespace IsLeastDeveloping

variable {n : ℕ} {G : Type} [Group G] {g : TetrahedralGluing (Fin n)} {κ : Fin n × Fin 4 → G}
  {x : Fin n × Fin 10 → ℕ}

variable (hx : IsLeastDeveloping g κ x) (hκ : IsEdgePlaced g κ)
  (hcon : g.IsConnectedCoordinates x) (hG : ∀ a : G, a * a = 1 → a = 1)
  (hexact : ∀ c : Fin n × G → Fin 4 → Fin 4 → ZMod 2,
    IsEdgeCocycle (liftGluing g κ hκ.mul_partner) c →
      IsExactCocycle (liftGluing g κ hκ.mul_partner) c)
  (hint : ∀ c : Fin n → Fin 4 → Fin 4 → ℤ, IsEdgeCocycle g c → IsExactCocycle g c)
include hx hκ hcon hG hexact hint

variable {N : Naming g hx.matching} {u : Fin n → Fin 4 → ZMod 2}

omit hexact in
/-- A regluing with as many points does not turn back. -/
private theorem not_turn (hu : IsVertexColour g x u) (R : N.Regluing u)
    (hT : (R.lift hκ.mul_partner).IsTight)
    (hkept : ∃ r, N.IsRegion r.1 r.2 ∧ R.mem false r = true)
    (hcard : Nat.card R.Node = Nat.card (CellFlag x)) {p : CellFlag x × ℕ} {ℓ ℓ' : Bool}
    (hp : R.IsLastEnd p) (hp' : R.IsLastEnd (N.twin p)) (hl : jumpsIn (R.mem ℓ) p)
    (hl' : jumpsIn (R.mem ℓ') (N.twin p))
    {t : Bool} (ht : N.IsToward 2 p t) (hflip : R.flip = false)
    (hpres : R.mem ℓ (traceSide p t) = true) : False := by
  have htr : N.IsTrace p.1 p.2 := Naming.isTrace_of_crossesSide (a := 1) (b := 2) hp.1
  have hs := (hp.isToward_presentSide hl).2 ((hp.mem_point ℓ ht).trans hpres)
  have hs' := (hp'.isToward_presentSide hl').2
    (((hp'.mem_point ℓ' ((N.isToward_twin 2 htr t).2 ht)).trans
      (R.mem_toward_twin hflip htr hl hl' t)).trans hpres)
  obtain ⟨e, he⟩ := R.exists_isPairing
  obtain ⟨m, -, -, hm⟩ := he.exists_turn hp hp' hl hl' hs hs'
  have h := (R.card_le_node hx hκ hcon hG hint hu he hT hkept).2 ⟨m, hm⟩
  omega

variable {p : CellFlag (liftCoordinates G x) × ℕ}
  {f f₂ : CellFlag (liftCoordinates G x) × ℕ → Bool}
  (hp : (N.lift hκ.mul_partner).IsTrace p.1 p.2)
  (hf : (N.lift hκ.mul_partner).IsFiniteSide ((N.lift hκ.mul_partner).traceClass p) f)
  (hin : (N.lift hκ.mul_partner).HasNoInner f)
  (hf₂ : (N.lift hκ.mul_partner).IsFiniteSide
    ((N.lift hκ.mul_partner).traceClass ((N.lift hκ.mul_partner).twin p)) f₂)
include hp hf hin hf₂

omit hint in
/-- A regluing of the two sides, which copies the first and removes the second. -/
private theorem exists_regluing (hu : IsVertexColour g x u) (straight j : Bool)
    (hj : f (traceSide p j) = true)
    (hj₂ : f₂ (traceSide ((N.lift hκ.mul_partner).twin p) (j ^^ straight)) = true) :
    ∃ R : N.Regluing u, R.flip = straight ∧ (R.lift hκ.mul_partner).IsTight ∧
      jumpsIn (R.mem true) (flagBelow p.1, p.2) ∧
      (∀ q, (N.lift hκ.mul_partner).traceSetoid p q →
        jumpsIn (R.mem true) (flagBelow q.1, q.2)) ∧
      (∀ r : CellFlag (liftCoordinates G x) × ℕ, (N.lift hκ.mul_partner).IsRegion r.1 r.2 →
        ((R.mem true (flagBelow r.1, r.2) = true ↔ ∃ k, f (translateRegion k r) = true) ∧
        (R.mem false (flagBelow r.1, r.2) = true ↔ ∀ k, f₂ (translateRegion k r) = false))) ∧
      ∃ s : ℕ, 0 < s ∧ (Nat.card R.Node : ℤ) * s = Nat.card (CellFlag x) * s +
        (Nat.card {φ // (N.lift hκ.mul_partner).chosenAt f 2 φ = true} : ℕ) -
        (Nat.card {φ // (N.lift hκ.mul_partner).chosenAt f₂ 2 φ = true} : ℕ) := by
  have hinf := hx.infinite_class_lift hκ hG hcon
  have hnt := N.not_traceSetoid_translate_twin hκ.mul_partner hG hp (hf.finite_traceClass hp)
    (hf.not_traceSetoid_twin hexact hp)
  have hout : ∀ k i,
      f (traceSide (translateRegion k ((N.lift hκ.mul_partner).twin p)) i) = false := fun k =>
    hin.traceSide_eq_false hf ((N.isTrace_translate hκ.mul_partner k _).2
      ((N.lift hκ.mul_partner).isTrace_twin hp)) (hnt k)
  obtain ⟨R, hflip, hT, hmem, hs⟩ := Naming.exists_discRegluing hκ.mul_partner hinf
    hexact hG hu hp hf hf₂ hout straight j hj hj₂
  obtain ⟨i, hi, hi'⟩ := hf.exists_traceSide hp
  have hjump : ∀ q, (N.lift hκ.mul_partner).traceSetoid p q →
      jumpsIn (R.mem true) (flagBelow q.1, q.2) := fun q hpq => by
    have hq := ((N.lift hκ.mul_partner).isTrace_iff_of_traceSetoid hpq).1 hp
    rw [jumpsIn_iff _ _ i]
    have h₁ : R.mem true (traceSide (flagBelow q.1, q.2) i) = true :=
      (hmem _ ((N.lift hκ.mul_partner).isRegion_traceSide hq i)).1.2 ⟨1, by
        rw [translateRegion_one,
          ← hf.patch _ _ ((N.lift hκ.mul_partner).patchSetoid_traceSide hpq i)]
        exact hi⟩
    have h₂ : R.mem true (traceSide (flagBelow q.1, q.2) (!i)) = false := by
      rw [Bool.eq_false_iff]
      intro h
      obtain ⟨k, hk⟩ := (hmem _ ((N.lift hκ.mul_partner).isRegion_traceSide hq (!i))).1.1 h
      exact Bool.noConfusion ((hin.translate_eq_false hp hf hpq hi' k).symm.trans hk)
    rw [h₁, h₂]
    decide
  exact ⟨R, hflip, hT, hjump p (Setoid.refl' _ _), hjump, hmem, hs⟩

/-- **Folded sides with as many points are impossible.** -/
private theorem not_fold (hu : IsVertexColour g x u)
    (heq : Nat.card {φ // (N.lift hκ.mul_partner).chosenAt f 2 φ = true} =
      Nat.card {φ // (N.lift hκ.mul_partner).chosenAt f₂ 2 φ = true})
    {j : Bool} (hj : f (traceSide p j) = true)
    (hj₂ : f₂ (traceSide ((N.lift hκ.mul_partner).twin p) j) = true) : False := by
  have hinf := hx.infinite_class_lift hκ hG hcon
  have ht := (N.lift hκ.mul_partner).isTrace_twin hp
  obtain ⟨R, hflip, hT, hjump₀, hjump, hmem, s, hs, hcard⟩ :=
    exists_regluing hx hκ hcon hG hexact hp hf hin hf₂ hu false j hj (by rwa [Bool.xor_false])
  have hnode : Nat.card R.Node = Nat.card (CellFlag x) :=
    Nat.eq_of_mul_eq_mul_right hs (by rw [heq] at hcard; zify; omega)
  have hkept := R.exists_kept_region hT (p := (flagBelow p.1, p.2))
    ((N.isTrace_lift hκ.mul_partner p.1 p.2).1 hp) hjump₀
  -- a trace of the curve between an arc and a point
  obtain ⟨q, hpq, hcross⟩ : ∃ q, (N.lift hκ.mul_partner).traceSetoid p q ∧
      CrossesSide q.1 (N.lift hκ.mul_partner).arc (N.lift hκ.mul_partner).point q.2 := by
    by_contra hnone
    simp only [not_exists, not_and] at hnone
    exact Bool.self_ne_not j (hf.eq_not_of_noPoint hp hexact hinf hf₂ hnone hj hj₂)
  obtain ⟨p', hend, hend'⟩ := R.exists_lastEnds (p₀ := (flagBelow q.1, q.2))
    ((N.crossesSide_lift hκ.mul_partner 1 2 q.1 q.2).1 hcross) (hjump q hpq)
  obtain ⟨ℓ, hl⟩ := hend.2.1
  obtain ⟨ℓ', hl'⟩ := hend'.2.1
  have htr' : N.IsTrace p'.1 p'.2 := Naming.isTrace_of_crossesSide (a := 1) (b := 2) hend.1
  have hp' := fun l (t : Bool) (h : N.IsToward 2 p' t) => hend.mem_point l h
  have hp'' := fun l (t : Bool) (h : N.IsToward 2 (N.twin p') t) => hend'.mem_point l h
  obtain ⟨t, htoward⟩ : ∃ t, N.IsToward 2 p' t := by
    by_cases h : N.IsToward 2 p' true
    · exact ⟨true, h⟩
    · exact ⟨false, (N.isToward_not 2 p' true).2 h⟩
  by_cases hpres : R.mem ℓ (traceSide p' t) = true
  · exact not_turn hx hκ hcon hG hint hu R hT hkept hnode hend hend' hl hl' htoward hflip hpres
  rw [Bool.not_eq_true] at hpres
  obtain ⟨φ, hkept₀, hcopy₀⟩ :=
    R.exists_absent_point hflip hT htr' hl hl' htoward hp' hp'' hpres
  -- so no translate of the first side lies in that of the twin
  have hψ : (N.lift hκ.mul_partner).IsRegion (liftFlag φ 1) (flagHeight N.point φ) :=
    (N.isRegion_lift hκ.mul_partner _ _).2 (N.isRegion_flagHeight 2 φ)
  have hpoint : ∀ k : G, flagHeight (N.lift hκ.mul_partner).point (translate k (liftFlag φ 1)) =
      flagHeight N.point φ := fun k => N.flagHeight_names_lift hκ.mul_partner 2 _
  have hmemφ : (R.mem true (φ, flagHeight N.point φ) = true ↔
        ∃ k, f (translateRegion k (liftFlag φ 1, flagHeight N.point φ)) = true) ∧
      (R.mem false (φ, flagHeight N.point φ) = true ↔
        ∀ k, f₂ (translateRegion k (liftFlag φ 1, flagHeight N.point φ)) = false) :=
    hmem (liftFlag φ 1, flagHeight N.point φ) hψ
  obtain ⟨k₀, hk₀⟩ : ∃ k, f₂ (translateRegion k (liftFlag φ 1, flagHeight N.point φ)) = true := by
    by_contra hall
    simp only [not_exists, Bool.not_eq_true] at hall
    exact Bool.noConfusion (hkept₀.symm.trans (hmemφ.2.2 hall))
  have hnt := N.not_traceSetoid_translate_twin hκ.mul_partner hG hp (hf.finite_traceClass hp)
    (hf.not_traceSetoid_twin hexact hp)
  have hout₂ : ∀ k i, f₂ (traceSide (translateRegion k
      ((N.lift hκ.mul_partner).twin ((N.lift hκ.mul_partner).twin p))) i) = false := by
    rw [(N.lift hκ.mul_partner).twin_twin hp]
    refine hf.traceSide_eq_false_of_point hp hinf hnt hf₂ heq
      (ψ := translate k₀ (liftFlag φ 1)) ?_ fun k => ?_
    · show f₂ (_, flagHeight (N.lift hκ.mul_partner).point _) = true
      rw [hpoint]
      exact hk₀
    · rw [hpoint]
      show f (translateRegion k (translateRegion k₀ (liftFlag φ 1, flagHeight N.point φ))) = false
      rw [translateRegion_mul, Bool.eq_false_iff]
      exact fun h => Bool.noConfusion (hcopy₀.symm.trans (hmemφ.1.2 ⟨_, h⟩))
  -- the regluing with the sides exchanged turns back
  have hf' : (N.lift hκ.mul_partner).IsFiniteSide ((N.lift hκ.mul_partner).traceClass
      ((N.lift hκ.mul_partner).twin ((N.lift hκ.mul_partner).twin p))) f := by
    rw [(N.lift hκ.mul_partner).twin_twin hp]
    exact hf
  obtain ⟨R', hflip', hT', hmem', s', hs', hcard'⟩ := Naming.exists_discRegluing hκ.mul_partner
    hinf hexact hG hu ht hf₂ hf' hout₂ false j hj₂
    (by rwa [(N.lift hκ.mul_partner).twin_twin hp, Bool.xor_false])
  have hnode' : Nat.card R'.Node = Nat.card (CellFlag x) :=
    Nat.eq_of_mul_eq_mul_right hs' (by rw [heq] at hcard'; zify; omega)
  have hswap : ∀ l (r : CellFlag x × ℕ), N.IsRegion r.1 r.2 → R'.mem l r = !R.mem (!l) r := by
    intro l r hr
    have hχ : (N.lift hκ.mul_partner).IsRegion (liftFlag r.1 (1 : G)) r.2 :=
      (N.isRegion_lift hκ.mul_partner _ r.2).2 hr
    have h := hmem (liftFlag r.1 1, r.2) hχ
    have h' := hmem' (liftFlag r.1 1, r.2) hχ
    change (R.mem true r = true ↔ _) ∧ (R.mem false r = true ↔ _) at h
    change (R'.mem true r = true ↔ _) ∧ (R'.mem false r = true ↔ _) at h'
    cases l
    · rw [Bool.eq_iff_iff, h'.2, Bool.not_false, Bool.not_eq_true', ← Bool.not_eq_true, h.1]
      simp
    · rw [Bool.eq_iff_iff, h'.1, Bool.not_true, Bool.not_eq_true', ← Bool.not_eq_true, h.2]
      simp
  obtain ⟨hjump', hlast⟩ := exchange_ends hswap
  have htw' := N.isTrace_twin htr'
  refine not_turn hx hκ hcon hG hint hu R' hT' ?_ hnode' (hlast _ hend) (hlast _ hend')
    (hjump' ℓ p' htr' hl) (hjump' ℓ' (N.twin p') htw' hl') htoward hflip' ?_
  · refine ⟨(φ, flagHeight N.point φ), N.isRegion_flagHeight 2 φ, ?_⟩
    rw [hswap false (φ, flagHeight N.point φ) (N.isRegion_flagHeight 2 φ), Bool.not_false, hcopy₀]
    rfl
  · rw [hswap _ (traceSide p' t) (N.isRegion_traceSide htr' t), Bool.not_not, hpres]
    rfl

omit hp hf in
/-- **The twin of a least side without inner trace has as many points and lies on the same
sides.** -/
theorem sameSides_of_isLeastSide (hf : (N.lift hκ.mul_partner).IsLeastSide p f) :
    Nat.card {φ // (N.lift hκ.mul_partner).chosenAt f 2 φ = true} =
        Nat.card {φ // (N.lift hκ.mul_partner).chosenAt f₂ 2 φ = true} ∧
      ∀ j, f (traceSide p j) = f₂ (traceSide ((N.lift hκ.mul_partner).twin p) (!j)) := by
  obtain ⟨u, hu⟩ := hx.exists_isVertexColour
  have ht := (N.lift hκ.mul_partner).isTrace_twin hf.isTrace
  obtain ⟨j, hj, hj'⟩ := hf.side.exists_traceSide hf.isTrace
  obtain ⟨i, hi, hi'⟩ := hf₂.exists_traceSide ht
  obtain ⟨R, -, hT, hjump, -, -, s, hs, hcard⟩ := exists_regluing hx hκ hcon hG hexact hf.isTrace
    hf.side hin hf₂ hu (j ^^ i) j hj (by rwa [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor])
  obtain ⟨e, he⟩ := R.exists_isPairing
  have hbound := (R.card_le_node hx hκ hcon hG hint hu he hT
    (R.exists_kept_region hT (p := (flagBelow p.1, p.2))
      ((N.isTrace_lift hκ.mul_partner p.1 p.2).1 hf.isTrace) hjump)).1
  have hle := hf.le _ _ ht hf₂
  simp only [Naming.sideSize, Prod.Lex.toLex_le_toLex] at hle
  have hmul := Nat.mul_le_mul_right s hbound
  zify at hmul
  have heq : Nat.card {φ // (N.lift hκ.mul_partner).chosenAt f 2 φ = true} =
      Nat.card {φ // (N.lift hκ.mul_partner).chosenAt f₂ 2 φ = true} := by
    rcases hle with h | h
    · omega
    · exact h.1
  refine ⟨heq, ?_⟩
  suffices e : i = !j by
    intro t
    rcases Bool.eq_or_eq_not t j with rfl | rfl
    · rw [hj, ← e, hi]
    · rw [hj', Bool.not_not, ← hi', e, Bool.not_not]
  by_contra hfold
  obtain rfl : i = j := (Bool.eq_or_eq_not i j).resolve_right hfold
  exact not_fold hx hκ hcon hG hexact hint hf.isTrace hf.side hin hf₂ hu heq hj hi

end IsLeastDeveloping

end NormalSurfaces.Haken
