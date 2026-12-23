import Canon.Other.Proofs.Lemmas.FactorizationHomology.HalfPlaneTuples
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.DiscLift
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.KeySplit
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternValuePaths

/-!
# Moves near the middle of a leg

A path on which the positions move continuously after its start and stay near given landings goes
to the chain of these jumps. Tuples in which some places are near the middle of one leg and the
others are standard compare in the same way, up to the comparisons of the places near the middle.

## Main results

* `Canon.GluingPattern.patternValue_map_eq_chain`: the value of such a path.
* `Canon.keyList_split_of_nearMiddle`: a doubled place near the middle of a leg lists the blocks.
-/

open CategoryTheory MonoidalCategory Complex Set Topology
open scoped unitInterval

noncomputable section

namespace Canon

/-- The places of index `0` are near the middle of the leg `k`, the others are standard. -/
def IsNearMiddle {r m : ℕ} (ν : Equiv.Perm (Fin (r + 1))) (k : ℕ) (π : Fin m → Fin (r + 1))
    (z : Fin m → ℂ) : Prop :=
  ∀ j, (π j = 0 → |(z j).re - (2 * k + 1 / 2)| < 1 / 2) ∧
    (π j ≠ 0 → z j = (HalfPlaneTuple.standard ν).1 (π j))

section NearMiddle

variable {r m m' : ℕ} {ν : Equiv.Perm (Fin (r + 1))} {k : ℕ} {π : Fin m → Fin (r + 1)}
  {π' : Fin m' → Fin (r + 1)} {z : Fin m → ℂ} {z' : Fin m' → ℂ}

/-- A place near the middle of a leg is on the side of a standard one that the middle is on. -/
theorem lexKey_lt_standard_iff {x : ℂ} (hx : |x.re - (2 * k + 1 / 2)| < 1 / 2) (i : Fin (r + 1)) :
    (lexKey x < lexKey ((HalfPlaneTuple.standard ν).1 i) ↔ 2 * k + 1 ≤ (ν.symm i : ℕ)) ∧
      (lexKey ((HalfPlaneTuple.standard ν).1 i) < lexKey x ↔ (ν.symm i : ℕ) < 2 * k + 1) := by
  have hre : ((HalfPlaneTuple.standard ν).1 i).re = (ν.symm i : ℕ) := by
    simp [HalfPlaneTuple.standard]
  rw [abs_lt] at hx
  rcases le_or_gt (2 * k + 1) (ν.symm i : ℕ) with h | h
  · have h' : ((2 * k + 1 : ℕ) : ℝ) ≤ (ν.symm i : ℕ) := by exact_mod_cast h
    push_cast at h'
    have hlt : lexKey x < lexKey ((HalfPlaneTuple.standard ν).1 i) :=
      lexKey_lt_lexKey.2 (.inl (by linarith))
    exact ⟨iff_of_true hlt h, iff_of_false hlt.not_gt h.not_gt⟩
  · have h' : (((ν.symm i : ℕ) + 1 : ℕ) : ℝ) ≤ (2 * k + 1 : ℕ) := by exact_mod_cast h
    push_cast at h'
    have hlt : lexKey ((HalfPlaneTuple.standard ν).1 i) < lexKey x :=
      lexKey_lt_lexKey.2 (.inl (by linarith))
    exact ⟨iff_of_false hlt.not_gt h.not_ge, iff_of_true hlt h⟩

/-- Comparisons which are not between two places near the middle. -/
theorem IsNearMiddle.lt (hz : IsNearMiddle ν k π z) (hz' : IsNearMiddle ν k π' z') {x y : Fin m}
    {x' y' : Fin m'} (hx : π x = π' x') (hy : π y = π' y') (h : lexKey (z x) < lexKey (z y))
    (hne : π x ≠ 0 ∨ π y ≠ 0) : lexKey (z' x') < lexKey (z' y') := by
  rcases eq_or_ne (π x) 0 with ex | ex
  · have ey := hne.resolve_left (not_not.2 ex)
    rw [(hz y).2 ey] at h
    rw [(hz' y').2 (hy ▸ ey), ← hy]
    exact (lexKey_lt_standard_iff ((hz' x').1 (hx ▸ ex)) _).1.2
      ((lexKey_lt_standard_iff ((hz x).1 ex) _).1.1 h)
  · rw [(hz x).2 ex] at h
    rw [(hz' x').2 (hx ▸ ex), ← hx]
    rcases eq_or_ne (π y) 0 with ey | ey
    · exact (lexKey_lt_standard_iff ((hz' y').1 (hy ▸ ey)) _).2.2
        ((lexKey_lt_standard_iff ((hz y).1 ey) _).2.1 h)
    · rw [(hz y).2 ey] at h
      rwa [(hz' y').2 (hy ▸ ey), ← hy]

/-- Tuples near the middle of one leg with the same comparisons there compare in the same way. -/
theorem IsNearMiddle.lt_imp {z' : Fin m → ℂ} (hz : IsNearMiddle ν k π z)
    (hz' : IsNearMiddle ν k π z')
    (h₀ : ∀ x y, π x = 0 → π y = 0 → lexKey (z x) < lexKey (z y) → lexKey (z' x) < lexKey (z' y))
    (x y : Fin m) (h : lexKey (z x) < lexKey (z y)) : lexKey (z' x) < lexKey (z' y) := by
  by_cases h0 : π x = 0 ∧ π y = 0
  · exact h₀ x y h0.1 h0.2 h
  · exact hz.lt hz' rfl rfl h (not_and_or.1 h0)

/-- A doubled place near the middle of a leg lists the blocks. -/
theorem keyList_split_of_nearMiddle {z : Fin (r + 1) → ℂ} {z' : Fin (r + 2) → ℂ}
    (hz : IsNearMiddle ν k id z) (hz' : IsNearMiddle ν k (Fin.cons 0 id) z')
    (hi : Function.Injective z) (hi' : Function.Injective z') (h : lexKey (z' 0) < lexKey (z' 1)) :
    keyList (fun j => lexKey (z' j)) =
      (keyList fun i => lexKey (z i)).flatMap (DiscTuple.mergeBlocks r) := by
  refine keyList_split (lexKey_injective.comp hi) (lexKey_injective.comp hi') h
    (fun i j hij => hz.lt hz' rfl rfl hij (.inl (Fin.succ_ne_zero i)))
    (fun i hij => ⟨?_, ?_⟩) (fun i hij => ⟨?_, ?_⟩)
  · exact hz.lt hz' rfl rfl hij (.inl (Fin.succ_ne_zero i))
  · exact hz.lt hz' rfl rfl hij (.inl (Fin.succ_ne_zero i))
  · exact hz.lt hz' rfl rfl hij (.inr (Fin.succ_ne_zero i))
  · exact hz.lt hz' rfl rfl hij (.inr (Fin.succ_ne_zero i))

end NearMiddle

namespace ListedMove

universe v u t w

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] {a : Mon A}
  {r : ℕ} {K : Type t} [LinearOrder K] {k k' k'' : Fin r → K}

theorem listMap_trans_eqToIso {L M M' : List (Fin r)} (h : L.Perm M) (e : M = M') :
    listMap a h ≪≫ eqToIso (congrArg (value a) e) = listMap a (e ▸ h : L.Perm M') := by
  subst e
  simp

/-- A braid absorbs one between keys with one list. -/
theorem braid_trans_of_keyList_eq (h : keyList k' = keyList k'') :
    braid a k k' ≪≫ braid a k' k'' = braid a k k'' := by
  rw [braid_eq_eqToIso h]
  exact listMap_trans_eqToIso _ h

/-- A jump absorbs a braid between keys with one list after it. -/
theorem step_trans_of_keyList_eq (Φ : freeModule a ≅ freeModule a) (j : Fin r)
    (h : keyList k' = keyList k'') :
    step Φ k k' j ≪≫ braid a k' k'' = step Φ k k'' j := by
  rw [braid_eq_eqToIso h, step, step, Iso.trans_assoc, Iso.trans_assoc, unfront, unfront,
    listMap_trans_eqToIso _ h]
  rfl

/-- A chain absorbs the identity of its final list. -/
theorem chain_trans_eqToIso {ι : Type w} (J : ι → (freeModule a ≅ freeModule a))
    (place : Fin r → Option ι → K) {t t' : Fin r → K} (h : keyList t = keyList t') :
    ∀ (l : List (Fin r × ι)) (o : Fin r → Option ι),
      chain J place l o t ≪≫ eqToIso (congrArg (value a) h) = chain J place l o t'
  | [], o => by
    rw [chain, chain, ← braid_eq_eqToIso h]
    exact braid_trans_of_keyList_eq h
  | (j, p) :: l, o => by
    rw [chain, chain, Iso.trans_assoc, chain_trans_eqToIso J place h l]

end ListedMove

namespace GluingPattern

open ListedMove

universe v u

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  {a : Mon A} {n r : ℕ} {P : GluingPattern n} {J : Fin n → (freeModule a ≅ freeModule a)}
  (hJ : P.JumpsExchange J)

/-- A path with constant framings, whose positions move continuously after its start and stay near
given landings in one order, goes to the chain of these jumps. -/
theorem patternValue_map_eq_chain {c c' : P.PointFamily r} (p : Path c c')
    (o : Fin r → Option (Fin n)) (ho : ∀ i, P.CanLand c i (o i))
    (hf : ∀ t i, (p t).framing i = c.framing i) (g : Fin r → I → ℂ) (hg : ∀ i, Continuous (g i))
    (hpos : ∀ i t, 0 < t → P.position ((p t).point i) = g i t)
    (hd : ∀ i t, dist (g i t) (P.landing c i (o i)) < 3 / 4)
    (hord : ∀ t, 0 < t → ∀ i j, P.key c' i < P.key c' j → lexKey (g i t) < lexKey (g j t)) :
    (patternValue J hJ r).map (pathHom p) =
      (chain J (P.landKey c) (jumpList o) (fun _ => none) (P.key c')).hom := by
  have harg : ∀ (i : Fin r) (S : Set I), ContinuousOn (fun t => arg ((p t).framing i)) S :=
    fun i S => by simp only [hf]; exact continuousOn_const
  have h₀ : MovesContinuously p (Iic 0) := ⟨fun i => Subsingleton.continuousOn
    (fun x hx y hy => (le_antisymm hx x.2.1).trans (le_antisymm hy y.2.1).symm) _,
    fun i => harg i _⟩
  have h₁ : MovesContinuously p (Ioi 0) :=
    ⟨fun i => (hg i).continuousOn.congr fun t ht => hpos i t ht, fun i => harg i _⟩
  have hord' : ∀ t, 0 < t → P.order (p t) = P.order c' := fun t ht =>
    P.order_eq_order fun i j h => by
      unfold key
      rw [hpos i t ht, hpos j t ht]
      exact hord t ht i j h
  obtain ⟨t, ht, hmem, he⟩ := exists_patternValue_map_eq_moveValue hJ p zero_lt_one h₀ h₁
    (fun t ht => congrArg (fun x => P.order x)
      ((congrArg p (le_antisymm ht t.2.1)).trans p.source)) hord'
  rw [p.source] at hmem
  have hjumps : P.jumps c (p t) = o := funext fun i => jumps_eq hmem (ho i) (by
    rw [hpos i t ht]
    linarith [hd i t, (P.isRadius_radius c).le_quarter])
  have hturns : turns c (p t) = 0 := funext fun i => by
    rw [turns, hf, turnCount_self (c.2.2 i)]
    rfl
  have hk : keyList (P.key (p t)) = keyList (P.key c') := by
    rw [keyList_key, keyList_key, hord' t ht]
  have e₀ : keyValue a (P.key c) = keyValue a (P.key (p 0)) := by rw [p.source]
  rw [pathHom, he e₀ (congrArg (value a) hk)]
  have key : ∀ {x : P.PointFamily r} (_ : x = c) (e : keyValue a (P.key c) = keyValue a (P.key x)),
      eqToHom e ≫ (moveValue J x (p t)).hom = (moveValue J c (p t)).hom := by
    rintro x rfl e
    simp
  rw [← Category.assoc, key p.source e₀, moveValue, hjumps, hturns, turnValue_zero]
  exact (congrArg (· ≫ _) (Category.id_comp _)).trans
    (congrArg Iso.hom (chain_trans_eqToIso J _ hk _ _))

end GluingPattern

end Canon

end
