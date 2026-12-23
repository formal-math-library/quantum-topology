/-
Counting the surface left by a surgery against the folded surface.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bordered
import Canon.Lemmas.NormalSurfaces.Knottedness.FlagComponent
import Canon.Lemmas.NormalSurfaces.Knottedness.TwoInvolutions

/-!
# Folded flags against the flags after a surgery

Flags carry an arc `a`, a side `b`, a pairing `c` of some of them and a gluing `g`; a fold is a
flag that is glued to its pair.  The surgery keeps the unpaired flags, with the other end of each
chain of arcs and pairs as arc.  Its Euler characteristic exceeds that of the folded surface
`a, b, g` by an exact amount, counted at the folds and the chains.

## Main definitions

* `Knottedness.IsFolding`: the four involutions.
* `Knottedness.IsFolding.IsChainEnd`: the arc after the surgery.

## Main results

* `Knottedness.IsFolding.four_mul_eulerChar_sub`: the exact difference.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles FlagSurface FlagMove

/-- Joining classes of a smaller partition loses no more classes of its join with another one. -/
theorem card_quotient_add_sup_le {X : Type*} [Finite X] {q r : Setoid X} (s : Setoid X)
    (h : q ≤ r) :
    Nat.card (Quotient r) + Nat.card (Quotient (q ⊔ s)) ≤
      Nat.card (Quotient q) + Nat.card (Quotient (r ⊔ s)) := by
  induction hn : Nat.card (Quotient q) using Nat.strong_induction_on generalizing q with
  | _ n ih =>
    by_cases hrq : r ≤ q
    · rw [le_antisymm h hrq, ← hn, le_antisymm hrq h]
    obtain ⟨u, v, hr, hq⟩ : ∃ u v, r u v ∧ ¬ q u v := by
      by_contra hne
      exact hrq fun {u v} hr => by_contra fun hq => hne ⟨u, v, hr, hq⟩
    have h1 := Setoid.card_quotient_sup_ofPair_of_not_rel q hq
    have h2 : q ⊔ Setoid.ofPair u v ≤ r :=
      sup_le h (Setoid.eqvGen_le (by rintro x y ⟨rfl, rfl⟩; exact hr))
    have h3 := ih _ (by omega) h2 rfl
    have h4 := Setoid.card_quotient_le_sup_ofPair_add_one (q ⊔ s) u v
    rw [sup_right_comm q s] at h4
    omega

/-- **Three involutions without fixed points** have at most half as many closed curves as flags,
and twice as many as components more. -/
theorem numCircles_add_le {X : Type*} [Finite X] {r₀ r₁ r₂ : Perm X} (h₀ : ∀ x, r₀ (r₀ x) = x)
    (h₀' : ∀ x, r₀ x ≠ x) (h₁ : ∀ x, r₁ (r₁ x) = x) (h₁' : ∀ x, r₁ x ≠ x)
    (h₂ : ∀ x, r₂ (r₂ x) = x) (h₂' : ∀ x, r₂ x ≠ x) :
    2 * numCircles r₀ r₁ + 2 * numCircles r₁ r₂ + 2 * numCircles r₀ r₂ ≤
      Nat.card X + 4 * Nat.card (Quotient (flagSetoid r₀ r₁ r₂)) := by
  classical
  obtain ⟨g, hg⟩ := Perm.exists_genus (r₂ * r₁) (r₁ * r₀)
  have hab : r₂ * r₁ * (r₁ * r₀) = r₂ * r₀ := by
    ext φ; simp [h₁]
  rw [hab, card_sameCycle_quotient h₁ h₁' h₂ h₂', card_sameCycle_quotient h₀ h₀' h₁ h₁',
    card_sameCycle_quotient h₀ h₀' h₂ h₂'] at hg
  set R := Perm.SameCycle.setoid (r₂ * r₁) ⊔ Perm.SameCycle.setoid (r₁ * r₀) with hR
  have ha : ∀ {u v : X}, (r₂ * r₁).SameCycle u v → R u v := fun huv =>
    (le_sup_left : Perm.SameCycle.setoid (r₂ * r₁) ≤ R) huv
  have hb : ∀ {u v : X}, (r₁ * r₀).SameCycle u v → R u v := fun huv =>
    (le_sup_right : Perm.SameCycle.setoid (r₁ * r₀) ≤ R) huv
  have h10 : ∀ φ, R (r₁ φ) (r₀ φ) := fun φ => Setoid.symm' R (hb ⟨1, by simp [h₀]⟩)
  have h12 : ∀ φ, R (r₁ φ) (r₂ φ) := fun φ => ha ⟨1, by simp [h₁]⟩
  have hflip : ∀ {u v : X}, R u v → R (r₁ u) (r₁ v) := by
    have : R ≤ Setoid.comap r₁ R := by
      refine sup_le (fun u v huv => ?_) fun u v huv => ?_
      · exact ha ((sameCycle_alpha_iff h₁ h₂ u v).2 huv)
      · exact Setoid.trans' R (h10 u) (Setoid.trans' R
          (hb ((sameCycle_alpha_iff h₀ h₁ u v).2 huv)) (Setoid.symm' R (h10 v)))
    intro u v huv
    exact this huv
  let S : Setoid X := ⟨fun φ ψ => R φ ψ ∨ R (r₁ φ) ψ, fun φ => Or.inl (Setoid.refl' R φ),
    fun {φ ψ} e => e.imp (Setoid.symm' R) fun e =>
      Setoid.symm' R (by simpa [h₁] using hflip e),
    fun {φ ψ χ} e e' => by
      rcases e with e | e <;> rcases e' with e' | e'
      · exact Or.inl (Setoid.trans' R e e')
      · exact Or.inr (Setoid.trans' R (hflip e) e')
      · exact Or.inr (Setoid.trans' R e e')
      · exact Or.inl (Setoid.trans' R (by simpa [h₁] using hflip e) e')⟩
  have hle : flagSetoid r₀ r₁ r₂ ≤ S :=
    flagSetoid_le (fun φ => Or.inr (h10 φ)) (fun φ => Or.inr (Setoid.refl' R _))
      fun φ => Or.inr (h12 φ)
  let f : Bool × Quotient (flagSetoid r₀ r₁ r₂) → Quotient R := fun p =>
    Quotient.mk R (if p.1 then r₁ p.2.out else p.2.out)
  have hf : Function.Surjective f := by
    intro q
    induction q using Quotient.inductionOn with
    | _ ψ =>
      rcases hle (Quotient.mk_out (s := flagSetoid r₀ r₁ r₂) ψ) with e | e
      · exact ⟨(false, Quotient.mk _ ψ), Quotient.sound e⟩
      · exact ⟨(true, Quotient.mk _ ψ), Quotient.sound e⟩
  have := Nat.card_le_card_of_surjective f hf
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at this
  omega

/-- Two commuting involutions, the first without fixed points and never agreeing with the second,
have classes of four points, or of two where the second fixes. -/
theorem four_mul_numCircles {X : Type*} [Finite X] {a g : Perm X} (ha : ∀ x, a (a x) = x)
    (haf : ∀ x, a x ≠ x) (hg : ∀ x, g (g x) = x) (hcomm : ∀ x, a (g x) = g (a x))
    (hne : ∀ x, a x ≠ g x) :
    4 * numCircles a g = Nat.card X + Nat.card {x // g x = x} := by
  classical
  have hb : IsBorderedSurface a a g := ⟨ha, ha, hg, haf, haf, hcomm, hne⟩
  have h1 := numCircles_double_add (a := a) hg ha haf
  have h2 := hb.isFlagSurface_double.card_eq_four_mul
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h2
  omega

/-- Arc, side, pairing and gluing of flags. -/
structure IsFolding {X : Type*} (a b c g : Perm X) : Prop where
  /-- An arc has two ends. -/
  arc_arc : ∀ x, a (a x) = x
  /-- A flag has two sides. -/
  flip_flip : ∀ x, b (b x) = x
  /-- Pairing twice does nothing. -/
  pair_pair : ∀ x, c (c x) = x
  /-- Gluing twice does nothing. -/
  glue_glue : ∀ x, g (g x) = x
  /-- An arc has different ends. -/
  arc_ne : ∀ x, a x ≠ x
  /-- The sides are different. -/
  flip_ne : ∀ x, b x ≠ x
  /-- The gluing follows the arcs. -/
  arc_glue : ∀ x, a (g x) = g (a x)
  /-- The pairs are seen alike from both sides. -/
  pair_flip : ∀ x, c (b x) = b (c x)
  /-- The gluing follows the pairs. -/
  pair_glue : ∀ x, c (g x) = g (c x)
  /-- A pair is not the two sides. -/
  pair_ne_flip : ∀ x, c x ≠ b x
  /-- A pair is not an arc. -/
  pair_ne_arc : ∀ x, c x ≠ a x
  /-- An arc is not glued to itself. -/
  arc_ne_glue : ∀ x, a x ≠ g x
  /-- The other end of a fold is a fold. -/
  fold_arc : ∀ x, c x ≠ x → g x = c x → g (a x) = c (a x)
  /-- Every paired flag reaches a fold round its edge. -/
  exists_fold : ∀ x, c x ≠ x → ∃ y, circleSetoid b g x y ∧ g y = c y

/-- A map that commutes with two involutions and takes no point where either takes it carries no
fixed point of the second within its circle. -/
private theorem not_circleSetoid_apply_of_commute {M : Type*} [Finite M] {a b c : Perm M}
    (ha : ∀ u, a (a u) = u) (hb : ∀ u, b (b u) = u) (hca : ∀ u, c (a u) = a (c u))
    (hcb : ∀ u, c (b u) = b (c u)) (hca' : ∀ u, c u ≠ a u) (hcb' : ∀ u, c u ≠ b u) {x : M}
    (hx : b x = x) : ¬ circleSetoid a b x (c x) := by
  intro hxc
  obtain ⟨k, hk⟩ : ∃ k : ℕ, c x = ((a * b) ^ k) x := by
    obtain ⟨k, hk⟩ := exists_iterate_of_circleSetoid (a := b) (b := a) hb ha
      (circleSetoid_le (circleSetoid_right _ _) (circleSetoid_left _ _) hxc)
    rw [hx, or_self] at hk
    exact ⟨k, by rw [hk, Perm.coe_pow]; rfl⟩
  have hwalk := apply_walk_of_fixed (a := a) (b := b) hb ha hx
  have htrans : ∀ n : ℤ, c (((a * b) ^ n) x) = ((a * b) ^ (n + k)) x := fun n => by
    have hc' : Commute c (a * b) := by
      refine Equiv.ext fun u => ?_
      simp only [Perm.mul_apply, hca, hcb]
    rw [zpow_add, Perm.mul_apply, zpow_natCast, ← hk, ← Perm.mul_apply, ← Perm.mul_apply,
      (hc'.zpow_right n).eq]
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · have h1 := htrans (-(j : ℤ))
    rw [show -(j : ℤ) + ((2 * j : ℕ) : ℤ) = -(-(j : ℤ)) by push_cast; ring,
      ← (hwalk (-(j : ℤ))).1] at h1
    exact hcb' _ h1
  · have h1 := htrans (-(j : ℤ))
    rw [show -(j : ℤ) + ((2 * j + 1 : ℕ) : ℤ) = 1 - -(j : ℤ) by push_cast; ring,
      ← (hwalk (-(j : ℤ))).2] at h1
    exact hca' _ h1

section CutAtFolds

variable {M : Type*} {b g c k : Perm M}

/-- A gluing cut at the points where it is the pairing. -/
private theorem exists_cut_at_folds (hgg : ∀ z, g (g z) = z) (hcg : ∀ z, c (g z) = g (c z)) :
    ∃ k : Perm M, (∀ z, g z = c z → k z = z) ∧ (∀ z, ¬ g z = c z → k z = g z) ∧
      (∀ z, k (k z) = z) ∧ ∀ z, c (k z) = k (c z) := by
  classical
  let k : M → M := fun z => if g z = c z then z else g z
  have hk : Function.Involutive k := fun z => by
    by_cases hz : g z = c z
    · simp [k, hz]
    · have : ¬ g (g z) = c (g z) := fun e => hz (by rw [hgg, hcg] at e; conv_lhs => rw [e, hgg])
      simp only [k, if_neg hz]
      rw [if_neg this, hgg]
  refine ⟨hk.toPerm k, fun z hz => if_pos hz, fun z hz => if_neg hz, hk, fun z => ?_⟩
  have hz' : g (c z) = c (c z) ↔ g z = c z := by
    rw [← hcg]
    exact c.injective.eq_iff
  show c (k z) = k (c z)
  simp only [k]
  rw [apply_ite c, hcg]
  exact if_congr hz'.symm rfl rfl

/-- Maps that commute with both involutions carry circles to circles. -/
private theorem circleSetoid_le_comap_of_commute (hcb : ∀ z, c (b z) = b (c z))
    (hck : ∀ z, c (k z) = k (c z)) : circleSetoid b k ≤ (circleSetoid b k).comap c :=
  circleSetoid_le (fun z => by
      show circleSetoid b k (c z) (c (b z))
      rw [hcb]
      exact circleSetoid_left _ _ _)
    fun z => by
      show circleSetoid b k (c z) (c (k z))
      rw [hck]
      exact circleSetoid_right _ _ _

/-- Cutting at the folds leaves each circle with a fixed point, if a fold lies on it. -/
private theorem exists_fixed_of_fold (hcg : ∀ z, c (g z) = g (c z))
    (hk₁ : ∀ z, g z = c z → k z = z) (hk₂ : ∀ z, ¬ g z = c z → k z = g z)
    (hfold : ∀ z, ∃ y, circleSetoid b g z y ∧ g y = c y) (z : M) :
    ∃ y, circleSetoid b k z y ∧ k y = y := by
  let P := circleSetoid b k
  have key : circleSetoid b g ≤ Setoid.ker fun z => ∃ y, P z y ∧ k y = y := by
    refine circleSetoid_le (fun z => propext ?_) fun z => propext ?_
    · exact ⟨fun ⟨y, hy, hy'⟩ =>
          ⟨y, Setoid.trans' P (Setoid.symm' P (circleSetoid_left _ _ z)) hy, hy'⟩,
        fun ⟨y, hy, hy'⟩ => ⟨y, Setoid.trans' P (circleSetoid_left _ _ z) hy, hy'⟩⟩
    · by_cases hz : g z = c z
      · have hz' : g (g z) = c (g z) := by rw [hcg, ← hz]
        exact ⟨fun _ => ⟨g z, Setoid.refl' P _, hk₁ _ hz'⟩,
          fun _ => ⟨z, Setoid.refl' P _, hk₁ z hz⟩⟩
      · have hP : P z (g z) := hk₂ z hz ▸ circleSetoid_right b k z
        exact ⟨fun ⟨y, hy, hy'⟩ => ⟨y, Setoid.trans' P (Setoid.symm' P hP) hy, hy'⟩,
          fun ⟨y, hy, hy'⟩ => ⟨y, Setoid.trans' P hP hy, hy'⟩⟩
  obtain ⟨y, hzy, hyf⟩ := hfold z
  exact cast (key hzy).symm ⟨y, Setoid.refl' P _, hk₁ y hyf⟩

/-- Cut at the folds, each circle falls into two classes, which the pairing exchanges. -/
private theorem card_classes_cut_at_folds [Finite M] (hcc : ∀ z, c (c z) = z)
    (hcb : ∀ z, c (b z) = b (c z)) (hcg : ∀ z, c (g z) = g (c z))
    (hk₁ : ∀ z, g z = c z → k z = z) (hk₂ : ∀ z, ¬ g z = c z → k z = g z)
    (hck : ∀ z, c (k z) = k (c z))
    (hfold : ∀ z, ∃ y, circleSetoid b g z y ∧ g y = c y)
    (hsep : ∀ z, ¬ circleSetoid b k z (c z)) :
    Nat.card (Quotient (circleSetoid b k)) = 2 * numCircles b g := by
  classical
  let P := circleSetoid b k
  have hcP : ∀ {u v}, P u v → P (c u) (c v) := fun {u v} huv =>
    (circleSetoid_le_comap_of_commute hcb hck : P ≤ P.comap c) huv
  let big : Setoid M := ⟨fun u v => P u v ∨ P (c u) v, fun u => Or.inl (Setoid.refl' P u),
    fun {u v} e' => e'.imp (Setoid.symm' P) fun e' => by
      have := Setoid.symm' P (hcP e')
      rwa [hcc] at this,
    fun {u v w} e₁ e₂ => by
      rcases e₁ with e₁ | e₁ <;> rcases e₂ with e₂ | e₂
      · exact Or.inl (Setoid.trans' P e₁ e₂)
      · exact Or.inr (Setoid.trans' P (hcP e₁) e₂)
      · exact Or.inr (Setoid.trans' P e₁ e₂)
      · have := hcP e₁
        rw [hcc] at this
        exact Or.inl (Setoid.trans' P this e₂)⟩
  have hbg : circleSetoid b g ≤ big := circleSetoid_le (fun z => Or.inl (circleSetoid_left _ _ z))
    fun z => by
      by_cases hz : g z = c z
      · exact Or.inr (by rw [hz])
      · exact Or.inl (hk₂ z hz ▸ circleSetoid_right b k z)
  have hPbg : P ≤ circleSetoid b g :=
    circleSetoid_le (fun z => circleSetoid_left _ _ z) fun z => by
      by_cases hz : g z = c z
      · rw [hk₁ z hz]
      · rw [hk₂ z hz]
        exact circleSetoid_right _ _ z
  have hcbg : ∀ z, circleSetoid b g z (c z) := fun z => by
    obtain ⟨y, hzy, hyf⟩ := hfold z
    have : circleSetoid b g ≤ (circleSetoid b g).comap c :=
      circleSetoid_le_comap_of_commute hcb hcg
    exact Setoid.trans' _ hzy (Setoid.trans' _ (hyf ▸ circleSetoid_right b g y)
      (Setoid.symm' _ (this hzy)))
  let f : Quotient P → Quotient (circleSetoid b g) := Quotient.map' id fun u v huv => hPbg huv
  have := Fintype.ofFinite M
  rw [numCircles, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) fun _ _ => Finset.mem_univ _,
    Finset.sum_congr rfl (g := fun _ => 2) fun q _ => ?_, Finset.sum_const, smul_eq_mul,
    Finset.card_univ, mul_comm]
  induction q using Quotient.inductionOn with
  | _ z =>
    refine Finset.card_eq_two.2 ⟨Quotient.mk P z, Quotient.mk P (c z),
      fun e' => hsep z (Quotient.exact e'), ?_⟩
    ext p
    induction p using Quotient.inductionOn with
    | _ u =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Quotient.eq]
      refine ⟨fun e' => ?_, ?_⟩
      · have hzu : circleSetoid b g z u := Setoid.symm' _ (Quotient.exact e')
        exact (hbg hzu).imp (Setoid.symm' P) (Setoid.symm' P)
      · rintro (e' | e')
        · exact Quotient.sound (hPbg e')
        · exact Quotient.sound (Setoid.trans' _ (hPbg e') (Setoid.symm' _ (hcbg z)))

end CutAtFolds

namespace IsFolding

variable {X : Type*} {a b c g : Perm X} (h : IsFolding a b c g)

include h

/-- The sides of a kept flag are kept. -/
theorem flip_kept (x : X) : c (b x) = b x ↔ c x = x := by
  rw [h.pair_flip]
  exact b.injective.eq_iff

/-- The gluing of a kept flag is kept. -/
theorem glue_kept (x : X) : c (g x) = g x ↔ c x = x := by
  rw [h.pair_glue]
  exact g.injective.eq_iff

omit h in
/-- The sides of the kept flags. -/
noncomputable def keptFlip (h : IsFolding a b c g) : Perm {x // c x = x} :=
  b.subtypePerm h.flip_kept

omit h in
/-- The gluing of the kept flags. -/
noncomputable def keptGlue (h : IsFolding a b c g) : Perm {x // c x = x} :=
  g.subtypePerm h.glue_kept

omit h in
/-- The sides of the paired flags. -/
noncomputable def movedFlip (h : IsFolding a b c g) : Perm {x // c x ≠ x} :=
  b.subtypePerm fun x => not_congr (h.flip_kept x)

omit h in
/-- The gluing of the paired flags. -/
noncomputable def movedGlue (h : IsFolding a b c g) : Perm {x // c x ≠ x} :=
  g.subtypePerm fun x => not_congr (h.glue_kept x)

omit h in
/-- The arc after the surgery: the other kept flag of a chain. -/
structure IsChainEnd (h : IsFolding a b c g) (e : Perm {x // c x = x}) : Prop where
  /-- The other end is another flag. -/
  ne : ∀ x, e x ≠ x
  /-- It ends the chain. -/
  chain : ∀ x, circleSetoid a c x.1 (e x).1
  /-- It is not glued to the first. -/
  ne_glue : ∀ x, e x ≠ h.keptGlue x

variable [Finite X] {e : Perm {x // c x = x}}

/-- A chain has no further kept flag. -/
theorem IsChainEnd.eq_or_eq (he : h.IsChainEnd e) {x y : {x // c x = x}}
    (hxy : circleSetoid a c x.1 y.1) : y = x ∨ y = e x := by
  refine (eq_or_ne y x).imp_right fun hne => ?_
  exact Subtype.ext ((existsUnique_other_fixed h.arc_arc h.arc_ne h.pair_pair x.2).unique
    ⟨fun e => hne (Subtype.ext e), y.2, hxy⟩
    ⟨fun e' => he.ne x (Subtype.ext e'), (e x).2, he.chain x⟩)

/-- The other end of the other end is the flag. -/
theorem IsChainEnd.apply_apply (he : h.IsChainEnd e) (x : {x // c x = x}) : e (e x) = x :=
  (IsChainEnd.eq_or_eq h he (Setoid.symm' _ (he.chain x))).resolve_left
    (fun e' => he.ne x e'.symm) |>.symm

/-- The other end follows the gluing. -/
theorem IsChainEnd.apply_glue (he : h.IsChainEnd e) (x : {x // c x = x}) :
    e (h.keptGlue x) = h.keptGlue (e x) := by
  have hle : circleSetoid a c ≤ (circleSetoid a c).comap g :=
    circleSetoid_le (fun z => by
        show circleSetoid a c (g z) (g (a z))
        rw [← h.arc_glue]
        exact circleSetoid_left a c _)
      fun z => by
        show circleSetoid a c (g z) (g (c z))
        rw [← h.pair_glue]
        exact circleSetoid_right a c _
  exact ((IsChainEnd.eq_or_eq h he (x := h.keptGlue x) (y := h.keptGlue (e x))
    (hle (he.chain x))).resolve_left fun e' => he.ne x (h.keptGlue.injective e')).symm

omit [Finite X] in
/-- The paired flags are carried among themselves. -/
theorem moved_iff (x : X) :
    (c (b x) ≠ b x ↔ c x ≠ x) ∧ (c (g x) ≠ g x ↔ c x ≠ x) ∧ (c (c x) ≠ c x ↔ c x ≠ x) :=
  ⟨not_congr (h.flip_kept x), not_congr (h.glue_kept x),
    ⟨fun hx e => hx (by rw [h.pair_pair, e]),
      fun hx e => hx (by rw [h.pair_pair] at e; exact e.symm)⟩⟩

omit [Finite X] in
/-- A paired flag has a fold among the paired flags round its vertex. -/
private theorem exists_fold_moved (z : {x // c x ≠ x}) :
    ∃ y, circleSetoid h.movedFlip h.movedGlue z y ∧ g y.1 = c y.1 := by
  obtain ⟨y, hy, hyf⟩ := h.exists_fold z.1 z.2
  have hy' : c y ≠ y := by
    have hle : circleSetoid b g ≤ Setoid.ker fun u => c u ≠ u :=
      circleSetoid_le (fun u => propext (h.moved_iff u).1.symm)
        fun u => propext (h.moved_iff u).2.1.symm
    exact cast (hle hy) z.2
  refine ⟨⟨y, hy'⟩, ?_, hyf⟩
  show circleSetoid (b.subtypePerm _) (g.subtypePerm _) z ⟨y, hy'⟩
  rw [FlagMove.circleSetoid_subtypePerm (K := {x | c x ≠ x}) (fun x => (h.moved_iff x).1)
    fun x => (h.moved_iff x).2.1]
  exact hy

/-- **The edges of paired flags**: each has two ends at folds or in the boundary, and stands for
two of them. -/
theorem four_mul_numCircles_paired :
    4 * numCircles h.movedFlip h.movedGlue =
      Nat.card {x // c x ≠ x ∧ (g x = x ∨ g x = c x)} := by
  classical
  let M := {x // c x ≠ x}
  let bM : Perm M := h.movedFlip
  let gM : Perm M := h.movedGlue
  let cM : Perm M := c.subtypePerm (p := fun x => c x ≠ x) fun x => (h.moved_iff x).2.2
  have hcc : ∀ z, cM (cM z) = z := fun z => Subtype.ext (h.pair_pair z.1)
  have hcb : ∀ z, cM (bM z) = bM (cM z) := fun z => Subtype.ext (h.pair_flip z.1)
  have hcg : ∀ z, cM (gM z) = gM (cM z) := fun z => Subtype.ext (h.pair_glue z.1)
  have hgg : ∀ z, gM (gM z) = z := fun z => Subtype.ext (h.glue_glue z.1)
  -- the gluing cut at the folds
  obtain ⟨gc, hgc₁, hgc₂, hgc', hcgc⟩ := exists_cut_at_folds hgg hcg
  have hfix : ∀ z, gc z = z ↔ (gM z = z ∨ gM z = cM z) := fun z => by
    by_cases hz : gM z = cM z
    · simp [hgc₁ z hz, hz]
    · rw [hgc₂ z hz, or_iff_left hz]
  have hend := exists_fixed_of_fold hcg hgc₁ hgc₂ (b := bM) fun z => by
    obtain ⟨y, hy, hyf⟩ := h.exists_fold_moved z
    exact ⟨y, hy, Subtype.ext hyf⟩
  let P := circleSetoid bM gc
  have hcP : ∀ {u v}, P u v → P (cM u) (cM v) := fun {u v} huv =>
    (circleSetoid_le_comap_of_commute hcb hcgc : P ≤ P.comap cM) huv
  -- pairing carries no class to itself
  have hsep : ∀ z, ¬ P z (cM z) := by
    intro z hz
    obtain ⟨x, hzx, hx⟩ := hend z
    have hxc : P x (cM x) := Setoid.trans' P (Setoid.symm' P hzx)
      (Setoid.trans' P hz (hcP hzx))
    refine not_circleSetoid_apply_of_commute (fun u => Subtype.ext (h.flip_flip u.1))
      hgc' hcb hcgc (fun u e' => h.pair_ne_flip _ (congrArg Subtype.val e'))
      (fun u e' => ?_) hx hxc
    by_cases hu : gM u = cM u
    · rw [hgc₁ u hu] at e'
      exact u.2 (congrArg Subtype.val e')
    · rw [hgc₂ u hu] at e'
      exact hu e'.symm
  -- two classes for each edge
  have hpaths : 2 * Nat.card (Quotient P) = Nat.card {z // gc z = z} := by
    rw [← two_mul_card_fixed_classes (a := bM) (b := gc) (fun u => Subtype.ext (h.flip_flip u.1))
      (fun u e' => h.flip_ne u.1 (congrArg Subtype.val e')) hgc']
    congr 1
    refine (Nat.card_congr (Equiv.subtypeUnivEquiv fun q => ?_)).symm
    induction q using Quotient.inductionOn with
    | _ z =>
      obtain ⟨y, hy, hy'⟩ := hend z
      exact ⟨y, hy', Quotient.sound (Setoid.symm' P hy)⟩
  have htwo : Nat.card (Quotient P) = 2 * numCircles bM gM :=
    card_classes_cut_at_folds hcc hcb hcg hgc₁ hgc₂ hcgc (fun z => by
      obtain ⟨y, hy, hyf⟩ := h.exists_fold_moved z
      exact ⟨y, hy, Subtype.ext hyf⟩) hsep
  have hcard : Nat.card {z // gc z = z} = Nat.card {x // c x ≠ x ∧ (g x = x ∨ g x = c x)} := by
    rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun x => c x ≠ x)
      fun x => g x = x ∨ g x = c x)]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun z => ?_)
    rw [hfix]
    exact or_congr Subtype.ext_iff Subtype.ext_iff
  change 4 * numCircles bM gM = _
  omega

/-- **The exact difference of the Euler characteristics.** -/
theorem four_mul_eulerChar_sub (he : h.IsChainEnd e) :
    4 * (FlagSurface.eulerChar e h.keptFlip h.keptGlue - FlagSurface.eulerChar a b g) =
      (Nat.card {x // c x ≠ x} : ℤ) - Nat.card {x // c x ≠ x ∧ g x = c x} +
        4 * ((numCircles e h.keptFlip : ℤ) - numCircles a b) := by
  classical
  have := Fintype.ofFinite X
  have hv := FlagMove.numCircles_eq_add (K := {x | c x = x}) h.flip_kept h.glue_kept
  have hE := four_mul_numCircles h.arc_arc h.arc_ne h.glue_glue h.arc_glue h.arc_ne_glue
  have hE' := four_mul_numCircles (IsChainEnd.apply_apply h he) he.ne
    (fun x => Subtype.ext (h.glue_glue x.1)) (IsChainEnd.apply_glue h he) he.ne_glue
  have hpair := h.four_mul_numCircles_paired
  have hv' : numCircles b g = numCircles h.keptFlip h.keptGlue +
      numCircles h.movedFlip h.movedGlue := hv
  have hfixK : Nat.card {x // h.keptGlue x = x} = Nat.card {x // c x = x ∧ g x = x} := by
    rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun x => c x = x)
      fun x => g x = x)]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun z => by simp [keptGlue, Subtype.ext_iff])
  have hsplit : Nat.card {x // g x = x} =
      Nat.card {x // c x = x ∧ g x = x} + Nat.card {x // c x ≠ x ∧ g x = x} := by
    rw [← Nat.card_sum]
    exact Nat.card_congr ((Equiv.sumCompl fun x : {x // g x = x} => c x.1 = x.1).symm.trans
      (Equiv.sumCongr
        ((Equiv.subtypeSubtypeEquivSubtypeInter (fun x => g x = x) fun x => c x = x).trans
          (Equiv.subtypeEquivRight fun _ => and_comm))
        ((Equiv.subtypeSubtypeEquivSubtypeInter (fun x => g x = x) fun x => c x ≠ x).trans
          (Equiv.subtypeEquivRight fun _ => and_comm))))
  have hpair' : Nat.card {x // c x ≠ x ∧ (g x = x ∨ g x = c x)} =
      Nat.card {x // c x ≠ x ∧ g x = x} + Nat.card {x // c x ≠ x ∧ g x = c x} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2
      fun x _ h1 h2 => h1.1 (h2.2.symm.trans h1.2))]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, and_or_left]
  have hX : Nat.card X = Nat.card {x // c x = x} + Nat.card {x // c x ≠ x} := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl fun x : X => c x = x).symm
  unfold FlagSurface.eulerChar
  omega

end IsFolding

end NormalSurfaces.Knottedness
