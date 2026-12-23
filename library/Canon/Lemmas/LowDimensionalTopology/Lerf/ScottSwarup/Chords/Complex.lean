/-
Chords with unlinked translates stay near the orbit.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Chords.Bound
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Chords.Polygon
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Chords.Surgery
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.ExpThin

/-!
# Chords with unlinked translates

A chord with unlinked translates is in a maximal unlinked family, whose regions are triangles with
boundedly many orbits.  Mapped equivariantly into hyperbolic space with straight sides they make
a triangle complex: the arcs beyond the sides of a walk through it are strictly nested, so the
position lemma puts every side, and so the chord, near the orbit.

## Main results

* `LowDimensionalTopology.Lerf.Chords.Family.eqvGen_of_isMaximal`: maximal families are connected.
* `LowDimensionalTopology.Lerf.Chords.exists_segment_bound`: the bound for chords.
-/

open Set MulAction Hyperbolic

noncomputable section

namespace LowDimensionalTopology.Lerf.Chords

section arcs

variable {G V : Type*} [Group G] [MulAction G V] {K : Circle G V}

/-- The arc of an ordered pair. -/
def Circle.arc (K : Circle G V) (p : V × V) : Set V := {z | K.cyc p.1 z p.2}

theorem Circle.arc_smul (g : G) (p : V × V) :
    K.arc (g • p) = (fun z => g⁻¹ • z) ⁻¹' K.arc p := by
  ext z
  show K.cyc (g • p.1) z (g • p.2) ↔ K.cyc p.1 (g⁻¹ • z) p.2
  conv_lhs => rw [← smul_inv_smul g z, K.smul_iff]

theorem Circle.arc_smul_ssubset (g : G) {p q : V × V} (h : K.arc p ⊂ K.arc q) :
    K.arc (g • p) ⊂ K.arc (g • q) := by
  obtain ⟨hsub, z, hz, hz'⟩ := Set.ssubset_iff_exists.1 h
  rw [Circle.arc_smul, Circle.arc_smul]
  refine Set.ssubset_iff_exists.2 ⟨Set.preimage_mono hsub, g • z, ?_, ?_⟩ <;>
    simpa only [Set.mem_preimage, inv_smul_smul]

namespace Family

variable (M : Family K)

/-- Beyond the other two sides of a triangle is less than beyond the third. -/
theorem arc_swap_ssubset {d : M.Dart} (h3 : M.next (M.next (M.next d)) = d) :
    K.arc (M.next d).1.swap ⊂ K.arc d.1 ∧ K.arc (M.next (M.next d)).1.swap ⊂ K.arc d.1 := by
  have hd : (M.next (M.next d)).1.1 = d.1.2 := by
    conv_rhs => rw [← h3]
    rfl
  have hc : K.cyc d.1.1 (M.next d).1.1 d.1.2 := M.cyc_last d
  refine ⟨Set.ssubset_iff_exists.2 ⟨fun z hz => K.trans hz hc, _, hc, ?_⟩,
    Set.ssubset_iff_exists.2 ⟨fun z hz => ?_, _, hc, ?_⟩⟩
  · exact K.not_cyc₂₂
  · change K.cyc (M.next d).1.1 z (M.next (M.next d)).1.1 at hz
    rw [hd] at hz
    exact (Circle.trans_left hc hz).2
  · exact K.not_cyc₁₁

/-- A maximal family is connected. -/
theorem eqvGen_of_isMaximal (L : Cost K) (hmax : M.IsMaximal) (x y : V) :
    Relation.EqvGen M.adj x y := by
  by_contra h
  obtain ⟨a, b, hab, h1, h2⟩ := M.exists_unlinked_of_not_eqvGen L h
  exact hab (.rel _ _ (hmax a b (fun e => hab (e ▸ .refl a)) h1 h2))

end Family

end arcs

/-- A point at the distances of a point of a line from two points of it is that point. -/
theorem eq_of_dist_ends {f : ℝ → UpperHalfSpace} (hf : ∀ s t, dist (f s) (f t) = |s - t|) {u L : ℝ}
    (hu : u ∈ Icc 0 L) {q : UpperHalfSpace} (h0 : dist (f 0) q = u) (hL : dist (f L) q = L - u) :
    f u = q := by
  rcases (hu.1.trans hu.2).eq_or_lt with h | h
  · obtain rfl : u = 0 := le_antisymm (hu.2.trans h.symm.le) hu.1
    exact dist_eq_zero.1 h0
  have e := cosh_dist_isometry_eq hf q u L
  rw [h0, hL, mul_comm (Real.sinh u), ← Real.sinh_add, sub_add_cancel] at e
  have h1 : Real.cosh (dist (f u) q) = 1 := by
    refine mul_left_cancel₀ (Real.sinh_pos_iff.2 h).ne' ?_
    rw [e, mul_one]
  exact dist_eq_zero.1 (not_ne_iff.1 fun hne => (Real.one_lt_cosh.2 hne).ne' h1)

/-- **The lemma on chords.**  One bound serves all circular orders with boundedly many orbits and
labels moving boundedly between neighbours: the segment between the labels of a chord with
unlinked translates is within it of the orbit. -/
theorem exists_segment_bound {G : Type} [Group G] [Group.FG G] [Group.ResiduallyFinite G]
    (φ : G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (o : UpperHalfSpace)
    (htor : ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1) {ε : ℝ} (hε : 0 < ε)
    (hmove : ∀ g : G, g ≠ 1 → ∀ x, ε ≤ dist x (φ g x)) (A : ℝ) (F : ℕ) :
    ∃ D : ℝ, ∀ (V : Type) [MulAction G V] [Infinite V] (K : Circle G V), Cost K →
      (∀ g : G, g ≠ 1 → ∀ x, K.cyc x (g • x) (g • g • x) →
        ∃ v, ∀ m : ℤ, v ≠ g ^ m • x ∧ ¬ K.cyc (g ^ m • x) v (g ^ (m + 1) • x)) →
      Nat.card (orbitRel.Quotient G V) ≤ F → ∀ Ψ : V → G, (∀ g v, Ψ (g • v) = g * Ψ v) →
      (∀ v, dist (φ (Ψ v) o) (φ (Ψ (K.next v)) o) ≤ A) →
      ∀ x y : V, x ≠ y → (∀ g : G, ¬ K.Linked x y (g • x) (g • y)) →
      ∀ f : ℝ → UpperHalfSpace, f 0 = φ (Ψ x) o →
        f (dist (φ (Ψ x) o) (φ (Ψ y) o)) = φ (Ψ y) o →
        (∀ s ∈ Icc 0 (dist (φ (Ψ x) o) (φ (Ψ y) o)),
          ∀ t ∈ Icc 0 (dist (φ (Ψ x) o) (φ (Ψ y) o)), dist (f s) (f t) = |s - t|) →
        ∀ t ∈ Icc 0 (dist (φ (Ψ x) o) (φ (Ψ y) o)), ∃ b : G, dist (f t) (φ b o) ≤ D := by
  let i₁ : MulAction G UpperHalfSpace :=
    { smul := fun g x => φ g x
      one_smul := fun x => by show φ 1 x = x; simp
      mul_smul := fun g h x => by show φ (g * h) x = φ g (φ h x); simp }
  let i₂ : IsIsometricSMul G UpperHalfSpace := ⟨fun g => (φ g).isometry⟩
  set Z : Set UpperHalfSpace := Set.range fun g : G => φ g o with hZ
  obtain ⟨B, hB⟩ := exists_position_bound (G := G) Z hε (δ := 12) (C := √(2 * Real.cosh 12))
    (A := |A|) (by norm_num) (Real.sqrt_nonneg _) (abs_nonneg A) (6 * Group.rank G + 4 * F)
  refine ⟨|A| + |B| + 1, fun V _ _ K L hmid hF Ψ hΨ hA x y hxy hself f hf0 hf1 hf t ht => ?_⟩
  -- a maximal family containing the chord
  have h1 : ∀ a b, (Family.neighbours K).adj a b → ¬ K.Linked x y a b := by
    rintro a b (rfl | rfl) h
    · exact Circle.not_linked_next (Circle.linked_symm h)
    · exact Circle.not_linked_next (Circle.linked_symm (Circle.linked_swap₂.1 h))
  have hbound : ∀ M : Family K, M.numArrows ≤ 6 * Group.rank G + 4 * F := fun M =>
    (M.numArrows_le fun g hg => htor g 2 two_pos hg).trans (by omega)
  obtain ⟨M, hmax, hle⟩ :=
    ((Family.neighbours K).adjoin x y hxy h1 hself).exists_isMaximal hbound
  have hadj : M.adj x y := hle x y (Or.inr ⟨1, Or.inl ⟨one_smul G x, one_smul G y⟩⟩)
  have h3 := M.next_next_next hmid htor (M.eqvGen_of_isMaximal L hmax) hmax
  let P : V → UpperHalfSpace := fun v => φ (Ψ v) o
  have hP : ∀ (g : G) v, P (g • v) = g • P v := fun g v => by
    show φ (Ψ (g • v)) o = φ g (φ (Ψ v) o)
    rw [hΨ, map_mul, IsometryEquiv.mul_apply]
  have hfree : ∀ v, dist (P v) (P (K.next v)) ≤ |A| := fun v => (hA v).trans (le_abs_self A)
  -- points at the distances of a point of the segment from its ends
  have hdist : dist (P x) (f t) = t ∧ dist (P y) (f t) = dist (P x) (P y) - t := by
    refine ⟨?_, ?_⟩
    · show dist (φ (Ψ x) o) (f t) = t
      rw [← hf0, hf _ ⟨le_rfl, dist_nonneg⟩ t ht, zero_sub, abs_neg, abs_of_nonneg ht.1]
    · show dist (φ (Ψ y) o) (f t) = _
      nth_rw 1 [← hf1]
      rw [hf _ ⟨dist_nonneg, le_rfl⟩ t ht, abs_of_nonneg (sub_nonneg.2 ht.2)]
  by_cases hn : y = K.next x ∨ x = K.next y
  · refine ⟨Ψ x, ?_⟩
    show dist (f t) (P x) ≤ _
    rw [dist_comm, hdist.1]
    have : dist (P x) (P y) ≤ |A| := by
      rcases hn with rfl | rfl
      · exact hfree x
      · rw [dist_comm]; exact hfree y
    linarith [abs_nonneg B, ht.2]
  rw [not_or] at hn
  -- the triangle complex
  let T : Type := orbitRel.Quotient G M.Dart
  let toArrow : T → orbitRel.Quotient G M.Arrow :=
    Quotient.map (sa := orbitRel G M.Dart) (sb := orbitRel G M.Arrow)
      (fun d : M.Dart => (⟨d.1, d.2.1⟩ : M.Arrow)) (by rintro _ d ⟨g, rfl⟩; exact ⟨g, rfl⟩)
  have htoArrow : Function.Injective toArrow := by
    refine fun p q => Quotient.inductionOn₂ p q fun d e hde => ?_
    obtain ⟨g, hg⟩ := Quotient.exact hde
    exact Quotient.sound ⟨g, Subtype.ext (congrArg (fun z : M.Arrow => z.1) hg)⟩
  have : Finite T := Finite.of_injective _ htoArrow
  have hT : Nat.card T ≤ 6 * Group.rank G + 4 * F :=
    (Nat.card_le_card_of_injective _ htoArrow).trans (hbound M)
  let dart : T × Fin 3 → M.Dart := fun s => M.next^[(s.2 : ℕ) + 1] (Quotient.out s.1)
  have hdart1 : ∀ τ : T, ∀ i : Fin 3, dart (τ, i + 1) = M.next (dart (τ, i)) := by
    intro τ i
    fin_cases i <;> simp only [dart, Function.iterate_succ_apply', Function.iterate_zero_apply,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, zero_add, Fin.reduceAdd,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.one_mod, Nat.mod_succ]
    exact (h3 _).symm
  choose side mid ctr hside hthin using fun τ : T =>
    exists_triangle_sides fun i => P (dart (τ, i)).1.2
  have hlink : ∀ τ i, (dart (τ, i + 1)).1.2 = (dart (τ, i)).1.1 := fun τ i => by
    rw [hdart1]; rfl
  let Δ : TriangleComplex G UpperHalfSpace T :=
    { len := fun s => dist (P (dart s).1.2) (P (dart s).1.1)
      side := fun s => side s.1 s.2
      mid := fun s => mid s.1 s.2
      centre := ctr
      glue := fun s => by
        classical
        exact if h : (dart s).1.1 = K.next (dart s).1.2 then none
        else
          let d : M.Dart := ⟨(dart s).1.swap, M.symm (dart s).2.1, h⟩
          some ((Quotient.mk _ d, 2),
            (Quotient.exact (Quotient.out_eq (Quotient.mk _ d : T))).choose⁻¹) }
  have hlen : ∀ s : T × Fin 3, Δ.len s =
      dist (P (dart (s.1, s.2)).1.2) (P (dart (s.1, s.2 + 1)).1.2) := fun s => by
    rw [hlink]
  have hglue : ∀ s t g, Δ.glue s = some (t, g) → g • (dart t).1 = (dart s).1.swap := by
    intro s t g h
    simp only [Δ] at h
    split at h
    · exact absurd h (by simp)
    · rename_i hne
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      set d : M.Dart := ⟨(dart s).1.swap, M.symm (dart s).2.1, hne⟩
      set τ : T := Quotient.mk _ d
      have hspec := (Quotient.exact (Quotient.out_eq τ)).choose_spec
      have e : dart (τ, 2) = Quotient.out τ := by
        show M.next^[3] (Quotient.out τ) = _
        exact h3 _
      rw [e]
      show _ • (Quotient.out τ : M.Dart).1 = d.1
      rw [← congrArg Subtype.val hspec]
      exact inv_smul_smul _ _
  have hwalk : ∀ s t g, Δ.Walk s t g → K.arc (g • (dart t).1) ⊂ K.arc (dart s).1 := by
    have step : ∀ s s' t g, s'.1 = s.1 → s' ≠ s → Δ.glue s' = some (t, g) →
        K.arc (g • (dart t).1) ⊂ K.arc (dart s).1 := by
      rintro ⟨τ, i⟩ ⟨τ', j⟩ t g rfl hne hgl
      rw [hglue _ _ _ hgl]
      have hji : j ≠ i := fun e => hne (e ▸ rfl)
      obtain rfl | rfl : j = i + 1 ∨ j = i + 1 + 1 :=
        (by decide : ∀ a b : Fin 3, b ≠ a → b = a + 1 ∨ b = a + 1 + 1) i j hji
      · rw [hdart1]; exact (M.arc_swap_ssubset (h3 _)).1
      · rw [hdart1, hdart1]; exact (M.arc_swap_ssubset (h3 _)).2
    intro s t g h
    induction h with
    | single h1 h2 h3' => exact step _ _ _ _ h1 h2 h3'
    | cons _ h1 h2 h3' ih =>
      rw [mul_smul]
      exact (Circle.arc_smul_ssubset _ (step _ _ _ _ h1 h2 h3')).trans ih
  have hsub : ∀ s u, u ∈ Icc 0 (Δ.len s) → dist (Δ.side s u) (P (dart s).1.2) ≤ Δ.len s := by
    intro s u hu
    obtain ⟨h0, -, hiso, -, -⟩ := hside s.1 s.2
    rw [← h0]
    show dist (side s.1 s.2 u) (side s.1 s.2 0) ≤ _
    rw [hiso, sub_zero, abs_of_nonneg hu.1]
    exact hu.2
  have hthin' : Δ.IsThin Z ε 12 (√(2 * Real.cosh 12)) |A| := by
    constructor
    · intro s; rw [hlen]; exact (hside s.1 s.2).2.2.2.1
    · exact fun s u _ v _ => (hside s.1 s.2).2.2.1 u v
    · exact fun s => (hside s.1 s.2).2.2.2.2
    · intro s u hu
      rw [hlen] at hu
      obtain ⟨j, hj, u', hu', hd⟩ := hthin s.1 s.2 u hu
      exact ⟨(s.1, j), rfl, fun e => hj (congrArg Prod.snd e), u', by rwa [hlen], hd⟩
    · intro s t g h u hu
      have e := hglue s t g h
      have e1 : g • (dart t).1.1 = (dart s).1.2 := congrArg Prod.fst e
      have e2 : g • (dart t).1.2 = (dart s).1.1 := congrArg Prod.snd e
      have hl : Δ.len t = Δ.len s := by
        show dist _ _ = dist _ _
        rw [← e1, ← e2, hP, hP, dist_smul, dist_comm]
      obtain ⟨hs0, hsL, hsiso, -, -⟩ := hside s.1 s.2
      obtain ⟨ht0, htL, htiso, -, -⟩ := hside t.1 t.2
      rw [← hlen] at hsL htL
      refine ⟨Δ.len s - u, by rw [hl]; exact ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_⟩
      refine eq_of_dist_ends (f := side s.1 s.2) hsiso hu ?_ ?_
      · rw [hs0]
        show dist (P (dart s).1.2) (g • side t.1 t.2 (Δ.len s - u)) = u
        rw [← e1, hP, dist_smul, ← hlink t.1 t.2, ← htL, htiso, hl]
        rw [sub_sub_cancel, abs_of_nonneg hu.1]
      · rw [hsL, hlink]
        show dist (P (dart s).1.1) (g • side t.1 t.2 (Δ.len s - u)) = _
        rw [← e2, hP, dist_smul, ← ht0, htiso, zero_sub, abs_neg,
          abs_of_nonneg (sub_nonneg.2 hu.2)]
    · intro s h u hu
      simp only [Δ] at h
      split at h
      · rename_i hnext
        refine (Metric.infDist_le_dist_of_mem (s := Z) ⟨Ψ (dart s).1.2, rfl⟩).trans ?_
        refine (hsub s u hu).trans ?_
        show dist (P (dart s).1.2) (P (dart s).1.1) ≤ |A|
        rw [hnext]
        exact hfree _
      · exact absurd h (by simp)
    · intro s
      rw [show Δ.side s 0 = P (dart s).1.2 from (hside s.1 s.2).1,
        Metric.infDist_zero_of_mem (s := Z) ⟨_, rfl⟩]
      exact abs_nonneg A
    · intro s h
      have := hwalk s s 1 h
      rw [one_smul] at this
      exact this.ne rfl
    · rintro g _ ⟨h, rfl⟩
      exact ⟨g * h, by show φ (g * h) o = φ g (φ h o); simp⟩
    · intro g hg p
      show ε ≤ dist (φ g p) p
      rw [dist_comm]; exact hmove g hg p
  -- the chord is a translate of a side
  let d : M.Dart := ⟨(x, y), hadj, hn.1⟩
  obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk _ d : T))
  set τ : T := Quotient.mk _ d
  have hd2 : dart (τ, 2) = g • d := (h3 _).trans hg.symm
  obtain ⟨hs0, hsL, hsiso, -, -⟩ := hside τ 2
  rw [hlink] at hsL
  rw [hd2] at hs0 hsL
  change side τ 2 0 = P (g • y) at hs0
  change side τ 2 (dist (P (g • y)) (P (g • x))) = P (g • x) at hsL
  rw [hP] at hs0
  rw [hP, hP, dist_smul] at hsL
  have hu : dist (P x) (P y) - t ∈ Icc 0 (dist (P y) (P x)) := by
    rw [dist_comm (P y)]; exact ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩
  have key : side τ 2 (dist (P x) (P y) - t) = g • f t := by
    refine eq_of_dist_ends hsiso hu ?_ ?_
    · rw [hs0, dist_smul]; exact hdist.2
    · rw [hsL, dist_smul, dist_comm (P y), sub_sub_cancel]; exact hdist.1
  have hle' : Metric.infDist (g • f t) Z ≤ B := by
    rw [← key]
    refine hB T hT Δ hthin' (τ, 2) _ ?_
    show _ ∈ Icc 0 (dist (P (dart (τ, 2)).1.2) (P (dart (τ, 2)).1.1))
    rw [hd2]
    show _ ∈ Icc 0 (dist (P (g • y)) (P (g • x)))
    rw [hP, hP, dist_smul]
    exact hu
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := (Metric.infDist_lt_iff (⟨φ 1 o, 1, rfl⟩ : Z.Nonempty)).1
    (lt_of_le_of_lt (hle'.trans (le_abs_self B)) (lt_add_one |B|))
  refine ⟨g⁻¹ * b, ?_⟩
  rw [show φ (g⁻¹ * b) o = g⁻¹ • φ b o by show φ (g⁻¹ * b) o = φ g⁻¹ (φ b o); simp,
    ← dist_smul g, smul_inv_smul]
  linarith [abs_nonneg A]

end LowDimensionalTopology.Lerf.Chords
