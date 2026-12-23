/-
Tests of the exceptional list of closed Seifert manifolds.
-/
import Canon.Lemmas.FurtherTheory.CrosscapFilling
import Canon.Lemmas.FurtherTheory.ExceptionalSymbol
import Canon.Lemmas.FurtherTheory.FlatSeifertSymbols
import Canon.Lemmas.FurtherTheory.SeifertInvariants.AbelianHom
import Canon.Lemmas.FurtherTheory.SeifertThree.Fibration
import Canon.Lemmas.FurtherTheory.SphereFibrations
import Canon.Lemmas.FurtherTheory.TwistedInterval
import Canon.Lemmas.FurtherTheory.TwistedProduct
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold.Orientation.HomeomorphDifferential
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.Lemmas.Manifold.Orientation.HomeomorphPullback
import Canon.Lemmas.Manifold3.LensSpace.Oriented
import Canon.Lemmas.Manifold3.LensSpace.SmoothModel
import Canon.Lemmas.Manifold3.SeifertFibred.CircleMaps
import Canon.Lemmas.Manifold3.SeifertFibred.Connected
import Canon.Lemmas.Manifold3.SeifertFibred.RegimeModels
import Canon.Lemmas.Manifold3.SeifertFibred.Transport
import Canon.Lemmas.Manifold3.SeifertInvariants.SphereTubes
import Canon.Lemmas.Manifold3.SeifertIsotopy.TwoFibres
import Canon.Lemmas.NormalSurfaces.SeifertClass.TwoGenerators
import Canon.Lemmas.Surface.ClosedTypesUnique
import Canon.Lemmas.Surface.PuncturedPlaneSphere
import Canon.Lemmas.Surface.SmallTypesNull
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.Topology.CircleDegree
import Canon.Manifold3.ExceptionalList
import Canon.Manifold3.SeifertExceptional
import Canon.Manifold3.SeifertManifold.Sanity

/-!
# Tests of the exceptional list

The symbols of the list are compared with its slopes in the notation `M(g, b; α₁/β₁, …)`, with the
wider class of six kinds of bases and with the geometric condition.  The twisted product is an
orientable interval bundle over the Klein bottle and has two fibrations.  The closed manifolds of
the list over the sphere with at most two exceptional fibres are the 3-sphere, the lens spaces and
`S² × S¹`, and these are all on the list; so are the prism manifolds and the half-turn manifold,
each fibred in two ways.  Off the list are the 3-torus, the torus times the interval and, over the
sphere with four fibres of multiplicity 2, every manifold with Euler number other than zero.
-/

namespace FurtherTheory.ExceptionalListTests

open Manifold3 IsExceptionalManifold
open scoped Manifold ContDiff

/-! ### Symbols -/

/-- The normalised symbol of the fibration over a closed surface with slopes `s`: an integral
slope adds to `b`, and so does the integral part of any other. -/
def ofSlopes (ε : Bool) (g : ℕ) (s : Multiset ℚ) : SeifertSymbol where
  b := (s.map fun q => ⌊q⌋).sum
  orientableBase := ε
  genus := g
  pairs := (s.filter fun q => Int.fract q ≠ 0).map fun q => (q.den, (Int.fract q).num)

/-- The symbol of slopes is normalised and its Euler number is the sum of the slopes. -/
theorem ofSlopes_spec (ε : Bool) (g : ℕ) (s : Multiset ℚ) :
    (ofSlopes ε g s).IsNormalised ∧
      ((ofSlopes ε g s).b : ℚ) + ((ofSlopes ε g s).pairs.map fun x => (x.2 : ℚ) / x.1).sum =
        s.sum := by
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hx
    have h0 := (Int.fract_nonneg q).lt_of_ne' (Multiset.mem_filter.1 hq).2
    have h1 := Rat.num_lt_denom_iff.2 (Int.fract_lt_one q)
    have h := (Int.fract q).reduced
    rw [Rat.den_intFract] at h1 h
    exact ⟨Rat.num_pos.2 h0, h1, Int.isCoprime_iff_gcd_eq_one.2 h.symm⟩
  · have hsum : (ofSlopes ε g s).pairs.map (fun x => (x.2 : ℚ) / x.1) =
        (s.filter fun q => Int.fract q ≠ 0).map Int.fract := by
      rw [ofSlopes, Multiset.map_map]
      refine Multiset.map_congr rfl fun q _ => ?_
      show ((Int.fract q).num : ℚ) / q.den = _
      rw [← Rat.den_intFract, Rat.num_div_den]
    rw [hsum]
    show (((s.map fun q => ⌊q⌋).sum : ℤ) : ℚ) + _ = _
    clear hsum
    induction s using Multiset.induction_on with
    | empty => simp
    | cons q s ih =>
      have hq := Int.floor_add_fract q
      by_cases h : Int.fract q = 0
      · rw [Multiset.filter_cons_of_neg _ (by simpa using h), Multiset.map_cons, Multiset.sum_cons,
          Multiset.sum_cons, ← ih]
        push_cast
        linarith
      · rw [Multiset.filter_cons_of_pos (p := fun q : ℚ => Int.fract q ≠ 0) _ h,
          Multiset.map_cons, Multiset.map_cons,
          Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons, ← ih]
        push_cast
        linarith

/-- An integer more than a normalised pair as a slope. -/
theorem slope_pair {x : ℕ × ℤ} (h0 : 0 < x.2) (h1 : x.2 < (x.1 : ℤ)) (h : IsCoprime (x.1 : ℤ) x.2)
    (n : ℤ) : ⌊(n : ℚ) + x.2 / x.1⌋ = n ∧ Int.fract ((n : ℚ) + x.2 / x.1) ≠ 0 ∧
      (((n : ℚ) + x.2 / x.1).den, (Int.fract ((n : ℚ) + x.2 / x.1)).num) = x := by
  have hx : (0 : ℚ) < x.1 := by exact_mod_cast h0.trans h1
  have hx0 : (0 : ℚ) < x.2 := by exact_mod_cast h0
  have hf : Int.fract ((n : ℚ) + x.2 / x.1) = (x.2 : ℚ) / x.1 := by
    rw [Int.fract_intCast_add, Int.fract_eq_self]
    exact ⟨by positivity, (div_lt_one hx).2 (by exact_mod_cast h1)⟩
  have hc := Int.isCoprime_iff_gcd_eq_one.1 h.symm
  refine ⟨?_, by rw [hf]; exact (div_pos hx0 hx).ne', Prod.ext ?_ ?_⟩
  · have := Int.floor_add_fract ((n : ℚ) + x.2 / x.1)
    rw [hf, add_left_inj] at this
    exact_mod_cast this
  · show ((n : ℚ) + x.2 / x.1).den = x.1
    rw [← Rat.den_intFract, hf]
    exact_mod_cast Rat.den_div_eq_of_coprime (h0.trans h1) hc
  · show (Int.fract ((n : ℚ) + x.2 / x.1)).num = x.2
    rw [hf]
    exact_mod_cast Rat.num_div_eq_of_coprime (h0.trans h1) hc

/-- An integral slope adds to `b`. -/
theorem ofSlopes_int (ε : Bool) (g : ℕ) (n : ℤ) (s : Multiset ℚ) : ofSlopes ε g ((n : ℚ) ::ₘ s) =
    ⟨n + (ofSlopes ε g s).b, ε, g, (ofSlopes ε g s).pairs⟩ := by
  simp [ofSlopes]

/-- A slope that is no integer adds a pair. -/
theorem ofSlopes_pair (ε : Bool) (g : ℕ) (n : ℤ) {x : ℕ × ℤ} (h0 : 0 < x.2) (h1 : x.2 < (x.1 : ℤ))
    (h : IsCoprime (x.1 : ℤ) x.2) (s : Multiset ℚ) :
    ofSlopes ε g (((n : ℚ) + x.2 / x.1) ::ₘ s) =
      ⟨n + (ofSlopes ε g s).b, ε, g, x ::ₘ (ofSlopes ε g s).pairs⟩ := by
  obtain ⟨h2, h3, h4⟩ := slope_pair h0 h1 h n
  simp only [ofSlopes, Multiset.map_cons, Multiset.sum_cons, h2,
    Multiset.filter_cons_of_pos (p := fun q : ℚ => Int.fract q ≠ 0) _ h3, h4]

/-- No slopes. -/
theorem ofSlopes_zero (ε : Bool) (g : ℕ) : ofSlopes ε g 0 = ⟨0, ε, g, 0⟩ := by
  simp [ofSlopes]

/-- **The list in the notation of the source**: on normalised symbols the exceptional ones are
those of the lens spaces, `S³` and `S¹ × S²` over the sphere, of both sides of
`M(0,0;1/2,-1/2,q) = M(-1,0;1/q)` for `q ≠ 0`, and of the two fibrations of `S¹ ×~ S¹ ×~ S¹`. -/
theorem isSymbol_iff_slopes (I : SeifertSymbol) (hI : I.IsNormalised) :
    IsSymbol I ↔ (∃ p q, I = ofSlopes true 0 {p, q}) ∨
      (∃ q ≠ 0, I = ofSlopes true 0 {1 / 2, -1 / 2, q} ∨ I = ofSlopes false 1 {q⁻¹}) ∨
      I = ofSlopes true 0 {1 / 2, 1 / 2, -1 / 2, -1 / 2} ∨ I = ofSlopes false 2 0 := by
  have hhalf : ∀ ε g s, ofSlopes ε g ((1 / 2) ::ₘ s) =
      ⟨(ofSlopes ε g s).b, ε, g, (2, 1) ::ₘ (ofSlopes ε g s).pairs⟩ := fun ε g s => by
    have := ofSlopes_pair ε g 0 (x := (2, 1)) (by norm_num) (by norm_num)
      (Int.isCoprime_iff_gcd_eq_one.2 (by decide)) s
    simpa using this
  have hneg : ∀ ε g s, ofSlopes ε g ((-1 / 2) ::ₘ s) =
      ⟨-1 + (ofSlopes ε g s).b, ε, g, (2, 1) ::ₘ (ofSlopes ε g s).pairs⟩ := fun ε g s => by
    have := ofSlopes_pair ε g (-1) (x := (2, 1)) (by norm_num) (by norm_num)
      (Int.isCoprime_iff_gcd_eq_one.2 (by decide)) s
    rw [← this]
    congr 2
    norm_num
  have hpair : ∀ ε g (n : ℤ), ∀ x ∈ I.pairs, ∀ s, ofSlopes ε g (((n : ℚ) + x.2 / x.1) ::ₘ s) =
      ⟨n + (ofSlopes ε g s).b, ε, g, x ::ₘ (ofSlopes ε g s).pairs⟩ := fun ε g n x hx s =>
    ofSlopes_pair ε g n (hI x hx).1 (hI x hx).2.1 (hI x hx).2.2 s
  obtain ⟨b, ε, g, p⟩ := I
  constructor
  · rintro (⟨ho, hg, hc⟩ | ⟨ho, hg, x, hx⟩ | ⟨ho, hg, hc, hne⟩ | h | h)
    · simp only at ho hg hc hpair
      subst ho hg
      refine Or.inl ?_
      have hz : ofSlopes true 0 {0} = ⟨0, true, 0, 0⟩ := by simp [ofSlopes]
      rcases (show Multiset.card p = 0 ∨ Multiset.card p = 1 ∨ Multiset.card p = 2 by omega)
        with h | h | h
      · refine ⟨b, 0, ?_⟩
        rw [Multiset.insert_eq_cons, ofSlopes_int, hz, Multiset.card_eq_zero.1 h, add_zero]
      · obtain ⟨x, rfl⟩ := Multiset.card_eq_one.1 h
        refine ⟨b + x.2 / x.1, 0, ?_⟩
        rw [Multiset.insert_eq_cons, hpair true 0 b x (by simp), hz, add_zero, Multiset.cons_zero]
      · obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.1 h
        refine ⟨b + x.2 / x.1, (0 : ℤ) + y.2 / y.1, ?_⟩
        simp only [Multiset.insert_eq_cons]
        rw [hpair true 0 b x (by simp), ← Multiset.cons_zero, ← Multiset.cons_zero,
          hpair true 0 0 y (by simp), ofSlopes_zero]
        simp
    · simp only at ho hg hx hpair
      subst ho hg hx
      refine Or.inr (Or.inl ⟨((b + 1 : ℤ) : ℚ) + x.2 / x.1, ?_, Or.inl ?_⟩)
      · intro h
        exact (slope_pair (hI x (by simp)).1 (hI x (by simp)).2.1 (hI x (by simp)).2.2 (b + 1)).2.1
          (by rw [h, Int.fract_zero])
      · simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero, hhalf, hneg]
        rw [hpair true 0 (b + 1) x (by simp), ofSlopes_zero]
        simp
    · simp only at ho hg hc hne hpair
      subst ho hg
      refine Or.inr (Or.inl ?_)
      rcases (show Multiset.card p = 0 ∨ Multiset.card p = 1 by omega) with h | h
      · rw [Multiset.card_eq_zero.1 h] at hne ⊢
        have hb : (b : ℚ) ≠ 0 := by exact_mod_cast hne.resolve_right (not_not.2 rfl)
        refine ⟨(b : ℚ)⁻¹, inv_ne_zero hb, Or.inr ?_⟩
        rw [inv_inv, ← Multiset.cons_zero, ofSlopes_int, ofSlopes_zero, add_zero]
      · obtain ⟨x, rfl⟩ := Multiset.card_eq_one.1 h
        obtain ⟨h0, h1, h2⟩ := hI x (by simp)
        have hq : (b : ℚ) + x.2 / x.1 ≠ 0 := fun h => (slope_pair h0 h1 h2 b).2.1 (by
          rw [h, Int.fract_zero])
        refine ⟨((b : ℚ) + x.2 / x.1)⁻¹, inv_ne_zero hq, Or.inr ?_⟩
        rw [inv_inv, ← Multiset.cons_zero, ← Multiset.cons_zero, hpair false 1 b x (by simp),
          ofSlopes_zero, add_zero]
    · refine Or.inr (Or.inr (Or.inr ?_))
      rw [h, ofSlopes_zero]
    · refine Or.inr (Or.inr (Or.inl ?_))
      rw [h]
      simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero, hhalf, hneg, ofSlopes_zero]
      rfl
  · rintro (⟨q, r, h⟩ | ⟨q, hq, h | h⟩ | h | h)
    · rw [h]
      refine Or.inl ⟨rfl, rfl, ?_⟩
      rw [ofSlopes, Multiset.card_map]
      exact Multiset.card_le_card (Multiset.filter_le _ _)
    · rw [h]
      simp only [Multiset.insert_eq_cons, hhalf, hneg]
      by_cases hf : Int.fract q = 0
      · exact Or.inl ⟨rfl, rfl, by simp [ofSlopes, Multiset.filter_singleton, hf]⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl, _, by simp [ofSlopes, Multiset.filter_singleton, hf]; rfl⟩)
    · rw [h]
      refine Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ?_, ?_⟩))
      · rw [ofSlopes, Multiset.card_map]
        exact Multiset.card_le_card (Multiset.filter_le _ _)
      · by_cases hf : Int.fract q⁻¹ = 0
        · refine Or.inl fun h0 => ?_
          have := Int.floor_add_fract q⁻¹
          simp only [ofSlopes, Multiset.map_singleton, Multiset.sum_singleton] at h0
          rw [hf, h0] at this
          exact inv_ne_zero hq (by simpa using this.symm)
        · exact Or.inr (by simp [ofSlopes, Multiset.filter_singleton, hf])
    · rw [h]
      refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
      simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero, hhalf, hneg, ofSlopes_zero]
      rfl
    · rw [h, ofSlopes_zero]
      exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))

/-- Lens spaces, the 3-sphere among them: at most two exceptional fibres over the sphere. -/
theorem lens (b : ℤ) :
    IsSymbol ⟨b, true, 0, 0⟩ ∧ IsSymbol ⟨b, true, 0, {(5, 2)}⟩ ∧
      IsSymbol ⟨b, true, 0, {(2, 1), (7, 3)}⟩ := by
  refine ⟨Or.inl ⟨rfl, rfl, ?_⟩, Or.inl ⟨rfl, rfl, ?_⟩, Or.inl ⟨rfl, rfl, ?_⟩⟩ <;> simp

/-- Prism manifolds over the sphere, the pairs in any order. -/
theorem prism (b : ℤ) :
    IsSymbol ⟨b, true, 0, {(2, 1), (2, 1), (7, 3)}⟩ ∧
      IsSymbol ⟨b, true, 0, {(7, 3), (2, 1), (2, 1)}⟩ := by
  have h : ({(7, 3), (2, 1), (2, 1)} : Multiset (ℕ × ℤ)) = {(2, 1), (2, 1), (7, 3)} := by decide
  exact ⟨Or.inr (Or.inl ⟨rfl, rfl, (7, 3), rfl⟩), Or.inr (Or.inl ⟨rfl, rfl, (7, 3), h⟩)⟩

/-- A multiset with too few pairs `(2, 1)`, or not of three elements, is not that of a prism
manifold. -/
theorem not_prism {s : Multiset (ℕ × ℤ)} (h : Multiset.card s ≠ 3 ∨ Multiset.count (2, 1) s < 2) :
    ¬∃ x, s = {(2, 1), (2, 1), x} := by
  rintro ⟨x, rfl⟩
  rcases h with h | h
  · exact h rfl
  · simp at h

/-- Over the projective plane: one exceptional fibre, or none and `b ≠ 0`.  The symbol left out is
that of `RP³ # RP³`. -/
theorem projective (b : ℤ) :
    IsSymbol ⟨b, false, 1, {(3, 2)}⟩ ∧
      (IsSymbol ⟨b, false, 1, 0⟩ ↔ b ≠ 0) := by
  simp [IsSymbol]

/-- Over the Klein bottle and with four fibres of multiplicity 2 only the flat manifold. -/
theorem flat (b : ℤ) :
    (IsSymbol ⟨b, false, 2, 0⟩ ↔ b = 0) ∧
      (IsSymbol ⟨b, true, 0, {(2, 1), (2, 1), (2, 1), (2, 1)}⟩ ↔ b = -2) := by
  have := not_prism (s := {(2, 1), (2, 1), (2, 1), (2, 1)}) (Or.inl (by decide))
  simp only [IsSymbol, this]
  simp

/-- Off the list: the Poincaré sphere, the Euclidean triangle groups, and neighbours of the
kinds with four, or with two, exceptional fibres. -/
theorem not_small_base (b : ℤ) :
    ¬IsSymbol ⟨b, true, 0, {(2, 1), (3, 1), (5, 1)}⟩ ∧
      ¬IsSymbol ⟨b, true, 0, {(2, 1), (4, 1), (4, 1)}⟩ ∧
      ¬IsSymbol ⟨b, true, 0, {(2, 1), (2, 1), (2, 1), (3, 1)}⟩ ∧
      ¬IsSymbol ⟨b, false, 1, {(2, 1), (2, 1)}⟩ := by
  have h1 := not_prism (s := {(2, 1), (3, 1), (5, 1)}) (Or.inr (by decide))
  have h2 := not_prism (s := {(2, 1), (4, 1), (4, 1)}) (Or.inr (by decide))
  have h3 := not_prism (s := {(2, 1), (2, 1), (2, 1), (3, 1)}) (Or.inl (by decide))
  simp only [IsSymbol, h1, h2, h3]
  simp
  exact ⟨fun _ => by decide, fun _ => by decide⟩

/-- Off the list: larger bases, among them that of the 3-torus, and more exceptional fibres. -/
theorem not_large_base (b : ℤ) :
    ¬IsSymbol ⟨b, true, 1, 0⟩ ∧ ¬IsSymbol ⟨b, false, 3, 0⟩ ∧
      ¬IsSymbol ⟨b, false, 2, {(2, 1)}⟩ ∧
      ¬IsSymbol ⟨b, false, 1, {(2, 1), (2, 1), (2, 1)}⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [IsSymbol]

/-- The wider class of six kinds of bases is the list with the uniquely fibred manifolds over the
same bases: `RP³ # RP³`, the manifolds over the projective plane with two fibres of multiplicity 2,
and those over the other two flat bases with Euler number other than zero. -/
theorem six_kinds (I : SeifertSymbol) (hI : I.IsNormalised) :
    I.IsExceptional ↔ IsSymbol I ∨ I = ⟨0, false, 1, 0⟩ ∨
      (∃ b, I = ⟨b, false, 1, {(2, 1), (2, 1)}⟩) ∨ (∃ b ≠ 0, I = ⟨b, false, 2, 0⟩) ∨
      ∃ b ≠ -2, I = ⟨b, true, 0, {(2, 1), (2, 1), (2, 1), (2, 1)}⟩ := by
  constructor
  · rintro (⟨ho, hg, hc⟩ | ⟨ho, hg, hc, hn⟩ | ⟨ho, hg, hc⟩ | ⟨ho, hg, hc, ha⟩ | ⟨ho, hg, hc, ha⟩ |
      ⟨ho, hg, hc⟩)
    · exact Or.inl (Or.inl ⟨ho, hg, hc⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨ho, hg, exists_pairs_eq_of_count hI hc hn⟩))
    · by_cases h : I.b ≠ 0 ∨ I.pairs ≠ 0
      · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨ho, hg, hc, h⟩)))
      · push Not at h
        exact Or.inr (Or.inl (SeifertSymbol.ext h.1 ho hg h.2))
    · have hp := eq_replicate_of_two hI le_rfl ha
      rw [hc] at hp
      by_cases h : I.b = -2
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (SeifertSymbol.ext h ho hg hp)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨I.b, h, SeifertSymbol.ext rfl ho hg hp⟩)))
    · have hp := eq_replicate_of_two hI le_rfl ha
      rw [hc] at hp
      exact Or.inr (Or.inr (Or.inl ⟨I.b, SeifertSymbol.ext rfl ho hg hp⟩))
    · have hp := Multiset.card_eq_zero.1 hc
      by_cases h : I.b = 0
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (SeifertSymbol.ext h ho hg hp)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨I.b, h, SeifertSymbol.ext rfl ho hg hp⟩)))
  · rintro ((⟨ho, hg, hc⟩ | ⟨ho, hg, x, hx⟩ | ⟨ho, hg, hc, -⟩ | rfl | rfl) | rfl | ⟨b, rfl⟩ |
      ⟨b, -, rfl⟩ | ⟨b, -, rfl⟩)
    · exact Or.inl ⟨ho, hg, hc⟩
    · exact Or.inr (Or.inl ⟨ho, hg, by simp [hx], by simp [hx]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨ho, hg, hc⟩))
    all_goals simp [SeifertSymbol.IsExceptional]

/-- Exceptional manifolds are covered by `S³`, `S² × ℝ` or the 3-torus: the base has positive
orbifold characteristic, or characteristic and Euler number are zero. -/
theorem geometry (I : SeifertSymbol) (hI : I.IsNormalised) (h : IsSymbol I) (χ e : ℚ)
    (hχ : χ = (if I.orientableBase then 2 - 2 * (I.genus : ℚ) else 2 - (I.genus : ℚ)) -
      (I.pairs.map fun x => 1 - (x.1 : ℚ)⁻¹).sum)
    (he : e = (I.b : ℚ) + (I.pairs.map fun x => (x.2 : ℚ) / x.1).sum) :
    0 < χ ∨ χ = 0 ∧ e = 0 := by
  have hinv : ∀ x ∈ I.pairs, 0 < (x.1 : ℚ)⁻¹ := fun x hx => by
    obtain ⟨h0, h1, -⟩ := hI x hx
    have : 0 < x.1 := by omega
    positivity
  rcases h with ⟨ho, hg, hc⟩ | ⟨ho, hg, x, hx⟩ | ⟨ho, hg, hc, -⟩ | rfl | rfl
  · refine Or.inl ?_
    rcases (show Multiset.card I.pairs = 0 ∨ Multiset.card I.pairs = 1 ∨
      Multiset.card I.pairs = 2 by omega) with h | h | h
    · simp [hχ, ho, hg, Multiset.card_eq_zero.1 h]
    · obtain ⟨x, hx⟩ := Multiset.card_eq_one.1 h
      have := hinv x (by simp [hx])
      simp [hχ, ho, hg, hx]
      linarith
    · obtain ⟨x, y, hx⟩ := Multiset.card_eq_two.1 h
      have := hinv x (by simp [hx])
      have := hinv y (by simp [hx])
      simp [hχ, ho, hg, hx]
      linarith
  · have := hinv x (by simp [hx])
    refine Or.inl ?_
    simp [hχ, ho, hg, hx]
    linarith
  · refine Or.inl ?_
    rcases (show Multiset.card I.pairs = 0 ∨ Multiset.card I.pairs = 1 by omega) with h | h
    · simp [hχ, ho, hg, Multiset.card_eq_zero.1 h]
    · obtain ⟨x, hx⟩ := Multiset.card_eq_one.1 h
      have := hinv x (by simp [hx])
      simp [hχ, ho, hg, hx]
      linarith
  · exact Or.inr (by simp [hχ, he])
  · refine Or.inr ?_
    norm_num [hχ, he]

/-- Reversing the orientation, `(b; (α, β)) ↦ (-b - r; (α, α - β))`, keeps a symbol on or off the
list. -/
theorem reversal (I : SeifertSymbol) :
    IsSymbol ⟨-I.b - Multiset.card I.pairs, I.orientableBase, I.genus,
        I.pairs.map fun x => (x.1, (x.1 : ℤ) - x.2)⟩ ↔ IsSymbol I := by
  have key : ∀ J : SeifertSymbol, IsSymbol J →
      IsSymbol ⟨-J.b - Multiset.card J.pairs, J.orientableBase, J.genus,
        J.pairs.map fun x => (x.1, (x.1 : ℤ) - x.2)⟩ := by
    rintro J (⟨ho, hg, hc⟩ | ⟨ho, hg, x, hx⟩ | ⟨ho, hg, hc, h⟩ | rfl | rfl)
    · exact Or.inl ⟨ho, hg, by simpa using hc⟩
    · exact Or.inr (Or.inl ⟨ho, hg, (x.1, (x.1 : ℤ) - x.2), by simp [hx]⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨ho, hg, by simpa using hc, ?_⟩))
      by_cases hp : J.pairs = 0
      · simpa [hp] using h
      · exact Or.inr (by simpa using hp)
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by simp))))
  refine ⟨fun h => ?_, key I⟩
  have := key _ h
  simpa [Multiset.map_map, Function.comp_def] using this

/-! ### Manifolds -/

/-- Every point of the twisted product is the image of two points: the involution is free. -/
theorem ncard_fibre (x : (Circle × Circle) × unitInterval) :
    {y | Quotient.mk twistedInterval y = Quotient.mk twistedInterval x}.ncard = 2 := by
  have h : {y | Quotient.mk twistedInterval y = Quotient.mk twistedInterval x} =
      {x, ((x.1.1⁻¹, -x.1.2), unitInterval.symm x.2)} := by
    ext y
    rw [Set.mem_ofPred_eq, eq_comm, Quotient.eq]
    rfl
  rw [h, Set.ncard_pair]
  intro he
  have h2 := congrArg (fun z => (z.1.2 : ℂ)) he
  simp only [Circle.coe_neg] at h2
  exact x.1.2.coe_ne_zero (by linear_combination h2 / 2)

/-- The Klein bottle over the midpoint of the interval has one side only. -/
theorem isConnected_compl_core :
    IsConnected (Quotient.mk twistedInterval '' {x | (x.2 : ℝ) ≠ 1 / 2}) := by
  have h : Quotient.mk twistedInterval '' {x | (x.2 : ℝ) ≠ 1 / 2} =
      Quotient.mk twistedInterval '' (Set.univ ×ˢ {t : unitInterval | (t : ℝ) < 1 / 2}) := by
    refine Set.Subset.antisymm ?_ (Set.image_mono fun x hx => ne_of_lt hx.2)
    rintro _ ⟨x, hx, rfl⟩
    rcases lt_or_gt_of_ne (Set.mem_ofPred_eq ▸ hx) with h | h
    · exact ⟨x, ⟨Set.mem_univ _, h⟩, rfl⟩
    · refine ⟨_, ⟨Set.mem_univ _, ?_⟩, (Quotient.sound (Or.inr rfl)).symm⟩
      simp only [Set.mem_ofPred_eq, unitInterval.coe_symm_eq]
      linarith
  rw [h]
  refine (isConnected_univ.prod ⟨⟨0, by simp⟩, ?_⟩).image _ continuous_quotient_mk'.continuousOn
  exact Set.OrdConnected.isPreconnected ⟨fun a _ b hb c hc =>
    (Subtype.coe_le_coe.2 hc.2).trans_lt hb⟩

/-- A map of the twisted product to the circle has degree zero on the first circle, which is
isotopic to its reverse. -/
theorem degree_eq_zero (g : C(Quotient twistedInterval, Circle)) (w : Circle) (t : unitInterval) :
    Circle.degree ⟨fun z => g (Quotient.mk _ ((z, w), t)),
      g.continuous.comp (continuous_quotient_mk'.comp (by fun_prop))⟩ = 0 := by
  let f : Circle × unitInterval → C(Circle, Circle) := fun p =>
    ⟨fun z => g (Quotient.mk _ ((z, p.1), p.2)),
      g.continuous.comp (continuous_quotient_mk'.comp (by fun_prop))⟩
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  have : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  have hf : ∀ p q, Circle.degree (f p) = Circle.degree (f q) := fun p q => by
    obtain ⟨γ⟩ := PathConnectedSpace.joined p.1 q.1
    obtain ⟨δ⟩ := PathConnectedSpace.joined p.2 q.2
    refine Circle.degree_eq_of_homotopic ⟨⟨⟨fun x => g (Quotient.mk _ ((x.2, γ x.1), δ x.1)),
      g.continuous.comp (continuous_quotient_mk'.comp (by fun_prop))⟩, fun z => ?_, fun z => ?_⟩⟩
    · simp [f]
    · simp [f]
  have h : f (w, t) =
      (f (-w, unitInterval.symm t)).comp ⟨fun z => z ^ (-1 : ℤ), continuous_zpow _⟩ := by
    ext z
    simp only [f, ContinuousMap.coe_mk, ContinuousMap.comp_apply, zpow_neg, zpow_one]
    rw [Quotient.sound (Or.inr rfl : twistedInterval ((z, w), t) _)]
  have h1 := congrArg Circle.degree h
  rw [Circle.degree_comp, Circle.degree_zpow, hf (-w, _) (w, t)] at h1
  show Circle.degree (f (w, t)) = 0
  omega

/-- The two bounded manifolds of the list have a connected boundary. -/
theorem isConnected_boundary :
    IsConnected (TopManifold.boundary 3 (Circle × Metric.closedBall (0 : ℂ) 1)) ∧
      IsConnected (TopManifold.boundary 3 (Quotient twistedInterval)) := by
  constructor
  · have h : TopManifold.boundary 3 (Circle × Metric.closedBall (0 : ℂ) 1) =
        Set.range fun p : Circle × Circle => (p.1, ⟨p.2, by simpa using p.2.norm_coe.le⟩) := by
      rw [← TopManifold.preimage_boundary (Homeomorph.prodComm _ _),
        TopManifold.boundary_solidTorus]
      ext ⟨u, z, hz⟩
      refine ⟨fun h => ⟨(u, ⟨z, mem_sphere_zero_iff_norm.2 h⟩), rfl⟩, ?_⟩
      rintro ⟨p, hp⟩
      rw [← hp]
      exact p.2.norm_coe
    rw [h]
    exact isConnected_range (by fun_prop)
  · rw [boundary_twistedInterval]
    exact (isConnected_univ.prod isConnected_singleton).image _ continuous_quotient_mk'.continuousOn

/-- **The interval bundle over the Klein bottle**: the twisted product is an orientable manifold,
and it is a bundle of intervals over the mapping torus of the inversion of the circle. -/
theorem twisted_bundle : IsOrientableManifold (Quotient twistedInterval) ∧
    ∃ p : Quotient twistedInterval → MappingTorusB (Homeomorph.inv Circle),
      ∀ b, ∃ e : Bundle.Trivialization unitInterval p, b ∈ e.baseSet := by
  let d := isPresentation_twistedInterval.homeomorph (MappingTorusB.isPresentation_mk _)
  refine ⟨isOrientableManifold_twistedInterval,
    MappingTorusB.thickeningProj Manifold.circleInversion ∘ d, fun b => ?_⟩
  obtain ⟨s, hs⟩ := MappingTorusB.exists_mem_stripSet _ b
  exact ⟨(MappingTorusB.thickeningTriv Manifold.circleInversion s).compHomeomorph d, hs⟩

/-- **The two fibrations of the twisted product**: it is `M(-1, 1; )`, without exceptional fibres
over the Möbius band, and `M(0, 1; 1/2, -1/2)`, with two of multiplicity two over the disc. -/
theorem twisted_fibrations : IsSeifertManifold (-1) 1 [] (Quotient twistedInterval) ∧
    IsSeifertManifold 0 1 [1 / 2, -1 / 2] (Quotient twistedInterval) := by
  have := isOrientableManifold_twistedInterval.t2Space
  refine ⟨?_, TwistedProduct.isSeifertManifold continuous_quotient_mk' Quotient.mk_surjective
    fun x y => Quotient.eq⟩
  obtain ⟨X, _, hX⟩ := exists_isSeifertManifold (-1) 1 []
  obtain ⟨q, hq, hker⟩ := hX.exists_isQuotientMap_crosscap
  let half : unitInterval → unitInterval := fun s =>
    ⟨s / 2, div_nonneg s.2.1 zero_le_two, by linarith [s.2.2]⟩
  let f : (unitInterval × Circle) × Circle → Quotient twistedInterval := fun x =>
    Quotient.mk _ ((x.2, x.1.2), half x.1.1)
  have hhalf : Continuous half := by fun_prop
  have hfc : Continuous f := continuous_quotient_mk'.comp (by fun_prop)
  have hfs : Function.Surjective f := by
    refine Quotient.ind fun x => ?_
    obtain ⟨⟨z, w⟩, t⟩ := x
    rcases le_total (t : ℝ) (1 / 2) with h | h
    · exact ⟨((⟨2 * t, mul_nonneg zero_le_two t.2.1, by linarith⟩, w), z),
        congrArg (Quotient.mk _) (Prod.ext rfl (Subtype.ext (by simp [half])))⟩
    · exact ⟨((⟨2 * (1 - t), by linarith [t.2.2], by linarith⟩, -w), z⁻¹),
        Quotient.sound (Or.inr (by simp [half, Subtype.ext_iff]))⟩
  refine hX.iff_nonempty_homeomorph.2 ⟨hq.homeomorphOfKerEq (hfc.isClosedMap.isQuotientMap hfc hfs)
    fun x y => (hker x y).trans ?_⟩
  obtain ⟨⟨s, v⟩, z⟩ := x
  obtain ⟨⟨t, w⟩, u⟩ := y
  rw [Quotient.eq]
  refine or_congr ?_ ?_
  · simp only [Prod.mk.injEq, half, Subtype.ext_iff]
    constructor
    · rintro ⟨⟨h, rfl⟩, rfl⟩
      exact ⟨⟨rfl, rfl⟩, by rw [h]⟩
    · rintro ⟨⟨h, rfl⟩, h'⟩
      exact ⟨⟨by linarith, rfl⟩, h.symm⟩
  · simp only [Prod.mk.injEq, half, Subtype.ext_iff, unitInterval.coe_symm_eq, Set.Icc.coe_one]
    constructor
    · rintro ⟨hs, ⟨ht, hw⟩, hu⟩
      exact ⟨⟨hu, hw⟩, by rw [hs, ht]; norm_num⟩
    · rintro ⟨⟨hu, hw⟩, h⟩
      exact ⟨by linarith [s.2.2, t.2.2], ⟨by linarith [s.2.2, t.2.2], hw⟩, hu⟩

variable {M M' : Type} [TopologicalSpace M] [TopologicalSpace M']

/-- A manifold without boundary is on the list through the invariants of one of its fibrations. -/
theorem closed_iff [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :
    IsExceptionalManifold M ↔ ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) 1 M) (o : Manifold.Orientation (𝓡 3) M) (S : SeifertFibration M)
      (I : SeifertSymbol), I.IsNormalised ∧ S.HasInvariants o I ∧ IsSymbol I := by
  have hM : TopManifold.boundary 3 M = ∅ := TopManifold.boundary_eq_empty_of_chartedSpace
  refine ⟨?_, fun h => Or.inr (Or.inr h)⟩
  rintro (⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | h)
  · have h := isConnected_boundary.1.nonempty
    rw [← TopManifold.image_boundary e, hM, Set.image_empty] at h
    exact absurd h Set.not_nonempty_empty
  · have h := isConnected_boundary.2.nonempty
    rw [← TopManifold.image_boundary e, hM, Set.image_empty] at h
    exact absurd h Set.not_nonempty_empty
  · exact h

/-- **The manifolds of the list with boundary** in the notation of the source: the solid torus is
`M(0, 1; r)` for every slope `r`, and the twisted product is `M(-1, 1; )`. -/
theorem bounded_iff (hM : (TopManifold.boundary 3 M).Nonempty) (r : ℚ) :
    IsExceptionalManifold M ↔ IsSeifertManifold 0 1 [r] M ∨ IsSeifertManifold (-1) 1 [] M := by
  rw [isSeifertManifold_one_singleton_iff, twisted_fibrations.1.iff_nonempty_homeomorph]
  constructor
  · rintro (⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨_, _⟩)
    · exact Or.inl ⟨(Homeomorph.prodComm _ _).trans e.symm⟩
    · exact Or.inr ⟨e.symm⟩
    · rw [TopManifold.boundary_eq_empty_of_chartedSpace] at hM
      exact absurd hM Set.not_nonempty_empty
  · rintro (⟨⟨e⟩⟩ | ⟨⟨e⟩⟩)
    · exact Or.inl ⟨e.symm.trans (Homeomorph.prodComm _ _)⟩
    · exact Or.inr (Or.inl ⟨e.symm⟩)

/-- The list does not depend on atlas, orientation or name of the manifold: a space homeomorphic to
a manifold on the list is on the list. -/
theorem of_homeomorph (e : M ≃ₜ M') (h : IsExceptionalManifold M) : IsExceptionalManifold M' := by
  rcases h with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ | ⟨_, _, o, S, I, hI, hS, hX⟩
  · exact Or.inl ⟨e.symm.trans f⟩
  · exact Or.inr (Or.inl ⟨e.symm.trans f⟩)
  · let _ := e.symm.chartedSpacePullback (H := EuclideanSpace ℝ (Fin 3))
    have := e.symm.isManifold_pullback (𝓡 3) 1
    let Φ := e.symm.diffeomorphPullback (𝓡 3) 1
    let o' := o.comap Φ Φ.contMDiff
      fun x => (Φ.isLocalDiffeomorph x).bijective_mfderiv one_ne_zero
    have hp : o'.HomeomorphPreserves o e.symm :=
      Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
        (fun x _ => Φ.contMDiff.mdifferentiable one_ne_zero x)
        fun x _ => o.preserves_comap Φ _ _ x
    refine Or.inr (Or.inr ⟨_, inferInstance, o', S.map e, I, hI, hS.of_homeomorph e (fun x y => ?_)
      (hp.symm_of_isInteriorPoint fun _ _ => BoundarylessManifold.isInteriorPoint), hX⟩)
    show S.fibres x y ↔ S.fibres (e.symm (e x)) (e.symm (e y))
    rw [e.symm_apply_apply, e.symm_apply_apply]

/-- The invariants on the list are among those of six kinds of bases. -/
theorem exists_isExceptional [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (h : IsExceptionalManifold M) : ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) 1 M) (o : Manifold.Orientation (𝓡 3) M) (S : SeifertFibration M)
      (I : SeifertSymbol), I.IsNormalised ∧ S.HasInvariants o I ∧ I.IsExceptional := by
  obtain ⟨_, _, o, S, I, hI, hS, hX⟩ := closed_iff.1 h
  exact ⟨_, _, o, S, I, hI, hS, (six_kinds I hI).2 (Or.inl hX)⟩

/-- A manifold on the list is connected and not empty. -/
theorem connectedSpace (h : IsExceptionalManifold M) : ConnectedSpace M := by
  rcases h with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨_, _, o, S, I, hI, hS, hX⟩
  · have : ConnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
      isConnected_iff_connectedSpace.1 ((convex_closedBall 0 1).isConnected ⟨0, by simp⟩)
    exact e.symm.surjective.connectedSpace e.symm.continuous
  · exact e.symm.surjective.connectedSpace e.symm.continuous
  · exact SeifertFibration.connectedSpace_of_hasInvariants hS

/-- **The 3-torus is not on the list**: of three maps of an exceptional manifold to the circle a
non-trivial combination has a logarithm. -/
theorem not_torus : ¬IsExceptionalManifold (Manifold.FlatTorus 3) := by
  intro h
  have := connectedSpace h
  let coord : Fin 3 → C(Manifold.FlatTorus 3, Circle) := fun i =>
    ⟨fun q => AddCircle.toCircle (q i),
      AddCircle.continuous_toCircle.comp (continuous_apply i)⟩
  obtain ⟨_, _, o, S, I, -, ⟨hB, -⟩, hX⟩ := exists_isExceptional h
  obtain ⟨a, ha, F, hF⟩ := S.exists_combination_isNull (fun u v =>
    Surface.exists_combination_isNull_of_small hB
      (by rcases hX with h | h | h | h | h | h <;> simp [h.1, h.2.1]) u v) coord
  refine ha (funext fun i => ?_)
  let line : C(ℝ, Manifold.FlatTorus 3) :=
    ⟨fun t => Manifold.FlatTorus.proj (t • EuclideanSpace.single i (1 : ℝ)),
      Manifold.FlatTorus.isLocalHomeomorph_proj.continuous.comp (by fun_prop)⟩
  have hx : ∀ t : ℝ, Circle.exp (F (line t)) = Circle.exp (2 * Real.pi * (a i * t)) := fun t => by
    rw [← hF]
    simp only [ContinuousMap.mul_apply, ContinuousMap.zpow_apply, coord, line,
      ContinuousMap.coe_mk, Manifold.FlatTorus.proj, AddCircle.toCircle_apply_mk,
      ← Circle.exp_intCast_mul, ← Circle.exp_add]
    fin_cases i <;> simp <;> rw [← Circle.exp_intCast_mul] <;> ring_nf
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (F := fun t => F (line t))
    (G := fun t : ℝ => 2 * Real.pi * (a i * t)) (by fun_prop) (by fun_prop) hx
  have h01 : line 1 = line 0 :=
    Manifold.FlatTorus.proj_eq_proj_iff.2 fun j => by
      rcases eq_or_ne j i with rfl | hj
      · exact ⟨-1, by simp⟩
      · exact ⟨0, by simp [hj]⟩
  have h0 := hm 0
  have h1 := hm 1
  rw [h01, h0] at h1
  have h2 : (a i : ℝ) = 0 := by nlinarith [Real.pi_pos]
  exact_mod_cast h2

/-- **The torus times the interval is not on the list**: its boundary has two components. -/
theorem not_torus_interval : ¬IsExceptionalManifold ((Circle × Circle) × unitInterval) := by
  have key : ¬IsPreconnected (TopManifold.boundary 3 ((Circle × Circle) × unitInterval)) := by
    rw [TopManifold.boundary_torus_prod_unitInterval]
    intro h
    obtain ⟨p, hp | hp, h2⟩ := h.intermediate_value (a := ((1, 1), 0)) (b := ((1, 1), 1))
      (f := fun p => (p.2 : ℝ)) (Or.inl rfl) (Or.inr rfl) (by fun_prop)
      (show (1 / 2 : ℝ) ∈ Set.Icc _ _ by norm_num)
    all_goals norm_num [hp] at h2
  rintro (⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨_, _⟩)
  · refine key ?_
    rw [← TopManifold.image_boundary e.symm]
    exact (isConnected_boundary.1.image _ e.symm.continuous.continuousOn).isPreconnected
  · refine key ?_
    rw [← TopManifold.image_boundary e.symm]
    exact (isConnected_boundary.2.image _ e.symm.continuous.continuousOn).isPreconnected
  · refine key ?_
    rw [TopManifold.boundary_eq_empty_of_chartedSpace]
    exact isPreconnected_empty

/-- A symbol of a fibration has one pair for each exceptional fibre. -/
theorem card_pairs [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M} {I : SeifertSymbol}
    (h : S.HasInvariants o I) :
    Multiset.card I.pairs = S.regularPartᶜ.ncard := by
  obtain ⟨-, r, V, σ, β, hV, -, -, -, -, hpairs⟩ := h
  have hcompl : S.regularPartᶜ = Set.range fun i : Fin r => S.fibreMk (V i.succ).centre := by
    ext b
    simp [hV.mem_regularPart_iff, eq_comm]
  have hinj : Function.Injective fun i : Fin r => S.fibreMk (V i.succ).centre :=
    hV.injective_centre.comp (Fin.succ_injective r)
  rw [hpairs, hcompl, Set.ncard_range_of_injective hinj]
  simp

/-- **Few homomorphisms to `ℤ/2`.** The fundamental group of a closed manifold on the list, other
than the flat one, has at most four. -/
theorem exists_injective_hom [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
    {S : SeifertFibration M} {I : SeifertSymbol} (hS : S.HasInvariants o I)
    (h : (I.orientableBase = true ∧ I.genus = 0 ∧ Multiset.card I.pairs ≤ 2) ∨
      (I.orientableBase = true ∧ I.genus = 0 ∧ ∃ x, I.pairs = {(2, 1), (2, 1), x}) ∨
      (I.orientableBase = false ∧ I.genus = 1 ∧ Multiset.card I.pairs ≤ 1)) :
    ∃ (x : M) (f : (FundamentalGroup M x →* Multiplicative (ZMod 2)) → ZMod 2 × ZMod 2),
      Function.Injective f := by
  obtain ⟨x⟩ : Nonempty M := inferInstance
  obtain ⟨b, ε, g, s⟩ := I
  rcases h with ⟨ho, hg, hc⟩ | ⟨ho, hg, y, hy⟩ | ⟨ho, hg, hc⟩
  · simp only at ho hg hc
    subst ho hg
    rcases (show Multiset.card s = 0 ∨ Multiset.card s = 1 ∨ Multiset.card s = 2 by omega)
      with h | h | h
    · rw [Multiset.card_eq_zero.1 h] at hS
      obtain ⟨E⟩ := nonempty_monoidHom_equiv (α := ![]) (β := ![]) hS x (ZMod 2)
      refine ⟨x, fun g => ((E g).1 0, 0), fun g g' e =>
        E.injective (Subtype.ext (funext fun i => ?_))⟩
      fin_cases i
      exact (Prod.mk.inj e).1
    · obtain ⟨y, rfl⟩ := Multiset.card_eq_one.1 h
      obtain ⟨E⟩ := nonempty_monoidHom_equiv (α := ![y.1]) (β := ![y.2]) hS x (ZMod 2)
      refine ⟨x, fun g => ((E g).1 0, (E g).1 1), fun g g' e =>
        E.injective (Subtype.ext (funext fun i => ?_))⟩
      fin_cases i
      exacts [(Prod.mk.inj e).1, (Prod.mk.inj e).2]
    · obtain ⟨y, z, rfl⟩ := Multiset.card_eq_two.1 h
      obtain ⟨E⟩ := nonempty_monoidHom_equiv (α := ![y.1, z.1]) (β := ![y.2, z.2]) hS x (ZMod 2)
      refine ⟨x, fun g => ((E g).1 0, (E g).1 1), fun g g' e =>
        E.injective (Subtype.ext (funext fun i => ?_))⟩
      have h1 := (E g).2.1
      have h2 := (E g').2.1
      obtain ⟨e0, e1⟩ := Prod.mk.inj e
      fin_cases i
      · exact e0
      · exact e1
      · rw [e0] at h1
        have := h1.symm.trans h2
        rw [Fin.sum_univ_two, Fin.sum_univ_two] at this
        exact add_left_cancel ((congrArg (· + _) e1.symm).trans this)
  · simp only at ho hg hy
    subst ho hg hy
    obtain ⟨E⟩ := nonempty_monoidHom_equiv (α := ![2, 2, y.1]) (β := ![1, 1, y.2]) hS x (ZMod 2)
    have h0 : ∀ g, (E g).1 0 = 0 := fun g => by
      have h : (2 : ℤ) • (E g).1 1 + (1 : ℤ) • (E g).1 0 = 0 := (E g).2.2 0
      rwa [one_smul, zsmul_eq_mul, show ((2 : ℤ) : ZMod 2) = 0 from rfl, zero_mul, zero_add] at h
    refine ⟨x, fun g => ((E g).1 1, (E g).1 2), fun g g' e =>
      E.injective (Subtype.ext (funext fun i => ?_))⟩
    have h1 := (E g).2.1
    have h2 := (E g').2.1
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    fin_cases i
    · exact (h0 g).trans (h0 g').symm
    · exact e1
    · exact e2
    · rw [(h0 g).trans (h0 g').symm] at h1
      have := h1.symm.trans h2
      rw [Fin.sum_univ_three, Fin.sum_univ_three] at this
      exact add_left_cancel ((congrArg (· + _) (congrArg₂ (· + ·) e1.symm e2.symm)).trans this)
  · simp only at ho hg hc
    subst ho hg
    have hc' : S.regularPartᶜ.ncard ≤ 1 := (card_pairs hS).symm.trans_le hc
    have hfin := S.finite_compl_regularPart_inter TopManifold.boundary_eq_empty_of_chartedSpace
      isCompact_univ
    rw [← Set.compl_eq_univ_sdiff] at hfin
    obtain ⟨x, a, b, hab⟩ := NormalSurfaces.SeifertClass.exists_closure_pair_eq_top S hS.1
      fun u hu v hv => (Set.ncard_le_one hfin).1 hc' u hu v hv
    refine ⟨x, fun g => ((g a).toAdd, (g b).toAdd), fun g g' e => ?_⟩
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    refine MonoidHom.eq_of_eqOn_dense hab ?_
    rintro _ (rfl | rfl)
    exacts [Multiplicative.toAdd.injective e1, Multiplicative.toAdd.injective e2]

/-- The flat manifold on the list has infinite first homology. -/
theorem card_abelianization_flat [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M} {I : SeifertSymbol}
    (hS : S.HasInvariants o I)
    (h : I = ⟨0, false, 2, 0⟩ ∨ I = ⟨-2, true, 0, {(2, 1), (2, 1), (2, 1), (2, 1)}⟩) (x : M) :
    Nat.card (Abelianization (FundamentalGroup M x)) = 0 := by
  have hzero : ∀ {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) 1 N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
      {o : Manifold.Orientation (𝓡 3) N} {S : SeifertFibration N} (y : N),
      S.HasInvariants o ⟨-2, true, 0, {(2, 1), (2, 1), (2, 1), (2, 1)}⟩ →
      Nat.card (Abelianization (FundamentalGroup N y)) = 0 := fun y h => by
    have := h.card_abelianization y
    norm_num at this
    exact_mod_cast this
  rcases h with rfl | rfl
  · have : ConnectedSpace Manifold.HalfTurn := Manifold.HalfTurn.proj_surjective.connectedSpace
      Manifold.HalfTurn.isLocalHomeomorph_proj.continuous
    obtain ⟨S₁, -, h₁⟩ := halfTurn_kleinSymbol Manifold.HalfTurn.orientation
    obtain ⟨S₂, -, h₂⟩ := halfTurn_sphereSymbol Manifold.HalfTurn.orientation
    obtain ⟨k, -, -⟩ := hS.exists_homeomorph h₁
    exact (Nat.card_congr (MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective k
      x)).abelianizationCongr.toEquiv).trans (hzero (k x) h₂)
  · exact hzero x hS

/-- **Not on the list**: a closed manifold over the sphere with four exceptional fibres of
multiplicity 2 and Euler number other than zero.  Its fundamental group has eight homomorphisms to
`ℤ/2`, and a manifold on the list has at most four or infinite first homology. -/
theorem not_four_two [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M}
    {b : ℤ} (hb : b ≠ -2)
    (hS : S.HasInvariants o ⟨b, true, 0, {(2, 1), (2, 1), (2, 1), (2, 1)}⟩) :
    ¬IsExceptionalManifold M := by
  intro h
  have := connectedSpace h
  have hfin : ∀ x : M, Nat.card (Abelianization (FundamentalGroup M x)) ≠ 0 := fun x h0 => by
    have := hS.card_abelianization x
    rw [h0] at this
    norm_num at this
    exact hb (by exact_mod_cast (by linarith : (b : ℚ) = -2))
  have hmany : ∀ (x : M) (f : (FundamentalGroup M x →* Multiplicative (ZMod 2)) →
      ZMod 2 × ZMod 2), ¬Function.Injective f := fun x f hf => by
    obtain ⟨E⟩ := nonempty_monoidHom_equiv (α := ![2, 2, 2, 2]) (β := ![1, 1, 1, 1]) hS x (ZMod 2)
    let v : ZMod 2 × ZMod 2 × ZMod 2 → Fin 5 → ZMod 2 := fun a =>
      ![0, a.1, a.2.1, a.2.2, a.1 + a.2.1 + a.2.2]
    have hv : ∀ a, b • v a 0 = ∑ i : Fin 4, v a i.succ ∧ ∀ i : Fin 4,
        ((![2, 2, 2, 2] i : ℕ) : ℤ) • v a i.succ + (![1, 1, 1, 1] i : ℤ) • v a 0 = 0 := fun a => by
      constructor
      · rw [show v a 0 = 0 from rfl, smul_zero]
        exact (by decide : ∀ a : ZMod 2 × ZMod 2 × ZMod 2,
          (0 : ZMod 2) = ∑ i : Fin 4, v a i.succ) a
      · exact (by decide : ∀ (a : ZMod 2 × ZMod 2 × ZMod 2) (i : Fin 4),
          ((![2, 2, 2, 2] i : ℕ) : ℤ) • v a i.succ + (![1, 1, 1, 1] i : ℤ) • v a 0 = 0) a
    have := Fintype.card_le_of_injective (fun a => f (E.symm ⟨v a, hv a⟩)) fun a a' haa => by
      have := congrArg Subtype.val (E.symm.injective (hf haa))
      exact Prod.ext (congrFun this 1) (Prod.ext (congrFun this 2) (congrFun this 3))
    simp [ZMod.card] at this
  obtain ⟨_, _, o', S', I, -, hS', hX⟩ := closed_iff.1 h
  obtain ⟨x⟩ : Nonempty M := inferInstance
  rcases hX with h | h | ⟨ho, hg, hc, -⟩ | h
  · obtain ⟨x, f, hf⟩ := exists_injective_hom hS' (Or.inl h)
    exact hmany x f hf
  · obtain ⟨x, f, hf⟩ := exists_injective_hom hS' (Or.inr (Or.inl h))
    exact hmany x f hf
  · obtain ⟨x, f, hf⟩ := exists_injective_hom hS' (Or.inr (Or.inr ⟨ho, hg, hc⟩))
    exact hmany x f hf
  · exact hfin x (card_abelianization_flat hS' h x)

/-- **Lens spaces, `S³` and `S¹ × S²`**: a closed manifold fibred over the sphere with at most two
exceptional fibres is exceptional, and so is one fibred over the projective plane with one. -/
theorem of_base [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] (o : Manifold.Orientation (𝓡 3) M) (S : SeifertFibration M)
    (h : Surface.IsOfType (Quotient S.fibres) 0 0 0 ∧ S.regularPartᶜ.ncard ≤ 2 ∨
      Surface.IsNonorientableOfGenus (Quotient S.fibres) 1 ∧ S.regularPartᶜ.ncard = 1) :
    IsExceptionalManifold M := by
  obtain ⟨I, ⟨hI, hS⟩, -⟩ := S.existsUnique_normalised o
  refine Or.inr (Or.inr ⟨_, inferInstance, o, S, I, hI, hS, ?_⟩)
  have hc := card_pairs hS
  rcases h with ⟨hB, h⟩ | ⟨hB, h⟩
  · obtain ⟨ho, hg⟩ := Surface.closedType_unique (b' := true) (g' := 0) hS.1 (by simpa using hB)
    exact Or.inl ⟨ho, hg, hc.trans_le h⟩
  · obtain ⟨ho, hg⟩ := Surface.closedType_unique (b' := false) (g' := 1) hS.1
      (by simpa using hB)
    refine Or.inr (Or.inr (Or.inl ⟨ho, hg, (hc.trans h).le, Or.inr fun h0 => ?_⟩))
    rw [h0, h] at hc
    simp at hc

/-- A closed manifold fibred over the sphere with at most two exceptional fibres is on the list. -/
theorem of_fibration [CompactSpace M] [ConnectedSpace M] (S : SeifertFibration M)
    (hM : TopManifold.boundary 3 M = ∅) (hB : Nonempty (Quotient S.fibres ≃ₜ OnePoint ℂ))
    (h : S.regularPartᶜ.ncard ≤ 2) : IsExceptionalManifold M := by
  obtain ⟨_, _, cs, _, ⟨o⟩⟩ := S.isOrientableManifold
  have : BoundarylessManifold (𝓡∂ 3) M := ModelWithCorners.Boundaryless.of_boundary_eq_empty (by
    rw [← TopManifold.boundary_eq_modelBoundary, hM])
  have : T2Space (Manifold.OverEuclidean 3 M) := ‹T2Space M›
  have : CompactSpace (Manifold.OverEuclidean 3 M) := ‹CompactSpace M›
  have : ConnectedSpace (Manifold.OverEuclidean 3 M) := ‹ConnectedSpace M›
  exact of_base (M := Manifold.OverEuclidean 3 M) (Manifold.OverEuclidean.orientation 3 o) S
    (Or.inl ⟨Surface.isOfType_onePoint_complex.of_homeomorph hB.some.symm, h⟩)

/-- **Lens spaces**: every quotient `L(p, q)` of the 3-sphere is on the list. -/
theorem lensSpace {p : ℕ} {q : ℤ} (hp : 0 < p) (h : IsCoprime (p : ℤ) q) :
    IsExceptionalManifold (LensSpace p q) := by
  have hp' : (0 : ℤ) < p := Int.natCast_pos.2 hp
  obtain ⟨n, hn, hnq⟩ : ∃ n : ℕ, n ≠ 0 ∧ (n : ℤ) ≡ q [ZMOD p] := by
    refine ⟨(q % p + p).toNat, ?_, ?_⟩
    · have := Int.emod_nonneg q hp'.ne'
      omega
    · rw [Int.toNat_of_nonneg (by have := Int.emod_nonneg q hp'.ne'; omega)]
      simpa using Int.mod_modEq q p
  have hpn : IsCoprime (p : ℤ) (n : ℤ) := by
    obtain ⟨k, hk⟩ := hnq.dvd
    rw [show (n : ℤ) = q + p * -k by linear_combination -hk]
    exact h.add_mul_left_right _
  obtain ⟨e, -⟩ := ComplexSphere.exists_homeomorph_of_modEq (f := LensSpace.mk p n)
    (g := LensSpace.mk p q) isQuotientMap_quotient_mk' isQuotientMap_quotient_mk'
    (Circle.isPrimitiveRoot_exp_two_pi_div p hp.ne').pow_eq_one (LensSpace.mk_eq_mk_iff p n)
    (LensSpace.mk_eq_mk_iff p q) hnq
  refine of_homeomorph e ?_
  obtain ⟨cs, _, hloc⟩ := LensSpace.exists_chartedSpace_isManifold_smooth p hp n hpn
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (LensSpace p n) := cs
  have hπ : IsLensSpaceProjection (𝓡 3) p n (LensSpace.mk p n) :=
    ⟨hloc, isQuotientMap_quotient_mk'.surjective, fun _ _ => Iff.rfl⟩
  obtain ⟨o, -⟩ := hπ.exists_orientation
  have hq : Topology.IsQuotientMap (LensSpace.mk p n) := isQuotientMap_quotient_mk'
  have := ComplexSphere.compactSpace_of_isQuotientMap hq
  have := ComplexSphere.connectedSpace_of_isQuotientMap hq
  have := hπ.t2Space hp
  have : IsManifold (𝓡 3) 1 (LensSpace p n) := .of_le (n := ∞) (by simp)
  obtain ⟨S, hB, h1⟩ := LensFibration.exists_seifertFibration hp.ne' hn hpn
    (SeifertBlocks.isOrientableManifold_of_orientation o)
  have hb : TopManifold.boundary 3 (LensSpace p n) = ∅ :=
    TopManifold.boundary_eq_empty_of_chartedSpace
  exact of_fibration (M := LensSpace p n) S hb hB (h1.trans one_le_two)

/-- **The product** `S² × S¹` is on the list. -/
theorem sphereCircle :
    IsExceptionalManifold (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  set F := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  have hF : ∀ x : F, ∃ j : ℂ → F, Topology.IsOpenEmbedding j ∧ j 0 = x := by
    intro x
    let φ := stereographic' 2 (-x)
    have ht : φ.target = Set.univ := stereographic'_target _
    have hx : x ∈ φ.source := by
      rw [stereographic'_source]
      exact fun h => ne_neg_of_mem_unit_sphere ℝ x h
    let c : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
      Complex.orthonormalBasisOneI.repr.toHomeomorph.trans (Homeomorph.addRight (φ x))
    refine ⟨φ.symm ∘ c, (φ.symm.isOpenEmbedding ht).comp c.isOpenEmbedding, ?_⟩
    simp [c, φ.left_inv hx]
  have hM : IsOrientableManifold (F × Circle) :=
    (isOrientableManifold_circle_prod
      ⟨Manifold.OverHalfSpace.orientation 2 (Manifold.sphereOrientation 2)⟩).of_homeomorph
      ((Homeomorph.prodComm _ _).trans
        ((Manifold.OverHalfSpace.diffeomorph 2 F 1).toHomeomorph.symm.prodCongr
          (Homeomorph.refl Circle)))
  obtain ⟨S, ⟨e⟩, hS⟩ := exists_seifertFibration_prod_circle hF hM
  have : ConnectedSpace F :=
    Subtype.connectedSpace (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  refine of_fibration S (TopManifold.boundary_eq_empty_of_forall_exists_chart fun p =>
    TopManifold.exists_chart_prod (k := 2) (m := 1)
      ⟨chartAt (EuclideanSpace ℝ (Fin 2)) p.1, mem_chart_source _ p.1⟩
      (TopManifold.exists_chart_circle p.2)) ⟨e.trans ?_⟩ (by simp [hS])
  exact (onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ) (by simp)).symm

/-- **Prism manifolds**: `M(0, 0; 1/2, -1/2, r)` is on the list for every slope `r`. -/
theorem prism_manifold {r : ℚ} (h : IsSeifertManifold 0 0 [1 / 2, -1 / 2, r] M) :
    IsExceptionalManifold M := by
  obtain ⟨_, _, o, S, I, hI, hS, ho, hg, hp⟩ :=
    exists_hasInvariants_of_isSeifertManifold ![1 / 2, -1 / 2, r] h
  refine Or.inr (Or.inr ⟨_, inferInstance, o, S, I, hI, hS, ?_⟩)
  have h1 : (1 / 2 : ℚ).den = 2 := by norm_num
  have h2 : (-1 / 2 : ℚ).den = 2 := by norm_num
  change _ = Multiset.filter (· ≠ 1) {(1 / 2 : ℚ).den, (-1 / 2 : ℚ).den, r.den} at hp
  rw [h1, h2] at hp
  by_cases hr : r.den = 1
  · refine Or.inl ⟨ho, hg, ?_⟩
    rw [← Multiset.card_map Prod.fst, hp, hr]
    rfl
  · have htwo : ∀ x ∈ I.pairs, x.1 = 2 → x = (2, 1) := fun x hx h => by
      obtain ⟨h0, h1, -⟩ := hI x hx
      exact Prod.ext h (by rw [h] at h1; push_cast at h1; omega)
    rw [Multiset.filter_eq_self.2 (by simp [hr])] at hp
    obtain ⟨x, hx, hx2, h3⟩ := (Multiset.map_eq_cons _ _ _ _).2 hp
    obtain ⟨y, hy, hy2, h4⟩ := (Multiset.map_eq_cons _ _ _ _).2 h3
    obtain ⟨z, hz, -⟩ := Multiset.map_eq_singleton.1 h4
    refine Or.inr (Or.inl ⟨ho, hg, z, ?_⟩)
    rw [← Multiset.cons_erase hx, ← Multiset.cons_erase hy, hz, htwo x hx hx2,
      htwo y (Multiset.mem_of_mem_erase hy) hy2]
    rfl

/-- The prism manifolds have a second fibration, `M(0, 0; 1/2, -1/2, r) = M(-1, 0; 1/r)`, which
puts the same manifolds on the list. -/
theorem prism_manifold_crosscap {r : ℚ} (hr : r ≠ 0) :
    (IsSeifertManifold (-1) 0 [r⁻¹] M ↔ IsSeifertManifold 0 0 [1 / 2, -1 / 2, r] M) ∧
      (IsSeifertManifold (-1) 0 [r⁻¹] M → IsExceptionalManifold M) :=
  ⟨(CrosscapFilling.isSeifertManifold_iff hr M).symm,
    fun h => prism_manifold ((CrosscapFilling.isSeifertManifold_iff hr M).2 h)⟩

/-- A closed manifold fibred over the sphere with at most two exceptional fibres is `S³`, a lens
space or `S² × S¹`. -/
theorem sphere_or_lens_or_product [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (o : Manifold.Orientation (𝓡 3) M) (S : SeifertFibration M)
    (hB : Surface.IsOfType (Quotient S.fibres) 0 0 0) (h : S.regularPartᶜ.ncard ≤ 2) :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∨
      (∃ (p : ℕ) (q : ℤ), 2 ≤ p ∧ IsCoprime (p : ℤ) q ∧ Nonempty (M ≃ₜ LensSpace p q)) ∨
      Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) := by
  obtain ⟨I, ⟨-, hS⟩, -⟩ := S.existsUnique_normalised o
  obtain ⟨-, r, V, σ, β, hV, -, -, -, -, hpairs⟩ := id hS
  have hr : r ≤ 2 := by simpa [hpairs] using (card_pairs hS).trans_le h
  have := S.t2Space_fibreSpace
  obtain ⟨_⟩ := S.nonempty_chartedSpace_fibreSpace
    (TopManifold.boundary_eq_empty_of_chartedSpace (n := 3))
  have : ConnectedSpace (Quotient S.fibres) :=
    S.fibreMk_surjective.connectedSpace S.continuous_fibreMk
  obtain ⟨f⟩ := Surface.nonempty_homeomorph_of_closedType (b := true) (by simpa using hB)
    (by simpa using Surface.isOfType_onePoint_complex)
  let tgt : Fin 2 → OnePoint ℂ := ![((0 : ℂ) : OnePoint ℂ), OnePoint.infty]
  have htgt : Function.Injective tgt := fun i i' e => by
    fin_cases i <;> fin_cases i' <;> simp_all [tgt]
  obtain ⟨g, -, hg⟩ := SurfaceHomogeneous.exists_homeo_comp_eq
    (a := fun i : Fin r => S.fibreMk (V i.succ).centre)
    (b := fun i : Fin r => f.symm (tgt (Fin.castLE hr i)))
    (hV.injective_centre.comp (Fin.succ_injective r))
    (f.symm.injective.comp (htgt.comp (Fin.castLE_injective hr)))
  refine SeifertFibration.sphere_or_lensSpace_or_product o (g.trans f) fun b hb => ?_
  obtain ⟨i, rfl⟩ : ∃ i : Fin r, b = S.fibreMk (V i.succ).centre := by
    simpa [hV.mem_regularPart_iff] using hb
  simp only [Homeomorph.trans_apply, hg, f.apply_symm_apply]
  generalize Fin.castLE hr i = k
  fin_cases k <;> simp [tgt]

/-- **The closed manifolds of the list by name**: `S³`, lens spaces and `S² × S¹`; the others are
fibred over the sphere with three or four exceptional fibres, or over the projective plane or the
Klein bottle. -/
theorem names [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] [CompactSpace M]
    (h : IsExceptionalManifold M) :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∨
      (∃ (p : ℕ) (q : ℤ), 2 ≤ p ∧ IsCoprime (p : ℤ) q ∧ Nonempty (M ≃ₜ LensSpace p q)) ∨
      Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) ∨
      ∃ S : SeifertFibration M,
        Surface.IsOfType (Quotient S.fibres) 0 0 0 ∧
          (S.regularPartᶜ.ncard = 3 ∨ S.regularPartᶜ.ncard = 4) ∨
        Surface.IsNonorientableOfGenus (Quotient S.fibres) 1 ∧ S.regularPartᶜ.ncard ≤ 1 ∨
        Surface.IsNonorientableOfGenus (Quotient S.fibres) 2 ∧ S.regularPartᶜ.ncard = 0 := by
  have := connectedSpace h
  obtain ⟨_, _, o, S, I, hI, hS, hX⟩ := closed_iff.1 h
  have hB := hS.1
  have hn := card_pairs hS
  rcases hX with ⟨ho, hg, hc⟩ | ⟨ho, hg, x, hx⟩ | ⟨ho, hg, hc, -⟩ | rfl | rfl
  · rw [if_pos ho, hg] at hB
    rcases sphere_or_lens_or_product o S hB (hn.symm.trans_le hc) with h | h | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h))]
  all_goals refine Or.inr (Or.inr (Or.inr ⟨S, ?_⟩))
  · rw [if_pos ho, hg] at hB
    exact Or.inl ⟨hB, Or.inl (by simpa [hx] using hn.symm)⟩
  · rw [ho, hg] at hB
    exact Or.inr (Or.inl ⟨by simpa using hB, hn.symm.trans_le hc⟩)
  · exact Or.inr (Or.inr ⟨by simpa using hB, hn.symm⟩)
  · exact Or.inl ⟨by simpa using hB, Or.inr hn.symm⟩

/-- The 3-sphere is on the list: it has the invariants `(-1; o, 0; (2, 1))`. -/
theorem sphere : IsExceptionalManifold (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  refine Or.inr (Or.inr ⟨inferInstance, inferInstance, Manifold.sphereOrientation 3,
    SphereOneTwo.fibration, ⟨-1, true, 0, {(2, 1)}⟩, fun x hx => ?_,
    ⟨by simpa using SphereOneTwo.isOfType_base, 1, SphereOneTwo.tubes, SphereOneTwo.slice,
      ![-1, 1], SphereOneTwo.tubes_isTubeSystem.1,
      Fin.forall_fin_two.2 ⟨SphereOneTwo.isPositive_regular, SphereOneTwo.isPositive_singular.1⟩,
      SphereOneTwo.tubes_isTubeSystem.2, Fin.forall_fin_two.2 SphereOneTwo.boundaryPair_values,
      rfl, rfl⟩, Or.inl ⟨rfl, rfl, by simp⟩⟩)
  rw [Multiset.mem_singleton] at hx
  subst hx
  exact ⟨by norm_num, by norm_num, Int.isCoprime_iff_gcd_eq_one.2 (by decide)⟩

open Manifold in
/-- The half-turn manifold, `S¹ ×~ S¹ ×~ S¹`, is on the list through each of two fibrations, one
over the sphere and one over the Klein bottle: here the normalised invariants do not belong to the
manifold. -/
theorem halfTurn (o : Manifold.Orientation (𝓡 3) HalfTurn) :
    IsExceptionalManifold HalfTurn ∧ ∃ (S S' : SeifertFibration HalfTurn) (I I' : SeifertSymbol),
      I.IsNormalised ∧ S.HasInvariants o I ∧ IsSymbol I ∧
      I'.IsNormalised ∧ S'.HasInvariants o I' ∧ IsSymbol I' ∧
      I.orientableBase = true ∧ I'.orientableBase = false := by
  obtain ⟨S, hI, hS⟩ := halfTurn_sphereSymbol o
  obtain ⟨S', hI', hS'⟩ := halfTurn_kleinSymbol o
  exact ⟨Or.inr (Or.inr ⟨_, inferInstance, o, S, _, hI, hS, (flat (-2)).2.2 rfl⟩), S, S', _, _, hI,
    hS, (flat (-2)).2.2 rfl, hI', hS', (flat 0).1.2 rfl, rfl, rfl⟩

end FurtherTheory.ExceptionalListTests
