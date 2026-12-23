import Canon.Other.Proofs.Lemmas.Knot.CodeRealisation.Link
import Canon.Other.Proofs.Lemmas.KnotPolynomial.JonesSkein
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.DeadCrossing
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Uniqueness

/-!
# The skein value with the Jones parameters

The Kauffman bracket with the writhe factor, signed by the number of components, satisfies the
skein relation with `v = A⁻⁴` and `z = A² - A⁻²` and takes the value `(A² + A⁻²) ^ c` on `c`
circles, so that it is the skein value of every planar code.

## Main results

* `Canon.LinkDiagram.numComponents_smooth_add_one_or`
* `Canon.LinkDiagram.map_jonesBracket_eq_skeinValue`
-/

noncomputable section

open LaurentPolynomial

namespace Canon

/-- A multiple of a skein function is a skein function. -/
theorem SkeinState.IsSkeinFunction.const_mul {X R : Type*} [DecidableEq X] [CommRing R] {v : Rˣ}
    {z : R} {g : ℕ → R} {n : ℕ} {F : Equiv.Perm (X × Bool) → Finset X → (X → Bool) → R}
    (hF : IsSkeinFunction v z g n F) (k : R) :
    IsSkeinFunction v z (fun c => k * g c) n fun σ S o => k * F σ S o := by
  refine ⟨fun σ S hS hn x hx o ho => ?_, fun σ S hS hn o o' h => ?_,
    fun σ S ts o hS hn hts ho => ?_⟩
  · have h := hF.skein σ S hS hn x hx o ho
    simp only [smoothTerm, Units.val_neg] at h ⊢
    linear_combination k * h
  · simp only [hF.dependsOn σ S hS hn h]
  · simp only [hF.value σ S ts o hS hn hts ho]

namespace LinkDiagram

/-- The number of components of a smoothing is that of the cycles of the smoothed successor. -/
theorem numComponents_smooth_eq_numCycles (D : LinkDiagram) (c : Fin D.numCrossings) :
    (D.smooth c).numComponents =
      SkeinState.numCycles (SkeinState.smoothPerm D.visitPerm c) + D.numFreeCircles := by
  obtain ⟨E, hE, hnd, hav, hhit⟩ := (D.isReturn_smooth c).exists_avoiding
  rw [(D.smooth c).numComponents_eq_numCycles,
    (D.isReturn_smooth c).numCycles_eq (D.unskip_injective c) hE hnd hav hhit,
    D.length_avoiding_eq_loopsAt c hE hnd hav hhit]
  show _ + (D.numFreeCircles + D.loopsAt c (!D.isPositive c)) = _
  omega

/-- An oriented smoothing puts in or takes away one component. -/
theorem numComponents_smooth_add_one_or (D : LinkDiagram) (c : Fin D.numCrossings) :
    (D.smooth c).numComponents + 1 = D.numComponents ∨
      (D.smooth c).numComponents = D.numComponents + 1 := by
  rw [numComponents_smooth_eq_numCycles, D.numComponents_eq_numCycles]
  by_cases h : D.visitPerm.SameCycle (c, false) (c, true)
  · have := (SkeinState.smoothPerm_of_sameCycle h).1
    omega
  · have := (SkeinState.smoothPerm_of_not_sameCycle h).1
    omega

/-- The bracket with the writhe factor and the sign `(-1) ^ c` for `c` components. -/
def jonesBracket (D : LinkDiagram) : ℤ[T;T⁻¹] :=
  C (((D.numComponents : ℤ) + D.writhe).negOnePow : ℤ) * T (-3 * D.writhe) * D.kauffmanBracket

variable {D D' : LinkDiagram}

theorem jonesBracket_eq_mul :
    D.jonesBracket = C (((D.numComponents : ℤ)).negOnePow : ℤ) *
      (C ((D.writhe.negOnePow : ℤˣ) : ℤ) * T (-3 * D.writhe) * D.kauffmanBracket) := by
  rw [jonesBracket, Int.negOnePow_add, Units.val_mul, map_mul]
  ring

/-- The signed bracket with the writhe factor is invariant under Reidemeister equivalence. -/
theorem ReidemeisterEquiv.jonesBracket_eq (h : D.ReidemeisterEquiv D') :
    D.jonesBracket = D'.jonesBracket := by
  rw [jonesBracket_eq_mul, jonesBracket_eq_mul, h.writheFactor_mul_kauffmanBracket_eq,
    h.numComponents_eq]

/-- The skein relation of the signed bracket. -/
theorem jonesBracket_skein {Dp Dm D₀ : LinkDiagram} (h : IsSkeinTriple Dp Dm D₀) :
    T 4 * Dp.jonesBracket - T (-4) * Dm.jonesBracket = (T 2 - T (-2)) * D₀.jonesBracket := by
  obtain ⟨c, hc, hm, h₀⟩ := h
  have em : Dm.ReidemeisterEquiv (Dp.switchCrossing c) :=
    Relation.EqvGen.rel _ _ (Or.inl hm)
  have e₀ : D₀.ReidemeisterEquiv (Dp.smooth c) := Relation.EqvGen.rel _ _ (Or.inl h₀)
  have hne₀ := Dp.numComponents_smooth_ne_zero c
  have hsign : (((Dp.smooth c).numComponents : ℤ)).negOnePow =
      -((Dp.numComponents : ℤ)).negOnePow := by
    rcases Dp.numComponents_smooth_add_one_or c with e | e
    · rw [← e]; simp [Int.negOnePow_succ]
    · rw [e]; simp [Int.negOnePow_succ]
  have hJ : ∀ E : LinkDiagram, E.numComponents ≠ 0 → E.jonesBracket =
      C (((E.numComponents : ℤ)).negOnePow : ℤ) * circleValue * E.jonesPolynomialA := fun E hE => by
    rw [jonesBracket_eq_mul, jonesPolynomialA,
      ← E.toUnorientedDiagram.circleValue_mul_reducedKauffmanBracket
        (E.numComponents_ne_zero_iff.1 hE),
      show (-3 * E.writhe).negOnePow = E.writhe.negOnePow from
        (Int.negOnePow_eq_iff _ _).2 ⟨-2 * E.writhe, by ring⟩]
    ring
  have hswitch : (Dp.switchCrossing c).numComponents = Dp.numComponents := by
    rw [numComponents_eq_numCycles, numComponents_eq_numCycles, visitPerm_switchCrossing]
    rfl
  have hnep : Dp.numComponents ≠ 0 :=
    Dp.numComponents_ne_zero_iff.2 (Or.inl (Fin.pos c).ne')
  rw [em.jonesBracket_eq, e₀.jonesBracket_eq, hJ _ hnep, hJ _ (hswitch ▸ hnep), hJ _ hne₀,
    hsign, hswitch, Units.val_neg, map_neg]
  linear_combination (C (((Dp.numComponents : ℤ)).negOnePow : ℤ) * circleValue) *
    jonesPolynomialA_skein (Dp := Dp) (Dm := Dp.switchCrossing c) (D₀ := Dp.smooth c)
      ⟨c, hc, isIso_refl _, isIso_refl _⟩

/-- The signed bracket of `c` circles. -/
theorem jonesBracket_circles (n : ℕ) : (circles n).jonesBracket = (T 2 + T (-2)) ^ n := by
  have : IsEmpty (Fin (circles n).numCrossings) := Fin.isEmpty
  have hw : (circles n).writhe = 0 := by simp [writhe]
  have hn : (circles n).numComponents = n := by
    rw [numComponents_eq_numCycles, SkeinState.numCycles,
      Nat.card_of_isEmpty, zero_add]
    rfl
  have hb : (circles n).kauffmanBracket = circleValue ^ n := by
    rw [UnorientedDiagram.kauffmanBracket, Fintype.sum_subsingleton _ ∅]
    have e : (circles n).stateCircles ∅ = n := by
      show numClassesUnder (circles 0).edge ((circles 0).smoothPartner ∅) + n = n
      rw [show numClassesUnder (circles 0).edge ((circles 0).smoothPartner ∅) = 0 by decide,
        zero_add]
    rw [e]
    show T ((0 : ℤ) - 2 * ((0 : ℕ) : ℤ)) * _ = _
    simp
  rw [jonesBracket, hn, hw, hb, circleValue]
  simp only [add_zero, mul_zero, T_zero, mul_one, Int.negOnePow_def, zpow_natCast,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, map_pow, map_neg, map_one]
  rw [← mul_pow]
  congr 1
  ring

/-- Under a map that sends `A⁻⁴` to `v` and `A² - A⁻²` to `z` the signed bracket of a planar code
is its skein value. -/
theorem map_jonesBracket_eq_skeinValue {R : Type*} [CommRing R] (φ : ℤ[T;T⁻¹] →+* R) {v : Rˣ}
    {z : R} (hv : (v : R) = φ (T (-4))) (hv' : (↑v⁻¹ : R) = φ (T 4))
    (hz : z = φ (T 2 - T (-2))) {g : ℕ → R}
    (hg : ∀ c, 1 ≤ c → z * g (c + 1) = ((↑v⁻¹ : R) - v) * g c)
    (hg' : ∀ c, g c = φ ((T 2 + T (-2)) ^ c)) (hD : D.IsPlanar) :
    φ D.jonesBracket = skeinValue hg D := by
  choose E hE using Link.exists_represents
  have hwd : ∀ (L : Link) (D' : LinkDiagram), D'.Represents L →
      φ (E L).jonesBracket - skeinValue hg (E L) = φ D'.jonesBracket - skeinValue hg D' :=
    fun L D' h => by
      rw [((hE L).reidemeisterEquiv h (Link.isIsotopic_refl L)).jonesBracket_eq,
        skeinValue_eq_of_represents hg (hE L) h]
  let f : Link → R := fun L => φ (E L).jonesBracket - skeinValue hg (E L)
  have hiso : ∀ L L', L.IsIsotopic L' → f L = f L' := fun L L' h =>
    hwd L (E L') ((represents_iff_of_isIsotopic h).2 (hE L'))
  have hskein : ∀ Lp Lm L₀ : Link, Lp.IsSkeinTriple Lm L₀ →
      (↑v⁻¹ : R) • f Lp - (v : R) • f Lm = z • f L₀ := by
    rintro Lp Lm L₀ ⟨Dp, Dm, D₀, ⟨c, hc, hm, h₀⟩, hrp, hrm, hr₀⟩
    simp only [f, smul_eq_mul, hwd Lp Dp hrp, hwd Lm Dm hrm, hwd L₀ D₀ hr₀]
    have h₁ := congrArg φ (jonesBracket_skein (Dp := Dp) (Dm := Dm) (D₀ := D₀) ⟨c, hc, hm, h₀⟩)
    rw [map_sub, map_mul, map_mul, map_mul, ← hv, ← hv', ← hz] at h₁
    have h₂ := Dp.skeinValue_skein hg c hrp.isPlanar
      (h₀.toUnoriented.isPlanar_iff.1 hr₀.isPlanar) hc
    rw [← skeinValue_eq_of_isIso hg hm hrm.isPlanar,
      ← skeinValue_eq_of_isIso hg h₀ hr₀.isPlanar] at h₂
    linear_combination h₁ - h₂
  have h0 : ∀ L, f L = 0 := Canon.eq_zero_of_skein f hiso hskein fun L hL => by
    rw [hiso _ _ hL.isIsotopic_unlink]
    simp only [f, hwd _ _ (KnotExample.circles_isProjectionOf_unlink _).represents]
    rw [jonesBracket_circles, skeinValue_of_numCrossings_eq_zero hg rfl, hg']
    exact sub_self _
  obtain ⟨L, hL⟩ := IsPlanar.exists_represents hD
  have := h0 L
  simp only [f, hwd L D hL] at this
  exact sub_eq_zero.1 this

end LinkDiagram

end Canon
