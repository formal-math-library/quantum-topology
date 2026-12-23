/-
Products of mixed chords modulo two and reflections of a knot.
-/
import Canon.Lemmas.Supplements.KnotContact.LinkSymmetry
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.SameDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Point.HalfTurn

/-!
# Products of mixed chords and reflections

If no pure chord of a link has degree zero, then the product of two mixed chords of lowest degree
counts discs with these two ends only.  A reflection of the knot that fixes the point acts on these
discs and reverses the turns of their boundaries along the knot.  So modulo two, and for the value
`1` of the longitude, the discs between two chords with different feet in the plane of the
reflection cancel in pairs.

## Main results

* `Supplements.LinkSymmetry.hasTwoTops`: the ends of the discs.
* `Supplements.LinkSymmetry.eq_zero_of_linkChord_eq`: the product of two chords that a reflection
  fixes.
* `Supplements.LinkSymmetry.eq_zero_of_linkChord`: the products of two chords and of their images.
-/

open KnotContact

noncomputable section

namespace Supplements.LinkSymmetry

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} {a b : LinkChord K p}
  {D : LinkDisc K p J} {N : ℝ → Space} {coord : LinkChord K p → Bool → ℝ × ℝ}

section TwoTops

variable (hpure : ∀ d : LinkChord K p, d.IsPure → d.degree ≠ 0) (hab : a.degree + b.degree = 1)

include hpure hab

/-- If no pure chord has degree zero, then the discs that the product counts in lowest degree have
no other ends. -/
theorem hasTwoTops (hD : IsProductDisc a b D) : D.HasTwoTops a b := by
  obtain ⟨⟨-, h0, h1, -, h2⟩, htop, hlast, hneg, hdim⟩ := hD
  let l : Fin D.arity := ⟨D.arity - 1, by omega⟩
  have hl : D.chord l = b := hlast l (Nat.sub_add_cancel h0)
  have h3 (i : Fin D.arity) (hi : i ≠ l) : (i : ℕ) < D.arity - 1 := by
    have := Fin.val_ne_of_ne hi
    simp only [l] at this
    omega
  have h4 : ∑ i ∈ Finset.univ.erase l, (D.chord i).degree = 0 := by
    rw [LinkDisc.dimension, ← Finset.add_sum_erase _ _ (Finset.mem_univ l), htop, hl,
      if_pos h1, Finset.sum_congr rfl fun i hi => by
        rw [h2 i (h3 i (Finset.ne_of_mem_erase hi)), if_neg Bool.false_ne_true],
      Finset.sum_neg_distrib, ← Nat.cast_sum] at hdim
    omega
  have h5 (i : Fin D.arity) : i = l := by
    by_contra hi
    have := h3 i hi
    exact hpure _ (hneg i (by omega))
      (Finset.sum_eq_zero_iff.1 h4 i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩))
  refine ⟨htop, ?_, fun i => h5 i ▸ ⟨hl, h1⟩⟩
  have := congrArg Fin.val (h5 ⟨0, h0⟩)
  simp only [l] at this
  omega

/-- The word of a disc with two ends, both positive, is a class of the torus. -/
private theorem exists_class (hD : IsProductDisc a b D) {w : ChordWord (AnyPureChord K p)}
    (hw : HasProductWord N coord D w) :
    ∃ γ, D.HasArcClass N coord 0 γ ∧ w = Monoid.Coprod.inl γ := by
  obtain ⟨m, hm, β, c, ⟨_, -, hβ⟩, rfl⟩ := hw
  obtain rfl : m = 0 := by
    have := (hasTwoTops hpure hab hD).2.1
    omega
  exact ⟨β 0, hβ 0, by simp [alternatingWord]⟩

/-- The value of a product modulo two is a sum over the classes of discs. -/
private theorem exists_discs {cap cocap : LinkChord K p → EndOperator}
    {x : ChordAlgebra (AnyPureChord K p)} {S : Type} [CommRing S] [CharP S 2]
    {φ : ChordAlgebra (PureChord K p 0) →+* S}
    (hx : IsSignedCount cap cocap (IsProductDisc (J := J) a b) (HasProductWord N coord)
      wordElement x) :
    ∃ (n : ℕ) (D : Fin n → LinkDisc K p J) (γ : Fin n → Multiplicative (ℤ × ℤ)),
      (∀ i, IsProductDisc a b (D i) ∧ (D i).HasArcClass N coord 0 (γ i)) ∧
      (∀ i j, (D i).IsSame (D j) → i = j) ∧
      (∀ E, IsProductDisc a b E → ∃ i, (D i).IsSame E ∧ E.HasArcClass N coord 0 (γ i)) ∧
      φ (toDegreeZero x) = ∑ i, φ (wordElement (Monoid.Coprod.inl (γ i))) := by
  obtain ⟨n, D, σ, w, h1, h2, h3, rfl⟩ := hx
  choose γ hγ using fun i => exists_class hpure hab (h1 i).1 (h1 i).2.2
  refine ⟨n, D, γ, fun i => ⟨(h1 i).1, (hγ i).1⟩, h2, fun E hE => ?_, ?_⟩
  · obtain ⟨i, hi, -, hw⟩ := h3 E hE
    obtain ⟨δ, hδ, hwδ⟩ := exists_class hpure hab hE hw
    exact ⟨i, hi, Monoid.Coprod.inl_injective ((hγ i).2.symm.trans hwδ) ▸ hδ⟩
  · rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h4 : toDegreeZero (wordElement (w i)) =
        (wordElement (Monoid.Coprod.inl (γ i)) : ChordAlgebra (PureChord K p 0)) := by
      rw [(hγ i).2]
      simp [toDegreeZero, wordElement]
    rw [map_zsmul, map_zsmul, h4]
    rcases Int.units_eq_one_or (σ i) with h5 | h5 <;> simp [h5, CharTwo.neg_eq]

end TwoTops

/-- Being the same disc is transitive for the discs that the product counts. -/
private theorem isSame_trans (hK : ∀ s, K 0 s ≠ p) {D E F : LinkDisc K p J}
    {a b a' b' : LinkChord K p} (hD : IsProductDisc a b D) (hE : IsProductDisc a' b' E)
    (hF : IsProductDisc a b F) (h : D.IsSame E) (h' : E.IsSame F) : D.IsSame F := by
  rw [LinkDisc.isSame_iff hK (.inr ⟨hD.1, hE.1⟩)] at h
  rw [LinkDisc.isSame_iff hK (.inr ⟨hE.1, hF.1⟩)] at h'
  exact (LinkDisc.isSame_iff hK (.inr ⟨hD.1, hF.1⟩)).2 ((HalfMap.isMoved_equivalence _).trans h h')

variable {σ : KnotSymmetry K} (hp : σ.map p = p) (hJ : σ.carry J = J)

/-- The image of a chord under a reflection goes back to the chord. -/
private theorem linkChord_linkChord (hσ : ∀ v, σ.map (σ.map v) = v) (c : LinkChord K p) :
    linkChord σ hp (linkChord σ hp c) = c :=
  LinkChord.ext (Prod.ext (hσ _) (hσ _)) rfl

/-- The image of a disc under a reflection goes back to the disc. -/
private theorem isSame_linkDisc_linkDisc (hσ : ∀ v, σ.map (σ.map v) = v) (D : LinkDisc K p J) :
    (linkDisc σ hp hJ (linkDisc σ hp hJ D)).IsSame D := by
  refine ⟨1, one_pos, 0, 1, one_pos, rfl, linkChord_linkChord hp hσ _, fun i =>
    ⟨(linkChord_linkChord hp hσ _).symm, rfl, ?_⟩, fun z _ => ?_⟩
  · change D.puncture i = 1 * D.puncture i + 0
    rw [one_mul, add_zero]
  · simp [linkDisc, KnotIsometry.lift_apply, hσ]

variable {q : ℝ}
  (hN : ∀ v : ℝ × ℝ, σ.lift (torusPoint K N v.1 v.2) = torusPoint K N (q - v.1) v.2)

include hN

/-- The classes of a disc with two ends, both positive, and of its image under a reflection that
keeps the angle about the knot. -/
private theorem class_linkDisc (hD : D.HasTwoTops a b) {γ γ' : Multiplicative (ℤ × ℤ)}
    (h : D.HasArcClass N coord 0 γ) (h' : (linkDisc σ hp hJ D).HasArcClass N coord 0 γ') :
    (coord (linkChord σ hp b) false).1 + 2 * Real.pi * γ'.toAdd.1 -
        (coord (linkChord σ hp a) true).1 =
      (coord a true).1 - ((coord b false).1 + 2 * Real.pi * γ.toAdd.1) ∧
    (coord (linkChord σ hp b) false).2 + 2 * Real.pi * γ'.toAdd.2 -
        (coord (linkChord σ hp a) true).2 =
      (coord b false).2 + 2 * Real.pi * γ.toAdd.2 - (coord a true).2 := by
  have hsource : D.arcSource 0 = (a, true) := by
    rw [LinkDisc.arcSource, dif_neg (by simp), hD.1]
  have htarget : D.arcTarget 0 = (b, false) := by
    have h0 : ((0 : Fin (D.arity + 1)) : ℕ) < D.arity := by
      rw [hD.2.1]
      exact Nat.zero_lt_one
    rw [LinkDisc.arcTarget, dif_pos h0, (hD.2.2 _).1, (hD.2.2 _).2, Bool.not_true]
  have h1 := arcClass_linkDisc σ hp hJ (A := fun v => (q - v.1, v.2)) (by fun_prop) hN h h'
  rw [hsource, htarget] at h1
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
  simp only [Prod.smul_mk, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at h2 h3
  exact ⟨by linarith, by linarith⟩

variable (hK : ∀ s, K 0 s ≠ p) (hσ : ∀ v, σ.map (σ.map v) = v)
  (hpure : ∀ d : LinkChord K p, d.IsPure → d.degree ≠ 0) (hab : a.degree + b.degree = 1)
  {cap cocap : LinkChord K p → EndOperator} {x x' : ChordAlgebra (AnyPureChord K p)}
  (hx : IsSignedCount cap cocap (IsProductDisc (J := J) a b) (HasProductWord N coord) wordElement x)
  {S : Type} [CommRing S] [CharP S 2] {φ : ChordAlgebra (PureChord K p 0) →+* S} {t : Sˣ}
  (hφ : ∀ γ, φ (wordElement (Monoid.Coprod.inl γ)) = (t ^ γ.toAdd.2 : Sˣ))

include hp hJ hK hσ hpure hab hx hφ

/-- **The product of two chords that a reflection fixes** is zero modulo two for the longitude `1`,
if the chords have different feet. -/
theorem eq_zero_of_linkChord_eq (hcoord : IsEndCoordinates K N p coord)
    (ha : a.IsToKnot ∧ linkChord σ hp a = a) (hb : b.IsFromKnot ∧ linkChord σ hp b = b)
    (hne : a.finish.1 ≠ b.start.1) : φ (toDegreeZero x) = 0 := by
  obtain ⟨n, D, γ, h1, h2, h3, h4⟩ := exists_discs (φ := φ) hpure hab hx
  have hσD {D : LinkDisc K p J} (hD : IsProductDisc a b D) :
      IsProductDisc a b (linkDisc σ hp hJ D) := by
    have := isProductDisc_linkDisc σ hp hJ hD
    rwa [ha.2, hb.2] at this
  choose j hj hγ using fun i => h3 _ (hσD (h1 i).1)
  have key (i) := class_linkDisc hp hJ hN (hasTwoTops hpure hab (h1 i).1) (h1 i).2 (hγ i)
  simp only [ha.2, hb.2] at key
  rw [h4]
  refine Finset.sum_involution (fun i _ => j i) (fun i _ => ?_) (fun i _ _ hi => hne ?_)
    (fun _ _ => Finset.mem_univ _) fun i _ => ?_
  · have h5 : (γ (j i)).toAdd.2 = (γ i).toAdd.2 := by
      have := (key i).2
      exact_mod_cast mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith :
        2 * Real.pi * ((γ (j i)).toAdd.2 : ℝ) = 2 * Real.pi * (γ i).toAdd.2)
    rw [hφ, hφ, h5, CharTwo.add_self_eq_zero]
  · have h5 := (key i).1
    rw [hi] at h5
    have h6 : K 0 (coord a true).1 = a.finish.1 :=
      congrArg Prod.fst (hcoord.torusPoint_eq a true ha.1.2)
    have h7 : K 0 (coord b false).1 = b.start.1 :=
      congrArg Prod.fst (hcoord.torusPoint_eq b false hb.1.1)
    rw [← h6, ← h7, ← (K.periodic 0).int_mul (γ i).toAdd.1 (coord b false).1]
    congr 1
    linarith
  · have h5 := h1 (j i)
    exact h2 _ _ (isSame_trans hK (h1 _).1 (hσD h5.1) (h1 i).1 (hj (j i))
      (isSame_trans hK (hσD h5.1) (hσD (hσD (h1 i).1)) (h1 i).1 (isSame_linkDisc σ hp hJ (hj i))
        (isSame_linkDisc_linkDisc hp hJ hσ _)))

/-- **The products of two chords and of their images** under a reflection vanish together modulo two
for the longitude `1`. -/
theorem eq_zero_of_linkChord
    (hx' : IsSignedCount cap cocap (IsProductDisc (J := J) (linkChord σ hp a) (linkChord σ hp b))
      (HasProductWord N coord) wordElement x')
    (h0 : φ (toDegreeZero x') = 0) : φ (toDegreeZero x) = 0 := by
  obtain ⟨n, D, γ, h1, h2, h3, h4⟩ := exists_discs (φ := φ) hpure hab hx
  obtain ⟨n', D', γ', h1', h2', h3', h4'⟩ := exists_discs (φ := φ) hpure
    (by rw [degree_linkChord, degree_linkChord, hab]) hx'
  have hσD {D : LinkDisc K p J} (hD : IsProductDisc a b D) := isProductDisc_linkDisc σ hp hJ hD
  have hσD' {D : LinkDisc K p J} (hD : IsProductDisc (linkChord σ hp a) (linkChord σ hp b) D) :
      IsProductDisc a b (linkDisc σ hp hJ D) := by
    have := isProductDisc_linkDisc σ hp hJ hD
    rwa [linkChord_linkChord hp hσ, linkChord_linkChord hp hσ] at this
  choose j hj hγ using fun i => h3' _ (hσD (h1 i).1)
  choose k hk _ using fun i => h3 _ (hσD' (h1' i).1)
  let e : Fin n ≃ Fin n' := ⟨j, k,
    fun i => h2 _ _ (isSame_trans hK (h1 _).1 (hσD' (h1' (j i)).1) (h1 i).1 (hk (j i))
      (isSame_trans hK (hσD' (h1' (j i)).1) (hσD' (hσD (h1 i).1)) (h1 i).1
        (isSame_linkDisc σ hp hJ (hj i)) (isSame_linkDisc_linkDisc hp hJ hσ _))),
    fun i => h2' _ _ (isSame_trans hK (h1' _).1 (hσD (h1 (k i)).1) (h1' i).1 (hj (k i))
      (isSame_trans hK (hσD (h1 (k i)).1) (hσD (hσD' (h1' i).1)) (h1' i).1
        (isSame_linkDisc σ hp hJ (hk i)) (isSame_linkDisc_linkDisc hp hJ hσ _)))⟩
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i₀⟩⟩
  · rw [h4, Finset.univ_eq_empty, Finset.sum_empty]
  have key (i) := class_linkDisc hp hJ hN (hasTwoTops hpure hab (h1 i).1) (h1 i).2 (hγ i)
  -- the turns about the knot change by a constant
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ i, (γ' (j i)).toAdd.2 = m + (γ i).toAdd.2 :=
    ⟨(γ' (j i₀)).toAdd.2 - (γ i₀).toAdd.2, fun i => by
      have h5 := (key i).2
      have h6 := (key i₀).2
      exact_mod_cast mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith :
        2 * Real.pi * ((γ' (j i)).toAdd.2 : ℝ) = 2 * Real.pi *
          ((γ' (j i₀)).toAdd.2 - (γ i₀).toAdd.2 + (γ i).toAdd.2))⟩
  rw [h4', ← e.sum_comp] at h0
  rw [h4, ← (t ^ m).mul_right_eq_zero, ← h0, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [show e i = j i from rfl, hφ, hφ, hm, zpow_add, Units.val_mul]

end Supplements.LinkSymmetry

end
