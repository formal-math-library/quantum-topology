/-
Resolutions of a singular framed knot with the same signs are isotopic.
-/
import Canon.Lemmas.Topology.SelfLinkingOrder.Displacement
import Canon.Topology.Knot.FiniteType.Order

/-!
# Uniqueness of the resolutions of a singular framed knot

* `SelfLinkingOrder.isotopic_of_segment`: along a smooth family of injective closed curves with
  nowhere tangent fields, the knots framed by the normal parts of the fields are isotopic framed
  knots.
* `SelfLinkingOrder.mk_eq_of_isResolution`: two resolutions of a singular framed knot with the same
  signs at the double points and at the zeros of the framing are isotopic framed knots. Both are
  moved along their straight paths towards the singular knot, and close to it the two displacements
  are joined by their convex combinations (`SelfLinkingOrder.exists_pos_forall_mix`).
-/

open Set Function
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SelfLinkingOrder

/-- Framed knots with the same curve and the same framing are equal. -/
theorem framedKnot_ext {K L : FramedKnot} (h1 : K.toFun = L.toFun) (h2 : K.frame = L.frame) :
    K = L := by
  rcases K with ⟨⟨f, _, _, _⟩, fr, _, _, _⟩
  rcases L with ⟨⟨g, _, _, _⟩, gr, _, _, _⟩
  simp only at h1 h2
  subst h1 h2
  rfl

/-- An injective smooth closed curve `c` with a smooth field `φ` that is nowhere tangent to it is
the curve of a framed knot whose framing is the normal part of `φ`. -/
theorem exists_framedKnot {c φ : Circle → EuclideanSpace ℝ (Fin 3)} (hinj : Injective c)
    (hc : ContDiff ℝ ∞ fun t => c (Circle.exp t)) (hφ : ContDiff ℝ ∞ fun t => φ (Circle.exp t))
    (hli : ∀ t, LinearIndependent ℝ ![deriv (fun t => c (Circle.exp t)) t, φ (Circle.exp t)]) :
    ∃ M : FramedKnot, M.toFun = c ∧ M.frame = normalPart c φ :=
  ⟨⟨⟨c, hinj, hc, fun t => (hli t).ne_zero 0⟩, normalPart c φ,
    contDiff_normalPart hc hφ fun t => (hli t).ne_zero 0,
    fun t => inner_normalPart c φ ((hli t).ne_zero 0), normalPart_ne_zero hli⟩, rfl, rfl⟩

/-- Along a smooth family `c u`, `u ∈ I`, of injective closed curves with smooth fields `φ u` that
are nowhere tangent to them, the framed knots with curve `c u` and framing the normal part of
`φ u` at any two parameters of `I` are isotopic. -/
theorem isotopic_of_segment {c φ : ℝ → Circle → EuclideanSpace ℝ (Fin 3)} {I : Set ℝ}
    (hI : I.OrdConnected)
    (hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 (Circle.exp p.2))
    (hφ : ContDiff ℝ ∞ fun p : ℝ × ℝ => φ p.1 (Circle.exp p.2))
    (hinj : ∀ u ∈ I, Injective (c u))
    (hli : ∀ u ∈ I, ∀ t,
      LinearIndependent ℝ ![deriv (fun t => c u (Circle.exp t)) t, φ u (Circle.exp t)])
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) {Ka Kb : FramedKnot}
    (hKa : Ka.toFun = c a) (hKb : Kb.toFun = c b)
    (hνa : Ka.frame = normalPart (c a) (φ a)) (hνb : Kb.frame = normalPart (c b) (φ b)) :
    Ka.Isotopic Kb := by
  classical
  have hcu : ∀ u, ContDiff ℝ ∞ fun t => c u (Circle.exp t) := fun u =>
    hc.comp (contDiff_const.prodMk contDiff_id)
  have hφu : ∀ u, ContDiff ℝ ∞ fun t => φ u (Circle.exp t) := fun u =>
    hφ.comp (contDiff_const.prodMk contDiff_id)
  have hmem : ∀ u, (if u ∈ I then u else a) ∈ I := fun u => by
    split_ifs with h
    exacts [h, ha]
  have hT : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (fun t => c p.1 (Circle.exp t)) p.2 :=
    contDiff_deriv_family hc
  refine ⟨I, fun u => ⟨⟨c (if u ∈ I then u else a), hinj _ (hmem u), hcu _,
      fun t => (hli _ (hmem u) t).ne_zero 0⟩,
      normalPart (c (if u ∈ I then u else a)) (φ (if u ∈ I then u else a)),
      contDiff_normalPart (hcu _) (hφu _) fun t => (hli _ (hmem u) t).ne_zero 0,
      fun t => inner_normalPart _ _ ((hli _ (hmem u) t).ne_zero 0),
      normalPart_ne_zero (hli _ (hmem u))⟩, ⟨hI, ?_⟩, ⟨hI, ?_⟩, a, ha, b, hb, ?_, ?_⟩
  · exact hc.contDiffOn.congr fun p hp => by
      change c (if p.1 ∈ I then p.1 else a) (Circle.exp p.2) = c p.1 (Circle.exp p.2)
      rw [if_pos hp.1]
  · exact ContDiffOn.congr (hφ.contDiffOn.sub (((hφ.inner ℝ hT).contDiffOn.div
      (hT.inner ℝ hT).contDiffOn fun p hp =>
        inner_self_ne_zero.2 ((hli p.1 hp.1 p.2).ne_zero 0)).smul hT.contDiffOn))
      fun p hp => by
        change normalPart (c (if p.1 ∈ I then p.1 else a)) (φ (if p.1 ∈ I then p.1 else a))
          (Circle.exp p.2) = _
        rw [if_pos hp.1, normalPart_exp]
        rfl
  · exact framedKnot_ext (by simp only [if_pos ha, hKa]) (by simp only [if_pos ha, hνa])
  · exact framedKnot_ext (by simp only [if_pos hb, hKb]) (by simp only [if_pos hb, hνb])

/-- Two real numbers with the same non-zero sign have a positive product. -/
theorem mul_pos_of_sign_eq {x y : ℝ} {ε : SignType} (hx : SignType.sign x = ε)
    (hy : SignType.sign y = ε) (hε : ε ≠ 0) : 0 < x * y := by
  rcases ε with _ | _ | _
  · exact absurd rfl hε
  · exact mul_pos_of_neg_of_neg (sign_eq_neg_one_iff.1 hx) (sign_eq_neg_one_iff.1 hy)
  · exact mul_pos (sign_eq_one_iff.1 hx) (sign_eq_one_iff.1 hy)

/-- **Resolutions with the same signs are isotopic.**  Two framed knots that resolve a singular
framed knot `K` with the same signs, negatively exactly at the double points of `N` and
positively exactly at the zeros of the framing in `W`, are isotopic: they have the same framed knot
type. -/
theorem mk_eq_of_isResolution {K : SingularFramedKnot} {N : Set (EuclideanSpace ℝ (Fin 3))}
    {W : Set Circle} {L L' : FramedKnot} (h : K.IsResolution N W L)
    (h' : K.IsResolution N W L') :
    (Quot.mk FramedKnot.Isotopic L : FramedKnotType) = Quot.mk FramedKnot.Isotopic L' := by
  classical
  have hκ := K.contDiff'
  have hσ := K.frame.contDiff'
  have hd : ∀ M : FramedKnot, ContDiff ℝ ∞ fun t => M.toFun (Circle.exp t) -
      K.toFun (Circle.exp t) := fun M => M.contDiff'.sub hκ
  have hg : ∀ M : FramedKnot, ContDiff ℝ ∞ fun t => M.frame (Circle.exp t) -
      K.frame.toFun (Circle.exp t) := fun M => M.frame_contDiff.sub hσ
  obtain ⟨s₀, hs₀, hmix⟩ := exists_pos_forall_mix K
    (d₀ := fun z => L.toFun z - K.toFun z) (d₁ := fun z => L'.toFun z - K.toFun z)
    (g₀ := fun z => L.frame z - K.frame.toFun z) (g₁ := fun z => L'.frame z - K.frame.toFun z)
    (hd L) (hd L') (hg L) (hg L')
    (fun a b hne heq => by
      have e : ∀ M : FramedKnot, M.toFun (Circle.exp a) - K.toFun (Circle.exp a) -
          (M.toFun (Circle.exp b) - K.toFun (Circle.exp b)) =
          M.toFun (Circle.exp a) - M.toFun (Circle.exp b) := fun M => by
        rw [heq]
        abel
      rw [e L, e L']
      exact mul_pos_of_sign_eq (h.2.1 a b hne heq) (h'.2.1 a b hne heq) (by split_ifs <;> decide))
    (fun t ht => by
      simp only [ht, sub_zero]
      exact mul_pos_of_sign_eq (h.2.2 t ht) (h'.2.2 t ht) (by split_ifs <;> decide))
  -- a parameter close to the singular knot
  have hs : min s₀ 1 ∈ Ioc (0 : ℝ) s₀ := ⟨lt_min hs₀ one_pos, min_le_left _ _⟩
  have hs1 : min s₀ 1 ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hs₀ one_pos, min_le_right _ _⟩
  set s := min s₀ 1 with hsdef
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  -- the straight path from a resolution towards the singular knot
  have hpath : ∀ {M : FramedKnot}, K.IsResolution N W M → ∀ {M₀ : FramedKnot},
      M₀.toFun = (fun z => K.toFun z + s • (M.toFun z - K.toFun z)) →
      M₀.frame = normalPart (fun z => K.toFun z + s • (M.toFun z - K.toFun z))
        (fun z => K.frame.toFun z + s • (M.frame z - K.frame.toFun z)) → M.Isotopic M₀ := by
    intro M hM M₀ hM₀ hM₀f
    have e1 : (fun z => K.toFun z + (1 : ℝ) • (M.toFun z - K.toFun z)) = M.toFun :=
      funext fun z => by rw [one_smul, add_sub_cancel]
    have e2 : (fun z => K.frame.toFun z + (1 : ℝ) • (M.frame z - K.frame.toFun z)) = M.frame :=
      funext fun z => by rw [one_smul, add_sub_cancel]
    exact isotopic_of_segment (I := Ioc (0 : ℝ) 1)
      (c := fun u z => K.toFun z + u • (M.toFun z - K.toFun z))
      (φ := fun u z => K.frame.toFun z + u • (M.frame z - K.frame.toFun z)) ordConnected_Ioc
      ((hκ.comp contDiff_snd).add (contDiff_fst.smul ((hd M).comp contDiff_snd)))
      ((hσ.comp contDiff_snd).add (contDiff_fst.smul ((hg M).comp contDiff_snd)))
      (fun u hu => (hM.1 u hu).1) (fun u hu => (hM.1 u hu).2) h1 hs1 e1.symm hM₀
      (by rw [e1, e2]; exact (normalPart_eq_self M.frame_normal).symm) hM₀f
  have hex : ∀ {M : FramedKnot}, K.IsResolution N W M → ∃ M₀ : FramedKnot,
      M₀.toFun = (fun z => K.toFun z + s • (M.toFun z - K.toFun z)) ∧
      M₀.frame = normalPart (fun z => K.toFun z + s • (M.toFun z - K.toFun z))
        (fun z => K.frame.toFun z + s • (M.frame z - K.frame.toFun z)) := fun {M} hM =>
    exists_framedKnot (c := fun z => K.toFun z + s • (M.toFun z - K.toFun z))
      (φ := fun z => K.frame.toFun z + s • (M.frame z - K.frame.toFun z)) (hM.1 s hs1).1
      (hκ.add ((hd M).const_smul s)) (hσ.add ((hg M).const_smul s)) (hM.1 s hs1).2
  obtain ⟨M₀, hM₀, hM₀f⟩ := hex h
  obtain ⟨M₁, hM₁, hM₁f⟩ := hex h'
  -- the convex combinations of the two displacements, close to the singular knot
  have e0 : ∀ x y : EuclideanSpace ℝ (Fin 3), ((1 : ℝ) - 0) • x + (0 : ℝ) • y = x := fun x y => by
    rw [sub_zero, one_smul, zero_smul, add_zero]
  have e1 : ∀ x y : EuclideanSpace ℝ (Fin 3), ((1 : ℝ) - 1) • x + (1 : ℝ) • y = y := fun x y => by
    rw [sub_self, zero_smul, one_smul, zero_add]
  have hmid : M₀.Isotopic M₁ := isotopic_of_segment (I := Icc (0 : ℝ) 1)
    (c := fun u z => K.toFun z + s • ((1 - u) • (L.toFun z - K.toFun z) +
      u • (L'.toFun z - K.toFun z)))
    (φ := fun u z => K.frame.toFun z + s • ((1 - u) • (L.frame z - K.frame.toFun z) +
      u • (L'.frame z - K.frame.toFun z))) ordConnected_Icc
    ((hκ.comp contDiff_snd).add ((((contDiff_const.sub contDiff_fst).smul
      ((hd L).comp contDiff_snd)).add
        (contDiff_fst.smul ((hd L').comp contDiff_snd))).const_smul s))
    ((hσ.comp contDiff_snd).add ((((contDiff_const.sub contDiff_fst).smul
      ((hg L).comp contDiff_snd)).add
        (contDiff_fst.smul ((hg L').comp contDiff_snd))).const_smul s))
    (fun u hu => (hmix s hs u hu).1) (fun u hu => (hmix s hs u hu).2)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    (by simp only [hM₀, e0]) (by simp only [hM₁, e1])
    (by simp only [hM₀f, e0]) (by simp only [hM₁f, e1])
  exact (Quot.sound (hpath h hM₀ hM₀f)).trans
    ((Quot.sound hmid).trans (Quot.sound (hpath h' hM₁ hM₁f)).symm)

end SelfLinkingOrder
