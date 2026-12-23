/-
Which ends of a boundary tangle the two smoothings of a crossing join.
-/
import Canon.Lemmas.Skein.TangleComponents
import Canon.Lemmas.Skein.RibbonPictures

/-!
# The ends joined by the smoothings of a crossing

Let `(T₊, T₀, T∞)` be a skein triple of boundary tangles.  The two strands of the crossing are
lengthwise pieces of components of `T₊`.  A component with two ends of `T₊` which carries none
of the two strands does not meet the ball of the crossing, so it is contained in both
smoothings.  If the two strands lie on two different components with two ends, then each of
the two smoothings joins every end of the first component to an end of the second, and the two
smoothings do so in the two different ways.

## Main statements

* `Skein.IsTangleParam.joined_port_end`: outside the ball, a strand of the crossing is joined to
  an end of the component that carries it.
* `Skein.StatedTangle.IsSkeinTriple.exists_param_joined`: the alternative described above.
* `Skein.StatedTangle.IsSkeinTriple.exists_param_joined_subset`: the same, with the other
  rectangles contained in both smoothings.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

/-- For a non-zero real number `c`, the product `c * 3` is positive exactly when `c` is. -/
theorem decide_pos_mul_three (c : ℝ) : decide (0 < c * 3) = decide (0 < c) :=
  decide_eq_decide.2 ⟨fun h => by linarith, fun h => by linarith⟩

/-- For a non-zero real number `c`, the product `c * -3` is positive exactly when `c` is not. -/
theorem decide_pos_mul_neg_three {c : ℝ} (hc : c ≠ 0) :
    decide (0 < c * -3) = !decide (0 < c) := by
  rcases lt_or_gt_of_ne hc with h | h
  · rw [decide_eq_true (by linarith), decide_eq_false (by linarith)]
    rfl
  · rw [decide_eq_false (by linarith), decide_eq_true h]
    rfl

section Param

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
  {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ} {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

omit [TopologicalSpace S] in
/-- A strand of a standard picture which is a piece of an annulus of a boundary tangle lies on
the annuli of the tangle. -/
theorem IsCrossStrip.image_subset_tanglePiece (h : IsCrossStrip c φ σ) :
    φ '' (σ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) ⊆ tanglePiece c a none := by
  obtain ⟨i, t₀, cc, e, -, he, h⟩ := h
  rintro _ ⟨_, ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩, rfl⟩
  refine ⟨i, t₀ + cc * t, e * s, ?_, h t ht s hs⟩
  rw [abs_mul, he, one_mul]
  exact abs_le.2 hs

/-- Outside the ball of a crossing, a strand of the crossing is joined to an end of the rectangle
that carries it.  Let the strand `σ` be, through `φ`, a lengthwise piece of the rectangle `a j`,
the point `φ (σ (t, s))` being `a j (t₀ + cc * t, e * s)`, and let `B'` be a set which contains
the points of the tangle outside the set `C`, and the two ends `t = 3` and `t = -3` of the
strand, while the rectangle `a j` meets `C` only in the strand.  Then for `x = 3` and for
`x = -3` the point `φ (σ (x, 0))` is joined inside `B'` to the middle of the end `t = 1` of the
rectangle if `cc * x > 0`, and to the middle of its end `t = 0` otherwise. -/
theorem IsTangleParam.joined_port_end (hpar : IsTangleParam I X c a) {B' C : Set (S × ℝ)}
    {j : Fin m} {t₀ cc e : ℝ} (hcc : cc ≠ 0) (he : |e| = 1)
    (hσ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      0 ≤ t₀ + cc * t ∧ t₀ + cc * t ≤ 1 ∧ a j (t₀ + cc * t, e * s) = φ (σ (t, s)))
    (hK : ∀ y ∈ bandSystemSet c a, y ∉ C → y ∈ B')
    (hin : ∀ y ∈ a j '' bandRect, y ∈ C →
      y ∈ φ '' (σ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)))
    (hport : ∀ x : ℝ, x = 3 ∨ x = -3 → ∀ s ∈ Icc (-1 : ℝ) 1, φ (σ (x, s)) ∈ B')
    {x : ℝ} (hx : x = 3 ∨ x = -3) :
    Joined B' (φ (σ (x, 0))) (a j (endParam (decide (0 < cc * x)), 0)) := by
  have hx3 : x ∈ Icc (-3 : ℝ) 3 := by rcases hx with rfl | rfl <;> constructor <;> norm_num
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨hlo, hhi, hpt⟩ := hσ x hx3 0 h0
  rw [mul_zero] at hpt
  have hes : ∀ s ∈ Icc (-1 : ℝ) 1, e * s ∈ Icc (-1 : ℝ) 1 := by
    intro s hs
    have : |e * s| ≤ 1 := by
      rw [abs_mul, he, one_mul]
      exact abs_le.mpr hs
    exact abs_le.mp this
  -- a piece of the rectangle that meets the strand only in its end `t = x` lies in `B'`
  have key : ∀ u v : ℝ, 0 ≤ u → v ≤ 1 →
      (∀ t ∈ Icc (-3 : ℝ) 3, t₀ + cc * t ∈ Icc u v → t = x) → strip a j u v ⊆ B' := by
    intro u v hu hv hux y hy
    by_cases hyC : y ∈ C
    · have hyarc : y ∈ a j '' bandRect :=
        image_mono (prod_mono (Icc_subset_Icc hu hv) subset_rfl) hy
      obtain ⟨_, ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩, rfl⟩ := hin y hyarc hyC
      obtain ⟨p, hp, hpe⟩ := hy
      obtain ⟨h1, h2, h3⟩ := hσ t ht s hs
      have hpp := (hpar.1.2.2.2.1 j j p ⟨Icc_subset_Icc hu hv hp.1, hp.2⟩ (t₀ + cc * t, e * s)
        ⟨⟨h1, h2⟩, hes s hs⟩ (hpe.trans h3.symm)).2
      have hp1 : p.1 = t₀ + cc * t := congrArg Prod.fst hpp
      have ht' : t = x := hux t ht (hp1 ▸ hp.1)
      rw [ht']
      exact hport x hx s hs
    · exact hK y (strip_subset_bandSystemSet c a j hu hv hy) hyC
  by_cases hpos : 0 < cc * x
  · rw [decide_eq_true hpos]
    have hsub : strip a j (t₀ + cc * x) 1 ⊆ B' := by
      refine key _ _ hlo le_rfl fun t ht htm => ?_
      have h1 : cc * x ≤ cc * t := by linarith [htm.1]
      rcases hx with rfl | rfl
      · have hc : 0 < cc := by linarith
        exact le_antisymm ht.2 (le_of_mul_le_mul_left h1 hc)
      · have hc : cc < 0 := by linarith
        refine le_antisymm ?_ ht.1
        by_contra hlt
        rw [not_le] at hlt
        nlinarith
    exact Joined.of_isPreconnected (hpar.isPreconnected_strip j hlo le_rfl) hsub
      ⟨(t₀ + cc * x, 0), ⟨⟨le_rfl, hhi⟩, h0⟩, hpt⟩ ⟨(1, 0), ⟨⟨hhi, le_rfl⟩, h0⟩, rfl⟩
  · rw [decide_eq_false hpos]
    have hsub : strip a j 0 (t₀ + cc * x) ⊆ B' := by
      refine key _ _ le_rfl hhi fun t ht htm => ?_
      have h1 : cc * t ≤ cc * x := by linarith [htm.2]
      rcases hx with rfl | rfl
      · have hc : cc < 0 := by
          rcases lt_or_gt_of_ne hcc with h | h
          · exact h
          · exact absurd (by linarith) hpos
        refine le_antisymm ht.2 ?_
        by_contra hlt
        rw [not_le] at hlt
        nlinarith
      · have hc : 0 < cc := by
          rcases lt_or_gt_of_ne hcc with h | h
          · exact absurd (by linarith) hpos
          · exact h
        refine le_antisymm ?_ ht.1
        by_contra hlt
        rw [not_le] at hlt
        nlinarith
    exact Joined.of_isPreconnected (hpar.isPreconnected_strip j le_rfl hhi) hsub
      ⟨(t₀ + cc * x, 0), ⟨⟨hlo, le_rfl⟩, h0⟩, hpt⟩ ⟨(0, 0), ⟨⟨le_rfl, hlo⟩, h0⟩, rfl⟩

end Param

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S]

/-- **The ends joined by the smoothings of a crossing, and the other rectangles.**  Let
`(T₊, T₀, T∞)` be a skein triple of boundary tangles.  Then `T₊` has a parametrisation for which
one of the following holds.  Either all rectangles but at most one are contained in `T₀` and in
`T∞`; or there are two different rectangles `a j` and `a j'` such that all other rectangles are
contained in `T₀` and in `T∞`, `T₀` joins each end of `a j` to an end of `a j'`, in one of the
two possible ways, and `T∞` joins them in the other way. -/
theorem StatedTangle.IsSkeinTriple.exists_param_joined_subset {o : Manifold.Orientation I S}
    {Tp T0 Ti : StatedTangle I X L} (h : StatedTangle.IsSkeinTriple o Tp T0 Ti) :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ),
      IsTangleParam I X c a ∧ Tp.1.1 = bandSystemSet c a ∧
      ((∃ j₁ : Option (Fin m), ∀ j : Fin m, some j ≠ j₁ →
          a j '' bandRect ⊆ T0.1.1 ∧ a j '' bandRect ⊆ Ti.1.1) ∨
        ∃ (j j' : Fin m) (β : Bool), j ≠ j' ∧
          (∀ k : Fin m, k ≠ j → k ≠ j' →
            a k '' bandRect ⊆ T0.1.1 ∧ a k '' bandRect ⊆ Ti.1.1) ∧
          ∀ γ : Bool,
            Joined T0.1.1 (a j (endParam γ, 0)) (a j' (endParam (xor γ β), 0)) ∧
            Joined Ti.1.1 (a j (endParam γ, 0)) (a j' (endParam (xor γ !β), 0))) := by
  obtain ⟨φ, hφ, ⟨n, m, c, a, hpar, hB, hover, hunder⟩, hp, h0, hi, hout0, houti, -, -⟩ := h
  refine ⟨n, m, c, a, hpar, hB, ?_⟩
  have hK0 : ∀ y ∈ bandSystemSet c a, y ∉ φ '' standardBall → y ∈ T0.1.1 := by
    intro y hy hyC
    have hmem : y ∈ Tp.1.1 \ φ '' standardBall := ⟨hB ▸ hy, hyC⟩
    rw [hout0] at hmem
    exact hmem.1
  have hKi : ∀ y ∈ bandSystemSet c a, y ∉ φ '' standardBall → y ∈ Ti.1.1 := by
    intro y hy hyC
    have hmem : y ∈ Tp.1.1 \ φ '' standardBall := ⟨hB ▸ hy, hyC⟩
    rw [houti] at hmem
    exact hmem.1
  have hcross : ∀ y ∈ bandSystemSet c a, y ∈ φ '' standardBall →
      y ∈ φ '' (overRibbon '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) ∨
        y ∈ φ '' (underRibbon '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) := by
    intro y hy hyC
    have hmem : y ∈ Tp.1.1 ∩ φ '' standardBall := ⟨hB ▸ hy, hyC⟩
    rw [hp, ribbonCrossing_inter_standardBall, image_union] at hmem
    exact hmem
  have harc : ∀ j : Fin m, a j '' bandRect ⊆ bandSystemSet c a := fun j y hy =>
    Or.inr (mem_iUnion.2 ⟨j, hy⟩)
  -- a rectangle that carries no strand lies in both smoothings
  have hN : ∀ o₁ o₂ : Option (Fin m),
      φ '' (overRibbon '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) ⊆ tanglePiece c a o₁ →
      φ '' (underRibbon '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) ⊆ tanglePiece c a o₂ →
      ∀ j : Fin m, some j ≠ o₁ → some j ≠ o₂ →
        a j '' bandRect ⊆ T0.1.1 ∧ a j '' bandRect ⊆ Ti.1.1 := by
    intro o₁ o₂ h1 h2 j hj1 hj2
    have hdisj : ∀ y ∈ a j '' bandRect, y ∉ φ '' standardBall := by
      intro y hy hyC
      rcases hcross y (harc j hy) hyC with hy' | hy'
      · exact Set.disjoint_left.1 (hpar.pairwise_disjoint_tanglePiece hj1) hy (h1 hy')
      · exact Set.disjoint_left.1 (hpar.pairwise_disjoint_tanglePiece hj2) hy (h2 hy')
    exact ⟨fun y hy => hK0 y (harc j hy) (hdisj y hy), fun y hy => hKi y (harc j hy) (hdisj y hy)⟩
  have harcstrip : ∀ {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {j : Fin m} {t₀ cc e : ℝ},
      |e| = 1 → (∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        0 ≤ t₀ + cc * t ∧ t₀ + cc * t ≤ 1 ∧ a j (t₀ + cc * t, e * s) = φ (σ (t, s))) →
      φ '' (σ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) ⊆ tanglePiece c a (some j) := by
    intro σ j t₀ cc e he hσ
    rintro _ ⟨_, ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hσ t ht s hs
    have : |e * s| ≤ 1 := by
      rw [abs_mul, he, one_mul]
      exact abs_le.mpr hs
    exact ⟨(t₀ + cc * t, e * s), ⟨⟨h1, h2⟩, abs_le.mp this⟩, h3⟩
  rcases hover with hov | ⟨j, t₀, cc, e, hcc, he, hov⟩
  · have h1 := hov.image_subset_tanglePiece (a := a)
    rcases hunder with hun | ⟨j', t₀', cc', e', hcc', he', hun⟩
    · exact Or.inl ⟨none, fun k hk => hN none none h1 hun.image_subset_tanglePiece k hk hk⟩
    · exact Or.inl ⟨some j', fun k hk =>
        hN none (some j') h1 (harcstrip he' hun) k (Option.some_ne_none k) hk⟩
  · have h1 := harcstrip he hov
    rcases hunder with hun | ⟨j', t₀', cc', e', hcc', he', hun⟩
    · exact Or.inl ⟨some j, fun k hk =>
        hN (some j) none h1 hun.image_subset_tanglePiece k hk (Option.some_ne_none k)⟩
    · have h2 := harcstrip he' hun
      by_cases hjj : j = j'
      · subst hjj
        exact Or.inl ⟨some j, fun k hk => hN (some j) (some j) h1 h2 k hk hk⟩
      · right
        have hdis : ∀ y ∈ a j '' bandRect, y ∉ a j' '' bandRect := by
          rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', hpp⟩
          exact hjj (hpar.1.2.2.2.1 j' j p' hp' p hp hpp).1.symm
        have hin_o : ∀ y ∈ a j '' bandRect, y ∈ φ '' standardBall →
            y ∈ φ '' (overRibbon '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) := by
          intro y hy hyC
          rcases hcross y (harc j hy) hyC with h' | h'
          · exact h'
          · exact absurd (h2 h') (hdis y hy)
        have hin_u : ∀ y ∈ a j' '' bandRect, y ∈ φ '' standardBall →
            y ∈ φ '' (underRibbon '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) := by
          intro y hy hyC
          rcases hcross y (harc j' hy) hyC with h' | h'
          · exact absurd hy (hdis y (h1 h'))
          · exact h'
        have hmem0 : ∀ p ∈ ribbonASmoothing ∩ standardBall, φ p ∈ T0.1.1 := by
          intro p hp'
          have hmem : φ p ∈ T0.1.1 ∩ φ '' standardBall := h0 ▸ mem_image_of_mem φ hp'
          exact hmem.1
        have hmemi : ∀ p ∈ ribbonBSmoothing ∩ standardBall, φ p ∈ Ti.1.1 := by
          intro p hp'
          have hmem : φ p ∈ Ti.1.1 ∩ φ '' standardBall := hi ▸ mem_image_of_mem φ hp'
          exact hmem.1
        have Jo0 : ∀ x : ℝ, x = 3 ∨ x = -3 → Joined T0.1.1 (φ (overRibbon (x, 0)))
            (a j (endParam (decide (0 < cc * x)), 0)) := fun x hx =>
          hpar.joined_port_end hcc he hov hK0 hin_o
            (fun x hx s hs => hmem0 _ (overRibbon_end_mem_zero hx hs)) hx
        have Ju0 : ∀ x : ℝ, x = 3 ∨ x = -3 → Joined T0.1.1 (φ (underRibbon (x, 0)))
            (a j' (endParam (decide (0 < cc' * x)), 0)) := fun x hx =>
          hpar.joined_port_end hcc' he' hun hK0 hin_u
            (fun x hx s hs => hmem0 _ (underRibbon_end_mem_zero hx hs)) hx
        have Joi : ∀ x : ℝ, x = 3 ∨ x = -3 → Joined Ti.1.1 (φ (overRibbon (x, 0)))
            (a j (endParam (decide (0 < cc * x)), 0)) := fun x hx =>
          hpar.joined_port_end hcc he hov hKi hin_o
            (fun x hx s hs => hmemi _ (overRibbon_end_mem_infty hx hs)) hx
        have Jui : ∀ x : ℝ, x = 3 ∨ x = -3 → Joined Ti.1.1 (φ (underRibbon (x, 0)))
            (a j' (endParam (decide (0 < cc' * x)), 0)) := fun x hx =>
          hpar.joined_port_end hcc' he' hun hKi hin_u
            (fun x hx s hs => hmemi _ (underRibbon_end_mem_infty hx hs)) hx
        have Z0 : ∀ x : ℝ, x = 3 ∨ x = -3 →
            Joined T0.1.1 (φ (overRibbon (x, 0))) (φ (underRibbon (-x, 0))) := by
          intro x hx
          obtain ⟨Z, hZ, hZc, hZ1, hZ2⟩ := exists_isPreconnected_ribbonASmoothing hx
          refine Joined.of_isPreconnected (hZc.image φ hφ.1.continuous.continuousOn) ?_
            (mem_image_of_mem φ hZ1) (mem_image_of_mem φ hZ2)
          rintro _ ⟨p, hp', rfl⟩
          exact hmem0 p (hZ hp')
        have Zi : ∀ x : ℝ, x = 3 ∨ x = -3 →
            Joined Ti.1.1 (φ (overRibbon (x, 0))) (φ (underRibbon (x, 0))) := by
          intro x hx
          obtain ⟨Z, hZ, hZc, hZ1, hZ2⟩ := exists_isPreconnected_ribbonBSmoothing hx
          refine Joined.of_isPreconnected (hZc.image φ hφ.1.continuous.continuousOn) ?_
            (mem_image_of_mem φ hZ1) (mem_image_of_mem φ hZ2)
          rintro _ ⟨p, hp', rfl⟩
          exact hmemi p (hZ hp')
        have hneg : ∀ x : ℝ, x = 3 ∨ x = -3 → -x = 3 ∨ -x = -3 := by
          rintro x (rfl | rfl)
          · exact Or.inr rfl
          · exact Or.inl (neg_neg 3)
        have K0 : ∀ x : ℝ, x = 3 ∨ x = -3 →
            Joined T0.1.1 (a j (endParam (decide (0 < cc * x)), 0))
              (a j' (endParam (decide (0 < cc' * -x)), 0)) := fun x hx =>
          ((Jo0 x hx).symm.trans (Z0 x hx)).trans (Ju0 (-x) (hneg x hx))
        have Ki : ∀ x : ℝ, x = 3 ∨ x = -3 →
            Joined Ti.1.1 (a j (endParam (decide (0 < cc * x)), 0))
              (a j' (endParam (decide (0 < cc' * x)), 0)) := fun x hx =>
          ((Joi x hx).symm.trans (Zi x hx)).trans (Jui x hx)
        have A := K0 3 (Or.inl rfl)
        have B := K0 (-3) (Or.inr rfl)
        have C := Ki 3 (Or.inl rfl)
        have D := Ki (-3) (Or.inr rfl)
        rw [neg_neg] at B
        rw [decide_pos_mul_three, decide_pos_mul_neg_three hcc'] at A
        rw [decide_pos_mul_neg_three hcc, decide_pos_mul_three] at B
        rw [decide_pos_mul_three, decide_pos_mul_three] at C
        rw [decide_pos_mul_neg_three hcc, decide_pos_mul_neg_three hcc'] at D
        refine ⟨j, j', decide (0 < cc) == decide (0 < cc'), hjj, fun k hk hk' =>
          hN (some j) (some j') h1 h2 k (fun hkj => hk (Option.some_injective _ hkj))
            (fun hkj => hk' (Option.some_injective _ hkj)), ?_⟩
        revert A B C D
        generalize decide (0 < cc) = sg
        generalize decide (0 < cc') = sg'
        intro A B C D γ
        cases sg <;> cases sg' <;> cases γ <;> first | exact ⟨A, C⟩ | exact ⟨B, D⟩

/-- **The ends joined by the smoothings of a crossing.**  Let `(T₊, T₀, T∞)` be a skein triple
of boundary tangles.  Then `T₊` has a parametrisation for which one of the following holds.
Either all rectangles but at most one are contained in `T₀` and in `T∞`; or there are two
different rectangles `a j` and `a j'` such that `T₀` joins each end of `a j` to an end of
`a j'`, in one of the two possible ways, and `T∞` joins them in the other way. -/
theorem StatedTangle.IsSkeinTriple.exists_param_joined {o : Manifold.Orientation I S}
    {Tp T0 Ti : StatedTangle I X L} (h : StatedTangle.IsSkeinTriple o Tp T0 Ti) :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ),
      IsTangleParam I X c a ∧ Tp.1.1 = bandSystemSet c a ∧
      ((∃ j₁ : Option (Fin m), ∀ j : Fin m, some j ≠ j₁ →
          a j '' bandRect ⊆ T0.1.1 ∧ a j '' bandRect ⊆ Ti.1.1) ∨
        ∃ (j j' : Fin m) (β : Bool), j ≠ j' ∧ ∀ γ : Bool,
          Joined T0.1.1 (a j (endParam γ, 0)) (a j' (endParam (xor γ β), 0)) ∧
          Joined Ti.1.1 (a j (endParam γ, 0)) (a j' (endParam (xor γ !β), 0))) := by
  obtain ⟨n, m, c, a, hpar, hB, h' | ⟨j, j', β, hjj, -, hJ⟩⟩ := h.exists_param_joined_subset
  · exact ⟨n, m, c, a, hpar, hB, Or.inl h'⟩
  · exact ⟨n, m, c, a, hpar, hB, Or.inr ⟨j, j', β, hjj, hJ⟩⟩

end Skein
