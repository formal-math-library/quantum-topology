/-
Relative links of the cylinder: uniform separation of the end arcs of the rectangles from the
rest of the link, in a family.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Defs

/-!
# Uniform separation of the ends in a family of relative links

In a family of relative links of the cylinder the end arcs of the rectangles keep a distance,
uniform in the time `u ∈ [0, 1]`, from the annuli, from the other rectangles, and from the part of
their own rectangle away from the end (`exists_separation`).  The distance between an end point
and a point of an annulus or of a rectangle is a continuous positive function on a compact set of
parameters, and the bands are finite in number.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

/-- A continuous positive function on a compact set is bounded below by a positive constant. -/
theorem exists_pos_le_of_isCompact {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {f : X → ℝ} (hf : ContinuousOn f K) (hpos : ∀ x ∈ K, 0 < f x) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ K, d ≤ f x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun x hx => absurd hx (Set.notMem_empty x)⟩
  · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hf
    exact ⟨f x₀, hpos x₀ hx₀, fun x hx => hmin hx⟩

/-- Finitely many positive numbers have a common positive lower bound. -/
theorem exists_pos_le_of_finite {ι : Type*} [Finite ι] (d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ i, d₀ ≤ d i := by
  cases isEmpty_or_nonempty ι
  · exact ⟨1, one_pos, isEmptyElim⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min d
    exact ⟨d i₀, hd i₀, hi₀⟩

/-- A point of the end arc of the rectangle `a j` read from its end `e` is the value of `a j` at
a point of the rectangle whose first coordinate is `0` or `1`, according to the end. -/
theorem exists_endGerm_eq {m : ℕ} (a : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (j : Fin m)
    (e : Bool) {θ : ℝ} (hθ : θ ∈ Icc (-1 : ℝ) 1) :
    ∃ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      endGerm a j e (0, θ) = a j p ∧ p.1 = if e then 1 else 0 := by
  cases e
  · exact ⟨(0, θ), ⟨⟨le_rfl, zero_le_one⟩, hθ⟩, by simp [endGerm], by simp⟩
  · refine ⟨(1, -θ), ⟨⟨zero_le_one, le_rfl⟩, ?_⟩, by simp [endGerm], by simp⟩
    exact ⟨neg_le_neg hθ.2, neg_le.1 hθ.1⟩

/-- In a family of rectangles that is continuous on the closed rectangles, jointly with the
time, the end arcs depend continuously on the time and on their parameter. -/
theorem continuousOn_endGerm {m : ℕ} {a : ℝ → Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (j : Fin m)
    (ha : ContinuousOn (fun q : ℝ × ℝ × ℝ => a q.1 j q.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))) (e : Bool) :
    ContinuousOn (fun q : ℝ × ℝ => endGerm (a q.1) j e (0, q.2)) (univ ×ˢ Icc (-1 : ℝ) 1) := by
  cases e
  · have h : (fun q : ℝ × ℝ => endGerm (a q.1) j false (0, q.2)) =
        (fun q : ℝ × ℝ × ℝ => a q.1 j q.2) ∘ fun q : ℝ × ℝ => (q.1, ((0 : ℝ), q.2)) := by
      funext q
      simp [endGerm]
    rw [h]
    refine ha.comp (by fun_prop) ?_
    rintro ⟨u, θ⟩ ⟨-, hθ⟩
    exact ⟨mem_univ _, ⟨le_rfl, zero_le_one⟩, hθ⟩
  · have h : (fun q : ℝ × ℝ => endGerm (a q.1) j true (0, q.2)) =
        (fun q : ℝ × ℝ × ℝ => a q.1 j q.2) ∘ fun q : ℝ × ℝ => (q.1, ((1 : ℝ), -q.2)) := by
      funext q
      simp [endGerm]
    rw [h]
    refine ha.comp (by fun_prop) ?_
    rintro ⟨u, θ⟩ ⟨-, hθ⟩
    exact ⟨mem_univ _, ⟨zero_le_one, le_rfl⟩, neg_le_neg hθ.2, neg_le.1 hθ.1⟩

/-- The end arc of a rectangle keeps a uniform distance from an annulus that it does not meet at
any time of `[0, 1]`. -/
theorem exists_separation_annulus {n m : ℕ} {b : ℝ → Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {a : ℝ → Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (i : Fin n) (j : Fin m) (e : Bool)
    (hb : Continuous fun q : ℝ × ℝ × ℝ => b q.1 i q.2)
    (hper : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, b u i (s + 1, t) = b u i (s, t))
    (hg : ContinuousOn (fun q : ℝ × ℝ => endGerm (a q.1) j e (0, q.2))
      (univ ×ˢ Icc (-1 : ℝ) 1))
    (hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, |t| ≤ 1 → ∀ θ ∈ Icc (-1 : ℝ) 1,
      b u i (s, t) ≠ endGerm (a u) j e (0, θ)) :
    ∃ d : ℝ, 0 < d ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc (-1 : ℝ) 1, ∀ s t, |t| ≤ 1 →
      d ≤ dist (b u i (s, t)) (endGerm (a u) j e (0, θ)) := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hf : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ =>
      dist (b x.1 i (x.2.1, x.2.2.1)) (endGerm (a x.1) j e (0, x.2.2.2)))
      (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))) := by
    have h1 : Continuous fun x : ℝ × ℝ × ℝ × ℝ => b x.1 i (x.2.1, x.2.2.1) :=
      hb.comp (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ × ℝ => (x.1, (x.2.1, x.2.2.1)))
    have h2 : ContinuousOn (fun x : ℝ × ℝ × ℝ × ℝ => endGerm (a x.1) j e (0, x.2.2.2))
        (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1))) := by
      refine hg.comp (f := fun x : ℝ × ℝ × ℝ × ℝ => (x.1, x.2.2.2)) (by fun_prop) ?_
      rintro ⟨u, s, t, θ⟩ ⟨-, -, -, hθ⟩
      exact ⟨mem_univ _, hθ⟩
    exact continuous_dist.comp_continuousOn (h1.continuousOn.prodMk h2)
  obtain ⟨d, hd, hmin⟩ := exists_pos_le_of_isCompact hK hf (by
    rintro ⟨u, s, t, θ⟩ ⟨hu, -, ht, hθ⟩
    exact dist_pos.2 (hne u hu s t (abs_le.2 ht) θ hθ))
  refine ⟨d, hd, fun u hu θ hθ s t ht => ?_⟩
  obtain ⟨s', hs', hss'⟩ := (show Function.Periodic (fun s => b u i (s, t)) 1 from
    fun s => hper u hu s t).exists_mem_Ico₀ one_pos s
  have hss'' : b u i (s, t) = b u i (s', t) := hss'
  rw [hss'']
  exact hmin (u, s', t, θ) ⟨hu, ⟨hs'.1, hs'.2.le⟩, abs_le.1 ht, hθ⟩

/-- The end arc of a rectangle keeps a uniform distance from a compact part of a rectangle that
it does not meet at any time of `[0, 1]`. -/
theorem exists_separation_rect {m : ℕ} {a : ℝ → Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (j j' : Fin m) (e : Bool)
    (ha : ContinuousOn (fun q : ℝ × ℝ × ℝ => a q.1 j' q.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)))
    (hg : ContinuousOn (fun q : ℝ × ℝ => endGerm (a q.1) j e (0, q.2))
      (univ ×ˢ Icc (-1 : ℝ) 1))
    {R : Set (ℝ × ℝ)} (hR : IsCompact R) (hsub : R ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    (hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p' ∈ R, ∀ θ ∈ Icc (-1 : ℝ) 1,
      a u j' p' ≠ endGerm (a u) j e (0, θ)) :
    ∃ d : ℝ, 0 < d ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc (-1 : ℝ) 1, ∀ p' ∈ R,
      d ≤ dist (a u j' p') (endGerm (a u) j e (0, θ)) := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ (R ×ˢ Icc (-1 : ℝ) 1)) :=
    isCompact_Icc.prod (hR.prod isCompact_Icc)
  have hf : ContinuousOn (fun x : ℝ × (ℝ × ℝ) × ℝ =>
      dist (a x.1 j' x.2.1) (endGerm (a x.1) j e (0, x.2.2)))
      (Icc (0 : ℝ) 1 ×ˢ (R ×ˢ Icc (-1 : ℝ) 1)) := by
    have h1 : ContinuousOn (fun x : ℝ × (ℝ × ℝ) × ℝ => a x.1 j' x.2.1)
        (Icc (0 : ℝ) 1 ×ˢ (R ×ˢ Icc (-1 : ℝ) 1)) := by
      refine ha.comp (f := fun x : ℝ × (ℝ × ℝ) × ℝ => (x.1, x.2.1)) (by fun_prop) ?_
      rintro ⟨u, p', θ⟩ ⟨-, hp', -⟩
      exact ⟨mem_univ _, hsub hp'⟩
    have h2 : ContinuousOn (fun x : ℝ × (ℝ × ℝ) × ℝ => endGerm (a x.1) j e (0, x.2.2))
        (Icc (0 : ℝ) 1 ×ˢ (R ×ˢ Icc (-1 : ℝ) 1)) := by
      refine hg.comp (f := fun x : ℝ × (ℝ × ℝ) × ℝ => (x.1, x.2.2)) (by fun_prop) ?_
      rintro ⟨u, p', θ⟩ ⟨-, -, hθ⟩
      exact ⟨mem_univ _, hθ⟩
    exact continuous_dist.comp_continuousOn (h1.prodMk h2)
  obtain ⟨d, hd, hmin⟩ := exists_pos_le_of_isCompact hK hf (by
    rintro ⟨u, p', θ⟩ ⟨hu, hp', hθ⟩
    exact dist_pos.2 (hne u hu p' hp' θ hθ))
  exact ⟨d, hd, fun u hu θ hθ p' hp' => hmin (u, p', θ) ⟨hu, hp', hθ⟩⟩

/-- **Uniform separation.**  In a family of relative links of the cylinder, for
every `S₁ > 0` there is `d > 0` such that at every time `u ∈ [0, 1]` every point of the end arc
of every rectangle end `(j, e)` has distance at least `d` from every annulus, from every other
rectangle, and from the points of its own rectangle whose first coordinate, read from the end
`e`, is at least `S₁`. -/
theorem exists_separation {k n m : ℕ} (ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3))
    (b : ℝ → Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (a : ℝ → Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (h : IsRelFamily ξ b a) {S₁ : ℝ}
    (hS₁ : 0 < S₁) :
    ∃ d : ℝ, 0 < d ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ (j : Fin m) (e : Bool), ∀ θ ∈ Icc (-1 : ℝ) 1,
      (∀ i s t, |t| ≤ 1 → d ≤ dist (b u i (s, t)) (endGerm (a u) j e (0, θ))) ∧
      ∀ j', ∀ p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
        (j' ≠ j ∨ S₁ ≤ (if e then 1 - p'.1 else p'.1)) →
          d ≤ dist (a u j' p') (endGerm (a u) j e (0, θ)) := by
  obtain ⟨hb, ha, hlink⟩ := h
  have hg : ∀ (j : Fin m) (e : Bool), ContinuousOn
      (fun q : ℝ × ℝ => endGerm (a q.1) j e (0, q.2)) (univ ×ˢ Icc (-1 : ℝ) 1) :=
    fun j e => continuousOn_endGerm j (ha j).continuousOn e
  -- the annuli
  have h1 : ∀ x : Fin n × Fin m × Bool, ∃ d : ℝ, 0 < d ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc (-1 : ℝ) 1, ∀ s t, |t| ≤ 1 →
        d ≤ dist (b u x.1 (s, t)) (endGerm (a u) x.2.1 x.2.2 (0, θ)) := by
    rintro ⟨i, j, e⟩
    refine exists_separation_annulus i j e (hb i).continuous ?_ (hg j e) ?_
    · intro u hu s t
      exact (hlink u hu).1.2.1 i s t
    · intro u hu s t ht θ hθ
      obtain ⟨p, hp, hpe, -⟩ := exists_endGerm_eq (a u) j e hθ
      rw [hpe]
      exact (hlink u hu).2.2.2.2.2.1 i j s t ht p hp
  -- the rectangles
  have h2 : ∀ x : Fin m × Bool × Fin m, ∃ d : ℝ, 0 < d ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ ∈ Icc (-1 : ℝ) 1, ∀ p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
        (x.2.2 ≠ x.1 ∨ S₁ ≤ (if x.2.1 then 1 - p'.1 else p'.1)) →
          d ≤ dist (a u x.2.2 p') (endGerm (a u) x.1 x.2.1 (0, θ)) := by
    rintro ⟨j, e, j'⟩
    have hR : IsCompact ((Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∩
        {p' : ℝ × ℝ | j' ≠ j ∨ S₁ ≤ (if e then 1 - p'.1 else p'.1)}) := by
      refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
      by_cases hj : j' = j
      · have h0 : {p' : ℝ × ℝ | j' ≠ j ∨ S₁ ≤ (if e then 1 - p'.1 else p'.1)} =
            {p' : ℝ × ℝ | S₁ ≤ (if e then 1 - p'.1 else p'.1)} := by
          ext p'
          simp [hj]
        rw [h0]
        cases e
        · simpa using isClosed_le continuous_const continuous_fst
        · simpa using isClosed_le continuous_const (continuous_const.sub continuous_fst)
      · have h0 : {p' : ℝ × ℝ | j' ≠ j ∨ S₁ ≤ (if e then 1 - p'.1 else p'.1)} = univ := by
          ext p'
          simp [hj]
        rw [h0]
        exact isClosed_univ
    obtain ⟨d, hd, hmin⟩ := exists_separation_rect j j' e (ha j').continuousOn (hg j e) hR
      inter_subset_left (by
        intro u hu p' hp' θ hθ
        obtain ⟨p, hp, hpe, hp1⟩ := exists_endGerm_eq (a u) j e hθ
        rw [hpe]
        intro heq
        obtain ⟨hjj, hpp⟩ := (hlink u hu).2.2.2.2.1 j' j p' hp'.1 p hp heq
        rcases hp'.2 with hc | hc
        · exact hc hjj
        · rw [← hpp] at hp1
          cases e
          · simp only [Bool.false_eq_true, if_false] at hc hp1
            linarith
          · simp only [if_true] at hc hp1
            linarith)
    exact ⟨d, hd, fun u hu θ hθ p' hp' hc => hmin u hu θ hθ p' ⟨hp', hc⟩⟩
  choose d₁ hd₁ hmin₁ using h1
  choose d₂ hd₂ hmin₂ using h2
  obtain ⟨D₁, hD₁, hle₁⟩ := exists_pos_le_of_finite d₁ hd₁
  obtain ⟨D₂, hD₂, hle₂⟩ := exists_pos_le_of_finite d₂ hd₂
  refine ⟨min D₁ D₂, lt_min hD₁ hD₂, fun u hu j e θ hθ =>
    ⟨fun i s t ht => ?_, fun j' p' hp' hc => ?_⟩⟩
  · exact (min_le_left _ _).trans ((hle₁ (i, j, e)).trans (hmin₁ (i, j, e) u hu θ hθ s t ht))
  · exact (min_le_right _ _).trans
      ((hle₂ (j, e, j')).trans (hmin₂ (j, e, j') u hu θ hθ p' hp' hc))

end RelKauffmanCylinder

end Skein
