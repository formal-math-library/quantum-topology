import Canon.Lemmas.Links5.Proofs.DiagramPath.Blend
import Canon.Lemmas.Links5.Proofs.DiagramPath.Stages

/-!
# The stages of a path interpolated with one of them

The stages of a path of diagrams are interpolated with the stage at one time, so that arcs stay at
right angles to the sides of squares. Near that time all interpolations are embedded and lie
between the faces.

## Main definitions

* `Links5.DiagramPath.blended`: the interpolations.

## Main statements

* `Links5.DiagramPath.eventually_isEmbedded_blended`
* `Links5.DiagramPath.eventually_height_blended`
-/

noncomputable section

open CategoryTheory Set Filter Topology Function
open scoped Manifold ContDiff

namespace Links5.DiagramPath

universe u v

open Canon Canon.Skein Canon.Skein.RibbonLevel

variable {V : Type u} {X Y : SkeinObject V (𝓡 2) Plane} [Category.{v} V] [MonoidalCategory V]
  [RightRigidCategory V] {T U : SkeinDiagram X Y} (P : Canon.Skein.RibbonLevel.DiagramPath T)

/-- The squares of a path stay immersed. -/
theorem squareDeriv_apply_ne_zero (c : Fin T.graph.numCoupons) (s : ℝ) {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ × ℝ) 1) {e : ℝ × ℝ} (he : e ≠ 0) : P.squareDeriv c s q e ≠ 0 := fun h =>
  he ((isEmbedded_pathFamily P s).immersed c q hq (h.trans (map_zero _).symm))

/-- The correction at the end `b` of a strand of vectors `f` that are parallel to the images of `e`
at the places of squares. -/
def endTwist (s₀ : ℝ) (e : ℝ × ℝ)
    (f : Fin T.graph.numLoops ⊕ Fin T.graph.numEdges → ℝ → ℝ → Point) :
    Fin T.graph.numLoops ⊕ Fin T.graph.numEdges → Fin 2 → ℝ → Point
  | .inl _, _, _ => 0
  | .inr i, b, s => Sum.elim
      (fun p => twist (P.squareDeriv p.1 s₀ ((T.graph.label p.1).portPoint p.2) e)
        (f (.inr i) s₀ ((b : ℕ) : ℝ))
        (P.squareDeriv p.1 s ((T.graph.label p.1).portPoint p.2) e) (f (.inr i) s ((b : ℕ) : ℝ)))
      (fun _ => 0) (diagramStop T (i, b))

section EndTwist

variable {s₀ : ℝ} {e : ℝ × ℝ} {f : Fin T.graph.numLoops ⊕ Fin T.graph.numEdges → ℝ → ℝ → Point}
  {i : Fin T.graph.numEdges} {b : Fin 2}

/-- The correction at the place of a square. -/
theorem endTwist_of_inl {p : Σ c, (T.graph.label c).Port} (h : diagramStop T (i, b) = .inl p)
    (s : ℝ) : endTwist P s₀ e f (.inr i) b s =
      twist (P.squareDeriv p.1 s₀ ((T.graph.label p.1).portPoint p.2) e)
        (f (.inr i) s₀ ((b : ℕ) : ℝ))
        (P.squareDeriv p.1 s ((T.graph.label p.1).portPoint p.2) e)
        (f (.inr i) s ((b : ℕ) : ℝ)) := by
  simp only [endTwist, h, Sum.elim_inl]

/-- Free ends are not corrected. -/
theorem endTwist_of_inr {y : Fin X.size ⊕ Fin Y.size} (h : diagramStop T (i, b) = .inr y) (s : ℝ) :
    endTwist P s₀ e f (.inr i) b s = 0 := by
  simp only [endTwist, h, Sum.elim_inr]

/-- The corrections are continuous in the time. -/
theorem continuous_endTwist (he : e ≠ 0) (hf : ∀ i, Continuous fun z : ℝ × ℝ => f i z.1 z.2) (i b) :
    Continuous (endTwist P s₀ e f i b) := by
  rcases i with i | i
  · exact continuous_const
  rcases h : diagramStop T (i, b) with p | y
  · rw [funext (endTwist_of_inl P h)]
    exact continuous_twist (((P.continuous_squareDeriv p.1).comp
      (f := fun s : ℝ => (s, (T.graph.label p.1).portPoint p.2)) (by fun_prop)).clm_apply
        continuous_const) ((hf (.inr i)).comp (f := fun s : ℝ => (s, ((b : ℕ) : ℝ))) (by fun_prop))
      fun s => squareDeriv_apply_ne_zero P p.1 s ((T.graph.label p.1).portPoint_mem p.2) he
  · rw [funext (endTwist_of_inr P h)]
    exact continuous_const

/-- At the time `s₀` nothing is corrected. -/
theorem endTwist_self (i b) : endTwist P s₀ e f i b s₀ = 0 := by
  rcases i with i | i
  · rfl
  rcases h : diagramStop T (i, b) with p | y
  · exact (endTwist_of_inl P h s₀).trans (twist_self _ _)
  · exact endTwist_of_inr P h s₀

end EndTwist

/-- The stages of a path interpolated with the stage `s₀`, so that arcs stay at right angles to the
sides of squares. -/
def blended (s₀ : ℝ) :
    Family (ℝ × ℝ) (Fin T.graph.numLoops ⊕ Fin T.graph.numEdges) (Fin T.graph.numCoupons) Point :=
  (pathFamily P).blend s₀ (endTwist P s₀ (0, 1) (pathFamily P).velocity)
    (endTwist P s₀ (1, 0) (pathFamily P).framing)
    (continuous_endTwist P (by simp) (pathFamily P).continuous_velocity)
    (continuous_endTwist P (by simp) (pathFamily P).continuous_framing)

/-- The curves of the blends of the stage `s₀` with itself are those of this stage. -/
theorem curve_blended_self (s₀ l : ℝ) (i) (t : ℝ) :
    (blended P s₀).curve i (s₀, l) t = (pathFamily P).curve i s₀ t := by
  simp only [blended, Family.blend, endTwist_self, smul_zero, Finset.sum_const_zero, sub_zero]
  module

/-- The blends of the stage `s₀` with itself are this stage. -/
theorem isEmbedded_blended_self (s₀ l : ℝ) :
    (blended P s₀).IsEmbedded (fun i => i.isLeft = true) (Meets T) (s₀, l) := by
  have h : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (x : E), (1 - l) • x + l • x = x :=
    fun x => by module
  have h2 : ∀ i t, (blended P s₀).velocity i (s₀, l) t = (pathFamily P).velocity i s₀ t :=
    fun i t => by simp [blended, Family.blend, endTwist_self, h]
  have h3 : ∀ i t, (blended P s₀).framing i (s₀, l) t = (pathFamily P).framing i s₀ t :=
    fun i t => by simp [blended, Family.blend, endTwist_self, h]
  have h4 : ∀ c q, (blended P s₀).square c (s₀, l) q = (pathFamily P).square c s₀ q := fun c q =>
    h _
  have h5 : ∀ c q, (blended P s₀).squareDeriv c (s₀, l) q = (pathFamily P).squareDeriv c s₀ q :=
    fun c q => h _
  obtain ⟨g1, g2, g3, g4, g5⟩ := isEmbedded_pathFamily P s₀
  constructor
  · simpa only [h2, h3] using g1
  · simpa only [h5] using g2
  · simpa only [curve_blended_self] using g3
  · simpa only [h4] using g4
  · simpa only [curve_blended_self, h4] using g5

section BlendedEnd

variable {s₀ : ℝ} {i : Fin T.graph.numEdges} {b : Fin 2}

/-- The arcs of the blends end where those of the stages do. -/
theorem curve_blended_end (a : ℝ × ℝ) : (blended P s₀).curve (.inr i) a ((b : ℕ) : ℝ) =
    (1 - a.2) • (pathFamily P).curve (.inr i) s₀ ((b : ℕ) : ℝ) +
      a.2 • (pathFamily P).curve (.inr i) a.1 ((b : ℕ) : ℝ) := by
  simp [blended, Family.blend, ramp_end]

/-- The arcs of the blends end at the places of squares. -/
theorem curve_blended_eq_square {p : Σ c, (T.graph.label c).Port}
    (hp : diagramStop T (i, b) = .inl p) (a : ℝ × ℝ) :
    (blended P s₀).curve (.inr i) a ((b : ℕ) : ℝ) =
      (blended P s₀).square p.1 a ((T.graph.label p.1).portPoint p.2) := by
  have h : ∀ s, (pathFamily P).curve (.inr i) s ((b : ℕ) : ℝ) =
      P.square p.1 s ((T.graph.label p.1).portPoint p.2) := fun s => by
    rw [curve_inr P i s (arcEnd_mem_Icc b), P.curve_end_eq, hp]
    rfl
  rw [curve_blended_end, h, h]
  rfl

/-- The arcs of the blends leave the squares at right angles to the sides. -/
theorem isAttachedBy_blended {p : Σ c, (T.graph.label c).Port}
    (hp : diagramStop T (i, b) = .inl p) {a : ℝ × ℝ} (ha : a.2 ∈ Icc (0 : ℝ) 1) :
    IsAttachedBy p.2 ((blended P s₀).squareDeriv p.1 a ((T.graph.label p.1).portPoint p.2))
      ((blended P s₀).velocity (.inr i) a ((b : ℕ) : ℝ))
      ((blended P s₀).framing (.inr i) a ((b : ℕ) : ℝ)) := by
  obtain ⟨x, e, hx, he, hv, hf⟩ := isAttachedBy P hp s₀
  obtain ⟨x', e', hx', he', hv', hf'⟩ := isAttachedBy P hp a.1
  rw [← velocity_inr P i _ (arcEnd_mem_Icc b)] at hv hv'
  rw [← framing_inr P i _ (arcEnd_mem_Icc b)] at hf hf'
  have h0 : ∀ s, ∀ e : ℝ × ℝ, e ≠ 0 →
      P.squareDeriv p.1 s ((T.graph.label p.1).portPoint p.2) e ≠ 0 := fun s e he =>
    squareDeriv_apply_ne_zero P p.1 s ((T.graph.label p.1).portPoint_mem p.2) he
  have hsum : ∀ (g : Fin 2 → ℝ) (D : Fin 2 → Point), (∀ b', g b' = if b' = b then 1 else 0) →
      ∑ b', g b' • D b' = D b := fun g D hg => by
    simp [hg]
  have hpos : ∀ {u u' : ℝ}, 0 < u → 0 < u' → 0 < (1 - a.2) * u + a.2 * u' := fun h h' =>
    convex_Ioi (0 : ℝ) h h' (sub_nonneg.2 ha.2) ha.1 (sub_add_cancel _ _)
  refine ⟨(1 - a.2) * x + a.2 * x', (1 - a.2) * e + a.2 * e', ?_, ?_, ?_, ?_⟩
  · split_ifs at hx hx' ⊢
    · exact hpos hx hx'
    · linarith [hpos hx hx']
  · split_ifs at hx hx'
    · have := hpos (neg_pos.2 (neg_of_mul_neg_right he hx.le))
        (neg_pos.2 (neg_of_mul_neg_right he' hx'.le))
      exact mul_neg_of_pos_of_neg (hpos hx hx') (by linarith)
    · have := hpos (pos_of_mul_neg_right he (neg_pos.1 hx).le)
        (pos_of_mul_neg_right he' (neg_pos.1 hx').le)
      exact mul_neg_of_neg_of_pos (by linarith [hpos hx hx']) this
  · show (1 - a.2) • (pathFamily P).velocity (.inr i) s₀ ((b : ℕ) : ℝ) +
      a.2 • (pathFamily P).velocity (.inr i) a.1 ((b : ℕ) : ℝ) - (a.2 * (1 - a.2)) •
        ∑ b', deriv (ramp b') ((b : ℕ) : ℝ) • endTwist P s₀ (0, 1) (pathFamily P).velocity (.inr i)
          b' a.1 = _
    rw [hsum _ _ fun b' => deriv_ramp_end b' b, endTwist_of_inl P hp, hv, hv',
      sub_twist (h0 _ _ (by simp)) (h0 _ _ (by simp))]
    rfl
  · show (1 - a.2) • (pathFamily P).framing (.inr i) s₀ ((b : ℕ) : ℝ) +
      a.2 • (pathFamily P).framing (.inr i) a.1 ((b : ℕ) : ℝ) - (a.2 * (1 - a.2)) •
        ∑ b', cut b' ((b : ℕ) : ℝ) • endTwist P s₀ (1, 0) (pathFamily P).framing (.inr i)
          b' a.1 = _
    rw [hsum _ _ fun b' => cut_end b' b, endTwist_of_inl P hp, hf, hf',
      sub_twist (h0 _ _ (by simp)) (h0 _ _ (by simp))]
    rfl

end BlendedEnd

/-- **Near a stage all blends with it are embedded.** -/
theorem eventually_isEmbedded_blended (s₀ : ℝ) : ∀ᶠ s in 𝓝 s₀, ∀ l ∈ Icc (0 : ℝ) 1,
    (blended P s₀).IsEmbedded (fun i => i.isLeft = true) (Meets T) (s, l) := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun l hl => ?_
  refine (blended P s₀).eventually_isEmbedded ?_ (isEmbedded_blended_self P s₀ l) ?_
  · rintro (i | i) hi a t
    · have h : ∀ s, (pathFamily P).curve (.inl i) s (t + 1) = (pathFamily P).curve (.inl i) s t :=
        fun s => let ⟨_, hU⟩ := P.isDiagram s; congrArg Prod.fst (hU.loop_periodic i t)
      simp [blended, Family.blend, endTwist, h]
    · exact absurd hi Bool.false_ne_true
  · rintro (i | i) c t - q - hm
    · exact hm.elim
    obtain ⟨b, p, hp, rfl, rfl⟩ := hm
    obtain ⟨x, e, hx, he, hv, -⟩ := isAttachedBy_blended P (s₀ := s₀) hp (a := (s₀, l)) hl
    refine ⟨Eventually.of_forall (curve_blended_eq_square P hp), x, left_ne_zero_of_mul he.ne, hv,
      fun t' ht' q' hq' => ?_⟩
    have hd := (diagramStop_spec T (i, b)).2.1
    rw [hp] at hd
    have h0 := hq'.1.2
    have h1 := hq'.2.2
    rcases p with j | j <;>
      simp only [stopArrives, Sum.elim_inl, CouponLabel.arrives, Sum.elim_inr] at hd <;>
      simp only [CouponLabel.portEnd, Sum.elim_inl, Sum.elim_inr] at hx <;>
      fin_cases b <;> simp_all [CouponLabel.portPoint]
    · exact mul_nonpos_of_nonneg_of_nonpos h0 (mul_nonpos_of_nonpos_of_nonneg hx.le ht'.1)
    · exact mul_nonpos_of_nonneg_of_nonpos h0
        (mul_nonpos_of_nonneg_of_nonpos hx.le (sub_nonpos.2 ht'.2))
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h1) (mul_nonneg hx.le ht'.1)
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h1)
        (mul_nonneg_of_nonpos_of_nonpos hx.le (sub_nonpos.2 ht'.2))

/-- Near a free end the arcs of the blends are interpolated. -/
theorem eventually_blended_eq {s₀ : ℝ} {i : Fin T.graph.numEdges} {b : Fin 2}
    {y : Fin X.size ⊕ Fin Y.size} (hy : diagramStop T (i, b) = .inr y) :
    ∀ᶠ t in 𝓝 ((b : ℕ) : ℝ), ∀ a,
      (blended P s₀).curve (.inr i) a t = (1 - a.2) • (pathFamily P).curve (.inr i) s₀ t +
        a.2 • (pathFamily P).curve (.inr i) a.1 t ∧
      (blended P s₀).framing (.inr i) a t = (1 - a.2) • (pathFamily P).framing (.inr i) s₀ t +
        a.2 • (pathFamily P).framing (.inr i) a.1 t := by
  have h : ∀ᶠ t in 𝓝 ((b : ℕ) : ℝ), ∀ b', b' ≠ b → cut b' t = 0 :=
    eventually_all.2 fun b' => eventually_imp_distrib_left.2 eventually_cut_eq_zero
  filter_upwards [h] with t ht a
  have h1 : ∀ (e : ℝ × ℝ) f (b' : Fin 2), cut b' t • endTwist P s₀ e f (.inr i) b' a.1 = 0 := by
    intro e f b'
    by_cases hb : b' = b
    · rw [hb, endTwist_of_inr P hy, smul_zero]
    · rw [ht b' hb, zero_smul]
  have h2 : ∀ (e : ℝ × ℝ) f (b' : Fin 2), ramp b' t • endTwist P s₀ e f (.inr i) b' a.1 = 0 := by
    intro e f b'
    rw [ramp, mul_smul, h1, smul_zero]
  constructor
  · simp only [blended, Family.blend, h2, Finset.sum_const_zero, smul_zero, sub_zero]
  · simp only [blended, Family.blend, h1, Finset.sum_const_zero, smul_zero, sub_zero]

/-- Near a stage the arcs of the blends with it stay between the faces. -/
theorem eventually_height_blended (s₀ : ℝ) (i : Fin T.graph.numEdges) : ∀ᶠ s in 𝓝 s₀,
    ∀ l ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
      (blended P s₀).curve (.inr i) (s, l) t 1 ∈ Ioo (-1 : ℝ) 1 := by
  have hst : ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, (pathFamily P).curve (.inr i) s t 1 ∈ Ioo (-1 : ℝ) 1 :=
    fun s t ht => by
      obtain ⟨U, hU⟩ := P.isDiagram s
      rw [curve_inr P i s (Ioo_subset_Icc_self ht)]
      exact hU.edge_height i ht
  have key : ∀ᶠ s in 𝓝 s₀, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, z.1 ∈ Icc (0 : ℝ) 1 →
      z.2 ∈ Ioo (0 : ℝ) 1 → (blended P s₀).curve (.inr i) (s, z.1) z.2 1 ∈ Ioo (-1 : ℝ) 1 := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually ?_
    rintro ⟨l, t⟩ ⟨hl, ht⟩
    have hopen : (pathFamily P).curve (.inr i) s₀ t 1 ∈ Ioo (-1 : ℝ) 1 →
        ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (s₀, l, t),
          (blended P s₀).curve (.inr i) (z.1, z.2.1) z.2.2 1 ∈ Ioo (-1 : ℝ) 1 := fun h =>
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp
        (((blended P s₀).continuous_curve (.inr i)).comp
          (f := fun z : ℝ × ℝ × ℝ => ((z.1, z.2.1), z.2.2)) (by fun_prop))).continuousAt.eventually
            (isOpen_Ioo.mem_nhds (by simpa [curve_blended_self] using h))
    have hb : ∀ b : Fin 2, t = ((b : ℕ) : ℝ) → ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (s₀, l, t),
        z.2.1 ∈ Icc (0 : ℝ) 1 → z.2.2 ∈ Ioo (0 : ℝ) 1 →
          (blended P s₀).curve (.inr i) (z.1, z.2.1) z.2.2 1 ∈ Ioo (-1 : ℝ) 1 := by
      rintro b rfl
      rcases hs : diagramStop T (i, b) with p | y
      · refine (hopen ?_).mono fun _ h _ _ => h
        obtain ⟨U, hU⟩ := P.isDiagram s₀
        rw [curve_inr P i s₀ (arcEnd_mem_Icc b), P.curve_end_eq, hs]
        exact hU.square_height p.1 ((T.graph.label p.1).portPoint_mem p.2)
      · have := (continuous_snd.snd.tendsto (s₀, l, ((b : ℕ) : ℝ))).eventually
          (eventually_blended_eq P (s₀ := s₀) hs)
        filter_upwards [this] with z hz hl ht
        rw [(hz _).1]
        exact convex_Ioo (-1 : ℝ) 1 (hst s₀ _ ht) (hst z.1 _ ht) (sub_nonneg.2 hl.2) hl.1
          (sub_add_cancel _ _)
    rcases ht.1.eq_or_lt with h0 | h0
    · exact hb 0 (by simpa using h0.symm)
    rcases ht.2.eq_or_lt with h1 | h1
    · exact hb 1 (by simpa using h1)
    · exact (hopen (hst s₀ t ⟨h0, h1⟩)).mono fun _ h _ _ => h
  exact key.mono fun s hs l hl t ht => hs (l, t) ⟨hl, Ioo_subset_Icc_self ht⟩ hl ht

end Links5.DiagramPath
