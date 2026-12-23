import Canon.Lemmas.Topology.RibbonTangle.Bands

/-!
# Closed ribbon tangles made of rings

Rings of radius `1` about vertical axes, apart from each other, form a ribbon tangle without bands.
Such tangles are stacked and put side by side by moving the rings.

## Main definitions

* `ComparisonTheorems.RibbonTangleFunctor.rings`: the tangle of the rings with given places.

## Main results

* `ComparisonTheorems.RibbonTangleFunctor.isStacking_rings`
* `ComparisonTheorems.RibbonTangleFunctor.isJuxtaposition_rings`
-/

open Real Set Topology unitInterval

noncomputable section

namespace ComparisonTheorems.RibbonTangleFunctor

universe w

/-- The point with the angle `z` and the transverse parameter `s` of the ring with the place
`(x, l, h)`: it stands about the vertical line over `(x, 0)`, from the height `l` to the height
`l + h`. -/
def ringPoint (c : ℝ × ℝ × ℝ) (z : ℂ) (s : ℝ) : ℝ × ℝ × ℝ := (c.1 + z.re, z.im, c.2.1 + c.2.2 * s)

/-- The rings with the places `c` stand inside the slab and apart from each other. -/
def RingsApart {n : ℕ} (c : Fin n → ℝ × ℝ × ℝ) : Prop :=
  (∀ j, 0 < (c j).2.1 ∧ 0 < (c j).2.2 ∧ (c j).2.1 + (c j).2.2 < 1) ∧
    ∀ i j, i < j → 2 < |(c i).1 - (c j).1| ∨ (c i).2.1 + (c i).2.2 < (c j).2.1

/-- Two of the rings have no common point. -/
theorem RingsApart.ne {n : ℕ} {c : Fin n → ℝ × ℝ × ℝ} (hc : RingsApart c) {i j : Fin n}
    (hij : i < j) (z z' : Circle) (s s' : I) : ringPoint (c i) z s ≠ ringPoint (c j) z' s' := by
  intro e
  have e₁ : (c i).1 + (z : ℂ).re = (c j).1 + (z' : ℂ).re := congrArg Prod.fst e
  have e₂ : (c i).2.1 + (c i).2.2 * s = (c j).2.1 + (c j).2.2 * s' :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
  have h := abs_le.1 ((Complex.abs_re_le_norm (z : ℂ)).trans_eq z.norm_coe)
  have h' := abs_le.1 ((Complex.abs_re_le_norm (z' : ℂ)).trans_eq z'.norm_coe)
  rcases hc.2 i j hij with h₁ | h₁
  · exact absurd h₁ (not_lt.2 (abs_le.2 ⟨by linarith [h.2, h'.1], by linarith [h.1, h'.2]⟩))
  · have := mul_le_mul_of_nonneg_left s.2.2 (hc.1 i).2.1.le
    have := mul_nonneg (hc.1 j).2.1.le s'.2.1
    linarith

/-- The map of the rings with the places `c`. -/
def ringsMap {n : ℕ} (c : Fin n → ℝ × ℝ × ℝ) :
    C((Fin 0 × I × I) ⊕ (Fin n × Circle × I), ℝ × ℝ × ℝ) :=
  ⟨Sum.elim (fun x => x.1.elim0) fun x => ringPoint (c x.1) x.2.1 x.2.2,
    continuous_sumElim.2 ⟨(IsEmbedding.of_subsingleton _).continuous,
      continuous_prod_of_discrete_left.2 fun j => by
        have : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
        unfold ringPoint
        fun_prop⟩⟩

/-- The rings are embedded. -/
theorem RingsApart.injective {n : ℕ} {c : Fin n → ℝ × ℝ × ℝ} (hc : RingsApart c) :
    Function.Injective (ringsMap c) := by
  rintro (⟨b, -⟩ | ⟨i, z, s⟩) (⟨b', -⟩ | ⟨j, z', s'⟩) e
  · exact b.elim0
  · exact b.elim0
  · exact b'.elim0
  rcases lt_trichotomy i j with h | rfl | h
  · exact absurd e (hc.ne h z z' s s')
  · have e₁ : (c i).1 + (z : ℂ).re = (c i).1 + (z' : ℂ).re := congrArg Prod.fst e
    have e₂ : (z : ℂ).im = (z' : ℂ).im := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
    have e₃ : (c i).2.1 + (c i).2.2 * s = (c i).2.1 + (c i).2.2 * s' :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
    obtain rfl : z = z' := Circle.ext (Complex.ext (add_left_cancel e₁) e₂)
    obtain rfl : s = s' :=
      Subtype.ext (mul_left_cancel₀ (hc.1 i).2.1.ne' (add_left_cancel e₃))
    rfl
  · exact absurd e.symm (hc.ne h z' z s' s)

/-- A ring is smooth and immersed. -/
theorem exists_smooth_ring {c : ℝ × ℝ × ℝ} (hc : 0 < c.2.2) : ∃ g : ℝ × ℝ → ℝ × ℝ × ℝ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧
      (∀ (θ : ℝ) (s : I), g (θ, (s : ℝ)) = ringPoint c (Circle.exp θ) s) ∧
      ∀ (θ : ℝ) (s : I), Function.Injective (fderiv ℝ g (θ, (s : ℝ))) := by
  have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      fun p : ℝ × ℝ => (c.1 + cos p.1, sin p.1, c.2.1 + c.2.2 * p.2) := by fun_prop
  refine ⟨_, hg, fun θ s => ?_, fun θ s => RibbonTangle.injective_fderiv_of_partial
    (a := (-sin θ, cos θ, 0)) (b := (0, 0, c.2.2 * 1)) (hg.differentiable (by decide) _) ?_ ?_
    fun u v h => ?_⟩
  · rw [ringPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  · exact ((hasDerivAt_cos θ).const_add c.1).prodMk
      ((hasDerivAt_sin θ).prodMk (hasDerivAt_const θ (c.2.1 + c.2.2 * s)))
  · exact (hasDerivAt_const (s : ℝ) (c.1 + cos θ)).prodMk
      ((hasDerivAt_const (s : ℝ) (sin θ)).prodMk
        (((hasDerivAt_id' (s : ℝ)).const_mul c.2.2).const_add c.2.1))
  · have h₁ : u * -sin θ + v * 0 = 0 := congrArg Prod.fst h
    have h₂ : u * cos θ + v * 0 = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
    have h₃ : u * 0 + v * (c.2.2 * 1) = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
    have hu : u = 0 := by linear_combination cos θ * h₂ - sin θ * h₁ - u * sin_sq_add_cos_sq θ
    exact ⟨hu, (mul_eq_zero.1 (by linear_combination h₃ : v * c.2.2 = 0)).resolve_right hc.ne'⟩

/-- The rings keep a distance from both levels. -/
theorem RingsApart.exists_height {n : ℕ} {c : Fin n → ℝ × ℝ × ℝ} (hc : RingsApart c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ j (s : I), (c j).2.1 + (c j).2.2 * s ∈ Icc ε (1 - ε) := by
  rcases isEmpty_or_nonempty (Fin n) with h | h
  · exact ⟨1, one_pos, fun j => h.elim j⟩
  obtain ⟨i, hi⟩ := Finite.exists_min fun j => min (c j).2.1 (1 - ((c j).2.1 + (c j).2.2))
  refine ⟨_, lt_min (hc.1 i).1 (sub_pos.2 (hc.1 i).2.2), fun j s => ?_⟩
  have h₁ := (hi j).trans (min_le_left _ _)
  have h₂ := (hi j).trans (min_le_right _ _)
  have := mul_nonneg (hc.1 j).2.1.le s.2.1
  have := mul_le_mul_of_nonneg_left s.2.2 (hc.1 j).2.1.le
  constructor <;> linarith

variable {Lab : Type w} {n : ℕ}

/-- The ribbon tangle of the rings with the places `c`, all of the colour `a`. -/
def rings (a : Lab) (c : Fin n → ℝ × ℝ × ℝ) (hc : RingsApart c) : RibbonTangle Lab where
  source := []
  target := []
  bands := 0
  annuli := n
  toFun := ringsMap c
  isEmbedding := ((ringsMap c).continuous.isClosedEmbedding hc.injective).isEmbedding
  smooth_band b := b.elim0
  smooth_annulus j := exists_smooth_ring (hc.1 j).2.1
  label _ := a
  slot := Equiv.equivOfIsEmpty (Fin 0 × Bool) (Fin 0 ⊕ Fin 0)
  slot_spec b := b.elim0
  mem_Icc x := by
    obtain ⟨ε, hε, h⟩ := hc.exists_height
    rcases x with ⟨b, -⟩ | ⟨j, -, s⟩
    · exact b.elim0
    · exact Icc_subset_Icc hε.le (by linarith) (h j s)
  mem_Ioo x := by
    obtain ⟨ε, hε, h⟩ := hc.exists_height
    rcases x with ⟨b, -⟩ | ⟨j, -, s⟩
    · exact b.elim0
    · exact Or.inl ⟨hε.trans_le (h j s).1, (h j s).2.trans_lt (by linarith)⟩
  straight := by
    obtain ⟨ε, hε, h⟩ := hc.exists_height
    refine ⟨ε, hε, fun b => b.elim0, fun x hx => ?_⟩
    rcases x with ⟨b, -⟩ | ⟨j, z, s⟩
    · exact b.elim0
    · exact absurd hx (not_or.2 ⟨not_lt.2 (h j s).1, not_lt.2 (h j s).2⟩)

/-- The coloured forward paths of one ring. -/
def ringFlags (a : Lab) (c : ℝ × ℝ × ℝ) : Set ((I → ℝ × ℝ × ℝ) × Lab) :=
  {q | ∃ (θ : C(I, ℝ)) (s : C(I, I)), Monotone θ ∧ Monotone s ∧
    q = (fun u => ringPoint c (Circle.exp (θ u)) (s u), a)}

/-- The coloured forward paths of the tangle are those of its rings. -/
theorem iUnion_flagsOf_rings (a : Lab) (c : Fin n → ℝ × ℝ × ℝ) (hc : RingsApart c) :
    ⋃ k, (rings a c hc).flagsOf k = ⋃ j, ringFlags a (c j) := by
  ext q
  simp only [mem_iUnion]
  constructor
  · rintro ⟨b | j, h⟩
    · exact b.elim0
    · obtain ⟨γ, ⟨θ, s, hθ, hs, rfl⟩, rfl⟩ := h
      exact ⟨j, θ, s, hθ, hs, rfl⟩
  · rintro ⟨j, θ, s, hθ, hs, rfl⟩
    exact ⟨.inr j, _, ⟨θ, s, hθ, hs, rfl⟩, rfl⟩

/-- Where a map of space moves a ring to another, it moves the coloured forward paths along. -/
theorem flagMap_image_ringFlags {a : Lab} {c d : ℝ × ℝ × ℝ} {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (h : ∀ z s, g (ringPoint c z s) = ringPoint d z s) :
    RibbonTangle.flagMap g '' ringFlags a c = ringFlags a d := by
  ext q
  constructor
  · rintro ⟨_, ⟨θ, s, hθ, hs, rfl⟩, rfl⟩
    exact ⟨θ, s, hθ, hs, Prod.ext (funext fun u => h _ _) rfl⟩
  · rintro ⟨θ, s, hθ, hs, rfl⟩
    exact ⟨_, ⟨θ, s, hθ, hs, rfl⟩, Prod.ext (funext fun u => h _ _) rfl⟩

/-- A tangle is assembled from its own coloured forward paths. -/
theorem isAssembledFrom_flags (T : RibbonTangle Lab) : T.IsAssembledFrom (⋃ k, T.flagsOf k) := by
  refine ⟨Subset.rfl, fun q hq => ⟨0, ![0, 1], ?_, rfl, rfl, fun i => ?_⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · have h : (fun v : I => q.1 (projIcc 0 1 zero_le_one
        ((1 - v) * (![0, 1] : Fin 2 → I) i.castSucc + v * (![0, 1] : Fin 2 → I) i.succ))) =
          q.1 := by
      fin_cases i
      funext v
      simp
    exact (congrArg (·, q.2) h).symm ▸ hq

/-- **Rings are stacked** by squeezing them into the two halves of the slab. -/
theorem isStacking_rings {m k : ℕ} {a : Lab} {c : Fin m → ℝ × ℝ × ℝ} {d : Fin k → ℝ × ℝ × ℝ}
    {e : Fin n → ℝ × ℝ × ℝ} (hc : RingsApart c) (hd : RingsApart d) (he : RingsApart e)
    (h : range e = range (fun j => ((c j).1, (c j).2.1 / 2, (c j).2.2 / 2)) ∪
      range fun j => ((d j).1, (1 + (d j).2.1) / 2, (d j).2.2 / 2)) :
    (rings a c hc).IsStacking (rings a d hd) (rings a e he) := by
  have h' := congrArg (fun S => ⋃ p ∈ S, ringFlags a p) h
  simp only [biUnion_union, biUnion_range] at h'
  have := isAssembledFrom_flags (rings a e he)
  rw [iUnion_flagsOf_rings, h'] at this
  rw [RibbonTangle.IsStacking, iUnion_flagsOf_rings, iUnion_flagsOf_rings, image_iUnion,
    image_iUnion]
  convert this using 4 <;> exact flagMap_image_ringFlags fun z s => by
    simp only [ringPoint]
    exact Prod.ext rfl (Prod.ext rfl (by ring))

/-- **Rings are put side by side** by moving them horizontally. -/
theorem isJuxtaposition_rings {m k : ℕ} {a : Lab} {c : Fin m → ℝ × ℝ × ℝ} {d : Fin k → ℝ × ℝ × ℝ}
    {e : Fin n → ℝ × ℝ × ℝ} (hc : RingsApart c) (hd : RingsApart d) (he : RingsApart e) {x y : ℝ}
    (hx : ∀ j, (c j).1 + x < -1) (hy : ∀ j, 1 < (d j).1 + y)
    (h : range e = range (fun j => ((c j).1 + x, (c j).2)) ∪
      range fun j => ((d j).1 + y, (d j).2)) :
    (rings a c hc).IsJuxtaposition (rings a d hd) (rings a e he) := by
  have h' := congrArg (fun S => ⋃ p ∈ S, ringFlags a p) h
  simp only [biUnion_union, biUnion_range] at h'
  have := isAssembledFrom_flags (rings a e he)
  rw [iUnion_flagsOf_rings, h'] at this
  have hf (x : ℝ) (p : ℝ × ℝ) : 0 < fderiv ℝ (fun p : ℝ × ℝ => p.1 + x) p (1, 0) := by
    rw [((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).add_const x).fderiv]
    exact one_pos
  refine ⟨fun p => p.1 + x, fun p => p.1 + y, 0, by fun_prop, by fun_prop, hf x, hf y, ?_, ?_, ?_⟩
  · rintro (⟨b, -⟩ | ⟨j, z, s⟩)
    · exact b.elim0
    · have := abs_le.1 ((Complex.abs_re_le_norm (z : ℂ)).trans_eq z.norm_coe)
      change (c j).1 + (z : ℂ).re + x < 0
      linarith [hx j]
  · rintro (⟨b, -⟩ | ⟨j, z, s⟩)
    · exact b.elim0
    · have := abs_le.1 ((Complex.abs_re_le_norm (z : ℂ)).trans_eq z.norm_coe)
      change 0 < (d j).1 + (z : ℂ).re + y
      linarith [hy j]
  rw [iUnion_flagsOf_rings, iUnion_flagsOf_rings, image_iUnion, image_iUnion]
  convert this using 4 <;> exact flagMap_image_ringFlags fun z s => by
    simp only [ringPoint]
    exact Prod.ext (by ring) rfl

end ComparisonTheorems.RibbonTangleFunctor

end
