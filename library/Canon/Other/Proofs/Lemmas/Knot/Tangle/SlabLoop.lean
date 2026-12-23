import Canon.Other.Proofs.Knot.Tangle.Projection
import Canon.Other.Proofs.Lemmas.Knot.Tangle.FreeCircle
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabShrinking
import Canon.Other.Proofs.Lemmas.Skein.ClosedCrossing

/-!
# Slab bands with one more circle

A framed loop that misses a slab band makes with it a slab band with one more circle. When the
front projection of the loop is a simple closed curve apart from that of the band, the code has one
more free circle and the same crossings.

## Main definitions

* `Canon.IsSlabLoop`, `Canon.addLoop`, `Canon.boxCircle`
-/

noncomputable section

open scoped ContDiff Real
open Set Filter Topology Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

open Skein.Closure (sn cn)

variable {n m a l : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → E}
  {C V : ℝ → E}

/-- A framed loop in the open slab. -/
structure IsSlabLoop (C V : ℝ → E) : Prop where
  contDiff : ContDiff ℝ ∞ C
  contDiff_field : ContDiff ℝ ∞ V
  periodic : Periodic C 1
  periodic_field : Periodic V 1
  independent : ∀ t, LinearIndependent ℝ ![deriv C t, V t]
  eq_imp : ∀ s t, C s = C t → ∃ k : ℤ, t = s + k
  mem_slab : ∀ t, C t 2 ∈ Ioo (0 : ℝ) 1

/-- Curves with one more circle, numbered last. -/
def addLoop {X : Type*} (γ : Fin a ⊕ Fin l → X) (C : X) : Fin a ⊕ Fin (l + 1) → X :=
  Sum.elim (fun i => γ (.inl i)) (Fin.snoc (fun i => γ (.inr i)) C)

@[simp] lemma addLoop_inl {X : Type*} (γ : Fin a ⊕ Fin l → X) (C : X) (i : Fin a) :
    addLoop γ C (.inl i) = γ (.inl i) := rfl

@[simp] lemma addLoop_castSucc {X : Type*} (γ : Fin a ⊕ Fin l → X) (C : X) (i : Fin l) :
    addLoop γ C (.inr i.castSucc) = γ (.inr i) := by simp [addLoop]

@[simp] lemma addLoop_last {X : Type*} (γ : Fin a ⊕ Fin l → X) (C : X) :
    addLoop γ C (.inr (Fin.last l)) = C := by simp [addLoop]

/-- Each component is an old one or the new circle. -/
lemma addLoop_component_cases (c : Fin a ⊕ Fin (l + 1)) :
    c = .inr (Fin.last l) ∨ ∃ d : Fin a ⊕ Fin l, Sum.map id Fin.castSucc d = c := by
  rcases c with i | i
  · exact .inr ⟨.inl i, rfl⟩
  · induction i using Fin.lastCases with
    | last => exact .inl rfl
    | cast i => exact .inr ⟨.inr i, rfl⟩

lemma addLoop_map {X : Type*} (γ : Fin a ⊕ Fin l → X) (C : X) (d : Fin a ⊕ Fin l) :
    addLoop γ C (Sum.map id Fin.castSucc d) = γ d := by cases d <;> simp

lemma slabTimes_castSucc (d : Fin a ⊕ Fin l) :
    slabTimes (Sum.map id Fin.castSucc d : Fin a ⊕ Fin (l + 1)) = slabTimes d := by
  cases d <;> rfl

/-- A loop that misses a band makes a band with it. -/
theorem IsSlabBand.addLoop (h : IsSlabBand e γ W) (hC : IsSlabLoop C V)
    (hd : ∀ c, ∀ s ∈ slabTimes c, ∀ t, γ c s ≠ C t) :
    IsSlabBand e (Canon.addLoop γ C) (Canon.addLoop W V) where
  smooth c := by
    rcases addLoop_component_cases c with rfl | ⟨d, rfl⟩
    · simpa using hC.contDiff.contDiffOn
    · rw [addLoop_map, slabTimes_castSucc]; exact h.smooth d
  smooth_field c := by
    rcases addLoop_component_cases c with rfl | ⟨d, rfl⟩
    · simpa using hC.contDiff_field.contDiffOn
    · rw [addLoop_map, slabTimes_castSucc]; exact h.smooth_field d
  periodic i := by
    induction i using Fin.lastCases with
    | last => simpa using hC.periodic
    | cast i => simpa using h.periodic i
  periodic_field i := by
    induction i using Fin.lastCases with
    | last => simpa using hC.periodic_field
    | cast i => simpa using h.periodic_field i
  independent c t ht := by
    rcases addLoop_component_cases c with rfl | ⟨d, rfl⟩
    · simpa [slabTimes, derivWithin_univ] using hC.independent t
    · rw [addLoop_map, addLoop_map, slabTimes_castSucc]
      exact h.independent d t (slabTimes_castSucc d ▸ ht)
  eq_imp c c' s hs t ht he := by
    rcases addLoop_component_cases c with rfl | ⟨d, rfl⟩ <;>
      rcases addLoop_component_cases c' with rfl | ⟨d', rfl⟩ <;>
      simp only [addLoop_map, addLoop_last] at he
    · exact ⟨rfl, .inr ⟨⟨_, rfl⟩, hC.eq_imp s t he⟩⟩
    · exact absurd he.symm (hd d' t (slabTimes_castSucc d' ▸ ht) s)
    · exact absurd he (hd d s (slabTimes_castSucc d ▸ hs) t)
    · obtain ⟨rfl, h'⟩ :=
        h.eq_imp d d' s (slabTimes_castSucc d ▸ hs) t (slabTimes_castSucc d' ▸ ht) he
      refine ⟨rfl, h'.imp id ?_⟩
      rintro ⟨⟨i, rfl⟩, hk⟩
      exact ⟨⟨i.castSucc, rfl⟩, hk⟩
  arc_mem_slab := h.arc_mem_slab
  circle_mem_slab i := by
    induction i using Fin.lastCases with
    | last => simpa using hC.mem_slab
    | cast i => simpa using h.circle_mem_slab i
  end_height := h.end_height
  bottom_strictMono := h.bottom_strictMono
  top_strictMono := h.top_strictMono
  transverse := h.transverse
  end_field := h.end_field

/-- A loop that misses a straight band makes a straight band with it. -/
theorem IsStraightBand.addLoop (h : IsStraightBand e γ W) (hC : IsSlabLoop C V)
    (hd : ∀ c, ∀ s ∈ slabTimes c, ∀ t, γ c s ≠ C t) :
    IsStraightBand e (Canon.addLoop γ C) (Canon.addLoop W V) where
  toIsSlabBand := h.toIsSlabBand.addLoop hC hd
  contDiff c := by
    rcases addLoop_component_cases c with rfl | ⟨d, rfl⟩
    · simpa using hC.contDiff
    · rw [addLoop_map]; exact h.contDiff d
  contDiff_field c := by
    rcases addLoop_component_cases c with rfl | ⟨d, rfl⟩
    · simpa using hC.contDiff_field
    · rw [addLoop_map]; exact h.contDiff_field d
  straight := h.straight

/-- A smooth family of loops that misses a family of bands makes a family with it. -/
theorem IsSlabFamily.addLoop {F G : Fin a ⊕ Fin l → ℝ × ℝ → E} {P Q : ℝ × ℝ → E}
    (h : IsSlabFamily e F G) (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (hl : ∀ u, IsSlabLoop (fun t => P (u, t)) fun t => Q (u, t))
    (hd : ∀ u c, ∀ s ∈ slabTimes c, ∀ t, F c (u, s) ≠ P (u, t)) :
    IsSlabFamily e (Canon.addLoop F P) (Canon.addLoop G Q) := by
  have e₀ : ∀ (F : Fin a ⊕ Fin l → ℝ × ℝ → E) (P : ℝ × ℝ → E) u,
      (fun c t => Canon.addLoop F P c (u, t)) =
        Canon.addLoop (fun c t => F c (u, t)) fun t => P (u, t) := fun F P u => funext fun c => by
    rcases addLoop_component_cases c with rfl | ⟨d, rfl⟩ <;> simp [addLoop_map]
  refine ⟨fun c => ?_, fun c => ?_, fun u => ?_⟩
  · rcases addLoop_component_cases c with rfl | ⟨d, rfl⟩
    · simpa using hP.contDiffOn
    · rw [addLoop_map, slabTimes_castSucc]; exact h.smooth d
  · rcases addLoop_component_cases c with rfl | ⟨d, rfl⟩
    · simpa using hQ.contDiffOn
    · rw [addLoop_map, slabTimes_castSucc]; exact h.smooth_field d
  · rw [e₀, e₀]
    exact (h.band u).addLoop (hl u) (hd u)

/-- The framed points of a band with a loop. -/
lemma slabFramedPoints_addLoop :
    slabFramedPoints (addLoop γ C) (addLoop W V) =
      slabFramedPoints γ W ∪ range fun t => (C t, V t) := by
  ext x
  simp only [slabFramedPoints, mem_iUnion, mem_union]
  constructor
  · rintro ⟨c, t, ht, rfl⟩
    rcases addLoop_component_cases c with rfl | ⟨d, rfl⟩
    · exact .inr ⟨t, by simp⟩
    · exact .inl ⟨d, t, slabTimes_castSucc d ▸ ht, by simp [addLoop_map]⟩
  · rintro (⟨d, t, ht, rfl⟩ | ⟨t, rfl⟩)
    · exact ⟨_, t, (slabTimes_castSucc d).symm ▸ ht, by simp [addLoop_map]⟩
    · exact ⟨.inr (Fin.last l), t, mem_univ t, by simp⟩

/-- The model of the trivial knot in a straight box. -/
def boxCircle (p : E) (ε t : ℝ) : E := slabBoxPoint p ε !₂[cn t / 2, sn t / 2, 0]

@[simp] lemma boxCircle_zero (p : E) (ε t : ℝ) :
    boxCircle p ε t 0 = p 0 + ε * (cn t / 2) := by simp [boxCircle]

@[simp] lemma boxCircle_one (p : E) (ε t : ℝ) : boxCircle p ε t 1 = p 1 := by simp [boxCircle]

@[simp] lemma boxCircle_two (p : E) (ε t : ℝ) :
    boxCircle p ε t 2 = p 2 + ε * (sn t / 2) := by simp [boxCircle]

lemma abs_boxCircle_le (p : E) {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) :
    |boxCircle p ε t 0 - p 0| ≤ ε / 2 ∧ |boxCircle p ε t 2 - p 2| ≤ ε / 2 := by
  simp only [boxCircle_zero, boxCircle_two, add_sub_cancel_left, abs_mul, abs_of_nonneg hε,
    abs_div, abs_two]
  constructor
  · nlinarith [Real.abs_cos_le_one (2 * π * t), show |cn t| = |Real.cos (2 * π * t)| from rfl]
  · nlinarith [Real.abs_sin_le_one (2 * π * t), show |sn t| = |Real.sin (2 * π * t)| from rfl]

lemma contDiff_boxCircle (ε : ℝ) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : X → E}
    {T : X → ℝ} (hP : ContDiff ℝ ∞ P) (hT : ContDiff ℝ ∞ T) :
    ContDiff ℝ ∞ fun x => boxCircle (P x) ε (T x) := by
  refine contDiff_euclidean.2 fun i => ?_
  have hp := fun j => (contDiff_euclidean.1 hP j)
  have := Skein.Closure.contDiff_sn.comp hT
  have := Skein.Closure.contDiff_cn.comp hT
  fin_cases i
  · simpa using (hp 0).add (contDiff_const.mul ((Skein.Closure.contDiff_cn.comp hT).div_const 2))
  · simpa using hp 1
  · simpa using (hp 2).add (contDiff_const.mul ((Skein.Closure.contDiff_sn.comp hT).div_const 2))

lemma hasDerivAt_boxCircle (p : E) (ε t : ℝ) :
    HasDerivAt (boxCircle p ε) !₂[-(ε * π * sn t), 0, ε * π * cn t] t := by
  refine hasDerivAt_iff_hasFDerivAt.2 (hasFDerivWithinAt_univ.1
    (hasFDerivWithinAt_euclidean.2 fun i => hasFDerivWithinAt_univ.2 ?_))
  fin_cases i
  · refine ((((Skein.Closure.hasDerivAt_cn t).div_const 2).const_mul ε).const_add (p 0)
      |>.hasFDerivAt.congr_fderiv (by ext; simp; ring)).congr_of_eventuallyEq
      (.of_forall fun s => boxCircle_zero p ε s)
  · exact ((hasDerivAt_const t (p 1)).hasFDerivAt.congr_fderiv (by ext; simp)
      ).congr_of_eventuallyEq (.of_forall fun s => boxCircle_one p ε s)
  · refine ((((Skein.Closure.hasDerivAt_sn t).div_const 2).const_mul ε).const_add (p 2)
      |>.hasFDerivAt.congr_fderiv (by ext; simp; ring)).congr_of_eventuallyEq
      (.of_forall fun s => boxCircle_two p ε s)

/-- The circle framed by the line of sight is a loop of the slab. -/
lemma isSlabLoop_boxCircle {p : E} {ε : ℝ} (hε : 0 < ε) (h0 : ε ≤ p 2) (h1 : p 2 + ε ≤ 1) :
    IsSlabLoop (boxCircle p ε) fun _ => ε • sightVector where
  contDiff := contDiff_boxCircle ε contDiff_const contDiff_id
  contDiff_field := contDiff_const
  periodic t := by simp [boxCircle, Skein.Closure.sn_add_one, Skein.Closure.cn_add_one]
  periodic_field _ := rfl
  independent t := by
    rw [(hasDerivAt_boxCircle p ε t).deriv]
    refine LinearIndependent.pair_iff.2 fun a b e => ?_
    have e0 := congrArg (· 0) e
    have e1 := congrArg (· 1) e
    have e2 := congrArg (· 2) e
    simp [sightVector] at e0 e1 e2
    refine ⟨?_, e1.resolve_right hε.ne'⟩
    by_contra ha
    have := Skein.Closure.sn_sq_add_cn_sq t
    simp [ha, hε.ne'] at e0 e2
    simp [e0, e2] at this
  eq_imp s t e := Skein.Closure.exists_eq_add_int
    (by simpa [hε.ne'] using congrArg (· 2) e) (by simpa [hε.ne'] using congrArg (· 0) e)
  mem_slab t := by
    have := abs_le.1 (abs_boxCircle_le p hε.le t).2
    exact ⟨by linarith, by linarith⟩

/-- The framed circle is the model of the trivial knot in the straight box. -/
lemma range_boxCircle (p : E) (ε : ℝ) :
    range (fun t => (boxCircle p ε t, ε • sightVector)) =
      (fun q => (slabBoxPoint p ε q, fderiv ℝ (slabBoxPoint p ε) q Skein.vertical)) ''
        (Skein.unknotModel ∩ Skein.modelBox) := by
  have hd : ∀ q, fderiv ℝ (slabBoxPoint p ε) q Skein.vertical = ε • sightVector := fun q => by
    rw [show slabBoxPoint p ε = fun q => p + ε • slabBoxLinear q from
      funext (slabBoxPoint_eq p ε),
      show fderiv ℝ (fun q => p + ε • slabBoxLinear q) q = ε • slabBoxLinear from
        ((slabBoxLinear.hasFDerivAt.const_smul ε).const_add p).fderiv]
    ext j
    fin_cases j <;> simp [slabBoxLinear, sightVector, Skein.vertical]
  simp only [hd]
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨!₂[cn t / 2, sn t / 2, 0], ⟨⟨?_, by simp⟩, fun i => ?_⟩, rfl⟩
    · simp
      linear_combination (1 / 4 : ℝ) * Skein.Closure.sn_sq_add_cn_sq t
    · have := Real.abs_cos_le_one (2 * π * t)
      have := Real.abs_sin_le_one (2 * π * t)
      fin_cases i <;> simp [sn, cn, abs_div] <;> linarith
  · rintro ⟨q, ⟨⟨h1, h2⟩, -⟩, rfl⟩
    obtain ⟨t, hs, hc⟩ := Skein.Closure.exists_sn_cn (S := 2 * q 1) (C := 2 * q 0)
      (by linear_combination 4 * h1)
    refine ⟨t, Prod.ext ?_ rfl⟩
    ext i
    fin_cases i <;> simp [hs, hc, h2]

open Tangle in
/-- A loop whose front projection is a simple closed curve apart from that of a band adds a free
circle to the code. -/
theorem VirtualTangleDiagram.IsProjectionOf.addLoop {D : VirtualTangleDiagram (n + m)}
    (h : IsStraightBand e γ W) (h' : IsStraightBand e (Canon.addLoop γ C) (Canon.addLoop W V))
    (hD : D.IsProjectionOf h.tangle) (himm : ∀ t, deriv (fun t => (C t 0, C t 2)) t ≠ 0)
    (hinj : ∀ s t, (C s 0, C s 2) = (C t 0, C t 2) → ∃ k : ℤ, t = s + k)
    (hdisj : ∀ c, ∀ s ∈ slabTimes c, ∀ t, (γ c s 0, γ c s 2) ≠ (C t 0, C t 2)) :
    D.addFreeCircle.IsProjectionOf h'.tangle := by
  let j : h.tangle.Component → h'.tangle.Component := Sum.map id Fin.castSucc
  let o : h'.tangle.Component := .inr (Fin.last l)
  have hj : Injective j := injective_id.sumMap (Fin.castSucc_injective l)
  have hne : ∀ d, j d ≠ o := by
    rintro (i | i) hi
    · exact Sum.inl_ne_inr hi
    · exact Fin.castSucc_ne_last i (Sum.inr.inj hi)
  have hall : ∀ c, c = o ∨ ∃ d, j d = c := addLoop_component_cases
  have hcur : ∀ d, h'.tangle.curve (j d) = h.tangle.curve d := by
    rintro (i | i)
    · rfl
    · exact addLoop_castSucc γ C i
  have hcuro : h'.tangle.curve o = C := addLoop_last γ C
  have hsh : ∀ d, h'.tangle.shadow (j d) = h.tangle.shadow d := fun d => by
    funext t; simp [Tangle.shadow, hcur]
  have hsho : h'.tangle.shadow o = fun t => (C t 0, C t 2) := by
    funext t; simp [Tangle.shadow, hcuro]
  have hdom : ∀ d, h'.tangle.domain (j d) = h.tangle.domain d := by rintro (i | i) <;> rfl
  have htimes : ∀ d, h.tangle.domain d ⊆ slabTimes d := by
    rintro (i | i)
    exacts [subset_rfl, subset_univ _]
  -- the new circle meets nothing
  have hno : ∀ d t u, t ∈ slabTimes d → h'.tangle.shadow (j d) t ≠ h'.tangle.shadow o u := by
    intro d t u ht
    rw [hsh, hsho]
    have : h.tangle.curve d = γ d := by cases d <;> rfl
    simpa [Tangle.shadow, this] using hdisj d t ht u
  have hmeet : ∀ d d' t u, h'.tangle.Meets (j d, t) (j d', u) ↔ h.tangle.Meets (d, t) (d', u) :=
    fun d d' t u => by simp [Tangle.Meets, hsh]
  have hdp : ∀ d t, t ∈ slabTimes d →
      (h'.tangle.IsDoublePoint (j d, t) ↔ h.tangle.IsDoublePoint (d, t)) := by
    refine fun d t ht => ⟨?_, fun ⟨q, hq, hne', he⟩ => ⟨(j q.1, q.2), (hdom q.1).symm ▸ hq,
      fun hh => hne' ⟨hj hh.1, hh.2⟩, (hmeet _ _ _ _).2 he⟩⟩
    rintro ⟨⟨c, s⟩, hq, hne', he⟩
    rcases hall c with rfl | ⟨d', rfl⟩
    · exact absurd he.symm (hno d t s ht)
    · exact ⟨(d', s), hdom d' ▸ hq, fun hh => hne' ⟨congrArg j hh.1, hh.2⟩, (hmeet _ _ _ _).1 he⟩
  have hdo : ∀ t, ¬ h'.tangle.IsDoublePoint (o, t) := by
    rintro t ⟨⟨c, s⟩, hq, hne', he⟩
    rcases hall c with rfl | ⟨d', rfl⟩
    · rw [Tangle.Meets, hsho] at he
      obtain ⟨k, hk⟩ := hinj s t he
      exact hne' ⟨rfl, k, hk⟩
    · exact hno d' s t (htimes d' (hdom d' ▸ hq)) he
  have hone : ∀ p q : h'.tangle.Component × ℝ, p.1 = o → p.2 ∈ h'.tangle.domain p.1 →
      q.2 ∈ h'.tangle.domain q.1 → h'.tangle.Meets p q → p = q := by
    rintro ⟨c, s⟩ ⟨c', t⟩ (hc : c = o) hs ht he
    subst hc
    rcases hall c' with rfl | ⟨d, rfl⟩
    · rw [Tangle.Meets, hsho] at he
      obtain ⟨k, hk⟩ := hinj s t he
      have hs' : s ∈ Ico (0 : ℝ) 1 := hs
      have ht' : t ∈ Ico (0 : ℝ) 1 := ht
      have hlt : |(k : ℝ)| < 1 := abs_lt.2
        ⟨by linarith [hs'.2, ht'.1], by linarith [hs'.1, ht'.2]⟩
      have : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
      simp [hk, this]
    · exact absurd he.symm (hno d t s (htimes d (hdom d ▸ ht)))
  obtain ⟨hg, strand, hinj', hrange, hcross, hin, hedge, hfree⟩ := hD
  refine ⟨⟨fun c t ht => ?_, fun p q r hp hq hr hpq hpr => ?_, fun p q hp hq hpq he => ?_⟩,
    fun x => (j (strand x).1, (strand x).2), ?_, ?_, ?_, hin, ?_, ?_⟩
  · rcases hall c with rfl | ⟨d, rfl⟩
    · rw [hsho]; exact himm t
    · rw [hsh]; exact hg.immersed d t (hdom d ▸ ht)
  · by_cases h₁ : p.1 = o
    · exact .inl (hone p q h₁ hp hq hpq)
    by_cases h₂ : q.1 = o
    · exact .inl (hone q p h₂ hq hp hpq.symm).symm
    by_cases h₃ : r.1 = o
    · exact .inr (.inl (hone r p h₃ hr hp hpr.symm).symm)
    obtain ⟨p₁, s⟩ := p; obtain ⟨q₁, t⟩ := q; obtain ⟨r₁, u⟩ := r
    obtain ⟨a₁, rfl⟩ := (hall p₁).resolve_left h₁
    obtain ⟨a₂, rfl⟩ := (hall q₁).resolve_left h₂
    obtain ⟨a₃, rfl⟩ := (hall r₁).resolve_left h₃
    rcases hg.double (a₁, s) (a₂, t) (a₃, u) (hdom a₁ ▸ hp) (hdom a₂ ▸ hq) (hdom a₃ ▸ hr)
      ((hmeet _ _ _ _).1 hpq) ((hmeet _ _ _ _).1 hpr) with e | e | e <;>
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl)]
  · by_cases h₁ : p.1 = o
    · exact absurd (hone p q h₁ hp hq he) hpq
    by_cases h₂ : q.1 = o
    · exact absurd (hone q p h₂ hq hp he.symm).symm hpq
    obtain ⟨p₁, s⟩ := p; obtain ⟨q₁, t⟩ := q
    obtain ⟨a₁, rfl⟩ := (hall p₁).resolve_left h₁
    obtain ⟨a₂, rfl⟩ := (hall q₁).resolve_left h₂
    simp only [hsh]
    exact hg.transverse (a₁, s) (a₂, t) (hdom a₁ ▸ hp) (hdom a₂ ▸ hq)
      (fun e => hpq (by obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e; rfl)) ((hmeet _ _ _ _).1 he)
  · intro x y e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact hinj' (Prod.ext (hj e₁) e₂)
  · rintro ⟨c, t⟩
    rcases hall c with rfl | ⟨d, rfl⟩
    · exact iff_of_false (fun ⟨x, hx⟩ => hne _ (congrArg Prod.fst hx)) fun hh => hdo t hh.2
    · constructor
      · rintro ⟨x, hx⟩
        obtain ⟨h₁, h₂⟩ := (hrange (d, t)).1
          ⟨x, Prod.ext (hj (congrArg Prod.fst hx)) (congrArg Prod.snd hx :)⟩
        exact ⟨(hdom d).symm ▸ h₁, (hdp d t (htimes d h₁)).2 h₂⟩
      · rintro ⟨h₁, h₂⟩
        rw [hdom] at h₁
        obtain ⟨x, hx⟩ := (hrange (d, t)).2 ⟨h₁, (hdp d t (htimes d h₁)).1 h₂⟩
        exact ⟨x, by simp [hx]⟩
  · intro c
    simp only [hsh]
    obtain ⟨h₁, h₂, h₃⟩ := hcross c
    refine ⟨(hmeet _ _ _ _).2 h₁, ?_, h₃⟩
    unfold Tangle.IsOver
    rw [hcur, hcur]
    exact h₂
  · intro pos x hx
    obtain ⟨hc, δ, k, hδ, hδ1, hk, harc, hno'⟩ := hedge x hx
    have hpos : ∀ y, pos y = (j ((Sum.elim (fun y : Fin D.numCrossings × Fin 4 =>
        strand (y.1, decide ((y.2 : ℕ) % 2 = 1))) h.tangle.boundaryParam) y).1,
        ((Sum.elim (fun y : Fin D.numCrossings × Fin 4 =>
        strand (y.1, decide ((y.2 : ℕ) % 2 = 1))) h.tangle.boundaryParam) y).2) := by
      rintro (y | i) <;> rfl
    rw [hpos, hpos]
    refine ⟨congrArg j hc, δ, k, hδ, hδ1, hk, fun i hi => ?_, fun u hu hdu => ?_⟩
    · rcases hy : (Sum.elim (fun y : Fin D.numCrossings × Fin 4 =>
        strand (y.1, decide ((y.2 : ℕ) % 2 = 1))) h.tangle.boundaryParam x).1 with i' | i'
      · exact harc i' hy
      · rw [hy] at hi
        exact absurd hi Sum.inr_ne_inl
    · refine hno' u hu ((hdp _ u ?_).1 hdu)
      rcases hy : (Sum.elim (fun y : Fin D.numCrossings × Fin 4 =>
        strand (y.1, decide ((y.2 : ℕ) % 2 = 1))) h.tangle.boundaryParam x).1 with i' | i'
      · have hk0 := harc i' hy
        have hmem : ∀ z, (Sum.elim (fun y : Fin D.numCrossings × Fin 4 =>
            strand (y.1, decide ((y.2 : ℕ) % 2 = 1))) h.tangle.boundaryParam z).2 ∈
            h.tangle.domain (Sum.elim (fun y : Fin D.numCrossings × Fin 4 =>
            strand (y.1, decide ((y.2 : ℕ) % 2 = 1))) h.tangle.boundaryParam z).1 := by
          rintro (y | i)
          · exact ((hrange _).1 ⟨_, rfl⟩).1
          · show ((_ : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1
            generalize (h.tangle.endpoint.symm ((stripBoundaryEquiv n m).symm i)).2 = b
            fin_cases b <;> simp
        have h₁ := hmem x
        have h₂ := hmem (D.edge x)
        rw [hy] at h₁
        rw [hc, hy] at h₂
        simp only [hk0, Int.cast_zero, add_zero] at hk
        exact ⟨by linarith [h₁.1, hu.1], by linarith [h₂.2, hu.2, hk]⟩
      · exact mem_univ u
  · show D.numFreeCircles + 1 = Nat.card {i : Fin (l + 1) // ∀ x, j (strand x).1 ≠ Sum.inr i}
    rw [hfree, ← Finite.card_option]
    refine Nat.card_congr (Equiv.ofBijective
      (fun q => q.elim ⟨Fin.last l, fun x => hne _⟩
        fun i => ⟨i.1.castSucc, fun x hx => i.2 x (hj hx)⟩) ⟨?_, ?_⟩)
    · rintro (_ | a) (_ | b) e <;> have e' := congrArg Subtype.val e <;>
        simp only [Option.elim] at e'
      · rfl
      · exact absurd e'.symm (Fin.castSucc_ne_last _)
      · exact absurd e' (Fin.castSucc_ne_last _)
      · exact congrArg some (Subtype.ext (Fin.castSucc_injective _ e'))
    · rintro ⟨i, hi⟩
      induction i using Fin.lastCases with
      | last => exact ⟨none, rfl⟩
      | cast i => exact ⟨some ⟨i, fun x hx => hi x (congrArg j hx)⟩, rfl⟩

/-- A loop in the front plane framed by a multiple of the line of sight turns not at all. -/
theorem Tangle.HasTurns.addLoop (h : IsStraightBand e γ W)
    {c : ℝ} (h' : IsStraightBand e (Canon.addLoop γ C) (Canon.addLoop W fun _ => c • sightVector))
    {F : ℤ} (hF : HasTurns (T := h.tangle) γ W F) (hc : c ≠ 0)
    (himm : ∀ t, frontProjection (deriv C t) ≠ 0) :
    HasTurns (T := h'.tangle) (Canon.addLoop γ C) (Canon.addLoop W fun _ => c • sightVector) F := by
  obtain ⟨(f : Fin a ⊕ Fin l → ℤ), hf, hsum⟩ := hF
  have hnew : HasLogShift (fun t => frontNormalCoord (deriv C t) (c • sightVector)) 0 := by
    refine ⟨fun _ => Complex.log (c * Complex.I), continuous_const, fun t => ?_, by simp⟩
    have hp : deriv C t 0 ^ 2 + deriv C t 2 ^ 2 ≠ 0 := fun h0 => himm t (by
      simp [frontProjection_apply]
      constructor <;> nlinarith [sq_nonneg (deriv C t 0), sq_nonneg (deriv C t 2)])
    show Complex.exp (Complex.log _) = frontNormalCoord (deriv C t) (c • sightVector)
    rw [Complex.exp_log (by simp [hc]), frontNormalCoord,
      eq_div_iff (Complex.ofReal_ne_zero.2 hp)]
    apply Complex.ext <;> simp [sightVector, -Complex.ofReal_pow]
  let g : Fin a ⊕ Fin (l + 1) → ℤ :=
    Sum.elim (fun i => f (.inl i)) (Fin.snoc (fun i => f (.inr i)) 0)
  refine ⟨g, ?_, ?_⟩
  · rintro (i | i)
    · exact hf (.inl i)
    · induction i using Fin.lastCases with
      | last =>
        show HasLogShift (fun t =>
          frontNormalCoord (deriv (Canon.addLoop γ C (.inr (Fin.last l))) t)
          (Canon.addLoop W (fun _ => c • sightVector) (.inr (Fin.last l)) t))
          (Fin.snoc (α := fun _ => ℤ) (fun i => f (.inr i)) 0 (Fin.last l))
        rw [addLoop_last, addLoop_last, Fin.snoc_last]
        exact hnew
      | cast i =>
        show HasLogShift (fun t => frontNormalCoord (deriv (Canon.addLoop γ C (.inr i.castSucc)) t)
          (Canon.addLoop W (fun _ => c • sightVector) (.inr i.castSucc) t))
          (Fin.snoc (α := fun _ => ℤ) (fun i => f (.inr i)) 0 i.castSucc)
        rw [addLoop_castSucc, addLoop_castSucc, Fin.snoc_castSucc]
        exact hf (.inr i)
  · rw [← hsum]
    show ∑ d : Fin a ⊕ Fin (l + 1), g d = ∑ d : Fin a ⊕ Fin l, f d
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [g, Fin.sum_univ_castSucc]

end Canon
