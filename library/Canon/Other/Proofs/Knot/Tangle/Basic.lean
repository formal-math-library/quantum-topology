import Canon.Other.Proofs.Knot.Link.Basic
import Canon.Other.Proofs.Knot.Tangle.IntervalReparam
import Mathlib.Data.Set.Function

/-!
# Smooth tangles in the slab

A tangle from `n` bottom points to `m` top points is a smooth proper embedding of finitely many
arcs and circles in `ℝ² × [0, 1]`. The ends are the points `(i, 0, 0)`, `1 ≤ i ≤ n`, and
`(j, 0, 1)`, `1 ≤ j ≤ m`, and near them the arcs are vertical. Isotopies are ambient and fix
everything outside the open slab.
-/

noncomputable section

open scoped ContDiff

namespace Canon

/-- The standard boundary points of a tangle: `(i + 1, 0, 0)` at the bottom and `(j + 1, 0, 1)`
at the top, for `i` and `j` counted from zero. -/
def tangleBoundaryPoint {n m : ℕ} : Fin n ⊕ Fin m → EuclideanSpace ℝ (Fin 3) :=
  Sum.elim (fun i => !₂[(i : ℝ) + 1, 0, 0]) (fun j => !₂[(j : ℝ) + 1, 0, 1])

/-- A parametrised smooth tangle with `n` bottom and `m` top end points: finitely many arcs,
parametrised by `[0, 1]`, and circles, parametrised with period one, embedded in the slab
`ℝ² × [0, 1]`. The inner points lie in the open slab, the ends of the arcs are exactly the
standard boundary points and the arcs are vertical near them. The parametrisations give every
component a direction.

-/
structure Tangle (n m : ℕ) where
  /-- The number of arcs. -/
  numArcs : ℕ
  /-- The number of circles. -/
  numCircles : ℕ
  /-- The arcs. -/
  arc : Fin numArcs → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The circles. -/
  circle : Fin numCircles → ℝ → EuclideanSpace ℝ (Fin 3)
  contDiff_arc : ∀ i, ContDiff ℝ ∞ (arc i)
  contDiff_circle : ∀ i, ContDiff ℝ ∞ (circle i)
  periodic_circle : ∀ i, Function.Periodic (circle i) 1
  deriv_arc_ne_zero : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv (arc i) t ≠ 0
  deriv_circle_ne_zero : ∀ i t, deriv (circle i) t ≠ 0
  injOn : Set.InjOn
    (fun p : (Fin numArcs ⊕ Fin numCircles) × ℝ => Sum.elim arc circle p.1 p.2)
    {p | p.2 ∈ Sum.elim (fun _ => Set.Icc (0 : ℝ) 1) (fun _ => Set.Ico (0 : ℝ) 1) p.1}
  arc_mem_slab : ∀ i, ∀ t ∈ Set.Ioo (0 : ℝ) 1, arc i t 2 ∈ Set.Ioo (0 : ℝ) 1
  circle_mem_slab : ∀ i t, circle i t 2 ∈ Set.Ioo (0 : ℝ) 1
  /-- The boundary point at each end of each arc; `0` is the initial end. -/
  endpoint : Fin numArcs × Fin 2 ≃ Fin n ⊕ Fin m
  arc_endpoint : ∀ i (b : Fin 2), arc i ((b : ℕ) : ℝ) = tangleBoundaryPoint (endpoint (i, b))
  vertical_near_endpoint : ∀ i (b : Fin 2), ∃ ε > (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) 1,
    |t - ((b : ℕ) : ℝ)| < ε →
      arc i t 0 = arc i ((b : ℕ) : ℝ) 0 ∧ arc i t 1 = arc i ((b : ℕ) : ℝ) 1

namespace IntervalReparam

lemma strictMono (h : IntervalReparam) : StrictMono h.toFun := strictMono_of_deriv_pos h.deriv_pos

lemma differentiable (h : IntervalReparam) : Differentiable ℝ h.toFun :=
  h.smooth.differentiable (by simp)

lemma mem_Icc (h : IntervalReparam) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    h.toFun t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [← h.map_zero, ← h.map_one]
  exact ⟨h.strictMono.monotone ht.1, h.strictMono.monotone ht.2⟩

/-- The composite of two reparametrisations. -/
def trans (g h : IntervalReparam) : IntervalReparam where
  toFun := h.toFun ∘ g.toFun
  smooth := h.smooth.comp g.smooth
  deriv_pos t := by
    rw [deriv_comp t (h.differentiable _) (g.differentiable _)]
    exact mul_pos (h.deriv_pos _) (g.deriv_pos _)
  map_zero := by simp [g.map_zero, h.map_zero]
  map_one := by simp [g.map_one, h.map_one]
  surjective := h.surjective.comp g.surjective

/-- The map as an order isomorphism of the line. -/
def toOrderIso (h : IntervalReparam) : ℝ ≃o ℝ :=
  h.strictMono.orderIsoOfSurjective h.toFun h.surjective

lemma toFun_symm (h : IntervalReparam) (y : ℝ) : h.toFun (h.toOrderIso.symm y) = y :=
  h.toOrderIso.apply_symm_apply y

lemma contDiff_symm (h : IntervalReparam) : ContDiff ℝ ∞ h.toOrderIso.symm :=
  h.toOrderIso.toHomeomorph.contDiff_symm_deriv (f' := deriv h.toFun)
    (fun t => (h.deriv_pos t).ne') (fun t => (h.differentiable t).hasDerivAt) h.smooth

/-- The inverse reparametrisation. -/
def symm (h : IntervalReparam) : IntervalReparam where
  toFun := h.toOrderIso.symm
  smooth := h.contDiff_symm
  deriv_pos t := by
    have hd : Differentiable ℝ h.toOrderIso.symm := h.contDiff_symm.differentiable (by simp)
    have hcomp : deriv (h.toFun ∘ h.toOrderIso.symm) t = 1 := by
      rw [show h.toFun ∘ h.toOrderIso.symm = id from funext h.toFun_symm]
      simp
    rw [deriv_comp t (h.differentiable _) (hd t)] at hcomp
    have hp := h.deriv_pos (h.toOrderIso.symm t)
    by_contra hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hp.le (not_lt.mp hn)]
  map_zero := h.strictMono.injective (by rw [h.toFun_symm, h.map_zero])
  map_one := h.strictMono.injective (by rw [h.toFun_symm, h.map_one])
  surjective := h.toOrderIso.symm.surjective

end IntervalReparam

namespace Tangle

variable {n m : ℕ}

/-- The components of a tangle: its arcs, then its circles. -/
abbrev Component (T : Tangle n m) : Type := Fin T.numArcs ⊕ Fin T.numCircles

/-- A component as a parametrised curve. -/
def curve (T : Tangle n m) : T.Component → ℝ → EuclideanSpace ℝ (Fin 3) :=
  Sum.elim T.arc T.circle

/-- The parameters of a component: `[0, 1]` for an arc and `[0, 1)` for a circle. -/
def domain (T : Tangle n m) : T.Component → Set ℝ :=
  Sum.elim (fun _ => Set.Icc (0 : ℝ) 1) (fun _ => Set.Ico (0 : ℝ) 1)

/-- The subset of space covered by a tangle.
-/
def image (T : Tangle n m) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ c, T.curve c '' T.domain c

/-- The sign that an oriented tangle puts on each of its boundary points: `true` stands for `+1`,
where the arc runs upwards near the point, and `false` for `-1`, where it runs downwards.
-/
def boundarySign (T : Tangle n m) (p : Fin n ⊕ Fin m) : Bool :=
  Sum.elim (fun _ => decide ((T.endpoint.symm p).2 = 0))
    (fun _ => decide ((T.endpoint.symm p).2 = 1)) p

/-- Isotopy of oriented tangles: an ambient isotopy that fixes every point outside the open slab
carries one tangle onto the other, respecting the direction of every component.

-/
def IsIsotopic (T T' : Tangle n m) : Prop :=
  ∃ (e : Fin T.numArcs ≃ Fin T'.numArcs) (f : Fin T.numCircles ≃ Fin T'.numCircles)
    (ψ : AmbientIsotopy) (g : Fin T.numArcs → IntervalReparam)
    (h : Fin T.numCircles → CircleReparam),
    (∀ t x, x 2 ∉ Set.Ioo (0 : ℝ) 1 → ψ.toFun t x = x) ∧
    (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ.toFun 1 (T.arc i t) = T'.arc (e i) ((g i).toFun t)) ∧
    ∀ i t, ψ.toFun 1 (T.circle i t) = T'.circle (f i) ((h i).toFun t)

lemma isIsotopic_refl (T : Tangle n m) : T.IsIsotopic T :=
  ⟨Equiv.refl _, Equiv.refl _, .refl, fun _ => .id, fun _ => .id, fun _ _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ => rfl⟩

lemma IsIsotopic.symm {T T' : Tangle n m} (hT : T.IsIsotopic T') : T'.IsIsotopic T := by
  obtain ⟨e, f, ψ, g, h, hfix, ha, hc⟩ := hT
  refine ⟨e.symm, f.symm, ψ.symm, fun j => (g (e.symm j)).symm, fun j => (h (f.symm j)).symm,
    fun t x hx => ?_, fun j t ht => ?_, fun j t => ?_⟩
  · calc ψ.invFun t x = ψ.invFun t (ψ.toFun t x) := by rw [hfix t x hx]
      _ = x := ψ.left_inv t x
  · have hm := ((g (e.symm j)).symm).mem_Icc ht
    have := ha (e.symm j) _ hm
    rw [Equiv.apply_symm_apply] at this
    change ψ.invFun 1 _ = T.arc _ _
    rw [← (g (e.symm j)).toFun_symm t]
    change ψ.invFun 1 (T'.arc j ((g (e.symm j)).toFun ((g (e.symm j)).symm.toFun t))) = _
    rw [← this, ψ.left_inv]
    simp [IntervalReparam.symm, IntervalReparam.toFun_symm]
  · have := hc (f.symm j) (((h (f.symm j)).symm).toFun t)
    rw [Equiv.apply_symm_apply, show (h (f.symm j)).toFun ((h (f.symm j)).symm.toFun t) = t from
      (h (f.symm j)).toFun_symm t] at this
    change ψ.invFun 1 _ = _
    rw [← this, ψ.left_inv]

lemma IsIsotopic.trans {T T' T'' : Tangle n m} (h₁ : T.IsIsotopic T') (h₂ : T'.IsIsotopic T'') :
    T.IsIsotopic T'' := by
  obtain ⟨e, f, φ, g, h, hfix, ha, hc⟩ := h₁
  obtain ⟨e', f', ψ, g', h', hfix', ha', hc'⟩ := h₂
  refine ⟨e.trans e', f.trans f', φ.trans ψ, fun i => (g i).trans (g' (e i)),
    fun i => (h i).trans (h' (f i)), fun t x hx => ?_, fun i t ht => ?_, fun i t => ?_⟩
  · change ψ.toFun t (φ.toFun t x) = x
    rw [hfix t x hx, hfix' t x hx]
  · change ψ.toFun 1 (φ.toFun 1 (T.arc i t)) = _
    rw [ha i t ht, ha' (e i) _ ((g i).mem_Icc ht)]
    rfl
  · change ψ.toFun 1 (φ.toFun 1 (T.circle i t)) = _
    rw [hc, hc']
    rfl

/-- Isotopy as a setoid on the tangles with given ends. -/
def isotopySetoid (n m : ℕ) : Setoid (Tangle n m) :=
  ⟨IsIsotopic, isIsotopic_refl, IsIsotopic.symm, IsIsotopic.trans⟩

private lemma injOn_reverse (T : Tangle n m) (r : Fin T.numArcs → Bool)
    (s : Fin T.numCircles → Bool) : Set.InjOn
    (fun p : (Fin T.numArcs ⊕ Fin T.numCircles) × ℝ => Sum.elim
      (fun i t => if r i then T.arc i (1 - t) else T.arc i t)
      (fun i t => if s i then T.circle i (-t) else T.circle i t) p.1 p.2)
    {p | p.2 ∈ Sum.elim (fun _ => Set.Icc (0 : ℝ) 1) (fun _ => Set.Ico (0 : ℝ) 1) p.1} := by
  rintro ⟨a, u⟩ hu ⟨b, v⟩ hv huv
  let τ : (Fin T.numArcs ⊕ Fin T.numCircles) × ℝ → (Fin T.numArcs ⊕ Fin T.numCircles) × ℝ :=
    fun p => (p.1, Sum.elim (fun i => if r i then 1 - p.2 else p.2)
      (fun i => if s i then Int.fract (-p.2) else p.2) p.1)
  have hτ : ∀ p : (Fin T.numArcs ⊕ Fin T.numCircles) × ℝ,
      p.2 ∈ Sum.elim (fun _ => Set.Icc (0 : ℝ) 1) (fun _ => Set.Ico (0 : ℝ) 1) p.1 →
      (τ p).2 ∈ Sum.elim (fun _ => Set.Icc (0 : ℝ) 1) (fun _ => Set.Ico (0 : ℝ) 1) p.1 ∧
      Sum.elim T.arc T.circle p.1 (τ p).2 = Sum.elim (fun i t => if r i then T.arc i (1 - t)
        else T.arc i t) (fun i t => if s i then T.circle i (-t) else T.circle i t) p.1 p.2 := by
    rintro ⟨i | i, t⟩ ht
    · cases hr : r i <;> simp [τ, hr] at ht ⊢ <;> constructor <;> linarith [ht.1, ht.2]
    · cases hs : s i <;> simp [τ, hs] at ht ⊢
      · exact ht
      · exact ⟨Int.fract_lt_one _, by
          rw [Int.fract, ← mul_one ((⌊-t⌋ : ℤ) : ℝ)]; exact (T.periodic_circle i).sub_int_mul_eq _⟩
  have h := T.injOn (x₁ := τ (a, u)) (x₂ := τ (b, v)) (hτ (a, u) hu).1 (hτ (b, v) hv).1
    (show Sum.elim T.arc T.circle a (τ (a, u)).2 = Sum.elim T.arc T.circle b (τ (b, v)).2 from
      (hτ (a, u) hu).2.trans (huv.trans (hτ (b, v) hv).2.symm))
  obtain ⟨rfl, h2⟩ := Prod.ext_iff.mp h
  refine Prod.ext rfl ?_
  rcases a with i | i
  · cases hr : r i <;> simp [τ, hr] at h2 <;> exact h2
  · cases hs : s i <;> simp [τ, hs] at h2
    · exact h2
    · simp only [Int.fract] at h2
      simp at hu hv
      have h1 : -(1 : ℝ) < ((⌊-v⌋ - ⌊-u⌋ : ℤ) : ℝ) ∧ ((⌊-v⌋ - ⌊-u⌋ : ℤ) : ℝ) < 1 := by
        push_cast
        constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
      have h3 : ⌊-v⌋ - ⌊-u⌋ = 0 := by
        have a1 : -1 < ⌊-v⌋ - ⌊-u⌋ := by exact_mod_cast h1.1
        have a2 : ⌊-v⌋ - ⌊-u⌋ < 1 := by exact_mod_cast h1.2
        omega
      have h4 : ((⌊-v⌋ - ⌊-u⌋ : ℤ) : ℝ) = 0 := by rw [h3]; simp
      push_cast at h4
      linarith

/-- The tangle with the arcs singled out by `r` and the circles singled out by `s` run backwards.
-/
def reverseComponents (T : Tangle n m) (r : Fin T.numArcs → Bool) (s : Fin T.numCircles → Bool) :
    Tangle n m where
  numArcs := T.numArcs
  numCircles := T.numCircles
  arc i t := if r i then T.arc i (1 - t) else T.arc i t
  circle i t := if s i then T.circle i (-t) else T.circle i t
  contDiff_arc i := by
    cases r i
    · simpa using T.contDiff_arc i
    · simpa [Function.comp_def] using (T.contDiff_arc i).comp (contDiff_const.sub contDiff_id)
  contDiff_circle i := by
    cases s i
    · simpa using T.contDiff_circle i
    · simpa [Function.comp_def] using (T.contDiff_circle i).comp contDiff_neg
  periodic_circle i t := by
    cases s i
    · simpa using T.periodic_circle i t
    · simp only [if_true]
      rw [neg_add, ← sub_eq_add_neg]; exact (T.periodic_circle i).sub_eq (-t)
  deriv_arc_ne_zero i t ht := by
    cases r i
    · simpa using T.deriv_arc_ne_zero i t ht
    · simp only [if_true]
      rw [deriv_comp_const_sub]
      simpa using T.deriv_arc_ne_zero i (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  deriv_circle_ne_zero i t := by
    cases s i
    · simpa using T.deriv_circle_ne_zero i t
    · simp only [if_true]
      rw [deriv_comp_neg]
      simpa using T.deriv_circle_ne_zero i (-t)
  injOn := injOn_reverse T r s
  arc_mem_slab i t ht := by
    cases r i
    · simpa using T.arc_mem_slab i t ht
    · simpa using T.arc_mem_slab i (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  circle_mem_slab i t := by
    cases s i
    · simpa using T.circle_mem_slab i t
    · simpa using T.circle_mem_slab i (-t)
  endpoint := (Equiv.prodShear (Equiv.refl _) fun i =>
    if r i then Equiv.swap 0 1 else Equiv.refl _).trans T.endpoint
  arc_endpoint i b := by
    fin_cases b <;> cases hr : r i <;> simp [hr]
    · simpa using T.arc_endpoint i 0
    · simpa using T.arc_endpoint i 1
    · simpa using T.arc_endpoint i 1
    · simpa using T.arc_endpoint i 0
  vertical_near_endpoint i b := by
    cases r i
    · simpa using T.vertical_near_endpoint i b
    · obtain ⟨ε, hε, H⟩ := T.vertical_near_endpoint i (1 - b)
      have hb : (((1 - b : Fin 2) : ℕ) : ℝ) = 1 - ((b : ℕ) : ℝ) := by fin_cases b <;> simp
      refine ⟨ε, hε, fun t ht hd => ?_⟩
      have := H (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        (by rw [hb, show 1 - t - (1 - ((b : ℕ) : ℝ)) = -(t - ((b : ℕ) : ℝ)) by ring, abs_neg]
            exact hd)
      rw [hb] at this
      simpa using this

/-- Isotopy of unoriented tangles: the tangles become isotopic as oriented tangles once some
components are reversed.
-/
def IsIsotopicUnoriented (T T' : Tangle n m) : Prop :=
  ∃ r s, (T.reverseComponents r s).IsIsotopic T'

private lemma injOn_ofLink (L : Link) : Set.InjOn
    (fun p : (Fin 0 ⊕ Fin L.numComponents) × ℝ => Sum.elim (fun i => i.elim0) L.curve p.1 p.2)
    {p | p.2 ∈ Sum.elim (fun _ => Set.Icc (0 : ℝ) 1) (fun _ => Set.Ico (0 : ℝ) 1) p.1} := by
  rintro ⟨a | a, u⟩ hu ⟨b | b, v⟩ hv huv
  · exact a.elim0
  · exact a.elim0
  · exact b.elim0
  · obtain ⟨rfl, k, hk⟩ := L.eq_imp a b u v huv
    simp at hu hv
    have h1 : -(1 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 1 := by constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
    have : k = 0 := by
      have a1 : -1 < k := by exact_mod_cast h1.1
      have a2 : k < 1 := by exact_mod_cast h1.2
      omega
    simp [hk, this]

/-- The tangle without end points formed by a link that lies in the open slab.
-/
def ofLink (L : Link) (hL : ∀ i t, L.curve i t 2 ∈ Set.Ioo (0 : ℝ) 1) : Tangle 0 0 where
  numArcs := 0
  numCircles := L.numComponents
  arc i := i.elim0
  circle := L.curve
  contDiff_arc i := i.elim0
  contDiff_circle := L.smooth
  periodic_circle := L.periodic
  deriv_arc_ne_zero i := i.elim0
  deriv_circle_ne_zero := L.deriv_ne_zero
  injOn := injOn_ofLink L
  arc_mem_slab i := i.elim0
  circle_mem_slab := hL
  endpoint := ⟨fun p => p.1.elim0, fun p => p.elim (fun i => i.elim0) (fun i => i.elim0),
    fun p => p.1.elim0, fun p => p.elim (fun i => i.elim0) (fun i => i.elim0)⟩
  arc_endpoint i := i.elim0
  vertical_near_endpoint i := i.elim0

private lemma injOn_vertical (n : ℕ) : Set.InjOn
    (fun p : (Fin n ⊕ Fin 0) × ℝ => Sum.elim
      (fun (i : Fin n) t => (!₂[(i : ℝ) + 1, 0, t] : EuclideanSpace ℝ (Fin 3)))
      (fun i => i.elim0) p.1 p.2)
    {p | p.2 ∈ Sum.elim (fun _ => Set.Icc (0 : ℝ) 1) (fun _ => Set.Ico (0 : ℝ) 1) p.1} := by
  rintro ⟨a | a, u⟩ - ⟨b | b, v⟩ - huv
  · have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) huv
    have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) huv
    simp [Fin.val_inj] at h0 h2
    simp [h0, h2]
  · exact b.elim0
  · exact a.elim0
  · exact a.elim0

/-- The identity tangle on `n` points: `n` vertical segments running upwards.

-/
def vertical (n : ℕ) : Tangle n n where
  numArcs := n
  numCircles := 0
  arc i t := !₂[(i : ℝ) + 1, 0, t]
  circle i := i.elim0
  contDiff_arc i := by
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j <;> simp <;> fun_prop
  contDiff_circle i := i.elim0
  periodic_circle i := i.elim0
  deriv_arc_ne_zero i t _ h0 := by
    have hs : DifferentiableAt ℝ
        (fun u : ℝ => (!₂[(i : ℝ) + 1, 0, u] : EuclideanSpace ℝ (Fin 3))) t :=
      (show ContDiff ℝ 1 (fun u : ℝ => (!₂[(i : ℝ) + 1, 0, u] : EuclideanSpace ℝ (Fin 3))) from
        contDiff_euclidean.2 fun j => by fin_cases j <;> simp <;> fun_prop).differentiable
          one_ne_zero t
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
      hs.hasDerivAt).deriv
    simp [h0, Function.comp_def] at h1
  deriv_circle_ne_zero i := i.elim0
  injOn := injOn_vertical n
  arc_mem_slab i t ht := by simpa using ht
  circle_mem_slab i := i.elim0
  endpoint :=
    { toFun := fun p => if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
      invFun := Sum.elim (fun i => (i, 0)) (fun i => (i, 1))
      left_inv := fun p => by
        obtain ⟨i, b⟩ := p
        fin_cases b <;> simp
      right_inv := fun p => by cases p <;> simp }
  arc_endpoint i b := by fin_cases b <;> simp [tangleBoundaryPoint]
  vertical_near_endpoint i b := ⟨1, one_pos, fun t _ _ => by simp⟩

end Tangle

/-- The isotopy classes of oriented tangles from `n` to `m` points, each component carrying its
orientation: the morphisms between sequences of signs of these lengths in the category `OTAN` of
oriented tangles.


-/
def OrientedTangleClass (n m : ℕ) : Type := Quotient (Tangle.isotopySetoid n m)

end Canon
