import Canon.Other.Proofs.FiniteType.Kontsevich.LinkRenormalized
import Canon.Other.Proofs.Lemmas.FiniteType.ConnectSum.At
import Canon.Other.Proofs.Lemmas.FiniteType.Circle.UnframedSeries
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.RoundCircle

/-!
# Acting by series on components

A series that starts with the empty circle acts on series of diagrams bijectively, so a link has
at most one renormalised integral, and one whenever the integrals of link and hump exist.
-/

noncomputable section

namespace Canon

open FiniteType Kontsevich

namespace FiniteType

variable {R : Type*} [CommRing R] {X : Skeleton}

namespace UnframedCircleSeries

theorem component_mul' (x y : UnframedCircleSeries R) (m : ℕ) :
    component R m (x * y) = ∑ p ∈ (Finset.antidiagonal m).attach,
      ChordSpace.connectSumAt (.inl 0) (Finset.mem_antidiagonal.1 p.2) (component R p.1.1 x)
        (component R p.1.2 y) := by
  refine DirectSum.of_injective m ?_
  show DirectSum.lof R ℕ _ m _ = DirectSum.lof R ℕ _ m _
  rw [lof_component, GradedCompletion.component_mul, map_sum, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨⟨i, j⟩, hp⟩ := p
  obtain rfl : i + j = m := Finset.mem_antidiagonal.1 hp
  rw [← lof_component, ← lof_component, ChordSpace.connectSumAt_circle]
  exact DirectSum.of_mul_of _ _

/-- On one circle the action of a series is multiplication. -/
theorem connectSumAt_circle (z : UnframedCircleSeries R)
    (Y : ∀ m, ChordSpace R Skeleton.circle m) (m : ℕ) :
    connectSumAt (.inl 0) z Y m = component R m (mk Y * z) := by
  simp [connectSumAt, component_mul']

/-- The top term of the action of a series that starts with the empty circle. -/
theorem connectSumAt_eq_add (c : X.Component) {z : UnframedCircleSeries R}
    (hz : component R 0 z = ChordSpace.circleOne) (Y : ∀ m, ChordSpace R X m) (m : ℕ) :
    connectSumAt c z Y m = Y m +
      ∑ p ∈ (Finset.antidiagonal m).attach.filter fun p => p.1.1 < m,
        ChordSpace.connectSumAt c (Finset.mem_antidiagonal.1 p.2) (Y p.1.1)
          (component R p.1.2 z) := by
  rw [connectSumAt, ← Finset.sum_filter_add_sum_filter_not _ (fun p => p.1.1 < m), add_comm]
  refine congrArg (· + _) ((Finset.sum_eq_single ⟨(m, 0), by simp⟩ ?_ ?_).trans ?_)
  · rintro ⟨⟨i, j⟩, hp⟩ hf hne
    have := Finset.mem_antidiagonal.1 hp
    simp only [Finset.mem_filter, Finset.mem_attach, true_and, not_lt] at hf
    exact absurd (Subtype.ext (Prod.ext (by simp; omega) (by simp; omega))) hne
  · simp
  · rw [hz, ChordSpace.connectSumAt_circleOne]

/-- A series that starts with the empty circle acts injectively. -/
theorem connectSumAt_injective (c : X.Component) {z : UnframedCircleSeries R}
    (hz : component R 0 z = ChordSpace.circleOne) :
    Function.Injective (connectSumAt c z : (∀ m, ChordSpace R X m) → _) := by
  intro Y Y' h
  funext m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hm := congrFun h m
    rw [connectSumAt_eq_add c hz, connectSumAt_eq_add c hz] at hm
    rwa [Finset.sum_congr rfl fun p hp => by rw [ih p.1.1 (Finset.mem_filter.1 hp).2],
      add_left_inj] at hm

/-- The solution of `Y' #_c z = Y`, degree by degree. -/
def solveAt (c : X.Component) (z : UnframedCircleSeries R) (Y : ∀ m, ChordSpace R X m) :
    ∀ m, ChordSpace R X m
  | m => Y m - ∑ p ∈ (Finset.antidiagonal m).attach,
      if _h : p.1.1 < m then
        ChordSpace.connectSumAt c (Finset.mem_antidiagonal.1 p.2) (solveAt c z Y p.1.1)
          (component R p.1.2 z)
      else 0

/-- A series that starts with the empty circle acts surjectively. -/
theorem connectSumAt_solveAt (c : X.Component) {z : UnframedCircleSeries R}
    (hz : component R 0 z = ChordSpace.circleOne) (Y : ∀ m, ChordSpace R X m) :
    connectSumAt c z (solveAt c z Y) = Y := by
  funext m
  conv_lhs => rw [connectSumAt_eq_add c hz, solveAt]
  rw [Finset.sum_filter]
  exact sub_add_cancel _ _

theorem component_zero_pow {z : UnframedCircleSeries R}
    (hz : component R 0 z = ChordSpace.circleOne) (k : ℕ) :
    component R 0 (z ^ k) = ChordSpace.circleOne := by
  induction k with
  | zero =>
    rw [pow_zero, component, LinearMap.comp_apply, GradedCompletion.component_one, if_pos rfl]
    exact DirectSum.component.lof_self R (M := ChordSpace R Skeleton.circle) 0 _
  | succ k ih =>
    rw [pow_succ, component_mul', Finset.sum_eq_single ⟨(0, 0), by simp⟩]
    · rw [ih, hz, ChordSpace.connectSumAt_circleOne]
    · rintro ⟨⟨i, j⟩, hp⟩ - hne
      have := Finset.mem_antidiagonal.1 hp
      exact absurd (Subtype.ext (Prod.ext (by simp; omega) (by simp; omega))) hne
    · exact fun h => absurd (Finset.mem_attach _ _) h

/-- The actions at two different components commute. -/
theorem connectSumAt_comm {c d : X.Component} (hcd : c ≠ d) (z z' : UnframedCircleSeries R)
    (Y : ∀ m, ChordSpace R X m) :
    connectSumAt d z' (connectSumAt c z Y) = connectSumAt c z (connectSumAt d z' Y) := by
  funext m
  simp only [connectSumAt, map_sum, LinearMap.sum_apply]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun x => ⟨⟨(x.2.1.1 + x.1.1.2, x.2.1.2), by
        have := Finset.mem_antidiagonal.1 x.1.2
        have := Finset.mem_antidiagonal.1 x.2.2
        simp only [Finset.mem_antidiagonal]; omega⟩,
      ⟨(x.2.1.1, x.1.1.2), by simp⟩⟩)
    (fun x => ⟨⟨(x.2.1.1 + x.1.1.2, x.2.1.2), by
        have := Finset.mem_antidiagonal.1 x.1.2
        have := Finset.mem_antidiagonal.1 x.2.2
        simp only [Finset.mem_antidiagonal]; omega⟩,
      ⟨(x.2.1.1, x.1.1.2), by simp⟩⟩)
    (by simp) (by simp) ?_ ?_ fun x _ => ?_
  · rintro ⟨⟨⟨a, k⟩, h⟩, ⟨⟨i, j⟩, h'⟩⟩ -
    obtain rfl : i + j = a := Finset.mem_antidiagonal.1 h'
    rfl
  · rintro ⟨⟨⟨a, k⟩, h⟩, ⟨⟨i, j⟩, h'⟩⟩ -
    obtain rfl : i + j = a := Finset.mem_antidiagonal.1 h'
    rfl
  · exact ChordSpace.connectSumAt_comm hcd _ _ _ _ _ _ _

end UnframedCircleSeries

end FiniteType

namespace Link

open UnframedCircleSeries (component)

variable (L : Link) {h : UnframedCircleSeries ℂ}

theorem humpCorrection_bijective (hh : component ℂ 0 h = ChordSpace.circleOne) :
    Function.Bijective (L.humpCorrection h) := by
  suffices ∀ l : List (Fin L.numComponents), Function.Bijective fun Y => l.foldr (fun i =>
      UnframedCircleSeries.connectSumAt (X := Skeleton.circles L.numComponents) (.inl i)
        (h ^ (L.numCriticalPoints i / 2 - 1))) Y from this _
  intro l
  induction l with
  | nil => exact Function.bijective_id
  | cons i l ih =>
    have hz := UnframedCircleSeries.component_zero_pow hh (L.numCriticalPoints i / 2 - 1)
    have hb : Function.Bijective (UnframedCircleSeries.connectSumAt
        (X := Skeleton.circles L.numComponents) (.inl i)
        (h ^ (L.numCriticalPoints i / 2 - 1))) :=
      ⟨UnframedCircleSeries.connectSumAt_injective _ hz,
        fun Y => ⟨_, UnframedCircleSeries.connectSumAt_solveAt _ hz Y⟩⟩
    exact hb.comp ih

/-- The correction does not depend on the order in which the components are taken. -/
theorem humpCorrection_eq_foldr {l : List (Fin L.numComponents)}
    (hl : List.Perm l (List.finRange L.numComponents))
    (Y : ∀ m, ChordSpace ℂ (Skeleton.circles L.numComponents) m) :
    L.humpCorrection h Y = l.foldr (fun i =>
      UnframedCircleSeries.connectSumAt (.inl i) (h ^ (L.numCriticalPoints i / 2 - 1))) Y := by
  refine (hl.foldr_eq' (fun i _ j _ Z => ?_) Y).symm
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · exact (UnframedCircleSeries.connectSumAt_comm (by simpa using hij) _ _ Z)

theorem mk_zero_of_isKontsevichIntegral {K : Knot} {Z : ∀ m, ChordSpace ℂ Skeleton.circle m}
    (hZ : K.IsKontsevichIntegral Z) : component ℂ 0 (UnframedCircleSeries.mk Z) =
        ChordSpace.circleOne := by
  rw [UnframedCircleSeries.component_mk, isKontsevichIntegral_apply_zero hZ, ofDiagram_noChords]

/-- A link has at most one preliminary integral. -/
theorem isKontsevichIntegral_unique
    {Z Z' : ∀ m, ChordSpace ℂ (Skeleton.circles L.numComponents) m}
    (h₁ : L.IsKontsevichIntegral Z) (h₂ : L.IsKontsevichIntegral Z') : Z = Z' := by
  funext m
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  rw [map_sub, (h₁.2 m φ).2, (h₂.2 m φ).2, sub_self]

/-- A link has at most one renormalised integral. -/
theorem isRenormalizedKontsevichIntegral_unique
    {Zt Zt' : ∀ m, ChordSpace ℂ (Skeleton.circles L.numComponents) m}
    (h₁ : L.IsRenormalizedKontsevichIntegral Zt) (h₂ : L.IsRenormalizedKontsevichIntegral Zt') :
    Zt = Zt' := by
  obtain ⟨Z, H, hZ, hH, e⟩ := h₁
  obtain ⟨Z', H', hZ', hH', e'⟩ := h₂
  obtain rfl := L.isKontsevichIntegral_unique hZ hZ'
  obtain rfl := Kontsevich.isKontsevichIntegral_unique hH hH'
  exact (L.humpCorrection_bijective (mk_zero_of_isKontsevichIntegral hH)).1 (e.trans e'.symm)

end Link

end Canon
