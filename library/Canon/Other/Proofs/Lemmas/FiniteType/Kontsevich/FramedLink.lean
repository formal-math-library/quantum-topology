import Canon.Other.Proofs.FiniteType.Kontsevich.FramedLink
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Convergence
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.HumpConvergence
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.HumpMorse
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.LinkRenormalized

/-!
# Acting by series of framed diagrams

The action of a series of framed diagrams on one circle is multiplication, it commutes with
forgetting the framing, and the framing factor forgets to one. So the framed and the modified
integral of a Morse framed link exist and are unique, and forget to the normalised one.
-/

noncomputable section

namespace Canon

open FiniteType Kontsevich

namespace FiniteType

variable {R : Type*} [CommRing R] {X : Skeleton}

namespace CircleChordSeries

/-- A component of a product is the sum of connected sums. -/
theorem component_mul' (x y : CircleChordSeries R) (m : ℕ) :
    component R m (x * y) = ∑ p ∈ (Finset.antidiagonal m).attach,
      FramedChordSpace.connectSumAt (.inl 0) (Finset.mem_antidiagonal.1 p.2) (component R p.1.1 x)
        (component R p.1.2 y) := by
  refine DirectSum.of_injective m ?_
  show DirectSum.lof R ℕ _ m _ = DirectSum.lof R ℕ _ m _
  rw [lof_component, GradedCompletion.component_mul, map_sum, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨⟨i, j⟩, hp⟩ := p
  obtain rfl : i + j = m := Finset.mem_antidiagonal.1 hp
  rw [← lof_component, ← lof_component, FramedChordSpace.connectSumAt_circle]
  exact DirectSum.of_mul_of _ _

/-- On one circle the action of a series is multiplication. -/
theorem connectSumAt_circle (z : CircleChordSeries R)
    (Y : ∀ m, FramedChordSpace R Skeleton.circle m) (m : ℕ) :
    connectSumAt (.inl 0) z Y m = component R m (mk Y * z) := by
  simp [connectSumAt, component_mul']

/-- The series of unframed diagrams under a series of framed ones. -/
def forget (z : CircleChordSeries R) : UnframedCircleSeries R :=
  UnframedCircleSeries.mk fun m => ChordSpace.ofFramed R (component R m z)

/-- The action commutes with forgetting the framing. -/
theorem ofFramed_connectSumAt (c : X.Component) (z : CircleChordSeries R)
    (Y : ∀ m, FramedChordSpace R X m) (m : ℕ) :
    ChordSpace.ofFramed R (connectSumAt c z Y m) =
      UnframedCircleSeries.connectSumAt c z.forget (fun k => ChordSpace.ofFramed R (Y k)) m := by
  simp [connectSumAt, UnframedCircleSeries.connectSumAt, forget, map_sum,
    ChordSpace.connectSumAt_ofFramed]

/-- Forgetting the framing after deframing gives the series back. -/
theorem forget_deframe (z : UnframedCircleSeries R) : z.deframe.forget = z :=
  UnframedCircleSeries.ext fun m => by
    rw [forget, UnframedCircleSeries.component_mk, UnframedCircleSeries.deframe, component_mk,
      ChordSpace.ofFramed_deframe]

end CircleChordSeries

/-- The empty circle acts trivially. -/
theorem UnframedCircleSeries.connectSumAt_one (c : X.Component) (Y : ∀ m, ChordSpace R X m) :
    UnframedCircleSeries.connectSumAt c 1 Y = Y := by
  have h1 : UnframedCircleSeries.component R 0 (1 : UnframedCircleSeries R) =
      ChordSpace.circleOne := by
    rw [component, LinearMap.comp_apply, GradedCompletion.component_one, if_pos rfl]
    exact DirectSum.component.lof_self R (M := ChordSpace R Skeleton.circle) 0 _
  funext m
  rw [connectSumAt_eq_add c h1, Finset.sum_eq_zero, add_zero]
  intro p hp
  have hp' := Finset.mem_antidiagonal.1 p.2
  have : 0 < p.1.2 := by have := (Finset.mem_filter.1 hp).2; omega
  rw [show component R p.1.2 (1 : UnframedCircleSeries R) = 0 by
    rw [component, LinearMap.comp_apply, GradedCompletion.component_one, if_neg this.ne', map_zero],
    map_zero]

/-- The diagram `Θ` has an isolated chord. -/
theorem hasIsolatedChord_theta : ChordDiagram.theta.HasIsolatedChord :=
  ⟨0, .inl 0, [], [], [], .of_eq rfl, by simp⟩

/-- The part of the framing factor of order `m`. -/
theorem component_framingFactor (w : ℤ) (m : ℕ) :
    CircleChordSeries.component ℂ m (framingFactor w) =
      (((w : ℂ) / 2) ^ m / m.factorial) • CircleChordSeries.component ℂ m (thetaSeries ^ m) := by
  have hth : ∀ n, n ≠ 1 → GradedCompletion.component n thetaSeries = 0 := fun n hn => by
    rw [← CircleChordSeries.lof_component, thetaSeries, CircleChordSeries.component_mk,
      Pi.single_eq_of_ne hn, map_zero]
  have hpow : ∀ k n, n ≠ k → GradedCompletion.component n (thetaSeries ^ k) = 0 := by
    intro k
    induction k with
    | zero => intro n hn; rw [pow_zero, GradedCompletion.component_one, if_neg hn]
    | succ k ih =>
      intro n hn
      rw [pow_succ, GradedCompletion.component_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      by_cases h1 : p.2 = 1
      · rw [ih p.1 (by omega), zero_mul]
      · rw [hth p.2 h1, mul_zero]
  rw [CircleChordSeries.component, LinearMap.comp_apply, framingFactor, GradedCompletion.exp,
    GradedCompletion.component_evalSeries, Finset.sum_eq_single m]
  · rw [smul_pow, map_smul, PowerSeries.coeff_exp, map_smul, map_smul, smul_smul,
      LinearMap.comp_apply, div_eq_mul_inv, mul_comm]
    congr 2
    simp
  · intro k _ hk
    rw [smul_pow, map_smul, hpow k m (Ne.symm hk), smul_zero, smul_zero]
  · simp

/-- The framing factor forgets to the empty circle. -/
theorem forget_framingFactor (w : ℤ) : (framingFactor w).forget = 1 := by
  refine UnframedCircleSeries.ext fun m => ?_
  rw [CircleChordSeries.forget, UnframedCircleSeries.component_mk, component_framingFactor,
    map_smul]
  cases m with
  | zero =>
    rw [component_one, pow_zero, pow_zero, CircleChordSeries.component, LinearMap.comp_apply,
      GradedCompletion.component_one, if_pos rfl]
    simp only [Nat.factorial_zero, Nat.cast_one, div_one, one_smul, trivialSeries,
      ofDiagram_noChords, ChordSpace.circleOne]
    exact congrArg _ (DirectSum.component.lof_self ℂ (M := CircleChordSpace ℂ) 0 _)
  | succ m =>
    rw [component_one, pow_succ thetaSeries, CircleChordSeries.component_mul', map_sum,
      Finset.sum_eq_zero, smul_zero, trivialSeries]
    rintro ⟨⟨a, b⟩, hab⟩ _
    rw [← ChordSpace.connectSumAt_ofFramed, thetaSeries, CircleChordSeries.component_mk]
    dsimp only
    by_cases h : b = 1
    · subst h
      rw [Pi.single_eq_same, ChordSpace.ofFramed_ofDiagram,
        ChordSpace.satisfiesOneTerm_ofDiagram ℂ _ hasIsolatedChord_theta, map_zero]
    · rw [Pi.single_eq_of_ne h, map_zero, map_zero]

/-- The framing factor starts with the empty circle and continues with half of `w` times `Θ`. -/
theorem component_framingFactor_low (w : ℤ) :
    CircleChordSeries.component ℂ 0 (framingFactor w) = FramedChordSpace.circleOne ∧
      CircleChordSeries.component ℂ 1 (framingFactor w) =
        ((w : ℂ) / 2) • FramedChordSpace.ofDiagram ℂ ChordDiagram.theta := by
  constructor
  · rw [component_framingFactor, pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      one_smul, CircleChordSeries.component, LinearMap.comp_apply, GradedCompletion.component_one,
      if_pos rfl]
    exact DirectSum.component.lof_self ℂ (M := FramedChordSpace ℂ Skeleton.circle) 0 _
  · rw [component_framingFactor, pow_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
      thetaSeries, CircleChordSeries.component_mk, Pi.single_eq_same]

end FiniteType

namespace SpatialFramedLink

variable (F : SpatialFramedLink)

/-- Forgetting the framing through the action on all components. -/
theorem ofFramed_actOnComponents (z : Fin F.numComponents → CircleChordSeries ℂ)
    (Y : ∀ m, FramedChordSpace ℂ (Skeleton.circles F.numComponents) m) :
    (fun m => ChordSpace.ofFramed ℂ (F.actOnComponents z Y m)) =
      (List.finRange F.numComponents).foldr
        (fun i => UnframedCircleSeries.connectSumAt (.inl i) (z i).forget)
        fun m => ChordSpace.ofFramed ℂ (Y m) := by
  rw [actOnComponents]
  induction List.finRange F.numComponents with
  | nil => rfl
  | cons i l ih =>
    funext m
    rw [List.foldr_cons, List.foldr_cons, CircleChordSeries.ofFramed_connectSumAt, ih]

/-- Acting by series that start with the empty circle keeps the constant part and adds their
linear parts in order one. -/
theorem actOnComponents_low {z : Fin F.numComponents → CircleChordSeries ℂ}
    (hz : ∀ i, CircleChordSeries.component ℂ 0 (z i) = FramedChordSpace.circleOne)
    (Y : ∀ m, FramedChordSpace ℂ (Skeleton.circles F.numComponents) m) :
    F.actOnComponents z Y 0 = Y 0 ∧ F.actOnComponents z Y 1 = Y 1 + ∑ i,
      FramedChordSpace.connectSumAt (.inl i) (zero_add 1) (Y 0)
        (CircleChordSeries.component ℂ 1 (z i)) := by
  have h0 : (Finset.antidiagonal 0).attach = {⟨(0, 0), by simp⟩} := by decide
  have h1 : (Finset.antidiagonal 1).attach = {⟨(0, 1), by simp⟩, ⟨(1, 0), by simp⟩} := by decide
  suffices key : ∀ l : List (Fin F.numComponents),
      l.foldr (fun i => CircleChordSeries.connectSumAt (.inl i) (z i)) Y 0 = Y 0 ∧
        l.foldr (fun i => CircleChordSeries.connectSumAt (.inl i) (z i)) Y 1 = Y 1 +
          (l.map fun i => FramedChordSpace.connectSumAt (.inl i) (zero_add 1) (Y 0)
            (CircleChordSeries.component ℂ 1 (z i))).sum by
    refine ⟨(key _).1, (key _).2.trans (congrArg _ ?_)⟩
    exact (Fin.sum_univ_def _).symm
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.foldr_cons, List.map_cons, List.sum_cons]
    constructor
    · rw [CircleChordSeries.connectSumAt, h0, Finset.sum_singleton, hz]
      exact (FramedChordSpace.connectSumAt_circleOne _ _ _).trans ih.1
    · rw [CircleChordSeries.connectSumAt, h1, Finset.sum_insert (by simp), Finset.sum_singleton,
        hz]
      dsimp only
      rw [ih.1, FramedChordSpace.connectSumAt_circleOne, ih.2]
      abel

/-- The inverse of the integral of the hump exists. -/
theorem exists_nu : ∃ (H : ∀ m, ChordSpace ℂ Skeleton.circle m) (ν : UnframedCircleSeries ℂ),
    hump.IsKontsevichIntegral H ∧ ν * UnframedCircleSeries.mk H = 1 := by
  obtain ⟨H, hH⟩ := exists_hasIntegral_hump
  obtain ⟨u, hu⟩ := isUnit_mk_of_isKontsevichIntegral (K := hump) ⟨isMorse_hump, hH⟩
  exact ⟨H, ↑u⁻¹, ⟨isMorse_hump, hH⟩, by rw [← hu, Units.inv_mul]⟩

/-- Two inverses of the integral of the hump are equal. -/
theorem nu_unique {H H' : ∀ m, ChordSpace ℂ Skeleton.circle m} {ν ν' : UnframedCircleSeries ℂ}
    (hH : hump.IsKontsevichIntegral H) (h : ν * UnframedCircleSeries.mk H = 1)
    (hH' : hump.IsKontsevichIntegral H') (h' : ν' * UnframedCircleSeries.mk H' = 1) : ν = ν' := by
  obtain rfl := isKontsevichIntegral_unique hH hH'
  exact inv_unique (by rw [mul_comm]; exact h) (by rw [mul_comm]; exact h')

/-- A Morse framed link has a framed integral. -/
theorem exists_isFramedKontsevichIntegral (hF : F.toLink.IsMorse) :
    ∃ J, F.IsFramedKontsevichIntegral J := by
  obtain ⟨Z, hZ⟩ := Link.exists_isKontsevichIntegral hF
  obtain ⟨H, ν, hH, hν⟩ := exists_nu
  exact ⟨_, Z, H, ν, hZ, hH, hν, rfl⟩

/-- A framed link has at most one framed integral. -/
theorem isFramedKontsevichIntegral_unique
    {J J' : ∀ m, FramedChordSpace ℂ (Skeleton.circles F.numComponents) m}
    (h : F.IsFramedKontsevichIntegral J) (h' : F.IsFramedKontsevichIntegral J') : J = J' := by
  obtain ⟨Z, H, ν, hZ, hH, hν, rfl⟩ := h
  obtain ⟨Z', H', ν', hZ', hH', hν', rfl⟩ := h'
  obtain rfl := F.toLink.isKontsevichIntegral_unique hZ hZ'
  obtain rfl := nu_unique hH hν hH' hν'
  rfl

/-- A framed link has at most one modified integral. -/
theorem isModifiedKontsevichIntegral_unique
    {J J' : ∀ m, FramedChordSpace ℂ (Skeleton.circles F.numComponents) m}
    (h : F.IsModifiedKontsevichIntegral J) (h' : F.IsModifiedKontsevichIntegral J') : J = J' := by
  obtain ⟨I, H, ν, hI, hH, hν, rfl⟩ := h
  obtain ⟨I', H', ν', hI', hH', hν', rfl⟩ := h'
  obtain rfl := F.isFramedKontsevichIntegral_unique hI hI'
  obtain rfl := nu_unique hH hν hH' hν'
  rfl

/-- A Morse framed link has a modified integral. -/
theorem exists_isModifiedKontsevichIntegral (hF : F.toLink.IsMorse) :
    ∃ J, F.IsModifiedKontsevichIntegral J := by
  obtain ⟨J, hJ⟩ := F.exists_isFramedKontsevichIntegral hF
  obtain ⟨H, ν, hH, hν⟩ := exists_nu
  exact ⟨_, J, H, ν, hJ, hH, hν, rfl⟩

end SpatialFramedLink

end Canon
