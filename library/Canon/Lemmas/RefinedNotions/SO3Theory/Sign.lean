/-
The SO(3) invariants of 3-manifolds without links are the same at `A` and `-A`.
-/
import Canon.Lemmas.Checks.BracketQuarterTurn
import Canon.WRT.TQFT

/-!
# The invariants of the SO(3) theory at `A` and `-A`

For odd `r` the Kirby colour of the theory has even colours only, and the Kauffman bracket of a
framed link with even colours does not change when `A` becomes `-A`.  So a closed 3-manifold without
a link has the same values of the invariant `θ_r` at both.

## Main results

* `RefinedNotions.SO3Theory.kappa_neg`: the constant `κ`.
* `RefinedNotions.SO3Theory.pairDiagramValue_neg`: the surgery formula on diagrams without links.
* `RefinedNotions.SO3Theory.isExtendedValue_neg_iff`: the invariant of closed extended 3-manifolds.
* `RefinedNotions.SO3Theory.isGluedValue_neg_iff`: the same for gluings of extended 3-manifolds.
-/

open scoped Manifold ContDiff Matrix
open BordismB Checks.QuarterTurn WRT

noncomputable section

namespace RefinedNotions.SO3Theory

/-- The colours of an odd level are even. -/
theorem even_of_mem_levelColours {r i : ℕ} (hr : Odd r) (hi : i ∈ levelColours r) : Even i := by
  rw [levelColours, if_neg (Nat.not_even_iff_odd.2 hr)] at hi
  exact (Finset.mem_filter.1 hi).2

variable (A : ℂˣ)

/-- The constant `η` only depends on the square of `A`. -/
theorem eta_neg (r : ℕ) : eta r (-A) = eta r A := by
  unfold eta
  rw [inv_neg]
  simp

/-- Twists of even colours only depend on the square of `A`. -/
theorem twistFactor_neg {i : ℕ} (hi : Even i) : twistFactor (-A) i = twistFactor A i := by
  unfold twistFactor
  rw [(hi.mul_right _).neg_pow]

/-- Colours made of even ones only depend on the square of `A`. -/
theorem twistedColor_neg {s : Finset ℕ} (hs : ∀ i ∈ s, Even i) (k : ℤ) :
    twistedColor (-A) s k = twistedColor A s k := by
  unfold twistedColor
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [twistFactor_neg A (hs i hi), neg_sq]

/-- **The constant `κ` is the same at `A` and `-A`** for odd levels. -/
theorem kappa_neg {r : ℕ} (hr : Odd r) : kappa r (-A) = kappa r A := by
  unfold kappa colouredStabilizer
  rw [eta_neg, twistedColor_neg A fun i => even_of_mem_levelColours hr, neg_sq]

/-- The sum over even colours of a framed link is the same at `A` and `-A`. -/
theorem colouredSum_neg {s : Finset ℕ} (hs : ∀ i ∈ s, Even i) (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → ℤ) : colouredSum (-A) s D o f = colouredSum A s D o f := by
  obtain ⟨u, hu⟩ : ∃ u : ℂˣ, u ^ 2 = -1 :=
    ⟨Units.mk0 Complex.I Complex.I_ne_zero, Units.ext (by simp)⟩
  rw [colouredSum_eq_sum, colouredSum_eq_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h2 : ∀ c, (2 : ℤ) ∣ j c := fun c =>
    Int.natCast_dvd_natCast.2 (hs _ (Fintype.mem_piFinset.1 hj c)).two_dvd
  have h4 : (2 : ℤ) ∣ (fun i => (j i : ℤ)) ⬝ᵥ framedLinkingMatrix D o f *ᵥ fun i => (j i : ℤ) :=
    Finset.dvd_sum fun c _ => (h2 c).mul_right _
  have hA : -A = u * (u * A) := by rw [← mul_assoc, ← sq, hu, neg_one_mul]
  rw [hA, colourTerm_mul D o hu, colourTerm_mul D o hu, ← mul_assoc, ← Units.val_mul, ← mul_zpow,
    ← sq, hu, (even_iff_two_dvd.2 h4).neg.neg_one_zpow, Units.val_one, one_mul]

/-- **The surgery formula is the same at `A` and `-A`** for odd levels and diagrams without link
components. -/
theorem pairDiagramValue_neg {r : ℕ} (hr : Odd r) (D : Diagram.PD) (o : D.Orientation)
    (f : D.Component → ℤ) {c : D.Component → Bool} (hc : ∀ a, c a = true) :
    pairDiagramValue r (-A) D o f c = pairDiagramValue r A D o f c := by
  have h := colouredSum_neg A (fun i => even_of_mem_levelColours hr) D o f
  unfold pairDiagramValue
  simp only [hc, if_true]
  rw [eta_neg, kappa_neg A hr]
  exact congrArg _ h

variable {A} {r : ℕ} {z : ℂ}

section Pair

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {oM : Manifold.Orientation I M} {Λ : Skein.FramedLink I M}

/-- Only diagrams without link components present a 3-manifold with the empty link. -/
theorem eq_true_of_isPairDiagram (hΛ : (Λ : Set M) = ∅) {D : Diagram.PD} {o : D.Orientation}
    {f : D.Component → ℤ} {c : D.Component → Bool} (h : IsPairDiagram D o f c M oM Λ)
    (a : D.Component) : c a = true := by
  obtain ⟨k, l, L, T, e, g, -, -, hc, -, hg⟩ := h
  refine (hc a).2 ?_
  induction he : e a using Fin.addCases with
  | left i => exact ⟨i, rfl⟩
  | right j =>
    rw [hΛ, eq_comm, Set.image_eq_empty] at hg
    exact absurd ⟨j, 0, 0, by simp, rfl⟩
      (Set.eq_empty_iff_forall_notMem.1 hg (T (.natAdd k j) (0, 0)))

/-- **The values of a 3-manifold without a link are the same at `A` and `-A`** for odd levels. -/
theorem isPairValue_neg_iff (hr : Odd r) (hΛ : (Λ : Set M) = ∅) :
    IsPairValue r (-A) M oM Λ z ↔ IsPairValue r A M oM Λ z :=
  exists₄_congr fun D o f _ => and_congr_right fun h => by
    rw [pairDiagramValue_neg A hr D o f (eq_true_of_isPairDiagram hΛ h)]

end Pair

variable {S E E' : ExtendedSurface}

/-- **The invariant `θ_r` of closed extended 3-manifolds without links is the same at `A` and
`-A`** for odd `r`. -/
theorem isExtendedValue_neg_iff (hr : Odd r) {X : ExtendedBordismB E E'}
    {L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier}
    (hL : (L : Set X.toBordismB.carrier) = ∅) :
    IsExtendedValue r (-A) X L z ↔ IsExtendedValue r A X L z := by
  unfold IsExtendedValue
  rw [kappa_neg A hr]
  refine and_congr_right fun _ => and_congr_right fun _ => exists₃_congr fun n U v =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_left fun _ => forall_congr' fun i => exists₂_congr fun oU Λ =>
        and_congr_right fun _ => and_congr_right fun h => isPairValue_neg_iff hr ?_
  rw [h, hL, Set.preimage_empty]

/-- The invariant `θ_r` of gluings of extended 3-manifolds without links is the same at `A` and `-A`
for odd `r`. -/
theorem isGluedValue_neg_iff (hr : Odd r) {M : ExtendedBordismB E S} {N : ExtendedBordismB S E'} :
    IsGluedValue r (-A) M ∅ N ∅ z ↔ IsGluedValue r A M ∅ N ∅ z :=
  exists₄_congr fun X L j₁ j₂ => and_congr_right fun _ => and_congr_right fun h =>
    isExtendedValue_neg_iff hr (by simpa using h)

end RefinedNotions.SO3Theory

end
