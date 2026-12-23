/-
The collared universal property of the relative skein module, for several framed points.
-/
import Canon.Lemmas.Skein.Relative.EndNormal.AllCollared
import Canon.Lemmas.Skein.Relative.EndNormal.NormalForm

/-!
# Functions of links collared at several framed points

Let every framed point `ξ i` have a collar `κ i` of the whole framed point, read in a chart.  A
function of subsets which is constant along the families of relative framed links whose ends on
the first `r` framed points are collared throughout (`Skein.IsCollaredBelow`), and which
satisfies the two skein relations for such links, is induced by a linear map on the relative
skein module (`Skein.exists_linearMap_of_isCollaredBelow`).  For `r` the number of the framed
points these are the links all of whose ends are collared.

The proof collars the framed points one after the other: "the ends on the first `r` framed
points are collared" is a background for the framed point `r`
(`Skein.isEndBackground_isCollaredBelow`), so that
`Skein.exists_forall_eq_of_isEndBackground` passes from `r + 1` to `r`, and for `r = 0` the
statement is the universal property of the relative skein module.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {k : ℕ}

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- Rectangles which are collared at the first `r + 1` framed points are collared at the first
`r`. -/
theorem IsCollaredBelow.of_succ {ξ : Fin k → ℝ → W} {κ : Fin k → ℝ × ℝ → W} {r : ℕ} {ε : ℝ}
    {m : ℕ} {a : Fin m → ℝ × ℝ → W} (h : IsCollaredBelow ξ κ (r + 1) ε m a) :
    IsCollaredBelow ξ κ r ε m a :=
  fun i hi => h i (Nat.lt_succ_of_lt hi)

variable [T2Space W] [IsManifold I ∞ W] {ξ : Fin k → ℝ → W} {κ : Fin k → ℝ × ℝ → W}

/-- The rectangles of a parametrised relative framed link which are collared at the first `r`
framed points and at the end on the framed point `r` are collared at the first `r + 1` framed
points. -/
theorem IsCollaredBelow.succ {N : Set W} {n m : ℕ} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} {r : ℕ} {ε : ℝ} (h : IsCollaredBelow ξ κ r ε m a)
    (hp : IsRelLinkParam I N ξ b a) {i : Fin k} {j : Fin m} {e : Bool}
    (hc : IsCollaredAt ξ i (κ i) (-1) ε a j e) (hi : (i : ℕ) = r) :
    IsCollaredBelow ξ κ (r + 1) ε m a := by
  intro i' hi' j' e' hje'
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hlt | heq
  · exact h i' hlt j' e' hje'
  · obtain rfl : i' = i := Fin.ext (heq.trans hi.symm)
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨rfl, rfl⟩ := hp.end_unique ((hje' 0 h0).trans (hc.1 0 h0).symm)
    exact hc.2

/-- **The collared universal property, for several framed points.**  Let every framed point
`ξ i` have a collar `G i` of the whole framed point, read in a chart.  Let `Φ` be a function of
subsets with values in a module which is constant along the families of relative framed links
whose ends on the first `r` framed points are collared throughout, and which satisfies the two
skein relations for the links whose ends on the first `r` framed points are collared.  Then a
linear map on the relative skein module takes the value `Φ L` at the class of every such link
`L`. -/
theorem exists_linearMap_of_isCollaredBelow (o : Manifold.Orientation I W)
    (hξ : IsFramedPoints I univ ξ) {x₀ : Fin k → W} {G : Fin k → ℝ × ℝ → E}
    (hG : ∀ i, IsChartCollar I ξ i (x₀ i) (-1) 1 (G i)) {R : Type*} [CommRing R] (A : Rˣ)
    {M : Type*} [AddCommGroup M] [Module R M] {r : ℕ} (hr : r ≤ k) (Φ : Set W → M)
    (hiso : ∀ ε : ℝ, 0 < ε → ∀ (n m : ℕ) (b : ℝ → Fin n → ℝ × ℝ → W)
      (a : ℝ → Fin m → ℝ × ℝ → W), IsRelFamily I univ ξ b a →
      (∀ u ∈ Icc (0 : ℝ) 1,
        IsCollaredBelow ξ (fun i => collarMap I (x₀ i) (G i)) r ε m (a u)) →
      Φ (bandSet (b 0) ∪ arcSet (a 0)) = Φ (bandSet (b 1) ∪ arcSet (a 1)))
    (htriple : ∀ ε : ℝ, 0 < ε → ∀ φ : EuclideanSpace ℝ (Fin 3) → W, IsOrientedBall o φ →
      ∀ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W),
      IsRelLinkParam I univ ξ b a →
      IsCollaredBelow ξ (fun i => collarMap I (x₀ i) (G i)) r ε m a →
      (IsCrossStrip b φ overStrip ∨ IsArcCrossStrip a φ overStrip) →
      (IsCrossStrip b φ underStrip ∨ IsArcCrossStrip a φ underStrip) →
      ∀ (n₀ m₀ : ℕ) (b₀ : Fin n₀ → ℝ × ℝ → W) (a₀ : Fin m₀ → ℝ × ℝ → W),
      IsRelLinkParam I univ ξ b₀ a₀ →
      IsCollaredBelow ξ (fun i => collarMap I (x₀ i) (G i)) r ε m₀ a₀ →
      ∀ (n₁ m₁ : ℕ) (b₁ : Fin n₁ → ℝ × ℝ → W) (a₁ : Fin m₁ → ℝ × ℝ → W),
      IsRelLinkParam I univ ξ b₁ a₁ →
      IsCollaredBelow ξ (fun i => collarMap I (x₀ i) (G i)) r ε m₁ a₁ →
      (bandSet b ∪ arcSet a) ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) →
      (bandSet b₀ ∪ arcSet a₀) ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall) →
      (bandSet b₁ ∪ arcSet a₁) ∩ φ '' standardBall =
        φ '' (inftySmoothing ∩ standardBall) →
      (bandSet b ∪ arcSet a) \ φ '' standardBall =
        (bandSet b₀ ∪ arcSet a₀) \ φ '' standardBall →
      (bandSet b ∪ arcSet a) \ φ '' standardBall =
        (bandSet b₁ ∪ arcSet a₁) \ φ '' standardBall →
      Φ (bandSet b ∪ arcSet a) = (A : R) • Φ (bandSet b₀ ∪ arcSet a₀) +
        ((A⁻¹ : Rˣ) : R) • Φ (bandSet b₁ ∪ arcSet a₁))
    (hunion : ∀ ε : ℝ, 0 < ε → ∀ (n m : ℕ) (b : Fin n → ℝ × ℝ → W)
      (a : Fin m → ℝ × ℝ → W), IsRelLinkParam I univ ξ b a →
      IsCollaredBelow ξ (fun i => collarMap I (x₀ i) (G i)) r ε m a →
      ∀ (n' m' : ℕ) (b' : Fin n' → ℝ × ℝ → W) (a' : Fin m' → ℝ × ℝ → W),
      IsRelLinkParam I univ ξ b' a' →
      IsCollaredBelow ξ (fun i => collarMap I (x₀ i) (G i)) r ε m' a' →
      Directed.IsRelTrivialUnion o univ ξ (bandSet b ∪ arcSet a) (bandSet b' ∪ arcSet a') →
      Φ (bandSet b' ∪ arcSet a') = -(((A : R) * (A : R) +
        ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • Φ (bandSet b ∪ arcSet a))) :
    ∃ f : Directed.RelSkeinModule o univ ξ R A →ₗ[R] M, ∀ ε : ℝ, 0 < ε →
      ∀ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W),
      IsRelLinkParam I univ ξ b a →
      IsCollaredBelow ξ (fun i => collarMap I (x₀ i) (G i)) r ε m a →
      f (Directed.RelSkeinModule.mk o univ ξ R A (bandSet b ∪ arcSet a)) =
        Φ (bandSet b ∪ arcSet a) := by
  induction r generalizing Φ with
  | zero =>
    have hQ0 : ∀ (ε : ℝ) (m : ℕ) (a : Fin m → ℝ × ℝ → W),
        IsCollaredBelow ξ (fun i => collarMap I (x₀ i) (G i)) 0 ε m a :=
      fun _ _ _ i hi => absurd hi (Nat.not_lt_zero _)
    have hiso' : ∀ L L', Directed.RelBandIsotopic I univ ξ L L' → Φ L = Φ L' := by
      rintro L L' ⟨n, m, b, a, hb, ha, hp, rfl, rfl⟩
      exact hiso 1 one_pos n m b a ⟨hb, ha, hp⟩ fun _ _ => hQ0 _ _ _
    have htriple' : ∀ Lp L0 Li, Directed.IsRelSkeinTriple o univ ξ Lp L0 Li →
        Φ Lp = (A : R) • Φ L0 + ((A⁻¹ : Rˣ) : R) • Φ Li := by
      rintro Lp L0 Li ⟨⟨n₀, m₀, b₀, a₀, hp₀, rfl⟩, ⟨n₁, m₁, b₁, a₁, hp₁, rfl⟩, φ, hφ, -,
        ⟨n, m, b, a, hp, rfl, ho, hu⟩, g1, g2, g3, g4, g5⟩
      exact htriple 1 one_pos φ hφ n m b a hp (hQ0 _ _ _) ho hu n₀ m₀ b₀ a₀ hp₀ (hQ0 _ _ _)
        n₁ m₁ b₁ a₁ hp₁ (hQ0 _ _ _) g1 g2 g3 g4 g5
    have hunion' : ∀ L L', Directed.IsRelTrivialUnion o univ ξ L L' → Φ L' =
        -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • Φ L) := by
      intro L L' hu
      obtain ⟨⟨n, m, b, a, hp, rfl⟩, ⟨n', m', b', a', hp', rfl⟩, -⟩ := id hu
      exact hunion 1 one_pos n m b a hp (hQ0 _ _ _) n' m' b' a' hp' (hQ0 _ _ _) hu
    exact ⟨Directed.RelSkeinModule.lift Φ hiso' htriple' hunion', fun ε hε n m b a hp _ =>
      Directed.RelSkeinModule.lift_mk Φ hiso' htriple' hunion' ⟨n, m, b, a, hp, rfl⟩⟩
  | succ r ih =>
    have hi : ((⟨r, hr⟩ : Fin k) : ℕ) = r := rfl
    obtain ⟨Φ', k1, k2, k3, k4⟩ := exists_forall_eq_of_isEndBackground
      (isEndBackground_isCollaredBelow hξ (fun i => collarMap I (x₀ i) (G i)) ⟨r, hr⟩) hξ
      (hG ⟨r, hr⟩) (Or.inr ⟨rfl, rfl⟩) o A Φ
      (fun ε hε n m b a j e hba h => hiso ε hε n m b a hba fun u hu =>
        (h u hu).1.succ (hba.2.2 u hu) (h u hu).2 hi)
      (fun ε hε φ hφ n m b a j e hp hq hc ho hu n₀ m₀ b₀ a₀ j₀ e₀ hp₀ hq₀ hc₀ n₁ m₁ b₁ a₁ j₁
          e₁ hp₁ hq₁ hc₁ g1 g2 g3 g4 g5 =>
        htriple ε hε φ hφ n m b a hp (hq.succ hp hc hi) ho hu n₀ m₀ b₀ a₀ hp₀
          (hq₀.succ hp₀ hc₀ hi) n₁ m₁ b₁ a₁ hp₁ (hq₁.succ hp₁ hc₁ hi) g1 g2 g3 g4 g5)
      (fun ε hε n m b a j e hp hq hc n' m' b' a' j' e' hp' hq' hc' hu =>
        hunion ε hε n m b a hp (hq.succ hp hc hi) n' m' b' a' hp' (hq'.succ hp' hc' hi) hu)
    obtain ⟨f, hf⟩ := ih (Nat.le_of_succ_le hr) Φ' k1 k2 k3
    refine ⟨f, fun ε hε n m b a hp hq => ?_⟩
    obtain ⟨j, e, hje⟩ := hp.exists_endGerm_eq hξ ⟨r, hr⟩
    rw [hf ε hε n m b a hp hq.of_succ]
    exact k4 ε hε n m b a j e hp hq.of_succ ⟨hje, hq ⟨r, hr⟩ (Nat.lt_succ_self r) j e hje⟩

end Skein
