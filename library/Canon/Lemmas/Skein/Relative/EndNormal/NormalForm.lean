/-
The end normal form of relative framed links at a collar read in a chart.
-/
import Canon.Lemmas.Skein.Relative.Classes
import Canon.Lemmas.Skein.Relative.EndNormal.Collared
import Canon.Lemmas.Skein.Relative.EndNormal.NormalFamily
import Canon.Lemmas.Skein.Relative.EndNormal.Relations

/-!
# End normal form at a collar in a chart

Let `G` be a collar, read in a chart, of the piece `[c, 1]` of the framed point `ξ i`, and let
`c < c₁`.  A function `Φ` of the relative framed links which are collared at their end on `ξ i`
over `[c₁, 1]`, constant along the families of collared links and with the two skein relations
for collared links, extends to all relative framed links: it is constant along all families
and has the two skein relations.

## Main results

* `Skein.IsEndFamily.forall_background`: an end family stays within a background.
* `Skein.exists_forall_eq_of_isEndBackground`: the extension, within a background `Q`
  (`Skein.IsEndBackground`): from the links within `Q` which are collared at `ξ i` to the links
  within `Q`.
* `Skein.hasEndNormalForm_of_isChartCollar`: the end normal form
  (`Skein.HasEndNormalForm`) at a collar read in a chart.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {k : ℕ} {ξ : Fin k → ℝ → W} {i : Fin k}
  {Q : ℝ → ∀ m : ℕ, (Fin m → ℝ × ℝ → W) → Prop}

/-- An end family at an end on the framed point `ξ i`, of a parametrised link within a
background for `ξ i` to a depth at most `1/2`, stays within the background. -/
theorem IsEndFamily.forall_background (hQ : IsEndBackground ξ i Q)
    (hξ : IsFramedPoints I univ ξ) {n m : ℕ} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} {j : Fin m} {e : Bool} {S : ℝ → ℝ × ℝ → W}
    (hS : IsEndFamily I ξ b a j e S)
    (hje : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = ξ i t) {ε : ℝ} (hε : ε ≤ 1 / 2)
    (hQa : Q ε m a) : ∀ v ∈ Icc (0 : ℝ) 1, Q ε m (Function.update a j (S v)) := by
  intro v hv
  have h0 : ∀ t ∈ Icc (-1 : ℝ) 1,
      endGerm (Function.update a j (S 0) j) e (0, t) = ξ i t := fun t ht => by
    rw [Function.update_self, endGerm_apply,
      hS.2.1 _ (endFlip_mem ⟨⟨le_rfl, zero_le_one⟩, ht⟩)]
    exact (endGerm_apply (a j) e (0, t)).symm.trans (hje t ht)
  have hv' : ∀ t ∈ Icc (-1 : ℝ) 1,
      endGerm (Function.update a j (S v) j) e (0, t) = ξ i t :=
    hS.1.endGerm_zero_eq hξ ⟨le_rfl, zero_le_one⟩ hv h0
  refine hQ.update hε hQa hje (fun t ht => ?_) (hS.2.2 v)
  have h1 := hv' t ht
  rwa [Function.update_self] at h1

/-- **From the collared links to all links, within a background.**  Let `Q` be a background for
the framed point `ξ i`, let `G` be a collar of the piece `[c, 1]` of `ξ i`, read in a chart, and
`c < c₁` (or `c = c₁ = -1`, the whole framed point).  Let `Φ` be a function of subsets which is
constant along the families of relative framed links within `Q` which are collared at `ξ i`
over `[c₁, 1]` throughout, and which satisfies the two skein relations for the links within `Q`
which are collared at `ξ i`.  Then there is a function `Φ'` of subsets which is constant along
all families within `Q`, satisfies the two skein relations for the links within `Q`, and agrees
with `Φ` on the links within `Q` which are collared at `ξ i`. -/
theorem exists_forall_eq_of_isEndBackground (hQ : IsEndBackground ξ i Q)
    (hξ : IsFramedPoints I univ ξ) {x₀ : W} {c c₁ : ℝ} {G : ℝ × ℝ → E}
    (hG : IsChartCollar I ξ i x₀ c 1 G) (hcc : c < c₁ ∨ c = -1 ∧ c₁ = -1)
    (o : Manifold.Orientation I W) {R : Type*} [CommRing R] (A : Rˣ) {M : Type*}
    [AddCommGroup M] [Module R M] (Φ : Set W → M)
    (hiso : ∀ ε : ℝ, 0 < ε → ∀ (n m : ℕ) (b : ℝ → Fin n → ℝ × ℝ → W)
      (a : ℝ → Fin m → ℝ × ℝ → W) (j : Fin m) (e : Bool), IsRelFamily I univ ξ b a →
      (∀ u ∈ Icc (0 : ℝ) 1, Q ε m (a u) ∧ IsCollaredAt ξ i (collarMap I x₀ G) c₁ ε (a u) j e) →
      Φ (bandSet (b 0) ∪ arcSet (a 0)) = Φ (bandSet (b 1) ∪ arcSet (a 1)))
    (htriple : ∀ ε : ℝ, 0 < ε → ∀ φ : EuclideanSpace ℝ (Fin 3) → W, IsOrientedBall o φ →
      ∀ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) (j : Fin m) (e : Bool),
      IsRelLinkParam I univ ξ b a → Q ε m a →
      IsCollaredAt ξ i (collarMap I x₀ G) c₁ ε a j e →
      (IsCrossStrip b φ overStrip ∨ IsArcCrossStrip a φ overStrip) →
      (IsCrossStrip b φ underStrip ∨ IsArcCrossStrip a φ underStrip) →
      ∀ (n₀ m₀ : ℕ) (b₀ : Fin n₀ → ℝ × ℝ → W) (a₀ : Fin m₀ → ℝ × ℝ → W) (j₀ : Fin m₀)
        (e₀ : Bool), IsRelLinkParam I univ ξ b₀ a₀ → Q ε m₀ a₀ →
      IsCollaredAt ξ i (collarMap I x₀ G) c₁ ε a₀ j₀ e₀ →
      ∀ (n₁ m₁ : ℕ) (b₁ : Fin n₁ → ℝ × ℝ → W) (a₁ : Fin m₁ → ℝ × ℝ → W) (j₁ : Fin m₁)
        (e₁ : Bool), IsRelLinkParam I univ ξ b₁ a₁ → Q ε m₁ a₁ →
      IsCollaredAt ξ i (collarMap I x₀ G) c₁ ε a₁ j₁ e₁ →
      (bandSet b ∪ arcSet a) ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) →
      (bandSet b₀ ∪ arcSet a₀) ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall) →
      (bandSet b₁ ∪ arcSet a₁) ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall) →
      (bandSet b ∪ arcSet a) \ φ '' standardBall =
        (bandSet b₀ ∪ arcSet a₀) \ φ '' standardBall →
      (bandSet b ∪ arcSet a) \ φ '' standardBall =
        (bandSet b₁ ∪ arcSet a₁) \ φ '' standardBall →
      Φ (bandSet b ∪ arcSet a) = (A : R) • Φ (bandSet b₀ ∪ arcSet a₀) +
        ((A⁻¹ : Rˣ) : R) • Φ (bandSet b₁ ∪ arcSet a₁))
    (hunion : ∀ ε : ℝ, 0 < ε → ∀ (n m : ℕ) (b : Fin n → ℝ × ℝ → W)
      (a : Fin m → ℝ × ℝ → W) (j : Fin m) (e : Bool), IsRelLinkParam I univ ξ b a →
      Q ε m a → IsCollaredAt ξ i (collarMap I x₀ G) c₁ ε a j e →
      ∀ (n' m' : ℕ) (b' : Fin n' → ℝ × ℝ → W) (a' : Fin m' → ℝ × ℝ → W) (j' : Fin m')
        (e' : Bool), IsRelLinkParam I univ ξ b' a' → Q ε m' a' →
      IsCollaredAt ξ i (collarMap I x₀ G) c₁ ε a' j' e' →
      Directed.IsRelTrivialUnion o univ ξ (bandSet b ∪ arcSet a) (bandSet b' ∪ arcSet a') →
      Φ (bandSet b' ∪ arcSet a') = -(((A : R) * (A : R) +
        ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • Φ (bandSet b ∪ arcSet a))) :
    ∃ Φ' : Set W → M,
      (∀ ε : ℝ, 0 < ε → ∀ (n m : ℕ) (b : ℝ → Fin n → ℝ × ℝ → W)
        (a : ℝ → Fin m → ℝ × ℝ → W), IsRelFamily I univ ξ b a →
        (∀ u ∈ Icc (0 : ℝ) 1, Q ε m (a u)) →
        Φ' (bandSet (b 0) ∪ arcSet (a 0)) = Φ' (bandSet (b 1) ∪ arcSet (a 1))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ φ : EuclideanSpace ℝ (Fin 3) → W, IsOrientedBall o φ →
        ∀ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W),
        IsRelLinkParam I univ ξ b a → Q ε m a →
        (IsCrossStrip b φ overStrip ∨ IsArcCrossStrip a φ overStrip) →
        (IsCrossStrip b φ underStrip ∨ IsArcCrossStrip a φ underStrip) →
        ∀ (n₀ m₀ : ℕ) (b₀ : Fin n₀ → ℝ × ℝ → W) (a₀ : Fin m₀ → ℝ × ℝ → W),
        IsRelLinkParam I univ ξ b₀ a₀ → Q ε m₀ a₀ →
        ∀ (n₁ m₁ : ℕ) (b₁ : Fin n₁ → ℝ × ℝ → W) (a₁ : Fin m₁ → ℝ × ℝ → W),
        IsRelLinkParam I univ ξ b₁ a₁ → Q ε m₁ a₁ →
        (bandSet b ∪ arcSet a) ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) →
        (bandSet b₀ ∪ arcSet a₀) ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall) →
        (bandSet b₁ ∪ arcSet a₁) ∩ φ '' standardBall =
          φ '' (inftySmoothing ∩ standardBall) →
        (bandSet b ∪ arcSet a) \ φ '' standardBall =
          (bandSet b₀ ∪ arcSet a₀) \ φ '' standardBall →
        (bandSet b ∪ arcSet a) \ φ '' standardBall =
          (bandSet b₁ ∪ arcSet a₁) \ φ '' standardBall →
        Φ' (bandSet b ∪ arcSet a) = (A : R) • Φ' (bandSet b₀ ∪ arcSet a₀) +
          ((A⁻¹ : Rˣ) : R) • Φ' (bandSet b₁ ∪ arcSet a₁)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W),
        IsRelLinkParam I univ ξ b a → Q ε m a →
        ∀ (n' m' : ℕ) (b' : Fin n' → ℝ × ℝ → W) (a' : Fin m' → ℝ × ℝ → W),
        IsRelLinkParam I univ ξ b' a' → Q ε m' a' →
        Directed.IsRelTrivialUnion o univ ξ (bandSet b ∪ arcSet a) (bandSet b' ∪ arcSet a') →
        Φ' (bandSet b' ∪ arcSet a') = -(((A : R) * (A : R) +
          ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • Φ' (bandSet b ∪ arcSet a))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W)
        (j : Fin m) (e : Bool), IsRelLinkParam I univ ξ b a → Q ε m a →
        IsCollaredAt ξ i (collarMap I x₀ G) c₁ ε a j e →
        Φ' (bandSet b ∪ arcSet a) = Φ (bandSet b ∪ arcSet a) := by
  classical
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨Ψ, hΨfam, hΨcol⟩ := exists_collaredValue hQ hξ hG hcc Φ hiso
  -- the value at a parametrised link is the value of `Φ` at the collared end of an end family
  have hend : ∀ {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {j : Fin m}
      {e : Bool} {S : ℝ → ℝ × ℝ → W} {ε ε' : ℝ}, 0 < ε → Q ε m a →
      (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = ξ i t) → IsEndFamily I ξ b a j e S →
      0 < ε' → IsCollaredAt ξ i (collarMap I x₀ G) c₁ ε' (Function.update a j (S 1)) j e →
      IsRelLinkParam I univ ξ b (Function.update a j (S 1)) ∧
        Q (min (min ε ε') (1 / 2)) m (Function.update a j (S 1)) ∧
        IsCollaredAt ξ i (collarMap I x₀ G) c₁ (min (min ε ε') (1 / 2))
          (Function.update a j (S 1)) j e ∧
        Ψ n m b a = Φ (bandSet b ∪ arcSet (Function.update a j (S 1))) := by
    intro n m b a j e S ε ε' hε hQa hje hS hε' hc
    have hε₀ : 0 < min (min ε ε') (1 / 2) := lt_min (lt_min hε hε') (by norm_num)
    have hQfam := hS.forall_background hQ hξ hje (ε := min (min ε ε') (1 / 2))
      (min_le_right _ _) (hQ.mono ((min_le_left _ _).trans (min_le_left _ _)) hQa)
    have hc' : IsCollaredAt ξ i (collarMap I x₀ G) c₁ (min (min ε ε') (1 / 2))
        (Function.update a j (S 1)) j e :=
      hc.mono ((min_le_left _ _).trans (min_le_right _ _))
    have hlink : IsRelLinkParam I univ ξ b (Function.update a j (S 1)) := hS.1.2.2 1 h1
    refine ⟨hlink, hQfam 1 h1, hc', ?_⟩
    rw [← hΨcol _ hε₀ n m b _ j e hlink (hQfam 1 h1) hc']
    refine hΨfam _ hε₀ n m (fun _ => b) (fun v => Function.update a j (S v)) hS.1 hQfam a
      (Function.update a j (S 1)) (fun j' p hp => ?_) (fun _ _ _ => rfl)
    change a j' p = Function.update a j (S 0) j' p
    by_cases hj : j' = j
    · subst hj
      rw [Function.update_self, hS.2.1 p hp]
    · rw [Function.update_of_ne hj]
  -- two parametrisations of one link have the same value
  have hK6 : ∀ {n m n' m' : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
      {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W} {ε ε' : ℝ}, 0 < ε →
      IsRelLinkParam I univ ξ b a → Q ε m a → 0 < ε' → IsRelLinkParam I univ ξ b' a' →
      Q ε' m' a' → bandSet b ∪ arcSet a = bandSet b' ∪ arcSet a' →
      Ψ n m b a = Ψ n' m' b' a' := by
    intro n m n' m' b a b' a' ε ε' hε hp hQa hε' hp' hQa' hL
    obtain ⟨j, e, hje⟩ := hp.exists_endGerm_eq hξ i
    obtain ⟨j', e', hje'⟩ := hp'.exists_endGerm_eq hξ i
    obtain ⟨ε'', S, S', hε'', hS, hS', hc, hc', hset⟩ :=
      hp.exists_isEndFamily_of_eq hξ hG hcc hje hp' hje' hL
    rw [(hend hε hQa hje hS hε'' hc).2.2.2, (hend hε' hQa' hje' hS' hε'' hc').2.2.2, hset]
  -- the function of subsets
  obtain ⟨Φ', hΦ'⟩ : ∃ Φ' : Set W → M, ∀ (n m : ℕ) (b : Fin n → ℝ × ℝ → W)
      (a : Fin m → ℝ × ℝ → W) (ε : ℝ), 0 < ε → IsRelLinkParam I univ ξ b a → Q ε m a →
      Φ' (bandSet b ∪ arcSet a) = Ψ n m b a := by
    refine ⟨fun L => if h : ∃ x : M, ∃ (n m : ℕ) (b : Fin n → ℝ × ℝ → W)
      (a : Fin m → ℝ × ℝ → W) (ε : ℝ), 0 < ε ∧ IsRelLinkParam I univ ξ b a ∧ Q ε m a ∧
      L = bandSet b ∪ arcSet a ∧ Ψ n m b a = x then h.choose else 0,
      fun n m b a ε hε hp hQa => ?_⟩
    have h : ∃ x : M, ∃ (n' m' : ℕ) (b' : Fin n' → ℝ × ℝ → W) (a' : Fin m' → ℝ × ℝ → W)
        (ε' : ℝ), 0 < ε' ∧ IsRelLinkParam I univ ξ b' a' ∧ Q ε' m' a' ∧
        bandSet b ∪ arcSet a = bandSet b' ∪ arcSet a' ∧ Ψ n' m' b' a' = x :=
      ⟨_, n, m, b, a, ε, hε, hp, hQa, rfl, rfl⟩
    beta_reduce
    rw [dif_pos h]
    obtain ⟨n', m', b', a', ε', hε', hp', hQa', hL, hx⟩ := h.choose_spec
    rw [← hx]
    exact (hK6 hε hp hQa hε' hp' hQa' hL).symm
  refine ⟨Φ', fun ε hε n m b a hba hQa => ?_, ?_, ?_, fun ε hε n m b a j e hp hQa hc => ?_⟩
  · rw [hΦ' n m (b 0) (a 0) ε hε (hba.2.2 0 h0) (hQa 0 h0),
      hΦ' n m (b 1) (a 1) ε hε (hba.2.2 1 h1) (hQa 1 h1)]
    exact hΨfam ε hε n m b a hba hQa (a 0) (a 1) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  · intro ε hε φ hφ n m b a hp hQa hover hunder n₀ m₀ b₀ a₀ hp₀ hQ₀ n₁ m₁ b₁ a₁ hp₁ hQ₁
      g1 g2 g3 g4 g5
    obtain ⟨j, e, hje⟩ := hp.exists_endGerm_eq hξ i
    obtain ⟨j₀, e₀, hje₀⟩ := hp₀.exists_endGerm_eq hξ i
    obtain ⟨j₁, e₁, hje₁⟩ := hp₁.exists_endGerm_eq hξ i
    obtain ⟨ε', S, S₀, S₁, hε', hS, hS₀, hS₁, hc, hc₀, hc₁, hover', hunder', k1, k2, k3, k4,
      k5⟩ := hφ.exists_isEndFamily_isCollaredAt hξ hG hcc hp hje hover hunder hp₀
        hje₀ hp₁ hje₁ g1 g2 g3 g4 g5
    obtain ⟨hl, hq, hcl, hv⟩ := hend hε hQa hje hS hε' hc
    obtain ⟨hl₀, hq₀, hcl₀, hv₀⟩ := hend hε hQ₀ hje₀ hS₀ hε' hc₀
    obtain ⟨hl₁, hq₁, hcl₁, hv₁⟩ := hend hε hQ₁ hje₁ hS₁ hε' hc₁
    rw [hΦ' n m b a ε hε hp hQa, hΦ' _ _ b₀ a₀ ε hε hp₀ hQ₀, hΦ' _ _ b₁ a₁ ε hε hp₁ hQ₁, hv,
      hv₀, hv₁]
    exact htriple _ (lt_min (lt_min hε hε') (by norm_num)) φ hφ n m b _ j e hl hq hcl hover'
      hunder' n₀ m₀ b₀ _ j₀ e₀ hl₀ hq₀ hcl₀ n₁ m₁ b₁ _ j₁ e₁ hl₁ hq₁ hcl₁ k1 k2 k3 k4 k5
  · intro ε hε n m b a hp hQa n' m' b' a' hp' hQa' hu
    obtain ⟨j, e, hje⟩ := hp.exists_endGerm_eq hξ i
    obtain ⟨j', e', hje'⟩ := hp'.exists_endGerm_eq hξ i
    obtain ⟨ε', S, S', hε', hS, hS', hc, hc', hu'⟩ :=
      hu.exists_isEndFamily_isCollaredAt hξ hG hcc hp hje hp' hje'
    obtain ⟨hl, hq, hcl, hv⟩ := hend hε hQa hje hS hε' hc
    obtain ⟨hl', hq', hcl', hv'⟩ := hend hε hQa' hje' hS' hε' hc'
    rw [hΦ' n m b a ε hε hp hQa, hΦ' _ _ b' a' ε hε hp' hQa', hv, hv']
    exact hunion _ (lt_min (lt_min hε hε') (by norm_num)) n m b _ j e hl hq hcl n' m' b' _ j'
      e' hl' hq' hcl' hu'
  · rw [hΦ' n m b a ε hε hp hQa]
    exact hΨcol ε hε n m b a j e hp hQa hc

/-- **End normal form at a collar in a chart.**  Let `G` be a collar, read in the chart at `x₀`,
of the piece `[c, 1]` of the framed point `ξ i`, and let `c < c₁`.  Then the relative framed
links have the end normal form at the piece `[c₁, 1]` for the collar `G`: every parametrised
link is joined by a family to one which is collared at its end on `ξ i`, and a function of the
collared links which is constant along their families and satisfies the two skein relations for
them induces a linear map on the relative skein module. -/
theorem hasEndNormalForm_of_isChartCollar (o : Manifold.Orientation I W)
    (hξ : IsFramedPoints I univ ξ) {x₀ : W} {c c₁ : ℝ} {G : ℝ × ℝ → E}
    (hG : IsChartCollar I ξ i x₀ c 1 G) (hcc : c < c₁) (R : Type*) [CommRing R] (A : Rˣ)
    (M : Type*) [AddCommGroup M] [Module R M] :
    HasEndNormalForm o ξ i (collarMap I x₀ G) c₁ R A M := by
  refine ⟨fun hp hje => hp.exists_isRelFamily_isCollarEnd hξ hG hcc hje,
    fun Φ hiso htriple hunion => ?_⟩
  obtain ⟨Φ', k1, k2, k3, k4⟩ := exists_forall_eq_of_isEndBackground
    (isEndBackground_true ξ i) hξ hG (Or.inl hcc) o A Φ
    (fun ε hε n m b a j e hba h => hiso ε hε n m b a j e hba fun u hu => (h u hu).2)
    (fun ε hε φ hφ n m b a j e hp _ hc ho hu n₀ m₀ b₀ a₀ j₀ e₀ hp₀ _ hc₀ n₁ m₁ b₁ a₁ j₁ e₁
        hp₁ _ hc₁ g1 g2 g3 g4 g5 =>
      htriple ε hε φ hφ n m b a j e hp hc ho hu _ _ ⟨n₀, m₀, b₀, a₀, j₀, e₀, hp₀, rfl, hc₀⟩
        ⟨n₁, m₁, b₁, a₁, j₁, e₁, hp₁, rfl, hc₁⟩ g1 g2 g3 g4 g5)
    (fun ε hε n m b a j e hp _ hc n' m' b' a' j' e' hp' _ hc' hu =>
      hunion ε hε _ _ hu ⟨n, m, b, a, j, e, hp, rfl, hc⟩ ⟨n', m', b', a', j', e', hp', rfl, hc'⟩)
  have hiso' : ∀ L L', Directed.RelBandIsotopic I univ ξ L L' → Φ' L = Φ' L' := by
    rintro L L' ⟨n, m, b, a, hb, ha, hp, rfl, rfl⟩
    exact k1 1 one_pos n m b a ⟨hb, ha, hp⟩ fun _ _ => trivial
  have htriple' : ∀ Lp L0 Li, Directed.IsRelSkeinTriple o univ ξ Lp L0 Li →
      Φ' Lp = (A : R) • Φ' L0 + ((A⁻¹ : Rˣ) : R) • Φ' Li := by
    rintro Lp L0 Li ⟨⟨n₀, m₀, b₀, a₀, hp₀, rfl⟩, ⟨n₁, m₁, b₁, a₁, hp₁, rfl⟩, φ, hφ, -,
      ⟨n, m, b, a, hp, rfl, ho, hu⟩, g1, g2, g3, g4, g5⟩
    exact k2 1 one_pos φ hφ n m b a hp trivial ho hu n₀ m₀ b₀ a₀ hp₀ trivial n₁ m₁ b₁ a₁ hp₁
      trivial g1 g2 g3 g4 g5
  have hunion' : ∀ L L', Directed.IsRelTrivialUnion o univ ξ L L' → Φ' L' =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • Φ' L) := by
    intro L L' hu
    obtain ⟨⟨n, m, b, a, hp, rfl⟩, ⟨n', m', b', a', hp', rfl⟩, -⟩ := id hu
    exact k3 1 one_pos n m b a hp trivial n' m' b' a' hp' trivial hu
  refine ⟨Directed.RelSkeinModule.lift Φ' hiso' htriple' hunion', fun ε hε L hL => ?_⟩
  obtain ⟨n, m, b, a, j, e, hp, rfl, hc⟩ := hL
  rw [Directed.RelSkeinModule.lift_mk Φ' hiso' htriple' hunion' ⟨n, m, b, a, hp, rfl⟩]
  exact k4 ε hε n m b a j e hp trivial hc

end Skein
