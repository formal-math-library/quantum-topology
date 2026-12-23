/-
The value of a function of collared links on all parametrised relative framed links.
-/
import Canon.Lemmas.Skein.Relative.EndNormal.Blend
import Canon.Lemmas.Skein.Relative.EndNormal.Family
import Canon.Lemmas.Skein.Relative.EndNormalForm

/-!
# Collared values

Let `κ` be a collar of a piece of the framed point `ξ i` and let `Φ` be a function of subsets
which is constant along the families of relative framed links whose end on `ξ i` is collared.
Every parametrised relative framed link is joined by a family to a collared one
(`Skein.IsRelLinkParam.exists_family_isCollaredAt`), and the value of `Φ` at the collared end
of such a family does not depend on the family (`Skein.IsCollaredValue.unique`).  This gives a
function of all parametrised relative framed links which is constant along all families and
agrees with `Φ` on the collared ones (`Skein.exists_collaredValue`).

Everything is done relative to a *background* `Q` (`Skein.IsEndBackground`): a condition on the
rectangles of a parametrisation, with a depth, which does not see the halves of the rectangles
next to their ends on `ξ i`.  Only families within the background are considered.  The trivial
background gives the statements for all families; the background "the ends on these other
framed points are collared" allows to collar the ends one after the other.

## Main definitions

* `Skein.IsEndBackground ξ i Q`: the condition `Q` is a background for the framed point `ξ i`.
* `Skein.IsCollaredValue I ξ i κ c Q Φ b a x`: the parametrised link `(b, a)` is joined by a
  family within `Q` to a link collared at `ξ i` at which `Φ` takes the value `x`.

## Main results

* `Skein.isEndBackground_true`: the trivial background.
* `Skein.IsRelLinkParam.exists_family_isCollaredAt`: a parametrised link is joined to a collared
  one by a family which keeps the closed bands and the ends of the rectangles.
* `Skein.IsRelFamily.eq_of_isCollaredAt`: a family whose two ends are collared has the same
  value of `Φ` at its two ends.
* `Skein.IsCollaredValue.unique`: a parametrised link has at most one collared value.
* `Skein.exists_collaredValue`: the function of parametrised links.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- The condition `Q ε m a` on the rectangles `a` of a parametrisation, with a depth `ε`, is a
**background** for the framed point `ξ i`: it holds for the smaller depths when it holds for a
depth, and for the depths up to `1/2` it is not lost when a rectangle which ends on `ξ i` is
replaced by another one which ends on `ξ i` and has the same half away from this end. -/
structure IsEndBackground {k : ℕ} (ξ : Fin k → ℝ → W) (i : Fin k)
    (Q : ℝ → ∀ m : ℕ, (Fin m → ℝ × ℝ → W) → Prop) : Prop where
  /-- The condition for a depth gives the condition for the smaller depths. -/
  mono : ∀ {ε ε' : ℝ} {m : ℕ} {a : Fin m → ℝ × ℝ → W}, ε' ≤ ε → Q ε m a → Q ε' m a
  /-- The condition does not see the half of a rectangle next to its end on `ξ i`. -/
  update : ∀ {ε : ℝ} {m : ℕ} {a : Fin m → ℝ × ℝ → W} {j : Fin m} {e : Bool} {A : ℝ × ℝ → W},
    ε ≤ 1 / 2 → Q ε m a → (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = ξ i t) →
    (∀ t ∈ Icc (-1 : ℝ) 1, endGerm A e (0, t) = ξ i t) →
    (∀ q ∈ Icc (1 / 2 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, endGerm A e q = endGerm (a j) e q) →
    Q ε m (Function.update a j A)

omit [TopologicalSpace W] [ChartedSpace H W] in
/-- The condition which always holds is a background. -/
theorem isEndBackground_true {k : ℕ} (ξ : Fin k → ℝ → W) (i : Fin k) :
    IsEndBackground ξ i fun _ _ _ => True :=
  ⟨fun _ _ => trivial, fun _ _ _ _ _ => trivial⟩

variable [T2Space W] [IsManifold I ∞ W] {k n m : ℕ} {ξ : Fin k → ℝ → W} {i : Fin k}
  {Q : ℝ → ∀ m : ℕ, (Fin m → ℝ × ℝ → W) → Prop}

/-- The end of a rectangle of a parametrised relative framed link which lies on a given framed
point is unique. -/
theorem IsRelLinkParam.end_unique {N : Set W} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} (hp : IsRelLinkParam I N ξ b a) {j j' : Fin m} {e e' : Bool}
    (h : endGerm (a j) e (0, 0) = endGerm (a j') e' (0, 0)) : j = j' ∧ e = e' := by
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩
  rw [endGerm_apply, endGerm_apply] at h
  obtain ⟨hj, hq⟩ := hp.2.2.2.2.1 j j' _ (endFlip_mem h0) _ (endFlip_mem h0) h
  refine ⟨hj, ?_⟩
  have h1 := congrArg Prod.fst hq
  cases e <;> cases e' <;> simp [endFlip] at h1 ⊢

/-- **The blend of an end of a family, as families.**  Let `(b u, a u)` be a family of relative
framed links within the background `Q` to the depth `ε`, whose rectangle `j` ends on the framed
point `ξ i` with its end `e`, and let `G` be a collar of the piece `[c, 1]` of `ξ i`.  Then
there are a depth `ε' ≤ ε` and rectangles `A v u` such that, with `A v u` in the place of
`a u j`: for every time `u` the parameter `v` gives a family, and so does the time `u` for
`v = 1`; all these links lie within the background to the depth `ε'` and their rectangle `j`
ends on `ξ i`; `A 0 u` is `a u j`; `A 1 u` is the collar to the depth `ε'` over `[c₁, 1]`, and
so is every `A v u` at the times `u` at which `a u j` is the collar to the depth `ε`; a point
at which `a u j`, read from its end, is the collar already is not moved; and nothing moves at
the depths from `min ε (1/2)` on. -/
theorem IsRelFamily.exists_blend_slices (hQ : IsEndBackground ξ i Q)
    (hξ : IsFramedPoints I univ ξ) {x₀ : W} {c c₁ : ℝ} {G : ℝ × ℝ → E}
    (hG : IsChartCollar I ξ i x₀ c 1 G) (hcc : c < c₁ ∨ c = -1 ∧ c₁ = -1)
    {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W} (hba : IsRelFamily I univ ξ b a)
    {j : Fin m} {e : Bool}
    (hje : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a u j) e (0, t) = ξ i t)
    {ε : ℝ} (hε : 0 < ε) (hQa : ∀ u ∈ Icc (0 : ℝ) 1, Q ε m (a u)) :
    ∃ (ε' : ℝ) (A : ℝ → ℝ → ℝ × ℝ → W), 0 < ε' ∧ ε' ≤ ε ∧
      (∀ u ∈ Icc (0 : ℝ) 1, IsRelFamily I univ ξ (fun _ => b u)
        fun v => Function.update (a u) j (A v u)) ∧
      IsRelFamily I univ ξ b (fun u => Function.update (a u) j (A 1 u)) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, Q ε' m (Function.update (a u) j (A v u))) ∧
      (∀ u, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, A 0 u q = a u j q) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (A v u) e (0, t) = ξ i t) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, IsCollarEnd (collarMap I x₀ G) c₁ 1 ε' (A 1 u) e) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, IsCollarEnd (collarMap I x₀ G) c₁ 1 ε (a u j) e →
        ∀ v ∈ Icc (0 : ℝ) 1, IsCollarEnd (collarMap I x₀ G) c₁ 1 ε' (A v u) e) ∧
      (∀ v u, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc c 1, endGerm (a u j) e q = collarMap I x₀ G q →
        endGerm (A v u) e q = collarMap I x₀ G q) ∧
      ∀ v u, ∀ q : ℝ × ℝ, min ε (1 / 2) ≤ q.1 →
        endGerm (A v u) e q = endGerm (a u j) e q := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨ε', hε', hε'ε, A, hA, hAp, hA0, -, hA1, hAst, hAfix, hAd⟩ := exists_collar_blend hG
    hcc (Or.inr ⟨rfl, rfl⟩) isOpen_univ (fun _ _ => mem_univ _) hba hje
    (ε₁ := min ε (1 / 2)) (lt_min hε (by norm_num))
  have hε'1 : ε' ≤ ε := hε'ε.trans (min_le_left _ _)
  have hε'2 : ε' ≤ 1 / 2 := hε'ε.trans (min_le_right _ _)
  -- the slices
  have hv : ∀ u ∈ Icc (0 : ℝ) 1, IsRelFamily I univ ξ (fun _ => b u)
      fun v => Function.update (a u) j (A v u) := fun u hu =>
    hba.update_of_contMDiffOn j hA (γ₁ := fun v => v) (γ₂ := fun _ => u) contDiff_id
      contDiff_const fun w hw => hAp w hw u hu
  have hu : IsRelFamily I univ ξ b (fun u => Function.update (a u) j (A 1 u)) :=
    hba.update_of_contMDiffOn j hA (γ₁ := fun _ => 1) (γ₂ := fun u => u) contDiff_const
      contDiff_id fun w hw => hAp 1 h1 w hw
  -- the ends stay on the framed point
  have hend : ∀ v ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      endGerm (A v u) e (0, t) = ξ i t := by
    intro v hv' u hu' t ht
    have key := (hv u hu').endGerm_zero_eq hξ h0 hv' (j := j) (e := e) (i := i) (by
      intro t ht
      simp only [Function.update_self]
      rw [endGerm_apply, hA0 u _ (endFlip_mem ⟨h0, ht⟩)]
      exact (endGerm_apply (a u j) e (0, t)).symm.trans (hje u hu' t ht)) t ht
    simpa only [Function.update_self] using key
  refine ⟨ε', A, hε', hε'1, hv, hu, fun v hv' u hu' => ?_, hA0, hend, hA1, fun u hu' hc => ?_,
    hAfix, hAd⟩
  · exact hQ.update hε'2 (hQ.mono hε'1 (hQa u hu')) (hje u hu') (hend v hv' u hu')
      fun q hq => hAd v u q ((min_le_right _ _).trans hq.1.1)
  · exact hAst u hu' (hc.mono le_rfl le_rfl (min_le_left _ _))

omit [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] in
/-- Two rectangles which, read from one end, have the same end arc and the same arc at the
depth `1`, have the same two ends. -/
theorem eq_ends_of_endGerm_eq {X Y : ℝ × ℝ → W} {e : Bool}
    (h0 : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm X e (0, t) = endGerm Y e (0, t))
    (h1 : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm X e (1, t) = endGerm Y e (1, t)) :
    ∀ t ∈ Icc (-1 : ℝ) 1, X (0, t) = Y (0, t) ∧ X (1, t) = Y (1, t) := by
  intro t ht
  have ht' : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  cases e
  · have h2 := h0 (-t) ht'
    have h3 := h1 (-t) ht'
    simp only [endGerm_false, neg_neg] at h2 h3
    exact ⟨h2, h3⟩
  · have h2 := h0 t ht
    have h3 := h1 t ht
    simp only [endGerm_true, sub_zero, sub_self] at h2 h3
    exact ⟨h3, h2⟩

omit [TopologicalSpace W] [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] in
/-- Rectangles with a new rectangle in the place `j` are collared at the end `(j, e)` exactly
when the new rectangle is. -/
theorem isCollaredAt_update {κ : ℝ × ℝ → W} {c ε : ℝ} {a : Fin m → ℝ × ℝ → W} {j : Fin m}
    {e : Bool} {X : ℝ × ℝ → W} :
    IsCollaredAt ξ i κ c ε (Function.update a j X) j e ↔
      (∀ t ∈ Icc (-1 : ℝ) 1, endGerm X e (0, t) = ξ i t) ∧ IsCollarEnd κ c 1 ε X e := by
  simp only [IsCollaredAt, Function.update_self]

/-- **A parametrised link is joined to a collared one.**  Let `(b, a)` parametrise a relative
framed link within the background `Q` to the depth `ε`, let its rectangle `j` end on the framed
point `ξ i` with its end `e`, and let `G` be a collar of the piece `[c, 1]` of `ξ i`.  Then a
family within the background, with the closed bands `b` throughout and with the same ends of
the rectangles, begins at `a` (on the rectangles) and ends at rectangles which are collared at
`(j, e)` over `[c₁, 1]`.  The family changes the rectangle `j` only: a point at which this
rectangle, read from its end `e`, is the collar already is not moved, and nothing moves at the
depths from `min ε (1/2)` on. -/
theorem IsRelLinkParam.exists_family_isCollaredAt (hQ : IsEndBackground ξ i Q)
    (hξ : IsFramedPoints I univ ξ) {x₀ : W} {c c₁ : ℝ} {G : ℝ × ℝ → E}
    (hG : IsChartCollar I ξ i x₀ c 1 G) (hcc : c < c₁ ∨ c = -1 ∧ c₁ = -1)
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} (hp : IsRelLinkParam I univ ξ b a)
    {j : Fin m} {e : Bool}
    (hje : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = ξ i t) {ε : ℝ} (hε : 0 < ε)
    (hQa : Q ε m a) :
    ∃ (ε' : ℝ) (a' : ℝ → Fin m → ℝ × ℝ → W), 0 < ε' ∧ ε' ≤ ε ∧
      IsRelFamily I univ ξ (fun _ => b) a' ∧ (∀ u ∈ Icc (0 : ℝ) 1, Q ε' m (a' u)) ∧
      (∀ j', ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a' 0 j' q = a j' q) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ j', ∀ t ∈ Icc (-1 : ℝ) 1,
        a' u j' (0, t) = a j' (0, t) ∧ a' u j' (1, t) = a j' (1, t)) ∧
      IsCollaredAt ξ i (collarMap I x₀ G) c₁ ε' (a' 1) j e ∧
      (∀ u, ∀ j', j' ≠ j → a' u j' = a j') ∧
      (∀ u, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc c 1, endGerm (a j) e q = collarMap I x₀ G q →
        endGerm (a' u j) e q = collarMap I x₀ G q) ∧
      ∀ u, ∀ q : ℝ × ℝ, min ε (1 / 2) ≤ q.1 → endGerm (a' u j) e q = endGerm (a j) e q := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨ε', A, hε', hε'ε, hv, -, hQ', hA0, hend, hA1, -, hfix, hdepth⟩ :=
    hp.isRelFamily_const.exists_blend_slices hQ hξ hG hcc (j := j) (e := e)
      (fun _ _ => hje) hε fun _ _ => hQa
  refine ⟨ε', fun v => Function.update a j (A v 0), hε', hε'ε, hv 0 h0,
    fun v hv' => hQ' v hv' 0 h0, fun j' q hq => ?_, fun v hv' j' t ht => ?_,
    isCollaredAt_update.2 ⟨hend 1 h1 0 h0, hA1 0 h0⟩,
    fun v j' hj => Function.update_of_ne hj _ _, fun v q hq hκ => ?_, fun v q hq => ?_⟩
  · change Function.update a j (A 0 0) j' q = a j' q
    by_cases hj : j' = j
    · subst hj
      rw [Function.update_self, hA0 0 q hq]
    · rw [Function.update_of_ne hj]
  · change Function.update a j (A v 0) j' (0, t) = a j' (0, t) ∧
      Function.update a j (A v 0) j' (1, t) = a j' (1, t)
    by_cases hj : j' = j
    · subst hj
      rw [Function.update_self]
      exact eq_ends_of_endGerm_eq (e := e)
        (fun t ht => (hend v hv' 0 h0 t ht).trans (hje t ht).symm)
        (fun t _ => hdepth v 0 (1, t) ((min_le_right _ _).trans (by norm_num))) t ht
    · rw [Function.update_of_ne hj]
      exact ⟨rfl, rfl⟩
  · change endGerm (Function.update a j (A v 0) j) e q = collarMap I x₀ G q
    rw [Function.update_self]
    exact hfix v 0 q hq hκ
  · change endGerm (Function.update a j (A v 0) j) e q = endGerm (a j) e q
    rw [Function.update_self]
    exact hdepth v 0 q hq

/-- **A family with collared ends.**  Let `Φ` be a function of subsets which is constant along
the families of relative framed links within the background `Q` whose end on the framed point
`ξ i` is collared throughout.  Then `Φ` takes the same value at the two ends of every family
within the background whose first and last links are collared. -/
theorem IsRelFamily.eq_of_isCollaredAt (hQ : IsEndBackground ξ i Q)
    (hξ : IsFramedPoints I univ ξ) {x₀ : W} {c c₁ : ℝ} {G : ℝ × ℝ → E}
    (hG : IsChartCollar I ξ i x₀ c 1 G) (hcc : c < c₁ ∨ c = -1 ∧ c₁ = -1) {M : Type*}
    {Φ : Set W → M}
    (hΦ : ∀ ε : ℝ, 0 < ε → ∀ (n m : ℕ) (b : ℝ → Fin n → ℝ × ℝ → W)
      (a : ℝ → Fin m → ℝ × ℝ → W) (j : Fin m) (e : Bool), IsRelFamily I univ ξ b a →
      (∀ u ∈ Icc (0 : ℝ) 1, Q ε m (a u) ∧ IsCollaredAt ξ i (collarMap I x₀ G) c₁ ε (a u) j e) →
      Φ (bandSet (b 0) ∪ arcSet (a 0)) = Φ (bandSet (b 1) ∪ arcSet (a 1)))
    {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W} (hba : IsRelFamily I univ ξ b a)
    {j : Fin m} {e : Bool} {ε : ℝ} (hε : 0 < ε) (hQa : ∀ u ∈ Icc (0 : ℝ) 1, Q ε m (a u))
    (hc0 : IsCollaredAt ξ i (collarMap I x₀ G) c₁ ε (a 0) j e)
    (hc1 : IsCollaredAt ξ i (collarMap I x₀ G) c₁ ε (a 1) j e) :
    Φ (bandSet (b 0) ∪ arcSet (a 0)) = Φ (bandSet (b 1) ∪ arcSet (a 1)) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨ε', A, hε', -, hv, hu, hQ', hA0, hend, hA1, hAst, -, -⟩ :=
    hba.exists_blend_slices hQ hξ hG hcc (j := j) (e := e)
      (fun u hu => hba.endGerm_zero_eq hξ h0 hu hc0.1) hε hQa
  -- the deformation of a collared member runs through collared links
  have hside : ∀ u ∈ Icc (0 : ℝ) 1, IsCollaredAt ξ i (collarMap I x₀ G) c₁ ε (a u) j e →
      Φ (bandSet (b u) ∪ arcSet (a u)) =
        Φ (bandSet (b u) ∪ arcSet (Function.update (a u) j (A 1 u))) := by
    intro u hu' hc
    have key := hΦ ε' hε' n m (fun _ => b u) (fun v => Function.update (a u) j (A v u)) j e
      (hv u hu') fun v hv' => ⟨hQ' v hv' u hu',
        isCollaredAt_update.2 ⟨hend v hv' u hu', hAst u hu' hc.2 v hv'⟩⟩
    rw [← key]
    congr 2
    refine arcSet_congr fun j' p hp => ?_
    by_cases hj : j' = j
    · subst hj
      rw [Function.update_self, hA0 u p hp]
    · rw [Function.update_of_ne hj]
  have hmid := hΦ ε' hε' n m b (fun u => Function.update (a u) j (A 1 u)) j e hu
    fun u hu' => ⟨hQ' 1 h1 u hu', isCollaredAt_update.2 ⟨hend 1 h1 u hu', hA1 u hu'⟩⟩
  rw [hside 0 h0 hc0, hside 1 h1 hc1]
  exact hmid

variable (I) in
/-- The element `x` is a **collared value** of the function `Φ` at the parametrised link
`(b, a)`: a family of relative framed links within the background `Q`, which begins at `(b, a)`
(with the rectangles `a` on `[0, 1] × [-1, 1]`), ends at a link which is collared at its end on
the framed point `ξ i`, and `Φ` takes the value `x` at this link. -/
def IsCollaredValue (ξ : Fin k → ℝ → W) (i : Fin k) (κ : ℝ × ℝ → W) (c : ℝ)
    (Q : ℝ → ∀ m : ℕ, (Fin m → ℝ × ℝ → W) → Prop) {M : Type*} (Φ : Set W → M)
    (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) (x : M) : Prop :=
  ∃ (ε : ℝ) (b' : ℝ → Fin n → ℝ × ℝ → W) (a' : ℝ → Fin m → ℝ × ℝ → W) (j : Fin m) (e : Bool),
    0 < ε ∧ IsRelFamily I univ ξ b' a' ∧ (∀ u ∈ Icc (0 : ℝ) 1, Q ε m (a' u)) ∧ b' 0 = b ∧
    (∀ j', ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a' 0 j' p = a j' p) ∧
    IsCollaredAt ξ i κ c ε (a' 1) j e ∧ Φ (bandSet (b' 1) ∪ arcSet (a' 1)) = x

/-- Collared values depend only on the rectangles on `[0, 1] × [-1, 1]`. -/
theorem IsCollaredValue.congr {κ : ℝ × ℝ → W} {c : ℝ} {M : Type*} {Φ : Set W → M}
    {b : Fin n → ℝ × ℝ → W} {a a₁ : Fin m → ℝ × ℝ → W} {x : M}
    (h : IsCollaredValue I ξ i κ c Q Φ b a x)
    (ha : ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a₁ j p = a j p) :
    IsCollaredValue I ξ i κ c Q Φ b a₁ x := by
  obtain ⟨ε, b', a', j, e, hε, hfam, hQa, hb, ha', hc, hx⟩ := h
  exact ⟨ε, b', a', j, e, hε, hfam, hQa, hb, fun j' p hp => (ha' j' p hp).trans (ha j' p hp).symm,
    hc, hx⟩

/-- At a collared link within the background the value of `Φ` is a collared value. -/
theorem IsRelLinkParam.isCollaredValue {κ : ℝ × ℝ → W} {c : ℝ} {M : Type*} (Φ : Set W → M)
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} (hp : IsRelLinkParam I univ ξ b a)
    {ε : ℝ} (hε : 0 < ε) (hQa : Q ε m a) {j : Fin m} {e : Bool}
    (hc : IsCollaredAt ξ i κ c ε a j e) :
    IsCollaredValue I ξ i κ c Q Φ b a (Φ (bandSet b ∪ arcSet a)) :=
  ⟨ε, fun _ => b, fun _ => a, j, e, hε, hp.isRelFamily_const, fun _ _ => hQa, rfl,
    fun _ _ _ => rfl, hc, rfl⟩

/-- A collared value at the end of a family within the background is a collared value at its
beginning. -/
theorem IsRelFamily.isCollaredValue_zero (hQ : IsEndBackground ξ i Q) {κ : ℝ × ℝ → W} {c : ℝ}
    {M : Type*} {Φ : Set W → M} {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W}
    (hba : IsRelFamily I univ ξ b a) {ε : ℝ} (hε : 0 < ε)
    (hQa : ∀ u ∈ Icc (0 : ℝ) 1, Q ε m (a u)) {x : M}
    (hx : IsCollaredValue I ξ i κ c Q Φ (b 1) (a 1) x) :
    IsCollaredValue I ξ i κ c Q Φ (b 0) (a 0) x := by
  obtain ⟨ε₁, b', a', j, e, hε₁, hfam, hQa', hb, ha', hc, hx⟩ := hx
  refine ⟨min ε ε₁, KRel.timeConcat b b', KRel.timeConcat a a', j, e, lt_min hε hε₁,
    hba.trans hfam hb.symm fun j' p hp => (ha' j' p hp).symm, fun u _ => ?_,
    KRel.timeConcat_zero b b', fun j' p _ => by rw [KRel.timeConcat_zero], ?_, ?_⟩
  · exact KRel.timeConcat_mem (P := fun a => Q (min ε ε₁) m a)
      (fun u hu => hQ.mono (min_le_left _ _) (hQa u hu))
      (fun u hu => hQ.mono (min_le_right _ _) (hQa' u hu)) u
  · rw [KRel.timeConcat_one]
    exact hc.mono (min_le_right _ _)
  · rw [KRel.timeConcat_one, KRel.timeConcat_one]
    exact hx

/-- **Every parametrised link within the background has a collared value.** -/
theorem IsRelLinkParam.exists_isCollaredValue (hQ : IsEndBackground ξ i Q)
    (hξ : IsFramedPoints I univ ξ) {x₀ : W} {c c₁ : ℝ} {G : ℝ × ℝ → E}
    (hG : IsChartCollar I ξ i x₀ c 1 G) (hcc : c < c₁ ∨ c = -1 ∧ c₁ = -1) {M : Type*}
    (Φ : Set W → M)
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} (hp : IsRelLinkParam I univ ξ b a)
    {ε : ℝ} (hε : 0 < ε) (hQa : Q ε m a) :
    ∃ x, IsCollaredValue I ξ i (collarMap I x₀ G) c₁ Q Φ b a x := by
  obtain ⟨j, e, hje⟩ := hp.exists_endGerm_eq hξ i
  obtain ⟨ε', a', hε', -, hfam, hQa', ha0, -, hc, -⟩ :=
    hp.exists_family_isCollaredAt hQ hξ hG hcc hje hε hQa
  exact ⟨_, ε', fun _ => b, a', j, e, hε', hfam, hQa', rfl, ha0, hc, rfl⟩

/-- **A parametrised link has at most one collared value**, for a function `Φ` of subsets which
is constant along the families of relative framed links within the background whose end on the
framed point `ξ i` is collared throughout. -/
theorem IsCollaredValue.unique (hQ : IsEndBackground ξ i Q) (hξ : IsFramedPoints I univ ξ)
    {x₀ : W} {c c₁ : ℝ} {G : ℝ × ℝ → E} (hG : IsChartCollar I ξ i x₀ c 1 G)
    (hcc : c < c₁ ∨ c = -1 ∧ c₁ = -1) {M : Type*} {Φ : Set W → M}
    (hΦ : ∀ ε : ℝ, 0 < ε → ∀ (n m : ℕ) (b : ℝ → Fin n → ℝ × ℝ → W)
      (a : ℝ → Fin m → ℝ × ℝ → W) (j : Fin m) (e : Bool), IsRelFamily I univ ξ b a →
      (∀ u ∈ Icc (0 : ℝ) 1, Q ε m (a u) ∧ IsCollaredAt ξ i (collarMap I x₀ G) c₁ ε (a u) j e) →
      Φ (bandSet (b 0) ∪ arcSet (a 0)) = Φ (bandSet (b 1) ∪ arcSet (a 1)))
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {x x' : M}
    (h : IsCollaredValue I ξ i (collarMap I x₀ G) c₁ Q Φ b a x)
    (h' : IsCollaredValue I ξ i (collarMap I x₀ G) c₁ Q Φ b a x') : x = x' := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ht0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmem : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨h0, ht0⟩
  obtain ⟨ε, b₁, a₁, j, e, hε, hfam, hQa, hb, ha, hc, rfl⟩ := h
  obtain ⟨ε', b₂, a₂, j', e', hε', hfam', hQa', hb', ha', hc', rfl⟩ := h'
  -- the two families are collared at the same end
  obtain ⟨rfl, rfl⟩ : j = j' ∧ e = e' := by
    refine (hfam.2.2 0 h0).end_unique ?_
    have e1 : endGerm (a₁ 0 j) e (0, 0) = ξ i 0 := hfam.endGerm_zero_eq hξ h1 h0 hc.1 0 ht0
    have e2 : endGerm (a₂ 0 j') e' (0, 0) = ξ i 0 :=
      hfam'.endGerm_zero_eq hξ h1 h0 hc'.1 0 ht0
    have e3 : endGerm (a₁ 0 j') e' (0, 0) = endGerm (a₂ 0 j') e' (0, 0) := by
      rw [endGerm_apply, endGerm_apply, ha j' _ (endFlip_mem hmem),
        ha' j' _ (endFlip_mem hmem)]
    exact e1.trans (e2.symm.trans e3.symm)
  -- the first family backwards, then the second
  have hcat := hfam.symm.trans hfam' (by rw [sub_self, hb, hb'])
    fun j' p hp => by rw [sub_self, ha j' p hp, ha' j' p hp]
  have key := hcat.eq_of_isCollaredAt hQ hξ hG hcc hΦ (j := j) (e := e) (lt_min hε hε')
    (fun u _ => KRel.timeConcat_mem (P := fun a => Q (min ε ε') m a)
      (fun u hu => hQ.mono (min_le_left _ _) (hQa _ ⟨by linarith [hu.2], by linarith [hu.1]⟩))
      (fun u hu => hQ.mono (min_le_right _ _) (hQa' u hu)) u)
    (by rw [KRel.timeConcat_zero, sub_zero]; exact hc.mono (min_le_left _ _))
    (by rw [KRel.timeConcat_one]; exact hc'.mono (min_le_right _ _))
  rw [KRel.timeConcat_zero, KRel.timeConcat_zero, KRel.timeConcat_one, KRel.timeConcat_one,
    sub_zero] at key
  exact key

/-- **The function of parametrised links given by a function of collared links.**  Let `Q` be a
background for the framed point `ξ i`, let `G` be a collar of the piece `[c, 1]` of `ξ i` and
`c < c₁` (or `c = c₁ = -1`, the whole framed point), and let `Φ` be a function of subsets
which is constant along the families of relative framed links within the background whose end
on `ξ i` is collared over `[c₁, 1]` throughout.
Then there is a function `Ψ` of parametrisations which takes the same value at the two ends of
every family of relative framed links within the background (whatever the rectangles are off
`[0, 1] × [-1, 1]`), and which at every collared parametrised link within the background is the
value of `Φ` at its set. -/
theorem exists_collaredValue (hQ : IsEndBackground ξ i Q) (hξ : IsFramedPoints I univ ξ)
    {x₀ : W} {c c₁ : ℝ} {G : ℝ × ℝ → E} (hG : IsChartCollar I ξ i x₀ c 1 G)
    (hcc : c < c₁ ∨ c = -1 ∧ c₁ = -1) {M : Type*} (Φ : Set W → M)
    (hΦ : ∀ ε : ℝ, 0 < ε → ∀ (n m : ℕ) (b : ℝ → Fin n → ℝ × ℝ → W)
      (a : ℝ → Fin m → ℝ × ℝ → W) (j : Fin m) (e : Bool), IsRelFamily I univ ξ b a →
      (∀ u ∈ Icc (0 : ℝ) 1, Q ε m (a u) ∧ IsCollaredAt ξ i (collarMap I x₀ G) c₁ ε (a u) j e) →
      Φ (bandSet (b 0) ∪ arcSet (a 0)) = Φ (bandSet (b 1) ∪ arcSet (a 1))) :
    ∃ Ψ : ∀ n m : ℕ, (Fin n → ℝ × ℝ → W) → (Fin m → ℝ × ℝ → W) → M,
      (∀ ε : ℝ, 0 < ε → ∀ (n m : ℕ) (b : ℝ → Fin n → ℝ × ℝ → W) (a : ℝ → Fin m → ℝ × ℝ → W),
        IsRelFamily I univ ξ b a → (∀ u ∈ Icc (0 : ℝ) 1, Q ε m (a u)) →
        ∀ a₀ a₁ : Fin m → ℝ × ℝ → W,
          (∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a₀ j p = a 0 j p) →
          (∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, a₁ j p = a 1 j p) →
          Ψ n m (b 0) a₀ = Ψ n m (b 1) a₁) ∧
      ∀ ε : ℝ, 0 < ε → ∀ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W)
        (j : Fin m) (e : Bool), IsRelLinkParam I univ ξ b a → Q ε m a →
        IsCollaredAt ξ i (collarMap I x₀ G) c₁ ε a j e →
        Ψ n m b a = Φ (bandSet b ∪ arcSet a) := by
  classical
  have hΨ : ∀ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) (x : M),
      IsCollaredValue I ξ i (collarMap I x₀ G) c₁ Q Φ b a x →
      (if h : ∃ x, IsCollaredValue I ξ i (collarMap I x₀ G) c₁ Q Φ b a x then h.choose
        else Φ ∅) = x := by
    intro n m b a x hx
    rw [dif_pos ⟨x, hx⟩]
    exact (Exists.choose_spec ⟨x, hx⟩ :
      IsCollaredValue I ξ i (collarMap I x₀ G) c₁ Q Φ b a _).unique hQ hξ hG hcc hΦ hx
  refine ⟨fun n m b a => if h : ∃ x, IsCollaredValue I ξ i (collarMap I x₀ G) c₁ Q Φ b a x
    then h.choose else Φ ∅, fun ε hε n m b a hba hQa a₀ a₁ ha₀ ha₁ => ?_,
    fun ε hε n m b a j e hp hQa hc => hΨ n m b a _ (hp.isCollaredValue Φ hε hQa hc)⟩
  obtain ⟨x, hx⟩ := (hba.2.2 1 ⟨zero_le_one, le_rfl⟩).exists_isCollaredValue hQ hξ hG hcc Φ hε
    (hQa 1 ⟨zero_le_one, le_rfl⟩)
  exact (hΨ n m (b 0) a₀ x ((hba.isCollaredValue_zero hQ hε hQa hx).congr ha₀)).trans
    (hΨ n m (b 1) a₁ x (hx.congr ha₁)).symm

end Skein
