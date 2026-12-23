/-
The blend theorem for relative links of the cylinder.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Blend
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.EndBlend.Convex
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.EndBlend.EndFamily
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.EndBlend.Separation
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.EndBlendLocal

/-!
# The blend theorem

For a family of relative links of the cylinder whose framed points lie on the lateral surface,
all sufficiently fine blends of the rectangles with the cones over their ends are again
parametrisations of relative links, at every stage of the blend and every time of the family
(`Skein.RelKauffmanCylinder.exists_isRelLinkParam_endBlend`).

Each rectangle, read from one of its ends, extends to a smooth family on the plane
(`exists_endFamily`), to which the local analysis of the blend near an end applies
(`exists_endBlend_local`): up to a fixed depth the blend is an immersion and injective, and it
stays within a distance proportional to the depth of the blend from the end arc.  The end arcs
keep a uniform distance from the annuli, the other rectangles and the rest of their own
rectangle (`exists_separation`), so that fine blends meet nothing new; they stay in the cylinder
by convexity (`endBlend_mem_cyl`).
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

/-- A positive function on a finite type is bounded above by a positive constant. -/
theorem exists_pos_ge_of_finite {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, f i ≤ C := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun i => (hι.false i).elim⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_max f
    exact ⟨f i₀, hf i₀, hi₀⟩

/-- The coordinates of a point of the rectangle read from the end `e`: from the end `s = 0` the
point itself, from the end `s = 1` the point `(1 - s, -t)`. -/
def endCoords (e : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  if e then (1 - p.1, -p.2) else p

/-- The first coordinate read from an end is the depth from that end. -/
theorem endCoords_fst (e : Bool) (p : ℝ × ℝ) :
    (endCoords e p).1 = if e then 1 - p.1 else p.1 := by
  cases e <;> rfl

/-- A rectangle read from one of its ends is the rectangle at the coordinates read from that
end. -/
theorem endGerm_eq {m : ℕ} (a : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (j : Fin m) (e : Bool)
    (p : ℝ × ℝ) : endGerm a j e p = a j (endCoords e p) := by
  cases e <;> rfl

/-- Reading the coordinates from an end twice gives the point back. -/
theorem endCoords_endCoords (e : Bool) (p : ℝ × ℝ) : endCoords e (endCoords e p) = p := by
  cases e
  · rfl
  · change (1 - (1 - p.1), -(-p.2)) = p
    rw [sub_sub_cancel, neg_neg]

/-- A point of one end of the rectangle is at depth `1` from the other end. -/
theorem endCoords_endCoords_zero_fst {e e' : Bool} (h : e' ≠ e) (θ : ℝ) :
    (endCoords e (endCoords e' ((0 : ℝ), θ))).1 = 1 := by
  cases e <;> cases e' <;> simp_all [endCoords]

/-- The coordinates read from an end of a point of the rectangle are a point of the
rectangle. -/
theorem endCoords_mem {e : Bool} {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    endCoords e p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
  cases e
  · exact hp
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
    exact ⟨⟨by change 0 ≤ 1 - p.1; linarith, by change 1 - p.1 ≤ 1; linarith⟩,
      by change -1 ≤ -p.2; linarith, by change -p.2 ≤ 1; linarith⟩

/-- Reading the coordinates from an end is an affine map with an injective linear part. -/
theorem exists_hasFDerivAt_endCoords (e : Bool) :
    ∃ A : ℝ × ℝ →L[ℝ] ℝ × ℝ, Function.Injective A ∧ ∀ p, HasFDerivAt (endCoords e) A p := by
  cases e
  · exact ⟨ContinuousLinearMap.id ℝ (ℝ × ℝ), Function.injective_id, fun p => hasFDerivAt_id p⟩
  · refine ⟨-ContinuousLinearMap.id ℝ (ℝ × ℝ), neg_injective, fun p => ?_⟩
    have h : endCoords true = fun q : ℝ × ℝ => ((1 : ℝ), (0 : ℝ)) - q := by
      funext q
      exact Prod.ext (by simp [endCoords]) (by simp [endCoords])
    rw [h]
    exact (hasFDerivAt_id p).const_sub _

/-- A map of the rectangle that near a point, read from an end, is a map with injective
differential there has injective differential within the rectangle at that point. -/
theorem injective_fderivWithin_of_eq_comp_endCoords {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G B : ℝ × ℝ → E} (e : Bool) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (hp2 : (endCoords e p).1 < 1 / 2)
    (hG : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, (endCoords e q).1 ≤ 1 / 2 →
      G q = B (endCoords e q))
    (hB : DifferentiableAt ℝ B (endCoords e p))
    (hinj : Function.Injective (fderiv ℝ B (endCoords e p))) :
    Function.Injective (fderivWithin ℝ G (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p) := by
  obtain ⟨A, hA, hAd⟩ := exists_hasFDerivAt_endCoords e
  have hcont : Continuous (endCoords e) :=
    continuous_iff_continuousAt.2 fun q => (hAd q).continuousAt
  have hopen : IsOpen {q : ℝ × ℝ | (endCoords e q).1 < 1 / 2} :=
    isOpen_lt (continuous_fst.comp hcont) continuous_const
  have hev : G =ᶠ[𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1] p] (B ∘ endCoords e) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hp2)]
      with q hq hq2
    exact hG q hq (le_of_lt hq2)
  have huniq : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))
  have hd : HasFDerivAt (B ∘ endCoords e) ((fderiv ℝ B (endCoords e p)).comp A) p :=
    hB.hasFDerivAt.comp p (hAd p)
  rw [hev.fderivWithin_eq (hG p hp (le_of_lt hp2)), hd.hasFDerivWithinAt.fderivWithin (huniq p hp)]
  exact hinj.comp hA

/-- Two maps that agree on a strip `c₁ ≤ s ≤ c₂` have the same differential within any set at
the points of the set in the open strip. -/
theorem fderivWithin_eq_of_eq_on_strip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G A : ℝ × ℝ → E} {c₁ c₂ : ℝ} (s : Set (ℝ × ℝ)) {p : ℝ × ℝ} (h1 : c₁ < p.1)
    (h2 : p.1 < c₂) (hG : ∀ q : ℝ × ℝ, c₁ ≤ q.1 → q.1 ≤ c₂ → G q = A q) :
    fderivWithin ℝ G s p = fderivWithin ℝ A s p := by
  have hopen : IsOpen {q : ℝ × ℝ | c₁ < q.1 ∧ q.1 < c₂} :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)
  have hev : G =ᶠ[𝓝[s] p] A := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds ⟨h1, h2⟩)] with q hq
    exact hG q hq.1.le hq.2.le
  exact hev.fderivWithin_eq (hG p h1.le h2.le)

/-- The blend of a rectangle read from the end `e`, at the points whose first coordinate read
from that end is at most `1/2`: the blend with the cone over that end of any map `F` that agrees
with the rectangle read from the end `e`. -/
theorem endBlend_eq_local {a : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {χ : ℝ → ℝ} {δ X ε : ℝ} (τ : ℝ)
    (hχ : IsProfile δ X χ) (hε : 0 < ε) (hεX : ε * X ≤ 1 / 2) (e : Bool)
    {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hF : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F q = a (endCoords e q)) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (hp2 : (endCoords e p).1 ≤ 1 / 2) :
    endBlend χ ε a τ p = F (endCoords e p) + τ • (χ ((endCoords e p).1 / ε) •
      (ctr + (1 - (endCoords e p).1) • (F (0, (endCoords e p).2) - ctr) - F (endCoords e p))) := by
  have hq := endCoords_mem (e := e) hp
  have h0 : ((0 : ℝ), (endCoords e p).2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨⟨le_rfl, zero_le_one⟩, hq.2⟩
  rw [hF _ hq, hF _ h0, endCoords_endCoords]
  cases e
  · exact endBlend_of_le_half hχ hε hεX a τ hp2
  · have hp3 : 1 / 2 ≤ p.1 := by
      have h3 : 1 - p.1 ≤ 1 / 2 := hp2
      linarith
    rw [endBlend_of_half_le hχ hε hεX a τ hp3]
    have h4 : endCoords true ((0 : ℝ), (endCoords true p).2) = (1, p.2) := by
      change (1 - (0 : ℝ), -(-p.2)) = (1, p.2)
      rw [sub_zero, neg_neg]
    rw [h4]
    rfl

/-- **The blend theorem.**  For a family of relative links of the cylinder (the family of
a `Directed.RelBandIsotopic`, or a constant one) there is `δ > 0` such that for every profile of
rate `δ` all sufficiently fine blends, at every stage `τ ∈ [0, 1]` and every time `u ∈ [0, 1]`, are
again parametrisations of relative links. -/
theorem exists_isRelLinkParam_endBlend {k n m : ℕ} (ξ : Fin k → ℝ → E3)
    (hξ : IsFramedPoints 𝓘(ℝ, E3) cyl ξ)
    (hside : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t 0 ^ 2 + ξ i t 1 ^ 2 = 1)
    (b : ℝ → Fin n → ℝ × ℝ → E3) (a : ℝ → Fin m → ℝ × ℝ → E3) (h : IsRelFamily ξ b a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (X : ℝ) (χ : ℝ → ℝ), IsProfile δ X χ → ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
        IsRelLinkParam 𝓘(ℝ, E3) cyl ξ (b u) (fun j => endBlend χ ε (a u j) τ) := by
  -- the end families, their constants, and the separation of the end arcs
  choose F hF hFeq' harc himm hcov using fun je : Fin m × Bool =>
    exists_endFamily ξ hξ hside b a h je.1 je.2
  have hFeq : ∀ (j : Fin m) (e : Bool) (u : ℝ), ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      F (j, e) (u, q) = endGerm (a u) j e q := fun j e => hFeq' (j, e)
  choose δ' hδ' S' hS' C' hC' hloc using fun je : Fin m × Bool =>
    exists_endBlend_local (F je) (hF je) ctr (harc je) (himm je) (hcov je)
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_of_finite δ' hδ'
  obtain ⟨S₀, hS₀, hS₀le⟩ := exists_pos_le_of_finite S' hS'
  obtain ⟨C, hC, hCle⟩ := exists_pos_ge_of_finite C' hC'
  obtain ⟨S₁, hS₁, hS₁le, hS₁4⟩ : ∃ S₁ : ℝ, 0 < S₁ ∧ S₁ ≤ S₀ ∧ S₁ ≤ 1 / 4 :=
    ⟨min S₀ (1 / 4), lt_min hS₀ (by norm_num), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨d, hd, hsep⟩ := exists_separation ξ b a h hS₁
  refine ⟨δ, hδ, fun X χ hχ => ?_⟩
  have hX : 1 < X := hχ.one_lt
  have hX0 : 0 < X := zero_lt_one.trans hX
  refine ⟨min (S₁ / X) (d / (4 * C * X)),
    lt_min (div_pos hS₁ hX0) (div_pos hd (by positivity)), ?_⟩
  intro ε hε τ hτ u hu
  have hε0 : 0 < ε := hε.1
  have hεS : ε * X ≤ S₁ := by
    have h1 := hε.2.trans (min_le_left _ _)
    rwa [le_div_iff₀ hX0] at h1
  have hεd : C * (ε * X) < d / 2 := by
    have h1 := hε.2.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hεX : ε * X ≤ 1 / 2 := by linarith
  have L := fun je : Fin m × Bool => hloc je χ hχ.contDiff hχ.mem hχ.anti
    (fun x => (neg_le_neg (hδle je)).trans (hχ.slow x)) ε hε0 τ hτ u hu
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h.2.2 u hu
  -- the blend near the end `e` of the rectangle `j`
  have loc : ∀ (j : Fin m) (e : Bool), ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      (endCoords e p).1 ≤ 1 / 2 →
      endBlend χ ε (a u j) τ p = F (j, e) (u, endCoords e p) +
        τ • (χ ((endCoords e p).1 / ε) • (ctr + (1 - (endCoords e p).1) •
          (F (j, e) (u, 0, (endCoords e p).2) - ctr) - F (j, e) (u, endCoords e p))) := by
    intro j e p hp hp2
    exact endBlend_eq_local τ hχ hε0 hεX e (F := fun q => F (j, e) (u, q))
      (fun q hq => (hFeq j e u q hq).trans (endGerm_eq _ _ _ _)) hp hp2
  -- the blend away from the ends
  have mid : ∀ (j : Fin m) (p : ℝ × ℝ), ε * X ≤ p.1 → p.1 ≤ 1 - ε * X →
      endBlend χ ε (a u j) τ p = a u j p := fun j p h1 h2 =>
    endBlend_of_mem_middle hχ hε0 (a u j) τ h1 h2
  -- a blended point is near the end arc
  have near : ∀ (j : Fin m) (e : Bool), ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      (endCoords e p).1 ≤ ε * X →
      dist (endBlend χ ε (a u j) τ p) (endGerm (a u) j e (0, (endCoords e p).2)) < d / 2 := by
    intro j e p hp hp2
    have hq := endCoords_mem (e := e) hp
    have h0 : ((0 : ℝ), (endCoords e p).2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨⟨le_rfl, zero_le_one⟩, hq.2⟩
    rw [loc j e p hp (hp2.trans hεX), ← hFeq j e u _ h0, dist_eq_norm]
    have h3 := (L (j, e)).2.2 (endCoords e p).1 hq.1 (endCoords e p).2 hq.2
    calc _ ≤ C' (j, e) * (endCoords e p).1 := h3
      _ ≤ C * (ε * X) := mul_le_mul (hCle _) hp2 hq.1.1 hC.le
      _ < d / 2 := hεd
  -- a point blended at an end meets no other point
  have key : ∀ (j j' : Fin m) (e : Bool), ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ∀ p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, (endCoords e p).1 ≤ ε * X →
      endBlend χ ε (a u j) τ p = endBlend χ ε (a u j') τ p' → j = j' ∧ p = p' := by
    intro j j' e p hp p' hp' hz heq
    have hq := endCoords_mem (e := e) hp
    have hq' := endCoords_mem (e := e) hp'
    have hnear := near j e p hp hz
    obtain ⟨-, hsepa⟩ := hsep u hu j e (endCoords e p).2 hq.2
    by_cases hsame : j' = j ∧ (endCoords e p').1 ≤ S₁
    · obtain ⟨rfl, hz'⟩ := hsame
      refine ⟨rfl, ?_⟩
      rw [loc j' e p hp (by linarith), loc j' e p' hp' (by linarith)] at heq
      have h10 := (L (j', e)).2.1 (endCoords e p).1 ⟨hq.1.1, by linarith [hS₀le (j', e)]⟩
        (endCoords e p).2 hq.2 (endCoords e p').1 ⟨hq'.1.1, by linarith [hS₀le (j', e)]⟩
        (endCoords e p').2 hq'.2 heq
      have h11 : endCoords e p = endCoords e p' := Prod.ext h10.1 h10.2
      have h12 := congrArg (endCoords e) h11
      rwa [endCoords_endCoords, endCoords_endCoords] at h12
    · exfalso
      have hfar : j' ≠ j ∨ S₁ ≤ (if e then 1 - p'.1 else p'.1) := by
        by_cases hj : j' = j
        · right
          rw [← endCoords_fst]
          exact (not_le.1 fun hle => hsame ⟨hj, hle⟩).le
        · exact Or.inl hj
      have hd' : d / 2 < dist (endBlend χ ε (a u j') τ p')
          (endGerm (a u) j e (0, (endCoords e p).2)) := by
        by_cases hz' : ∃ e', (endCoords e' p').1 ≤ ε * X
        · obtain ⟨e', hz'⟩ := hz'
          have hq'' := endCoords_mem (e := e') hp'
          have hnear' := near j' e' p' hp' hz'
          have h0 : endCoords e' ((0 : ℝ), (endCoords e' p').2) ∈
              Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
            endCoords_mem ⟨⟨le_rfl, zero_le_one⟩, hq''.2⟩
          have hfar' : j' ≠ j ∨ S₁ ≤ (if e then
              1 - (endCoords e' ((0 : ℝ), (endCoords e' p').2)).1
              else (endCoords e' ((0 : ℝ), (endCoords e' p').2)).1) := by
            by_cases hj : j' = j
            · right
              have hee : e' ≠ e := by
                rintro rfl
                exact hsame ⟨hj, hz'.trans hεS⟩
              rw [← endCoords_fst, endCoords_endCoords_zero_fst hee]
              linarith
            · exact Or.inl hj
          have h13 : d ≤ dist (endGerm (a u) j' e' (0, (endCoords e' p').2))
              (endGerm (a u) j e (0, (endCoords e p).2)) := by
            rw [endGerm_eq (a u) j' e']
            exact hsepa j' _ h0 hfar'
          have htri := dist_triangle_left (endGerm (a u) j' e' (0, (endCoords e' p').2))
            (endGerm (a u) j e (0, (endCoords e p).2)) (endBlend χ ε (a u j') τ p')
          linarith
        · have h14 : ε * X < p'.1 := not_le.1 fun hle => hz' ⟨false, hle⟩
          have h15 : ε * X < 1 - p'.1 := not_le.1 fun hle => hz' ⟨true, hle⟩
          rw [mid j' p' h14.le (by linarith)]
          exact lt_of_lt_of_le (by linarith) (hsepa j' p' hp' hfar)
      rw [heq] at hnear
      linarith
  refine ⟨h1, h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- smoothness
    intro j
    rw [contMDiffOn_iff_contDiffOn]
    have h16 := contDiffOn_endBlend hχ.contDiff ε (a := fun u' => a u' j) (h.2.1 j)
      (T := fun _ => τ) contDiff_const
    exact h16.comp (contDiff_prodMk_right u).contDiffOn fun q hq => ⟨mem_univ _, hq⟩
  · -- immersion
    intro j p hp
    have h4' := h4 j p hp
    rw [mfderivWithin_eq_fderivWithin] at h4' ⊢
    by_cases hz : ∃ e, (endCoords e p).1 ≤ S₁
    · obtain ⟨e, hz⟩ := hz
      have hq := endCoords_mem (e := e) hp
      refine injective_fderivWithin_of_eq_comp_endCoords e hp (by linarith)
        (B := fun q : ℝ × ℝ => F (j, e) (u, q) + τ • (χ (q.1 / ε) •
          (ctr + (1 - q.1) • (F (j, e) (u, 0, q.2) - ctr) - F (j, e) (u, q))))
        (fun q hq hq2 => loc j e q hq hq2) ?_ ?_
      · have hF1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => F (j, e) (u, q)) :=
          (hF (j, e)).comp (contDiff_prodMk_right u)
        have hF2 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => F (j, e) (u, 0, q.2)) :=
          (hF (j, e)).comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_snd))
        have hχ1 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => χ (q.1 / ε)) :=
          hχ.contDiff.comp (contDiff_fst.div_const ε)
        have hc : ContDiff ℝ ∞
            (fun q : ℝ × ℝ => ctr + (1 - q.1) • (F (j, e) (u, 0, q.2) - ctr)) :=
          contDiff_const.add ((contDiff_const.sub contDiff_fst).smul (hF2.sub contDiff_const))
        have hB : ContDiff ℝ ∞ (fun q : ℝ × ℝ => F (j, e) (u, q) + τ • (χ (q.1 / ε) •
            (ctr + (1 - q.1) • (F (j, e) (u, 0, q.2) - ctr) - F (j, e) (u, q)))) :=
          hF1.add ((hχ1.smul (hc.sub hF1)).const_smul τ)
        exact (hB.differentiable (by simp)).differentiableAt
      · exact (L (j, e)).1 (endCoords e p).1 ⟨hq.1.1, hz.trans (hS₁le.trans (hS₀le _))⟩
          (endCoords e p).2 hq.2
    · have h14 : S₁ < p.1 := not_le.1 fun hle => hz ⟨false, hle⟩
      have h15 : S₁ < 1 - p.1 := not_le.1 fun hle => hz ⟨true, hle⟩
      rw [fderivWithin_eq_of_eq_on_strip (c₁ := ε * X) (c₂ := 1 - ε * X) _ (by linarith)
        (by linarith) (mid j)]
      exact h4'
  · -- injectivity
    intro j j' p hp p' hp' heq
    by_cases hz : ∃ e, (endCoords e p).1 ≤ ε * X
    · obtain ⟨e, hz⟩ := hz
      exact key j j' e p hp p' hp' hz heq
    by_cases hz' : ∃ e, (endCoords e p').1 ≤ ε * X
    · obtain ⟨e, hz'⟩ := hz'
      have h17 := key j' j e p' hp' p hp hz' heq.symm
      exact ⟨h17.1.symm, h17.2.symm⟩
    have h14 : ε * X < p.1 := not_le.1 fun hle => hz ⟨false, hle⟩
    have h15 : ε * X < 1 - p.1 := not_le.1 fun hle => hz ⟨true, hle⟩
    have h14' : ε * X < p'.1 := not_le.1 fun hle => hz' ⟨false, hle⟩
    have h15' : ε * X < 1 - p'.1 := not_le.1 fun hle => hz' ⟨true, hle⟩
    change endBlend χ ε (a u j) τ p = endBlend χ ε (a u j') τ p' at heq
    rw [mid j p h14.le (by linarith), mid j' p' h14'.le (by linarith)] at heq
    exact h5 j j' p hp p' hp' heq
  · -- the annuli do not meet the blended rectangles
    intro i j s t ht p hp hbeq
    change b u i (s, t) = endBlend χ ε (a u j) τ p at hbeq
    by_cases hz : ∃ e, (endCoords e p).1 ≤ ε * X
    · obtain ⟨e, hz⟩ := hz
      have hq := endCoords_mem (e := e) hp
      have hnear := near j e p hp hz
      have h18 := (hsep u hu j e (endCoords e p).2 hq.2).1 i s t ht
      rw [hbeq] at h18
      linarith
    · have h14 : ε * X < p.1 := not_le.1 fun hle => hz ⟨false, hle⟩
      have h15 : ε * X < 1 - p.1 := not_le.1 fun hle => hz ⟨true, hle⟩
      rw [mid j p h14.le (by linarith)] at hbeq
      exact h6 i j s t ht p hp hbeq
  · -- the blended rectangles lie in the cylinder and meet its boundary in their ends
    exact fun j => endBlend_mem_cyl (h7 j) hχ.mem hχ.zero hε0 hεX hτ
  · -- the ends
    intro j
    obtain ⟨i, i', hii⟩ := h8 j
    refine ⟨i, i', fun t ht => ?_⟩
    change endBlend χ ε (a u j) τ (0, t) = _ ∧ endBlend χ ε (a u j) τ (1, t) = _
    rw [endBlend_left hχ hε0 hεX, endBlend_right hχ hε0 hεX]
    exact hii t ht
  · intro i
    obtain ⟨j, hj⟩ := h9 i
    refine ⟨j, ?_⟩
    change endBlend χ ε (a u j) τ (0, 0) = _ ∨ endBlend χ ε (a u j) τ (1, 0) = _
    rw [endBlend_left hχ hε0 hεX, endBlend_right hχ hε0 hεX]
    exact hj

end RelKauffmanCylinder

end Skein
