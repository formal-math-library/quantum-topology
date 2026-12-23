/-
A collared smooth family of tangles can be replaced by a family with the same ends all of whose
defects and heights are generic; a tangle with vertical ends is fixed-end isotopic to a tangle
in Morse position.
-/
import Canon.Lemmas.Tangle.GenericFamily
import Canon.Lemmas.Tangle.MorseTimes
import Canon.Lemmas.Tangle.CollaredFamily

/-!
# Families of tangles with generic heights

Let `F` be a smooth family of tangles with fixed end points and with collars, constant before
the time `0` and after the time `1`, whose members `F 0` and `F 1` are in Morse position.  As in
`Canon.Lemmas.Tangle.GenericFamily` the family is perturbed away from the collars, and for
almost every small perturbation the new family has, at every time between `0` and `1`, only
nondegenerate defects of the projection and generic heights
(`TangleB.exists_morse_generic_family`; `TangleB.exists_generic_heights_family` asks nothing of the
ends and concludes at the times strictly between `0` and `1`).  Applied to a constant family,
this puts a single tangle with vertical ends into Morse position by a fixed-end isotopy
(`TangleB.exists_fixedEndIsotopic_isMorseAt`).

The new point is that the critical points of the height of the perturbed family are not damped
either: a point at a height near the top or the bottom face lies on the vertical part of an arc,
where the height is not critical.
-/

open Set Filter Topology Reidemeister.Smooth MeasureTheory
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

section Nodes

variable {S D : ℕ} {p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)} {F G : ℝ → TangleB a c}

/-- **Critical points of the height are not damped.**  Let `G` be the perturbation of a collared
smooth family `F`, for the cut-off function of a box that contains all points of the family at
the heights away from the collars.  Then the cut-off function does not vanish at the points of
`F` that correspond to the critical points of the height of the projection of `G`. -/
theorem IsPertFamily.boxCut_ne_zero_of_deriv_snd_eq_zero {m ζ η : ℝ}
    (h : IsPertFamily S D (boxCut m ζ (F 0).width (F 0).height) p F G)
    (hF : IsSmoothFamily F) (hcol : IsCollared F η (2 * ζ))
    (hmargin : ∀ u k, ∀ t ∈ familyDomain k,
      m < (familyCurve F k u t).1 ∧ (familyCurve F k u t).1 < (F 0).width - m ∧
        -1 + m < (familyCurve F k u t).2.1 ∧ (familyCurve F k u t).2.1 < 1 - m)
    {u : ℝ} {k : Fin a ⊕ Fin c} {t : ℝ} (ht : t ∈ familyDomain k)
    (hs : (deriv (projCurve G k u) t).2 = 0) :
    boxCut m ζ (F 0).width (F 0).height (familyCurve F k u t) ≠ 0 := by
  intro h0
  obtain ⟨hη, hη2, hζ2, hbot, htop, hmid, hcirc⟩ := hcol
  have hζ : 0 < ζ := by linarith
  have hheight : (F u).height = (F 0).height := hF.height_eq u 0
  set q := familyCurve F k u t with hq
  -- the point lies at a height near the top or the bottom face
  have hz : q.2.2 ≤ ζ ∨ (F 0).height - ζ ≤ q.2.2 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2, h3, h4⟩ := hmargin u k t ht
    exact boxCut_ne_zero_iff.2 ⟨⟨h1, h2⟩, ⟨h3, h4⟩, hcon.1, hcon.2⟩ h0
  -- so it lies on the vertical part of an arc
  have hvert : (deriv (familyCurve F k u) t).1 = 0 ∧ (deriv (familyCurve F k u) t).2.1 = 0 := by
    cases k with
    | inl i =>
      have ht' : t ∈ Icc (0 : ℝ) 1 := ht
      have hd : Differentiable ℝ ((F u).arc i) := ((F u).arc_contDiff i).differentiable (by simp)
      by_cases h1 : t ≤ η
      · exact deriv_vertical_of_forall hd hη (hbot u i) ⟨ht'.1, h1⟩
      · by_cases h2 : 1 - η ≤ t
        · exact deriv_vertical_of_forall hd (by linarith : 1 - η < 1) (htop u i) ⟨h2, ht'.2⟩
        · push Not at h1 h2
          have h3 := hmid u i t ⟨h1.le, h2.le⟩
          rw [hheight] at h3
          have h4 : q.2.2 = ((F u).arc i t).2.2 := rfl
          rcases hz with hz | hz <;> (exfalso; linarith [h3.1, h3.2])
    | inr j =>
      have h3 := hcirc u j t
      rw [hheight] at h3
      have h4 : q.2.2 = ((F u).circle j t).2.2 := rfl
      rcases hz with hz | hz <;> (exfalso; linarith [h3.1, h3.2])
  obtain ⟨hv1, hv2⟩ := hvert
  have hcut := contDiff_boxCut m ζ (F 0).width (F 0).height
  -- the velocity of the projection is the vertical velocity of the arc
  rw [deriv_projCurve] at hs
  have hfun : familyCurve G k u = fun s =>
      pertMap S D (boxCut m ζ (F 0).width (F 0).height) p (damping u) (familyCurve F k u s) :=
    funext (h.curve_eq u k)
  rw [hfun, deriv_pertMap_comp_of_eq_zero hcut (boxCut_nonneg m ζ _ _)
    (differentiable_familyCurve F k u t) h0] at hs
  exact deriv_familyCurve_ne_zero F u ht (Prod.ext hv1 (Prod.ext hv2 hs))

/-- The families of node parameters of the perturbed family at a time strictly between `0` and
`1` (singular points of the projection and critical points of the height) are good for the
perturbation: the damping function does not vanish at them, the velocities of the given family
do not vanish, and the points of the given family are pairwise distinct. -/
theorem IsPertFamily.goodPts_of_node {m ζ ε η : ℝ}
    (h : IsPertFamily S D (boxCut m ζ (F 0).width (F 0).height) p F G)
    (hF : IsSmoothFamily F) (hcol : IsCollared F η (2 * ζ)) (hε : ε ≤ ζ / 2)
    (hp : IsSmallPert S D (boxCut m ζ (F 0).width (F 0).height) (F 0).width (F 0).height ε p)
    (hmargin : ∀ u k, ∀ t ∈ familyDomain k,
      m < (familyCurve F k u t).1 ∧ (familyCurve F k u t).1 < (F 0).width - m ∧
        -1 + m < (familyCurve F k u t).2.1 ∧ (familyCurve F k u t).2.1 < 1 - m)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) {n : ℕ} (κ : Fin n → Fin a ⊕ Fin c) (τ : Fin n → ℝ)
    (hmem : ∀ l, τ l ∈ familyDomain (κ l))
    (hne : ∀ l l', l ≠ l' → familyCurve G (κ l) u (τ l) ≠ familyCurve G (κ l') u (τ l'))
    (hs : ∀ l, IsSingularPoint G u (κ l) (τ l) ∨ (deriv (projCurve G (κ l) u) (τ l)).2 = 0) :
    GoodPts (fun u k t => damping u * boxCut m ζ (F 0).width (F 0).height (familyCurve F k u t))
      (fun u k t => spaceEquiv (familyCurve F k u t)) κ (u, τ) := by
  refine ⟨fun l => ?_, fun l => ?_, fun l l' hll heq => ?_⟩
  · refine mul_ne_zero (fun h0 => (damping_eq_zero_iff u).1 h0 hu) ?_
    rcases hs l with hs | hs
    · exact h.boxCut_ne_zero_of_isSingularPoint hF hcol hε hp hmargin (hmem l) hs
    · exact h.boxCut_ne_zero_of_deriv_snd_eq_zero hF hcol hmargin (hmem l) hs
  · have h1 : deriv (fun t => spaceEquiv (familyCurve F (κ l) u t)) (τ l) =
        spaceEquiv (deriv (familyCurve F (κ l) u) (τ l)) :=
      (spaceEquiv.hasFDerivAt.comp_hasDerivAt (τ l)
        (differentiable_familyCurve F (κ l) u (τ l)).hasDerivAt).deriv
    show deriv (fun t => spaceEquiv (familyCurve F (κ l) u t)) (τ l) ≠ 0
    rw [h1]
    intro h2
    exact deriv_familyCurve_ne_zero F u (hmem l) (spaceEquiv.map_eq_zero_iff.1 h2)
  · have h1 : familyCurve F (κ l) u (τ l) = familyCurve F (κ l') u (τ l') :=
      spaceEquiv.injective heq
    exact hne l l' hll (by rw [h.curve_eq, h.curve_eq, h1])

end Nodes

/-! ### Families with generic heights -/

/-- **Families of tangles with generic heights.**  A smooth family `F` of tangles with fixed end
points and with collars, constant before the time `0` and after the time `1`, can be replaced by
a smooth family `G` with fixed end points and with collars, with `G 0 = F 0` and `G 1 = F 1`,
such that at every time `u` strictly between `0` and `1` all defects of the projection of `G`
are nondegenerate and the heights of the projection of `G` are generic. -/
theorem exists_generic_heights_family {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    (hE : HasFixedEnds F) {η ζ : ℝ} (hcol : IsCollared F η ζ)
    (hconst0 : ∀ u ≤ 0, F u = F 0) (hconst1 : ∀ u, 1 ≤ u → F u = F 1) :
    ∃ G : ℝ → TangleB a c, IsSmoothFamily G ∧ HasFixedEnds G ∧ G 0 = F 0 ∧ G 1 = F 1 ∧
      (∃ η' ζ', IsCollared G η' ζ') ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, HasNondegenerateDefects G u ∧ HasGenericHeights G u := by
  obtain ⟨S, hS⟩ : ∃ S : ℕ, 42 < S := ⟨43, by norm_num⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ, 23 ≤ D := ⟨23, le_refl _⟩
  have hζ : 0 < ζ := hcol.2.2.1
  have hcol2 : IsCollared F η (2 * (ζ / 2)) := by
    rw [mul_div_cancel₀ ζ (two_ne_zero' ℝ)]
    exact hcol
  obtain ⟨m, hm, hmargin⟩ := exists_family_margin hF hconst0 hconst1
  have hcut : ContDiff ℝ ∞ (boxCut m (ζ / 2) (F 0).width (F 0).height) :=
    contDiff_boxCut _ _ _ _
  have hε : 0 < min m (ζ / 4) := lt_min hm (by linarith)
  have hε2 : min m (ζ / 4) ≤ ζ / 2 / 2 := (min_le_right _ _).trans (by linarith)
  -- almost every small perturbation has generic jets at the good families of points
  have hsmall := eventually_isSmallPert (S := S) (D := D) hcut (F 0).width (F 0).height hε
  have hθ : ∀ k : Fin a ⊕ Fin c, ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      damping q.1 * boxCut m (ζ / 2) (F 0).width (F 0).height (familyCurve F k q.1 q.2) :=
    fun k => (contDiff_damping.comp contDiff_fst).mul (hcut.comp (hF.contDiff_familyCurve k))
  have hFs : ∀ k : Fin a ⊕ Fin c, ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      spaceEquiv (familyCurve F k q.1 q.2) :=
    fun k => spaceEquiv.contDiff.comp (hF.contDiff_familyCurve k)
  have hcs : ∀ k : Fin a ⊕ Fin c, ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      planeEquiv (projCurve F k q.1 q.2) :=
    fun k => planeEquiv.contDiff.comp (hF.contDiff_projCurve k)
  have hae := ae_genericJetsOn (S := S) (D := D) hS hD
    (θ := fun u k t => damping u * boxCut m (ζ / 2) (F 0).width (F 0).height (familyCurve F k u t))
    (F := fun u k t => spaceEquiv (familyCurve F k u t))
    (c := fun u k t => planeEquiv (projCurve F k u t)) hθ hFs hcs Measure.addHaar
  have hae' := ae_heightJetsOn (S := S) (D := D) hS hD
    (θ := fun u k t => damping u * boxCut m (ζ / 2) (F 0).width (F 0).height (familyCurve F k u t))
    (F := fun u k t => spaceEquiv (familyCurve F k u t))
    (c := fun u k t => planeEquiv (projCurve F k u t)) hθ hFs hcs Measure.addHaar
  obtain ⟨p, hp, hgen, hgen'⟩ :=
    exists_and_of_eventually_of_ae Measure.addHaar _ hsmall (hae.and hae')
  -- the perturbed family
  obtain ⟨G, hG⟩ := exists_isPertFamily hF hm.le (by positivity : (0 : ℝ) ≤ ζ / 2)
    (min_le_left _ _) ((min_le_right _ _).trans (by linarith)) hp
  have hGs : IsSmoothFamily G := hG.isSmoothFamily hcut hF
  rw [← hG.planeEquiv_projCurve] at hgen hgen'
  exact ⟨G, hGs, hG.hasFixedEnds (by positivity) hF hE, hG.zero_eq, hG.one_eq,
    hG.isCollared hF hcol2 hconst0 hconst1 hε2 hp, fun u hu =>
    ⟨hasNondegenerateDefects_of_genericJetsOn hGs hgen fun n κ τ hmem hne hs =>
        hG.goodPts hF hcol2 hε2 hp hmargin hu κ τ hmem hne hs,
      hasGenericHeights_of_heightJetsOn hGs hgen' fun n κ τ hmem hne hs =>
        hG.goodPts_of_node hF hcol2 hε2 hp hmargin hu κ τ hmem hne hs⟩⟩

/-- **Families of tangles with generic heights and ends in Morse position.**  A smooth family
`F` of tangles with fixed end points and with collars, constant before the time `0` and after
the time `1`, whose members `F 0` and `F 1` are in Morse position, can be replaced by a smooth
family `G` with fixed end points and with collars, with `G 0 = F 0` and `G 1 = F 1`, such that
at every time `u` with `0 ≤ u ≤ 1` all defects of the projection of `G` are nondegenerate and
the heights of the projection of `G` are generic. -/
theorem exists_morse_generic_family {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    (hE : HasFixedEnds F) {η ζ : ℝ} (hcol : IsCollared F η ζ)
    (hconst0 : ∀ u ≤ 0, F u = F 0) (hconst1 : ∀ u, 1 ≤ u → F u = F 1)
    (hm0 : IsMorseAt F 0) (hm1 : IsMorseAt F 1) :
    ∃ G : ℝ → TangleB a c, IsSmoothFamily G ∧ HasFixedEnds G ∧ G 0 = F 0 ∧ G 1 = F 1 ∧
      (∃ η' ζ', IsCollared G η' ζ') ∧ IsMorseAt G 0 ∧ IsMorseAt G 1 ∧
      ∀ u ∈ Icc (0 : ℝ) 1, HasNondegenerateDefects G u ∧ HasGenericHeights G u := by
  obtain ⟨G, hGs, hGE, h0, h1, hcol', hgen⟩ :=
    exists_generic_heights_family hF hE hcol hconst0 hconst1
  have hG0 : IsMorseAt G 0 := hm0.congr h0
  have hG1 : IsMorseAt G 1 := hm1.congr h1
  refine ⟨G, hGs, hGE, h0, h1, hcol', hG0, hG1, fun u hu => ?_⟩
  rcases eq_or_lt_of_le hu.1 with e0 | e0
  · rw [← e0]
    exact ⟨hG0.generic.hasNondegenerateDefects, hG0.hasGenericHeights⟩
  · rcases eq_or_lt_of_le hu.2 with e1 | e1
    · rw [e1]
      exact ⟨hG1.generic.hasNondegenerateDefects, hG1.hasGenericHeights⟩
    · exact hgen u ⟨e0, e1⟩

/-! ### Morse position of a single tangle -/

/-- The members of a collared family have arcs that are vertical near their end points. -/
theorem IsCollared.hasVerticalEnds {G : ℝ → TangleB a c} {η ζ : ℝ} (hcol : IsCollared G η ζ)
    (u : ℝ) : (G u).HasVerticalEnds := by
  obtain ⟨hη, hη2, -, hbot, htop, -, -⟩ := hcol
  intro i
  have hd : Differentiable ℝ ((G u).arc i) := ((G u).arc_contDiff i).differentiable (by simp)
  refine ⟨η, hη, fun t ht => ?_⟩
  rcases ht with ht | ht
  · exact deriv_vertical_of_forall hd hη (hbot u i) ht
  · exact deriv_vertical_of_forall hd (by linarith : 1 - η < 1) (htop u i) ht

/-- **Every tangle with vertical ends is fixed-end isotopic to a tangle in Morse position.**  A
tangle whose arcs are vertical near their end points is fixed-end isotopic to a tangle, again
with arcs vertical near their end points, whose projection is in Morse position: it is generic,
the critical points of the height are nondegenerate, no branch of a double point is critical,
and different critical points and double points lie at different heights. -/
theorem exists_fixedEndIsotopic_isMorseAt (T : TangleB a c) (hT : T.HasVerticalEnds) :
    ∃ T' : TangleB a c, T.FixedEndIsotopic T' ∧ IsMorseAt (fun _ => T') 0 ∧
      T'.HasVerticalEnds := by
  obtain ⟨F, hF, hE, hF0, hF1, η, ζ, hcol⟩ :=
    exists_isCollared_family (isSmoothFamily_const T) (hasFixedEnds_const T) hT hT
  obtain ⟨G, hG, hGE, hG0, -, ⟨η', ζ', hcol'⟩, hgen⟩ := exists_generic_heights_family hF hE hcol
    (fun u hu => (hF0 u hu).trans (hF0 0 le_rfl).symm)
    (fun u hu => (hF1 u hu).trans (hF1 1 le_rfl).symm)
  obtain ⟨u₁, -, hM⟩ := exists_isMorseAt_mem_Ioo hG zero_lt_one hgen
  refine ⟨G u₁, ⟨fun s => G (s * u₁), hG.comp (contDiff_id.mul contDiff_const), hGE.comp _,
    ?_, ?_⟩, hM.congr rfl, hcol'.hasVerticalEnds u₁⟩
  · show T.IsReparam (G (0 * u₁))
    rw [zero_mul, hG0, hF0 0 le_rfl]
    exact IsReparam.refl T
  · show (G (1 * u₁)).IsReparam (G u₁)
    rw [one_mul]
    exact IsReparam.refl _

end TangleB
