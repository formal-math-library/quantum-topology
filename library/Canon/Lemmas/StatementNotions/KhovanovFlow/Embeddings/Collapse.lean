/-
The collapse of the outside of an embedded convex body is a homotopy equivalence.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Embeddings.Frontier
import Canon.Lemmas.Topology.PairHomotopy
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Collapse maps of embedded convex open sets

Let `P` and `Q` be compact Hausdorff spaces that are one-point compactifications of convex open
sets `M` and `U` of normed spaces, for instance the quotients of two convex bodies by their
boundaries.  An embedding of `U` in `M` as an open subset has a *collapse* `P → Q`, which is the
inverse of the embedding on its image and sends all other points to the point at infinity.  If
the embedding is differentiable with an invertible derivative at one point, its collapse is a
homotopy equivalence of pointed spaces.

## Main results

* `StatementNotions.KhovanovFlow.continuous_collapse`: the collapses of a family of open embeddings
  are continuous in the point and the parameter.
* `StatementNotions.KhovanovFlow.homotopicOfPairs_collapse`: isotopic open embeddings have homotopic
  collapses.
* `StatementNotions.KhovanovFlow.exists_basedHomotopyEquiv_collapse`: the collapse is a homotopy
  equivalence of pointed spaces.
-/

open Set Topology Filter unitInterval ContinuousMap

namespace StatementNotions.KhovanovFlow

section Collapse

variable {T U P Q : Type*} [TopologicalSpace T] [TopologicalSpace U] [TopologicalSpace P]
  [T2Space P] [TopologicalSpace Q] [T2Space Q] [CompactSpace Q]

omit [T2Space Q] in
/-- The collapses of a family of open embeddings are continuous in the point and the parameter.
Here `Q` is the one-point compactification of the source `U` of the embeddings. -/
theorem continuous_collapse {j : U → Q} (hj : IsOpenEmbedding j) {q : Q} (hq : range j = {q}ᶜ)
    {E : T × U → P} (hE : Continuous E) (hopen : IsOpenMap fun z : T × U => (z.1, E z))
    {c : T × P → Q} (hc : ∀ t x, c (t, E (t, x)) = j x)
    (hc' : ∀ t p, (∀ x, E (t, x) ≠ p) → c (t, p) = q) : Continuous c := by
  have hjq : ∀ x, j x ≠ q := fun x h => (hq ▸ mem_range_self x : j x ∈ ({q}ᶜ : Set Q)) h
  refine continuous_def.2 fun O hO => ?_
  by_cases hqO : q ∈ O
  · -- the complement is the image of a compact set, moved along the family
    set L : Set U := j ⁻¹' Oᶜ with hL
    have hLc : IsCompact L := by
      refine hj.isInducing.isCompact_preimage' hO.isClosed_compl.isCompact ?_
      rw [hq]
      exact fun y hy hyq => hy (by rw [mem_singleton_iff.1 hyq]; exact hqO)
    have : CompactSpace L := isCompact_iff_compactSpace.1 hLc
    have hcl : IsClosed {w : (T × P) × L | E (w.1.1, (w.2 : U)) = w.1.2} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    have h := isClosedMap_fst_of_compactSpace _ hcl
    rw [← isClosed_compl_iff]
    convert h using 1
    ext ⟨t, p⟩
    constructor
    · intro hp
      by_cases hx : ∃ x, E (t, x) = p
      · obtain ⟨x, rfl⟩ := hx
        refine ⟨((t, E (t, x)), ⟨x, ?_⟩), rfl, rfl⟩
        change j x ∉ O
        rw [← hc t x]
        exact hp
      · exact absurd (show c (t, p) ∈ O by rw [hc' t p (not_exists.1 hx)]; exact hqO) hp
    · rintro ⟨⟨⟨t', p'⟩, ⟨x, hx⟩⟩, h1, h2⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      obtain rfl : E (t', x) = p' := h1
      change c (t', E (t', x)) ∉ O
      rw [hc]
      exact hx
  · convert hopen (univ ×ˢ (j ⁻¹' O)) (isOpen_univ.prod (hO.preimage hj.continuous)) using 1
    ext ⟨t, p⟩
    constructor
    · intro hp
      by_cases hx : ∃ x, E (t, x) = p
      · obtain ⟨x, rfl⟩ := hx
        refine ⟨(t, x), ⟨mem_univ _, ?_⟩, rfl⟩
        change j x ∈ O
        rw [← hc t x]
        exact hp
      · exact absurd (show q ∈ O by rw [← hc' t p (not_exists.1 hx)]; exact hp) hqO
    · rintro ⟨⟨t', x⟩, ⟨-, hx⟩, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      change c (t', E (t', x)) ∈ O
      rw [hc]
      exact hx

omit [T2Space Q] in
/-- Every open embedding has a collapse. -/
theorem exists_collapse {j : U → Q} (hj : IsOpenEmbedding j) {q : Q} (hq : range j = {q}ᶜ)
    {e : U → P} (he : IsOpenEmbedding e) :
    ∃ c : C(P, Q), (∀ x, c (e x) = j x) ∧ ∀ p, (∀ x, e x ≠ p) → c p = q := by
  classical
  set c : Unit × P → Q := fun z => if h : ∃ x, e x = z.2 then j h.choose else q with hc
  have h1 : ∀ (t : Unit) x, c (t, e x) = j x := by
    intro t x
    have h : ∃ y, e y = e x := ⟨x, rfl⟩
    rw [hc]
    dsimp only
    rw [dif_pos h]
    exact congrArg j (he.injective h.choose_spec)
  have h2 : ∀ (t : Unit) p, (∀ x, e x ≠ p) → c (t, p) = q :=
    fun t p h => dif_neg (not_exists.2 h)
  have h3 : Continuous c := continuous_collapse hj hq (E := fun z : Unit × U => e z.2)
    (he.continuous.comp continuous_snd) (IsOpenMap.id.prodMap he.isOpenMap) h1 h2
  exact ⟨⟨_, h3.comp (Continuous.prodMk_right ())⟩, h1 (), h2 ()⟩

omit [T2Space Q] in
/-- **Isotopic embeddings have homotopic collapses.**  Two maps that are collapses of the first
and the last member of an isotopy of open embeddings, none of which meets the base point `p`, are
homotopic as pointed maps. -/
theorem homotopicOfPairs_collapse {j : U → Q} (hj : IsOpenEmbedding j) {q : Q}
    (hq : range j = {q}ᶜ) {E : I × U → P} (hE : Continuous E)
    (hinj : ∀ t, Function.Injective fun x => E (t, x))
    (hopen : IsOpenMap fun z : I × U => (z.1, E z)) {p : P} (hp : ∀ z, E z ≠ p)
    {c₀ c₁ : C(P, Q)} (h₀ : ∀ x, c₀ (E (0, x)) = j x) (h₀' : ∀ y, (∀ x, E (0, x) ≠ y) → c₀ y = q)
    (h₁ : ∀ x, c₁ (E (1, x)) = j x) (h₁' : ∀ y, (∀ x, E (1, x) ≠ y) → c₁ y = q) :
    HomotopicOfPairs c₀ c₁ {p} {q} := by
  classical
  set H : I × P → Q := fun z => if h : ∃ x, E (z.1, x) = z.2 then j h.choose else q with hH
  have hH1 : ∀ t x, H (t, E (t, x)) = j x := by
    intro t x
    have h : ∃ y, E (t, y) = E (t, x) := ⟨x, rfl⟩
    rw [hH]
    dsimp only
    rw [dif_pos h]
    exact congrArg j (hinj t h.choose_spec)
  have hH2 : ∀ t y, (∀ x, E (t, x) ≠ y) → H (t, y) = q := by
    intro t y h
    exact dif_neg (not_exists.2 h)
  have hu : ∀ (t : I) (c : C(P, Q)), (∀ x, c (E (t, x)) = j x) →
      (∀ y, (∀ x, E (t, x) ≠ y) → c y = q) → ∀ y, H (t, y) = c y := by
    intro t c hc hc' y
    by_cases hx : ∃ x, E (t, x) = y
    · obtain ⟨x, rfl⟩ := hx
      rw [hH1, hc]
    · rw [hH2 t y (not_exists.1 hx), hc' y (not_exists.1 hx)]
  refine homotopicOfPairs_of_map ⟨H, continuous_collapse hj hq hE hopen hH1 hH2⟩
    (hu 0 c₀ h₀ h₀') (hu 1 c₁ h₁ h₁') ?_
  rintro t _ rfl
  exact hH2 t _ fun x => hp (t, x)

end Collapse

section Isotopy

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- **Zooming in.**  An open embedding of a convex open set that is differentiable at a point `x`
with an invertible derivative is isotopic to its linear approximation at `x`, through the maps
that are enlarged more and more around `x`. -/
theorem exists_isotopy_linear {U : Set W} (hU : IsOpen U) (hUc : Convex ℝ U) {e : W → V}
    (he : ContinuousOn e U) (hinj : InjOn e U) (hopen : ∀ O ⊆ U, IsOpen O → IsOpen (e '' O))
    {x : W} (hx : x ∈ U) {L : W ≃L[ℝ] V} (hL : HasFDerivAt e (L : W →L[ℝ] V) x) :
    ∃ E : I × U → V, Continuous E ∧ (∀ t, Function.Injective fun y => E (t, y)) ∧
      (∀ t, IsOpenMap fun y => E (t, y)) ∧ (∀ y : U, E (0, y) = e x + L (y - x)) ∧
      ∀ y : U, E (1, y) = e y := by
  -- the remainder of the linear approximation
  set r : W → V := fun z => e z - e x - L (z - x) with hr
  have hro : r =o[𝓝 x] fun z => z - x := hL.isLittleO
  have hmem : ∀ (t : I) (y : U), x + (t : ℝ) • ((y : W) - x) ∈ U := fun t y =>
    hUc.add_smul_sub_mem hx y.2 t.2
  set E : I × U → V := fun z =>
    e x + L (z.2 - x) + (z.1 : ℝ)⁻¹ • r (x + (z.1 : ℝ) • ((z.2 : W) - x)) with hE
  have hE0 : ∀ y : U, E (0, y) = e x + L (y - x) := by
    intro y
    simp [hE]
  have hEt : ∀ (t : I), (t : ℝ) ≠ 0 → ∀ y : U,
      E (t, y) = e x + (t : ℝ)⁻¹ • (e (x + (t : ℝ) • ((y : W) - x)) - e x) := by
    intro t ht y
    have h : L (x + (t : ℝ) • ((y : W) - x) - x) = (t : ℝ) • L (y - x) := by
      rw [add_sub_cancel_left, map_smul]
    change e x + L (y - x) + (t : ℝ)⁻¹ • (e (x + (t : ℝ) • ((y : W) - x)) - e x -
      L (x + (t : ℝ) • ((y : W) - x) - x)) = _
    rw [h, smul_sub _ (e _ - e x), smul_smul, inv_mul_cancel₀ ht, one_smul]
    abel
  refine ⟨E, ?_, ?_, ?_, hE0, ?_⟩
  · refine continuous_iff_continuousAt.2 ?_
    rintro ⟨t, y⟩
    have hline : Continuous fun z : I × U => x + (z.1 : ℝ) • ((z.2 : W) - x) := by fun_prop
    by_cases ht : (t : ℝ) = 0
    · have h1 : Tendsto (fun z : I × U => (z.1 : ℝ)⁻¹ • r (x + (z.1 : ℝ) • ((z.2 : W) - x)))
          (𝓝 (t, y)) (𝓝 0) := by
        have hl0 : Tendsto (fun z : I × U => x + (z.1 : ℝ) • ((z.2 : W) - x)) (𝓝 (t, y)) (𝓝 x) := by
          have h := hline.continuousAt (x := (t, y))
          rw [ContinuousAt] at h
          simpa [ht] using h
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hn : Continuous fun z : I × U => ‖(z.2 : W) - x‖ := by fun_prop
        have hb : ∀ᶠ z : I × U in 𝓝 (t, y), ‖(z.2 : W) - x‖ < ‖(y : W) - x‖ + 1 :=
          hn.continuousAt.eventually_lt_const (lt_add_one _)
        have hC : 0 < ‖(y : W) - x‖ + 1 := by positivity
        have ho := hl0.eventually (hro.def (div_pos hε hC))
        filter_upwards [hb, ho] with z hz1 hz2
        rw [dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs]
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hz2
        by_cases hz : (z.1 : ℝ) = 0
        · simpa [hz] using hε
        have hz' : 0 < |(z.1 : ℝ)| := abs_pos.2 hz
        calc |(z.1 : ℝ)|⁻¹ * ‖r (x + (z.1 : ℝ) • ((z.2 : W) - x))‖
            ≤ |(z.1 : ℝ)|⁻¹ * (ε / (‖(y : W) - x‖ + 1) * (|(z.1 : ℝ)| * ‖(z.2 : W) - x‖)) := by
              gcongr
          _ = ε / (‖(y : W) - x‖ + 1) * ‖(z.2 : W) - x‖ := by
              field_simp
          _ < ε / (‖(y : W) - x‖ + 1) * (‖(y : W) - x‖ + 1) := by
              gcongr
          _ = ε := div_mul_cancel₀ _ hC.ne'
      have h2 : ContinuousAt (fun z : I × U => e x + L (z.2 - x)) (t, y) := by fun_prop
      have h3 := h2.tendsto.add h1
      rw [ContinuousAt]
      convert h3 using 2
      simp [hE, ht]
    · have h1 : ContinuousAt (fun z : I × U => e (x + (z.1 : ℝ) • ((z.2 : W) - x))) (t, y) :=
        ContinuousAt.comp (g := e) (he.continuousAt (hU.mem_nhds (hmem t y))) hline.continuousAt
      have h2 : ContinuousAt (fun z : I × U => (z.1 : ℝ)⁻¹) (t, y) :=
        (by fun_prop : ContinuousAt (fun z : I × U => (z.1 : ℝ)) (t, y)).inv₀ ht
      have h3 : ContinuousAt (fun z : I × U => L (x + (z.1 : ℝ) • ((z.2 : W) - x) - x)) (t, y) := by
        fun_prop
      have h4 : ContinuousAt (fun z : I × U => L ((z.2 : W) - x)) (t, y) := by fun_prop
      exact (continuousAt_const.add h4).add (h2.smul ((h1.sub continuousAt_const).sub h3))
  · intro t y z hyz
    by_cases ht : (t : ℝ) = 0
    · obtain rfl : t = 0 := Subtype.ext ht
      have h : e x + L ((y : W) - x) = e x + L ((z : W) - x) := by rw [← hE0, ← hE0]; exact hyz
      exact Subtype.ext (sub_left_injective (L.injective (add_left_cancel h)))
    · have h : e x + (t : ℝ)⁻¹ • (e (x + (t : ℝ) • ((y : W) - x)) - e x) =
          e x + (t : ℝ)⁻¹ • (e (x + (t : ℝ) • ((z : W) - x)) - e x) := by
        rw [← hEt t ht, ← hEt t ht]
        exact hyz
      have h' := hinj (hmem t y) (hmem t z)
        (sub_left_injective (smul_right_injective _ (inv_ne_zero ht) (add_left_cancel h)))
      exact Subtype.ext (sub_left_injective (smul_right_injective _ ht (add_left_cancel h')))
  · intro t O hO
    have hO' : IsOpen ((↑) '' O : Set W) := hU.isOpenMap_subtype_val O hO
    by_cases ht : (t : ℝ) = 0
    · obtain rfl : t = 0 := Subtype.ext ht
      have h := (((Homeomorph.subRight x).trans L.toHomeomorph).trans
        (Homeomorph.addLeft (e x))).isOpenMap _ hO'
      convert h using 1
      rw [image_image]
      exact image_congr fun y _ => hE0 y
    · have h1 : IsOpen ((fun w : W => x + (t : ℝ) • (w - x)) '' ((↑) '' O : Set W)) :=
        (((Homeomorph.subRight x).trans (Homeomorph.smulOfNeZero (t : ℝ) ht)).trans
          (Homeomorph.addLeft x)).isOpenMap _ hO'
      have h2 := hopen _ (by
        rintro _ ⟨_, ⟨y, -, rfl⟩, rfl⟩
        exact hmem t y) h1
      have h3 := (((Homeomorph.subRight (e x)).trans
        (Homeomorph.smulOfNeZero (t : ℝ)⁻¹ (inv_ne_zero ht))).trans
          (Homeomorph.addLeft (e x))).isOpenMap _ h2
      convert h3 using 1
      rw [image_image, image_image, image_image]
      exact image_congr fun y _ => hEt t ht y
  · intro y
    rw [hEt 1 (by simp)]
    simp

/-- **Blowing up radially.**  The restriction to a convex open set of an affine isomorphism is
isotopic to a homeomorphism of this set with the whole space. -/
theorem exists_isotopy_homeomorph {U : Set W} (hU : IsOpen U) (hUc : Convex ℝ U) {x : W}
    (hx : x ∈ U) (v : V) (L : W ≃L[ℝ] V) :
    ∃ (E : I × U → V) (k : V ≃ₜ U), Continuous E ∧ (∀ t, Function.Injective fun y => E (t, y)) ∧
      IsOpenMap (fun z : I × U => (z.1, E z)) ∧ (∀ y : U, E (0, y) = v + L (y - x)) ∧
      ∀ w, E (1, k w) = w := by
  -- the gauge of the set moved to the origin
  set D : Set W := (fun w => x + w) ⁻¹' U with hD
  have hDo : IsOpen D := hU.preimage (continuous_const_add x)
  have hDc : Convex ℝ D := hUc.translate_preimage_right x
  have hD0 : D ∈ 𝓝 (0 : W) := hDo.mem_nhds (by simpa [hD] using hx)
  set g : W → ℝ := gauge D with hg
  have hgc : Continuous g := continuous_gauge hDc hD0
  have hgD : ∀ w, g w < 1 ↔ x + w ∈ U := by
    intro w
    rw [hg, gauge_lt_one_iff_mem_interior hDc hD0, hDo.interior_eq]
    rfl
  have hg0 : ∀ w, 0 ≤ g w := gauge_nonneg
  have hgU : ∀ y : U, g (y - x) < 1 := fun y => (hgD _).2 (by rw [add_sub_cancel]; exact y.2)
  have hpos : ∀ (t : I) (y : U), 0 < 1 - (t : ℝ) * g (y - x) := by
    intro t y
    have := mul_le_of_le_one_left (hg0 (y - x)) t.2.2
    linarith [hgU y]
  have hpos' : ∀ (t : I) (w : W), 0 < 1 + (t : ℝ) * g w := fun t w => by
    have := mul_nonneg t.2.1 (hg0 w)
    linarith
  -- blowing up and shrinking back
  set up : I → W → W := fun t w => (1 - (t : ℝ) * g w)⁻¹ • w with hup
  set down : I → W → W := fun t w => (1 + (t : ℝ) * g w)⁻¹ • w with hdown
  have hdu : ∀ (t : I) (y : U), down t (up t (y - x)) = y - x := by
    intro t y
    have h := hpos t y
    simp only [hup, hdown]
    rw [hg, gauge_smul_of_nonneg (inv_nonneg.2 h.le), ← hg, smul_eq_mul, smul_smul]
    have h1 : (1 + (t : ℝ) * ((1 - (t : ℝ) * g (y - x))⁻¹ * g (y - x)))⁻¹ *
        (1 - (t : ℝ) * g (y - x))⁻¹ = 1 := by
      rw [← mul_inv, add_mul, one_mul, mul_assoc, mul_right_comm _ (g _), inv_mul_cancel₀ h.ne',
        one_mul, sub_add_cancel, inv_one]
    rw [h1, one_smul]
  have hud : ∀ (t : I) (w : W), up t (down t w) = w := by
    intro t w
    have h := hpos' t w
    simp only [hup, hdown]
    rw [hg, gauge_smul_of_nonneg (inv_nonneg.2 h.le), ← hg, smul_eq_mul, smul_smul]
    have h1 : (1 - (t : ℝ) * ((1 + (t : ℝ) * g w)⁻¹ * g w))⁻¹ * (1 + (t : ℝ) * g w)⁻¹ = 1 := by
      rw [← mul_inv, sub_mul, one_mul, mul_assoc, mul_right_comm _ (g _), inv_mul_cancel₀ h.ne',
        one_mul, add_sub_cancel_right, inv_one]
    rw [h1, one_smul]
  have hdc : Continuous fun z : I × W => down z.1 z.2 := by
    refine Continuous.smul (Continuous.inv₀ (by fun_prop) fun z => (hpos' z.1 z.2).ne') ?_
    fun_prop
  have hd1 : ∀ w, x + down 1 w ∈ U := by
    intro w
    have h := hpos' 1 w
    refine (hgD _).1 ?_
    simp only [hdown]
    rw [hg, gauge_smul_of_nonneg (inv_nonneg.2 h.le), ← hg, smul_eq_mul, inv_mul_lt_one₀ h]
    simp
  set E : I × U → V := fun z => v + L (up z.1 (z.2 - x)) with hE
  have hEc : Continuous E := by
    refine continuous_const.add (L.continuous.comp ?_)
    refine Continuous.smul (Continuous.inv₀ (by fun_prop) fun z => (hpos z.1 z.2).ne') ?_
    fun_prop
  refine ⟨E, ⟨⟨fun w => ⟨x + down 1 (L.symm (w - v)), hd1 _⟩, fun y => E (1, y), ?_, ?_⟩, ?_, ?_⟩,
    hEc, ?_, ?_, ?_, ?_⟩
  · intro w
    simp [hE, hud]
  · intro y
    refine Subtype.ext ?_
    simp [hE, hdu]
  · exact Continuous.subtype_mk (continuous_const.add (hdc.comp
      (continuous_const.prodMk (by fun_prop)))) _
  · fun_prop
  · intro t y z hyz
    have h : up t (y - x) = up t (z - x) := L.injective (add_left_cancel hyz)
    have h' : (y : W) - x = z - x := by rw [← hdu t y, h, hdu t z]
    exact Subtype.ext (sub_left_injective h')
  · intro N hN
    -- the image is the preimage under shrinking back
    have hcont : Continuous fun z : I × V => (z.1, x + down z.1 (L.symm (z.2 - v))) :=
      continuous_fst.prodMk (continuous_const.add (hdc.comp
        (continuous_fst.prodMk (by fun_prop))))
    have hN' : IsOpen (Prod.map id ((↑) : U → W) '' N) :=
      (IsOpenMap.id.prodMap hU.isOpenMap_subtype_val) N hN
    convert hN'.preimage hcont using 1
    ext ⟨t, w⟩
    constructor
    · rintro ⟨⟨t', y⟩, hy, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      refine ⟨(t', y), hy, Prod.ext rfl ?_⟩
      simp [hE, hdu]
    · rintro ⟨⟨t', y⟩, hy, h⟩
      obtain ⟨rfl, h2⟩ := Prod.mk.inj h
      refine ⟨(t', y), hy, Prod.ext rfl ?_⟩
      have h3 : (y : W) - x = down t' (L.symm (w - v)) := sub_eq_iff_eq_add'.2 h2
      simp [hE, h3, hud]
  · intro y
    simp [hE, hup]
  · intro w
    simp [hE, hud]

end Isotopy

section Convex

variable {V W P Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace P] [T2Space P] [CompactSpace P]
  [TopologicalSpace Q] [T2Space Q] [CompactSpace Q]

/-- The collapse of an embedding of a convex open set in a vector space is homotopic to a
homeomorphism of the one-point compactifications. -/
theorem exists_homeomorph_onePoint {U : Set W} (hU : IsOpen U) (hUc : Convex ℝ U) {e : W → V}
    (he : ContinuousOn e U) (hinj : InjOn e U) (hopen : ∀ O ⊆ U, IsOpen O → IsOpen (e '' O))
    {x : W} (hx : x ∈ U) {L : W ≃L[ℝ] V} (hL : HasFDerivAt e (L : W →L[ℝ] V) x)
    {j : U → Q} (hj : IsOpenEmbedding j) {q : Q} (hq : range j = {q}ᶜ)
    (c : C(OnePoint V, Q)) (hc : ∀ y : U, c (e y) = j y)
    (hc' : ∀ p, (∀ y : U, (e y : OnePoint V) ≠ p) → c p = q) :
    ∃ h : OnePoint V ≃ₜ Q, h OnePoint.infty = q ∧
      HomotopicOfPairs c (h : C(OnePoint V, Q)) {OnePoint.infty} {q} := by
  have hUl : LocallyCompactSpace U := hU.locallyCompactSpace
  obtain ⟨E, hE, hEi, hEo, hE0, hE1⟩ := exists_isotopy_linear hU hUc he hinj hopen hx hL
  obtain ⟨F, k, hF, hFi, hFo, hF0, hF1⟩ := exists_isotopy_homeomorph hU hUc hx (e x) L
  have hcoe : IsOpenEmbedding ((↑) : V → OnePoint V) := OnePoint.isOpenEmbedding_coe
  -- the collapse of the linear approximation
  have h0 : IsOpenEmbedding fun y : U => E (0, y) :=
    .of_continuous_injective_isOpenMap (hE.comp (Continuous.prodMk_right 0)) (hEi 0) (hEo 0)
  obtain ⟨a, ha, ha'⟩ := exists_collapse hj hq (hcoe.comp h0)
  have hca : HomotopicOfPairs a c {OnePoint.infty} {q} := by
    refine homotopicOfPairs_collapse hj hq (E := fun z : I × U => (E z : OnePoint V))
      (hcoe.continuous.comp hE) (fun t => hcoe.injective.comp (hEi t))
      ((IsOpenMap.id.prodMap hcoe.isOpenMap).comp (isOpenMap_family hE hEi hEo))
      (fun z => OnePoint.coe_ne_infty _) ha ha' ?_ ?_
    · intro y
      rw [hE1, hc]
    · intro p hp
      exact hc' p fun y => by rw [← hE1]; exact hp y
  -- the homeomorphism
  have hjk : IsOpenEmbedding (j ∘ k) := hj.comp k.isOpenEmbedding
  have hjkr : range (j ∘ k) = {q}ᶜ := by rw [k.surjective.range_comp, hq]
  let h : OnePoint V ≃ₜ Q := OnePoint.equivOfIsEmbeddingOfRangeEq q (j ∘ k) hjk.isEmbedding hjkr
  have hh : ∀ w : V, h w = j (k w) :=
    fun w => OnePoint.equivOfIsEmbeddingOfRangeEq_apply_coe q _ hjk.isEmbedding hjkr w
  have hhi : h OnePoint.infty = q :=
    OnePoint.equivOfIsEmbeddingOfRangeEq_apply_infty q _ hjk.isEmbedding hjkr
  have hah : HomotopicOfPairs a (h : C(OnePoint V, Q)) {OnePoint.infty} {q} := by
    refine homotopicOfPairs_collapse hj hq (E := fun z : I × U => (F z : OnePoint V))
      (hcoe.continuous.comp hF) (fun t => hcoe.injective.comp (hFi t))
      ((IsOpenMap.id.prodMap hcoe.isOpenMap).comp hFo)
      (fun z => OnePoint.coe_ne_infty _) ?_ ?_ ?_ ?_
    · intro y
      rw [hF0, ← hE0]
      exact ha y
    · intro p hp
      exact ha' p fun y => by
        change ((E (0, y) : V) : OnePoint V) ≠ p
        rw [hE0, ← hF0]
        exact hp y
    · intro y
      change h (F (1, y) : V) = j y
      rw [hh]
      refine congrArg j (hFi 1 ?_)
      exact hF1 _
    · intro p hp
      induction p using OnePoint.rec with
      | infty => exact hhi
      | coe w => exact absurd (congrArg _ (hF1 w)) (hp (k w))
  exact ⟨h, hhi, hca.symm.trans hah⟩

/-- **The collapse of an embedded convex body is homotopic to a homeomorphism.**  Let `P` and `Q`
be one-point compactifications of convex open sets `M` and `U` of finite-dimensional real vector
spaces, and let an open embedding of `U` in `M` be differentiable with an invertible derivative
at one point.  Then the collapse `P → Q` of the embedding is homotopic to a homeomorphism, as
pointed maps. -/
theorem exists_homeomorph_collapse {M : Set V} (hM : IsOpen M) (hMc : Convex ℝ M) {i : M → P}
    (hi : IsOpenEmbedding i) {p : P} (hp : range i = {p}ᶜ) {U : Set W} (hU : IsOpen U)
    (hUc : Convex ℝ U) {j : U → Q} (hj : IsOpenEmbedding j) {q : Q} (hq : range j = {q}ᶜ)
    {e : W → V} (he : ContinuousOn e U) (hinj : InjOn e U)
    (hopen : ∀ O ⊆ U, IsOpen O → IsOpen (e '' O)) (hmaps : MapsTo e U M) {x : W} (hx : x ∈ U)
    {L : W ≃L[ℝ] V} (hL : HasFDerivAt e (L : W →L[ℝ] V) x) (c : C(P, Q))
    (hc : ∀ y : U, c (i ⟨e y, hmaps y.2⟩) = j y)
    (hc' : ∀ z, (∀ y : U, i ⟨e y, hmaps y.2⟩ ≠ z) → c z = q) :
    ∃ h : P ≃ₜ Q, h p = q ∧ HomotopicOfPairs c (h : C(P, Q)) {p} {q} := by
  have hcoe : IsOpenEmbedding ((↑) : V → OnePoint V) := OnePoint.isOpenEmbedding_coe
  have hpi : ∀ y, i y ≠ p := fun y h => (hp ▸ mem_range_self y : i y ∈ ({p}ᶜ : Set P)) h
  -- the collapse of the inclusion of `M`
  obtain ⟨a, ha, ha'⟩ := exists_collapse hi hp (hcoe.comp hM.isOpenEmbedding_subtypeVal)
  obtain ⟨f, hf, haf⟩ := exists_homeomorph_onePoint hM hMc (e := id) continuousOn_id
    (injOn_id M) (fun O _ hO => by rwa [image_id]) (hmaps hx)
    (L := ContinuousLinearEquiv.refl ℝ V) (hasFDerivAt_id (e x)) hi hp a ha ha'
  have hcp : c p = q := hc' p fun y => hpi _
  -- the collapse of the embedding in the whole space
  obtain ⟨g, hg, hcg⟩ := exists_homeomorph_onePoint hU hUc he hinj hopen hx hL hj hq (c.comp a)
    (fun y => by
      rw [ContinuousMap.comp_apply, ← hc y]
      exact congrArg c (ha ⟨e y, hmaps y.2⟩))
    (fun z hz => by
      rw [ContinuousMap.comp_apply]
      by_cases hzM : ∃ m : M, ((m : V) : OnePoint V) = z
      · obtain ⟨m, rfl⟩ := hzM
        rw [show a ((m : V) : OnePoint V) = i m from ha m]
        refine hc' _ fun y hy => hz y ?_
        rw [← hi.injective hy]
      · rw [ha' z (not_exists.1 hzM), hcp])
  refine ⟨f.symm.trans g, ?_, ?_⟩
  · rw [Homeomorph.trans_apply, ← hf, f.symm_apply_apply, hg]
  · have hfs : MapsTo (f.symm : C(P, OnePoint V)) {p} {OnePoint.infty} := by
      rintro _ rfl
      change f.symm _ = OnePoint.infty
      rw [← hf, f.symm_apply_apply]
    have hcm : MapsTo c {p} {q} := by
      rintro _ rfl
      exact hcp
    have h1 := homotopicOfPairs_comp_right (f.symm : C(P, OnePoint V)) hfs
      (homotopicOfPairs_comp_left c hcm haf)
    have h2 := homotopicOfPairs_comp_right (f.symm : C(P, OnePoint V)) hfs hcg
    have h3 : (c.comp (f : C(OnePoint V, P))).comp (f.symm : C(P, OnePoint V)) = c := by
      ext z
      exact congrArg c (f.apply_symm_apply z)
    rw [h3] at h1
    exact h1.symm.trans h2

/-- **The collapse of an embedded convex body is a homotopy equivalence.**  In the situation of
`exists_homeomorph_collapse` the collapse is a homotopy equivalence of pointed spaces. -/
theorem exists_basedHomotopyEquiv_collapse {M : Set V} (hM : IsOpen M) (hMc : Convex ℝ M)
    {i : M → P} (hi : IsOpenEmbedding i) {p : P} (hp : range i = {p}ᶜ) {U : Set W} (hU : IsOpen U)
    (hUc : Convex ℝ U) {j : U → Q} (hj : IsOpenEmbedding j) {q : Q} (hq : range j = {q}ᶜ)
    {e : W → V} (he : ContinuousOn e U) (hinj : InjOn e U)
    (hopen : ∀ O ⊆ U, IsOpen O → IsOpen (e '' O)) (hmaps : MapsTo e U M) {x : W} (hx : x ∈ U)
    {L : W ≃L[ℝ] V} (hL : HasFDerivAt e (L : W →L[ℝ] V) x) (c : C(P, Q))
    (hc : ∀ y : U, c (i ⟨e y, hmaps y.2⟩) = j y)
    (hc' : ∀ z, (∀ y : U, i ⟨e y, hmaps y.2⟩ ≠ z) → c z = q) :
    ∃ f : BasedHomotopyEquiv p q, f.toFun.1 = c := by
  obtain ⟨h, hpq, hch⟩ := exists_homeomorph_collapse hM hMc hi hp hU hUc hj hq he hinj hopen hmaps
    hx hL c hc hc'
  have hcp : c p = q :=
    hc' p fun y hy => (hp ▸ mem_range_self _ : i ⟨e y, hmaps y.2⟩ ∈ ({p}ᶜ : Set P)) hy
  have hqp : h.symm q = p := by rw [← hpq, h.symm_apply_apply]
  have hm : MapsTo (h.symm : C(Q, P)) {q} {p} := by
    rintro _ rfl
    exact hqp
  refine ⟨⟨⟨c, hcp⟩, ⟨(h.symm : C(Q, P)), hqp⟩, ?_, ?_⟩, rfl⟩
  · have h1 := homotopicOfPairs_comp_left (h.symm : C(Q, P)) hm hch
    have h2 : (h.symm : C(Q, P)).comp (h : C(P, Q)) = .id P := by
      ext z
      exact h.symm_apply_apply z
    rwa [h2] at h1
  · have h1 := homotopicOfPairs_comp_right (h.symm : C(Q, P)) hm hch
    have h2 : (h : C(P, Q)).comp (h.symm : C(Q, P)) = .id Q := by
      ext z
      exact h.apply_symm_apply z
    rwa [h2] at h1

end Convex

end StatementNotions.KhovanovFlow
