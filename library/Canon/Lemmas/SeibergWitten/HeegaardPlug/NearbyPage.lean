/-
Solutions through one page outside a Heegaard plug stay near their generator.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ZerosNearDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageLevel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PagePolynomials

/-!
# Solutions through a page

Exact lines for the field of a plug may join a generator with the same one and one point more of the
short orbit. If they pass a page outside the plug, there are no other pages. So over the pages
between the handles their zeros stay near the points of the generator, at all times.

## Main definition

* `SeibergWitten.HeegaardPlug.PathSequence.PassesPage`: exact lines through a page outside the plug.

## Main result

* `SeibergWitten.HeegaardPlug.exists_forall_staysNear_page`
-/

open Complex Filter FloerAnalysis HeegaardFloer Manifold Metric Set
open SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

/-- The paths `P` are exact lines for the field of the plug from the label `(x, k)` to the label
`(x, k + 1)`. At some time their spinors are small at a point on a page outside the plug, away from
the short orbit. -/
structure PathSequence.PassesPage {thin : Set (S × ℝ)} (P : PathSequence o)
    (F : PlugField o ι a b c thin T L) (A : Set M) (d : M → Fin 3 → ℝ) (ε D R : ℝ)
    (x : SymmetricProductSpace S g) (k : ℕ) : Prop where
  field_eq (i : ℕ) : P.field i = F.toExactField
  direction_eq : P.direction = d
  eventually_isPathOn : ∀ᶠ i in atTop, ∀ s, LargeField.IsPathOn (P.field i).isFrame
    (fun y => (P.field i).vector (P.direction y) y) (P.field i).field 0 (P.strength i) D s Aᶜ
      (P.path i)
  eventually_isNearLabel : ∀ᶠ i in atTop, ∀ t, (t < -R → IsNearLabel P F ε x k i t) ∧
    (R < t → IsNearLabel P F ε x (k + 1) i t)
  eventually_exists : ∀ᶠ i in atTop, ∃ t, ∃ y ∈ F.slab (11 / 4) (13 / 4), ε ≤ ‖F.winding y‖ ∧
    (t, y) ∈ P.smallSet i

/-- Subsequences. -/
theorem PathSequence.PassesPage.comp {thin : Set (S × ℝ)} {P : PathSequence o}
    {F : PlugField o ι a b c thin T L} {A : Set M} {d : M → Fin 3 → ℝ} {ε D R : ℝ}
    {x : SymmetricProductSpace S g} {k : ℕ} (h : P.PassesPage F A d ε D R x k) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : (P.comp hφ).PassesPage F A d ε D R x k where
  field_eq _ := h.field_eq _
  direction_eq := h.direction_eq
  eventually_isPathOn := hφ.tendsto_atTop.eventually h.eventually_isPathOn
  eventually_isNearLabel := (hφ.tendsto_atTop.eventually h.eventually_isNearLabel).mono
    fun _ hi t => ⟨fun ht => isNearLabel_comp_iff.2 ((hi t).1 ht),
      fun ht => isNearLabel_comp_iff.2 ((hi t).2 ht)⟩
  eventually_exists := hφ.tendsto_atTop.eventually h.eventually_exists

variable [T2Space M] [CompactSpace M] [RiemannSurface S] [CompactSpace S] [ConnectedSpace S]
  {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}

section

variable (hD : IsPlugDiagram a b c T) (hF : IsThinning F) (hA : IsShrinking F A)
  {d : M → Fin 3 → ℝ} (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d) (hd1 : ∀ x, d x ⬝ᵥ d x = 1)
  {x : SymmetricProductSpace S g}
  (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) {k : ℕ}
  (hk : (k + 1 : ℕ) < T)
  (hu : ∀ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g))
    (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) x x u),
    IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u →
      HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
        (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u, hu⟩) 0 → ∀ w, u w = x)

include hD hx hk hu in
/-- **About bounded times** the zeros over the pages tend to the points of the generator, if the
paths pass a page outside the plug. There are no other pages. -/
theorem IsStripSequence.exists_hasTupleLimit_page {D ε R : ℝ} {P : PathSequence o}
    (h : IsStripSequence F A D ε P)
    (hn : ∀ n t, (t < -R → IsNearLabel P (F 0) ε x k n t) ∧
      (R < t → IsNearLabel P (F 0) ε x (k + 1) n t))
    (ht : ∀ n, ∃ t, ∃ y ∈ (F 0).slab (11 / 4) (13 / 4), ε ≤ ‖(F 0).winding y‖ ∧
      (t, y) ∈ P.smallSet n) {χ : ℕ → ℕ} (hχ : StrictMono χ) :
    ∃ (ξ : ℕ → ℕ) (hξ : StrictMono ξ) (N : ℂ → S → ℕ∞) (B E : ℂ → ℂ → ℕ∞),
      HasTupleLimit ((P.comp (hχ.comp hξ)).shift fun _ => R) (F 0) ∅ (fun _ => x) N B E := by
  classical
  have hF := h.isThinning
  have hT := hD.lt
  obtain ⟨h1, h2⟩ := h.isLevelSequence hx hk hχ (τ := fun _ => R) tendsto_natCast_atTop_atTop
    fun n t ht => (hn _ _).2 (by linarith [ht.1])
  obtain ⟨φ, hφ, N, B, E, u, y, l, hL, hy, hl, hB, S₁, R₁, hR₁, hnl⟩ := h1.exists_isLevel hD h2
  have hL' := (hF.hasLimit_iff _).1 hL
  -- the generator below is the same one
  obtain ⟨rfl, rfl⟩ : y = x ∧ l = k := by
    obtain ⟨n, h3, h4⟩ := ((hR₁.eventually_gt_atTop (2 * |R| + |S₁| + 1)).and
      (hφ.tendsto_atTop.eventually (h1.eventually_eq_of_isNearLabel hD h1.isFine))).exists
    have h5 := le_abs_self S₁
    have h6 := le_abs_self R
    have h7 := abs_nonneg R
    have h8 := abs_nonneg S₁
    exact h4 _ hy _ hx _ _ (-(2 * |R| + |S₁| + 1)) (isNearLabel_comp_iff.1
      (hnl n _ ⟨by linarith, by linarith⟩)) ((hF.isNearLabel_iff _).2 (isNearLabel_shift_iff.2
        (isNearLabel_comp_iff.2 ((hn _ _).1 (by linarith)))))
  -- the limit has a point outside the plug
  obtain ⟨ζ₀, w₀, hζ₀, h0⟩ : ∃ ζ w, 2 - ζ.re ∈ Icc (11 / 4) (13 / 4) ∧ B ζ w ≠ 0 := by
    by_contra! h3
    have hK {y} (hy : y ∈ (F 0).slab (11 / 4) (13 / 4) ∧ ε ≤ ‖(F 0).winding y‖) :=
      (F 0).exists_back_eq hT (by norm_num) (by linarith) hy.1 (norm_pos_iff.1
        (h.isFine.pos.trans_le hy.2))
    obtain ⟨n, h4⟩ := (HasLimit.eventually_forall_notMem (r := fun _ => R)
      (K := {y ∈ (F 0).slab (11 / 4) (13 / 4) | ε ≤ ‖(F 0).winding y‖})
      (h.toIsPlugSequence.comp (hχ.comp hφ)) ((hF.hasLimit_iff _).2 hL')
      (((F 0).isCompact_slab _ _).inter_right (isClosed_le continuous_const
        (F 0).contMDiff_winding.continuous.norm)) (fun y hy => by
          obtain ⟨q, hq, -, rfl⟩ := hK hy
          exact (hF.back_eq _).symm ▸ (F 0).back.map_source hq) (fun ζ w hw hζ => by
          rw [hF.back_eq] at hw hζ
          obtain ⟨q, hq, hq1, hq2⟩ := hK hζ
          obtain rfl := (F 0).back.injOn hq hw hq2
          exact h3 ζ w hq1) (2 * |R|)).exists
    obtain ⟨t, y, hy, hy0, hty⟩ := ht (χ (φ n))
    have h5 : -R ≤ t := not_lt.1 fun h5 =>
      ((hn _ t).1 h5).slab_notMem hT h.isFine hx hy hy0 hty
    have h6 : t ≤ R := not_lt.1 fun h6 => ((hn _ t).2 h6).slab_notMem hT h.isFine hx hy hy0 hty
    refine h4 t ?_ y ⟨hy, hy0⟩ hty
    rw [mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> linarith [le_abs_self R, abs_nonneg R]
  have hζT : 2 - ζ₀.re ∈ Ioo (5 / 2) (T + 1 / 2) := ⟨by linarith [hζ₀.1], by linarith [hζ₀.2]⟩
  obtain ⟨k', hk', hl'⟩ := hB (.inl ⟨ζ₀, w₀, hζT, h0⟩)
  obtain ⟨n, hn', hnk, hn0⟩ := hl'.exists_multiplicity
  obtain rfl : n = 0 := by omega
  have hux := hu u hl'.isWhitneyDisk hl'.isHolomorphicDisk (by simpa using hn')
  refine ⟨φ, hφ, N, B, E, hL', fun ζ hζ p hp => ?_, fun ζ hζ p hp => ?_, fun ζ hζ => absurd hζ
    (notMem_empty _)⟩
  · rw [← hl'.count_eq ζ hζ (hn0 (by omega) ζ hζ), stripForm_eq_apply (Ioo_subset_Icc_self hζ), hux]
  -- the polynomials have no other zeros, except for the short orbit
  have h3 := h1.comp hφ
  have hL'' := (hF.hasLimit_iff (χ (φ 0))).2 hL'
  obtain ⟨δ, η, k₀, f, hf⟩ := h3.exists_hasPolynomials hD hL''
  obtain ⟨N', hN', hm, hg⟩ := h3.exists_meetsPlaneAt hD hL'' hf
  have hNN' {ζ p} (hp : (p, 2 - ζ.re) ∈ (F 0).page.source) : N ζ p = N' ζ p :=
    ((hL'.page (ζ, p) hp).eventually_eq
      (((hF.hasLimit_iff _).1 hN').page (ζ, p) hp)).self_of_nhds
  have hS : IsStripLimit (F (χ (φ 0))) N' (f 0) := ⟨hm, hg, fun ζ p hp hζ => by
    rw [hF.page_eq] at hp
    rw [← hNN' hp]
    exact h2 φ hφ N B E hL ζ p (by rwa [hF.page_eq]) hζ⟩
  obtain ⟨-, hζr, hpa, hpb⟩ := (F 0).mem_page_source.1 hp
  have hζ' : ζ.re ≤ 0 ∨ 1 ≤ ζ.re := by
    by_contra! h4
    exact hζ h4
  have h4 : I * (2 - ζ) ≠ I * (2 - ζ₀) := fun h4 => by
    have h5 : ζ.re = ζ₀.re := by simpa using congrArg im h4
    linarith [hζr.1, hζ₀.1]
  have h5 (ζ : ℂ) : (I * (2 - ζ)).im = 2 - ζ.re := by simp
  rw [hNN' hp]
  refine (hS.eq_zero_or_eq_top_of_notMem hN' hD hζr (hζ'.imp (fun h => ⟨h, hpb h⟩)
    fun h => ⟨h, hpa h⟩)).resolve_right (hS.ne_top hN' hD hζr ?_ hpa hpb)
  rw [hf.eq_X_pow_mul (y := y) (R := -2 * R) (σ₀ := I * (2 - ζ₀)) (w₀ := w₀) hT h3.isFine
    (fun p => h3.mem_circleSet)
    (fun q hq => ⟨h3.isSteadyAt (.inl (.inr ((F (χ (φ 0))).back.map_source hq))),
      h3.isBoxAt_backMap hq, hL''.back q hq⟩)
    (fun q hq => ⟨h3.isSteadyAt_tubeMap hq, h3.isBoxAt_tubeMap hq, hL''.short q hq⟩)
    h3.eventually_forall_isNearLabel (fun s hs => .of_forall fun n => (hF.isNearLabel_iff _).2
      (isNearLabel_comp_iff.2 (isNearLabel_shift_iff.2 (isNearLabel_comp_iff.2
        ((hn _ _).1 (by linarith))))))
    ((h5 ζ₀).symm ▸ hζT) (by rwa [← mul_assoc, I_mul_I, neg_one_mul, neg_sub, add_sub_cancel])
    (mem_ball_self one_pos)]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_C]
  refine mul_ne_zero (pow_ne_zero _ (exp_ne_zero _)) (sub_ne_zero.2 fun h6 => h4 ?_)
  refine injOn_exp_div (a := 3 / 4) (b := T + 3 / 4) (by linarith) (by linarith) ?_ ?_ h6
  · rw [mem_preimage, h5]
    constructor <;> linarith [hζr.1, hζr.2]
  · rw [mem_preimage, h5]
    constructor <;> linarith [hζ₀.1, hζ₀.2]

include hD hF hA hd hd1 hx hk hu

/-- **Sequences through a page**: members of them form sequences near the generator. -/
theorem exists_forall_hasDiagonals_page : ∃ ε₁ > 0, ∀ ε < ε₁, (F 0).IsFine ε → ∀ D R : ℝ,
    HasDiagonals F A D ε ∅ (.const _ x) (x, k) (x, k + 1) fun _ n P =>
      P.PassesPage (F n) (A n) d ε D R x k := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_isNearDisc (L := L) (o := o) (ι := ι) hD
  refine ⟨ε₁, hε₁, fun ε hε hfine D R => ⟨fun _ hP => hP, fun hP φ hφ => hP.comp hφ,
    fun hP s z hz => PathSequence.isSteadyAt_shift hP.field_eq hP.eventually_isPathOn
      (hA.isClosed _) ((hA.handles_subset _).trans interior_subset) s hz, fun φ P B hφ hP hB => ?_⟩⟩
  obtain ⟨i, Q, -, hi, hQ⟩ := exists_isStripSequence hD hF hA hd hd1 hfine D hφ
    (fun m => (hP m).field_eq) (fun m => (hP m).direction_eq) (fun m => (hP m).eventually_isPathOn)
    (fun m => (hB m).and_eventually ((hP m).eventually_isNearLabel.and (hP m).eventually_exists)) 0
  have hn (m : ℕ) (t : ℝ) : (t < -R → IsNearLabel Q (F (φ 0)) ε x k m t) ∧
      (R < t → IsNearLabel Q (F (φ 0)) ε x (k + 1) m t) := by
    obtain ⟨⟨-, h2, -⟩, -, -, ⟨h3, h4⟩, -⟩ := hi m
    simp only [hF.isNearLabel_iff (φ _)] at h2 ⊢
    exact ⟨fun ht => ((h2 t).1 ht).congr h3 h4, fun ht => ((h2 t).2 ht).congr h3 h4⟩
  have ht (m : ℕ) : ∃ t, ∃ y ∈ (F (φ 0)).slab (11 / 4) (13 / 4), ε ≤ ‖(F (φ 0)).winding y‖ ∧
      (t, y) ∈ Q.smallSet m := by
    obtain ⟨⟨-, -, t, y, hy, hy0, hty⟩, -, -, ⟨h3, -⟩, -⟩ := hi m
    simp only [PlugField.slab, PlugField.slice, hF.winding_eq] at hy hy0 ⊢
    exact ⟨t, y, hy, hy0, h3 ▸ hty⟩
  refine ⟨id, i, Q, strictMono_id, fun m => ⟨(hi m).1.1, (hi m).2.2.2.1⟩, hQ.strength_pos,
    hQ.toIsPlugSequence, (hF.isNearDisc_iff _).1 (h1 hQ hε ⟨fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ _ => hx.1, fun _ _ _ => hx.2⟩ ?_ hk (empty_subset _) ⟨R, .of_forall hn⟩
        fun χ hχ => ?_)⟩
  · exact (Nat.cast_le.2 k.le_succ).trans_lt hk
  · obtain ⟨ξ, hξ, N, B, E, h2⟩ := hQ.exists_hasTupleLimit_page hD hx hk hu hn ht hχ
    exact ⟨ξ, hξ, fun _ => R, R, N, B, E, tendsto_const_nhds, h2.congr subset_rfl
      fun r hr t => stripForm_eq_apply hr _ _⟩

/-- **The zeros stay near the points of the generator**, if the lines pass a page outside the
plug. -/
theorem exists_forall_staysNear_page {δ : ℕ → ℝ} (hδ : ∀ᶠ n in atTop, 0 < δ n ∧
      ∀ q ∈ (F 0).page.source, q.2 ∈ Ioo (1 + δ n) (2 - δ n) → (F 0).page q ∉ A n) : ∃ ε₁ > 0,
    ∀ ρ ∈ Ioc (0 : ℝ) 1, ∀ O : Set (SymmetricProductSpace S g × SymmetricProductSpace S g),
      (∀ w, O ∈ 𝓝 (w, w)) → ∀ W : Fin g ⊕ Fin g → Set S,
      (∀ j, IsOpen (W j) ∧ range (Sum.elim a b j) ⊆ W j) → ∃ s₁ > 0, ∀ s₀ ∈ Ioo 0 s₁,
    ∀ Z : Set M, IsCompact Z → Z ⊆ (F 0).page.target →
    Disjoint Z (closure {y | ∃ s ∈ Ioo (0 : ℝ) 1, ∃ p ∈ points x, (F 0).page (p, 2 - s) = y}) →
    ∀ ε < ε₁, (F 0).IsFine ε → ∀ D R : ℝ, ∀ᶠ n in atTop,
      ∀ P : PathSequence o, P.PassesPage (F n) (A n) d ε D R x k →
        P.StaysNear (F n) (.const _ x) (δ n) ρ s₀ O W Z := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_forall_hasDiagonals_page hD hF hA hd hd1 hx hk hu
  refine ⟨ε₁, hε₁, fun ρ hρ O hO W hW => ?_⟩
  obtain ⟨s₁, hs₁, h2⟩ := hD.exists_forall_staysNear (M := M) (o := o) (ι := ι) (L := L)
    (x := (x, k)) (y := (x, k + 1)) (u := .const _ x) ⟨fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ _ => hx.1, fun _ _ _ => hx.2⟩ hρ hO hW
  refine ⟨s₁, hs₁, fun s₀ hs₀ Z hZ hZF hZx ε hε hfine D R => ?_⟩
  obtain ⟨_, h3⟩ := h2 s₀ hs₀ (h1 ε hε hfine D R) hF (empty_subset _) hδ hZ
    (hZF.trans subset_union_left) (hZx.mono_right (closure_mono (by
      rintro y ⟨s, hs, t, p, hp, -, h3⟩
      rw [stripForm_eq_apply (Ioo_subset_Icc_self hs)] at hp
      exact ⟨s, hs, p, hp, h3⟩)))
  exact h3

end

end SeibergWitten.HeegaardPlug
