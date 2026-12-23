/-
The twist of a part of multiplicity two, read in a frame from the model.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertIsotopy.TwistLoops
import Canon.Lemmas.Surface.NormalCurve.ReverseHomotopy
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.Twin
import Canon.Surface.CutSystem.Action.Proofs.CurveHomotopy

/-!
# The twist of a frame

Let a part `q` have multiplicity two and `α q + 2 d = 1`. In a frame from the model the twist of
the blocks is an isotopy of the sides that exchanges the heights of polygons in `q`. A small circle
about a spot is homotopic to the circle of the bottom disc, and the twist turns it round, so after
an isotopy of the level it keeps that circle.

## Main results

* `Manifold3.SeifertIsotopy.LevelBlocks.exists_side_correction`
* `Manifold3.SeifertIsotopy.LevelBlocks.exists_twist_of_letters`
* `Manifold3.SeifertIsotopy.LevelBlocks.exists_twistFrame`
-/

open Set Function Topology Complex MarkedSurface
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3.SeifertIsotopy

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  (F : LevelFrame L A A' D D' α β)

/-- The bank of the spot `0` is homotopic in the level to small circles about it, both run from
the top to the left. -/
theorem exists_bankLoop {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 4) :
    ∃ γ δ : ℝ → L, Continuous γ ∧ Periodic γ 1 ∧ (∀ s t, γ s = γ t → ∃ j : ℤ, t = s + j) ∧
      D ∩ L = range (fun t => (γ t : M)) ∧
      (∀ t : ℝ, (δ t : M) =
        F.chart ⟨-(r * Real.sin (2 * π * t)), r * Real.cos (2 * π * t)⟩) ∧
      Surface.LoopHomotopic γ δ := by
  have h0 : (0 : ℂ) ∈ spots := ⟨0, 0, by simp, by simp⟩
  set u₀ : Circle := ⟨I, mem_sphere_zero_iff_norm.2 norm_I⟩
  set w : ℝ → Circle := fun t => u₀ * Circle.exp (2 * π * t) with hw
  have hwc : Continuous w := by fun_prop
  have hwp : Periodic w 1 := fun t => by
    simp [w, mul_add, Circle.exp_add, Circle.exp_two_pi]
  have hwv : ∀ t, (w t : ℂ) = ⟨-Real.sin (2 * π * t), Real.cos (2 * π * t)⟩ := fun t =>
    Complex.ext
      (by rw [hw, Circle.coe_mul, Circle.coe_exp, mul_re, exp_ofReal_mul_I_im]; simp [u₀])
      (by rw [hw, Circle.coe_mul, Circle.coe_exp, mul_im, exp_ofReal_mul_I_re]; simp [u₀])
  -- the radius falls from `1` to that of the small circle
  let R : ℝ → ℝ := fun s => 1 - (1 - (1 + r)⁻¹) * (projIcc 0 1 zero_le_one s : ℝ)
  have hRc : Continuous R := by fun_prop
  have h1r : 0 < 1 + r := by linarith
  have hρ : (4 : ℝ) / 5 < (1 + r)⁻¹ ∧ (1 + r)⁻¹ < 1 := by
    constructor
    · rw [lt_inv_comm₀ (by norm_num) h1r]; norm_num; linarith
    · exact inv_lt_one_of_one_lt₀ (by linarith)
  have hR : ∀ s, R s ∈ Ioo (4 / 5 : ℝ) (6 / 5) := fun s => by
    obtain ⟨h, h'⟩ := (projIcc (0 : ℝ) 1 zero_le_one s).2
    constructor <;> simp only [R] <;> nlinarith [hρ.1, hρ.2]
  have hband : ∀ p : ℝ × ℝ, ((R p.1 : ℂ) * w p.2) ∈ bankBand := fun p => by
    simp only [bankBand, mem_ofPred_eq]
    rw [norm_mul, Circle.norm_coe, mul_one, norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith [(hR p.1).1])]
    exact hR _
  let G : ℝ × ℝ → L := fun p => ⟨F.bankMap 0 ((R p.1 : ℂ) * w p.2), (F.bankMap_mem h0 (hband p)).1⟩
  have hG : Continuous G :=
    ((F.continuousOn_bankMap h0).comp_continuous (by fun_prop) hband).subtype_mk _
  have hval : ∀ t, (G (0, t) : M) = F.bank 0 (w t) := fun t => by
    simp [G, R, projIcc_left, ← F.bankMap_circle]
  refine ⟨fun t => G (0, t), fun t => G (1, t), hG.comp (by fun_prop),
    fun t => Subtype.ext (by rw [hval, hval, hwp]), fun s t h => ?_, ?_, fun t => ?_,
    ⟨G, hG, fun _ => rfl, fun _ => rfl, fun s t => Subtype.ext (by simp [G, hwp t])⟩⟩
  · have e := F.injective_bank 0 h0 ((hval s).symm.trans
      ((congrArg Subtype.val h).trans (hval t)))
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (mul_left_cancel e)
    refine ⟨-j, ?_⟩
    have : 2 * π * (t + j) = 2 * π * s := by rw [hj]; ring
    have := mul_left_cancel₀ (by positivity) this
    push_cast
    linarith
  · rw [← F.range_bank 0 h0]
    ext x
    simp only [mem_range, hval]
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨a, ha⟩ := Circle.exp_surjective (u₀⁻¹ * u)
      refine ⟨a / (2 * π), congrArg _ ?_⟩
      simp only [w, show 2 * π * (a / (2 * π)) = a by field_simp, ha, mul_inv_cancel_left]
    · rintro ⟨t, rfl⟩
      exact ⟨_, rfl⟩
  · have hlt : ‖((R 1 : ℝ) : ℂ) * w t‖ = (1 + r)⁻¹ := by
      rw [norm_mul, Circle.norm_coe, mul_one, norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith [(hR 1).1])]
      simp [R, projIcc_right]
    show F.bankMap 0 _ = _
    rw [F.bankMap_inside (hlt ▸ hρ.2), hlt]
    congr 1
    have hR1 : R 1 = (1 + r)⁻¹ := by simp [R, projIcc_right]
    have hne : ((1 + r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1r.ne'
    rw [hR1, mul_div_cancel_left₀ _ (by simpa using hne), inv_inv, add_sub_cancel_left, zero_add,
      hwv]
    apply Complex.ext <;> simp

end LevelFrame

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {L A A' D F : Set M}

namespace LevelBlocks

omit [T2Space M] [CompactSpace M] in
/-- A map of the model that turns a small circle about the spot `0` round and exchanges the
heights of polygons, read in a frame from the model. -/
theorem exists_twist_model (X : LevelBlocks o L A A') (Φ : LevelFrame L A A' D F X.α X.β)
    {k : M ≃ₜ M} (hk : Homeomorph.IsotopicThrough ⊤ k 1)
    (hkL : k '' (X.blocks.height X.ε ⁻¹' {SeifertBlocks.midValue}) = L)
    (hkA : k '' (X.blocks.height X.ε ⁻¹' Iic SeifertBlocks.midValue) = A)
    (hkA' : k '' (X.blocks.height X.ε ⁻¹' Ici SeifertBlocks.midValue) = A')
    (hchart : ∀ z ∉ spots, Φ.chart z = k (X.blocks.levelChart X.small.2 z)) {q : Fin 3} {d : ℤ}
    {g₀ : M ≃ₜ M} (hg₀ : Homeomorph.IsotopicThrough ⊤ g₀ 1)
    (hlo : g₀ '' (X.blocks.height X.ε ⁻¹' Iic SeifertBlocks.midValue) =
      X.blocks.height X.ε ⁻¹' Iic SeifertBlocks.midValue)
    (hhi : g₀ '' (X.blocks.height X.ε ⁻¹' Ici SeifertBlocks.midValue) =
      X.blocks.height X.ε ⁻¹' Ici SeifertBlocks.midValue)
    {gL : C(↥(X.blocks.height X.ε ⁻¹' {SeifertBlocks.midValue}),
      ↥(X.blocks.height X.ε ⁻¹' {SeifertBlocks.midValue}))}
    (hgL : ∀ x, (gL x : M) = g₀ x)
    (hpoly : ∀ (P : ℕ) (Q : ℤ) (h h' : ℤ → ℝ)
      (c c' : C(Circle, ↥(X.blocks.height X.ε ⁻¹' {SeifertBlocks.midValue}))),
      0 < P → (∀ n, h (n + 2 * (P : ℤ)) = h n + Q) →
      (∀ n, ∀ z : ℤ, h n ≠ z) → (∀ n, ∀ z : ℤ, h' n ≠ z) →
      (∀ n, stripPart n = q → ⌊h (n + 1)⌋ = ⌊h n⌋ + (d - 1) ∨ ⌊h (n + 1)⌋ = ⌊h n⌋ + d) →
      (∀ n, ⌊h' n⌋ = if stripPart n = q then ⌊h (n + 1)⌋ - (d - 1) else ⌊h (n - 1)⌋ + d) →
      (∀ t : ℝ, (c (Circle.exp (2 * π * t)) : M) =
        X.blocks.levelChart X.small.2 (heightLine P h t)) →
      (∀ t : ℝ, (c' (Circle.exp (2 * π * t)) : M) =
        X.blocks.levelChart X.small.2 (heightLine P h' t)) →
      (gL.comp c).Homotopic c')
    (hspot : ∀ (r : ℝ) (c : C(Circle, ↥(X.blocks.height X.ε ⁻¹' {SeifertBlocks.midValue}))),
      0 < r → r < 1 / 2 →
      (∀ t : ℝ, (c (Circle.exp (2 * π * t)) : M) =
        X.blocks.levelChart X.small.2 ⟨-(r * Real.sin (2 * π * t)), r * Real.cos (2 * π * t)⟩) →
      (gL.comp c).Homotopic (c.comp ⟨fun z => z⁻¹, continuous_inv⟩)) :
    ∃ (g : M ≃ₜ M) (gL' : C(L, L)), IsSideIsotopy L A A' g ∧
      (∀ x, (gL' x : M) = g x) ∧ (∀ x, (gL' x : M) = k (g₀ (k⁻¹ x))) ∧
      (∀ (r : ℝ) (δ : ℝ → L), 0 < r → r < 1 / 2 → Continuous δ → Periodic δ 1 →
        (∀ t, (⟨-(r * Real.sin (2 * π * t)), r * Real.cos (2 * π * t)⟩ : ℂ) ∉ spots) →
        (∀ t, (δ t : M) =
          Φ.chart ⟨-(r * Real.sin (2 * π * t)), r * Real.cos (2 * π * t)⟩) →
        Surface.LoopHomotopic (gL' ∘ δ) fun t => δ (-1 * t)) ∧
      ∀ (P : ℕ) (h h' : ℤ → ℝ) (δ δ' : ℝ → L), 0 < P →
        (∀ m, h (m + 2 * (P : ℤ)) = h m + X.α 0) → (∀ m, ∀ z : ℤ, h m ≠ z) →
        (∀ m, ∀ z : ℤ, h' m ≠ z) →
        (∀ m, stripPart m = q → ⌊h (m + 1)⌋ = ⌊h m⌋ + (d - 1) ∨ ⌊h (m + 1)⌋ = ⌊h m⌋ + d) →
        (∀ m, ⌊h' m⌋ = if stripPart m = q then ⌊h (m + 1)⌋ - (d - 1) else ⌊h (m - 1)⌋ + d) →
        Continuous δ → Periodic δ 1 → Continuous δ' → Periodic δ' 1 →
        (∀ t, (δ t : M) = Φ.chart (heightLine P h t)) →
        (∀ t, (δ' t : M) = Φ.chart (heightLine P h' t)) →
        Surface.LoopHomotopic (gL' ∘ δ) δ' := by
  set g₁ : M ≃ₜ M := k * g₀ * k⁻¹ with hg₁
  have himg : ∀ S : Set M, g₀ '' S = S → g₁ '' (k '' S) = k '' S := fun S hS => by
    rw [← image_comp, show ⇑g₁ ∘ ⇑k = ⇑k ∘ ⇑g₀ from funext fun x =>
      congrArg (fun y => k (g₀ y)) (k.symm_apply_apply x), image_comp, hS]
  have hlev : g₀ '' (X.blocks.height X.ε ⁻¹' {SeifertBlocks.midValue}) =
      X.blocks.height X.ε ⁻¹' {SeifertBlocks.midValue} := by
    rw [← Icc_self, ← Ici_inter_Iic, preimage_inter, image_inter g₀.injective, hlo, hhi]
  have hg₁L : g₁ '' L = L := hkL ▸ himg _ hlev
  let eK : ↥(X.blocks.height X.ε ⁻¹' {SeifertBlocks.midValue}) ≃ₜ L :=
    (k.image _).trans (Homeomorph.setCongr hkL)
  have heK : ∀ y, (eK y : M) = k y := fun _ => rfl
  let gL₁ : C(L, L) := ⟨fun x => ⟨g₁ x, hg₁L.le (mem_image_of_mem _ x.2)⟩,
    (g₁.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hpush : ∀ γ γ' : ℝ → L, Continuous γ → Periodic γ 1 → Continuous γ' → Periodic γ' 1 →
      (∀ c c', (∀ t : ℝ, eK (c (Circle.exp (2 * π * t))) = γ t) →
        (∀ t : ℝ, eK (c' (Circle.exp (2 * π * t))) = γ' t) → (gL.comp c).Homotopic c') →
      Surface.LoopHomotopic (gL₁ ∘ γ) γ' := by
    intro γ γ' hγ hγp hγ' hγ'p h
    obtain ⟨c, hc⟩ := Surface.exists_circleMap_of_periodic (eK.symm.continuous.comp hγ)
      (hγp.comp eK.symm)
    obtain ⟨c', hc'⟩ := Surface.exists_circleMap_of_periodic (eK.symm.continuous.comp hγ')
      (hγ'p.comp eK.symm)
    have := Surface.LoopHomotopic.of_homotopic (h c c'
      (fun t => by rw [hc t, comp_apply, eK.apply_symm_apply])
      fun t => by rw [hc' t, comp_apply, eK.apply_symm_apply])
      (γ := fun t => gL (eK.symm (γ t))) (γ' := eK.symm ∘ γ')
      (fun t => by rw [ContinuousMap.comp_apply, hc t]; rfl) hc'
    have h' := this.comp eK.continuous
    rwa [show (⇑eK ∘ fun t => gL (eK.symm (γ t))) = gL₁ ∘ γ from funext fun t => Subtype.ext <| by
        obtain ⟨y, hy⟩ := eK.surjective (γ t)
        show (eK (gL (eK.symm (γ t))) : M) = g₁ (γ t)
        rw [← hy, eK.symm_apply_apply, heK, hgL, heK]
        exact (congrArg (fun y => k (g₀ y)) (k.symm_apply_apply _)).symm,
      show ⇑eK ∘ ⇑eK.symm ∘ γ' = γ' from funext fun t => eK.apply_symm_apply _] at h'
  have hread : ∀ {z : ℂ} {y}, z ∉ spots → (eK y : M) = Φ.chart z →
      (y : M) = X.blocks.levelChart X.small.2 z := fun {z y} hz h =>
    k.injective (by rw [← heK, h, hchart z hz])
  refine ⟨g₁, gL₁, ⟨(hk.mul_one hg₀).mul_one hk.inv_one, hg₁L, hkA ▸ himg _ hlo,
    hkA' ▸ himg _ hhi⟩, fun _ => rfl, fun _ => rfl, fun r δ hr hr' hδc hδp hz hδ => ?_, ?_⟩
  · refine hpush δ _ hδc hδp (hδc.comp (by fun_prop)) (fun t => ?_) fun c c' hc hc' => ?_
    · show δ (-1 * (t + 1)) = δ (-1 * t)
      rw [← hδp (-1 * (t + 1))]; ring_nf
    · rw [show c' = c.comp ⟨fun z => z⁻¹, continuous_inv⟩ from ContinuousMap.ext fun z => by
        obtain ⟨a, rfl⟩ := Circle.exp_surjective z
        refine eK.injective ?_
        rw [show a = 2 * π * (a / (2 * π)) by field_simp, hc', ContinuousMap.comp_apply]
        show _ = eK (c (Circle.exp _)⁻¹)
        rw [← Circle.exp_neg, ← mul_neg, hc, neg_one_mul]]
      exact hspot r c hr hr' fun t => hread (hz t) ((congrArg Subtype.val (hc t)).trans (hδ t))
  · intro P h h' δ δ' hP hh hh1 hh2 hstep hfl hδc hδp hδ'c hδ'p hδ hδ'
    exact hpush δ δ' hδc hδp hδ'c hδ'p fun c c' hc hc' =>
      hpoly P (X.α 0) h h' c c' hP hh hh1 hh2 hstep hfl
        (fun t => hread (heightLine_notMem_spots hh1 t)
          ((congrArg Subtype.val (hc t)).trans (hδ t)))
        fun t => hread (heightLine_notMem_spots hh2 t)
          ((congrArg Subtype.val (hc' t)).trans (hδ' t))

/-- The circle of a bottom disc is not null homotopic in the level. -/
theorem not_loopHomotopic_const (X : LevelBlocks o L A A') (hD : X.IsBottomDisc D) {γ : ℝ → L}
    (hγ : Continuous γ) (hγp : Periodic γ 1) (hγi : ∀ s t, γ s = γ t → ∃ j : ℤ, t = s + j)
    (hDγ : D ∩ L = range fun t => (γ t : M)) (x : L) :
    ¬Surface.LoopHomotopic γ fun _ => x := fun hx => by
  refine hD.1.1.2 ?_
  obtain ⟨c, hc⟩ := Surface.exists_circleMap_of_periodic hγ hγp
  have : CompactSpace L := Surface.IsOfType.compactSpace X.isOfType
  refine ⟨c, (c.continuous.isClosedEmbedding ?_).isEmbedding, ?_,
    nullhomotopic_of_loopHomotopic _ hc hx⟩
  · intro z w h
    obtain ⟨a, rfl⟩ := Circle.exp_surjective z
    obtain ⟨b, rfl⟩ := Circle.exp_surjective w
    rw [show a = 2 * π * (a / (2 * π)) by field_simp,
      show b = 2 * π * (b / (2 * π)) by field_simp, hc, hc] at h
    obtain ⟨j, hj⟩ := hγi _ _ h
    refine (Circle.exp_eq_exp.2 ⟨j, ?_⟩).symm
    field_simp at hj
    linarith
  · ext y
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨a, rfl⟩ := Circle.exp_surjective z
      rw [show a = 2 * π * (a / (2 * π)) by field_simp, hc]
      exact (hDγ.ge ⟨_, rfl⟩).1
    · intro hy
      obtain ⟨t, ht⟩ := hDγ.le (⟨hy, y.2⟩ : (y : M) ∈ D ∩ L)
      exact ⟨_, (hc t).trans (Subtype.ext ht)⟩

/-- An isotopy of the sides that turns a small circle about the spot `0` round is corrected on
the level so that it keeps the circle of the bottom disc. -/
theorem exists_side_correction (X : LevelBlocks o L A A') (hDF : X.IsFramed D F)
    (Φ : LevelFrame L A A' D F X.α X.β) {g₁ : M ≃ₜ M} (hg₁ : IsSideIsotopy L A A' g₁)
    {gL₁ : C(L, L)} (hgL₁ : ∀ x, (gL₁ x : M) = g₁ x)
    (hspot : ∀ (r : ℝ) (δ : ℝ → L), 0 < r → r < 1 / 2 → Continuous δ → Periodic δ 1 →
      (∀ t, (⟨-(r * Real.sin (2 * π * t)), r * Real.cos (2 * π * t)⟩ : ℂ) ∉ spots) →
      (∀ t, (δ t : M) = Φ.chart ⟨-(r * Real.sin (2 * π * t)), r * Real.cos (2 * π * t)⟩) →
      Surface.LoopHomotopic (gL₁ ∘ δ) fun t => δ (-1 * t)) :
    ∃ (g : M ≃ₜ M) (H : unitInterval → L ≃ₜ L), IsSideIsotopy L A A' g ∧ g '' D ∩ L = D ∩ L ∧
      Continuous (fun p : unitInterval × L => H p.1 p.2) ∧ H 0 = Homeomorph.refl L ∧
      ∀ x : L, g x = H 1 (gL₁ x) := by
  -- the twist turns the circle of the bottom disc round
  obtain ⟨γD, δ, hγD, hγDp, hγDi, hD, hδ, hγδ⟩ := Φ.exists_bankLoop (r := 1 / 8) (by norm_num)
    (by norm_num)
  have hz : ∀ t : ℝ, (⟨-(1 / 8 * Real.sin (2 * π * t)), 1 / 8 * Real.cos (2 * π * t)⟩ : ℂ) ∉
      spots := fun t => by
    have := add_notMem_spots (p := 0) (d := ⟨-(1 / 8 * Real.sin (2 * π * t)),
      1 / 8 * Real.cos (2 * π * t)⟩) ⟨0, 0, by simp, by simp⟩ ?_ fun h => ?_
    · simpa using this
    · refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
      have := Real.abs_sin_le_one (2 * π * t)
      have := Real.abs_cos_le_one (2 * π * t)
      simp only [abs_neg, abs_mul]
      norm_num
      linarith
    · have h1 : Real.sin (2 * π * t) = 0 := by simpa using congrArg Complex.re h
      have h2 : Real.cos (2 * π * t) = 0 := by simpa using congrArg Complex.im h
      simpa [h1, h2] using Real.sin_sq_add_cos_sq (2 * π * t)
  have hδc : Continuous δ ∧ Periodic δ 1 := by
    obtain ⟨G, hGc, -, hG1, hGp⟩ := hγδ
    exact ⟨(hGc.comp (Continuous.prodMk_right 1)).congr hG1,
      fun t => by rw [← hG1, ← hG1, hGp]⟩
  have hrev : Surface.LoopHomotopic (gL₁ ∘ γD) fun t => γD (-1 * t) :=
    ((hγδ.comp gL₁.continuous).trans
      (hspot _ δ (by norm_num) (by norm_num) hδc.1 hδc.2 hz hδ)).trans
      (hγδ.symm.comp_mul (.inr rfl))
  have hnull : ∀ x, ¬Surface.LoopHomotopic (gL₁ ∘ γD) fun _ => x := fun x hx => by
    refine X.not_loopHomotopic_const hDF.1 hγD hγDp hγDi hD x ?_
    simpa [← mul_assoc] using (hrev.symm.trans hx).comp_mul (ε := -1) (.inr rfl)
  -- an isotopy of the level carries it back
  obtain ⟨H, hHc, hH0, hH1⟩ := Surface.exists_family_of_loopHomotopic X.isOfType
    (gL₁.continuous.comp hγD) (hγDp.comp gL₁)
    (fun s t h => hγDi s t (Subtype.ext (g₁.injective (by
      simpa only [hgL₁, comp_apply] using congrArg Subtype.val h))))
    (hγD.comp (by fun_prop : Continuous fun t : ℝ => -1 * t))
    (fun t => by
      show γD (-1 * (t + 1)) = γD (-1 * t)
      rw [← hγDp (-1 * (t + 1))]; ring_nf)
    (fun s t h => by
      obtain ⟨j, hj⟩ := hγDi _ _ h
      exact ⟨-j, by push_cast; linarith⟩) hnull hrev
  obtain ⟨k₂, hk₂, hk₂H, hk₂L, hk₂A, hk₂A', -⟩ := X.exists_move H hHc hH0
  have happ : ∀ x : L, (k₂ * g₁) (x : M) = (H 1 (gL₁ x) : M) := fun x => by
    rw [← hk₂H, hgL₁]; rfl
  have hside : IsSideIsotopy L A A' (k₂ * g₁) :=
    ⟨hk₂.mul_one hg₁.isotopic,
      by rw [show ⇑(k₂ * g₁) = k₂ ∘ g₁ from rfl, image_comp, hg₁.image_level, hk₂L],
      by rw [show ⇑(k₂ * g₁) = k₂ ∘ g₁ from rfl, image_comp, hg₁.image_bottom, hk₂A],
      by rw [show ⇑(k₂ * g₁) = k₂ ∘ g₁ from rfl, image_comp, hg₁.image_top, hk₂A']⟩
  refine ⟨k₂ * g₁, H, hside, ?_, hHc, hH0, happ⟩
  conv_lhs => rw [← hside.image_level, ← image_inter (k₂ * g₁).injective, hD]
  rw [hD, ← range_comp]
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨s, hs⟩ := hH1.le (mem_image_of_mem _ (mem_range_self t))
    exact ⟨-1 * s, (congrArg Subtype.val hs).trans (happ _).symm⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := hH1.ge (mem_range_self (-1 * t))
    refine ⟨s, (happ _).trans ?_⟩
    simpa [← mul_assoc] using congrArg Subtype.val hs

/-- **The twist of the letters, read in a frame from the model.** One isotopy of the sides keeps
the bottom circle, exchanges the heights of polygons and is on the level the twist of the blocks
carried by the model, followed by an isotopy of the level. -/
theorem exists_twist_of_letters (X : LevelBlocks o L A A') (hDF : X.IsFramed D F)
    (Φ : LevelFrame L A A' D F X.α X.β)
    {k : M ≃ₜ M} (hk : Homeomorph.IsotopicThrough ⊤ k 1)
    (hkL : k '' (X.blocks.height X.ε ⁻¹' {SeifertBlocks.midValue}) = L)
    (hkA : k '' (X.blocks.height X.ε ⁻¹' Iic SeifertBlocks.midValue) = A)
    (hkA' : k '' (X.blocks.height X.ε ⁻¹' Ici SeifertBlocks.midValue) = A')
    (hchart : ∀ z ∉ spots, Φ.chart z = k (X.blocks.levelChart X.small.2 z)) {q : Fin 3}
    (hq : q ≠ 0) {d : ℤ} {αm am αn an : Fin 3 → ℤ}
    {Bm : SeifertBlocks o αm X.β am X.b} {Bn : SeifertBlocks o αn X.β an X.b}
    (hBm : ∀ ψ, ∀ z ∈ SeifertBlocks.domain, Bm.pants (ψ, z) =
      X.blocks.pants (ψ + Complex.arg (SeifertBlocks.turnMap (Pi.single q d) z), z))
    (hBn : ∀ ψ, ∀ z ∈ SeifertBlocks.domain, Bn.pants (ψ, z) =
      X.blocks.pants (ψ + Complex.arg (SeifertBlocks.turnMap (Pi.single q (d - 1)) z), z))
    (hm : Bm.height X.ε = X.blocks.height X.ε) (hn : Bn.height X.ε = X.blocks.height X.ε)
    {g₀ : M ≃ₜ M} (hg₀ : Homeomorph.IsotopicThrough ⊤ g₀ 1)
    (hlo : g₀ '' (X.blocks.height X.ε ⁻¹' Iic SeifertBlocks.midValue) =
      X.blocks.height X.ε ⁻¹' Iic SeifertBlocks.midValue)
    (hhi : g₀ '' (X.blocks.height X.ε ⁻¹' Ici SeifertBlocks.midValue) =
      X.blocks.height X.ε ⁻¹' Ici SeifertBlocks.midValue)
    {f : C(↥(Bm.height X.ε ⁻¹' {SeifertBlocks.midValue}),
      ↥(Bn.height X.ε ⁻¹' {SeifertBlocks.midValue}))}
    (hf : ∀ x, (f x : M) = g₀ x) {Qm : Quarters ↥(Bm.height X.ε ⁻¹' {SeifertBlocks.midValue})}
    {Qn : Quarters ↥(Bn.height X.ε ⁻¹' {SeifertBlocks.midValue})}
    (hQm : Bm.IsLevelQuarters X.small.2 Qm) (hQn : Bn.IsLevelQuarters X.small.2 Qn)
    {φ : FundamentalGroup _ (Qm.corner 0) →* FundamentalGroup _ (Qn.corner 0)}
    (hφ : IsInducedHom f φ) {K : FundamentalGroup _ (Qn.corner 0)}
    (hK₁ : q = 1 → φ Qm.letters.U = K * (Qn.letters.V * Qn.letters.U⁻¹ * Qn.letters.S *
        Qn.letters.V * Qn.letters.S⁻¹) * K⁻¹ ∧ φ Qm.letters.V = K * Qn.letters.V * K⁻¹ ∧
      φ Qm.letters.S = K * (Qn.letters.S * Qn.letters.V⁻¹) * K⁻¹)
    (hK₂ : q = 2 → φ Qm.letters.U = K * Qn.letters.U * K⁻¹ ∧
      φ Qm.letters.V = K * (Qn.letters.S⁻¹ * Qn.letters.U * Qn.letters.S * Qn.letters.V⁻¹ *
        Qn.letters.U) * K⁻¹ ∧
      φ Qm.letters.S = K * (Qn.letters.U⁻¹ * Qn.letters.S) * K⁻¹) :
    ∃ (g : M ≃ₜ M) (gL₁ : C(L, L)) (H : unitInterval → L ≃ₜ L),
      IsSideIsotopy L A A' g ∧ g '' D ∩ L = D ∩ L ∧ Φ.IsTwist q d g ∧
      Continuous (fun p : unitInterval × L => H p.1 p.2) ∧ H 0 = Homeomorph.refl L ∧
      (∀ x, (gL₁ x : M) = k (g₀ (k⁻¹ x))) ∧ ∀ x : L, g x = H 1 (gL₁ x) := by
  have hlev : ∀ x : ↥(X.blocks.height X.ε ⁻¹' {SeifertBlocks.midValue}),
      g₀ (x : M) ∈ X.blocks.height X.ε ⁻¹' {SeifertBlocks.midValue} := fun x => by
    have hx : X.blocks.height X.ε (x : M) = SeifertBlocks.midValue := x.2
    exact mem_singleton_iff.2 (le_antisymm (hlo.le ⟨x, hx.le, rfl⟩) (hhi.le ⟨x, hx.ge, rfl⟩))
  let gL : C(↥(X.blocks.height X.ε ⁻¹' {SeifertBlocks.midValue}),
      ↥(X.blocks.height X.ε ⁻¹' {SeifertBlocks.midValue})) :=
    ⟨fun x => ⟨g₀ x, hlev x⟩, (g₀.continuous.comp continuous_subtype_val).subtype_mk hlev⟩
  obtain ⟨hpoly₀, hspot₀⟩ := X.blocks.homotopic_twist_loops X.isSweep.pos X.small.1 X.small.2 hq
    hBm hBn hm hn hf hQm hQn hφ hK₁ hK₂ (gL := gL) fun _ => rfl
  obtain ⟨g₁, gL₁, hg₁, hgL₁, hconj, hspot, hpoly⟩ := X.exists_twist_model Φ hk hkL hkA hkA'
    hchart hg₀ hlo hhi (gL := gL) (fun _ => rfl) hpoly₀ hspot₀
  obtain ⟨g, H, hg, hgD, hHc, hH0, happ⟩ := X.exists_side_correction hDF Φ hg₁ hgL₁ hspot
  refine ⟨g, gL₁, H, hg, hgD, fun h hh hh' hstep => ?_, hHc, hH0, hconj, happ⟩
  obtain ⟨P, hPe⟩ : ∃ P : ℕ, (P : ℤ) = X.β 0 := ⟨(X.β 0).toNat, by have := X.two_le 0; omega⟩
  have hP : 0 < P := by have := X.two_le 0; omega
  have hmul : ∀ (f : ℤ → ℝ), (∀ m, f (m + 2) = f m + X.α 0 / X.β 0) →
      ∀ m, f (m + 2 * (P : ℤ)) = f m + X.α 0 := fun f hf m => by
    have : ∀ l : ℕ, f (m + 2 * (l : ℤ)) = f m + l * ((X.α 0 : ℝ) / X.β 0) := fun l => by
      induction l with
      | zero => simp
      | succ l ih =>
        push_cast
        rw [show m + 2 * ((l : ℤ) + 1) = m + 2 * l + 2 by ring, hf, ih]
        ring
    rw [this, ← hPe, Int.cast_natCast, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hP.ne')]
  set h₂ := twinHeights q d h with hh₂def
  have hh₂ : ∀ m, h₂ (m + 2) = h₂ m + X.α 0 / X.β 0 := fun m => by
    simp only [h₂, twinHeights, show stripPart (m + 2) = stripPart m by
      simpa using stripPart_add_two_mul m 1]
    split_ifs
    · rw [show m + 2 + 1 = m + 1 + 2 by ring, hh]; ring
    · rw [show m + 2 - 1 = m - 1 + 2 by ring, hh]; ring
  have hh₂' : ∀ m, ∀ z : ℤ, h₂ m ≠ z := fun m z => by
    simp only [h₂, twinHeights]
    split_ifs
    · exact fun e => hh' (m + 1) (z + (d - 1)) (by push_cast at e ⊢; linarith)
    · exact fun e => hh' (m - 1) (z - d) (by push_cast at e ⊢; linarith)
  have hfl : ∀ m, ⌊h₂ m⌋ =
      if stripPart m = q then ⌊h (m + 1)⌋ - (d - 1) else ⌊h (m - 1)⌋ + d := fun m => by
    simp only [h₂, twinHeights]
    split_ifs
    · exact Int.floor_sub_intCast _ _
    · exact Int.floor_add_intCast _ _
  have hline : ∀ {f : ℤ → ℝ}, (∀ m, f (m + 2) = f m + X.α 0 / X.β 0) →
      (∀ m, ∀ z : ℤ, f m ≠ z) → ∃ γ : ℝ → L, Continuous γ ∧ Periodic γ 1 ∧
        ∀ t, (γ t : M) = Φ.chart (heightLine P f t) := fun {f} hf hf' => by
    refine ⟨fun t => ⟨_, (Φ.chart_mem (heightLine_notMem_spots hf' t)).1⟩,
      (continuous_iff_continuousAt.2 fun t => (Φ.continuousAt_chart
        (heightLine_notMem_spots hf' t)).comp
          (continuous_heightLine _ _).continuousAt).subtype_mk _,
      fun t => Subtype.ext ?_, fun _ => rfl⟩
    show Φ.chart (heightLine _ f (t + 1)) = _
    rw [heightLine_add_one (hmul f hf), Φ.chart_add_lattice (heightLine_notMem_spots hf' t)]
  obtain ⟨δ₁, hδ₁c, hδ₁p, hδ₁⟩ := hline hh hh'
  obtain ⟨δ₂, hδ₂c, hδ₂p, hδ₂⟩ := hline hh₂ hh₂'
  have hhom := hpoly P h h₂ δ₁ δ₂ hP (hmul h hh) hh' hh₂' hstep hfl hδ₁c hδ₁p hδ₂c hδ₂p hδ₁ hδ₂
  refine ⟨H 1 ∘ gL₁ ∘ δ₁, δ₂, fun t => ?_, fun t => ?_,
    (Surface.LoopHomotopic.of_family hHc hH0 (gL₁.continuous.comp hδ₁c)
      (hδ₁p.comp gL₁)).symm.trans hhom⟩
  · rw [← hPe, ← hδ₁]
    exact (happ _).symm
  · rw [← hPe]
    exact hδ₂ t

/-- **The twist of a frame from the model.** -/
theorem exists_twistFrame (X : LevelBlocks o L A A') (hDF : X.IsFramed D F)
    (Φ : LevelFrame L A A' D F X.α X.β) (hΦ : X.IsModelFrame Φ) {q : Fin 3} (hq : q ≠ 0)
    (hβ : X.β q = 2) {d : ℤ} (hd : X.α q + 2 * d = 1) :
    ∃ g : M ≃ₜ M, IsSideIsotopy L A A' g ∧ g '' D ∩ L = D ∩ L ∧ Φ.IsTwist q d g := by
  obtain ⟨k, hk, hkL, hkA, hkA', hchart⟩ := hΦ
  obtain ⟨αm, am, αn, an, Bm, Bn, g₀, f, Qm, Qn, φ, hBm, hBn, hm, hn, hg₀, hlo, hhi, hf, hQm,
    hQn, hφ, K, hK₁, hK₂⟩ := X.blocks.exists_twist X.isSweep.pos X.small.1 X.small.2 hq hβ hd
  obtain ⟨g, -, -, hg, hgD, htw, -⟩ := X.exists_twist_of_letters hDF Φ hk hkL hkA hkA' hchart hq
    hBm hBn hm hn hg₀ hlo hhi hf hQm hQn hφ hK₁ hK₂
  exact ⟨g, hg, hgD, htw⟩

end LevelBlocks

end Manifold3.SeifertIsotopy

end
