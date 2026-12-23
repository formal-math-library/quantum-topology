/-
Diffeomorphisms that respect only the outer parts of the collars.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Basic
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.EndMoves
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Structures

/-!
# From outer collars to collars

A diffeomorphism of thick surfaces with open boundaries that respects the parts of the collars next
to the open boundaries is isotopic to one that respects the collars.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.isSmoothEmbedding_of_apply`
* `StatementNotions.OpenModuli.SurfaceFamily.IsThick.exists_isSmoothIso_isotopy`
* `StatementNotions.OpenModuli.SurfaceFamily.IsThick.exists_isSmoothIso_homotopy`
-/

open ChainFactorization Set Function Topology Manifold
open StableMappingClass.EarleEells
open scoped ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli.SurfaceFamily

attribute [local instance] inhabitedExtendedSimplex

variable {L : Type u} {α α' β β' : OpenClosedBoundary L} {n : ℕ}

/-- A family of open embeddings that respects orientations and labels for one parameter does so for
all parameters. -/
theorem isSmoothEmbedding_of_apply {X : SurfaceFamily α β n} {Y : SurfaceFamily α' β' n}
    {φ : ExtendedSimplex n → X.carrier → Y.carrier} (hφ : IsEmbeddingFamily φ)
    {b₀ : ExtendedSimplex n}
    (ho : ∀ x v, ∃ s t : ℝ, 0 < t ∧ mfderiv (𝓡∂ 2) (𝓡∂ 2) (φ b₀) x (X.J b₀ x v) =
      s • mfderiv (𝓡∂ 2) (𝓡∂ 2) (φ b₀) x v +
        t • Y.J b₀ (φ b₀ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (φ b₀) x v))
    (hl : ∀ (x : (𝓡∂ 2).boundary X.carrier) (y : (𝓡∂ 2).boundary Y.carrier),
      φ b₀ x = y → Y.label y = X.label x) : IsSmoothEmbedding X Y φ := by
  have hK : ∀ b x v, mfderiv (𝓡∂ 2) (𝓡∂ 2) (φ b) x (pullbackEnd φ Y.J b x v) =
      Y.J b (φ b x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (φ b) x v) := mfderiv_pullbackEnd hφ
  refine ⟨hφ, fun b x v => ?_, fun b x y h => ?_⟩
  · obtain ⟨s, t, ht, h1⟩ := X.isComplexFamily.oriented (X.isComplexFamily.comp_self b₀ x)
      (b₀ := b₀) (fun v => ⟨0, 1, one_pos, by simp⟩) b v
    obtain ⟨s', t', ht', h2⟩ := (Y.isComplexFamily.pullback hφ).oriented
      (X.isComplexFamily.comp_self b₀ x) (b₀ := b₀) (fun v => by
        obtain ⟨s, t, ht, h⟩ := ho x v
        obtain ⟨s', t', ht', h'⟩ := exists_eq_smul_add_smul_of_eq (E := Plane) ht h
        refine ⟨s', t', ht', (hφ.isInvertible_mfderiv b₀ x).injective ?_⟩
        rw [hK, map_add, map_smul, map_smul]
        exact h') b v
    obtain ⟨s'', t'', ht'', h3⟩ := exists_eq_smul_add_smul_of_eq (E := Plane) ht' h2
    refine ⟨s + t * s'', t * t'', mul_pos ht ht'', ?_⟩
    have h4 : X.J b x v = (s + t * s'') • v + (t * t'') • pullbackEnd φ Y.J b x v := by
      rw [h1, add_smul, mul_smul, mul_smul, add_assoc, ← smul_add]
      exact congrArg (fun w => s • v + t • w) h3
    rw [h4, map_add, map_smul, map_smul, hK]
  · have hc : Continuous fun b => (⟨φ b x, (hφ.mem_boundary_iff b).2 x.2⟩ :
        (𝓡∂ 2).boundary Y.carrier) :=
      (hφ.contMDiff_uncurry.continuous.comp (Continuous.prodMk_left x.1)).subtype_mk _
    have h1 := (Y.isLocallyConstant_label.comp_continuous hc).apply_eq_of_preconnectedSpace b b₀
    rw [← hl x ⟨φ b₀ x, (hφ.mem_boundary_iff b₀).2 x.2⟩ rfl]
    exact (congrArg Y.label (Subtype.ext h.symm)).trans h1

variable {m : ℕ}

/-- A map respects parts of the ends if it respects parts of the collars. -/
theorem forall_ends_iff {X : SurfaceFamily α β n} {Y : SurfaceFamily α β m}
    {f : X.carrier → Y.carrier} {b : ExtendedSimplex n} {b' : ExtendedSimplex m} {r : ℝ}
    (h0 : 0 < r) (hr : r ≤ 8) :
    (∀ k z, 1 < ‖z.1‖ → ‖z.1‖ < r → f (X.ends b k z) = Y.ends b' k z) ↔
      (∀ i z, radius z < r → f (X.incoming i b z) = Y.incoming i b' z) ∧
        ∀ j z, 8 / r < radius z → f (X.outgoing j b z) = Y.outgoing j b' z := by
  have hz : ∀ z : halfAnnulus, toHalfAnnulus z = z := fun z => Subtype.ext (coe_toHalfAnnulus z.2)
  have hn : ∀ z : EuclideanHalfSpace 2, 1 < ‖z.1‖ → z.1 ≠ 0 := fun z hz =>
    norm_pos_iff.1 (one_pos.trans hz)
  constructor
  · refine fun h => ⟨fun i z hzr => ?_, fun j z hzr => ?_⟩
    · have h1 := h (.inl i) z z.2.1 hzr
      simpa only [ends, Sum.elim_inl, comp_apply, hz] using h1
    · have h1 := halfTurn_mem z.2.1 z.2.2
      have h2 := h (.inr j) (halfTurn z) h1.1 (by
        rw [norm_halfTurn, div_lt_comm₀ (one_pos.trans z.2.1) h0]
        exact hzr)
      simpa only [ends, Sum.elim_inr, comp_apply, halfTurn_halfTurn (hn _ z.2.1), hz] using h2
  · rintro ⟨hi, ho⟩ (i | j) z h1 h2
    · exact hi i _ (by rwa [radius, coe_toHalfAnnulus ⟨h1, h2.trans_le hr⟩])
    · exact ho j (toHalfAnnulus (halfTurn z)) (by
        rwa [radius, coe_toHalfAnnulus (halfTurn_mem h1 (h2.trans_le hr)), norm_halfTurn,
          div_lt_div_iff_of_pos_left (by norm_num) h0 (one_pos.trans h1)])

/-- **From outer collars to collars.** A diffeomorphism of thick surfaces that respects the parts of
the collars next to the open boundaries is isotopic to one that respects the collars, through
diffeomorphisms that respect these parts. -/
theorem IsThick.exists_isSmoothIso_isotopy {X Y : SurfaceFamily α β 0} (hX : X.IsThick)
    (hY : Y.IsThick) {ψ : X.carrier → Y.carrier} (hψ : IsSmoothEmbedding X Y fun _ => ψ)
    (hs : Surjective ψ)
    (hin : ∀ i z, radius z < 2 → ψ (X.incoming i default z) = Y.incoming i default z)
    (hout : ∀ j z, 4 < radius z → ψ (X.outgoing j default z) = Y.outgoing j default z) :
    ∃ Φ : ExtendedSimplex 1 → X.carrier → Y.carrier,
      IsSmoothEmbedding (X.comap fun _ => 0) (Y.comap fun _ => 0) Φ ∧ (∀ b, Surjective (Φ b)) ∧
      (∀ b i z, radius z < 2 → Φ b (X.incoming i default z) = Y.incoming i default z) ∧
      (∀ b j z, 4 < radius z → Φ b (X.outgoing j default z) = Y.outgoing j default z) ∧
      (∀ b : ExtendedSimplex 1, b.1 1 = 0 → Φ b = ψ) ∧
      ∀ b : ExtendedSimplex 1, b.1 1 = 1 → IsSmoothIso X Y fun _ => Φ b := by
  have hψe : ∀ k z, 1 < ‖z.1‖ → ‖z.1‖ < 2 → ψ (X.ends default k z) = Y.ends default k z :=
    (forall_ends_iff two_pos (by norm_num)).2 ⟨hin, fun j z hz => hout j z (by linarith)⟩
  obtain ⟨R, o, e, hR, he, hXe⟩ := hX
  obtain ⟨R', o', e', hR', he', hYe⟩ := hY
  obtain ⟨f, K, hK, hKR, hfK, hf0, hfl, hf2, hf1⟩ := exists_annulusMove one_lt_two
    (by norm_num) (lt_min hR hR')
  obtain ⟨G, hG, hG0⟩ := he.exists_move f hK (fun z hz =>
    ⟨(hKR z hz).1, (hKR z hz).2.trans_le (min_le_left _ _)⟩) hfK
  obtain ⟨G', hG', hG0'⟩ := he'.exists_move f hK (fun z hz =>
    ⟨(hKR z hz).1, (hKR z hz).2.trans_le (min_le_right _ _)⟩) hfK
  have hσ : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ fun b : ExtendedSimplex 1 => b.1 1 ^ 2 :=
    ((contDiff_apply ℝ ℝ 1).pow 2).contMDiff.comp contMDiff_simplexVal
  let Φ : ExtendedSimplex 1 → X.carrier → Y.carrier := fun b x =>
    G'.symm.toFun (b.1 1 ^ 2, ψ (G.toFun (b.1 1 ^ 2, x)))
  have hΦ : IsEmbeddingFamily Φ := (isEmbeddingFamily_move G'.symm hσ).comp
    ((IsEmbeddingFamily.const 1 (hψ.isEmbeddingFamily.isLocalDiffeomorph_apply default)
      (hψ.injective default)).comp (isEmbeddingFamily_move G hσ))
  have hΦ0 : ∀ b : ExtendedSimplex 1, b.1 1 = 0 → Φ b = ψ := fun b h => funext fun x => by
    have h1 : G'.symm.toFun (0, ψ x) = ψ x := by
      conv_lhs => rw [← hG0' 0 hf0 (ψ x)]
      exact G'.left_inv 0 _
    simp only [Φ, h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, hG0 0 hf0, h1]
  have hJ : ∀ b : ExtendedSimplex 1, (X.comap fun _ => 0).J b = X.J default := fun b =>
    congrArg X.J (Subsingleton.elim _ _)
  have hJ' : ∀ b : ExtendedSimplex 1, (Y.comap fun _ => 0).J b = Y.J default := fun b =>
    congrArg Y.J (Subsingleton.elim _ _)
  have hΦs : IsSmoothEmbedding (X.comap fun _ => 0) (Y.comap fun _ => 0) Φ :=
    isSmoothEmbedding_of_apply (b₀ := ⟨![1, 0], by simp⟩) hΦ (by
      rw [hΦ0 _ rfl, hJ, hJ']
      exact hψ.oriented default) (by
      rw [hΦ0 _ rfl]
      exact hψ.label default)
  have hΦe : ∀ (b : ExtendedSimplex 1) k z, 1 < ‖z.1‖ → ‖z.1‖ < 8 →
      ‖(f.toFun (b.1 1 ^ 2, z)).1‖ < 2 → Φ b (X.ends default k z) = Y.ends default k z :=
    fun b k z h1 h8 h2 => by
      have h3 := hfl (b.1 1 ^ 2) z h1
      have h4 := h2.trans (by norm_num : (2 : ℝ) < 8)
      simp only [Φ]
      rw [hXe _ _ _ h1 h8, hG _ _ _ h1 (h8.trans hR), ← hXe default _ _ h3 h4, hψe _ _ h3 h2,
        hYe _ _ _ h3 h4, hYe _ _ _ h1 h8, ← hG' _ _ _ h1 (h8.trans hR')]
      exact G'.left_inv _ _
  have hΦ2 : ∀ b : ExtendedSimplex 1,
      (∀ i z, radius z < 2 → Φ b (X.incoming i default z) = Y.incoming i default z) ∧
      ∀ j z, 8 / 2 < radius z → Φ b (X.outgoing j default z) = Y.outgoing j default z := fun b =>
    (forall_ends_iff two_pos (by norm_num)).1 fun k z h1 h2 =>
      hΦe b k z h1 (h2.trans (by norm_num)) (hf2 _ _ (sq_nonneg _) h2)
  have hΦ' : ∀ b, Surjective (Φ b) := fun b y => by
    obtain ⟨x, hx⟩ := hs (G'.toFun (b.1 1 ^ 2, y))
    refine ⟨G.symm.toFun (b.1 1 ^ 2, x), ?_⟩
    have h1 : G.toFun (b.1 1 ^ 2, G.symm.toFun (b.1 1 ^ 2, x)) = x := G.right_inv _ _
    simp only [Φ]
    rw [h1, hx]
    exact G'.left_inv _ _
  refine ⟨Φ, hΦs, hΦ', fun b => (hΦ2 b).1, fun b j z hz => (hΦ2 b).2 j z (by linarith), hΦ0,
    fun b hb => ?_⟩
  have h8 := (forall_ends_iff (X := X) (Y := Y) (f := Φ b) (b := default) (b' := default)
    (by norm_num : (0 : ℝ) < 8) le_rfl).1 fun k z h1 h2 => hΦe b k z h1 h2 (by
      rw [hb, one_pow]
      exact hf1 z h2.le)
  refine ⟨isSmoothEmbedding_of_apply (b₀ := default) (.const 0 (hΦ.isLocalDiffeomorph_apply b)
    (hΦ.injective b)) ?_ (hΦs.label b), fun _ => hΦ' b, fun i b' z => ?_, fun j b' z => ?_⟩
  · have h1 := hΦs.oriented b
    rwa [hJ, hJ'] at h1
  · rw [Subsingleton.elim b' default]
    exact h8.1 i z z.2.2
  · rw [Subsingleton.elim b' default]
    exact h8.2 j z (by rw [div_self (by norm_num)]; exact z.2.1)

/-- The same with a homotopy. -/
theorem IsThick.exists_isSmoothIso_homotopy {X Y : SurfaceFamily α β 0} (hX : X.IsThick)
    (hY : Y.IsThick) {ψ : X.carrier → Y.carrier} (hψ : IsSmoothEmbedding X Y fun _ => ψ)
    (hs : Surjective ψ)
    (hin : ∀ i z, radius z < 2 → ψ (X.incoming i default z) = Y.incoming i default z)
    (hout : ∀ j z, 4 < radius z → ψ (X.outgoing j default z) = Y.outgoing j default z) :
    ∃ φ : X.carrier → Y.carrier, IsSmoothIso X Y (fun _ => φ) ∧
      ∃ F : C(unitInterval × X.carrier, Y.carrier), (∀ x, F (0, x) = ψ x) ∧ (∀ x, F (1, x) = φ x) ∧
        (∀ t, ∀ x ∈ (𝓡∂ 2).boundary X.carrier, F (t, x) ∈ (𝓡∂ 2).boundary Y.carrier) ∧
        (∀ t i z, radius z < 2 → F (t, X.incoming i default z) = Y.incoming i default z) ∧
        ∀ t j z, 4 < radius z → F (t, X.outgoing j default z) = Y.outgoing j default z := by
  obtain ⟨Φ, hΦ, -, hi, ho, h0, h1⟩ := hX.exists_isSmoothIso_isotopy hY hψ hs hin hout
  let b : unitInterval → ExtendedSimplex 1 := fun t => ⟨![1 - t, t], by simp⟩
  have hb : Continuous b := Continuous.subtype_mk (by fun_prop) _
  refine ⟨Φ (b 1), h1 _ rfl, ⟨fun p => Φ (b p.1) p.2,
    hΦ.isEmbeddingFamily.contMDiff_uncurry.continuous.comp
      ((hb.comp continuous_fst).prodMk continuous_snd)⟩, fun x => congrFun (h0 _ rfl) x,
    fun x => rfl, fun t x hx => (hΦ.isEmbeddingFamily.mem_boundary_iff _).2 hx,
    fun t => hi (b t), fun t => ho (b t)⟩

end StatementNotions.OpenModuli.SurfaceFamily
