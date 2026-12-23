import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Cores.CapAngle
import Canon.Other.Proofs.Lemmas.Topology.HomeomorphPaste

/-!
# The swap of a level inside a body for a cap outside it

A sheet is turned by the difference of a capped angle and its lift. The new sheet is the old one
below the band, has lost the cap inside, and has in its stead a graph over the region of the cap and
the curves of the cap on the edge. If these are homeomorphic to the cap by a map that fixes the
curves, the new sheet is homeomorphic to the old one.

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_capSwap`
* `Canon.Sutured.IsCappedAngle.nonempty_homeomorph_sheet`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
  {k θ θ' : N → ℝ} {δ₀ δ η M : ℝ} {Φ : ℝ → N → N} {X : (x : N) → TangentSpace (𝓡 3) x}
  {A D : Set N} {P : Piece N} {φ φ' : N → ℂ}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- Lines across a band are lines across a narrower one. -/
theorem IsEdgeLines.mono (h : IsEdgeLines k θ δ₀ η M Φ X) {δ' : ℝ} (hδ : δ' ≤ δ₀) :
    IsEdgeLines k θ δ' η M Φ X :=
  ⟨h.continuous, h.map_zero, h.map_add, h.integral, fun x hx => h.speed x (hx.trans hδ),
    fun x hx => h.bound x (hx.trans hδ), fun x hx => h.still x (hx.trans hδ),
    fun x hx => h.transverse x (hx.trans hδ),
    fun x τ hx hτ => h.height x τ (hx.trans hδ) (hτ.trans hδ),
    fun x τ n hx hτ => h.turn x τ n (hx.trans hδ) (hτ.trans hδ)⟩

/-- A whole turn is no value in the first gap. -/
private theorem not_turn_of_mem_Ioo {v : ℝ} (hv : v ∈ Ioo 0 (2 * π)) :
    ¬ ∃ n : ℤ, v = 2 * π * n := by
  rintro ⟨n, rfl⟩
  have h1 : (0 : ℤ) < n := by exact_mod_cast (show (0 : ℝ) < n by nlinarith [hv.1, pi_pos])
  have h2 : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by nlinarith [hv.2, pi_pos])
  omega

variable [SimplyConnectedSpace N]

/-- **The cap swap.** A sheet with a lift over a band and a side in the open piece is turned to one
that lifts to a capped angle there, in its class and without change below the band. -/
theorem Piece.IsSheet.exists_capSwap (hφ : P.IsSheet φ) (hcap : IsCap k θ A D)
    (hl : IsEdgeLines k θ δ₀ η M Φ X) (hδ₀ : 0 < δ₀) (hη : 0 < η)
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ)
    (hK : IsCompact {x | -δ₀ ≤ k x}) (hband : {x | -δ₀ ≤ k x} ⊆ {x | 0 < P.height x})
    (hlift : ∀ x, -δ₀ ≤ k x → φ x = Complex.exp (θ x * Complex.I))
    (hedge : IsPreconnected {x | k x = 0}) (hne : (D ∪ (A ∩ {x | k x = 0})).Nonempty) :
    ∃ δ ∈ Ioo 0 δ₀, ∃ θ', IsCappedAngle k θ θ' δ Φ X A D ∧ ∃ φ', P.IsSheet φ' ∧
      (∀ x, -δ₀ ≤ k x → φ' x = Complex.exp (θ' x * Complex.I)) ∧
      (∀ x, k x ≤ -δ → φ' x = φ x) ∧ EqOn φ' φ P.edge ∧
      ∃ a : N → ℝ, Continuous a ∧ ∀ x, Complex.exp (a x * Complex.I) * φ x = φ' x := by
  obtain ⟨δ, hδ, θ', hθ'⟩ :=
    hcap.exists_isCappedAngle (hl := hl.mono (δ' := δ₀ / 2) (by linarith)) (half_pos hδ₀) hη hk hθ
      (hK.of_isClosed_subset (isClosed_le continuous_const hk.continuous)
        fun x (hx : -(δ₀ / 2) ≤ k x) => show -δ₀ ≤ k x by linarith) hedge hne
  have hδ₀' : δ < δ₀ := by linarith [hδ.2]
  have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hkc := hk.continuous
  set φ' : N → ℂ := fun x => Complex.exp ((θ' x - θ x : ℝ) * Complex.I) * φ x
  have hnew : ∀ x, -δ₀ ≤ k x → φ' x = Complex.exp (θ' x * Complex.I) := fun x hx => by
    simp only [φ', hlift x hx, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hold : ∀ x, k x ≤ -δ → φ' x = φ x := fun x hx => by
    simp [φ', hθ'.eq_below x hx]
  have hedgek : ∀ x, P.height x = 0 → k x < -δ := fun x hx => lt_of_not_ge fun hle =>
    (show 0 < P.height x from hband (show -δ₀ ≤ k x by linarith)).ne' hx
  have hevold : ∀ x, k x < -δ → φ' =ᶠ[𝓝 x] φ := fun x hx =>
    (hkc.continuousAt.eventually (eventually_lt_nhds hx)).mono fun y hy => hold y hy.le
  have hpaireq : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℂ → N → F) (x : N),
      k x < -δ → mfderiv (𝓡 3) 𝓘(ℝ, F) (fun y => g (φ' y) y) x =
        mfderiv (𝓡 3) 𝓘(ℝ, F) (fun y => g (φ y) y) x :=
    fun g x hx => Filter.EventuallyEq.mfderiv_eq
      ((hevold x hx).mono fun y hy => congrArg (fun c => g c y) hy)
  have hsmooth : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ' :=
    contDiff_mul.contMDiff.comp ((((Complex.contDiff_exp.comp
      (Complex.ofRealCLM.contDiff.mul contDiff_const)).contMDiff.comp
        (hθ'.contMDiff.sub hθ))).prodMk_space hφ.contMDiff)
  refine ⟨δ, ⟨hδ.1, hδ₀'⟩, θ', hθ', φ', ⟨hsmooth, fun x hx => ?_, fun x hx h1 => ?_,
    fun x hx h1 => ?_, fun x hx hs h1 => ?_, fun x hx => ?_⟩, hnew, hold,
    fun x hx => hold x (hedgek x hx).le, fun x => θ' x - θ x,
    hθ'.contMDiff.continuous.sub hθ.continuous, fun x => rfl⟩
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hφ.norm_eq_one x hx]
  · rcases lt_or_ge (k x) (-δ) with hlt | hge
    · rw [hpaireq (fun c _ => c.im) x hlt]
      exact hφ.regular x hx ((hevold x hlt).eq_of_nhds.symm.trans h1)
    have hxa : -δ₀ < k x := by linarith
    have hlift' : ∀ᶠ y in 𝓝 x, φ' y = Complex.exp (θ' y * Complex.I) :=
      (hkc.continuousAt.eventually (eventually_gt_nhds hxa)).mono fun y hy => hnew y hy.le
    have hliftφ : ∀ᶠ y in 𝓝 x, φ y = Complex.exp (θ y * Complex.I) :=
      (hkc.continuousAt.eventually (eventually_gt_nhds hxa)).mono fun y hy => hlift y hy.le
    have hθ'n := (exp_mul_I_eq_one_iff_turn _).1 (hlift'.self_of_nhds.symm.trans h1)
    intro h0
    have hz : ∀ v, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ' x v) = 0 := fun v =>
      (mfderiv_im_of_lift ((hθ'.contMDiff x).mdifferentiableAt hd0) hlift' h1 v).symm.trans
        (DFunLike.congr_fun h0 v)
    -- the differential of `θ'` is that of `θ` where `θ` has a turn
    have hreg : (∃ n : ℤ, θ x = 2 * π * n) → (∀ v, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ' x v) =
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) θ x v)) → False := fun hn he => by
      have hφ1 : φ x = 1 := hliftφ.self_of_nhds.trans ((exp_mul_I_eq_one_iff_turn _).2 hn)
      refine hφ.regular x hx hφ1 (ContinuousLinearMap.ext fun v => ?_)
      exact (mfderiv_im_of_lift ((hθ x).mdifferentiableAt hd0) hliftφ hφ1 v).trans
        ((he v).symm.trans (hz v))
    by_cases hC : lineFoot Φ k x ∈ D ∪ A
    · rcases le_or_gt 0 (k x) with h0' | h0'
      · obtain ⟨hn, hxA⟩ := (hθ'.turn_iff x h0').1 hθ'n
        rw [hl.lineFoot_of_nonneg h0'] at hC
        exact hC.elim (fun hD => not_turn_of_mem_Ioo (hcap.mem_Ioo _ hD) hn) hxA
      have he := hθ'.eq_zero x ⟨hge, h0'.le⟩ hC hθ'n
      rcases hge.eq_or_lt with hend | hlt
      · exact hreg ⟨0, by rw [← hθ'.eq_below x hend.ge, he]; simp⟩
          (hθ'.mfderiv_end x hend.symm)
      · exact (hθ'.slope_neg x ⟨hlt, h0'.le⟩ hC he).ne (hz (X x))
    · have hn : ∃ n : ℤ, θ x = 2 * π * n := by
        rcases le_or_gt 0 (k x) with h0' | h0'
        · exact ((hθ'.turn_iff x h0').1 hθ'n).1
        · exact (hθ'.turn_iff_band x ⟨hge, h0'.le⟩ hC).1 hθ'n
      exact hreg hn (hθ'.eventually_eq x hge hC hn)
  · rw [hpaireq (fun c y => (P.height y, c.im)) x (hedgek x hx)]
    exact hφ.transverse x hx ((hold x (hedgek x hx).le).symm.trans h1)
  · rw [hpaireq (fun c y => (P.height y, P.sign y, c.im)) x (hedgek x hx)]
    exact hφ.transverse_sutures x hx hs ((hold x (hedgek x hx).le).symm.trans h1)
  · rw [hold x (hedgek x (P.filled_subset hx).1).le]
    exact hφ.ne_one_of_filled x hx

omit [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] [SimplyConnectedSpace N] in
/-- If the region and curves of a cap are homeomorphic to the cap by a map that fixes the curves,
the swapped sheet is homeomorphic to the old one by a map that is the identity below the band. -/
theorem IsCappedAngle.nonempty_homeomorph_sheet (hθ' : IsCappedAngle k θ θ' δ Φ X A D)
    (hcap : IsCap k θ A D) (hl : IsEdgeLines k θ δ₀ η M Φ X) (hδ : δ ∈ Ioc 0 δ₀)
    (hk : Continuous k) (hθ : Continuous θ) (hK : IsCompact {x | -δ₀ ≤ k x})
    (hband : {x | -δ₀ ≤ k x} ⊆ {x | 0 < P.height x}) (hφ : P.IsSheet φ) (hφ' : P.IsSheet φ')
    (hlift : ∀ x, -δ₀ ≤ k x → φ x = Complex.exp (θ x * Complex.I))
    (hlift' : ∀ x, -δ₀ ≤ k x → φ' x = Complex.exp (θ' x * Complex.I))
    (hold : ∀ x, k x ≤ -δ → φ' x = φ x)
    (e : ↥(D ∪ (A ∩ {x | k x = 0})) ≃ₜ ↥A)
    (he : ∀ p : ↥(D ∪ (A ∩ {x | k x = 0})), (p : N) ∈ A → (e p : N) = p) :
    ∃ H : ↥(P.sheet φ') ≃ₜ ↥(P.sheet φ), ∀ x : ↥(P.sheet φ'), k x ≤ -δ → (H x : N) = x := by
  classical
  set r := lineFoot Φ k
  have hr : Continuous r := hl.continuous_lineFoot hk
  have hδ0 := hδ.1
  have hδle := hδ.2
  have hturn : ∀ {ψ : N → ℂ} {v : N → ℝ}, (∀ x, -δ₀ ≤ k x → ψ x = Complex.exp (v x * Complex.I)) →
      ∀ x, -δ ≤ k x → (x ∈ P.sheet ψ ↔ ∃ n : ℤ, v x = 2 * π * n) := fun hψ x hx => by
    have hxK : -δ₀ ≤ k x := by linarith
    rw [← exp_mul_I_eq_one_iff_turn, ← hψ x hxK]
    exact ⟨And.right, fun h => ⟨(show 0 < P.height x from hband hxK).le, h⟩⟩
  have hsheet := hturn hlift
  have hsheet' := hturn hlift'
  set L : Set N := {x | 0 ≤ k x ∧ ∃ n : ℤ, θ x = 2 * π * n}
  have hrL : ∀ x, -δ ≤ k x → (∃ n : ℤ, θ x = 2 * π * n) → r x ∈ L := by
    rintro x hx ⟨n, hn⟩
    refine ⟨?_, n, (hl.lineFoot_sign hθ (x := x) (by linarith) n).1.1 hn⟩
    rcases le_total 0 (k x) with h | h
    · rwa [show r x = x from hl.lineFoot_of_nonneg h]
    · exact (hl.lineFoot_of_mem ⟨by linarith, h⟩).1.ge
  have hfoot : ∀ x, k x ∈ Icc (-δ) 0 → k (r x) = 0 ∧ Φ (k x) (r x) = x := fun x hx =>
    hl.lineFoot_of_mem ⟨by linarith [hx.1], hx.2⟩
  have hsign₀ : ∀ x, -δ₀ ≤ k x → (θ x = 0 ↔ θ (r x) = 0) := fun x hx => by
    simpa using (hl.lineFoot_sign hθ hx 0).1
  revert e he
  set C := D ∪ (A ∩ {x | k x = 0})
  intro e he
  set G : Set N := {x | k x ∈ Icc (-δ) 0 ∧ r x ∈ C ∧ θ' x = 0}
  set Ab : Set N := {x | -δ ≤ k x ∧ r x ∈ A ∧ θ x = 0}
  set R : Set N := (P.sheet φ ∩ {x | k x ≤ -δ}) ∪ (P.sheet φ ∩ {x | -δ ≤ k x ∧ r x ∈ L \ A})
  have hle : IsClosed {x | k x ≤ -δ} := isClosed_le hk continuous_const
  have hge : IsClosed {x | -δ ≤ k x} := isClosed_le continuous_const hk
  have hGc : IsClosed G := (isClosed_Icc.preimage hk).inter ((hcap.isClosed_union.preimage hr).inter
    (isClosed_eq hθ'.contMDiff.continuous continuous_const))
  have hAbc : IsClosed Ab :=
    hge.inter ((hcap.isClosed.preimage hr).inter (isClosed_eq hθ continuous_const))
  have hSc := hφ.isCompact_sheet.isClosed
  have hRc : IsClosed R :=
    (hSc.inter hle).union (hSc.inter (hge.inter (hcap.isClosed_rest.preimage hr)))
  -- the parts of the two sheets
  have hGsub : G ⊆ P.sheet φ' := fun x hx => (hsheet' x hx.1.1).2 ⟨0, by simp [hx.2.2]⟩
  have hAbsub : Ab ⊆ P.sheet φ := fun x hx => (hsheet x hx.1).2 ⟨0, by simp [hx.2.2]⟩
  have hRsub : R ⊆ P.sheet φ' := by
    rintro x (⟨⟨h1, h2⟩, h3⟩ | ⟨h1, hx, hxL, hxA⟩)
    · exact ⟨h1, (hold x h3).trans h2⟩
    refine (hsheet' x hx).2 ?_
    rcases le_or_gt 0 (k x) with h0 | h0
    · refine (hθ'.turn_iff x h0).2 ⟨(hsheet x hx).1 h1, ?_⟩
      rwa [show r x = x from hl.lineFoot_of_nonneg h0] at hxA
    · refine (hθ'.turn_iff_band x ⟨hx, h0.le⟩ ?_).2 ((hsheet x hx).1 h1)
      rintro (hD | hA)
      exacts [not_turn_of_mem_Ioo (hcap.mem_Ioo _ hD) hxL.2, hxA hA]
  have hcover' : ∀ x ∈ P.sheet φ', x ∈ G ∨ x ∈ R := by
    intro x hx
    rcases le_or_gt (k x) (-δ) with h | h
    · exact .inr (.inl ⟨⟨hx.1, (hold x h).symm.trans hx.2⟩, h⟩)
    have hn := (hsheet' x h.le).1 hx
    rcases le_or_gt 0 (k x) with h0 | h0
    · obtain ⟨hθn, hxA⟩ := (hθ'.turn_iff x h0).1 hn
      refine .inr (.inr ⟨(hsheet x h.le).2 hθn, h.le, ?_⟩)
      rw [show r x = x from hl.lineFoot_of_nonneg h0]
      exact ⟨⟨h0, hθn⟩, hxA⟩
    · by_cases hC : r x ∈ D ∪ A
      · refine .inl ⟨⟨h.le, h0.le⟩, hC.imp id fun hA => ⟨hA, (hfoot x ⟨h.le, h0.le⟩).1⟩,
          hθ'.eq_zero x ⟨h.le, h0.le⟩ hC hn⟩
      · have hθn := (hθ'.turn_iff_band x ⟨h.le, h0.le⟩ hC).1 hn
        exact .inr (.inr ⟨(hsheet x h.le).2 hθn, h.le, hrL x h.le hθn, fun hA => hC (.inr hA)⟩)
  have hcover : ∀ x ∈ P.sheet φ, x ∈ Ab ∨ x ∈ R := by
    intro x hx
    rcases le_or_gt (k x) (-δ) with h | h
    · exact .inr (.inl ⟨hx, h⟩)
    have hn := (hsheet x h.le).1 hx
    by_cases hA : r x ∈ A
    · exact .inl ⟨h.le, hA, (hsign₀ x (by linarith)).2 (hcap.subset hA).2⟩
    · exact .inr (.inr ⟨hx, h.le, hrL x h.le hn, hA⟩)
  -- the graph over the cap and curves
  have hGcomp : CompactSpace G := isCompact_iff_compactSpace.1 (hK.of_isClosed_subset hGc
    fun x hx => show -δ₀ ≤ k x by linarith [hx.1.1])
  let f₁ : G → ↥C := fun x => ⟨r x, x.2.2.1⟩
  have hf₁ : Bijective f₁ := by
    refine ⟨fun x y hxy => ?_, fun p => ?_⟩
    · have hp : r x = r y := congrArg Subtype.val hxy
      obtain ⟨s, -, -, -, huniq⟩ := hθ'.existsUnique (r x) x.2.2.1
      have key : ∀ z : G, r z = r x → k z = s := fun z hz => huniq (k z) z.2.1 (by
        rw [← hz, (hfoot z z.2.1).2]
        exact z.2.2.2)
      refine Subtype.ext ?_
      rw [← (hfoot x x.2.1).2, ← (hfoot y y.2.1).2, key x rfl, key y hp.symm, hp]
    · have hp0 : k (p : N) = 0 := p.2.elim (fun h => hcap.subset_edge h) And.right
      obtain ⟨s, hs, hs0, -, -⟩ := hθ'.existsUnique p p.2
      have hs' : s ∈ Icc (-δ₀) 0 := ⟨by linarith [hs.1], hs.2.le⟩
      have hrs : r (Φ s p) = p := hl.lineFoot_line hp0 hs'
      refine ⟨⟨Φ s p, ?_, hrs.symm ▸ p.2, hs0⟩, Subtype.ext hrs⟩
      rw [hl.height_foot hp0 (abs_le.2 ⟨hs'.1, by linarith [hs.2]⟩)]
      exact Ico_subset_Icc_self hs
  let g₁ : G ≃ₜ ↥C := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f₁ hf₁)
    ((hr.comp continuous_subtype_val).subtype_mk _)
  -- the cap with its collar
  have hAcomp : IsCompact A := hK.of_isClosed_subset hcap.isClosed fun x hx =>
    show -δ₀ ≤ k x by linarith [(hcap.subset hx).1]
  set σ : ℝ → ℝ := fun s => max 0 ((δ - s) / 2)
  set τ : ℝ → ℝ := fun s => max 0 (δ - s)
  have hσ : Continuous σ := continuous_const.max (by fun_prop)
  have hτ : Continuous τ := continuous_const.max (by fun_prop)
  have hmove : ∀ x, -δ ≤ k x → r x ∈ A → θ x = 0 → ∀ t, |k x + t| ≤ δ₀ → |k x| ≤ δ₀ →
      -δ ≤ k x + t → θ (Φ t x) = 0 ∧ k (Φ t x) = k x + t ∧ r (Φ t x) ∈ A := by
    intro x hx hA h0 t ht hx0 htlo
    have hz : ∀ u ∈ uIcc 0 t, |k x + u| ≤ δ₀ ∧ -δ ≤ k x + u := fun u hu => by
      rw [abs_le] at ht hx0 ⊢
      rcases le_total 0 t with h | h <;> simp [h] at hu <;> refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith
    have hval : ∀ u ∈ uIcc 0 t, θ (Φ u x) = 0 ∧ k (Φ u x) = k x + u := fun u hu =>
      ⟨by simpa using hl.turn x u 0 hx0 (hz u hu).1 (by simpa using h0),
        hl.height x u hx0 (hz u hu).1⟩
    refine ⟨(hval t right_mem_uIcc).1, (hval t right_mem_uIcc).2, ?_⟩
    have hsub : (fun u => r (Φ u x)) '' uIcc 0 t ⊆ A ∪ (L \ A) := by
      rintro _ ⟨u, hu, rfl⟩
      have : r (Φ u x) ∈ L := hrL _ ((hval u hu).2.symm ▸ (hz u hu).2)
        ⟨0, by simpa using (hval u hu).1⟩
      by_cases h : r (Φ u x) ∈ A
      exacts [.inl h, .inr ⟨this, h⟩]
    have hpre : IsPreconnected ((fun u => r (Φ u x)) '' uIcc 0 t) := isPreconnected_uIcc.image _
      (hr.comp (hl.continuous.comp (continuous_id.prodMk continuous_const))).continuousOn
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hpre A (L \ A) hcap.isClosed
      hcap.isClosed_rest hsub (by rw [inter_sdiff_self, inter_empty]) with h | h
    · exact h ⟨t, right_mem_uIcc, rfl⟩
    · exact absurd hA fun hA => (h ⟨0, left_mem_uIcc, rfl⟩).2 (by simpa [hl.map_zero] using hA)
  have hup : ∀ x ∈ Ab, 0 ≤ k (Φ (σ (k x)) x) ∧ Φ (σ (k x)) x ∈ A ∧
      Φ (-τ (k (Φ (σ (k x)) x))) (Φ (σ (k x)) x) = x := by
    intro x hx
    rcases le_or_gt δ (k x) with h | h
    · have h1 : σ (k x) = 0 := max_eq_left (by linarith)
      have h2 : τ (k x) = 0 := max_eq_left (by linarith)
      rw [h1, hl.map_zero, h2, neg_zero, hl.map_zero]
      refine ⟨by linarith, ?_, rfl⟩
      have := hx.2.1
      rwa [show r x = x from hl.lineFoot_of_nonneg (by linarith)] at this
    · have h1 : σ (k x) = (δ - k x) / 2 := max_eq_right (by linarith)
      obtain ⟨-, h3, h4⟩ := hmove x hx.1 hx.2.1 hx.2.2 (σ (k x))
        (abs_le.2 ⟨by linarith [hx.1], by linarith⟩) (abs_le.2 ⟨by linarith [hx.1], by linarith⟩)
        (by linarith [hx.1])
      have h0 : 0 ≤ k (Φ (σ (k x)) x) := by linarith [hx.1]
      refine ⟨h0, by rwa [show r _ = _ from hl.lineFoot_of_nonneg h0] at h4, ?_⟩
      rw [← hl.map_add, show τ (k (Φ (σ (k x)) x)) = σ (k x) from
        (max_eq_right (by linarith)).trans (by rw [h3, h1]; ring), neg_add_cancel, hl.map_zero]
  have hdown : ∀ y ∈ A, Φ (-τ (k y)) y ∈ Ab ∧ Φ (σ (k (Φ (-τ (k y)) y))) (Φ (-τ (k y)) y) = y := by
    intro y hy
    obtain ⟨hy0, hyθ⟩ := hcap.subset hy
    have hry : r y ∈ A := by rwa [show r y = y from hl.lineFoot_of_nonneg hy0]
    rcases le_or_gt δ (k y) with h | h
    · have h1 : σ (k y) = 0 := max_eq_left (by linarith)
      have h2 : τ (k y) = 0 := max_eq_left (by linarith)
      rw [h2, neg_zero, hl.map_zero, h1, hl.map_zero]
      exact ⟨⟨by linarith, hry, hyθ⟩, rfl⟩
    · have h2 : τ (k y) = δ - k y := max_eq_right (by linarith)
      obtain ⟨h3, h4, h5⟩ := hmove y (by linarith) hry hyθ (-τ (k y))
        (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)
      refine ⟨⟨show -δ ≤ k _ by linarith, h5, h3⟩, ?_⟩
      rw [← hl.map_add, show σ (k (Φ (-τ (k y)) y)) = τ (k y) from
        (max_eq_right (by linarith)).trans (by rw [h4, h2]; ring), add_neg_cancel, hl.map_zero]
  let g₂ : Ab ≃ₜ A :=
    { toFun := fun x => ⟨Φ (σ (k x)) x, (hup x x.2).2.1⟩
      invFun := fun y => ⟨Φ (-τ (k y)) y, (hdown y y.2).1⟩
      left_inv := fun x => Subtype.ext (hup x x.2).2.2
      right_inv := fun y => Subtype.ext (hdown y y.2).2
      continuous_toFun := (hl.continuous.comp
        (((hσ.comp hk).comp continuous_subtype_val).prodMk continuous_subtype_val)).subtype_mk _
      continuous_invFun := (hl.continuous.comp
        ((((hτ.comp hk).neg).comp continuous_subtype_val).prodMk
          continuous_subtype_val)).subtype_mk _ }
  let E : G ≃ₜ Ab := (g₁.trans e).trans g₂.symm
  -- below the band the graph is the collar
  have hEid : ∀ x : G, k (x : N) ≤ -δ → (E x : N) = x := by
    intro x hx
    have hk0 : k (x : N) = -δ := le_antisymm hx x.2.1.1
    have hθ0 : θ (x : N) = 0 := (hθ'.eq_below x hx).symm.trans x.2.2.2
    have hA : r (x : N) ∈ A := x.2.2.1.elim
      (fun hD => absurd ((hsign₀ x (by linarith)).1 hθ0) (hcap.mem_Ioo _ hD).1.ne') And.left
    show Φ (-τ (k (e (g₁ x) : N))) (e (g₁ x) : N) = x
    have hfix : ((e (g₁ x) : A) : N) = r x := he (g₁ x) hA
    simp only [hfix]
    have h2 : τ (k (r (x : N))) = δ := by
      rw [(hfoot x x.2.1).1]
      exact (max_eq_right (by linarith)).trans (sub_zero δ)
    rw [h2, ← hk0]
    exact (hfoot x x.2.1).2
  have hmeet : ∀ x, x ∈ Ab → x ∈ R → k x = -δ := by
    rintro x ⟨h1, h2, -⟩ (⟨-, h3⟩ | ⟨-, -, -, h4⟩)
    exacts [le_antisymm h3 h1, absurd h2 h4]
  have hmeet' : ∀ x, x ∈ G → x ∈ R → k x = -δ := by
    rintro x ⟨h1, h2, -⟩ (⟨-, h3⟩ | ⟨-, -, h4, h5⟩)
    · exact le_antisymm h3 h1.1
    · rcases h2 with hD | ⟨hA, -⟩
      exacts [absurd h4.2 (not_turn_of_mem_Ioo (hcap.mem_Ioo _ hD)), absurd hA h5]
  have : CompactSpace (P.sheet φ') := isCompact_iff_compactSpace.1 hφ'.isCompact_sheet
  let cG : ↥{x : P.sheet φ' | (x : N) ∈ G} ≃ₜ G :=
    { toFun := fun x => ⟨_, x.2⟩
      invFun := fun x => ⟨⟨_, hGsub x.2⟩, x.2⟩
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let cA : Ab ≃ₜ ↥{x : P.sheet φ | (x : N) ∈ Ab} :=
    { toFun := fun x => ⟨⟨_, hAbsub x.2⟩, x.2⟩
      invFun := fun x => ⟨_, x.2⟩
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have hRφ : R ⊆ P.sheet φ := union_subset inter_subset_left inter_subset_left
  let cR : ↥{x : P.sheet φ' | (x : N) ∈ R} ≃ₜ ↥{x : P.sheet φ | (x : N) ∈ R} :=
    { toFun := fun x => ⟨⟨_, hRφ x.2⟩, x.2⟩
      invFun := fun x => ⟨⟨_, hRsub x.2⟩, x.2⟩
      continuous_toFun :=
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun :=
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
  obtain ⟨H, hHG, hHR⟩ := exists_homeomorph_paste (A := {x : P.sheet φ' | (x : N) ∈ G})
    (B := {x : P.sheet φ' | (x : N) ∈ R}) (A' := {x : P.sheet φ | (x : N) ∈ Ab})
    (B' := {x : P.sheet φ | (x : N) ∈ R}) (hGc.preimage continuous_subtype_val)
    (hRc.preimage continuous_subtype_val) (eq_univ_of_forall fun x => hcover' x x.2)
    (eq_univ_of_forall fun x => hcover x x.2) ((cG.trans E).trans cA) cR
    (fun x hG hR => Subtype.ext (hEid ⟨x, hG⟩ (hmeet' _ hG hR).le))
    (fun x hx => by
      have hkE := hmeet _ (E (cG x)).2 hx
      -- the collar reaches the end of the band over the curves only
      have hk0 : k ((g₂ (E (cG x))) : N) = 0 := by
        show k (Φ (σ (k _)) _) = 0
        obtain ⟨-, h, -⟩ := hmove _ (E (cG x)).2.1 (E (cG x)).2.2.1 (E (cG x)).2.2.2 (σ (k _))
          (by rw [hkE, show σ (-δ) = δ from (max_eq_right (by linarith)).trans (by ring)]
              simp [(hδ0.trans_le hδle).le])
          (by rw [hkE, abs_neg, abs_of_pos hδ0]; exact hδle)
          (by rw [hkE, show σ (-δ) = δ from (max_eq_right (by linarith)).trans (by ring)]; linarith)
        rw [h, hkE, show σ (-δ) = δ from (max_eq_right (by linarith)).trans (by ring)]
        ring
      have heq : g₂ (E (cG x)) = e (g₁ (cG x)) := g₂.apply_symm_apply _
      rw [heq] at hk0
      have hmem : ((e (g₁ (cG x))) : N) ∈ C := .inr ⟨(e (g₁ (cG x))).2, hk0⟩
      have hfix : g₁ (cG x) = ⟨_, hmem⟩ := e.injective (Subtype.ext
        (he (⟨_, hmem⟩ : ↥C) (e (g₁ (cG x))).2).symm)
      have hA : r (x : N) ∈ A := by
        rw [show r (x : N) = ((e (g₁ (cG x)) : A) : N) from congrArg Subtype.val hfix]
        exact (e (g₁ (cG x))).2
      obtain ⟨s, -, -, hsA, huniq⟩ := hθ'.existsUnique _ x.2.2.1
      have hs : k (x : N) = -δ := (huniq _ x.2.1 (by
        rw [(hfoot _ x.2.1).2]; exact x.2.2.2)).trans (hsA.2 hA)
      exact .inl ⟨⟨x.1.2.1, (hold _ hs.le).symm.trans x.1.2.2⟩, hs.le⟩)
  refine ⟨H, fun x hx => ?_⟩
  exact congrArg Subtype.val (hHR ⟨x, .inl ⟨⟨x.2.1, (hold x hx).symm.trans x.2.2⟩, hx⟩⟩)

end Canon.Sutured

end
