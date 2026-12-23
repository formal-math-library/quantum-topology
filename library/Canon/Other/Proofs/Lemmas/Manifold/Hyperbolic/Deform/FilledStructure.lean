import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.FilledCompletion
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.ModelExists
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.Raise
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CoreChart
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.HolonomyGroup
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.TruncationCuspData
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.DevelopedCompletion
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.GaussianCusp

/-!
# The completion of a deformed structure is the filled manifold

A structure that near every cusp of a horoball truncation is developed by the end model, with
coprime pairs or `∞` as coefficients, is completed by every Dehn filling of the truncation with
these coefficients: the axes of the filled ends become the cores of the solid tori.

## Main results

* `Canon.DeformedEnd.IsDevelopedEnds.exists_isCompletedBy`
* `Canon.DeformedEnd.IsDevelopedEnds.isUniformizingGroup_filling`
-/

noncomputable section

open Set Topology
open scoped MatrixGroups

namespace Canon.DeformedEnd

open UpperHalfSpace3 LatticeCusp
open Manifold.CollaredDisc (direction)

/-- The shear is linear on real combinations of `1` and the old modulus. -/
theorem shearBase_combination {τ₀ : ℂ} (h₀ : τ₀.im ≠ 0) (τ : ℂ) (x y : ℝ) :
    shearBase τ₀ τ (x + y * τ₀) = x + y * τ := by
  have : (y * τ₀.im) / τ₀.im = y := by field_simp
  apply Complex.ext <;> simp [shearBase, this] <;> ring

variable {ι M : Type*} [TopologicalSpace M] [Finite ι]
  {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)} {h : ι → ℝ}
  {a b : ι → ℂ} {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {e : ι → Torus → M}
  {D : HyperbolicDevelopingPair Γ} {k : ι → SL(2, ℂ)} {T u : ι → ℂ} {H₀ : ι → ℝ}

/-- A structure developed by the end models is completed by every filling with its coefficients,
by an embedding homotopic to the map of the truncation, and the holonomy group uniformizes the
interior of the filling. -/
theorem IsDevelopedEnds.exists_isCompletedBy
    (H : IsHoroballTruncationBy Γ g h a b j e)
    (hE : IsDevelopedEnds H.meridianFrame (fun i => a i / b i) H₀ D k T u)
    (φ : manifoldInterior 3 M ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3)
    (hφ : (φ : C(manifoldInterior 3 M, MulAction.orbitRel.Quotient Γ UpperHalfSpace3)).Homotopic
      ⟨fun x => j x, H.isEmbedding.continuous.comp continuous_subtype_val⟩)
    {d : ι → PrimitiveSurgeryCoefficient} (hnone : ∀ i, d i = none → u i = 0)
    (hsome : ∀ i (hi : (d i).isSome),
      u i * ((((d i).get hi).1.1 : ℂ) + (((d i).get hi).1.2 : ℂ) * T i) =
        2 * Real.pi * Complex.I)
    {N : Type*} [TopologicalSpace N] (jN : C(M, N))
    {tori₀ : {i : ι // (d i).isSome} → SolidTorus → N}
    (hfill : IsDehnFillingBy (fun i : {i : ι // (d i).isSome} => e i.1)
      (fun i => Slope.ofCoprime _ _ ((d i.1).get i.2).2) jN tori₀) :
    (∃ κ : C(manifoldInterior 3 M, N), IsCompletedBy φ D κ ∧
      (jN.restrict (manifoldInterior 3 M)).HomotopicWith κ fun g => range g ⊆ range κ) ∧
      IsUniformizingGroup D.holonomy.range (manifoldInterior 3 N) := by
  classical
  -- truncate above the heights where the model develops
  set h' : ι → ℝ := fun i => max (h i) (‖b i‖ * (H₀ i + 1))
  obtain ⟨j', H', G₀, hG₀⟩ := H.exists_raise (h' := h') fun i => le_max_left _ _
  have hb : ∀ i, 0 < ‖b i‖ := fun i => norm_pos_iff.2 (H.meridian_ne_zero i)
  have hlevel : ∀ i, H₀ i < h' i / ‖b i‖ := fun i => by
    rw [lt_div_iff₀ (hb i)]
    have : (‖b i‖ * (H₀ i + 1)) ≤ h' i := le_max_right _ _
    nlinarith [hb i]
  obtain ⟨η, En, hEn⟩ := H'.exists_cuspEnds
  have hD := H.isCuspData (h' := fun i => h i / ‖b i‖)
    fun i => (mul_div_cancel₀ _ (hb i).ne').ge
  have := H.isUniformizingGroup.properlyDiscontinuous
  have : T2Space (MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
    t2Space_of_properlyDiscontinuousSMul_of_t2Space
  have : T2Space M := H.isEmbedding.t2Space
  have : Nonempty M := H.nonempty
  have he : ∀ i, Continuous (e i) := fun i =>
    H.isEmbedding_torus.continuous.comp (continuous_sigmaMk (i := i))
  obtain ⟨tori, A, kN, v, W, hm, ⟨G₁, hG₁⟩, hvW⟩ :=
    hEn.exists_isFilledModel_of_isDehnFillingBy H'.isEmbedding H'.linearIndependent he hfill
  -- the quotient of the completed structure and the developing map into it
  have hΓ' := isUniformizingGroup_range hD hE
  set Γ' := D.holonomy.range
  let pr : UpperHalfSpace3 → MulAction.orbitRel.Quotient Γ' UpperHalfSpace3 :=
    Quotient.mk (MulAction.orbitRel Γ' UpperHalfSpace3)
  have := hΓ'.properlyDiscontinuous
  have : T2Space (MulAction.orbitRel.Quotient Γ' UpperHalfSpace3) :=
    t2Space_of_properlyDiscontinuousSMul_of_t2Space
  have hpr : IsLocalHomeomorph pr := by
    have : IsCancelSMul Γ' UpperHalfSpace3 :=
      isCancelSMul_iff_eq_one_of_smul_eq.2 hΓ'.eq_one_of_smul_eq
    exact (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
      (G := Γ') (E := UpperHalfSpace3)).isCoveringMap.isLocalHomeomorph
  have hpr_eq : ∀ {p q}, pr p = pr q ↔ ∃ γ : Γ, D.holonomy γ q = p := fun {p q} =>
    ⟨fun hpq => by
      obtain ⟨⟨_, γ, rfl⟩, hγ⟩ := MulAction.orbitRel_apply.1 (Quotient.exact hpq)
      exact ⟨γ, hγ⟩,
    fun ⟨γ, hγ⟩ => Quotient.sound (MulAction.orbitRel_apply.2 ⟨⟨_, γ, rfl⟩, hγ⟩)⟩
  let Φ : MulAction.orbitRel.Quotient Γ UpperHalfSpace3 →
      MulAction.orbitRel.Quotient Γ' UpperHalfSpace3 :=
    Quotient.lift (fun p => pr (D.developingMap p)) (by
      rintro p q ⟨γ, rfl⟩
      exact hpr_eq.2 ⟨γ, (D.map_smul γ q).symm⟩)
  have hΦinj : Function.Injective Φ := fun x y hxy => by
    obtain ⟨p, rfl⟩ := Quotient.mk_surjective x
    obtain ⟨q, rfl⟩ := Quotient.mk_surjective y
    obtain ⟨γ, hγ⟩ := hpr_eq.1 hxy
    exact Quotient.sound (MulAction.orbitRel_apply.2
      (exists_smul_eq_of_holonomy_developingMap hD hE hγ))
  have hΦ : IsOpenEmbedding Φ := by
    have hl := hpr.comp D.isLocalHomeomorph
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap (hl.continuous.quotient_lift _)
      hΦinj fun O hO => ?_
    rw [← image_preimage_eq O Quotient.mk_surjective, ← image_comp]
    exact hl.isOpenMap _ (hO.preimage continuous_quotient_mk')
  have hZ : ∀ y : MulAction.orbitRel.Quotient Γ' UpperHalfSpace3, y ∈ manifoldInterior 3 _ :=
    fun y => by
      obtain ⟨p, rfl⟩ := Quotient.mk_surjective y
      obtain ⟨c, hc, hce⟩ := hpr p
      show pr p ∈ _
      rw [hce]
      exact (OpenPartialHomeomorph.mem_manifoldInterior_iff c hc).1
        ⟨isOpenEmbedding_toEuclidean.toOpenPartialHomeomorph _, trivial⟩
  -- the constants of the filled ends
  let F : Set ι := {i | (d i).isSome}
  let P : F → ℤ := fun i => ((d i.1).get i.2).1.1
  let Q : F → ℤ := fun i => ((d i.1).get i.2).1.2
  choose α β hαβ hW using fun i : F => (hvW i).2.2.2.2
  have hα : ∀ i : F, (α i : ℂ) * P i + β i * Q i = 1 := fun i => by exact_mod_cast hαβ i
  have hu : ∀ i : F, u i ≠ 0 := fun i h0 => by
    have := hsome i i.2
    simp [h0, Real.pi_ne_zero] at this
  let hn : F → ℝ := fun i => h' i / ‖b i‖
  have hn0 : ∀ i, 0 < hn i := fun i => div_pos (H'.height_pos i) (hb i)
  let ω : F → ℂ := fun i => u i * (α i * T i - β i)
  have hω : ∀ i, (ω i).re ≠ 0 := fun i h0 => by
    obtain ⟨r, him⟩ : ∃ r : ℝ, (ω i).im = r * (2 * Real.pi) :=
      ⟨(ω i).im / (2 * Real.pi), by field_simp⟩
    have hr : ω i = r * (2 * Real.pi * Complex.I) := Complex.ext (by simp [h0]) (by simp [him])
    have hr' : (α i : ℂ) * T i - β i = r * (P i + Q i * T i) := by
      refine mul_left_cancel₀ (hu i) ?_
      rw [show u i * (r * (P i + Q i * T i)) = r * (u i * (P i + Q i * T i)) by ring,
        hsome i i.2, ← hr]
    have h1 : (α i : ℝ) = r * Q i := by
      have := congrArg Complex.im hr'
      simp at this
      exact mul_right_cancel₀ (hE.modulus_im_ne_zero i) (by linear_combination this)
    have h2 : -(β i : ℝ) = r * P i := by
      have := congrArg Complex.re hr'
      simp at this
      linear_combination this - (T i).re * h1
    have h3 : (α i : ℝ) * P i + β i * Q i = 1 := by exact_mod_cast hαβ i
    exact one_ne_zero (by linear_combination (P i : ℝ) * h1 - (Q i : ℝ) * h2 - h3 : (1 : ℝ) = 0)
  let axisFrame : F → SL(2, ℂ) := fun i => k i * translationMatrix (-(u i)⁻¹)
  let f : F → ℝ × ℂ → MulAction.orbitRel.Quotient Γ' UpperHalfSpace3 := fun i x =>
    pr (axisFrame i • coreChart (u i) (ω i) (hn0 i) x)
  have hf : ∀ i, Continuous (f i) := fun i =>
    hpr.continuous.comp ((continuous_const_smul _).comp (continuous_coreChart _))
  let twist : F → ℝ → Torus := fun i ρ =>
    (Circle.exp (2 * Real.pi * (coreTwist (u i) (hn i) ρ / (ω i).re)),
      Circle.exp (-(coreTwist (u i) (hn i) ρ / (ω i).re * (ω i).im)))
  -- the punctured solid torus lies over the filled horoball
  have hstar : ∀ (i : F) (σ : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ ≤ 1 → f i (σ, w) =
      Φ (En i (A i ((Circle.exp (2 * Real.pi * σ), direction w) * twist i ‖w‖), h' i / ‖w‖)) := by
    intro i σ w hw hw1
    set ρ := ‖w‖
    have hρ : 0 < ρ := norm_pos_iff.2 hw
    set θ := w.arg
    set L := coreTwist (u i) (hn i) ρ
    set s := σ + L / (ω i).re
    set t := (θ - L / (ω i).re * (ω i).im) / (2 * Real.pi)
    have hdir : direction w = Circle.exp θ := by
      refine Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ.ne') ?_)
      rw [Circle.coe_exp, ← Complex.real_smul, SolidTorus.norm_smul_direction,
        Complex.norm_mul_exp_arg_mul_I]
    have hturn : (Circle.exp (2 * Real.pi * σ), direction w) * twist i ρ =
        (Circle.exp (2 * Real.pi * s), Circle.exp (2 * Real.pi * t)) := by
      rw [hdir]
      refine Prod.ext ?_ ?_ <;> simp only [twist, Prod.fst_mul, Prod.snd_mul, ← Circle.exp_add]
      · congr 1; simp only [s, L]; ring
      · congr 1; simp only [t, L]; field_simp; ring
    have hηh : η i < h' i / ρ := (hEn.eta_lt i).trans_le (by
      rw [le_div_iff₀ hρ]; exact mul_le_of_le_one_right (H'.height_pos i).le hw1)
    rw [hturn, (hvW i).2.2.2.1 s t ⟨s * W i + t * v i, h' i / ρ, div_pos (H'.height_pos i) hρ⟩
      hηh rfl]
    -- the same point in the meridian frame
    have hb0 : b i ≠ 0 := H.meridian_ne_zero i
    set q : UpperHalfSpace3 := ⟨(s * W i + t * v i) / b i, hn i / ρ, div_pos (hn0 i) hρ⟩
    have hq : g i • (⟨s * W i + t * v i, h' i / ρ, div_pos (H'.height_pos i) hρ⟩ :
        UpperHalfSpace3) = H.meridianFrame i • q := by
      refine MulAction.injective (g i)⁻¹ ?_
      show (g i)⁻¹ • _ = (g i)⁻¹ • _
      rw [inv_smul_smul]
      ext1
      · rw [(H.base_and_height_meridianFrame i q).1]
        exact (mul_div_cancel₀ _ hb0).symm
      · rw [(H.base_and_height_meridianFrame i q).2]
        simp only [q, hn]
        field_simp [(hb i).ne']
    have hshear : shearBase (a i / b i) (T i) q.base =
        s * (α i * T i - β i) + t * (P i + Q i * T i) := by
      have : q.base = ((s * (-β i) + t * P i : ℝ) : ℂ) +
          ((s * α i + t * Q i : ℝ) : ℂ) * (a i / b i) := by
        simp only [q, hW i, (hvW i).2.2.1]
        push_cast
        field_simp
        ring
      rw [this, shearBase_combination (hD.tau_im_ne_zero i)]
      push_cast
      ring
    have hz : u i * (shearPoint (a i / b i) (T i) q).base =
        σ * ω i + θ * Complex.I + L := by
      show u i * shearBase _ _ q.base = _
      rw [hshear, mul_add,
        show u i * (t * (P i + Q i * T i)) = t * (u i * (P i + Q i * T i)) by ring,
        hsome i i.2, show u i * (s * (α i * T i - β i)) = s * ω i by simp only [ω]; ring]
      have hs : s * (ω i).re = σ * (ω i).re + L := by
        simp only [s, L]
        rw [add_mul, div_mul_cancel₀ _ (hω i)]
      have ht : s * (ω i).im + t * (2 * Real.pi) = σ * (ω i).im + θ := by
        simp only [s, t]
        rw [div_mul_cancel₀ _ Real.two_pi_pos.ne']
        ring
      apply Complex.ext
      · simp
        linarith
      · simp
        linarith
    show _ = pr (D.developingMap (g i • _))
    rw [hq, hE.developingMap_eq i q ((hlevel i).trans_le (by
      show hn i ≤ hn i / ρ
      rw [le_div_iff₀ hρ]; exact mul_le_of_le_one_right (hn0 i).le hw1)), endModel,
      bend_eq_coreChart (hu i) (hn0 i) hρ (σ := σ) (θ := θ) rfl hz, Complex.norm_mul_exp_arg_mul_I,
      smul_smul]
  -- periodicity along the core
  have hper : ∀ (i : F) (w : ℂ), ‖w‖ ≤ 1 → Function.Periodic (fun σ => f i (σ, w)) 1 := by
    intro i w hw σ
    have key : ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ 1 → f i (σ + 1, w) = f i (σ, w) := fun w h0 h1 => by
      rw [hstar i (σ + 1) w h0 h1, hstar i σ w h0 h1, mul_add, Circle.exp_add, mul_one,
        Circle.exp_two_pi, mul_one]
    show f i (σ + 1, w) = f i (σ, w)
    rcases eq_or_ne w 0 with rfl | h0
    · have h1 : ∀ τ : ℝ, Filter.Tendsto (fun t : ℝ => f i (τ, (t : ℂ))) (𝓝[>] 0)
          (𝓝 (f i (τ, 0))) := fun τ => by
        have hc : Continuous fun t : ℝ => f i (τ, (t : ℂ)) := (hf i).comp (by fun_prop)
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      refine tendsto_nhds_unique ((h1 (σ + 1)).congr' ?_) (h1 σ)
      filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      exact key _ (Complex.ofReal_ne_zero.2 ht.1.ne')
        (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2.le)
    · exact key w h0 hw
  have hfexp : ∀ (i : F) (σ σ' : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
      Circle.exp (2 * Real.pi * σ) = Circle.exp (2 * Real.pi * σ') →
      f i (σ, w) = f i (σ', w) := fun i σ σ' w hw hσ => by
    obtain ⟨n, hn'⟩ := Circle.exp_eq_exp.1 hσ
    rw [show σ = σ' + n * 1 from mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)]
    exact (hper i w hw).int_mul n σ'
  -- the solid tori
  have hexp : IsOpenQuotientMap fun σ : ℝ => Circle.exp (2 * Real.pi * σ) := by
    have hl : IsLocalHomeomorph fun σ : ℝ => Circle.exp (2 * Real.pi * σ) :=
      Circle.isCoveringMap_exp.isLocalHomeomorph.comp
        (Homeomorph.mulLeft₀ (2 * Real.pi) (by positivity)).isLocalHomeomorph
    exact ⟨Circle.exp_surjective.comp (mul_left_surjective₀ Real.two_pi_pos.ne'), hl.continuous,
      hl.isOpenMap⟩
  let ψ : F → C(SolidTorus, MulAction.orbitRel.Quotient Γ' UpperHalfSpace3) := fun i =>
    ⟨fun x => f i (Complex.arg x.1 / (2 * Real.pi), x.2), by
      rw [← (hexp.prodMap (IsOpenQuotientMap.id (X := ClosedDisc))).continuous_comp_iff]
      refine ((hf i).comp (f := fun x : ℝ × ClosedDisc => (x.1, (x.2 : ℂ))) (by fun_prop)).congr
        fun x => ?_
      refine hfexp i _ _ _ (mem_closedBall_zero_iff.1 x.2.2) ?_
      show _ = Circle.exp (2 * Real.pi * (Complex.arg (Circle.exp _) / (2 * Real.pi)))
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩
  have hψf : ∀ (i : F) (σ : ℝ) (w : ClosedDisc),
      ψ i (Circle.exp (2 * Real.pi * σ), w) = f i (σ, w) := fun i σ w => by
    refine hfexp i _ _ _ (mem_closedBall_zero_iff.1 w.2) ?_
    show Circle.exp (2 * Real.pi * (Complex.arg (Circle.exp _) / (2 * Real.pi))) = _
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]
  -- the axes
  let lev : F → ℝ → ℝ := fun i σ =>
    σ * (ω i).re + Real.log (hn i * coreShrink (u i) (hn i) 0)
  have haxis : ∀ (i : F) (σ : ℝ), f i (σ, 0) = pr (axisPoint k u i (lev i σ)) := fun i σ => by
    simp only [f, coreChart_zero]
    rfl
  have hcore : ∀ y, y ∉ range Φ ↔ ∃ i z, ψ i (SolidTorus.core z) = y := by
    intro y
    obtain ⟨w, rfl⟩ := Quotient.mk_surjective y
    have hrange : pr w ∈ range Φ ↔ w ∈ range D.developingMap := by
      refine ⟨fun ⟨x, hx⟩ => ?_, fun ⟨p, hp⟩ => ⟨Quotient.mk _ p, congrArg pr hp⟩⟩
      obtain ⟨p, rfl⟩ := Quotient.mk_surjective x
      obtain ⟨γ, hγ⟩ := hpr_eq.1 hx.symm
      exact ⟨γ • p, (D.map_smul γ p).trans hγ⟩
    show pr w ∉ range Φ ↔ ∃ i z, _ = pr w
    rw [hrange, notMem_range_developingMap_iff hD hE]
    constructor
    · rintro ⟨δ, i, x, hui, hδ⟩
      have hiF : i ∈ F := Option.isSome_iff_ne_none.2 fun h0 => hui (hnone i h0)
      set σ := (x - Real.log (hn ⟨i, hiF⟩ * coreShrink (u i) (hn ⟨i, hiF⟩) 0)) /
        (ω ⟨i, hiF⟩).re
      refine ⟨⟨i, hiF⟩, Circle.exp (2 * Real.pi * σ), ?_⟩
      rw [SolidTorus.core, hψf]
      refine (haxis _ σ).trans (Eq.symm (hpr_eq.2 ⟨δ, ?_⟩))
      simp only [lev, σ]
      rwa [div_mul_cancel₀ _ (hω _), sub_add_cancel]
    · rintro ⟨i, z, hz⟩
      obtain ⟨σ, rfl⟩ := hexp.surjective z
      rw [SolidTorus.core, hψf] at hz
      obtain ⟨γ, hγ⟩ := hpr_eq.1 (hz.symm.trans (haxis i σ))
      exact ⟨γ, i, _, hu i, hγ⟩
  have hinj : ∀ i l z z', ψ i (SolidTorus.core z) = ψ l (SolidTorus.core z') → i = l ∧ z = z' := by
    intro i l z z' hzz
    obtain ⟨σ, rfl⟩ := hexp.surjective z
    obtain ⟨σ', rfl⟩ := hexp.surjective z'
    rw [SolidTorus.core, SolidTorus.core, hψf, hψf] at hzz
    obtain ⟨δ, hδ⟩ := hpr_eq.1 ((haxis i σ).symm.trans (hzz.trans (haxis l σ')))
    obtain ⟨hil, x, y, hxy⟩ := eq_of_holonomy_axisPoint hD hE (hu i) (hu l) hδ
    obtain rfl : i = l := Subtype.ext hil
    have hre : (u i * ((x : ℂ) + (y : ℂ) * T i)).re =
        ((y * P i - x * Q i : ℤ) : ℝ) * (ω i).re := by
      have : u i * ((x : ℂ) + (y : ℂ) * T i) = ((y * P i - x * Q i : ℤ) : ℂ) * ω i +
          ((x * α i + y * β i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [← hsome i i.2]
        simp only [ω]
        push_cast
        linear_combination (-(u i) * ((x : ℂ) + (y : ℂ) * T i)) * hα i
      rw [this]
      simp
    rw [hre] at hxy
    refine ⟨rfl, Circle.exp_eq_exp.2 ⟨y * P i - x * Q i, ?_⟩⟩
    have hdiff : σ = σ' + ((y * P i - x * Q i : ℤ) : ℝ) := by
      simp only [lev] at hxy
      exact mul_right_cancel₀ (hω i) (by linear_combination hxy)
    rw [hdiff]
    ring
  obtain ⟨φ', κ, hκ, hκrange, hφκ, hκk, -⟩ := hm.exists_completion H' hZ hΦ ψ twist
    (fun i => by simp [twist, coreTwist_one]) (fun i z w hw => by
      obtain ⟨σ, rfl⟩ := hexp.surjective z
      rw [hψf]
      exact hstar i σ w hw (mem_closedBall_zero_iff.1 w.2)) hcore hinj
  -- the homotopy from the filling map
  set S : Set N := manifoldInterior 3 N \ ⋃ i, tori i '' range SolidTorus.core
  have hκS : ∀ x, (κ x : N) ∈ S := fun x =>
    hκrange.subset (mem_image_of_mem _ (mem_range_self x))
  have hkS : kN '' filledDomain F h' En ⊆ S := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← hκk x hx]
    exact hκS x
  have hrj : ∀ x, j' x ∈ filledDomain F h' En := fun x => by
    have := mem_range_self (f := j') x
    rw [hEn.range_eq] at this
    simp only [filledDomain, mem_compl_iff, mem_iUnion] at this ⊢
    exact fun ⟨i, _, hi⟩ => this ⟨i, hi⟩
  have hoff : ∀ x : manifoldInterior 3 M, (x : M) ∉ ⋃ i ∈ Fᶜ, range (e i) := fun x hx => by
    obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 hx
    exact (H.hasTorusCusps.iUnion_range.subset (mem_iUnion.2 ⟨i, hi⟩)) x.2
  let jS : C(manifoldInterior 3 M, S) := ⟨fun x => ⟨jN x, hkS (by
      rw [← (hG₁ ⟨x, hoff x⟩).1]; exact (hG₁ ⟨x, hoff x⟩).2.2 0)⟩,
    (hm.filling.isClosedEmbedding.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let κS : C(MulAction.orbitRel.Quotient Γ UpperHalfSpace3, S) :=
    ⟨fun x => ⟨κ x, hκS x⟩, (continuous_subtype_val.comp hκ.continuous).subtype_mk _⟩
  let jU : C(manifoldInterior 3 M, MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
    ⟨fun x => j x, H.isEmbedding.continuous.comp continuous_subtype_val⟩
  let jU' : C(manifoldInterior 3 M, MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
    ⟨fun x => j' x, H'.isEmbedding.continuous.comp continuous_subtype_val⟩
  have h₁ : jS.Homotopic (κS.comp jU') := by
    refine ⟨{
      toFun := fun y => ⟨G₁ (⟨y.2, hoff y.2⟩, y.1), hkS ((hG₁ ⟨y.2, hoff y.2⟩).2.2 y.1)⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun x => Subtype.ext (hG₁ ⟨x, hoff x⟩).1
      map_one_left := fun x => Subtype.ext ?_ }⟩
    show G₁ (⟨x, hoff x⟩, 1) = (κ (j' x) : N)
    rw [(hG₁ ⟨x, hoff x⟩).2.1, hκk _ (hrj x)]
  have h₂ : jU.Homotopic jU' :=
    ⟨{ toFun := fun y => G₀ (y.2, y.1)
       continuous_toFun := by fun_prop
       map_zero_left := fun x => (hG₀ x).1
       map_one_left := fun x => (hG₀ x).2 }⟩
  obtain ⟨K⟩ := h₁.trans
    (((ContinuousMap.Homotopic.refl κS).comp h₂.symm).trans
      ((ContinuousMap.Homotopic.refl κS).comp hφ.symm))
  let κU : C(manifoldInterior 3 M, N) :=
    ⟨fun x => (κ (φ x) : N), (continuous_subtype_val.comp hκ.continuous).comp φ.continuous⟩
  have hrangeκ : range κU = S := by
    rw [← hκrange, ← φ.surjective.range_comp κ, ← range_comp]
    rfl
  let L : (jN.restrict (manifoldInterior 3 M)).Homotopy κU :=
    { toFun := fun y => (K y : N)
      continuous_toFun := by fun_prop
      map_zero_left := fun x => congrArg Subtype.val (K.apply_zero x)
      map_one_left := fun x => congrArg Subtype.val (K.apply_one x) }
  refine ⟨⟨κU, ?_, ⟨⟨L, fun t => ?_⟩⟩⟩, hΓ'.congr φ'.symm⟩
  · -- the complement of the developed image is made up of the axes
    have := H.isUniformizingGroup.countable
    refine isCompletedBy_of_curves κU φ' (hΓ'.congr φ'.symm) (fun p => ?_)
      (fun x y hxy => φ.injective (hκ.injective (Subtype.ext hxy)))
      (ℓ := fun (i : Γ × ι) t => D.holonomy i.1 (axisPoint k u i.2 t))
      (fun i => LipschitzWith.of_dist_le_mul fun s t => ?_) fun y hy => ?_
    · show (κ (φ (φ.symm _)) : N) = _
      rw [φ.apply_symm_apply, ← φ'.symm_apply_apply (κ _), hφκ]
      rfl
    · rw [IsometryEquiv.dist_eq, axisPoint, axisPoint, dist_smul, dist_vertical_exp,
        Real.dist_eq, NNReal.coe_one, one_mul]
    · by_cases hr : y ∈ range D.developingMap
      · obtain ⟨p, rfl⟩ := hr
        exact ⟨p, rfl⟩
      · obtain ⟨δ, i, x, -, hx⟩ := (notMem_range_developingMap_iff hD hE).1 hr
        exact absurd hx (hy (δ, i) x)
  · rintro _ ⟨x, rfl⟩
    rw [hrangeκ]
    exact (K (t, x)).2

/-- The holonomy group of a structure developed by the end models uniformizes the interior of
every filling with its coefficients. -/
theorem IsDevelopedEnds.isUniformizingGroup_filling (H : IsHoroballTruncationBy Γ g h a b j e)
    (hE : IsDevelopedEnds H.meridianFrame (fun i => a i / b i) H₀ D k T u)
    (φ : manifoldInterior 3 M ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3)
    (hφ : (φ : C(manifoldInterior 3 M, MulAction.orbitRel.Quotient Γ UpperHalfSpace3)).Homotopic
      ⟨fun x => j x, H.isEmbedding.continuous.comp continuous_subtype_val⟩)
    {d : ι → PrimitiveSurgeryCoefficient} (hnone : ∀ i, d i = none → u i = 0)
    (hsome : ∀ i (hi : (d i).isSome),
      u i * ((((d i).get hi).1.1 : ℂ) + (((d i).get hi).1.2 : ℂ) * T i) =
        2 * Real.pi * Complex.I)
    {N : Type*} [TopologicalSpace N] (hN : IsDehnFillingWithPrimitiveCoefficients e d N) :
    IsUniformizingGroup D.holonomy.range (manifoldInterior 3 N) :=
  let ⟨jN, _, hf⟩ := hN
  (hE.exists_isCompletedBy H φ hφ hnone hsome ⟨jN, hf.isClosedEmbedding.continuous⟩ hf).2

end Canon.DeformedEnd

end
