/-
The glueing isomorphisms are sewing near every adapted curve.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.Defect
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.Independence
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.Iso
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.SameParameter
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Motions.Exists
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Adapted
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Existence
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Unique
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Connection
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.PlumbedBound
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.AdaptedPath
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Evaluation
import Canon.Lemmas.FurtherNotions.Ghost.Horizontal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The glueing isomorphisms

Let along every path of adapted curves with fixed points the sewn series be vacua, horizontal in
the parameter after a factor and horizontal along the path up to `O(t)`.  Then sewing gives an
isomorphism at each adapted curve, and along a path it is constant, as the defect disappears in
the limit.

## Main definitions

* `FarTopology.ConformalBlocks.IsGermPath`: what is known of the sewn series along a path.

## Main results

* `FarTopology.ConformalBlocks.exists_isSewnNear_equiv_of_germ`: the isomorphisms.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff Topology
open BordismB CFT ModularFunctor Filter Function Set

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {m : ℕ}

/-- Near the time `s₀` of the path `c` the series with factor one are vacua of plumbed curves
`c' s t`, times a factor they are horizontal in the parameter, and along the path they are
horizontal up to `C t`. -/
def IsGermPath (G : S.Glueing p q g S') (γ : SewingFamily hN K) (c : ℝ → PointedCurve S m)
    (s₀ : ℝ) : Prop :=
  ∃ (ε t₀ C : ℝ) (c' : ℝ → ℝ → PointedCurve S' m) (h : ℝ → ℂ → ℂ), 0 < ε ∧ 0 < t₀ ∧
    (∀ s ∈ Ioo (s₀ - ε) (s₀ + ε), IsSewingFactor (h s) ∧ ∀ t ∈ Ioo 0 t₀,
      PointedCurve.IsPlumbed G (c s) t (c' s t) ∧ h s t ≠ 0 ∧ ‖h s t - 1‖ ≤ C * t) ∧
    (∀ σ τ : ℝ → ℝ, ContDiff ℝ ∞ σ → ContDiff ℝ ∞ τ →
      (∀ r, σ r ∈ Ioo (s₀ - ε) (s₀ + ε) ∧ τ r ∈ Ioo 0 t₀) →
        PointedCurve.IsSmoothPath fun r => c' (σ r) (τ r)) ∧
    (∀ s ∈ Ioo (s₀ - ε) (s₀ + ε), ∀ t ∈ Ioo 0 t₀, ∀ l (Ψ : NodeVacua G l (c s)),
      ∃ E ∈ vacua hN (c' s t) (labelWeight (MarkedSurface.Labeled.mk S' l)),
        IsSewnForm G γ (fun _ => 1) t l (c s) Ψ E) ∧
    (∀ s ∈ Ioo (s₀ - ε) (s₀ + ε), ∀ τ : ℝ → ℝ, ContDiff ℝ ∞ τ → (∀ r, τ r ∈ Ioo 0 t₀) →
      ∀ l (Ψ : NodeVacua G l (c s)) F, (∀ r, IsSewnForm G γ (h s) (τ r) l (c s) Ψ (F r)) →
        IsHorizontal hN (fun r => c' s (τ r)) (labelWeight (MarkedSurface.Labeled.mk S' l)) F) ∧
    ∀ σ : ℝ → ℝ, ContDiff ℝ ∞ σ → (∀ r, σ r ∈ Ioo (s₀ - ε) (s₀ + ε)) → ∀ t ∈ Ioo 0 t₀,
      ∀ l (Ψ : ∀ s, NodeVacua G l (c s)),
        (∀ μ, IsHorizontal hN c (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ)))
          fun s => (Ψ s μ).1) →
        ∀ E : ℝ → Module.Dual ℂ
            (StateSpace hN (labelWeight (MarkedSurface.Labeled.mk S' l)) m),
          (∀ r, IsSewnForm G γ (fun _ => 1) t l (c (σ r)) (Ψ (σ r)) (E r)) →
          ∀ r V ℓ σ', PointedCurve.IsMotion (fun u => c' (σ u) t) r V ℓ →
            IsNormalisedConnectionAt (c' (σ r) t) σ' →
            ∃ om : ℂ, ‖om‖ ≤ C * t * |deriv σ r| ∧ ∀ u, HasDerivAt (fun u' => E u' u)
              (E r (connectionOperator hN (labelWeight (MarkedSurface.Labeled.mk S' l)) ℓ σ' u) +
                om * E r u) r

variable {G : S.Glueing p q g S'} {γ : SewingFamily hN K}

/-- A factor multiplies the sewn form. -/
theorem IsSewnForm.of_one {t : ℝ} {l : S'.points → LevelLabel hN K} {c : PointedCurve S m}
    {Ψ : NodeVacua G l c}
    {φ : Module.Dual ℂ (StateSpace hN (labelWeight (MarkedSurface.Labeled.mk S' l)) m)}
    (H : IsSewnForm G γ (fun _ => 1) t l c Ψ φ) (h : ℂ → ℂ) :
    IsSewnForm G γ h t l c Ψ (h t • φ) := fun u' u hu hk => by
  refine ((H u' u hu hk).mul_left (h t)).congr_fun fun i => ?_
  simp only [sewingCoefficient]
  ring

/-- Germ-equal curves extend each other. -/
theorem IsExtension.symm_refl {c d : PointedCurve S m}
    (h : IsExtension (Embedding.refl (Fin m)) c d) :
    IsExtension (Embedding.refl (Fin m)) d c := by
  refine ⟨h.mdifferentiable_symm, fun i => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 i
  have hi : i.map id (Embedding.refl (Fin m)) = i := by cases i <;> rfl
  rw [hi] at h1 h2 ⊢
  exact ⟨h1.symm, h1 ▸ h2.symm⟩

/-- Sections with one value are equal. -/
theorem section_eq_of_apply_eq {l : S.points → Weight N K} {c : PointedCurve S m}
    {Φ Φ' : flatSections hN l} (h : Φ.1 m c = Φ'.1 m c) : Φ = Φ' :=
  (bijective_vacuumValue hN l c).1 (Subtype.ext h)

/-- A section has one value on the curves plumbed from an adapted curve with one parameter. -/
theorem apply_eq_of_isPlumbed {c : PointedCurve S m} (hc : c.IsAdapted g) {t : ℝ}
    {c₁ c₂ : PointedCurve S' m} (h₁ : PointedCurve.IsPlumbed G c t c₁)
    (h₂ : PointedCurve.IsPlumbed G c t c₂) (l : S'.points → LevelLabel hN K)
    (Φ : sectionSpace (MarkedSurface.Labeled.mk S' l)) : Φ.1 m c₁ = Φ.1 m c₂ := by
  obtain ⟨φ, hφ, him⟩ := h₁.exists_isImage_isotopic hc h₂
  exact apply_eq_of_isImage_isotopic (S := S') exists_isNormalisedConnectionAt hφ him Φ

/-- **Sewing isomorphisms at one adapted curve.** -/
theorem exists_isSewingNear
    (hγ : ∀ a, IsSewingElements hN a.weight (LabelSet.dual a).weight (γ a))
    (c : PointedCurve S m) (hc : c.IsAdapted g) (hp : HasFurtherPoints c)
    (hgerm : IsGermPath G γ (fun _ => c) 0) : ∃ E, IsSewingNear G γ c E := by
  classical
  obtain ⟨ε, t₀, C, c', h, hε, ht₀, hbase, hsmooth, hvac, hhor, -⟩ := hgerm
  have h0 : (0 : ℝ) ∈ Ioo (0 - ε) (0 + ε) := ⟨by linarith, by linarith⟩
  obtain ⟨hfac, hpl⟩ := hbase 0 h0
  have hle' : ∀ l : S'.points → LevelLabel hN K, ∃ t₁ > 0, ∀ t ∈ Ioo 0 t₁,
      Module.finrank ℂ (vacua hN (c' 0 t) (labelWeight (MarkedSurface.Labeled.mk S' l))) ≤
        Module.finrank ℂ (NodeVacua G l c) := fun l => by
    obtain ⟨t₁, ht₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      ((eventually_finrank_vacua_le G c hp l).and (Ioo_mem_nhdsGT ht₀))
    exact ⟨t₁, ht₁, fun t ht => (hsub ht).1 _ (hpl t (hsub ht).2).1⟩
  choose t₁ ht₁ hle₁ using hle'
  -- all positive parameters below `t₀` are met on one path
  let τ : ℝ → ℝ := fun r => t₀ * (1 / 2 + Real.arctan r / Real.pi)
  have hτ : ContDiff ℝ ∞ τ :=
    contDiff_const.mul (contDiff_const.add (Real.contDiff_arctan.div_const _))
  have hτmem : ∀ r, τ r ∈ Ioo 0 t₀ := fun r => by
    have h1 := Real.neg_pi_div_two_lt_arctan r
    have h2 := Real.arctan_lt_pi_div_two r
    have hpi := Real.pi_pos
    have ha : -(1 / 2) < Real.arctan r / Real.pi := by rw [lt_div_iff₀ hpi]; linarith
    have hb : Real.arctan r / Real.pi < 1 / 2 := by rw [div_lt_iff₀ hpi]; linarith
    exact ⟨mul_pos ht₀ (by linarith), mul_lt_of_lt_one_right ht₀ (by linarith)⟩
  have hcover : ∀ t ∈ Ioo 0 t₀, ∃ r, τ r = t := fun t ht => by
    refine ⟨Real.tan (Real.pi * (t / t₀ - 1 / 2)), ?_⟩
    have h1 : 0 < t / t₀ := div_pos ht.1 ht₀
    have h2 : t / t₀ < 1 := (div_lt_one ht₀).2 ht.2
    simp only [τ]
    rw [Real.arctan_tan (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])]
    field_simp
    ring
  have hpath : PointedCurve.IsSmoothPath fun r => c' 0 (τ r) :=
    hsmooth (fun _ => 0) τ contDiff_const hτ fun r => ⟨h0, hτmem r⟩
  obtain ⟨E, hE⟩ := exists_equiv_isSewnAt (G := G) (γ := γ) (h := h 0) (c := c)
    (path := fun r => c' 0 (τ r)) (τ := τ) hpath
    (fun r => by
      obtain ⟨V, ℓ, hV⟩ := PointedCurve.exists_isMotion hpath r
      obtain ⟨σ, hσ⟩ := exists_isNormalisedConnectionAt (c' 0 (τ r))
      exact ⟨V, ℓ, σ, hV, hσ⟩)
    (fun d l => bijective_vacuumValue hN _ d)
    (fun l Ψ => by
      choose F hF hsum using fun r => hvac 0 h0 (τ r) (hτmem r) l Ψ
      exact ⟨fun r => h 0 (τ r) • F r, fun r => Submodule.smul_mem _ _ (hF r),
        hhor 0 h0 τ hτ hτmem l Ψ _ fun r => (hsum r).of_one (h 0),
        fun r => (hsum r).of_one (h 0)⟩)
    ht₀ hcover (fun r => (hpl (τ r) (hτmem r)).1) (fun l => bijective_vacuumValue hN _ c)
    (fun t c₁ c₂ h₁ h₂ => apply_eq_of_isPlumbed hc h₁ h₂) hγ hp hfac
    (fun l => by
      obtain ⟨r, hr⟩ := hcover (min (t₁ l) t₀ / 2)
        ⟨half_pos (lt_min (ht₁ l) ht₀), (half_lt_self (lt_min (ht₁ l) ht₀)).trans_le
          (min_le_right _ _)⟩
      refine ⟨r, hle₁ l (τ r) ?_⟩
      rw [hr]
      exact ⟨half_pos (lt_min (ht₁ l) ht₀), (half_lt_self (lt_min (ht₁ l) ht₀)).trans_le
        (min_le_left _ _)⟩)
  refine ⟨E, h 0, hfac, ?_⟩
  apply Filter.Eventually.mono (Ioo_mem_nhdsGT ht₀)
  intro t ht i
  exact hE t ht i.1 i.2

/-- A family of vacua along a path with the defect `om` from horizontality has, in a basis of
the sections, coefficients with the derivative `om` times themselves. -/
theorem exists_coeff_sections {S : MarkedSurface} {l : S.points → Weight N K}
    {path : ℝ → PointedCurve S m} (hpath : PointedCurve.IsSmoothPath path) {n : ℕ}
    (B : Module.Basis (Fin n) ℂ (flatSections hN l))
    {F : ℝ → Module.Dual ℂ (StateSpace hN l m)} (hF : ∀ r, F r ∈ vacua hN (path r) l) {k : ℝ}
    (hd : ∀ r V ℓ σ, PointedCurve.IsMotion path r V ℓ → IsNormalisedConnectionAt (path r) σ →
      ∃ om : ℂ, ‖om‖ ≤ k ∧ ∀ u, HasDerivAt (fun r' => F r' u)
        (F r (connectionOperator hN l ℓ σ u) + om * F r u) r) :
    ∃ b : ℝ → Fin n → ℂ, (∀ r, (∑ i, b r i • B i : flatSections hN l).1 m (path r) = F r) ∧
      ∀ r, ∃ om : ℂ, ‖om‖ ≤ k ∧ HasDerivAt b (om • b r) r := by
  choose V ℓ hV using fun r => PointedCurve.exists_isMotion hpath r
  choose σ hσ using fun r => exists_isNormalisedConnectionAt (path r)
  choose om hom hder using fun r => hd r (V r) (ℓ r) (σ r) (hV r) (hσ r)
  obtain ⟨b, hb, hbd⟩ := exists_coeff_hasDerivAt (J := univ) (F := F) (w := om)
    (Φ := fun i r => sectionForm hN l (path r) (B i))
    (D := fun r => connectionOperator hN l (ℓ r) (σ r)) isOpen_univ
    (fun r _ => B.linearIndependent.map' _ (LinearMap.ker_eq_bot.2
      fun a b e => section_eq_of_apply_eq e))
    (fun r _ i u => hasDerivAt_of_mem_flatSections S.isIntegralLagrangian (B i).2 hpath (hV r)
      (hσ r) u)
    (fun r _ => by
      obtain ⟨Φ, hΦ⟩ := (bijective_vacuumValue hN l (path r)).2 ⟨F r, hF r⟩
      rw [← show sectionForm hN l (path r) Φ = F r from congrArg Subtype.val hΦ,
        ← B.sum_repr Φ, map_sum]
      exact sum_mem fun i _ => by
        rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    fun r _ u => hder r u
  refine ⟨b, fun r => ?_, fun r => ⟨om r, hom r, hbd r trivial⟩⟩
  rw [← sectionForm_apply, map_sum, hb r trivial]
  exact Finset.sum_congr rfl fun i _ => map_smul _ _ _

/-- Where sections are sewn, the coefficients of the series with factor one tend to theirs. -/
theorem IsSewingNear.tendsto_coeff {c : PointedCurve S m} {E}
    (hE : IsSewingNear G γ c E) {t₀ : ℝ} (ht₀ : 0 < t₀) {c' : ℝ → PointedCurve S' m}
    (hpl : ∀ t ∈ Ioo 0 t₀, PointedCurve.IsPlumbed G c t (c' t))
    (l : S'.points → LevelLabel hN K) {n : ℕ}
    (B : Module.Basis (Fin n) ℂ (flatSections hN (labelWeight (MarkedSurface.Labeled.mk S' l))))
    (P : ∀ μ, sectionSpace (MarkedSurface.Labeled.mk S (G.label l μ))) {b : ℝ → Fin n → ℂ}
    (hb : ∀ t ∈ Ioo 0 t₀, IsSewnForm G γ (fun _ => 1) t l c
      (fun μ => vacuumValue hN _ c (P μ)) ((∑ i, b t i • B i : flatSections hN _).1 m (c' t))) :
    Tendsto b (𝓝[>] 0) (𝓝 fun i => B.repr ((E l).symm P) i) := by
  obtain ⟨f, ⟨hfa, hf1⟩, hev'⟩ := hE
  have hf : Tendsto (fun t : ℝ => f t) (𝓝[>] 0) (𝓝 1) := by
    rw [← hf1]
    exact (hfa.continuousAt.tendsto.comp (by
      simpa using Complex.continuous_ofReal.tendsto 0)).mono_left nhdsWithin_le_nhds
  have key : ∀ᶠ t : ℝ in 𝓝[>] 0, (f t)⁻¹ • (fun i => B.repr ((E l).symm P) i) = b t := by
    filter_upwards [hev', Ioo_mem_nhdsGT ht₀, hf.eventually_ne one_ne_zero] with t ht htI hne
    have hat : IsSewnAt G γ f t l c ((E l).symm P).1 fun μ => (E l ((E l).symm P) μ).1 :=
      ht ⟨l, (E l).symm P⟩
    have he : (fun μ => (E l ((E l).symm P) μ).1) = fun μ => (P μ).1 :=
      funext fun μ => congrArg Subtype.val (congrFun ((E l).apply_symm_apply P) μ)
    rw [he] at hat
    have h1 : IsSewnForm G γ f t l c (fun μ => vacuumValue hN _ c (P μ))
        (((E l).symm P).1 m (c' t)) :=
      fun u' u hu hk => hat _ (hpl t htI) u' u hu hk
    have h2 : (E l).symm P = f t • ∑ i, b t i • B i :=
      section_eq_of_apply_eq (h1.eq ((hb t htI).of_one f))
    funext i
    rw [h2, map_smul, Pi.smul_apply, Finsupp.smul_apply, smul_smul, inv_mul_cancel₀ hne, one_smul,
      B.repr_sum_self]
  simpa using ((hf.inv₀ one_ne_zero).smul_const _).congr' key

/-- **Along a path the isomorphisms are constant**: the defect from horizontality disappears in
the limit. -/
theorem IsGermPath.isomorphisms_eq {c : ℝ → PointedCurve S m} {s₀ : ℝ}
    (hc : PointedCurve.IsSmoothPath c) (hgerm : IsGermPath G γ c s₀) :
    ∀ᶠ s in 𝓝 s₀, ∀ E E₀, IsSewingNear G γ (c s) E → IsSewingNear G γ (c s₀) E₀ → E = E₀ := by
  classical
  obtain ⟨ε, t₀, C, c', h, hε, ht₀, hbase, hsmooth, hvac, -, hder⟩ := hgerm
  have hs₀ : s₀ ∈ Ioo (s₀ - ε) (s₀ + ε) := ⟨by linarith, by linarith⟩
  filter_upwards [Ioo_mem_nhds hs₀.1 hs₀.2] with s hs E E₀ hE hE₀
  refine funext fun l => LinearEquiv.symm_bijective.injective (LinearEquiv.ext fun P => ?_)
  have : Module.Finite ℂ (flatSections hN (labelWeight (MarkedSurface.Labeled.mk S' l))) :=
    finite_flatSections_of_injective (c' s₀ (t₀ / 2)) fun a b e =>
      section_eq_of_apply_eq (l := labelWeight (MarkedSurface.Labeled.mk S' l)) e
  let B := Module.finBasis ℂ (flatSections hN (labelWeight (MarkedSurface.Labeled.mk S' l)))
  let Ψ : ∀ u, NodeVacua G l (c u) := fun u μ => vacuumValue hN _ (c u) (P μ)
  have hΨ : ∀ μ, IsHorizontal hN c (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ)))
      fun u => (Ψ u μ).1 := fun μ => (P μ).2.2.2 m c hc
  obtain ⟨σ, hσ, hσmem, hσd, hσ0, hσ1⟩ := exists_reparametrisation s₀ s
  have hσI : ∀ r, σ r ∈ Ioo (s₀ - ε) (s₀ + ε) := fun r =>
    (Set.ordConnected_Ioo.uIcc_subset hs₀ hs) (hσmem r)
  -- the coefficients of the series with factor one, and their defect
  have hcoef : ∀ t ∈ Ioo 0 t₀, ∃ b : ℝ → Fin _ → ℂ,
      (∀ r, IsSewnForm G γ (fun _ => 1) t l (c (σ r)) (Ψ (σ r))
        ((∑ i, b r i • B i : flatSections hN _).1 m (c' (σ r) t))) ∧
      ∀ r, ∃ om : ℂ, ‖om‖ ≤ C * t * (|s - s₀| * 2) ∧ HasDerivAt b (om • b r) r := by
    intro t ht
    choose F hF hsum using fun r => hvac (σ r) (hσI r) t ht l (Ψ (σ r))
    obtain ⟨b, hb, hbd⟩ := exists_coeff_sections 
      (l := labelWeight (MarkedSurface.Labeled.mk S' l))
      (hsmooth σ (fun _ => t) hσ contDiff_const fun r => ⟨hσI r, ht⟩) B hF
      (k := C * t * (|s - s₀| * 2)) fun r V ℓ σ' hV hσ' => by
        obtain ⟨om, hom, hd⟩ := hder σ hσ hσI t ht l Ψ hΨ F hsum r V ℓ σ' hV hσ'
        exact ⟨om, hom.trans (mul_le_mul_of_nonneg_left (hσd r)
          ((norm_nonneg _).trans ((hbase s₀ hs₀).2 t ht).2.2)), hd⟩
    exact ⟨b, fun r => (hb r).symm ▸ hsum r, hbd⟩
  choose! b hbsum hbd using hcoef
  have hlim : ∀ (r : ℝ) {E'}, IsSewingNear G γ (c (σ r)) E' →
      Tendsto (fun t => b t r) (𝓝[>] 0) (𝓝 fun i => B.repr ((E' l).symm P) i) :=
    fun r {E'} hE' => IsSewingNear.tendsto_coeff hE' ht₀
      (fun t ht => ((hbase _ (hσI r)).2 t ht).1) l B P fun t ht => hbsum t ht r
  have hk : Tendsto (fun t : ℝ => C * t * (|s - s₀| * 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id'.2 (nhdsWithin_le_nhds :
      𝓝[>] (0 : ℝ) ≤ 𝓝 0)).const_mul C).mul_const (|s - s₀| * 2)
  have hsame := tendsto_of_defect (x := Real.pi / 2) (by positivity)
    (eventually_of_mem (Ioo_mem_nhdsGT ht₀) hbd) hk (hlim 0 (hσ0.symm ▸ hE₀))
  exact B.repr.injective (Finsupp.ext fun i =>
    congrFun (tendsto_nhds_unique (hlim _ (hσ1.symm ▸ hE)) hsame) i)

variable (hγ : ∀ a, IsSewingElements hN a.weight (LabelSet.dual a).weight (γ a))
  (hgerm : ∀ {m : ℕ} (c : ℝ → PointedCurve S m), PointedCurve.IsSmoothPath c →
    (∀ s, (c s).IsAdapted g) → (∀ s, (c s).point = (c 0).point) →
    (∀ s, HasFurtherPoints (c s)) → ∀ s₀, IsGermPath G γ c s₀)

include hγ hgerm

/-- The isomorphisms at two adapted curves with the same points are the same. -/
theorem IsSewingNear.of_point_eq {c c₁ : PointedCurve S m} (hc : c.IsAdapted g)
    (hc₁ : c₁.IsAdapted g) (hp : HasFurtherPoints c) (hpt : c.point = c₁.point) {E}
    (hE : IsSewingNear G γ c E) : IsSewingNear G γ c₁ E := by
  obtain ⟨path, hpath, hcon, hext₀, hext₁⟩ :=
    PointedCurve.exists_adapted_path G.isGlueingMap hc hc₁ hpt
  have hpp : ∀ r, HasFurtherPoints (path r) := fun r x => by
    rw [(hcon r).2]
    exact hp x
  have hpt' : ∀ r, (path r).point = (path 0).point := fun r => (hcon r).2.trans (hcon 0).2.symm
  have hall : ∀ r, ∃ E, IsSewingNear G γ (path r) E := fun r =>
    exists_isSewingNear hγ _ (hcon r).1 (hpp r) (hgerm (fun _ => path r)
      (PointedCurve.isSmoothPath_const _) (fun _ => (hcon r).1) (fun _ => rfl) (fun _ => hpp r) 0)
  choose F hF using hall
  have hconst : IsLocallyConstant F := (IsLocallyConstant.iff_eventually_eq F).2 fun r₀ =>
    (IsGermPath.isomorphisms_eq hpath
      (hgerm path hpath (fun r => (hcon r).1) hpt' hpp r₀)).mono
        fun r h => h _ _ (hF r) (hF r₀)
  have hdown : ∀ {d d' : PointedCurve S m}, IsExtension (Embedding.refl _) d d' →
      d'.IsAdapted g → HasFurtherPoints d' → ∀ {E}, IsSewingNear G γ d' E →
        IsSewingNear G γ d E := fun {d d'} hext hd' hp' {E} h =>
    IsSewnNear.of_isExtension hext hd' hp'
      (fun e he hpe => PointedCurve.eventually_exists_isPlumbed G e he hpe)
      (fun t c₁ c₂ h₁ h₂ => apply_eq_of_isPlumbed (hext.isAdapted_iff.1 hd') h₁ h₂)
      (l := fun i : Σ l, sectionSpace (MarkedSurface.Labeled.mk S' l) => i.1)
      (Φ := fun i => i.2) (Ψ := fun i => E i.1 i.2) h
  have h0 : IsSewingNear G γ (path 0) E := hdown hext₀ hc hp hE
  have hE0 : E = F 0 := IsSewingNear.eq
    (PointedCurve.eventually_exists_isPlumbed G _ (hcon 0).1 (hpp 0))
    (fun l d Φ e => section_eq_of_apply_eq (c := d) (Φ' := 0) e) h0 (hF 0)
  rw [hE0, hconst.apply_eq_of_preconnectedSpace 0 1]
  exact hdown hext₁.symm_refl (hcon 1).1 (hpp 1) (hF 1)

/-- **The glueing isomorphisms**: one family is sewing near every adapted curve. -/
theorem exists_isSewnNear_equiv_of_germ :
    ∃ E : ∀ l : S'.points → LevelLabel hN K,
        sectionSpace (MarkedSurface.Labeled.mk S' l) ≃ₗ[ℂ]
          ∀ μ, sectionSpace (MarkedSurface.Labeled.mk S (G.label l μ)),
      ∀ (m : ℕ) (c : PointedCurve S m), c.IsAdapted g →
        IsSewnNear G γ c
          (fun i : Σ l, sectionSpace (MarkedSurface.Labeled.mk S' l) => i.1)
          (fun i => i.2.1) fun i μ => (E i.1 i.2 μ).1 :=
  exists_isSewingNear_forall (PointedCurve.exists_isAdapted G)
    (fun _ c hc hp => PointedCurve.eventually_exists_isPlumbed G c hc hp)
    (fun _ _ c' _ e => section_eq_of_apply_eq (c := c') (Φ' := 0) e)
    (fun _ _ hc _ _ _ h₁ h₂ => apply_eq_of_isPlumbed hc h₁ h₂)
    (fun _ c hc hp => exists_isSewingNear hγ c hc hp (hgerm (fun _ => c)
      (PointedCurve.isSmoothPath_const _) (fun _ => hc) (fun _ => rfl) (fun _ => hp) 0))
    fun _ _ _ hc hc₁ hp hpt _ hE => IsSewingNear.of_point_eq hγ hgerm hc hc₁ hp hpt hE

end FarTopology.ConformalBlocks

end
