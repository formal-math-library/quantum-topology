/-
Extension of an isotopy of the germ of a map along a compact set.
-/
import Canon.Lemmas.Manifold.SupportedFamily
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.IsotopyExtension.Ambient
import Canon.Lemmas.PlaneIsotopy.Linearize
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Data.Sign.Basic

/-!
# Isotopy extension for germs along a compact set

Let `f s`, `s ∈ ℝ`, be a smooth family of maps defined near a compact subset `K` of a
finite-dimensional normed space, with `f 0` the identity, which for `s ∈ [0, 1]` are injective on
`K` and have bijective differentials there.  Let `O` be open, and suppose that every point of `K`
either moves inside `O` or has a neighbourhood on which all `f s` are the identity.  Then there
are a family `Θ` of diffeomorphisms supported in a compact subset of `O` and a time change `τ`
from `0` to `1` with `Θ t = f (τ t)` near `K`.

No flow is used.  For times close to a time `s₀` the displacement `f s ∘ (f s₀)⁻¹ - id`, cut
off near `f s₀ '' K`, has small differential, so adding it to the identity gives diffeomorphisms;
finitely many such steps reach from `0` to `1`.  Each step keeps the two sides of a hyperplane if
all `f s` do so near `K`, it keeps a linear subspace with the points outside it if they do, and it
fixes the points of a closed set which they fix and into which they move no other point of `K`.

## Main results

* `Manifold.exists_contDiff_eq_one_near`: cut-off functions.
* `Manifold.exists_supportedFamily_extending`: the extension.
* `Manifold.exists_supportedFamily_extending_keeping`: it keeps the subspaces which `f` keeps.
* `Manifold.exists_supportedFamily_extending_fixing`: it fixes the closed set which `f` fixes.
-/

open Set Function Filter Metric
open scoped Manifold ContDiff Topology NNReal

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth cut-off function which is `1` near the compact set `A` and vanishes outside a
compact subset of the open set `U`. -/
theorem exists_contDiff_eq_one_near {A U : Set E} (hA : IsCompact A) (hU : IsOpen U)
    (hAU : A ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ (∀ᶠ x in 𝓝ˢ A, χ x = 1) ∧
      ∃ C, IsCompact C ∧ C ⊆ U ∧ ∀ x ∉ C, χ x = 0 := by
  obtain ⟨L₁, hL₁, hAL₁, hL₁U⟩ := exists_compact_between hA hU hAU
  obtain ⟨L₂, hL₂, hL₁L₂, hL₂U⟩ := exists_compact_between hL₁ hU hL₁U
  obtain ⟨χ, hχ, hχr, hχs, hχ1⟩ := exists_contMDiff_support_eq_eq_one_iff (n := ⊤) 𝓘(ℝ, E)
    isOpen_interior hL₁.isClosed hL₁L₂
  refine ⟨χ, hχ.contDiff, fun x => hχr (mem_range_self x), ?_, L₂, hL₂, hL₂U, fun x hx => ?_⟩
  · filter_upwards [isOpen_interior.mem_nhdsSet.2 hAL₁] with x hx
    exact (hχ1 x).1 (interior_subset hx)
  · by_contra hne
    have hs : x ∈ support χ := hne
    rw [hχs] at hs
    exact hx (interior_subset hs)

/-- A family keeps the two sides of the hyperplane `ℓ = a`. -/
def KeepsSides (ℓ : E →L[ℝ] ℝ) (a : ℝ) (Θ : ℝ → E → E) : Prop :=
  ∀ t x, SignType.sign (ℓ (Θ t x) - a) = SignType.sign (ℓ x - a)

/-- One step of the extension. -/
theorem exists_step {K W O V : Set E} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W)
    {f : ℝ → E → E} (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ W)) (hO : IsOpen O)
    (hV : IsOpen V) (hfix : ∀ s, ∀ y ∈ V ∩ W, f s y = y) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (hinj : InjOn (f s₀) K) (hder : ∀ y ∈ K, Bijective (fderiv ℝ (f s₀) y))
    (hmaps : ∀ y ∈ K, f s₀ y ∈ O ∨ y ∈ V) {A₀ : Set E} (hA₀ : IsClosed A₀)
    (hA₀fix : ∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ A₀ ∩ W, f r y = y)
    (hA₀back : ∀ y ∈ K, f s₀ y ∈ A₀ → y ∈ A₀) :
    ∃ δ > 0, ∀ s, |s - s₀| < δ → s ∈ Icc (0 : ℝ) 1 → ∀ σ : ℝ → ℝ, ContDiff ℝ ∞ σ → σ 0 = s →
      (∀ t, |σ t - s₀| < δ) → (∀ t, σ t ∈ Icc (0 : ℝ) 1) →
      ∃ H : ℝ → E → E, IsSupportedFamily O H ∧ (∀ t x, σ t = s → H t x = x) ∧
        (∀ ℓ : E →L[ℝ] ℝ, ∀ a : ℝ, ∀ e : E, ℓ e = 1 → ‖ℓ‖ * ‖e‖ ≤ 1 →
          (∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ W, ℓ (f r y) = a ↔ ℓ y = a) → KeepsSides ℓ a H) ∧
        (∀ A : Submodule ℝ E, (∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ W, f r y ∈ A ↔ y ∈ A) →
          ∀ t x, H t x ∈ A ↔ x ∈ A) ∧
        (∀ t, ∀ x ∈ A₀, H t x = x) ∧
        ∀ᶠ y in 𝓝ˢ K, ∀ t, H t (f s y) = f (σ t) y := by
  have hcomplete : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hf0 : ∀ s, ContDiffOn ℝ ∞ (f s) W := fun s =>
    hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun y hy => ⟨mem_univ _, hy⟩
  -- the stage at `s₀` is a diffeomorphism of a neighbourhood of `K`
  have hat : ∀ y ∈ W, ContDiffAt ℝ ∞ (f s₀) y := fun y hy =>
    (hf0 s₀).contDiffAt (hW.mem_nhds hy)
  have hloc : ∀ y ∈ K, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (f s₀) y := fun y hy => by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ (by rw [mfderiv_eq_fderiv]; exact hder y hy)
    filter_upwards [hW.mem_nhds (hKW hy)] with z hz using (hat z hz).contMDiffAt
  obtain ⟨T, hT, hTinj⟩ := hinj.exists_mem_nhdsSet hK (fun y hy => (hat y (hKW hy)).continuousAt)
    fun y hy => by
      obtain ⟨Φ, hyΦ, hΦ⟩ := hloc y hy
      exact ⟨Φ.source, Φ.open_source.mem_nhds hyΦ,
        fun a ha b hb e => Φ.injOn ha hb (by rwa [← hΦ ha, ← hΦ hb])⟩
  let W₁ : Set E := {y | IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (f s₀) y}
  have hW₁ : IsOpen W₁ := isOpen_iff_mem_nhds.2 fun y hy => by
    obtain ⟨Φ, hyΦ, hΦ⟩ := hy
    exact mem_of_superset (Φ.open_source.mem_nhds hyΦ) fun z hz => ⟨Φ, hz, hΦ⟩
  let W₂ : Set E := interior T ∩ W₁ ∩ ((W ∩ f s₀ ⁻¹' O) ∪ V ∩ W)
  have hW₂ : IsOpen W₂ := (isOpen_interior.inter hW₁).inter
    (((hf0 s₀).continuousOn.isOpen_inter_preimage hW hO).union (hV.inter hW))
  have hKW₂ : K ⊆ W₂ := fun y hy => ⟨⟨subset_interior_iff_mem_nhdsSet.2 hT hy, hloc y hy⟩,
    (hmaps y hy).imp (fun h => ⟨hKW hy, h⟩) fun h => ⟨h, hKW hy⟩⟩
  -- no point of `W₀` but those of `A₀` moves into `A₀`
  let W₀ : Set E := W₂ ∩ (W ∩ f s₀ ⁻¹' (A₀ᶜ ∪ W₂))
  have hW₀ : IsOpen W₀ := hW₂.inter
    ((hf0 s₀).continuousOn.isOpen_inter_preimage hW (hA₀.isOpen_compl.union hW₂))
  have hKW₀ : K ⊆ W₀ := fun y hy => ⟨hKW₂ hy, hKW hy, by
    by_cases hA : f s₀ y ∈ A₀
    · right
      rw [hA₀fix s₀ hs₀ y ⟨hA₀back y hy hA, hKW hy⟩]
      exact hKW₂ hy
    · exact Or.inl hA⟩
  have hW₀W : W₀ ⊆ W := fun y hy => hy.2.1
  have hinj₀ : InjOn (f s₀) W₀ := hTinj.mono fun y hy => interior_subset hy.1.1.1
  have hdiff₀ : ∀ y ∈ W₀, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (f s₀) y := fun y hy =>
    hy.1.1.2
  let U₀ : Set E := f s₀ '' W₀
  have hU₀ : IsOpen U₀ := isOpen_image_of_isLocalDiffeomorphAt hW₀ hdiff₀
  let inv : E → E := invFunOn (f s₀) W₀
  have hinvl : ∀ y ∈ W₀, inv (f s₀ y) = y := fun y hy => hinj₀.leftInvOn_invFunOn hy
  have hinv : ∀ x ∈ U₀, ContDiffAt ℝ ∞ inv x := by
    rintro _ ⟨y, hy, rfl⟩
    exact contMDiffAt_iff_contDiffAt.1
      (isLocalDiffeomorphAt_invFunOn hW₀ hinj₀ hy (hdiff₀ y hy)).contMDiffAt
  -- the cut-off displacement
  obtain ⟨χ, hχ, -, hχ1, C, hC, hCU, hχ0⟩ := exists_contDiff_eq_one_near
    (hK.image_of_continuousOn fun y hy => (hat y (hKW hy)).continuousAt.continuousWithinAt)
    hU₀ (image_mono hKW₀)
  classical
  let g : ℝ × E → E := fun p => if p.2 ∈ U₀ then χ p.2 • (f p.1 (inv p.2) - p.2) else 0
  have hgU : ∀ s, ∀ y ∈ W₀, g (s, f s₀ y) = χ (f s₀ y) • (f s y - f s₀ y) := fun s y hy => by
    simp only [g, if_pos (show f s₀ y ∈ U₀ from mem_image_of_mem _ hy), hinvl y hy]
  have hgout : ∀ s, ∀ x ∉ C, g (s, x) = 0 := fun s x hx => by
    simp only [g]
    split_ifs
    · rw [hχ0 x hx, zero_smul]
    · rfl
  have hg : ContDiff ℝ ∞ g := by
    refine contDiff_iff_contDiffAt.2 fun p => ?_
    by_cases hp : p.2 ∈ U₀
    · obtain ⟨y, hy, e⟩ := hp
      have hmem : ((p.1, inv p.2) : ℝ × E) ∈ (univ : Set ℝ) ×ˢ W := by
        rw [← e, hinvl y hy]
        exact ⟨mem_univ _, hW₀W hy⟩
      have hpU : p.2 ∈ U₀ := e ▸ mem_image_of_mem _ hy
      have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × E => f q.1 (inv q.2)) p :=
        ContDiffAt.comp p (f := fun q : ℝ × E => (q.1, inv q.2)) (g := uncurry f)
          (hf.contDiffAt ((isOpen_univ.prod hW).mem_nhds hmem))
          (contDiffAt_fst.prodMk ((hinv _ hpU).comp p contDiffAt_snd))
      refine ((hχ.comp contDiff_snd).contDiffAt.smul
        (h1.sub contDiffAt_snd)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_univ.prod hU₀).mem_nhds (x := p) ⟨mem_univ _, hpU⟩] with q hq
      simp only [g, if_pos hq.2]
      rfl
    · have hpC : p.2 ∉ C := fun h => hp (hCU h)
      refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_univ.prod hC.isClosed.isOpen_compl).mem_nhds (x := p)
        ⟨mem_univ _, hpC⟩] with q hq
      exact hgout q.1 q.2 hq.2
  have hg0 : ∀ x, g (s₀, x) = 0 := fun x => by
    simp only [g]
    split_ifs with hx
    · obtain ⟨y, hy, rfl⟩ := hx
      rw [hinvl y hy, sub_self, smul_zero]
    · rfl
  -- the support
  let C' : Set E := C \ f s₀ '' (W₀ ∩ V)
  have hC' : IsCompact C' := hC.diff
    (isOpen_image_of_isLocalDiffeomorphAt (hW₀.inter hV) fun y hy => hdiff₀ y hy.1)
  have hC'O : C' ⊆ O := by
    rintro x ⟨hxC, hxV⟩
    obtain ⟨y, hy, rfl⟩ := hCU hxC
    exact hy.1.2.elim And.right fun h => absurd ⟨y, ⟨hy, h.1⟩, rfl⟩ hxV
  have hgC' : ∀ s, ∀ x ∉ C', g (s, x) = 0 := fun s x hx => by
    by_cases hxC : x ∈ C
    · obtain ⟨y, ⟨hy, hyV⟩, rfl⟩ : x ∈ f s₀ '' (W₀ ∩ V) := by_contra fun h => hx ⟨hxC, h⟩
      rw [hgU s y hy, hfix s y ⟨hyV, hW₀W hy⟩, hfix s₀ y ⟨hyV, hW₀W hy⟩, sub_self, smul_zero]
    · exact hgout s x hxC
  obtain ⟨R, hR⟩ := hC.isBounded.subset_ball (0 : E)
  obtain ⟨δ, hδ, hsmall⟩ := IsotopyExtension.exists_forall_nnnorm_fderiv_le hg hg0 (R := R)
    (fun s x hx => hgout s x fun h => by
      have := mem_ball_zero_iff.1 (hR h)
      linarith) (η := 1 / 2) (by norm_num)
  have hgs : ∀ s, ContDiff ℝ ∞ fun x => g (s, x) := fun s =>
    hg.comp (contDiff_const.prodMk contDiff_id)
  have hhalf : (1 / 2 : ℝ≥0) < 1 := by
    rw [← NNReal.coe_lt_coe]
    norm_num
  -- the steps `x ↦ x + g (s, x)` are diffeomorphisms
  have hKinv : ∀ s, |s - s₀| < δ → ∃ J : E → E, ContDiff ℝ ∞ J ∧
      LeftInverse J (fun x => x + g (s, x)) ∧ RightInverse J (fun x => x + g (s, x)) := fun s hs =>
    IsotopyExtension.exists_contDiff_inverse_id_add (by simp) (hgs s) hhalf (hsmall s hs)
  refine ⟨δ, hδ, fun s hs hs01 σ hσ hσ0 hσδ hσ01 => ?_⟩
  obtain ⟨J, hJ, hJl, hJr⟩ := hKinv s hs
  have hKσ : ContDiff ℝ ∞ fun q : ℝ × E => q.2 + g (σ q.1, q.2) :=
    contDiff_snd.add (hg.comp ((hσ.comp contDiff_fst).prodMk contDiff_snd))
  have hbij : ∀ t, Bijective fun x => x + g (σ t, x) := fun t => by
    obtain ⟨J', -, h1, h2⟩ := hKinv (σ t) (hσδ t)
    exact bijective_iff_has_inverse.2 ⟨J', h1, h2⟩
  have hequiv : ∀ t x, ∃ f' : E ≃L[ℝ] E,
      HasFDerivAt (fun y => y + g (σ t, y)) (f' : E →L[ℝ] E) x := fun t x => by
    exact PlaneIsotopy.exists_equiv_hasFDerivAt_id_add hhalf
      (lipschitzWith_of_nnnorm_fderiv_le ((hgs (σ t)).differentiable (by simp)) (hsmall _ (hσδ t)))
      ((hgs (σ t)).differentiable (by simp)) x
  obtain ⟨G, hG⟩ := PlaneIsotopy.exists_isotopy_of_bijective hKσ hbij hequiv
  let Ginv : ℝ → E → E := fun t x => (G.symm (t, x)).2
  have hGinv : ContDiff ℝ ∞ (uncurry Ginv) := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun q => (G.symm q).2 :=
      contMDiff_snd.comp G.symm.contMDiff
    have h : ∀ k : ℝ × E → E, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ k →
        ContDiff ℝ ∞ k := fun k hk => by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hk
      exact hk.contDiff
    exact h _ h1
  have hGl : ∀ t x, Ginv t (x + g (σ t, x)) = x := fun t x => by
    simp only [Ginv, ← hG, Diffeomorph.symm_apply_apply]
  have hGr : ∀ t x, Ginv t x + g (σ t, Ginv t x) = x := fun t x => by
    obtain ⟨z, hz⟩ := (hbij t).2 x
    simp only at hz
    rw [← hz, hGl, hz]
  have hfixK : ∀ r, ∀ x ∉ C', x + g (r, x) = x := fun r x hx => by rw [hgC' r x hx, add_zero]
  have hJfix : ∀ x ∉ C', J x = x := fun x hx => by
    have := hJl x
    rwa [show (fun x => x + g (s, x)) x = x from hfixK s x hx] at this
  have hA₀g : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x ∈ A₀, g (r, x) = 0 := fun r hr x hx => by
    by_cases hxU : x ∈ U₀
    · obtain ⟨y, hy, rfl⟩ := hxU
      have hW' : f s₀ y ∈ W₂ := hy.2.2.resolve_left (not_not.2 hx)
      have hWy : f s₀ y ∈ W := hW'.2.elim And.left And.right
      have e : f s₀ (f s₀ y) = f s₀ y := hA₀fix s₀ hs₀ _ ⟨hx, hWy⟩
      have e' : f s₀ y = y :=
        (hTinj.mono fun z (hz : z ∈ W₂) => interior_subset hz.1.1) hW' hy.1 e
      rw [hgU r y hy, e', hA₀fix r hr y ⟨by rwa [e'] at hx, hW₀W hy⟩, sub_self, smul_zero]
    · simp only [g, if_neg hxU]
  refine ⟨fun t x => J x + g (σ t, J x),
    ⟨hKσ.comp (contDiff_fst.prodMk (hJ.comp contDiff_snd)), fun x => ?_,
      ⟨fun t x => Ginv t x + g (s, Ginv t x),
        hGinv.add (hg.comp (contDiff_const.prodMk hGinv)), fun t x => ?_⟩,
      C', hC', hC'O, fun t x hx => by simp only [hJfix x hx, hfixK (σ t) x hx]⟩,
    fun t x ht => ?_, fun ℓ a e he hle hline => ?_, fun A hA => ?_, fun t x hx => ?_, ?_⟩
  · simp only [hσ0]
    exact hJr x
  · refine ⟨?_, ?_⟩
    · simp only [hGl]
      exact hJr x
    · have := hJl (Ginv t x)
      simp only at this ⊢
      rw [this, hGr]
  · simp only [ht]
    exact hJr x
  · -- the sides of a hyperplane
    have hzero : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x, ℓ x = a → ℓ (g (r, x)) = 0 := fun r hr x hx => by
      by_cases hxU : x ∈ U₀
      · obtain ⟨y, hy, rfl⟩ := hxU
        have hya : ℓ y = a := (hline s₀ hs₀ y (hW₀W hy)).1 hx
        rw [hgU r y hy, map_smul, map_sub, (hline r hr y (hW₀W hy)).2 hya, hx, sub_self,
          smul_zero]
      · simp only [g, if_neg hxU, map_zero]
    have hside : ∀ r, |r - s₀| < δ → r ∈ Icc (0 : ℝ) 1 → ∀ x,
        SignType.sign (ℓ (x + g (r, x)) - a) = SignType.sign (ℓ x - a) := fun r hr hr01 x => by
      set τ : ℝ := ℓ x - a with hτ
      let x₀ : E := x - τ • e
      have hx₀ : ℓ x₀ = a := by simp [x₀, he, hτ]
      have hlip := lipschitzWith_of_nnnorm_fderiv_le ((hgs r).differentiable (by simp))
        (hsmall r hr)
      have h1 : ‖g (r, x) - g (r, x₀)‖ ≤ 1 / 2 * ‖x - x₀‖ := by
        simpa [dist_eq_norm] using hlip.dist_le_mul x x₀
      have h2 : |ℓ (g (r, x))| ≤ 1 / 2 * |τ| := by
        have e1 : ℓ (g (r, x)) = ℓ (g (r, x) - g (r, x₀)) := by
          rw [map_sub, hzero r hr01 x₀ hx₀, sub_zero]
        have e2 : x - x₀ = τ • e := by simp [x₀]
        rw [e2, norm_smul, Real.norm_eq_abs] at h1
        have hb := (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg ℓ))
        rw [← e1, Real.norm_eq_abs] at hb
        nlinarith [abs_nonneg τ, norm_nonneg ℓ, norm_nonneg e]
      have e3 : ℓ (x + g (r, x)) - a = τ + ℓ (g (r, x)) := by rw [map_add, hτ]; ring
      rw [e3]
      rcases lt_trichotomy τ 0 with hneg | h0 | hpos
      · rw [sign_neg hneg, sign_neg]
        rw [abs_of_neg hneg] at h2
        linarith [le_abs_self (ℓ (g (r, x)))]
      · rw [h0, abs_zero, mul_zero] at h2
        rw [abs_nonpos_iff.1 h2, add_zero]
      · rw [sign_pos hpos, sign_pos]
        rw [abs_of_pos hpos] at h2
        linarith [neg_abs_le (ℓ (g (r, x)))]
    intro t x
    have h1 := hside s hs hs01 (J x)
    have h2 : J x + g (s, J x) = x := hJr x
    rw [h2] at h1
    rw [h1]
    exact hside (σ t) (hσδ t) (hσ01 t) (J x)
  · -- the points of a subspace and the points outside it
    have hmem : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x ∈ A, g (r, x) ∈ A := fun r hr x hx => by
      by_cases hxU : x ∈ U₀
      · obtain ⟨y, hy, rfl⟩ := hxU
        rw [hgU r y hy]
        exact A.smul_mem _ (A.sub_mem ((hA r hr y (hW₀W hy)).2
          ((hA s₀ hs₀ y (hW₀W hy)).1 hx)) hx)
      · simp only [g, if_neg hxU]
        exact A.zero_mem
    have hiff : ∀ r, |r - s₀| < δ → r ∈ Icc (0 : ℝ) 1 → ∀ x, x + g (r, x) ∈ A ↔ x ∈ A := by
      intro r hr hr01 x
      refine ⟨fun hx => ?_, fun hx => A.add_mem hx (hmem r hr01 x hx)⟩
      have hlip := lipschitzWith_of_nnnorm_fderiv_le ((hgs r).differentiable (by simp))
        (hsmall r hr)
      let T : A → A := fun a => ⟨x + g (r, x) - g (r, a), A.sub_mem hx (hmem r hr01 a a.2)⟩
      have hT : ContractingWith (1 / 2) T := ⟨hhalf, LipschitzWith.of_dist_le_mul fun a b => by
        rw [Subtype.dist_eq, dist_sub_left]
        exact hlip.dist_le_mul _ _⟩
      let a : A := hT.fixedPoint T
      have ha : x + g (r, x) - g (r, a) = a := congrArg Subtype.val hT.fixedPoint_isFixedPt.eq
      obtain ⟨J', -, h1, -⟩ := hKinv r hr
      have e : x = (a : E) := h1.injective
        (show x + g (r, x) = a + g (r, a) by linear_combination (norm := abel) ha)
      exact e ▸ a.2
    intro t x
    have h2 : J x + g (s, J x) = x := hJr x
    conv_rhs => rw [← h2, hiff s hs hs01 (J x)]
    exact hiff (σ t) (hσδ t) (hσ01 t) (J x)
  · -- the fixed closed set
    have hJx : J x = x := by
      have h := hJl x
      simp only [hA₀g s hs01 x hx, add_zero] at h
      exact h
    simp only [hJx, hA₀g _ (hσ01 t) x hx, add_zero]
  · -- agreement near `K`
    have h1 : ∀ᶠ y in 𝓝ˢ K, χ (f s₀ y) = 1 := by
      have hc : ∀ y ∈ K, ContinuousAt (f s₀) y := fun y hy => (hat y (hKW hy)).continuousAt
      rw [eventually_nhdsSet_iff_forall] at hχ1 ⊢
      exact fun y hy => (hc y hy).eventually (hχ1 _ (mem_image_of_mem _ hy))
    filter_upwards [h1, hW₀.mem_nhdsSet.2 hKW₀] with y hy hyW t
    have hK' : ∀ r, f s₀ y + g (r, f s₀ y) = f r y := fun r => by
      rw [hgU r y hyW, hy, one_smul]
      abel
    have hJy : J (f s y) = f s₀ y := by
      conv_lhs => rw [← hK' s]
      exact hJl (f s₀ y)
    simp only [hJy, hK']

/-- **Isotopy extension for germs along a compact set**, keeping the sides of hyperplanes and
the points of linear subspaces which the germs keep, and fixing the points of a closed set which
they fix. -/
theorem exists_supportedFamily_extending_fixing {K W O V : Set E} (hK : IsCompact K)
    (hW : IsOpen W)
    (hKW : K ⊆ W) {f : ℝ → E → E} (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ W))
    (h0 : ∀ y ∈ W, f 0 y = y) (hO : IsOpen O) (hV : IsOpen V)
    (hfix : ∀ s, ∀ y ∈ V ∩ W, f s y = y)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (f s) K)
    (hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, Bijective (fderiv ℝ (f s) y))
    (hmaps : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, f s y ∈ O ∨ y ∈ V) {A₀ : Set E} (hA₀ : IsClosed A₀)
    (hA₀fix : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ A₀ ∩ W, f s y = y)
    (hA₀back : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, f s y ∈ A₀ → y ∈ A₀) :
    ∃ (Θ : ℝ → E → E) (τ : ℝ → ℝ), IsSupportedFamily O Θ ∧
      (∀ ℓ : E →L[ℝ] ℝ, ∀ a : ℝ, ∀ e : E, ℓ e = 1 → ‖ℓ‖ * ‖e‖ ≤ 1 →
          (∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ W, ℓ (f r y) = a ↔ ℓ y = a) → KeepsSides ℓ a Θ) ∧
      (∀ A : Submodule ℝ E, (∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ W, f r y ∈ A ↔ y ∈ A) →
          ∀ t x, Θ t x ∈ A ↔ x ∈ A) ∧
      (∀ t, ∀ x ∈ A₀, Θ t x = x) ∧
      ContDiff ℝ ∞ τ ∧ τ 0 = 0 ∧ τ 1 = 1 ∧ (∀ t, τ t ∈ Icc (0 : ℝ) 1) ∧
      ∀ᶠ y in 𝓝ˢ K, ∀ t, Θ t y = f (τ t) y := by
  let R : ℝ → Prop := fun s => ∃ (Θ : ℝ → E → E) (τ : ℝ → ℝ), IsSupportedFamily O Θ ∧
      (∀ ℓ : E →L[ℝ] ℝ, ∀ a : ℝ, ∀ e : E, ℓ e = 1 → ‖ℓ‖ * ‖e‖ ≤ 1 →
          (∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ W, ℓ (f r y) = a ↔ ℓ y = a) → KeepsSides ℓ a Θ) ∧
      (∀ A : Submodule ℝ E, (∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ W, f r y ∈ A ↔ y ∈ A) →
          ∀ t x, Θ t x ∈ A ↔ x ∈ A) ∧
      (∀ t, ∀ x ∈ A₀, Θ t x = x) ∧
      ContDiff ℝ ∞ τ ∧ τ 0 = 0 ∧ τ 1 = s ∧ (∀ t, τ t ∈ Icc (0 : ℝ) 1) ∧
      ∀ᶠ y in 𝓝ˢ K, ∀ t, Θ t y = f (τ t) y
  have hR0 : R 0 := ⟨fun _ x => x, fun _ => 0, IsSupportedFamily.refl O,
    fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => Iff.rfl, fun _ _ _ => rfl, contDiff_const, rfl, rfl,
    fun _ => ⟨le_rfl, zero_le_one⟩, by
      filter_upwards [hW.mem_nhdsSet.2 hKW] with y hy t using (h0 y hy).symm⟩
  have hstep : ∀ s₀ ∈ Icc (0 : ℝ) 1, ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      |s - s₀| < δ → |s' - s₀| < δ → R s → R s' := by
    intro s₀ hs₀
    obtain ⟨δ, hδ, hH⟩ := exists_step hK hW hKW hf hO hV hfix hs₀ (hinj s₀ hs₀) (hder s₀ hs₀)
      (hmaps s₀ hs₀) hA₀ hA₀fix (hA₀back s₀ hs₀)
    refine ⟨δ, hδ, fun s hs s' hs' hd hd' hRs => ?_⟩
    obtain ⟨Θ, τ, hΘ, hΘs, hΘA, hΘf, hτ, hτ0, hτ1, hτI, hag⟩ := hRs
    let a : ℝ → ℝ := fun t => Real.smoothTransition (2 * t)
    let σ : ℝ → ℝ := fun t => s + (s' - s) * Real.smoothTransition (2 * t - 1)
    have ha : ContDiff ℝ ∞ a := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
    have hσ : ContDiff ℝ ∞ σ := contDiff_const.add (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))
    have hσb : ∀ t, ∀ I : Set ℝ, Convex ℝ I → s ∈ I → s' ∈ I → σ t ∈ I := fun t I hI h1 h2 =>
      hI.add_smul_sub_mem h1 h2 ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
        |> fun h => by
          have e : σ t = s + Real.smoothTransition (2 * t - 1) • (s' - s) := by
            simp only [σ, smul_eq_mul]
            ring
          rwa [e]
    have hσI : ∀ t, σ t ∈ Icc (0 : ℝ) 1 := fun t => hσb t _ (convex_Icc 0 1) hs hs'
    have hσδ : ∀ t, |σ t - s₀| < δ := fun t => by
      have h := hσb t (ball s₀ δ) (convex_ball _ _) (by rwa [mem_ball, Real.dist_eq])
        (by rwa [mem_ball, Real.dist_eq])
      rwa [mem_ball, Real.dist_eq] at h
    have hσ0 : σ 0 = s := by simp [σ, Real.smoothTransition.zero_of_nonpos]
    have hσ1 : σ 1 = s' := by
      simp [σ, show (2 : ℝ) - 1 = 1 by norm_num]
    obtain ⟨H, hHF, hHid, hHs, hHA, hHf, hHag⟩ := hH s hd hs σ hσ hσ0 hσδ hσI
    have hcase : ∀ t, σ t = s ∨ a t = 1 := fun t => by
      rcases le_total (2 * t - 1) 0 with h | h
      · left
        simp [σ, Real.smoothTransition.zero_of_nonpos h]
      · right
        exact Real.smoothTransition.one_of_one_le (by linarith)
    refine ⟨fun t x => H t (Θ (a t) x), fun t => τ (a t) + (σ t - s),
      hHF.comp (hΘ.reparam ha (by simp [a])),
      fun ℓ c e he hle hl t x => (hHs ℓ c e he hle hl t _).trans (hΘs ℓ c e he hle hl (a t) x),
      fun A hl t x => (hHA A hl t _).trans (hΘA A hl (a t) x),
      fun t x hx => by simp only [hΘf (a t) x hx, hHf t x hx],
      (hτ.comp ha).add (hσ.sub contDiff_const), by simp [a, hτ0, hσ0],
      by
        simp only [a, hσ1]
        rw [Real.smoothTransition.one_of_one_le (by norm_num), hτ1, add_sub_cancel],
      fun t => ?_, ?_⟩
    · rcases hcase t with h | h
      · simpa [h] using hτI (a t)
      · simpa [h, hτ1] using hσI t
    · filter_upwards [hag, hHag] with y hy hy' t
      simp only [hy]
      rcases hcase t with h | h
      · rw [hHid t _ h, h, sub_self, add_zero]
      · rw [h, hτ1, hy' t, add_sub_cancel]
  have key : ∀ x : Icc (0 : ℝ) 1, R x := by
    let S : Set (Icc (0 : ℝ) 1) := {x | R x}
    have hS : IsClopen S := by
      constructor
      · rw [← isOpen_compl_iff, Metric.isOpen_iff]
        intro x hx
        obtain ⟨δ, hδ, h⟩ := hstep x x.2
        refine ⟨δ, hδ, fun y hy hyS => hx ?_⟩
        rw [mem_ball, Subtype.dist_eq, Real.dist_eq] at hy
        exact h y y.2 x x.2 hy (by simpa using hδ) hyS
      · rw [Metric.isOpen_iff]
        intro x hx
        obtain ⟨δ, hδ, h⟩ := hstep x x.2
        refine ⟨δ, hδ, fun y hy => ?_⟩
        rw [mem_ball, Subtype.dist_eq, Real.dist_eq] at hy
        exact h x x.2 y y.2 (by simpa using hδ) hy hx
    have hne : S.Nonempty := ⟨⟨0, le_rfl, zero_le_one⟩, hR0⟩
    exact fun x => by
      have hx : x ∈ S := by simp [hS.eq_univ hne]
      exact hx
  obtain ⟨Θ, τ, h⟩ := key ⟨1, zero_le_one, le_rfl⟩
  exact ⟨Θ, τ, h⟩

/-- **Isotopy extension for germs along a compact set**, keeping the sides of hyperplanes and
the points of linear subspaces which the germs keep. -/
theorem exists_supportedFamily_extending_keeping {K W O V : Set E} (hK : IsCompact K)
    (hW : IsOpen W)
    (hKW : K ⊆ W) {f : ℝ → E → E} (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ W))
    (h0 : ∀ y ∈ W, f 0 y = y) (hO : IsOpen O) (hV : IsOpen V)
    (hfix : ∀ s, ∀ y ∈ V ∩ W, f s y = y)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (f s) K)
    (hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, Bijective (fderiv ℝ (f s) y))
    (hmaps : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, f s y ∈ O ∨ y ∈ V) :
    ∃ (Θ : ℝ → E → E) (τ : ℝ → ℝ), IsSupportedFamily O Θ ∧
      (∀ ℓ : E →L[ℝ] ℝ, ∀ a : ℝ, ∀ e : E, ℓ e = 1 → ‖ℓ‖ * ‖e‖ ≤ 1 →
          (∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ W, ℓ (f r y) = a ↔ ℓ y = a) → KeepsSides ℓ a Θ) ∧
      (∀ A : Submodule ℝ E, (∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ W, f r y ∈ A ↔ y ∈ A) →
          ∀ t x, Θ t x ∈ A ↔ x ∈ A) ∧
      ContDiff ℝ ∞ τ ∧ τ 0 = 0 ∧ τ 1 = 1 ∧ (∀ t, τ t ∈ Icc (0 : ℝ) 1) ∧
      ∀ᶠ y in 𝓝ˢ K, ∀ t, Θ t y = f (τ t) y := by
  obtain ⟨Θ, τ, h1, h2, h3, -, h⟩ := exists_supportedFamily_extending_fixing hK hW hKW hf h0 hO hV
    hfix hinj hder hmaps (A₀ := ∅) isClosed_empty (fun _ _ y hy => hy.1.elim)
    (fun _ _ _ _ hy => hy.elim)
  exact ⟨Θ, τ, h1, h2, h3, h⟩


/-- **Isotopy extension for germs along a compact set.** -/
theorem exists_supportedFamily_extending {K W O V : Set E} (hK : IsCompact K) (hW : IsOpen W)
    (hKW : K ⊆ W) {f : ℝ → E → E} (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ W))
    (h0 : ∀ y ∈ W, f 0 y = y) (hO : IsOpen O) (hV : IsOpen V)
    (hfix : ∀ s, ∀ y ∈ V ∩ W, f s y = y)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (f s) K)
    (hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, Bijective (fderiv ℝ (f s) y))
    (hmaps : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, f s y ∈ O ∨ y ∈ V) :
    ∃ (Θ : ℝ → E → E) (τ : ℝ → ℝ), IsSupportedFamily O Θ ∧
      (∀ ℓ : E →L[ℝ] ℝ, ∀ a : ℝ, ∀ e : E, ℓ e = 1 → ‖ℓ‖ * ‖e‖ ≤ 1 →
          (∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ W, ℓ (f r y) = a ↔ ℓ y = a) → KeepsSides ℓ a Θ) ∧
      ContDiff ℝ ∞ τ ∧ τ 0 = 0 ∧ τ 1 = 1 ∧ (∀ t, τ t ∈ Icc (0 : ℝ) 1) ∧
      ∀ᶠ y in 𝓝ˢ K, ∀ t, Θ t y = f (τ t) y := by
  obtain ⟨Θ, τ, h1, h2, -, h⟩ :=
    exists_supportedFamily_extending_keeping hK hW hKW hf h0 hO hV hfix hinj hder hmaps
  exact ⟨Θ, τ, h1, h2, h⟩

end Manifold
