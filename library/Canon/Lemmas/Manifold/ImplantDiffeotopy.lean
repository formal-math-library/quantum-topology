/-
Implanting an isotopy of a manifold with compact support along an injective local diffeomorphism.
-/
import Canon.Lemmas.Manifold.ImplantFamily
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Implanting an isotopy along an injective local diffeomorphism

An injective local diffeomorphism `q : N → M` into a Hausdorff manifold carries a smooth family
of diffeomorphisms of `N` with compact support, which starts at the identity, to such a family
of `M`.  The manifolds may have boundary; the parameter space need not be a vector space.

## Main result

* `Manifold.exists_diffeomorph_family_implant`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [Nonempty N] {q : N → M}

/-- The implants of the members of a smooth family of maps which are the identity outside one
compact set are smooth in the parameter and the point together. -/
theorem contMDiff_implantFamily_family [T2Space M] (hinj : Injective q)
    (hq : IsLocalDiffeomorph J I ∞ q) {C : Set N} (hC : IsCompact C) {k : ℝ → N → N}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ fun p : ℝ × N => k p.1 p.2)
    (hfix : ∀ s, ∀ z ∉ C, k s z = z) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      fun p : ℝ × M => implantFamily (fun _ : Unit => q) univ (k p.1) p.2 := by
  have hinj' : ∀ _ : Unit, InjOn q univ := fun _ => hinj.injOn
  have hdisj : Pairwise fun _ _ : Unit => Disjoint (q '' univ) (q '' univ) :=
    fun _ _ h => absurd rfl h
  intro p
  by_cases hp : p.2 ∈ q '' univ
  · obtain ⟨z, -, hz⟩ := hp
    have hmem : (univ : Set ℝ) ×ˢ (q '' univ) ∈ 𝓝 p :=
      (isOpen_univ.prod (isOpen_image_of_forall_isLocalDiffeomorphAt isOpen_univ
        fun w _ => hq w)).mem_nhds ⟨mem_univ _, ⟨z, mem_univ _, hz⟩⟩
    have h1 : ContMDiffAt I J ∞ (invFunOn q univ) p.2 := by
      rw [← hz]
      exact (isLocalDiffeomorphAt_invFunOn isOpen_univ hinj.injOn (mem_univ z) (hq z)).contMDiffAt
    have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod J) ∞
        (fun x : ℝ × M => (x.1, invFunOn q univ x.2)) p :=
      contMDiffAt_fst.prodMk (h1.comp p contMDiffAt_snd)
    have h3 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞
        (fun x : ℝ × M => q (k x.1 (invFunOn q univ x.2))) p :=
      ContMDiffAt.comp p (hq.contMDiff _) (hk.contMDiffAt.comp p h2)
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with x hx
    obtain ⟨-, w, -, hw⟩ := hx
    rw [← hw, implantFamily_apply (q := fun _ : Unit => q) hinj' hdisj _ () (mem_univ w),
      hinj.injOn.leftInvOn_invFunOn (mem_univ w)]
  · have hp' : p.2 ∉ q '' C := fun h => hp (image_mono (subset_univ C) h)
    have hmem : (univ : Set ℝ) ×ˢ (q '' C)ᶜ ∈ 𝓝 p :=
      (isOpen_univ.prod (hC.image hq.contMDiff.continuous).isClosed.isOpen_compl).mem_nhds
        ⟨mem_univ _, hp'⟩
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with x hx
    exact implantFamily_of_notMem_image hinj' hdisj (hfix x.1) fun _ => hx.2

/-- **Implanting an isotopy.**  An injective local diffeomorphism carries an isotopy with compact
support to a smooth family of diffeomorphisms which starts at the identity and is the identity
outside the image of the support. -/
theorem exists_diffeomorph_family_implant [T2Space M] (hinj : Injective q)
    (hq : IsLocalDiffeomorph J I ∞ q) {C : Set N} (hC : IsCompact C) {k l : ℝ → N → N}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ fun p : ℝ × N => k p.1 p.2)
    (hl : ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ fun p : ℝ × N => l p.1 p.2)
    (hkl : ∀ s z, k s (l s z) = z) (hlk : ∀ s z, l s (k s z) = z)
    (h0 : ∀ z, k 0 z = z) (hfix : ∀ s, ∀ z ∉ C, k s z = z) :
    ∃ Ξ : ℝ → M ≃ₘ⟮I, I⟯ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Ξ p.1 p.2) ∧
      (∀ x, Ξ 0 x = x) ∧ (∀ s z, Ξ s (q z) = q (k s z)) ∧
      ∀ s, ∀ x ∉ q '' C, Ξ s x = x := by
  have hinj' : ∀ _ : Unit, InjOn q univ := fun _ => hinj.injOn
  have hdisj : Pairwise fun _ _ : Unit => Disjoint (q '' univ) (q '' univ) :=
    fun _ _ h => absurd rfl h
  have hlfix : ∀ s, ∀ z ∉ C, l s z = z := fun s z hz => by
    have := hlk s z
    rwa [hfix s z hz] at this
  let K : (ℝ → N → N) → ℝ → M → M := fun k s x => implantFamily (fun _ : Unit => q) univ (k s) x
  have hK : ∀ (k : ℝ → N → N) s z, K k s (q z) = q (k s z) := fun k s z =>
    implantFamily_apply (q := fun _ : Unit => q) hinj' hdisj _ () (mem_univ z)
  have hout : ∀ (k : ℝ → N → N) s x, x ∉ q '' univ → K k s x = x := fun k s x hx =>
    implantFamily_of_notMem _ fun _ => hx
  have hKK : ∀ (k l : ℝ → N → N), (∀ s z, k s (l s z) = z) → ∀ s x, K k s (K l s x) = x := by
    intro k l hkl s x
    by_cases hx : x ∈ q '' univ
    · obtain ⟨z, -, rfl⟩ := hx
      rw [hK, hK, hkl]
    · rw [hout l s x hx, hout k s x hx]
  have hsk := contMDiff_implantFamily_family (I := I) hinj hq hC hk hfix
  have hsl := contMDiff_implantFamily_family (I := I) hinj hq hC hl hlfix
  refine ⟨fun s => ⟨⟨K k s, K l s, hKK l k hlk s, hKK k l hkl s⟩,
      hsk.comp (contMDiff_const.prodMk contMDiff_id),
      hsl.comp (contMDiff_const.prodMk contMDiff_id)⟩, hsk, fun x => ?_, fun s z => hK k s z,
    fun s x hx => implantFamily_of_notMem_image hinj' hdisj (hfix s) fun _ => hx⟩
  show K k 0 x = x
  by_cases hx : x ∈ q '' univ
  · obtain ⟨z, -, rfl⟩ := hx
    rw [hK, h0]
  · exact hout k 0 x hx

end Manifold
