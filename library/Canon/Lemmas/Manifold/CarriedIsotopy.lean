/-
Isotopies carried over to another manifold.
-/
import Canon.Lemmas.Manifold.ImplantFamily
import Canon.Manifold.CompactIsotopy

/-!
# Isotopies carried over to another manifold

A compactly supported isotopy of a manifold that moves the points of an open set only is carried to
another manifold by an injective local diffeomorphism of this open set.

## Main result

* `Manifold.IsCompactlySupportedIsotopy.exists_carried`: **the isotopy of the other manifold.**
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {q : N → M} {W C : Set N}

/-- A smooth family of maps, carried over. -/
private theorem contMDiff_implantOn_family [Nonempty N] (hW : IsOpen W)
    (hq : ∀ z ∈ W, IsLocalDiffeomorphAt J I ∞ q z) (hinj : InjOn q W) (hC : IsCompact C)
    (hCW : C ⊆ W) {h : ℝ → N → N}
    (hh : ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ fun p : ℝ × N => h p.1 p.2)
    (hhC : ∀ t, ∀ z ∉ C, h t z = z) (hhW : ∀ t, MapsTo (h t) W W) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => implantOn q W (h p.1) p.2 := by
  rintro ⟨t, y⟩
  by_cases hy : y ∈ q '' W
  · obtain ⟨z, hz, rfl⟩ := hy
    have h1 := (isLocalDiffeomorphAt_invFunOn hW hinj hz (hq z hz)).contMDiffAt
    have h2 : h t (invFunOn q W (q z)) ∈ W := hhW t ((hinj.leftInvOn_invFunOn hz).symm ▸ hz)
    have h3 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) J ∞ (fun r : ℝ × M => h r.1 (invFunOn q W r.2))
        (t, q z) := (hh _).comp (t, q z) (contMDiffAt_fst.prodMk (h1.comp (t, q z) contMDiffAt_snd))
    refine (ContMDiffAt.comp (t, q z) (hq _ h2).contMDiffAt h3).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd ((isOpen_image_of_forall_isLocalDiffeomorphAt hW hq).mem_nhds
      ⟨z, hz, rfl⟩)] with r hr using if_pos hr
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    have h1 : IsClosed (q '' C) := (hC.image_of_continuousOn fun z hz =>
      (hq z (hCW hz)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
    filter_upwards [continuousAt_snd (h1.isOpen_compl.mem_nhds fun h => hy (image_mono hCW h))]
      with r hr using implantOn_of_notMem_image hinj (hhC r.1) hr

/-- **The isotopy of the other manifold.** -/
theorem IsCompactlySupportedIsotopy.exists_carried {ψ : ℝ → N ≃ₘ⟮J, J⟯ N}
    (hψ : IsCompactlySupportedIsotopy J ψ) (hW : IsOpen W)
    (hq : ∀ z ∈ W, IsLocalDiffeomorphAt J I ∞ q z) (hinj : InjOn q W) (hC : IsClosed C)
    (hCW : C ⊆ W) (hψC : ∀ t, ∀ z ∉ C, ψ t z = z) :
    ∃ Φ : ℝ → M ≃ₘ⟮I, I⟯ M, IsCompactlySupportedIsotopy I Φ ∧
      (∀ t, ∀ z ∈ W, Φ t (q z) = q (ψ t z)) ∧
        ∀ t y, (∀ z ∈ W, q z = y → ψ t z = z) → Φ t y = y := by
  obtain ⟨h1, h2, K, hK, hψK⟩ := hψ
  obtain hN | hN := isEmpty_or_nonempty N
  · exact ⟨fun _ => .refl I M ∞, ⟨contMDiff_snd, rfl, ∅, isCompact_empty, fun _ _ _ => rfl⟩,
      fun _ z => isEmptyElim z, fun _ _ _ => rfl⟩
  have hid (t) (z) (hz : z ∉ K ∩ C) : ψ t z = z := by
    by_cases h : z ∈ K
    · exact hψC t z fun h' => hz ⟨h, h'⟩
    · exact hψK t z h
  have hid' (t) (z) (hz : z ∉ K ∩ C) : (ψ t).symm z = z :=
    (ψ t).toEquiv.symm_apply_eq.2 (hid t z hz).symm
  have hKW : K ∩ C ⊆ W := inter_subset_right.trans hCW
  have hmaps {k : N → N} (hk : Injective k) (hkC : ∀ z ∉ K ∩ C, k z = z) : MapsTo k W W := by
    intro z hz
    by_contra h
    exact h ((hk (hkC _ fun h' => h (hKW h'))).symm ▸ hz)
  have hs := contMDiff_implantOn_family hW hq hinj (hK.inter_right hC) hKW h1 hid
    fun t => hmaps (ψ t).injective (hid t)
  have hs' (t) := contMDiff_implantOn_family hW hq hinj (hK.inter_right hC) hKW
    (h := fun _ => (ψ t).symm) ((ψ t).symm.contMDiff.comp contMDiff_snd) (fun _ => hid' t)
    fun _ => hmaps (ψ t).symm.injective (hid' t)
  have hinv {k l : N → N} (hk : MapsTo k W W) (hlk : ∀ z, l (k z) = z) (y : M) :
      implantOn q W l (implantOn q W k y) = y := by
    by_cases hy : y ∈ q '' W
    · obtain ⟨z, hz, rfl⟩ := hy
      rw [implantOn_apply hinj _ hz, implantOn_apply hinj _ (hk hz), hlk]
    · rw [implantOn_of_notMem _ hy, implantOn_of_notMem _ hy]
  let Φ (t : ℝ) : M ≃ₘ⟮I, I⟯ M :=
    { toFun := implantOn q W (ψ t)
      invFun := implantOn q W (ψ t).symm
      left_inv := hinv (hmaps (ψ t).injective (hid t)) (ψ t).symm_apply_apply
      right_inv := hinv (hmaps (ψ t).symm.injective (hid' t)) (ψ t).apply_symm_apply
      contMDiff_toFun := hs.comp ((contMDiff_const (c := t)).prodMk contMDiff_id)
      contMDiff_invFun := (hs' t).comp ((contMDiff_const (c := t)).prodMk contMDiff_id) }
  have h3 (t) (z) (hz : z ∈ W) : Φ t (q z) = q (ψ t z) := implantOn_apply hinj _ hz
  have h4 (t) (y) (hy : ∀ z ∈ W, q z = y → ψ t z = z) : Φ t y = y := by
    by_cases h : y ∈ q '' W
    · obtain ⟨z, hz, rfl⟩ := h
      rw [h3 t z hz, hy z hz rfl]
    · exact implantOn_of_notMem _ h
  refine ⟨Φ, ⟨hs, Diffeomorph.ext fun y => h4 0 y fun z _ _ => by rw [h2]; rfl, q '' (K ∩ C),
    (hK.inter_right hC).image_of_continuousOn fun z hz =>
      (hq z (hKW hz)).contMDiffAt.continuousAt.continuousWithinAt, fun t y hy => h4 t y ?_⟩, h3, h4⟩
  exact fun z _ hzy => hid t z fun hz => hy ⟨z, hz, hzy⟩

end Manifold
