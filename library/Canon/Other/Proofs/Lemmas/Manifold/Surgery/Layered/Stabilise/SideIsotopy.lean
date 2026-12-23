import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.LayeredSetting
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Isotopies of the frontier of a side

An isotopy with compact support of the frontier surface of a side extends, pushed into the
collar, to a diffeomorphism of the manifold keeping the side. So isotopic curves bound discs alike.

## Main results

* `IsSideCollar.exists_diffeomorph_isotopy`: the extension;
* `BoundsSmoothDiscIn.image_of_isLocalDiffeomorph`: discs are carried by diffeomorphisms;
* `IsSideCollar.boundsDiscIn_isotopy`, `IsSideCollar.boundDisjointDiscsIn_isotopy`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X]

omit [IsManifold (𝓡 3) ∞ X] in
/-- A diffeomorphism carries a disc with its inside in a set to one with its inside in the
image. -/
theorem BoundsSmoothDiscIn.image_of_isLocalDiffeomorph {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {f : X → Y}
    {U S : Set X} (hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f) (hi : Injective f)
    (h : BoundsSmoothDiscIn U S) : BoundsSmoothDiscIn (f '' U) (f '' S) := by
  obtain ⟨d, hd, himm, hinj, hrim, hin⟩ := h
  refine ⟨f ∘ d, hf.contMDiff.comp hd, fun z hz => ?_, fun a ha b hb e => hinj ha hb (hi e),
    by rw [image_comp, hrim], by rw [image_comp]; exact image_mono hin⟩
  rw [differential, mfderiv_comp z ((hf _).mdifferentiableAt (by simp))
    (hd.mdifferentiableAt (by simp))]
  exact (bijective_differential (hf _) (by simp)).1.comp (himm z hz)

variable [T2Space X] {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {C : F × ℝ → X} {U : Set X}

omit [IsManifold (𝓡 3) ∞ X] [IsManifold (𝓡 2) ∞ F] in
/-- A self-map of the product with compact support lifts to a smooth self-map. -/
theorem contMDiff_extend_of_compact_support (hl : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C)
    (hi : Injective C) {G : F × ℝ → F × ℝ}
    (hG : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ G) {K : Set (F × ℝ)} (hK : IsCompact K)
    (hfix : ∀ q ∉ K, G q = q) : ContMDiff (𝓡 3) (𝓡 3) ∞ (extend C (C ∘ G) id) := by
  intro x
  by_cases hx : x ∈ range C
  · obtain ⟨q, rfl⟩ := hx
    have : Nonempty (F × ℝ) := ⟨q⟩
    have hinv : ContMDiffAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) ∞ (invFun C) (C q) :=
      (hl.toPartialDiffeomorphOfInjective hi).contMDiffOn_invFun.contMDiffAt
        (hl.isOpen_range.mem_nhds (mem_range_self q))
    refine (ContMDiffAt.comp (g := C ∘ G) (C q) (hl.contMDiff.comp hG).contMDiffAt
      hinv).congr_of_eventuallyEq ?_
    filter_upwards [hl.isOpen_range.mem_nhds (mem_range_self q)] with y hy
    obtain ⟨z, rfl⟩ := hy
    rw [hi.extend_apply, comp_apply, comp_apply, comp_apply, leftInverse_invFun hi z]
  · refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(hK.image hl.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds
      (fun ⟨q, _, h⟩ => hx ⟨q, h⟩)] with y hy
    by_cases hy' : y ∈ range C
    · obtain ⟨z, rfl⟩ := hy'
      rw [hi.extend_apply, comp_apply, hfix z fun h => hy ⟨z, h, rfl⟩]
      rfl
    · exact extend_apply' _ _ _ hy'

variable [T2Space F]

omit [IsManifold (𝓡 3) ∞ X] [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- An isotopy of the frontier surface extends to a diffeomorphism keeping the side. -/
theorem IsSideCollar.exists_diffeomorph_isotopy (hC : IsSideCollar C U) {h : F → F}
    (hh : IsCompactlyIsotopicToId (𝓡 2) h) :
    ∃ D : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X, D '' U = U ∧ ∀ p, D (C (p, 0)) = C (h p, 0) := by
  obtain ⟨Φ, hΦ, hΦ', h0, h1, K, hK, hfix⟩ := hh
  let ρ : ℝ → ℝ := fun t => Real.smoothTransition (1 - t ^ 2)
  have hρ : ContDiff ℝ ∞ ρ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))
  have hρ0 : ∀ t : ℝ, t ∉ Icc (-1 : ℝ) 1 → ρ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by
      simp only [mem_Icc, not_and_or, not_le] at ht
      rcases ht with ht | ht <;> nlinarith)
  let G : F × ℝ → F × ℝ := fun q => (Φ (ρ q.2) q.1, q.2)
  let G' : F × ℝ → F × ℝ := fun q => ((Φ (ρ q.2)).symm q.1, q.2)
  have hGs : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ G :=
    (hΦ.comp ((hρ.contMDiff.comp contMDiff_snd).prodMk contMDiff_fst)).prodMk contMDiff_snd
  have hG's : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ G' :=
    (hΦ'.comp ((hρ.contMDiff.comp contMDiff_snd).prodMk contMDiff_fst)).prodMk contMDiff_snd
  have hGG : ∀ q, G' (G q) = q := fun q =>
    Prod.ext ((Φ (ρ q.2)).symm_apply_apply q.1) rfl
  have hGG' : ∀ q, G (G' q) = q := fun q =>
    Prod.ext ((Φ (ρ q.2)).apply_symm_apply q.1) rfl
  have hGK : ∀ q ∉ K ×ˢ Icc (-1 : ℝ) 1, G q = q := by
    rintro ⟨p, t⟩ hq
    rw [mem_prod, not_and_or] at hq
    rcases hq with hp | ht
    · exact Prod.ext (hfix _ p hp) rfl
    · exact Prod.ext (by show Φ (ρ t) p = p; rw [hρ0 t ht, h0]) rfl
  have hG'K : ∀ q ∉ K ×ˢ Icc (-1 : ℝ) 1, G' q = q := fun q hq => by
    conv_lhs => rw [← hGK q hq]
    exact hGG q
  have hi := hC.injective
  have hDD : ∀ {A B : F × ℝ → F × ℝ}, (∀ q, A (B q) = q) →
      ∀ x, extend C (C ∘ A) id (extend C (C ∘ B) id x) = x := fun {A B} hAB x => by
    by_cases hx : x ∈ range C
    · obtain ⟨q, rfl⟩ := hx
      rw [hi.extend_apply, comp_apply, hi.extend_apply, comp_apply, hAB]
    · rw [extend_apply' (C ∘ B) id x hx]
      exact extend_apply' _ _ _ hx
  let D : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ X :=
    { toFun := extend C (C ∘ G) id
      invFun := extend C (C ∘ G') id
      left_inv := hDD hGG
      right_inv := hDD hGG'
      contMDiff_toFun := contMDiff_extend_of_compact_support hC.isLocalDiffeomorph hi hGs
        (hK.prod isCompact_Icc) hGK
      contMDiff_invFun := contMDiff_extend_of_compact_support hC.isLocalDiffeomorph hi hG's
        (hK.prod isCompact_Icc) hG'K }
  have hmem : ∀ x, extend C (C ∘ G) id x ∈ U ↔ x ∈ U := fun x => by
    by_cases hx : x ∈ range C
    · obtain ⟨⟨p, t⟩, rfl⟩ := hx
      rw [hi.extend_apply]
      exact (hC.mem_iff _ _).trans (hC.mem_iff p t).symm
    · rw [extend_apply' _ _ _ hx]; rfl
  refine ⟨D, Set.ext fun y => ⟨fun ⟨x, hx, e⟩ => e ▸ (hmem x).2 hx, fun hy => ?_⟩, fun p => ?_⟩
  · refine ⟨extend C (C ∘ G') id y, (hmem _).1 ?_, hDD hGG' y⟩
    rwa [hDD hGG' y]
  · show extend C (C ∘ G) id (C (p, 0)) = C (h p, 0)
    rw [hi.extend_apply]
    show C (Φ (ρ 0) p, 0) = C (h p, 0)
    rw [show ρ 0 = 1 from Real.smoothTransition.one_of_one_le (by norm_num), h1]

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Isotopic curves bound discs alike on each side. -/
theorem IsSideCollar.boundsDiscIn_isotopy (hC : IsSideCollar C U) {h : F → F}
    (hh : IsCompactlyIsotopicToId (𝓡 2) h) (S : Set F) :
    (BoundsSmoothDiscIn U ((fun p => C (p, 0)) '' S) →
      BoundsSmoothDiscIn U ((fun p => C (p, 0)) '' (h '' S))) ∧
    (BoundsSmoothDiscIn (closure U)ᶜ ((fun p => C (p, 0)) '' S) →
      BoundsSmoothDiscIn (closure U)ᶜ ((fun p => C (p, 0)) '' (h '' S))) := by
  obtain ⟨D, hDU, hD⟩ := hC.exists_diffeomorph_isotopy hh
  have hrim : D '' ((fun p => C (p, 0)) '' S) = (fun p => C (p, 0)) '' (h '' S) := by
    simp only [image_image, hD]
  have hcl : D '' (closure U)ᶜ = (closure U)ᶜ := by
    rw [image_compl_eq (f := (D : X → X)) D.toEquiv.bijective,
      show D '' closure U = closure (D '' U) from D.toHomeomorph.image_closure U, hDU]
  constructor <;> intro hd
  · have := hd.image_of_isLocalDiffeomorph D.isLocalDiffeomorph D.injective
    rwa [hrim, hDU] at this
  · have := hd.image_of_isLocalDiffeomorph D.isLocalDiffeomorph D.injective
    rwa [hrim, hcl] at this

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- Systems of curves carried by one isotopy bound disjoint discs alike on each side. -/
theorem IsSideCollar.boundDisjointDiscsIn_isotopy (hC : IsSideCollar C U) {h : F → F}
    (hh : IsCompactlyIsotopicToId (𝓡 2) h) {n : ℕ} (S : Fin n → Set F) :
    (BoundDisjointDiscsIn U (fun i => (fun p => C (p, 0)) '' S i) →
      BoundDisjointDiscsIn U fun i => (fun p => C (p, 0)) '' (h '' S i)) ∧
    (BoundDisjointDiscsIn (closure U)ᶜ (fun i => (fun p => C (p, 0)) '' S i) →
      BoundDisjointDiscsIn (closure U)ᶜ fun i => (fun p => C (p, 0)) '' (h '' S i)) := by
  obtain ⟨D, hDU, hD⟩ := hC.exists_diffeomorph_isotopy hh
  have hrim : ∀ i, D '' ((fun p => C (p, 0)) '' S i) = (fun p => C (p, 0)) '' (h '' S i) :=
    fun i => by simp only [image_image, hD]
  have hcl : D '' (closure U)ᶜ = (closure U)ᶜ := by
    rw [image_compl_eq (f := (D : X → X)) D.toEquiv.bijective,
      show D '' closure U = closure (D '' U) from D.toHomeomorph.image_closure U, hDU]
  constructor <;> rintro ⟨W, hW, hS⟩ <;>
    refine ⟨fun i => D '' W i, fun i j hij => (disjoint_image_iff D.injective).2 (hW hij),
      fun i => ⟨(hrim i).symm.trans_subset (image_mono (hS i).1), ?_⟩⟩
  · have := (hS i).2.image_of_isLocalDiffeomorph D.isLocalDiffeomorph D.injective
    rwa [hrim, image_inter (f := (D : X → X)) D.toEquiv.injective, hDU] at this
  · have := (hS i).2.image_of_isLocalDiffeomorph D.isLocalDiffeomorph D.injective
    rwa [hrim, image_inter (f := (D : X → X)) D.toEquiv.injective, hcl] at this

end Canon
