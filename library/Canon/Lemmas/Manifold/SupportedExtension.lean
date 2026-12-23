/-
Compactly supported families of diffeomorphisms extend along open embeddings of manifolds.
-/
import Canon.Lemmas.Manifold.CornerInverse
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Extension of supported families along an open embedding

Let `ψ : M → N` be a smooth open embedding with bijective differentials, `N` Hausdorff, and let
`g` be a smooth family of bijections of `M`, with bijective differentials, all equal to the
identity off one compact set `C`.  Transporting `g` to the range of `ψ` and completing it by the
identity gives a smooth family of diffeomorphisms of `N` which is the identity off `ψ '' C`.
Models with corners are allowed on both sides.

Route: smoothness of the inverses is `Manifold.contMDiff_homeomorph_symm_of_bijective_mfderiv`.

## Main results

* `Manifold.contMDiffOn_invFun_of_isOpenEmbedding`: the inverse of `ψ` is smooth on its range.
* `Manifold.exists_diffeomorph_family_extend`: the extended family.
-/

open Set Function Filter TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- A smooth open embedding with bijective differentials has a smooth inverse on its range. -/
theorem contMDiffOn_invFun_of_isOpenEmbedding [Nonempty M] {ψ : M → N}
    (ho : Topology.IsOpenEmbedding ψ) (hs : ContMDiff I J ∞ ψ)
    (hd : ∀ p, Bijective (mfderiv I J ψ p)) :
    ContMDiffOn J I ∞ (invFun ψ) (range ψ) := by
  let U : Opens N := ⟨range ψ, ho.isOpen_range⟩
  let e : M ≃ₜ U := ho.isEmbedding.toHomeomorph
  have hval : (Subtype.val : U → N) ∘ e = ψ := rfl
  have he : ContMDiff I J ∞ e := fun x =>
    (ContMDiffAt.subtypeVal_comp_iff U e x).1 (by rw [hval]; exact hs x)
  have hed : ∀ x, Bijective (mfderiv I J e x) := fun x => by
    have h := hd x
    rw [← hval, mfderiv_comp x ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (he.mdifferentiableAt (by simp)), mfderiv_opens_subtype_val] at h
    exact h
  have hinv := contMDiff_homeomorph_symm_of_bijective_mfderiv e he hed
  intro y hy
  refine ContMDiffAt.contMDiffWithinAt ?_
  refine (contMDiffAt_subtype_iff (x := (⟨y, hy⟩ : U))).1 ?_
  refine (hinv _).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  obtain ⟨p, rfl⟩ := e.surjective z
  rw [e.symm_apply_apply]
  exact leftInverse_invFun ho.injective p

/-- The map equal to `ψ ∘ g ∘ ψ⁻¹` on the range of `ψ` and to the identity elsewhere. -/
private def extendId (ψ : M → N) (g : M → M) : N → N := extend ψ (ψ ∘ g) id

omit [CompleteSpace E] [CompleteSpace E'] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] in
private theorem extendId_apply {ψ : M → N} (hψ : Injective ψ) (g : M → M) (p : M) :
    extendId ψ g (ψ p) = ψ (g p) :=
  hψ.extend_apply _ _ p

omit [CompleteSpace E] [CompleteSpace E'] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] in
private theorem extendId_of_notMem {ψ : M → N} (hψ : Injective ψ) {g : M → M} {C : Set M}
    (hg : ∀ p, p ∉ C → g p = p) {x : N} (hx : x ∉ ψ '' C) : extendId ψ g x = x := by
  by_cases h : x ∈ range ψ
  · obtain ⟨p, rfl⟩ := h
    rw [extendId_apply hψ, hg p fun hp => hx (mem_image_of_mem ψ hp)]
  · exact extend_apply' _ _ _ h

omit [CompleteSpace E] [CompleteSpace E'] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] in
private theorem bijective_extendId {ψ : M → N} (hψ : Injective ψ) {g : M → M}
    (hg : Bijective g) : Bijective (extendId ψ g) := by
  let e := Equiv.ofBijective g hg
  have key : ∀ (a b : M → M), LeftInverse a b →
      LeftInverse (extendId ψ a) (extendId ψ b) := fun a b hab x => by
    by_cases h : x ∈ range ψ
    · obtain ⟨p, rfl⟩ := h
      rw [extendId_apply hψ, extendId_apply hψ, hab p]
    · have : ∀ c : M → M, extendId ψ c x = x := fun c => extend_apply' _ _ _ h
      rw [this, this]
  exact bijective_iff_has_inverse.2 ⟨extendId ψ e.symm, key _ _ e.symm_apply_apply,
    key _ _ e.apply_symm_apply⟩

variable [T2Space N]

omit [CompleteSpace E] [CompleteSpace E'] [ChartedSpace H M] [IsManifold I ∞ M]
  [ChartedSpace H' N] [IsManifold J ∞ N] in
/-- A continuous map which fixes every point off a compact set is closed. -/
private theorem isClosedMap_of_eq_id_off {f : N → N} (hf : Continuous f) {K : Set N}
    (hK : IsCompact K) (h : ∀ x ∉ K, f x = x) : IsClosedMap f := by
  intro A hA
  have hfix : ∀ x ∈ closure Kᶜ, f x = x := fun x hx =>
    Set.EqOn.closure (f := f) (g := id) (fun y hy => h y hy) hf continuous_id hx
  have e : f '' A = f '' (A ∩ K) ∪ (A ∩ closure Kᶜ) := by
    refine Subset.antisymm ?_ (union_subset (image_mono inter_subset_left) ?_)
    · rintro _ ⟨x, hx, rfl⟩
      by_cases hK' : x ∈ K
      · exact .inl ⟨x, ⟨hx, hK'⟩, rfl⟩
      · rw [hfix x (subset_closure hK')]
        exact .inr ⟨hx, subset_closure hK'⟩
    · exact fun x hx => ⟨x, hx.1, hfix x hx.2⟩
  rw [e]
  exact ((hK.inter_left hA).image hf).isClosed.union (hA.inter isClosed_closure)

/-- **Extension of a compactly supported family.** A smooth family of bijections with bijective
differentials of a manifold openly embedded by a smooth map with bijective differentials, all
fixing the points off one compact set, extends by the identity to a smooth family of
diffeomorphisms of the ambient manifold, which fixes the points off the image of that set. -/
theorem exists_diffeomorph_family_extend [Nonempty M] {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {ψ : M → N} (ho : Topology.IsOpenEmbedding ψ) (hs : ContMDiff I J ∞ ψ)
    (hd : ∀ p, Bijective (mfderiv I J ψ p)) {g : P → M → M}
    (hg : ContMDiff (𝓘(ℝ, P).prod I) I ∞ fun q : P × M => g q.1 q.2)
    (hgb : ∀ s, Bijective (g s)) (hgd : ∀ s p, Bijective (mfderiv I I (g s) p)) {C : Set M}
    (hC : IsCompact C) (hgC : ∀ s p, p ∉ C → g s p = p) :
    ∃ Φ : P → N ≃ₘ^∞⟮J, J⟯ N,
      ContMDiff (𝓘(ℝ, P).prod J) J ∞ (fun q : P × N => Φ q.1 q.2) ∧
      (∀ s p, Φ s (ψ p) = ψ (g s p)) ∧ (∀ s, g s = id → ∀ x, Φ s x = x) ∧
      ∀ s x, x ∉ ψ '' C → Φ s x = x := by
  have hK : IsCompact (ψ '' C) := hC.image ho.continuous
  have hin : ∀ s p, extendId ψ (g s) (ψ p) = ψ (g s p) := fun s => extendId_apply ho.injective _
  have hout : ∀ s x, x ∉ ψ '' C → extendId ψ (g s) x = x := fun s _ hx =>
    extendId_of_notMem ho.injective (hgC s) hx
  have hrange : ∀ {x}, x ∉ range ψ → x ∈ (ψ '' C)ᶜ := fun {x} h hx =>
    h (image_subset_range _ _ hx)
  have hsm : ContMDiff (𝓘(ℝ, P).prod J) J ∞ fun q : P × N => extendId ψ (g q.1) q.2 := by
    rintro ⟨s, x⟩
    by_cases h : x ∈ range ψ
    · have hi : ContMDiffAt (𝓘(ℝ, P).prod J) (𝓘(ℝ, P).prod I) ∞
          (fun q : P × N => (q.1, invFun ψ q.2)) (s, x) :=
        contMDiffAt_fst.prodMk
          (((contMDiffOn_invFun_of_isOpenEmbedding ho hs hd).contMDiffAt
            (ho.isOpen_range.mem_nhds h)).comp (f := fun q : P × N => q.2) (s, x) contMDiffAt_snd)
      refine ((hs _).comp _ ((hg _).comp _ hi)).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually_mem
        (ho.isOpen_range.mem_nhds h)] with q hq
      obtain ⟨p, hp⟩ := hq
      show extendId ψ (g q.1) q.2 = ψ (g q.1 (invFun ψ q.2))
      rw [← hp, hin, leftInverse_invFun ho.injective p]
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually_mem
        (hK.isClosed.isOpen_compl.mem_nhds (hrange h))] with q hq
      exact hout _ _ hq
  have hsm' : ∀ s, ContMDiff J J ∞ (extendId ψ (g s)) := fun s =>
    hsm.comp (contMDiff_const.prodMk contMDiff_id)
  have hder : ∀ s x, Bijective (mfderiv J J (extendId ψ (g s)) x) := fun s x => by
    by_cases h : x ∈ range ψ
    · obtain ⟨p, rfl⟩ := h
      have e₁ := mfderiv_comp p ((hsm' s).mdifferentiableAt (by simp))
        (hs.mdifferentiableAt (by simp))
      have e₂ := mfderiv_comp p (f := g s) (hs.mdifferentiableAt (by simp))
        ((hg.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp))
      rw [show extendId ψ (g s) ∘ ψ = ψ ∘ g s from funext (hin s)] at e₁
      refine (Bijective.of_comp_iff _ (hd p)).1 ?_
      refine cast ?_ ((hd (g s p)).comp (hgd s p))
      exact congrArg Bijective (funext fun v => (DFunLike.congr_fun (e₂.symm.trans e₁) v :))
    · have he : extendId ψ (g s) =ᶠ[𝓝 x] id := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (hrange h)] with y hy
        exact hout s y hy
      rw [he.mfderiv_eq, mfderiv_id]
      exact bijective_id
  choose Φ hΦ using fun s => exists_diffeomorph_eq_of_isClosedMap (hsm' s)
    (bijective_extendId ho.injective (hgb s))
    (isClosedMap_of_eq_id_off (hsm' s).continuous hK (hout s)) (hder s)
  refine ⟨Φ, ?_, fun s p => ?_, fun s hid x => ?_, fun s x hx => ?_⟩
  · simpa only [hΦ] using hsm
  · rw [hΦ]; exact hin s p
  · rw [hΦ, hid]
    exact extendId_of_notMem ho.injective (C := ∅) (fun _ _ => rfl) (by simp)
  · rw [hΦ]; exact hout s x hx

end Manifold
