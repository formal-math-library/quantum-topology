import Canon.Other.Proofs.Lemmas.Manifold.BallEmbedding
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Disc
import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Supported.Diffeomorph

/-!
# Uniqueness of connected sums

Two oriented discs in a connected manifold correspond on their closed unit balls under an
orientation-preserving diffeomorphism: the germs at the centres are matched by an isotopy and each
disc is squeezed into itself. A connected sum depends only on the summands up to such
diffeomorphisms and on the closed unit balls of the discs.

## Main results

* `Canon.IsOrientedDisc.exists_diffeomorph_eqOn`: the disc theorem;
* `Canon.IsOrientedConnectedSumBy.exists_diffeomorph`: sums along the same discs are diffeomorphic;
* `Canon.IsOrientedConnectedSum.exists_diffeomorph`: sums of diffeomorphic summands are
  diffeomorphic.
-/

noncomputable section

open Set Metric Topology Module Function Filter
open scoped Manifold ContDiff

namespace Canon

variable {n : ℕ} {M M₁ M₂ N N₁ N₂ : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₁] [IsManifold (𝓡 n) ∞ M₁]
  [TopologicalSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₂] [IsManifold (𝓡 n) ∞ M₂]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N₁] [IsManifold (𝓡 n) ∞ N₁]
  [TopologicalSpace N₂] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N₂] [IsManifold (𝓡 n) ∞ N₂]
  {o : ManifoldOrientation (𝓡 n) M} {o₁ : ManifoldOrientation (𝓡 n) M₁}
  {o₂ : ManifoldOrientation (𝓡 n) M₂} {p : ManifoldOrientation (𝓡 n) N}
  {p₁ : ManifoldOrientation (𝓡 n) N₁} {p₂ : ManifoldOrientation (𝓡 n) N₂}

/-- An oriented disc is squeezed to a concentric smaller one by an orientation-preserving
diffeomorphism of a connected manifold. -/
theorem IsOrientedDisc.exists_squeeze [T2Space M] [ConnectedSpace M] [Nontrivial
    (EuclideanSpace ℝ (Fin n))] {i : EuclideanSpace ℝ (Fin n) → M} (hi : IsOrientedDisc o i)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ q : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ M, IsOrientationPreserving o o q ∧
      ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, q (i v) = i (ε • v) := by
  obtain ⟨ρ, hρin, hρout⟩ := exists_radialContraction (n := n) (a := 1) (b := 2) zero_le_one
    one_lt_two hε hε1
  obtain ⟨Φ, -, hΦ, -, hΦout⟩ := exists_diffeomorph_extend (P := ℝ) hi.isOpenEmbedding
    hi.isLocalDiffeomorph.contMDiff (fun v => by
      exact (bijective_differential (hi.isLocalDiffeomorph v) (n := ∞) (by simp) :))
    (g := fun _ => ρ) (ρ.contMDiff.comp contMDiff_snd) (fun _ => ρ.bijective)
    (fun _ v => by
      exact (bijective_differential (ρ.isLocalDiffeomorph v) (n := ∞) (by simp) :))
    (isCompact_closedBall 0 2) fun _ v hv => hρout v hv
  refine ⟨Φ 0, fun x => ?_, fun v hv => (hΦ 0 v).trans (congrArg i (hρin v hv))⟩
  obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin n), w ∉ closedBall 0 2 := by
    by_contra! h
    exact NormedSpace.unbounded_univ ℝ _ (isBounded_closedBall.subset fun v _ => h v)
  have hout : i w ∉ i '' closedBall 0 2 := fun ⟨v, hv, e⟩ =>
    hw (hi.isOpenEmbedding.injective e ▸ hv)
  refine ((preservesOrientationAt_id (i w)).congr ?_).of_isPreconnected isPreconnected_univ
    (fun y _ => (Φ 0).contMDiff.contMDiffAt.of_le (by simp))
    (fun y _ => bijective_differential ((Φ 0).isLocalDiffeomorph y) (by simp)) (mem_univ _)
    (mem_univ x)
  exact eventually_of_mem (((isCompact_closedBall _ _).image
    hi.isOpenEmbedding.continuous).isClosed.isOpen_compl.mem_nhds hout) fun y hy => hΦout 0 y hy

/-- **The disc theorem.** Two oriented discs in a connected manifold correspond on their closed
unit balls under an orientation-preserving diffeomorphism. -/
theorem IsOrientedDisc.exists_diffeomorph_eqOn [T2Space M] [ConnectedSpace M] (hn : 2 ≤ n)
    {i j : EuclideanSpace ℝ (Fin n) → M} (hi : IsOrientedDisc o i) (hj : IsOrientedDisc o j) :
    ∃ g : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ M, IsOrientationPreserving o o g ∧
      EqOn (g ∘ i) j (closedBall 0 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨g, hg, hgij⟩ := exists_isCompactlyIsotopicToId_germs (ι := Unit) hn
    (j := fun _ => i) (j' := fun _ => j) (fun _ => hi.isLocalDiffeomorph 0)
    (fun _ => hj.isLocalDiffeomorph 0) (fun _ => hi.preservesOrientationAt 0)
    (fun _ => hj.preservesOrientationAt 0) (injective_of_subsingleton _)
    (injective_of_subsingleton _)
  have hgo : IsOrientationPreserving o o g := hg.isOrientationPreserving
  obtain ⟨Φ, -, -, -, rfl, -⟩ := hg
  obtain ⟨δ, hδ, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (hgij ())
  obtain ⟨q, hq, hqi⟩ := hi.exists_squeeze (lt_min hδ one_pos) (min_le_right δ 1)
  obtain ⟨r, hr, hrj⟩ := hj.exists_squeeze (lt_min hδ one_pos) (min_le_right δ 1)
  refine ⟨(q.trans (Φ 1)).trans r.symm, ?_, fun v hv => ?_⟩
  · exact hr.symm_diffeomorph.comp
      (hgo.comp hq ((Φ 1).contMDiff.mdifferentiable (by simp))
        (q.contMDiff.mdifferentiable (by simp)))
      (r.symm.contMDiff.mdifferentiable (by simp))
      (((Φ 1).contMDiff.comp q.contMDiff).mdifferentiable (by simp))
  · have hmem : min δ 1 • v ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) δ := by
      rw [mem_closedBall_zero_iff] at hv ⊢
      rw [norm_smul, Real.norm_of_nonneg (lt_min hδ one_pos).le]
      exact (mul_le_of_le_one_right (lt_min hδ one_pos).le hv).trans (min_le_left _ _)
    show r.symm (Φ 1 (q (i v))) = j v
    have h1 : Φ 1 (i (min δ 1 • v)) = r (j v) := (hsub hmem).trans (hrj v hv).symm
    rw [hqi v hv, h1, r.symm_apply_apply]

namespace IsOrientedConnectedSumBy

variable {i₁ : EuclideanSpace ℝ (Fin n) → M₁} {i₂ : EuclideanSpace ℝ (Fin n) → M₂}
  {ψ₁ : puncturedAt (𝓡 n) (i₁ 0) → M} {ψ₂ : puncturedAt (𝓡 n) (i₂ 0) → M}

/-- A sum is a sum of summands that are carried to the given ones by orientation-preserving
diffeomorphisms, along any discs agreeing with the images of the given ones on the closed unit
balls. -/
theorem exists_comp_diffeomorph (h : IsOrientedConnectedSumBy o₁ o₂ o i₁ i₂ ψ₁ ψ₂)
    {g₁ : M₁ ≃ₘ⟮𝓡 n, 𝓡 n⟯ N₁} (hg₁ : IsOrientationPreserving o₁ p₁ g₁)
    {g₂ : M₂ ≃ₘ⟮𝓡 n, 𝓡 n⟯ N₂} (hg₂ : IsOrientationPreserving o₂ p₂ g₂)
    {j₁ : EuclideanSpace ℝ (Fin n) → N₁} (hj₁ : IsOrientedDisc p₁ j₁)
    (e₁ : EqOn (g₁ ∘ i₁) j₁ (closedBall 0 1))
    {j₂ : EuclideanSpace ℝ (Fin n) → N₂} (hj₂ : IsOrientedDisc (-p₂) j₂)
    (e₂ : EqOn (g₂ ∘ i₂) j₂ (closedBall 0 1)) :
    ∃ φ₁ φ₂, IsOrientedConnectedSumBy p₁ p₂ o j₁ j₂ φ₁ φ₂ := by
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ closedBall 0 1 := mem_closedBall_self zero_le_one
  have hc₁ : g₁ (i₁ 0) = j₁ 0 := e₁ h0
  have hc₂ : g₂ (i₂ 0) = j₂ 0 := e₂ h0
  let r₁ : puncturedAt (𝓡 n) (j₁ 0) → puncturedAt (𝓡 n) (i₁ 0) := fun a =>
    ⟨g₁.symm a, fun e => a.2 ((g₁.apply_symm_apply a).symm.trans
      ((congrArg g₁ (mem_singleton_iff.1 e)).trans hc₁))⟩
  let r₂ : puncturedAt (𝓡 n) (j₂ 0) → puncturedAt (𝓡 n) (i₂ 0) := fun a =>
    ⟨g₂.symm a, fun e => a.2 ((g₂.apply_symm_apply a).symm.trans
      ((congrArg g₂ (mem_singleton_iff.1 e)).trans hc₂))⟩
  have hr₁ : ContMDiff (𝓡 n) (𝓡 n) ∞ r₁ := (ContMDiff.subtypeVal_comp_iff _ _).1
    (g₁.symm.contMDiff.comp contMDiff_subtype_val)
  have hr₂ : ContMDiff (𝓡 n) (𝓡 n) ∞ r₂ := (ContMDiff.subtypeVal_comp_iff _ _).1
    (g₂.symm.contMDiff.comp contMDiff_subtype_val)
  have hor₁ : IsOrientationPreserving (p₁.restrict _) (o₁.restrict _) r₁ := fun a =>
    PreservesOrientationAt.of_comp_left (g := Subtype.val) (o'' := o₁)
      (o₁.isOrientationPreserving_restrict _ (r₁ a))
      (hg₁.symm_diffeomorph.comp (p₁.isOrientationPreserving_restrict _)
        (g₁.symm.contMDiff.mdifferentiable (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp)) a)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _)
      (hr₁.mdifferentiable (by simp) a)
  have hor₂ : IsOrientationPreserving (p₂.restrict _) (o₂.restrict _) r₂ := fun a =>
    PreservesOrientationAt.of_comp_left (g := Subtype.val) (o'' := o₂)
      (o₂.isOrientationPreserving_restrict _ (r₂ a))
      (hg₂.symm_diffeomorph.comp (p₂.isOrientationPreserving_restrict _)
        (g₂.symm.contMDiff.mdifferentiable (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp)) a)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _)
      (hr₂.mdifferentiable (by simp) a)
  have hs₁ := h.isLocalDiffeomorph₁.contMDiff
  have hs₂ := h.isLocalDiffeomorph₂.contMDiff
  have hri₁ : Injective r₁ := fun a b e =>
    Subtype.ext (g₁.symm.injective (congrArg Subtype.val e))
  have hri₂ : Injective r₂ := fun a b e =>
    Subtype.ext (g₂.symm.injective (congrArg Subtype.val e))
  refine ⟨ψ₁ ∘ r₁, ψ₂ ∘ r₂, of_contMDiff hj₁ hj₂ (hs₁.comp hr₁) (hs₂.comp hr₂)
    (h.injective₁.comp hri₁) (h.injective₂.comp hri₂)
    (h.orientation₁.comp hor₁ (hs₁.mdifferentiable (by simp)) (hr₁.mdifferentiable (by simp)))
    (h.orientation₂.comp hor₂ (hs₂.mdifferentiable (by simp)) (hr₂.mdifferentiable (by simp)))
    ?_ fun a b => ?_⟩
  · have hR₁ : Surjective r₁ := fun a => ⟨⟨g₁ a, fun e => a.2 (g₁.injective
      ((mem_singleton_iff.1 e).trans hc₁.symm))⟩, Subtype.ext (g₁.symm_apply_apply _)⟩
    have hR₂ : Surjective r₂ := fun a => ⟨⟨g₂ a, fun e => a.2 (g₂.injective
      ((mem_singleton_iff.1 e).trans hc₂.symm))⟩, Subtype.ext (g₂.symm_apply_apply _)⟩
    rw [hR₁.range_comp, hR₂.range_comp, h.cover]
  · rw [comp_apply, comp_apply, h.eq_iff]
    refine exists_congr fun u => and_congr_right fun hu => exists_congr fun t =>
      and_congr_right fun ht => ?_
    have hm : ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 → s • u ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      fun hs hs' => by rwa [mem_closedBall_zero_iff, norm_smul_of_mem_sphere hu hs]
    refine and_congr ?_ ?_
    · rw [← show g₁ (i₁ (t • u)) = j₁ (t • u) from e₁ (hm ht.1.le ht.2.le)]
      exact ⟨fun e => (g₁.apply_symm_apply _).symm.trans (congrArg g₁ e),
        fun e => (congrArg g₁.symm e).trans (g₁.symm_apply_apply _)⟩
    · rw [← show g₂ (i₂ ((1 - t) • u)) = j₂ ((1 - t) • u) from
        e₂ (hm (by linarith [ht.2]) (by linarith [ht.1]))]
      exact ⟨fun e => (g₂.apply_symm_apply _).symm.trans (congrArg g₂ e),
        fun e => (congrArg g₂.symm e).trans (g₂.symm_apply_apply _)⟩

variable {φ₁ : puncturedAt (𝓡 n) (i₁ 0) → N} {φ₂ : puncturedAt (𝓡 n) (i₂ 0) → N}

/-- Two sums along the same discs are orientation-preservingly diffeomorphic, compatibly with the
summands. -/
theorem exists_diffeomorph (h : IsOrientedConnectedSumBy o₁ o₂ o i₁ i₂ ψ₁ ψ₂)
    (h' : IsOrientedConnectedSumBy o₁ o₂ p i₁ i₂ φ₁ φ₂) :
    ∃ f : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N, IsOrientationPreserving o p f ∧ f ∘ ψ₁ = φ₁ ∧ f ∘ ψ₂ = φ₂ := by
  have hex : ∀ x, ∃ y, (∀ a, ψ₁ a = x → φ₁ a = y) ∧ ∀ b, ψ₂ b = x → φ₂ b = y := fun x => by
    rcases h.exists_eq x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨φ₁ a, fun a' e => by rw [h.injective₁ e],
        fun b e => ((h'.eq_iff a b).2 ((h.eq_iff a b).1 e.symm)).symm⟩
    · exact ⟨φ₂ b, fun a e => (h'.eq_iff a b).2 ((h.eq_iff a b).1 e),
        fun b' e => by rw [h.injective₂ e]⟩
  choose f hf₁ hf₂ using hex
  have hc₁ : f ∘ ψ₁ = φ₁ := funext fun a => (hf₁ _ a rfl).symm
  have hc₂ : f ∘ ψ₂ = φ₂ := funext fun b => (hf₂ _ b rfl).symm
  have hloc : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ f := fun x => by
    rcases h.exists_eq x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact (h.isLocalDiffeomorph₁ a).of_comp_right (hc₁ ▸ h'.isLocalDiffeomorph₁ a)
    · exact (h.isLocalDiffeomorph₂ b).of_comp_right (hc₂ ▸ h'.isLocalDiffeomorph₂ b)
  have hbij : Bijective f := by
    refine ⟨fun x y e => ?_, fun y => ?_⟩
    · rcases h.exists_eq x with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;>
        rcases h.exists_eq y with ⟨a', rfl⟩ | ⟨b', rfl⟩
      · rw [show a = a' from h'.injective₁ (by simpa [← hc₁] using e)]
      · exact (h.eq_iff a b').2 ((h'.eq_iff a b').1 (by simpa [← hc₁, ← hc₂] using e))
      · exact ((h.eq_iff a' b).2 ((h'.eq_iff a' b).1
          (by simpa [← hc₁, ← hc₂] using e.symm))).symm
      · rw [show b = b' from h'.injective₂ (by simpa [← hc₂] using e)]
    · rcases h'.exists_eq y with ⟨a, rfl⟩ | ⟨b, rfl⟩
      exacts [⟨ψ₁ a, congrFun hc₁ a⟩, ⟨ψ₂ b, congrFun hc₂ b⟩]
  refine ⟨hloc.diffeomorphOfBijective hbij, fun x => ?_, hc₁, hc₂⟩
  have hd : ∀ y, MDifferentiableAt (𝓡 n) (𝓡 n) f y := fun y =>
    (hloc y).mdifferentiableAt (by simp)
  rcases h.exists_eq x with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact PreservesOrientationAt.of_comp_right (g := f) (h.orientation₁ a)
      (hc₁ ▸ h'.orientation₁ a) (hd _)
      ((h.isLocalDiffeomorph₁ a).mdifferentiableAt (by simp))
  · exact PreservesOrientationAt.of_comp_right (g := f) (h.orientation₂ b)
      (hc₂ ▸ h'.orientation₂ b) (hd _)
      ((h.isLocalDiffeomorph₂ b).mdifferentiableAt (by simp))

end IsOrientedConnectedSumBy

/-- Connected sums of orientation-preservingly diffeomorphic summands are orientation-preservingly
diffeomorphic. -/
theorem IsOrientedConnectedSum.exists_diffeomorph [T2Space N₁] [T2Space N₂] (hn : 2 ≤ n)
    (h : IsOrientedConnectedSum o₁ o₂ o) (h' : IsOrientedConnectedSum p₁ p₂ p)
    {f₁ : M₁ ≃ₘ⟮𝓡 n, 𝓡 n⟯ N₁} (hf₁ : IsOrientationPreserving o₁ p₁ f₁)
    {f₂ : M₂ ≃ₘ⟮𝓡 n, 𝓡 n⟯ N₂} (hf₂ : IsOrientationPreserving o₂ p₂ f₂) :
    ∃ f : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N, IsOrientationPreserving o p f := by
  obtain ⟨-, -, i₁, i₂, ψ₁, ψ₂, h⟩ := h
  obtain ⟨_, _, j₁, j₂, φ₁, φ₂, h'⟩ := h'
  have hd₁ : IsOrientedDisc p₁ (f₁ ∘ i₁) :=
    .of_isOrientationPreserving (f₁.toHomeomorph.isOpenEmbedding.comp h.disc₁.isOpenEmbedding)
      (fun v => (h.disc₁.isLocalDiffeomorph v).comp (K := 𝓡 n) (P := N₁)
        (f₁.isLocalDiffeomorph _))
      (hf₁.comp (fun v => h.disc₁.preservesOrientationAt v) (f₁.contMDiff.mdifferentiable (by simp))
        (h.disc₁.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp)))
  have hd₂ : IsOrientedDisc (-p₂) (f₂ ∘ i₂) :=
    .of_isOrientationPreserving (f₂.toHomeomorph.isOpenEmbedding.comp h.disc₂.isOpenEmbedding)
      (fun v => (h.disc₂.isLocalDiffeomorph v).comp (K := 𝓡 n) (P := N₂)
        (f₂.isLocalDiffeomorph _))
      ((isOrientationPreserving_neg_neg_iff.2 hf₂).comp
        (fun v => h.disc₂.preservesOrientationAt v) (f₂.contMDiff.mdifferentiable (by simp))
        (h.disc₂.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp)))
  obtain ⟨g₁, hg₁, e₁⟩ := hd₁.exists_diffeomorph_eqOn hn h'.disc₁
  obtain ⟨g₂, hg₂, e₂⟩ := hd₂.exists_diffeomorph_eqOn hn h'.disc₂
  obtain ⟨χ₁, χ₂, hχ⟩ := h.exists_comp_diffeomorph (g₁ := f₁.trans g₁)
    (hg₁.comp hf₁ (g₁.contMDiff.mdifferentiable (by simp)) (f₁.contMDiff.mdifferentiable (by simp)))
    (g₂ := f₂.trans g₂) ((isOrientationPreserving_neg_neg_iff.1 hg₂).comp hf₂
      (g₂.contMDiff.mdifferentiable (by simp)) (f₂.contMDiff.mdifferentiable (by simp)))
    h'.disc₁ e₁ h'.disc₂ e₂
  obtain ⟨f, hf, -, -⟩ := hχ.exists_diffeomorph h'
  exact ⟨f, hf⟩

end Canon
