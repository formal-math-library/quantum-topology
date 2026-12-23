/-
The surface of the model in its sutured manifold.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.FieldIndependence.Blend
import Canon.Lemmas.Sutured.DiagramModel.ProductFrame
import Canon.Lemmas.Sutured.DiagramModel.Proofs.ModelRegion
import Canon.Lemmas.Sutured.TwoHandles.Basic

/-!
# The surface of the model

## Main results

* `Sutured.DiagramModel.IsRegion.exists_isOn`
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.DiagramModel.IsRegion

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {a : ι → Circle × ℝ → S} {ε : ι → ℝ} {ρ : S → ℝ} {j : S × ℝ → N}
  {k : ι → ℂ × ℝ → N} {s R H : N → ℝ} {V : N → EuclideanSpace ℝ (Fin 3)}

/-- **The surface of the model.**  A balanced diagram of the sutured manifold of the model with the
middle level as its surface is on the surface `F` with the given circles. -/
theorem exists_isOn (D : IsRegion a ε ρ j k s R H V) [IsManifold 𝓘(ℝ, ℂ) ∞ S]
    -- the orientations of the open surface and of the open model
    {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S} {oN : Manifold.Orientation (𝓡 3) N}
    (hj : ∀ x ∉ slits a ε, (oS.prod Manifold.lineOrientation).PreservesAt oN j x)
    -- the compact surface
    {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
    [IsManifold (𝓡∂ 2) ∞ F] {oF : Manifold.Orientation (𝓡∂ 2) F} {θ : F → S}
    (hθ : IsClosedEmbedding θ) (hθi : ∀ x ∈ (𝓡∂ 2).interior F,
      IsLocalDiffeomorphAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ θ x ∧ oF.PreservesAt oS θ x)
    (hθr : range θ = {y | ρ y ≤ 1}) (hθb : ∀ x, ρ (θ x) = 1 ↔ x ∈ (𝓡∂ 2).boundary F)
    -- the sutured manifold
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
    {γ : SuturedManifold o} {e : M → N} (he : γ.IsSideCopy oN H (fun m => 2 * s m) e)
    -- the balanced diagram
    {B : BalancedDiagram γ} (hB : closure (range B.inclusion) = {q | s (e q) = 0})
    (hw : ∀ q, s (e q) = 0 →
      0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (s ∘ e) q (B.field q)))
    {m n : ℕ} {α : Fin m → Circle → F} {β : Fin n → Circle → F}
    (hα : (range fun i => B.inclusion '' range (B.lower i)) =
      range fun i => {q | ∃ z, e q = j (θ (α i z), 0)})
    (hβ : (range fun i => B.inclusion '' range (B.upper i)) =
      range fun i => {q | ∃ z, e q = j (θ (β i z), 0)}) :
    ∃ e' : F → M, B.IsOn oF α β e' := by
  have hslit : ∀ y, (y, (0 : ℝ)) ∉ slits a ε := fun y ⟨i, z, _, h⟩ => by
    rw [mul_zero] at h
    exact absurd h (by norm_num)
  have hsj : ∀ y, s (j (y, 0)) = 0 := fun y => D.level_old _ (hslit y)
  have hHj : ∀ y, H (j (y, 0)) = 1 - ρ y := fun y => by
    rw [D.height_eq, D.radius_old _ (hslit y), hsj]
    ring
  have hmem : ∀ x : F, ∃ q, e q = j (θ x, 0) := fun x => by
    have h1 : j (θ x, 0) ∈ range e := by
      rw [he.range_eq, mem_ofPred_eq, hHj, sub_nonneg]
      exact hθr.le (mem_range_self x)
    exact h1
  choose e' he' using hmem
  have : CompactSpace F := ⟨hθ.isInducing.isCompact_iff.2 (by
    rw [image_univ, hθr]
    exact D.shell.isCompact)⟩
  have hj0 : ∀ y, IsLocalDiffeomorphAt lineModel (𝓡 3) ∞ j (y, 0) := fun y =>
    D.space.isLocalDiffeomorphAt _ (hslit y)
  have hjc : Continuous fun x : F => j (θ x, 0) := continuous_iff_continuousAt.2 fun x =>
    (hj0 (θ x)).contMDiffAt.continuousAt.comp (f := fun x : F => (θ x, (0 : ℝ)))
      (hθ.continuous.prodMk continuous_const).continuousAt
  have hec : Continuous e' := he.isEmbedding.continuous_iff.2 (by
    rw [show e ∘ e' = fun x : F => j (θ x, 0) from funext he']
    exact hjc)
  have hei : Injective e' := fun x y hxy => hθ.injective (congrArg Prod.fst
    (D.space.injOn (hslit (θ x)) (hslit (θ y)) (by rw [← he', ← he', hxy])))
  have hbd : ∀ x, e' x ∈ (𝓡∂ 3).boundary M ↔ x ∈ (𝓡∂ 2).boundary F := fun x => by
    rw [← hθb, ← he.isEmbedding.injective.mem_set_image, he.image_boundary, mem_ofPred_eq, he', hHj,
      sub_eq_zero, eq_comm]
  have hint : ∀ x ∈ (𝓡∂ 2).interior F, e' x ∈ (𝓡∂ 3).interior M := fun x hx => by
    rw [← ModelWithCorners.compl_boundary, mem_compl_iff] at hx ⊢
    exact (hbd x).not.2 hx
  have hcirc : ∀ {l : ℕ} (c : Fin l → Circle → F),
      (range fun i => e' '' range (c i)) = range fun i => {q | ∃ z, e q = j (θ (c i z), 0)} :=
    fun c => congrArg range (funext fun i => by
      ext q
      constructor
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
        exact ⟨z, he' _⟩
      · rintro ⟨z, hz⟩
        exact ⟨_, ⟨z, rfl⟩, he.isEmbedding.injective ((he' _).trans hz.symm)⟩)
  -- near an interior point of the surface the manifold is a product
  have hloc : ∀ x ∈ (𝓡∂ 2).interior F, ∃ f : F × ℝ → M,
      ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ f (x, 0) ∧
        (oF.prod Manifold.lineOrientation).PreservesAt o f (x, 0) ∧ (∀ᶠ y in 𝓝 x, f (y, 0) = e' y) ∧
          ∀ᶠ p in 𝓝 (x, (0 : ℝ)), s (e (f p)) = p.2 := fun x hx => by
    have hq := hint x hx
    obtain ⟨A, hA, -⟩ := id (he.preservesAt (e' x) hq)
    have hel : IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡 3) ∞ e (e' x) :=
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hq
        (.of_forall fun y => he.contMDiff y) (by
          convert A.bijective using 1
          exact funext fun w => (hA w).symm)
    obtain ⟨hθx, hθo⟩ := hθi x hx
    have hid : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (id : ℝ → ℝ) 0 :=
      (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph 0
    have hθ2 := hθx.prodMap hid
    have hg : IsLocalDiffeomorphAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (j ∘ Prod.map θ id) (x, 0) :=
      IsLocalDiffeomorphAt.comp (𝓡 3) N hθ2 (hj0 (θ x))
    have hgo : (oF.prod Manifold.lineOrientation).PreservesAt oN (j ∘ Prod.map θ id) (x, 0) :=
      Manifold.Orientation.PreservesAt.comp (f := Prod.map θ id) (x := (x, 0))
        (hj (θ x, 0) (hslit (θ x))) (hθo.prodMap (p := (x, 0))
          (Manifold.Orientation.preservesAt_id Manifold.lineOrientation 0)
          (hθx.mdifferentiableAt (by simp)) (hid.mdifferentiableAt (by simp)))
        ((hj0 (θ x)).mdifferentiableAt (by simp)) (hθ2.mdifferentiableAt (by simp))
    have hex : (j ∘ Prod.map θ id) (x, 0) = e (e' x) := (he' x).symm
    have hℓ : ContMDiffAt (𝓡 3) (𝓡∂ 3) ∞ hel.localInverse ((j ∘ Prod.map θ id) (x, 0)) := by
      rw [hex]
      exact hel.localInverse_contMDiffAt
    refine ⟨hel.localInverse ∘ (j ∘ Prod.map θ id), hℓ.comp (x, 0) hg.contMDiffAt, ?_, ?_, ?_⟩
    · refine Manifold.Orientation.PreservesAt.comp ?_ hgo (hℓ.mdifferentiableAt (by simp))
        (hg.mdifferentiableAt (by simp))
      rw [hex]
      exact (he.preservesAt _ hq).of_comp_right
        ((Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq
          hel.localInverse_eventuallyEq_left.symm)
        (hel.localInverse_mdifferentiableAt (by simp)) (hel.mdifferentiableAt (by simp))
    · filter_upwards [hec.continuousAt.eventually hel.localInverse_eventuallyEq_left] with y hy
      exact (congrArg hel.localInverse (he' y).symm).trans hy
    · have h1 := hel.localInverse_eventuallyEq_right
      rw [← hex] at h1
      filter_upwards [hg.contMDiffAt.continuousAt.eventually h1,
        hθ2.contMDiffAt.continuousAt.eventually
          (D.space.isClosed.isOpen_compl.mem_nhds (hslit (θ x)))] with p hp hp'
      exact (congrArg s hp).trans (D.level_old _ hp')
  refine ⟨e', ⟨(hec.isClosedEmbedding hei).isEmbedding, ?_, hbd, fun x hx => ?_, fun x hx => ?_,
    (hcirc α).trans hα.symm, (hcirc β).trans hβ.symm⟩⟩
  · rw [hB]
    refine Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨x, rfl⟩
      rw [mem_ofPred_eq, he', hsj]
    · rcases D.space.cover (e q) with ⟨⟨y, t⟩, hy, hye⟩ | ⟨i, p, -, hp⟩
      · obtain rfl : t = 0 := by
          rw [← show s (j (y, t)) = t from D.level_old _ hy, hye]
          exact hq
        have h1 : (0 : ℝ) ≤ H (e q) := he.range_eq.le (mem_range_self q)
        rw [← hye, hHj, sub_nonneg] at h1
        obtain ⟨x, rfl⟩ := hθr.ge h1
        exact ⟨x, he.isEmbedding.injective ((he' x).trans hye)⟩
      · have h1 : s (e q) = 0 := hq
        rw [← hp, D.level_handle] at h1
        have h2 := D.tubes.mul_self i
        rw [(mul_eq_zero.1 h1).resolve_right (Real.exp_pos _).ne', zero_mul] at h2
        exact absurd h2 zero_ne_one
  · obtain ⟨f, hf, -, hfe, -⟩ := hloc x hx
    exact (hf.comp x (contMDiffAt_id.prodMk contMDiffAt_const)).congr_of_eventuallyEq
      (hfe.mono fun y hy => hy.symm)
  · obtain ⟨f, hf, hfo, hfe, hfs⟩ := hloc x hx
    have : Nonempty (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
      ⟨Fin.cast finrank_euclideanSpace_fin.symm 0⟩
    let ox : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := oF.toFun x
    obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
        (TangentSpace (𝓡∂ 2) x), b.orientation = oF.toFun x :=
      ⟨_, ox.someBasis_orientation (Fintype.card_fin _)⟩
    refine ⟨b, hb, ?_⟩
    have hfm := hf.mdifferentiableAt (by simp)
    have hfr : ∀ {q : M} {w : Fin 3 → EuclideanSpace ℝ (Fin 3)}, q = e' x → IsPositiveFrame o q w →
        IsPositiveFrame o (e' x) w := fun hq hw => hq ▸ hw
    have hd : ∀ u : EuclideanSpace ℝ (Fin 2),
        (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) f (x, 0) : _ → EuclideanSpace ℝ (Fin 3)) (u, 0) =
          mfderiv (𝓡∂ 2) (𝓡∂ 3) e' x u := fun u => by
      refine (mfderiv_prod_eq_add_apply hfm).trans ?_
      refine (congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 3) => a + b) ?_ (map_zero _)).trans
        (add_zero _)
      exact congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) => A u)
        (EventuallyEq.mfderiv_eq hfe)
    have hframe := hfr hfe.self_of_nhds (isPositiveFrame_of_preservesAt hfo hb
      (v := ![(mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) f (x, 0) : _ → EuclideanSpace ℝ (Fin 3)) (0, 1),
        mfderiv (𝓡∂ 2) (𝓡∂ 3) e' x (b (Fin.cast finrank_euclideanSpace_fin.symm 0)),
        mfderiv (𝓡∂ 2) (𝓡∂ 3) e' x (b (Fin.cast finrank_euclideanSpace_fin.symm 1))])
      rfl (hd _) (hd _))
    have hse : MDifferentiable (𝓡∂ 3) 𝓘(ℝ, ℝ) (s ∘ e) :=
      (D.contMDiff_level.comp he.contMDiff).mdifferentiable (by simp)
    have hem : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 3) e' x :=
      (hfm.comp x (mdifferentiableAt_id.prodMk mdifferentiableAt_const)).congr_of_eventuallyEq
        (hfe.mono fun y hy => hy.symm)
    have hk : ∀ u : EuclideanSpace ℝ (Fin 2), (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (s ∘ e) (e' x) : _ → ℝ)
        (mfderiv (𝓡∂ 2) (𝓡∂ 3) e' x u) = 0 := fun u => by
      refine (mfderiv_comp_apply (g := s ∘ e) (f := e') x (hse _) hem u).symm.trans ?_
      rw [show (s ∘ e) ∘ e' = fun _ => (0 : ℝ) from funext fun y =>
        (congrArg s (he' y)).trans (hsj _), mfderiv_const]
      rfl
    refine hframe.replace_first (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (s ∘ e) (e' x)) ?_ ?_ ?_
      (hw _ ((congrArg s (he' x)).trans (hsj _)))
    · exact hk _
    · exact hk _
    · have h1 := mfderiv_comp_apply (g := s ∘ e) (f := f) (x, 0) (hse _) hfm (0, 1)
      rw [EventuallyEq.mfderiv_eq (show (s ∘ e) ∘ f =ᶠ[𝓝 (x, 0)] Prod.snd from hfs), mfderiv_snd]
        at h1
      exact (zero_lt_one (α := ℝ)).trans_eq (Eq.trans h1 (congrArg (fun q =>
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (s ∘ e) q : EuclideanSpace ℝ (Fin 3) → ℝ)
          ((mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) f (x, 0) : _ → EuclideanSpace ℝ (Fin 3)) (0, 1)))
        hfe.self_of_nhds))

end Sutured.DiagramModel.IsRegion

end
