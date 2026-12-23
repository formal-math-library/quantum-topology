import Canon.Other.Proofs.Lemmas.Manifold.BasePointPath
import Canon.Other.Proofs.Lemmas.Manifold.LocalDegree
import Canon.Other.Proofs.Lemmas.Manifold.PointPush.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Smoothable
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion
import Canon.Other.Proofs.Lemmas.Topology.PathClassCast
import Canon.Other.Proofs.Lemmas.Topology.PieceGenerators
import Canon.Other.Proofs.Manifold.Topological

/-!
# A positive homeomorphism keeps the boundary word of a punctured surface

Let the group of a punctured surface be free with a word `R` giving a small positive loop about
the puncture. A homeomorphism that fixes the puncture and preserves orientation there induces an
automorphism of the free group that fixes `R`, for a suitable path moving the base point. Any
homeomorphism is made to fix the puncture by an isotopy.

## Main results

* `Canon.CassonHeegaard.exists_isotopy_apply_eq`
* `Canon.CassonHeegaard.exists_relatorAutomorphism`
-/

noncomputable section

open Set Filter Topology Metric Module
open scoped Manifold ContDiff unitInterval
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath)

namespace Canon.CassonHeegaard

variable {S : Type*} [TopologicalSpace S]

/-- An isotopy of a closed connected surface carries any point to any other. -/
theorem exists_isotopy_apply_eq [ConnectedSpace S] (hS : IsClosedTopologicalManifold 2 S)
    (a b : S) :
    ∃ (H : C(I × S, S)) (f : S ≃ₜ S), (∀ t, Function.Injective fun z => H (t, z)) ∧
      (∀ z, H (0, z) = z) ∧ (∀ z, H (1, z) = f z) ∧ f a = b := by
  have := hS.compactSpace
  have := hS.t2Space
  obtain ⟨cs, _⟩ := exists_chartedSpace_isManifold_of_surface hS.interior_eq_univ
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨Φ, hΦ, h0, -, q, hq, -⟩ := PointPush.isCarried (E := EuclideanSpace ℝ (Fin 2))
    (PathConnectedSpace.somePath a b)
  refine ⟨⟨fun z => Φ z.1 z.2, hΦ.continuous.comp (continuous_subtype_val.prodMap continuous_id)⟩,
    (Φ 1).toHomeomorph, fun t => (Φ t).injective, fun z => h0 z, fun z => rfl, ?_⟩
  have := hq 1
  rw [q.target] at this
  exact this.symm

/-- The circle of radius one, from its point on the first axis. -/
def boundaryLoop : Path (⟨!₂[1, 0], by simp [EuclideanSpace.norm_eq]⟩ :
    sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ⟨!₂[1, 0], by simp [EuclideanSpace.norm_eq]⟩ where
  toFun t := ⟨!₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)], by
    simp [EuclideanSpace.norm_eq]⟩
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- A homeomorphism that fixes the puncture and preserves orientation there keeps the word of the
small loop about it. -/
theorem exists_relatorAutomorphism {ι : Type*} {y : S} {e : EuclideanSpace ℝ (Fin 2) → S}
    (he : IsOpenEmbedding e) (he0 : e 0 = y) {x' x'' : ↥({y}ᶜ : Set S)}
    (θ : FreeGroup ι ≃* FundamentalGroup ↥({y}ᶜ : Set S) x') {R : FreeGroup ι} (w : Path x' x'')
    (ℓ : Path x'' x'')
    (hℓ : ∀ t : I, (ℓ t : S) = e !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)])
    (hR : θ R = fromPath (.mk ((w.trans ℓ).trans w.symm))) (f : S ≃ₜ S) (hf : f y = y)
    (hor : IsOrientationPreservingAt
      (fun v => (he.toOpenPartialHomeomorph e).symm (f (e v))) 0) :
    ∃ (α : FreeGroup ι ≃* FreeGroup ι) (p : Path (f x') (x' : S)), α R = R ∧
      ∀ z, FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({y}ᶜ : Set S), S))
          x' (θ (α z)) =
        fundamentalGroupMulEquivOfPath p (FundamentalGroup.map (f : C(S, S)) x'
          (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥({y}ᶜ : Set S), S))
            x' (θ z))) := by
  let P := {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}
  let j : C(P, ↥({y}ᶜ : Set S)) :=
    ⟨fun v => ⟨e v, fun h => v.2 (he.injective ((mem_singleton_iff.1 h).trans he0.symm))⟩,
      (he.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hfy : ∀ z : ↥({y}ᶜ : Set S), f z ∈ ({y}ᶜ : Set S) := fun z h =>
    z.2 (f.injective ((mem_singleton_iff.1 h).trans hf.symm))
  let f' : ↥({y}ᶜ : Set S) ≃ₜ ↥({y}ᶜ : Set S) :=
    (f.image {y}ᶜ).trans (Homeomorph.setCongr (by rw [f.image_compl, image_singleton, hf]))
  let A : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ↥({y}ᶜ : Set S)) :=
    (f' : C(↥({y}ᶜ : Set S), ↥({y}ᶜ : Set S))).comp (j.comp (sphereToPunctured 2))
  -- near the puncture the image of the circle is homotopic to the circle
  set Ψ := fun v => (he.toOpenPartialHomeomorph e).symm (f (e v)) with hΨ
  have hinv : ∀ v, (he.toOpenPartialHomeomorph e).symm (e v) = v := fun v =>
    (he.toOpenPartialHomeomorph e).left_inv (mem_univ v)
  have hrange : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), f (e v) ∈ range e := by
    refine (f.continuous.comp he.continuous).continuousAt.preimage_mem_nhds
      (he.isOpen_range.mem_nhds ?_)
    simp [he0, hf]
    exact ⟨0, he0⟩
  obtain ⟨ε, hε, hεr⟩ := Metric.eventually_nhds_iff.1 hrange
  obtain ⟨r, ⟨F, hF, hFh⟩, hr, hrε⟩ := (hor.and (Ioo_mem_nhdsGT hε)).exists
  have hΨ0 : Ψ 0 = 0 := by
    show (he.toOpenPartialHomeomorph e).symm (f (e 0)) = 0
    rw [he0, hf, ← he0, hinv]
  let sc : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, P) :=
    ⟨fun u => ⟨r • (u : EuclideanSpace ℝ (Fin 2)),
      smul_ne_zero hr.ne' (ne_of_mem_sphere u.2 one_ne_zero)⟩, by fun_prop⟩
  have hFA : (f' : C(↥({y}ᶜ : Set S), ↥({y}ᶜ : Set S))).comp (j.comp sc) = j.comp F := by
    refine ContinuousMap.ext fun u => Subtype.ext ?_
    show f (e (r • (u : EuclideanSpace ℝ (Fin 2)))) = e (F u)
    obtain ⟨v, hv⟩ := hεr (y := r • (u : EuclideanSpace ℝ (Fin 2))) (by
      rw [dist_zero_right, norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one,
        Real.norm_of_nonneg hr.le]
      exact hrε)
    rw [hF u, zero_add, hΨ0, sub_zero]
    show _ = e ((he.toOpenPartialHomeomorph e).symm _)
    rw [← hv, hinv]
  have hsc : (sphereToPunctured 2).Homotopic sc := by
    refine homotopic_of_family (fun t u => (1 - t + t * r) • (u : EuclideanSpace ℝ (Fin 2)))
      (by fun_prop) (fun t u => smul_ne_zero ?_ (ne_of_mem_sphere u.2 one_ne_zero))
      (fun u => by simp [sphereToPunctured]) fun u => by simp [sc]
    nlinarith [t.2.1, t.2.2, hr, mul_nonneg t.2.1 hr.le]
  have hAB : A.Homotopic (j.comp (sphereToPunctured 2)) := by
    refine ((ContinuousMap.Homotopic.refl (f' : C(↥({y}ᶜ : Set S), ↥({y}ᶜ : Set S)))).comp
      ((ContinuousMap.Homotopic.refl j).comp hsc)).trans ?_
    rw [hFA]
    exact (ContinuousMap.Homotopic.refl j).comp hFh
  obtain ⟨K⟩ := hAB
  have hjℓ : ∀ t, j (sphereToPunctured 2 (boundaryLoop t)) = ℓ t := fun t => Subtype.ext (hℓ t).symm
  let u₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨!₂[1, 0], by simp [EuclideanSpace.norm_eq]⟩
  have hx'' : j (sphereToPunctured 2 u₀) = x'' := by simpa [u₀] using hjℓ 0
  have hAu : A u₀ = f' x'' := congrArg f' hx''
  let τ : Path (f' x'') x'' := (K.evalAt u₀).cast hAu.symm hx''.symm
  have hτ : ((ℓ.map f'.continuous).trans τ).Homotopic (τ.trans ℓ) := by
    have h := (Path.Homotopic.map_trans_evalAt K boundaryLoop).pathCast hAu.symm hx''.symm
    convert h using 1
    · refine Path.ext (funext fun t => ?_)
      simp only [Path.cast_coe, Path.trans_apply, τ]
      split_ifs
      · exact (congrArg f' (hjℓ _)).symm
      · rfl
    · refine Path.ext (funext fun t => ?_)
      simp only [Path.cast_coe, Path.trans_apply, τ]
      split_ifs
      · rfl
      · exact (hjℓ _).symm
  let p' : Path (f' x') x' := ((w.map f'.continuous).trans τ).trans w.symm
  let Θ := MulEquiv.ofBijective _ (fundamentalGroup_map_bijective_of_homeomorph f' x')
  let ρ := Θ.trans (fundamentalGroupMulEquivOfPath p')
  refine ⟨(θ.trans ρ).trans θ.symm, p'.map continuous_subtype_val, ?_, fun z => ?_⟩
  · refine θ.injective ?_
    simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply, hR]
    show (Path.Homotopic.Quotient.mk p').symm.trans
      ((Path.Homotopic.Quotient.mk (((w.trans ℓ).trans w.symm).map f'.continuous)).trans
        (.mk p')) = _
    have hτ' := Path.Homotopic.Quotient.eq.2 hτ
    simp only [p', Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm] at hτ' ⊢
    simp only [quotient_trans_symm, quotient_symm_symm, Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk _).symm
      (Path.Homotopic.Quotient.mk (w.map _)), Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans,
      ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk _).symm
      (Path.Homotopic.Quotient.mk (w.map _)), Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans,
      ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (ℓ.map _)), hτ',
      Path.Homotopic.Quotient.trans_assoc,
      ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk τ).symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  · simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply, ρ]
    rw [map_equivOfPath]
    refine congrArg _ ?_
    induction θ z using Path.Homotopic.Quotient.ind with | mk γ => rfl

end Canon.CassonHeegaard

end
