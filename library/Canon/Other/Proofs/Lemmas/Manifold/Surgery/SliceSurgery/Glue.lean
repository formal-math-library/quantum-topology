import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Exchange

/-!
# Maps out of a surgered manifold

A map on the complement of the cores and maps on parts of the new tubes which agree under the
exchange of the circle factors make one map of the surgered manifold. The inverse of an injective
positive local diffeomorphism of an open set is one too.

## Main results

* `Canon.IsSurgeryExchange.exists_map`
* `Canon.IsSurgeryExchange.isLocalDiffeomorphAt_map`
* `Canon.isLocalDiffeomorphAt_invFunOn_of_injOn`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {n : ℕ}
  {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N}
  {τ : Fin n → ℝ × ℂ → M} {σ : Fin n → ℝ × ℂ → N} {ψ : M → N}

/-- The inverse of an injective positive local diffeomorphism of an open set is a positive local
diffeomorphism at the images. -/
theorem isLocalDiffeomorphAt_invFunOn_of_injOn [Nonempty M] {f : M → N} {O : Set M}
    (hO : IsOpen O) (hf : ∀ x ∈ O, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x) (hinj : InjOn f O)
    {x : M} (hx : x ∈ O) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (invFunOn f O) (f x) ∧
      (PreservesOrientationAt o o' f x →
        PreservesOrientationAt o' o (invFunOn f O) (f x)) := by
  have he : invFunOn f O ∘ f =ᶠ[𝓝 x] id := by
    filter_upwards [hO.mem_nhds hx] with z hz using hinj.leftInvOn_invFunOn hz
  have hd : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (invFunOn f O) (f x) :=
    (hf x hx).of_comp_right
      (((Diffeomorph.refl (𝓡 3) M ∞).isLocalDiffeomorph x).congr_of_eventuallyEq he)
  exact ⟨hd, fun ho => ho.of_comp_right ((preservesOrientationAt_id x).congr he)
    (hd.mdifferentiableAt (by simp)) ((hf x hx).mdifferentiableAt (by simp))⟩

namespace IsSurgeryExchange

/-- Compatible maps of the complement of the cores and of parts of the new tubes make one map. -/
theorem exists_map [Nonempty M] (h : IsSurgeryExchange o o' τ σ ψ) {Z : Type*} (a : M → Z)
    (c : Fin n → ℝ × ℂ → Z) {P : ℝ → Prop}
    (hc : ∀ i t z, c i (t + 1, z) = c i (t, z))
    (hac : ∀ i t u, ∀ r : ℝ, 0 < r → P t →
      a (τ i (u, r * unitPoint t)) = c i (t, r * unitPoint u)) :
    ∃ F : N → Z, (∀ x ∉ tubeCores τ, F (ψ x) = a x) ∧ ∀ i p, P p.1 → F (σ i p) = c i p := by
  classical
  let F : N → Z := fun q =>
    if hq : ∃ w : Fin n × ℝ, σ w.1 (w.2, 0) = q then c hq.choose.1 (hq.choose.2, 0)
    else a (invFunOn ψ (tubeCores τ)ᶜ q)
  have hF : ∀ x ∉ tubeCores τ, F (ψ x) = a x := fun x hx => by
    have hn : ¬∃ w : Fin n × ℝ, σ w.1 (w.2, 0) = ψ x := fun ⟨w, hw⟩ =>
      h.notMem_tubeCores hx (mem_iUnion.2 ⟨w.1, w.2, hw⟩)
    simp only [F, dif_neg hn, h.injOn.leftInvOn_invFunOn hx]
  refine ⟨F, hF, fun i p hp => ?_⟩
  obtain ⟨t, z⟩ := p
  rcases eq_or_ne z 0 with rfl | hz
  · have hq : ∃ w : Fin n × ℝ, σ w.1 (w.2, 0) = σ i (t, 0) := ⟨(i, t), rfl⟩
    simp only [F, dif_pos hq]
    obtain ⟨hi, -, k, hk⟩ := h.target_tubes.eq_imp _ _ _ _ hq.choose_spec
    set s := hq.choose.2
    rw [hi, show t = s + k from hk]
    exact ((show Periodic (fun r => c i (r, 0)) 1 from fun r => hc i r 0).int_mul k s).symm.trans
      (by simp)
  · obtain ⟨r, u, hr, rfl⟩ := exists_eq_mul_unitPoint hz
    rw [h.exchange i t u r hr]
    refine (hF _ fun hm => ?_).trans (hac i t u r hr hp)
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _)
      (h.source_tubes.mem_tubeCores_iff.1 hm)

/-- Such a map is a local diffeomorphism where its two parts are. -/
theorem isLocalDiffeomorphAt_map [T2Space M] (h : IsSurgeryExchange o o' τ σ ψ) {Z : Type*}
    [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
    {F : N → Z} {a : M → Z} {c : Fin n → ℝ × ℂ → Z} {P : ℝ → Prop} (hP : IsOpen {t | P t})
    (hF : ∀ x ∉ tubeCores τ, F (ψ x) = a x) (hFσ : ∀ i p, P p.1 → F (σ i p) = c i p) :
    (∀ x ∉ tubeCores τ, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ a x →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F (ψ x)) ∧
    ∀ i p, P p.1 → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (c i) p →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F (σ i p) := by
  refine ⟨fun x hx ha => (h.isLocalDiffeomorphAt x hx).of_comp_right (ha.congr_of_eventuallyEq ?_),
    fun i p hp hc => (h.target_tubes.isLocalDiffeomorph i p).of_comp_right
      (hc.congr_of_eventuallyEq ?_)⟩
  · filter_upwards [h.source_tubes.isOpen_compl_tubeCores.mem_nhds hx] with z hz using hF z hz
  · filter_upwards [(hP.preimage continuous_fst).mem_nhds hp] with z hz using hFσ i z hz

/-- A point of the surgered manifold is the image of one off the cores or on a new core. -/
theorem exists_preimage_or_core [Nonempty M] (h : IsSurgeryExchange o o' τ σ ψ) (q : N) :
    (∃ x ∉ tubeCores τ, ψ x = q) ∨ ∃ i t, σ i (t, 0) = q := by
  by_cases hq : q ∈ tubeCores σ
  · obtain ⟨i, t, ht⟩ := mem_iUnion.1 hq
    exact .inr ⟨i, t, ht⟩
  · exact .inl ⟨_, h.invFunOn_spec hq⟩

/-- A local diffeomorphism at a point of a new core which preserves orientation on a ray of the
tube towards it preserves orientation there. -/
theorem preservesOrientationAt_core (h : IsSurgeryExchange o o' τ σ ψ) {Z : Type*}
    [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
    {oZ : ManifoldOrientation (𝓡 3) Z} {F : N → Z} {i : Fin n} {t : ℝ}
    (hd : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F (σ i (t, 0)))
    (hray : ∀ r : ℝ, 0 < r → PreservesOrientationAt o' oZ F (σ i (t, r * unitPoint 0))) :
    PreservesOrientationAt o' oZ F (σ i (t, 0)) := by
  refine PreservesOrientationAt.of_frequently (hd.contMDiffAt.of_le (by simp))
    (bijective_differential hd (by simp)) ?_
  have hlim : Tendsto (fun r : ℝ => σ i (t, r * unitPoint 0)) (𝓝[>] 0) (𝓝 (σ i (t, 0))) := by
    have : Tendsto (fun r : ℝ => σ i (t, r * unitPoint 0)) (𝓝 0)
        (𝓝 (σ i (t, ((0 : ℝ) : ℂ) * unitPoint 0))) :=
      ((h.target_tubes.isLocalDiffeomorph i).contMDiff.continuous.comp (by fun_prop)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  refine hlim.frequently (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr using hray r hr

end IsSurgeryExchange

end Canon
