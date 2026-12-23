/-
Solutions whose zeros tend to the surface of a holomorphic disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldLimit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageStillSet
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PagesOnDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StoppedBounds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceClocks
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ZerosOfLimit

/-!
# The pages of the start lines

Some solutions for the moving field of a rigid surface are known: their zeros tend to the surface.
We show that over the pages of the plug their limit is the holomorphic disc of the surface.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.isClosed_zeros`
* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.mem_points_of_mem_zeros`: the zeros over the
  pages.
* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.eventually_notMem_smallSet`: no zeros off
  the surface.
* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.eq_narrowDisc`: the pages.
-/

open Complex Filter FloerAnalysis HeegaardFloer Manifold Metric MonopoleFloer Set
open SymmetricProductSpace Topology
open SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Zeros

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {K κ ℓ η : ℝ} {C : ℕ → ℝ}

/-- The points of the surface in the pages are those of the disc. -/
theorem AlignedField.IsGuided.mem_points_of_mem_surface {q : ℂ → SymmetricProductSpace S g}
    {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
    {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} (h : N.IsGuided K κ ℓ η q G ξ V) (hμ : 0 < μ)
    (hB : H.radius 0 < B) (hε : 0 < ε) {ζ : ℂ} (hζ : ζ.re ∈ Ioo ε (1 - ε)) {p : S}
    (hp : p ≠ c.symm 0) (hpA : (F.pageMap (ζ, p)).2 ∉ A) (hx : F.pageMap (ζ, p) ∈ N.surface q ξ) :
    p ∈ points (narrowDisc ε μ q ζ) := by
  have hs {p' : S} (hp' : p' ≠ c.symm 0) {ζ' : ℂ} (hζ' : ζ'.re ∈ Icc ε (1 - ε)) :
      (p', 2 - ζ'.re) ∈ F.page.source :=
    PlugField.mem_page_source_of_mem_Ioo hp' ⟨by linarith [hζ'.2], by linarith [hζ'.1]⟩
  have hpF := hs hp (Ioo_subset_Icc_self hζ)
  obtain (⟨ζ', hζ', p', hp', hpc', h1⟩ | ⟨i, t, ht, h1⟩) | ⟨i, r, hr, h1⟩ := hx
  · have h2 := F.page.injOn (hs hpc' hζ') hpF (congrArg Prod.snd h1)
    obtain ⟨rfl, h3⟩ := Prod.mk.inj h2
    have h4 : ζ'.im - F.height p' = ζ.im - F.height p' := congrArg Prod.fst h1
    rwa [show ζ = ζ' from Complex.ext (by linarith) (by linarith)]
  · have h6 := (h.curve_mem i hμ (F.pageMap (ζ, p)).1 ht).2
    obtain rfl | h7 := eq_or_lt_of_le ht.1
    · have hδ : 0 < δ := by linarith [h6.1.1]
      have h7 := h6.2.trans_le (mul_exp_max_le hδ.le hμ _)
      have h8 : (0 : ℝ) ∈ Ioo (-δ) (μ / 16) := ⟨by linarith, by linarith⟩
      have h9 := F.page.injOn (N.page_mem i _ 0 h7 h8) hpF
        ((N.line_eq_page i _ 0 h7 h8).symm.trans h1)
      have h10 := congrArg Prod.snd h9
      simp only at h10
      obtain h9 | h9 := zeroSign_eq i <;> rw [h9] at h10 <;> linarith [hζ.1, hζ.2]
    · exact absurd (h1 ▸ N.line_mem i _ h6 h7) hpA
  · exact absurd (h1 ▸ N.handle_subset i ((N.handle i).map_source ((N.isScaled i).source_eq ▸
      closedBall_subset_ball hB (axis_mem_closedBall hr)))) hpA

variable {v : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {x : SymmetricProductSpace S g}
  {k m n : ℕ} {δ₁ η₁ : ℝ} {σ₀ : Option ℂ} [MeasurableSpace M] [BorelSpace M]

/-- The zeros that belong to a surface form a closed set. -/
theorem AlignedField.RigidSurface.isClosed_zeros {q : ℂ → SymmetricProductSpace S g}
    (R : N.RigidSurface K κ ℓ C η q v G₁ G₂ x k m n δ₁ η₁ σ₀) : IsClosed R.zeros := by
  have h1 : {p : ℝ × M | N.field p.2 = 0 ∨ k ≠ 0 ∧ ∃ t, F.short (t, 0) = p.2} =
      {p | N.field p.2 = 0} ∪ {p | k ≠ 0} ∩ {p | F.winding p.2 = 0} := by
    ext p
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, F.winding_eq_zero_iff, eq_comm (a := p.2)]
  have h2 := AlignedField.isClosed_surface R.isMovingCurve
  have h3 : IsClosed (N.surfaceWith q R.curve σ₀) := by
    cases σ₀
    exacts [h2, h2.union PlugField.isClosed_plane]
  rw [zeros, h1]
  exact h3.union <|
    (isClosed_eq (N.contMDiff.continuous.comp continuous_snd) continuous_const).union <|
      isClosed_const.inter (isClosed_eq (F.contMDiff_winding.continuous.comp continuous_snd)
        continuous_const)

/-- Over the pages the zeros that belong to a surface are points of its disc. -/
theorem AlignedField.RigidSurface.mem_points_of_mem_zeros {q : ℂ → SymmetricProductSpace S g}
    (R : N.RigidSurface K κ ℓ C η q v G₁ G₂ x k m n δ₁ η₁ σ₀) (hA : IsClosed A) (hμ : 0 < μ)
    (hB : H.radius 0 < B) (hε : 0 < ε) {ζ : ℂ} (hζ : ζ.re ∈ Ioo ε (1 - ε)) {p : S}
    (hp : p ≠ c.symm 0) (hpA : (F.pageMap (ζ, p)).2 ∉ A) (h : F.pageMap (ζ, p) ∈ R.zeros) :
    p ∈ points (narrowDisc ε μ q ζ) := by
  have h0 := F.winding_page (p, 2 - ζ.re) (PlugField.mem_page_source_of_mem_Ioo hp
    ⟨by linarith [hζ.2], by linarith [hζ.1]⟩)
  obtain h1 | h1 | ⟨-, t, h1⟩ := h
  · refine R.isGuided.mem_points_of_mem_surface hμ hB hε hζ hp hpA ?_
    obtain _ | σ := σ₀
    · exact h1
    -- the page outside the plug has other times
    refine h1.resolve_right fun h2 => ?_
    have h3 := R.im_mem σ rfl
    have h4 : σ.im = 2 - ζ.re := eq_of_exp_eq (by linarith [h3.1, h3.2])
      (abs_lt.2 ⟨by linarith [h3.1, h3.2, hζ.1], by linarith [h3.2, hζ.2]⟩)
      ((PlugField.mem_plane_iff.1 h2).symm.trans h0)
    linarith [h3.1, hζ.1]
  · obtain ⟨h2, h3⟩ := N.field_eq_of_notMem hA hB hpA
    rw [← h2, h1, zero_dotProduct] at h3
    exact absurd h3 zero_ne_one
  · exact absurd (h0.symm.trans ((F.winding_eq_zero_iff _).2 ⟨t, h1.symm⟩)) (exp_ne_zero _)

end Zeros

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {K κ ℓ η : ℝ} {C : ℕ → ℝ}
  {v : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {x : SymmetricProductSpace S g}
  {k m n : ℕ} {δ₁ η₁ : ℝ} {σ₀ : Option ℂ} [MeasurableSpace M] [BorelSpace M]

section Lines

variable [T2Space M] [CompactSpace M] {q : ℂ → SymmetricProductSpace S g}
  (R : N.RigidSurface K κ ℓ C η q v G₁ G₂ x k m n δ₁ η₁ σ₀) (hA : IsClosed A)
  (hB : H.radius 0 < B) (hμ : 0 < μ) {E : ℝ} {r : ℕ → ℝ} {z : ℕ → ℝ → MonopoleFloer.Field M}
  (hz : ∀ σ : ℝ → M → ℍ[ℝ], HasBoundedDerivs N.frame σ → (∀ p ∈ R.zeros, σ p.1 p.2 = 0) →
    HasZeroLimit N.isFrame v E r (fun i => R.perturbation (r i)) σ z)
  {Q : PathSequence o} {A' : Set M} (hAA : A ⊆ A') {D : ℝ} (h : IsFieldSequence F A' ε D Q)
  {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
  (hQ : ∀ i, Q.strength i = r (ψ i) ∧ Q.path i = scaledPath (r (ψ i)) (z (ψ i)))
include hA hB hμ hz hAA h hψ hQ

/-- **The start lines** have no zeros near points off the surface. -/
theorem AlignedField.RigidSurface.eventually_notMem_smallSet {p : ℝ × M} (hp : p ∉ R.zeros)
    (hpA : p.2 ∉ A') : ∀ᶠ q in atTop ×ˢ 𝓝 p, q.2 ∉ Q.smallSet q.1 := by
  refine h.eventually_notMem_smallSet hψ hQ (fun i t x hx => ?_) R.isClosed_zeros hz hp hpA
  have hx' : x ∉ A := fun h => hx (hAA h)
  have h3 := R.isMovingField.stoppedField_mem (convex_singleton (F.field x)) isClosed_singleton
    (x := x) (fun s => ((R.isGuided.eventually_field_eq_of_notMem hμ hx').self_of_nhds s).trans
      (N.field_eq_of_notMem hA hB hx').1) (sq_nonneg (Real.log (r i))) t
  exact congrArg (r i • ·) h3

/-- Over the pages the start lines have no zeros in a compact set of points off the disc. -/
theorem AlignedField.RigidSurface.eventually_forall_notMem_smallSet [IsManifold 𝓘(ℂ) ω S]
    (hε : 0 < ε) {W : Set (ℂ × S)} (hW : IsCompact W) (hWq : ∀ p ∈ W, p.1.re ∈ Ioo ε (1 - ε) ∧
      p.2 ≠ c.symm 0 ∧ p.2 ∉ points (narrowDisc ε μ q p.1)) :
    ∀ᶠ i in atTop, ∀ p ∈ W, F.pageMap p ∉ Q.smallSet i := by
  have h1 : ∀ᶠ p : ℕ × ℂ × S in atTop ×ˢ 𝓝ˢ W, F.pageMap p.2 ∉ Q.smallSet p.1 := by
    refine hW.mem_prod_nhdsSet_of_forall fun p hp => ?_
    obtain ⟨h2, h3, h4⟩ := hWq p hp
    have hpF : (p.2, 2 - p.1.re) ∈ F.page.source :=
      PlugField.mem_page_source_of_mem_Ioo h3 ⟨by linarith [h2.2], by linarith [h2.1]⟩
    have ht : 2 - p.1.re ∈ Ioo (1 + ε) (2 - ε) := ⟨by linarith [h2.2], by linarith [h2.1]⟩
    have hpA : (F.pageMap p).2 ∉ A' := (h.isProductAt _ hpF ht).1
    have h5 : Tendsto F.pageMap (𝓝 p) (𝓝 (F.pageMap p)) :=
      (h.isBoxAt_pageMap (q := p) hpF ht).map_nhds.le
    exact (tendsto_fst.prodMk (h5.comp tendsto_snd)).eventually
      (R.eventually_notMem_smallSet hA hB hμ hz hAA h hψ hQ (fun h0 => h4
        (R.mem_points_of_mem_zeros hA hμ hB hε h2 h3 (fun h => hpA (hAA h)) h0)) hpA)
  exact h1.curry.mono fun i hi p hp => hi.self_of_nhdsSet p hp

/-- Over the pages the limits of the start lines have no points off the disc. -/
theorem AlignedField.RigidSurface.eq_zero_of_notMem_points [IsManifold 𝓘(ℂ) ω S] (hε : 0 < ε)
    {N' : ℂ → S → ℕ∞} {B' E' : ℂ → ℂ → ℕ∞} (hL : HasFieldLimit Q F ε N' B' E') {ζ : ℂ}
    (hζ : ζ.re ∈ Ioo ε (1 - ε)) {p : S} (hpz : p ≠ c.symm 0)
    (hp : p ∉ points (narrowDisc ε μ q ζ)) : N' ζ p = 0 := by
  have hpF : (p, 2 - ζ.re) ∈ F.page.source :=
    PlugField.mem_page_source_of_mem_Ioo hpz ⟨by linarith [hζ.2], by linarith [hζ.1]⟩
  have ht : 2 - ζ.re ∈ Ioo (1 + ε) (2 - ε) := ⟨by linarith [hζ.2], by linarith [hζ.1]⟩
  have hpA : (F.pageMap (ζ, p)).2 ∉ A' := (h.isProductAt _ hpF ht).1
  exact ((hL.page (ζ, p) hpz hζ).eq_zero_iff (h.isSteadyAt hpA)
    (h.isBoxAt_pageMap (q := (ζ, p)) hpF ht).map_nhds).2 (R.eventually_notMem_smallSet hA hB hμ hz
      hAA h hψ hQ (fun h0 => hp (R.mem_points_of_mem_zeros hA hμ hB hε hζ hpz
        (fun h => hpA (hAA h)) h0)) hpA)

end Lines

open Classical in
/-- **The pages of the start lines** are those of the disc. -/
theorem AlignedField.RigidSurface.eq_narrowDisc [T2Space M] [CompactSpace M] [RiemannSurface S]
    [Nonempty S] {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (R : N.RigidSurface K κ ℓ C η (fun ζ => stripForm u (ζ.re, ζ.im)) v G₁ G₂ x k m n δ₁ η₁ σ₀)
    (hA : IsClosed A) (hB : H.radius 0 < B) (hε : ε ∈ Ioo 0 (1 / 4)) (hμ : μ ∈ Ioo 0 ε) {E : ℝ}
    {r : ℕ → ℝ} {z : ℕ → ℝ → MonopoleFloer.Field M} (hz : ∀ σ : ℝ → M → ℍ[ℝ],
      HasBoundedDerivs N.frame σ → (∀ p ∈ R.zeros, σ p.1 p.2 = 0) →
        HasZeroLimit N.isFrame v E r (fun i => R.perturbation (r i)) σ z)
    {Q : PathSequence o} {A' : Set M} (hAA : A ⊆ A') {D : ℝ} (h : IsFieldSequence F A' ε D Q)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hQ : ∀ i, Q.strength i = r (ψ i) ∧ Q.path i = scaledPath (r (ψ i)) (z (ψ i)))
    {N' : ℂ → S → ℕ∞} {B' E' : ℂ → ℂ → ℕ∞} (hL : HasFieldLimit Q F ε N' B' E') {W : Fin g → Set S}
    (hW : Pairwise fun i j => Disjoint (W i) (W j)) (hzW : ∀ i, c.symm 0 ∉ W i) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Ioo ε (1 / 2)) {U : ℂ → SymmetricProductSpace S g}
    (hU : ∀ ζ : ℂ, ζ.re ∈ Ioo ε (1 - ε) → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω U ζ ∧
      ∀ p ≠ c.symm 0, N' ζ p = (points (U ζ)).count p)
    (hUW : ∀ ζ : ℂ, ζ.re ∈ Ioo ε s₀ → U ζ ∈ SymmetricProductSpace.mk '' univ.pi W ∧
      narrowDisc ε μ (fun ζ => stripForm u (ζ.re, ζ.im)) ζ ∈ SymmetricProductSpace.mk '' univ.pi W)
    (ζ : ℂ) (hζ : ζ.re ∈ Ioo ε (1 - ε)) :
    U ζ = narrowDisc ε μ (fun ζ => stripForm u (ζ.re, ζ.im)) ζ := by
  refine eq_narrowDisc_of_forall_mem hu hε hμ hs₀ hW hzW (fun ζ hζ => (hU ζ hζ).1)
    (fun ζ hζ => ⟨(hUW ζ hζ).1, (hUW ζ hζ).2, fun p hp hpz => ?_⟩) ζ hζ
  have hζ' : ζ.re ∈ Ioo ε (1 - ε) := ⟨hζ.1, by linarith [hζ.2, hs₀.2, hε.2]⟩
  by_contra hp'
  have h1 := R.eq_zero_of_notMem_points hA hB hμ.1 hz hAA h hψ hQ hε.1 hL hζ' hpz hp'
  rw [(hU ζ hζ').2 p hpz, Nat.cast_eq_zero, Multiset.count_eq_zero] at h1
  exact h1 hp

end SeibergWitten.HeegaardPlug
