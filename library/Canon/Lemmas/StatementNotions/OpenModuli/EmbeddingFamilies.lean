/-
Composites, pullbacks and gluing of smooth families of open embeddings of surfaces.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.LocalDiffeomorphSlice
import Canon.Lemmas.StatementNotions.OpenModuli.SimplexMaps
import Canon.Lemmas.StatementNotions.OpenModuli.SurfaceFamily

/-!
# Smooth families of open embeddings

Families of open embeddings over an extended simplex compose, pull back along the maps of extended
simplices and can be glued.

## Main results

* `StatementNotions.OpenModuli.IsEmbeddingFamily.comp`
* `StatementNotions.OpenModuli.IsEmbeddingFamily.comap`
* `StatementNotions.OpenModuli.IsEmbeddingFamily.exists_desc`
* `StatementNotions.OpenModuli.IsEmbeddingFamily.exists_lift`
* `StatementNotions.OpenModuli.IsComplexFamily.comap`
-/

open Set Filter Topology Function Manifold
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

variable {m n : ℕ} {M N P W : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 2) N]
  [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 2) W]

namespace IsEmbeddingFamily

variable {f : ExtendedSimplex n → M → N} {g : ExtendedSimplex n → N → P}

theorem injective (hf : IsEmbeddingFamily f) (b : ExtendedSimplex n) : Injective (f b) := hf.1 b

theorem isLocalDiffeomorph (hf : IsEmbeddingFamily f) :
    IsLocalDiffeomorph ((𝓡 n).prod (𝓡∂ 2)) ((𝓡 n).prod (𝓡∂ 2)) ∞
      fun q : ExtendedSimplex n × M => (q.1, f q.1 q.2) := hf.2

/-- Each member of the family is a local diffeomorphism. -/
theorem isLocalDiffeomorph_apply (hf : IsEmbeddingFamily f) (b : ExtendedSimplex n) :
    IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (f b) := fun x =>
  isLocalDiffeomorphAt_snd_comp_prodMk_of_eventually (hf.isLocalDiffeomorph (b, x))
    (Eventually.of_forall fun _ => rfl)

theorem contMDiff_uncurry (hf : IsEmbeddingFamily f) :
    ContMDiff ((𝓡 n).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (uncurry f) :=
  contMDiff_snd.comp hf.isLocalDiffeomorph.contMDiff

theorem mdifferentiableAt (hf : IsEmbeddingFamily f) (b : ExtendedSimplex n) (x : M) :
    MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (f b) x :=
  (hf.isLocalDiffeomorph_apply b).mdifferentiable (by simp) x

/-- The differentials of a family of open embeddings are invertible. -/
theorem isInvertible_mfderiv (hf : IsEmbeddingFamily f) (b : ExtendedSimplex n) (x : M) :
    (mfderiv (𝓡∂ 2) (𝓡∂ 2) (f b) x).IsInvertible :=
  ⟨(hf.isLocalDiffeomorph_apply b x).mfderivToContinuousLinearEquiv (by simp), rfl⟩

theorem surjective_mfderiv (hf : IsEmbeddingFamily f) (b : ExtendedSimplex n) (x : M) :
    Surjective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (f b) x) := (hf.isInvertible_mfderiv b x).surjective

theorem isOpenEmbedding (hf : IsEmbeddingFamily f) (b : ExtendedSimplex n) :
    IsOpenEmbedding (f b) :=
  .of_continuous_injective_isOpenMap (hf.isLocalDiffeomorph_apply b).contMDiff.continuous
    (hf.injective b) (hf.isLocalDiffeomorph_apply b).isOpenMap

theorem mem_boundary_iff (hf : IsEmbeddingFamily f) (b : ExtendedSimplex n) {x : M} :
    f b x ∈ (𝓡∂ 2).boundary N ↔ x ∈ (𝓡∂ 2).boundary M :=
  ((hf.isLocalDiffeomorph_apply b x).isBoundaryPoint_iff (by simp)).symm

theorem refl (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M] :
    IsEmbeddingFamily fun (_ : ExtendedSimplex n) (x : M) => x :=
  ⟨fun _ => injective_id, (Diffeomorph.refl ((𝓡 n).prod (𝓡∂ 2)) _ ∞).isLocalDiffeomorph⟩

/-- An open embedding is a constant family of open embeddings. -/
theorem const (n : ℕ) {f : M → N} (hf : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ f) (hi : Injective f) :
    IsEmbeddingFamily fun _ : ExtendedSimplex n => f :=
  ⟨fun _ => hi, fun q => ((Diffeomorph.refl (𝓡 n) _ ∞).isLocalDiffeomorph q.1).prodMap (hf q.2)⟩

/-- Composites of families of open embeddings. -/
theorem comp (hg : IsEmbeddingFamily g) (hf : IsEmbeddingFamily f) :
    IsEmbeddingFamily fun b => g b ∘ f b :=
  ⟨fun b => (hg.injective b).comp (hf.injective b), fun q => IsLocalDiffeomorphAt.comp _ _
    (hf.isLocalDiffeomorph q) (g := fun q : ExtendedSimplex n × N => (q.1, g q.1 q.2))
    (hg.isLocalDiffeomorph _)⟩

/-- Pullback along a map of extended simplices. -/
theorem comap (hf : IsEmbeddingFamily f) (θ : Fin (m + 1) → Fin (n + 1)) :
    IsEmbeddingFamily fun b => f (ExtendedSimplex.map θ b) := by
  refine ⟨fun b => hf.injective _, fun ⟨b, x⟩ => ?_⟩
  obtain ⟨Φ, hΦ, h⟩ := hf.isLocalDiffeomorph (ExtendedSimplex.map θ b, x)
  have hθ : ∀ {Q : Type} [TopologicalSpace Q] [ChartedSpace (EuclideanHalfSpace 2) Q],
      ContMDiff ((𝓡 m).prod (𝓡∂ 2)) ((𝓡 n).prod (𝓡∂ 2)) ∞
        (fun q : ExtendedSimplex m × Q => (ExtendedSimplex.map θ q.1, q.2)) :=
    ((contMDiff_simplexMap θ).comp contMDiff_fst).prodMk contMDiff_snd
  have h1 : ∀ q ∈ Φ.source, Φ.toFun q = (q.1, (Φ.toFun q).2) := fun q hq =>
    Prod.ext (congrArg Prod.fst (h hq)).symm rfl
  have h2 : ∀ q ∈ Φ.target, Φ.invFun q = (q.1, (Φ.invFun q).2) := fun q hq =>
    Prod.ext ((congrArg Prod.fst (h1 _ (Φ.map_target hq))).symm.trans
      (congrArg Prod.fst (Φ.right_inv hq))) rfl
  refine ⟨{ toFun := fun q => (q.1, (Φ.toFun (ExtendedSimplex.map θ q.1, q.2)).2)
            invFun := fun q => (q.1, (Φ.invFun (ExtendedSimplex.map θ q.1, q.2)).2)
            source := (fun q => (ExtendedSimplex.map θ q.1, q.2)) ⁻¹' Φ.source
            target := (fun q => (ExtendedSimplex.map θ q.1, q.2)) ⁻¹' Φ.target
            map_source' := fun q hq => ?_
            map_target' := fun q hq => ?_
            left_inv' := fun q hq => ?_
            right_inv' := fun q hq => ?_
            open_source := Φ.open_source.preimage hθ.continuous
            open_target := Φ.open_target.preimage hθ.continuous
            contMDiffOn_toFun := contMDiffOn_fst.prodMk
              (contMDiff_snd.comp_contMDiffOn
                (Φ.contMDiffOn_toFun.comp hθ.contMDiffOn fun q hq => hq))
            contMDiffOn_invFun := contMDiffOn_fst.prodMk
              (contMDiff_snd.comp_contMDiffOn
                (Φ.contMDiffOn_invFun.comp hθ.contMDiffOn fun q hq => hq)) },
    hΦ, fun q hq => Prod.ext rfl (congrArg Prod.snd (h (x := (_, q.2)) hq) :)⟩
  · show (_, _) ∈ Φ.target
    rw [← h1 _ hq]
    exact Φ.map_source hq
  · show (_, _) ∈ Φ.source
    rw [← h2 _ hq]
    exact Φ.map_target hq
  · refine Prod.ext rfl ?_
    show (Φ.invFun (_, _)).2 = _
    rw [← h1 _ hq]
    exact congrArg Prod.snd (Φ.left_inv hq)
  · refine Prod.ext rfl ?_
    show (Φ.toFun (_, _)).2 = _
    rw [← h2 _ hq]
    exact congrArg Prod.snd (Φ.right_inv hq)

/-- Two families of open embeddings that agree on the overlap of two pieces of a surface are the
restrictions of one family. -/
theorem exists_desc {i : ExtendedSimplex n → M → W} {j : ExtendedSimplex n → N → W}
    {f : ExtendedSimplex n → M → P} {g : ExtendedSimplex n → N → P}
    (hi : IsEmbeddingFamily i) (hj : IsEmbeddingFamily j)
    (hij : ∀ b w, w ∈ range (i b) ∨ w ∈ range (j b))
    (hf : IsEmbeddingFamily f) (hg : IsEmbeddingFamily g)
    (h : ∀ b x y, i b x = j b y ↔ f b x = g b y) :
    ∃ F : ExtendedSimplex n → W → P, IsEmbeddingFamily F ∧
      (∀ b x, F b (i b x) = f b x) ∧ ∀ b y, F b (j b y) = g b y := by
  have key : ∀ b w, ∃ p, (∀ x, i b x = w → f b x = p) ∧ ∀ y, j b y = w → g b y = p := by
    intro b w
    rcases hij b w with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨f b x, fun x' hx => by rw [hi.injective b hx],
        fun y hy => ((h b x y).1 hy.symm).symm⟩
    · exact ⟨g b y, fun x hx => (h b x y).1 hx, fun y' hy => by rw [hj.injective b hy]⟩
  choose F hFi hFj using key
  have h1 : ∀ b x, F b (i b x) = f b x := fun b x => (hFi b _ x rfl).symm
  have h2 : ∀ b y, F b (j b y) = g b y := fun b y => (hFj b _ y rfl).symm
  refine ⟨F, ⟨fun b w w' hw => ?_, fun ⟨b, w⟩ => ?_⟩, h1, h2⟩
  · rcases hij b w with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;> rcases hij b w' with ⟨x', rfl⟩ | ⟨y', rfl⟩ <;>
      simp only [h1, h2] at hw
    · rw [hf.injective b hw]
    · exact (h b x y').2 hw
    · exact ((h b x' y).2 hw.symm).symm
    · rw [hg.injective b hw]
  · rcases hij b w with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact isLocalDiffeomorphAt_of_eventually_comp_eq (w := (b, x))
        (ψ := fun q : ExtendedSimplex n × W => (q.1, F q.1 q.2))
        (hi.isLocalDiffeomorph (b, x)) (hf.isLocalDiffeomorph (b, x))
        (Eventually.of_forall fun q => Prod.ext rfl (h1 q.1 q.2))
    · exact isLocalDiffeomorphAt_of_eventually_comp_eq (w := (b, y))
        (ψ := fun q : ExtendedSimplex n × W => (q.1, F q.1 q.2))
        (hj.isLocalDiffeomorph (b, y)) (hg.isLocalDiffeomorph (b, y))
        (Eventually.of_forall fun q => Prod.ext rfl (h2 q.1 q.2))

/-- A family of open embeddings lifts along another one whose images are larger. -/
theorem exists_lift {ψ : ExtendedSimplex n → N → P} {c : ExtendedSimplex n → M → P}
    (hψ : IsEmbeddingFamily ψ) (hc : IsEmbeddingFamily c) (h : ∀ b x, c b x ∈ range (ψ b)) :
    ∃ C : ExtendedSimplex n → M → N, IsEmbeddingFamily C ∧ ∀ b x, ψ b (C b x) = c b x := by
  choose C hC using h
  refine ⟨C, ⟨fun b x y e => hc.injective b (by rw [← hC, ← hC, e]), fun ⟨b, x⟩ => ?_⟩, hC⟩
  have h1 := hψ.isLocalDiffeomorph (b, C b x)
  have h2 : IsLocalDiffeomorphAt ((𝓡 n).prod (𝓡∂ 2)) ((𝓡 n).prod (𝓡∂ 2)) ∞ h1.localInverse
      (b, c b x) := by
    have := h1.localInverse_isLocalDiffeomorphAt
    rwa [hC] at this
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq ((hc.isLocalDiffeomorph (b, x)).comp _ _ h2) ?_
  have h3 := h1.localInverse_eventuallyEq_right
  simp only [hC] at h3
  filter_upwards [(hc.isLocalDiffeomorph.contMDiff.continuous.tendsto (b, x)).eventually h3]
    with p hp
  have h4 : (h1.localInverse (p.1, c p.1 p.2)).1 = p.1 := congrArg Prod.fst hp
  exact Prod.ext h4 (hψ.injective p.1 ((congrArg (fun b => ψ b _) h4.symm).trans
    ((congrArg Prod.snd hp).trans (hC _ _).symm)))

end IsEmbeddingFamily

section Complex

variable {J : ExtendedSimplex n → ∀ x : M, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}

namespace IsComplexFamily

variable [IsManifold (𝓡∂ 2) ∞ M]

theorem comp_self (hJ : IsComplexFamily J) (b : ExtendedSimplex n) (x : M)
    (v : TangentSpace (𝓡∂ 2) x) : J b x (J b x v) = -v := hJ.1 b x v

theorem contMDiff (hJ : IsComplexFamily J) :
    ContMDiff ((𝓡 n).prod (𝓡∂ 2)) ((𝓡∂ 2).prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      fun p : ExtendedSimplex n × M => Bundle.TotalSpace.mk'
        (E := fun x : M => TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x)
        (Plane →L[ℝ] Plane) p.2 (J p.1 p.2) := hJ.2

/-- Pullback of complex structures along a map of extended simplices. -/
theorem comap (hJ : IsComplexFamily J) (θ : Fin (m + 1) → Fin (n + 1)) :
    IsComplexFamily fun b => J (ExtendedSimplex.map θ b) :=
  ⟨fun _ => hJ.comp_self _, hJ.contMDiff.comp
    (((contMDiff_simplexMap θ).comp contMDiff_fst).prodMk contMDiff_snd)⟩

end IsComplexFamily

namespace IsCollar

variable {c : ExtendedSimplex n → halfAnnulus → M} {E : Set halfAnnulus}

theorem isEmbeddingFamily (hc : IsCollar J c E) : IsEmbeddingFamily c := hc.1

theorem holomorphic (hc : IsCollar J c E) (b : ExtendedSimplex n) (z : halfAnnulus) (v : Plane) :
    mfderiv (𝓡∂ 2) (𝓡∂ 2) (c b) z (planeI v) = J b (c b z) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (c b) z v) :=
  hc.2.1 b z v

theorem eq_of_mem (hc : IsCollar J c E) (b b' : ExtendedSimplex n) {z : halfAnnulus} (hz : z ∈ E) :
    c b z = c b' z := hc.2.2 b b' z hz

/-- Pullback of collars along a map of extended simplices. -/
theorem comap (hc : IsCollar J c E) (θ : Fin (m + 1) → Fin (n + 1)) :
    IsCollar (fun b => J (ExtendedSimplex.map θ b)) (fun b => c (ExtendedSimplex.map θ b)) E :=
  ⟨hc.isEmbeddingFamily.comap θ, fun _ => hc.holomorphic _, fun _ _ _ => hc.eq_of_mem _ _⟩

end IsCollar

end Complex

end StatementNotions.OpenModuli

end
