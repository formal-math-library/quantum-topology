import Canon.Lemmas.Manifold.CircleTubeStructure
import Canon.Lemmas.Manifold3.SeifertFibred.SmoothTube

/-!
# Seifert fibrations over a smooth base

A smooth structure on the space of fibres of a Seifert fibration gives one on the total space, for
which every fibre has a neighbourhood diffeomorphic to a fibred solid torus.

## Main definitions and results

* `Manifold3.HasSmoothTorus`: a class of a partition has a neighbourhood diffeomorphic to a fibred
  solid torus.
* `Manifold3.SeifertFibration.exists_isManifold_of_base`
-/

open Set Function Filter Topology Manifold TopologicalSpace Metric
open NormalSurfaces.SeifertBase (exceptional exists_trivializations)
open scoped Manifold ContDiff

namespace Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- The class of a point has a neighbourhood diffeomorphic to a fibred solid torus. -/
def HasSmoothTorus {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M] (F : Setoid M) (x : M) : Prop :=
  ∃ (p q : ℤ) (f : ℂ × Circle → M) (g : M → ℂ × Circle), IsCoprime p q ∧ q ≠ 0 ∧
    ContMDiffOn (𝓘(ℝ, ℂ).prod (𝓡 1)) I ∞ f (closedBall 0 1 ×ˢ univ) ∧
    ContMDiffOn I (𝓘(ℝ, ℂ).prod (𝓡 1)) ∞ g (f '' closedBall 0 1 ×ˢ univ) ∧
    LeftInvOn g f (closedBall 0 1 ×ˢ univ) ∧ f '' closedBall 0 1 ×ˢ univ ∈ 𝓝ˢ {y | F.r x y} ∧
    ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w y, F.r (f (z, w)) y ↔
      ∃ θ : Circle, y = f ((θ ^ p : Circle) * z, θ ^ q * w)

variable (S : SeifertFibration M) [ChartedSpace (EuclideanHalfSpace 2) (Quotient S.fibres)]
  [IsManifold (𝓡∂ 2) ∞ (Quotient S.fibres)]

/-- Over a smooth base the total space is smooth. -/
theorem SeifertFibration.exists_isManifold_of_base :
    ∃ (_ : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 2)) M)
      (_ : IsManifold ((𝓡 1).prod (𝓡∂ 2)) ∞ M),
      ∀ x, HasSmoothTorus ((𝓡 1).prod (𝓡∂ 2)) S.fibres x := by
  have := S.t2Space_fibreSpace
  have := S.secondCountableTopology_fibreSpace
  obtain ⟨W⟩ : Nonempty (∀ b, SmoothTube S b) := ⟨fun b => (S.nonempty_smoothTube b).some⟩
  have hs : IsOpen (exceptional S)ᶜ := isOpen_iff_mem_nhds.2 fun b hb => by
    obtain ⟨e, he⟩ := exists_trivializations S ⟨b, hb⟩
    exact mem_of_superset (e.open_baseSet.mem_nhds he) fun x hx h => h e hx
  have : ∀ b, Nonempty (Circle × (W b).U) := fun b => ⟨(1, ⟨b, (W b).mem⟩)⟩
  obtain ⟨cM, mM, L, hL⟩ := exists_isManifold_of_circleTubes (I := 𝓡∂ 2)
    (I' := (𝓡 1).prod (𝓡∂ 2)) S.continuous_fibreMk (fun b => (W b).isOpenEmbedding) hs
    (fun b => (W b).U.isOpen) (fun b => ⟨b, (W b).mem⟩) (fun b => (W b).preimage_eq)
    (fun i k x hi hk hx => ((W i).eq_of_mem_exceptional x hi (not_not.1 hx)).symm.trans
      ((W k).eq_of_mem_exceptional x hk (not_not.1 hx)))
    (T := fun b => (W b).T) (fun b => (W b).isLocalDiffeomorphAt) (fun b => (W b).injOn)
    (fun b => (W b).fst_T) (fun b x hx => (W b).exists_T x hx.1 hx.2)
  refine ⟨cM, mM, fun x => ?_⟩
  set b := S.fibreMk x
  obtain ⟨hψ, hLπ⟩ := hL b
  obtain ⟨t, hts, htt, ht, htd, htd'⟩ := exists_openPartialHomeomorph_of_injOn isOpen_univ
    ((W b).isOpenEmbedding.injective.comp (L b).injective).injOn fun a _ => hψ a
  have hts' : ∀ a, a ∈ t.source := fun a => hts.superset (mem_univ a)
  have htπ : ∀ a, S.fibreMk (t a) = S.fibreMk ((W b).φ a) := fun a => by rw [ht]; exact hLπ a
  have htr : ∀ y, S.fibreMk y ∈ (W b).U → ∃ a, t a = y := fun y hy => by
    obtain ⟨a, rfl⟩ := (W b).preimage_eq.subset hy
    exact ⟨(L b).symm a, by rw [ht]; simp⟩
  refine ⟨(W b).p, (W b).q, fun a => t (a.2, (W b).d a.1),
    fun y => ((W b).g (t.symm y).2, (t.symm y).1), (W b).isCoprime,
    Int.natCast_ne_zero.2 (W b).ne_zero, ?_, ?_, fun a ha => ?_, ?_, fun z hz w y => ?_⟩
  · exact htd.comp (contMDiffOn_snd.prodMk ((W b).contMDiffOn_d.comp contMDiffOn_fst
      fun a ha => ha.1)) fun a _ => hts' _
  · have h1 := htd'.mono (show (fun a : ℂ × Circle => t (a.2, (W b).d a.1)) ''
      closedBall 0 1 ×ˢ univ ⊆ t.target by rintro _ ⟨a, -, rfl⟩; exact t.map_source (hts' _))
    refine ((W b).contMDiffOn_g.comp (contMDiff_snd.comp_contMDiffOn h1) ?_).prodMk
      (contMDiff_fst.comp_contMDiffOn h1)
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a.1, ha.1, congrArg Prod.snd (t.left_inv (hts' (a.2, (W b).d a.1))).symm⟩
  · simp only [t.left_inv (hts' _), (W b).leftInvOn ha.1]
  · refine mem_nhdsSet_iff_forall.2 fun y hy => ?_
    have hyb : S.fibreMk y = b := (S.fibreMk_eq_iff.2 hy).symm
    obtain ⟨a, rfl⟩ := htr y (hyb ▸ (W b).mem)
    refine mem_of_superset (t.image_mem_nhds (hts' a) (continuous_snd.continuousAt.preimage_mem_nhds
      ((W b).image_mem_nhds a ((htπ a).symm.trans hyb)))) ?_
    rintro _ ⟨a, ⟨z, hz, hza⟩, rfl⟩
    exact ⟨(z, a.1), ⟨hz, mem_univ _⟩, congrArg t (Prod.ext rfl hza)⟩
  · have hU : S.fibreMk (t (w, (W b).d z)) ∈ (W b).U := by
      rw [htπ]
      exact (W b).preimage_eq.superset (mem_range_self _)
    rw [← S.fibreMk_eq_iff]
    constructor
    · intro h
      obtain ⟨a, rfl⟩ := htr y (h ▸ hU)
      rw [htπ, htπ, eq_comm, (W b).eq_iff z hz] at h
      exact h.imp fun θ hθ => congrArg t hθ
    · rintro ⟨θ, rfl⟩
      rw [htπ, htπ, eq_comm, (W b).eq_iff z hz]
      exact ⟨θ, rfl⟩

end Manifold3
