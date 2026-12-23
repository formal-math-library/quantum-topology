/-
Nearly within, on part of the data.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.OfLe
import Canon.Lemmas.StableMappingClass.Moduli.Maps.OpenEmbedding
import Canon.Lemmas.StableMappingClass.Moduli.Necks.Plumbing

/-!
# The data on a clopen part of the surface

Some of the coordinates of a coordinate system, those at the points of a clopen part `U`,
restrict to a coordinate system of `U`.  A curve is nearly within these data as soon as a map of
the larger surface is an almost conformal embedding of the core on `U` and leaves out pieces of
the required kinds.

## Main results

* `StableMappingClass.Moduli.exists_restrict`: the coordinate system.
* `StableMappingClass.Moduli.isNearlyWithinBy_restrict`
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {σ σ' : Type*} {p : σ → X} {z : σ → OpenPartialHomeomorph X ℂ}

omit [RiemannSurface X] in
/-- In a coordinate system each closed disc at a point of a clopen set lies in it. -/
theorem IsCoordinateSystem.disc_subset (hz : IsCoordinateSystem p z) {U : Set X} (hU : IsClopen U)
    {r : ℝ} (hr : r ≤ 1) (hr0 : 0 ≤ r) {s : σ} (hs : p s ∈ U) :
    (z s).symm '' closedBall 0 r ⊆ U := by
  refine ((convex_closedBall 0 r).isPreconnected.image _ ((z s).continuousOn_symm.mono
    ((closedBall_subset_closedBall hr).trans (hz.1 s).2.2.2))).subset_isClopen hU
      ⟨p s, ⟨0, mem_closedBall_self hr0, ?_⟩, hs⟩
  rw [← (hz.1 s).2.2.1, (z s).left_inv (hz.1 s).2.1]

omit [RiemannSurface X] in
/-- In a coordinate system a disc at a point outside a clopen set misses it. -/
theorem IsCoordinateSystem.disc_disjoint (hz : IsCoordinateSystem p z) {U : Set X}
    (hU : IsClopen U) {r : ℝ} (hr : r ≤ 1) (hr0 : 0 ≤ r) {s : σ} (hs : p s ∉ U) :
    Disjoint ((z s).symm '' closedBall 0 r) U :=
  Set.disjoint_left.2 fun _ hx => hz.disc_subset hU.compl hr hr0 (show p s ∈ Uᶜ from hs) hx

/-- **The coordinates on a clopen part**: those at some of its points form a coordinate system of
it, with the same discs. -/
theorem exists_restrict (hz : IsCoordinateSystem p z) {U : TopologicalSpace.Opens X}
    (hUc : IsClopen (U : Set X)) [hne : Nonempty U] {e : σ' → σ} (he : Injective e)
    (hin : ∀ s, p (e s) ∈ U) :
    ∃ z' : σ' → OpenPartialHomeomorph U ℂ,
      IsCoordinateSystem (fun s => (⟨p (e s), hin s⟩ : U)) z' ∧
        ∀ s, ∀ v : ℂ, ‖v‖ ≤ 1 → ((z' s).symm v : X) = (z (e s)).symm v := by
  let z' : σ' → OpenPartialHomeomorph U ℂ := fun s => (z (e s)).subtypeRestr hne
  have hcoe : ∀ s (x : U), z' s x = z (e s) x := fun s x => by
    change ((z (e s)).subtypeRestr hne : U → ℂ) x = _
    rw [OpenPartialHomeomorph.subtypeRestr_coe]
    rfl
  have hsrc : ∀ s (x : U), x ∈ (z' s).source ↔ (x : X) ∈ (z (e s)).source := fun s x => by
    change x ∈ ((z (e s)).subtypeRestr hne).source ↔ _
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    rfl
  have hval : ∀ s, ∀ v ∈ closedBall (0 : ℂ) 1,
      v ∈ (z' s).target ∧ ((z' s).symm v : X) = (z (e s)).symm v := by
    intro s v hv
    have hmem : (z (e s)).symm v ∈ U :=
      hz.disc_subset hUc le_rfl zero_le_one (hin s) ⟨v, hv, rfl⟩
    have hvt := (hz.1 (e s)).2.2.2 hv
    have hxs : (⟨_, hmem⟩ : U) ∈ (z' s).source := (hsrc s _).2 ((z (e s)).map_target hvt)
    have h1 : z' s ⟨_, hmem⟩ = v := (hcoe s _).trans ((z (e s)).right_inv hvt)
    exact ⟨h1 ▸ (z' s).map_source hxs,
      congrArg Subtype.val ((congrArg (z' s).symm h1).symm.trans ((z' s).left_inv hxs))⟩
  refine ⟨z', ⟨fun s => ⟨?_, (hsrc s _).2 (hz.1 (e s)).2.1,
    (hcoe s _).trans (hz.1 (e s)).2.2.1, fun v hv => (hval s v hv).1⟩, fun s t hst => ?_⟩,
    fun s v hv => (hval s v (mem_closedBall_zero_iff.2 hv)).2⟩
  · have hd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (z' s) (z' s).source :=
      (((contMDiffOn_of_mem_maximalAtlas (hz.1 (e s)).1).mdifferentiableOn (n := ω) (by simp)).comp
        ((contMDiff_subtype_val (n := ω)).mdifferentiable (by simp)).mdifferentiableOn
        fun x hx => (hsrc s x).1 hx).congr fun x _ => hcoe s x
    exact OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
      (contMDiffOn_omega_of_mdifferentiableOn (z' s).open_source hd)
      (contMDiffOn_omega_of_mdifferentiableOn (z' s).open_target
        (RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn (z' s).open_source
          (z' s).open_target hd (z' s).toPartialEquiv.bijOn (z' s).toPartialEquiv.invOn
          (z' s).continuousOn_symm))
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, hwe⟩
    refine Set.disjoint_left.1 (hz.2 (he.ne hst)) ⟨v, hv, rfl⟩ ⟨w, hw, ?_⟩
    rw [← (hval t w hw).2, hwe, (hval s v hv).2]

variable {ι ι' : Type*} {q : (ι × Bool) ⊕ Fin n → X}
  {w : (ι × Bool) ⊕ Fin n → OpenPartialHomeomorph X ℂ}

/-- **Nearly within, on a clopen part.**  The map `h` of `X` is, near the part in `U` of the core
of the chosen coordinates, an almost conformal embedding, and what it leaves out is given by
pieces `neck` and `cap`. -/
theorem isNearlyWithinBy_restrict {U : TopologicalSpace.Opens X}
    {z' : (ι' × Bool) ⊕ Fin n → OpenPartialHomeomorph U ℂ}
    {e : (ι' × Bool) ⊕ Fin n → (ι × Bool) ⊕ Fin n}
    (hsymm : ∀ s, ∀ v : ℂ, ‖v‖ ≤ 1 → ((z' s).symm v : X) = (w (e s)).symm v)
    {r ε : ℝ} (hr : r ≤ 1) {D : StableNodalCurve g n} {h : X → D.carrier}
    {V : Set X} (hV : IsOpen V) {S : Set X} (hS : S = core (fun s => w (e s)) r ∩ U) (hSV : S ⊆ V)
    (hh : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 h V) (hinj : InjOn h V)
    (hdil : HasDilatationLE h S ε) (hfree : Disjoint (h '' S) (D.branchSet ∪ range D.mark))
    (neck : ι' → Set D.carrier) (cap : Fin n → Set D.carrier)
    (hneck : ∀ k, IsNeck D (h '' rim (w (e (.inl (k, false)))) r)
        (h '' rim (w (e (.inl (k, true)))) r) (neck k) ∧
      neck k ∩ h '' S =
        h '' rim (w (e (.inl (k, false)))) r ∪ h '' rim (w (e (.inl (k, true)))) r)
    (hcap : ∀ i, IsMarkedDisc D (h '' rim (w (e (.inr i))) r) (D.mark i) (cap i) ∧
      cap i ∩ h '' S = h '' rim (w (e (.inr i))) r)
    (hdisj : Pairwise (Disjoint on Sum.elim neck cap))
    (hcov : h '' S ∪ (⋃ k, neck k) ∪ (⋃ i, cap i) = univ) :
    IsNearlyWithinBy z' r ε D (h ∘ Subtype.val) := by
  have hball : ∀ s, ∀ x : U, x ∈ (z' s).symm '' ball 0 r ↔ (x : X) ∈ (w (e s)).symm '' ball 0 r :=
    fun s x => by
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, (hsymm s v ((mem_ball_zero_iff.1 hv).le.trans hr)).symm⟩
    · rintro ⟨v, hv, hvx⟩
      exact ⟨v, hv, Subtype.ext ((hsymm s v ((mem_ball_zero_iff.1 hv).le.trans hr)).trans hvx)⟩
  have himg : ∀ (k : X → D.carrier), (k ∘ Subtype.val) '' core z' r = k '' S := fun k => by
    rw [image_comp, hS]
    congr 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨fun s hs => hy s ((hball s y).2 hs), y.2⟩
    · rintro ⟨hx, hxU⟩
      exact ⟨⟨x, hxU⟩, fun s hs => hx s ((hball s _).1 hs), rfl⟩
  have hrim : ∀ s, (h ∘ Subtype.val) '' rim (z' s) r = h '' rim (w (e s)) r := fun s => by
    rw [image_comp, rim, rim, image_image, image_image, image_image]
    exact image_congr fun v hv => congrArg h
      (hsymm s v ((mem_sphere_zero_iff_norm.1 hv).le.trans hr))
  have hcore : core z' r ⊆ Subtype.val ⁻¹' S := fun y hy => by
    rw [hS]
    exact ⟨fun s hs => hy s ((hball s y).2 hs), y.2⟩
  have hval : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : U → X) :=
    (contMDiff_subtype_val (n := ω)).mdifferentiable (by simp)
  refine ⟨Subtype.val ⁻¹' V, neck, cap, hV.preimage continuous_subtype_val,
    fun y hy => hSV (hcore hy), ?_, ?_, ?_, ?_, fun k => ?_, fun i => ?_, hdisj, ?_⟩
  · exact hh.comp (contMDiff_real_of_mdifferentiable hval).contMDiffOn fun y hy => hy
  · exact hinj.comp Subtype.val_injective.injOn fun y hy => hy
  · have hc := HasDilatationLE.comp (k := h)
      (hdil.mono (image_subset_iff.2 hcore) le_rfl)
      (hasDilatationLE_of_isOpenEmbedding hval U.2.isOpenEmbedding_subtypeVal (core z' r) le_rfl)
      (fun y _ => ((contMDiff_real_of_mdifferentiable hval) y).mdifferentiableAt one_ne_zero)
      (fun y hy => (hh.contMDiffAt (hV.mem_nhds (hSV (hcore hy)))).mdifferentiableAt one_ne_zero)
      (by simp)
    simpa using hc
  · rw [himg]
    exact hfree
  · rw [himg, hrim, hrim]
    exact hneck k
  · rw [himg, hrim]
    exact hcap i
  · rw [himg]
    exact hcov

end StableMappingClass.Moduli
