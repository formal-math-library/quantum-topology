/-
Propagators in normal form on disjoint copies of the planar model.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold3.KKT.Universality.Extension.Descent
import Canon.Lemmas.Manifold3.KKT.Universality.NormalForm.Correction
import Canon.Lemmas.Manifold3.KKT.Universality.NormalForm.LeafPair

/-!
# The normal form of a propagator on a Y-link

Let finitely many disjoint copies of the planar model lie away from the point at infinity and let
leaf forms be given on each.  Then there is a propagator which differs from a given one only at
pairs of points of two different copies and which, at pairs of points near given compact parts of
two copies, is the combination of the products of their leaf forms by the integrals of the given
propagator over the tori of pairs of leaves.

## Main definitions and results

* `Manifold3.KKT.NormalForm.leafIntegral η f g k l`: the integral over the torus of two leaves.
* `Manifold3.KKT.NormalForm.exists_normalForm`: the propagator.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT.NormalForm

open Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The integral of a two-form on pairs over the torus of the leaf `k` of the copy `f` and the
leaf `l` of the copy `g`. -/
def leafIntegral (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ) (f g : (ℝ ×
    ℂ) → M)
    (k l : Fin 3) : ℝ :=
  Manifold.torusIntegral ((𝓡 3).prod (𝓡 3)) (fun q : ℝ × ℝ => (f (leafLoop k q.1), g (leafLoop l
      q.2))) η

omit [IsManifold (𝓡 3) ∞ M] in
/-- The derivative of a product of two maps. -/
theorem hasMFDerivAt_prodMap {f g : (ℝ × ℂ) → M} {p : (ℝ × ℂ) × (ℝ × ℂ)}
    (hf : MDifferentiableAt 𝓘(ℝ, (ℝ × ℂ)) (𝓡 3) f p.1) (hg : MDifferentiableAt 𝓘(ℝ, (ℝ × ℂ)) (𝓡 3)
        g p.2) :
    HasMFDerivAt 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) ((𝓡 3).prod (𝓡 3)) (Prod.map f g) p
      (((mfderiv 𝓘(ℝ, (ℝ × ℂ)) (𝓡 3) f p.1).comp (ContinuousLinearMap.fst ℝ (ℝ × ℂ) (ℝ × ℂ))).prod
        ((mfderiv 𝓘(ℝ, (ℝ × ℂ)) (𝓡 3) g p.2).comp (ContinuousLinearMap.snd ℝ (ℝ × ℂ) (ℝ × ℂ)))) :=
  (hf.hasMFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).hasMFDerivAt).prodMk
    (hg.hasMFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).hasMFDerivAt)

omit [IsManifold (𝓡 3) ∞ M] in
theorem contMDiffAt_prodMap {f g : (ℝ × ℂ) → M} {p : (ℝ × ℂ) × (ℝ × ℂ)}
    (hf : ContMDiffAt 𝓘(ℝ, (ℝ × ℂ)) (𝓡 3) ∞ f p.1) (hg : ContMDiffAt 𝓘(ℝ, (ℝ × ℂ)) (𝓡 3) ∞ g p.2) :
    ContMDiffAt 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) ((𝓡 3).prod (𝓡 3)) ∞ (Prod.map f g) p :=
  (hf.comp p contDiffAt_fst.contMDiffAt).prodMk (hg.comp p contDiffAt_snd.contMDiffAt)

/-- A product of two local diffeomorphisms of the model is one. -/
theorem isLocalDiffeomorphAt_prodMap {f g : (ℝ × ℂ) → M}
    (hf : ∀ p ∈ planeModel, ContMDiffAt 𝓘(ℝ, (ℝ × ℂ)) (𝓡 3) ∞ f p)
    (hf' : ∀ p ∈ planeModel, Function.Bijective (mfderiv 𝓘(ℝ, (ℝ × ℂ)) (𝓡 3) f p))
    (hg : ∀ p ∈ planeModel, ContMDiffAt 𝓘(ℝ, (ℝ × ℂ)) (𝓡 3) ∞ g p)
    (hg' : ∀ p ∈ planeModel, Function.Bijective (mfderiv 𝓘(ℝ, (ℝ × ℂ)) (𝓡 3) g p))
    {p : (ℝ × ℂ) × (ℝ × ℂ)} (hp : p ∈ planeModel ×ˢ planeModel) :
    IsLocalDiffeomorphAt 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) ((𝓡 3).prod (𝓡 3)) ∞ (Prod.map f g) p := by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (eventually_of_mem ((isOpen_planeModel.prod isOpen_planeModel).mem_nhds hp) fun q hq =>
      contMDiffAt_prodMap (hf _ hq.1) (hg _ hq.2)) ?_
  rw [(hasMFDerivAt_prodMap ((hf _ hp.1).mdifferentiableAt (by simp))
    ((hg _ hp.2).mdifferentiableAt (by simp))).mfderiv]
  exact ((hf' _ hp.1).prodMap (hg' _ hp.2) :)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The integrals over the tori of leaves are those of the pull-back to the model. -/
theorem leafIntegral_eq {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ} {f g
    : (ℝ × ℂ) → M}
    (hf : ∀ p ∈ planeModel, ContMDiffAt 𝓘(ℝ, (ℝ × ℂ)) (𝓡 3) ∞ f p)
    (hg : ∀ p ∈ planeModel, ContMDiffAt 𝓘(ℝ, (ℝ × ℂ)) (𝓡 3) ∞ g p) (k l : Fin 3) :
    leafIntegral η f g k l = Manifold.torusIntegral 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) (leafTorus k l)
      (pullback 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) ((𝓡 3).prod (𝓡 3)) (Prod.map f g) η) := by
  have h : ∀ q : ℝ × ℝ, pullback 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) (leafTorus k l)
      (pullback 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) ((𝓡 3).prod (𝓡 3)) (Prod.map f g) η) q =
      pullback 𝓘(ℝ, ℝ × ℝ) ((𝓡 3).prod (𝓡 3))
        (fun q : ℝ × ℝ => (f (leafLoop k q.1), g (leafLoop l q.2))) η q := fun q =>
    pullback_pullback_at (g := leafTorus k l) (h := Prod.map f g)
      ((contMDiffAt_prodMap (hf _ (leafLoop_mem k _))
        (hg _ (leafLoop_mem l _))).mdifferentiableAt (by simp))
      ((contMDiff_leafTorus k l q).mdifferentiableAt (by simp)) η
  simp only [leafIntegral, Manifold.torusIntegral, h]

variable [T2Space M] {o : Orientation (𝓡 3) M} {e : (EuclideanSpace ℝ (Fin 3)) → M} {r : ℝ}
  {τ : (p : M) → (EuclideanSpace ℝ (Fin 3)) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}

/-- On two copies of the model a propagator differs from the combination of the products by its
integrals only by the differential of a form which, cut off, lives on all of the manifold. -/
theorem exists_primitive_pair (hη : IsPropagator o e r τ η) {f g : (ℝ × ℂ) → M}
    (hf : ∀ p ∈ planeModel, ContMDiffAt 𝓘(ℝ, (ℝ × ℂ)) (𝓡 3) ∞ f p) (hfi : InjOn f planeModel)
    (hf' : ∀ p ∈ planeModel, Function.Bijective (mfderiv 𝓘(ℝ, (ℝ × ℂ)) (𝓡 3) f p))
    (hfe : ∀ p ∈ planeModel, f p ≠ e 0)
    (hg : ∀ p ∈ planeModel, ContMDiffAt 𝓘(ℝ, (ℝ × ℂ)) (𝓡 3) ∞ g p) (hgi : InjOn g planeModel)
    (hg' : ∀ p ∈ planeModel, Function.Bijective (mfderiv 𝓘(ℝ, (ℝ × ℂ)) (𝓡 3) g p))
    (hge : ∀ p ∈ planeModel, g p ≠ e 0)
    (hdisj : Disjoint (f '' planeModel) (g '' planeModel))
    {θ θ' : Fin 3 → (ℝ × ℂ) → (ℝ × ℂ) →L[ℝ] ℝ} (hθ : IsLeafForms θ) (hθ' : IsLeafForms θ')
    {L O : Set (ℝ × ℂ)} (hL : IsCompact L) (hLW : L ⊆ planeModel) (hO : IsOpen O)
    {χ : (ℝ × ℂ) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχO : ∀ x ∈ O, χ x = 1) (hχL : ∀ x ∉ L, χ x = 0)
    (hOW : O ⊆ planeModel) :
    ∃ G : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothFormOn ((𝓡
        3).prod (𝓡 3)) univ G ∧
      (∀ p, p ∉ Prod.map f g '' (L ×ˢ L) → G p = 0) ∧
      ∀ p ∈ O ×ˢ O, pullback 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) ((𝓡 3).prod (𝓡 3)) (Prod.map f g) (extDeriv
          ((𝓡 3).prod (𝓡 3)) G) p =
        pullback 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) ((𝓡 3).prod (𝓡 3)) (Prod.map f g) η p -
          ∑ k, ∑ l, leafIntegral η f g k l • pairForm θ θ' k l p := by
  have hDo := isOpen_planeModel.prod isOpen_planeModel
  set Ψ := Prod.map f g with hΨ
  have hΨd : ∀ p ∈ planeModel ×ˢ planeModel,
      IsLocalDiffeomorphAt 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) ((𝓡 3).prod (𝓡 3)) ∞ Ψ p := fun p hp =>
    isLocalDiffeomorphAt_prodMap hf hf' hg hg' hp
  have hΨs : ∀ p ∈ planeModel ×ˢ planeModel, ContMDiffAt 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) ((𝓡 3).prod (𝓡 3))
      ∞ Ψ p :=
    fun p hp => contMDiffAt_prodMap (hf _ hp.1) (hg _ hp.2)
  have hΨm : MapsTo Ψ (planeModel ×ˢ planeModel) (finitePairs e) := fun p hp =>
    ⟨hdisj.ne_of_mem (mem_image_of_mem f hp.1) (mem_image_of_mem g hp.2), hfe _ hp.1,
      hge _ hp.2⟩
  set ν := pullback 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) ((𝓡 3).prod (𝓡 3)) Ψ η with hνdef
  have hν : IsSmoothFormOn 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) (planeModel ×ˢ planeModel) ν :=
    hη.isSmoothFormOn.pullback hDo hΨs hΨm
  obtain ⟨ξ, hξ, hξd⟩ := hasPrimitiveOn_sub_pairForm hθ hθ' hν fun p hp => by
    rw [hη.isSmoothFormOn.extDeriv_pullback hDo hΨs hΨm hp]
    refine ContinuousAlternatingMap.ext fun v => ?_
    obtain ⟨h1, h2, h3⟩ := hΨm hp
    rw [pullback_apply, hη.2.2.1 _ h1 h2 h3]
    rfl
  let α : (p : (ℝ × ℂ) × (ℝ × ℂ)) → TangentSpace 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) p [⋀^Fin 1]→L[ℝ] ℝ :=
    fun p => (χ p.1 * χ p.2) • ξ p
  have hcut : ContMDiff 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) 𝓘(ℝ, ℝ) ∞ fun p : (ℝ × ℂ) × (ℝ × ℂ) => χ p.1 * χ
      p.2 :=
    ((hχ.comp contDiff_fst).mul (hχ.comp contDiff_snd)).contMDiff
  have hα : IsSmoothFormOn 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) (planeModel ×ˢ planeModel) α := hξ.smul_fun hcut
  have hinj : InjOn Ψ (planeModel ×ˢ planeModel) := fun p hp q hq h =>
    Prod.ext (hfi hp.1 hq.1 (congrArg Prod.fst h)) (hgi hp.2 hq.2 (congrArg Prod.snd h))
  have hdesc : IsDescending 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) ((𝓡 3).prod (𝓡 3)) Ψ (planeModel ×ˢ planeModel)
      α := by
    intro x hx x' hx' h v w hvw
    obtain rfl := hinj hx hx' h
    rw [show v = w from funext fun i =>
      (bijective_mfderiv_of_isLocalDiffeomorphAt (hΨd x hx)).1 (hvw i)]
  set G := descendForm 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) ((𝓡 3).prod (𝓡 3)) Ψ (planeModel ×ˢ planeModel) α
      with hG
  have h0 : ∀ p, p ∉ Ψ '' (L ×ˢ L) → G p = 0 := fun p hp => by
    by_cases h : p ∈ Ψ '' (planeModel ×ˢ planeModel)
    · have hx := h.choose_spec
      have hz : α h.choose = 0 := by
        have hn : h.choose ∉ L ×ˢ L := fun hx' => hp ⟨_, hx', hx.2⟩
        rw [mem_prod, not_and_or] at hn
        exact (congrArg (· • ξ h.choose) (mul_eq_zero.2 (hn.imp (hχL _) (hχL _)))).trans
          (zero_smul ℝ _)
      rw [hG]
      refine (dif_pos h).trans (ContinuousAlternatingMap.ext fun v => ?_)
      show α h.choose _ = 0
      rw [hz]
      rfl
    · rw [hG]
      exact dif_neg h
  have himg : IsOpen (Ψ '' (planeModel ×ˢ planeModel)) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨e', hxe, he'⟩ := hΨd x hx
    have hxe' : e' x = Ψ x := (he' hxe).symm
    have hn := e'.toOpenPartialHomeomorph.image_mem_nhds hxe
      ((hDo.inter e'.open_source).mem_nhds ⟨hx, hxe⟩)
    rw [show e'.toOpenPartialHomeomorph x = Ψ x from hxe'] at hn
    refine mem_of_superset hn ?_
    rintro _ ⟨z, ⟨hz, hze⟩, rfl⟩
    exact ⟨z, hz, he' hze⟩
  have hclosed : IsClosed (Ψ '' (L ×ˢ L)) := ((hL.prod hL).image_of_continuousOn
    fun p hp => (hΨs p (prod_mono hLW hLW hp)).continuousAt.continuousWithinAt).isClosed
  have hGs : IsSmoothFormOn ((𝓡 3).prod (𝓡 3)) univ G := fun p _ => by
    by_cases hp : p ∈ Ψ '' (L ×ˢ L)
    · exact hα.descendForm hDo hΨd hdesc p (image_mono (prod_mono hLW hLW) hp)
    · exact (isSmoothFormOn_zero (U := (Ψ '' (L ×ˢ L))ᶜ)).congr hclosed.isOpen_compl h0 p hp
  refine ⟨G, hGs, h0, fun p hp => ?_⟩
  have hpD : ∀ q ∈ O ×ˢ O, q ∈ planeModel ×ˢ planeModel := fun q hq => prod_mono hOW hOW hq
  rw [← hGs.extDeriv_pullback (hO.prod hO) (fun q hq => hΨs q (hpD q hq)) (mapsTo_univ _ _) hp,
    extDeriv_congr_of_eqOn (η' := ξ) (hO.prod hO) (fun q hq => by
      rw [hG, pullback_descendForm hΨd hdesc (hpD q hq)]
      refine ContinuousAlternatingMap.ext fun v => ?_
      show χ q.1 * χ q.2 * ξ q v = ξ q v
      rw [hχO _ hq.1, hχO _ hq.2, one_mul, one_mul]) hp, hξd p (hpD p hp)]
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, leafIntegral_eq hf hg]
  rfl

variable {m : ℕ} {Φ : Fin m → (ℝ × ℂ) → M} {θ : Fin m → Fin 3 → (ℝ × ℂ) → (ℝ × ℂ) →L[ℝ] ℝ} {K : Set
    (ℝ × ℂ)}

/-- **The normal form**: a propagator can be changed, only at pairs of points of two different
copies of the model and by an exact antisymmetric form, so that at pairs near compact parts of two copies it is the combination of
the products of their leaf forms by the integrals over the tori of leaves. -/
theorem exists_normalForm (hη : IsPropagator o e r τ η)
    (hΦ : ∀ i, ∀ p ∈ planeModel, ContMDiffAt 𝓘(ℝ, (ℝ × ℂ)) (𝓡 3) ∞ (Φ i) p)
    (hΦi : ∀ i, InjOn (Φ i) planeModel)
    (hΦd : ∀ i, ∀ p ∈ planeModel, Function.Bijective (mfderiv 𝓘(ℝ, (ℝ × ℂ)) (𝓡 3) (Φ i) p))
    (hdisj : ∀ i j, i ≠ j → Disjoint (Φ i '' planeModel) (Φ j '' planeModel))
    (he : ∀ i, ∀ p ∈ planeModel, Φ i p ≠ e 0) (hθ : ∀ i, IsLeafForms (θ i))
    (hK : IsCompact K) (hKW : K ⊆ planeModel) :
    ∃ (Ξ : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 1]→L[ℝ] ℝ) (O : Set (ℝ × ℂ)),
      IsSmoothFormOn ((𝓡 3).prod (𝓡 3)) univ Ξ ∧
      pullback ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) Prod.swap Ξ = -Ξ ∧
      IsPropagator o e r τ (η - extDeriv ((𝓡 3).prod (𝓡 3)) Ξ) ∧
      IsOpen O ∧ K ⊆ O ∧ O ⊆ planeModel ∧
      (∀ p : M × M, (∀ i j, i ≠ j → ¬ (p.1 ∈ Φ i '' planeModel ∧ p.2 ∈ Φ j '' planeModel)) →
        Ξ p = 0 ∧ extDeriv ((𝓡 3).prod (𝓡 3)) Ξ p = 0) ∧
      ∀ i j, i ≠ j → ∀ p ∈ O ×ˢ O,
        pullback 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) ((𝓡 3).prod (𝓡 3)) (Prod.map (Φ i) (Φ j))
            (η - extDeriv ((𝓡 3).prod (𝓡 3)) Ξ) p =
          ∑ k, ∑ l, leafIntegral η (Φ i) (Φ j) k l • pairForm (θ i) (θ j) k l p := by
  classical
  obtain ⟨L, hL, hKL, hLW⟩ := exists_compact_between hK isOpen_planeModel hKW
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, (ℝ × ℂ))
    (n := (⊤ : ℕ∞)) hK.isClosed hKL
  set O := interior {x | χ x = 1} with hOdef
  have hKO : K ⊆ O := fun x hx => mem_interior_iff_mem_nhds.2
    (mem_nhdsSet_iff_forall.1 hχ1 x hx)
  have hχO : ∀ x ∈ O, χ x = 1 := fun x hx => (interior_subset hx : _)
  have hOW : O ⊆ planeModel := fun x hx => hLW (by
    by_contra h
    exact one_ne_zero ((hχO x hx).symm.trans (hχ0 x h)))
  choose! g hg hg0 hgd using fun (q : Fin m × Fin m) (h : q.1 ≠ q.2) =>
    exists_primitive_pair (O := O) hη (hΦ q.1) (hΦi q.1) (hΦd q.1) (he q.1) (hΦ q.2) (hΦi q.2)
      (hΦd q.2) (he q.2) (hdisj _ _ h) (hθ q.1) (hθ q.2) hL hLW isOpen_interior
      χ.contMDiff.contDiff hχO hχ0 hOW
  set pairs := Finset.univ.filter fun q : Fin m × Fin m => q.1 < q.2 with hpairs
  have hne : ∀ q ∈ pairs, q.1 ≠ q.2 := fun q hq => (Finset.mem_filter.1 hq).2.ne
  set T := ∑ q ∈ pairs, g q with hTdef
  set G := T - pullback ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) Prod.swap T with hGdef
  have hT : IsSmoothFormOn ((𝓡 3).prod (𝓡 3)) univ T := isSmoothFormOn_sum _ fun q hq => hg q (hne
      q hq)
  have hG : IsSmoothFormOn ((𝓡 3).prod (𝓡 3)) univ G :=
    hT.sub (hT.pullback isOpen_univ (fun p _ => contMDiff_swap p) (mapsTo_univ _ _))
  have hanti : pullback ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) Prod.swap G = -G := by
    funext p
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [hGdef]
    refine (pullback_swap_apply _ p v).trans ?_
    show T (p.2, p.1) _ - pullback ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) Prod.swap T (p.2, p.1) _ =
      -(T p v - pullback ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) Prod.swap T p v)
    erw [pullback_swap_apply, pullback_swap_apply, neg_sub]
    rfl
  set S := ⋃ q ∈ pairs, Prod.map (Φ q.1) (Φ q.2) '' (L ×ˢ L) with hSdef
  have hSc : IsClosed S := (isClosed_biUnion_finset fun q _ =>
    ((hL.prod hL).image_of_continuousOn fun p hp =>
      (contMDiffAt_prodMap (hΦ q.1 _ (hLW hp.1))
        (hΦ q.2 _ (hLW hp.2))).continuousAt.continuousWithinAt).isClosed)
  have hT0 : ∀ p ∉ S, T p = 0 := fun p hp => by
    rw [hTdef, Finset.sum_apply]
    exact Finset.sum_eq_zero fun q hq => hg0 q (hne q hq) p fun h => hp (mem_biUnion hq h)
  have hdG : ∀ p, p ∉ S → p.swap ∉ S → extDeriv ((𝓡 3).prod (𝓡 3)) G p = 0 := fun p h1 h2 => by
    rw [extDeriv_congr_of_eqOn (η' := (0 : ℝ) • G) (U := Sᶜ ∩ Prod.swap ⁻¹' Sᶜ)
      (hSc.isOpen_compl.inter (hSc.isOpen_compl.preimage continuous_swap)) (fun q hq => ?_)
      ⟨h1, h2⟩, Manifold.extDeriv_smul, zero_smul]
    · rfl
    · refine ContinuousAlternatingMap.ext fun v => ?_
      rw [hGdef]
      show T q v - pullback ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) Prod.swap T q v = 0 * _
      erw [pullback_swap_apply, hT0 q hq.1, hT0 (q.2, q.1) hq.2, sub_self, zero_mul]
  have hSne : ∀ p ∈ S, ∃ i j, i ≠ j ∧ p.1 ∈ Φ i '' planeModel ∧ p.2 ∈ Φ j '' planeModel := by
    intro p hp
    obtain ⟨q, hq, x, hx, rfl⟩ := mem_iUnion₂.1 hp
    exact ⟨q.1, q.2, hne q hq, ⟨x.1, hLW hx.1, rfl⟩, ⟨x.2, hLW hx.2, rfl⟩⟩
  have hoff : ∀ p : M × M, (∀ i j, i ≠ j → ¬ (p.1 ∈ Φ i '' planeModel ∧ p.2 ∈ Φ j '' planeModel)) →
      extDeriv ((𝓡 3).prod (𝓡 3)) G p = 0 := fun p hp => by
    refine hdG p (fun h => ?_) fun h => ?_
    · obtain ⟨i, j, hij, h1, h2⟩ := hSne p h
      exact hp i j hij ⟨h1, h2⟩
    · obtain ⟨i, j, hij, h1, h2⟩ := hSne _ h
      exact hp j i hij.symm ⟨h2, h1⟩
  have hprop : IsPropagator o e r τ (η - extDeriv ((𝓡 3).prod (𝓡 3)) G) :=
    hη.sub_extDeriv hG hanti (fun x => hoff _ fun i j hij h =>
      (hdisj i j hij).ne_of_mem h.1 h.2 rfl) fun y => hoff _ fun i j hij h => by
        obtain ⟨z, hz, hze⟩ := h.1
        exact he i z hz hze
  have hG0 : ∀ p, p ∉ S → p.swap ∉ S → G p = 0 := fun p h1 h2 => by
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [hGdef]
    show T p v - pullback ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) Prod.swap T p v = 0
    erw [pullback_swap_apply, hT0 p h1, hT0 (p.2, p.1) h2, sub_self]
  refine ⟨G, O, hG, hanti, hprop, isOpen_interior, hKO, hOW,
    fun p hp => ⟨hG0 p (fun h => ?_) fun h => ?_, hoff p hp⟩, ?_⟩
  · obtain ⟨i, j, hij, h1, h2⟩ := hSne p h
    exact hp i j hij ⟨h1, h2⟩
  · obtain ⟨i, j, hij, h1, h2⟩ := hSne _ h
    exact hp j i hij.symm ⟨h2, h1⟩
  have hval : ∀ i j, i < j → ∀ p ∈ O ×ˢ O,
      pullback 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) ((𝓡 3).prod (𝓡 3)) (Prod.map (Φ i) (Φ j)) (η - extDeriv ((𝓡
          3).prod (𝓡 3)) G) p =
        ∑ k, ∑ l, leafIntegral η (Φ i) (Φ j) k l • pairForm (θ i) (θ j) k l p := by
    intro i j hij p hp
    have hsm : ∀ q ∈ O ×ˢ O, ContMDiffAt 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) ((𝓡 3).prod (𝓡 3)) ∞ (Prod.map (Φ
        i) (Φ j)) q :=
      fun q hq => contMDiffAt_prodMap (hΦ i _ (hOW hq.1)) (hΦ j _ (hOW hq.2))
    have hmem : ∀ q ∈ O ×ˢ O, ∀ a b, a < b →
        Prod.map (Φ i) (Φ j) q ∈ Prod.map (Φ a) (Φ b) '' (L ×ˢ L) → a = i ∧ b = j := by
      rintro q hq a b - ⟨x, hx, hxq⟩
      exact ⟨by_contra fun h => (hdisj a i h).ne_of_mem (mem_image_of_mem _ (hLW hx.1))
          (mem_image_of_mem _ (hOW hq.1)) (congrArg Prod.fst hxq),
        by_contra fun h => (hdisj b j h).ne_of_mem (mem_image_of_mem _ (hLW hx.2))
          (mem_image_of_mem _ (hOW hq.2)) (congrArg Prod.snd hxq)⟩
    have hpg : ∀ q ∈ O ×ˢ O, G (Prod.map (Φ i) (Φ j) q) = g (i, j) (Prod.map (Φ i) (Φ j) q) := by
      intro q hq
      have h1 : T (Prod.map (Φ i) (Φ j) q) = g (i, j) (Prod.map (Φ i) (Φ j) q) := by
        rw [hTdef, Finset.sum_apply]
        refine Finset.sum_eq_single (i, j) (fun b hb hbne => hg0 b (hne b hb) _ fun h => ?_)
          fun h => absurd (hpairs ▸ Finset.mem_filter.2 ⟨Finset.mem_univ (i, j), hij⟩ : (i, j) ∈
              pairs) h
        obtain ⟨ha, hb'⟩ := hmem q hq _ _ (Finset.mem_filter.1 hb).2 h
        exact hbne (Prod.ext ha hb')
      have h2 : T ((Prod.map (Φ i) (Φ j) q).2, (Prod.map (Φ i) (Φ j) q).1) = 0 := hT0 _ fun h => by
        obtain ⟨b, hb, x, hx, hxq⟩ := mem_iUnion₂.1 h
        have hlt : b.1 < b.2 := (Finset.mem_filter.1 hb).2
        have ha : b.1 = j := by_contra fun h => (hdisj b.1 j h).ne_of_mem
          (mem_image_of_mem _ (hLW hx.1)) (mem_image_of_mem _ (hOW hq.2)) (congrArg Prod.fst hxq)
        have hc : b.2 = i := by_contra fun h => (hdisj b.2 i h).ne_of_mem
          (mem_image_of_mem _ (hLW hx.2)) (mem_image_of_mem _ (hOW hq.1)) (congrArg Prod.snd hxq)
        rw [ha, hc] at hlt
        exact lt_asymm hij hlt
      refine ContinuousAlternatingMap.ext fun v => ?_
      rw [hGdef]
      show T _ v - pullback ((𝓡 3).prod (𝓡 3)) ((𝓡 3).prod (𝓡 3)) Prod.swap T _ v = _
      erw [pullback_swap_apply, h2, h1, sub_zero]
    rw [pullback_sub, Pi.sub_apply,
      ← hG.extDeriv_pullback (isOpen_interior.prod isOpen_interior) hsm
        (mapsTo_univ _ _) hp,
      extDeriv_congr_of_eqOn
        (η' := pullback 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) ((𝓡 3).prod (𝓡 3)) (Prod.map (Φ i) (Φ j)) (g (i,
            j)))
        (isOpen_interior.prod isOpen_interior) (fun q hq => by
          refine ContinuousAlternatingMap.ext fun v => ?_
          rw [pullback_apply, pullback_apply, hpg q hq]) hp,
      (hg (i, j) hij.ne).extDeriv_pullback (isOpen_interior.prod isOpen_interior) hsm
        (mapsTo_univ _ _) hp,
      hgd (i, j) hij.ne p hp, sub_sub_cancel]
  intro i j hij p hp
  rcases hij.lt_or_gt with h | h
  · exact hval i j h p hp
  · refine ContinuousAlternatingMap.ext_fin_two fun (a : (ℝ × ℂ) × (ℝ × ℂ)) b => ?_
    have hd : ∀ (s t : Fin m) (x : (ℝ × ℂ) × (ℝ × ℂ)), x ∈ O ×ˢ O → ∀ u w : (ℝ × ℂ) × (ℝ × ℂ),
        pullback 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) ((𝓡 3).prod (𝓡 3)) (Prod.map (Φ s) (Φ t)) (η - extDeriv
            ((𝓡 3).prod (𝓡 3)) G) x ![u, w] =
          (η - extDeriv ((𝓡 3).prod (𝓡 3)) G) (Φ s x.1, Φ t x.2)
            ![(mfderiv 𝓘(ℝ, (ℝ × ℂ)) (𝓡 3) (Φ s) x.1 u.1, mfderiv 𝓘(ℝ, (ℝ × ℂ)) (𝓡 3) (Φ t) x.2
                u.2),
              (mfderiv 𝓘(ℝ, (ℝ × ℂ)) (𝓡 3) (Φ s) x.1 w.1, mfderiv 𝓘(ℝ, (ℝ × ℂ)) (𝓡 3) (Φ t) x.2
                  w.2)] := by
      intro s t x hx u w
      rw [pullback_apply]
      erw [(hasMFDerivAt_prodMap ((hΦ s _ (hOW hx.1)).mdifferentiableAt (by simp))
        ((hΦ t _ (hOW hx.2)).mdifferentiableAt (by simp))).mfderiv]
      exact congrArg ((η - extDeriv ((𝓡 3).prod (𝓡 3)) G) (Φ s x.1, Φ t x.2))
        (funext fun i => by fin_cases i <;> rfl)
    have h1 := hprop.2.2.2.1 (Φ j p.2) (Φ i p.1)
      ((hdisj _ _ hij.symm).ne_of_mem (mem_image_of_mem _ (hOW hp.2)) (mem_image_of_mem _ (hOW
          hp.1)))
      (he _ _ (hOW hp.2)) (he _ _ (hOW hp.1)) (mfderiv 𝓘(ℝ, (ℝ × ℂ)) (𝓡 3) (Φ j) p.2 a.2)
      (mfderiv 𝓘(ℝ, (ℝ × ℂ)) (𝓡 3) (Φ i) p.1 a.1) (mfderiv 𝓘(ℝ, (ℝ × ℂ)) (𝓡 3) (Φ j) p.2 b.2)
      (mfderiv 𝓘(ℝ, (ℝ × ℂ)) (𝓡 3) (Φ i) p.1 b.1)
    have h2 := congrArg (fun φ : TangentSpace 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) (p.2, p.1) [⋀^Fin 2]→L[ℝ] ℝ =>
      φ ![(a.2, a.1), (b.2, b.1)]) (hval j i h (p.2, p.1) ⟨hp.2, hp.1⟩)
    have hsym : ∀ k l, leafIntegral η (Φ i) (Φ j) k l = leafIntegral η (Φ j) (Φ i) l k := by
      intro k l
      refine hη.torusIntegral_swap (α := fun u => Φ j (leafLoop l u))
        (β := fun u => Φ i (leafLoop k u)) (fun u => ?_) (fun u => ?_) fun u v => ?_
      · exact (hΦ j _ (leafLoop_mem l u)).comp u (contDiff_loop _ _).contMDiff.contMDiffAt
      · exact (hΦ i _ (leafLoop_mem k u)).comp u (contDiff_loop _ _).contMDiff.contMDiffAt
      · exact ⟨(hdisj _ _ hij.symm).ne_of_mem (mem_image_of_mem _ (leafLoop_mem l u))
          (mem_image_of_mem _ (leafLoop_mem k v)), he _ _ (leafLoop_mem l u),
          he _ _ (leafLoop_mem k v)⟩
    erw [hd i j p hp a b, h1, ← hd j i (p.2, p.1) ⟨hp.2, hp.1⟩ (a.2, a.1) (b.2, b.1), h2]
    simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, hsym,
      smul_eq_mul]
    erw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    erw [pairForm_apply, pairForm_apply]
    ring

end Manifold3.KKT.NormalForm

end
