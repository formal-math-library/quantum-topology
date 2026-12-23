/-
Deformations descend along stabilisations that contract nothing.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Deformation
import Canon.Lemmas.StableMappingClass.Moduli.Maps.OpenEmbedding

/-!
# Deformations of curves with the same normalisations

When two pairs of stable curves, with any numbers of marked points, have the same normalisations
and node pairs, a deformation between the first curves is one between the second, as soon as the
marked points of the second are among those of the first.

## Main results

* `exists_homeomorph_glued`, `isDeformationWithin_of_sameNormalisation`.
-/

open Function Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {g g' n n' : ℕ}

/-- A homeomorphism of normalisations that carries node pairs onto node pairs gives one of the
nodal curves, carrying nodes onto nodes. -/
theorem exists_homeomorph_glued {C : StableNodalCurve g n} {D : StableNodalCurve g' n'}
    (e : C.carrier ≃ₜ D.carrier) (he : Sym2.map e '' C.nodePairs = D.nodePairs) :
    ∃ Φ : C.Glued ≃ₜ D.Glued, (∀ x, Φ (C.toGlued x) = D.toGlued (e x)) ∧
      Φ '' C.nodeSet = D.nodeSet := by
  have := compactSpace_glued C
  have := t2Space_glued D
  have hinjm := Sym2.map.injective e.injective
  let Φ : C(C.Glued, D.Glued) := liftGlued C
    (⟨fun x => D.toGlued (e x), (continuous_toGlued D).comp e.continuous⟩ :
      C(C.carrier, D.Glued)) fun k =>
      toGlued_eq_of_mem_nodePairs (he.subset
        (mem_image_of_mem _ (show s((C.node k).1, (C.node k).2) ∈ C.nodePairs from ⟨k, rfl⟩)))
  have hinj : Injective Φ := fun p q hpq => by
    obtain ⟨a, rfl⟩ := surjective_toGlued C p
    obtain ⟨b, rfl⟩ := surjective_toGlued C q
    rcases toGlued_eq_iff.1 (show D.toGlued (e a) = D.toGlued (e b) from hpq) with h | h
    · rw [e.injective h]
    · rw [← he, ← Sym2.map_mk, hinjm.mem_set_image] at h
      exact toGlued_eq_of_mem_nodePairs h
  have hsurj : Surjective Φ := fun q => by
    obtain ⟨y, rfl⟩ := surjective_toGlued D q
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨C.toGlued x, rfl⟩
  have hbr : ∀ x, e x ∈ D.branchSet ↔ x ∈ C.branchSet := fun x => by
    rw [mem_branchSet_iff, mem_branchSet_iff, ← he]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, hx⟩
      obtain ⟨y, hy, hyx⟩ := Sym2.mem_map.1 hx
      exact ⟨z, hz, e.injective hyx ▸ hy⟩
    · rintro ⟨z, hz, hx⟩
      exact ⟨_, mem_image_of_mem _ hz, Sym2.mem_map.2 ⟨x, hx, rfl⟩⟩
  refine ⟨Φ.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ ⟨hinj, hsurj⟩),
    fun x => rfl, ?_⟩
  ext q
  obtain ⟨y, rfl⟩ := surjective_toGlued D q
  obtain ⟨x, rfl⟩ := e.surjective y
  change D.toGlued (e x) ∈ Φ '' C.nodeSet ↔ _
  rw [show D.toGlued (e x) = Φ (C.toGlued x) from rfl, hinj.mem_set_image,
    toGlued_mem_nodeSet_iff]
  exact (hbr x).symm.trans (toGlued_mem_nodeSet_iff (x := e x)).symm

/-- **A deformation is one of every pair of curves with the same normalisations and nodes**, the
marked points of which are some of the given ones. -/
theorem isDeformationWithin_of_sameNormalisation {C' D' : StableNodalCurve g' n'}
    {C D : StableNodalCurve g n} (σ : Fin n → Fin n')
    (e : RiemannSurface.Biholomorph C.carrier C'.carrier)
    (he : Sym2.map e.toEquiv '' C.nodePairs = C'.nodePairs)
    (hem : ∀ i, C'.mark (σ i) = e.toEquiv (C.mark i))
    (d : RiemannSurface.Biholomorph D.carrier D'.carrier)
    (hd : Sym2.map d.toEquiv '' D.nodePairs = D'.nodePairs)
    (hdm : ∀ i, D'.mark (σ i) = d.toEquiv (D.mark i)) {K : Set C.carrier} {ε : ℝ}
    (hD : C'.IsDeformationWithin (e.toEquiv '' K) ε D') : C.IsDeformationWithin K ε D := by
  obtain ⟨f, hf₁, hf₂, hf₃, hf₄, hf₅, U, h, hU, hKU, hh, hfh, hdil⟩ := hD
  obtain ⟨Φ, hΦ, hΦn⟩ := exists_homeomorph_glued (biholHomeomorph e) he
  obtain ⟨Ψ, hΨ, hΨn⟩ := exists_homeomorph_glued (biholHomeomorph d) hd
  have hΦm : ∀ q, Φ.symm q ∈ C.nodeSet ↔ q ∈ C'.nodeSet := fun q => by
    rw [← hΦn, ← Φ.injective.mem_set_image (s := C.nodeSet), Φ.apply_symm_apply]
  have hΨm : ∀ p, Ψ p ∈ D'.nodeSet ↔ p ∈ D.nodeSet := fun p => by
    rw [← hΨn, Ψ.injective.mem_set_image]
  let F : C(D.Glued, C.Glued) :=
    (Φ.symm : C(C'.Glued, C.Glued)).comp (f.comp (Ψ : C(D.Glued, D'.Glued)))
  have hF : ∀ p, F p = Φ.symm (f (Ψ p)) := fun _ => rfl
  refine ⟨F, Φ.symm.surjective.comp (hf₁.comp Ψ.surjective), fun i => ?_, fun p hp => ?_,
    ?_, fun p hp => ?_, e.toEquiv ⁻¹' U, d.toEquiv.symm ∘ h ∘ e.toEquiv,
    hU.preimage e.mdifferentiable_toFun.continuous, fun x hx => hKU (mem_image_of_mem _ hx),
    ?_, fun x hx => ?_, ?_⟩
  · rw [hF, hΨ, Φ.symm_apply_eq, hΦ]
    change f (D'.toGlued (d.toEquiv (D.mark i))) = C'.toGlued (e.toEquiv (C.mark i))
    rw [← hdm, hf₂, hem]
  · rw [hF, hΦm]
    exact hf₃ ((hΨm p).2 hp)
  · intro a ha b hb hab
    refine Ψ.injective (hf₄ (fun hn => ha ((hΦm _).2 hn)) (fun hn => hb ((hΦm _).2 hn)) ?_)
    exact Φ.symm.injective hab
  · have hpre : F ⁻¹' {p} = Ψ.symm '' (f ⁻¹' {Φ p}) := by
      ext q
      rw [Ψ.symm.image_eq_preimage_symm]
      simp [hF, Φ.symm_apply_eq]
    rcases hf₅ (Φ p) (hΦn.subset (mem_image_of_mem _ hp)) with ⟨q, hq, hfq⟩ | ⟨c, hc, hcd, hfc⟩
    · refine Or.inl ⟨Ψ.symm q, (hΨm _).1 (by rwa [Ψ.apply_symm_apply]), ?_⟩
      rw [hpre, hfq, image_singleton]
    · refine Or.inr ⟨(Ψ.symm : C(D'.Glued, D.Glued)).comp c, Ψ.symm.injective.comp hc,
        disjoint_left.2 ?_, ?_⟩
      · rintro _ ⟨u, rfl⟩ hn
        exact disjoint_left.1 hcd (mem_range_self u)
          (by simpa using (hΨm (Ψ.symm (c u))).2 hn)
      · rw [hpre, hfc, ← range_comp]
        rfl
  · exact (contMDiff_real_of_mdifferentiable d.mdifferentiable_invFun).comp_contMDiffOn
      (hh.comp (contMDiff_real_of_mdifferentiable e.mdifferentiable_toFun).contMDiffOn
        fun x hx => hx)
  · rw [hF, hΨ, Φ.symm_apply_eq, hΦ]
    change f (D'.toGlued (d.toEquiv (d.toEquiv.symm (h (e.toEquiv x))))) = _
    rw [d.toEquiv.apply_symm_apply]
    exact hfh _ hx
  · have dh : ∀ x ∈ K, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h (e.toEquiv x) := fun x hx =>
      (hh.contMDiffAt (hU.mem_nhds (hKU (mem_image_of_mem _ hx)))).mdifferentiableAt one_ne_zero
    have de : ∀ x, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.toEquiv x := fun x =>
      (contMDiff_real_of_mdifferentiable e.mdifferentiable_toFun x).mdifferentiableAt one_ne_zero
    have h1 : HasDilatationLE (h ∘ e.toEquiv) K ε := by
      simpa using HasDilatationLE.comp (ε := 0) hdil (hasDilatationLE_of_isOpenEmbedding
        e.mdifferentiable_toFun (biholHomeomorph e).isOpenEmbedding K le_rfl)
        (fun x _ => de x) dh (by simp)
    have h2 : HasDilatationLE (d.toEquiv.symm ∘ h ∘ e.toEquiv) K ε := by
      simpa using HasDilatationLE.comp (δ := 0) (hasDilatationLE_of_isOpenEmbedding
        d.mdifferentiable_invFun (biholHomeomorph d).symm.isOpenEmbedding _ le_rfl) h1
        (fun x hx => (dh x hx).comp x (de x))
        (fun x _ => (contMDiff_real_of_mdifferentiable d.mdifferentiable_invFun _
          ).mdifferentiableAt one_ne_zero) (by simp)
    exact h2

end StableMappingClass.Moduli
