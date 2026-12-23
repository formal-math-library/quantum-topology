import Canon.Other.Proofs.Lemmas.Manifold.Link.LinkingCocycle
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MovedExtension
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Chains

/-!
# Linking cocycles off the cores of a surgery

A surgery gluing carries the complement of the link onto the complement of the new cores, so the
linking cocycles of the link give integral one-cocycles there.

## Main definitions

* `Canon.Link.IsSurgeryGluing.exteriorHomeomorph`
* `Canon.Link.IsSurgeryGluing.coresLinkingCocycle`

## Main results

* `Canon.Link.IsSurgeryGluing.coresLinkingCocycle_eq_linkingNumber`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon.Link.IsSurgeryGluing

open SphereThree

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {L : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

theorem exists_exteriorHomeomorph (g : L.IsSurgeryGluing o τ ψ σ) :
    ∃ e : ↥(L.sphereImage)ᶜ ≃ₜ ↥(tubeCores σ)ᶜ, ∀ q, (e q : M) = ψ q := by
  obtain ⟨φ, hφψ, hφ⟩ := g.exists_exteriorInverse
  have hmem : ∀ q : ↥(L.sphereImage)ᶜ, ψ q ∈ (tubeCores σ)ᶜ := fun q => by
    rw [← g.isSurgeryExchange.image_compl, g.tubes.tubeCores_toSphereThree]
    exact mem_image_of_mem ψ q.2
  exact ⟨{ toFun := fun q => ⟨ψ q, hmem q⟩
           invFun := fun x => ⟨φ x, (hφ _ x.2).1⟩
           left_inv := fun q => Subtype.ext (hφψ _ q.2)
           right_inv := fun x => Subtype.ext (hφ _ x.2).2.1
           continuous_toFun := g.exteriorMap.continuous.subtype_mk _
           continuous_invFun := Continuous.subtype_mk (continuous_iff_continuousAt.2 fun x =>
             (hφ _ x.2).2.2.1.contMDiffAt.continuousAt.comp
               continuous_subtype_val.continuousAt) _ }, fun _ => rfl⟩

/-- The exterior map of a surgery gluing as a homeomorphism onto the complement of the cores. -/
def exteriorHomeomorph (g : L.IsSurgeryGluing o τ ψ σ) :
    ↥(L.sphereImage)ᶜ ≃ₜ ↥(tubeCores σ)ᶜ :=
  g.exists_exteriorHomeomorph.choose

/-- The homeomorphism is the exterior map. -/
theorem coe_exteriorHomeomorph (g : L.IsSurgeryGluing o τ ψ σ) (q : ↥(L.sphereImage)ᶜ) :
    (g.exteriorHomeomorph q : M) = ψ q :=
  g.exists_exteriorHomeomorph.choose_spec q

/-- The linking cocycle of a component, carried to the complement of the new cores. -/
def coresLinkingCocycle (g : L.IsSurgeryGluing o τ ψ σ) (i : Fin L.numComponents)
    (s : SingularSimplex ↥(tubeCores σ)ᶜ 1) : ℤ :=
  L.linkingCocycle i ((g.exteriorHomeomorph.symm : C(↥(tubeCores σ)ᶜ, ↥(L.sphereImage)ᶜ)).comp s)

variable (g : L.IsSurgeryGluing o τ ψ σ) (i : Fin L.numComponents)

/-- Its value on a chain is that of the link's cocycle on the chain carried back. -/
theorem evalChain_coresLinkingCocycle (z : singularChains ↥(tubeCores σ)ᶜ 1) :
    evalChain (g.coresLinkingCocycle i) z = evalChain (L.linkingCocycle i)
      (pushChain (g.exteriorHomeomorph.symm : C(↥(tubeCores σ)ᶜ, ↥(L.sphereImage)ᶜ)) 1 z) :=
  DFunLike.congr_fun (singularChains_addHom_ext
    (g := (evalChain (L.linkingCocycle i)).comp
      (pushChain (g.exteriorHomeomorph.symm : C(↥(tubeCores σ)ᶜ, ↥(L.sphereImage)ᶜ)) 1))
    fun s => by
      rw [AddMonoidHom.comp_apply, pushChain_toChain, evalChain_toChain, evalChain_toChain]
      rfl) z

/-- It vanishes on boundaries. -/
theorem evalChain_coresLinkingCocycle_boundary (w : singularChains ↥(tubeCores σ)ᶜ 2) :
    evalChain (g.coresLinkingCocycle i) (singularBoundary _ 1 w) = 0 := by
  rw [evalChain_coresLinkingCocycle, pushChain_singularBoundary, evalChain_linkingCocycle_boundary]

variable {a b c : ↥(tubeCores σ)ᶜ}

/-- On a path it is the link's cocycle on the path carried back. -/
theorem coresLinkingCocycle_pathSimplex (p : Path a b) :
    g.coresLinkingCocycle i (Hurewicz.pathSimplex p) =
      L.linkingCocycle i (Hurewicz.pathSimplex (p.map g.exteriorHomeomorph.symm.continuous)) := rfl

/-- It adds up along concatenations. -/
theorem coresLinkingCocycle_trans (p : Path a b) (q : Path b c) :
    g.coresLinkingCocycle i (Hurewicz.pathSimplex (p.trans q)) =
      g.coresLinkingCocycle i (Hurewicz.pathSimplex p) +
        g.coresLinkingCocycle i (Hurewicz.pathSimplex q) := by
  simp only [coresLinkingCocycle_pathSimplex, Path.map_trans, linkingCocycle_trans]

/-- On the image of a smooth loop in space it is the linking number with the component. -/
theorem coresLinkingCocycle_eq_linkingNumber (γ : C(unitInterval, ↥(tubeCores σ)ᶜ))
    {δ : ℝ → EuclideanSpace ℝ (Fin 3)} (hδ : AreDisjointLoops δ (L.curve i))
    (hoff : ∀ t : unitInterval, toSphereThree (δ t) ∉ L.sphereImage)
    (hγ : ∀ t : unitInterval, (γ t : M) = ψ (toSphereThree (δ t))) :
    g.coresLinkingCocycle i (Canon.pathSimplex γ) = Canon.linkingNumber hδ :=
  L.linkingCocycle_eq_linkingNumber i
    ((g.exteriorHomeomorph.symm : C(↥(tubeCores σ)ᶜ, ↥(L.sphereImage)ᶜ)).comp γ) hδ fun t => by
      have e : γ t = g.exteriorHomeomorph ⟨toSphereThree (δ t), hoff t⟩ :=
        Subtype.ext ((hγ t).trans (g.coe_exteriorHomeomorph ⟨toSphereThree (δ t), hoff t⟩).symm)
      simp [e]

/-- Linking with the components identifies the first homology of the complement of the cores with
the free group on them. -/
def coresLinkingEquiv : singularHomology 1 ↥(tubeCores σ)ᶜ ≃+ (Fin L.numComponents → ℤ) :=
  ({ singularHomologyMap 1
      (g.exteriorHomeomorph.symm : C(↥(tubeCores σ)ᶜ, ↥(L.sphereImage)ᶜ)) with
      invFun := singularHomologyMap 1
        (g.exteriorHomeomorph : C(↥(L.sphereImage)ᶜ, ↥(tubeCores σ)ᶜ))
      left_inv := fun a => by
        show singularHomologyMap 1 _ (singularHomologyMap 1 _ a) = a
        rw [← singularHomologyMap_comp, Homeomorph.toContinuousMap_comp_symm,
          singularHomologyMap_id]
      right_inv := fun a => by
        show singularHomologyMap 1 _ (singularHomologyMap 1 _ a) = a
        rw [← singularHomologyMap_comp, Homeomorph.symm_comp_toContinuousMap,
          singularHomologyMap_id] } :
    singularHomology 1 ↥(tubeCores σ)ᶜ ≃+ singularHomology 1 ↥(L.sphereImage)ᶜ).trans L.linkingEquiv

/-- The linking vector of the class of a cycle off the cores consists of the values of the
cocycles. -/
theorem coresLinkingEquiv_cycleClass (z : singularCycles ↥(tubeCores σ)ᶜ 0) :
    g.coresLinkingEquiv (cycleClass _ 0 z) i = evalChain (g.coresLinkingCocycle i) z.1 := by
  let f : C(↥(tubeCores σ)ᶜ, ↥(L.sphereImage)ᶜ) := g.exteriorHomeomorph.symm
  have hz : pushChain f 1 z.1 ∈ singularCycles ↥(L.sphereImage)ᶜ 0 := by
    have hz0 : singularBoundary _ 0 z.1 = 0 := z.2
    show singularBoundary _ 0 (pushChain f 1 z.1) = 0
    rw [← pushChain_singularBoundary, hz0, map_zero]
  show L.linkingEquiv (singularHomologyMap 1 f (cycleClass _ 0 z)) i = _
  rw [singularHomologyMap_cycleClass f z hz, linkingEquiv_cycleClass,
    evalChain_coresLinkingCocycle]

end Canon.Link.IsSurgeryGluing

end
