import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MovedExtension
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeParity
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Closed
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FlatUnknotIndex
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingFramedSurgery

/-!
# Space as coordinates on a surgery

Off the new cores and the added point a surgery has space as coordinates. Two gluings of one
manifold give coordinates that differ by a map of positive determinant, and vectors read in the
one are carried to those read in the other by its derivative.

## Main definitions

* `Canon.exteriorDomain`, `Canon.Link.IsSurgeryGluing.exteriorCoord`

## Main results

* `Canon.Link.IsSurgeryGluing.det_fderiv_transition_pos`
* `Canon.Link.IsSurgeryGluing.pullVector_transition`
* `Canon.Link.IsSurgeryGluing.continuous_differential_exteriorCoord`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

open SphereThree

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M}

/-- The manifold less the cores of some tubes and the image of infinity. -/
def exteriorDomain {n : ℕ} (ψ : SphereThree → M) (σ : Fin n → ℝ × ℂ → M) : Set M :=
  (insert (ψ northPole) (tubeCores σ))ᶜ

namespace Link.IsSurgeryGluing

variable {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- The coordinates that the exterior map gives off the new cores and the added point. -/
def exteriorCoord (g : L.IsSurgeryGluing o τ ψ σ) : M → E3 :=
  ofSphereThree ∘ g.exists_exteriorInverse.choose

lemma isOpen_exteriorDomain (g : L.IsSurgeryGluing o τ ψ σ) : IsOpen (exteriorDomain ψ σ) := by
  have := g.t2Space
  rw [exteriorDomain, insert_eq, compl_union]
  exact isOpen_compl_singleton.inter g.isSurgeryExchange.target_tubes.isOpen_compl_tubeCores

lemma toSphereThree_notMem (x : E3) (hx : x ∉ L.image) : toSphereThree x ∉ L.sphereImage :=
  fun h => hx (toSphereThree_injective.mem_set_image.1 h)

lemma apply_mem_exteriorDomain (g : L.IsSurgeryGluing o τ ψ σ) {x : E3} (hx : x ∉ L.image) :
    ψ (toSphereThree x) ∈ exteriorDomain ψ σ := by
  rintro (h | h)
  · exact toSphereThree_ne_northPole x
      (g.exterior_injective (toSphereThree_notMem x hx) L.northPole_notMem_sphereImage h)
  · obtain ⟨i, t, ht⟩ := mem_iUnion.1 h
    exact g.core_notMem i t ⟨_, toSphereThree_notMem x hx, ht.symm⟩

lemma exteriorCoord_apply (g : L.IsSurgeryGluing o τ ψ σ) {x : E3} (hx : x ∉ L.image) :
    g.exteriorCoord (ψ (toSphereThree x)) = x := by
  rw [exteriorCoord, comp_apply, g.exists_exteriorInverse.choose_spec.1 _
    (toSphereThree_notMem x hx), ofSphereThree_toSphereThree]

lemma exteriorCoord_spec (g : L.IsSurgeryGluing o τ ψ σ) {q : M} (hq : q ∈ exteriorDomain ψ σ) :
    g.exteriorCoord q ∉ L.image ∧ ψ (toSphereThree (g.exteriorCoord q)) = q ∧
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g.exteriorCoord q ∧
        PreservesOrientationAt o (standardOrientation 3) g.exteriorCoord q := by
  set φ := g.exists_exteriorInverse.choose
  obtain ⟨h1, h2, h3, h4⟩ :=
    g.exists_exteriorInverse.choose_spec.2 q fun h => hq (mem_insert_of_mem _ h)
  have hne : φ q ≠ northPole := fun e => hq (mem_insert_iff.2 (.inl (by rw [← e, h2])))
  obtain ⟨h5, h6⟩ := isLocalDiffeomorphAt_ofSphereThree hne
  refine ⟨fun hm => h1 ⟨_, hm, toSphereThree_ofSphereThree hne⟩, ?_, h3.comp _ _ h5,
    h6.comp h4 (h5.mdifferentiableAt (by simp)) (h3.mdifferentiableAt (by simp))⟩
  show ψ (toSphereThree (ofSphereThree (φ q))) = q
  rw [toSphereThree_ofSphereThree hne, h2]

lemma preservesOrientationAt_exterior_comp (g : L.IsSurgeryGluing o τ ψ σ) {x : E3}
    (hx : x ∉ L.image) :
    PreservesOrientationAt (standardOrientation 3) o (ψ ∘ toSphereThree) x :=
  (g.preservesOrientationAt_exterior (toSphereThree_notMem x hx) L.isClosed_sphereImage).comp
    (preservesOrientationAt_toSphereThree x)
    ((g.exterior_localDiffeomorph _ (toSphereThree_notMem x hx)).mdifferentiableAt (by simp))
    ((CircleSurgery.isLocalDiffeomorphAt_toSphereThree x).mdifferentiableAt (by simp))

/-- The differential of the coordinates inverts that of the exterior map. -/
lemma pullVector_eq_differential (g : L.IsSurgeryGluing o τ ψ σ)
    (s : ∀ q : M, TangentSpace (𝓡 3) q) {x : E3} (hx : x ∉ L.image) :
    pullVector (ψ ∘ toSphereThree) s x =
      differential (𝓡 3) (𝓡 3) g.exteriorCoord (ψ (toSphereThree x)) (s (ψ (toSphereThree x))) := by
  have hf := g.isLocalDiffeomorphAt_exterior hx
  have hc := (g.exteriorCoord_spec (g.apply_mem_exteriorDomain hx)).2.2.1
  have e : g.exteriorCoord ∘ ψ ∘ toSphereThree =ᶠ[𝓝 x] id :=
    (L.isCompact_image.isClosed.isOpen_compl.eventually_mem hx).mono fun y hy =>
      g.exteriorCoord_apply hy
  have hone : differential (𝓡 3) (𝓡 3) (g.exteriorCoord ∘ ψ ∘ toSphereThree) x =
      ContinuousLinearMap.id ℝ E3 := e.mfderiv_eq.trans mfderiv_id
  have hcomp := differential_comp (I := 𝓡 3) (J := 𝓡 3) (K := 𝓡 3) (g := g.exteriorCoord)
    (f := ψ ∘ toSphereThree) (hc.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  have h := DFunLike.congr_fun (hone.symm.trans hcomp) (pullVector (ψ ∘ toSphereThree) s x)
  rw [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    differential_pullVector hf] at h
  exact h

/-- Vectors at moving points are read continuously in the coordinates. -/
lemma continuous_differential_exteriorCoord (g : L.IsSurgeryGluing o τ ψ σ) {α : Type*}
    [TopologicalSpace α] {f : α → TangentBundle (𝓡 3) M} (hf : Continuous f)
    (hm : ∀ a, (f a).proj ∈ exteriorDomain ψ σ) :
    Continuous fun a => differential (𝓡 3) (𝓡 3) g.exteriorCoord (f a).proj (f a).2 := by
  have hO := g.isOpen_exteriorDomain
  have hd : ContMDiffOn (𝓡 3) (𝓡 3) ∞ g.exteriorCoord (exteriorDomain ψ σ) := fun q hq =>
    ((g.exteriorCoord_spec hq).2.2.1).contMDiffAt.contMDiffWithinAt
  have ht := hd.continuousOn_tangentMapWithin (by simp) hO.uniqueMDiffOn
  have hc := continuous_snd.comp ((tangentBundleModelSpaceHomeomorph (𝓡 3)).continuous.comp
    (ht.comp_continuous hf hm))
  refine hc.congr fun a => ?_
  show (mfderivWithin (𝓡 3) (𝓡 3) g.exteriorCoord (exteriorDomain ψ σ) (f a).proj (f a).2 : E3) = _
  rw [mfderivWithin_of_isOpen hO (hm a)]
  rfl

variable {L' : Link} {τ' : Fin L'.numComponents → ℝ × ℂ → E3} {ψ' : SphereThree → M}
  {σ' : Fin L'.numComponents → ℝ × ℂ → M}

/-- The change of coordinates of two gluings is a map of positive determinant. -/
theorem det_fderiv_transition_pos (g : L.IsSurgeryGluing o τ ψ σ)
    (g' : L'.IsSurgeryGluing o τ' ψ' σ') {x : E3} (hx : x ∉ L.image)
    (hm : ψ (toSphereThree x) ∈ exteriorDomain ψ' σ') :
    DifferentiableAt ℝ (g'.exteriorCoord ∘ ψ ∘ toSphereThree) x ∧
      0 < LinearMap.det
        (fderiv ℝ (g'.exteriorCoord ∘ ψ ∘ toSphereThree) x : E3 →ₗ[ℝ] E3) := by
  obtain ⟨-, -, h3, h4⟩ := g'.exteriorCoord_spec hm
  have hf := g.isLocalDiffeomorphAt_exterior hx
  refine ⟨mdifferentiableAt_iff_differentiableAt.1
    ((hf.comp _ _ h3).mdifferentiableAt (by simp)), ?_⟩
  have h := (preservesOrientation_self_iff_det_pos _ _).1
    (h4.comp (f := ψ ∘ toSphereThree) (g.preservesOrientationAt_exterior_comp hx)
      (h3.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)))
  rwa [differential, mfderiv_eq_fderiv] at h

/-- Vectors read in one gluing are carried to those read in the other. -/
theorem pullVector_transition (g : L.IsSurgeryGluing o τ ψ σ)
    (g' : L'.IsSurgeryGluing o τ' ψ' σ') (s : ∀ q : M, TangentSpace (𝓡 3) q) {x : E3}
    (hx : x ∉ L.image) (hm : ψ (toSphereThree x) ∈ exteriorDomain ψ' σ') :
    fderiv ℝ (g'.exteriorCoord ∘ ψ ∘ toSphereThree) x (pullVector (ψ ∘ toSphereThree) s x) =
      pullVector (ψ' ∘ toSphereThree) s (g'.exteriorCoord (ψ (toSphereThree x))) := by
  obtain ⟨h1, h2, h3, -⟩ := g'.exteriorCoord_spec hm
  have hf := g.isLocalDiffeomorphAt_exterior hx
  rw [g'.pullVector_eq_differential s h1, h2]
  have hcomp := differential_comp (I := 𝓡 3) (J := 𝓡 3) (K := 𝓡 3) (g := g'.exteriorCoord)
    (f := ψ ∘ toSphereThree) (h3.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  have he : fderiv ℝ (g'.exteriorCoord ∘ ψ ∘ toSphereThree) x =
      differential (𝓡 3) (𝓡 3) (g'.exteriorCoord ∘ ψ ∘ toSphereThree) x := by
    rw [differential, mfderiv_eq_fderiv]
  rw [he, hcomp, ContinuousLinearMap.comp_apply, differential_pullVector hf]
  rfl

end Link.IsSurgeryGluing

end Canon

end
