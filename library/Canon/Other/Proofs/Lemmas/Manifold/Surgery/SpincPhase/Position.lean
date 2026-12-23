import Canon.Other.Proofs.Lemmas.Manifold.Loop.Avoidance
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DualPresentation.Position
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.FieldTransfer
import Canon.Other.Proofs.Lemmas.Topology.ClosedCurveClasses
import Canon.Other.Proofs.Lemmas.Topology.ClosedCurveProduct
import Canon.Other.Proofs.Manifold.Surgery.SpincPhase

/-!
# Two presentations with charges in general position

Of two surgery presentations of one manifold with charges of one field, the second is followed by
a diffeomorphism isotopic to the identity so that the points added to space agree, its new cores
and its circles of zeros miss those of the first, and the two fields are homotopic off the common
point. The lifts of a class on the meridians are kept.

## Main results

* `Canon.exists_positioned_presentation`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon

open SphereThree

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M}

/-- The point over infinity is off the new cores and off the images of curves in space. -/
lemma Link.IsSurgeryGluing.apply_ne_northPole {L : Link}
    {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
    {σ : Fin L.numComponents → ℝ × ℂ → M} (g : L.IsSurgeryGluing o τ ψ σ) :
    (∀ i t, σ i (t, 0) ≠ ψ northPole) ∧
      ∀ x ∉ L.image, ψ (toSphereThree x) ≠ ψ northPole := by
  refine ⟨fun i t e => g.core_notMem i t ⟨northPole, L.northPole_notMem_sphereImage, e.symm⟩,
    fun x hx e => toSphereThree_ne_northPole x (g.exterior_injective ?_
      L.northPole_notMem_sphereImage e)⟩
  rintro ⟨y, hy, hyx⟩
  exact hx (toSphereThree_injective hyx ▸ hy)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The class of a loop is kept by the end of an isotopy from the identity. -/
lemma loopHomologyClass_comp_of_isIsotopicToIdIn {U : Set M} {φ : M → M}
    (hφ : IsIsotopicToIdIn (𝓡 3) U φ) (γ γ' : C(Circle, M)) (h : ∀ z, γ' z = φ (γ z)) :
    loopHomologyClass γ' = loopHomologyClass γ := by
  obtain ⟨Φ, hΦ, -, hΦ0, hΦ1, -⟩ := hφ
  let H : ContinuousMap.Homotopy γ γ' :=
    { toFun := fun p => Φ (p.1 : ℝ) (γ p.2)
      continuous_toFun := hΦ.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk (γ.continuous.comp continuous_snd))
      map_zero_left := fun z => by simpa using hΦ0 (γ z)
      map_one_left := fun z => by simpa [h] using congrFun hΦ1 (γ z) }
  rw [← closedCurveClass_eq_loopHomologyClass, ← closedCurveClass_eq_loopHomologyClass,
    closedCurveClass_eq_of_homotopic ⟨H⟩]

/-- The second of two presentations with charges of one field can be moved into general position
to the first. -/
theorem exists_positioned_presentation [ConnectedSpace M] {F F' : SpatialFramedLink}
    {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
    {σ : Fin F.numComponents → ℝ × ℂ → M} {τ' : Fin F'.numComponents → ℝ × ℂ → E3}
    {ψ' : SphereThree → M} {σ' : Fin F'.numComponents → ℝ × ℂ → M}
    (g : F.toLink.IsSurgeryGluing o τ ψ σ) (g' : F'.toLink.IsSurgeryGluing o τ' ψ' σ')
    {u v v' : NonsingularVectorField 3 M} {w w' : ∀ x : M, TangentSpace (𝓡 3) x} {C C' : Link}
    (hv : u.IsHomologous v) (hv' : u.IsHomologous v')
    (hc : F.toLink.IsChargeField τ ψ σ v w C) (hc' : F'.toLink.IsChargeField τ' ψ' σ' v' w' C')
    (c : singularHomology 1 M →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ∃ (ψ₁ : SphereThree → M) (σ₁ : Fin F'.numComponents → ℝ × ℂ → M)
      (v₁ : NonsingularVectorField 3 M) (w₁ : ∀ x : M, TangentSpace (𝓡 3) x),
      F'.toLink.IsSurgeryGluing o τ' ψ₁ σ₁ ∧ F'.toLink.IsChargeField τ' ψ₁ σ₁ v₁ w₁ C' ∧
      ψ₁ northPole = ψ northPole ∧
      AreHomotopicOn {ψ northPole}ᶜ v₁.toFun v.toFun ∧
      (∀ i t, σ₁ i (t, 0) ∉ tubeCores σ ∧ ∀ j s, σ₁ i (t, 0) ≠ ψ (toSphereThree (C.curve j s))) ∧
      (∀ l t, ψ₁ (toSphereThree (C'.curve l t)) ∉ tubeCores σ ∧
        ∀ j s, ψ₁ (toSphereThree (C'.curve l t)) ≠ ψ (toSphereThree (C.curve j s))) ∧
      ∀ a, F'.IsMeridianLift ψ' c a → F'.IsMeridianLift ψ₁ c a := by
  have := g.t2Space
  set p := ψ northPole
  -- the added points agree
  obtain ⟨g₁, hg₁, hg₁p⟩ := exists_isIsotopicToIdIn_apply_eq (n := 3) (U := (univ : Set M))
    isOpen_univ isPreconnected_univ (mem_univ (ψ' northPole)) (mem_univ p)
  -- the curves to be missed
  let k : Fin F.numComponents ⊕ Fin C.numComponents → ℝ → M :=
    Sum.elim (fun i t => σ i (t, 0)) fun j t => ψ (toSphereThree (C.curve j t))
  have hk : ∀ a, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k a) := by
    rintro (i | j) t
    · exact (g.solid_localDiffeomorph i _).contMDiffAt.comp t
        (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt
    · exact ((g.isLocalDiffeomorphAt_exterior (hc.2.2.2.1 j t)).contMDiffAt).comp t
        (C.smooth j).contMDiff.contMDiffAt
  have hkp : ∀ a, Periodic (k a) 1 := by
    rintro (i | j) t
    · exact g.solid_periodic i t 0
    · exact congrArg (fun x => ψ (toSphereThree x)) (C.periodic j t)
  let c' : Fin F'.numComponents ⊕ Fin C'.numComponents → ℝ → M :=
    fun a t => g₁ (Sum.elim (fun i t => σ' i (t, 0))
      (fun j t => ψ' (toSphereThree (C'.curve j t))) a t)
  have hc's : ∀ a, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (c' a) := by
    rintro (i | j)
    · exact hg₁.contMDiff.comp fun t => (g'.solid_localDiffeomorph i _).contMDiffAt.comp t
        (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt
    · exact hg₁.contMDiff.comp fun t =>
        ((g'.isLocalDiffeomorphAt_exterior (hc'.2.2.2.1 j t)).contMDiffAt).comp t
          (C'.smooth j).contMDiff.contMDiffAt
  have hc'p : ∀ a, Periodic (c' a) 1 := by
    rintro (i | j) t
    · exact congrArg g₁ (g'.solid_periodic i t 0)
    · exact congrArg (fun x => g₁ (ψ' (toSphereThree x))) (C'.periodic j t)
  have hK : IsCompact (⋃ a, range (k a)) :=
    isCompact_iUnion fun a => (hkp a).compact_of_continuous one_ne_zero (hk a).continuous
  have hKp : (⋃ a, range (k a)) ⊆ ({p}ᶜ : Set M) := by
    refine iUnion_subset fun a => range_subset_iff.2 fun t => mem_compl_singleton_iff.2 ?_
    rcases a with i | j
    · exact g.apply_ne_northPole.1 i t
    · exact g.apply_ne_northPole.2 _ (hc.2.2.2.1 j t)
  obtain ⟨g₂, hg₂, hdis⟩ := exists_isIsotopicToIdIn_disjoint_periodic hK.isClosed hk subset_rfl
    isOpen_compl_singleton hKp hc's hc'p
  have hφi : IsIsotopicToIdIn (𝓡 3) univ (g₂ ∘ g₁) := (hg₂.mono (subset_univ _)).comp hg₁
  obtain ⟨φ, hφ⟩ := hφi.exists_diffeomorph
  rw [← hφ] at hφi
  have hφo : IsOrientationPreserving o o φ := hφi.isCompactlyIsotopicToId.isOrientationPreserving
  have hmiss : ∀ a t b s, g₂ (c' a t) ≠ k b s := fun a t b s e =>
    (hdis a).le_bot ⟨⟨c' a t, mem_range_self t, rfl⟩, mem_iUnion.2 ⟨b, s, e.symm⟩⟩
  have hφp : φ (ψ' northPole) = p := by
    rw [hφ, comp_apply, hg₁p]
    exact hg₂.apply_of_notMem fun h => h rfl
  refine ⟨φ ∘ ψ', fun i => φ ∘ σ' i, v'.map φ, pushforwardField φ w',
    g'.postcomp_diffeomorph φ hφo, hc'.map g' φ, hφp, ?_, fun i t => ?_, fun l t => ?_,
    fun a ha i γ γ₁ hγ hγ₁ => ?_⟩
  · exact ((((areHomotopicOn_map hφi v').symm).mono (subset_univ _)).trans
      (hv'.areHomotopicOn p).symm).trans (hv.areHomotopicOn p)
  · have h := hmiss (.inl i) t
    refine ⟨fun hm => ?_, fun j s e => h (.inr j) s ((congrFun hφ _).symm.trans e)⟩
    obtain ⟨j, s, hs⟩ := mem_iUnion.1 hm
    exact h (.inl j) s ((congrFun hφ _).symm.trans hs.symm)
  · have h := hmiss (.inr l) t
    refine ⟨fun hm => ?_, fun j s e => h (.inr j) s ((congrFun hφ _).symm.trans e)⟩
    obtain ⟨j, s, hs⟩ := mem_iUnion.1 hm
    exact h (.inl j) s ((congrFun hφ _).symm.trans hs.symm)
  · let γ' : C(Circle, M) :=
      ⟨fun z => φ.symm (γ₁ z), φ.symm.contMDiff.continuous.comp γ₁.continuous⟩
    have h' : ∀ z, γ' z = ψ' (toSphereThree (γ z)) := fun z => by
      show φ.symm (γ₁ z) = _
      rw [hγ₁ z]
      exact φ.symm_apply_apply _
    rw [ha i γ γ' hγ h', loopHomologyClass_comp_of_isIsotopicToIdIn hφi γ' γ₁ fun z =>
      (φ.apply_symm_apply _).symm]

end Canon

end
