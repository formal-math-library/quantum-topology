/-
An embedded surface with one boundary circle in a surface with one boundary circle is a gluing.
-/
import Canon.Bridge.Proofs.Surface.CappingModel
import Canon.Lemmas.StableMappingClass.Gluing.Bicollar
import Canon.Lemmas.StableMappingClass.Gluing.ComplConnected
import Canon.Lemmas.StableMappingClass.Gluing.GluedCircle
import Canon.Lemmas.StableMappingClass.Gluing.HeightFunction
import Canon.Lemmas.StableMappingClass.SeparatingCurve.CappedSides
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Surface.TypeGenus
import Canon.Lemmas.Surface.TypeUnion
import Canon.Manifold.Orientation.ModelChange
import Canon.StableMappingClass.Stability

/-!
# The complement of an embedded surface with one boundary circle

Let `e : S → X` be an orientation-preserving closed embedding of a surface of type `(g, 1, 0)`
off the boundary of a surface of type `(h, 1, 0)`.

Route: the complement is connected (`StableMappingClass.isConnected_compl_range`).  After capping
`X`, a height function of the image (`StableMappingClass.exists_heightFunction`) exhibits the
closure of the complement as a sublevel set with connected
level, so it has type `(k, 1, 0)`; giving back the disc makes this `(k, 2, 0)`, and the union of
the two sides gives `h = g + k`.

## Main results

* `StableMappingClass.exists_isOfType_closure_compl`: its type in a closed surface.
* `StableMappingClass.exists_isGluingOn_of_one_circle`: the embedding is a gluing.
-/

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

open Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] [T2Space X] [CompactSpace X]
  {o' : Manifold.Orientation (𝓡∂ 2) X} {e : S → X}

/-- **The complement in a closed surface has one boundary circle.** -/
theorem exists_isOfType_closure_compl [ConnectedSpace X] [BoundarylessManifold (𝓡∂ 2) X]
    [Nonempty S] (hcl : IsClosedEmbedding e) (hes : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ e)
    (heo : o.Preserves o' e) (c : C(Circle, S)) (hci : Injective c)
    (hc : range c = (𝓡∂ 2).boundary S) :
    ∃ k : ℕ, IsOfType ↥(closure (range e)ᶜ) k 1 0 := by
  have hd : Disjoint (range e) ((𝓡∂ 2).boundary X) := by
    rw [(ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡∂ 2))]
    exact disjoint_empty _
  obtain ⟨f, hfs, hzero, -, hle, hreg⟩ := exists_heightFunction hcl hes heo hd
  obtain ⟨k, hk⟩ := FiniteOrderSimple.exists_isOfType_sublevel o' hfs hreg
    (hle ▸ (isConnected_compl_range hcl hes heo hd c hci hc).closure)
    (by rw [hzero, ← hc, ← range_comp]; exact isConnected_range (hes.continuous.comp
      c.continuous))
  exact ⟨k, hk.of_homeomorph (Homeomorph.setCongr hle)⟩

/-- **An embedded surface with one circle is a gluing.**  The surface glued on has two boundary
circles, and the genera add up. -/
theorem exists_isGluingOn_of_one_circle {g h : ℕ} (hS : IsOfType S g 1 0) (hX : IsOfType X h 1 0)
    (hcl : IsClosedEmbedding e) (hes : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ e) (heo : o.Preserves o' e)
    (hd : Disjoint (range e) ((𝓡∂ 2).boundary X)) (c : C(Circle, S)) (hci : Injective c)
    (hc : range c = (𝓡∂ 2).boundary S) :
    ∃ k, h = g + k ∧ IsGluingOn o o' e k 2 := by
  classical
  have : ConnectedSpace S := hS.connectedSpace
  -- capping
  obtain ⟨std⟩ := nonempty_homeomorph_closedModel_standard h
  have : ConnectedSpace (Canon.HandlebodyProfile.Surface h) :=
    have : ConnectedSpace ↥(standard h) :=
      (isOfType_of_homeomorph_standard (Homeomorph.refl ↥(standard h))).connectedSpace
    std.symm.surjective.connectedSpace std.symm.continuous
  obtain ⟨p₀⟩ : Nonempty (Canon.HandlebodyProfile.Surface h) := inferInstance
  obtain ⟨ι, d, hιs, hιi, hιb, hιo, hdi, -, hιr, hιbd⟩ :=
    QuantumRep.exists_capping_closedModel o' hX (fun _ => p₀)
      (fun a b _ => Subsingleton.elim a b) (fun _ => univ) fun _ => ⟨isOpen_univ, mem_univ _⟩
  let M := Manifold.OverHalfSpace 2 (Canon.HandlebodyProfile.Surface h)
  let T := Manifold.OverHalfSpace.diffeomorph 2 (Canon.HandlebodyProfile.Surface h) ∞
  have : CompactSpace M := T.toHomeomorph.compactSpace
  have : ConnectedSpace M := T.surjective.connectedSpace T.continuous
  have : T2Space M := T.toHomeomorph.t2Space
  let oM : Manifold.Orientation (𝓡∂ 2) M :=
    Manifold.OverHalfSpace.orientation 2 (QuantumRep.closedModelOrientation h)
  let ι' : X → M := T ∘ ι
  have hι'i : Injective ι' := T.injective.comp hιi
  have hι's : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ι' := T.contMDiff.comp hιs
  have hι'o : o'.Preserves oM ι' := fun x =>
    (Manifold.ModelChange.preservesAt_equiv_comp_iff _ _
      (hιs.mdifferentiable (by simp) x)).2 (hιo x)
  have hι' : IsClosedEmbedding ι' := hι's.continuous.isClosedEmbedding hι'i
  let d' : EuclideanSpace ℝ (Fin 2) → M := T ∘ d 0
  have hd' : IsOpenEmbedding d' := T.toHomeomorph.isOpenEmbedding.comp
    (.of_continuous_injective_isOpenMap (hdi 0).1.continuous (hdi 0).2.1
      (IsLocalDiffeomorph.isOpenMap fun z => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv
        (n := ∞) (by simp) BoundarylessManifold.isInteriorPoint
        (Eventually.of_forall fun y => (hdi 0).1 y) ((hdi 0).2.2.1 z)))
  have hone : ∀ s : Set (EuclideanSpace ℝ (Fin 2)), (⋃ i : Fin 1, d i '' s) = d 0 '' s :=
    fun s => by ext; simp [Fin.exists_fin_one]
  have hι'r : range ι' = (d' '' ball 0 1)ᶜ := by
    rw [range_comp, hιr, hone, Set.image_compl_eq (show Bijective (T : _ → M) from T.bijective),
      ← image_comp]
  -- the two sides in the closed surface
  have he₁o : o.Preserves oM (ι' ∘ e) := fun x =>
    (hι'o (e x)).comp (heo x) (hι's.mdifferentiable (by simp) _)
      (hes.mdifferentiable (by simp) x)
  have hcl₁ := hι'.comp hcl
  have hes₁ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (ι' ∘ e) := hι's.comp hes
  obtain ⟨k, hk⟩ := exists_isOfType_closure_compl hcl₁ hes₁ he₁o c hci hc
  have hd₁ : Disjoint (range (ι' ∘ e)) ((𝓡∂ 2).boundary M) := by
    rw [(ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡∂ 2))]
    exact disjoint_empty _
  have hcov : range (ι' ∘ e) ∪ closure (range (ι' ∘ e))ᶜ = univ :=
    eq_univ_of_forall fun y => (em (y ∈ range (ι' ∘ e))).imp id fun h => subset_closure h
  have hdA : d' '' closedBall 0 1 ⊆ (range (ι' ∘ e))ᶜ := by
    rintro _ ⟨v, hv, rfl⟩ ⟨s, hs⟩
    rw [← ball_union_sphere] at hv
    rcases hv with hv | hv
    · exact (hι'r.subset (mem_range_self (e s))) ⟨v, hv, hs.symm⟩
    · have hb : ι (e s) ∈ ι '' (𝓡∂ 2).boundary X := by
        rw [hιbd, hone]
        exact ⟨v, hv, (T.injective hs).symm⟩
      exact disjoint_left.1 hd (mem_range_self s) (hιi.mem_set_image.1 hb)
  have hpre : ι' ⁻¹' closure (range (ι' ∘ e))ᶜ = closure (range e)ᶜ := by
    rw [closure_compl_range_eq_union hcl₁ hes₁ he₁o hd₁,
      closure_compl_range_eq_union hcl hes heo hd, preimage_union, preimage_compl, range_comp ι' e,
      image_comp ι' e, preimage_image_eq _ hι'i, preimage_image_eq _ hι'i]
  have hB := (isOfType_preimage_of_cap hι'.isEmbedding hd' hι'r hcl₁.isClosed_range hcov hdA
    (hS.of_homeomorph hcl₁.isEmbedding.toHomeomorph) hk).2.1.of_homeomorph
      (Homeomorph.setCongr hpre)
  refine ⟨k, ?_, isGluingOn_of_disjoint hcl hes heo (hc ▸ isConnected_range c.continuous) hd hB⟩
  -- the genera
  have hb : ∀ z, c z ∈ (𝓡∂ 2).boundary S := fun z => hc.subset (mem_range_self z)
  have hK : range e ∩ closure (range e)ᶜ = range fun z => e (c z) := by
    rw [range_inter_closure_compl hcl hes heo hd, ← hc, ← range_comp]
    rfl
  have hU := IsOfType.union_of_inter_eq_range (hS.of_homeomorph hcl.isEmbedding.toHomeomorph) hB
    (hes.continuous.comp c.continuous) (hcl.injective.comp hci) hK
    (fun ⟨x, hx⟩ hxc => by
      obtain ⟨z, rfl⟩ := hxc
      exact (not_isPlanarAt_sides hcl hes heo hd (hb z)).1)
    (fun ⟨x, hx⟩ hxc => by
      obtain ⟨z, rfl⟩ := hxc
      exact (not_isPlanarAt_sides hcl hes heo hd (hb z)).2 hx)
  exact hX.genus_unique (hU.of_homeomorph ((Homeomorph.setCongr (eq_univ_of_forall fun y =>
    (em (y ∈ range e)).imp id fun h => subset_closure h)).trans (Homeomorph.Set.univ X)))

end StableMappingClass
