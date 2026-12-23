/-
Maps out of two manifolds glued along open subsets.
-/
import Canon.Lemmas.Manifold.OpenGluing

/-!
# Maps out of a glued space

A map out of the space glued from `M` and `N` (`Manifold.OpenGluing.Space`) is a map `f` of `M`
and a map `g` of `N` with `f = g ∘ σ` on the overlap.

## Main definitions and results

* `Manifold.OpenGluing.desc`: the map with restrictions `f` and `g`.
* `Manifold.OpenGluing.contMDiff_desc`, `Manifold.OpenGluing.isLocalDiffeomorph_desc`,
  `Manifold.OpenGluing.preserves_desc`: its smoothness and orientation behaviour, from those of
  `f` and `g`.
* `Manifold.OpenGluing.contMDiff_uncurry`: smoothness of a family of maps of the glued space.
* `Manifold.OpenGluing.injective_desc`: when it is injective.
* `Manifold.OpenGluing.secondCountableTopology`, `Manifold.OpenGluing.preconnectedSpace`.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

namespace OpenGluing

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] (D : OpenGluing M N)
  {Z : Type*}

/-- The map out of the glued space with restrictions `f` to `M` and `g` to `N`. -/
def desc (f : M → Z) (g : N → Z) (p : D.Space) : Z := Sum.elim f (fun y => g y.1) p.val

/-- The restriction to `M`. -/
@[simp]
theorem desc_inl (f : M → Z) (g : N → Z) (x : M) : D.desc f g (D.inl x) = f x := rfl

/-- The restriction to `N`. -/
theorem desc_inr {f : M → Z} {g : N → Z} (h : ∀ x ∈ D.U, f x = g (D.σ x)) (y : N) :
    D.desc f g (D.inr y) = g y := by
  by_cases hy : y ∈ D.V
  · rw [D.inr_of_mem hy, desc_inl, h _ (D.τ_mem y hy), D.σ_τ y hy]
  · rw [D.inr_of_notMem hy]
    rfl

/-- A map out of the glued space is injective if its restrictions are and points of `M` and `N`
have the same value only when they are glued. -/
theorem injective_desc {f : M → Z} {g : N → Z} (h : ∀ x ∈ D.U, f x = g (D.σ x))
    (hf : Injective f) (hg : Injective g) (hfg : ∀ x y, f x = g y → x ∈ D.U ∧ D.σ x = y) :
    Injective (D.desc f g) := by
  intro p q hpq
  obtain ⟨a | b, rfl⟩ := D.surjective_proj p <;> obtain ⟨a' | b', rfl⟩ := D.surjective_proj q <;>
    simp only [proj, Sum.elim_inl, Sum.elim_inr, desc_inl, D.desc_inr h] at hpq ⊢
  · rw [hf hpq]
  · exact D.inl_eq_inr_iff.2 (hfg _ _ hpq)
  · exact (D.inl_eq_inr_iff.2 (hfg _ _ hpq.symm)).symm
  · rw [hg hpq]

/-- The glued space has a countable basis if both pieces have one. -/
theorem secondCountableTopology [SecondCountableTopology M] [SecondCountableTopology N] :
    SecondCountableTopology D.Space := by
  let U : Bool → Set D.Space := fun i => bif i then range D.inl else range D.inr
  have hU : ∀ i, SecondCountableTopology (U i) := by
    rintro (_ | _)
    · exact D.isOpenEmbedding_inr.toIsEmbedding.toHomeomorph.symm.secondCountableTopology
    · exact D.isOpenEmbedding_inl.toIsEmbedding.toHomeomorph.symm.secondCountableTopology
  refine TopologicalSpace.secondCountableTopology_of_countable_cover (U := U) (fun i => ?_) ?_
  · cases i
    · exact D.isOpenEmbedding_inr.isOpen_range
    · exact D.isOpenEmbedding_inl.isOpen_range
  · refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨a | b, rfl⟩ := D.surjective_proj x
    · exact ⟨true, mem_range_self a⟩
    · exact ⟨false, mem_range_self b⟩

/-- The glued space is connected if both pieces are and some point is glued. -/
theorem preconnectedSpace [PreconnectedSpace M] [PreconnectedSpace N] {x : M} (hx : x ∈ D.U) :
    PreconnectedSpace D.Space := by
  refine ⟨?_⟩
  have h : D.inl x ∈ range D.inr := ⟨D.σ x, D.inr_σ hx⟩
  convert IsPreconnected.union (D.inl x) (mem_range_self x) h
    (isPreconnected_range D.continuous_inl) (isPreconnected_range D.continuous_inr) using 1
  refine (eq_univ_of_forall fun p => ?_).symm
  obtain ⟨a | b, rfl⟩ := D.surjective_proj p
  · exact Or.inl (mem_range_self a)
  · exact Or.inr (mem_range_self b)

section Smooth

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞} [ChartedSpace H M] [ChartedSpace H N]
  [IsManifold I n M] [IsManifold I n N]
  {E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Z] [ChartedSpace H' Z]

variable {D}

/-- The map out of the glued space is `C^n` if both restrictions are. -/
theorem contMDiff_desc (hD : D.IsSmooth I n) {f : M → Z} {g : N → Z}
    (h : ∀ x ∈ D.U, f x = g (D.σ x)) (hf : ContMDiff I J n f) (hg : ContMDiff I J n g) :
    ContMDiff I J n (D.desc f g) := by
  intro p
  obtain ⟨a | b, rfl⟩ := D.surjective_proj p
  · exact (isLocalDiffeomorphAt_inl hD a).contMDiffAt_comp_iff.1
      ((hf a).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl))
  · exact (isLocalDiffeomorphAt_inr hD b).contMDiffAt_comp_iff.1
      ((hg b).congr_of_eventuallyEq (Eventually.of_forall fun y => D.desc_inr h y))

/-- The map out of the glued space is a local diffeomorphism if both restrictions are. -/
theorem isLocalDiffeomorph_desc (hD : D.IsSmooth I n) {f : M → Z} {g : N → Z}
    (h : ∀ x ∈ D.U, f x = g (D.σ x)) (hf : IsLocalDiffeomorph I J n f)
    (hg : IsLocalDiffeomorph I J n g) : IsLocalDiffeomorph I J n (D.desc f g) := by
  intro p
  obtain ⟨a | b, rfl⟩ := D.surjective_proj p
  · change IsLocalDiffeomorphAt I J n (D.desc f g) (D.inl a)
    exact isLocalDiffeomorphAt_of_comp_right (isLocalDiffeomorphAt_inl hD a) (hf a)
  · change IsLocalDiffeomorphAt I J n (D.desc f g) (D.inr b)
    exact isLocalDiffeomorphAt_of_eventually_comp_eq (isLocalDiffeomorphAt_inr hD b) (hg b)
      (Eventually.of_forall fun y => D.desc_inr h y)

/-- A family of maps out of the glued space is `C^n` if its restrictions to both pieces are. -/
theorem contMDiff_uncurry (hD : D.IsSmooth I n) {F G : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace G] {K : ModelWithCorners ℝ F G} {P : Type*}
    [TopologicalSpace P] [ChartedSpace G P] {Φ : P × D.Space → Z}
    (hf : ContMDiff (K.prod I) J n fun q : P × M => Φ (q.1, D.inl q.2))
    (hg : ContMDiff (K.prod I) J n fun q : P × N => Φ (q.1, D.inr q.2)) :
    ContMDiff (K.prod I) J n Φ := by
  rintro ⟨s, p⟩
  obtain ⟨a | b, rfl⟩ := D.surjective_proj p
  · have hl := isLocalDiffeomorphAt_inl hD a
    have h2 : hl.localInverse (D.inl a) = a := hl.localInverse_left_inv hl.localInverse_mem_target
    have h3 : ContMDiffAt (K.prod I) (K.prod I) n
        (Prod.map id hl.localInverse) (s, D.inl a) :=
      contMDiffAt_id.prodMap hl.localInverse_contMDiffAt
    refine (ContMDiffAt.comp (s, D.inl a) (hf _) h3).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually hl.localInverse_eventuallyEq_right] with q hq
    change Φ q = Φ (q.1, D.inl (hl.localInverse q.2))
    rw [show D.inl (hl.localInverse q.2) = q.2 from hq]
  · have hl := isLocalDiffeomorphAt_inr hD b
    have h3 : ContMDiffAt (K.prod I) (K.prod I) n
        (Prod.map id hl.localInverse) (s, D.inr b) :=
      contMDiffAt_id.prodMap hl.localInverse_contMDiffAt
    refine (ContMDiffAt.comp (s, D.inr b) (hg _) h3).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually hl.localInverse_eventuallyEq_right] with q hq
    change Φ q = Φ (q.1, D.inr (hl.localInverse q.2))
    rw [show D.inr (hl.localInverse q.2) = q.2 from hq]

end Smooth

section Orientation

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [ChartedSpace H N]
  [IsManifold I 1 M] [IsManifold I 1 N] [IsManifold I 1 D.Space]
  {E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Z] [ChartedSpace H' Z] [IsManifold J 1 Z]

variable {D}

/-- The map out of the glued space preserves orientation if its restrictions do, for an
orientation of the glued space for which both inclusions preserve orientation. -/
theorem preserves_desc (hD : D.IsSmooth I 1) {o : Orientation I M} {o' : Orientation I N}
    {oS : Orientation I D.Space} {oZ : Orientation J Z} (hl : o.Preserves oS D.inl)
    (hr : o'.Preserves oS D.inr) {f : M → Z} {g : N → Z} (h : ∀ x ∈ D.U, f x = g (D.σ x))
    (hfd : ContMDiff I J 1 f) (hgd : ContMDiff I J 1 g) (hf : o.Preserves oZ f)
    (hg : o'.Preserves oZ g) : oS.Preserves oZ (D.desc f g) := by
  intro p
  obtain ⟨a | b, rfl⟩ := D.surjective_proj p
  · change oS.PreservesAt oZ (D.desc f g) (D.inl a)
    exact Orientation.PreservesAt.of_comp_right (hl a) (hf a)
      (((contMDiff_desc hD h hfd hgd) _).mdifferentiableAt one_ne_zero)
      (((isLocalDiffeomorphAt_inl hD a).contMDiffAt).mdifferentiableAt one_ne_zero)
  · change oS.PreservesAt oZ (D.desc f g) (D.inr b)
    refine Orientation.PreservesAt.of_comp_right (hr b) ?_
      (((contMDiff_desc hD h hfd hgd) _).mdifferentiableAt one_ne_zero)
      (((isLocalDiffeomorphAt_inr hD b).contMDiffAt).mdifferentiableAt one_ne_zero)
    exact (hg b).congr_of_eventuallyEq (Eventually.of_forall fun y => (D.desc_inr h y).symm)

end Orientation

end OpenGluing

end Manifold
