import Canon.Manifold3.HeegaardMove
import Canon.Lemmas.Manifold3.PointedDiagramCongr
import Canon.Lemmas.Manifold3.SphereCircleEquator
import Canon.Lemmas.Manifold3.SphereCirclePantsSlide
import Canon.Lemmas.Manifold3.SphereCirclePantsWinding
import Canon.Lemmas.Manifold3.SphereFinger
import Canon.Lemmas.Manifold3.SphereSlideWinding
import Mathlib.Topology.Order.ProjIcc

/-!
# Tests for isotopies and handleslides of pointed Heegaard diagrams

* A pointed Heegaard diagram is isotopic to itself, and the relation is symmetric and
  transitive.
* Both relations hold only between pointed Heegaard diagrams, and see the circles through
  their images only.
* An isotopy of the Heegaard surface that keeps the surface without the basepoints in itself
  moves a pointed Heegaard diagram by an isotopy of diagrams.
* A handleslide changes the diagram: the new circle is disjoint from the circle that it
  replaces, so no diagram is obtained from itself by a handleslide; a diagram with at most
  one circle in each family admits no handleslide; and the inverse of a handleslide is a
  handleslide.
* A handleslide acts on the homology classes of the circles in the surface without the
  basepoints: for every continuous map from that surface to the circle, the degrees along the
  new circle, the old circle and the circle over which one slides add up to zero for suitable
  signs.
* A handleslide on the 3-sphere, with three basepoints: through the stereographic projection,
  the lower circles of radius `1 / 4` about `0` and `1` become the circles of radii `1 / 4` and
  `3` about `0`.  Changing an upper circle as well, or the other lower circle as well, is not a
  handleslide; nor is the slide onto a circle that is already an upper circle, because its
  result is no pointed Heegaard diagram; nor is the growth of a lower circle to a concentric
  circle, which is an isotopy: three circles about `0` bound no pair of pants off the
  basepoints.
* The same handleslide with the two families exchanged is a handleslide of the upper circles,
  and changing a lower circle as well is not.
* A handleslide of genus one: on the Heegaard torus of the product of the 2-sphere and the
  circle, with two basepoints, an equator is slid over a small circle about one basepoint to an
  equator that passes between the two basepoints.
* The pair of pants of a handleslide misses the basepoints: on the same torus, the slide of the
  equator to an equator beyond the other basepoint is not a handleslide, although the three
  circles bound a pair of pants on the torus; it contains that basepoint.
* On the same sphere a lower circle grows by an isotopy, and shrinks across an upper circle; an
  upper circle grows by an isotopy; the two ends of either handleslide are not isotopic; and
  two circles about `0` are not isotopic to their translates about `1`, because the basepoints
  are in the way.
* A finger move: an upper circle is pushed across a lower circle, and the diagram, which had no
  crossing, gets two.
-/

namespace Manifold3

open Set Topology Metric

section General

variable {M : Type*} [TopologicalSpace M] [T2Space M] {g k : ℕ} {H₁ H₂ : Set M} {w : Fin k → M}
  {d d' : (Fin (g + k - 1) → Circle → M) × (Fin (g + k - 1) → Circle → M)}

/-- Property. Both ends of an isotopy are pointed Heegaard diagrams. -/
theorem IsDiagramIsotopy.isPointed (h : IsDiagramIsotopy g k H₁ H₂ w d d') :
    IsPointedHeegaardDiagram g k H₁ H₂ d.1 d.2 w ∧
      IsPointedHeegaardDiagram g k H₁ H₂ d'.1 d'.2 w :=
  ⟨h.1, h.2.1⟩

/-- Property. Both ends of a handleslide are pointed Heegaard diagrams. -/
theorem IsHandleslide.isPointed (h : IsHandleslide g k H₁ H₂ w d d') :
    IsPointedHeegaardDiagram g k H₁ H₂ d.1 d.2 w ∧
      IsPointedHeegaardDiagram g k H₁ H₂ d'.1 d'.2 w :=
  ⟨h.1, h.2.1⟩

omit [T2Space M] in
/-- A family of disjoint simple closed curves in the surface off the basepoints is isotopic to
itself, by the constant isotopy. -/
theorem isCircleIsotopy_refl {S b : Set M} {n : ℕ} {γ : Fin n → Circle → M}
    (h1 : ∀ i, IsEmbedding (γ i)) (h2 : ∀ i, range (γ i) ⊆ S \ b)
    (h3 : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) :
    IsCircleIsotopy S b γ γ :=
  ⟨fun i p => γ i p.2, fun i => (h1 i).continuous.comp continuous_snd, fun _ => rfl,
    fun _ => rfl, fun _ => ⟨fun i => ⟨h1 i, h2 i⟩, h3⟩⟩

omit [T2Space M] in
/-- Non-example. Distinct circles of an isotopy are disjoint at every time: two copies of one
circle are not isotopic to any family. -/
theorem not_isCircleIsotopy_of_eq {S b : Set M} (c : Circle → M) (γ' : Fin 2 → Circle → M) :
    ¬ IsCircleIsotopy S b ![c, c] γ' := by
  rintro ⟨F, -, h0, -, ht⟩
  have h := (ht 0).2 (show (0 : Fin 2) ≠ 1 by decide)
  simp only [h0] at h
  exact Set.disjoint_left.1 h (mem_range_self 1) (mem_range_self 1)

/-- The lower circles of a pointed Heegaard diagram lie in the surface off the basepoints. -/
theorem IsPointedHeegaardDiagram.lower_subset_diff {α β : Fin (g + k - 1) → Circle → M}
    (h : IsPointedHeegaardDiagram g k H₁ H₂ α β w) (i : Fin (g + k - 1)) :
    range (α i) ⊆ (H₁ ∩ H₂) \ range w := by
  rintro _ ⟨u, rfl⟩
  refine ⟨h.lower_subset i (mem_range_self u), ?_⟩
  rintro ⟨j, hj⟩
  exact (h.basepoint_mem j).2 (Or.inl (mem_iUnion.2 ⟨i, u, hj.symm⟩))

/-- The upper circles of a pointed Heegaard diagram lie in the surface off the basepoints. -/
theorem IsPointedHeegaardDiagram.upper_subset_diff {α β : Fin (g + k - 1) → Circle → M}
    (h : IsPointedHeegaardDiagram g k H₁ H₂ α β w) (i : Fin (g + k - 1)) :
    range (β i) ⊆ (H₁ ∩ H₂) \ range w := by
  rintro _ ⟨u, rfl⟩
  refine ⟨h.upper_subset i (mem_range_self u), ?_⟩
  rintro ⟨j, hj⟩
  exact (h.basepoint_mem j).2 (Or.inr (mem_iUnion.2 ⟨i, u, hj.symm⟩))

/-- Property. A pointed Heegaard diagram is isotopic to itself. -/
theorem isDiagramIsotopy_refl {α β : Fin (g + k - 1) → Circle → M}
    (h : IsPointedHeegaardDiagram g k H₁ H₂ α β w) :
    IsDiagramIsotopy g k H₁ H₂ w (α, β) (α, β) :=
  ⟨h, h, isCircleIsotopy_refl h.lower_isEmbedding h.lower_subset_diff h.lower_disjoint,
    isCircleIsotopy_refl h.upper_isEmbedding h.upper_subset_diff h.upper_disjoint⟩

omit [T2Space M] in
/-- An isotopy of a family of circles run backwards is an isotopy. -/
theorem IsCircleIsotopy.symm {S b : Set M} {n : ℕ} {γ γ' : Fin n → Circle → M}
    (h : IsCircleIsotopy S b γ γ') : IsCircleIsotopy S b γ' γ := by
  obtain ⟨F, hF, h0, h1, ht⟩ := h
  refine ⟨fun i p => F i (unitInterval.symm p.1, p.2), fun i => (hF i).comp (by fun_prop),
    fun i => ?_, fun i => ?_, fun t => ht (unitInterval.symm t)⟩
  · simpa using h1 i
  · simpa using h0 i

/-- Property. The relation of isotopy is symmetric. -/
theorem IsDiagramIsotopy.symm (h : IsDiagramIsotopy g k H₁ H₂ w d d') :
    IsDiagramIsotopy g k H₁ H₂ w d' d :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩

/-- Property. The relation of isotopy is symmetric. -/
theorem isDiagramIsotopy_comm :
    IsDiagramIsotopy g k H₁ H₂ w d d' ↔ IsDiagramIsotopy g k H₁ H₂ w d' d :=
  ⟨fun h => h.symm, fun h => h.symm⟩

omit [T2Space M] in
/-- An isotopy of a family of circles followed by an isotopy from its end is an isotopy: the
second one is run with its circles reparametrised so that the two fit together. -/
theorem IsCircleIsotopy.trans {S b : Set M} {n : ℕ} {γ γ' γ'' : Fin n → Circle → M}
    (h : IsCircleIsotopy S b γ γ') (h' : IsCircleIsotopy S b γ' γ'') :
    IsCircleIsotopy S b γ γ'' := by
  obtain ⟨F, hF, h0, h1, ht⟩ := h
  obtain ⟨F', hF', h0', h1', ht'⟩ := h'
  have hre : ∀ i, ∃ k : Circle ≃ₜ Circle, ∀ u, F' i (0, k u) = F i (1, u) := fun i =>
    exists_circle_reparametrisation ((ht 1).1 i).1 ((ht' 0).1 i).1 ((h1 i).trans (h0' i).symm)
  choose k hkF using hre
  have hproj1 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (1 / 2 : ℝ)) = 1 := by
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num]
    exact Set.projIcc_right _
  have hproj0 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (1 / 2 : ℝ) - 1) = 0 := by
    rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num]
    exact Set.projIcc_left _
  refine ⟨fun i p => if (p.1 : ℝ) ≤ 1 / 2 then
      F i (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (p.1 : ℝ)), p.2)
    else F' i (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (p.1 : ℝ) - 1), k i p.2),
    fun i => ?_, fun i => ?_, fun i => ?_, fun t => ?_⟩
  · refine Continuous.if_le ((hF i).comp ?_) ((hF' i).comp ?_) (by fun_prop) continuous_const
      fun p hp => ?_
    · exact (continuous_projIcc.comp (by fun_prop)).prodMk continuous_snd
    · exact (continuous_projIcc.comp (by fun_prop)).prodMk ((k i).continuous.comp continuous_snd)
    · rw [hp, hproj1, hproj0, hkF]
  · have e : (fun u => if (((0 : unitInterval), u).1 : ℝ) ≤ 1 / 2 then
          F i (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (((0 : unitInterval), u).1 : ℝ)), u)
        else F' i (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (((0 : unitInterval), u).1 : ℝ) - 1),
          k i u)) = fun u => F i (0, u) := by
      funext u
      have h2 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * ((0 : unitInterval) : ℝ)) = 0 := by
        rw [Set.Icc.coe_zero, mul_zero]
        exact Set.projIcc_left _
      rw [if_pos (by rw [Set.Icc.coe_zero]; norm_num), h2]
    exact (congrArg range e).trans (h0 i)
  · have e : (fun u => if (((1 : unitInterval), u).1 : ℝ) ≤ 1 / 2 then
          F i (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (((1 : unitInterval), u).1 : ℝ)), u)
        else F' i (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (((1 : unitInterval), u).1 : ℝ) - 1),
          k i u)) = fun u => F' i (1, k i u) := by
      funext u
      have h2 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * ((1 : unitInterval) : ℝ) - 1) = 1 := by
        rw [Set.Icc.coe_one, show (2 : ℝ) * 1 - 1 = 1 by norm_num]
        exact Set.projIcc_right _
      rw [if_neg (by rw [Set.Icc.coe_one]; norm_num), h2]
    exact (congrArg range e).trans (((k i).surjective.range_comp _).trans (h1' i))
  · by_cases htt : (t : ℝ) ≤ 1 / 2
    · have e : ∀ i, (fun u => if ((t, u).1 : ℝ) ≤ 1 / 2 then
            F i (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * ((t, u).1 : ℝ)), u)
          else F' i (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * ((t, u).1 : ℝ) - 1), k i u)) =
          fun u => F i (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ)), u) := fun i => by
        funext u
        rw [if_pos htt]
      simp only [e]
      exact ht _
    · have e : ∀ i, (fun u => if ((t, u).1 : ℝ) ≤ 1 / 2 then
            F i (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * ((t, u).1 : ℝ)), u)
          else F' i (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * ((t, u).1 : ℝ) - 1), k i u)) =
          (fun u => F' i (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ) - 1), u)) ∘ k i :=
        fun i => by
          funext u
          rw [if_neg htt]
          rfl
      have hr : ∀ i, range ((fun u => F' i (Set.projIcc (0 : ℝ) 1 zero_le_one
          (2 * (t : ℝ) - 1), u)) ∘ k i) = range fun u => F' i (Set.projIcc (0 : ℝ) 1
          zero_le_one (2 * (t : ℝ) - 1), u) := fun i => (k i).surjective.range_comp _
      simp only [e, hr]
      obtain ⟨ha, hb⟩ := ht' (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ) - 1))
      exact ⟨fun i => ⟨(ha i).1.comp (k i).isEmbedding, (ha i).2⟩, hb⟩

/-- Property. The relation of isotopy is transitive: with `isDiagramIsotopy_refl` and
`IsDiagramIsotopy.symm` it is an equivalence relation on the pointed Heegaard diagrams with
given handlebodies and basepoints. -/
theorem IsDiagramIsotopy.trans
    {d'' : (Fin (g + k - 1) → Circle → M) × (Fin (g + k - 1) → Circle → M)}
    (h : IsDiagramIsotopy g k H₁ H₂ w d d') (h' : IsDiagramIsotopy g k H₁ H₂ w d' d'') :
    IsDiagramIsotopy g k H₁ H₂ w d d'' :=
  ⟨h.1, h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.trans h'.2.2.2⟩

omit [T2Space M] in
/-- An isotopy of a family of circles ends at every family with the same images. -/
theorem IsCircleIsotopy.congr_right {S b : Set M} {n : ℕ} {γ γ' γ'' : Fin n → Circle → M}
    (h : IsCircleIsotopy S b γ γ') (hr : ∀ i, range (γ'' i) = range (γ' i)) :
    IsCircleIsotopy S b γ γ'' := by
  obtain ⟨F, hF, h0, h1, ht⟩ := h
  exact ⟨F, hF, h0, fun i => (h1 i).trans (hr i).symm, ht⟩

/-- Property. An isotopy sees the circles of a diagram through their images only: if `d'` is
obtained from `d` by an isotopy, so is every pair of families of simple closed curves with the
same images as the circles of `d'`. -/
theorem IsDiagramIsotopy.congr_right
    {d'' : (Fin (g + k - 1) → Circle → M) × (Fin (g + k - 1) → Circle → M)}
    (h : IsDiagramIsotopy g k H₁ H₂ w d d')
    (hα : ∀ l, IsEmbedding (d''.1 l)) (hβ : ∀ l, IsEmbedding (d''.2 l))
    (h1 : ∀ l, range (d''.1 l) = range (d'.1 l)) (h2 : ∀ l, range (d''.2 l) = range (d'.2 l)) :
    IsDiagramIsotopy g k H₁ H₂ w d d'' :=
  ⟨h.1, h.2.1.congr hα hβ h1 h2, h.2.2.1.congr_right h1, h.2.2.2.congr_right h2⟩

/-- A continuous family of injective maps of the surface `S` to itself, which starts with the
identity and maps the surface without the points of `b` to itself at every time, moves a family
of disjoint simple closed curves off `b` to its image at time `1` by an isotopy. -/
theorem isCircleIsotopy_of_surface_isotopy {S b : Set M} {n : ℕ} {γ γ' : Fin n → Circle → M}
    (h1 : ∀ i, IsEmbedding (γ i)) (h2 : ∀ i, range (γ i) ⊆ S \ b)
    (h3 : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    {Φ : unitInterval × M → M} (hΦ : ContinuousOn Φ (univ ×ˢ S))
    (hinj : ∀ t, InjOn (fun x => Φ (t, x)) S)
    (hmaps : ∀ t, MapsTo (fun x => Φ (t, x)) (S \ b) (S \ b)) (h0 : ∀ x ∈ S, Φ (0, x) = x)
    (hγ : ∀ i u, γ' i u = Φ (1, γ i u)) : IsCircleIsotopy S b γ γ' := by
  have hS : ∀ i u, γ i u ∈ S := fun i u => (h2 i (mem_range_self u)).1
  have hc : ∀ i, Continuous fun p : unitInterval × Circle => Φ (p.1, γ i p.2) := fun i =>
    hΦ.comp_continuous (continuous_fst.prodMk ((h1 i).continuous.comp continuous_snd))
      fun p => ⟨mem_univ _, hS i p.2⟩
  refine ⟨fun i p => Φ (p.1, γ i p.2), hc, fun i => ?_, fun i => ?_, fun t => ⟨fun i => ⟨?_, ?_⟩,
    fun i j hij => ?_⟩⟩
  · exact congrArg range (funext fun u => h0 _ (hS i u))
  · exact congrArg range (funext fun u => (hγ i u).symm)
  · exact (((hc i).comp (Continuous.prodMk_right t)).isClosedEmbedding fun u v huv =>
      (h1 i).injective (hinj t (hS i u) (hS i v) huv)).isEmbedding
  · rintro _ ⟨u, rfl⟩
    exact hmaps t (h2 i (mem_range_self u))
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    exact disjoint_left.1 (h3 hij) (mem_range_self u)
      ⟨v, hinj t (hS j v) (hS i u) hv⟩

/-- Property (an isotopy of the surface gives an isotopy of diagrams). A continuous family of
injective maps of the Heegaard surface to itself, for times from `0` to `1`, which starts with
the identity and maps the surface without the basepoints to itself at every time, moves a
pointed Heegaard diagram to its image at time `1` by an isotopy, if this image is a pointed
Heegaard diagram. -/
theorem isDiagramIsotopy_of_surface_isotopy {α β α' β' : Fin (g + k - 1) → Circle → M}
    (h : IsPointedHeegaardDiagram g k H₁ H₂ α β w)
    (h' : IsPointedHeegaardDiagram g k H₁ H₂ α' β' w)
    {Φ : unitInterval × M → M} (hΦ : ContinuousOn Φ (univ ×ˢ (H₁ ∩ H₂)))
    (hinj : ∀ t, InjOn (fun x => Φ (t, x)) (H₁ ∩ H₂))
    (hmaps : ∀ t, MapsTo (fun x => Φ (t, x)) ((H₁ ∩ H₂) \ range w) ((H₁ ∩ H₂) \ range w))
    (h0 : ∀ x ∈ H₁ ∩ H₂, Φ (0, x) = x)
    (hα : ∀ i u, α' i u = Φ (1, α i u)) (hβ : ∀ j u, β' j u = Φ (1, β j u)) :
    IsDiagramIsotopy g k H₁ H₂ w (α, β) (α', β') :=
  ⟨h, h', isCircleIsotopy_of_surface_isotopy h.lower_isEmbedding h.lower_subset_diff
      h.lower_disjoint hΦ hinj hmaps h0 hα,
    isCircleIsotopy_of_surface_isotopy h.upper_isEmbedding h.upper_subset_diff
      h.upper_disjoint hΦ hinj hmaps h0 hβ⟩

omit [T2Space M] in
/-- In a handleslide of a family of circles only one circle changes, and the new circle is
disjoint from the old circle of the same index and from the circle over which it is slid: the
three are different boundary circles of the pair of pants. -/
theorem IsCircleHandleslide.exists_disjoint {S b : Set M} {n : ℕ} {γ γ' : Fin n → Circle → M}
    (h : IsCircleHandleslide S b γ γ') :
    ∃ i j, i ≠ j ∧ (∀ l, l ≠ j → range (γ' l) = range (γ l)) ∧
      Disjoint (range (γ' j)) (range (γ j)) ∧ Disjoint (range (γ' j)) (range (γ i)) := by
  obtain ⟨i, j, hij, h1, P, hP, -, -, he⟩ := h
  have hd := SphereSlide.disjoint_of_boundary_eq hP.injective he
  exact ⟨i, j, hij, h1, hd.2.2.symm, hd.2.1.symm⟩

/-- Property. A handleslide changes one circle of one family: all other circles keep their
images, and the new circle is disjoint from the circle that it replaces and from the circle
over which it is slid. -/
theorem IsHandleslide.exists_disjoint (h : IsHandleslide g k H₁ H₂ w d d') :
    ((∀ l, range (d'.2 l) = range (d.2 l)) ∧ ∃ i j, i ≠ j ∧
        (∀ l, l ≠ j → range (d'.1 l) = range (d.1 l)) ∧
        Disjoint (range (d'.1 j)) (range (d.1 j)) ∧ Disjoint (range (d'.1 j)) (range (d.1 i))) ∨
      ((∀ l, range (d'.1 l) = range (d.1 l)) ∧ ∃ i j, i ≠ j ∧
        (∀ l, l ≠ j → range (d'.2 l) = range (d.2 l)) ∧
        Disjoint (range (d'.2 j)) (range (d.2 j)) ∧ Disjoint (range (d'.2 j)) (range (d.2 i))) :=
  h.2.2.imp (fun ⟨e, hs⟩ => ⟨e, hs.exists_disjoint⟩) fun ⟨e, hs⟩ => ⟨e, hs.exists_disjoint⟩

omit [T2Space M] in
/-- The inverse of a handleslide of a family of circles is a handleslide: the same pair of pants
serves, with the old and the new circle exchanged. -/
theorem IsCircleHandleslide.symm {S b : Set M} {n : ℕ} {γ γ' : Fin n → Circle → M}
    (h : IsCircleHandleslide S b γ γ') : IsCircleHandleslide S b γ' γ := by
  obtain ⟨i, j, hij, h1, P, hP, hr, hd, he⟩ := h
  refine ⟨i, j, hij, fun l hl => (h1 l hl).symm, P, hP, hr, fun l hli hlj => ?_, ?_⟩
  · rw [h1 l hlj]
    exact hd l hli hlj
  · rw [he, h1 i hij]
    ext s
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto

/-- Property. The inverse of a handleslide is a handleslide. -/
theorem IsHandleslide.symm (h : IsHandleslide g k H₁ H₂ w d d') :
    IsHandleslide g k H₁ H₂ w d' d :=
  ⟨h.2.1, h.1, h.2.2.imp (fun ⟨e, hs⟩ => ⟨fun l => (e l).symm, hs.symm⟩)
    fun ⟨e, hs⟩ => ⟨fun l => (e l).symm, hs.symm⟩⟩

omit [T2Space M] in
/-- A handleslide of a family of circles ends at every family with the same images. -/
theorem IsCircleHandleslide.congr_right {S b : Set M} {n : ℕ} {γ γ' γ'' : Fin n → Circle → M}
    (h : IsCircleHandleslide S b γ γ') (hr : ∀ l, range (γ'' l) = range (γ' l)) :
    IsCircleHandleslide S b γ γ'' := by
  obtain ⟨i, j, hij, h1, P, hP, hs, hd, he⟩ := h
  refine ⟨i, j, hij, fun l hl => (hr l).trans (h1 l hl), P, hP, hs, hd, ?_⟩
  rw [hr j]
  exact he

/-- Property. A handleslide sees the circles of a diagram through their images only: if `d'` is
obtained from `d` by a handleslide, so is every pair of families of simple closed curves with
the same images as the circles of `d'`. -/
theorem IsHandleslide.congr_right
    {d'' : (Fin (g + k - 1) → Circle → M) × (Fin (g + k - 1) → Circle → M)}
    (h : IsHandleslide g k H₁ H₂ w d d')
    (hα : ∀ l, IsEmbedding (d''.1 l)) (hβ : ∀ l, IsEmbedding (d''.2 l))
    (h1 : ∀ l, range (d''.1 l) = range (d'.1 l)) (h2 : ∀ l, range (d''.2 l) = range (d'.2 l)) :
    IsHandleslide g k H₁ H₂ w d d'' :=
  ⟨h.1, h.2.1.congr hα hβ h1 h2,
    h.2.2.imp (fun ⟨e, hs⟩ => ⟨fun l => (h2 l).trans (e l), hs.congr_right h1⟩)
      fun ⟨e, hs⟩ => ⟨fun l => (h1 l).trans (e l), hs.congr_right h2⟩⟩

/-- Property (homology classes in the surface without the basepoints). Let `d'` be obtained
from `d` by a handleslide, and let `φ` be a map to the circle that is continuous on the Heegaard
surface without the basepoints. Then in the family that is slid there are two different indices
`i` and `j`, all circles but the one of index `j` keep their images, and the degrees of `φ`
along the circle over which one slides, the old circle and the new circle add up to zero for
suitable signs: in the surface without the basepoints the new circle is homologous, up to
orientations, to the sum or the difference of the other two, since the three bound a pair of
pants there. -/
theorem IsHandleslide.exists_units_degree (h : IsHandleslide g k H₁ H₂ w d d')
    {φ : M → Circle} (hφ : ContinuousOn φ ((H₁ ∩ H₂) \ range w)) :
    ((∀ l, range (d'.2 l) = range (d.2 l)) ∧ ∃ i j, i ≠ j ∧
        (∀ l, l ≠ j → range (d'.1 l) = range (d.1 l)) ∧
        ∀ a₁ a₂ a₃ : C(Circle, Circle), (∀ u, a₁ u = φ (d.1 i u)) → (∀ u, a₂ u = φ (d.1 j u)) →
          (∀ u, a₃ u = φ (d'.1 j u)) → ∃ ε₁ ε₂ ε₃ : ℤˣ,
            ε₁ * Circle.degree a₁ + ε₂ * Circle.degree a₂ + ε₃ * Circle.degree a₃ = 0) ∨
      ((∀ l, range (d'.1 l) = range (d.1 l)) ∧ ∃ i j, i ≠ j ∧
        (∀ l, l ≠ j → range (d'.2 l) = range (d.2 l)) ∧
        ∀ a₁ a₂ a₃ : C(Circle, Circle), (∀ u, a₁ u = φ (d.2 i u)) → (∀ u, a₂ u = φ (d.2 j u)) →
          (∀ u, a₃ u = φ (d'.2 j u)) → ∃ ε₁ ε₂ ε₃ : ℤˣ,
            ε₁ * Circle.degree a₁ + ε₂ * Circle.degree a₂ + ε₃ * Circle.degree a₃ = 0) :=
  h.2.2.imp
    (fun ⟨e, hs⟩ => ⟨e, hs.exists_units_degree h.1.lower_isEmbedding h.2.1.lower_isEmbedding hφ⟩)
    fun ⟨e, hs⟩ => ⟨e, hs.exists_units_degree h.1.upper_isEmbedding h.2.1.upper_isEmbedding hφ⟩

/-- Non-example. No pointed Heegaard diagram is obtained from itself by a handleslide: the new
circle is disjoint from the circle that it replaces. -/
theorem not_isHandleslide_self : ¬ IsHandleslide g k H₁ H₂ w d d := by
  intro h
  obtain ⟨-, -, j, -, -, hj, -⟩ | ⟨-, -, j, -, -, hj, -⟩ := h.exists_disjoint
  · exact (range_nonempty (d.1 j)).ne_empty (disjoint_self.1 hj)
  · exact (range_nonempty (d.2 j)).ne_empty (disjoint_self.1 hj)

/-- Non-example. A handleslide needs two circles in a family: a diagram with at most one lower
and one upper circle admits no handleslide. -/
theorem not_isHandleslide_of_le_one (hn : g + k - 1 ≤ 1) : ¬ IsHandleslide g k H₁ H₂ w d d' := by
  have hs : Subsingleton (Fin (g + k - 1)) := Fin.subsingleton_iff_le_one.2 hn
  rintro ⟨-, -, ⟨-, i, j, hij, -⟩ | ⟨-, i, j, hij, -⟩⟩
  · exact hij (Subsingleton.elim i j)
  · exact hij (Subsingleton.elim i j)

/-- Example (same circles, other parametrisation). A pointed Heegaard diagram is isotopic to the
diagram with the lower circles run backwards: an isotopy moves the circles as sets. -/
theorem isDiagramIsotopy_lower_inv {α β : Fin (g + k - 1) → Circle → M}
    (h : IsPointedHeegaardDiagram g k H₁ H₂ α β w) :
    IsDiagramIsotopy g k H₁ H₂ w (α, β) (fun i u => α i u⁻¹, β) :=
  (isDiagramIsotopy_refl h).congr_right
    (fun i => (h.lower_isEmbedding i).comp (Homeomorph.inv Circle).isEmbedding)
    h.upper_isEmbedding (fun i => (Homeomorph.inv Circle).surjective.range_comp (α i))
    fun _ => rfl

end General

section SphereCircle

open SphereCircle

/-- Example (a moving circle). In the product of the 2-sphere and the circle, with the two
solid tori over the hemispheres, let the lower circle be the equator over `a`, the upper circle
the equator over `b` and the basepoint a point of the equator over `c`. If `a` can be moved to
`a'` in the circle without meeting `c`, the diagram is isotopic to the diagram with the equator
over `a'` as lower circle. -/
theorem isDiagramIsotopy_equator {a a' b c : Circle} (γ : Path a a') (hγ : ∀ t, γ t ≠ c)
    (hab : a ≠ b) (ha'b : a' ≠ b) (hbc : b ≠ c) (u₀ : Circle) :
    IsDiagramIsotopy 1 1 lower upper (fun _ => equator c u₀)
      (fun _ => equator a, fun _ => equator b) (fun _ => equator a', fun _ => equator b) := by
  have hac : a ≠ c := by simpa using hγ 0
  have ha'c : a' ≠ c := by simpa using hγ 1
  have h := isPointedHeegaardDiagram_equator hab hac hbc u₀
  have h' := isPointedHeegaardDiagram_equator ha'b ha'c hbc u₀
  refine ⟨h, h', ?_,
    isCircleIsotopy_refl h.upper_isEmbedding h.upper_subset_diff h.upper_disjoint⟩
  refine ⟨fun _ p => equator (γ p.1) p.2, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun t => ?_⟩
  · exact continuous_equator.comp ((γ.continuous.comp continuous_fst).prodMk continuous_snd)
  · simp
  · simp
  · refine ⟨fun _ => ⟨isEmbedding_equator (γ t), ?_⟩,
      fun i j hij => absurd (@Subsingleton.elim (Fin 1) _ i j) hij⟩
    rintro _ ⟨u, rfl⟩
    refine ⟨equator_mem _ u, ?_⟩
    rintro ⟨j, hj⟩
    exact hγ t (congrArg Prod.snd hj).symm

/-- Example. With the upper circle over the point of parameter `2` and the basepoint over the
point of parameter `4`, the equator over the point of parameter `0` is isotopic to the equator
over the point of parameter `1`. -/
theorem isDiagramIsotopy_equator_zero_one (u₀ : Circle) :
    IsDiagramIsotopy 1 1 lower upper (fun _ => equator (Circle.exp 4) u₀)
      (fun _ => equator (Circle.exp 0), fun _ => equator (Circle.exp 2))
      (fun _ => equator (Circle.exp 1), fun _ => equator (Circle.exp 2)) :=
  isDiagramIsotopy_equator expPath expPath_ne exp_zero_ne_exp_two
    (exp_ne_exp (by norm_num) (by linarith [Real.pi_gt_three])) exp_two_ne_exp_four u₀

/-- Non-example. A diagram of genus one with one basepoint has one lower and one upper circle,
so no diagram is obtained from it by a handleslide. -/
theorem not_isHandleslide_equator {a b c : Circle} (u₀ : Circle)
    (d' : (Fin (1 + 1 - 1) → Circle → _) × (Fin (1 + 1 - 1) → Circle → _)) :
    ¬ IsHandleslide 1 1 lower upper (fun _ => equator c u₀)
      (fun _ => equator a, fun _ => equator b) d' :=
  not_isHandleslide_of_le_one (by norm_num)

/-- Non-example. Both ends of an isotopy are pointed Heegaard diagrams: the equator over `a` is
not moved by an isotopy of diagrams onto the upper circle, the equator over `b`. -/
theorem not_isDiagramIsotopy_equator_self {a b c : Circle} (u₀ : Circle) :
    ¬ IsDiagramIsotopy 1 1 lower upper (fun _ => equator c u₀)
      (fun _ => equator a, fun _ => equator b) (fun _ => equator b, fun _ => equator b) := by
  intro h
  obtain ⟨c', hc'⟩ := h.2.1.transverse (equator b 1)
    ⟨mem_iUnion.2 ⟨0, mem_range_self 1⟩, mem_iUnion.2 ⟨0, mem_range_self 1⟩⟩
  exact not_isCrossingChart_self hc'

/-- The two basepoints of the two diagrams below on the Heegaard torus of the product of the
2-sphere and the circle: the points `41 / 20` and `1` of the annulus `1 / 4 ≤ ‖z‖ ≤ 3`, which
`annulusMap` maps onto the half of the torus between the equators over the lowest and the
highest point of the circle. -/
noncomputable abbrev pantsPoints : Fin 2 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle :=
  ![annulusMap (41 / 20), annulusMap 1]

/-- The lower circles of the first diagram: the equator over the lowest point of the circle,
and the image `hole (1 / 4)` of the circle of radius `1 / 4` about the point `1` of the
annulus. -/
noncomputable abbrev pantsLower : Fin 2 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle :=
  ![equator (Circle.exp (-(Real.pi / 2))), hole (1 / 4)]

/-- The lower circles of the second diagram: the equator over the highest point of the circle,
and the same small circle. -/
noncomputable abbrev pantsLower' : Fin 2 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle :=
  ![equator (Circle.exp (Real.pi / 2)), hole (1 / 4)]

/-- The upper circles of both diagrams: the equator over the point `-1` of the circle, and the
image of the circle of radius `1 / 8` about the point `1` of the annulus. -/
noncomputable abbrev pantsUpper : Fin 2 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle :=
  ![equator (-1), hole (1 / 8)]

/-- The lower circles after a slide: the equator at height `1 / 5`, which is the image of the
circle of radius `13 / 10` about `0` of the annulus and passes between the two basepoints, and
the same small circle. -/
noncomputable abbrev pantsLowerNear :
    Fin 2 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle :=
  ![equator (Circle.exp (Real.arcsin (1 / 5))), hole (1 / 4)]

/-- Example (a handleslide of genus one). On the Heegaard torus of the product of the 2-sphere
and the circle, with the two basepoints `pantsPoints`, the equator over the lowest point of the
circle is slid over the small circle about the second basepoint: the new circle is an equator
that passes between the two basepoints, and the pair of pants between the three circles holds
no basepoint. -/
theorem isHandleslide_sphereCircle_pants :
    IsHandleslide 1 2 lower upper pantsPoints (pantsLower, pantsUpper)
      (pantsLowerNear, pantsUpper) := by
  refine ⟨isPointedHeegaardDiagram_pants, isPointedHeegaardDiagram_slide,
    Or.inl ⟨fun _ => rfl, 1, 0, by decide, fun l hl => ?_, slidePants, isEmbedding_slidePants,
      range_slidePants_subset, fun l hl1 hl0 => ?_, ?_⟩⟩
  · obtain rfl : l = 1 := by
      fin_cases l
      · exact absurd rfl hl
      · rfl
    rfl
  · fin_cases l
    · exact absurd rfl hl0
    · exact absurd rfl hl1
  · rw [slidePants_image_outer, slidePants_image_zero, slidePants_image_one]
    ext s
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mem_insert_iff, mem_singleton_iff]
    tauto

/-- Non-example (a pair of pants through a basepoint). On the Heegaard torus of the product of
the 2-sphere and the circle, with the two basepoints `pantsPoints`, the families `pantsLower`
and `pantsLower'` are the lower circles of two pointed Heegaard diagrams of genus one with the
same upper circles. They differ in one circle, and the old circle, the new circle and the
circle that they share are the three boundary circles of a pair of pants on the torus. But this
pair of pants contains the first basepoint, and the second diagram is not obtained from the
first by a handleslide. -/
theorem not_isHandleslide_sphereCircle_pants :
    IsPointedHeegaardDiagram 1 2 lower upper pantsLower pantsUpper pantsPoints ∧
      IsPointedHeegaardDiagram 1 2 lower upper pantsLower' pantsUpper pantsPoints ∧
      (∃ P : C(discWithHoles 2, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle),
        IsEmbedding P ∧ range P ⊆ lower ∩ upper ∧ pantsPoints 0 ∈ range P ∧
          P '' {z | ‖(z : ℂ)‖ = 3} = range (pantsLower' 0) ∧
          P '' {z | ‖(z : ℂ)‖ = 1 / 4} = range (pantsLower 0) ∧
          P '' {z | ‖(z : ℂ) - 1‖ = 1 / 4} = range (pantsLower 1)) ∧
      ¬ IsHandleslide 1 2 lower upper pantsPoints (pantsLower, pantsUpper)
        (pantsLower', pantsUpper) :=
  ⟨isPointedHeegaardDiagram_pants, isPointedHeegaardDiagram_pants',
    ⟨torusPants, isEmbedding_torusPants, range_torusPants_subset,
      annulusMap_mem_range_torusPants, torusPants_image_outer, torusPants_image_zero,
      torusPants_image_one⟩,
    not_isHandleslide_of_hole (fun _ => rfl) _⟩

end SphereCircle

section Sphere

open SphereSlide UnknotDiagram

/-- Example (a handleslide on the 3-sphere). On the two hemispheres of the 3-sphere, with the
equatorial sphere seen through the stereographic projection and the three basepoints `0`, `1`
and the pole, let the lower circles be the circles of radius `1 / 4` about `0` and `1` and the
upper circles the circles of radii `1 / 8` and `2` about `0`. Sliding the lower circle about `1`
over the lower circle about `0` gives the circle of radius `3` about `0`: the three circles
bound the disc with two holes, which avoids the basepoints. -/
theorem isHandleslide_sphere :
    IsHandleslide 0 3 lower upper basepoints
      (![circ 0 (1 / 4), circ 1 (1 / 4)], ![circ 0 (1 / 8), circ 0 2])
      (![circ 0 (1 / 4), circ 0 3], ![circ 0 (1 / 8), circ 0 2]) :=
  ⟨isPointedHeegaardDiagram_before (by norm_num) (by norm_num) (by norm_num),
    isPointedHeegaardDiagram_after (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), Or.inl ⟨fun _ => rfl, exists_pants_data rfl rfl⟩⟩

/-- Example (the handleslide back). Sliding the lower circle of radius `3` about `0` over the
lower circle of radius `1 / 4` about `0` gives the circle of radius `1 / 4` about `1`: the same
pair of pants, of which the new circle is now an inner boundary circle. -/
theorem isHandleslide_sphere_symm :
    IsHandleslide 0 3 lower upper basepoints
      (![circ 0 (1 / 4), circ 0 3], ![circ 0 (1 / 8), circ 0 2])
      (![circ 0 (1 / 4), circ 1 (1 / 4)], ![circ 0 (1 / 8), circ 0 2]) :=
  isHandleslide_sphere.symm

/-- Non-example. A handleslide changes one family of circles only: sliding the lower circle as
in `isHandleslide_sphere` and also replacing the upper circle of radius `2` by the circle of
radius `5 / 2` is not a handleslide, although both ends are pointed Heegaard diagrams. -/
theorem not_isHandleslide_sphere_both :
    ¬ IsHandleslide 0 3 lower upper basepoints
      (![circ 0 (1 / 4), circ 1 (1 / 4)], ![circ 0 (1 / 8), circ 0 2])
      (![circ 0 (1 / 4), circ 0 3], ![circ 0 (1 / 8), circ 0 (5 / 2)]) := by
  rintro ⟨-, -, ⟨h, -⟩ | ⟨h, -⟩⟩
  · refine range_circ_ne (c := 0) (ρ := 5 / 2) (c' := 0) (ρ' := 2) (by norm_num) (by norm_num)
      (fun ζ h0 h1 => ?_) (h 1)
    linarith
  · refine range_circ_ne (c := 0) (ρ := 3) (c' := 1) (ρ' := 1 / 4) (by norm_num) (by norm_num)
      (fun ζ h0 h1 => ?_) (h 1)
    linarith [norm_sub_zero_le ζ]

/-- Non-example. A handleslide changes one circle only: replacing the lower circle about `1` as
in `isHandleslide_sphere` and also the lower circle of radius `1 / 4` about `0` by the circle of
radius `3 / 16` is not a handleslide, although both ends are pointed Heegaard diagrams. -/
theorem not_isHandleslide_sphere_two :
    ¬ IsHandleslide 0 3 lower upper basepoints
      (![circ 0 (1 / 4), circ 1 (1 / 4)], ![circ 0 (1 / 8), circ 0 2])
      (![circ 0 (3 / 16), circ 0 3], ![circ 0 (1 / 8), circ 0 2]) := by
  have h0 : range (circ 0 (3 / 16)) ≠ range (circ 0 (1 / 4)) :=
    range_circ_ne (by norm_num) (by norm_num) fun ζ h0 h1 => by linarith
  have h1 : range (circ 0 3) ≠ range (circ 1 (1 / 4)) :=
    range_circ_ne (by norm_num) (by norm_num) fun ζ h0 h1 => by linarith [norm_sub_zero_le ζ]
  rintro ⟨-, -, ⟨-, i, j, hij, h, -⟩ | ⟨h, -⟩⟩
  · fin_cases j
    · exact h1 (h 1 (by decide))
    · exact h0 (h 0 (by decide))
  · exact h0 (h 0)

/-- Example (a handleslide of the upper circles). The slide of `isHandleslide_sphere` with the
two families exchanged: the lower circles are the circles of radii `1 / 8` and `2` about `0`,
and the upper circle of radius `1 / 4` about `1` is slid over the upper circle of radius `1 / 4`
about `0` to the circle of radius `3` about `0`. -/
theorem isHandleslide_sphere_upper :
    IsHandleslide 0 3 lower upper basepoints
      (![circ 0 (1 / 8), circ 0 2], ![circ 0 (1 / 4), circ 1 (1 / 4)])
      (![circ 0 (1 / 8), circ 0 2], ![circ 0 (1 / 4), circ 0 3]) :=
  ⟨isPointedHeegaardDiagram_before_swap (by norm_num) (by norm_num) (by norm_num),
    isPointedHeegaardDiagram_concentric (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    Or.inr ⟨fun _ => rfl, exists_pants_data rfl rfl⟩⟩

/-- Non-example. A handleslide of the upper circles leaves the lower circles alone: sliding the
upper circle as in `isHandleslide_sphere_upper` and also replacing the lower circle of radius
`2` by the circle of radius `5 / 2` is not a handleslide, although both ends are pointed
Heegaard diagrams. -/
theorem not_isHandleslide_sphere_upper_both :
    ¬ IsHandleslide 0 3 lower upper basepoints
      (![circ 0 (1 / 8), circ 0 2], ![circ 0 (1 / 4), circ 1 (1 / 4)])
      (![circ 0 (1 / 8), circ 0 (5 / 2)], ![circ 0 (1 / 4), circ 0 3]) := by
  rintro ⟨-, -, ⟨h, -⟩ | ⟨h, -⟩⟩
  · refine range_circ_ne (c := 0) (ρ := 3) (c' := 1) (ρ' := 1 / 4) (by norm_num) (by norm_num)
      (fun ζ h0 h1 => ?_) (h 1)
    linarith [norm_sub_zero_le ζ]
  · refine range_circ_ne (c := 0) (ρ := 5 / 2) (c' := 0) (ρ' := 2) (by norm_num) (by norm_num)
      (fun ζ h0 h1 => ?_) (h 1)
    linarith

/-- Non-example (the result must be a pointed Heegaard diagram). With the upper circles of radii
`1 / 8` and `3` about `0`, the slide of `isHandleslide_sphere` is not a handleslide: the start
is a pointed Heegaard diagram and the pair of pants is the same, but the new circle of radius
`3` is an upper circle as well, and a circle does not cross itself transversally. -/
theorem not_isHandleslide_sphere_onto_upper :
    ¬ IsHandleslide 0 3 lower upper basepoints
      (![circ 0 (1 / 4), circ 1 (1 / 4)], ![circ 0 (1 / 8), circ 0 3])
      (![circ 0 (1 / 4), circ 0 3], ![circ 0 (1 / 8), circ 0 3]) := fun h =>
  not_isPointedHeegaardDiagram_common (by norm_num) (by norm_num) (by norm_num) h.2.1

/-- Example (a circle grows, three basepoints). On the 3-sphere with the basepoints `0`, `1` and
the pole, the lower circle of radius `1 / 4` about `0` grows to the circle of radius `1 / 2`
while the lower circle of radius `3` and the upper circles stay: at every time the two lower
circles are disjoint and miss the basepoints. -/
theorem isDiagramIsotopy_sphere_scale :
    IsDiagramIsotopy 0 3 lower upper basepoints
      (![circ 0 (1 / 4), circ 0 3], ![circ 0 (1 / 8), circ 0 2])
      (![circ 0 (1 / 2), circ 0 3], ![circ 0 (1 / 8), circ 0 2]) :=
  have h : IsPointedHeegaardDiagram 0 3 lower upper ![circ 0 (1 / 4), circ 0 3]
      ![circ 0 (1 / 8), circ 0 2] basepoints :=
    isPointedHeegaardDiagram_after (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  ⟨h, isPointedHeegaardDiagram_after (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), exists_scaling (by norm_num) (by norm_num),
    isCircleIsotopy_refl h.upper_isEmbedding h.upper_subset_diff h.upper_disjoint⟩

/-- Non-example (an isotopy that is not a handleslide). The two ends of the isotopy
`isDiagramIsotopy_sphere_scale` differ in one lower circle only, and the new circle of radius
`1 / 2` is disjoint from both old lower circles; yet the second diagram is not obtained from the
first by a handleslide: the three circles of radii `1 / 4`, `1 / 2` and `3` about `0` bound no
pair of pants off the basepoints, because each of them goes once around the basepoint `0`, and
three numbers `1` or `-1` do not add up to zero. -/
theorem not_isHandleslide_sphere_scale :
    ¬ IsHandleslide 0 3 lower upper basepoints
      (![circ 0 (1 / 4), circ 0 3], ![circ 0 (1 / 8), circ 0 2])
      (![circ 0 (1 / 2), circ 0 3], ![circ 0 (1 / 8), circ 0 2]) := by
  intro h
  have key : ∀ ε₁ ε₂ ε₃ : ℤˣ, (ε₁ : ℤ) * Circle.degree (ContinuousMap.id Circle) +
      ε₂ * Circle.degree (ContinuousMap.id Circle) +
      ε₃ * Circle.degree (ContinuousMap.id Circle) ≠ 0 := fun ε₁ ε₂ ε₃ => by
    rw [Circle.degree_id]
    rcases Int.units_eq_one_or ε₁ with rfl | rfl <;>
      rcases Int.units_eq_one_or ε₂ with rfl | rfl <;>
      rcases Int.units_eq_one_or ε₃ with rfl | rfl <;> norm_num
  have h1 : ∀ (l : Fin 2) (u : Circle), u = directionZero (![circ 0 (1 / 4), circ 0 3] l u) :=
    fun l u => by fin_cases l <;> exact (directionZero_circ (by norm_num) u).symm
  have h2 : ∀ (l : Fin 2) (u : Circle), u = directionZero (![circ 0 (1 / 2), circ 0 3] l u) :=
    fun l u => by fin_cases l <;> exact (directionZero_circ (by norm_num) u).symm
  have h3 : ∀ (l : Fin 2) (u : Circle), u = directionZero (![circ 0 (1 / 8), circ 0 2] l u) :=
    fun l u => by fin_cases l <;> exact (directionZero_circ (by norm_num) u).symm
  rcases h.exists_units_degree continuousOn_directionZero with
    ⟨-, i, j, -, -, hd⟩ | ⟨-, i, j, -, -, hd⟩
  · obtain ⟨ε₁, ε₂, ε₃, he⟩ := hd (.id _) (.id _) (.id _) (h1 i) (h1 j) (h2 j)
    exact key _ _ _ he
  · obtain ⟨ε₁, ε₂, ε₃, he⟩ := hd (.id _) (.id _) (.id _) (h3 i) (h3 j) (h3 j)
    exact key _ _ _ he

/-- Example (a lower circle crosses an upper circle). The lower circle of radius `1 / 4` about
`0` shrinks to the circle of radius `1 / 16`: on its way it passes over the upper circle of
radius `1 / 8`, with which it coincides at one time. An isotopy asks nothing of the lower
circles against the upper circles at the intermediate times. -/
theorem isDiagramIsotopy_sphere_cross :
    IsDiagramIsotopy 0 3 lower upper basepoints
      (![circ 0 (1 / 4), circ 0 3], ![circ 0 (1 / 8), circ 0 2])
      (![circ 0 (1 / 16), circ 0 3], ![circ 0 (1 / 8), circ 0 2]) :=
  have h : IsPointedHeegaardDiagram 0 3 lower upper ![circ 0 (1 / 4), circ 0 3]
      ![circ 0 (1 / 8), circ 0 2] basepoints :=
    isPointedHeegaardDiagram_after (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  ⟨h, isPointedHeegaardDiagram_inner (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num), exists_scaling (by norm_num) (by norm_num),
    isCircleIsotopy_refl h.upper_isEmbedding h.upper_subset_diff h.upper_disjoint⟩

/-- Example and non-example (crossings only between the two families). In
`isDiagramIsotopy_sphere_cross` the lower circle passes through the upper circle of radius
`1 / 8`; two circles of one family may not do this: a family in which two circles are the circle
of radius `1 / 8` is isotopic to no family. -/
theorem isDiagramIsotopy_cross_but_not_in_family
    (γ : Fin 2 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsDiagramIsotopy 0 3 lower upper basepoints
        (![circ 0 (1 / 4), circ 0 3], ![circ 0 (1 / 8), circ 0 2])
        (![circ 0 (1 / 16), circ 0 3], ![circ 0 (1 / 8), circ 0 2]) ∧
      ¬ IsCircleIsotopy (lower ∩ upper) (range basepoints) ![circ 0 (1 / 8), circ 0 (1 / 8)] γ :=
  ⟨isDiagramIsotopy_sphere_cross, not_isCircleIsotopy_of_eq _ _⟩

/-- Example (an upper circle moves). With the lower circles of radii `1 / 8` and `2` about `0`,
the upper circle of radius `1 / 4` about `0` grows to the circle of radius `1 / 2` while the
upper circle of radius `3` and the lower circles stay. -/
theorem isDiagramIsotopy_sphere_upper :
    IsDiagramIsotopy 0 3 lower upper basepoints
      (![circ 0 (1 / 8), circ 0 2], ![circ 0 (1 / 4), circ 0 3])
      (![circ 0 (1 / 8), circ 0 2], ![circ 0 (1 / 2), circ 0 3]) :=
  have h : IsPointedHeegaardDiagram 0 3 lower upper ![circ 0 (1 / 8), circ 0 2]
      ![circ 0 (1 / 4), circ 0 3] basepoints :=
    isPointedHeegaardDiagram_concentric (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  ⟨h, isPointedHeegaardDiagram_concentric (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    isCircleIsotopy_refl h.lower_isEmbedding h.lower_subset_diff h.lower_disjoint,
    exists_scaling (by norm_num) (by norm_num)⟩

/-- Example (a finger move). The lower circles are the circles of radii `12 / 13` and `3` about
`0`, and the upper circles of radius `1 / 26` about `0` and `1` grow to the circles of radius
`5 / 13`. At the start no lower circle meets an upper circle; at the end the upper circle about
`1` has been pushed across the lower circle of radius `12 / 13`, which it now crosses in two
points: an isotopy may create crossings. -/
theorem isDiagramIsotopy_sphere_finger
    {α : Fin 2 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hα : α = ![circ 0 (12 / 13), circ 0 3]) :
    IsDiagramIsotopy 0 3 lower upper basepoints
        (α, ![circ 0 (1 / 26), circ 1 (1 / 26)]) (α, ![circ 0 (5 / 13), circ 1 (5 / 13)]) ∧
      circleSet α ∩ circleSet ![circ 0 (1 / 26), circ 1 (1 / 26)] = ∅ ∧
      (circleSet α ∩ circleSet ![circ 0 (5 / 13), circ 1 (5 / 13)]).ncard = 2 := by
  subst hα
  have h := isPointedHeegaardDiagram_discs (r := 12 / 13) (R := 3) (τ := 1 / 26) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨h, isPointedHeegaardDiagram_finger,
      isCircleIsotopy_refl h.lower_isEmbedding h.lower_subset_diff h.lower_disjoint,
      exists_growing (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩,
    circleSet_inter_discs (by norm_num) (by norm_num) (by norm_num) (by norm_num), ncard_finger⟩

/-- Non-example (the upper circles are moved by an isotopy, too). The two ends of the handleslide
of the upper circles `isHandleslide_sphere_upper` have the same lower circles, and they are not
isotopic: the upper circle of radius `1 / 4` about `1` does not go around the basepoint `0`,
the circle of radius `3` about `0` does. -/
theorem not_isDiagramIsotopy_sphere_upper_slide
    {α : Fin 2 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hα : α = ![circ 0 (1 / 8), circ 0 2]) :
    IsHandleslide 0 3 lower upper basepoints
        (α, ![circ 0 (1 / 4), circ 1 (1 / 4)]) (α, ![circ 0 (1 / 4), circ 0 3]) ∧
      ¬ IsDiagramIsotopy 0 3 lower upper basepoints
        (α, ![circ 0 (1 / 4), circ 1 (1 / 4)]) (α, ![circ 0 (1 / 4), circ 0 3]) := by
  subst hα
  refine ⟨isHandleslide_sphere_upper, ?_⟩
  rintro ⟨-, -, -, F, hF, h0, h1, ht⟩
  exact false_of_isotopy (F := F 1) (hF 1) (fun p => ((ht p.1).1 1).2 (mem_range_self p.2))
    (s := 0) (t := 1) (c := 1) (ρ := 1 / 4) (R := 3) (by norm_num) (by norm_num) (by norm_num)
    (h0 1) (h1 1) ((ht 1).1 1).1.injective

/-- Non-example (a handleslide is not an isotopy). The two ends of the handleslide
`isHandleslide_sphere` are not isotopic: the circle of radius `1 / 4` about `1` does not go
around the basepoint `0`, the circle of radius `3` about `0` does, and the circles of an isotopy
never meet a basepoint. -/
theorem not_isDiagramIsotopy_sphere_slide
    {β : Fin 2 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hβ : β = ![circ 0 (1 / 8), circ 0 2]) :
    IsHandleslide 0 3 lower upper basepoints
        (![circ 0 (1 / 4), circ 1 (1 / 4)], β) (![circ 0 (1 / 4), circ 0 3], β) ∧
      ¬ IsDiagramIsotopy 0 3 lower upper basepoints
        (![circ 0 (1 / 4), circ 1 (1 / 4)], β) (![circ 0 (1 / 4), circ 0 3], β) := by
  subst hβ
  refine ⟨isHandleslide_sphere, ?_⟩
  rintro ⟨-, -, ⟨F, hF, h0, h1, ht⟩, -⟩
  exact false_of_isotopy (F := F 1) (hF 1) (fun p => ((ht p.1).1 1).2 (mem_range_self p.2))
    (s := 0) (t := 1) (c := 1) (ρ := 1 / 4) (R := 3) (by norm_num) (by norm_num) (by norm_num)
    (h0 1) (h1 1) ((ht 1).1 1).1.injective

/-- Non-example (the basepoints are in the way). The lower circles of radii `1 / 4` and `3`
about `0` and their translates about `1` give two pointed Heegaard diagrams with the same upper
circles and basepoints that are not isotopic, although the translation moves the first pair to
the second through disjoint simple closed curves of the surface: on its way the small circle
passes through the basepoints `0` and `1`. -/
theorem not_isDiagramIsotopy_sphere_translate
    {β : Fin 2 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hβ : β = ![circ 0 (1 / 8), circ 0 (3 / 2)]) :
    IsPointedHeegaardDiagram 0 3 lower upper ![circ 0 (1 / 4), circ 0 3] β basepoints ∧
      IsPointedHeegaardDiagram 0 3 lower upper ![circ 1 (1 / 4), circ 1 3] β basepoints ∧
      ¬ IsDiagramIsotopy 0 3 lower upper basepoints
        (![circ 0 (1 / 4), circ 0 3], β) (![circ 1 (1 / 4), circ 1 3], β) := by
  subst hβ
  refine ⟨isPointedHeegaardDiagram_after (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num),
    isPointedHeegaardDiagram_shifted (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rintro ⟨-, -, ⟨F, hF, h0, h1, ht⟩, -⟩
  exact false_of_isotopy (F := F 0) (hF 0) (fun p => ((ht p.1).1 0).2 (mem_range_self p.2))
    (s := 1) (t := 0) (c := 1) (ρ := 1 / 4) (R := 1 / 4) (by norm_num) (by norm_num)
    (by norm_num) (h1 0) (h0 0) ((ht 0).1 0).1.injective

end Sphere

end Manifold3
