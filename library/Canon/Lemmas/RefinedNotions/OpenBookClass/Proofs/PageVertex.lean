/-
Vertices over the circles of a family of discs on the surface of a book.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Transport.Diagram
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.AdmissibleVertex
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.PageFold
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.SlidPoint
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.JoinedPages
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.SignedDiagrams
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.FrameClass

/-!
# Vertices over a family of discs

On the surface of a surgery on the binding of an open book let a family of discs of the tunnels be
moved below the page.  A vertex over the lower circles and this family has a thin ribbon about loops
as a free page, along which it leads to a contact diagram of the structure that the book supports.
So its generator on the middles of the strips has the classes of the distinguished generators.

## Main results

* `FurtherProofs.ContactClass.LeadsToContact.keepsClasses`: the generator on the middles.
* `RefinedNotions.OpenBookClass.exists_slide`: the basepoint slides in its region.
* `RefinedNotions.OpenBookClass.exists_generator`: the generator through given points.
* `RefinedNotions.OpenBookClass.isComplexHeegaardDiagram_moved`: the diagram of the moved circles.
* `RefinedNotions.OpenBookClass.isAdmissibleDiagram_moved`: it is admissible.
* `RefinedNotions.OpenBookClass.exists_discVertex`: the vertex.
-/

open Set Function HeegaardFloer Manifold3 Manifold3.TunnelFilling FloerAnalysis Topology
open FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame FurtherProofs.ContactClass
open FurtherProofs.ContactClass.BookFrame
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {w w' : M} {s : Manifold.VectorFieldClass (𝓡 3) M} {κ : Type*} {Q : Set M} {G : κ → ℂ → M}
  {v : FloerVertex (reversedBased o w) Flavour.hat s} {x : v.diagram.Generator}

/-- **The generator on the middles** of a vertex that leads to a contact diagram has the classes of
the distinguished generators, after a diffeomorphism isotopic to the identity. -/
theorem LeadsToContact.keepsClasses [Nonempty κ] (h : LeadsToContact α Q G v)
    (hα : IsContactForm o α) (hx : middles v.diagram G = {x})
    {d : BasedDiffeomorphism (reversedBased o w) (reversedBased o w')} (hd : d.PushesForward s s)
    (hi : ∃ ψ, Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧ ψ 1 = d.toDiffeomorph) :
    SpansWindows (fun k => {d.toDiffeomorph (G k (1 / 2))}) (v.push d hd) x ∧
      ∀ (n : FloerVertex (reversedBased o w') Flavour.hat s) (y : n.diagram.Generator),
        IsContactDiagram o α n.diagram y → KeepsClasses n y (v.push d hd) x := by
  obtain ⟨n', x', hx', hs', hm, hR⟩ := h w' d hd hi
  have h1 := hR _ followsPage_joinsWindows
  have hm' := (middles_carried (d := d) v.diagram).trans hx
  exact ⟨h1.spansWindows (j := id) (spansWindows_of_isContactDiagram hx' hs' hm) (hm.superset rfl)
    hm'.subset, fun n y hy => (keepsClasses_of_isContactDiagram hα hy hx').trans
      (h1.keepsClasses_of_isContactDiagram hx' hm hm')⟩

end FurtherProofs.ContactClass

namespace RefinedNotions.OpenBookClass

section Diagram

variable {X : BasedThreeManifold} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] {ι : S → X.carrier}

/-- **The basepoint slides** to each point of its region: an isotopy keeps the lower body and the
circles. -/
theorem exists_slide {g : ℕ} {H₁ H₂ : Set X.carrier} {a b : Fin (g + 1 - 1) → Circle → S} {p q : S}
    (h : IsComplexHeegaardDiagram X.orientation g 1 H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i)
      (fun _ => ι p) ι) {C : Set S} (hC : IsPreconnected C)
    (hCab : Disjoint C (circleSet a ∪ circleSet b)) (hp : p ∈ C) (hq : q ∈ C) :
    ∃ Φ, Manifold.IsCompactlySupportedIsotopy (𝓡 3) Φ ∧ Φ 1 '' H₁ = H₁ ∧ Φ 1 (ι p) = ι q ∧
      ∀ x ∈ circleSet a ∪ circleSet b, Φ 1 (ι x) = ι x := by
  have hs := h.complexStructure
  have := hs.isEmbedding.t2Space
  have := hs.isHeegaardSplitting.connectedSpace
  obtain ⟨hcl, hfr⟩ := MOV.closure_interior_fst (M := X.toClosed) hs.isHeegaardSplitting
  have hcirc : IsClosed (circleSet a ∪ circleSet b) :=
    .union (isClosed_iUnion_of_finite fun i => (isCompact_range (hs.isEmbedding.continuous_iff.2
      (h.lower_isSmoothEmbedding i).contMDiff.continuous)).isClosed)
    (isClosed_iUnion_of_finite fun i => (isCompact_range (hs.isEmbedding.continuous_iff.2
      (h.upper_isSmoothEmbedding i).contMDiff.continuous)).isClosed)
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hsub : C ⊆ (circleSet a ∪ circleSet b)ᶜ := disjoint_left.1 hCab
  obtain ⟨e, Φ, h1, h2, h3, h4, h5⟩ := exists_isotopy_apply_eq (M := X.toClosed)
    (BP.isSide_interior_fst (M := X.toClosed) hs.isHeegaardSplitting hs.contMDiff hs.isEmbedding
      hs.injective_mfderiv hs.range_eq) hs.isEmbedding hs.contMDiff hs.injective_mfderiv
    (hs.range_eq.trans hfr.symm) (hcirc.isOpen_compl.connectedComponentIn (x := p))
    isPreconnected_connectedComponentIn (mem_connectedComponentIn (hsub hp))
    (hC.subset_connectedComponentIn hp hsub hq)
  refine ⟨Φ, h3, ?_, (h5 p).trans (congrArg ι h1), fun x hx => (h5 x).trans (congrArg ι
    (h2 x fun h => connectedComponentIn_subset _ _ h hx))⟩
  rw [← hcl]
  exact ((Φ 1).toHomeomorph.image_closure _).trans (congrArg closure (h4 1))

/-- **The generator through given points**, one on each circle of either kind, is the only one
through all but one of them, if there the two circles have no other common point. -/
theorem exists_generator {D : AnalyticDiagram X.orientation} {d : ℕ}
    {a b : Fin d → Circle → X.carrier}
    (ha : Pairwise fun i k => Disjoint (range (a i)) (range (a k)))
    (hb : Pairwise fun i k => Disjoint (range (b i)) (range (b k)))
    (hlow : (range fun i => range (D.inclusion ∘ D.lower i)) = range fun i => range (a i))
    (hupp : (range fun i => range (D.inclusion ∘ D.upper i)) = range fun i => range (b i))
    {p : Fin d → X.carrier} (hpa : ∀ i, p i ∈ range (a i)) (hpb : ∀ i, p i ∈ range (b i))
    {i₀ : Fin d} (h0 : range (a i₀) ∩ range (b i₀) ⊆ {p i₀}) :
    ∃ x : D.Generator, (∀ i, ∃ q ∈ SymmetricProductSpace.points x.1, D.inclusion q = p i) ∧
      ∀ z : D.Generator, (∀ i ≠ i₀, ∃ q ∈ SymmetricProductSpace.points z.1, D.inclusion q = p i) →
        z = x := by
  have hD : Injective D.inclusion := D.isDiagram.complexStructure.isEmbedding.injective
  have hl := D.isDiagram.isPointed.lower_disjoint
  obtain ⟨π₁, hπ₁⟩ := Transport.exists_equiv_of_range_eq
    (Transport.injective_range_of_disjoint ha) (Transport.injective_range_of_disjoint hl) hlow.symm
  obtain ⟨π₂, hπ₂⟩ := Transport.exists_equiv_of_range_eq (Transport.injective_range_of_disjoint hb)
    (Transport.injective_range_of_disjoint D.isDiagram.isPointed.upper_disjoint) hupp.symm
  obtain rfl : D.genus + 1 - 1 = d := Fin.equiv_iff_eq.1 ⟨π₁⟩
  replace hπ₁ : ∀ i, range (D.inclusion ∘ D.lower i) = range (a (π₁ i)) := hπ₁
  replace hπ₂ : ∀ i, range (D.inclusion ∘ D.upper i) = range (b (π₂ i)) := hπ₂
  have hq : ∀ i, ∃ q, D.inclusion q = p i := fun i => by
    obtain ⟨u, hu⟩ := (hπ₁ (π₁.symm i)).superset (by rw [π₁.apply_symm_apply]; exact hpa i)
    exact ⟨_, hu⟩
  choose q hq using hq
  have hql : ∀ i, q (π₁ i) ∈ range (D.lower i) := fun i => by
    obtain ⟨u, hu⟩ := (hπ₁ i).superset (hpa (π₁ i))
    exact ⟨u, hD (hu.trans (hq _).symm)⟩
  have hqu : ∀ i, q (π₂ i) ∈ range (D.upper i) := fun i => by
    obtain ⟨u, hu⟩ := (hπ₂ i).superset (hpb (π₂ i))
    exact ⟨u, hD (hu.trans (hq _).symm)⟩
  refine ⟨⟨SymmetricProductSpace.mk q,
    ⟨q ∘ π₁, hql, ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨π₁, rfl⟩).symm⟩,
    ⟨q ∘ π₂, hqu, ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨π₂, rfl⟩).symm⟩⟩,
    fun i => ⟨q i, SymmetricProductSpace.mem_points_mk.2 ⟨i, rfl⟩, hq i⟩, fun z hz => ?_⟩
  replace hz : ∀ i ≠ i₀, q i ∈ SymmetricProductSpace.points z.1 := fun i hi => by
    obtain ⟨r, hr, h⟩ := hz i hi
    rwa [← hD (h.trans (hq i).symm)]
  obtain ⟨r, hr, hrz⟩ := z.2.1
  obtain ⟨r', hr', hrz'⟩ := z.2.2
  have hmem : ∀ y, y ∈ SymmetricProductSpace.points z.1 ↔ ∃ i, r i = y := fun y => by
    rw [← hrz, SymmetricProductSpace.mem_points_mk]
  have hmem' : ∀ y, y ∈ SymmetricProductSpace.points z.1 ↔ ∃ i, r' i = y := fun y => by
    rw [← hrz', SymmetricProductSpace.mem_points_mk]
  -- the points off the last circle
  have hrq : ∀ i, π₁ i ≠ i₀ → r i = q (π₁ i) := fun i hi => by
    obtain ⟨k, hk⟩ := (hmem _).1 (hz _ hi)
    obtain rfl : k = i := by_contra fun hne => disjoint_left.1 (hl hne)
      ((hr k).imp fun u hu => congrArg D.inclusion hu)
      (hk ▸ (hql i).imp fun u hu => congrArg D.inclusion hu)
    exact hk
  -- the point on the last circle
  have hr₀ : ∀ i, π₁ i = i₀ → r i = q (π₁ i) := fun i hi => by
    obtain ⟨j, hj⟩ := π₂.surjective i₀
    obtain ⟨k, hk⟩ := (hmem _).1 ((hmem' (r' j)).2 ⟨j, rfl⟩)
    have h1 : D.inclusion (r k) ∈ range (b i₀) := by
      rw [hk, ← hj, ← hπ₂]
      exact (hr' j).imp fun u hu => congrArg D.inclusion hu
    have h2 : π₁ k = i₀ := by_contra fun hne => by
      rw [hrq k hne, hq] at h1
      exact disjoint_left.1 (hb hne) (hpb _) h1
    obtain rfl : k = i := π₁.injective (h2.trans hi.symm)
    refine hD ((h0 ⟨?_, h1⟩).trans ((congrArg p hi.symm).trans (hq _).symm))
    rw [← hi, ← hπ₁]
    exact (hr _).imp fun u hu => congrArg D.inclusion hu
  refine Subtype.ext (hrz.symm.trans ?_)
  rw [show r = q ∘ π₁ from funext fun i => (em (π₁ i = i₀)).elim (hr₀ i) (hrq i)]
  exact ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨π₁, rfl⟩).symm

end Diagram

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}
  {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {A : C(B.Surface, Circle)}

/-- Over the page and beyond the page of the longitude a point is not in the part below the page. -/
theorem pageAngle_notMem (hF : B.IsFrame F) (hAρ : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p)))
    {p : B.Surface} {r : ℝ} (hr : r ∈ Icc (F.s₀ - 2 * π) 0) (hp : A p = Circle.exp r) :
    pageAngle ρ (B.inclusion p) ∉ Ioo (-B.angle) 0 := fun h => by
  have h1 : Circle.exp r = Circle.exp (-pageAngle ρ (B.inclusion p)) := Circle.ext (by
    rw [← hp, hAρ, B.angle_eq, map_neg, neg_neg, Circle.exp_neg, Circle.coe_inv_eq_conj])
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
  have h2 := hF.s₀_eq
  have hπ := Real.pi_pos
  have h3 : (-1 : ℝ) < m := by nlinarith [h.1, h.2, hr.1, hr.2]
  have h4 : (m : ℝ) < 0 := by nlinarith [h.1, h.2, hr.1, hr.2]
  have h3' : (-1 : ℤ) < m := by exact_mod_cast h3
  have h4' : m < 0 := by exact_mod_cast h4
  omega

/-- The moved circles form a system. -/
theorem isSystem_moved {V : Fin (B.number + 1) → Circle → B.Surface}
    {T : Fin B.number → ℝ × ℝ → B.Surface} {h x : Fin B.number → ℝ} (hV : IsDiscFamily F V T h x)
    {Z : Set B.Surface} (D : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Z) {p : B.Surface}
    (hp : p ∉ circleSet fun i => D.map 1 ∘ V i) : MOV.IsSystem {p} fun i => D.map 1 ∘ V i where
  isSmoothEmbedding i := (hV.isSmoothEmbedding i).diffeomorph_comp (D.map 1)
  disjoint i j hij := by
    simp only [range_comp]
    exact (disjoint_image_iff (D.map 1).injective).2 (hV.disjoint hij)
  disjoint_avoid i := disjoint_singleton_right.2 fun h => hp (mem_iUnion.2 ⟨i, h⟩)
  isPreconnected_compl := by
    change IsPreconnected (circleSet fun i => D.map 1 ∘ V i)ᶜ
    rw [HS.circleSet_diffeomorph_comp, ← image_compl_eq (f := D.map 1) (D.map 1).bijective]
    exact hV.isPreconnected.image _ (D.map 1).continuous.continuousOn

/-- **The diagram of a family of discs**, moved by an isotopy. -/
theorem isComplexHeegaardDiagram_moved (hF : B.IsFrame F)
    {V : Fin (B.number + 1) → Circle → B.Surface} {T : Fin B.number → ℝ × ℝ → B.Surface}
    {h x : Fin B.number → ℝ} (hV : IsDiscFamily F V T h x) {Z : Set B.Surface}
    (D : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) Z)
    (hx : CurveFamily.Crosses F.lower fun i => D.map 1 ∘ V i) {p : B.Surface}
    (hp : p ∉ circleSet F.lower ∪ circleSet fun i => D.map 1 ∘ V i) :
    IsComplexHeegaardDiagram (-X.orientation) (B.number + 1) 1
      (tunnelExterior (backTube B.tube) B.tunnel) (tunnelBody (backTube B.tube) B.tunnel)
      (fun i => B.inclusion ∘ F.lower i) (fun i => B.inclusion ∘ D.map 1 ∘ V i)
      (fun _ => B.inclusion p) B.inclusion := by
  have : CompactSpace B.Surface := B.isOfType.compactSpace
  have hs := isSystem_moved hV D fun h => hp (.inr h)
  exact hF.isComplexHeegaardDiagram_of_discs hs.isSmoothEmbedding hs.disjoint
    hs.isPreconnected_compl (fun i => boundsSingularDisc_isotopy (isSmoothEmbedding_level_comp
      B.isCollar.isLocalDiffeomorph B.isCollar.injective B.toLevel).isEmbedding
      (fun x => (B.isCollar.mem_body_iff _ _).2 le_rfl) D (hV.isSmoothEmbedding i).isEmbedding
      (hV.boundsSingularDisc hF i)) hx hp

/-- The last circle, which an isotopy keeps, is parallel to the meridian. -/
theorem apply_last_exp (hF : B.IsFrame F) {V : Fin (B.number + 1) → Circle → B.Surface}
    {T : Fin B.number → ℝ × ℝ → B.Surface} {h x : Fin B.number → ℝ} (hV : IsDiscFamily F V T h x)
    {Z : Set B.Surface} (D : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) (Z ∪ range (V F.μ))) (s : ℝ) :
    D.map 1 (V (Fin.last B.number) (Circle.exp s)) = F.band F.μ (s, 1 / 64) := by
  obtain ⟨δ, σ, hT⟩ := hF.exists_isTubeFrame
  rw [D.map_eq_self 1 _ (.inr ⟨_, by rw [hT.index_eq]⟩), hV.last_eq]
  exact Manifold.circleDescent_exp ((F.isBand F.μ).periodic_graph fun _ => rfl) s

/-- The last circle meets the last lower circle at one point. -/
theorem range_last_inter_eq (hF : B.IsFrame F) {V : Fin (B.number + 1) → Circle → B.Surface}
    {T : Fin B.number → ℝ × ℝ → B.Surface} {h x : Fin B.number → ℝ} (hV : IsDiscFamily F V T h x)
    {Z : Set B.Surface} (D : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) (Z ∪ range (V F.μ))) :
    range (F.lower (Fin.last B.number)) ∩ range (D.map 1 ∘ V (Fin.last B.number)) =
      {F.band F.μ (0, 1 / 64)} := by
  refine eq_singleton_iff_unique_mem.2 ⟨⟨(hF.band_mem_last_iff (by norm_num [abs_lt])).2
    Circle.exp_zero, _, apply_last_exp hF hV D 0⟩, ?_⟩
  rintro _ ⟨h1, c, rfl⟩
  obtain ⟨r, rfl⟩ := Circle.exp_surjective c
  rw [comp_apply, apply_last_exp hF hV, hF.band_mem_last_iff (by norm_num [abs_lt]),
    ← Circle.exp_zero] at h1
  rw [comp_apply, h1, apply_last_exp hF hV]

/-- **The diagram of the moved circles is admissible** when they have tips off the lower circles. -/
theorem isAdmissibleDiagram_moved (hF : B.IsFrame F)
    {V : Fin (B.number + 1) → Circle → B.Surface} {T : Fin B.number → ℝ × ℝ → B.Surface}
    {h x : Fin B.number → ℝ} (hV : IsDiscFamily F V T h x) {Z : Set B.Surface}
    (D : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) (Z ∪ range (V F.μ)))
    (hx : CurveFamily.Crosses F.lower fun i => D.map 1 ∘ V i) {p : B.Surface}
    (hp : p ∉ circleSet F.lower ∪ circleSet fun i => D.map 1 ∘ V i) {N : ℕ} (hN : 0 < N)
    (ht : HasTips (fun i => D.map 1 ∘ V i) F.μ (circleSet F.lower)ᶜ p N) :
    IsAdmissibleDiagram univ F.lower (fun i => D.map 1 ∘ V i) {p} := fun φ hφ h0 => by
  obtain ⟨δ, σ, hT⟩ := hF.exists_isTubeFrame
  have : CompactSpace B.Surface := B.isOfType.compactSpace
  have : ConnectedSpace B.Surface := B.isOfType.connectedSpace
  rw [union_comm] at h0 ⊢
  exact ht.isAdmissibleDiagram hN (isSystem_moved hV D fun h => hp (.inr h))
    ⟨F.lower_isSmoothEmbedding, F.lower_disjoint, fun i => disjoint_singleton_right.2
      fun h => hp (.inl (mem_iUnion.2 ⟨i, h⟩)), F.lower_isPreconnected⟩
    (FloerAnalysis.Isotopy.crosses_swap hx) ((congrArg (fun i => range (D.map 1 ∘ V i) ∩ _)
      hT.index_eq).trans ((inter_comm _ _).trans (range_last_inter_eq hF hV D))) φ
    (isPeriodicDomain_swap hφ) h0

/-- **A vertex over a family of discs**, moved below the page, with a generator that has the classes
of the distinguished generators of the structure that the book supports. -/
theorem exists_discVertex [NeZero B.number] (hK : IsSupportingOpenBook X.orientation α K ρ)
    {b : ∀ x : X.carrier, TangentSpace (𝓡 3) x} (hb : IsBookField K ρ b)
    (hbr : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) b) (hF : B.IsFrame F)
    (hA : IsFrameAngle F (Fin.last B.number) A)
    (hAρ : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p)))
    {V : Fin (B.number + 1) → Circle → B.Surface} {T : Fin B.number → ℝ × ℝ → B.Surface}
    {h x : Fin B.number → ℝ} (hV : IsDiscFamily F V T h x)
    (D : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ)
      ({p | pageAngle ρ (B.inclusion p) ∈ Ioo (-B.angle) 0}ᶜ ∪ range (V F.μ)))
    (hx : CurveFamily.Crosses F.lower fun i => D.map 1 ∘ V i) {k : ℕ} (hk : 2 ≤ k)
    (hadm : IsAdmissibleDiagram univ F.lower (fun i => D.map 1 ∘ V i) {F.bumpPoint k 1})
    {G : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier} (hG : Manifold.IsCompactlySupportedIsotopy (𝓡 3) G)
    (hw : G 1 (B.inclusion (F.bumpPoint k 1)) = X.basepoint) :
    ∃ (m : FloerVertex (reversedBased X.orientation X.basepoint) Flavour.hat
        (Manifold.VectorFieldClass.mk b hbr)) (y : m.diagram.Generator),
      m.diagram.lowerBody = G 1 '' tunnelExterior (backTube B.tube) B.tunnel ∧
      (range fun i => range (m.diagram.inclusion ∘ m.diagram.lower i)) =
        (range fun i => range (G 1 ∘ B.inclusion ∘ F.lower i)) ∧
      (range fun i => range (m.diagram.inclusion ∘ m.diagram.upper i)) =
        (range fun i => range (G 1 ∘ B.inclusion ∘ D.map 1 ∘ V i)) ∧
      (∀ j, (A (T j (1 / 2, 0)) : ℂ).im < 0 ∧ ∃ p ∈ SymmetricProductSpace.points y.1,
        m.diagram.inclusion p = G 1 (B.inclusion (T j (1 / 2, 0)))) ∧
      (∃ p ∈ SymmetricProductSpace.points y.1,
        m.diagram.inclusion p = G 1 (B.inclusion (F.band F.μ (0, 1 / 64)))) ∧
      (∃ hs : y ∈ m.diagram.spinGenerators (Manifold.VectorFieldClass.mk b hbr), ∀ o,
        levelDifferential (orientedCount o m.path) Flavour.hat.levels (hatChain ⟨y, hs⟩) = 0) ∧
      ∀ (n : FloerVertex (reversedBased X.orientation X.basepoint) Flavour.hat
        (Manifold.VectorFieldClass.mk b hbr)) (v : n.diagram.Generator),
        IsContactDiagram X.orientation α n.diagram v → KeepsClasses n v m y := by
  have hπ := Real.pi_pos
  have : CompactSpace B.Surface := B.isOfType.compactSpace
  have : T2Space B.Surface := B.toLevel.toHomeomorph.symm.t2Space
  obtain ⟨σ, hσ⟩ := hF.exists_isBandAngle (fun x hx => (hK.2.1.1 x hx).1.contMDiffWithinAt) hAρ
  have hs₀ : F.s₀ < π := by
    rw [hF.s₀_eq]
    exact B.isUpperBands.angle_mem.2
  obtain ⟨⟨hb1, hb2⟩, -⟩ := bumpPoint_height (n := k) (j := 1) hk
  rw [Nat.cast_one] at hb1 hb2
  have hbp : F.bumpPoint k 1 = F.band F.μ (F.s₀, returnHeight k (1 + 1 / 2)) := by
    rw [WindingFrame.bumpPoint, Nat.cast_one]
  set t := returnHeight k (1 + 1 / 2)
  have ht1 : |t| < 1 := by
    rw [abs_of_pos (by linarith)]
    linarith
  -- the loops and the ribbon
  obtain ⟨Z, hZ, hZl, hC⟩ := hV.exists_leadsToContact hK hb hbr hF hAρ
  obtain ⟨s₁, ⟨g, χ, a, hg, hgu⟩, hs₁⟩ := ((hV.exists_isLoopSystem hF hA hAρ (t := t)
    ⟨by linarith, by linarith⟩ hZ hZl).and (Ioo_mem_nhdsLT (by linarith : F.s₀ - π < 0))).exists
  obtain ⟨U, ε, r, f, -, hε, hr, -, hf⟩ := hg.exists_isSurfaceRibbon
    (by simp [Complex.finrank_real_complex]) Filter.univ_mem one_pos
  have hW : IsOpen {p | (A p : ℂ).im < 0} :=
    isOpen_lt (Complex.continuous_im.comp (continuous_subtype_val.comp A.continuous))
      continuous_const
  obtain ⟨τ, hlead, hfree, hsub, hτ⟩ := ((hC g _ χ a hg (fun j u hu =>
      ⟨(hgu j u hu).2.1, (hgu j u hu).2.2.2⟩) hε hr hf).and
    ((hg.eventually_isFreePage hf hr hε (hV.isDualFamily_lower fun j u hu => (hgu j u hu).1)
      (hV.isDualFamily_upper fun j u hu => (hgu j u hu).2.1) (fun _ => two_pos) fun j =>
        hasLocalDegree_of_signedArea_pos (hV.isLocalDiffeomorphAt j) (hV.signedArea_pos j)).and
    ((hf.eventually_mem hε isClosed_univ hW (inter_subset_right.trans (iUnion_subset fun j => by
      rintro _ ⟨u, hu, rfl⟩
      exact (hgu j u hu).2.2.2.1))).and (Ioo_mem_nhdsGT hε)))).exists
  obtain ⟨R, hR⟩ : ∃ R : Fin (B.number + 1) → ℂ → B.Surface,
      ∀ j, R j.castSucc = ribbonStrip (T j) 2 τ :=
    ⟨Fin.snoc (α := fun _ => ℂ → B.Surface) (fun j => ribbonStrip (T j) 2 τ) fun _ => g 0 0,
      fun j => Fin.snoc_castSucc ..⟩
  -- the isotopy fixes what is over the page
  have hfix : ∀ p, (A p : ℂ).im < 0 → D.map 1 p = p := fun p hp => by
    have h1 : Complex.arg (A p) < 0 := Complex.arg_neg_iff.2 hp
    exact D.map_eq_self 1 p (.inl (pageAngle_notMem hF hAρ
      ⟨by linarith [Complex.neg_pi_lt_arg (A p : ℂ)], h1.le⟩ (Circle.exp_arg _).symm))
  have harc : ∀ p ∈ heightArc F t s₁, D.map 1 p = p := by
    rintro _ ⟨r, hr, rfl⟩
    have h1 := hσ.coreLevel_band (c := F.s₀) hσ.eq_long_iff_band ht1 (s := r) (k := 0)
      ⟨by push_cast; linarith [hr.1], by push_cast; linarith [hr.2, hs₁.2, hA.s₀_mem.1]⟩
    have h2 := hσ.coreLevel_band (c := 2 * π) hA.eq_one_iff_band ht1 (s := r) (k := -1)
      ⟨by push_cast; linarith [hr.1, hA.s₀_mem.1], by push_cast; linarith [hr.2, hs₁.2]⟩
    have h3 := coreLevel_mem F.s₀ (A (F.band F.μ (r, t)))
    have h4 := coreLevel_mem (2 * π) (A (F.band F.μ (r, t)))
    rw [h1] at h3
    rw [h2] at h4
    push_cast at h3 h4
    exact D.map_eq_self 1 _ (.inl (pageAngle_notMem hF hAρ (r := σ (r, t))
      ⟨by linarith [h3.1], by linarith [h4.2]⟩ (hσ.apply_band _ ht1)))
  have hmem : ∀ i p, D.map 1 p = p → (p ∈ range (D.map 1 ∘ V i) ↔ p ∈ range (V i)) :=
    fun i p hp => by
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u, (D.map 1).injective (hu.trans hp.symm)⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u, hp⟩
  have hdisj : Disjoint (heightArc F t s₁)
      (circleSet F.lower ∪ circleSet fun i => D.map 1 ∘ V i) :=
    disjoint_union_right.2 ⟨hA.disjoint_heightArc ht1 hs₁.2, disjoint_iUnion_right.2 fun i =>
      disjoint_left.2 fun p hp h1 => disjoint_left.1 (hV.disjoint_heightArc ⟨hb1.le, hb2⟩) hp
        (mem_iUnion.2 ⟨i, (hmem i p (harc p hp)).1 h1⟩)⟩
  have hp₁ : F.band F.μ (s₁, t) ∈ heightArc F t s₁ :=
    ⟨s₁, ⟨by linarith [hs₁.1], le_rfl⟩, rfl⟩
  have hp₂ : F.bumpPoint k 1 ∈ heightArc F t s₁ :=
    ⟨F.s₀ - 2 * π, ⟨le_rfl, by linarith [hs₁.1]⟩, (band_sub_two_pi F t).trans hbp.symm⟩
  have hconn : IsPreconnected (heightArc F t s₁) := isPreconnected_Icc.image _
    ((F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)).continuousOn
  have hsub' : heightArc F t s₁ ⊆ univ \ (circleSet F.lower ∪ circleSet fun i => D.map 1 ∘ V i) :=
    fun p hp => ⟨mem_univ p, disjoint_left.1 hdisj hp⟩
  -- the vertex
  have hcd := isComplexHeegaardDiagram_moved hF hV D hx (disjoint_left.1 hdisj hp₁)
  obtain ⟨v, h₁, h₂, h₃, h₄⟩ := exists_vertex_of_isComplexHeegaardDiagram
    (Y := reversedBased X.orientation (B.inclusion (F.band F.μ (s₁, t)))) B.number.succ_pos hcd
    (fun φ hφ => hadm φ ⟨hφ.1, by
      rintro _ rfl
      rw [hφ.1 _ (hsub' hp₁) _ (hconn.subset_connectedComponentIn hp₁ hsub' hp₂), hφ.2.1 _ rfl],
      hφ.2.2⟩) rfl (Manifold.VectorFieldClass.mk b hbr)
  have hd : 0 < v.diagram.genus := by
    obtain ⟨i, -⟩ := h₃.superset ⟨(0 : Fin (B.number + 1)), rfl⟩
    exact i.pos
  obtain ⟨e, he, heι⟩ := exists_diffeomorph_of_lowerBody (D := v.diagram) (g := B.number + 1) hd
    B.number.succ_pos (h₁ ▸ hcd)
  have hz : v.diagram.basepoint = e (F.band F.μ (s₁, t)) :=
    v.diagram.isDiagram.complexStructure.isEmbedding.injective (by
      rw [heι]
      exact v.inclusion_basepoint)
  have hlead := hlead v h₂ (by
    simpa only [hR] using ((hfree R hR).moved (D.map 1).toHomeomorph (by
      rw [hf.closure_eq hτ.1 hτ.2.le]
      exact fun p hp => hfix p (hsub p ⟨hp.1, mem_univ p⟩ hp.2))).hasFreePage
        (Fin.castSucc_injective _) F.lower_disjoint e he heι hz h₃ h₄)
  -- the generator
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  obtain ⟨p, hpc, hpl⟩ : ∃ p : Fin (B.number + 1) → B.Surface,
      (∀ j : Fin B.number, p j.castSucc = T j (1 / 2, 0)) ∧
        p (Fin.last B.number) = F.band F.μ (0, 1 / 64) :=
    ⟨Fin.snoc (α := fun _ => B.Surface) (fun j => T j (1 / 2, 0)) (F.band F.μ (0, 1 / 64)),
      fun j => Fin.snoc_castSucc .., Fin.snoc_last ..⟩
  have hlow : ∀ i, p i ∈ range (F.lower i) := fun i => by
    induction i using Fin.lastCases with
    | last =>
      rw [hpl]
      exact (hF.band_mem_last_iff (by norm_num [abs_lt])).2 Circle.exp_zero
    | cast j =>
      rw [hpc, ← hg.apply_half]
      exact ((hgu j _ hhalf).1 _).2 ⟨rfl, rfl⟩
  have hupp : ∀ i, p i ∈ range (D.map 1 ∘ V i) := fun i => by
    induction i using Fin.lastCases with
    | last =>
      exact hpl ▸ ⟨_, apply_last_exp hF hV D 0⟩
    | cast j =>
      rw [hpc, ← hg.apply_half]
      exact (hmem _ _ (hfix _ (hgu j _ hhalf).2.2.2.1)).2 (((hgu j _ hhalf).2.1 _).2 ⟨rfl, rfl⟩)
  have hι : Injective B.inclusion := B.injective_inclusion
  obtain ⟨y, hy, hyu⟩ := exists_generator (D := v.diagram) (i₀ := Fin.last B.number)
    (a := fun i => B.inclusion ∘ F.lower i) (b := fun i => B.inclusion ∘ D.map 1 ∘ V i)
    (p := fun i => B.inclusion (p i))
    (fun i j hij => by
      simp only [range_comp B.inclusion]
      exact (disjoint_image_iff hι).2 (F.lower_disjoint hij))
    (fun i j hij => by
      simp only [range_comp B.inclusion, range_comp (D.map 1)]
      exact (disjoint_image_iff hι).2 ((disjoint_image_iff (D.map 1).injective).2
        (hV.disjoint hij))) h₃ h₄ (fun i => (hlow i).imp fun u hu => congrArg B.inclusion hu)
    (fun i => (hupp i).imp fun u hu => congrArg B.inclusion hu) (by
      simp only [range_comp B.inclusion]
      rw [← image_inter hι, range_last_inter_eq hF hV, image_singleton, hpl])
  have hstrip : ∀ j, ribbonStrip (T j) 2 τ (1 / 2) = p j.castSucc := fun j => by
    rw [hpc]
    simp [ribbonStrip]
  have hmid : middles v.diagram (fun j => B.inclusion ∘ ribbonStrip (T j) 2 τ) = {y} := by
    refine Subset.antisymm (fun z hz => hyu z fun i hi => ?_) (singleton_subset_iff.2 fun j => ?_)
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hi
      rw [← hstrip]
      exact hz j
    · obtain ⟨q, hq, h⟩ := hy j.castSucc
      exact ⟨q, hq, h.trans (congrArg B.inclusion (hstrip j).symm)⟩
  -- the basepoint slides and the isotopy goes on
  obtain ⟨Φ, hΦ, hΦH, hΦw, hΦc⟩ := exists_slide
    (X := reversedBased X.orientation (B.inclusion (F.band F.μ (s₁, t)))) hcd
    hconn hdisj hp₁ hp₂
  have hΘ := isotopy_trans hΦ hG
  set Θ : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier := fun t => (Φ t).trans (G t)
  let d : BasedDiffeomorphism (reversedBased X.orientation (B.inclusion (F.band F.μ (s₁, t))))
      (reversedBased X.orientation X.basepoint) :=
    ⟨Θ 1, (-X.orientation).preserves_of_diffeomorph_family _ hΘ.1 hΘ.2.1 1,
      (congrArg (G 1) hΦw).trans hw⟩
  have hd : d.PushesForward (Manifold.VectorFieldClass.mk b hbr)
      (Manifold.VectorFieldClass.mk b hbr) := isCarriedBy_of_family hΘ.1
    (isCarriedBy_self_of_forall_eq (fun q => by rw [hΘ.2.1]; rfl) _)
  have hcirc : ∀ {c : Fin (v.diagram.genus + 1 - 1) → Circle → v.diagram.Surface}
      {c' : Fin (B.number + 1) → Circle → B.Surface},
      (range fun i => range (v.diagram.inclusion ∘ c i)) = (range fun i =>
        range (B.inclusion ∘ c' i)) →
      (∀ i, range (c' i) ⊆ circleSet F.lower ∪ circleSet fun i => D.map 1 ∘ V i) →
      (range fun i => range ((Θ 1 ∘ v.diagram.inclusion) ∘ c i)) =
        range fun i => range (G 1 ∘ B.inclusion ∘ c' i) := fun {c c'} h hc => by
    have key : ∀ {n : ℕ} (g : Fin n → Circle → X.carrier),
        (range fun i => range (Θ 1 ∘ g i)) = image (Θ 1) '' range fun i => range (g i) := fun g =>
      (congrArg range (funext fun i => range_comp (Θ 1) (g i))).trans (range_comp (image (Θ 1)) _)
    refine (key fun i => v.diagram.inclusion ∘ c i).trans ((congrArg (image (image (Θ 1))) h).trans
      ((key fun i => B.inclusion ∘ c' i).symm.trans
        (congrArg range (funext fun i => congrArg range (funext fun u => ?_)))))
    exact congrArg (G 1) (hΦc _ (hc i (mem_range_self u)))
  have hα : IsContactForm X.orientation α := by
    obtain ⟨-, -, α', ⟨-, -, A', -, hA', rfl, -⟩, -⟩ := hK
    exact hA' 0
  obtain ⟨hspan, hkeep⟩ := hlead.keepsClasses hα hmid hd ⟨Θ, hΘ, rfl⟩
  have hpush : ∀ i, Θ 1 (B.inclusion (p i)) = G 1 (B.inclusion (p i)) := fun i =>
    congrArg (G 1) (hΦc _ (.inl (mem_iUnion.2 ⟨i, hlow i⟩)))
  have hpts : ∀ i, ∃ q ∈ SymmetricProductSpace.points y.1,
      (v.push d hd).diagram.inclusion q = G 1 (B.inclusion (p i)) := fun i => by
    obtain ⟨q, hq, h⟩ := hy i
    exact ⟨q, hq, (congrArg (Θ 1) h).trans (hpush i)⟩
  refine ⟨v.push d hd, y, (congrArg (image (Θ 1)) h₁).trans
    ((image_comp (G 1) (Φ 1) _).trans (congrArg _ hΦH)), hcirc h₃ fun i =>
      subset_union_of_subset_left (subset_iUnion (fun i => range (F.lower i)) i) _,
    hcirc h₄ fun i => subset_union_of_subset_right
      (subset_iUnion (fun i => range (D.map 1 ∘ V i)) i) _,
    fun j => ⟨?_, hpc j ▸ hpts j.castSucc⟩, hpl ▸ hpts (Fin.last _),
    ⟨hspan.1, fun o => (hspan.2 o).mem.2⟩, hkeep⟩
  rw [← hg.apply_half]
  exact (hgu j _ hhalf).2.2.2.1

end RefinedNotions.OpenBookClass

end
