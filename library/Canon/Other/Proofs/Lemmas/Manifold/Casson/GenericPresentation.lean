import Canon.Other.Proofs.Lemmas.Knot.BlackboardDiagram
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.GenericReparam
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Diffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Casson.PairFormula
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.IsotopicTube
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PresentationUnique
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Orientation

/-!
# Pair presentations on links in general position

An ambient isotopy carries tubes and surgery gluings along, so a link may be replaced by an
isotopic one in general position in which every component crosses itself, keeping the presented
manifolds and knots exactly. The diagrams of such a link have no free circles.

## Main results

* `Canon.Link.exists_isGeneric_selfCrossing`
* `Canon.Link.IsSurgeryGluing.transport`
* `Canon.IsPairPresentation.exists_generic`
-/

noncomputable section

open Set Function Filter Canon.Link.IsOpenTubeFamily
open scoped Manifold ContDiff Topology

namespace Canon

/-- A diagram of a link every component of which has a double point has no free circles. -/
theorem LinkDiagram.Visits.numFreeCircles_eq_zero {D : LinkDiagram} {L : Link} (V : D.Visits L)
    (hd : ∀ i, ∃ t ∈ Ico (0 : ℝ) 1, L.IsDoublePoint (i, t)) : D.numFreeCircles = 0 := by
  rw [V.free, Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨i, hi⟩ => ?_⟩
  obtain ⟨t, ht, h⟩ := hd i
  obtain ⟨x, hx⟩ := (V.mem_range (i, t)).2 ⟨ht, h⟩
  exact hi x (congrArg Prod.fst hx)

namespace Link

/-- Every link is carried, with its parameters, by an isotopy with compactly supported end to one
in general position in which every component has a double point. -/
theorem exists_isGeneric_selfCrossing (L : Link) :
    ∃ (L' : Link) (h : L'.numComponents = L.numComponents) (φ : AmbientIsotopy),
      φ.toFun 1 =ᶠ[cocompact (EuclideanSpace ℝ (Fin 3))] id ∧
      (∀ i t, φ.toFun 1 (L.curve i t) = L'.curve (Fin.cast h.symm i) t) ∧
      L'.IsGeneric ∧ ∀ i, ∃ t ∈ Ico (0 : ℝ) 1, L'.IsDoublePoint (i, t) := by
  -- with the framing number one every component crosses itself
  obtain ⟨v, hv, hn⟩ := SpatialFramedLink.exists_framingNumber_eq_apply L fun _ => 1
  obtain ⟨D, P, hP, e₀, hvia⟩ := (⟨L, v, hv⟩ : SpatialFramedLink).exists_representsFramed
  obtain ⟨ψ, g, H, hF⟩ := hvia.symm
  let e : Fin L.numComponents ≃ Fin P.numComponents := e₀.symm
  have hnum : ∀ i, (P.blackboard hP.1.immersed).framingNumber (e i) = 1 := fun i =>
    (SpatialFramedLink.framingNumber_eq_of_isotopy (F := ⟨L, v, hv⟩)
      (G := P.blackboard hP.1.immersed) e₀.symm ψ g H hF i).trans (hn i)
  obtain ⟨θ, hθ⟩ := exists_ambientIsotopy_curve_eq e ψ g H
  obtain ⟨φ, hφc, hφ⟩ := θ.exists_compactEnd_eqOn L.isCompact_image
  let L' : Link :=
    { numComponents := L.numComponents
      curve := fun i => P.curve (e i)
      smooth := fun i => P.smooth _
      periodic := fun i => P.periodic _
      deriv_ne_zero := fun i => P.deriv_ne_zero _
      eq_imp := fun i j s t hst => ⟨e.injective (P.eq_imp _ _ s t hst).1,
        (P.eq_imp _ _ s t hst).2⟩ }
  refine ⟨L', rfl, φ, hφc, fun i t => (hφ.self_of_nhdsSet (mem_iUnion.2 ⟨i, t, rfl⟩)).trans
    (hθ i t), hP.1.of_follows (e := e) fun k t => ⟨id, differentiableAt_id, .rfl⟩, fun i => ?_⟩
  obtain ⟨V⟩ := hP.nonempty_visits
  obtain ⟨c, hc⟩ : ∃ c, (V.strand (c, true)).1 = e i ∧ (V.strand (c, false)).1 = e i := by
    by_contra hno
    push Not at hno
    have h := hnum i
    rw [V.framingNumber_blackboard, Finset.sum_eq_zero fun c _ => if_neg fun hc => hno c hc.1 hc.2]
      at h
    exact zero_ne_one h
  obtain ⟨ht, q, hq, hne, hsh⟩ := (V.mem_range _).1 ⟨(c, true), rfl⟩
  refine ⟨(V.strand (c, true)).2, ht, (e.symm q.1, q.2), hq, ?_, ?_⟩
  · rintro ⟨he, hk⟩
    exact hne ⟨by rw [← e.apply_symm_apply q.1, show e.symm q.1 = i from he, hc.1], hk⟩
  · have hs : ∀ j, L'.shadow j = P.shadow (e j) := fun _ => rfl
    rw [hs, hs, e.apply_symm_apply, ← hc.1]
    exact hsh

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M}
  {L L' : Link} {e : Fin L.numComponents ≃ Fin L'.numComponents} {φ : AmbientIsotopy}
  {T : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {f : Fin L.numComponents → ℤ}

/-- An isotopy which respects the parameters carries framed tubes along. -/
theorem HasTubeFramings.transport (h : L.HasTubeFramings T f)
    (H : ∀ i t, φ.toFun 1 (L.curve i t) = L'.curve (e i) t) :
    L'.HasTubeFramings (fun j p => φ.toFun 1 (T (e.symm j) p)) (f ∘ e.symm) :=
  h.pulledTube (e := e.symm) (ψ := φ.symm) (g := fun _ => CircleReparam.id) fun j t => by
    show φ.invFun 1 (L'.curve j t) = _
    rw [← e.apply_symm_apply j, ← H, φ.left_inv, e.symm_apply_apply]
    rfl

/-- A diffeomorphism of the sphere that extends the end of an isotopy carries a surgery gluing
along. -/
theorem IsSurgeryGluing.transport {ψ : SphereThree → M}
    {σ : Fin L.numComponents → ℝ × ℂ → M} (g : L.IsSurgeryGluing o T ψ σ)
    (H : ∀ i t, φ.toFun 1 (L.curve i t) = L'.curve (e i) t)
    (Φ : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree)
    (hΦ : ∀ p, Φ (toSphereThree p) = toSphereThree (φ.toFun 1 p)) :
    L'.IsSurgeryGluing o (fun j p => φ.toFun 1 (T (e.symm j) p)) (ψ ∘ Φ.symm)
      fun j => σ (e.symm j) := by
  have hΦ' : ∀ p, Φ.symm (toSphereThree (φ.toFun 1 p)) = toSphereThree p := fun p => by
    rw [← hΦ, Φ.symm_apply_apply]
  have himg : Φ '' L.sphereImage = L'.sphereImage := by
    simp only [sphereImage, ← image_eq_of_isotopy e φ (fun _ => CircleReparam.id) H, image_image,
      hΦ]
  have hs : ∀ q, q ∈ L'.sphereImage ↔ Φ.symm q ∈ L.sphereImage := fun q => by
    rw [← himg]
    exact ⟨by rintro ⟨y, hy, rfl⟩; rwa [Φ.symm_apply_apply],
      fun h => ⟨_, h, Φ.apply_symm_apply q⟩⟩
  have hext : (ψ ∘ Φ.symm) '' L'.sphereImageᶜ = ψ '' L.sphereImageᶜ := by
    rw [image_comp]
    congr 1
    refine subset_antisymm ?_ fun y hy => ⟨Φ y, fun h => hy ?_, Φ.symm_apply_apply y⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact fun h => hq ((hs q).2 h)
    · simpa using (hs _).1 h
  refine
    { tubes := g.tubes.pulledTube (e := e.symm) (ψ := φ.symm)
        (g := fun _ => CircleReparam.id) fun j t => ?_
      exterior_localDiffeomorph := fun q hq =>
        (Φ.symm.isLocalDiffeomorph q).comp _ _ (g.exterior_localDiffeomorph _ (mt (hs q).2 hq))
      exterior_injective := fun a ha b hb h => Φ.symm.injective
        (g.exterior_injective (mt (hs a).2 ha) (mt (hs b).2 hb) h)
      exterior_oriented := fun x hx => ?_
      solid_localDiffeomorph := fun j => g.solid_localDiffeomorph _
      solid_periodic := fun j => g.solid_periodic _
      gluing := fun j t u r hr => ?_
      core_eq_imp := fun i j s t h => ?_
      core_notMem := fun i t => hext ▸ g.core_notMem _ t
      cover := fun x => ?_ }
  · show φ.invFun 1 (L'.curve j t) = _
    rw [← e.apply_symm_apply j, ← H, φ.left_inv, e.symm_apply_apply]
    rfl
  · have hx' : φ.invFun 1 x ∉ L.image := fun h => hx <| by
      rw [← image_eq_of_isotopy e φ (fun _ => CircleReparam.id) H]
      exact ⟨_, h, φ.right_inv 1 x⟩
    have hd : MDifferentiableAt (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (φ.invFun 1 x) :=
      ((g.exterior_localDiffeomorph _ fun ⟨y, hy, he⟩ =>
        hx' (toSphereThree_injective he ▸ hy)).mdifferentiableAt (by simp)).comp _
        ((contMDiff_toSphereThree _).mdifferentiableAt (by simp))
    have hp : PreservesOrientationAt (standardOrientation 3) o
        ((ψ ∘ Φ.symm) ∘ toSphereThree) x :=
      ((g.preservesOrientationAt hx').comp (f := φ.invFun 1)
        (φ.symm.preservesOrientationAt_toFun 1 x) hd
        (((φ.symm.smooth_at 1).contMDiff x).mdifferentiableAt (by simp))).congr
        (Eventually.of_forall fun y => by
          show ψ (Φ.symm (toSphereThree y)) = ψ (toSphereThree (φ.invFun 1 y))
          conv_lhs => rw [← φ.right_inv 1 y, hΦ'])
    exact isPositiveFrame_differential_single hp
  · rw [g.gluing _ t u r hr, comp_apply, hΦ']
  · obtain ⟨hij, hk⟩ := g.core_eq_imp _ _ s t h
    exact ⟨e.symm.injective hij, hk⟩
  · rw [hext]
    rcases g.cover x with h | ⟨i, t, h⟩
    exacts [.inl h, .inr ⟨e i, t, by rwa [e.symm_apply_apply]⟩]

end Link

/-- A pair presentation has one on a link in general position in which every component has a
double point, of the same knot and presenting the same coefficient-one surgeries. -/
theorem IsPairPresentation.exists_generic {M : OrientedHomologySphere} {K : Set M.carrier}
    {L : Link} {k₀ : Fin L.numComponents} {f : Fin L.numComponents → ℤ}
    (h : IsPairPresentation M K L k₀ f) :
    ∃ (L' : Link) (k₀' : Fin L'.numComponents) (f' : Fin L'.numComponents → ℤ),
      L'.IsGeneric ∧ (∀ i, ∃ t ∈ Ico (0 : ℝ) 1, L'.IsDoublePoint (i, t)) ∧
        L'.numComponents = L.numComponents ∧
        IsPairPresentation M K L' k₀' f' ∧ PresentsUnitSurgeries L k₀ f L' k₀' f' := by
  obtain ⟨⟨n, γ, h₁, h₂, h₃, h₄⟩, hn, φ, hφc, H, hgen, hd⟩ := L.exists_isGeneric_selfCrossing
  change n = L.numComponents at hn
  subst hn
  set L' : Link := ⟨L.numComponents, γ, h₁, h₂, h₃, h₄⟩
  obtain ⟨T, ψ, σ, hT, hl, g, rfl⟩ := id h.gluing
  obtain ⟨Φ, hΦ, -⟩ := AmbientIsotopy.exists_sphereDiffeomorph hφc
  have ho := φ.isOrientationPreserving_of_toSphereThree Φ hΦ
  have H' : ∀ i t, φ.toFun 1 (L.curve i t) = L'.curve ((Equiv.refl _) i) t := H
  set T' : Fin L'.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) :=
    fun j p => φ.toFun 1 (T j p)
  have htube : ∀ j, sphereTube T' j = Φ ∘ sphereTube T j := fun j => funext fun q => (hΦ _).symm
  refine ⟨L', k₀, f, hgen, hd, rfl, ⟨h.knot, h.unit, fun i j hij => ?_, T', ψ ∘ Φ.symm, σ,
    hT.transport (L' := L') H', ⟨fun j => ?_, fun i j hij => ?_, inferInstance⟩, ?_, ?_⟩, ?_⟩
  · exact (Link.linkingNumber_eq_of_isotopy (L := L) (L' := L') (Equiv.refl _) φ
      (fun _ => CircleReparam.id) H' hij).trans (h.linking i j hij)
  · rw [htube]
    exact (hl.tube j).comp_of_range_subset (subset_univ _) Φ.injective.injOn
      (fun p _ => Φ.isLocalDiffeomorph p) fun p _ => ho p
  · show Disjoint (range (sphereTube T' i)) (range (sphereTube T' j))
    rw [htube, htube, range_comp, range_comp]
    exact (hl.disjoint hij).image Φ.injective.injOn (subset_univ _) (subset_univ _)
  · exact Link.IsSurgeryGluing.transport (L := L.sublink (L.otherComponents k₀))
      (L' := L'.sublink (L.otherComponents k₀)) (e := Equiv.refl _) g
      (fun a t => H' ((L.otherComponents k₀).orderEmbOfFin rfl a) t) Φ hΦ
  · rw [htube, image_comp]
    simp only [coreCircle, ← range_comp]
    exact congrArg range (funext fun z => congrArg ψ (Φ.symm_apply_apply _))
  · rintro N ⟨τ, ψN, σN, hτ, gN⟩
    exact ⟨_, _, _, hτ.transport (L' := L') H', gN.transport H' Φ hΦ⟩

end Canon

end
