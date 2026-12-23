/-
From boundary tangles over the surface with discs removed to generalized framed links.
-/
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Skein.MarkedEnds
import Canon.Lemmas.Skein.RogerYang.Transfer.Holes
import Canon.Lemmas.Skein.TangleStack
import Canon.Skein.RogerYang

/-!
# Boundary tangles as generalized framed links

A boundary tangle over the surface with discs removed, with ends over the punctures, is a
generalized framed link of the punctured surface.  Isotopies, crossing triples and trivial loops
are kept, so the skein module of these tangles maps linearly to that of arcs and links, at the
parameter `A = s ^ 2`.

## Main definitions

* `Skein.RogerYang.Holes.incl`: the inclusion of the thickened surfaces.
* `Skein.RogerYang.Holes.orientation`: the orientation induced on the body.
* `Skein.RogerYang.Holes.push`: the link given by a tangle.
* `Skein.RogerYang.Holes.transfer`: the linear map of skein modules.

## Main results

* `Skein.RogerYang.Holes.transfer_mk`: its value on the class of a tangle.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace Skein.RogerYang.Holes

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar} (H : Holes V)

/-- The inclusion of the thickened body in the thickened surface. -/
def incl : H.body × ℝ → Sbar × ℝ :=
  Prod.map Subtype.val id

theorem contMDiff_incl :
    ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ H.incl :=
  H.contMDiff_val.prodMap contMDiff_id

omit [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
theorem injective_incl : Function.Injective H.incl :=
  Subtype.val_injective.prodMap Function.injective_id

/-- The orientation of the body for which the inclusion preserves orientations. -/
def orientation (o : Manifold.Orientation (𝓡 2) Sbar) : Manifold.Orientation (𝓡∂ 2) H.body :=
  o.comap Subtype.val (H.contMDiff_val.of_le (by simp)) H.bijective_mfderiv_val

/-- The inclusion of the thickened body preserves orientations. -/
theorem preserves_incl (o : Manifold.Orientation (𝓡 2) Sbar) :
    (thickenedOrientation (H.orientation o)).Preserves (thickenedOrientation o) H.incl :=
  (Orientation.preserves_comap o _ _ _).prodMap (Orientation.preservesAt_id _)
    (H.contMDiff_val.mdifferentiable (by simp)) mdifferentiable_id

theorem injective_mfderiv_incl (x : H.body × ℝ) :
    Function.Injective
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) H.incl x) := by
  rw [incl, mfderiv_prodMap ((H.contMDiff_val.mdifferentiable (by simp)) x.1) mdifferentiableAt_id,
    mfderiv_id]
  exact (H.bijective_mfderiv_val x.1).1.prodMap Function.injective_id

/-- An interior point of the thickened body does not lie over a puncture. -/
theorem incl_fst_notMem {x : H.body × ℝ}
    (hx : ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).IsInteriorPoint x) : (H.incl x).1 ∉ V := fun h =>
  ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x |>.1 hx
    (TangleStack.mem_boundary_prod_real_iff.2 (H.marks_subset_boundary h))

/-- A parametrised tangle, seen in the surface, is a parametrised generalized framed link. -/
theorem isLinkParam_incl {n m : ℕ} {c : Fin n → ℝ × ℝ → H.body × ℝ}
    {a : Fin m → ℝ × ℝ → H.body × ℝ} (h : IsTangleParam (𝓡∂ 2) H.marks c a) :
    IsLinkParam V (fun i => H.incl ∘ c i) (fun j => H.incl ∘ a j) := by
  obtain ⟨⟨hc, hsm, hinj, hemb, hbd, hdisj⟩, hend, hmono, -⟩ := h
  have hint : ∀ x ∈ bandSet c, ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).IsInteriorPoint x := by
    rintro x ⟨i, s, t, ht, rfl⟩
    exact hc.2.2.2.2 i s t ht
  refine ⟨hc.comp_of_injOn H.contMDiff_incl H.injective_incl.injOn
      (fun x _ => H.injective_mfderiv_incl x) fun x _ => BoundarylessManifold.isInteriorPoint,
    ?_, fun j => H.contMDiff_incl.comp_contMDiffOn (hsm j), fun j p hp => ?_,
    fun j j' p hp p' hp' e => hemb j j' p hp p' hp' (H.injective_incl e),
    fun j p hp => ⟨fun hV => ?_, fun ht => ?_⟩,
    fun j t ht s hs => congrArg Subtype.val (hend j t ht s hs).2,
    fun j t ht => hmono j t ht, ?_⟩
  · rw [TangleStack.bandSet_comp]
    rintro _ ⟨x, hx, rfl⟩
    exact H.incl_fst_notMem (hint x hx)
  · rw [mfderiv_comp_mfderivWithin p (H.contMDiff_incl.mdifferentiable (by simp) _)
      ((hsm j p hp).mdifferentiableWithinAt (by simp))
      (TangleStack.uniqueMDiffOn_bandRect p hp)]
    exact (H.injective_mfderiv_incl _).comp (hinj j p hp)
  · exact (hbd j p hp).1 (TangleStack.mem_boundary_prod_real_iff.2 (H.marks_subset_boundary hV))
  · obtain ⟨t, s⟩ := p
    exact (hend j t (by simpa using ht) s hp.2).1
  · rw [TangleStack.bandSet_comp, TangleStack.arcBandSet_comp]
    exact (disjoint_image_iff H.injective_incl).2 hdisj

/-- The generalized framed link given by a boundary tangle over the body. -/
def push (T : MarkedTangle (𝓡∂ 2) H.marks) : Link V :=
  ⟨H.incl '' T.1.1, by
    obtain ⟨n, m, c, a, σ, h, e, -⟩ := T.2
    exact ⟨n, m, _, _, H.isLinkParam_incl h, by rw [e, TangleStack.bandSystemSet_comp]⟩⟩

/-- Isotopic tangles give isotopic links. -/
theorem isotopicB_push {T T' : MarkedTangle (𝓡∂ 2) H.marks} (h : T.IsotopicB T') :
    (H.push T).IsotopicB (H.push T') := by
  obtain ⟨n, m, c, a, σ, ⟨hc, ha⟩, hp, e0, e1⟩ := h
  exact ⟨n, m, fun u i => H.incl ∘ c u i, fun u j => H.incl ∘ a u j,
    ⟨fun i => H.contMDiff_incl.comp (hc i), fun j => H.contMDiff_incl.comp_contMDiffOn (ha j)⟩,
    fun u hu => H.isLinkParam_incl (hp u hu),
    by rw [TangleStack.bandSystemSet_comp]; exact congrArg (fun T => H.incl '' T.1) e0,
    by rw [TangleStack.bandSystemSet_comp]; exact congrArg (fun T => H.incl '' T.1) e1⟩

variable (o : Manifold.Orientation (𝓡 2) Sbar)

/-- An oriented ball of the thickened body gives one of the thickened surface which misses the
lines over the punctures. -/
theorem isOrientedBall_incl {φ : EuclideanSpace ℝ (Fin 3) → H.body × ℝ}
    (hφ : IsOrientedBall (thickenedOrientation (H.orientation o)) φ) :
    IsOrientedBall (thickenedOrientation o) (H.incl ∘ φ) ∧
      ∀ p ∈ standardBall, ((H.incl ∘ φ) p).1 ∉ V :=
  ⟨hφ.comp H.contMDiff_incl H.injective_incl (H.preserves_incl o),
    fun _ _ => H.incl_fst_notMem
      (isInteriorPoint_of_preserves hφ.1 hφ.2.1 BoundarylessManifold.isInteriorPoint)⟩

/-- Skein triples of tangles give crossing triples of links. -/
theorem isCrossingTriple_push {Tp TA TB : MarkedTangle (𝓡∂ 2) H.marks}
    (h : StatedTangle.IsSkeinTriple (H.orientation o) Tp TA TB) :
    IsCrossingTriple o (H.push Tp) (H.push TA) (H.push TB) := by
  obtain ⟨φ, hφ, ⟨n, m, c, a, hca, hTp, hover, hunder⟩, e1, e2, e3, e4, e5, -, -⟩ := h
  have hj := H.injective_incl
  have hcross : ∀ σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      IsCrossStrip c φ σ ∨ IsArcCrossStrip a φ σ →
        IsCrossStrip (fun i => H.incl ∘ c i) (H.incl ∘ φ) σ ∨
          IsArcCrossStrip (fun j => H.incl ∘ a j) (H.incl ∘ φ) σ := by
    rintro σ (⟨i, t₀, k, e, h1, h2, h3⟩ | ⟨j, t₀, k, e, h1, h2, h3⟩)
    · exact .inl ⟨i, t₀, k, e, h1, h2, fun t ht s hs => congrArg H.incl (h3 t ht s hs)⟩
    · exact .inr ⟨j, t₀, k, e, h1, h2, fun t ht s hs =>
        ⟨(h3 t ht s hs).1, (h3 t ht s hs).2.1, congrArg H.incl (h3 t ht s hs).2.2⟩⟩
  have hin : ∀ {T : MarkedTangle (𝓡∂ 2) H.marks} {P : Set (EuclideanSpace ℝ (Fin 3))},
      T.1.1 ∩ φ '' standardBall = φ '' P →
      (H.push T).1 ∩ (H.incl ∘ φ) '' standardBall = (H.incl ∘ φ) '' P := fun {T P} e => by
    rw [image_comp, image_comp, ← e, image_inter hj]
    rfl
  have hout : ∀ {T : MarkedTangle (𝓡∂ 2) H.marks},
      (H.push T).1 \ (H.incl ∘ φ) '' standardBall = H.incl '' (T.1.1 \ φ '' standardBall) :=
    fun {T} => by rw [image_comp, image_sdiff hj]; rfl
  refine ⟨H.incl ∘ φ, (H.isOrientedBall_incl o hφ).1, (H.isOrientedBall_incl o hφ).2,
    ⟨n, m, _, _, H.isLinkParam_incl hca, ?_, hcross _ hover, hcross _ hunder⟩,
    hin e1, hin e2, hin e3, by rw [hout, hout, e4], by rw [hout, hout, e5]⟩
  rw [TangleStack.bandSystemSet_comp, ← hTp]
  rfl

/-- Unions with trivial loops give unions with trivial knots. -/
theorem isTrivialLoopUnion_push {T T' : MarkedTangle (𝓡∂ 2) H.marks}
    (h : StatedTangle.IsTrivialLoopUnion (H.orientation o) T T') :
    IsTrivialLoopUnion o (H.push T) (H.push T') := by
  obtain ⟨φ, hφ, hd, e, -⟩ := h
  refine ⟨H.incl ∘ φ, (H.isOrientedBall_incl o hφ).1, (H.isOrientedBall_incl o hφ).2, ?_, ?_⟩
  · rw [image_comp]
    exact (disjoint_image_iff H.injective_incl).2 hd
  · show H.incl '' T'.1.1 = H.incl '' T.1.1 ∪ _
    rw [e, image_union, image_comp]

/-- The map of isotopy classes. -/
def pushClass : StatedTangle.Class (𝓡∂ 2) H.marks Unit → LinkClass V :=
  Quot.map H.push fun _ _ h => H.isotopicB_push h

variable (R : Type*) [CommRing R] (s : Rˣ) (u : V → Rˣ)

theorem relSubmodule_le_comap :
    TangleSkein.relSubmodule (H.orientation o) H.marks Unit R (s ^ 2) ≤
      (Submodule.span R (relators o R s u)).comap (Finsupp.lmapDomain R R H.pushClass) := by
  refine Submodule.span_le.2 ?_
  have h4 : ((s ^ 4 : Rˣ) : R) + ((s⁻¹ ^ 4 : Rˣ) : R) =
      ((s ^ 2 : Rˣ) : R) * ((s ^ 2 : Rˣ) : R) +
        (((s ^ 2)⁻¹ : Rˣ) : R) * (((s ^ 2)⁻¹ : Rˣ) : R) := by
    rw [← Units.val_mul, ← Units.val_mul, ← pow_add, ← inv_pow, ← pow_add]
  have hsingle : ∀ T : MarkedTangle (𝓡∂ 2) H.marks,
      Finsupp.lmapDomain R R H.pushClass (Finsupp.single (Quot.mk _ T) (1 : R)) =
        Finsupp.single (LinkClass.mk (H.push T)) 1 := fun T => Finsupp.mapDomain_single
  rintro x (⟨Tp, TA, TB, h, rfl⟩ | ⟨T, T', h, rfl⟩)
  · refine Submodule.mem_comap.2 ?_
    erw [map_sub, map_sub, map_smul, map_smul]
    refine Submodule.subset_span (Or.inl (Or.inl (Or.inl
      ⟨_, _, _, H.isCrossingTriple_push o h, ?_⟩)))
    erw [hsingle, hsingle, hsingle]
    rw [inv_pow]
  · refine Submodule.mem_comap.2 ?_
    erw [map_add, map_smul]
    refine Submodule.subset_span (Or.inl (Or.inr
      ⟨_, _, H.isTrivialLoopUnion_push o h, ?_⟩))
    erw [hsingle, hsingle]
    rw [h4]

/-- **The transfer**: the linear map from the skein module of tangles over the body to the skein
module of arcs and links. -/
def transfer :
    TangleSkein (H.orientation o) H.marks Unit R (s ^ 2) →ₗ[R] SkeinModule o R s u :=
  Submodule.mapQ _ _ (Finsupp.lmapDomain R R H.pushClass) (H.relSubmodule_le_comap o R s u)

/-- The transfer sends the class of a tangle to the class of its link. -/
theorem transfer_mk (T : MarkedTangle (𝓡∂ 2) H.marks) :
    H.transfer o R s u (TangleSkein.mk _ _ _ R (s ^ 2) T) =
      SkeinModule.mk o R s u (H.push T) :=
  congrArg Submodule.Quotient.mk Finsupp.mapDomain_single

end Skein.RogerYang.Holes
