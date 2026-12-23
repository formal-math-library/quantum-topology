/-
Framed links of a thickened surface as links of a marked surface: the homomorphism from the skein
algebra of the surface to the skein algebra of the marked surface, and the kink in the thickened
half-plane.
-/
import Canon.Skein.MarkedSkein
import Canon.Lemmas.Skein.BoundaryParallel
import Canon.Lemmas.Skein.HalfPlaneDisc
import Canon.Lemmas.Skein.Algebra
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.Kink.Triple
import Canon.Lemmas.Manifold.HalfSpaceT2

/-!
# Closed links of a marked surface

A framed link of the thickened surface `F × ℝ` is a link of the marked surface `(F, B)`, whatever
the marked points: it has no component with ends.  Isotopies of framed links, skein triples of
framed links and unions with a trivial framed knot are isotopies, skein triples and such unions
of links of the marked surface.  Hence the class of a framed link in the skein algebra of `F`
determines its class in the skein algebra of `(F, B)`, by a homomorphism of algebras from
`S(F)` to the opposite of `S(F, B)`: the first factor of a product lies on top in `S(F)`, the
second in `S(F, B)`.

Every relation between classes of framed links therefore holds for links of a marked surface.
This is used for the kink: the image in the thickened closed half-plane of the framed knot of
`ℝ³` with one crossing of `Canon.Lemmas.Skein.Kink.Triple` has the class `A³ (A² + A⁻²)` times
the unit, which is `-A³` times the class of a trivial framed knot.

## Main results

* `Skein.FramedLink.isMarkedLink`: a framed link of `F × ℝ` is a link of `(F, B)`.
* `Skein.MarkedLinkClass.mk_eq_mk_of_framedLink_isotopic`: isotopic framed links have the same
  class as links of `(F, B)`.
* `Skein.MarkedLink.IsSkeinTriple.of_framedLink`, `Skein.MarkedLink.IsTrivialUnion.of_framedLink`:
  the two kinds of skein relations of framed links are skein relations of `(F, B)`.
* `Skein.MarkedSkeinModule.mk_skeinTriple`, `Skein.MarkedSkeinModule.mk_trivialUnion`: the two
  skein relations between classes of links of a marked surface.
* `Skein.MarkedSkeinModule.exists_algHom_skeinAlgebra`: the homomorphism `S(F) → S(F, B)ᵐᵒᵖ`.
* `Skein.HalfPlaneBand.isSkeinTriple_image_halfPlaneBall`,
  `Skein.HalfPlaneBand.mk_image_halfPlaneBall`: skein triples and classes of framed links of
  `ℝ³` in the thickened closed half-plane.
* `Skein.HalfPlaneBand.mk_image_kink`: the class of the kink in the thickened half-plane.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

section Links

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {B : Set F}

/-- A framed link of the thickened surface is a link of the marked surface, whatever the marked
points. -/
theorem FramedLink.isMarkedLink (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    IsMarkedLink I B (K : Set (F × ℝ)) := by
  obtain ⟨n, c, hc, hK⟩ := K.exists_bands
  have hK : (K : Set (F × ℝ)) = bandSet c := hK
  rw [hK]
  exact hc.isMarkedLink

/-- An isotopy of bands between two framed links of the thickened surface is an isotopy between
them as links of the marked surface. -/
theorem MarkedLink.isotopic_of_bandIsotopic {K K' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (h : K.BandIsotopic K') {L L' : MarkedLink I B} (hL : (K : Set (F × ℝ)) = L.1)
    (hL' : (K' : Set (F × ℝ)) = L'.1) : L.IsotopicB L' := by
  obtain ⟨n, G, hG, hfam, h0, h1⟩ := h
  exact ⟨n, 0, G, fun _ => Fin.elim0, ⟨hG, fun j => j.elim0⟩,
    fun u hu => (hfam u hu).isMarkedLinkParam,
    by rw [← hL, h0, HalfPlaneBand.bandSystemSet_elim0_right],
    by rw [← hL', h1, HalfPlaneBand.bandSystemSet_elim0_right]⟩

/-- Isotopic framed links of the thickened surface have the same isotopy class as links of the
marked surface. -/
theorem MarkedLinkClass.mk_eq_mk_of_framedLink_isotopic
    {K K' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} (h : K.IsotopicB K') :
    ∀ L L' : MarkedLink I B, (K : Set (F × ℝ)) = L.1 → (K' : Set (F × ℝ)) = L'.1 →
      MarkedLinkClass.mk L = MarkedLinkClass.mk L' := by
  induction h with
  | rel S T hST =>
    intro L L' hL hL'
    exact Quot.sound (MarkedLink.isotopic_of_bandIsotopic hST hL hL')
  | refl S =>
    intro L L' hL hL'
    rw [Subtype.ext (hL.symm.trans hL')]
  | symm S T _ ih =>
    intro L L' hL hL'
    exact (ih L' L hL' hL).symm
  | trans S T V _ _ ih₁ ih₂ =>
    intro L L' hL hL'
    exact (ih₁ L ⟨T, T.isMarkedLink⟩ hL rfl).trans (ih₂ ⟨T, T.isMarkedLink⟩ L' rfl hL')

variable [FiniteDimensional ℝ E] [IsManifold I ∞ F] {o : Manifold.Orientation I F}

/-- A skein triple of framed links of the thickened surface is a skein triple of links of the
marked surface. -/
theorem MarkedLink.IsSkeinTriple.of_framedLink
    {Kp K0 Ki : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (h : Skein.IsSkeinTriple (thickenedOrientation o) Kp K0 Ki) {Lp L0 Li : MarkedLink I B}
    (hp : (Kp : Set (F × ℝ)) = Lp.1) (h0 : (K0 : Set (F × ℝ)) = L0.1)
    (hi : (Ki : Set (F × ℝ)) = Li.1) : MarkedLink.IsSkeinTriple o Lp L0 Li := by
  obtain ⟨φ, hφ, ⟨n, b, hb, hL, hover, hunder⟩, h1, h2, h3, h4, h5⟩ := h
  refine ⟨φ, hφ, ⟨n, 0, b, Fin.elim0, hb.isMarkedLinkParam, ?_, Or.inl hover, Or.inl hunder⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hp, hL, HalfPlaneBand.bandSystemSet_elim0_right]
  · rw [← hp]; exact h1
  · rw [← h0]; exact h2
  · rw [← hi]; exact h3
  · rw [← hp, ← h0]; exact h4
  · rw [← hp, ← hi]; exact h5

/-- A union of a framed link of the thickened surface with a trivial framed knot is such a
union of links of the marked surface. -/
theorem MarkedLink.IsTrivialUnion.of_framedLink {K K' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (h : Skein.IsTrivialUnion (thickenedOrientation o) K K') {L L' : MarkedLink I B}
    (hL : (K : Set (F × ℝ)) = L.1) (hL' : (K' : Set (F × ℝ)) = L'.1) :
    MarkedLink.IsTrivialUnion o L L' := by
  obtain ⟨φ, hφ, hd, hK'⟩ := h
  exact ⟨φ, hφ, by rw [← hL]; exact hd, by rw [← hL, ← hL']; exact hK'⟩

end Links

namespace MarkedSkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] {B : Set F} (o : Manifold.Orientation I F)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- The skein relation in the skein module of a marked surface: `[L₊] = A [L₀] + A⁻¹ [L∞]` for
a skein triple. -/
theorem mk_skeinTriple {Lp L0 Li : MarkedLink I B} (h : MarkedLink.IsSkeinTriple o Lp L0 Li) :
    mk o R A Lp = (A : R) • mk o R A L0 + ((A⁻¹ : Rˣ) : R) • mk o R A Li := by
  have hx : Finsupp.single (MarkedLinkClass.mk Lp) (1 : R) -
      (A : R) • Finsupp.single (MarkedLinkClass.mk L0) 1 -
      ((A⁻¹ : Rˣ) : R) • Finsupp.single (MarkedLinkClass.mk Li) 1 ∈
      Submodule.span R (markedSkeinRelators o B R A) :=
    Submodule.subset_span (Or.inl ⟨Lp, L0, Li, h, rfl⟩)
  have h0 := (Submodule.Quotient.mk_eq_zero _).2 hx
  rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
    Submodule.Quotient.mk_smul, sub_sub, sub_eq_zero] at h0
  exact h0

/-- The relation removing a trivial framed knot in the skein module of a marked surface:
`[L ⊔ O] = -(A² + A⁻²) [L]`. -/
theorem mk_trivialUnion {L L' : MarkedLink I B} (h : MarkedLink.IsTrivialUnion o L L') :
    mk o R A L' =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • mk o R A L) := by
  have hx : Finsupp.single (MarkedLinkClass.mk L') (1 : R) +
      ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        Finsupp.single (MarkedLinkClass.mk L) 1 ∈
      Submodule.span R (markedSkeinRelators o B R A) :=
    Submodule.subset_span (Or.inr ⟨L, L', h, rfl⟩)
  have h0 := (Submodule.Quotient.mk_eq_zero _).2 hx
  rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, add_eq_zero_iff_eq_neg] at h0
  exact h0

/-- **From the skein algebra of a surface to that of a marked surface**, as a linear map.
There is a linear map from the skein algebra of the oriented surface `F` to the skein module of
the marked surface `(F, B)` which sends the class of every framed link of the thickened surface
to its class as a link of `(F, B)`. -/
theorem exists_linearMap_skeinAlgebra (B : Set F) :
    ∃ f : SkeinAlgebra o R A →ₗ[R] MarkedSkeinModule o B R A,
      ∀ (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L : MarkedLink I B),
        (K : Set (F × ℝ)) = L.1 →
          f (SkeinModule.mk (thickenedOrientation o) R A K) = mk o R A L := by
  let g : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) → MarkedSkeinModule o B R A :=
    fun K => mk o R A (⟨K, K.isMarkedLink⟩ : MarkedLink I B)
  have hiso : ∀ K K' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ), K.IsotopicB K' → g K = g K' :=
    fun K K' h => congrArg (fun q => (Submodule.Quotient.mk (Finsupp.single q (1 : R)) :
      MarkedSkeinModule o B R A))
      (MarkedLinkClass.mk_eq_mk_of_framedLink_isotopic h _ _ rfl rfl)
  have hskein : ∀ Kp K0 Ki : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      IsSkeinTriple (thickenedOrientation o) Kp K0 Ki →
        g Kp = (A : R) • g K0 + ((A⁻¹ : Rˣ) : R) • g Ki :=
    fun Kp K0 Ki h =>
      mk_skeinTriple o R A (MarkedLink.IsSkeinTriple.of_framedLink h rfl rfl rfl)
  have htriv : ∀ K K' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      IsTrivialUnion (thickenedOrientation o) K K' →
        g K' = -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • g K) :=
    fun K K' h => mk_trivialUnion o R A (MarkedLink.IsTrivialUnion.of_framedLink h rfl rfl)
  refine ⟨@SkeinModule.lift _ _ _ _ _ _ _ _ _ _ (thickenedOrientation o) R _ A
    (MarkedSkeinModule o B R A) Ring.toAddCommGroup Algebra.toModule g hiso hskein htriv,
    fun K L hL => ?_⟩
  exact (@SkeinModule.lift_mk _ _ _ _ _ _ _ _ _ _ (thickenedOrientation o) R _ A
    (MarkedSkeinModule o B R A) Ring.toAddCommGroup Algebra.toModule g hiso hskein htriv K).trans
    (congrArg (mk o R A) (Subtype.ext hL))

/-- **From the skein algebra of a surface to that of a marked surface.**  There is a
homomorphism of algebras from the skein algebra of the oriented surface `F` to the opposite of
the skein algebra of the marked surface `(F, B)` which sends the class of every framed link of
the thickened surface to its class as a link of `(F, B)`.  The opposite appears because the two
products stack links in the two orders: in the skein algebra of `F` the first factor lies on
top, in the skein algebra of `(F, B)` the second. -/
theorem exists_algHom_skeinAlgebra [T2Space F] (B : Set F) :
    ∃ f : SkeinAlgebra o R A →ₐ[R] (MarkedSkeinModule o B R A)ᵐᵒᵖ,
      ∀ (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L : MarkedLink I B),
        (K : Set (F × ℝ)) = L.1 →
          f (SkeinModule.mk (thickenedOrientation o) R A K) = MulOpposite.op (mk o R A L) := by
  obtain ⟨f, hf⟩ := exists_linearMap_skeinAlgebra o R A B
  have hone : f 1 = 1 := by
    rw [SkeinAlgebra.one_def, one_eq_mk]
    exact hf ∅ (MarkedLink.empty I B) rfl
  have hmk : ∀ K₁ K₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      f (SkeinModule.mk (thickenedOrientation o) R A K₁ *
        SkeinModule.mk (thickenedOrientation o) R A K₂) =
      f (SkeinModule.mk (thickenedOrientation o) R A K₂) *
        f (SkeinModule.mk (thickenedOrientation o) R A K₁) := by
    intro K₁ K₂
    obtain ⟨L₁, hL₁⟩ : ∃ L₁ : MarkedLink I B, (K₁ : Set (F × ℝ)) = L₁.1 :=
      ⟨⟨K₁, K₁.isMarkedLink⟩, rfl⟩
    obtain ⟨L₂, hL₂⟩ : ∃ L₂ : MarkedLink I B, (K₂ : Set (F × ℝ)) = L₂.1 :=
      ⟨⟨K₂, K₂.isMarkedLink⟩, rfl⟩
    rw [SkeinAlgebra.mk_mul_mk, hf K₁ L₁ hL₁, hf K₂ L₂ hL₂, mk_mul_mk]
    refine hf _ _ ?_
    rw [FramedLink.coe_stack, hL₁, hL₂]
    rfl
  have hleft : ∀ (K₁ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (y : SkeinAlgebra o R A),
      f (SkeinModule.mk (thickenedOrientation o) R A K₁ * y) =
        f y * f (SkeinModule.mk (thickenedOrientation o) R A K₁) := by
    intro K₁ y
    refine SkeinModule.induction_on (thickenedOrientation o) R A
      (p := fun y => f (SkeinModule.mk (thickenedOrientation o) R A K₁ * y) =
        f y * f (SkeinModule.mk (thickenedOrientation o) R A K₁)) y (fun K₂ => hmk K₁ K₂)
      (fun y z hy hz => ?_) (fun r y hy => ?_)
    · rw [mul_add, map_add, map_add, add_mul, hy, hz]
    · rw [mul_smul_comm, map_smul, map_smul, smul_mul_assoc, hy]
  have hmul : ∀ x y : SkeinAlgebra o R A, f (x * y) = f y * f x := by
    intro x y
    refine SkeinModule.induction_on (thickenedOrientation o) R A
      (p := fun x => f (x * y) = f y * f x) x (fun K₁ => hleft K₁ y)
      (fun x z hx hz => ?_) (fun r x hx => ?_)
    · rw [add_mul, map_add, map_add, mul_add, hx, hz]
    · rw [smul_mul_assoc, map_smul, map_smul, mul_smul_comm, hx]
  exact ⟨AlgHom.ofLinearMap ((MulOpposite.opLinearEquiv R).toLinearMap ∘ₗ f)
    (congrArg MulOpposite.op hone) fun x y => congrArg MulOpposite.op (hmul x y),
    fun K L hL => congrArg MulOpposite.op (hf K L hL)⟩

end MarkedSkeinModule

namespace HalfPlaneBand

/-- The image of a framed link of `ℝ³` under the coordinate ball of the thickened closed
half-plane is a link of the marked half-plane, whatever the marked points. -/
theorem isMarkedLink_image_halfPlaneBall (B : Set (EuclideanHalfSpace 2))
    (K : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :
    IsMarkedLink (𝓡∂ 2) B (halfPlaneBall '' (K : Set (EuclideanSpace ℝ (Fin 3)))) := by
  have h := FramedLink.coe_map (I' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) isOrientedBall_halfPlaneBall.1
    injective_halfPlaneBall isOrientedBall_halfPlaneBall.2.1 K
  rw [← h]
  exact FramedLink.isMarkedLink _

/-- The images of a skein triple of framed links of `ℝ³` under the coordinate ball of the
thickened closed half-plane form a skein triple of links of the marked half-plane. -/
theorem isSkeinTriple_image_halfPlaneBall
    {Kp K0 Ki : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (h : IsSkeinTriple (Manifold.Orientation.euclidean 3) Kp K0 Ki)
    {B : Set (EuclideanHalfSpace 2)} {Lp L0 Li : MarkedLink (𝓡∂ 2) B}
    (hp : Lp.1 = halfPlaneBall '' (Kp : Set (EuclideanSpace ℝ (Fin 3))))
    (h0 : L0.1 = halfPlaneBall '' (K0 : Set (EuclideanSpace ℝ (Fin 3))))
    (hi : Li.1 = halfPlaneBall '' (Ki : Set (EuclideanSpace ℝ (Fin 3)))) :
    MarkedLink.IsSkeinTriple halfPlaneOrientation Lp L0 Li := by
  have hj := isOrientedBall_halfPlaneBall
  have hK := fun K : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) =>
    FramedLink.coe_map (I' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) hj.1 injective_halfPlaneBall hj.2.1 K
  have hc : IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ) := isBandFamily_elim0
  have h' : IsSkeinTriple (thickenedOrientation halfPlaneOrientation) (Kp.map halfPlaneBall)
      (K0.map halfPlaneBall) (Ki.map halfPlaneBall) :=
    h.of_image_union hj.1 injective_halfPlaneBall hj.2.1 hc
      (by rw [bandSet_elim0]; exact disjoint_empty _)
      (by rw [hK, bandSet_elim0, union_empty]) (by rw [hK, bandSet_elim0, union_empty])
      (by rw [hK, bandSet_elim0, union_empty])
  exact MarkedLink.IsSkeinTriple.of_framedLink h' ((hK Kp).trans hp.symm)
    ((hK K0).trans h0.symm) ((hK Ki).trans hi.symm)

/-- A relation between the class of a framed link of `ℝ³` and the class of the empty link holds
for its image in the thickened closed half-plane: if the class of `K` in the skein module of
`ℝ³` is `r` times the class of the empty link, then the class of a link of the marked half-plane
whose set of points is the image of `K` under the coordinate ball is `r` times the unit. -/
theorem mk_image_halfPlaneBall (R : Type*) [CommRing R] (A : Rˣ)
    {K : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))} {r : R}
    (hK : SkeinModule.mk (Manifold.Orientation.euclidean 3) R A K =
      r • SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅)
    {B : Set (EuclideanHalfSpace 2)} (L : MarkedLink (𝓡∂ 2) B)
    (hL : L.1 = halfPlaneBall '' (K : Set (EuclideanSpace ℝ (Fin 3)))) :
    MarkedSkeinModule.mk halfPlaneOrientation R A L =
      r • (1 : MarkedSkeinModule halfPlaneOrientation B R A) := by
  obtain ⟨f, hf⟩ := MarkedSkeinModule.exists_linearMap_skeinAlgebra halfPlaneOrientation R A B
  have hj := isOrientedBall_halfPlaneBall
  have hk := SkeinModule.map_mk (R := R) (A := A) hj.1 injective_halfPlaneBall hj.2.1 K
  rw [hK, map_smul, SkeinModule.map_mk hj.1 injective_halfPlaneBall hj.2.1 ∅,
    FramedLink.map_empty] at hk
  have h1 := hf (K.map halfPlaneBall) L
    ((FramedLink.coe_map hj.1 injective_halfPlaneBall hj.2.1 K).trans hL.symm)
  rw [← hk, map_smul, hf ∅ (MarkedLink.empty (𝓡∂ 2) B) rfl] at h1
  exact h1.symm

/-- **The framing relation for the kink in the thickened half-plane.**  The image of the kink of
`ℝ³` under the coordinate ball of the thickened closed half-plane, a framed knot with one
crossing, has the class `A³ (A² + A⁻²)` times the unit in the skein algebra of the marked
half-plane, whatever the marked points. -/
theorem mk_image_kink (R : Type*) [CommRing R] (A : Rˣ) {B : Set (EuclideanHalfSpace 2)}
    (L : MarkedLink (𝓡∂ 2) B)
    (hL : L.1 = halfPlaneBall '' (Kink.kink : Set (EuclideanSpace ℝ (Fin 3)))) :
    MarkedSkeinModule.mk halfPlaneOrientation R A L =
      ((A : R) ^ 3 * ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) •
        (1 : MarkedSkeinModule halfPlaneOrientation B R A) :=
  mk_image_halfPlaneBall R A (Kink.mk_kink R A) L hL

end HalfPlaneBand

end Skein
