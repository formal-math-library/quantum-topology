/-
The quotient of the skein module of a thickened punctured surface by its radical, from the
quotient for the interior of the punctured surface.
-/
import Canon.Lemmas.QuantumRep.FiniteImage.FiniteDimensional
import Canon.Lemmas.QuantumRep.RadicalIdeal
import Canon.Lemmas.Skein.ProjectiveSpace.GeneralPosition
import Canon.Lemmas.Skein.OpensChart
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Surface.Puncture

/-!
# The radical quotient of a thickened punctured surface

Let `S` be a compact surface with boundary and `P` a finite set of marked points in its
interior.  The framed links of the thickened punctured surface `(S ∖ P) × ℝ` lie over the
interior of `S`, so the skein module of the thickening of the open subset `V` of the interior
points outside `P` maps onto the skein module of `(S ∖ P) × ℝ`.  This map sends the radical into
the radical, so the quotient of the second skein module by its radical is finite-dimensional as
soon as the quotient of the first is.  The open subset `V` is a surface without boundary, of
genus `g` with `n + |P|` punctures when `S` has genus `g` and `n` boundary circles.

## Main statements

* `Surface.IsOfType.opens_interior_diff`: the interior points outside a finite set `P` of
  interior points of a surface of type `(g, n, 0)` form a surface of type `(g, 0, n + |P|)`.
* `Skein.SkeinModule.surjective_map_prodMap_inclusion`: for open subsets `V ⊆ W` of a manifold
  `S` such that `V` is the set of the interior points of `S` in `W`, the inclusion of `V × ℝ`
  in `W × ℝ` induces a surjection of skein modules.
* `QuantumRep.finite_quotient_radical_of_surjective_map`: a smooth injective
  orientation-preserving map which induces a surjection of skein modules carries finiteness of
  the quotient by the radical from its source to its target.
* `QuantumRep.finite_quotient_radical_punctured_of_forall_opens`: the quotient by the radical
  of the skein module of the thickened punctured surface is finite-dimensional when this holds
  for the thickenings of the open subsets of `S` which are surfaces without boundary.
* `QuantumRep.finite_quotient_radical_punctured`: the quotient by the radical of the skein
  module of the thickened punctured surface is finite-dimensional at every root of unity.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace

noncomputable section

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- **The interior of a surface with marked points.**  Let `S` be a manifold with boundary,
modelled on a space of dimension two, which is a surface of genus `g` with `n` boundary circles,
and `P` a finite set of interior points of `S`.  An open subset `V` of `S` whose points are the
interior points of `S` outside `P` is a surface of genus `g` without boundary and with
`n + |P|` punctures: every boundary circle and every point of `P` has become a puncture. -/
theorem IsOfType.opens_interior_diff (hE : Module.finrank ℝ E = 2) {g n : ℕ}
    (hS : IsOfType S g n 0) {P : Set S} (hP : P.Finite) (hPS : P ⊆ I.interior S)
    {V : Opens S} (hV : (V : Set S) = I.interior S \ P) : IsOfType V g 0 (n + P.ncard) := by
  classical
  have h1 : IsOfType (I.interior S) g 0 n := hS.interior I hE
  let Q : Finset (I.interior S) := hP.toFinset.subtype (· ∈ I.interior S)
  have hQ : ∀ x : I.interior S, x ∈ Q ↔ (x : S) ∈ P := fun x => by
    rw [Finset.mem_subtype, Set.Finite.mem_toFinset]
  have hcard : Q.card = P.ncard := by
    rw [Finset.card_subtype, Set.ncard_eq_toFinset_card P hP,
      Finset.filter_true_of_mem fun x hx => hPS (hP.mem_toFinset.1 hx)]
  have hmem : ∀ x : S, x ∈ V ↔ x ∈ I.interior S ∧ x ∉ P := fun x => by
    rw [← SetLike.mem_coe, hV, Set.mem_sdiff]
  have e : {x : I.interior S // x ∉ Q} ≃ₜ V :=
    { toFun := fun x => ⟨x.1.1, (hmem _).2 ⟨x.1.2, fun hx => x.2 ((hQ _).2 hx)⟩⟩
      invFun := fun y => ⟨⟨y.1, ((hmem _).1 y.2).1⟩, fun hy => ((hmem _).1 y.2).2 ((hQ _).1 hy)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  rw [← hcard]
  exact (h1.compl_finset Q).of_homeomorph e

end Surface

namespace Skein.SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **Framed links lie over the interior.**  Let `V ⊆ W` be open subsets of the manifold `S`
such that the points of `V` are the interior points of `S` which lie in `W`.  Every framed link
of the thickening `W × ℝ` lies in its interior, hence in `V × ℝ`, and it is a framed link of
`V × ℝ`.  So the inclusion of `V × ℝ` in `W × ℝ` induces a surjection of Kauffman bracket skein
modules. -/
theorem surjective_map_prodMap_inclusion [T2Space S] (o : Manifold.Orientation I S) {V W : Opens S}
    (hVW : V ≤ W) (hV : ∀ x ∈ V, I.IsInteriorPoint x)
    (hW : ∀ x ∈ W, I.IsInteriorPoint x → x ∈ V) (R : Type*) [CommRing R] (A : Rˣ) :
    Surjective (map (thickenedOrientation (o.restrictOpens V))
      (thickenedOrientation (o.restrictOpens W)) R A (Prod.map (Opens.inclusion hVW) id)) := by
  have hι : ContMDiff I I ∞ (Opens.inclusion hVW) := contMDiff_inclusion hVW
  have hj := contMDiff_prodMap_id hι
  have hinj : Injective (Prod.map (Opens.inclusion hVW) (id : ℝ → ℝ)) :=
    (inclusion_injective hVW).prodMap injective_id
  have ho := preserves_prodMap_id_of_contMDiff hι (preserves_inclusion o hVW)
  have hbij : ∀ x, Bijective (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
      (Prod.map (Opens.inclusion hVW) (id : ℝ → ℝ)) x) := fun x =>
    ⟨injective_mfderiv_of_preservesAt (ho x), surjective_mfderiv_of_preservesAt (ho x)⟩
  have : BoundarylessManifold I V :=
    ⟨fun x => I.isInteriorPoint_iff_isInteriorPoint_val.2 (hV x x.2)⟩
  rw [← LinearMap.range_eq_top, eq_top_iff, ← span_range_mk _ R A, Submodule.span_le]
  rintro _ ⟨L, rfl⟩
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  have hL : (L : Set (W × ℝ)) = bandSet b := hL
  -- the bands lie in the interior of `W × ℝ`, which is the image of `V × ℝ`
  obtain ⟨K, hK⟩ := hb.exists_framedLink_image_eq hj hinj hbij (by
    rintro _ ⟨i, s, t, ht, rfl⟩
    have h1 : b i (s, t) ∈ (I.prod 𝓘(ℝ, ℝ)).interior (W × ℝ) := hb.2.2.2.2 i s t ht
    rw [Height.mem_interior_prod_real_iff] at h1
    have h2 : I.IsInteriorPoint ((b i (s, t)).1 : S) :=
      I.isInteriorPoint_iff_isInteriorPoint_val.1 h1
    exact ⟨(⟨(b i (s, t)).1, hW _ (b i (s, t)).1.2 h2⟩, (b i (s, t)).2), rfl⟩)
  exact ⟨mk _ R A K, map_mk_of_coe_eq hj hinj ho (hL.trans hK.symm)⟩

end Skein.SkeinModule

namespace QuantumRep

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {A : ℂˣ}

/-- Let `g : M → M'` be a smooth injective orientation-preserving map which induces a surjection
of skein modules.  The induced map sends the radical of `M` into the radical of `M'`, so it
induces a surjection of the quotients by the radicals: if the quotient for `M` is
finite-dimensional, so is the quotient for `M'`. -/
theorem finite_quotient_radical_of_surjective_map [T2Space M'] {g : M → M'}
    (hg : ContMDiff I I' ∞ g)
    (hginj : Injective g) (hgo : o.Preserves o' g)
    (hsurj : Surjective (Skein.SkeinModule.map o o' ℂ A g))
    (hfin : Module.Finite ℂ (Skein.SkeinModule o ℂ A ⧸ radical o A)) :
    Module.Finite ℂ (Skein.SkeinModule o' ℂ A ⧸ radical o' A) := by
  refine Module.Finite.of_surjective
    ((radical o A).mapQ (radical o' A) (Skein.SkeinModule.map o o' ℂ A g)
      fun x hx => map_mem_radical hg hginj hgo hx) fun y => ?_
  obtain ⟨y', rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨x, rfl⟩ := hsurj y'
  exact ⟨Submodule.Quotient.mk x, Submodule.mapQ_apply _ _ _ _⟩

end Transfer

section Opens

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- Let `V ⊆ W` be open subsets of the oriented surface `S` such that the points of `V` are the
interior points of `S` which lie in `W`.  If the quotient of the skein module of `V × ℝ` by its
radical is finite-dimensional, so is the quotient of the skein module of `W × ℝ` by its
radical. -/
theorem finite_quotient_radical_opens_of_le [T2Space S] (o : Manifold.Orientation I S) {V W : Opens S}
    (hVW : V ≤ W) (hV : ∀ x ∈ V, I.IsInteriorPoint x)
    (hW : ∀ x ∈ W, I.IsInteriorPoint x → x ∈ V) (A : ℂˣ)
    (hfin : Module.Finite ℂ
      (Skein.SkeinModule (Skein.thickenedOrientation (o.restrictOpens V)) ℂ A ⧸
        radical (Skein.thickenedOrientation (o.restrictOpens V)) A)) :
    Module.Finite ℂ
      (Skein.SkeinModule (Skein.thickenedOrientation (o.restrictOpens W)) ℂ A ⧸
        radical (Skein.thickenedOrientation (o.restrictOpens W)) A) :=
  finite_quotient_radical_of_surjective_map
    (Skein.contMDiff_prodMap_id (contMDiff_inclusion hVW))
    ((inclusion_injective hVW).prodMap injective_id)
    (Skein.preserves_prodMap_id_of_contMDiff (contMDiff_inclusion hVW)
      (Skein.SkeinModule.preserves_inclusion o hVW))
    (Skein.SkeinModule.surjective_map_prodMap_inclusion o hVW hV hW ℂ A) hfin

end Opens

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]

/-- **The thickened punctured surface, from the surfaces without boundary.**  Let `S` be an
oriented surface of genus `g` with `n` boundary circles, and `P` a finite set of points of its
interior.  Suppose that for every open subset `V` of `S` which is a surface of genus `g`
without boundary, with punctures, the quotient of the skein module of `V × ℝ` at `A` by its
radical is finite-dimensional.  Then the quotient of the skein module of the thickened
punctured surface `(S ∖ P) × ℝ` by its radical is finite-dimensional: the hypothesis applies to
the interior of `S` without the points of `P`, a surface with `n + |P|` punctures. -/
theorem finite_quotient_radical_punctured_of_forall_opens (o : Manifold.Orientation (𝓡∂ 2) S)
    {g n : ℕ} (hS : Surface.IsOfType S g n 0) {P : Set S} (hP : P.Finite)
    (hPS : P ⊆ (𝓡∂ 2).interior S) (A : ℂˣ)
    (hFD : ∀ (V : Opens S) (p : ℕ), Surface.IsOfType V g 0 p → Module.Finite ℂ
      (Skein.SkeinModule (Skein.thickenedOrientation (o.restrictOpens V)) ℂ A ⧸
        radical (Skein.thickenedOrientation (o.restrictOpens V)) A)) :
    Module.Finite ℂ
      (Skein.SkeinModule (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A ⧸
        radical (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A) := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hcl : closure P = P := hP.isClosed.closure_eq
  let V : Opens S :=
    ⟨(𝓡∂ 2).interior S \ P, ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)).sdiff hP.isClosed⟩
  have hVW : V ≤ punctured P := fun x hx => by
    rw [mem_punctured, hcl]
    exact hx.2
  have hV : Surface.IsOfType V g 0 (n + P.ncard) := hS.opens_interior_diff (𝓡∂ 2) hE hP hPS rfl
  exact finite_quotient_radical_opens_of_le o hVW (fun x hx => hx.1)
    (fun x hx hi => ⟨hi, by rwa [mem_punctured, hcl] at hx⟩) A (hFD V _ hV)

/-- **The thickened punctured surface.**  Let `S` be an oriented surface of genus `g` with `n`
boundary circles, `P` a finite set of points of its interior, and `A` a complex number such
that `A ^ 4` is a primitive `N`-th root of unity, `N > 0`.  Then the quotient of the skein
module of the thickened punctured surface `(S ∖ P) × ℝ` at `A` by its radical is a
finite-dimensional complex vector space. -/
theorem finite_quotient_radical_punctured (o : Manifold.Orientation (𝓡∂ 2) S) {g n : ℕ}
    (hS : Surface.IsOfType S g n 0) {P : Set S} (hP : P.Finite)
    (hPS : P ⊆ (𝓡∂ 2).interior S) (A : ℂˣ) {N : ℕ} (hN : 0 < N)
    (hξ : IsPrimitiveRoot ((A : ℂ) ^ 4) N) :
    Module.Finite ℂ
      (Skein.SkeinModule (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A ⧸
        radical (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A) :=
  finite_quotient_radical_punctured_of_forall_opens o hS hP hPS A fun V _ hV =>
    finite_radicalQuotient (by simp) (o.restrictOpens V) hV A hN hξ

end QuantumRep
