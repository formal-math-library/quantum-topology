/-
The parts of a framed link of a thickened surface over the pieces of a finite partition of the
surface into open sets.
-/
import Canon.Skein.Algebra
import Canon.Lemmas.Skein.DisjointSum
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.WRT.SurgeryTransport

/-!
# Framed links of a thickened surface over a partition of the surface

Let the open sets `U i` partition a surface `F`, so that each of them is closed too.  A framed
link of `F × ℝ` is the union of its parts over the pieces `U i × ℝ`; isotopic links have isotopic
parts, a skein relation of `F × ℝ` is a skein relation of one piece, the other parts being
unchanged, and the part of a stack is the stack of the parts.

## Main results

* `Skein.FramedLink.exists_bands_clopenPart`, `Skein.FramedLink.clopenPart`: the part of a framed
  link over one piece.
* `Skein.FramedLink.IsotopicB.clopenPart`: isotopic links have isotopic parts.
* `Skein.IsSkeinTriple.clopenPart_cases`, `Skein.IsTrivialUnion.clopenPart_cases`: the skein
  relations live over one piece.
* `Skein.FramedLink.clopenPart_stack`: parts commute with stacking.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold J ∞ F]
  {ι : Type*} {U : ι → TopologicalSpace.Opens F}

/-- The inclusion of the thickened piece `U i × ℝ` into the thickened surface. -/
abbrev pieceInclusion (U : ι → TopologicalSpace.Opens F) (i : ι) (q : U i × ℝ) : F × ℝ :=
  ((q.1 : F), q.2)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace H F] in
/-- The piece of a partition of a space into open sets is closed. -/
theorem isClopen_of_partition (hU : ∀ p : F, ∃! i, p ∈ U i) (i : ι) :
    IsClopen (U i : Set F) := by
  refine ⟨⟨?_⟩, (U i).isOpen⟩
  have h : (U i : Set F)ᶜ = ⋃ j ∈ {j | j ≠ i}, (U j : Set F) := by
    ext p
    simp only [mem_compl_iff, SetLike.mem_coe, mem_iUnion, mem_ofPred_eq, exists_prop]
    obtain ⟨j, hj, huniq⟩ := hU p
    refine ⟨fun hp => ⟨j, fun hji => hp (hji ▸ hj), hj⟩, fun ⟨k, hk, hpk⟩ hpi => hk ?_⟩
    rw [huniq k hpk, huniq i hpi]
  rw [h]
  exact isOpen_biUnion fun j _ => (U j).isOpen

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace H F] in
/-- The range of the inclusion of a thickened piece is the piece times the line. -/
theorem range_pieceInclusion (i : ι) :
    range (pieceInclusion U i) = (U i : Set F) ×ˢ (univ : Set ℝ) := by
  ext ⟨p, t⟩
  simp only [mem_range, Prod.exists, mem_prod, SetLike.mem_coe, mem_univ, and_true, Prod.mk.injEq]
  exact ⟨fun ⟨a, b, h, _⟩ => h ▸ a.2, fun h => ⟨⟨p, h⟩, t, rfl, rfl⟩⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace H F] in
/-- The range of the inclusion of a thickened piece of a partition is clopen. -/
theorem isClopen_range_pieceInclusion (hU : ∀ p : F, ∃! i, p ∈ U i) (i : ι) :
    IsClopen (range (pieceInclusion U i)) := by
  rw [range_pieceInclusion]
  exact (isClopen_of_partition hU i).prod isClopen_univ

omit [FiniteDimensional ℝ E] [J.Boundaryless] [IsManifold J ∞ F] in
/-- The inclusion of a thickened piece is smooth. -/
theorem contMDiff_pieceInclusion (i : ι) :
    ContMDiff (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) ∞ (pieceInclusion U i) :=
  (contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd

omit [FiniteDimensional ℝ E] [J.Boundaryless] [IsManifold J ∞ F] in
/-- The inclusion of a nonempty thickened piece of a partition has a smooth left inverse. -/
theorem exists_leftInverse_pieceInclusion (hU : ∀ p : F, ∃! i, p ∈ U i) {i : ι} (x₀ : U i) :
    ∃ r : F × ℝ → U i × ℝ, ContMDiff (J.prod 𝓘(ℝ, ℝ)) (J.prod 𝓘(ℝ, ℝ)) ∞ r ∧
      ∀ q, r (pieceInclusion U i q) = q := by
  classical
  let ρ : F → U i := fun p => if h : p ∈ U i then ⟨p, h⟩ else x₀
  refine ⟨fun q => (ρ q.1, q.2), ((?_ : ContMDiff J J ∞ ρ).comp contMDiff_fst).prodMk contMDiff_snd,
    fun q => Prod.ext (dif_pos q.1.2) rfl⟩
  rw [Manifold.contMDiff_opens_iff]
  intro p
  by_cases hp : p ∈ U i
  · refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [(U i).isOpen.mem_nhds hp] with q hq
    simp [ρ, show q ∈ U i from hq]
  · refine (contMDiffAt_const (c := (x₀ : F))).congr_of_eventuallyEq ?_
    filter_upwards [(isClopen_of_partition hU i).isClosed.isOpen_compl.mem_nhds hp] with q hq
    simp [ρ, dif_neg (show q ∉ U i from hq)]

omit [J.Boundaryless] in
/-- The inclusion of a thickened piece preserves the orientations of the thickened surfaces when
the inclusion of the piece preserves orientation. -/
theorem preserves_pieceInclusion {oF : Manifold.Orientation J F} {i : ι}
    {oU : Manifold.Orientation J (U i)} (hoU : oU.Preserves oF (Subtype.val : U i → F)) :
    (thickenedOrientation oU).Preserves (thickenedOrientation oF) (pieceInclusion U i) :=
  Manifold.Orientation.Preserves.prodMap (g := (id : ℝ → ℝ)) hoU
    (fun t => Manifold.Orientation.preservesAt_id _ t)
    ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero) mdifferentiable_id

variable [T2Space F]

namespace FramedLink

omit [FiniteDimensional ℝ E] in
/-- The part of a framed link over one piece of a partition is swept out by bands. -/
theorem exists_bands_clopenPart (hU : ∀ p : F, ∃! i, p ∈ U i)
    (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (i : ι) :
    ∃ (k : ℕ) (b : Fin k → ℝ × ℝ → U i × ℝ), IsBandFamily (J.prod 𝓘(ℝ, ℝ)) b ∧
      pieceInclusion U i ⁻¹' (L : Set (F × ℝ)) = bandSet b := by
  rcases isEmpty_or_nonempty (U i) with hM | ⟨⟨x₀⟩⟩
  · obtain ⟨k, b, hb, hL⟩ := (∅ : FramedLink (J.prod 𝓘(ℝ, ℝ)) (U i × ℝ)).exists_bands
    exact ⟨k, b, hb, Subsingleton.elim _ _⟩
  · obtain ⟨r, hr, hrj⟩ := exists_leftInverse_pieceInclusion (J := J) hU x₀
    exact L.exists_bands_preimage (contMDiff_pieceInclusion i) hr hrj
      (isClopen_range_pieceInclusion hU i) fun _ _ => BoundarylessManifold.isInteriorPoint

/-- The part of a framed link of the thickened surface over the piece `U i` of a partition. -/
def clopenPart (hU : ∀ p : F, ∃! i, p ∈ U i) (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (i : ι) :
    FramedLink (J.prod 𝓘(ℝ, ℝ)) (U i × ℝ) :=
  ⟨pieceInclusion U i ⁻¹' (L : Set (F × ℝ)), L.exists_bands_clopenPart hU i⟩

variable (hU : ∀ p : F, ∃! i, p ∈ U i)

omit [FiniteDimensional ℝ E] in
/-- The underlying set of the part over a piece is the preimage of the link. -/
theorem coe_clopenPart (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (i : ι) :
    (L.clopenPart hU i : Set (U i × ℝ)) = pieceInclusion U i ⁻¹' (L : Set (F × ℝ)) :=
  rfl

omit [FiniteDimensional ℝ E] in
/-- Isotopic framed links have isotopic parts. -/
theorem IsotopicB.clopenPart {L L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)} (h : L.IsotopicB L')
    (i : ι) : (L.clopenPart hU i).IsotopicB (L'.clopenPart hU i) := by
  rcases isEmpty_or_nonempty (U i) with hM | ⟨⟨x₀⟩⟩
  · have : L.clopenPart hU i = L'.clopenPart hU i := FramedLink.ext (Subsingleton.elim _ _)
    rw [this]
    exact Relation.EqvGen.refl _
  · obtain ⟨r, hr, hrj⟩ := exists_leftInverse_pieceInclusion (J := J) hU x₀
    induction h with
    | rel L L' h =>
      exact (h.preimage (contMDiff_pieceInclusion i) hr hrj
        (isClopen_range_pieceInclusion hU i) (fun _ _ => BoundarylessManifold.isInteriorPoint)
        rfl rfl).isotopic
    | refl L => exact Relation.EqvGen.refl _
    | symm L L' _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans L L' L'' _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

omit [FiniteDimensional ℝ E] in
/-- The parts of the empty link are empty. -/
theorem clopenPart_empty (i : ι) :
    (∅ : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)).clopenPart hU i = ∅ :=
  FramedLink.ext (by simp [coe_clopenPart])

omit [FiniteDimensional ℝ E] in
/-- The part of a stack is the stack of the parts. -/
theorem clopenPart_stack (L L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (i : ι) :
    (stack L L').clopenPart hU i = stack (L.clopenPart hU i) (L'.clopenPart hU i) := by
  refine FramedLink.ext ?_
  have key : ∀ (h : ℝ → ℝ) (S : Set (F × ℝ)),
      pieceInclusion U i ⁻¹' (Prod.map id h '' S) =
        Prod.map id h '' (pieceInclusion U i ⁻¹' S) := by
    intro h S
    ext ⟨x, t⟩
    simp only [mem_preimage, mem_image, Prod.exists, Prod.map_apply, id_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨p, u, hpu, rfl, hu⟩
      exact ⟨x, u, hpu, rfl, hu⟩
    · rintro ⟨y, u, hyu, rfl, hu⟩
      exact ⟨(y : F), u, hyu, rfl, hu⟩
  simp only [coe_clopenPart, coe_stack, preimage_union, key]

end FramedLink

variable {oF : Manifold.Orientation J F} {oU : ∀ i, Manifold.Orientation J (U i)}

omit [J.Boundaryless] [T2Space F] in
/-- An oriented coordinate ball of the thickened surface lies over one piece of a partition, and
is an oriented coordinate ball of that thickened piece. -/
theorem IsOrientedBall.clopenPart_cases (hU : ∀ p : F, ∃! i, p ∈ U i)
    (hoU : ∀ i, (oU i).Preserves oF Subtype.val) {φ : EuclideanSpace ℝ (Fin 3) → F × ℝ}
    (hφ : IsOrientedBall (thickenedOrientation oF) φ) :
    ∃ i, ∃ φ₁ : EuclideanSpace ℝ (Fin 3) → U i × ℝ,
      IsOrientedBall (thickenedOrientation (oU i)) φ₁ ∧ φ = pieceInclusion U i ∘ φ₁ := by
  obtain ⟨i, hi, -⟩ := hU (φ 0).1
  have hall : ∀ x, φ x ∈ range (pieceInclusion U i) :=
    forall_mem_of_isClopen hφ.1.continuous (isClopen_range_pieceInclusion hU i) (x₀ := 0)
      ⟨(⟨(φ 0).1, hi⟩, (φ 0).2), rfl⟩
  choose φ₁ hφ₁ using hall
  obtain rfl : φ = pieceInclusion U i ∘ φ₁ := funext fun x => (hφ₁ x).symm
  obtain ⟨r, hr, hrj⟩ := exists_leftInverse_pieceInclusion (J := J) hU (⟨(φ₁ 0).1, (φ₁ 0).1.2⟩ :
    U i)
  have hs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (J.prod 𝓘(ℝ, ℝ)) ∞ φ₁ := by
    have he : φ₁ = r ∘ (pieceInclusion U i ∘ φ₁) := funext fun x => (hrj _).symm
    rw [he]
    exact hr.comp hφ.1
  refine ⟨i, φ₁, ⟨hs, fun x => ?_, fun x hx y hy hxy => hφ.2.2 hx hy
    (congrArg (pieceInclusion U i) hxy)⟩, rfl⟩
  exact Manifold.Orientation.PreservesAt.of_comp_left
    (preserves_pieceInclusion (hoU i) (φ₁ x)) (hφ.2.1 x)
    ((contMDiff_pieceInclusion i).mdifferentiable (by simp) _) (hs.mdifferentiable (by simp) _)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace H F] [T2Space F] in
/-- The image of a map into one thickened piece does not meet the other pieces. -/
theorem disjoint_image_range_pieceInclusion (hU : ∀ p : F, ∃! i, p ∈ U i) {i k : ι} (hk : k ≠ i)
    {X : Type*} (f : X → U i × ℝ) (S : Set X) :
    Disjoint ((pieceInclusion U i ∘ f) '' S) (range (pieceInclusion U k)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, _, rfl⟩ ⟨q, hq⟩
  have h : (q.1 : F) = ((f x).1 : F) := congrArg Prod.fst hq
  exact hk ((hU _).unique (h ▸ q.1.2) (f x).1.2)

/-- A skein triple of the thickened surface is a skein triple over one piece of a partition, and
the three links have the same parts over the other pieces. -/
theorem IsSkeinTriple.clopenPart_cases (hU : ∀ p : F, ∃! i, p ∈ U i)
    (hoU : ∀ i, (oU i).Preserves oF Subtype.val)
    {Lp L0 Li : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (h : IsSkeinTriple (thickenedOrientation oF) Lp L0 Li) :
    ∃ i, IsSkeinTriple (thickenedOrientation (oU i)) (Lp.clopenPart hU i) (L0.clopenPart hU i)
        (Li.clopenPart hU i) ∧
      ∀ k ≠ i, L0.clopenPart hU k = Lp.clopenPart hU k ∧
        Li.clopenPart hU k = Lp.clopenPart hU k := by
  obtain ⟨φ, hφ, hdata⟩ := h
  obtain ⟨i, φ₁, hφ₁, rfl⟩ := hφ.clopenPart_cases hU hoU
  obtain ⟨r, hr, hrj⟩ := exists_leftInverse_pieceInclusion (J := J) hU (φ₁ 0).1
  exact ⟨i, ⟨φ₁, hφ₁, skeinTriple_data_preimage (contMDiff_pieceInclusion i) hr hrj
    (isClopen_range_pieceInclusion hU i) (fun _ _ => BoundarylessManifold.isInteriorPoint)
    rfl rfl rfl hdata⟩, fun k hk =>
    have hd := disjoint_image_range_pieceInclusion hU hk φ₁ standardBall
    ⟨FramedLink.ext (preimage_eq_of_diff_eq hdata.2.2.2.2.1 hd).symm,
      FramedLink.ext (preimage_eq_of_diff_eq hdata.2.2.2.2.2 hd).symm⟩⟩

/-- A union with a trivial framed knot of the thickened surface is one over one piece of a
partition, and the two links have the same parts over the other pieces. -/
theorem IsTrivialUnion.clopenPart_cases (hU : ∀ p : F, ∃! i, p ∈ U i)
    (hoU : ∀ i, (oU i).Preserves oF Subtype.val)
    {L L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (h : IsTrivialUnion (thickenedOrientation oF) L L') :
    ∃ i, IsTrivialUnion (thickenedOrientation (oU i)) (L.clopenPart hU i) (L'.clopenPart hU i) ∧
      ∀ k ≠ i, L'.clopenPart hU k = L.clopenPart hU k := by
  obtain ⟨φ, hφ, hd, hL'⟩ := h
  obtain ⟨i, φ₁, hφ₁, rfl⟩ := hφ.clopenPart_cases hU hoU
  refine ⟨i, isTrivialUnion_preimage (j := pieceInclusion U i) (fun a b hab => ?_) hφ₁ rfl rfl hd hL',
    fun k hk => FramedLink.ext ?_⟩
  · exact Prod.ext (Subtype.ext (congrArg Prod.fst hab)) (congrArg Prod.snd hab :)
  · have hd' := disjoint_image_range_pieceInclusion hU hk φ₁ standardAnnulus
    rw [FramedLink.coe_clopenPart, FramedLink.coe_clopenPart, hL', preimage_union,
      preimage_eq_empty hd', union_empty]

end Skein
