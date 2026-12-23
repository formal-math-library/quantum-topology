/-
The Kauffman skein module under orientation-preserving embeddings.
-/
import Canon.Lemmas.Skein.Kauffman.Basic
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.Projections

/-!
# The Kauffman skein module under embeddings

A smooth injective orientation-preserving map `j : M → M'` induces a linear map between the
modules of the skein and framing relations divided by the relations removing a trivial component,
sending the class of `L` to the class of `j(L)`.  Hence, if every framed link of `M'` is isotopic to
the image of one of `M`, the class of the empty link spans the quotient for `M'` as soon as it does
for `M`: `Skein.KauffmanLinkModule.mkQ_mem_span_empty_of_map`.

In the other direction, a Kauffman polynomial of framed links of `M` is carried to `M'` when `M'`
has projections to `M` inverse to `j` and `j` reflects isotopy:
`Skein.HasProjections.exists_isKauffmanPolynomial`.
-/

open Set Function
open scoped Manifold ContDiff

namespace Skein

namespace KauffmanLinkModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
  (R : Type*) [CommRing R] (a x : Rˣ)

/-- A smooth injective orientation-preserving map `j` induces a linear map between the modules of
the skein and framing relations divided by the relations removing a trivial component, with
`[L] ↦ [j(L)]`. -/
theorem exists_mapQ [T2Space M'] {j : M → M'} (hj : ContMDiff I I' ∞ j) (hinj : Injective j)
    (ho : o.Preserves o' j) :
    ∃ f : (KauffmanLinkModule o R a x ⧸ trivialComponentRelations o R a x) →ₗ[R]
        (KauffmanLinkModule o' R a x ⧸ trivialComponentRelations o' R a x),
      ∀ L : FramedLink I M, f ((trivialComponentRelations o R a x).mkQ (mk o R a x L)) =
        (trivialComponentRelations o' R a x).mkQ (mk o' R a x (L.map j)) := by
  obtain ⟨m, c, hc, hce⟩ := (∅ : FramedLink I' M').exists_bands
  have hce : (∅ : Set M') = bandSet c := hce
  have hdisj : Disjoint (range j) (bandSet c) := by
    rw [← hce]
    exact disjoint_empty _
  have hcoe : ∀ L : FramedLink I M,
      ((L.map j : FramedLink I' M') : Set M') = j '' (L : Set M) ∪ bandSet c := fun L => by
    rw [FramedLink.coe_map hj hinj ho, ← hce, Set.union_empty]
  obtain ⟨f, hf, -⟩ := existsUnique_linearMap_mkQ o R a x
    (fun L : FramedLink I M =>
      (trivialComponentRelations o' R a x).mkQ (mk o' R a x (L.map j)))
    (fun L L' h => by
      rw [mk_eq_mk_of_isotopic o' R a x (FramedLink.IsotopicB.map hj hinj ho h)])
    (fun Lp Lm L0 Li h => by
      rw [← map_add, mk_add_mk_eq o' R a x
        (h.image_union hj hinj ho hc hdisj (hcoe Lp) (hcoe Lm) (hcoe L0) (hcoe Li)),
        map_smul, map_add])
    (fun L L' h => by
      rw [mk_eq_smul_mk o' R a x (h.image_union hj hinj ho hc hdisj (hcoe L) (hcoe L')),
        map_smul])
    (fun L L' h => by
      exact mkQ_mk_eq_of_isTrivialUnion o' R a x (h.of_image_union hj hinj ho (U := ∅)
        (disjoint_empty _) (by rw [FramedLink.coe_map hj hinj ho, Set.union_empty])
        (by rw [FramedLink.coe_map hj hinj ho, Set.union_empty])))
  exact ⟨f, hf⟩

/-- **Transport of spanning.**  Let `j : M → M'` be a smooth injective orientation-preserving map
such that every framed link of `M'` is isotopic to the image of a framed link of `M`.  If the
class of the empty link spans the module of the skein and framing relations of `M` modulo the
relations removing a trivial component, then the same holds for `M'`. -/
theorem mkQ_mem_span_empty_of_map [T2Space M'] [T2Space M] {j : M → M'} (hj : ContMDiff I I' ∞ j)
    (hinj : Injective j)
    (ho : o.Preserves o' j)
    (hmove : ∀ L' : FramedLink I' M', ∃ L : FramedLink I M, L'.IsotopicB (L.map j))
    (hspan : ∀ L : FramedLink I M,
      (trivialComponentRelations o R a x).mkQ (mk o R a x L) ∈
        Submodule.span R {(trivialComponentRelations o R a x).mkQ (mk o R a x ∅)})
    (L' : FramedLink I' M') :
    (trivialComponentRelations o' R a x).mkQ (mk o' R a x L') ∈
      Submodule.span R {(trivialComponentRelations o' R a x).mkQ (mk o' R a x ∅)} := by
  obtain ⟨f, hf⟩ := exists_mapQ R a x hj hinj ho
  obtain ⟨L, hL⟩ := hmove L'
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hspan L)
  rw [mk_eq_mk_of_isotopic o' R a x hL, ← hf L, ← hr, map_smul, hf ∅, FramedLink.map_empty]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

end KauffmanLinkModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

/-- **Transport of the Kauffman polynomial.**  Let `j : M' → M` be a smooth injective
orientation-preserving map into a Hausdorff 3-manifold `M` which has projections to `M'` inverse
to `j`, and suppose that framed links of `M'` with isotopic images in `M` are isotopic.  If `M'`
has a Kauffman polynomial of framed links which is multiplied by `(a + a⁻¹) x⁻¹ - 1` when a
trivial framed knot is added to a nonempty link, then so has `M`. -/
theorem HasProjections.exists_isKauffmanPolynomial [T2Space M'] [T2Space M] [CompleteSpace E]
    {R : Type*}
    [CommRing R] (a x : Rˣ) {j : M' → M} (hp : HasProjections o o' j)
    (hj : ContMDiff I' I ∞ j) (hjinj : Injective j) (ho : o'.Preserves o j)
    (hE : Module.finrank ℝ E = 3)
    (hB : ∀ K₀ K₁ : FramedLink I' M',
      (K₀.map j : FramedLink I M).IsotopicB (K₁.map j) → K₀.IsotopicB K₁)
    (hK : ∃ F : FramedLink I' M' → R, IsKauffmanPolynomial o' a x F ∧
      ∀ L L' : FramedLink I' M', L ≠ ∅ → IsTrivialUnion o' L L' →
        F L' = (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) * F L) :
    ∃ F : FramedLink I M → R, IsKauffmanPolynomial o a x F ∧
      ∀ L L' : FramedLink I M, L ≠ ∅ → IsTrivialUnion o L L' →
        F L' = (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) * F L := by
  obtain ⟨F₀, ⟨hiso₀, hknot₀, htwist₀, hquad₀⟩, htriv₀⟩ := hK
  choose κ hκ using fun L : FramedLink I M => hp.exists_isotopic_map hE L
  -- the value of `F₀` on any link of `M'` whose image is isotopic to `L`
  have key : ∀ (L : FramedLink I M) (K : FramedLink I' M'), L.IsotopicB (K.map j) →
      F₀ (κ L) = F₀ K := fun L K h =>
    hiso₀ _ _ (hB _ _ (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hκ L)) h))
  have hmap : ∀ K : FramedLink I' M', (K.map j : FramedLink I M) = ∅ → K = ∅ := by
    intro K hK
    have h1 := FramedLink.coe_map hj hjinj ho K
    rw [hK, FramedLink.coe_empty] at h1
    exact FramedLink.ext (image_eq_empty.1 h1.symm)
  have hempty : ∀ K : FramedLink I' M', (∅ : FramedLink I M).IsotopicB (K.map j) → K = ∅ :=
    fun K h => hmap K (h.eq_empty_iff.1 rfl)
  refine ⟨fun L => F₀ (κ L), ⟨fun L L' h => ?_, fun T hT => ?_, fun L L' h => ?_,
    fun Lp Lm L0 Li h => ?_⟩, fun L L' hL h => ?_⟩
  · exact key L (κ L') (Relation.EqvGen.trans _ _ _ h (hκ L'))
  · obtain ⟨K, K₁, hU, h1, h2⟩ :=
      hp.exists_isTrivialUnion hE (isTrivialUnion_empty_iff.2 hT)
    rw [hempty K h1] at hU
    show F₀ (κ T) = 1
    rw [key T K₁ h2]
    exact hknot₀ K₁ (isTrivialUnion_empty_iff.1 hU)
  · obtain ⟨K, K₁, hT, h1, h2⟩ := hp.exists_isFramingTwist hE h
    show F₀ (κ L') = (a : R) * F₀ (κ L)
    rw [key L' K₁ h2, key L K h1]
    exact htwist₀ K K₁ hT
  · obtain ⟨Kp, Km, K0, Ki, hQ, h1, h2, h3, h4⟩ := hp.exists_isKauffmanQuadruple hE h
    show F₀ (κ Lp) + F₀ (κ Lm) = (x : R) * (F₀ (κ L0) + F₀ (κ Li))
    rw [key Lp Kp h1, key Lm Km h2, key L0 K0 h3, key Li Ki h4]
    exact hquad₀ Kp Km K0 Ki hQ
  · obtain ⟨K, K₁, hU, h1, h2⟩ := hp.exists_isTrivialUnion hE h
    have hKne : K ≠ ∅ := by
      rintro rfl
      rw [FramedLink.map_empty] at h1
      exact hL (h1.eq_empty_iff.2 rfl)
    show F₀ (κ L') = _ * F₀ (κ L)
    rw [key L' K₁ h2, key L K h1]
    exact htriv₀ K K₁ hKne hU

end Skein
