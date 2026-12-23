/-
The Kauffman skein module: its relations and its universal property.
-/
import Canon.Skein.Kauffman
import Canon.Lemmas.Skein.EmptyClass
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Skein.StackRelations
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Skein.EmptyLink
import Canon.Lemmas.Skein.FlatRing

/-!
# The Kauffman skein module: relations and universal property

The working properties of the module of the skein and framing relations of an oriented manifold
and of its quotient by the relations removing a trivial component from every framed link, for
use in proofs.  The Kauffman skein module is the quotient by the empty-link relations alone; the
two quotients are compared in `Canon.Lemmas.Skein.Kauffman.EmptyLinkRelations`.

## Main results

* `Skein.IsKauffmanQuadruple.coe_nonempty`, `Skein.IsFramingTwist.coe_nonempty`: the links of a
  Kauffman quadruple and of a twist of the framing are not empty.
* `Skein.image_flatRing_stripDomain`, `Skein.isTrivialKnot_iff`: the flat ring sweeps out the
  standard flat annulus, so that a trivial framed knot is the image of that annulus under an
  oriented coordinate ball.
* `Skein.isTrivialUnion_empty_iff`: the unions of the empty link with a trivial framed knot are
  the trivial framed knots.
* `Skein.IsKauffmanQuadruple.image_union`, `Skein.IsFramingTwist.image_union`: the two pictures
  under an orientation-preserving embedding, beside further bands.
* `Skein.KauffmanLinkModule.mk_eq_mk_of_isotopic`, `mk_add_mk_eq`, `mk_eq_smul_mk`: the relations
  of the module; `span_range_mk_eq_top`: the classes of framed links span.
* `Skein.KauffmanLinkModule.existsUnique_linearMap`: the universal property.
* `Skein.KauffmanLinkModule.trivialComponentRelations`: the submodule of the relations
  `L ⊔ T₁ = ((a + a⁻¹) x⁻¹ - 1) L` removing a trivial component, for every framed link `L`.
* `Skein.KauffmanLinkModule.mkQ_mk_eq_of_isTrivialUnion`, `mkQ_mk_eq_of_isTrivialKnot`,
  `existsUnique_linearMap_mkQ`: the same for the quotient by the relations removing a trivial
  component.
-/

open Set Function
open scoped Manifold ContDiff

namespace Skein

section Predicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- A framed link with a point is not the empty link. -/
theorem FramedLink.ne_empty_of_coe_nonempty [T2Space M] [IsManifold I ∞ M] {L : FramedLink I M}
    (h : (L : Set M).Nonempty) :
    L ≠ ∅ := fun hL => h.ne_empty ((FramedLink.eq_empty_iff L).1 hL)

/-- The four links of a Kauffman quadruple have points. -/
theorem IsKauffmanQuadruple.coe_nonempty {o : Manifold.Orientation I M}
    {Lp Lm L0 Li : FramedLink I M} (h : IsKauffmanQuadruple o Lp Lm L0 Li) :
    (Lp : Set M).Nonempty ∧ (Lm : Set M).Nonempty ∧ (L0 : Set M).Nonempty ∧
      (Li : Set M).Nonempty := by
  obtain ⟨φ, hφ, hb, ⟨n', b', -, hLb', ⟨i, t₀, c, e, -, he, -⟩, -⟩, hp, -, h0, hi, -, hp0, hpi⟩ := h
  have h3 : IsSkeinTriple o Lp L0 Li := ⟨φ, hφ, hb, hp, h0, hi, hp0, hpi⟩
  refine ⟨h3.nonempty.1, ⟨b' i (t₀, 0), ?_⟩, h3.nonempty.2.1, h3.nonempty.2.2⟩
  rw [hLb']
  exact ⟨i, t₀, 0, by simp, rfl⟩

/-- The two links of a twist of the framing have points. -/
theorem IsFramingTwist.coe_nonempty {o : Manifold.Orientation I M} {L L' : FramedLink I M}
    (h : IsFramingTwist o L L') : (L : Set M).Nonempty ∧ (L' : Set M).Nonempty := by
  obtain ⟨φ, -, -, hL, hL', -⟩ := h
  have hB : (!₂[0, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := by
    intro k
    fin_cases k <;> simp
  have h1 : φ !₂[0, 0, 0] ∈ (L : Set M) ∩ φ '' standardBall := by
    rw [hL]
    exact ⟨_, ⟨⟨(0, 0), by simp [stripDomain], by simp [flatStrip]⟩, hB⟩, rfl⟩
  have h2 : φ !₂[0, 0, 0] ∈ (L' : Set M) ∩ φ '' standardBall := by
    rw [hL']
    exact ⟨_, ⟨⟨(0, 0), by simp [stripDomain], by simp [twistedStrip]⟩, hB⟩, rfl⟩
  exact ⟨⟨_, h1.1⟩, ⟨_, h2.1⟩⟩

/-- The flat ring sweeps out the standard flat annulus: the points `flatRing (θ, s)` with
`|s| ≤ 1` are the points of the plane `z = 0` at distance between `1` and `2` from the origin. -/
theorem image_flatRing_stripDomain : flatRing '' stripDomain = standardAnnulus :=
  image_ring_eq_standardAnnulus

/-- A trivial framed knot is the image of the standard flat annulus under an oriented coordinate
ball. -/
theorem isTrivialKnot_iff {o : Manifold.Orientation I M} {T : FramedLink I M} :
    IsTrivialKnot o T ↔
      ∃ φ : EuclideanSpace ℝ (Fin 3) → M, IsOrientedBall o φ ∧
        (T : Set M) = φ '' standardAnnulus := by
  rw [IsTrivialKnot, image_flatRing_stripDomain]

/-- The unions of the empty link with a trivial framed knot are the trivial framed knots. -/
theorem isTrivialUnion_empty_iff [T2Space M] {o : Manifold.Orientation I M} {T : FramedLink I M} :
    IsTrivialUnion o ∅ T ↔ IsTrivialKnot o T := by
  rw [isTrivialKnot_iff]
  constructor
  · rintro ⟨φ, hφ, -, hT⟩
    exact ⟨φ, hφ, by rw [hT, FramedLink.coe_empty, Set.empty_union]⟩
  · rintro ⟨φ, hφ, hT⟩
    exact ⟨φ, hφ, by simp, by rw [hT, FramedLink.coe_empty, Set.empty_union]⟩

end Predicates

section Embeddings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

/-- A Kauffman quadruple under an embedding, beside further bands.  Let `j : M → M'` be a smooth
injective orientation-preserving map and `c` a family of bands of `M'` disjoint from the range
of `j`.  If four framed links of `M` form a Kauffman quadruple, then so do four framed links of
`M'` whose underlying sets are the images of the four links together with `bandSet c`. -/
theorem IsKauffmanQuadruple.image_union {Lp Lm L0 Li : FramedLink I M}
    (h : IsKauffmanQuadruple o Lp Lm L0 Li)
    {j : M → M'} (hj : ContMDiff I I' ∞ j) (hinj : Function.Injective j) (ho : o.Preserves o' j)
    {m : ℕ} {c : Fin m → ℝ × ℝ → M'} (hc : IsBandFamily I' c)
    (hdisj : Disjoint (range j) (bandSet c)) {Lp' Lm' L0' Li' : FramedLink I' M'}
    (hp : (Lp' : Set M') = j '' (Lp : Set M) ∪ bandSet c)
    (hm : (Lm' : Set M') = j '' (Lm : Set M) ∪ bandSet c)
    (h0 : (L0' : Set M') = j '' (L0 : Set M) ∪ bandSet c)
    (hi : (Li' : Set M') = j '' (Li : Set M) ∪ bandSet c) :
    IsKauffmanQuadruple o' Lp' Lm' L0' Li' := by
  obtain ⟨φ, hφ, ⟨n, b, hb, hLb, hover, hunder⟩, ⟨n', b', hb', hLb', hover', hunder'⟩,
    e1, e2, e3, e4, e5, e6, e7⟩ := h
  refine ⟨j ∘ φ, hφ.comp hj hinj ho,
    ⟨n + m, Fin.append (fun i p => j (b i p)) c, (hb.comp_append hj hinj ho hc hdisj).1, ?_,
      hover.comp_append j c, hunder.comp_append j c⟩,
    ⟨n' + m, Fin.append (fun i p => j (b' i p)) c, (hb'.comp_append hj hinj ho hc hdisj).1, ?_,
      hover'.comp_append j c, hunder'.comp_append j c⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp, hLb, (hb.comp_append hj hinj ho hc hdisj).2]
  · rw [hm, hLb', (hb'.comp_append hj hinj ho hc hdisj).2]
  · rw [hp, image_comp, image_comp, image_union_inter_image hinj hdisj, e1]
  · rw [hm, image_comp, image_comp, image_union_inter_image hinj hdisj, e2]
  · rw [h0, image_comp, image_comp, image_union_inter_image hinj hdisj, e3]
  · rw [hi, image_comp, image_comp, image_union_inter_image hinj hdisj, e4]
  · rw [hp, hm, image_comp, image_union_diff_image hinj hdisj, image_union_diff_image hinj hdisj,
      e5]
  · rw [hp, h0, image_comp, image_union_diff_image hinj hdisj, image_union_diff_image hinj hdisj,
      e6]
  · rw [hp, hi, image_comp, image_union_diff_image hinj hdisj, image_union_diff_image hinj hdisj,
      e7]

/-- A twist of the framing under an embedding, beside further bands.  Let `j : M → M'` be a
smooth injective orientation-preserving map and `c` a family of bands of `M'` disjoint from the
range of `j`.  If the framed link `L₁` of `M` is obtained from `L` by a positive twist of the
framing, then the same holds for framed links of `M'` whose underlying sets are the images of `L`
and `L₁` together with `bandSet c`. -/
theorem IsFramingTwist.image_union {L L₁ : FramedLink I M} (h : IsFramingTwist o L L₁)
    {j : M → M'} (hj : ContMDiff I I' ∞ j) (hinj : Function.Injective j) (ho : o.Preserves o' j)
    {m : ℕ} {c : Fin m → ℝ × ℝ → M'} (hc : IsBandFamily I' c)
    (hdisj : Disjoint (range j) (bandSet c)) {L' L₁' : FramedLink I' M'}
    (hL : (L' : Set M') = j '' (L : Set M) ∪ bandSet c)
    (hL₁ : (L₁' : Set M') = j '' (L₁ : Set M) ∪ bandSet c) : IsFramingTwist o' L' L₁' := by
  obtain ⟨φ, hφ, ⟨n, b, hb, hLb, hflat⟩, e1, e2, e3⟩ := h
  refine ⟨j ∘ φ, hφ.comp hj hinj ho,
    ⟨n + m, Fin.append (fun i p => j (b i p)) c, (hb.comp_append hj hinj ho hc hdisj).1, ?_,
      hflat.comp_append j c⟩, ?_, ?_, ?_⟩
  · rw [hL, hLb, (hb.comp_append hj hinj ho hc hdisj).2]
  · rw [hL, image_comp, image_comp, image_union_inter_image hinj hdisj, e1]
  · rw [hL₁, image_comp, image_comp, image_union_inter_image hinj hdisj, e2]
  · rw [hL, hL₁, image_comp, image_union_diff_image hinj hdisj,
      image_union_diff_image hinj hdisj, e3]

end Embeddings

section Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace KauffmanLinkModule

open SkeinModule (classOf liftFree liftFree_single exists_classOf classOf_eq_of_isotopic)

variable (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (a x : Rˣ)

/-- The generators of the Kauffman skein relations, with the isotopy classes written as classes
of framed links: the relators of the Kauffman quadruples and of the twists of the framing. -/
theorem mem_kauffmanRelators_iff {r : LinkClass I M →₀ R} :
    r ∈ kauffmanRelators o R a x ↔
      (∃ Lp Lm L0 Li : FramedLink I M, IsKauffmanQuadruple o Lp Lm L0 Li ∧
        r = Finsupp.single (classOf Lp) 1 + Finsupp.single (classOf Lm) 1 -
          (x : R) • (Finsupp.single (classOf L0) 1 + Finsupp.single (classOf Li) 1)) ∨
      ∃ L L' : FramedLink I M, IsFramingTwist o L L' ∧
        r = Finsupp.single (classOf L') 1 - (a : R) • Finsupp.single (classOf L) 1 :=
  Iff.rfl

/-- Isotopic framed links have the same class in the module of the skein and framing relations. -/
theorem mk_eq_mk_of_isotopic {L L' : FramedLink I M} (h : L.IsotopicB L') :
    mk o R a x L = mk o R a x L' :=
  congrArg (fun c => (Submodule.span R (kauffmanRelators o R a x)).mkQ (Finsupp.single c (1 : R)))
    (classOf_eq_of_isotopic h)

/-- The Kauffman skein relation in the module: `[L₊] + [L₋] = x ([L₀] + [L∞])` for a Kauffman
quadruple. -/
theorem mk_add_mk_eq {Lp Lm L0 Li : FramedLink I M} (h : IsKauffmanQuadruple o Lp Lm L0 Li) :
    mk o R a x Lp + mk o R a x Lm = (x : R) • (mk o R a x L0 + mk o R a x Li) := by
  have h0 : (Submodule.span R (kauffmanRelators o R a x)).mkQ
      (Finsupp.single (classOf Lp) (1 : R) + Finsupp.single (classOf Lm) 1 -
        (x : R) • (Finsupp.single (classOf L0) 1 + Finsupp.single (classOf Li) 1)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span
      ((mem_kauffmanRelators_iff o R a x).mpr (Or.inl ⟨Lp, Lm, L0, Li, h, rfl⟩)))
  rw [map_sub, map_add, map_smul, map_add, sub_eq_zero] at h0
  exact h0

/-- The framing relation in the module: `[L⁽¹⁾] = a [L]` for a positive twist of the framing. -/
theorem mk_eq_smul_mk {L L' : FramedLink I M} (h : IsFramingTwist o L L') :
    mk o R a x L' = (a : R) • mk o R a x L := by
  have h0 : (Submodule.span R (kauffmanRelators o R a x)).mkQ
      (Finsupp.single (classOf L') (1 : R) - (a : R) • Finsupp.single (classOf L) 1) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span
      ((mem_kauffmanRelators_iff o R a x).mpr (Or.inr ⟨L, L', h, rfl⟩)))
  rw [map_sub, map_smul, sub_eq_zero] at h0
  exact h0

/-- The classes of framed links span the module of the skein and framing relations. -/
theorem span_range_mk_eq_top : Submodule.span R (Set.range (mk o R a x)) = ⊤ := by
  rw [eq_top_iff]
  rintro y -
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (Submodule.span R (kauffmanRelators o R a x)) y
  induction v using Finsupp.induction_linear with
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add v w hv hw =>
    rw [map_add]
    exact Submodule.add_mem _ hv hw
  | single c r =>
    obtain ⟨L, rfl⟩ := exists_classOf c
    have : (Submodule.span R (kauffmanRelators o R a x)).mkQ (Finsupp.single (classOf L) r) =
        r • mk o R a x L := by
      show _ = r • (Submodule.span R (kauffmanRelators o R a x)).mkQ (Finsupp.single (classOf L) 1)
      rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨L, rfl⟩)

/-- **Universal property of the module of the skein and framing relations.**  A function `f` on
framed links with values in an `R`-module which is constant on isotopy classes and satisfies
`f L₊ + f L₋ = x • (f L₀ + f L∞)` for every Kauffman quadruple and `f L⁽¹⁾ = a • f L` for every
positive twist of the framing, is induced by exactly one linear map on the module of the skein and
framing relations. -/
theorem existsUnique_linearMap {N : Type*} [AddCommGroup N] [Module R N] (f : FramedLink I M → N)
    (hiso : ∀ L L' : FramedLink I M, L.IsotopicB L' → f L = f L')
    (hquad : ∀ Lp Lm L0 Li : FramedLink I M, IsKauffmanQuadruple o Lp Lm L0 Li →
      f Lp + f Lm = (x : R) • (f L0 + f Li))
    (htwist : ∀ L L' : FramedLink I M, IsFramingTwist o L L' → f L' = (a : R) • f L) :
    ∃! Φ : KauffmanLinkModule o R a x →ₗ[R] N, ∀ L, Φ (mk o R a x L) = f L := by
  have hs : ∀ L : FramedLink I M, liftFree R f hiso (Finsupp.single (classOf L) 1) = f L :=
    fun L => by rw [liftFree_single, one_smul]
  have hker : Submodule.span R (kauffmanRelators o R a x) ≤ LinearMap.ker (liftFree R f hiso) := by
    rw [Submodule.span_le]
    intro r hr
    rcases (mem_kauffmanRelators_iff o R a x).mp hr with
      ⟨Lp, Lm, L0, Li, h, rfl⟩ | ⟨L, L', h, rfl⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add, map_smul, map_add, hs, hs, hs,
        hs, hquad Lp Lm L0 Li h, sub_self]
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, hs, hs, htwist L L' h, sub_self]
  refine ⟨(Submodule.span R (kauffmanRelators o R a x)).liftQ (liftFree R f hiso) hker, hs, ?_⟩
  intro Φ hΦ
  apply LinearMap.ext_on_range (span_range_mk_eq_top o R a x)
  intro L
  rw [hΦ L]
  exact (hs L).symm

/-! ### The relations removing a trivial component -/

/-- The relations removing a trivial component, in the module of the skein and framing
relations: the submodule spanned by the elements `[L ⊔ T₁] - ((a + a⁻¹) x⁻¹ - 1) [L]`, one for
each framed link `L`, the empty link included, and each union `L ⊔ T₁` of `L` with a trivial
framed knot.  For the empty link the element is `[T₁] - ((a + a⁻¹) x⁻¹ - 1) [∅]`. -/
noncomputable def trivialComponentRelations : Submodule R (KauffmanLinkModule o R a x) :=
  Submodule.span R {r | ∃ L L' : FramedLink I M, IsTrivialUnion o L L' ∧
    r = mk o R a x L' - (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • mk o R a x L}

/-- The relation removing a trivial component holds modulo the submodule of these relations:
`[L ⊔ T₁] = ((a + a⁻¹) x⁻¹ - 1) [L]`. -/
theorem mkQ_mk_eq_of_isTrivialUnion {L L' : FramedLink I M} (h : IsTrivialUnion o L L') :
    (trivialComponentRelations o R a x).mkQ (mk o R a x L') =
      (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) •
        (trivialComponentRelations o R a x).mkQ (mk o R a x L) := by
  have h0 : (trivialComponentRelations o R a x).mkQ (mk o R a x L' -
      (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • mk o R a x L) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨L, L', h, rfl⟩)
  rw [map_sub, map_smul, sub_eq_zero] at h0
  exact h0

/-- **The value of the trivial framed knot.**  Modulo the relations removing a trivial component,
the class of a trivial framed knot is `(a + a⁻¹ - x) x⁻¹` times the class of the empty link. -/
theorem mkQ_mk_eq_of_isTrivialKnot [T2Space M] {T : FramedLink I M} (h : IsTrivialKnot o T) :
    (trivialComponentRelations o R a x).mkQ (mk o R a x T) =
      (((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) * ((x⁻¹ : Rˣ) : R)) •
        (trivialComponentRelations o R a x).mkQ (mk o R a x ∅) := by
  rw [mkQ_mk_eq_of_isTrivialUnion o R a x (isTrivialUnion_empty_iff.mpr h), sub_mul,
    Units.mul_inv]

/-- **Universal property of the quotient by the relations removing a trivial component.**  A
function `f` on framed links with values in an `R`-module which is constant on isotopy classes
and satisfies `f L₊ + f L₋ = x • (f L₀ + f L∞)` for every Kauffman quadruple,
`f L⁽¹⁾ = a • f L` for every positive twist of the framing and
`f (L ⊔ T₁) = ((a + a⁻¹) x⁻¹ - 1) • f L` for every union with a trivial framed knot, is induced
by exactly one linear map on the quotient of the module of the skein and framing relations by the
relations removing a trivial component. -/
theorem existsUnique_linearMap_mkQ {N : Type*} [AddCommGroup N] [Module R N]
    (f : FramedLink I M → N)
    (hiso : ∀ L L' : FramedLink I M, L.IsotopicB L' → f L = f L')
    (hquad : ∀ Lp Lm L0 Li : FramedLink I M, IsKauffmanQuadruple o Lp Lm L0 Li →
      f Lp + f Lm = (x : R) • (f L0 + f Li))
    (htwist : ∀ L L' : FramedLink I M, IsFramingTwist o L L' → f L' = (a : R) • f L)
    (htriv : ∀ L L' : FramedLink I M, IsTrivialUnion o L L' →
      f L' = (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • f L) :
    ∃! Φ : (KauffmanLinkModule o R a x ⧸ trivialComponentRelations o R a x) →ₗ[R] N,
      ∀ L, Φ ((trivialComponentRelations o R a x).mkQ (mk o R a x L)) = f L := by
  obtain ⟨Ψ, hΨ, -⟩ := existsUnique_linearMap o R a x f hiso hquad htwist
  have hker : trivialComponentRelations o R a x ≤ LinearMap.ker Ψ := by
    refine Submodule.span_le.2 ?_
    rintro r ⟨L, L', h, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, hΨ, hΨ, htriv L L' h, sub_self]
  refine ⟨(trivialComponentRelations o R a x).liftQ Ψ hker, hΨ, ?_⟩
  intro Φ hΦ
  refine LinearMap.ext fun y => ?_
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (trivialComponentRelations o R a x) y
  have hv : v ∈ Submodule.span R (Set.range (mk o R a x)) := by
    rw [span_range_mk_eq_top]
    exact Submodule.mem_top
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨L, rfl⟩ := hv
    rw [hΦ L]
    exact (hΨ L).symm
  | zero => simp
  | add v w _ _ hv hw => rw [map_add, map_add, map_add, hv, hw]
  | smul c v _ hv => rw [map_smul, map_smul, map_smul, hv]

end KauffmanLinkModule

end Module

end Skein
