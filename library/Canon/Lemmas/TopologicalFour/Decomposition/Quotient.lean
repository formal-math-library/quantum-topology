/-
Quotients of compact metric spaces by closed relations and by null families.
-/
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Bases
import Mathlib.Topology.Separation.Regular

/-!
# Decompositions of compact metric spaces

A closed equivalence relation on a compact metric space has a compact metrisable quotient, and the
relation given by a null family of pairwise disjoint compact sets is closed.  So such a family is
the family of nondegenerate fibres of a surjection onto a compact metric space, through which
every continuous map constant on the members factors.

* `TopologicalFour.exists_metric_quotient`: the quotient by a closed equivalence relation;
* `TopologicalFour.isClosed_rel_of_null`: the relation of a null family is closed;
* `TopologicalFour.exists_metric_quotient_of_null`: the quotient by a null family;
* `TopologicalFour.exists_continuous_descend`, `TopologicalFour.exists_homeomorph_descend`: maps
  descend to quotients.
-/

open Metric Set TopologicalSpace

namespace TopologicalFour

universe u

/-- A compact Hausdorff image of a second countable compact space is second countable: the sets of
points whose fibres lie in finitely many basic sets form a basis. -/
theorem secondCountableTopology_of_surjective {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [TopologicalSpace Y] [T2Space Y] {f : X → Y} (hf : Continuous f)
    (hs : Function.Surjective f) : SecondCountableTopology Y := by
  obtain ⟨b, hbc, -, hb⟩ := exists_countable_basis X
  let w : Set (Set X) → Set Y := fun s => (f '' (⋃₀ s)ᶜ)ᶜ
  refine (IsTopologicalBasis.secondCountableTopology (b := w '' {s | s.Finite ∧ s ⊆ b}) ?_
    ((countable_ofPred_finite_subset hbc).image w))
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun y U hy hU => ?_
  · rintro - ⟨s, ⟨-, hsb⟩, rfl⟩
    exact (hf.isClosedMap _ (isOpen_sUnion fun t ht => hb.isOpen (hsb ht)).isClosed_compl).isOpen_compl
  have hK : IsCompact (f ⁻¹' {y}) := (isClosed_singleton.preimage hf).isCompact
  obtain ⟨s, hsU, hsf, hys⟩ := hK.elim_finite_subcover_image
    (b := {t ∈ b | t ⊆ f ⁻¹' U}) (c := id) (fun t ht => hb.isOpen ht.1) fun x hx => by
      obtain ⟨t, ht, hxt, htU⟩ := hb.exists_subset_of_mem_open
        (show x ∈ f ⁻¹' U by rwa [mem_preimage, mem_singleton_iff.1 hx]) (hU.preimage hf)
      exact mem_biUnion (⟨ht, htU⟩ : t ∈ {t ∈ b | t ⊆ f ⁻¹' U}) hxt
  refine ⟨w s, ⟨s, ⟨hsf, fun t ht => (hsU ht).1⟩, rfl⟩, ?_, fun z hz => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    have := hys (rfl : f x = f x)
    exact hx (by simpa [sUnion_eq_biUnion] using this)
  · obtain ⟨x, rfl⟩ := hs z
    have hx : x ∈ ⋃₀ s := by_contra fun h => hz ⟨x, h, rfl⟩
    obtain ⟨t, ht, hxt⟩ := hx
    exact (hsU ht).2 hxt

/-- A closed equivalence relation on a compact metric space is the relation of having the same
image under a surjection onto a compact metric space. -/
theorem exists_metric_quotient {X : Type u} [MetricSpace X] [CompactSpace X] (r : Setoid X)
    (hr : IsClosed {p : X × X | r p.1 p.2}) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (_ : CompactSpace Y) (f : X → Y),
      Continuous f ∧ Function.Surjective f ∧ ∀ x x', f x = f x' ↔ r x x' := by
  have hq : IsClosedMap (Quotient.mk r) := fun A hA => by
    refine isQuotientMap_quotient_mk'.isClosed_preimage.1 ?_
    have : Quotient.mk r ⁻¹' (Quotient.mk r '' A) =
        Prod.fst '' ({p : X × X | r p.1 p.2} ∩ univ ×ˢ A) := by
      ext x
      constructor
      · rintro ⟨a, ha, e⟩
        exact ⟨(x, a), ⟨Quotient.exact e.symm, trivial, ha⟩, rfl⟩
      · rintro ⟨⟨_, a⟩, ⟨h, -, ha⟩, rfl⟩
        exact ⟨a, ha, (Quotient.sound h).symm⟩
    rw [show Quotient.mk' = Quotient.mk r from rfl, this]
    exact ((hr.inter (isClosed_univ.prod hA)).isCompact.image continuous_fst).isClosed
  have : T2Space (Quotient r) := by
    refine ⟨fun y y' hne => ?_⟩
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
    obtain ⟨x', rfl⟩ := Quotient.mk_surjective y'
    have hc : ∀ z, IsClosed {a | r a z} := fun z => hr.preimage (continuous_id.prodMk continuous_const)
    obtain ⟨U, V, hU, hV, hxU, hxV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
      (hc x).isCompact (hc x').isCompact (disjoint_left.2 fun a h h' =>
        hne (Quotient.sound (r.trans' (r.symm' h) h')))
    refine ⟨(Quotient.mk r '' Uᶜ)ᶜ, (Quotient.mk r '' Vᶜ)ᶜ, (hq _ hU.isClosed_compl).isOpen_compl,
      (hq _ hV.isClosed_compl).isOpen_compl, ?_, ?_, disjoint_left.2 fun y => ?_⟩
    · rintro ⟨a, ha, e⟩
      exact ha (hxU (Quotient.exact e))
    · rintro ⟨a, ha, e⟩
      exact ha (hxV (Quotient.exact e))
    · obtain ⟨a, rfl⟩ := Quotient.mk_surjective y
      exact fun h h' => hUV.le_bot ⟨by_contra fun hn => h ⟨a, hn, rfl⟩,
        by_contra fun hn => h' ⟨a, hn, rfl⟩⟩
  have := secondCountableTopology_of_surjective (f := Quotient.mk r) continuous_quotient_mk'
    Quotient.mk_surjective
  let := metrizableSpaceMetric (Quotient r)
  exact ⟨Quotient r, this, inferInstance, Quotient.mk r, continuous_quotient_mk',
    Quotient.mk_surjective, fun x x' => Quotient.eq⟩

variable {X : Type u} [MetricSpace X]

/-- Lying in one member of a null family of compact sets, or being equal, is a closed
relation. -/
theorem isClosed_rel_of_null {D : Set (Set X)} (hcpt : ∀ B ∈ D, IsCompact B)
    (hnull : ∀ δ > 0, {B ∈ D | δ < diam B}.Finite) :
    IsClosed {p : X × X | p.1 = p.2 ∨ ∃ B ∈ D, p.1 ∈ B ∧ p.2 ∈ B} := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro p hp
  simp only [mem_compl_iff, mem_ofPred_eq, not_or, not_exists, not_and] at hp
  set δ := dist p.1 p.2 / 3 with hδ
  have hδ0 : 0 < δ := by have := dist_pos.2 hp.1; positivity
  set W := ⋃ B ∈ {B ∈ D | δ < diam B}, B ×ˢ B with hW
  have hWc : IsClosed W :=
    (hnull δ hδ0).isClosed_biUnion fun B hB => ((hcpt B hB.1).prod (hcpt B hB.1)).isClosed
  have hpW : p ∉ W := by
    simp only [hW, mem_iUnion, not_exists]
    exact fun B hB h => hp.2 B hB.1 h.1 h.2
  obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.1 hWc.isOpen_compl p hpW
  refine ⟨min ρ δ, lt_min hρ hδ0, fun q hq hqR => ?_⟩
  have hqρ : q ∈ ball p ρ := ball_subset_ball (min_le_left _ _) hq
  have h1 : dist q.1 p.1 < δ ∧ dist q.2 p.2 < δ := by
    have := (mem_ball.1 hq).trans_le (min_le_right _ _)
    rwa [Prod.dist_eq, max_lt_iff] at this
  have h2 := dist_triangle4 p.1 q.1 q.2 p.2
  rw [dist_comm p.1 q.1] at h2
  rcases hqR with e | ⟨B, hB, ha, hb⟩
  · rw [e, dist_self] at h2
    rw [e] at h1
    linarith [h1.1, h1.2]
  · by_cases hbig : δ < diam B
    · exact hρW hqρ (mem_biUnion (⟨hB, hbig⟩ : B ∈ {B ∈ D | δ < diam B}) ⟨ha, hb⟩)
    · have := dist_le_diam_of_mem (hcpt B hB).isBounded ha hb
      linarith [h1.1, h1.2, not_lt.1 hbig]

/-- A null family of pairwise disjoint compact sets is, up to members with one point, the family
of nondegenerate fibres of a surjection onto a compact metric space, whose fibres are again
null. -/
theorem exists_metric_quotient_of_null [CompactSpace X] {D : Set (Set X)}
    (hcpt : ∀ B ∈ D, IsCompact B) (hdisj : D.Pairwise Disjoint)
    (hnull : ∀ δ > 0, {B ∈ D | δ < diam B}.Finite) :
    ∃ (Y : Type u) (_ : MetricSpace Y) (_ : CompactSpace Y) (f : X → Y),
      Continuous f ∧ Function.Surjective f ∧
      (∀ x x', f x = f x' ↔ x = x' ∨ ∃ B ∈ D, x ∈ B ∧ x' ∈ B) ∧
      (∀ y, (f ⁻¹' {y}).Nontrivial → f ⁻¹' {y} ∈ D) ∧
      ∀ δ > 0, {y : Y | δ < diam (f ⁻¹' {y})}.Finite := by
  let r : Setoid X :=
    { r := fun x x' => x = x' ∨ ∃ B ∈ D, x ∈ B ∧ x' ∈ B
      iseqv := ⟨fun _ => Or.inl rfl, fun h => h.imp Eq.symm
        (fun ⟨B, hB, h, h'⟩ => ⟨B, hB, h', h⟩), fun {x y z} h h' => by
          rcases h with rfl | ⟨B, hB, hxB, hyB⟩
          · exact h'
          rcases h' with rfl | ⟨C, hC, hyC, hzC⟩
          · exact Or.inr ⟨B, hB, hxB, hyB⟩
          obtain rfl : B = C := hdisj.eq hB hC (not_disjoint_iff.2 ⟨y, hyB, hyC⟩)
          exact Or.inr ⟨B, hB, hxB, hzC⟩⟩ }
  obtain ⟨Y, hY, hYc, f, hf, hfs, hfr⟩ := exists_metric_quotient r (isClosed_rel_of_null hcpt hnull)
  have hmem : ∀ y, (f ⁻¹' {y}).Nontrivial → f ⁻¹' {y} ∈ D := by
    rintro y ⟨a, ha, b, hb, hab⟩
    obtain h | ⟨B, hB, haB, -⟩ := (hfr a b).1 ((mem_singleton_iff.1 ha).trans hb.symm)
    · exact absurd h hab
    convert hB using 1
    ext z
    refine ⟨fun hz => ?_, fun hz => ((hfr z a).2 (Or.inr ⟨B, hB, hz, haB⟩)).trans ha⟩
    obtain rfl | ⟨C, hC, hzC, haC⟩ := (hfr z a).1 ((mem_singleton_iff.1 hz).trans ha.symm)
    · exact haB
    · rwa [hdisj.eq hB hC (not_disjoint_iff.2 ⟨a, haB, haC⟩)]
  refine ⟨Y, hY, hYc, f, hf, hfs, hfr, hmem, fun δ hδ => ?_⟩
  have hnt : ∀ y, δ < diam (f ⁻¹' {y}) → (f ⁻¹' {y}).Nontrivial := fun y hy =>
    not_subsingleton_iff.1 fun h => hy.not_ge ((diam_subsingleton h).le.trans hδ.le)
  refine Set.Finite.of_finite_image (f := fun y => f ⁻¹' {y}) ((hnull δ hδ).subset ?_)
    (hfs.preimage_injective.comp singleton_injective).injOn
  rintro - ⟨y, hy, rfl⟩
  exact ⟨hmem y (hnt y hy), hy⟩

/-- A continuous map constant on the fibres of a surjection of a compact space onto a Hausdorff
space factors continuously through it. -/
theorem exists_continuous_descend {X Y Z : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] {f : X → Y} (hf : Continuous f)
    (hs : Function.Surjective f) {g : X → Z} (hg : Continuous g)
    (hfg : ∀ x x', f x = f x' → g x = g x') : ∃ g' : Y → Z, Continuous g' ∧ g' ∘ f = g :=
  ⟨g ∘ Function.surjInv hs, (hf.isClosedMap.isQuotientMap hf hs).continuous_iff.2 (by
    simpa [Function.comp_def, fun x => hfg _ x (Function.surjInv_eq hs (f x))] using hg),
    funext fun x => hfg _ x (Function.surjInv_eq hs (f x))⟩

/-- A homeomorphism which carries the fibres of one surjection onto those of another gives a
homeomorphism of the images. -/
theorem exists_homeomorph_descend {X X' Y Y' : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace X'] [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Y'] [T2Space Y']
    {f : X → Y} (hf : Continuous f) (hs : Function.Surjective f) {f' : X' → Y'}
    (hf' : Continuous f') (hs' : Function.Surjective f') (h : X ≃ₜ X')
    (hh : ∀ x z, f x = f z ↔ f' (h x) = f' (h z)) :
    ∃ k : Y ≃ₜ Y', ∀ x, k (f x) = f' (h x) := by
  obtain ⟨g, hg, hgf⟩ := exists_continuous_descend hf hs (hf'.comp h.continuous)
    fun x z e => (hh x z).1 e
  have hgb : Function.Bijective g := by
    refine ⟨fun y y' e => ?_, fun y => ?_⟩
    · obtain ⟨x, rfl⟩ := hs y
      obtain ⟨z, rfl⟩ := hs y'
      exact (hh x z).2 (by simpa [Function.comp_def] using
        (congrFun hgf x).symm.trans (e.trans (congrFun hgf z)))
    · obtain ⟨a, rfl⟩ := hs' y
      exact ⟨f (h.symm a), by simpa using congrFun hgf (h.symm a)⟩
  have : CompactSpace Y := hs.compactSpace hf
  exact ⟨hg.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hgb), fun x => congrFun hgf x⟩

end TopologicalFour
