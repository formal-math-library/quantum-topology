/-
Lemmas only: the parts of one winding number of the completed skein of the solid torus.
-/
import Canon.Lemmas.Geometry.SkeinCount.SeriesCoeff
import Canon.Lemmas.Geometry.SkeinCount.Winding
import Canon.Lemmas.Homfly.FramedSkein.DegreeGrading

/-!
# The parts of one winding number

The relations of the skein of the solid torus keep the winding number, so the links of one winding
number in a series give a projection of the completed skein.

* `SkeinsOnBranes.SeriesSpace.filterLinks`: the links with a property in a series.
* `SkeinsOnBranes.exists_windingProjection`: the projection to the part of one winding number.
* `SkeinsOnBranes.exists_windingMap`: the parts are completions of those of the framed skein.
* `SkeinsOnBranes.iSupIndep_windingPart`: the parts are independent.

This file contains lemmas and auxiliary definitions only.
-/

open Homfly Skein
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

section Filter

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ F HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

open scoped Classical in
/-- The part of a series which consists of the links with the property `P`. -/
def SeriesSpace.filterLinks (P : OrientedLinkClass IM M → Prop) :
    SeriesSpace IM M →ₗ[LaurentSeries (FramingRing M)] SeriesSpace IM M where
  toFun f := show seriesSubgroup IM M from ⟨fun n => (f.coeff n).filter P,
    f.2.imp fun _ h n hn => (congrArg (Finsupp.filter P) (h n hn)).trans (Finsupp.filter_zero P)⟩
  map_add' _ _ := SeriesSpace.ext fun _ => Finsupp.filter_add
  map_smul' r f := SeriesSpace.ext fun n => by
    have h1 := HahnModule.coeff_smul r (toHahnModule f) n
    have h2 := HahnModule.coeff_smul_right (x := r) (a := n)
      (y := toHahnModule (show seriesSubgroup IM M from ⟨fun n => (f.coeff n).filter P,
        f.2.imp fun _ h n hn => (congrArg (Finsupp.filter P) (h n hn)).trans
          (Finsupp.filter_zero P)⟩))
      ((HahnModule.of (FramingRing M)).symm (toHahnModule f)).isPWO_support
      fun k hk hk' => hk ((congrArg (Finsupp.filter P) hk').trans (Finsupp.filter_zero P))
    refine (congrArg (Finsupp.filterAddHom P) h1).trans (Eq.trans ?_ h2.symm)
    rw [map_sum]
    exact Finset.sum_congr rfl fun ij _ => Finsupp.filter_smul

end Filter

section SolidTorus

open SeriesSpace (HasWinding coeff_link filterLinks)

/-- A link winds as often as its components do together, and in no other way. -/
theorem hasWinding_link_iff {n : ℕ} {b : Fin n → ℝ × ℝ → Circle × ℂ}
    (hb : IsBandFamily ((𝓡 1).prod 𝓘(ℝ, ℂ)) b) {d : Fin n → ℤ}
    (hd : ∀ i, HasDegree (fun s => (b i (s, 0)).1) (d i)) (k : ℤ) :
    HasWinding (.link (.mk b hb)) k ↔ ∑ i, d i = k := by
  choose g hg hgb hgd using hd
  have h0 : ∑ i, (g i 1 - g i 0) = 2 * Real.pi * (∑ i, d i : ℤ) := by
    rw [Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← zero_add (1 : ℝ), hgd i 0]
    ring
  constructor
  · intro h
    obtain ⟨n', b', hb', g', hc, hg', hs⟩ := h 0 (.mk b hb) (by simp [coeff_link])
    have h1 := OrientedFramedLink.Isotopic.sum_turn_eq continuous_fst (L := ⟨n, b, hb⟩)
      (L' := ⟨n', b', hb'⟩) (Quotient.exact hc.symm) (fun i => ⟨hg i, hgb i⟩) hg'
    rw [h0, hs] at h1
    exact_mod_cast mul_left_cancel₀ (by positivity) h1
  · rintro rfl m c hc
    rw [coeff_link] at hc
    split_ifs at hc
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hc)]
      exact ⟨n, b, hb, g, rfl, fun i => ⟨hg i, hgb i⟩, h0⟩
    · exact absurd hc (Finset.notMem_empty _)

/-- A series winds as its links do. -/
theorem hasWinding_iff {f : SeriesSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)} {k : ℤ} :
    HasWinding f k ↔ ∀ m, ∀ c ∈ (f.coeff m).support, HasWinding (.link c) k := by
  refine forall₃_congr fun m c _ => ⟨fun h n c' hc' => ?_, fun h => h 0 c (by simp [coeff_link])⟩
  rw [coeff_link] at hc'
  split_ifs at hc'
  · rwa [Finset.mem_singleton.1 (Finsupp.support_single_subset hc')]
  · exact absurd hc' (Finset.notMem_empty _)

/-- The winding number of a link is unique. -/
theorem SeriesSpace.HasWinding.unique {c : OrientedLinkClass ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}
    {j k : ℤ} (hj : HasWinding (.link c) j) (hk : HasWinding (.link c) k) : j = k := by
  induction c using Quotient.inductionOn with
  | _ L =>
    choose d hd using exists_hasDegree_band continuous_fst L.2.2
    exact ((hasWinding_link_iff L.2.2 hd j).1 hj).symm.trans ((hasWinding_link_iff L.2.2 hd k).1 hk)

open scoped Classical in
/-- In a series of winding number `k` every link has it. -/
theorem filterLinks_eq_self {f : SeriesSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)} {k : ℤ}
    (h : HasWinding f k) : filterLinks (fun c => HasWinding (.link c) k) f = f :=
  SeriesSpace.ext fun m => (Finsupp.filter_eq_self_iff _ _).2 fun c hc =>
    hasWinding_iff.1 h m c (Finsupp.mem_support_iff.2 hc)

open scoped Classical in
/-- In a series of another winding number no link has it. -/
theorem filterLinks_eq_zero {f : SeriesSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)} {j k : ℤ}
    (h : HasWinding f j) (hjk : j ≠ k) : filterLinks (fun c => HasWinding (.link c) k) f = 0 :=
  SeriesSpace.ext fun m => (Finsupp.filter_eq_zero_iff _ _).2 fun c hc => by
    by_contra h0
    exact hjk ((hasWinding_iff.1 h m c (Finsupp.mem_support_iff.2 h0)).unique hc)

open scoped Classical in
/-- The links of one winding number in a series form a series of that winding number. -/
theorem hasWinding_filterLinks (f : SeriesSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)) (k : ℤ) :
    HasWinding (filterLinks (fun c => HasWinding (.link c) k) f) k :=
  hasWinding_iff.2 fun m _ hc =>
    (Finset.mem_filter.1 ((Finsupp.support_filter _ (f.coeff m)).subset hc)).2

variable {o : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)}
  {δ : LaurentSeries (FramingRing (Circle × ℂ))} {p : Circle × ℂ}

/-- **The links of one winding number give a projection** of the completed skein, which agrees with
the one of the framed skein. -/
theorem exists_windingProjection
    (hδ : HahnSeries.single 1 1 * δ = framingPower p 1 - framingPower p (-1))
    {Φ : FramedSkein o (framingPower p 1) (HahnSeries.single 1 1) δ
        →ₗ[LaurentSeries (FramingRing (Circle × ℂ))] CompletedSkein o}
    (hΦ : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → Circle × ℂ) (hb : IsBandFamily ((𝓡 1).prod 𝓘(ℝ, ℂ)) b),
      Φ (FramedSkein.mk o _ _ _ b hb) = CompletedSkein.mk o (.link (.mk b hb)))
    {D : FramedSkein o (framingPower p 1) (HahnSeries.single 1 1) δ
      →ₗ[LaurentSeries (FramingRing (Circle × ℂ))] ℤ →₀ FramedSkein o _ _ δ}
    (hD : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → Circle × ℂ) (hb : IsBandFamily ((𝓡 1).prod 𝓘(ℝ, ℂ)) b)
      (d : Fin n → ℤ), (∀ i, HasDegree (fun s => (b i (s, 0)).1) (d i)) →
        D (FramedSkein.mk o _ _ _ b hb) = Finsupp.single (∑ i, d i) (FramedSkein.mk o _ _ _ b hb))
    (k : ℤ) :
    ∃ π : CompletedSkein o →ₗ[LaurentSeries (FramingRing (Circle × ℂ))] CompletedSkein o,
      (∀ f, π (CompletedSkein.mk o f) =
        CompletedSkein.mk o (filterLinks (fun c => HasWinding (.link c) k) f)) ∧
      ∀ x, π (Φ x) = Φ (D x k) := by
  classical
  let P : OrientedLinkClass ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ) → Prop :=
    fun c => HasWinding (.link c) k
  let T : SeriesSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)
      →ₗ[LaurentSeries (FramingRing (Circle × ℂ))] CompletedSkein o :=
    (relationClosure o).mkQ.comp (filterLinks P)
  let U := Φ.comp ((Finsupp.lapply k).comp D)
  have hT : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → Circle × ℂ) (hb : IsBandFamily ((𝓡 1).prod 𝓘(ℝ, ℂ)) b),
      T (.link (.mk b hb)) = U (FramedSkein.mk o _ _ _ b hb) := fun n b hb => by
    choose d hd using exists_hasDegree_band continuous_fst hb
    have h1 : U (FramedSkein.mk o _ _ _ b hb) =
        Φ (Finsupp.single (∑ i, d i) (FramedSkein.mk o _ _ _ b hb) k) :=
      congrArg (fun x => Φ (x k)) (hD n b hb d hd)
    have h2 := (hasWinding_link_iff hb hd _).2 rfl
    rw [h1]
    by_cases h : ∑ i, d i = k
    · rw [h] at h2
      rw [h, Finsupp.single_eq_same, hΦ]
      exact congrArg (CompletedSkein.mk o) (filterLinks_eq_self h2)
    · rw [Finsupp.single_eq_of_ne' h, map_zero]
      exact (congrArg (CompletedSkein.mk o) (filterLinks_eq_zero h2 h)).trans (map_zero _)
  have hC : relationClosure o ≤ (relationClosure o).comap (filterLinks P) := fun f hf N => by
    obtain ⟨x, hx, hxf⟩ := hf N
    have hx0 : T x = 0 := (Submodule.span_le (p := LinearMap.ker T)).2
      (fun _ => map_eq_zero_of_mem_relators hδ hT) hx
    obtain ⟨y, hy, hyx⟩ := (Submodule.Quotient.mk_eq_zero _).1 hx0 N
    exact ⟨y, hy, fun n hn => (hyx n hn).trans (congrArg (Finsupp.filter P) (hxf n hn))⟩
  refine ⟨(relationClosure o).mapQ _ (filterLinks P) hC, fun f => rfl, fun x => ?_⟩
  refine LinearMap.congr_fun (f := ((relationClosure o).mapQ _ (filterLinks P) hC).comp Φ) (g := U)
    (FramedSkein.hom_ext fun n b hb => ?_) x
  exact (congrArg ((relationClosure o).mapQ _ (filterLinks P) hC) (hΦ n b hb)).trans (hT n b hb)

/-- **The parts are the completions** of the parts of the framed skein which the links of one
winding number span. -/
theorem exists_windingMap
    (hδ : HahnSeries.single 1 1 * δ = framingPower p 1 - framingPower p (-1)) :
    ∃ Φ : FramedSkein o (framingPower p 1) (HahnSeries.single 1 1) δ
        →ₗ[LaurentSeries (FramingRing (Circle × ℂ))] CompletedSkein o,
      (∀ (n : ℕ) (b : Fin n → ℝ × ℝ → Circle × ℂ) (hb : IsBandFamily ((𝓡 1).prod 𝓘(ℝ, ℂ)) b),
        Φ (FramedSkein.mk o _ _ _ b hb) = CompletedSkein.mk o (.link (.mk b hb))) ∧
      ∀ k, (∀ y ∈ FramedSkein.degreePiece o Prod.fst (framingPower p 1) (HahnSeries.single 1 1) δ k,
          Φ y ∈ CompletedSkein.windingPart o k) ∧
        ∀ x ∈ CompletedSkein.windingPart o k, ∀ N : ℤ,
          ∃ y ∈ FramedSkein.degreePiece o Prod.fst (framingPower p 1) (HahnSeries.single 1 1) δ k,
            ∃ g : SeriesSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ),
              (∀ n < N, g.coeff n = 0) ∧ x = Φ y + CompletedSkein.mk o g := by
  classical
  obtain ⟨Φ, hΦ, hΦN⟩ := exists_skeinMap o p hδ
  obtain ⟨D, hD⟩ := FramedSkein.exists_degree_decomposition (o := o) (a := framingPower p 1)
    (z := HahnSeries.single 1 1) (δ := δ) (p := Prod.fst) continuous_fst
  refine ⟨Φ, hΦ, fun k => ?_⟩
  obtain ⟨π, hπ, hπΦ⟩ := exists_windingProjection hδ hΦ hD k
  have hmem : ∀ x, π x ∈ CompletedSkein.windingPart o k := fun x => by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨_, (hπ f).symm, hasWinding_filterLinks f k⟩
  refine ⟨fun y hy => ?_, ?_⟩
  · have h1 : D y = Finsupp.single k y := by
      induction hy using Submodule.span_induction with
      | mem x hx => obtain ⟨n, b, hb, d, hd, rfl, rfl⟩ := hx; exact hD n b hb d hd
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, hx, hy, Finsupp.single_add]
      | smul c x _ hx => rw [map_smul, hx, Finsupp.smul_single]
    have h2 := hπΦ y
    rw [h1, Finsupp.single_eq_same] at h2
    exact h2 ▸ hmem _
  · rintro _ ⟨f, rfl, hf⟩ N
    obtain ⟨y, g, hg, hy⟩ := hΦN f N
    refine ⟨D y k, ?_, SeriesSpace.filterLinks (fun c => HasWinding (.link c) k) g,
      fun n hn => (congrArg (Finsupp.filter _) (hg n hn)).trans (Finsupp.filter_zero _), ?_⟩
    · have h : (FramedSkein.degreePiece o Prod.fst (framingPower p 1) (HahnSeries.single 1 1) δ
          k).mkQ.comp ((Finsupp.lapply k).comp D) = 0 := FramedSkein.hom_ext fun n b hb => by
        choose d hd using exists_hasDegree_band continuous_fst hb
        refine (Submodule.Quotient.mk_eq_zero _).2 ?_
        change D (FramedSkein.mk _ _ _ _ b hb) k ∈ _
        rw [hD n b hb d hd]
        by_cases hk : ∑ i, d i = k
        · rw [hk, Finsupp.single_eq_same]
          exact Submodule.subset_span ⟨n, b, hb, d, hd, hk, rfl⟩
        · rw [Finsupp.single_eq_of_ne' hk]
          exact Submodule.zero_mem _
      exact (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun h y)
    · rw [← hπΦ, ← hπ, ← map_add, ← hy, hπ, filterLinks_eq_self hf]

/-- **The parts are independent.** -/
theorem iSupIndep_windingPart (o : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)) :
    iSupIndep (CompletedSkein.windingPart o) := by
  classical
  obtain ⟨δ, hδ⟩ : ∃ δ, HahnSeries.single 1 1 * δ =
      framingPower ((1, 0) : Circle × ℂ) 1 - framingPower (1, 0) (-1) :=
    ⟨HahnSeries.single (-1) 1 * _, by
      rw [← mul_assoc, HahnSeries.single_mul_single, one_mul, add_neg_cancel]
      exact one_mul _⟩
  obtain ⟨Φ, hΦ, -⟩ := exists_skeinMap o _ hδ
  obtain ⟨D, hD⟩ := FramedSkein.exists_degree_decomposition (o := o) (p := Prod.fst)
    (a := framingPower (1, 0) 1) (z := HahnSeries.single 1 1) (δ := δ) continuous_fst
  refine iSupIndep_def.2 fun k => AddSubgroup.disjoint_def.2 fun {x} hx hx' => ?_
  obtain ⟨π, hπ, -⟩ := exists_windingProjection hδ hΦ hD k
  have h0 : (⨆ (j) (_ : j ≠ k), CompletedSkein.windingPart o j) ≤ π.toAddMonoidHom.ker :=
    iSup₂_le fun j hj => by
      rintro _ ⟨f, rfl, hf⟩
      exact (hπ f).trans ((congrArg _ (filterLinks_eq_zero hf hj)).trans (map_zero _))
  obtain ⟨f, rfl, hf⟩ := hx
  have h1 := hπ f
  rw [filterLinks_eq_self hf] at h1
  exact h1.symm.trans (h0 hx')

end SolidTorus

end SkeinsOnBranes
