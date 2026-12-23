import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.PairDegreeZero
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.PairProfile
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.IntegrateSectionChart
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.SchubertCells.IwahoriPaving

/-!
# Sections of the convolution map over the Iwahori cells

Let `f` be the second projection of pairs of windows and `C` the Iwahori cell of `t^l`. For any
cocharacter `a` with `t^a` of the first level, `u t^l ↦ (u t^a, u t^l)` gives a section of `f`
over every smooth piece of `C` that is closed in some open: a closed immersion into the pairs
`(g, g h)` over the closures of the orbits of `a` and `l - a`.

## Main results

* `SatakeTheory.exists_section_iwahoriCell`: the sections.
* `SatakeTheory.exists_section_iwahoriStratum`: the same for a stratum of the paving.
* `SatakeTheory.mem_iff_notMem_range_section`: the complement of a section.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace HopfAlgebra

open ClassicalLanglands ClassicalLanglands.ProperComparison

open LanglandsStatement LanglandsStatement.MatrixRealisation LanglandsSatake
  SatakePackage.LanglandsSatake

universe u

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

attribute [local instance] zariskiTopologyPoints

/-- The complement of the closure of a closed immersion into an open meets the open in the
complement of the image. -/
theorem mem_iff_notMem_range_section {k : Type u} [Field k] {X : SmoothVariety k}
    {W : X.obj.left.Opens} {C : SmoothVariety k} (s : C ⟶ restrictOpen X W)
    [IsClosedImmersion (toSchemeHom s)] (p : (restrictOpen X W).obj.left) :
    p ∈ toSchemeHom (openInclusion X W) ⁻¹ᵁ
        ⟨(closure (Set.range (toSchemeHom (s ≫ openInclusion X W))))ᶜ,
          isClosed_closure.isOpen_compl⟩ ↔
      p ∉ Set.range (toSchemeHom s) := by
  refine not_congr ⟨fun h => ?_, fun h => subset_closure ?_⟩
  · have hcl : IsClosed (Set.range (toSchemeHom s)) :=
      (toSchemeHom s).isClosedEmbedding.isClosed_range
    rw [← hcl.closure_eq]
    have e : Set.range (toSchemeHom (s ≫ openInclusion X W)) =
        W.ι '' Set.range (toSchemeHom s) := Set.range_comp (W.ι : W.toScheme → X.obj.left) _
    rw [e] at h
    exact (W.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image _).ge h
  · obtain ⟨c, rfl⟩ := h
    exact ⟨c, rfl⟩

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : BorelTorus k H X) (ρ : MatrixRealisation k H) {M N : ℕ}
  {ι : Type u} [Finite ι] {D : CellDatum k H ι X (X →+ ℤ)} {b : D.P.Base} [D.P.IsReduced]
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus) {l : X →+ ℤ}

include hev htor in
/-- A point of the Iwahori cell of `t^l` is that of `h t^l` for an arc `h` conjugated with its
inverse by `t^l` into the negative loops. -/
theorem exists_arc_of_mem_levelPoints {z : (ρ.latticeAmbient N k).left}
    (hb : ρ.IsBounded N (P.loopPoint l))
    (hz : z ∈ ρ.levelPoints N
      ((fun g => loopQuotientPoint k H (CommAlgCat.of k k) (g * P.loopPoint l)) ''
        (D.iwahori b : Set (LoopGroup k H k)))) :
    ∃ h : ArcGroup k H k,
      (P.loopPoint l)⁻¹ * ArcGroup.toLoopGroup k H k h * P.loopPoint l ∈ ρ.negativeLoops ∧
      (P.loopPoint l)⁻¹ * ArcGroup.toLoopGroup k H k h⁻¹ * P.loopPoint l ∈ ρ.negativeLoops ∧
      z = ρ.loopClosedPoint N (ArcGroup.toLoopGroup k H k h * P.loopPoint l) := by
  obtain ⟨g, ⟨-, g', hg', hclass⟩, rfl⟩ := hz
  have he := BorelTorus.loopPoint_eq_tpow hev htor l
  obtain ⟨u, hu, e, hconj⟩ := D.exists_movingSubgroup_mul (l := l) hg'
  obtain ⟨h, rfl⟩ := D.iwahori_le_range b (D.movingSubgroup_le_iwahori hu)
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [he]
    exact conj_movingSubgroup_mem_negativeLoops ρ hu
  · rw [he, map_inv]
    exact conj_movingSubgroup_mem_negativeLoops ρ (inv_mem hu)
  · obtain ⟨h', hh'⟩ := loopQuotientPoint_ground_eq_iff.1 hclass
    have eg : g' * P.loopPoint l =
        ArcGroup.toLoopGroup k H k h * P.loopPoint l * ArcGroup.toLoopGroup k H k e := by
      rw [hconj, ← he]
      group
    have hg : g = ArcGroup.toLoopGroup k H k h * P.loopPoint l *
        ArcGroup.toLoopGroup k H k (e * h') := by
      rw [map_mul, ← mul_assoc, ← eg, hh', mul_inv_cancel_left]
    have hnp : ∀ j, ρ.HasNoPolesBelow N j (ArcGroup.toLoopGroup k H k h * P.loopPoint l) :=
      fun j => (((ρ.isBounded_iff N).1 hb j).1).arc_mul h
    rw [hg, loopClosedPoint, loopClosedPoint,
      ρ.loopPoint_congr N fun j => ρ.window_mul_arc N j (hnp j) (e * h')]

include hev htor in
/-- **Sections over the Iwahori cell of `t^l`.** -/
theorem exists_section_iwahoriCell (hbl : ρ.IsBounded N (P.loopPoint l)) {a : X →+ ℤ}
    (hba : ρ.IsBounded M (P.loopPoint a)) {C : Set (ambientVariety ρ N).obj.left}
    (hC : IsLocallyClosed C)
    (hcl : C ∩ closedPoints (ρ.latticeAmbient N k).left ⊆ ρ.levelPoints N
      ((fun g => loopQuotientPoint k H (CommAlgCat.of k k) (g * P.loopPoint l)) ''
        (D.iwahori b : Set (LoopGroup k H k)))) :
    ∀ (Ω' : (ambientVariety ρ N).obj.left.Opens) (V : SmoothVariety k)
      (i : V ⟶ restrictOpen (ambientVariety ρ N) Ω'), IsClosedImmersion (toSchemeHom i) →
      Set.range (toSchemeHom (i ≫ openInclusion _ Ω')) ⊆ C →
      ∃ s : V ⟶ restrictOpen (ambientPair ρ M N) (toSchemeHom (pairSnd ρ M N) ⁻¹ᵁ Ω'),
        IsClosedImmersion (toSchemeHom s) ∧
        s ≫ restrictHom (pairSnd ρ M N) Ω' _ le_rfl = i ∧
        Set.range (toSchemeHom (s ≫ openInclusion _ _)) ⊆
          closure (pairPoints ρ P M N a (l - a)) := by
  obtain ⟨Ω, g, hgover, hg⟩ := exists_cellTranslate (l := l) hbl hba
  have := LanglandsStatement.jacobsonSpace_latticeAmbient ρ (N := N)
  have := ρ.isProper_latticeAmbient N k
  have := ρ.isProper_latticeAmbient M k
  have hCΩ : C ⊆ Ω := by
    intro c hc
    by_contra hcΩ
    obtain ⟨y, ⟨hyC, hyΩ⟩, hy⟩ := nonempty_inter_closedPoints
      (Z := C ∩ (Ω : Set (ρ.latticeAmbient N k).left)ᶜ) ⟨c, hc, hcΩ⟩
      (hC.inter Ω.2.isClosed_compl.isLocallyClosed)
    obtain ⟨h, hh, hh', rfl⟩ := exists_arc_of_mem_levelPoints P ρ hev htor hbl (hcl ⟨hyC, hy⟩)
    obtain ⟨z, hz, -⟩ := hg h hh hh'
    exact hyΩ (hz ▸ z.2)
  intro Ω' V i hi hrange
  let iB : V ⟶ ambientVariety ρ N := i ≫ openInclusion _ Ω'
  have hiΩ : Set.range (toSchemeHom iB) ⊆ Set.range Ω.ι :=
    (hrange.trans hCΩ).trans Ω.range_ι.ge
  let iS : V.obj.left ⟶ Ω.toScheme := IsOpenImmersion.lift Ω.ι (toSchemeHom iB) hiΩ
  have hiS : iS ≫ Ω.ι = toSchemeHom iB := IsOpenImmersion.lift_fac Ω.ι (toSchemeHom iB) hiΩ
  let gA : V.obj ⟶ ρ.latticeAmbient M k :=
    Over.homMk (iS ≫ g) (by
      rw [Category.assoc, hgover]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hiS).trans (Over.w iB.hom)))
  let σ : V ⟶ ambientPair ρ M N := ObjectProperty.homMk (prod.lift gA iB.hom)
  have hσ : σ ≫ pairSnd ρ M N = iB := ObjectProperty.hom_ext _ (prod.lift_snd _ _)
  let W : (ambientPair ρ M N).obj.left.Opens := toSchemeHom (pairSnd ρ M N) ⁻¹ᵁ Ω'
  have hσW : Set.range (toSchemeHom σ) ⊆ Set.range W.ι := by
    rintro _ ⟨c, rfl⟩
    rw [W.range_ι]
    change toSchemeHom (σ ≫ pairSnd ρ M N) c ∈ Ω'
    rw [hσ]
    exact (toSchemeHom i c).2
  let σW : V.obj.left ⟶ W.toScheme := IsOpenImmersion.lift W.ι (toSchemeHom σ) hσW
  have hσW' : σW ≫ W.ι = toSchemeHom σ := IsOpenImmersion.lift_fac W.ι (toSchemeHom σ) hσW
  let s : V ⟶ restrictOpen (ambientPair ρ M N) W :=
    ObjectProperty.homMk (Over.homMk σW
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hσW').trans (Over.w σ.hom))))
  have hs : s ≫ openInclusion _ W = σ :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext hσW')
  have hsi : s ≫ restrictHom (pairSnd ρ M N) Ω' W le_rfl = i := by
    refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
    refine (cancel_mono Ω'.ι).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg (toSchemeHom s ≫ ·)
      ((toSchemeHom (pairSnd ρ M N)).resLE_comp_ι le_rfl)).trans
        ((Category.assoc _ _ _).symm.trans ?_))
    exact (congrArg (· ≫ toSchemeHom (pairSnd ρ M N)) (congrArg toSchemeHom hs)).trans
      (congrArg toSchemeHom hσ)
  refine ⟨s, ?_, hsi, ?_⟩
  · let r := toSchemeHom (restrictHom (pairSnd ρ M N) Ω' W le_rfl)
    have hcomp : IsClosedImmersion (toSchemeHom s ≫ r) := by
      rw [show toSchemeHom s ≫ r = toSchemeHom i from congrArg toSchemeHom hsi]
      exact hi
    have : IsSeparated (r ≫ (restrictOpen (ambientVariety ρ N) Ω').obj.hom) := by
      rw [Over.w (restrictHom (pairSnd ρ M N) Ω' W le_rfl).hom]
      exact (restrictOpen (ambientPair ρ M N) W).property.2.1
    have : IsSeparated r := IsSeparated.of_comp r (restrictOpen (ambientVariety ρ N) Ω').obj.hom
    exact IsClosedImmersion.of_comp (toSchemeHom s) r
  · rw [hs]
    have := V.property.1
    have : JacobsonSpace V.obj.left := LocallyOfFiniteType.jacobsonSpace V.obj.hom
    rintro _ ⟨c, rfl⟩
    have hc : c ∈ closure (closedPoints V.obj.left) := closure_closedPoints.ge trivial
    refine map_mem_closure (toSchemeHom σ).continuous hc fun c hc => ?_
    obtain ⟨x, rfl⟩ := exists_pointImage_eq c hc
    have hclosed := pointImage_mem_closedPoints (x ≫ iB)
    obtain ⟨h, hh, hh', he⟩ := exists_arc_of_mem_levelPoints P ρ hev htor hbl
      (hcl ⟨hrange ⟨pointImage x, rfl⟩, hclosed⟩)
    obtain ⟨z, hz, hgz⟩ := hg h hh hh'
    have hz' : iS (pointImage x) = z := by
      refine Ω.ι.isOpenEmbedding.injective ?_
      rw [hz, ← he]
      exact congrArg (fun q : V.obj.left ⟶ _ => q (pointImage x)) hiS
    have hsum : P.loopPoint a * P.loopPoint (l - a) = P.loopPoint l := by
      rw [← P.loopPoint_add, add_sub_cancel]
    refine ⟨⟨ArcGroup.toLoopGroup k H k h * P.loopPoint a, P.loopPoint (l - a)⟩,
      ⟨?_, ?_, ⟨h, rfl⟩, ⟨1, by simp⟩⟩, ?_⟩
    · have := hba.arc_mul_mul_arc h 1
      rwa [map_one, mul_one] at this
    · have := hbl.arc_mul_mul_arc h 1
      rw [map_one, mul_one] at this
      rwa [mul_assoc, hsum]
    · refine (pointImage_eq_prodLift (ambientPair ρ M N).property (x ≫ σ) _ _ ?_ ?_).symm
      · change ((prod.lift gA iB.hom) ≫ prod.fst).left (pointImage x) = _
        rw [prod.lift_fst]
        change g (iS (pointImage x)) = _
        rw [hz', hgz]
        rfl
      · change ((prod.lift gA iB.hom) ≫ prod.snd).left (pointImage x) = _
        rw [prod.lift_snd, mul_assoc, hsum]
        exact he

variable [CharZero k]

include hev htor in
/-- **Sections over a stratum of the paving by Iwahori orbits.** -/
theorem exists_section_iwahoriStratum (hbl : ρ.IsBounded N (P.loopPoint l)) {a : X →+ ℤ}
    (hba : ρ.IsBounded M (P.loopPoint a)) {C : Set (ambientVariety ρ N).obj.left}
    (hC : IsLocallyClosed C)
    (hcl : C ∩ closedPoints (ρ.latticeAmbient N k).left = ρ.levelPoints N
      (loopQuotientPoint k H (CommAlgCat.of k k) '' (D.iwahoriDatum b).cell l)) :
    ∀ (Ω' : (ambientVariety ρ N).obj.left.Opens) (V : SmoothVariety k)
      (i : V ⟶ restrictOpen (ambientVariety ρ N) Ω'), IsClosedImmersion (toSchemeHom i) →
      Set.range (toSchemeHom (i ≫ openInclusion _ Ω')) ⊆ C →
      ∃ s : V ⟶ restrictOpen (ambientPair ρ M N) (toSchemeHom (pairSnd ρ M N) ⁻¹ᵁ Ω'),
        IsClosedImmersion (toSchemeHom s) ∧
        s ≫ restrictHom (pairSnd ρ M N) Ω' _ le_rfl = i ∧
        Set.range (toSchemeHom (s ≫ openInclusion _ _)) ⊆
          closure (pairPoints ρ P M N a (l - a)) :=
  exists_section_iwahoriCell P ρ hev htor hbl hba hC
    (by rw [hcl, image_cell_eq_image_iwahori P hev htor])

end SatakePackage.SatakeTheory
