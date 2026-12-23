import Canon.Lemmas.MainEquivalence.Regular.ChartFunctions
import Canon.Lemmas.MainEquivalence.Regular.GluedPoints
import Canon.Lemmas.MainEquivalence.Regular.PlaceExpansion
import Canon.Lemmas.MainEquivalence.Uniformisation.FrameLoops
import Canon.Lemmas.MainEquivalence.Uniformisation.IsomPoints

/-!
# Frames on discs and expansions of rational frames

On an affine chart of a curve a bundle is the torsor of an algebra. A rational frame is a point of
this torsor over the field of rational functions, and a frame on the disc at a point of the chart is
one over the power series. The first is the second, moved by a loop, if the expansions of the first
are the translates of the second. So a rational frame is regular at a point of the curve if it is a
frame on the disc.

## Main results

* `SatakeTheory.MainEquivalence.isLoop_iff_comp_eq_act`: **the loop between two frames in a chart.**
* `SatakeTheory.MainEquivalence.isRegularAt_act_iff`: **regular rational points are frames on discs.**
* `SatakeTheory.MainEquivalence.pairing_mem_ring`: functions on the isomorphisms of two bundles at
  rational frames with the same loop.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
  LaurentSeries Opposite TensorProduct
open BeilinsonDrinfeldGrassmannian ClassicalLanglands
open ClassicalLanglands.Picard (TwoChartCover)
open HopfAlgebra.AffineTorsor (comp_pairing isom pairing pairing_act)
open LanglandsStatement (hopfGroup)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t} {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
  {S : Type u} [CommRing S] [Algebra k S]
  {c : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X ⊗ (algSpec (.of k)).obj (op (.of k k))}
  {P : AffineTorsor k H S} {q : P.torsor.tot ⟶ T.tot} {s : RationalFrame X ⟨.of k k, T⟩}
  {e : P →ₐ[k] FunctionField X}

/-- A rational function has no pole at a point if its expansion is a power series. -/
theorem mem_ring_iff_expansion_mem_range (ht : IsUniformizerAt x t) {f : FunctionField X} :
    f ∈ (FunctionField.place x).ring ↔
      FunctionField.expansion ht f ∈ Set.range (ofPowerSeriesAlgHom k k) :=
  (CurveField.mem_ring_iff_of_order fun _ hf => FunctionField.order_expansion ht hf).trans
    mem_degreeGE_zero_iff

/-- A rational frame on the punctured disc, in a chart. -/
theorem comp_hom_eq (hs : s.hom = fst _ _ ≫ genericToSpec X ≫ P.specPoint e ≫ q)
    {w : puncturedDiscOver k k ⟶ genericOver X ⊗ (algSpec (.of k)).obj (op (.of k k))}
    (he : w ≫ fst _ _ ≫ genericToSpec X = algHomEquivSpec (FunctionField.expansion ht)) :
    w ≫ s.hom = P.specPoint ((FunctionField.expansion ht).comp e) ≫ q := by
  rw [hs, reassoc_of% he]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) (algHomEquivSpec_comp _ _).symm)

/-- **The loop between two frames in a chart.** -/
theorem isLoop_iff_comp_eq_act (hc : Mono c) (hq : IsBaseChange P.torsor T c q)
    (hs : s.hom = fst _ _ ≫ genericToSpec X ≫ P.specPoint e ≫ q) {r : DiscFrame ht ⟨.of k k, T⟩}
    {ρ : P →ₐ[k] PowerSeries k} (hr : P.specPoint ρ ≫ q = r.hom) {g : LoopGroup k H k} :
    IsLoop s r g ↔ (FunctionField.expansion ht).comp e =
      P.act ((ofPowerSeriesAlgHom k k).comp ρ) g := by
  have hm {Y : Over (Spec (CommRingCat.of k))} {z z' : Y ⟶ P.torsor.tot} (h : z ≫ q = z' ≫ q) :
      z = z' := hq.isPullback.hom_ext h ((cancel_mono c).1 (by
    rw [Category.assoc, Category.assoc, ← hq.isPullback.w, reassoc_of% h]))
  obtain ⟨w, hw, he⟩ := exists_toGeneric ht
  have h1 := comp_hom_eq hs he
  have h2 : lift (puncturedDiscInclusion k k ≫ r.hom) (loopSection k H (.of k k) g) ≫ T.act =
      P.specPoint (P.act ((ofPowerSeriesAlgHom k k).comp ρ) g) ≫ q := by
    rw [← P.lift_specPoint_act, ← hr]
    refine Eq.trans ?_ (hq.lift_act _ _)
    refine congrArg (fun z => lift z (loopSection k H (.of k k) g) ≫ T.act) ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) (algHomEquivSpec_comp _ _).symm)
  refine ⟨fun ⟨w', hw', h⟩ => ?_, fun h => ⟨w, hw, ?_⟩⟩
  · obtain rfl : w' = w := (cancel_mono _).1 (hw'.trans hw.symm)
    exact algHomEquivSpec.injective (hm (h1.symm.trans (h.trans h2)))
  · rw [h1, h2, h]

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The disc at a point of a chart. -/
theorem exists_comp_prodChart_eq {A : Type u} [CommRing A] [Algebra k A]
    {i : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X} [IsOpenImmersion i.left]
    (hx : ratPointImage x ∈ Set.range i.left) (ht : IsUniformizerAt x t) :
    ∃ β : k ⊗[k] A →ₐ[k] PowerSeries k,
      algHomEquivSpec β ≫ prodChart i k = discMapOver ht k := by
  have h : Set.range (discMap ht).left ⊆ Set.range i.left := by
    rintro _ ⟨q, rfl⟩
    have hq : (discMap ht).left q ∈ Set.range (X.left.fromSpecStalk (ratPointImage x)) :=
      ⟨Spec.map (CommRingCat.ofHom ht.expansion) q, rfl⟩
    rw [Scheme.range_fromSpecStalk] at hq
    exact hq.mem_open i.left.isOpenEmbedding.isOpen_range hx
  let d : discOver k k ⟶ (Spec (.of A)).asOver (Spec (.of k)) :=
    Over.homMk (IsOpenImmersion.lift i.left (discMap ht).left h) (by
      rw [← Over.w i, IsOpenImmersion.lift_fac_assoc]
      exact Over.w (discMap ht))
  have hd : d ≫ i = discMap ht := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  refine ⟨(algHomEquivSpec.symm d).comp (Algebra.TensorProduct.lid k A).toAlgHom, hom_ext_fst ?_⟩
  have e : ((algHomEquivSpec.symm d).comp (Algebra.TensorProduct.lid k A).toAlgHom).comp
      Algebra.TensorProduct.includeRight = algHomEquivSpec.symm d := AlgHom.ext fun a => by simp
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (prodChart_fst i k)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ i) (algHomEquivSpec_comp _ _)).symm.trans ?_)
  rw [e]
  exact (congrArg (· ≫ i) (algHomEquivSpec.apply_symm_apply d)).trans
    (hd.trans (discMapOver_fst ht).symm)

variable {β : S →ₐ[k] PowerSeries k} (hβ : algHomEquivSpec β ≫ c = discMapOver ht k)

include hβ

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- A frame on the disc as a point of the torsor on a chart. -/
theorem exists_specPoint_eq (hq : IsBaseChange P.torsor T c q) (r : DiscFrame ht ⟨.of k k, T⟩) :
    ∃ ρ : P →ₐ[k] PowerSeries k,
      P.specPoint ρ ≫ q = r.hom ∧ ∀ b, ρ (algebraMap S P b) = β b := by
  let z := hq.isPullback.lift r.hom (algHomEquivSpec β) (r.hom_proj.trans hβ.symm)
  have hz : P.specPoint (algHomEquivSpec.symm z) = z := algHomEquivSpec.apply_symm_apply z
  refine ⟨algHomEquivSpec.symm z, (congrArg (· ≫ q) hz).trans (hq.isPullback.lift_fst _ _ _),
    fun b => DFunLike.congr_fun (algHomEquivSpec.injective ((P.specPoint_proj _).symm.trans
      ((congrArg (· ≫ P.torsor.proj) hz).trans (hq.isPullback.lift_snd _ _ _)))) b⟩

/-- **Frames on the disc and expansions of a rational frame**: a rational frame is one on the disc
if its values have no pole. -/
theorem forall_mem_ring_iff (hc : Mono c) (hq : IsBaseChange P.torsor T c q)
    (hs : s.hom = fst _ _ ≫ genericToSpec X ≫ P.specPoint e ≫ q) :
    (∀ a, e a ∈ (FunctionField.place x).ring) ↔ ∃ r : DiscFrame ht ⟨.of k k, T⟩, IsLoop s r 1 := by
  let j := ofPowerSeriesAlgHom k k
  have hj : Function.Injective j := HahnSeries.ofPowerSeries_injective
  refine ⟨fun h => ?_, fun ⟨r, h⟩ a => ?_⟩
  · obtain ⟨ρ, hρ⟩ := AlgHom.exists_comp_eq hj ((FunctionField.expansion ht).comp e)
      fun a => (mem_ring_iff_expansion_mem_range ht).1 (h a)
    have hb : ρ.comp (IsScalarTower.toAlgHom k S P) = β := by
      obtain ⟨w, hw, he⟩ := exists_toGeneric ht
      have h1 : j.comp (ρ.comp (IsScalarTower.toAlgHom k S P)) = j.comp β := by
        refine algHomEquivSpec.injective ((cancel_mono c).1 ?_)
        rw [← AlgHom.comp_assoc, hρ, ← P.specPoint_proj, Category.assoc, ← hq.isPullback.w,
          ← Category.assoc, ← comp_hom_eq hs he]
        refine (Category.assoc _ _ _).trans ((congrArg (w ≫ ·) s.hom_proj).trans (hw.trans ?_))
        refine (congrArg (_ ≫ ·) hβ).symm.trans ?_
        exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) (algHomEquivSpec_comp _ _).symm)
      exact AlgHom.ext fun b => hj (DFunLike.congr_fun h1 b)
    have hd : (P.specPoint ρ ≫ q) ≫ T.proj = discMapOver ht k := by
      rw [Category.assoc, hq.isPullback.w, ← Category.assoc, P.specPoint_proj, hb, hβ]
    exact ⟨⟨P.specPoint ρ ≫ q, hd⟩, (isLoop_iff_comp_eq_act hc hq hs rfl).2
      (hρ.symm.trans (P.act_one _).symm)⟩
  · obtain ⟨ρ, hρ, -⟩ := exists_specPoint_eq hβ hq r
    exact (mem_ring_iff_expansion_mem_range ht).2 ⟨ρ a, (DFunLike.congr_fun
      (((isLoop_iff_comp_eq_act hc hq hs hρ).1 h).trans (P.act_one _)) a).symm⟩

/-- **Isomorphisms of bundles with the same loops**: the functions on them have no pole at the
rational frames. -/
theorem pairing_mem_ring (hc : Mono c) (hq : IsBaseChange P.torsor T c q)
    (hs : s.hom = fst _ _ ≫ genericToSpec X ≫ P.specPoint e ≫ q)
    {T' : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
    {P' : AffineTorsor k H S} {q' : P'.torsor.tot ⟶ T'.tot} {s' : RationalFrame X ⟨.of k k, T'⟩}
    {e' : P' →ₐ[k] FunctionField X} (hq' : IsBaseChange P'.torsor T' c q')
    (hs' : s'.hom = fst _ _ ≫ genericToSpec X ≫ P'.specPoint e' ≫ q')
    (he : ∀ b, e (algebraMap S P b) = e' (algebraMap S P' b)) {r : DiscFrame ht ⟨.of k k, T⟩}
    {r' : DiscFrame ht ⟨.of k k, T'⟩} {g : LoopGroup k H k} (h : IsLoop s r g) (h' : IsLoop s' r' g)
    (b : isom P P') : pairing e e' he b ∈ (FunctionField.place x).ring := by
  let j := ofPowerSeriesAlgHom k k
  obtain ⟨ρ, hρ, hb⟩ := exists_specPoint_eq hβ hq r
  obtain ⟨ρ', hρ', hb'⟩ := exists_specPoint_eq hβ hq' r'
  have h1 := (isLoop_iff_comp_eq_act hc hq hs hρ).1 h
  have h2 := (isLoop_iff_comp_eq_act hc hq' hs' hρ').1 h'
  have hj (b : S) : ρ (algebraMap S P b) = ρ' (algebraMap S P' b) := (hb b).trans (hb' b).symm
  refine (mem_ring_iff_expansion_mem_range ht).2 ⟨pairing ρ ρ' hj b, ?_⟩
  have key {x x' : P →ₐ[k] LaurentSeries k} {y y' : P' →ₐ[k] LaurentSeries k} (hx : x = x')
      (hy : y = y') (h : ∀ b, x (algebraMap S P b) = y (algebraMap S P' b))
      (h' : ∀ b, x' (algebraMap S P b) = y' (algebraMap S P' b)) :
      pairing x y h b = pairing x' y' h' b := by
    subst hx hy
    rfl
  have he' (b : S) : (FunctionField.expansion ht).comp e (algebraMap S P b) =
      (FunctionField.expansion ht).comp e' (algebraMap S P' b) :=
    congrArg (FunctionField.expansion ht) (he b)
  have h3 (b : S) : P.act (j.comp ρ) g (algebraMap S P b) =
      P'.act (j.comp ρ') g (algebraMap S P' b) :=
    (DFunLike.congr_fun h1 _).symm.trans ((he' b).trans (DFunLike.congr_fun h2 _))
  have h4 := pairing_act (p := j.comp ρ) (q := j.comp ρ') (fun b => congrArg j (hj b)) g.val h3 b
  refine (DFunLike.congr_fun (comp_pairing j hj fun b => congrArg j (hj b)) _).trans ?_
  exact h4.symm.trans ((key h1 h2 he' h3).symm.trans
    (DFunLike.congr_fun (comp_pairing (FunctionField.expansion ht) he he') _).symm)

omit hβ

section TwoCharts

variable {C : TwoChartCover X.hom} {B : Restriction C ⟨.of k k, T⟩}
  {p : B.family.RationalPoint (FunctionField.ofOverlap C)}

variable (C) in
/-- The first chart is a monomorphism. -/
theorem mono_chart₀ : Mono (C.chart₀ k) :=
  have : IsOpenImmersion (C.chart₀ k).left := (C.isOpenPair_chart k).left
  Over.mono_of_mono_left _

variable (C) in
/-- The second chart is a monomorphism. -/
theorem mono_chart₁ : Mono (C.chart₁ k) :=
  have : IsOpenImmersion (C.chart₁ k).left := (C.isOpenPair_chart k).right
  Over.mono_of_mono_left _

/-- The rational frame of a rational point on the first chart. -/
theorem ofPoint_hom₀ : (RationalFrame.ofPoint B p).hom = fst _ _ ≫ genericToSpec X ≫
    B.family.P₀.specPoint (p.eval.comp B.family.ι₀.toAlgHom) ≫ B.map₀ :=
  congrArg (fst _ _ ≫ genericToSpec X ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ B.map₀) (algHomEquivSpec_comp _ _).symm))

/-- The rational frame of a rational point on the second chart. -/
theorem ofPoint_hom₁ : (RationalFrame.ofPoint B p).hom = fst _ _ ≫ genericToSpec X ≫
    B.family.P₁.specPoint (p.eval.comp B.family.ι₁.toAlgHom) ≫ B.map₁ :=
  congrArg (fst _ _ ≫ genericToSpec X ≫ ·) ((congrArg (_ ≫ ·) B.isRealisation.comm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ B.map₁) (algHomEquivSpec_comp _ _).symm)))

/-- The disc at a point of the first chart. -/
theorem exists_comp_chart₀_eq (ht : IsUniformizerAt x t) (hx : ratPointImage x ∈ C.U₀) :
    ∃ β, algHomEquivSpec β ≫ C.chart₀ k = discMapOver ht k :=
  have : IsOpenImmersion C.ι₀.left := C.isAffineOpen₀.isOpenImmersion_fromSpec
  exists_comp_prodChart_eq (i := C.ι₀) (C.isAffineOpen₀.range_fromSpec.ge hx) ht

/-- The disc at a point of the second chart. -/
theorem exists_comp_chart₁_eq (ht : IsUniformizerAt x t) (hx : ratPointImage x ∈ C.U₁) :
    ∃ β, algHomEquivSpec β ≫ C.chart₁ k = discMapOver ht k :=
  have : IsOpenImmersion C.ι₁.left := C.isAffineOpen₁.isOpenImmersion_fromSpec
  exists_comp_prodChart_eq (i := C.ι₁) (C.isAffineOpen₁.range_fromSpec.ge hx) ht

/-- **Regular rational points are frames on discs.** -/
theorem isRegularAt_iff_exists_isLoop (ht : IsUniformizerAt x t) :
    p.IsRegularAt (FunctionField.place x) ↔
      ∃ r : DiscFrame ht ⟨.of k k, T⟩, IsLoop (.ofPoint B p) r 1 := by
  have h := coord_mem_ring_iff C x
  have h₀ (hx : ratPointImage x ∈ C.U₀) : (∀ a, p.eval (B.family.ι₀.toAlgHom a) ∈
      (FunctionField.place x).ring) ↔ ∃ r : DiscFrame ht ⟨.of k k, T⟩,
        IsLoop (.ofPoint B p) r 1 :=
    have ⟨_, hβ⟩ := exists_comp_chart₀_eq ht hx
    forall_mem_ring_iff hβ (mono_chart₀ C) B.isRealisation.isBaseChange₀ ofPoint_hom₀
  have h₁ (hx : ratPointImage x ∈ C.U₁) : (∀ a, p.eval (B.family.ι₁.toAlgHom a) ∈
      (FunctionField.place x).ring) ↔ ∃ r : DiscFrame ht ⟨.of k k, T⟩,
        IsLoop (.ofPoint B p) r 1 :=
    have ⟨_, hβ⟩ := exists_comp_chart₁_eq ht hx
    forall_mem_ring_iff hβ (mono_chart₁ C) B.isRealisation.isBaseChange₁ ofPoint_hom₁
  refine ⟨fun hp => ?_, fun hr => ⟨fun hx => (h₀ (h.1.1 hx)).2 hr, fun hx => (h₁ (h.2.1 hx)).2 hr⟩⟩
  have hx : ratPointImage x ∈ C.U₀ ⊔ C.U₁ := C.sup_eq_top.ge trivial
  exact hx.elim (fun hx => (h₀ hx).1 (hp.1 (h.1.2 hx))) fun hx => (h₁ hx).1 (hp.2 (h.2.2 hx))

/-- The translate of the rational frame of a rational point. -/
theorem ofPoint_act (a : Points k H (FunctionField X)) :
    (RationalFrame.ofPoint B p).act a = .ofPoint B (p.act a) := by
  have hq := B.family.ι₀.isBaseChange.comp B.isRealisation.isBaseChange₀
  have h := (hq.lift_act (B.family.P.specPoint p.eval) (algHomEquivSpec a.val.ofConv)).trans
    (congrArg (· ≫ _) (B.family.P.lift_specPoint_act p.eval a))
  refine (RationalFrame.mk.injEq ..).mpr
    (Eq.trans ?_ (congrArg (fst _ _ ≫ genericToSpec X ≫ ·) h))
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) (Category.assoc _ _ _)))
  exact congrArg (· ≫ T.act)
    ((congrArg (fst _ _ ≫ ·) (comp_lift _ _ _)).trans (comp_lift _ _ _)).symm

/-- **Regular translates of a rational point.** -/
theorem isRegularAt_act_iff (ht : IsUniformizerAt x t) (a : Points k H (FunctionField X)) :
    (p.act a).IsRegularAt (FunctionField.place x) ↔
      ∃ r : DiscFrame ht ⟨.of k k, T⟩,
        IsLoop (.ofPoint B p) r (pointsMap k H (FunctionField.expansion ht) a)⁻¹ := by
  rw [isRegularAt_iff_exists_isLoop ht, ← ofPoint_act]
  refine exists_congr fun r => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨g, hg, -⟩ := existsUnique_isLoop (.ofPoint B p) r
    exact eq_inv_of_mul_eq_one_left ((existsUnique_isLoop _ r).unique (hg.act a) h) ▸ hg
  · simpa using h.act a

end TwoCharts

end SatakeTheory.MainEquivalence

end
