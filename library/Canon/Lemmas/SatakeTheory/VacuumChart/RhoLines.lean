import Canon.Lemmas.ClassicalLanglands.BunUnipotent.LineSections
import Canon.Lemmas.ClassicalLanglands.CurveBridge.MapDegree
import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.Constants
import Canon.Lemmas.LanglandsStatement.Whittaker.CechDuality
import Canon.Lemmas.LanglandsStatement.Whittaker.RegularCharacterExistence
import Canon.Lemmas.LanglandsStatement.Whittaker.SectionAtlas
import Canon.Lemmas.SatakeTheory.TorusTorsors.FrameDegree
import Canon.Lemmas.SatakeTheory.TorusTorsors.PairZeros
import Canon.Lemmas.SatakeTheory.VacuumChart.Slice

/-!
# The cohomology of the lines of a `ρ`-torsor

The line of a character of the torus bundle `ρ(ω)` is a power of a square root of the canonical
bundle. So its sections and its first cohomology, read on two charts of the curve, vanish in most
degrees.

## Main definitions

* `SatakeTheory.CoarseFunctor.characterCech`: the differences of functions on the charts.
* `SatakeTheory.CoarseFunctor.chartGenus`: the genus.

## Main results

* `ClassicalLanglands.CurveBridge.mem_range_lineDifference_iff`: differences in frames.
* `SatakeTheory.CoarseFunctor.exists_lineDegree`: the degrees of the lines of a torus bundle.
* `SatakeTheory.CoarseFunctor.exists_rhoDegree`: the lines of a `ρ`-torsor.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SplitTorus AlgebraicSet HopfAlgebra
open BunUnipotent LanglandsStatement ClassicalLanglands ClassicalLanglands.CurveBridge
open ClassicalLanglands.Picard (TwoChartCover)
open AlgebraicGeometry.Scheme.Modules (sectionRes)

universe u

namespace ClassicalLanglands.CurveBridge

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {L : X.Modules}
  {U₀ U₁ : X.Opens} {e₀ : Γ(L, U₀)} {e₁ : Γ(L, U₁)} {t : Γ(X, U₀ ⊓ U₁)}

/-- The differences of functions are the coordinates of the differences of sections. -/
theorem mem_range_lineDifference_iff (he₀ : L.IsTrivializingSection e₀)
    (he₁ : L.IsTrivializingSection e₁)
    (ht : L.presheaf.map (homOfLE inf_le_right).op e₁ =
      t • L.presheaf.map (homOfLE inf_le_left).op e₀) {a : Γ(X, U₀ ⊓ U₁)} :
    (show chartAlg f (U₀ ⊓ U₁) from a) ∈ LinearMap.range (lineDifference (R₀ := chartAlg f U₀)
      (R₁ := chartAlg f U₁) (R := chartAlg f (U₀ ⊓ U₁)) (chartAlgRes f inf_le_left)
        (chartAlgRes f inf_le_right) t) ↔
      ∃ p q, sectionRes L inf_le_left p - sectionRes L inf_le_right q =
        a • sectionRes L (inf_le_left : U₀ ⊓ U₁ ≤ U₀) e₀ := by
  have key (b₀ : Γ(X, U₀)) (b₁ : Γ(X, U₁)) : sectionRes L inf_le_left (b₀ • e₀) -
      sectionRes L inf_le_right (b₁ • e₁) =
        (X.presheaf.map (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op b₀ +
          -(t * X.presheaf.map (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op b₁)) •
            sectionRes L (inf_le_left : U₀ ⊓ U₁ ≤ U₀) e₀ := by
    refine (congrArg₂ (· - ·) (L.map_smul (homOfLE inf_le_left) b₀ e₀)
      (L.map_smul (homOfLE inf_le_right) b₁ e₁)).trans ?_
    rw [ht, add_smul, neg_smul, mul_comm, mul_smul, ← sub_eq_add_neg]
  have hb {V : X.Opens} {e : Γ(L, V)} (he : L.IsTrivializingSection e) (p : Γ(L, V)) :
      ∃ b : Γ(X, V), b • e = p := by
    obtain ⟨b, hb⟩ := (he V le_rfl).2 p
    exact ⟨b, (congrArg (b • ·) (Scheme.Modules.sectionRes_self L e).symm).trans hb⟩
  constructor
  · rintro ⟨⟨b₀, b₁⟩, h⟩
    exact ⟨_, _, (key b₀ b₁).trans (congrArg (· • _) h)⟩
  · rintro ⟨p, q, h⟩
    obtain ⟨b₀, rfl⟩ := hb he₀ p
    obtain ⟨b₁, rfl⟩ := hb he₁ q
    exact ⟨(b₀, b₁), (he₀ _ inf_le_left).1 ((key b₀ b₁).symm.trans h)⟩

end ClassicalLanglands.CurveBridge

namespace SatakeTheory.CoarseFunctor

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- Sums over the positive coroots are additive. -/
theorem exists_sumPositiveCoroots (P : BorelTorus k H Λ) :
    ∃ N : Λ →+ ℤ, ∀ χ, N χ = ∑ᶠ l ∈ P.positiveCoroots, l χ := by
  have hfin : P.positiveCoroots.Finite := (P.finite_positiveRoots.biUnion fun α _ ↦
    Set.Subsingleton.finite (s := {l | P.IsCoroot α l}) fun l hl m hm ↦ hl.unique _ hm).subset
      fun l ⟨α, hα, hl⟩ ↦ Set.mem_biUnion hα hl
  exact ⟨∑ᶠ l ∈ P.positiveCoroots, l, fun χ ↦ (AddMonoidHom.eval χ).map_finsum_mem _ hfin⟩

section Curve

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {D : TwoChartCover X.hom} {L : X.left.Modules} {e₀ : Γ(L, D.U₀)} {e₁ : Γ(L, D.U₁)}
  (he₀ : L.IsTrivializingSection e₀) (he₁ : L.IsTrivializingSection e₁)
  {t : Γ(X.left, D.U₀ ⊓ D.U₁)} (ht : L.presheaf.map (homOfLE inf_le_right).op e₁ =
    t • L.presheaf.map (homOfLE inf_le_left).op e₀)

include he₀ he₁ ht in
/-- **Lines without maps to the canonical bundle** have surjective difference maps. -/
theorem range_lineDifference_eq_top (hL : HasLineFrames L)
    (h : ∀ f : L ⟶ Scheme.canonicalBundle X.hom, f = 0) :
    LinearMap.range (lineDifference (R₀ := chartAlg X.hom D.U₀)
      (R₁ := chartAlg X.hom D.U₁) (R := chartAlg X.hom (D.U₀ ⊓ D.U₁))
        (chartAlgRes X.hom inf_le_left) (chartAlgRes X.hom inf_le_right) t) = ⊤ := by
  by_contra hne
  obtain ⟨l, hl, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  let E : Γ(X.left, D.U₀ ⊓ D.U₁) ≃ₗ[Γ(X.left, D.U₀ ⊓ D.U₁)] Γ(L, D.U₀ ⊓ D.U₁) :=
    .ofBijective (LinearMap.toSpanSingleton Γ(X.left, D.U₀ ⊓ D.U₁) Γ(L, D.U₀ ⊓ D.U₁)
      (sectionRes L inf_le_left e₀)) (he₀ _ inf_le_left)
  have hE (p q x) (h : sectionRes L inf_le_left p - sectionRes L inf_le_right q = x) :
      l (E.symm x) = 0 :=
    hle ((mem_range_lineDifference_iff X.hom he₀ he₁ ht).2
      ⟨p, q, h.trans (E.apply_symm_apply x).symm⟩)
  obtain ⟨τ, hτ⟩ := exists_isCechTrace (C := X) D.isAffineOpen₀ D.isAffineOpen₁ D.sup_eq_top
  obtain ⟨f, hf⟩ := hτ.exists_hom hL.isLocallyFreeOfRank (l := fun x ↦ l (E.symm x))
    (fun x y ↦ (congrArg l (map_add E.symm x y)).trans (map_add l _ _))
    (fun a x ↦ (congrArg l ((E.symm.map_smul _ x).trans (Algebra.smul_def
      (A := chartAlg X.hom (D.U₀ ⊓ D.U₁)) a _).symm)).trans (l.map_smul a _))
    (fun p ↦ hE p 0 _ (by rw [map_zero, sub_zero]))
    fun q ↦ hE 0 (-q) _ (by rw [map_neg, map_zero, zero_sub, neg_neg])
  refine hl (LinearMap.ext fun a ↦ (congrArg l (E.symm_apply_apply a)).symm.trans
    ((hf _).symm.trans ((hτ.eq_zero_iff _).2 ⟨0, 0, ?_⟩)))
  rw [h f, map_zero, map_zero, sub_zero]
  rfl

include he₀ he₁ ht in
/-- **The canonical bundle** has one class of functions up to differences. -/
theorem finrank_quotient_lineDifference_eq_one [L.IsQuasicoherent]
    (hL : Nonempty (L ≅ Scheme.canonicalBundle X.hom)) :
    Module.finrank k (chartAlg X.hom (D.U₀ ⊓ D.U₁) ⧸
      LinearMap.range (lineDifference (R₀ := chartAlg X.hom D.U₀)
        (R₁ := chartAlg X.hom D.U₁) (R := chartAlg X.hom (D.U₀ ⊓ D.U₁))
          (chartAlgRes X.hom inf_le_left) (chartAlgRes X.hom inf_le_right) t)) = 1 := by
  obtain ⟨l, hadd, hsmul, hsurj, hl⟩ :=
    exists_cechFunctional L hL D.isAffineOpen₀ D.isAffineOpen₁ D.sup_eq_top
  let e : Γ(L, D.U₀ ⊓ D.U₁) := sectionRes L inf_le_left e₀
  let φ : chartAlg X.hom (D.U₀ ⊓ D.U₁) →ₗ[k] k :=
    { toFun a := l ((show Γ(X.left, D.U₀ ⊓ D.U₁) from a) • e)
      map_add' a b := (congrArg l (add_smul (R := Γ(X.left, D.U₀ ⊓ D.U₁)) a b e)).trans (hadd _ _)
      map_smul' c a := (congrArg l ((congrArg (fun b : Γ(X.left, D.U₀ ⊓ D.U₁) ↦ b • e)
        (Algebra.smul_def c a)).trans (mul_smul (α := Γ(X.left, D.U₀ ⊓ D.U₁)) _ _ _))).trans
          (hsmul c _) }
  have hφ : Function.Surjective φ := fun c ↦ by
    obtain ⟨x, rfl⟩ := hsurj c
    obtain ⟨a, rfl⟩ := (he₀ _ inf_le_left).2 x
    exact ⟨a, rfl⟩
  refine ((Submodule.quotEquivOfEq _ _ (Submodule.ext fun a ↦ ?_)).trans
    (φ.quotKerEquivOfSurjective hφ)).finrank_eq.trans (Module.finrank_self k)
  exact (mem_range_lineDifference_iff X.hom he₀ he₁ ht).trans (hl _).symm

end Curve

section Torsor

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] [IsIntegral X.left]
  [IsLocallyNoetherian X.left] {F : SchemeTorsor (SplitTorus.scheme k Λ) X}
  (D : TwoChartCover X.hom)
  (c : TwoCharts Λ X F (chartAlg X.hom D.U₀) (chartAlg X.hom D.U₁) (chartAlg X.hom (D.U₀ ⊓ D.U₁))
    (chartAlgRes X.hom inf_le_left) (chartAlgRes X.hom inf_le_right))
  (hc₀ : c.chart₀ = chartι D.isAffineOpen₀) (hc₁ : c.chart₁ = chartι D.isAffineOpen₁)

omit [CharZero k] [Module.Finite ℤ Λ] in
include hc₀ hc₁ in
/-- **The degrees of the lines of a torus bundle** are additive in the character. -/
theorem exists_lineDegree : letI := functionFieldAlgebra X.hom
    ∃ d : Λ →+ ℤ, ∀ χ : Λ,
      let L := F.associatedBundle (FDComod.character k χ)
      let δ := lineDifference (chartAlgRes X.hom (inf_le_left : D.U₀ ⊓ D.U₁ ≤ D.U₀))
        (chartAlgRes X.hom (inf_le_right : D.U₀ ⊓ D.U₁ ≤ D.U₁)) (c.point (Multiplicative.ofAdd χ))
      (∀ (U : X.left.Opens) (s : Γ(L, U)), s ≠ 0 → L.sectionDegree X.hom s = d χ) ∧
        (d χ < 0 → ∀ s : Γ(L, ⊤), s = 0) ∧
        (Module.finrank k (LinearMap.ker δ) : ℤ) -
            Module.finrank k (chartAlg X.hom (D.U₀ ⊓ D.U₁) ⧸ LinearMap.range δ) =
          d χ + 1 - CurveField.genus k X.left.functionField := by
  let _ := functionFieldAlgebra X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : AlgebraicGeometry.IsNoetherian X.left := ⟨⟩
  have := D.nonempty_inf
  have : Nonempty D.U₀ := D.nonempty_inf.map fun x ↦ ⟨x.1, x.2.1⟩
  let _ := HasDerivedCategory.standard X.left.Modules
  let _ := HasDerivedCategory.standard (ModuleCat.{u} (CommRingCat.of k))
  have h₀₁ : IsAffineOpen (D.U₀ ⊓ D.U₁) := D.basicOpen_t ▸ D.isAffineOpen₀.basicOpen D.t
  obtain ⟨δ, hδ⟩ := BunUnipotent.TwoCharts.exists_characterDegree D.isAffineOpen₀ D.isAffineOpen₁
    h₀₁ D.sup_eq_top c hc₀ hc₁
  have hσ : (openToChart D.isAffineOpen₀ ≫ c.sect₀) ≫ F.proj = openι D.U₀ :=
    (Category.assoc _ _ _).trans ((congrArg (openToChart D.isAffineOpen₀ ≫ ·)
      (c.sect₀_proj.trans hc₀)).trans (openToChart_chartι D.isAffineOpen₀))
  obtain ⟨E, hE, -⟩ := exists_divisor_sectionFrame F hσ
  have hd (χ) : (E.sum fun _ l ↦ l) χ = E.sum fun _ l ↦ l χ :=
    map_sum (AddMonoidHom.eval χ) _ _
  have hδd (χ) : δ χ = (E.sum fun _ l ↦ l) χ := by
    rw [hd, ← sectionDegree_sectionFrame fun p ↦ hE p χ]
    exact ((hδ χ).2.1 _ _ (isTrivializingSection_ne_zero
      (isTrivializingSection_sectionFrame F hσ χ))).symm
  refine ⟨E.sum fun _ l ↦ l, fun χ ↦ ⟨fun U s hs ↦ ((hδ χ).2.1 U s hs).trans (hδd χ),
    fun h ↦ eq_zero_of_sum_neg (fun p ↦ hE p χ) (hd χ ▸ h), ?_⟩⟩
  have h := (hδ χ).2.2.2.2
  rw [← hδd, ← finrank_cohomology_unit_one X.hom]
  exact (neg_sub _ _).symm.trans ((congrArg Neg.neg h).trans (by ring))

end Torsor

variable (hG : IsReductive k H) {P : Pinning k H Λ} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {θ : X.left.Modules}
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
  {F : SchemeTorsor P.toBorelTorus.torusGroup X} (hF : IsRhoTorsor P.toBorelTorus θ F)
  (D : TwoChartCover X.hom)
  (c : TwoCharts Λ X F (chartAlg X.hom D.U₀) (chartAlg X.hom D.U₁) (chartAlg X.hom (D.U₀ ⊓ D.U₁))
    (chartAlgRes X.hom inf_le_left) (chartAlgRes X.hom inf_le_right))
  (hc₀ : c.chart₀ = chartι D.isAffineOpen₀) (hc₁ : c.chart₁ = chartι D.isAffineOpen₁)

/-- The differences of functions on the two charts in the line of a character. -/
abbrev characterCech (χ : Λ) := lineDifference (CommAlgCat.ofHom D.toTwoChartCurve.i₀)
  (CommAlgCat.ofHom D.toTwoChartCurve.i₁) (overlapPoint D c (Multiplicative.ofAdd χ))

/-- The genus of the curve, from the functions on the two charts. -/
abbrev chartGenus : ℕ := Module.finrank k (D.toTwoChartCurve.A ⧸
  LinearMap.range (lineDifference (CommAlgCat.ofHom D.toTwoChartCurve.i₀)
    (CommAlgCat.ofHom D.toTwoChartCurve.i₁) 1))

omit [CharZero k] in
/-- The functions on both charts are the constants. -/
theorem finrank_ker_lineDifference_one (C : Picard.TwoChartCurve k) :
    Module.finrank k (LinearMap.ker
      (lineDifference (CommAlgCat.ofHom C.i₀) (CommAlgCat.ofHom C.i₁) 1)) = 1 := by
  have h (a : C.A₀ × C.A₁) : lineDifference (CommAlgCat.ofHom C.i₀) (CommAlgCat.ofHom C.i₁) 1 a =
      C.i₀ a.1 - C.i₁ a.2 := by
    simp [lineDifference, sub_eq_add_neg]
  refine finrank_eq_one ⟨(1, 1), ?_⟩ (fun h0 ↦ ?_) fun ⟨⟨a₀, a₁⟩, ha⟩ ↦ ?_
  · exact LinearMap.mem_ker.2 ((h _).trans (by rw [map_one, map_one, sub_self]))
  · exact one_ne_zero (congrArg (fun a : LinearMap.ker (lineDifference (CommAlgCat.ofHom C.i₀)
      (CommAlgCat.ofHom C.i₁) 1) ↦ (show C.A₀ × C.A₁ from a.1).1) h0)
  · have h1 := sub_eq_zero.1 ((h _).symm.trans (LinearMap.mem_ker.1 ha))
    obtain ⟨r, hr⟩ := C.mem_range_algebraMap_of_mem_range ⟨a₀, rfl⟩ ⟨a₁, h1.symm⟩
    refine ⟨r, Subtype.ext (Prod.ext (C.injective₀ ?_) (C.injective₁ ?_))⟩
    · exact ((map_smul C.i₀ r 1).trans (by rw [map_one, ← Algebra.algebraMap_eq_smul_one])).trans hr
    · exact ((map_smul C.i₁ r 1).trans (by rw [map_one, ← Algebra.algebraMap_eq_smul_one])).trans
        (hr.trans h1)

include hG hθω hF hc₀ hc₁

/-- **The cohomology of the lines of a `ρ`-torsor.** -/
theorem exists_rhoDegree (hg : 2 ≤ chartGenus D) : ∃ deg : Λ →+ ℤ,
    (∀ α ∈ P.simpleRoots, deg α = 2) ∧
    (∀ χ, deg χ < 0 → LinearMap.ker (characterCech D c χ) = ⊥) ∧
    (∀ χ, 2 < deg χ → LinearMap.range (characterCech D c χ) = ⊤) ∧
    (∀ α ∈ P.simpleRoots, Module.finrank k
      (D.toTwoChartCurve.A ⧸ LinearMap.range (characterCech D c α)) = 1) ∧
    ∀ χ, (Module.finrank k (LinearMap.ker (characterCech D c χ)) : ℤ) - Module.finrank k
      (D.toTwoChartCurve.A ⧸ LinearMap.range (characterCech D c χ)) =
        (deg χ - 1) * (chartGenus D - 1) := by
  have : IsIntegral X.left := CurveBridge.isIntegral X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := D.nonempty_inf
  have : Nonempty D.U₀ := D.nonempty_inf.map fun x ↦ ⟨x.1, x.2.1⟩
  have h₀₁ : IsAffineOpen (D.U₀ ⊓ D.U₁) := D.basicOpen_t ▸ D.isAffineOpen₀.basicOpen D.t
  let _ := functionFieldAlgebra X.hom
  let L (χ : Λ) := F.associatedBundle (FDComod.character k χ)
  have hL (χ) : HasLineFrames (L χ) := hasLineFrames_associatedBundle F χ
  have hω := hasLineFrames_canonicalBundle X.hom
  obtain ⟨N, hN⟩ := exists_sumPositiveCoroots P.toBorelTorus
  obtain ⟨d, hd⟩ := exists_lineDegree D c hc₀ hc₁
  choose e₀ e₁ he₀ he₁ ht using fun χ ↦ BunUnipotent.TwoCharts.exists_characterFrames
    D.isAffineOpen₀ D.isAffineOpen₁ h₀₁ c hc₀ hc₁ χ
  have hne (χ) : e₀ χ ≠ 0 := isTrivializingSection_ne_zero (he₀ χ)
  -- The genus
  have hgenus : chartGenus D = CurveField.genus k X.left.functionField := by
    have h := (hd 0).2.2
    rw [ofAdd_zero, map_one, map_zero] at h
    have h1 : (Module.finrank k (LinearMap.ker (lineDifference
        (CommAlgCat.ofHom D.toTwoChartCurve.i₀) (CommAlgCat.ofHom D.toTwoChartCurve.i₁) 1)) : ℤ) -
          chartGenus D = 0 + 1 - CurveField.genus k X.left.functionField := h
    rw [finrank_ker_lineDifference_one] at h1
    omega
  have hα {α} (hα : α ∈ P.simpleRoots) : Nonempty (L α ≅ Scheme.canonicalBundle X.hom) :=
    ⟨(hF α).some ≪≫ eqToIso (congrArg _ (finsum_positiveCoroots_eq_two P hG hα)) ≪≫
      (nonempty_integralPower_two_iso θ).some ≪≫ hθω.some⟩
  have hiso {χ} (h : N χ = 0) : d χ = 0 := by
    have e : L χ ≅ L 0 := (hF χ).some ≪≫ eqToIso (congrArg (integralPower θ)
      ((hN χ).symm.trans (h.trans ((map_zero N).symm.trans (hN 0))))) ≪≫ (hF 0).some.symm
    rw [← (hd χ).1 _ _ (hne χ), sectionDegree_eq_of_iso X.hom (hL χ) (hL 0) (hne χ) e (hne 0),
      (hd 0).1 _ _ (hne 0), map_zero]
  have hdN (χ) : d χ = N χ * (chartGenus D - 1) := by
    by_cases h : ∃ α, α ∈ P.simpleRoots
    · obtain ⟨α, h⟩ := h
      have h2 : N α = 2 := (hN α).trans (finsum_positiveCoroots_eq_two P hG h)
      have h3 := hiso (χ := (2 : ℤ) • χ - N χ • α) (by
        rw [map_sub, map_zsmul, map_zsmul, h2]
        simp [mul_comm])
      have h4 : d α = 2 * chartGenus D - 2 := by
        obtain ⟨e⟩ := hα h
        have hu : e.hom.app _ (e₀ α) ≠ 0 := fun h0 ↦ hne α
          ((congrArg (fun φ : L α ⟶ L α ↦ φ.app _ (e₀ α)) e.hom_inv_id).symm.trans
            ((congrArg (e.inv.app _) h0).trans (map_zero _)))
        rw [← (hd α).1 _ _ (hne α), sectionDegree_eq_of_iso X.hom (hL α) hω (hne α) e hu,
          sectionDegree_canonicalBundle X.hom hu, hgenus]
      rw [map_sub, map_zsmul, map_zsmul, h4, smul_eq_mul, smul_eq_mul] at h3
      linarith
    · have h0 : P.toBorelTorus.positiveCoroots = ∅ :=
        Set.eq_empty_of_forall_notMem fun l ⟨β, hβ, hl⟩ ↦ by
          have h1 := P.toBorelTorus.positiveRoots_subset_closure hG hβ
          rw [Set.eq_empty_of_forall_notMem fun α hα ↦ h ⟨α, hα⟩, AddSubmonoid.closure_empty,
            SetLike.mem_coe, AddSubmonoid.mem_bot] at h1
          have h2 := hl.2.1
          rw [h1, map_zero] at h2
          omega
      have h1 : N χ = 0 := (hN χ).trans (by rw [h0, finsum_mem_empty])
      rw [hiso h1, h1, zero_mul]
  refine ⟨N, fun α hα ↦ (hN α).trans (finsum_positiveCoroots_eq_two P hG hα), fun χ hχ ↦ ?_,
    fun χ hχ ↦ ?_, fun α h ↦ ?_, fun χ ↦ ?_⟩
  · refine BunUnipotent.TwoCharts.ker_lineDifference_eq_bot D.isAffineOpen₀ D.isAffineOpen₁ h₀₁
      D.sup_eq_top c hc₀ hc₁ ((hd χ).2.1 ?_)
    rw [hdN]
    exact mul_neg_of_neg_of_pos hχ (by omega)
  · refine range_lineDifference_eq_top (he₀ χ) (he₁ χ) (ht χ) (hL χ) fun f ↦ ?_
    by_contra hf
    have h0 := app_ne_zero (hL χ) hω (hne χ) hf
    have h1 := sectionDegree_le X.hom (hL χ) hω (hne χ) hf h0
    rw [(hd χ).1 _ _ (hne χ), sectionDegree_canonicalBundle X.hom h0, hdN, ← hgenus] at h1
    nlinarith
  · have := (Scheme.Modules.isVectorBundle_of_frames (hL α).hasFrames).isQuasicoherent
    exact finrank_quotient_lineDifference_eq_one (he₀ α) (he₁ α) (ht α) (hα h)
  · refine (hd χ).2.2.trans ?_
    rw [hdN, ← hgenus]
    ring

end SatakeTheory.CoarseFunctor
