/-
Proper morphisms of schemes over a local field are proper maps of their points.
-/
import Canon.Lemmas.FurtherTheory.AnalyticPoints
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.Order.Filter.FilterProduct
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# The points of proper morphisms

Let `𝕜` be a normed field whose closed balls are compact, such as a local field, and `X` a scheme
that is proper over a scheme `S` over `𝕜`.  An ultrafilter on `X(𝕜)` gives a point of `X` over the
field of germs of elements of `𝕜` along it.  If its image in `S(𝕜)` converges, the valuative
criterion extends this point over the valuation ring of bounded germs, and the standard part of the
extension is a limit of the ultrafilter.

## Main definitions

* `StatementNotions.SchemePoints.boundedGerms`: the valuation ring of bounded germs.

## Main results

* `StatementNotions.SchemePoints.isProperMap_map`: the map of points of a proper morphism is proper.
* `StatementNotions.SchemePoints.compactSpace_analyticPoints`: the points of a proper scheme form a
  compact space.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Filter
open FurtherTheory.AnalyticPoints (map evalHom_map continuous_map)
open scoped Topology

noncomputable section

namespace StatementNotions.SchemePoints

variable (𝕜 : Type) [NormedField 𝕜] [ProperSpace 𝕜] {α : Type} (F : Ultrafilter α)

/-- The bounded germs along an ultrafilter form a valuation ring of the field of germs. -/
def boundedGerms : ValuationSubring (Germ (F : Filter α) 𝕜) where
  carrier := {g | ∃ M : ℝ, g.LiftPred fun z => ‖z‖ ≤ M}
  zero_mem' := ⟨0, Germ.liftPred_coe.2 (Eventually.of_forall fun _ => norm_zero.le)⟩
  one_mem' := ⟨1, Germ.liftPred_coe.2 (Eventually.of_forall fun _ => norm_one.le)⟩
  add_mem' := by
    intro a b ⟨M, hM⟩ ⟨N, hN⟩
    induction a using Germ.inductionOn with | _ f => ?_
    induction b using Germ.inductionOn with | _ g => ?_
    exact ⟨M + N, (hM.and hN).mono fun x hx => (norm_add_le _ _).trans (add_le_add hx.1 hx.2)⟩
  mul_mem' := by
    intro a b ⟨M, hM⟩ ⟨N, hN⟩
    induction a using Germ.inductionOn with | _ f => ?_
    induction b using Germ.inductionOn with | _ g => ?_
    exact ⟨M * N, (hM.and hN).mono fun x hx => (norm_mul_le _ _).trans
      (mul_le_mul hx.1 hx.2 (norm_nonneg _) ((norm_nonneg _).trans hx.1))⟩
  neg_mem' := by
    intro a ⟨M, hM⟩
    induction a using Germ.inductionOn with | _ f => ?_
    exact ⟨M, hM.mono fun x hx => (norm_neg _).trans_le hx⟩
  mem_or_inv_mem' := by
    intro a
    induction a using Germ.inductionOn with | _ f => ?_
    rcases F.em (fun x => ‖f x‖ ≤ 1) with h | h
    · exact Or.inl ⟨1, h⟩
    · refine Or.inr ⟨1, h.mono fun x hx => ?_⟩
      show ‖(f x)⁻¹‖ ≤ 1
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (not_le.1 hx).le

/-- A bounded germ has a limit. -/
theorem exists_tendsto_boundedGerms (g : boundedGerms 𝕜 F) : ∃ c : 𝕜, g.1.Tendsto (𝓝 c) := by
  obtain ⟨g, M, hM⟩ := g
  induction g using Germ.inductionOn with | _ f => ?_
  obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : 𝕜) M).ultrafilter_le_nhds (F.map f)
    (le_principal_iff.2 (hM.mono fun x hx => mem_closedBall_zero_iff.2 hx))
  exact ⟨c, hc⟩

omit [ProperSpace 𝕜] in
/-- The limit of a germ is unique. -/
theorem germ_tendsto_unique {g : Germ (F : Filter α) 𝕜} {a b : 𝕜} (ha : g.Tendsto (𝓝 a))
    (hb : g.Tendsto (𝓝 b)) : a = b := by
  induction g using Germ.inductionOn with | _ f => ?_
  exact tendsto_nhds_unique ha hb

/-- The standard part of a bounded germ, its limit along the ultrafilter. -/
def standardPart : boundedGerms 𝕜 F →+* 𝕜 where
  toFun g := (exists_tendsto_boundedGerms 𝕜 F g).choose
  map_one' := germ_tendsto_unique 𝕜 F (exists_tendsto_boundedGerms 𝕜 F 1).choose_spec
    (tendsto_const_nhds (x := (1 : 𝕜)))
  map_zero' := germ_tendsto_unique 𝕜 F (exists_tendsto_boundedGerms 𝕜 F 0).choose_spec
    (tendsto_const_nhds (x := (0 : 𝕜)))
  map_mul' a b := by
    refine germ_tendsto_unique 𝕜 F (exists_tendsto_boundedGerms 𝕜 F (a * b)).choose_spec ?_
    have ha := (exists_tendsto_boundedGerms 𝕜 F a).choose_spec
    have hb := (exists_tendsto_boundedGerms 𝕜 F b).choose_spec
    revert ha hb
    generalize (exists_tendsto_boundedGerms 𝕜 F a).choose = u
    generalize (exists_tendsto_boundedGerms 𝕜 F b).choose = v
    show a.1.Tendsto (𝓝 u) → b.1.Tendsto (𝓝 v) → (a.1 * b.1).Tendsto (𝓝 (u * v))
    generalize a.1 = x, b.1 = y
    induction x using Germ.inductionOn with | _ f => ?_
    induction y using Germ.inductionOn with | _ g => ?_
    exact fun ha hb => Tendsto.mul ha hb
  map_add' a b := by
    refine germ_tendsto_unique 𝕜 F (exists_tendsto_boundedGerms 𝕜 F (a + b)).choose_spec ?_
    have ha := (exists_tendsto_boundedGerms 𝕜 F a).choose_spec
    have hb := (exists_tendsto_boundedGerms 𝕜 F b).choose_spec
    revert ha hb
    generalize (exists_tendsto_boundedGerms 𝕜 F a).choose = u
    generalize (exists_tendsto_boundedGerms 𝕜 F b).choose = v
    show a.1.Tendsto (𝓝 u) → b.1.Tendsto (𝓝 v) → (a.1 + b.1).Tendsto (𝓝 (u + v))
    generalize a.1 = x, b.1 = y
    induction x using Germ.inductionOn with | _ f => ?_
    induction y using Germ.inductionOn with | _ g => ?_
    exact fun ha hb => Tendsto.add ha hb

/-- A bounded germ tends to its standard part. -/
theorem tendsto_standardPart (g : boundedGerms 𝕜 F) : g.1.Tendsto (𝓝 (standardPart 𝕜 F g)) :=
  (exists_tendsto_boundedGerms 𝕜 F g).choose_spec

/-- The constant germs. -/
def germConst : 𝕜 →+* Germ (F : Filter α) 𝕜 :=
  (Germ.coeRingHom (F : Filter α)).comp (Pi.constRingHom α 𝕜)

/-- The constants as bounded germs. -/
def boundedConst : 𝕜 →+* boundedGerms 𝕜 F :=
  (germConst 𝕜 F).codRestrict (boundedGerms 𝕜 F).toSubring fun c =>
    ⟨‖c‖, Germ.liftPred_coe.2 (Eventually.of_forall fun _ => le_rfl)⟩

/-- The standard part of a constant. -/
theorem standardPart_boundedConst (c : 𝕜) : standardPart 𝕜 F (boundedConst 𝕜 F c) = c :=
  germ_tendsto_unique 𝕜 F (tendsto_standardPart 𝕜 F _) (tendsto_const_nhds (x := c))

variable {𝕜} {X : Over (Spec (CommRingCat.of 𝕜))}

open Classical in
/-- The value of a function on `U` at the points of `U`, and zero elsewhere. -/
def valueOrZero {U : X.left.Opens} (f : Γ(X.left, U)) (p : analyticPoints X) : 𝕜 :=
  if h : p ∈ pointsIn U then evalHom p h f else 0

omit [ProperSpace 𝕜] in
/-- On the open the value is the evaluation. -/
theorem valueOrZero_of_mem {U : X.left.Opens} (f : Γ(X.left, U)) {p : analyticPoints X}
    (h : p ∈ pointsIn U) : valueOrZero f p = evalHom p h f :=
  dif_pos h

variable (G : Ultrafilter (analyticPoints X))

/-- The germ along an ultrafilter of the values of the functions on an open of the ultrafilter. -/
def germHom {U : X.left.Opens} (hU : pointsIn U ∈ G) :
    Γ(X.left, U) →+* Germ (G : Filter (analyticPoints X)) 𝕜 where
  toFun f := (↑(valueOrZero f) : Germ (G : Filter (analyticPoints X)) 𝕜)
  map_one' := Germ.coe_eq.2 (mem_of_superset hU fun p hp => by
    simp [valueOrZero_of_mem _ hp])
  map_zero' := Germ.coe_eq.2 (mem_of_superset hU fun p hp => by
    simp [valueOrZero_of_mem _ hp])
  map_mul' a b := Germ.coe_eq.2 (mem_of_superset hU fun p hp => by
    simp [valueOrZero_of_mem _ hp])
  map_add' a b := Germ.coe_eq.2 (mem_of_superset hU fun p hp => by
    simp [valueOrZero_of_mem _ hp])

omit [ProperSpace 𝕜] in
/-- The germs of the constants are constant. -/
theorem germHom_comp_constHom {U : X.left.Opens} (hU : pointsIn U ∈ G) :
    (germHom G hU).comp (constHom U) = germConst 𝕜 G :=
  RingHom.ext fun c => Germ.coe_eq.2 (mem_of_superset hU fun p hp =>
    (valueOrZero_of_mem _ hp).trans (DFunLike.congr_fun (evalHom_comp_constHom p hp) c))

omit [ProperSpace 𝕜] in
/-- The germs of a restriction. -/
theorem germHom_comp_res {U V : X.left.Opens} (hU : pointsIn U ∈ G) (hV : pointsIn V ∈ G)
    (i : V ≤ U) :
    (germHom G hV).comp (X.left.presheaf.map (homOfLE i).op).hom = germHom G hU :=
  RingHom.ext fun f => Germ.coe_eq.2 (mem_of_superset hV fun p hp => by
    show valueOrZero _ p = valueOrZero f p
    rw [valueOrZero_of_mem _ hp, valueOrZero_of_mem _ (pointsIn_mono i hp)]
    exact evalHom_res i p hp f)

omit [ProperSpace 𝕜] in
/-- The point over the field of germs does not change when the chart shrinks. -/
theorem specMap_germHom_comp_fromSpec {U V : X.left.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (hGU : pointsIn U ∈ G) (hGV : pointsIn V ∈ G) (i : V ≤ U) :
    Spec.map (CommRingCat.ofHom (germHom G hGU)) ≫ hU.fromSpec =
      Spec.map (CommRingCat.ofHom (germHom G hGV)) ≫ hV.fromSpec := by
  rw [← hU.map_fromSpec hV (homOfLE i).op, ← Category.assoc, ← Spec.map_comp,
    ← germHom_comp_res G hGU hGV i]
  rfl

/-- Let `π` be a universally closed morphism.  If the image of an ultrafilter on the points of its
source converges, then the ultrafilter converges, to a point over the limit. -/
theorem exists_le_nhds {S : Over (Spec (CommRingCat.of 𝕜))} (π : X ⟶ S) [UniversallyClosed π.left]
    {s : analyticPoints S} (hs : Tendsto (map π) G (𝓝 s)) :
    ∃ p, map π p = s ∧ (G : Filter (analyticPoints X)) ≤ 𝓝 p := by
  obtain ⟨W, hW, hsW, -⟩ := exists_isAffineOpen_mem_and_subset
    (X := S.left) (x := basePoint s) (U := ⊤) trivial
  have hs₀ : s ∈ pointsIn W := mem_pointsIn_iff.2 hsW
  obtain ⟨x₁, hx₁, hG₁⟩ := (QuasiCompact.isCompact_preimage (f := π.left) _ W.2
    hW.isCompact).ultrafilter_le_nhds (G.map basePoint) (le_principal_iff.2
      (Ultrafilter.mem_map.2 (mem_of_superset (hs ((isOpen_pointsIn W).mem_nhds hs₀))
        fun _ => mem_pointsIn_iff.1)))
  obtain ⟨U, hU, hx₁U, hUW⟩ := exists_isAffineOpen_mem_and_subset
    (X := X.left) (x := x₁) (U := π.left ⁻¹ᵁ W) hx₁
  have hGi : pointsIn U ∈ G :=
    mem_of_superset (hG₁ (U.2.mem_nhds hx₁U)) fun _ => mem_pointsIn_iff.2
  let O := boundedGerms 𝕜 G
  let K := Germ (G : Filter (analyticPoints X)) 𝕜
  -- the functions on `W` have bounded germs, as their values converge
  have hf (f : Γ(S.left, W)) :
      Tendsto (valueOrZero (π.left.appLE W U hUW f)) G (𝓝 (evalHom s hs₀ f)) := by
    refine tendsto_nhds.2 fun A hA hfA => ?_
    filter_upwards [hs ((isOpen_setOf_evalHom f hA).mem_nhds ⟨hs₀, hfA⟩), hGi] with p hp hpU
    obtain ⟨hpW, hpA⟩ := hp
    rw [evalHom_map, ← evalHom_res hUW p hpU] at hpA
    rw [Set.mem_preimage, valueOrZero_of_mem _ hpU]
    exact hpA
  let α : Γ(S.left, W) →+* O :=
    ((germHom G hGi).comp (π.left.appLE W U hUW).hom).codRestrict O.toSubring fun f =>
      ⟨‖evalHom s hs₀ f‖ + 1, Germ.liftPred_coe.2
        (((hf f).norm.eventually_lt_const (lt_add_one _)).mono fun _ => le_of_lt)⟩
  have hα (f : Γ(S.left, W)) : standardPart 𝕜 G (α f) = evalHom s hs₀ f :=
    germ_tendsto_unique 𝕜 G (tendsto_standardPart 𝕜 G (α f)) (hf f)
  let i₁ : Spec (CommRingCat.of K) ⟶ X.left :=
    Spec.map (CommRingCat.ofHom (germHom G hGi)) ≫ hU.fromSpec
  let i₂ : Spec (CommRingCat.of O) ⟶ S.left :=
    Spec.map (CommRingCat.ofHom α) ≫ hW.fromSpec
  let sq : ValuativeCommSq π.left :=
    { R := O, K := K, i₁ := i₁, i₂ := i₂
      commSq := ⟨by
        simp only [i₁, i₂, Category.assoc]
        rw [← IsAffineOpen.SpecMap_appLE_fromSpec π.left hW hU hUW, ← Spec.map_comp_assoc,
          ← Spec.map_comp_assoc]
        rfl⟩ }
  have hexist : ValuativeCriterion.Existence π.left := by
    have h : UniversallyClosed π.left := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1
  obtain ⟨⟨l, hl, hl'⟩⟩ := (hexist sq).exists_lift
  -- the extension lands in an affine open around the image of the closed point
  obtain ⟨V, hV, hx₀, -⟩ := exists_isAffineOpen_mem_and_subset
    (X := X.left) (x := l (IsLocalRing.closedPoint O)) (U := ⊤) trivial
  have hrange : Set.range l ⊆ Set.range hV.fromSpec := by
    rintro _ ⟨x, rfl⟩
    rw [hV.range_fromSpec]
    exact ((IsLocalRing.specializes_closedPoint x).map l.continuous).mem_open V.isOpen hx₀
  obtain ⟨β, hβ⟩ : ∃ β : Γ(X.left, V) ⟶ CommRingCat.of O, Spec.map β ≫ hV.fromSpec = l :=
    ⟨Spec.preimage (IsOpenImmersion.lift hV.fromSpec l hrange), by
      rw [Spec.map_preimage, IsOpenImmersion.lift_fac]⟩
  -- the generic point lies in a basic open inside both charts
  let x : Spec (CommRingCat.of K) := (default : PrimeSpectrum K)
  have hyU : i₁ x ∈ U := by
    rw [← SetLike.mem_coe, ← hU.range_fromSpec]
    exact Set.mem_range_self _
  have hyV : i₁ x ∈ V := by
    have : i₁ x = l (Spec.map (CommRingCat.ofHom (algebraMap O K)) x) := by
      rw [← Scheme.Hom.comp_apply, hl]
    rw [this, ← SetLike.mem_coe, ← hV.range_fromSpec]
    exact hrange (Set.mem_range_self _)
  obtain ⟨g, hgV, hg⟩ := hU.exists_basicOpen_le (V := V) ⟨i₁ x, hyV⟩ hyU
  have hg₀ : germHom G hGi g ≠ 0 := by
    intro h0
    have hg' : Spec.map (CommRingCat.ofHom (germHom G hGi)) x ∈
        hU.fromSpec ⁻¹ᵁ X.left.basicOpen g := hg
    rw [hU.fromSpec_preimage_basicOpen] at hg'
    exact hg' (show germHom G hGi g ∈ x.asIdeal from h0 ▸ x.asIdeal.zero_mem)
  let D := X.left.basicOpen g
  have hGD : pointsIn D ∈ G := by
    have h0 : ∀ᶠ p in (G : Filter (analyticPoints X)), valueOrZero g p ≠ 0 :=
      Ultrafilter.eventually_not.2 fun h => hg₀ (Germ.coe_eq.2 h)
    filter_upwards [h0, hGi] with p h0 hp
    exact (mem_pointsIn_basicOpen hU g p hp).2 (valueOrZero_of_mem g hp ▸ h0)
  have hGV : pointsIn V ∈ G := mem_of_superset hGD (pointsIn_mono hgV)
  have key : (algebraMap O K).comp β.hom = germHom G hGV := by
    have hD : IsAffineOpen D := hU.basicOpen g
    have h1 : Spec.map (β ≫ CommRingCat.ofHom (algebraMap O K)) ≫ hV.fromSpec =
        Spec.map (CommRingCat.ofHom (germHom G hGV)) ≫ hV.fromSpec := by
      rw [Spec.map_comp, Category.assoc, hβ,
        show Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ l = i₁ from hl,
        specMap_germHom_comp_fromSpec G hV hD hGV hGD hgV,
        ← specMap_germHom_comp_fromSpec G hU hD hGi hGD (X.left.basicOpen_le g)]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono hV.fromSpec).1 h1))
  have hconst : ((standardPart 𝕜 G).comp β.hom).comp (constHom V) = RingHom.id 𝕜 := by
    refine RingHom.ext fun c => ?_
    have : β.hom (constHom V c) = boundedConst 𝕜 G c :=
      Subtype.ext ((DFunLike.congr_fun key (constHom V c)).trans
        (DFunLike.congr_fun (germHom_comp_constHom G hGV) c))
    show standardPart 𝕜 G (β.hom (constHom V c)) = c
    rw [this, standardPart_boundedConst]
  let p₀ := pointOfHom hV ((standardPart 𝕜 G).comp β.hom) hconst
  have hp₀ : p₀ ∈ pointsIn V := pointOfHom_mem hV _ hconst
  have hlim : ∀ b, Tendsto (valueOrZero b) G (𝓝 (evalHom p₀ hp₀ b)) := by
    intro b
    rw [evalHom_pointOfHom hV _ hconst]
    have h1 := tendsto_standardPart 𝕜 G (β.hom b)
    rw [show (β.hom b).1 = germHom G hGV b from DFunLike.congr_fun key b] at h1
    exact h1
  refine ⟨p₀, ?_, tendsto_id'.1 (tendsto_nhds_generateFrom_iff.2 ?_)⟩
  · refine toHom_injective ?_
    show (Spec.map _ ≫ hV.fromSpec) ≫ π.left = _
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, Category.assoc,
      show CommRingCat.ofHom β.hom = β from rfl, reassoc_of% hβ, hl']
    simp only [sq, i₂]
    rw [← Spec.map_comp_assoc, ← eq_specMap_evalHom hW s hs₀]
    congr 2
    exact congrArg CommRingCat.ofHom (RingHom.ext hα)
  rintro _ ⟨U₁, f, A, hA, rfl⟩ ⟨h₁, hf₁⟩
  obtain ⟨h, hhU₁, hh⟩ := hV.exists_basicOpen_le (V := U₁)
    ⟨basePoint p₀, mem_pointsIn_iff.1 h₁⟩ (mem_pointsIn_iff.1 hp₀)
  have := hV.isLocalization_basicOpen h
  obtain ⟨m, r, hr⟩ := IsLocalization.Away.surj h (X.left.presheaf.map (homOfLE hhU₁).op f)
  have hval : ∀ (p : analyticPoints X) (hp : p ∈ pointsIn V) (hne : evalHom p hp h ≠ 0)
      (hp₁ : p ∈ pointsIn U₁), evalHom p hp₁ f = evalHom p hp r / evalHom p hp h ^ m := by
    intro p hp hne hp₁
    have hph := (mem_pointsIn_basicOpen hV h p hp).2 hne
    have h2 := congrArg (evalHom p hph) hr
    have hres : ∀ b, evalHom p hph (algebraMap Γ(X.left, V) Γ(X.left, X.left.basicOpen h) b) =
        evalHom p hp b := fun b => evalHom_res (X.left.basicOpen_le h) p hph b
    rw [map_mul, map_pow, hres, hres, evalHom_res] at h2
    rw [eq_div_iff (pow_ne_zero _ hne)]
    exact h2
  have hne₀ : evalHom p₀ hp₀ h ≠ 0 :=
    (mem_pointsIn_basicOpen hV h p₀ hp₀).1 (mem_pointsIn_iff.2 hh)
  have hquot : Tendsto (fun p => valueOrZero r p / valueOrZero h p ^ m) G
      (𝓝 (evalHom p₀ h₁ f)) := by
    rw [hval p₀ hp₀ hne₀ h₁]
    exact (hlim r).div ((hlim h).pow m) (pow_ne_zero _ hne₀)
  filter_upwards [hGV, (hlim h).eventually_ne hne₀,
    hquot.eventually (hA.mem_nhds hf₁)] with p hp hne hpA
  rw [valueOrZero_of_mem _ hp] at hne
  rw [valueOrZero_of_mem _ hp, valueOrZero_of_mem _ hp] at hpA
  have hp₁ : p ∈ pointsIn U₁ :=
    pointsIn_mono hhU₁ ((mem_pointsIn_basicOpen hV h p hp).2 hne)
  refine ⟨hp₁, ?_⟩
  show evalHom p hp₁ f ∈ A
  rw [hval p hp hne hp₁]
  exact hpA

/-- The map of points of a universally closed morphism, for example of a proper morphism, is
proper. -/
theorem isProperMap_map {S : Over (Spec (CommRingCat.of 𝕜))} (π : X ⟶ S)
    [UniversallyClosed π.left] : IsProperMap (map π) :=
  isProperMap_iff_ultrafilter.2 ⟨continuous_map π, fun G _ => exists_le_nhds G π⟩

/-- The points of a proper scheme form a compact space. -/
theorem compactSpace_analyticPoints [IsProper X.hom] : CompactSpace (analyticPoints X) := by
  let π : X ⟶ Over.mk (𝟙 (Spec (CommRingCat.of 𝕜))) := Over.mkIdTerminal.from X
  have hπ : π.left = X.hom := (Category.comp_id _).symm.trans (Over.w π)
  have : UniversallyClosed π.left := hπ ▸ inferInstance
  have h (p q : analyticPoints (Over.mk (𝟙 (Spec (CommRingCat.of 𝕜))))) : p = q :=
    toHom_injective (((Category.comp_id _).symm.trans (toHom_comp p)).trans
      ((Category.comp_id _).symm.trans (toHom_comp q)).symm)
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun G _ => ?_⟩
  obtain ⟨q, -⟩ := G.nonempty_of_mem univ_mem
  obtain ⟨p, -, hp⟩ := exists_le_nhds G π (s := map π q) (tendsto_const_nhds.congr fun _ => h _ _)
  exact ⟨p, trivial, hp⟩

end StatementNotions.SchemePoints
