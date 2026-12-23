/-
Boundary curves of a surface in the annuli of a sutured manifold.
-/
import Canon.Lemmas.Sutured.Proofs.TraceClass.Tube

/-!
# Boundary curves in an annulus

## Main results

* `Sutured.TraceClass.curveClass_eq_iff_degree_eq_one`: a closed curve in an annulus has the class
  of the core exactly when it turns once round the annulus.
* `Sutured.TraceClass.IsTube.isSutureLikeCircle_iff`: the condition of a decomposing surface on a
  boundary curve in an annulus says that the curve is homologous to the suture.
-/

open AlgebraicTopology Set Function Filter Topology FloerAnalysis FloerAnalysis.Isotopy
open HeegaardFloer StandardForms.Blanchfield
open scoped Manifold ContDiff Real

noncomputable section

namespace Sutured.TraceClass

section Strip

/-- A map that takes a set to another one takes regions to regions. -/
theorem mem_connectedComponentIn_of_mapsTo {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {s : Set X} {t : Set Y} (hf : ContinuousOn f s) (hst : MapsTo f s t) {x y : X}
    (hy : y ∈ connectedComponentIn s x) : f y ∈ connectedComponentIn t (f x) :=
  connectedComponentIn_mono _ hst.image_subset
    (hf.image_connectedComponentIn_subset (connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩)
      (mem_image_of_mem f hy))

variable {k : ℝ × ℝ → ℂ} (hk : IsBand (AngleTorus.proj ∘ k))
  (him : ∀ p : ℝ × ℝ, |p.2| < 1 → |(k p).im| < 1)
include hk him

/-- The complement of a circle in the annulus of height `[-1, 1]` and that of this circle and the
far circle in the torus have the same regions. -/
theorem mem_region_iff {Y : Set (Circle × ℝ)}
    (hY : ∀ p, p ∈ Y ↔ p.2 ∈ Icc (-1 : ℝ) 1 ∧ ∀ θ, p ≠ (Circle.exp (k (θ, 0)).re, (k (θ, 0)).im))
    {a b : Circle × ℝ} (ha : a ∈ Y) (hb : b ∈ Y) :
    b ∈ connectedComponentIn Y a ↔ AngleTorus.mk b.1 (Circle.exp b.2) ∈
      connectedComponentIn (cores (isBand_bandPair hk))ᶜ (AngleTorus.mk a.1 (Circle.exp a.2)) := by
  let s : Circle × ℝ → AngleTorus := fun p => AngleTorus.mk p.1 (Circle.exp p.2)
  let r : AngleTorus → Circle × ℝ := fun q => (q.1, max (-1) (min 1 (Complex.arg q.2)))
  have harg : ∀ p ∈ Y, Complex.arg (Circle.exp p.2) = p.2 := fun p hp =>
    Circle.arg_exp (by linarith [((hY p).1 hp).1.1, Real.pi_gt_three])
      (by linarith [((hY p).1 hp).1.2, Real.pi_gt_three])
  have hrs : ∀ p ∈ Y, r (s p) = p := fun p hp => Prod.ext rfl (by
    show max (-1) (min 1 (Complex.arg (Circle.exp p.2))) = p.2
    rw [harg p hp, min_eq_right ((hY p).1 hp).1.2, max_eq_right ((hY p).1 hp).1.1])
  have hs : MapsTo s Y (cores (isBand_bandPair hk))ᶜ := fun p hp h => by
    obtain ⟨i, θ, h⟩ := (mem_cores _).1 h
    have hp2 := ((hY p).1 hp).1
    fin_cases i
    · have h3 := abs_lt.1 (him (θ, 0) (by simp))
      have h4 := Torus.eq_of_exp_eq_of_abs_sub_lt (show Circle.exp (k (θ, 0)).im = Circle.exp p.2
        from congrArg Prod.snd h) (abs_lt.2 ⟨by linarith [Real.pi_gt_three, hp2.1, hp2.2],
          by linarith [Real.pi_gt_three, hp2.1, hp2.2]⟩)
      exact ((hY p).1 hp).2 θ (Prod.ext (congrArg Prod.fst h).symm h4.symm)
    · replace h : AngleTorus.proj (far (θ, 0)) = AngleTorus.mk p.1 (Circle.exp p.2) := h
      rw [proj_far] at h
      have h4 := Torus.eq_of_exp_eq_of_abs_sub_lt (show Circle.exp (π + 0) = Circle.exp p.2 from
        congrArg Prod.snd h) (abs_lt.2 ⟨by linarith [Real.pi_gt_three, hp2.1, hp2.2],
          by linarith [Real.pi_gt_three, hp2.1, hp2.2]⟩)
      linarith [Real.pi_gt_three, hp2.2]
  have hr : MapsTo r (cores (isBand_bandPair hk))ᶜ Y := fun q hq => by
    refine (hY _).2 ⟨⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, fun θ h =>
      hq ((mem_cores _).2 ⟨0, θ, ?_⟩)⟩
    have h2 : max (-1) (min 1 (Complex.arg q.2)) = (k (θ, 0)).im := congrArg Prod.snd h
    have h3 := abs_lt.1 (him (θ, 0) (by simp))
    have h4 : Complex.arg q.2 = (k (θ, 0)).im := by
      rcases le_total (Complex.arg q.2) 1 with h5 | h5
      · rw [min_eq_right h5] at h2
        rcases le_total (-1) (Complex.arg q.2) with h6 | h6
        · rwa [max_eq_right h6] at h2
        · rw [max_eq_left h6] at h2
          linarith
      · rw [min_eq_left h5, max_eq_right (by norm_num)] at h2
        linarith
    refine Prod.ext (congrArg Prod.fst h).symm ?_
    show Circle.exp (k (θ, 0)).im = q.2
    rw [← h4, Circle.exp_arg]
  have hrc : ContinuousOn r (cores (isBand_bandPair hk))ᶜ := fun q hq => by
    have hne : (q.2 : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff_arg]
      refine ⟨fun h => hq ?_, q.2.coe_ne_zero⟩
      obtain ⟨θ, hθ⟩ := Circle.exp_surjective q.1
      refine (mem_cores _).2 ⟨1, θ, (proj_far _).trans (Prod.ext hθ ?_)⟩
      show Circle.exp (π + 0) = q.2
      rw [add_zero, ← h, Circle.exp_arg]
    have h1 : ContinuousAt (fun q : AngleTorus => Complex.arg q.2) q :=
      ContinuousAt.comp (f := fun q : AngleTorus => (q.2 : ℂ)) (Complex.continuousAt_arg hne)
        (continuous_subtype_val.comp AngleTorus.continuous_snd).continuousAt
    exact (AngleTorus.continuous_fst.continuousAt.prodMk
      (continuousAt_const.max (continuousAt_const.min h1))).continuousWithinAt
  constructor
  · exact mem_connectedComponentIn_of_mapsTo (AngleTorus.continuous_mk continuous_fst
      (Circle.exp.continuous.comp continuous_snd)).continuousOn hs
  · intro h
    have h1 := mem_connectedComponentIn_of_mapsTo hrc hr h
    rwa [show AngleTorus.mk b.1 (Circle.exp b.2) = s b from rfl,
      show AngleTorus.mk a.1 (Circle.exp a.2) = s a from rfl, hrs a ha, hrs b hb] at h1

end Strip

section Class

/-- Every map to the circle turns as often along curves of one class. -/
theorem degree_comp_eq_of_curveClass_eq {X : Type} [TopologicalSpace X] {l l' : C(Circle, X)}
    (h : curveClass l = curveClass l') (u : C(X, Circle)) :
    Circle.degree (u.comp l) = Circle.degree (u.comp l') := by
  let E := Hurewicz.circleHomologyOneEquiv (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv
  have hval : ∀ l : C(Circle, X), E ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom u)).hom (curveClass l)) =
        Circle.degree (u.comp l) := fun l =>
    (congrArg E (Published2.Homology.map_curveClass u l)).trans
      (Published2.Links.AttachingCircles.circleHomologyOneEquiv_curveClass (u.comp l))
  rw [← hval, h, hval]

variable {M : Type} [TopologicalSpace M] {E : Circle × ℝ → M} (hE : IsEmbedding E)
include hE

/-- **Closed curves in an annulus.**  A closed curve in an annulus has the class of the core exactly
when it turns once round the annulus. -/
theorem curveClass_eq_iff_degree_eq_one {l σ : C(Circle, E '' {p | p.2 ∈ Icc (-1 : ℝ) 1})}
    {f : C(Circle, Circle)} {h : Circle → ℝ} (hl : ∀ z, (l z : M) = E (f z, h z))
    (hσ : ∀ z, (σ z : M) = E (z, 0)) :
    curveClass l = curveClass σ ↔ Circle.degree f = 1 := by
  have hh : ∀ z, h z ∈ Icc (-1 : ℝ) 1 := fun z => by
    obtain ⟨p, hp, hpl⟩ := (l z).2
    rwa [hE.injective (hpl.trans (hl z))] at hp
  have hc : Continuous fun z => (f z, h z) := hE.continuous_iff.2 (by
    rw [show E ∘ (fun z => (f z, h z)) = Subtype.val ∘ l from funext fun z => (hl z).symm]
    exact continuous_subtype_val.comp l.continuous)
  constructor
  · intro H
    let q : C(E '' {p | p.2 ∈ Icc (-1 : ℝ) 1}, Circle) :=
      ⟨fun a => (hE.toHomeomorph.symm ⟨a, image_subset_range _ _ a.2⟩).1,
        continuous_fst.comp (hE.toHomeomorph.symm.continuous.comp
          (continuous_subtype_val.subtype_mk _))⟩
    have hq : ∀ {l₀ : C(Circle, E '' {p | p.2 ∈ Icc (-1 : ℝ) 1})} {f₀ : C(Circle, Circle)}
        {h₀ : Circle → ℝ}, (∀ z, (l₀ z : M) = E (f₀ z, h₀ z)) → q.comp l₀ = f₀ :=
      fun {l₀ f₀ h₀} h₁ => ContinuousMap.ext fun z => congrArg Prod.fst (show hE.toHomeomorph.symm
        ⟨l₀ z, image_subset_range _ _ (l₀ z).2⟩ = (f₀ z, h₀ z) from
          hE.toHomeomorph.symm_apply_eq.2 (Subtype.ext (h₁ z)))
    have h1 := degree_comp_eq_of_curveClass_eq H q
    rw [hq hl, hq (f₀ := .id _) (h₀ := 0) hσ, Circle.degree_id] at h1
    exact h1
  · intro H
    have hmem : ∀ (z : Circle) (s : unitInterval), E (f z, (s : ℝ) * h z) ∈
        E '' {p | p.2 ∈ Icc (-1 : ℝ) 1} := fun z s => by
      refine mem_image_of_mem E (abs_le.1 ?_)
      show |(s : ℝ) * h z| ≤ 1
      rw [abs_mul, abs_of_nonneg s.2.1]
      exact mul_le_one₀ s.2.2 (abs_nonneg _) (abs_le.2 (hh z))
    have h1 : (σ.comp f).Homotopic l := ⟨{
      toFun := fun p => ⟨E (f p.2, (p.1 : ℝ) * h p.2), hmem p.2 p.1⟩
      continuous_toFun := (hE.continuous.comp ((continuous_fst.comp (hc.comp continuous_snd)).prodMk
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_snd.comp (hc.comp continuous_snd))))).subtype_mk _
      map_zero_left := fun z => Subtype.ext (by
        rw [ContinuousMap.comp_apply, hσ]
        simp)
      map_one_left := fun z => Subtype.ext (by
        rw [hl]
        simp) }⟩
    exact Published2.Homology.curveClass_eq_of_homotopic (h1.symm.trans
      (.comp (.refl σ) (Circle.homotopic_of_degree_eq (H.trans Circle.degree_id.symm))))

end Class

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {c : S × ℝ → M}
  {i : Fin γ.numAnnuli}

/-- A connected set in the annuli that meets one of them lies in it. -/
theorem subset_annulus {s : Set M} (hs : IsPreconnected s) (hsa : s ⊆ γ.annuli)
    (h : (s ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}).Nonempty) :
    s ⊆ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} := by
  have hcl : ∀ j, IsClosed (γ.collar j '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) := fun j => by
    have e : {p : Circle × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1 : ℝ) 1 := by
      ext
      simp
    rw [e]
    exact ((isCompact_univ.prod isCompact_Icc).image (γ.collar j).contMDiff.continuous).isClosed
  have hd : Disjoint (γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1})
      (⋃ j : {j // j ≠ i}, γ.collar j '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) :=
    disjoint_iUnion_right.2 fun j => (γ.collar_disjoint j.2.symm).mono (image_subset_range _ _)
      (image_subset_range _ _)
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hs _ _ (hcl i)
    (isClosed_iUnion_of_finite fun j : {j // j ≠ i} => hcl j) (fun x hx => ?_)
    (by rw [hd.inter_eq, inter_empty])).resolve_right fun h' => ?_
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (hsa hx)
    by_cases hji : j = i
    · exact .inl (hji ▸ hj)
    · exact .inr (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩)
  · obtain ⟨x, hx, hxi⟩ := h
    exact hd.ne_of_mem hxi (h' hx) rfl

namespace IsTube

variable (hc : IsTube γ c)
include hc

/-- The fibres over the curves in an annulus stay in it. -/
theorem mem_annulus {x : S} (hx : x ∈ (𝓡∂ 2).boundary S)
    (h : c (x, 0) ∈ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    c (x, t) ∈ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} := by
  refine subset_annulus (s := (fun t => c (x, t)) '' Icc (-1 : ℝ) 1) (isPreconnected_Icc.image _
    (hc.contMDiff.continuous.comp (by fun_prop)).continuousOn) ?_ ⟨_, ⟨0, by simp, rfl⟩, h⟩
      (mem_image_of_mem _ ht)
  rintro _ ⟨t, ht, rfl⟩
  exact (hc.mem_iff x hx t ht).2.2.2 (mem_iUnion_of_mem i h)

/-- **The band over a boundary loop in an annulus**, in the coordinates of the annulus. -/
theorem exists_band_annulus {b : Circle → S} (hb : IsBoundaryLoop o c b)
    (hbi : ∀ z, c (b z, 0) ∈ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) :
    ∃ k : ℝ × ℝ → ℂ, Continuous k ∧ IsBand (AngleTorus.proj ∘ k) ∧
      IsPositiveAt (AngleTorus.proj ∘ k) 0 ∧ (∀ u : ℝ × ℝ, |u.2| < 1 → |(k u).im| < 1) ∧
        ∀ u, γ.collar i (Circle.exp (k u).re, (k u).im) = c (b (Circle.exp u.1), Real.sin u.2) := by
  have he := γ.collar_isEmbedding i
  have hmem : ∀ u : ℝ × ℝ, ∃ p : Circle × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 ∧
      γ.collar i p = c (b (Circle.exp u.1), Real.sin u.2) := fun u =>
    hc.mem_annulus (hb.mem_boundary _) (hbi _) (Real.sin_mem_Icc _)
  choose K hK1 hK using hmem
  have hKc : Continuous K := he.continuous_iff.2 (by
    rw [show γ.collar i ∘ K = fun u : ℝ × ℝ => c (b (Circle.exp u.1), Real.sin u.2) from funext hK]
    exact hc.contMDiff.continuous.comp (((hb.contMDiff.continuous.comp
      (Circle.exp.continuous.comp continuous_fst))).prodMk (by fun_prop)))
  obtain ⟨F, hF, hFe⟩ := exists_angle (continuous_fst.comp hKc)
  let k : ℝ × ℝ → ℂ := fun u => (F u : ℂ) + ((K u).2 : ℂ) * Complex.I
  have hre : ∀ u, (k u).re = F u := fun u => by simp [k]
  have hkim : ∀ u, (k u).im = (K u).2 := fun u => by simp [k]
  have hpk : ∀ u, (Circle.exp (k u).re, (k u).im) = K u := fun u =>
    Prod.ext (by rw [hre]; exact hFe u) (hkim u)
  have hk : ∀ u, γ.collar i (Circle.exp (k u).re, (k u).im) =
    c (b (Circle.exp u.1), Real.sin u.2) := fun u => by rw [hpk, hK]
  have hpr : ∀ u v, AngleTorus.proj (k u) = AngleTorus.proj (k v) ↔
      γ.collar i (Circle.exp (k u).re, (k u).im) = γ.collar i (Circle.exp (k v).re, (k v).im) := by
    refine fun u v => ⟨fun h => ?_, fun h => ?_⟩
    · have h6 := Torus.eq_of_exp_eq_of_abs_sub_lt (show Circle.exp (k u).im = Circle.exp (k v).im
        from congrArg Prod.snd h) (by
          rw [hkim, hkim, abs_lt]
          constructor <;> linarith [(hK1 u).1, (hK1 u).2, (hK1 v).1, (hK1 v).2, Real.pi_gt_three])
      have h7 : Circle.exp (k u).re = Circle.exp (k v).re := congrArg Prod.fst h
      rw [h6, h7]
    · have h6 := he.injective h
      have h7 : Circle.exp (k u).re = Circle.exp (k v).re := congrArg Prod.fst h6
      exact Prod.ext h7 (congrArg (fun p : Circle × ℝ => Circle.exp p.2) h6)
  obtain ⟨h1, h2, h3, h4⟩ := isBand_of_lift (k := k) hc.contMDiff
    hc.isOpenEmbedding.injective (fun p => (hc.bijective p).1) (fun x hx t => hc.mem_boundary hx t)
    hb (isPositivePlane_collar γ i) (by fun_prop) hk hpr
  refine ⟨k, h1.continuous, h2, h3, fun u hu => ?_, hk⟩
  have hle : ∀ v, |(k v).im| ≤ 1 := fun v => hkim v ▸ abs_le.2 (hK1 v)
  refine lt_of_le_of_ne (hle u) fun h => ?_
  have hext : IsLocalExtr (fun v => (k v).im) u := by
    rcases eq_or_eq_neg_of_abs_eq h with h | h
    · exact .inr (Eventually.of_forall fun v => (abs_le.1 (hle v)).2.trans_eq h.symm)
    · exact .inl (Eventually.of_forall fun v => h.trans_le (abs_le.1 (hle v)).1)
  have hd := Complex.imCLM.hasFDerivAt.comp u (h1.differentiable (by simp) u).hasFDerivAt
  obtain ⟨w, hw⟩ := (h4 u hu).2 Complex.I
  have h5 := congrArg (fun D : ℝ × ℝ →L[ℝ] ℝ => D w) (hd.fderiv.symm.trans hext.fderiv_eq_zero)
  simp [hw] at h5

/-- **A circle in an annulus.**  A boundary curve in an annulus satisfies the condition of a
decomposing surface exactly when it is homologous in the annulus to the suture. -/
theorem isSutureLikeCircle_iff {b : Circle → S} (hb : IsBoundaryLoop o c b)
    {l σ : C(Circle, γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1})} (hl : ∀ z, (l z : M) = c (b z, 0))
    (hσ : ∀ z, (σ z : M) = γ.suture i z) :
    IsSutureLikeCircle γ c i (range fun z => c (b z, 0)) ↔ curveClass l = curveClass σ := by
  have he := γ.collar_isEmbedding i
  have hci := hc.isOpenEmbedding.injective
  have hcc := hc.contMDiff.continuous
  obtain ⟨k, hkc, hk, hkp, him, hkb⟩ := hc.exists_band_annulus hb fun z => hl z ▸ (l z).2
  have hcore : ∀ θ : ℝ, γ.collar i (Circle.exp (k (θ, 0)).re, (k (θ, 0)).im) =
    c (b (Circle.exp θ), 0) := fun θ => by rw [hkb, Real.sin_zero]
  have hf : ∀ z, ∃ t, (l z : M) = γ.collar i (firstAngle.comp (core hk) z, t) := fun z => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    refine ⟨(k (θ, 0)).im, (hl _).trans ((hcore θ).symm.trans ?_)⟩
    rw [ContinuousMap.comp_apply, core_exp]
    rfl
  choose h hf using hf
  rw [curveClass_eq_iff_degree_eq_one he hf hσ, degree_firstAngle_eq_one_iff hk hkc hkp him]
  set C := range fun z => c (b z, 0)
  set U := (cores (isBand_bandPair hk))ᶜ
  let Y : Set (Circle × ℝ) := {p | p.2 ∈ Icc (-1 : ℝ) 1 ∧
    ∀ θ, p ≠ (Circle.exp (k (θ, 0)).re, (k (θ, 0)).im)}
  have hset : γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} \ C = γ.collar i '' Y := by
    ext q
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hq⟩
      exact ⟨p, ⟨hp, fun θ h => hq ⟨Circle.exp θ, (hcore θ).symm.trans (congrArg _ h.symm)⟩⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hp'⟩, rfl⟩
      refine ⟨⟨p, hp, rfl⟩, ?_⟩
      rintro ⟨z, hz⟩
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
      exact hp' θ (he.injective (hz.symm.trans (hcore θ).symm))
  have hreg : ∀ {p q : Circle × ℝ}, p ∈ Y → q ∈ Y → (γ.collar i q ∈ connectedComponentIn
      (γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} \ C) (γ.collar i p) ↔
        AngleTorus.mk q.1 (Circle.exp q.2) ∈
          connectedComponentIn U (AngleTorus.mk p.1 (Circle.exp p.2))) := fun hp hq => by
    rw [hset, ← FloerTheory.BorderedUniqueness.image_connectedComponentIn_embedding he,
      he.injective.mem_set_image]
    exact mem_region_iff hk him (fun _ => Iff.rfl) hp hq
  have hedge : ∀ {t : ℝ}, |t| = 1 → ∀ z : Circle, (z, t) ∈ Y := fun {t} ht z =>
    ⟨abs_le.1 ht.le, fun θ h => (him (θ, 0) (by simp)).ne
      ((congrArg (fun p : Circle × ℝ => |p.2|) h).symm.trans ht)⟩
  have hU : ∀ {t : ℝ}, |t| = 1 → ∀ z : Circle, AngleTorus.mk z (Circle.exp t) ∈ U :=
    fun {t} ht z => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    have := proj_notMem_cores hk him (x := θ) (y := t) ht.ge
      (ht.trans_lt (by linarith [Real.pi_gt_three]))
    rwa [AngleTorus.proj_ofReal_add] at this
  have hcirc : ∀ {t : ℝ}, |t| = 1 → ∀ z z' : Circle, connectedComponentIn U
      (AngleTorus.mk z (Circle.exp t)) = connectedComponentIn U (AngleTorus.mk z' (Circle.exp t)) :=
    fun {t} ht z z' => connectedComponentIn_eq ((isPreconnected_range
      (AngleTorus.continuous_mk continuous_id continuous_const)).subset_connectedComponentIn
        (mem_range_self z) (range_subset_iff.2 (hU ht)) (mem_range_self z'))
  have hz : ∀ t : ℝ, AngleTorus.proj (0 + (t : ℂ) * Complex.I) = AngleTorus.mk 1 (Circle.exp t) :=
    fun t => by rw [← Complex.ofReal_zero, AngleTorus.proj_ofReal_add, Circle.exp_zero]
  rw [hz, hz]
  have h1 : |(1 : ℝ)| = 1 := abs_one
  have h1' : |(-1 : ℝ)| = 1 := by simp
  have hk2 : (Circle.exp (k (0, 1 / 2)).re, (k (0, 1 / 2)).im) ∈ Y := by
    refine ⟨abs_le.1 (him (0, 1 / 2) (by norm_num [abs_of_pos])).le, fun θ h => ?_⟩
    have h5 : Real.sin (1 / 2) = 0 := congrArg Prod.snd (hci ((hkb (0, 1 / 2)).symm.trans
      ((congrArg (γ.collar i) h).trans (hcore θ))))
    exact (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])).ne' h5
  have hX : ∀ z, ∀ t ∈ Ioo (0 : ℝ) 1, c (b z, (((1 : ℤˣ) : ℤ) : ℝ) * t) ∈
      γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} \ C := fun z t ht => by
    have e : (((1 : ℤˣ) : ℤ) : ℝ) * t = t := by simp
    rw [e]
    refine ⟨hc.mem_annulus (hb.mem_boundary z) (hl z ▸ (l z).2) ⟨by linarith [ht.1], ht.2.le⟩, ?_⟩
    rintro ⟨w, hw⟩
    exact ht.1.ne (congrArg Prod.snd (hci hw))
  have hside : ∀ z, PointsInto c C (connectedComponentIn
      (γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} \ C) (γ.collar i (z, 1))) 1 ↔
        AngleTorus.proj (k (0, 1 / 2)) ∈ connectedComponentIn U (AngleTorus.mk 1 (Circle.exp 1)) :=
    fun z => by
    rw [pointsInto_iff hci hcc hb.contMDiff.continuous hX, hcirc h1 1 z]
    have e : c (b 1, (((1 : ℤˣ) : ℤ) : ℝ) * Real.sin (1 / 2)) =
      γ.collar i (Circle.exp (k (0, 1 / 2)).re, (k (0, 1 / 2)).im) := by
        rw [hkb]
        simp
    rw [e]
    exact hreg (hedge h1 z) hk2
  constructor
  · rintro ⟨-, h2, h3⟩
    exact ⟨fun h => h2 1 1 ((hreg (hedge h1 1) (hedge h1' 1)).2 h),
      (hside 1).1 fun x hx => by simpa using h3 x 1 hx⟩
  · rintro ⟨h2, h3⟩
    refine ⟨⟨((hcc.comp (hb.contMDiff.continuous.prodMk continuous_const)).isClosedEmbedding
      fun z w h => hb.injective (congrArg Prod.fst (hci h))).isEmbedding.toHomeomorph.symm⟩,
      fun z z' h => h2 ?_, fun x z hx => by simpa using (hside z).2 h3 x hx⟩
    rw [hcirc h1 1 z, connectedComponentIn_eq ((hreg (hedge h1 z) (hedge h1' z')).1 h),
      hcirc h1' z' 1]
    exact mem_connectedComponentIn (hU h1' 1)

end IsTube

end Sutured.TraceClass
