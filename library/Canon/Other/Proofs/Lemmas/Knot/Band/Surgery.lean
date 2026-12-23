import Canon.Other.Proofs.Lemmas.Knot.Move
import Canon.Other.Proofs.Lemmas.Knot.Site.Model

/-!
# Surgery on a band configuration

For every set of sites the surgered point set is a link directed as the old one away from the
sites, and this link is unique up to isotopy.
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace AmbientIsotopy

/-- The end of an isotopy as a homeomorphism. -/
def endHomeomorph (ψ : AmbientIsotopy) : E3 ≃ₜ E3 where
  toFun := ψ.toFun 1
  invFun := ψ.invFun 1
  left_inv := ψ.left_inv 1
  right_inv := ψ.right_inv 1
  continuous_toFun := (ψ.smooth_at 1).continuous
  continuous_invFun := (ψ.smooth_inv_at 1).continuous

/-- The differential of the end is undone by that of its inverse. -/
lemma fderiv_invFun_comp (ψ : AmbientIsotopy) (p v : E3) :
    fderiv ℝ (ψ.invFun 1) (ψ.toFun 1 p) (fderiv ℝ (ψ.toFun 1) p v) = v := by
  have h := fderiv_comp p ((ψ.smooth_inv_at 1).differentiable (by simp) (ψ.toFun 1 p))
    ((ψ.smooth_at 1).differentiable (by simp) p)
  rw [show ψ.invFun 1 ∘ ψ.toFun 1 = id from funext (ψ.left_inv 1), fderiv_id] at h
  exact (congrArg (fun T => T v) h).symm

/-- The differential of the end is injective. -/
lemma injective_fderiv_end (ψ : AmbientIsotopy) (p : E3) :
    Injective (fderiv ℝ (ψ.toFun 1) p) :=
  LeftInverse.injective (ψ.fderiv_invFun_comp p)

end AmbientIsotopy

namespace BandConfiguration

variable {X : Link} {ι : Type*} (C : BandConfiguration X ι)

/-- The open ball of a site. -/
def openSite (i : ι) : Set E3 := (C.place i).toFun 1 '' ball 0 2

/-- The open site is open. -/
lemma isOpen_openSite (i : ι) : IsOpen (C.openSite i) :=
  (C.place i).endHomeomorph.isOpenMap _ isOpen_ball

/-- The open site lies in the site. -/
lemma openSite_subset_site (i : ι) : C.openSite i ⊆ C.site i :=
  image_mono ball_subset_closedBall

/-- A site is compact. -/
lemma isCompact_site (i : ι) : IsCompact (C.site i) :=
  (isCompact_closedBall _ _).image (C.place i).endHomeomorph.continuous

/-- A point lies in at most one site. -/
lemma eq_of_mem_site {i j : ι} {x : E3} (hi : x ∈ C.site i) (hj : x ∈ C.site j) : i = j :=
  not_not.1 fun h => disjoint_left.1 (C.disjoint h) hi hj

/-- A placed point of the ball is on the link exactly when it is on the strands. -/
lemma toFun_mem_image_iff {i : ι} {p : E3} (hp : p ∈ closedBall (0 : E3) 2) :
    (C.place i).toFun 1 p ∈ X.image ↔ p ∈ siteStrands :=
  C.mem_image_iff i p hp

/-- Outside the cores the surgered point set is the link. -/
lemma mem_surgeryImage_iff_of_notMem_core {S : Finset ι} {x : E3}
    (hx : ∀ i ∈ S, x ∉ (C.place i).toFun 1 '' siteCore) :
    x ∈ C.surgeryImage S ↔ x ∈ X.image := by
  constructor
  · rintro (⟨h, -⟩ | h)
    · exact h
    · obtain ⟨i, hi, p, hp, rfl⟩ := mem_iUnion₂.1 h
      exact (C.toFun_mem_image_iff hp.1).2
        ((mem_siteCaps_iff (p := p) fun hc => hx i hi ⟨p, hc, rfl⟩).1 hp)
  · intro h
    by_cases hs : x ∈ ⋃ i ∈ S, C.site i
    · obtain ⟨i, hi, p, hp, rfl⟩ := mem_iUnion₂.1 hs
      exact .inr (mem_iUnion₂.2 ⟨i, hi, p,
        (mem_siteCaps_iff (p := p) fun hc => hx i hi ⟨p, hc, rfl⟩).2
          ((C.toFun_mem_image_iff hp).1 h), rfl⟩)
    · exact .inl ⟨h, hs⟩

/-- In a surgered site the surgered point set is the caps. -/
lemma toFun_mem_surgeryImage_iff {S : Finset ι} {i : ι} (hi : i ∈ S) {p : E3}
    (hp : p ∈ closedBall (0 : E3) 2) :
    (C.place i).toFun 1 p ∈ C.surgeryImage S ↔ p ∈ siteCaps := by
  refine ⟨?_, fun h => .inr (mem_iUnion₂.2 ⟨i, hi, p, h, rfl⟩)⟩
  rintro (⟨-, h⟩ | h)
  · exact (h (mem_iUnion₂.2 ⟨i, hi, p, hp, rfl⟩)).elim
  · obtain ⟨j, hj, q, hq, hqp⟩ := mem_iUnion₂.1 h
    obtain rfl : j = i := C.eq_of_mem_site ⟨q, hq.1, rfl⟩ ⟨p, hp, hqp.symm⟩
    rwa [← (C.place j).injective_at 1 hqp]

/-- A point of the link in a site, outside the core, has velocity along the field of the model. -/
lemma exists_deriv_eq_smul_siteField {i : ι} {p : E3} (hp : p ∈ siteStrands) (hc : p ∉ siteCore)
    {k : Fin X.numComponents} {t : ℝ} (h : X.curve k t = (C.place i).toFun 1 p) :
    ∃ r : ℝ, 0 < r ∧
      deriv (X.curve k) t = r • fderiv ℝ ((C.place i).toFun 1) p (siteField p) := by
  obtain ⟨c, hc', h'⟩ := C.direction i p hp k t h
  refine ⟨c * p 0, hc', ?_⟩
  rw [siteField_eq_of_notMem hp hc, h', map_smul, smul_smul, mul_assoc, ← pow_two, hp.2.2, mul_one]

/-- The allowed velocities of the surgered link: along the field in the open sites, along the old
link elsewhere. -/
private def velocities (S : Finset ι) (x : E3) : Set E3 :=
  {v | (∀ i ∈ S, ∀ p ∈ ball (0 : E3) 2, (C.place i).toFun 1 p = x →
      ∃ r : ℝ, 0 < r ∧ v = r • fderiv ℝ ((C.place i).toFun 1) p (siteField p)) ∧
    ∀ k t, X.curve k t = x → (∀ i ∈ S, x ∉ C.openSite i) →
      ∃ r : ℝ, 0 < r ∧ v = r • deriv (X.curve k) t}

private lemma convex_velocities (S : Finset ι) (x : E3) : Convex ℝ (C.velocities S x) := by
  have key : ∀ {v w u : E3} {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (∃ r : ℝ, 0 < r ∧ v = r • u) → (∃ r : ℝ, 0 < r ∧ w = r • u) →
      ∃ r : ℝ, 0 < r ∧ a • v + b • w = r • u := by
    rintro _ _ u a b ha hb hab ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩
    refine ⟨a * r + b * s, ?_, by rw [smul_smul, smul_smul, ← add_smul]⟩
    rcases ha.eq_or_lt with rfl | ha'
    · simpa [show b = 1 by linarith]
    · nlinarith [mul_pos ha' hr, mul_nonneg hb hs.le]
  intro v hv w hw a b ha hb hab
  exact ⟨fun i hi p hp e => key ha hb hab (hv.1 i hi p hp e) (hw.1 i hi p hp e),
    fun k t e e' => key ha hb hab (hv.2 k t e e') (hw.2 k t e e')⟩

private lemma deriv_mem_velocities {S : Finset ι} {k : Fin X.numComponents} {t : ℝ}
    (h : ∀ i ∈ S, X.curve k t ∉ (C.place i).toFun 1 '' siteCore) :
    deriv (X.curve k) t ∈ C.velocities S (X.curve k t) := by
  refine ⟨fun i hi p hp e => ?_, fun l s e _ => ⟨1, one_pos, ?_⟩⟩
  · refine C.exists_deriv_eq_smul_siteField
      ((C.toFun_mem_image_iff (i := i) (ball_subset_closedBall hp)).1 ?_)
      (fun hc => h i hi ⟨p, hc, e⟩) e.symm
    rw [e]
    exact mem_iUnion.2 ⟨k, t, rfl⟩
  rw [one_smul, X.deriv_eq_of_curve_eq e]

private lemma zero_notMem_velocities {S : Finset ι} {x : E3} (hx : x ∈ C.surgeryImage S) :
    (0 : E3) ∉ C.velocities S x := by
  intro h
  by_cases ho : ∃ i ∈ S, x ∈ C.openSite i
  · obtain ⟨i, hi, p, hp, rfl⟩ := ho
    obtain ⟨r, hr, e⟩ := h.1 i hi p hp rfl
    refine siteField_ne_zero ((C.toFun_mem_surgeryImage_iff hi (ball_subset_closedBall hp)).1 hx)
      ((C.place i).injective_fderiv_end p ?_)
    rw [map_zero]
    exact (smul_eq_zero.1 e.symm).resolve_left hr.ne'
  · push Not at ho
    obtain ⟨k, t, rfl⟩ := mem_iUnion.1 ((C.mem_surgeryImage_iff_of_notMem_core fun i hi hc =>
      ho i hi (image_mono siteCore_subset_ball hc)).1 hx)
    obtain ⟨r, hr, e⟩ := h.2 k t rfl ho
    exact X.deriv_ne_zero k t ((smul_eq_zero.1 e.symm).resolve_left hr.ne')

/-- The surgered point set is compact. -/
lemma isCompact_surgeryImage (S : Finset ι) : IsCompact (C.surgeryImage S) := by
  have h : C.surgeryImage S =
      (X.image \ ⋃ i ∈ S, C.openSite i) ∪ ⋃ i ∈ S, (C.place i).toFun 1 '' siteCaps := by
    refine subset_antisymm (union_subset_union_left _ (sdiff_subset_sdiff_right
      (iUnion₂_mono fun i _ => C.openSite_subset_site i))) (union_subset ?_ subset_union_right)
    rintro x ⟨hx, hxo⟩
    exact (C.mem_surgeryImage_iff_of_notMem_core fun i hi hc =>
      hxo (mem_iUnion₂.2 ⟨i, hi, image_mono siteCore_subset_ball hc⟩)).2 hx
  rw [h]
  refine ((isCompact_iUnion fun k => X.isCompact_range_curve k).diff
    (isOpen_biUnion fun i _ => C.isOpen_openSite i)).union ?_
  exact S.finite_toSet.isCompact_biUnion fun i _ =>
    isCompact_siteCaps.image (C.place i).endHomeomorph.continuous

private lemma exists_chart_velocities {S : Finset ι} {x : E3} (hx : x ∈ C.surgeryImage S) :
    ∃ ψ : OpenPartialHomeomorph E3 (ℝ × ℂ), x ∈ ψ.source ∧ ContDiffOn ℝ ∞ ψ ψ.source ∧
      ContDiffOn ℝ ∞ ψ.symm ψ.target ∧
      (∀ y ∈ ψ.source, y ∈ C.surgeryImage S ↔ (ψ y).2 = 0) ∧
      ∀ y ∈ ψ.source, y ∈ C.surgeryImage S → ∀ v ∈ C.velocities S y,
        (fderiv ℝ ψ y v).2 = 0 := by
  by_cases ho : ∃ i ∈ S, x ∈ C.openSite i
  · obtain ⟨i, hi, p, hp, rfl⟩ := ho
    set Φ := C.place i
    obtain ⟨ψ, hpψ, hsub, hψ, hψs, hmem, htan⟩ := exists_siteChart
      ((C.toFun_mem_surgeryImage_iff hi (ball_subset_closedBall hp)).1 hx) hp
    refine ⟨Φ.endHomeomorph.symm.transOpenPartialHomeomorph ψ,
      show Φ.invFun 1 (Φ.toFun 1 p) ∈ ψ.source by rwa [Φ.left_inv],
      hψ.comp (Φ.smooth_inv_at 1).contDiffOn fun y hy => hy,
      (Φ.smooth_at 1).comp_contDiffOn hψs, fun y hy => ?_, fun y hy _ v hv => ?_⟩
    · have hy' : Φ.invFun 1 y ∈ ψ.source := hy
      show _ ↔ (ψ (Φ.invFun 1 y)).2 = 0
      rw [← hmem _ hy',
        ← C.toFun_mem_surgeryImage_iff hi (ball_subset_closedBall (hsub hy')), Φ.right_inv]
    · have hy' : Φ.invFun 1 y ∈ ψ.source := hy
      obtain ⟨r, -, rfl⟩ := hv.1 i hi _ (hsub hy') (Φ.right_inv 1 y)
      show (fderiv ℝ (ψ ∘ Φ.invFun 1) y _).2 = 0
      rw [fderiv_comp y ((hψ.contDiffAt (ψ.open_source.mem_nhds hy')).differentiableAt (by simp))
        ((Φ.smooth_inv_at 1).differentiable (by simp) y), map_smul]
      have e := Φ.fderiv_invFun_comp (Φ.invFun 1 y) (siteField (Φ.invFun 1 y))
      rw [Φ.right_inv] at e
      simp [Φ, e, htan _ hy']
  · push Not at ho
    have hcore : IsClosed (⋃ i ∈ S, (C.place i).toFun 1 '' siteCore) :=
      (S.finite_toSet.isCompact_biUnion fun i _ =>
        isCompact_siteCore.image (C.place i).endHomeomorph.continuous).isClosed
    have hxc : x ∈ (⋃ i ∈ S, (C.place i).toFun 1 '' siteCore)ᶜ := fun h => by
      obtain ⟨i, hi, hc⟩ := mem_iUnion₂.1 h
      exact ho i hi (image_mono siteCore_subset_ball hc)
    have hiff : ∀ y ∈ (⋃ i ∈ S, (C.place i).toFun 1 '' siteCore)ᶜ,
        y ∈ C.surgeryImage S ↔ y ∈ X.image := fun y hy =>
      C.mem_surgeryImage_iff_of_notMem_core fun i hi hc => hy (mem_iUnion₂.2 ⟨i, hi, hc⟩)
    obtain ⟨ψ, hxψ, hψ, hψs, hmem⟩ := X.exists_straightChart ((hiff x hxc).1 hx)
    refine ⟨ψ.restrOpen _ hcore.isOpen_compl, ⟨hxψ, hxc⟩, hψ.mono inter_subset_left,
      hψs.mono inter_subset_left, fun y hy => (hiff y hy.2).trans (hmem y hy.1),
      fun y hy hyS v hv => ?_⟩
    obtain ⟨k, t, rfl⟩ := mem_iUnion.1 ((hiff y hy.2).1 hyS)
    show (fderiv ℝ ψ (X.curve k t) v).2 = 0
    obtain ⟨a, rfl⟩ : ∃ a : ℝ, a • deriv (X.curve k) t = v := by
      by_cases hy' : ∃ i ∈ S, X.curve k t ∈ C.openSite i
      · obtain ⟨i, hi, q, hq, e⟩ := hy'
        obtain ⟨a, -, ha⟩ := hv.1 i hi q hq e
        obtain ⟨b, hb, hb'⟩ := (C.deriv_mem_velocities (k := k) (t := t)
          fun j hj hc => hy.2 (mem_iUnion₂.2 ⟨j, hj, hc⟩)).1 i hi q hq e
        exact ⟨a / b, by rw [hb', ha, smul_smul, div_mul_cancel₀ _ hb.ne']⟩
      · obtain ⟨r, -, hr⟩ := hv.2 k t rfl fun i hi h => hy' ⟨i, hi, h⟩
        exact ⟨r, hr.symm⟩
    rw [map_smul]
    simp [Link.fderiv_velocity X hψ hmem k t hy.1]

private lemma exists_section_velocities {S : Finset ι} {x : E3} (hx : x ∈ C.surgeryImage S) :
    ∃ U ∈ 𝓝 x, ∃ W : E3 → E3, ContDiffOn ℝ ∞ W U ∧
      ∀ y ∈ U, y ∈ C.surgeryImage S → W y ∈ C.velocities S y := by
  by_cases ho : ∃ i ∈ S, x ∈ C.openSite i
  · obtain ⟨i, hi, hxi⟩ := ho
    set Φ := C.place i
    refine ⟨C.openSite i, (C.isOpen_openSite i).mem_nhds hxi,
      fun y => fderiv ℝ (Φ.toFun 1) (Φ.invFun 1 y) (siteField (Φ.invFun 1 y)),
      (((contDiff_infty_iff_fderiv.1 (Φ.smooth_at 1)).2.comp (Φ.smooth_inv_at 1)).clm_apply
        (contDiff_siteField.comp (Φ.smooth_inv_at 1))).contDiffOn, fun y hy _ =>
      ⟨fun j hj q hq e => ?_, fun _ _ _ h => absurd hy (h i hi)⟩⟩
    obtain rfl : j = i :=
      C.eq_of_mem_site ⟨q, ball_subset_closedBall hq, e⟩ (C.openSite_subset_site i hy)
    refine ⟨1, one_pos, ?_⟩
    subst e
    show fderiv ℝ ((C.place j).toFun 1) ((C.place j).invFun 1 _) _ = _
    rw [one_smul, (C.place j).left_inv]
  · push Not at ho
    set K := ⋃ i ∈ S, (C.place i).toFun 1 '' siteCore
    have hK : IsClosed K := (S.finite_toSet.isCompact_biUnion fun i _ =>
        isCompact_siteCore.image (C.place i).endHomeomorph.continuous).isClosed
    have hxK : x ∉ K := fun h => by
      obtain ⟨i, hi, hc⟩ := mem_iUnion₂.1 h
      exact ho i hi (image_mono siteCore_subset_ball hc)
    have hiff : ∀ y ∉ K, y ∈ C.surgeryImage S ↔ y ∈ X.image := fun y hy =>
      C.mem_surgeryImage_iff_of_notMem_core fun i hi hc => hy (mem_iUnion₂.2 ⟨i, hi, hc⟩)
    obtain ⟨U, hU, hxU, W, hW, hWd⟩ := X.exists_local_velocity ((hiff x hxK).1 hx)
    refine ⟨U \ K, (hU.sdiff hK).mem_nhds ⟨hxU, hxK⟩, W, hW.mono sdiff_subset,
      fun y hy hyS => ?_⟩
    obtain ⟨k, t, rfl⟩ := mem_iUnion.1 ((hiff y hy.2).1 hyS)
    rw [hWd k t hy.1]
    exact C.deriv_mem_velocities fun j hj hc => hy.2 (mem_iUnion₂.2 ⟨j, hj, hc⟩)

/-- Every set of sites has a surgery that runs along the field of the model in the open sites
and the way of the link outside them. -/
theorem exists_isSurgery_velocity (S : Finset ι) : ∃ Y : Link, C.IsSurgery S Y ∧
    (∀ i ∈ S, ∀ p ∈ ball (0 : E3) 2, ∀ k s, Y.curve k s = (C.place i).toFun 1 p →
      ∃ r : ℝ, 0 < r ∧
        deriv (Y.curve k) s = r • fderiv ℝ ((C.place i).toFun 1) p (siteField p)) ∧
    ∀ k l s t, Y.curve k s = X.curve l t → (∀ i ∈ S, X.curve l t ∉ C.openSite i) →
      ∃ r : ℝ, 0 < r ∧ deriv (Y.curve k) s = r • deriv (X.curve l) t := by
  obtain ⟨Y, hY, hd⟩ := Link.exists_of_orientedArcs (C.isCompact_surgeryImage S)
    (fun x _ => C.convex_velocities S x) (fun x hx => C.zero_notMem_velocities hx)
    (fun x hx => C.exists_chart_velocities hx) (fun x hx => C.exists_section_velocities hx)
  have hout : ∀ k l s t, Y.curve k s = X.curve l t → (∀ i ∈ S, X.curve l t ∉ C.openSite i) →
      ∃ r : ℝ, 0 < r ∧ deriv (Y.curve k) s = r • deriv (X.curve l) t := by
    intro k l s t e ht
    obtain ⟨r, hr, v, hv, hd'⟩ := hd k s
    obtain ⟨a, ha, rfl⟩ := hv.2 l t e.symm fun i hi h => ht i hi (e ▸ h)
    exact ⟨r * a, mul_pos hr ha, by rw [hd', smul_smul]⟩
  refine ⟨Y, ⟨hY, fun k l s t e ht =>
    hout k l s t e fun i hi h => ht i hi (C.openSite_subset_site i h)⟩,
    fun i hi p hp k s e => ?_, hout⟩
  obtain ⟨r, hr, v, hv, hd'⟩ := hd k s
  obtain ⟨a, ha, rfl⟩ := hv.1 i hi p hp e.symm
  exact ⟨r * a, mul_pos hr ha, by rw [hd', smul_smul]⟩

/-- Every set of sites has a surgery. -/
theorem exists_isSurgery (S : Finset ι) : ∃ Y : Link, C.IsSurgery S Y :=
  (C.exists_isSurgery_velocity S).imp fun _ h => h.1

variable {C}

/-- Every component of a surgery leaves the sites. -/
lemma IsSurgery.exists_notMem_site {S : Finset ι} {Y : Link} (h : C.IsSurgery S Y)
    (k : Fin Y.numComponents) : ∃ s, ∀ i ∈ S, Y.curve k s ∉ C.site i := by
  classical
  by_contra! hall
  obtain ⟨i, hi, hsub⟩ : ∃ i ∈ S, range (Y.curve k) ⊆ C.site i := by
    obtain ⟨i, hi, h0⟩ := hall 0
    refine ⟨i, hi, fun p hp => by_contra fun hpi => ?_⟩
    obtain ⟨q, -, hqi, hq⟩ := isPreconnected_closed_iff.1
      (isConnected_range (Y.smooth k).continuous).isPreconnected _ (⋃ j ∈ S.erase i, C.site j)
      (C.isCompact_site i).isClosed
      (isClosed_biUnion_finset fun j _ => (C.isCompact_site j).isClosed)
      (fun x hx => by
        obtain ⟨u, rfl⟩ := hx
        obtain ⟨j, hj, hu⟩ := hall u
        by_cases hji : j = i
        · exact .inl (hji ▸ hu)
        · exact .inr (mem_iUnion₂.2 ⟨j, Finset.mem_erase.2 ⟨hji, hj⟩, hu⟩))
      ⟨_, mem_range_self 0, h0⟩
      ⟨p, hp, by
        obtain ⟨u, rfl⟩ := hp
        obtain ⟨j, hj, hu⟩ := hall u
        exact mem_iUnion₂.2 ⟨j, Finset.mem_erase.2 ⟨fun e => hpi (e ▸ hu), hj⟩, hu⟩⟩
    obtain ⟨j, hj, hqj⟩ := mem_iUnion₂.1 hq
    exact (Finset.mem_erase.1 hj).1 (C.eq_of_mem_site hqj hqi)
  set Φ := C.place i
  have hq : ∀ u, Φ.invFun 1 (Y.curve k u) ∈ siteCaps := fun u => by
    obtain ⟨p, hp, hpe⟩ := hsub (mem_range_self u)
    rw [← hpe, Φ.left_inv, ← C.toFun_mem_surgeryImage_iff hi hp, hpe, ← h.1]
    exact mem_iUnion.2 ⟨k, u, rfl⟩
  obtain ⟨u, hu⟩ := exists_notMem_siteCaps (c := fun u => Φ.invFun 1 (Y.curve k u))
    (((Φ.smooth_inv_at 1).comp (Y.smooth k)).differentiable (by simp))
    (fun u => congrArg (Φ.invFun 1) (Y.periodic k u)) fun u => (Y.move Φ.symm).deriv_ne_zero k u
  exact hu (hq u)

/-- The surgery at a set of sites is unique up to isotopy. -/
theorem IsSurgery.isIsotopic {S : Finset ι} {Y Y' : Link} (h : C.IsSurgery S Y)
    (h' : C.IsSurgery S Y') : Y.IsIsotopic Y' := by
  refine Link.isIsotopic_of_image_eq_of_direction (h.1.trans h'.1.symm) fun k => ?_
  obtain ⟨s, hs⟩ := h.exists_notMem_site k
  obtain ⟨j, u, hu⟩ := mem_iUnion.1
    ((h.1.trans h'.1.symm).subset (mem_iUnion.2 ⟨k, mem_range_self s⟩))
  have hX : Y.curve k s ∈ X.image := (C.mem_surgeryImage_iff_of_notMem_core fun i hi hc =>
    hs i hi (image_mono (siteCore_subset_ball.trans ball_subset_closedBall) hc)).1
    (h.1 ▸ mem_iUnion.2 ⟨k, mem_range_self s⟩)
  obtain ⟨l, t, ht⟩ := mem_iUnion.1 hX
  obtain ⟨a, ha, ha'⟩ := h.2 k l s t ht.symm fun i hi => ht ▸ hs i hi
  obtain ⟨b, hb, hb'⟩ := h'.2 j l u t (hu.trans ht.symm) fun i hi => ht ▸ hs i hi
  exact ⟨s, j, u, hu.symm, a / b, div_pos ha hb,
    by rw [ha', hb', smul_smul, div_mul_cancel₀ _ hb.ne']⟩

end BandConfiguration

end Canon
