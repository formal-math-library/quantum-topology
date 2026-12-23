/-
The groups of the bundle of threefold covers.
-/
import Canon.Lemmas.StableMappingClass.GroupHomology.SurfaceGroup
import Canon.Lemmas.StableMappingClass.Kappa.SplitChains
import Canon.Lemmas.StableMappingClass.Kappa.TripleCover

/-!
# The bundle of threefold covers

Over the image `coverBase m` in the pointed group of the automorphisms that keep the threefold
cover there is the bundle of the covering surfaces, mapping to the pointed group downstairs with
degree three, and its surface with boundary, whose loop is a central extension of the base.

## Main definitions

* `StableMappingClass.Kappa.coverBase m`, `coverProj m`, `coverAction`: the base and its action.
* `StableMappingClass.Kappa.coverDown`: the map downstairs.
* `StableMappingClass.Kappa.CoverSurface m`, `coverLoop`, `coverClosed`: the surface with boundary.
-/

open CategoryTheory groupCohomology
open Surface (surfaceRelator surfaceGroup)
open Surface.Johnson (wordStabilizer)

noncomputable section

namespace StableMappingClass.Kappa

variable (m : ℕ)

/-- The image in the pointed group of the automorphisms that keep the cover. -/
abbrev coverBase : Subgroup (pointedGroup (m + 1)) :=
  ((pointedAct (m + 1)).rangeRestrict.comp (coverStabilizer m).subtype).range

/-- The projection of the automorphisms that keep the cover to the base. -/
abbrev coverProj : coverStabilizer m →* coverBase m :=
  ((pointedAct (m + 1)).rangeRestrict.comp (coverStabilizer m).subtype).rangeRestrict

/-- The cube of the twist. -/
def coverTwist : coverStabilizer m := ⟨wordTwist (m + 1) ^ 3, wordTwist_pow_three_mem⟩

/-- The cube of the twist is central. -/
theorem coverTwist_mem_center : coverTwist m ∈ Subgroup.center (coverStabilizer m) :=
  Subgroup.mem_center_iff.2 fun θ =>
    Subtype.ext ((wordTwist_commute (θ : wordStabilizer (m + 1))).pow_left 3).eq.symm

/-- The cube of the twist acts trivially. -/
theorem coverProj_coverTwist : coverProj m (coverTwist m) = 1 := by
  have h : (pointedAct (m + 1)).rangeRestrict (wordTwist (m + 1)) = 1 :=
    Subtype.ext pointedAct_wordTwist
  refine Subtype.ext ?_
  rw [OneMemClass.coe_one, MonoidHom.coe_rangeRestrict, MonoidHom.comp_apply, coverTwist,
    Subgroup.subtype_apply, map_pow, h, one_pow]

variable {m}

/-- **The loop is a central extension of the base.** -/
theorem ker_coverProj (hT : Closing.TwistKernel (m + 1)) :
    (coverProj m).ker = Subgroup.zpowers (coverTwist m) := by
  refine le_antisymm (fun θ hθ => ?_) ?_
  · have h : (θ : wordStabilizer (m + 1)) ∈ (pointedAct (m + 1)).rangeRestrict.ker := by
      rw [MonoidHom.ker_rangeRestrict] at hθ
      exact hθ
    rw [ker_pointedAct hT] at h
    obtain ⟨n, hn⟩ := h
    change wordTwist (m + 1) ^ n = (θ : wordStabilizer (m + 1)) at hn
    have h3 : wordTwist (m + 1) ^ (3 : ℤ) ∈ coverStabilizer m := by
      rw [zpow_ofNat]
      exact wordTwist_pow_three_mem
    have hr : wordTwist (m + 1) ^ (n % 3) ∈ coverStabilizer m := by
      rw [show n % 3 = n - 3 * (n / 3) by omega, zpow_sub, zpow_mul, hn]
      exact mul_mem θ.2 (inv_mem (zpow_mem h3 _))
    have h0 : n % 3 = 0 := by
      by_contra h0
      refine wordTwist_notMem (n := m) ?_
      rcases (show n % 3 = 1 ∨ n % 3 = 2 by omega) with e | e <;> rw [e] at hr
      · simpa using hr
      · have := mul_mem h3 (inv_mem hr)
        rwa [← zpow_neg, ← zpow_add, show (3 : ℤ) + -2 = 1 by norm_num, zpow_one] at this
    refine ⟨n / 3, Subtype.ext ?_⟩
    change ((coverTwist m ^ (n / 3) : coverStabilizer m) : wordStabilizer (m + 1)) = θ
    rw [SubgroupClass.coe_zpow]
    change (wordTwist (m + 1) ^ (3 : ℕ)) ^ (n / 3) = _
    rw [← zpow_natCast, ← zpow_mul, ← hn]
    congr 1
    push_cast
    omega
  · rw [Subgroup.zpowers_le, MonoidHom.mem_ker]
    exact coverProj_coverTwist m

/-- The loop has infinite order. -/
theorem not_isOfFinOrder_coverTwist (hm : 1 ≤ m) : ¬IsOfFinOrder (coverTwist m) := fun h =>
  not_isOfFinOrder_wordTwist (g := m + 1) (by omega)
    (((coverStabilizer m).subtype.isOfFinOrder h).of_pow (by norm_num))

/-- The cube of the twist restricts to the twist upstairs. -/
theorem coverRestrict_coverTwist : coverRestrict m (coverTwist m) = wordTwist (coverGenus m) :=
  coverRestrict_wordTwist_pow_three

/-- The action of the base on the cover. -/
def coverAction (hT : Closing.TwistKernel (m + 1)) : coverBase m →* pointedGroup (coverGenus m) :=
  (coverProj m).liftOfSurjective (MonoidHom.rangeRestrict_surjective _)
    ⟨(pointedAct (coverGenus m)).rangeRestrict.comp (coverRestrict m), by
      rw [ker_coverProj hT, Subgroup.zpowers_le, MonoidHom.mem_ker, MonoidHom.comp_apply,
        coverRestrict_coverTwist]
      exact Subtype.ext pointedAct_wordTwist⟩

@[simp] theorem coverAction_coverProj (hT : Closing.TwistKernel (m + 1)) (θ : coverStabilizer m) :
    coverAction hT (coverProj m θ) =
      (pointedAct (coverGenus m)).rangeRestrict (coverRestrict m θ) :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ θ

variable (m) in
/-- The cover on closed surface groups. -/
def coverClosedHom : surfaceGroup (coverGenus m) →* surfaceGroup (m + 1) :=
  PresentedGroup.toGroup
    (f := fun x => PresentedGroup.mk _ (coverHom m (FreeGroup.of x))) fun r hr => by
    rw [Set.mem_singleton_iff.1 hr,
      show FreeGroup.lift (fun x => PresentedGroup.mk {surfaceRelator (m + 1)}
          (coverHom m (FreeGroup.of x))) =
        (PresentedGroup.mk {surfaceRelator (m + 1)}).comp (coverHom m) from
      FreeGroup.ext_hom _ _ fun x => by simp, MonoidHom.comp_apply, coverHom_surfaceRelator,
      map_pow, PresentedGroup.one_of_mem (Set.mem_singleton _), one_pow]

/-- The cover on the class of a word. -/
theorem coverClosedHom_mk (v : FreeGroup (Fin (coverGenus m) ⊕ Fin (coverGenus m))) :
    coverClosedHom m (PresentedGroup.mk _ v) = PresentedGroup.mk _ (coverHom m v) :=
  DFunLike.congr_fun (FreeGroup.ext_hom
    ((coverClosedHom m).comp (PresentedGroup.mk {surfaceRelator (coverGenus m)}))
    ((PresentedGroup.mk {surfaceRelator (m + 1)}).comp (coverHom m)) fun x => by
      change coverClosedHom m (PresentedGroup.of x) = _
      rw [coverClosedHom, PresentedGroup.toGroup.of]
      rfl) v

/-- The bundle of the covers. -/
abbrev CoverBundle (hT : Closing.TwistKernel (m + 1)) : Type :=
  SurfaceBundle (coverAction hT)

/-- The map of the bundle of covers downstairs. -/
def coverDown (hT : Closing.TwistKernel (m + 1)) : CoverBundle hT →* pointedGroup (m + 1) :=
  SemidirectProduct.lift ((pointedInner hT).comp (coverClosedHom m)) (coverBase m).subtype
    fun b => MonoidHom.ext fun z => by
      obtain ⟨θ, rfl⟩ := MonoidHom.rangeRestrict_surjective _ b
      obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective z
      refine Subtype.ext (MulEquiv.ext fun y => ?_)
      have h : coverClosedHom m ((coverAction hT (coverProj m θ) : MulAut _)
          (PresentedGroup.mk _ v)) =
          pointedAct (m + 1) θ.1 (coverClosedHom m (PresentedGroup.mk _ v)) := by
        rw [coverAction_coverProj]
        change coverClosedHom m (pointedAct _ (coverRestrict m θ) _) = _
        rw [pointedAct_mk, coverClosedHom_mk, coverHom_coverRestrict, coverClosedHom_mk,
          pointedAct_mk]
      change MulAut.conj (coverClosedHom m ((coverAction hT (coverProj m θ) : MulAut _)
          (PresentedGroup.mk _ v))) y =
        pointedAct (m + 1) θ.1 (MulAut.conj (coverClosedHom m (PresentedGroup.mk _ v))
          ((pointedAct (m + 1) θ.1).symm y))
      rw [h]
      simp [map_mul]

/-- The map downstairs lies over the base. -/
theorem pointedProj_comp_coverDown (hT : Closing.TwistKernel (m + 1)) :
    (pointedProj (m + 1)).comp (coverDown hT) =
      ((pointedProj (m + 1)).comp (coverBase m).subtype).comp SemidirectProduct.rightHom :=
  SemidirectProduct.hom_ext
    (MonoidHom.ext fun z => by
      have h : pointedInner hT (coverClosedHom m z) ∈ (pointedProj (m + 1)).ker :=
        range_pointedInner hT ▸ ⟨_, rfl⟩
      simpa [coverDown] using MonoidHom.mem_ker.1 h)
    (MonoidHom.ext fun b => by simp [coverDown])

/-! ### The surface with boundary -/

variable (m) in
/-- The loop less the surface word, in the extension by the free group. -/
def coverKey : FreeOver (coverRestrict m) :=
  ⟨(surfaceRelator (coverGenus m))⁻¹, coverTwist m⟩

/-- It is central. -/
theorem coverKey_mem_center : coverKey m ∈ Subgroup.center (FreeOver (coverRestrict m)) := by
  rw [Subgroup.mem_center_iff]
  intro x
  have hR : ((coverRestrict m x.right : wordStabilizer (coverGenus m)) :
      MulAut (FreeGroup (Fin (coverGenus m) ⊕ Fin (coverGenus m))))
        (surfaceRelator (coverGenus m)) = surfaceRelator (coverGenus m) :=
    (coverRestrict m x.right).2
  refine SemidirectProduct.ext ?_ (Subgroup.mem_center_iff.1 (coverTwist_mem_center m) x.right)
  simp only [coverKey, SemidirectProduct.mul_left, MonoidHom.comp_apply, map_inv,
    Subgroup.subtype_apply, coverRestrict_coverTwist, coe_wordTwist, MulAut.conj_apply, hR]
  group

instance : (Subgroup.zpowers (coverKey m)).Normal where
  conj_mem n hn x := by
    have h : Subgroup.zpowers (coverKey m) ≤ Subgroup.center _ :=
      Subgroup.zpowers_le.2 coverKey_mem_center
    rwa [Subgroup.mem_center_iff.1 (h hn) x, mul_inv_cancel_right]

variable (m) in
/-- The surface with boundary over the base. -/
abbrev CoverSurface : Type := FreeOver (coverRestrict m) ⧸ Subgroup.zpowers (coverKey m)

variable (m) in
/-- Its projection. -/
def coverSurfaceProj : CoverSurface m →* coverBase m :=
  QuotientGroup.lift _ ((coverProj m).comp SemidirectProduct.rightHom) (by
    rw [Subgroup.zpowers_le, MonoidHom.mem_ker]
    exact coverProj_coverTwist m)

variable (m) in
/-- The loop. -/
def coverLoop : coverStabilizer m →* CoverSurface m :=
  (QuotientGroup.mk' _).comp SemidirectProduct.inr

/-- The map of the surface with boundary to the closed surface. -/
def coverClosed (hT : Closing.TwistKernel (m + 1)) : CoverSurface m →* CoverBundle hT :=
  QuotientGroup.lift _
    (SemidirectProduct.map (PresentedGroup.mk {surfaceRelator (coverGenus m)}) (coverProj m)
      fun θ => MonoidHom.ext fun v => by
        simp [pointedAct_mk]) (by
    rw [Subgroup.zpowers_le, MonoidHom.mem_ker]
    refine SemidirectProduct.ext ?_ ?_
    · change PresentedGroup.mk {surfaceRelator (coverGenus m)} (surfaceRelator (coverGenus m))⁻¹ = 1
      rw [map_inv, PresentedGroup.one_of_mem (Set.mem_singleton _), inv_one]
    · exact coverProj_coverTwist m)

/-- The loop closes in the section. -/
theorem coverClosed_comp_coverLoop (hT : Closing.TwistKernel (m + 1)) :
    (coverClosed hT).comp (coverLoop m) = SemidirectProduct.inr.comp (coverProj m) :=
  MonoidHom.ext fun _ => SemidirectProduct.ext (map_one _) rfl

/-- The loop generator is the surface word. -/
theorem coverLoop_coverTwist : coverLoop m (coverTwist m) =
    QuotientGroup.mk' _ (SemidirectProduct.inl (surfaceRelator (coverGenus m))) := by
  refine ((QuotientGroup.eq (s := Subgroup.zpowers (coverKey m))
    (a := SemidirectProduct.inl (surfaceRelator (coverGenus m)))
    (b := SemidirectProduct.inr (coverTwist m))).2 ⟨1, ?_⟩).symm
  change coverKey m ^ (1 : ℤ) = _
  rw [zpow_one]
  refine SemidirectProduct.ext ?_ ?_ <;> simp [coverKey]

/-- The kernel of the projection is the free group. -/
theorem isZero_groupHomology_ker_coverSurfaceProj (hT : Closing.TwistKernel (m + 1)) (hm : 1 ≤ m)
    {i : ℕ} (hi : 2 ≤ i) :
    Limits.IsZero (groupHomology (Rep.trivial ℚ (coverSurfaceProj m).ker ℚ) i) := by
  let ι : FreeGroup (Fin (coverGenus m) ⊕ Fin (coverGenus m)) →* CoverSurface m :=
    (QuotientGroup.mk' _).comp SemidirectProduct.inl
  have hinj : Function.Injective ι := (injective_iff_map_eq_one ι).2 fun v hv => by
    obtain ⟨n, hn⟩ := (QuotientGroup.eq_one_iff _).1 hv
    change coverKey m ^ n = SemidirectProduct.inl v at hn
    have hr := congrArg SemidirectProduct.rightHom hn
    rw [map_zpow, SemidirectProduct.rightHom_inl] at hr
    have hn0 : n = 0 := (injective_zpow_iff_not_isOfFinOrder.2
      (not_isOfFinOrder_coverTwist hm)) (hr.trans (zpow_zero _).symm)
    rw [hn0, zpow_zero] at hn
    exact (congrArg SemidirectProduct.left hn).symm
  refine isZero_groupHomology_freeGroup ℚ ((MonoidHom.ofInjective hinj).trans
    (MulEquiv.subgroupCongr ?_)) hi
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨v, rfl⟩
    exact map_one (coverProj m)
  · obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    have hy : y.right ∈ (coverProj m).ker := hx
    rw [ker_coverProj hT] at hy
    obtain ⟨n, hn⟩ := hy
    change coverTwist m ^ n = y.right at hn
    refine ⟨(y * (coverKey m ^ n)⁻¹).left, ?_⟩
    refine QuotientGroup.eq.2 ⟨n, ?_⟩
    change coverKey m ^ n = _
    have hright : (y * (coverKey m ^ n)⁻¹).right = 1 := by
      change SemidirectProduct.rightHom (y * (coverKey m ^ n)⁻¹) = 1
      rw [map_mul, map_inv, map_zpow]
      change y.right * (coverTwist m ^ n)⁻¹ = 1
      rw [hn, mul_inv_cancel]
    rw [show SemidirectProduct.inl (y * (coverKey m ^ n)⁻¹).left = y * (coverKey m ^ n)⁻¹ from
      SemidirectProduct.ext rfl hright.symm, mul_inv_rev, inv_inv, inv_mul_cancel_right]

/-- The kernel of the projection of the loop is infinite cyclic. -/
theorem isZero_groupHomology_ker_coverProj (hT : Closing.TwistKernel (m + 1)) (hm : 1 ≤ m)
    {i : ℕ} (hi : 2 ≤ i) :
    Limits.IsZero (groupHomology (Rep.trivial ℚ (coverProj m).ker ℚ) i) := by
  refine isZero_groupHomology_freeGroup ℚ (ι := Unit) (FreeGroup.mulEquivIntOfUnique.trans
    ((MonoidHom.ofInjective (f := zpowersHom _ (coverTwist m)) ?_).trans
      (MulEquiv.subgroupCongr ((Subgroup.range_zpowersHom _).trans (ker_coverProj hT).symm)))) hi
  intro a b h
  exact Multiplicative.toAdd.injective
    (injective_zpow_iff_not_isOfFinOrder.2 (not_isOfFinOrder_coverTwist hm) h)

variable (m) in
/-- The base has finite index. -/
theorem finiteIndex_coverBase : (coverBase m).FiniteIndex := by
  refine ⟨ne_zero_of_dvd_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := coverStabilizer m)) ?_⟩
  have h : (coverStabilizer m).map (pointedAct (m + 1)).rangeRestrict = coverBase m := by
    rw [coverBase, MonoidHom.range_comp, Subgroup.range_subtype]
  rw [← h]
  exact Subgroup.index_map_dvd _ (MonoidHom.rangeRestrict_surjective _)

end StableMappingClass.Kappa
