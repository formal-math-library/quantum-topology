import Canon.Lemmas.MatrixFactorization.LocalizedCechProduct
import Canon.Lemmas.OblomkovRozansky.CechResolution
import Canon.Lemmas.OblomkovRozansky.HyperMap

/-!
# The product on the Čech resolution of a periodic complex

The Čech resolution of the Čech resolution of a periodic complex maps to the Čech resolution: a set
of charts is cut at each of its members, as in the cup product of Čech cochains.  This is a map of
periodic complexes, and a retraction of both maps from the Čech resolution to its Čech resolution.

## Main definitions

* `OblomkovRozansky.PeriodicComplex.cechRetraction P`: the map.

## Main results

* `OblomkovRozansky.PeriodicComplex.toCech_cechRetraction`: it is a retraction of the map from the
  Čech resolution to its Čech resolution.
* `OblomkovRozansky.PeriodicComplex.cechRetraction_localHom`: it is a retraction of the map that the
  map to the Čech resolution induces.
-/

noncomputable section

open MatrixFactorization CategoryTheory

namespace OblomkovRozansky.PeriodicComplex

open FreeTriple Finset

variable {n : ℕ}

section Cochains

variable {P Y : PeriodicComplex n} {e : ∀ J, Y.carrier →ₗ[functions n] P.Local J}
  {I J K : Finset (ChartIndex n)}

/-- The component at `J` of a section over `I` of a module of cochains, restricted to `K`. -/
abbrev cochainComponent (e : ∀ J, Y.carrier →ₗ[functions n] P.Local J)
    (I J K : Finset (ChartIndex n)) : Y.Local I →ₗ[functions n] P.Local K :=
  LocalizedCech.component (fun w : ChartIndex n => chartFunction w) P.toLocal Y.toLocal e I J K

theorem cochainComponent_localRep (hI : I ⊆ K) (hJ : J ⊆ K) {h : EquivGroup Unit n 1} {c : ℂ}
    (he : ∀ y, e J (Y.rep h y) = c • P.localRep J h (e J y)) (x : Y.Local I) :
    cochainComponent e I J K (Y.localRep I h x) =
      c • P.localRep K h (cochainComponent e I J K x) := by
  induction x using LocalizedModule.induction_on with
  | h m s =>
    refine smul_translate_cancel_of_subset hI h s ?_
    have hr : ∀ y, cochainComponent e I J K (Y.toLocal I y) = P.restriction J K (e J y) := fun y =>
      LocalizedCech.component_apply _ _ _ _ hI y
    calc functionRep n h (s : functions n) •
          cochainComponent e I J K (Y.localRep I h (LocalizedModule.mk m s))
        = cochainComponent e I J K (functionRep n h (s : functions n) •
            Y.localRep I h (LocalizedModule.mk m s)) := (LinearMap.map_smul _ _ _).symm
      _ = cochainComponent e I J K (Y.toLocal I (Y.rep h m)) :=
          congrArg _ (Y.smul_localAct_mk I h m s)
      _ = c • P.localRep K h ((s : functions n) •
            cochainComponent e I J K (LocalizedModule.mk m s)) := by
          rw [← LinearMap.map_smul (cochainComponent e I J K), smul_mk, hr, hr, he, map_smul,
            restriction_localRep hJ]
      _ = _ := by rw [localRep_smul, smul_comm]

theorem cochainComponent_localMap (hI : I ⊆ K) (hJ : J ⊆ K) {f : Module.End (functions n) Y.carrier}
    {f' : Module.End (functions n) P.carrier} {c : ℂ}
    (he : ∀ y, e J (f y) = c • P.localMap J f' (e J y)) (x : Y.Local I) :
    cochainComponent e I J K (Y.localMap I f x) =
      c • P.localMap K f' (cochainComponent e I J K x) := by
  induction x using LocalizedModule.induction_on with
  | h m s =>
    refine smul_translate_cancel_of_subset hI 1 s ?_
    have hr : ∀ y, cochainComponent e I J K (Y.toLocal I y) =
        LocalizedCech.restrict (fun w : ChartIndex n => chartFunction w) P.toLocal J K (e J y) :=
      fun y => LocalizedCech.component_apply _ _ _ _ hI y
    simp only [map_one, Module.End.one_apply]
    rw [smul_comm (s : functions n) c, ← LinearMap.map_smul, ← LinearMap.map_smul,
      ← LinearMap.map_smul, ← LinearMap.map_smul, smul_mk, hr,
      show Y.localMap I f (Y.toLocal I m) = Y.toLocal I (f m) from
        LocalizedCech.localEnd_apply _ _ _ _ _, hr, he, LinearMap.map_smul_of_tower,
      LocalizedCech.localEnd_restrict _ _ hJ]

/-- The product of the Čech complex of a module of cochains with the cochains. -/
abbrev cutProduct (e : ∀ J, Y.carrier →ₗ[functions n] P.Local J) :
    (∀ I, Y.Local I) →ₗ[functions n] ∀ K, P.Local K :=
  LocalizedCech.cutProduct (fun w : ChartIndex n => chartFunction w) P.toLocal Y.toLocal e

/-- The product of the actions twisted by the number of charts. -/
theorem cutProduct_rep {h : EquivGroup Unit n 1}
    (he : ∀ J : Finset (ChartIndex n), J.Nonempty → ∀ y, e J (Y.rep h y) =
      (h.2.2.2 : ℂ) ^ (1 - (J.card : ℤ)) • P.localRep J h (e J y)) (y : ∀ I, Y.Local I) :
    cutProduct e (fun I => (h.2.2.2 : ℂ) ^ (1 - (I.card : ℤ)) • Y.localRep I h (y I)) K =
      (h.2.2.2 : ℂ) ^ (1 - (K.card : ℤ)) • P.localRep K h (cutProduct e y K) := by
  rw [LocalizedCech.cutProduct_apply, LocalizedCech.cutProduct_apply, map_sum, smul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hc := LocalizedCech.card_cut hk
  have hs : ∀ (m : ℕ) (x : P.Local K), ((-1 : functions n) ^ m) • x = ((-1 : ℂ) ^ m) • x :=
    fun m x => by
      rw [← algebraMap_smul (functions n) ((-1 : ℂ) ^ m) x, map_pow, map_neg, map_one]
  rw [hs, hs, LinearMap.map_smul_of_tower, map_smul,
    cochainComponent_localRep (K.filter_subset _) (K.filter_subset _)
      (he (K.filter (k ≤ ·)) ⟨k, mem_filter.2 ⟨hk, le_rfl⟩⟩), smul_smul, smul_smul, smul_smul,
    mul_assoc, ← zpow_add₀ h.2.2.2.ne_zero, mul_comm]
  congr 3
  omega

/-- The product of the parities changed by the number of charts. -/
theorem cutProduct_sign
    (he : ∀ J : Finset (ChartIndex n), J.Nonempty → ∀ y, e J (Y.sign y) =
      (-1 : ℂ) ^ (J.card + 1) • P.localMap J P.sign (e J y)) (y : ∀ I, Y.Local I) :
    cutProduct e (fun I => (-1 : ℂ) ^ (I.card + 1) • Y.localMap I Y.sign (y I)) K =
      (-1 : ℂ) ^ (K.card + 1) • P.localMap K P.sign (cutProduct e y K) := by
  rw [LocalizedCech.cutProduct_apply, LocalizedCech.cutProduct_apply, map_sum, smul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hc := LocalizedCech.card_cut hk
  rw [LinearMap.map_smul_of_tower, map_smul,
    cochainComponent_localMap (K.filter_subset _) (K.filter_subset _)
      (he (K.filter (k ≤ ·)) ⟨k, mem_filter.2 ⟨hk, le_rfl⟩⟩), smul_smul,
    smul_comm ((-1 : ℂ) ^ (K.card + 1)),
    ← pow_add]
  congr 2
  rw [← hc, show (K.filter (· ≤ k)).card + 1 + ((K.filter (k ≤ ·)).card + 1) =
    (K.filter (· ≤ k)).card + (K.filter (k ≤ ·)).card + 2 by ring, pow_add]
  simp

theorem restrict_self (x : P.Local K) :
    LocalizedCech.restrict (fun w : ChartIndex n => chartFunction w) P.toLocal K K x = x := by
  refine LinearMap.congr_fun (IsLocalizedModule.ext (Submonoid.powers (coverFunction K))
    (P.toLocal K) (j := LocalizedCech.restrict (fun w : ChartIndex n => chartFunction w)
      P.toLocal K K) (k := LinearMap.id)
    (IsLocalizedModule.map_units (P.toLocal K)) ?_) x
  refine LinearMap.ext fun m => ?_
  exact LocalizedCech.restrict_apply _ _ subset_rfl m

/-- The product takes the sections over the single charts that come from a cochain to its
opposite. -/
theorem cutProduct_unit {x : Y.carrier} {y : ∀ I, Y.Local I}
    (h₁ : ∀ w, y {w} = Y.toLocal {w} x) (h₀ : ∀ I, I.card ≠ 1 → y I = 0) (hK : K.Nonempty) :
    cutProduct e y K = -e K x := by
  have hm : K.filter (· ≤ K.min' hK) = {K.min' hK} := by
    ext v
    simp only [mem_filter, mem_singleton]
    exact ⟨fun h => le_antisymm h.2 (K.min'_le v h.1),
      fun h => by rw [h]; exact ⟨K.min'_mem hK, le_rfl⟩⟩
  have hm' : K.filter (K.min' hK ≤ ·) = K := filter_true_of_mem fun v hv => K.min'_le v hv
  have key : ∀ I J : Finset (ChartIndex n), I = {K.min' hK} → J = K →
      (-1 : functions n) ^ I.card • cochainComponent e I J K (y I) = -e K x := by
    rintro I J rfl rfl
    rw [h₁, LocalizedCech.component_apply _ _ _ _ (singleton_subset_iff.2 (J.min'_mem hK)),
      restrict_self, card_singleton, pow_one, neg_one_smul]
  rw [LocalizedCech.cutProduct_apply, sum_eq_single (K.min' hK)]
  · exact key _ _ hm hm'
  · intro k hk hne
    rw [h₀ _ fun h => hne ?_, map_zero, smul_zero]
    obtain ⟨v, hv⟩ := card_eq_one.1 h
    have h1 : k ∈ K.filter (· ≤ k) := mem_filter.2 ⟨hk, le_rfl⟩
    have h2 : K.min' hK ∈ K.filter (· ≤ k) := mem_filter.2 ⟨K.min'_mem hK, K.min'_le k hk⟩
    rw [hv, mem_singleton] at h1 h2
    rw [h1, h2]
  · exact fun h => absurd (K.min'_mem hK) h

/-- The component of a section that comes from the complex. -/
theorem cochainComponent_localHom {s : P.carrier →ₗ[functions n] Y.carrier}
    {σ : Module.End (functions n) P.carrier} (hI : I ⊆ K) (hJ : J ⊆ K)
    (hs : ∀ m, e J (s m) = P.toLocal J (σ m)) (x : P.Local I) :
    cochainComponent e I J K (localHom I s x) =
      LocalizedCech.restrict (fun w : ChartIndex n => chartFunction w) P.toLocal I K
        (P.localMap I σ x) := by
  refine LinearMap.congr_fun (IsLocalizedModule.ext (Submonoid.powers (coverFunction I))
    (P.toLocal I) (j := cochainComponent e I J K ∘ₗ localHom I s)
    (k := LocalizedCech.restrict (fun w : ChartIndex n => chartFunction w) P.toLocal I K ∘ₗ
      P.localMap I σ)
    (LocalizedCech.isUnit_prod_of_subset _ P.toLocal hI) ?_) x
  refine LinearMap.ext fun m => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    IsLocalizedModule.map_apply, LocalizedCech.component_apply _ _ _ _ hI, hs,
    LocalizedCech.restrict_apply _ _ hJ, LocalizedCech.localEnd_apply,
    LocalizedCech.restrict_apply _ _ hI]

theorem cochainComponent_localHom_eq_zero {s : P.carrier →ₗ[functions n] Y.carrier}
    (hI : I ⊆ K) (hs : ∀ m, e J (s m) = 0) (x : P.Local I) :
    cochainComponent e I J K (localHom I s x) = 0 := by
  refine LinearMap.congr_fun (IsLocalizedModule.ext (Submonoid.powers (coverFunction I))
    (P.toLocal I) (j := cochainComponent e I J K ∘ₗ localHom I s) (k := 0)
    (LocalizedCech.isUnit_prod_of_subset _ P.toLocal hI) ?_) x
  refine LinearMap.ext fun m => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, IsLocalizedModule.map_apply,
    LocalizedCech.component_apply _ _ _ _ hI, hs, map_zero]
  rfl

/-- The product of the cochains that come from the complex. -/
theorem cutProduct_localHom {s : P.carrier →ₗ[functions n] Y.carrier}
    {σ : Module.End (functions n) P.carrier} (h₁ : ∀ w m, e {w} (s m) = P.toLocal {w} (σ m))
    (h₀ : ∀ J, J.card ≠ 1 → ∀ m, e J (s m) = 0) (z : ∀ I, P.Local I) (hK : K.Nonempty) :
    cutProduct e (fun I => localHom I s (z I)) K =
      (-1 : functions n) ^ K.card • P.localMap K σ (z K) := by
  have hm : K.filter (K.max' hK ≤ ·) = {K.max' hK} := by
    ext v
    simp only [mem_filter, mem_singleton]
    exact ⟨fun h => le_antisymm (K.le_max' v h.1) h.2,
      fun h => by rw [h]; exact ⟨K.max'_mem hK, le_rfl⟩⟩
  have hm' : K.filter (· ≤ K.max' hK) = K := filter_true_of_mem fun v hv => K.le_max' v hv
  have key : ∀ I J : Finset (ChartIndex n), I = K → J = {K.max' hK} →
      (-1 : functions n) ^ I.card • cochainComponent e I J K (localHom I s (z I)) =
        (-1 : functions n) ^ K.card • P.localMap K σ (z K) := by
    rintro I J rfl rfl
    rw [cochainComponent_localHom subset_rfl (singleton_subset_iff.2 (I.max'_mem hK)) (h₁ _),
      restrict_self]
  rw [LocalizedCech.cutProduct_apply, sum_eq_single (K.max' hK)]
  · exact key _ _ hm' hm
  · intro k hk hne
    rw [show LocalizedCech.component (fun w : ChartIndex n => chartFunction w) P.toLocal Y.toLocal e
      (K.filter (· ≤ k)) (K.filter (k ≤ ·)) K (localHom (K.filter (· ≤ k)) s (z (K.filter (· ≤ k))))
        = 0 from cochainComponent_localHom_eq_zero (K.filter_subset _) (h₀ _ fun h => hne ?_) _,
      smul_zero]
    obtain ⟨v, hv⟩ := card_eq_one.1 h
    have h1 : k ∈ K.filter (k ≤ ·) := mem_filter.2 ⟨hk, le_rfl⟩
    have h2 : K.max' hK ∈ K.filter (k ≤ ·) := mem_filter.2 ⟨K.max'_mem hK, K.le_max' k hk⟩
    rw [hv, mem_singleton] at h1 h2
    rw [h1, h2]
  · exact fun h => absurd (K.max'_mem hK) h

end Cochains

variable (P : PeriodicComplex n)

/-- The component of a Čech cochain at a set of charts. -/
abbrev cechComponent (J : Finset (ChartIndex n)) :
    P.cechResolution.carrier →ₗ[functions n] P.Local J :=
  LinearMap.proj J ∘ₗ Submodule.subtype
    (LinearMap.ker (LinearMap.proj (R := functions n) (φ := P.Local) ∅))

theorem cutProduct_empty (y : ∀ I, P.cechResolution.Local I) :
    cutProduct P.cechComponent y ∅ = 0 := by
  rw [LocalizedCech.cutProduct_apply, sum_empty]

/-- The product on cochains of cochains. -/
def cechProduct :
    P.cechResolution.cechResolution.carrier →ₗ[functions n] P.cechResolution.carrier :=
  (cutProduct P.cechComponent ∘ₗ Submodule.subtype _).codRestrict _ fun y => P.cutProduct_empty y.1

theorem cechProduct_sign (y : P.cechResolution.cechResolution.carrier) :
    P.cechProduct (P.cechResolution.cechResolution.sign y) =
      P.cechResolution.sign (P.cechProduct y) := by
  refine Subtype.ext (funext fun K => ?_)
  show cutProduct P.cechComponent (P.cechResolution.augmentedSign y.1) K =
    P.augmentedSign (cutProduct P.cechComponent y.1) K
  rw [augmentedSign_apply, show P.cechResolution.augmentedSign y.1 = fun I =>
    (-1 : ℂ) ^ (I.card + 1) • P.cechResolution.localMap I P.cechResolution.sign (y.1 I) from
      funext fun I => augmentedSign_apply _ _ _]
  exact cutProduct_sign (e := P.cechComponent)
    (fun J _ (x : P.CechCochain) => P.augmentedSign_apply x.1 J) y.1

theorem cechProduct_rep (h : EquivGroup Unit n 1) (y : P.cechResolution.cechResolution.carrier) :
    P.cechProduct (P.cechResolution.cechResolution.rep h y) =
      P.cechResolution.rep h (P.cechProduct y) :=
  Subtype.ext (funext fun _ => cutProduct_rep (fun _ _ _ => rfl) y.1)

theorem cechProduct_differential (y : P.cechResolution.cechResolution.carrier) :
    P.cechProduct (P.cechResolution.cechResolution.differential y) =
      -P.cechResolution.differential (P.cechProduct y) :=
  Subtype.ext <| LocalizedCech.cutProduct_differential (fun w : ChartIndex n => chartFunction w)
    P.toLocal P.cechResolution.toLocal (e := P.cechComponent)
    (fun J _ (x : P.CechCochain) => LocalizedCech.differential_apply _ _ _ x.1 J)
    (LinearMap.ext fun (x : P.CechCochain) => (x.2 : x.1 ∅ = 0)) y.2

/-- **The product of the Čech resolution with itself**, a map of periodic complexes. -/
def cechRetraction : P.cechResolution.cechResolution ⟶ P.cechResolution where
  linear := -P.cechProduct ∘ₗ P.cechResolution.cechResolution.sign
  map_rep h y := by
    show -P.cechProduct (P.cechResolution.cechResolution.sign _) = P.cechResolution.rep h (-_)
    rw [P.cechResolution.cechResolution.sign_rep, cechProduct_rep, map_neg]
    rfl
  map_sign y := by
    show -P.cechProduct (P.cechResolution.cechResolution.sign _) = P.cechResolution.sign (-_)
    rw [cechProduct_sign, map_neg]
    rfl
  map_differential y := by
    show -P.cechProduct (P.cechResolution.cechResolution.sign _) =
      P.cechResolution.differential (-P.cechProduct (P.cechResolution.cechResolution.sign y))
    rw [P.cechResolution.cechResolution.sign_differential, map_neg, neg_neg,
      cechProduct_differential, map_neg]

theorem restrictToCharts_singleton (w : ChartIndex n) (m : P.carrier) :
    P.restrictToCharts m {w} = P.toLocal {w} m := by
  rw [restrictToCharts_apply, Pi.sub_apply, augmentedDifferential_apply,
    augmentation_of_ne P (singleton_ne_empty w), augmentation_of_ne P (singleton_ne_empty w),
    map_zero, smul_zero, zero_add, sub_zero, sum_singleton, filter_singleton, if_neg (lt_irrefl w),
    card_empty, pow_zero, one_smul]
  have h : ∀ I : Finset (ChartIndex n), I = ∅ →
      P.restriction I {w} (P.augmentation m I) = P.toLocal {w} m := by
    rintro I rfl
    show LocalizedCech.restrict (fun w : ChartIndex n => chartFunction w) P.toLocal ∅ {w}
      (P.augmentation m ∅) = _
    rw [augmentation_empty, LocalizedCech.restrict_apply _ _ (empty_subset _)]
  exact h _ (by simp)

theorem restrictToCharts_of_card_ne_one {J : Finset (ChartIndex n)} (hJ : J.card ≠ 1)
    (m : P.carrier) : P.restrictToCharts m J = 0 := by
  by_cases h : J = ∅
  · rw [h, restrictToCharts_empty]
  rw [restrictToCharts_apply, Pi.sub_apply, augmentedDifferential_apply, augmentation_of_ne P h,
    augmentation_of_ne P h, map_zero, smul_zero, zero_add, sub_zero]
  refine sum_eq_zero fun i hi => ?_
  rw [augmentation_of_ne P fun h' => hJ ?_, map_zero, smul_zero]
  rw [← card_erase_add_one hi, h', card_empty]

/-- **The product is a retraction** of the map from the Čech resolution to its Čech resolution. -/
theorem toCech_cechRetraction : P.cechResolution.toCech ≫ P.cechRetraction = 𝟙 _ := by
  refine Hom.ext (LinearMap.ext fun x => Subtype.ext (funext fun K => ?_))
  show -(cutProduct P.cechComponent (P.cechResolution.augmentedSign
    (P.cechResolution.restrictToCharts (P.cechResolution.sign x))) K) = x.1 K
  rcases K.eq_empty_or_nonempty with rfl | hK
  · rw [cutProduct_empty, neg_zero]
    exact (show x.1 ∅ = 0 from x.2).symm
  rw [cutProduct_unit (e := P.cechComponent) (x := x) (fun w => ?_) (fun I hI => ?_) hK, neg_neg]
  · rfl
  · rw [augmentedSign_apply, restrictToCharts_singleton, LocalizedCech.localEnd_apply,
      P.cechResolution.sign_sign, card_singleton]
    norm_num
  · rw [augmentedSign_apply, restrictToCharts_of_card_ne_one _ hI, map_zero, smul_zero]

/-- **The product is a retraction** of the map of Čech resolutions that the map to the Čech
resolution induces. -/
theorem cechRetraction_localHom {x : P.cechResolution.carrier}
    {y : P.cechResolution.cechResolution.carrier}
    (hy : ∀ I, y.1 I = localHom I P.toCech.linear (x.1 I)) : P.cechRetraction.linear y = x := by
  refine Subtype.ext (funext fun K => ?_)
  show -(cutProduct P.cechComponent (P.cechResolution.augmentedSign y.1) K) = x.1 K
  rcases K.eq_empty_or_nonempty with rfl | hK
  · rw [cutProduct_empty, neg_zero]
    exact (show x.1 ∅ = 0 from x.2).symm
  have h : P.cechResolution.augmentedSign y.1 =
      fun I => localHom I P.toCech.linear (P.augmentedSign x.1 I) := funext fun I => by
    rw [augmentedSign_apply, augmentedSign_apply, hy, LinearMap.map_smul_of_tower]
    refine congrArg _ ((localHom_comp I _ _ _).symm.trans ?_)
    rw [show P.cechResolution.sign ∘ₗ P.toCech.linear = P.toCech.linear ∘ₗ P.sign from
      (LinearMap.ext P.toCech.map_sign).symm]
    exact localHom_comp I _ _ _
  have hs : ∀ v : P.Local K, -((-1 : functions n) ^ K.card • v) = (-1 : ℂ) ^ (K.card + 1) • v :=
    fun v => by rw [neg_one_pow_smul, pow_succ, mul_neg_one, neg_smul]
  rw [h, cutProduct_localHom (e := P.cechComponent) (σ := P.sign)
    (fun w m => P.restrictToCharts_singleton w _)
    (fun J hJ m => P.restrictToCharts_of_card_ne_one hJ _) _ hK, hs, ← augmentedSign_apply,
    augmentedSign_augmentedSign]

end OblomkovRozansky.PeriodicComplex
