import Canon.AlgebraicTopology.StableHomotopy.EquivariantThom
import Canon.Lemmas.AlgebraicTopology.Bordism.StableGrassmannian
import Canon.Lemmas.Topology.CollapsedSubset
import Canon.Lemmas.Topology.GrassmannianTransport
import Canon.Lemmas.Topology.RealInfinityNorm

/-!
# Deformations in equivariant Thom spectra

A point of the `n`-th space of the equivariant Thom spectrum of a map `W : B → BO` and a principal
bundle is given by a point of the bundle, a path in `BO` from its value under `W` to a plane in
`BO(n)`, and a vector of this plane. When the paths of a compact family of such points run in
`BO(n)`, they can be shortened to constant paths, the vectors being carried along the planes of the
path.

## Main definitions

* `VirtualBundleTower.PrincipalPullback.path`, `plane`, `point`: the components of a point.
* `VirtualBundleTower.thomMk`, `thomPoint`: the point of the Thom space given by a vector.

## Main statements

* `VirtualBundleTower.exists_deformation`: the deformation of a compact family.
-/

open Topology Grassmannian RealInfinity StableGrassmannian
open scoped RealInfinity unitInterval

noncomputable section

namespace VirtualBundleTower

variable {B : Type} [TopologicalSpace B] {W : C(B, StableGrassmannian)}
  {G : Type} [Group G] [TopologicalSpace G] {P : PrincipalBundle.{0} G B} {n : ℕ}

namespace PrincipalPullback

/-- The path in `BO` of a point of `X_n`. -/
abbrev path (ξ : PrincipalPullback W P n) : C(I, StableGrassmannian) := ξ.1.1.1.1

/-- The plane of a point of `X_n`. -/
abbrev plane (ξ : PrincipalPullback W P n) : BO n := ξ.1.1.1.2.2

/-- The point of the principal bundle below a point of `X_n`. -/
abbrev point (ξ : PrincipalPullback W P n) : P.E := ξ.1.2

/-- A point of `X_n` from its three components. -/
def mk (p : P.E) (γ : C(I, StableGrassmannian)) (L : BO n) (h₀ : γ 0 = W (P.proj p))
    (h₁ : γ 1 = ofBO n L) : PrincipalPullback W P n :=
  ⟨(⟨(γ, P.proj p, L), h₀, h₁⟩, p), rfl⟩

theorem path_zero (ξ : PrincipalPullback W P n) : ξ.path 0 = W (P.proj ξ.point) :=
  ξ.1.1.2.1.trans (congrArg W ξ.2)

theorem path_one (ξ : PrincipalPullback W P n) : ξ.path 1 = ofBO n ξ.plane := ξ.1.1.2.2

theorem ext {ξ ξ' : PrincipalPullback W P n} (hp : ξ.point = ξ'.point) (hγ : ξ.path = ξ'.path)
    (hL : ξ.plane = ξ'.plane) : ξ = ξ' :=
  Subtype.ext (Prod.ext (Subtype.ext (Prod.ext hγ (Prod.ext
    (ξ.2.trans ((congrArg P.proj hp).trans ξ'.2.symm)) hL))) hp)

end PrincipalPullback

open PrincipalPullback

/-- The class of a point of the disc bundle. -/
def thomMk (d : disc W P n) : ThomSpaceAt W P n := Quot.mk _ (.inl d)

/-- The point at infinity. -/
def thomBase : ThomSpaceAt W P n := Quot.mk _ (.inr ())

theorem supNorm_le_one (d : disc W P n) : supNorm d.1.2 ≤ 1 := supNorm_le_iff.2 d.2.2

theorem supNorm_eq_one_iff (d : disc W P n) : supNorm d.1.2 = 1 ↔ ∃ i, |d.1.2 i| = 1 := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := exists_abs_eq_supNorm d.1.2
    exact ⟨i, hi.trans h⟩
  · rintro ⟨i, hi⟩
    exact le_antisymm (supNorm_le_one d) (hi ▸ abs_le_supNorm _ i)

theorem thomMk_eq_thomBase_iff {d : disc W P n} : thomMk d = thomBase ↔ supNorm d.1.2 = 1 :=
  CollapsedSubset.mk_inl_eq_mk_inr_iff.trans (supNorm_eq_one_iff d).symm

theorem thomMk_eq_thomMk_iff {d d' : disc W P n} (h : supNorm d.1.2 < 1) :
    thomMk d = thomMk d' ↔ d = d' :=
  CollapsedSubset.mk_inl_eq_mk_inl_iff fun h' => h.ne ((supNorm_eq_one_iff d).2 h')

/-- Every point is at infinity or comes from the disc bundle. -/
theorem thomInduction {motive : ThomSpaceAt W P n → Prop} (hd : ∀ d, motive (thomMk d))
    (hb : motive thomBase) (z) : motive z :=
  Quot.ind (Sum.rec hd fun _ => hb) z

/-- The norm of the vector of a point of the Thom space. -/
def thomNorm : C(ThomSpaceAt W P n, ℝ) where
  toFun := Quot.lift (Sum.elim (fun d => supNorm d.1.2) fun _ => 1) (by
    rintro _ _ ⟨d, rfl, rfl, hd⟩
    exact (supNorm_eq_one_iff d).2 hd)
  continuous_toFun := continuous_quot_lift _ (continuous_sum_dom.2
    ⟨continuous_supNorm.comp (continuous_snd.comp continuous_subtype_val), continuous_const⟩)

theorem thomNorm_thomMk (d : disc W P n) : thomNorm (thomMk d) = supNorm d.1.2 := rfl

theorem thomNorm_thomBase : thomNorm (thomBase : ThomSpaceAt W P n) = 1 := rfl

/-- The point of the Thom space given by a vector of any length: at infinity outside the unit
ball. -/
def thomPoint (ξ : PrincipalPullback W P n) (v : RealInfinity) (hv : v ∈ ξ.plane.1) :
    ThomSpaceAt W P n :=
  thomMk ⟨(ξ, clamp v), Submodule.smul_mem _ _ hv,
    supNorm_le_iff.1 ((supNorm_clamp v).trans_le (min_le_left _ _))⟩

theorem thomPoint_of_le {ξ : PrincipalPullback W P n} {v : RealInfinity} (hv : v ∈ ξ.plane.1)
    (h : supNorm v ≤ 1) : thomPoint ξ v hv = thomMk ⟨(ξ, v), hv, supNorm_le_iff.1 h⟩ :=
  congrArg thomMk (Subtype.ext (Prod.ext rfl (clamp_of_le h)))

theorem thomPoint_eq_thomBase {ξ : PrincipalPullback W P n} {v : RealInfinity}
    (hv : v ∈ ξ.plane.1) (h : 1 ≤ supNorm v) : thomPoint ξ v hv = thomBase :=
  thomMk_eq_thomBase_iff.2 ((supNorm_clamp v).trans (min_eq_left h))

theorem continuous_thomPoint {Q : Type*} [TopologicalSpace Q] {ξ : Q → PrincipalPullback W P n}
    {v : Q → RealInfinity} (hξ : Continuous ξ) (hv : Continuous v)
    (h : ∀ q, v q ∈ (ξ q).plane.1) : Continuous fun q => thomPoint (ξ q) (v q) (h q) :=
  continuous_quot_mk.comp (continuous_inl.comp
    ((hξ.prodMk (continuous_clamp.comp hv)).subtype_mk _))

/-- A map to the Thom space that stays away from infinity lifts to the disc bundle. -/
theorem exists_lift_disc {K : Type*} [TopologicalSpace K] (γ : C(K, ThomSpaceAt W P n))
    (hγ : ∀ q, thomNorm (γ q) < 1) : ∃ δ : C(K, disc W P n), ∀ q, thomMk (δ q) = γ q := by
  have h (q : K) : ∃ d : {d : disc W P n // ¬ ∃ i, |d.1.2 i| = 1}, thomMk d.1 = γ q := by
    have hq := hγ q
    induction h : γ q using thomInduction with
    | hd d => exact ⟨⟨d, fun h' => ((supNorm_eq_one_iff d).2 h').not_lt (by rwa [h] at hq)⟩, rfl⟩
    | hb => rw [h] at hq; exact (lt_irrefl _ hq).elim
  choose δ hδ using h
  have hc : IsClosed {d : disc W P n | ∃ i, |d.1.2 i| = 1} := by
    simp_rw [← supNorm_eq_one_iff]
    exact isClosed_eq (continuous_supNorm.comp (continuous_snd.comp continuous_subtype_val))
      continuous_const
  refine ⟨⟨fun q => (δ q).1, continuous_subtype_val.comp
    ((CollapsedSubset.isOpenEmbedding_mk_inl hc).isEmbedding.continuous_iff.2 ?_)⟩, hδ⟩
  exact γ.continuous.congr fun q => (hδ q).symm

/-- The multiplication of the vectors by `1 + s`. -/
def thomScale : C(I × ThomSpaceAt W P n, ThomSpaceAt W P n) where
  toFun p := Quot.lift (Sum.elim (fun d : disc W P n => thomPoint d.1.1 ((1 + (p.1 : ℝ)) • d.1.2)
    (Submodule.smul_mem _ _ d.2.1)) fun _ => thomBase) (by
      rintro _ _ ⟨d, rfl, rfl, hd⟩
      refine thomPoint_eq_thomBase (Submodule.smul_mem _ _ d.2.1) ?_
      rw [supNorm_smul, (supNorm_eq_one_iff d).2 hd, mul_one]
      exact (by linarith [p.1.2.1] : (1 : ℝ) ≤ 1 + p.1).trans (le_abs_self _)) p.2
  continuous_toFun := isQuotientMap_quot_mk.continuous_lift_prod_right <| by
    have hd : Continuous fun p : I × disc W P n => p.2.1 := by fun_prop
    have hc : Continuous fun x : (I × disc W P n) ⊕ (I × Unit) => Sum.elim
        (fun p => thomPoint p.2.1.1 ((1 + (p.1 : ℝ)) • p.2.1.2) (Submodule.smul_mem _ _ p.2.2.1))
        (fun _ => thomBase) x :=
      continuous_sum_dom.2 ⟨continuous_thomPoint hd.fst
        ((by fun_prop : Continuous fun p : I × disc W P n => 1 + (p.1 : ℝ)).smul hd.snd)
          fun p => Submodule.smul_mem _ _ p.2.2.1, continuous_const⟩
    refine (hc.comp Homeomorph.prodSumDistrib.continuous).congr ?_
    rintro ⟨t, a | a⟩ <;> rfl

theorem thomScale_thomMk (s : I) (d : disc W P n) : thomScale (s, thomMk d) =
    thomPoint d.1.1 ((1 + (s : ℝ)) • d.1.2) (Submodule.smul_mem _ _ d.2.1) := rfl

theorem thomScale_thomBase (s : I) : thomScale (s, (thomBase : ThomSpaceAt W P n)) = thomBase := rfl

theorem thomPoint_congr {ξ ξ' : PrincipalPullback W P n} {v v' : RealInfinity}
    {hv : v ∈ ξ.plane.1} {hv' : v' ∈ ξ'.plane.1} (hξ : ξ = ξ') (h : v = v') :
    thomPoint ξ v hv = thomPoint ξ' v' hv' := by
  subst hξ h
  rfl

theorem thomScale_one_eq_thomBase {z : ThomSpaceAt W P n} (hz : 1 / 2 ≤ thomNorm z) :
    thomScale (1, z) = thomBase := by
  induction z using thomInduction with
  | hd d =>
    refine thomPoint_eq_thomBase (Submodule.smul_mem _ _ d.2.1) ?_
    rw [thomNorm_thomMk] at hz
    rw [supNorm_smul]
    norm_num
    linarith
  | hb => rfl

/-- **Shortening the paths.** A compact family of points of the Thom space, whose paths run in
`BO(n)` except far from the zero section, is deformed, after stretching the vectors, by running the
paths up to the time `1 - t` only. -/
theorem exists_deformation {Q : Type} [TopologicalSpace Q] [CompactSpace Q] [T2Space Q]
    (γ : C(Q, ThomSpaceAt W P n)) (hγ : ∀ q d, thomMk d = γ q → supNorm d.1.2 ≤ 1 / 2 →
      ∀ s, d.1.1.path s ∈ Set.range (ofBO n)) :
    ∃ D : C(I × Q, ThomSpaceAt W P n), (∀ q, D (0, q) = thomScale (1, γ q)) ∧
      (∀ t q, γ q = thomBase → D (t, q) = thomBase) ∧
      ∀ t q d', thomMk d' = D (t, q) → supNorm d'.1.2 < 1 → ∃ d, thomMk d = γ q ∧
        supNorm d.1.2 ≤ 1 / 2 ∧ d'.1.1.point = d.1.1.point ∧
          ∀ s, d'.1.1.path s = d.1.1.path (s * unitInterval.symm t) := by
  classical
  let K := {q // thomNorm (γ q) ≤ 1 / 2}
  have hK : IsClosed {q | thomNorm (γ q) ≤ 1 / 2} := isClosed_le (by fun_prop) continuous_const
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  obtain ⟨δ, hδ⟩ := exists_lift_disc (γ.restrict {q | thomNorm (γ q) ≤ 1 / 2})
    fun q => q.2.trans_lt (by norm_num)
  have hδ' (q : K) : supNorm (δ q).1.2 ≤ 1 / 2 := by
    rw [← thomNorm_thomMk, hδ]
    exact q.2
  -- the paths, cut off at the time `1 - t`
  let Γ : C(K × I, C(I, StableGrassmannian)) := ContinuousMap.curry
    ⟨fun p : (K × I) × I => (δ p.1.1).1.1.path (p.2 * unitInterval.symm p.1.2), by fun_prop⟩
  choose L hL using fun p : K × I => hγ p.1.1 (δ p.1) (hδ p.1) (hδ' p.1) (unitInterval.symm p.2)
  have hLc : Continuous L := (isClosedEmbedding_ofBO n).isEmbedding.continuous_iff.2
    ((by fun_prop : Continuous fun p : K × I => Γ p 1).congr fun p => by
      rw [Function.comp_apply, hL]
      exact congrArg _ (one_mul _))
  have hL₀ (q : K) : L (q, 0) = (δ q).1.1.plane :=
    (isClosedEmbedding_ofBO n).injective ((hL (q, 0)).trans
      ((congrArg _ unitInterval.symm_zero).trans (δ q).1.1.path_one))
  -- the vectors
  have hv : Continuous fun q : K => (δ q).1.2 := by fun_prop
  obtain ⟨w, hw₀, hwL, hw⟩ := BO.exists_lift_vector ⟨L, hLc⟩ ⟨_, hv⟩
    fun q => by simpa only [ContinuousMap.coe_mk, hL₀] using (δ q).2.1
  have hwS (q : K) (hq : supNorm (δ q).1.2 = 1 / 2) (t : I) : w (q, t) ≠ 0 :=
    hw q t fun h => by
      rw [show (δ q).1.2 = 0 from h, supNorm_zero] at hq
      norm_num at hq
  let r (p : K × I) : ℝ := supNorm (w p) + (1 / 2 - supNorm (δ p.1).1.2)
  have hr (p : K × I) : 0 < r p := by
    have h₁ := supNorm_nonneg (w p)
    have h₂ := hδ' p.1
    refine lt_of_le_of_ne (by simp only [r]; linarith) fun h => ?_
    have h₃ : supNorm (w p) = 0 := by simp only [r] at h; linarith
    exact supNorm_ne_zero (hwS p.1 (show _ = _ by simp only [r] at h; linarith) p.2) h₃
  have hrc : Continuous r := by fun_prop
  have hm (p : K × I) : (r p)⁻¹ • w p ∈ (L p).1 := Submodule.smul_mem _ _ (hwL p)
  let ξ (p : K × I) : PrincipalPullback W P n := .mk (δ p.1).1.1.point (Γ p) (L p)
    ((congrArg _ (zero_mul _)).trans (δ p.1).1.1.path_zero)
    ((congrArg _ (one_mul _)).trans (hL p).symm)
  have hξ : Continuous ξ := by
    have hp : Continuous fun p : K × I => P.proj (δ p.1).1.1.point :=
      (by fun_prop : Continuous fun p : K × I => (δ p.1).1.1.1.1.1.2.1).congr
        fun p => (δ p.1).1.1.2
    exact Continuous.subtype_mk ((Continuous.subtype_mk (Γ.continuous.prodMk
      (hp.prodMk hLc)) _).prodMk (by fun_prop)) _
  let F (p : K × I) : ThomSpaceAt W P n := thomPoint (ξ p) ((r p)⁻¹ • w p) (hm p)
  have hF : Continuous F :=
    continuous_thomPoint hξ ((hrc.inv₀ fun p => (hr p).ne').smul w.continuous) hm
  let D (p : I × Q) : ThomSpaceAt W P n :=
    if h : thomNorm (γ p.2) ≤ 1 / 2 then F (⟨p.2, h⟩, p.1) else thomBase
  have hDK {t : I} {q : Q} (h : thomNorm (γ q) ≤ 1 / 2) : D (t, q) = F (⟨q, h⟩, t) := dif_pos h
  have hDb {t : I} {q : Q} (h : ¬ thomNorm (γ q) ≤ 1 / 2) : D (t, q) = thomBase := dif_neg h
  have hD : Continuous D := by
    have hγc : Continuous fun p : I × Q => thomNorm (γ p.2) := by fun_prop
    have h₁ : ContinuousOn D {p | thomNorm (γ p.2) ≤ 1 / 2} := by
      refine continuousOn_iff_continuous_domRestrict.2 ?_
      refine (hF.comp (((continuous_snd.comp continuous_subtype_val).subtype_mk
        fun p : {p : I × Q | thomNorm (γ p.2) ≤ 1 / 2} => p.2).prodMk
          (continuous_fst.comp continuous_subtype_val))).congr fun p => (hDK p.2).symm
    have h₂ : ContinuousOn D {p | 1 / 2 ≤ thomNorm (γ p.2)} := by
      refine (continuousOn_const (c := thomBase)).congr fun p hp => ?_
      by_cases h : thomNorm (γ p.2) ≤ 1 / 2
      · refine (hDK h).trans (thomPoint_eq_thomBase _ ?_)
        have hq : supNorm (δ ⟨p.2, h⟩).1.2 = 1 / 2 := by
          rw [← thomNorm_thomMk, hδ]
          exact le_antisymm h hp
        have h₃ := supNorm_ne_zero (hwS _ hq p.1)
        simp only [r, supNorm_smul, hq, sub_self, add_zero]
        rw [abs_of_nonneg (inv_nonneg.2 (supNorm_nonneg _)), inv_mul_cancel₀ h₃]
      · exact hDb h
    exact continuousOn_univ.1 ((h₁.union_of_isClosed h₂ (isClosed_le hγc continuous_const)
      (isClosed_le continuous_const hγc)).mono fun p _ => le_total (thomNorm (γ p.2)) (1 / 2))
  refine ⟨⟨D, hD⟩, fun q => ?_, fun t q hq => hDb ?_, fun t q d' hd' h => ?_⟩
  · by_cases h : thomNorm (γ q) ≤ 1 / 2
    · refine (hDK h).trans ?_
      rw [← show thomMk (δ ⟨q, h⟩) = γ q from hδ ⟨q, h⟩, thomScale_thomMk]
      refine thomPoint_congr (PrincipalPullback.ext rfl (ContinuousMap.ext fun s => ?_)
        (hL₀ ⟨q, h⟩)) ?_
      · exact congrArg _ ((congrArg _ unitInterval.symm_zero).trans (mul_one s))
      · have h₁ : w (⟨q, h⟩, 0) = (δ ⟨q, h⟩).1.2 := hw₀ _
        simp only [r, h₁]
        norm_num
    · refine (hDb h).trans (thomScale_one_eq_thomBase (le_of_not_ge h)).symm
  · rw [hq, thomNorm_thomBase]
    norm_num
  · by_cases hq : thomNorm (γ q) ≤ 1 / 2
    · obtain rfl := (thomMk_eq_thomMk_iff h).1 (hd'.trans (hDK hq))
      exact ⟨δ ⟨q, hq⟩, hδ ⟨q, hq⟩, hδ' _, rfl, fun s => rfl⟩
    · exact (h.ne (thomMk_eq_thomBase_iff.1 (hd'.trans (hDb hq)))).elim

theorem thomScale_zero (z : ThomSpaceAt W P n) : thomScale (0, z) = z := by
  induction z using thomInduction with
  | hd d =>
    rw [thomScale_thomMk, thomPoint_of_le]
    · exact congrArg thomMk (Subtype.ext (Prod.ext rfl (by simp)))
    · simpa using supNorm_le_one d
  | hb => rfl

end VirtualBundleTower
