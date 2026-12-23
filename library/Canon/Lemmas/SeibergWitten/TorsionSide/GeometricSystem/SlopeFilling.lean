/-
Fillings along the slope on which a class vanishes.
-/
import Canon.Lemmas.Manifold.PeriodLift
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Capping
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Classes
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.SurgeryDrilling

/-!
# Fillings which a class survives

A class which is non-zero on an end torus vanishes on one slope of it.  In coordinates in which
this slope is the meridian, the map to the circle of the class is a power of the longitudinal
angle far out on the end, so it extends over the solid torus which caps the end.

## Main definitions

* `SeibergWitten.TorsionSide.TorusFilling.IsSlopeStandard`: fillings along a slope.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.exists_filling_apply_core_ne_zero`
-/

open scoped Manifold ContDiff Topology
open Set SingularHomology AlgebraicTopology Filter

noncomputable section

namespace SeibergWitten.TorsionSide

/-- Two classes of one map to the circle are equal. -/
private theorem windingHom_eq {X : Type} [TopologicalSpace X] {F : X → ℂ}
    {α β : integralH1 X →+ ℤ} (hα : IsWindingHom F α) (hβ : IsWindingHom F β) : α = β := by
  refine sub_eq_zero.1 ((isWindingHom_div hα hβ).eq_zero_of_forall_eq fun x y => ?_)
  have hne : ∀ z, F z ≠ 0 := fun z h => by
    have h1 := hα.2.1 z
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  rw [div_self (hne x), div_self (hne y)]

/-- An integral monomial in two angles is a power of the first in suitable coordinates. -/
private theorem exists_slope (m n : ℤ) : ∃ (p q r s : ℤ) (h : s * p - q * r = 1) (g : ℤ),
    ∀ a b, ((slopeDiffeomorph p q r s h (a, b)).1 : Circle) ^ m *
      (slopeDiffeomorph p q r s h (a, b)).2 ^ n = a ^ g := by
  obtain ⟨g, m', n', s, r, hm, hn, hsr⟩ :
      ∃ g m' n' s r : ℤ, m = g * m' ∧ n = g * n' ∧ s * m' + r * n' = 1 := by
    by_cases h : m = 0 ∧ n = 0
    · exact ⟨0, 1, 0, 1, 0, by simp [h.1], by simp [h.2], by simp⟩
    · obtain ⟨k, m', n', hk, hco, hm, hn⟩ := Int.exists_gcd_one' (m := m) (n := n)
        (Int.gcd_pos_iff.2 (not_and_or.1 h))
      obtain ⟨s, r, hsr⟩ := Int.isCoprime_iff_gcd_eq_one.2 hco
      exact ⟨k, m', n', s, r, by rw [hm, mul_comm], by rw [hn, mul_comm], hsr⟩
  refine ⟨m', -n', r, s, by linarith, g, fun a b => ?_⟩
  show (a ^ s * b ^ (-n')) ^ m * (a ^ r * b ^ m') ^ n = a ^ g
  rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_mul_mul_comm,
    ← zpow_add, ← zpow_add, show s * m + r * n = g by rw [hm, hn]; linear_combination g * hsr,
    show -n' * m + m' * n = 0 by rw [hm, hn]; ring, zpow_zero, mul_one]

namespace TorusFilling

/-- A filling is along a slope when the filled end, in coordinates changed by an integral matrix of
determinant one, is read in the polar coordinates around the core of its solid torus. -/
def IsSlopeStandard {E M : TorusManifold} (f : TorusFilling E M) : Prop :=
  ∃ (p q r s : ℤ) (h : s * p - q * r = 1), ∀ x : Torus × ℝ,
    f.incl (E.torusEnd f.slot (slopeDiffeomorph p q r s h x.1, x.2)) =
      f.solidTorus (coreCoordinates x)

/-- A filling in changed coordinates of the filled end is a filling. -/
private theorem exists_of_reparam {E M : TorusManifold} {i : Fin E.numEnds}
    {φ : Fin E.numEnds → TorusDiffeomorph} (hφ : ∀ k ≠ i, ∀ q, φ k q = q)
    (f : TorusFilling (E.reparam φ) M) (hf : f.slot = i) :
    ∃ f' : TorusFilling E M, f'.slot = i ∧ f'.incl = f.incl ∧ f'.solidTorus = f.solidTorus := by
  refine ⟨
    { incl := f.incl
      isOpenEmbedding_incl := f.isOpenEmbedding_incl
      isLocalDiffeomorph_incl := f.isLocalDiffeomorph_incl
      preserves_incl := f.preserves_incl
      slot := f.slot
      endEquiv := f.endEquiv
      incl_torusEnd := fun k p => ?_
      solidTorus := f.solidTorus
      isOpenEmbedding_solidTorus := f.isOpenEmbedding_solidTorus
      isLocalDiffeomorph_solidTorus := f.isLocalDiffeomorph_solidTorus
      range_union := f.range_union
      range_inter := f.range_inter.trans ?_
      image_compl_core := f.image_compl_core }, hf, rfl, rfl⟩
  · refine Eq.trans ?_ (f.incl_torusEnd k p)
    show _ = f.incl (E.torusEnd k.1 (φ k.1 p.1, p.2))
    rw [hφ k.1 (hf ▸ k.2)]
    rfl
  · refine congrArg _ (Subset.antisymm ?_ ?_)
    · rintro _ ⟨p, rfl⟩
      exact ⟨(φ f.slot p.1, p.2), rfl⟩
    · rintro _ ⟨p, rfl⟩
      refine ⟨((φ f.slot).symm p.1, p.2), ?_⟩
      show E.torusEnd f.slot (φ f.slot ((φ f.slot).symm p.1), p.2) = _
      rw [Diffeomorph.apply_symm_apply]

end TorusFilling

namespace TorusManifold

/-- **A class survives a filling.**  A class which is non-zero on an end torus comes from a
filling of that end, where it is non-zero on the core. -/
theorem exists_filling_apply_core_ne_zero (E : TorusManifold) (i : Fin E.numEnds)
    (α : E.H →+ ℤ)
    (hα : ∃ c : integralH1 Torus, α (E.classMap (integralH1.map (E.torus i) c)) ≠ 0) :
    ∃ (M : TorusManifold) (f : TorusFilling E M) (β : M.H →+ ℤ),
      f.slot = i ∧ f.IsSlopeStandard ∧ β.comp f.inclH = α ∧ β f.core ≠ 0 := by
  classical
  obtain ⟨F, hFs, hw, hF⟩ := E.exists_isWindingHom_monomial α
  obtain ⟨m, n, hmn⟩ := hF i
  obtain ⟨p₁, q₁, r₁, s₁, hdet, g, hφ⟩ := exists_slope m n
  set φ := slopeDiffeomorph p₁ q₁ r₁ s₁ hdet with hφdef
  let Φ : Fin E.numEnds → TorusDiffeomorph :=
    Function.update (fun _ => Diffeomorph.refl _ _ _) i φ
  have hFe : ∀ p : Torus × ℝ, 1 ≤ p.2 →
      F ((E.reparam Φ).torusEnd i p) = ((p.1.1 ^ g : Circle) : ℂ) := fun p hp => by
    show F (E.torusEnd i (Φ i p.1, p.2)) = _
    rw [hmn (Φ i p.1, p.2) (zero_le_one.trans hp)]
    simp only [Φ, Function.update_self]
    rw [← hφ p.1.1 p.1.2, Circle.coe_mul, Circle.coe_zpow, Circle.coe_zpow]
  obtain ⟨M, T, d, hd⟩ := (E.reparam Φ).exists_drilling_end i
  let f₀ := d.filling (Drilling.refl T.tail)
  have hincl : ∀ x, f₀.incl x = d.incl x := fun x => d.incl_step (Drilling.refl T.tail) x
  obtain ⟨f, hslot, hfincl, hsolid⟩ := TorusFilling.exists_of_reparam (E := E) (φ := Φ)
    (fun k hk q => by simp [Φ, Function.update_of_ne hk]) f₀ hd
  have hstd : f.IsSlopeStandard := by
    refine ⟨p₁, q₁, r₁, s₁, hdet, fun x => ?_⟩
    rw [hfincl, hsolid, hslot, ← hφdef]
    have h := (d.incl_torusEnd (Sum.inl 0) x)
    rw [hd] at h
    refine (hincl _).trans ?_
    refine Eq.trans ?_ (h.trans ?_)
    · show _ = d.incl (E.torusEnd i (Φ i x.1, x.2))
      simp only [Φ, Function.update_self]
    · exact ((Drilling.refl T.tail).incl_firstTube _).symm
  -- the extended map
  let G : M.carrier → ℂ := fun z =>
    if h : ∃ x, d.incl x = z then F h.choose
    else ((Function.invFun (T.tube 0) z).1 ^ g : Circle)
  have hGincl : ∀ x, G (d.incl x) = F x := fun x => by
    have h : ∃ x', d.incl x' = d.incl x := ⟨x, rfl⟩
    simp only [G, dif_pos h]
    exact congrArg F (d.isOpenEmbedding_incl.injective h.choose_spec)
  have hGtube : ∀ q : Circle × ℂ, ‖q.2‖ < Real.exp (-1) →
      G (T.tube 0 q) = ((q.1 ^ g : Circle) : ℂ) := fun q hq => by
    by_cases hq0 : q.2 = 0
    · have h : ¬∃ x, d.incl x = T.tube 0 q := fun ⟨x, hx⟩ =>
        d.range_incl.le ⟨x, hx⟩ ((T.tube_mem_coreSet_iff 0 q).2 hq0)
      simp only [G, dif_neg h]
      rw [Function.leftInverse_invFun (T.isOpenEmbedding_tube 0).injective q]
    · obtain ⟨p, rfl⟩ := range_coreCoordinates.ge hq0
      rw [norm_snd_coreCoordinates, Real.exp_lt_exp, neg_lt_neg_iff] at hq
      rw [show T.tube 0 (coreCoordinates p) =
        d.incl ((E.reparam Φ).torusEnd (d.endEquiv (Sum.inl 0)) p) from
          (d.incl_torusEnd (Sum.inl 0) p).symm, hGincl, hd, hFe p hq.le]
      rfl
  have hG : Continuous G := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ T.coreSet
    · obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 hz
      obtain rfl : k = 0 := Subsingleton.elim _ _
      rw [← (T.isOpenEmbedding_tube 0).continuousAt_iff]
      have hpow : Continuous fun q : Circle × ℂ => ((q.1 ^ g : Circle) : ℂ) :=
        Continuous.comp (g := fun a : Circle => (a : ℂ)) continuous_subtype_val
          (continuous_fst.zpow g)
      refine hpow.continuousAt.congr ?_
      filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds
        (show ‖q.2‖ < Real.exp (-1) by
          rw [show q.2 = 0 from hq, norm_zero]
          exact Real.exp_pos _)] with q' hq'
      exact (hGtube q' hq').symm
    · obtain ⟨x, rfl⟩ := d.range_incl.ge hz
      rw [← d.isOpenEmbedding_incl.continuousAt_iff, show G ∘ d.incl = F from funext hGincl]
      exact hFs.continuous.continuousAt
  have hG1 : ∀ z, ‖G z‖ = 1 := fun z => by
    simp only [G]
    split_ifs
    exacts [hw.2.1 _, Circle.norm_coe _]
  obtain ⟨β, hβ⟩ := exists_isWindingHom hG hG1
  have hres : β.comp (integralH1.map d.incl).toAddMonoidHom = α.comp E.classMap := by
    refine windingHom_eq ?_ hw
    have h := hβ.comp_continuousMap d.incl
    rw [show (fun x => G (d.incl x)) = F from funext hGincl] at h
    exact h
  let β' : M.H →+ ℤ := QuotientAddGroup.lift _ β fun c hc => by
    obtain ⟨k, hk, hkc⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hc
    have h := congrArg β hkc
    rw [map_nsmul, map_zero, nsmul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (by exact_mod_cast hk.ne')
  have hcomp : β'.comp f.inclH = α := by
    refine AddMonoidHom.ext fun x => ?_
    obtain ⟨c, rfl⟩ := E.surjective_classMap x
    show β' (TorusManifold.mapH f.incl (E.classMap c)) = _
    rw [hfincl, show f₀.incl = d.incl from ContinuousMap.ext hincl]
    exact DFunLike.congr_fun hres c
  refine ⟨M, f, β', hslot, hstd, hcomp, fun h0 => ?_⟩
  obtain ⟨c, hc⟩ := hα
  obtain ⟨k, hk⟩ := f.inclH_slot_mem_zmultiples c
  refine hc ?_
  rw [← hslot, ← hcomp, AddMonoidHom.comp_apply, ← hk]
  simp [h0]

end TorusManifold

end SeibergWitten.TorsionSide

end
