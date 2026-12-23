import Canon.Lemmas.Supergeometry.Line.DualLines
import Canon.Lemmas.Supergeometry.Line.FermionClosed

/-!
# The parity of the lines of all degrees

The fermionic twist gives a closed bordism over the point a line with the parity of the dimension
`k` of the harmonic spinors.  In degree `n` the parity is that of `n k`.  So a field theory of
degree `n` is zero on the bordism if `n k` is odd.

## Main results

* `Supermanifold.FermionicPowers.isHomogeneous`: the parity in all degrees.
* `Supermanifold.FermionicPowers.act_eq_zero`: the values of field theories.
* `Supermanifold.FermionicPowers.act_spinCircle`: theories of odd degree are zero on circles with a
  global odd coordinate.
-/

open TopologicalSpace Set Module
open scoped Manifold

noncomputable section

universe u

namespace Supermanifold

variable {S : Supermanifold.{u}}

/-- If there are no odd coordinates, all functions are even. -/
theorem parity_eq_self (hS : S.oddDim = 0) {U : Opens S.space} (a : S.functions U) :
    (S.functions U).parity a = a :=
  sub_eq_zero.1 (eq_zero_of_odd hS (by
    rw [map_sub, (S.functions U).parity_parity, neg_sub]))

namespace ModuleSheaf

variable {V V' W O : ModuleSheaf S} {k p q : ℕ}

/-- All sections of a family are homogeneous of degree `k` modulo two. -/
def IsHomogeneous (V : ModuleSheaf S) (k : ℕ) : Prop :=
  ∀ U (x : V.sections U), V.HasDegree x k

/-- A family with its grading shifted by `k`. -/
def shift (V : ModuleSheaf S) (k : ℕ) : ModuleSheaf S :=
  { V with
    parity := fun U => (-1 : ℤ) ^ k • V.parity U
    parity_parity := fun U x => by
      change (-1 : ℤ) ^ k • V.parity U ((-1 : ℤ) ^ k • V.parity U x) = x
      rw [map_zsmul, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul, V.parity_parity]
    parity_smul := fun U a x => by
      change (-1 : ℤ) ^ k • V.parity U (a • x) = _ • (-1 : ℤ) ^ k • V.parity U x
      rw [V.parity_smul, smul_comm]
    continuous_parity := fun U => (V.continuous_parity U).const_smul _
    restrict_parity := fun {U U'} h x => by
      change V.restrict h ((-1 : ℤ) ^ k • V.parity U' x) =
        (-1 : ℤ) ^ k • V.parity U (V.restrict h x)
      rw [map_zsmul, V.restrict_parity] }

variable (hS : S.oddDim = 0)

include hS

theorem IsFreeOn.isHomogeneous {e : O.sections ⊤} (he : O.IsFreeOn e) (hk : O.HasDegree e k) :
    O.IsHomogeneous k := fun U x => by
  obtain ⟨a, rfl⟩ := (he.bijective U).2 x
  change O.parity U ((show S.functions U from a) • O.restrict le_top e) =
    (-1 : ℤ) ^ k • (show S.functions U from a) • O.restrict le_top e
  rw [O.parity_smul, parity_eq_self hS, ← O.restrict_parity, hk, map_zsmul, smul_comm]

/-- The degrees of the factors of a tensor product are added. -/
theorem Bilinear.IsTensor.isHomogeneous {m : Bilinear V V' W} (hm : m.IsTensor)
    (hV : V.IsHomogeneous p) (hV' : V'.IsHomogeneous q) : W.IsHomogeneous (p + q) := by
  let L : Operator W W := ⟨W.parity, W.continuous_parity, fun h x => (W.restrict_parity h x).symm,
    fun U a x => (W.parity_smul U a x).trans
      (congrArg (· • W.parity U x) (parity_eq_self hS a)), fun _ _ => rfl⟩
  let L' : Operator W W := ⟨fun _ => (-1 : ℤ) ^ (p + q) • LinearMap.id,
    fun _ => continuous_id.const_smul _, fun h x => (map_zsmul (W.restrict h) _ x).symm,
    fun U a x => smul_comm ((-1 : ℤ) ^ (p + q)) a x,
    fun U x => (map_zsmul (W.parity U) _ x).symm⟩
  have hm' : ∀ U x y, L.app U (m.app U x y) = L'.app U (m.app U x y) := fun U x y => by
    refine (m.app_parity U x y).trans ?_
    rw [hV U x, hV' U y, map_zsmul, map_zsmul, LinearMap.smul_apply, smul_smul, ← pow_add, add_comm]
    rfl
  have e : L = L' := (hm W (m.postcomp L')).unique hm' fun _ _ _ => rfl
  exact fun U x => congrArg (fun L : Operator W W => L.app U x) e

/-- In the tensor product with a family that is free on `e`, sections `x` are determined by
`x ⊗ e`. -/
theorem Bilinear.IsTensor.injective {m : Bilinear V O W} (hm : m.IsTensor) {e : O.sections ⊤}
    (he : O.IsFreeOn e) (hk : O.HasDegree e k) (U : Opens S.space) :
    Function.Injective fun x => m.app U x (O.restrict le_top e) := by
  let b : Bilinear V O (V.shift k) :=
    { app := fun U => ((Algebra.lsmul ℝ ℝ (V.sections U) : S.functions U →ₐ[ℝ] _).toLinearMap ∘ₗ
        ((he.coordinate.app U).toLinearMap.restrictScalars ℝ)).flip
      continuous := fun U => by
        let := functionsTopology S U
        exact (V.continuous_smul U).comp
          (((he.coordinate.continuous U).comp continuous_snd).prodMk continuous_fst)
      natural := fun {U U'} h x y => (congrArg (fun a : S.functions U => a • V.restrict h x)
        (he.coordinate.natural h y)).trans (V.restrict_smul h _ x).symm
      app_smul_left := fun U a x y => by
        let c : S.functions U := he.coordinate.app U y
        change c • a • x = a • c • x
        rw [smul_smul, smul_smul, (S.functions U).even_comm c a (parity_eq_self hS c)]
      app_smul_right := fun U a x y => by
        have h : evenPart a = a ∧ oddComponent a = 0 := by
          rw [evenPart, oddComponent, parity_eq_self hS]
          exact ⟨by module, by rw [sub_self, smul_zero]⟩
        rw [h.1, h.2, zero_smul, add_zero]
        exact (congrArg (fun a : S.functions U => a • x) (map_smul (he.coordinate.app U) a y)).trans
          (mul_smul a _ x)
      app_parity := fun U x y => by
        let c : S.functions U := he.coordinate.app U y
        change (-1 : ℤ) ^ k • V.parity U (c • x) = he.coordinate.app U (O.parity U y) • V.parity U x
        rw [he.isHomogeneous hS hk U y, map_zsmul, V.parity_smul, parity_eq_self hS]
        exact (smul_assoc ((-1 : ℤ) ^ k) c (V.parity U x)).symm }
  obtain ⟨L, hL, -⟩ := hm _ b
  have hb (x : V.sections U) : b.app U x (O.restrict le_top e) = x :=
    (congrArg (fun a : S.functions U => a • x) (he.coordinate_self U)).trans (one_smul _ x)
  exact fun x y h => (hb x).symm.trans ((hL U _ _).symm.trans
    ((congrArg (L.app U) h).trans ((hL U _ _).trans (hb y))))

/-- If a tensor product is even and one factor is a line, then the other factor has the degree of
this line. -/
theorem Bilinear.IsTensor.isHomogeneous_left {m : Bilinear V O W} (hm : m.IsTensor)
    {e : O.sections ⊤} (he : O.IsFreeOn e) (hk : O.HasDegree e k) (hW : W.IsHomogeneous 0) :
    V.IsHomogeneous k := fun U x => hm.injective hS he hk U (by
  have h := (m.app_parity U x (O.restrict le_top e)).symm.trans (hW U _)
  rw [pow_zero, one_smul, he.isHomogeneous hS hk U, map_zsmul] at h
  refine Eq.trans ?_ ((congrArg ((-1 : ℤ) ^ k • ·) h).trans
    (LinearMap.congr_fun (map_zsmul (m.app U) _ x) _).symm)
  rw [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul])

omit hS in
/-- A family of dimension one over the point is free. -/
theorem isFreeOn_of_finrank (hS : S.IsPoint) (h : finrank ℝ (V.sections ⊤) = 1) {e : V.sections ⊤}
    (he : e ≠ 0) : V.IsFreeOn e := fun U => by
  obtain ⟨-, h₁, ⟨_⟩⟩ := hS
  have hf (a : (functionsSheaf S).sections U) : ∃ r : ℝ, a = r • (1 : S.functions U) :=
    (exists_eq_algebraMap h₁ a).imp fun r h => h.trans (Algebra.algebraMap_eq_smul_one r)
  have : Module.Finite ℝ ((functionsSheaf S).sections U) := .of_surjective
    (LinearMap.toSpanSingleton ℝ _ (1 : S.functions U)) fun a => (hf a).imp fun _ h => h.symm
  let l (U : Opens S.space) : (functionsSheaf S).sections U →ₗ[ℝ] V.sections U :=
    (LinearMap.toSpanSingleton (S.functions U) _ (V.restrict le_top e)).restrictScalars ℝ
  refine (LinearEquiv.ofBijective (l U) ?_).toContinuousLinearEquiv.toHomeomorph.isHomeomorph
  by_cases hU : default ∈ U
  · obtain rfl : U = ⊤ := top_le_iff.1 fun y _ => Subsingleton.elim default y ▸ hU
    have key (r : ℝ) : l ⊤ (r • (1 : S.functions ⊤)) = r • e :=
      (map_smul _ r _).trans
        (congrArg (r • ·) ((one_smul (S.functions ⊤) _).trans (V.restrict_refl ⊤ e)))
    refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun x => ?_⟩
    · obtain ⟨r, rfl⟩ := hf a
      obtain rfl := (smul_eq_zero_iff_left he).1 ((key r).symm.trans ha)
      exact zero_smul ℝ _
    · obtain ⟨r, rfl⟩ := exists_smul_eq_of_finrank_eq_one h he x
      exact ⟨_, key r⟩
  · have hU' : ∀ y, y ∉ U := fun y hy => hU (Subsingleton.elim y default ▸ hy)
    have : Subsingleton ((functionsSheaf S).sections U) := S.subsingleton_functions hU'
    refine ⟨Function.injective_of_subsingleton _, fun x => ⟨0, ?_⟩⟩
    exact (V.existsUnique_glue (ι := PEmpty) (O := PEmpty.elim) (fun i => i.elim)
      (fun y hy => (hU' y hy).elim) (fun i => i.elim) fun i => i.elim).unique (fun i => i.elim)
        fun i => i.elim

end ModuleSheaf

namespace FermionicPowers

open ModuleSheaf

section General

variable {T P : LineTwist 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1}} {A₀ A₁ : LineObject.OverPoint S}
  {B : LineBordism.Over A₀ A₁}

/-- The degrees of a twist are multiplied by the exponents of its powers. -/
theorem IsPower.isHomogeneous (hS : S.oddDim = 0) {k : ℕ} (hT : (T.obj B).IsHomogeneous k) :
    ∀ {n : ℕ} {P : LineTwist 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1}}, IsPower T n P →
      (P.obj B).IsHomogeneous (n * k)
  | 0, _, ⟨_, he, _⟩ => (zero_mul k).symm ▸ (he B).2.isHomogeneous hS (he B).1
  | n + 1, _, ⟨_, hQ, _, hm, _⟩ =>
    add_one_mul n k ▸ (hm B).isHomogeneous hS (hQ.isHomogeneous hS hT) hT

variable (F : FermionicPowers.{u}) (hS : S.IsPoint) (B) [h₀ : IsEmpty A₀.1.core.space]
  [h₁ : IsEmpty A₁.1.core.space] (n : ℤ) {k : ℕ} (hk : Module.rank ℝ B.closedSpinors = k)

include hS hk

/-- In degree `n` the sections of a closed bordism over the point have the parity of `n k`, where
`k` is the dimension of the harmonic spinors. -/
theorem isHomogeneous : ((F.twist n).obj B).IsHomogeneous (n.natAbs * k) := by
  obtain ⟨G⟩ := F.isFermionic
  obtain ⟨hr, hk⟩ := G.isLine hS B hk
  have := Module.nontrivial_of_finrank_pos (hr ▸ one_pos)
  obtain ⟨e, he⟩ := exists_ne (0 : ((F.twist (-1)).obj B).sections ⊤)
  have he' := isFreeOn_of_finrank hS hr he
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · obtain ⟨Q, ⟨m, hm, -⟩, Φ, hΦ⟩ := F.exists_isEquivalence
    obtain ⟨v, hv, hp⟩ := hΦ.exists_isFreeOn B h₀ h₁
    exact (F.isPower n).isHomogeneous hS.2.1 ((hm B).isHomogeneous_left hS.2.1 he' (hk e)
      (hv.isHomogeneous hS.2.1 (hp.trans (one_smul ℤ v).symm)))
  · rw [Int.natAbs_neg]
    exact (F.isPower_neg n).isHomogeneous hS.2.1 (he'.isHomogeneous hS.2.1 (hk e))

variable {n} in
/-- If this parity is odd, field theories of degree `n` are zero on the bordism. -/
theorem act_eq_zero (h : Odd (n.natAbs * k))
    (Φ : LineFieldTheory (F.twist n) 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1}) (U) :
    (Φ.act B).app U = 0 := by
  have hA (A : LineObject.OverPoint S) (hA : IsEmpty A.1.core.space) : (Φ.obj A).IsHomogeneous 0 :=
    (Φ.isFreeOn_unit A hA).real.isHomogeneous hS.2.1
      ((Φ.parity_unit A hA).trans (one_smul ℤ _).symm)
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  have : IsAddTorsionFree ((Φ.obj A₁).sections U) := .of_isTorsionFree ℝ _
  have hx : ((F.twist n).obj B).parity U x = -x := (F.isHomogeneous B hS n hk U x).trans
    ((congrArg (· • show ((F.twist n).obj B).sections U from x) h.neg_one_pow).trans
      (neg_one_smul ℤ _))
  have hy : (Φ.obj A₀).parity U y = y := (hA A₀ h₀ U y).trans (one_smul ℤ y)
  have e : (Φ.act B).app U x y = (Φ.act B).app U (-x) y :=
    ((hA A₁ h₁ U _).trans (one_smul ℤ _)).symm.trans (((Φ.act B).app_parity U x y).trans
      (congrArg₂ (fun x y => (Φ.act B).app U x y) hx hy))
  exact self_eq_neg.1 (e.trans (LinearMap.congr_fun (map_neg ((Φ.act B).app U) x) y))

end General

section Circle

variable (F : FermionicPowers.{0}) {S : Supermanifold.{0}} (hS : S.IsPoint) {Y : LineFamily S}
  (c : Y.GlobalCoords) {ℓ : ℝ} (hℓ : 0 < ℓ)

include hS

/-- In degree `n` the sections of a circle with a global odd coordinate have the parity of `n`. -/
theorem isHomogeneous_spinCircle (n : ℤ) :
    ((F.twist n).obj (c.spinCircleBordism hℓ 1).overPoint).IsHomogeneous n.natAbs := by
  obtain ⟨-, hS', ⟨_⟩⟩ := id hS
  have : IsEmpty (emptyObject S).overPoint.1.core.space :=
    inferInstanceAs (IsEmpty (emptyObject S).core.space)
  have h := F.isHomogeneous (c.spinCircleBordism hℓ 1).overPoint hS n
    (c.rank_closedSpinors_spinCircleBordism hS' hℓ 1)
  rwa [if_pos rfl, mul_one] at h

/-- Field theories of odd degree are zero on such a circle. -/
theorem act_spinCircle {n : ℤ} (hn : Odd n)
    (Φ : LineFieldTheory (F.twist n) 𝓘(ℝ, PUnit.{1}) PUnit.{1}) (U) :
    (Φ.act (c.spinCircleBordism hℓ 1).overPoint).app U = 0 := by
  obtain ⟨-, hS', ⟨_⟩⟩ := id hS
  have : IsEmpty (emptyObject S).overPoint.1.core.space :=
    inferInstanceAs (IsEmpty (emptyObject S).core.space)
  refine F.act_eq_zero _ hS (c.rank_closedSpinors_spinCircleBordism hS' hℓ 1) ?_ Φ U
  rw [if_pos rfl, mul_one]
  exact Int.natAbs_odd.2 hn

end Circle

end FermionicPowers

end Supermanifold

end
