import Canon.Lemmas.MainEquivalence.CasselmanShalika.OrbitCharts
import Canon.Lemmas.MainEquivalence.CasselmanShalika.OrbitLoopValues
import Canon.Lemmas.MainEquivalence.CasselmanShalika.ScalingMaps

/-!
# The universal points of the Whittaker orbits are immersed

The universal point `orbitLoop` of the orbit of `t ^ ν`, times `t ^ ν`, is up to arcs the universal
product with one factor for each affine root of the orbit, in other coordinates of the affine space:
the change of coordinates commutes with the constant points of the torus, which scale the
coordinates with positive weights, and is the identity on the coordinate axes.  So it is an
immersion, and families of loops with values in the orbit are values of it.

## Main results

* `SatakeTheory.MainEquivalence.exists_orbitLoop`: this statement.
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry HopfAlgebra MvPolynomial SatakeTheory.OneLabel
open Multiplicative (ofAdd)
open LaurentSeries (mapCoeffAlgHom)

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type*}
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)
  {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] {d : ℕ}
  (r : Fin d → ι × ℤ) (l : Y) (c : Fin d → R)

/-- Torus points commute with translations. -/
theorem commute_tor_tpow (t : Multiplicative X →* LaurentSeries R) :
    Commute (D.tor t) (constantLoop k H (.of k R) (D.tpow (ofAdd l))) := by
  have e : constantLoop k H (.of k R) (D.tpow (ofAdd l)) = D.tor
      (((mapCoeffAlgHom (Algebra.ofId k R) : LaurentSeries k →* LaurentSeries R)).comp
        (cocharacterPoint (D.P.toLinearMap.flip l) (LaurentSeries.unitT k))) := D.map_tor _ _
  rw [e]
  exact D.tor_comm _ _

/-- A product with one factor. -/
theorem monomialLoop_single (a : Fin d) (x : R) :
    D.monomialLoop r (Pi.single a x) = D.x (r a).1 (HahnSeries.single (r a).2 x) := by
  have h {L : List (Fin d)} (hL : a ∉ L) : (L.map fun a' => D.x (r a').1 (HahnSeries.single (r a').2
      ((Pi.single a x : Fin d → R) a'))).prod = 1 :=
    List.prod_eq_one fun _ h => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
      rw [Pi.single_eq_of_ne (ne_of_mem_of_not_mem hj hL), HahnSeries.single_eq_zero, D.x_zero]
  obtain ⟨s, t, hst⟩ := List.append_of_mem (List.mem_finRange a)
  have hn := List.nodup_finRange d
  rw [hst, List.nodup_append, List.nodup_cons] at hn
  rw [monomialLoop, List.ofFn_eq_map, hst, List.map_append, List.map_cons, List.prod_append,
    List.prod_cons, h fun hi => hn.2.2 _ hi _ List.mem_cons_self rfl, h hn.2.1.1, one_mul, mul_one,
    Pi.single_eq_same]

/-- Constant torus points scale the coordinates of products of monomial root points. -/
theorem tor_cellLoop (t : Multiplicative X →* R) :
    D.tor (HahnSeries.C.toMonoidHom.comp t) * D.cellLoop r l c *
        (D.tor (HahnSeries.C.toMonoidHom.comp t))⁻¹ =
      D.cellLoop r l fun a => t (ofAdd (D.P.root (r a).1)) * c a := by
  have h (a : Fin d) : HahnSeries.C (t (ofAdd (D.P.root (r a).1))) *
      HahnSeries.single (r a).2 (c a) =
        HahnSeries.single (r a).2 (t (ofAdd (D.P.root (r a).1)) * c a) := by
    rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add]
  have key : D.tor (HahnSeries.C.toMonoidHom.comp t) * D.monomialLoop r c *
      (D.tor (HahnSeries.C.toMonoidHom.comp t))⁻¹ =
        D.monomialLoop r fun a => t (ofAdd (D.P.root (r a).1)) * c a := by
    rw [monomialLoop, monomialLoop, ← MulAut.conj_apply, map_list_prod, List.map_ofFn]
    exact congrArg (fun v => (List.ofFn v).prod) (funext fun a =>
      (D.tor_x _ _ _).trans (congrArg _ (h a)))
  rw [cellLoop, cellLoop, ← key, mul_assoc _ (D.tor _)⁻¹, (D.commute_tor_tpow l _).inv_left.eq]
  simp only [mul_assoc]

end HopfAlgebra.CellDatum

namespace SatakeTheory.MainEquivalence

open LanglandsStatement LanglandsStatement.MatrixRealisation

section

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {N : ℕ} {R S : Type u} [CommRing R] [Algebra k R] [CommRing S]
  [Algebra k S]

/-- Arcs over another algebra. -/
theorem map_mem_range_toLoopGroup {g : LoopGroup k H R}
    (h : g ∈ (ArcGroup.toLoopGroup k H R).range) (f : R →ₐ[k] S) :
    pointsMap k H (mapCoeffAlgHom f) g ∈ (ArcGroup.toLoopGroup k H S).range := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨_, congr($((arcGroupToLoopGroup k H).naturality (CommAlgCat.ofHom f)) a)⟩

/-- Values of an immersed family of loops agree modulo arcs only at equal points. -/
theorem eq_of_inv_mul_mem {y : LoopGroup k H k} {g : LoopGroup k H R}
    (h : HasLevel ρ N (constantLoop k H (.of k R) y * g)) [Mono (windowPoint h)] {f f' : R →ₐ[k] S}
    (hf : (pointsMap k H (mapCoeffAlgHom f) g)⁻¹ * pointsMap k H (mapCoeffAlgHom f') g ∈
      (ArcGroup.toLoopGroup k H S).range) : f = f' := by
  obtain ⟨c, hc⟩ := hf
  have key : windowPoint (h.map f) = windowPoint (h.map f') := by
    refine (windowPoint_eq_iff _ _).2 ⟨c, ?_⟩
    have e (f : R →ₐ[k] S) : pointsMap k H (mapCoeffAlgHom f) (constantLoop k H (.of k R) y) =
        constantLoop k H (.of k S) y := map_constantLoop k H (CommAlgCat.ofHom f) _
    rw [map_mul, map_mul, e, e, hc, mul_assoc, mul_inv_cancel_left]
  rw [← map_windowPoint h f, ← map_windowPoint h f', cancel_mono] at key
  have := Spec.map_injective key
  exact AlgHom.ext fun x => congr($(congrArg CommRingCat.Hom.hom this) x)

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.Smooth k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : BorelTorus k H X} {ι : Type u} [Finite ι]
  (D : CellDatum k H ι X (X →+ ℤ)) [D.P.IsReduced] (F : RootDecomposition P.torus D.P)
  (hroot : D.root = F.rootCurve) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) (b : D.P.Base) (hpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)

private theorem conj_aux {G : Type*} [Group G] {T p u a a' : G} (h : T * p = p * T) :
    a'⁻¹ * (T * a * T⁻¹) = a'⁻¹ * (T * u * T⁻¹ * p) * (T * (a⁻¹ * (u * p)) * T⁻¹)⁻¹ := by
  nth_rewrite 1 [← mul_inv_eq_iff_eq_mul.2 h]
  group

include hroot hev htor hpos in
/-- **The universal points of the Whittaker orbits**, times `t ^ ν`, are immersed after a
translation, and families of loops with values in the orbit are values of them up to arcs. -/
theorem exists_orbitLoop (ρ : MatrixRealisation k H) {m : ι → ℤ} (ν y : X →+ ℤ)
    (hm : ∀ i j l, D.P.root l = D.P.root i + D.P.root j → m i + m j ≤ m l)
    (hy : ∀ i, b.IsPos i → m i ≤ D.P.root' i y) :
    (∀ N, ρ.IsBounded N (P.loopPoint (ν + y)) → ∃ h : HasLevel ρ N
      (constantLoop k H (.of k (MvPolynomial (D.OrbitIndex b m ν) k)) (D.tpow (ofAdd y)) *
        (D.orbitLoop b m ν k * constantLoop k H (.of k (MvPolynomial (D.OrbitIndex b m ν) k))
          (D.tpow (ofAdd ν)))), IsImmersion (windowPoint h)) ∧
      ∀ (S : Type u) [CommRing S] [Algebra k S] [Algebra.FiniteType k S] [IsReduced S]
        (g : LoopGroup k H S), (∀ ψ : S →ₐ[k] k, ∃ u ∈ D.monomials (D.orbitRoots b m ν),
          (D.tpow (ofAdd ν))⁻¹ * u⁻¹ * pointsMap k H (mapCoeffAlgHom ψ) g ∈
            (ArcGroup.toLoopGroup k H k).range) →
        ∃ f : MvPolynomial (D.OrbitIndex b m ν) k →ₐ[k] S,
          (pointsMap k H (mapCoeffAlgHom f) (D.orbitLoop b m ν k) *
            constantLoop k H (.of k S) (D.tpow (ofAdd ν)))⁻¹ * g ∈
              (ArcGroup.toLoopGroup k H S).range := by
  classical
  have hroot' (i : ι) (v : X →+ ℤ) : D.P.root' i v = v (D.P.root i) := hev _ _
  obtain ⟨d, r, hinj, hrange, himm, hlift⟩ := exists_orbit D F hroot hev htor ρ
    (A := D.orbitRoots b m ν) ν y (fun p hp => ⟨by have := hy _ hp.1; have := hp.2.1; omega,
      hp.2.2⟩) fun p hp q hq i hi => by
        have h1 := hm _ _ _ hi
        have h2 := hp.2
        have h3 := hq.2
        simp only [hroot'] at h2 h3
        refine ⟨hp.1.add hq.1 hi, ?_, ?_⟩
        · dsimp
          omega
        · rw [hroot', hi, map_add]
          dsimp
          omega
  let e : D.OrbitIndex b m ν ≃ Fin d := (D.orbitIndexEquiv b m ν).trans
    ((Equiv.ofInjective r hinj).trans (Equiv.setCongr hrange)).symm
  have he (a : D.OrbitIndex b m ν) : r (e a) = (a.1.1, (a.2 : ℤ) - m a.1.1) := by
    have := ((Equiv.ofInjective r hinj).trans (Equiv.setCongr hrange)).apply_symm_apply
      (D.orbitIndexEquiv b m ν a)
    exact congrArg Subtype.val this
  have hinj' {v v' : Fin d → k} (h : (D.cellLoop r ν v)⁻¹ * D.cellLoop r ν v' ∈
      (ArcGroup.toLoopGroup k H k).range) : v = v' := by
    obtain ⟨N, hN⟩ := exists_hasLevel ρ (P.loopPoint (ν + y))
    obtain ⟨hU, hi⟩ := himm N (hasLevel_iff_isBounded.1 (hN N le_rfl))
    have hX (v : Fin d → k) : (aeval v : MvPolynomial (Fin d) k →ₐ[k] k) ∘ MvPolynomial.X = v :=
      _root_.funext fun a => aeval_X _ _
    have := eq_of_inv_mul_mem hU (f := aeval v) (f' := aeval v') (by
      rwa [CellDatum.map_cellLoop, CellDatum.map_cellLoop, hX, hX])
    exact _root_.funext fun a => by simpa using DFunLike.congr_fun this (MvPolynomial.X a)
  have hU {S : Type u} [CommRing S] [Algebra k S]
      (f : MvPolynomial (D.OrbitIndex b m ν) k →ₐ[k] S) : pointsMap k H (mapCoeffAlgHom f)
        (constantLoop k H (.of k (MvPolynomial (D.OrbitIndex b m ν) k)) (D.tpow (ofAdd ν))) =
        constantLoop k H (.of k S) (D.tpow (ofAdd ν)) :=
    map_constantLoop k H (CommAlgCat.ofHom f) _
  obtain ⟨c, hc⟩ := hlift _ (D.orbitLoop b m ν k *
    constantLoop k H (.of k (MvPolynomial (D.OrbitIndex b m ν) k)) (D.tpow (ofAdd ν))) fun ψ => by
      refine ⟨pointsMap k H (mapCoeffAlgHom ψ) (D.orbitLoop b m ν k),
        D.map_orbitLoop_mem_monomials b ψ, ?_⟩
      rw [map_mul, hU, constantLoop_self]
      simp [mul_assoc]
  have hval {S : Type u} [CommRing S] [Algebra k S]
      (f : MvPolynomial (D.OrbitIndex b m ν) k →ₐ[k] S) : (D.cellLoop r ν (f ∘ c))⁻¹ *
        (pointsMap k H (mapCoeffAlgHom f) (D.orbitLoop b m ν k) *
          constantLoop k H (.of k S) (D.tpow (ofAdd ν))) ∈ (ArcGroup.toLoopGroup k H S).range := by
    have := map_mem_range_toLoopGroup hc f
    rwa [map_mul, map_inv, CellDatum.map_cellLoop, map_mul, hU] at this
  obtain ⟨z, hz⟩ := b.exists_forall_root'_pos
  have hax (a a' : D.OrbitIndex b m ν) (x : k) : eval (Pi.single a x) (c (e a')) =
      eval (Pi.single a x) (MvPolynomial.X a' : MvPolynomial _ k) := by
    have h1 := hval (aeval (Pi.single a x : _ → k))
    rw [D.map_orbitLoop_single b hpos (a := a) fun a' ha => by simp [Pi.single_eq_of_ne ha],
      aeval_X, Pi.single_eq_same] at h1
    have h2 : D.x a.1.1 (HahnSeries.single ((a.2 : ℤ) - m a.1.1) x) *
        constantLoop k H (.of k k) (D.tpow (ofAdd ν)) = D.cellLoop r ν (Pi.single (e a) x) := by
      rw [CellDatum.cellLoop, CellDatum.monomialLoop_single, he]
    rw [h2] at h1
    have := congrFun (hinj' h1) (e a')
    rw [Function.comp_apply, aeval_eq_eval] at this
    rw [eval_X]
    refine Eq.trans this ?_
    by_cases ha : a' = a
    · rw [ha, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne ha, Pi.single_eq_of_ne (e.injective.ne ha)]
  have hsc (a : D.OrbitIndex b m ν) (s : k) (hs : s ≠ 0) (x : D.OrbitIndex b m ν → k) :
      eval (fun a' => s ^ (D.P.root' a'.1.1 z).toNat * x a') (c (e a)) =
        s ^ (D.P.root' a.1.1 z).toNat * eval x (c (e a)) := by
    let t : Multiplicative X →* k := cocharacterPoint (D.P.toLinearMap.flip z) (Units.mk0 s hs)
    have ht (i : {i // b.IsPos i}) : t (ofAdd (D.P.root i)) = s ^ (D.P.root' i.1 z).toNat := by
      refine (cocharacterPoint_apply _ _ _).trans ?_
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (hz i.1 i.2).le
      change ((Units.mk0 s hs ^ D.P.root' i.1 z : kˣ) : k) = _
      rw [hn, zpow_natCast, Int.toNat_natCast, Units.val_pow_eq_pow_val, Units.val_mk0]
    have hT : D.tor (HahnSeries.C.toMonoidHom.comp t) ∈ (ArcGroup.toLoopGroup k H k).range :=
      D.torusArcs_le_range ⟨_, fun x => LaurentSeries.single_mem_degreeGE 0 (t x), rfl⟩
    have h1 := mul_mem (mul_mem hT (hval (aeval x))) (inv_mem hT)
    have h2 := hval (aeval fun a' => s ^ (D.P.root' a'.1.1 z).toNat * x a')
    rw [← D.tor_map_orbitLoop b (f := aeval x) t fun a' => by simp [ht]] at h2
    have hP := (D.commute_tor_tpow (R := k) ν (HahnSeries.C.toMonoidHom.comp t)).eq
    have h4 := hinj' (v := aeval (fun a' => s ^ (D.P.root' a'.1.1 z).toNat * x a') ∘ c)
      (v' := fun a => t (ofAdd (D.P.root (r a).1)) * (aeval x ∘ c) a) (by
        rw [← D.tor_cellLoop, conj_aux hP]
        exact mul_mem h2 (inv_mem h1))
    have h5 := congrFun h4 (e a)
    rw [he] at h5
    simpa [aeval_eq_eval, ht a.1] using h5
  let Θ : MvPolynomial (D.OrbitIndex b m ν) k →ₐ[k] MvPolynomial (D.OrbitIndex b m ν) k :=
    aeval (c ∘ e)
  have hΘ : Function.Bijective Θ := by
    have hΘX (a : D.OrbitIndex b m ν) : Θ (MvPolynomial.X a) = c (e a) := aeval_X _ _
    refine bijective_of_scaling (w := fun a => (D.P.root' a.1.1 z).toNat)
      (fun a => Int.lt_toNat.2 (hz _ a.1.2)) (fun a s hs x => ?_) fun a a' => ?_
    · rw [hΘX]
      exact hsc a s hs x
    · rw [hΘX]
      exact coeff_single_eq_of_forall_eval (hax a' a) 1
  let E := AlgEquiv.ofBijective Θ hΘ
  refine ⟨fun N hb => ?_, fun S _ _ _ _ g hg => ?_⟩
  · obtain ⟨hV, hi⟩ := himm N hb
    obtain ⟨a, ha⟩ := hc
    have h1 := hV.map (aeval c)
    have e1 : pointsMap k H (mapCoeffAlgHom (aeval c)) (constantLoop k H
        (.of k (MvPolynomial (Fin d) k)) (D.tpow (ofAdd y)) * D.cellLoop r ν MvPolynomial.X) *
          ArcGroup.toLoopGroup k H _ a =
        constantLoop k H (.of k (MvPolynomial (D.OrbitIndex b m ν) k)) (D.tpow (ofAdd y)) *
          (D.orbitLoop b m ν k * constantLoop k H (.of k (MvPolynomial (D.OrbitIndex b m ν) k))
            (D.tpow (ofAdd ν))) := by
      rw [map_mul, ha, CellDatum.map_cellLoop, mul_assoc]
      refine congrArg₂ _ (map_constantLoop k H (CommAlgCat.ofHom (aeval c)) _) ?_
      rw [show aeval c ∘ MvPolynomial.X = c from _root_.funext fun a => aeval_X _ _,
        mul_inv_cancel_left]
    have h2 := e1 ▸ h1.mul_toLoopGroup (R := .of k (MvPolynomial (D.OrbitIndex b m ν) k)) a
    refine ⟨h2, ?_⟩
    rw [← (windowPoint_eq_iff h1 h2).2 ⟨a, e1⟩, ← map_windowPoint hV]
    have h3 : Function.Bijective (aeval c : MvPolynomial (Fin d) k →ₐ[k] _) := by
      have : aeval c = Θ.comp (rename e.symm) := MvPolynomial.algHom_ext fun a => by simp [Θ]
      rw [this]
      exact hΘ.comp (renameEquiv k e.symm).bijective
    have : IsIso (CommRingCat.ofHom (aeval c : MvPolynomial (Fin d) k →ₐ[k] _).toRingHom) :=
      (ConcreteCategory.isIso_iff_bijective _).2 h3
    infer_instance
  · obtain ⟨v, hv⟩ := hlift S g hg
    refine ⟨(aeval (v ∘ e)).comp E.symm.toAlgHom, ?_⟩
    have h1 := hval ((aeval (v ∘ e)).comp E.symm.toAlgHom)
    have h2 : (aeval (v ∘ e)).comp E.symm.toAlgHom ∘ c = v := _root_.funext fun a => by
      have h3 : E (MvPolynomial.X (e.symm a)) = c a := by simp [E, Θ]
      simp [← h3]
    rw [h2] at h1
    have := mul_mem (inv_mem h1) hv
    rwa [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this

end SatakeTheory.MainEquivalence
