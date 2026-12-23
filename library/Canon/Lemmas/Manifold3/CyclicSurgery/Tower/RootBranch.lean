/-
The tower of a split whose strand word is a proper power.
-/
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.BandDerivative
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.Base
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.RootIndependence
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.RootStep
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# The branch of a proper power

If the product `w` of the strands in `A₀ * ⟨t⟩` is a proper power `rᵏ` the tower stands on the
amalgam of the quotient by `w` with the group of the capped second side.  Pairs of cocycles on the
two sides that vanish on the circles come from one cocycle on `A₀ * ⟨t⟩`, so their sums along the
strands are invariant under `r`.  The circle of the tubed surface takes as values a combination
`g` of the points, and `g` is non-zero modulo `r`, as times a derivative it is the derivative of
`w`.  So, when the slope has distance at least `2`, both sides map to a group in which the slope
dies, agreeing on the surface, injectively on the group of the tubed surface.

## Main results

* `Manifold3.CyclicSurgery.Tower.strandSum_root_mul_eq`
* `Manifold3.CyclicSurgery.Tower.combination_ne_zero`
* `Manifold3.CyclicSurgery.Tower.exists_injective_root_branch`

This file contains lemmas and auxiliary definitions only.
-/

namespace Manifold3.CyclicSurgery.Tower

open Monoid MonoidAlgebra TreeSpelling Finset

universe u

/-- A sum along strands with values on one side only. -/
theorem strandSum_zero_right {P V : Type*} [Group P] [AddCommGroup V] (a b : ℕ → P)
    (f : ℕ → P → V) (n : ℕ) (x : P) :
    strandSum a b f (fun _ _ => 0) n x =
      ∑ j ∈ range n, f j (a j * strandWord a b j * (strandWord a b n)⁻¹ * x) := by
  induction n generalizing x with
  | zero => simp [strandSum]
  | succ n ih =>
    rw [sum_range_succ]
    simp only [strandSum, ih, zero_add, strandWord]
    rw [add_comm]
    congr 1
    · exact sum_congr rfl fun j _ => by congr 1; group
    · congr 1
      group

/-- A map of groups moves the function under a sum over coefficients. -/
theorem coeffSum_mapDomain {G H V : Type*} [AddCommGroup V] (F : H → V) (f : G → H)
    (v : MonoidAlgebra ℤ G) : coeffSum F (v.mapDomain f) = coeffSum (F ∘ f) v := by
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [MonoidAlgebra.mapDomain_add, ha, hb]
  | single g n => simp

/-- Maps of the points compose on the group rings. -/
theorem mapDomain_mapDomain {G H K : Type*} (f : G → H) (g : H → K) (v : MonoidAlgebra ℤ G) :
    (v.mapDomain f).mapDomain g = v.mapDomain (g ∘ f) := by
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [MonoidAlgebra.mapDomain_add, ha, hb]
  | single g n => simp

/-- The values of a function at the inverses of the points of an element, moved to a point. -/
theorem coeffSum_inv_mul_single {R P V : Type*} [Group R] [Group P] [AddCommGroup V]
    (ι : R →* P) {m : ℕ} (ζ : Fin m → MonoidAlgebra ℤ R) (y : Fin m → P) (X : P → V) (x : P) :
    ∑ j, (ζ j).coeff.sum (fun h n => n • X ((y j)⁻¹ * ((ι h)⁻¹ * x))) =
      coeffSum X ((∑ j, mapDomainRingHom ℤ ι (ζ j) * single (y j) 1).mapDomain (fun u => u⁻¹) *
        single x 1) := by
  rw [coeffSum_mul_single, coeffSum_mapDomain, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← coeffSum_apply, coeffSum_mul_single, mapDomainRingHom_apply, coeffSum_mapDomain]
  refine DFunLike.congr_fun (congrArg coeffSum (funext fun z => ?_)) _
  simp [mul_assoc]

/-- Cocycles that vanish on the elements over `1` factor through their base. -/
theorem IsCocycle.eq_of_map_eq {I G P V : Type*} [Group I] [Group G] [Group P] [AddCommGroup V]
    {q : I →* G} {f : G →* P} {d : I → P → V} (hd : IsCocycle (f.comp q) d) {s : Set I}
    (hs : ∀ i ∈ s, q i = 1) (h0 : ∀ i ∈ s, ∀ x, d i x = 0)
    (hker : q.ker ≤ Subgroup.normalClosure s) {i i' : I} (h : q i = q i') : d i = d i' := by
  funext x
  have hk := (hd.eq_zero_of_mem_normalClosure (fun z hz => by simp [hs z hz]) h0
    (hker (show i⁻¹ * i' ∈ q.ker by simp [h]))).2
  rw [show i' = i * (i⁻¹ * i') by simp, hd i (i⁻¹ * i'), hk, add_zero]

/-- What vanishes on the orbits of `r` is killed by `1 + r + ⋯ + r ^ (m - 1)` if `r ^ m = 1`. -/
theorem sum_single_mul_eq_zero {P : Type*} [Group P] {r : P} {m : ℕ} (hr : r ^ m = 1)
    {c : MonoidAlgebra ℤ P}
    (hc : Finsupp.mapDomain (fun x => Quotient.mk (QuotientGroup.rightRel (Subgroup.zpowers r)) x)
      c.coeff = 0) :
    (∑ i ∈ range m, single (r ^ i) 1) * c = 0 := by
  set N := ∑ i ∈ range m, single (r ^ i) (1 : ℤ)
  have hNr : N * single r 1 = N := by
    cases m with
    | zero => simp [N]
    | succ n =>
      simp only [N, sum_mul, single_mul_single, mul_one, ← pow_succ]
      rw [sum_range_succ, hr]
      conv_rhs => rw [sum_range_succ', pow_zero]
  let φ : (P →₀ ℤ) →+ MonoidAlgebra ℤ P :=
    AddMonoidHom.mk' (fun v => N * ofCoeff v) fun v w => by simp [mul_add]
  refine map_eq_zero_of_mapDomain _ φ (fun x y hxy => ?_) hc
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1
    (QuotientGroup.rightRel_apply.1 (Quotient.exact hxy))
  have hmul : ∀ u v : P, single (u * v) (1 : ℤ) = single u 1 * single v 1 := fun u v => by simp
  have hstep : ∀ i : ℤ, N * single (r ^ i) 1 = N := fun i => by
    induction i using Int.induction_on with
    | zero => simp [← one_def]
    | succ i ih => rw [zpow_add_one, hmul, ← mul_assoc, ih, hNr]
    | pred i ih =>
      calc N * single (r ^ (-(i : ℤ) - 1)) 1
          = N * single r 1 * single (r ^ (-(i : ℤ) - 1)) 1 := by rw [hNr]
        _ = N * single (r ^ (-(i : ℤ))) 1 := by
          rw [mul_assoc, single_mul_single, mul_one, ← zpow_one_add]; congr 3; ring
        _ = N := ih
  show N * single x 1 = N * single y 1
  rw [show y = r ^ i * x by rw [hi, inv_mul_cancel_right], hmul, ← mul_assoc, hstep]

variable {D Ip Im A : Type u} [Group D] [Group Ip] [Group Im] [Group A] {A₀ : Subgroup A}
  {C : Subgroup ↥A₀}

/-- **Pairs that vanish on the circles.**  Their sums along the strands are invariant under the
root of the product of the strands. -/
theorem strandSum_root_mul_eq {P V : Type*} [Group P] [AddCommGroup V] (ip : D →* Ip)
    (im : D →* Im) (cap : D →* ↥C) (pp : Ip →* CoprodInt ↥C) (pm : Im →* A)
    (hpp : ∀ d, pp (ip d) = Coprod.inl (cap d)) (hpm : ∀ d, pm (im d) = ((cap d : ↥A₀) : A))
    {m : ℕ} (e : ℕ → D) (a : ℕ → Ip) (b : ℕ → Im)
    (conj_plus : ∀ j < m, a j * ip (e (2 * j)) * (a j)⁻¹ = ip (e (2 * j + 1)))
    (conj_minus : ∀ j < m, b j * im (e (2 * j + 1)) * (b j)⁻¹ = im (e (2 * j + 2)))
    (he : ∀ l ≤ 2 * m, cap (e l) = 1) (hcap : Function.Surjective cap)
    (hsur : Function.Surjective pp) (hA₀ : A₀ ≤ pm.range)
    (hkp : pp.ker ≤ Subgroup.normalClosure (Set.range fun j : Fin m => ip (e (2 * j))))
    (hkm : pm.ker ≤ Subgroup.normalClosure (Set.range fun j : Fin m => im (e (2 * j + 1))))
    (α : ℕ → ↥A₀) (hb : ∀ j, pm (b j) = α j) (f : CoprodInt ↥A₀ →* P) (g : A →* P)
    (hfg : ∀ x : ↥A₀, f (Coprod.inl x) = g x) {r : CoprodInt ↥A₀} {kr : ℕ}
    (hr : r ^ kr = strandProduct (fun q => pp (a q)) α m) (hfr : f r ^ kr = 1)
    {dp : Ip → P → V} {dm : Im → P → V} (hdp : IsCocycle ((f.comp (strandIncl C)).comp pp) dp)
    (hdm : IsCocycle (g.comp pm) dm) (hag : ∀ d x, dp (ip d) x = dm (im d) x)
    (h0 : ∀ x, dp (ip (e 0)) x = 0) (x : P) :
    strandSum (fun j => f (strandIncl C (pp (a j)))) (fun j => g (pm (b j))) (fun j => dp (a j))
        (fun j => dm (b j)) m (f r * x) =
      strandSum (fun j => f (strandIncl C (pp (a j)))) (fun j => g (pm (b j))) (fun j => dp (a j))
        (fun j => dm (b j)) m x := by
  classical
  have hp1 : ∀ l ≤ 2 * m, pp (ip (e l)) = 1 := fun l hl => by simp [hpp, he l hl]
  have hm1 : ∀ l ≤ 2 * m, pm (im (e l)) = 1 := fun l hl => by simp [hpm, he l hl]
  have hc : ∀ j, j < m → (∀ x, dp (ip (e (2 * j))) x = 0) ∧
      ∀ x, dm (im (e (2 * j + 1))) x = 0 := by
    have hodd : ∀ j < m, (∀ x, dp (ip (e (2 * j))) x = 0) → ∀ x, dm (im (e (2 * j + 1))) x = 0 :=
      fun j hj h x => by
        rw [← hag, ← conj_plus j hj, hdp.map_conj _ _
          (by simp [hp1 _ (show 2 * j ≤ 2 * m by omega)]),
          h]
    intro j
    induction j with
    | zero => exact fun hj => ⟨h0, hodd 0 hj h0⟩
    | succ j ih =>
      intro hj
      have h : ∀ x, dp (ip (e (2 * (j + 1)))) x = 0 := fun x => by
        rw [show 2 * (j + 1) = 2 * j + 2 by omega, hag, ← conj_minus j (by omega),
          hdm.map_conj _ _ (by simp [hm1 _ (show 2 * j + 1 ≤ 2 * m by omega)]), (ih (by omega)).2]
      exact ⟨h, hodd _ hj h⟩
  have hp' : ∀ i i', pp i = pp i' → dp i = dp i' := fun i i' h =>
    hdp.eq_of_map_eq (Set.forall_mem_range.2 fun j : Fin m => hp1 _ (by omega))
      (Set.forall_mem_range.2 fun j : Fin m => (hc j j.2).1) hkp h
  have hm' : ∀ i i', pm i = pm i' → dm i = dm i' := fun i i' h =>
    hdm.eq_of_map_eq (Set.forall_mem_range.2 fun j : Fin m => hm1 _ (by omega))
      (Set.forall_mem_range.2 fun j : Fin m => (hc j j.2).2) hkm h
  choose sp hsp using hsur
  choose sm hsm using fun x : ↥A₀ => hA₀ x.2
  have hd₁ : IsCocycle (f.comp (strandIncl C)) fun z => dp (sp z) := fun z z' y => by
    show dp (sp (z * z')) y = _
    rw [hp' _ (sp z * sp z') (by simp [hsp]), hdp]
    simp [hsp]
  have hd₂ : IsCocycle (f.comp Coprod.inl) fun z => dm (sm z) := fun z z' y => by
    show dm (sm (z * z')) y = _
    rw [hm' _ (sm z * sm z') (by simp [hsm]), hdm]
    simp [hsm, hfg]
  -- one cocycle on `A₀ * ⟨t⟩`
  have hκ : ∀ (v : Multiplicative V) (v' : Multiplicative V), Commute (MonoidHom.id _ v) v' :=
    fun v v' => Commute.all v v'
  let χ₁ := twist hκ (RegularWreathProduct.inl.comp (f.comp (strandIncl C))) (fun _ => rfl) hd₁
  let Φ : CoprodInt ↥A₀ →* Multiplicative V ≀ᵣ P :=
    Coprod.lift (twist hκ (RegularWreathProduct.inl.comp (f.comp Coprod.inl)) (fun _ => rfl) hd₂)
      (zpowersHom _ (χ₁ CoprodInt.gen))
  have hχ : ∀ z, χ₁ z = fibre (MonoidHom.id _) (dp (sp z)) *
      RegularWreathProduct.inl (f (strandIncl C z)) := fun _ => rfl
  have hΦi : ∀ z, Φ (Coprod.inl z) = fibre (MonoidHom.id _) (dm (sm z)) *
      RegularWreathProduct.inl (f (Coprod.inl z)) := fun _ => Coprod.lift_apply_inl _ _ _
  have hΦ : ∀ z, Φ (strandIncl C z) = χ₁ z := DFunLike.congr_fun (Coprod.hom_ext
    (f := Φ.comp (strandIncl C)) (g := χ₁) (MonoidHom.ext fun c => by
      obtain ⟨d, rfl⟩ := hcap c
      show Φ (strandIncl C (Coprod.inl (cap d))) = χ₁ (Coprod.inl (cap d))
      have hd : dm (sm (cap d : ↥A₀)) = dp (sp (Coprod.inl (cap d))) := funext fun y =>
        (congrFun (hm' _ (im d) (by rw [hsm, hpm])) y).trans
          ((hag d y).symm.trans (congrFun (hp' (ip d) _ (by rw [hsp, hpp])) y))
      rw [hχ, Coprod.map_apply_inl, Subgroup.coe_subtype, hΦi, hd])
    (MonoidHom.ext_mint (by simp [Φ, χ₁])))
  have hΦr : ∀ z, (Φ z).right = f z := fun z => DFunLike.congr_fun
    (show RegularWreathProduct.rightHom.comp Φ = f from Coprod.hom_ext
      (MonoidHom.ext fun c => by
        simp only [Φ, MonoidHom.comp_apply, Coprod.lift_apply_inl,
          RegularWreathProduct.rightHom_eq_right]
        exact twist_right hκ _ _ hd₂ c)
      (MonoidHom.ext_mint (by
        simp only [Φ, MonoidHom.comp_apply, Coprod.lift_apply_inr, zpowersHom_apply, toAdd_ofAdd,
          zpow_one, RegularWreathProduct.rightHom_eq_right]
        exact (twist_right hκ _ _ hd₁ _).trans (by simp)))) z
  let δ : CoprodInt ↥A₀ → P → V := fun z y => ((Φ z).left y).toAdd
  have hδ : IsCocycle f δ := fun u v y => by simp [δ, hΦr]
  have hsum : strandSum (fun j => f (strandIncl C (pp (a j)))) (fun j => g (pm (b j)))
      (fun j => dp (a j)) (fun j => dm (b j)) m = δ (r ^ kr) := by
    have h₁ : (fun j => g (pm (b j))) = fun j => f (Coprod.inl (α j)) :=
      funext fun j => by rw [hb, hfg]
    have h₂ : (fun j => dp (a j)) = fun j => δ (strandIncl C (pp (a j))) := funext fun j => by
      funext y
      show dp (a j) y = ((Φ (strandIncl C (pp (a j)))).left y).toAdd
      rw [hΦ, hp' (a j) (sp (pp (a j))) (hsp _).symm]
      simp [hχ]
    have h₃ : (fun j => dm (b j)) = fun j => δ (Coprod.inl (α j)) := funext fun j => by
      funext y
      rw [hm' (b j) (sm (α j)) (by rw [hsm, hb])]
      simp [δ, hΦi]
    rw [hr, hδ.map_strandWord, h₁, h₂, h₃]
  rw [hsum, hδ.map_pow, hδ.map_pow]
  let v : ℕ → V := fun i => δ r ((f r ^ i)⁻¹ * (f r * x))
  have hv : ∀ i, δ r ((f r ^ i)⁻¹ * x) = v (i + 1) := fun i => by
    simp [v, pow_succ', mul_assoc]
  simp only [hv]
  have hshift : v kr + ∑ i ∈ range kr, v i = v 0 + ∑ i ∈ range kr, v (i + 1) := by
    rw [add_comm (v kr), add_comm (v 0), ← sum_range_succ, ← sum_range_succ']
  rw [show v kr = v 0 by simp [v, hfr]] at hshift
  exact add_left_cancel hshift

/-- **The combination is not zero.**  In the quotient by the root the derivatives along the
strands times a derivative give the derivative of the product of the strands. -/
theorem combination_ne_zero {P V : Type*} [Group P] [AddCommGroup V] (f : CoprodInt ↥A₀ →* P)
    {η : ℕ → CoprodInt ↥C} {α : ℕ → ↥A₀} {m : ℕ} (hw : f (strandProduct η α m) = 1)
    {δ : CoprodInt ↥C → P → V}
        (hne : strandSum (fun q => f (strandIncl C (η q))) (fun q => f (Coprod.inl (α q)))
      (fun q => δ (η q)) (fun _ _ => 0) m 1 ≠ 0)
    {L : MonoidAlgebra ℤ (CoprodInt ↥C) →ₗ[ℤ] MonoidAlgebra ℤ (CoprodInt ↥C)}
    (hL : ∀ z x, δ z x = (L (single z 1)).coeff.sum
      fun h n => n • δ CoprodInt.gen (f (strandIncl C (CoprodInt.gen * h * z⁻¹)) * x))
    (ζ : Fin m → MonoidAlgebra ℤ (CoprodInt ↥C)) (μ : MonoidAlgebra ℤ (CoprodInt ↥C))
    (hζ : ∀ j, μ * ζ j = L (single (η j) 1)) :
    mapDomainRingHom ℤ f (∑ j : Fin m, mapDomainRingHom ℤ (strandIncl C) (ζ j) *
      single (strandProduct η α j) 1) ≠ 0 := by
  intro h0
  refine hne ?_
  set fC := f.comp (strandIncl C)
  set φ : P → V := fun y => δ CoprodInt.gen (fC CoprodInt.gen * y)
  have hμ : ∑ j : Fin m, mapDomainRingHom ℤ fC (L (single (η j) 1)) *
      single (f (strandProduct η α j)) 1 = 0 := by
    rw [← mul_zero (mapDomainRingHom ℤ fC μ), ← h0, map_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul, ← hζ, map_mul, mul_assoc, ← RingHom.comp_apply (mapDomainRingHom ℤ f),
      ← mapDomainRingHom_comp]
    simp [fC]
  rw [strandSum_zero_right, ← map_strandWord f, hw, ← Fin.sum_univ_eq_sum_range]
  refine Eq.trans ?_ ((congrArg (coeffSum φ) hμ).trans (map_zero _))
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [hL, ← coeffSum_apply, coeffSum_mul_single, mapDomainRingHom_apply, coeffSum_mapDomain]
  refine DFunLike.congr_fun (congrArg coeffSum (funext fun h => ?_)) _
  simp [φ, fC, map_mul, map_inv, map_strandWord f, mul_assoc]

/-- **The branch of a proper power.**  With the data of `exists_injective_primitive` and a root
as `exists_gauge_or_root` gives it, both sides map to a group in which the slope of distance
`dist ≥ 2` dies, agreeing on the surface, injectively on a group `B` of the first side with one
circle, which a retraction of the first side takes from one strand, if the product of the pairs
of circles is a commutator of the surface. -/
theorem exists_injective_root_branch (hA : IsLocallyIndicable ↥A₀) (ip : D →* Ip) (im : D →* Im)
    (cap : D →* ↥C) (pp : Ip →* CoprodInt ↥C) (pm : Im →* A)
    (hpp : ∀ d, pp (ip d) = Coprod.inl (cap d)) (hpm : ∀ d, pm (im d) = ((cap d : ↥A₀) : A))
    {m : ℕ} (hm0 : 0 < m) (e : ℕ → D) (e_num : e (2 * m) = e 0) (a : ℕ → Ip) (b : ℕ → Im)
    (conj_plus : ∀ j < m, a j * ip (e (2 * j)) * (a j)⁻¹ = ip (e (2 * j + 1)))
    (conj_minus : ∀ j < m, b j * im (e (2 * j + 1)) * (b j)⁻¹ = im (e (2 * j + 2)))
    (he : ∀ l ≤ 2 * m, cap (e l) = 1)
    (hcap : ∀ d, cap d = 1 → d ∈ Subgroup.normalClosure {d' | ∃ l ≤ 2 * m, d' = e l})
    (α : ℕ → ↥A₀) (hb : ∀ j, pm (b j) = α j)
    (hp : HasSections pp fun j : Fin m => ip (e (2 * j)))
    (hm : HasSections pm fun j : Fin m => im (e (2 * j + 1)))
    (hsurc : Function.Surjective cap) (hsur : Function.Surjective pp) (hA₀ : A₀ ≤ pm.range)
    (hkp : pp.ker ≤ Subgroup.normalClosure (Set.range fun j : Fin m => ip (e (2 * j))))
    (hkm : pm.ker ≤ Subgroup.normalClosure (Set.range fun j : Fin m => im (e (2 * j + 1))))
    (hprod : (List.ofFn fun j : Fin m => e (2 * j) * (e (2 * j + 1))⁻¹).prod ∈ commutator D)
    {dist : ℕ} (hdist : 2 ≤ dist) {k : ℤ} (hk : IsCoprime k (dist : ℤ))
    {r : CoprodInt ↥A₀} {kr : ℕ} (hkr : 0 < kr)
    (hr : r ^ kr = strandProduct (fun q => pp (a q)) α m)
    (hl : Function.Injective
      ((QuotientGroup.mk' (strandRelations (fun q => pp (a q)) α m 1)).comp Coprod.inl))
    (hi : Function.Injective
      ((QuotientGroup.mk' (strandRelations (fun q => pp (a q)) α m 1)).comp (strandIncl C)))
    (hlr : Function.Injective
      ((QuotientGroup.mk' (Subgroup.normalClosure {r})).comp Coprod.inl))
    {δr : CoprodInt ↥C → CoprodInt ↥A₀ ⧸ Subgroup.normalClosure {r} → ℚ}
    (hδr : IsCocycle ((QuotientGroup.mk' (Subgroup.normalClosure {r})).comp (strandIncl C)) δr)
    (hδr0 : ∀ c, δr (Coprod.inl c) = 0)
    (hne : strandSum
      (fun q => QuotientGroup.mk' (Subgroup.normalClosure {r}) (strandIncl C (pp (a q))))
      (fun q => QuotientGroup.mk' (Subgroup.normalClosure {r}) (Coprod.inl (α q)))
      (fun q => δr (pp (a q))) (fun _ _ => 0) m 1 ≠ 0)
    (hgauge : ∀ (V : Type u) [AddCommGroup V] [Module ℚ V] (dist : ℕ), 0 < dist →
      ∀ σ : CoprodInt ↥A₀ ⧸ strandRelations (fun q => pp (a q)) α m 1 → V,
        (∀ x, σ ((QuotientGroup.mk' (strandRelations (fun q => pp (a q)) α m 1) r)⁻¹ * x) = σ x) →
        let π := QuotientGroup.mk' (strandRelations (fun q => pp (a q)) α m 1)
        let a' := fun q => π (strandIncl C (pp (a q)))
        let b' := fun q => π (Coprod.inl (α q))
        ∃ d : CoprodInt ↥C → _ → V, IsCocycle (π.comp (strandIncl C)) d ∧
          (∀ c, d (Coprod.inl c) = 0) ∧ ∀ x, ∑ i ∈ range dist,
            strandSum a' b' (fun q => d (pp (a q))) (fun _ _ => 0) m
              ((strandWord a' b' m ^ i)⁻¹ * x) = σ x)
    {B : Type u} [Group B] (h : B →* Ip) (c : B) (ret : Ip →* Ip) (hret : pp.comp ret = pp)
    (l : Fin m) (hc : ret (ip (e (2 * l))) = h c)
    (hkill : ∀ j : Fin m, j ≠ l → ret (ip (e (2 * j))) = 1) (hfree : IsFreeGroup (pp.comp h).ker)
    (hker : (pp.comp h).ker ≤ Subgroup.normalClosure {c}) :
    ∃ (W : Type u) (_ : Group W) (ψp : Ip →* W) (ψm : Im →* W),
      (∀ d, ψp (ip d) = ψm (im d)) ∧
      strandWord (fun j => ψp (a j)) (fun j => ψm (b j)) m ^ dist * ψp (ip (e 0)) ^ k = 1 ∧
      Function.Injective (ψp.comp h) := by
  set π := QuotientGroup.mk' (strandRelations (fun q => pp (a q)) α m 1)
  obtain ⟨P, _, iQ, iA, hiQ, hiA, hQA, huniv⟩ := exists_base hl
  have hπw : π (strandProduct (fun q => pp (a q)) α m) = 1 := (QuotientGroup.eq_one_iff _).2
    (Subgroup.subset_normalClosure (by simp))
  have hbP : ∀ j, iA (pm (b j)) = iQ (π (Coprod.inl (α j))) := fun j => by
    rw [hb]; exact (hQA _).symm
  have hword : strandWord (fun j => iQ (π (strandIncl C (pp (a j))))) (fun j => iA (pm (b j))) m =
      iQ (strandWord (fun q => π (strandIncl C (pp (a q)))) (fun q => π (Coprod.inl (α q))) m) := by
    rw [map_strandWord iQ]
    exact strandWord_congr (fun _ _ => rfl) fun j _ => hbP j
  have hw : strandWord (fun q => π (strandIncl C (pp (a q)))) (fun q => π (Coprod.inl (α q))) m =
      1 := (map_strandWord π _ _ m).symm.trans hπw
  let F : Frame D Ip Im P :=
    { ip := ip
      im := im
      pp := (iQ.comp (π.comp (strandIncl C))).comp pp
      pm := iA.comp pm
      comm := fun d => by
        simp only [MonoidHom.comp_apply, hpp, hpm, Coprod.map_apply_inl]
        exact hQA _
      num := m
      num_pos := hm0
      e := e
      e_num := e_num
      a := a
      b := b
      conj_plus := conj_plus
      conj_minus := conj_minus
      dist := dist
      dist_pos := by omega
      word_pow := by
        show strandWord (fun j => iQ (π (strandIncl C (pp (a j))))) (fun j => iA (pm (b j))) m ^
          dist = 1
        rw [hword, hw, map_one, one_pow]
      map_e := fun l hl => by simp [hpp, he l hl]
      absorb := fun V _ ε hε h0 =>
        let ⟨dm, hdm, hd⟩ := exists_absorb_of_mem_normalClosure (p := _) im (iA.comp pm)
          (MonoidHom.ext fun d => by
            simp only [MonoidHom.comp_apply, hpp, hpm, Coprod.map_apply_inl]
            exact (hQA _).symm)
          (s := {d | ∃ l ≤ 2 * m, d = e l}) (fun _ ⟨l, hl, h⟩ => by simp [h, hpp, he l hl])
          (fun d hd => hcap d (by
            refine Coprod.inl_injective ((hiQ.comp hi) ?_)
            simpa [hpp] using hd))
          hε fun _ ⟨l, hl, h⟩ => h ▸ h0 l hl
        ⟨_, dm, IsCocycle.zero _, hdm, fun _ _ _ => rfl, fun d x => by rw [zero_add, hd]⟩ }
  have hFw : F.word = 1 := hword.trans ((congrArg iQ hw).trans iQ.map_one)
  have hgF : ∀ (V : Type u) [AddCommGroup V] [Module ℚ V] (σ : P → V),
      (∀ x, σ ((iQ (π r))⁻¹ * x) = σ x) → ∃ δ : Ip → P → V, IsCocycle F.pp δ ∧
        (∀ d x, δ (F.ip d) x = 0) ∧ ∀ x, F.orbitSum
          (strandSum (fun j => F.pp (F.a j)) (fun j => F.pm (F.b j)) (fun j => δ (F.a j))
            (fun _ _ => 0) F.num) x = σ x := fun V _ _ σ hσ => by
    obtain ⟨δ, hδ, hδ0, hsum⟩ := exists_gauge_of_injective hiQ
      ((π.comp (strandIncl C)).comp pp) (Set.range ip) a (fun q => π (Coprod.inl (α q))) m dist
      (w := strandWord (fun q => π (strandIncl C (pp (a q)))) (fun q => π (Coprod.inl (α q))) m)
      (z := π r) (fun τ hτ => by
        obtain ⟨d, hd, hd0, hd'⟩ := hgauge V dist (by omega) τ hτ
        exact ⟨fun i => d (pp i), hd.comp pp, Set.forall_mem_range.2 fun d' x => by
          show d (pp (ip d')) x = 0
          rw [hpp, hd0]; rfl, hd'⟩) σ hσ
    refine ⟨δ, hδ, fun d x => hδ0 _ ⟨d, rfl⟩ x, fun x => ?_⟩
    rw [← hsum x]
    show ∑ i ∈ range dist, _ = _
    rw [show (fun j => F.pm (F.b j)) = fun j => iQ (π (Coprod.inl (α j))) from funext hbP,
      hw, map_one, hFw]
    rfl
  obtain ⟨p, hp₀, hpd⟩ := Nat.exists_prime_and_dvd (by omega : dist ≠ 1)
  have hpk : ¬ (p : ℤ) ∣ k := fun hdvd => by
    have h1 := hk.isUnit_of_dvd' hdvd (Int.natCast_dvd_natCast.2 hpd)
    rw [Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast] at h1
    exact hp₀.ne_one h1
  have hrk : iQ (π r) ^ kr = 1 := by rw [← map_pow, ← map_pow, hr, hπw, map_one]
  -- The derivatives of the circles and the combination of the points.
  have he' : ∀ j : Fin m, pp (ip (e (2 * j))) = 1 := fun j => by
    simp [hpp, he _ (show 2 * (j : ℕ) ≤ 2 * m by omega)]
  obtain ⟨L, hL, -, hLmul, hLd⟩ := exists_rightDerivative ↥C
  obtain ⟨ζ, hadd, hconj, hval⟩ := exists_relativeDerivative hp he' hkp
  have hid : ∀ j : Fin m, L (single (pp (a l)) 1) * ζ (h c) j = L (single (pp (a j)) 1) :=
    fun j => hc ▸ derivative_circle ip cap hpp (fun i : Fin m => e (2 * i))
      (fun i : Fin m => e (2 * i + 1)) (fun i => a i) (fun i => conj_plus i i.2) he' hL hLmul hadd
      hconj hval ret hret l hkill hprod j
  set g : MonoidAlgebra ℤ P :=
    (∑ j : Fin m, mapDomainRingHom ℤ (iQ.comp (π.comp (strandIncl C))) (ζ (h c) j) *
      single (iQ (π (strandProduct (fun q => pp (a q)) α j))) 1).mapDomain fun u => u⁻¹
  have hbP' : ∀ j, F.prod j = iQ (π (strandProduct (fun q => pp (a q)) α j)) := fun j => by
    rw [map_strandWord π, map_strandWord iQ]
    exact strandWord_congr (fun _ _ => rfl) fun i _ => hbP i
  have hphc : pp (h c) = 1 := by rw [← hc, ← MonoidHom.comp_apply, hret, he']
  -- The combination is not zero modulo the root.
  set πr := QuotientGroup.mk' (Subgroup.normalClosure {r})
  have hπr : πr r = 1 := (QuotientGroup.eq_one_iff _).2
    (Subgroup.subset_normalClosure (Set.mem_singleton _))
  have hπrw : πr (strandProduct (fun q => pp (a q)) α m) = 1 := by
    rw [← hr, map_pow, hπr, one_pow]
  obtain ⟨P', _, iQ', iA', hiQ', -, hQA', -⟩ := exists_base hlr
  let fr : CoprodInt ↥A₀ ⧸ strandRelations (fun q => pp (a q)) α m 1 →*
      CoprodInt ↥A₀ ⧸ Subgroup.normalClosure {r} :=
    QuotientGroup.lift _ πr (Subgroup.normalClosure_le_normal
      (Set.singleton_subset_iff.2 (by simpa using hπrw)))
  obtain ⟨π₁, hπ₁⟩ := huniv (iQ'.comp fr) iA' fun x => hQA' x
  have hg : mapDomainRingHom ℤ π₁ g ≠ 0 := by
    intro h0
    refine combination_ne_zero πr hπrw (δ := δr) hne
      (hLd _ δr hδr fun c x => congrFun (hδr0 c) x) (fun j => ζ (h c) j) _ hid ?_
    refine MonoidAlgebra.mapDomain_injective hiQ' (MonoidAlgebra.mapDomain_injective
      (inv_injective (G := P')) (Eq.trans ?_ (h0.trans ?_)))
    · have hπ₁' : ∀ z, π₁ (iQ (π z)) = iQ' (πr z) := fun z => DFunLike.congr_fun hπ₁ (π z)
      rw [show mapDomainRingHom ℤ π₁ g = MonoidAlgebra.mapDomain (fun u => u⁻¹)
          (mapDomainRingHom ℤ π₁
          (∑ j : Fin m, mapDomainRingHom ℤ (iQ.comp (π.comp (strandIncl C))) (ζ (h c) j) *
            single (iQ (π (strandProduct (fun q => pp (a q)) α j))) 1)) by
        simp only [g, mapDomainRingHom_apply, mapDomain_mapDomain]
        congr 1
        funext u
        simp, ← mapDomainRingHom_apply ℤ iQ']
      congr 1
      simp only [map_sum, map_mul, mapDomainRingHom_apply, mapDomain_mapDomain, mapDomain_single,
        hπ₁']
      refine sum_congr rfl fun j _ => ?_
      congr 2
      funext z
      simp [hπ₁']
    · simp
  obtain ⟨W, _, φp, φm, hag, hrel, hinj⟩ := F.exists_injective_root hFw (iQ (π r))
    (hp.comp_injective (ι := iQ.comp (π.comp (strandIncl C))) (hiQ.comp hi))
    (hm.comp_injective hiA) hgF hkr hrk
    (fun dp dm hdp hdm hag h0 x => strandSum_root_mul_eq ip im cap pp pm hpp hpm e a b conj_plus
      conj_minus he hsurc hsur hA₀ hkp hkm α hb (iQ.comp π) iA (fun x => hQA x) hr hrk hdp hdm
      hag h0 x)
    (k := k) (iQ.comp (π.comp (strandIncl C))) h c g
    (fun ψ hψ X hX => by
      rw [map_eq_fibre_of_derivative (levelKappa_commute 0) he' hkp hadd hconj hval
        (iQ.comp (π.comp (strandIncl C))) ψ hψ _ (fun j => hX j j.2) hphc]
      congr 1
      funext x
      simp only [hbP']
      exact coeffSum_inv_mul_single _ _ _ X x)
    (fun b' => ⟨pp (h b'), rfl⟩)
    ((MonoidHom.ker_comp_of_injective (pp.comp h) (iQ.comp (π.comp (strandIncl C)))
      (hiQ.comp hi)) ▸ hfree)
    ((MonoidHom.ker_comp_of_injective (pp.comp h) (iQ.comp (π.comp (strandIncl C)))
      (hiQ.comp hi)).le.trans hker)
    (fun T₀ a' c' hc' hrel' => eq_zero_and_eq_zero_of_root_equation T₀
      (ι := iQ.comp (π.comp (strandIncl C))) (hiQ.comp hi)
      (CoprodInt.isLocallyIndicable (hA.of_injective C.subtype C.subtype_injective)) π₁
      (r := iQ (π r))
      (by rw [← MonoidHom.comp_apply, hπ₁]; exact (congrArg iQ' hπr).trans (map_one _))
      hkr hp₀ hpk hg hpd (sum_single_mul_eq_zero hrk hc') hrel')
  exact ⟨W, inferInstance, φp, φm, hag, hrel, hinj⟩

end Manifold3.CyclicSurgery.Tower
