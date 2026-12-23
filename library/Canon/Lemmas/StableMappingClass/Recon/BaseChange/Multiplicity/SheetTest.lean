/-
Test germs on a sheet across a closed set.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Uniqueness
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.Cover
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.Germ
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.Orientation
import Canon.Lemmas.StableMappingClass.Recon.Detection.StratumClass

/-!
# The test germ of a sheet

Let an open map `φ` of the ball of `ℂ^(a+b)` meet a closed set `S` in the axis of the last `b`
coordinates, which it determines, and let a piece `r : Z → S` be that axis near the centre.  The
point cocycle of the last coordinates gives a germ along `S` supported near the centre.  When the
numbers with which the centres and the slice across `S` are counted multiply up, the product with
a cocycle of degree `2 a` supported on `S` and the pull-back to the piece have equal integrals.

Route: on the sheet the germ is pulled back from the last coordinates, so the product, corrected
to vanish off the centre, has the value of the orientation of a product.

## Main definitions

* `StableMappingClass.Recon.ballAxis`: the axis of the last coordinates.

## Main results

* `StableMappingClass.Recon.exists_ball_pointCocycle`: point cocycles of a ball.
* `StableMappingClass.Recon.exists_test_of_sheet`: the germ.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology DirectSum
open Function ModuliIntersectionData StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Recon

/-- An affine positive simplex of the ball in a given degree. -/
theorem exists_positiveSimplex (d : ℕ) {k : ℕ} (hk : k = 2 * d) :
    ∃ p, IsPositiveSimplexAtZero (d := d) p ∧
      ∃ s : (TopCat.toSSet.obj (TopCat.of (Metric.ball (0 : Fin d → ℂ) 1))) _⦋k⦌,
        ∀ t, (SingularSimplex.toMap s t : Fin d → ℂ) =
          SingularSimplex.affine (p ∘ Fin.cast (by omega)) t := by
  subst hk
  obtain ⟨p, hp⟩ := exists_isPositiveSimplexAtZero d
  refine ⟨p, hp, SingularSimplex.ofMap ⟨fun t => ⟨_, affine_mem_ball hp.1 id t⟩,
    (SingularSimplex.affine (p ∘ id)).continuous.subtype_mk _⟩, fun t => ?_⟩
  rw [SingularSimplex.toMap_ofMap]
  rfl

/-- The count of a centre, with the value read on the ball. -/
theorem value_of_countsPoint {W : Type u} [TopologicalSpace W] {d k : ℕ} (hk : k = 2 * d)
    (φ : C(Metric.ball (0 : Fin d → ℂ) 1, W)) {c : ℕ} {J : ComplexCohomology W →ₗ[ℂ] ℂ}
    (hJ : CountsPoint φ c J) (v : singularCocyclesB ℂ W ℂ k)
    (hv : IsVanishingOn v.1 {φ (ballZero d)}ᶜ) {p : Fin (2 * d + 1) → (Fin d → ℂ)}
    (hp : IsPositiveSimplexAtZero p)
    {s : (TopCat.toSSet.obj (TopCat.of (Metric.ball (0 : Fin d → ℂ) 1))) _⦋k⦌}
    (hs : ∀ t, (SingularSimplex.toMap s t : Fin d → ℂ) =
      SingularSimplex.affine (p ∘ Fin.cast (by omega)) t) :
    J (ComplexCohomology.of k (Submodule.Quotient.mk v)) * c =
      singularCochainTransport ℂ φ k v.1 s := by
  subst hk
  refine hJ p hp _ (fun w hw => ?_) v (mem_relativeCochains_iff_isVanishingOn.2 hv)
  change SingularSimplex.toMap (SingularSimplex.ofMap (φ.comp (SingularSimplex.toMap s))) w = _
  rw [SingularSimplex.toMap_ofMap]
  refine congrArg φ (Subtype.ext ((hs w).trans ?_))
  simp [affine_eq_sum_complex]

/-- **The point cocycle of a ball**, with the value one on positive simplices. -/
theorem exists_ball_pointCocycle (b : ℕ) :
    ∃ τ : singularCochain (Metric.ball (0 : Fin b → ℂ) 1) ℂ (2 * b),
      IsRelCocycleOn {ballZero b} univ τ ∧ ∀ p, IsPositiveSimplexAtZero p → ∀ s,
        IsAffineSimplex id p s → τ s = 1 := by
  obtain ⟨p, hp⟩ := exists_isPositiveSimplexAtZero b
  suffices h : ∃ τ : singularCochain (Metric.ball (0 : Fin b → ℂ) 1) ℂ (2 * b),
      IsRelCocycleOn {ballZero b} univ τ ∧ ∃ s, IsAffineSimplex id p s ∧ τ s = 1 by
    obtain ⟨τ, hτ, s, hs, h1⟩ := h
    exact ⟨τ, hτ, fun p' hp' s' hs' =>
      (value_eq_of_isPositiveSimplexAtZero hτ hp' hp hs' hs).trans h1⟩
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · obtain ⟨s, hs⟩ := exists_isAffineSimplex
      (continuous_id (X := Metric.ball (0 : Fin 0 → ℂ) 1)) hp
    exact ⟨(constantCocycle ℂ _ (1 : ℂ)).1, ⟨fun σ hσ => absurd
      (show SingularSimplex.toMap σ default = ballZero 0 from Subsingleton.elim _ _)
      (hσ default).2,
      isVanishingOn_univ_iff.2 (mem_singularCocycles_iff.1 (constantCocycle ℂ _ (1 : ℂ)).2)⟩,
      s, hs, rfl⟩
  · obtain ⟨σ, hσ, hor⟩ := exists_ballSimplex
      (IsOpenEmbedding.id (X := Metric.ball (0 : Fin b → ℂ) 1)) hp
    obtain ⟨τ, hτ, hτ0, hτ1⟩ := exists_cocycle_ballSimplex hb.ne'
      (IsOpenEmbedding.id (X := Metric.ball (0 : Fin b → ℂ) 1)) hor
    refine ⟨τ, ⟨hτ0.mono fun x hx => hx.2, isVanishingOn_univ_iff.2 hτ⟩, _, fun w hw => ?_, hτ1⟩
    change SingularSimplex.toMap (SingularSimplex.ofMap _) w = _
    rw [SingularSimplex.toMap_ofMap]
    refine (ballChart_map IsOpenEmbedding.id _).trans (Subtype.ext ((hσ w).trans ?_))
    simp [affine_eq_sum_complex]

variable {W Z : Type u} [TopologicalSpace W] [TopologicalSpace Z] {a b : ℕ}

/-- The axis of the last coordinates. -/
def ballAxis (a b : ℕ) : C(Metric.ball (0 : Fin b → ℂ) 1, Metric.ball (0 : Fin (a + b) → ℂ) 1) :=
  (ballPair a b).comp ((ContinuousMap.const _ (ballZero a)).prodMk (ContinuousMap.id _))

/-- **The test germ of a sheet.** -/
theorem exists_test_of_sheet (ha : a ≠ 0) {S : Set W} (hS : IsClosed S)
    {u : singularCochain W ℂ (2 * a)} (hu : IsRelCocycleOn S univ u)
    (φ : C(Metric.ball (0 : Fin (a + b) → ℂ) 1, W)) (hφ : IsOpenMap φ)
    (hwd : ∀ v v', φ v = φ v' → ballSnd a b v = ballSnd a b v')
    (hφS : ∀ v, φ v ∈ S ↔ ballFst a b v = ballZero a) {K : Set W} (hK : IsClosed K)
    (hφK : ∀ v, φ v ∈ K ↔ ballSnd a b v = ballZero b)
    (hKS : ∀ x ∈ K, x ∈ S → x = φ (ballZero (a + b)))
    {J : ComplexCohomology W →ₗ[ℂ] ℂ} {cW : ℕ} (hJ : CountsPoint φ cW J)
    {I : ComplexCohomology Z →ₗ[ℂ] ℂ} {cZ : ℕ} (r : C(Z, W)) (hr : ∀ z, r z ∈ S)
    (ψ : C(Metric.ball (0 : Fin b → ℂ) 1, Z)) (hI : CountsPoint ψ cZ I)
    (hψ : ∀ i, r (ψ i) = φ (ballAxis a b i))
    (hz : ∀ z, r z = φ (ballZero (a + b)) → z = ψ (ballZero b)) {cY : ℕ}
    (hV : ∀ p, IsPositiveSimplexAtZero p → ∀ s, IsAffineSimplex id p s →
      singularCochainTransport ℂ (φ.comp (ballSlice a b)) (2 * a) u s = cY)
    (hcard : cY * cZ = cW) (hcY : cY ≠ 0) (hcZ : cZ ≠ 0) {n : ℕ} (hn : 2 * a + 2 * b = n) :
    ∃ (d : singularCochain W ℂ (2 * b)) (v : singularCocyclesB ℂ W ℂ n)
      (w : singularCocyclesB ℂ Z ℂ (2 * b)), IsGermExtension u S d v.1 ∧ IsVanishingOn d Kᶜ ∧
      w.1 = singularCochainTransport ℂ r (2 * b) d ∧
      J (ComplexCohomology.of n (Submodule.Quotient.mk v)) =
        I (ComplexCohomology.of (2 * b) (Submodule.Quotient.mk w)) ∧
      I (ComplexCohomology.of (2 * b) (Submodule.Quotient.mk w)) ≠ 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨τ, hτ, hτ1⟩ := exists_ball_pointCocycle b
  -- the last coordinates on the sheet
  let U := range φ
  have hU : IsOpen U := hφ.isOpen_range
  let φU : C(Metric.ball (0 : Fin (a + b) → ℂ) 1, U) :=
    ⟨rangeFactorization φ, φ.continuous.subtype_mk _⟩
  have hquot : IsQuotientMap φU := (hφ.subtype_mk (fun v => mem_range_self v)).isQuotientMap
    φU.continuous (rangeFactorization_surjective)
  let pick : U → Metric.ball (0 : Fin (a + b) → ℂ) 1 := surjInv rangeFactorization_surjective
  have hpick : ∀ x : U, φ (pick x) = x := fun x =>
    congrArg Subtype.val (surjInv_eq rangeFactorization_surjective x)
  let q : C(U, Metric.ball (0 : Fin b → ℂ) 1) := ⟨fun x => ballSnd a b (pick x),
    hquot.continuous_iff.2 ((ballSnd a b).continuous.congr fun v => (hwd _ _ (hpick _)).symm)⟩
  have hq : q.comp φU = ballSnd a b := ContinuousMap.ext fun v => hwd _ _ (hpick _)
  obtain ⟨d, hd, hdK, hdU⟩ := exists_cocycle_off hU hK q (fun x hx h => hx
    (by rw [← hpick x]; exact (hφK _).2 h)) hτ
  set N := U ∪ Kᶜ
  have hN : IsOpen N := hU.union hK.isOpen_compl
  have hSN : S ⊆ N := fun x hx =>
    (em (x ∈ K)).imp (fun h => (hKS x h hx).symm ▸ mem_range_self _) id
  obtain ⟨v, hv, hvS, hvN, hvK⟩ := exists_extension_cup hS hN hSN (s := 2 * a) (j := 2 * b) hn
    (even_two_mul a) hu hd
  have hvK : IsVanishingOn v Kᶜ := hvK _ subset_union_right hdK
  have hdφ : singularCochainTransport ℂ φ (2 * b) d =
      singularCochainMap ℂ ℂ (2 * b) (ballSnd a b) τ := by
    rw [show φ = (subsetInclusion U).comp φU from ContinuousMap.ext fun v => rfl,
      ← singularCochainTransport_comp, singularCochainTransport_eq_map (subsetInclusion U), hdU,
      singularCochainTransport_comp, hq, singularCochainTransport_eq_map]
  have hw : singularCochainTransport ℂ r (2 * b) d ∈ singularCocyclesB ℂ Z ℂ (2 * b) := by
    rw [mem_singularCocycles_iff, ← singularCochainTransport_singularCoboundary]
    exact isVanishingOn_univ_iff.1 ((isVanishingOn_transport r hd.2).mono fun z _ => hSN (hr z))
  refine ⟨d, ⟨v, mem_singularCocycles_iff.2 hv⟩, ⟨_, hw⟩, ⟨N, hN, hSN, hd,
    ⟨hvS.mono fun x hx => hx.2, isVanishingOn_univ_iff.2 hv⟩,
    killsRelCycles_of_isVanishingOn hvN⟩, hdK, rfl, ?_⟩
  -- the integral over the piece
  obtain ⟨pb, hpb, sb, hsb⟩ := exists_positiveSimplex b (rfl : 2 * b = 2 * b)
  have hsb' : IsAffineSimplex id pb sb := fun t ht => Subtype.ext ((hsb t).trans (by
    simp [affine_eq_sum_complex]))
  have hIw : I (ComplexCohomology.of (2 * b) (Submodule.Quotient.mk
      (⟨_, hw⟩ : singularCocyclesB ℂ Z ℂ (2 * b)))) * cZ = 1 := by
    rw [value_of_countsPoint rfl ψ hI ⟨_, hw⟩
      ((isVanishingOn_transport r hdK).mono fun z hz' h => hz' (hz z (hKS _ h (hr z)))) hpb hsb,
      singularCochainTransport_comp,
      show r.comp ψ = φ.comp (ballAxis a b) from ContinuousMap.ext hψ,
      ← singularCochainTransport_comp, hdφ, singularCochainTransport_eq_map (ballAxis a b),
      ← LinearMap.comp_apply, ← singularCochainMap_comp,
      show (ballSnd a b).comp (ballAxis a b) = ContinuousMap.id _ from
        ContinuousMap.ext fun i => ballSnd_ballPair (ballZero a, i),
      singularCochainMap_id, LinearMap.id_apply]
    exact hτ1 pb hpb sb hsb'
  -- the correction and its value
  obtain ⟨ζ, hζS, hζK, hζ⟩ := exists_isVanishingOn_sub_coboundary_union (R := ℂ)
    hS.isOpen_compl hK.isOpen_compl v hvS hvK (fun σ _ => congrFun hv σ)
  set v' : singularCochain W ℂ (k + 1) := v - singularCoboundary ℂ W ℂ k ζ with hv'
  have hv'0 : IsVanishingOn v' {φ (ballZero (a + b))}ᶜ := hζ.mono fun x hx => by
    by_cases h : x ∈ S
    · exact Or.inr fun hxK => hx (hKS x hxK h)
    · exact Or.inl h
  have hv'c : v' ∈ singularCocyclesB ℂ W ℂ (k + 1) := Submodule.sub_mem _
    (mem_singularCocycles_iff.2 hv)
    (mem_singularCocycles_iff.2 (singularCoboundary_sq_apply ℂ W ℂ _ ζ))
  have hclass : (Submodule.Quotient.mk ⟨v, mem_singularCocycles_iff.2 hv⟩ :
      singularCohomologyB ℂ W ℂ (k + 1)) = Submodule.Quotient.mk ⟨v', hv'c⟩ := by
    refine (Submodule.Quotient.eq _).2 ?_
    rw [Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sub,
      show v - v' = singularCoboundary ℂ W ℂ k ζ from sub_sub_cancel _ _]
    exact ⟨ζ, rfl⟩
  obtain ⟨pn, hpn, sn, hsn⟩ := exists_positiveSimplex (a + b) (k := k + 1) (by omega)
  obtain ⟨pa, hpa⟩ := exists_isPositiveSimplexAtZero a
  obtain ⟨sa, hsa⟩ := exists_isAffineSimplex
    (continuous_id (X := Metric.ball (0 : Fin a → ℂ) 1)) hpa
  set T := singularCochainTransport ℂ φ (2 * a) u
  have hT : IsRelCocycleOn (ballFst a b ⁻¹' {ballZero a}) univ T := by
    refine ⟨(isVanishingOn_transport φ hu.1).mono fun x hx =>
      ⟨mem_univ _, fun h => hx.2 ((hφS x).1 h)⟩, ?_⟩
    rw [← singularCochainTransport_singularCoboundary]
    exact (isVanishingOn_transport φ hu.2).mono fun x _ => mem_univ _
  set χ := cochainCupAux (LinearMap.mul ℂ ℂ) (2 * a) (2 * b) (k + 1) T
    (singularCochainMap ℂ ℂ (2 * b) (ballSnd a b) τ)
  have hcup : singularCochainTransport ℂ φ (k + 1) v' = χ -
      singularCoboundary ℂ _ ℂ k (singularCochainTransport ℂ φ k ζ) := by
    have h : singularCochainTransport ℂ φ (k + 1)
        (v - cochainCupAux (LinearMap.mul ℂ ℂ) (2 * a) (2 * b) (k + 1) u d) = 0 :=
      isVanishingOn_univ_iff.1
        ((isVanishingOn_transport φ hvN).mono fun x _ => Or.inl (mem_range_self x))
    rw [map_sub, singularCochainTransport_cochainCupAux, hdφ, sub_eq_zero] at h
    rw [hv', map_sub, h, singularCochainTransport_singularCoboundary]
  have hval : singularCochainTransport ℂ φ (k + 1) v' sn = cY := by
    rw [hcup, value_cup_eq_mul (by omega) hT hτ
      ((isVanishingOn_transport φ hζS).mono fun x hx h => hx ((hφS x).1 h))
      ((isVanishingOn_transport φ hζK).mono fun x hx h => hx ((hφK x).1 h))
      (by
        rw [← hcup]
        refine (isVanishingOn_transport φ hv'0).mono fun x hx h => hx ?_
        have h1 := (hφS x).1 (h ▸ (hφS _).2 (Subtype.ext (by simp [ballFst])))
        have h2 := (hφK x).1 (h ▸ (hφK _).2 (Subtype.ext (by simp [ballSnd])))
        refine Subtype.ext ((splitCoord a b).injective (Prod.ext ?_ ?_))
        · exact (congrArg Subtype.val h1).trans (by simp)
        · exact (congrArg Subtype.val h2).trans (by simp))
      hpa hsa hpb hsb' hpn hsn, hτ1 pb hpb sb hsb', mul_one,
      ← singularCochainTransport_eq_map, singularCochainTransport_comp]
    exact hV pa hpa sa hsa
  have hJv := value_of_countsPoint (by omega) φ hJ ⟨v', hv'c⟩ hv'0 hpn hsn
  rw [hval, ← hcard, Nat.cast_mul] at hJv
  rw [hclass]
  refine ⟨mul_right_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.2 hcY) (Nat.cast_ne_zero.2 hcZ))
    (hJv.trans ?_), fun h0 => ?_⟩
  · rw [mul_comm (cY : ℂ), ← mul_assoc, hIw, one_mul]
  · rw [h0, zero_mul] at hIw
    exact zero_ne_one hIw

end StableMappingClass.Recon
