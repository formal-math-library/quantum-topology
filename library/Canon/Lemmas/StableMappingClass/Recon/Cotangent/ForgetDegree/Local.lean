/-
Push-forward in degree zero read on a slice of a fibred chart.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.Germ
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.Orientation
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Slicing
import Canon.Lemmas.StableMappingClass.Recon.Detection.StratumClass
import Canon.Lemmas.StableMappingClass.Recon.Pushforward.Basic
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Uniqueness

/-!
# A class of degree two near one fibre

Let a chart `Φ` of the total space lie over a chart `Ψ` of the base by the first coordinates.  A
point cocycle of the last coordinate gives a cocycle near the fibre over the centre, vanishing off
the slice where that coordinate is zero.  A class of degree two pushing forward to a number which
is near the fibre `c` times this cocycle has that number equal to `c` times the quotient of the
two multiplicities.

Route: the product with the pull-back of a point cocycle of the base vanishes off the centre of
`Φ` up to a coboundary, and there it has the value of the product of the two point cocycles.

## Main definitions

* `StableMappingClass.Recon.chartSlice Φ`: the closure of the slice.

## Main results

* `exists_sliceGerm`: the cocycle near the fibre.
* `mul_eq_mul_of_isNullNear_sub_smul`: the value of the push-forward.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Metric Topology DirectSum
open ModuliIntersectionData StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Recon

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {d : ℕ} {f : C(X, Y)}
  {Φ : C(ball (0 : Fin (d + 1) → ℂ) 1, X)} {Ψ : C(ball (0 : Fin d → ℂ) 1, Y)}

/-- The closure of the slice where the last coordinate of the chart vanishes. -/
def chartSlice (Φ : C(ball (0 : Fin (d + 1) → ℂ) 1, X)) : Set X :=
  closure (Φ '' (ballSnd d 1 ⁻¹' {ballZero 1}))

/-- In the chart the slice is the zero set of the last coordinate. -/
theorem apply_mem_chartSlice_iff (hΦ : IsOpenEmbedding Φ) (b : ball (0 : Fin (d + 1) → ℂ) 1) :
    Φ b ∈ chartSlice Φ ↔ ballSnd d 1 b = ballZero 1 := by
  rw [chartSlice, ← mem_preimage, ← hΦ.isInducing.closure_eq_preimage_closure_image,
    (isClosed_singleton.preimage (ballSnd d 1).continuous).closure_eq, mem_preimage,
    mem_singleton_iff]

/-- The slice meets the fibre over the centre only at the centre. -/
theorem eq_of_mem_chartSlice [T2Space X] (hΨ : IsOpenEmbedding Ψ)
    (hcomm : ∀ b, f (Φ b) = Ψ (ballFst d 1 b)) {x : X} (hx : x ∈ chartSlice Φ)
    (hfx : f x = Ψ (ballZero d)) : x = Φ (ballZero (d + 1)) := by
  by_contra hne
  obtain ⟨O, O', hO, hO', hxO, h0O', hdisj⟩ := t2_separation hne
  have h00 : ballPair d 1 (ballZero d, ballZero 1) = ballZero (d + 1) :=
    Subtype.ext ((splitCoord d 1).symm.map_zero)
  set V := (fun b => Φ (ballPair d 1 (b, ballZero 1))) ⁻¹' O'
  have hV : IsOpen V := hO'.preimage (by fun_prop)
  have hfxV : f x ∈ Ψ '' V := ⟨ballZero d, by
    show Φ (ballPair d 1 (ballZero d, ballZero 1)) ∈ O'
    rwa [h00], hfx.symm⟩
  obtain ⟨z, ⟨hzO, hzV⟩, b, hb, rfl⟩ := mem_closure_iff.1 hx (O ∩ f ⁻¹' (Ψ '' V))
    (hO.inter ((hΨ.isOpenMap V hV).preimage f.continuous)) ⟨hxO, hfxV⟩
  obtain ⟨b', hb', he⟩ := hzV
  rw [hcomm] at he
  obtain rfl := hΨ.injective he
  refine disjoint_left.1 hdisj hzO ?_
  have hbeq : b = ballPair d 1 (ballFst d 1 b, ballZero 1) := by
    conv_rhs => rw [← mem_singleton_iff.1 hb]
    exact Subtype.ext ((splitCoord d 1).symm_apply_apply b.1).symm
  rw [hbeq]
  exact hb'

/-- **The cocycle of the slice.**  A point cocycle of the last coordinate gives a cocycle on an
open set containing the fibre over the centre and the chart, vanishing off the slice. -/
theorem exists_sliceGerm [T2Space X] (hΦ : IsOpenEmbedding Φ) (hΨ : IsOpenEmbedding Ψ)
    (hcomm : ∀ b, f (Φ b) = Ψ (ballFst d 1 b)) {τ : singularCochain (ball (0 : Fin 1 → ℂ) 1) ℂ 2}
    (hτ : IsRelCocycleOn {ballZero 1} univ τ) :
    ∃ (N : Set X) (δ : singularCochain X ℂ 2), IsOpen N ∧ f ⁻¹' {Ψ (ballZero d)} ⊆ N ∧
      range Φ ⊆ N ∧ (chartSlice Φ)ᶜ ⊆ N ∧ IsRelCocycleOn univ N δ ∧
      IsVanishingOn δ (chartSlice Φ)ᶜ ∧
      singularCochainTransport ℂ Φ 2 δ = singularCochainTransport ℂ (ballSnd d 1) 2 τ := by
  let i := hΦ.isEmbedding.toHomeomorph
  let q : C(range Φ, ball (0 : Fin 1 → ℂ) 1) :=
    ⟨fun x => ballSnd d 1 (i.symm x), (ballSnd d 1).continuous.comp i.symm.continuous⟩
  have hq : ∀ x : range Φ, (x : X) ∉ chartSlice Φ → q x ≠ ballZero 1 := by
    rintro ⟨_, b, rfl⟩ hb he
    refine hb ((apply_mem_chartSlice_iff hΦ b).2 ?_)
    exact (congrArg (ballSnd d 1) (i.symm_apply_apply b)).symm.trans he
  obtain ⟨δ, hδ, hδK, hδU⟩ :=
    exists_cocycle_off (K := chartSlice Φ) hΦ.isOpen_range isClosed_closure q hq hτ
  refine ⟨range Φ ∪ (chartSlice Φ)ᶜ, δ, hΦ.isOpen_range.union isClosed_closure.isOpen_compl,
    fun x hx => ?_, subset_union_left, subset_union_right, hδ, hδK, ?_⟩
  · by_cases hxK : x ∈ chartSlice Φ
    · exact Or.inl ⟨_, (eq_of_mem_chartSlice hΨ hcomm hxK hx).symm⟩
    · exact Or.inr hxK
  · let Φ' : C(ball (0 : Fin (d + 1) → ℂ) 1, range Φ) := ⟨i, i.continuous⟩
    have h := congrArg (singularCochainTransport ℂ Φ' 2) hδU
    rw [← singularCochainTransport_eq_map, singularCochainTransport_comp,
      singularCochainTransport_comp] at h
    rwa [show (subsetInclusion (range Φ)).comp Φ' = Φ from ContinuousMap.ext fun b => rfl,
      show q.comp Φ' = ballSnd d 1 from ContinuousMap.ext fun b =>
        congrArg (ballSnd d 1) (i.symm_apply_apply b)] at h

variable [T2Space X] [T2Space Y] {I : ComplexCohomology X →ₗ[ℂ] ℂ}
  {J : ComplexCohomology Y →ₗ[ℂ] ℂ} {a a' : ℕ}

/-- **The value of the push-forward.** -/
theorem mul_eq_mul_of_isNullNear_sub_smul (hΦ : IsOpenEmbedding Φ)
    (hΨ : IsOpenEmbedding Ψ) (hcomm : ∀ b, f (Φ b) = Ψ (ballFst d 1 b))
    (ha : CountsPoint Φ a I) (ha' : CountsPoint Ψ a' J)
    {ω : singularCocyclesB ℂ Y ℂ (2 * d)} (hω : IsVanishingOn ω.1 {Ψ (ballZero d)}ᶜ)
    {p : Fin (2 * d + 1) → (Fin d → ℂ)} (hp : IsPositiveSimplexAtZero p)
    {sa : (TopCat.toSSet.obj (TopCat.of (ball (0 : Fin d → ℂ) 1))) _⦋2 * d⦌}
    (hsa : IsAffineSimplex id p sa)
    (hω1 : singularCochainTransport ℂ Ψ (2 * d) ω.1 sa = 1)
    {τ : singularCochain (ball (0 : Fin 1 → ℂ) 1) ℂ 2}
    (hτ : IsRelCocycleOn {ballZero 1} univ τ)
    {q : Fin (2 * 1 + 1) → (Fin 1 → ℂ)} (hq : IsPositiveSimplexAtZero q)
    {sb : (TopCat.toSSet.obj (TopCat.of (ball (0 : Fin 1 → ℂ) 1))) _⦋2 * 1⦌}
    (hsb : IsAffineSimplex id q sb) (hτ1 : τ sb = 1)
    {N : Set X} {δ : singularCochain X ℂ 2} (hN : IsOpen N)
    (hFN : f ⁻¹' {Ψ (ballZero d)} ⊆ N) (hΦN : range Φ ⊆ N) (hKN : (chartSlice Φ)ᶜ ⊆ N)
    (hδ : IsRelCocycleOn univ N δ) (hδK : IsVanishingOn δ (chartSlice Φ)ᶜ)
    (hδΦ : singularCochainTransport ℂ Φ 2 δ = singularCochainTransport ℂ (ballSnd d 1) 2 τ)
    {e : singularCocyclesB ℂ X ℂ 2} {lam : ℂ}
    (hpush : IsPushforward f I J (ComplexCohomology.of 2 (Submodule.Quotient.mk e)) (lam • 1))
    {c : ℂ} (hnull : IsNullNear (f ⁻¹' {Ψ (ballZero d)}) (e.1 - c • δ)) :
    lam * a = c * a' := by
  classical
  set S := f ⁻¹' {Ψ (ballZero d)}
  have hS : IsClosed S := isClosed_singleton.preimage f.continuous
  set u := singularCocycleMap ℂ ℂ (2 * d) f ω
  have huS : IsVanishingOn u.1 Sᶜ := by
    rw [coe_singularCocycleMap]
    exact hω.singularCochainMap ℂ f
  have hu : IsRelCocycleOn S univ u.1 := ⟨huS.mono fun x hx => hx.2, isVanishingOn_univ_iff.2
    (mem_singularCocycles_iff.1 u.2)⟩
  -- the product of the point cocycle and the slice
  obtain ⟨v, hv, hvS, hvN, hvO⟩ := exists_extension_cup hS hN hFN
    (show 2 * d + 2 = 2 * d + 1 + 1 by omega) (even_two_mul d) hu hδ
  have hvK : IsVanishingOn v (chartSlice Φ)ᶜ := hvO _ hKN hδK
  obtain ⟨ζ, hζS, hζK, hζ⟩ := exists_isVanishingOn_sub_coboundary_union (R := ℂ)
    hS.isOpen_compl (isClosed_closure (s := Φ '' (ballSnd d 1 ⁻¹' {ballZero 1}))).isOpen_compl v
    hvS hvK (by rw [hv]; exact isVanishingOn_zero _ _)
  set v' : singularCocyclesB ℂ X ℂ (2 * d + 1 + 1) :=
    ⟨v - singularCoboundary ℂ X ℂ (2 * d + 1) ζ, mem_singularCocycles_iff.2 (by
      rw [map_sub, hv, singularCoboundary_singularCoboundary, sub_zero])⟩
  have hv0 : IsVanishingOn v'.1 {Φ (ballZero (d + 1))}ᶜ := hζ.mono fun x hx => by
    by_cases hxK : x ∈ chartSlice Φ
    · exact Or.inl fun hxS => hx (eq_of_mem_chartSlice hΨ hcomm hxK hxS)
    · exact Or.inr hxK
  -- its value on a positive simplex of the chart
  have hfst : f.comp Φ = Ψ.comp (ballFst d 1) := ContinuousMap.ext hcomm
  have hT : IsRelCocycleOn (ballFst d 1 ⁻¹' {ballZero d}) univ
      (singularCochainTransport ℂ (f.comp Φ) (2 * d) ω.1) := by
    refine ⟨(isVanishingOn_transport (f.comp Φ) hω).mono fun w hw h1 =>
      hw.2 (hΨ.injective ((hcomm w).symm.trans h1)), isVanishingOn_univ_iff.2 ?_⟩
    rw [← singularCochainTransport_singularCoboundary, mem_singularCocycles_iff.1 ω.2, map_zero]
  have hvΦ : singularCochainTransport ℂ Φ (2 * d + 1 + 1) v'.1 =
      cochainCupAux (LinearMap.mul ℂ ℂ) (2 * d) (2 * 1) (2 * d + 1 + 1)
        (singularCochainTransport ℂ (f.comp Φ) (2 * d) ω.1)
        (singularCochainMap ℂ ℂ (2 * 1) (ballSnd d 1) τ) -
      singularCoboundary ℂ _ ℂ (2 * d + 1) (singularCochainTransport ℂ Φ (2 * d + 1) ζ) := by
    have h0 : singularCochainTransport ℂ Φ (2 * d + 1 + 1)
        (v - cochainCupAux (LinearMap.mul ℂ ℂ) (2 * d) 2 (2 * d + 1 + 1) u.1 δ) = 0 :=
      isVanishingOn_univ_iff.1
        ((isVanishingOn_transport Φ hvN).mono fun w _ => hΦN (mem_range_self w))
    rw [map_sub, sub_eq_zero] at h0
    show singularCochainTransport ℂ Φ _ (v - singularCoboundary ℂ X ℂ (2 * d + 1) ζ) = _
    rw [map_sub, h0, singularCochainTransport_singularCoboundary,
      singularCochainTransport_cochainCupAux, hδΦ, singularCochainTransport_eq_map (ballSnd d 1),
      coe_singularCocycleMap, ← singularCochainTransport_eq_map f, singularCochainTransport_comp]
  have hzeta : IsVanishingOn (singularCochainTransport ℂ Φ (2 * d + 1) ζ)
      (ballSnd d 1 ⁻¹' {ballZero 1})ᶜ :=
    (isVanishingOn_transport Φ hζK).mono fun w hw h1 =>
      hw ((apply_mem_chartSlice_iff hΦ w).1 h1)
  obtain ⟨pn, hpn, sn, hsn, hone⟩ : ∃ pn, IsPositiveSimplexAtZero pn ∧ ∃ sn,
      IsAffineSimplex id pn sn ∧
        singularCochainTransport ℂ Φ (2 * d + 1 + 1) v'.1 sn = 1 := by
    obtain ⟨pn, hpn⟩ := exists_isPositiveSimplexAtZero (d + 1)
    obtain ⟨sn, hsn⟩ := exists_isAffineSimplex
      (continuous_id (X := ball (0 : Fin (d + 1) → ℂ) 1)) hpn
    refine ⟨pn, hpn, sn, hsn, ?_⟩
    have hone := value_cup_eq_mul (show 2 * d + 1 + 1 = 2 * (d + 1) by omega) hT hτ
      ((isVanishingOn_transport Φ hζS).mono fun w hw h1 => hw (hΨ.injective
        ((hcomm w).symm.trans h1)))
      hzeta
      (by rw [← hvΦ]; exact (isVanishingOn_transport Φ hv0).mono fun w hw h1 =>
        hw (hΦ.injective h1))
      hp hsa hq hsb hpn (sn := sn) fun t => congrArg Subtype.val
        (toMap_eq_of_isAffineSimplex hsn (fun w => ⟨_, affine_mem_ball hpn.1 id w⟩)
          (fun w => rfl) t)
    have hslice : (f.comp Φ).comp (ballSlice d 1) = Ψ := by
      rw [hfst]
      exact ContinuousMap.ext fun w => congrArg Ψ (ballFst_ballPair (w, ballZero 1))
    rw [← hvΦ, ← singularCochainTransport_eq_map, singularCochainTransport_comp, hslice, hω1, hτ1,
      one_mul] at hone
    exact hone
  have hcount := ha pn hpn _ (fun w hw =>
    (DFunLike.congr_fun (SingularSimplex.toMap_ofMap (Φ.comp (SingularSimplex.toMap sn))) w).trans
      (congrArg Φ (hsn w hw))) v' (mem_relativeCochains_iff_isVanishingOn.2 hv0)
  have hval : I (ComplexCohomology.of (2 * d + 1 + 1) (Submodule.Quotient.mk v')) * a = 1 :=
    hcount.trans hone
  -- the product with `e` is `c` times it
  obtain ⟨w, hw, hwmul⟩ := exists_of_mul_of_mk (show 2 * d + 2 = 2 * d + 1 + 1 by omega) u e
  have hclass : (Submodule.Quotient.mk w : singularCohomologyB ℂ X ℂ (2 * d + 1 + 1)) =
      c • Submodule.Quotient.mk v' := by
    obtain ⟨N', hN', hSN', hk⟩ := hnull
    obtain ⟨β, -, hβ⟩ := hk.exists_primitive
    set P := cochainCupAux (LinearMap.mul ℂ ℂ) (2 * d) 1 (2 * d + 1) u.1 β
    set x := w.1 - c • v - singularCoboundary ℂ X ℂ (2 * d + 1) P
    have hPS : IsVanishingOn P Sᶜ := huS.cochainCupAux_left _ _ _ _
    have hxS : IsVanishingOn x Sᶜ := ((show IsVanishingOn w.1 Sᶜ from
      hw ▸ huS.cochainCupAux_left _ _ _ _).sub (hvS.smul c)).sub (hPS.singularCoboundary ℂ)
    have hxN : IsVanishingOn x (N ∩ N') := by
      have h1 : singularCoboundary ℂ X ℂ (2 * d + 1) P =
          cochainCupAux (LinearMap.mul ℂ ℂ) (2 * d) 2 (2 * d + 1 + 1) u.1
            (singularCoboundary ℂ X ℂ 1 β) := by
        rw [singularCoboundary_cochainCupAux, mem_singularCocycles_iff.1 u.2, pow_mul, neg_one_sq,
          one_pow, one_smul, map_zero, LinearMap.zero_apply, zero_add]
      have h2 := ((hβ.mono (inter_subset_right (s := N))).cochainCupAux_right
        (LinearMap.mul ℂ ℂ) (2 * d) (2 * d + 1 + 1) u.1).sub
          ((hvN.mono (inter_subset_left (t := N'))).smul c)
      convert h2 using 1
      simp only [x, h1, hw, map_sub, map_smul, smul_sub]
      abel
    obtain ⟨ξ, -, -, hξ⟩ := exists_isVanishingOn_sub_coboundary_union (R := ℂ) (hN.inter hN')
      hS.isOpen_compl x hxN hxS (by
        rw [map_sub, map_sub, map_smul, hv, mem_singularCocycles_iff.1 w.2,
          singularCoboundary_singularCoboundary, smul_zero, sub_zero, sub_zero]
        exact isVanishingOn_zero _ _)
    have huniv : N ∩ N' ∪ Sᶜ = univ := eq_univ_of_forall fun z =>
      (em (z ∈ S)).imp (fun h => ⟨hFN h, hSN' h⟩) id
    have hx0 : x = singularCoboundary ℂ X ℂ (2 * d + 1) ξ :=
      sub_eq_zero.1 (isVanishingOn_univ_iff.1 (huniv ▸ hξ))
    refine (singularCohomologyB.mk_eq_mk_iff (ψ := c • v')).2
      (mem_singularCoboundaries_succ_iff.2 ⟨P + ξ + c • ζ, ?_⟩)
    rw [map_add, map_add, map_smul, ← hx0, Submodule.coe_smul]
    simp only [x, v', smul_sub]
    abel
  -- the push-forward against the point
  have hcomm' : Commute (ComplexCohomology.of (2 * d) (Submodule.Quotient.mk u))
      (ComplexCohomology.of 2 (Submodule.Quotient.mk e)) :=
    commute_of_even ℂ (even_two_mul d) (Submodule.Quotient.mk u) _
  have hJ := hpush (ComplexCohomology.of (2 * d) (Submodule.Quotient.mk ω))
  rw [smul_mul_assoc, one_mul, J.map_smul, smul_eq_mul,
    show ComplexCohomology.pullback f (ComplexCohomology.of (2 * d) (Submodule.Quotient.mk ω)) =
      ComplexCohomology.of (2 * d) (Submodule.Quotient.mk u) from
      (singularCohomologyRingMap_of ℂ f _ _).trans
        (congrArg _ (singularCohomologyB.map_mk ℂ ℂ _ f ω)),
    ← hcomm'.eq, hwmul, hclass] at hJ
  have hI : I (ComplexCohomology.of (2 * d + 1 + 1) (c • Submodule.Quotient.mk v')) =
      c * I (ComplexCohomology.of (2 * d + 1 + 1) (Submodule.Quotient.mk v')) :=
    (congrArg I ((ComplexCohomology.of (2 * d + 1 + 1)).map_smul c _)).trans (I.map_smul c _)
  have hbase : J (ComplexCohomology.of (2 * d) (Submodule.Quotient.mk ω)) * a' = 1 :=
    (ha' p hp _ (fun w hw =>
      (DFunLike.congr_fun (SingularSimplex.toMap_ofMap (Ψ.comp (SingularSimplex.toMap sa))) w).trans
        (congrArg Ψ (hsa w hw))) ω (mem_relativeCochains_iff_isVanishingOn.2 hω)).trans hω1
  linear_combination (a : ℂ) * (a' : ℂ) * (hJ.trans hI) + (c * (a' : ℂ)) * hval -
    (lam * (a : ℂ)) * hbase

end StableMappingClass.Recon
