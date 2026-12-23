import Canon.Lemmas.MainEquivalence.HighestParts.FixedLocus
import Canon.Lemmas.FurtherNotions.SchubertVariety.RelativePosition
import Canon.MainEquivalence.InducedLoops

/-!
# Schubert varieties of a Levi subgroup

Let `M` be the centraliser of a dominant cocharacter of a reductive group `G`, and let `μ` be a
dominant cocharacter.  A loop of `M` over a field lies in the Schubert variety of `μ` for `M`
exactly when it lies in that for `G` and has the degree of `t^μ` for a character `χ` of `M` that is
positive on the other positive coroots.

## Main results

* `MainEquivalence.loopPoint_mem_schubertVariety_iff`: loops in a Schubert variety by their
  position.
* `MainEquivalence.dominanceLE_of_loopPoint_mem`: a bound for translations that are not dominant.
* `MainEquivalence.dominanceLE_restrict_iff`: the dominance orders of `M` and `G`.
* `MainEquivalence.mem_schubertVariety_restrict_iff`: the criterion.
-/

noncomputable section

universe u

open AlgebraicGeometry HopfAlgebra LanglandsStatement PositiveGradedBialgebra
open LanglandsTheory (exists_cartan_extension loopTranslation variableUnit)
open FurtherNotions.SchubertVariety SatakeTheory.OneLabel
open scoped PowerSeries LaurentSeries

namespace MainEquivalence

section Position

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ}
  {ρ : MatrixRealisation k H} {N : ℕ} {μ : Λ →+ ℤ} (hμ : T.IsDominant μ)
  (hb : ρ.IsBounded N (T.loopPoint μ)) {K : Type u} [Field K] [Algebra k K] {ν : Λ →+ ℤ}
  {g : LoopGroup k H K} (hg : ρ.IsBounded N g) {a b : ArcGroup k H K}
  (e : g = ArcGroup.toLoopGroup k H K a * loopTranslation T ν K * ArcGroup.toLoopGroup k H K b)

include hH hμ hb hg e

/-- A loop lies in the Schubert variety of `μ` when its position is at most `μ`. -/
theorem loopPoint_mem_schubertVariety_iff (hν : T.IsDominant ν) :
    (ρ.loopPoint N g).left (IsLocalRing.closedPoint K) ∈ ρ.schubertVariety T N μ ↔
      T.DominanceLE ν μ := by
  have hβ := rightMul_restrict_one_sdiv g
  have h := mem_schubertVariety_iff_relativePosition_le hH T ρ hμ hb (rightMul g)
    (1 : ArcGroup k H K) (1 : ArcGroup k H K) (hβ.symm ▸ hg)
  rwa [hβ, (relativePosition_eq_iff hH T (rightMul g) (1 : ArcGroup k H K) (1 : ArcGroup k H K)
    hν).2 ⟨a, b, hβ.trans e⟩] at h

attribute [local instance] zariskiTopologyPoints in
/-- A translation in the Schubert variety of `μ`, up to arcs, is at most `μ`. -/
theorem dominanceLE_of_loopPoint_mem
    (h : (ρ.loopPoint N g).left (IsLocalRing.closedPoint K) ∈ ρ.schubertVariety T N μ) :
    T.DominanceLE ν μ := by
  obtain ⟨κ, hκ, a', b', e'⟩ := exists_cartan_extension T k hH (T.loopPoint ν)
  have hmap (x : ArcGroup k H k) : LoopGroup.map k H (Algebra.ofId k K)
      (ArcGroup.toLoopGroup k H k x) =
        ArcGroup.toLoopGroup k H K (pointsMap k H (PowerSeries.mapAlgHom (Algebra.ofId k K)) x) :=
    Units.ext (WithConv.ofConv_injective (AlgHom.ext fun h => DFunLike.congr_fun
      (ofPowerSeriesAlgHom_mapAlgHom k (CommAlgCat.ofHom (Algebra.ofId k K))) (x.val.ofConv h)))
  have h₁ : T.DominanceLE ν κ := by
    refine T.dominanceLE_of_grassmannianPoint_mem hH hκ (subset_closure ⟨a', ?_⟩)
    refine loopQuotientPoint_ground_eq_iff.2 ⟨b', ?_⟩
    rw [e', loopTranslation_self]
    group
  have h₂ : T.DominanceLE κ μ := by
    refine (loopPoint_mem_schubertVariety_iff hH hμ hb hg (ν := κ)
      (a := a * pointsMap k H (PowerSeries.mapAlgHom (Algebra.ofId k K)) a')
      (b := pointsMap k H (PowerSeries.mapAlgHom (Algebra.ofId k K)) b' * b) ?_ hκ).1 h
    rw [e, loopTranslation_eq_map, e', map_mul, map_mul, hmap, hmap, loopTranslation_self,
      ← loopTranslation_eq_map, map_mul, map_mul]
    group
  exact (congrArg (· ∈ _) (sub_add_sub_cancel μ κ ν)).mp (add_mem h₂ h₁)

end Position

/-- The order of a Laurent series over a field. -/
theorem eq_of_single_mul_eq {K : Type*} [Field K] {m n : ℤ} {u v : K⟦X⟧} (hu : IsUnit u)
    (hv : IsUnit v) (h : (HahnSeries.single m 1 : K⸨X⸩) * HahnSeries.ofPowerSeries ℤ K u =
      HahnSeries.single n 1 * HahnSeries.ofPowerSeries ℤ K v) : m = n := by
  by_contra hne
  wlog hlt : m < n generalizing m n u v
  · exact this hv hu h.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have h' := congrArg (HahnSeries.coeff · m) h
  simp only [HahnSeries.coeff_single_mul, one_mul, sub_self] at h'
  have h₁ : (HahnSeries.ofPowerSeries ℤ K v).coeff (m - n) = 0 :=
    (PowerSeries.coeff_coe v _).trans (if_pos (by omega))
  have h₂ : (HahnSeries.ofPowerSeries ℤ K u).coeff 0 = PowerSeries.constantCoeff u :=
    (PowerSeries.coeff_coe u 0).trans (PowerSeries.coeff_zero_eq_constantCoeff_apply u)
  exact (PowerSeries.isUnit_iff_constantCoeff.1 hu).ne_zero (h₂.symm.trans (h'.trans h₁))

section Degree

variable {k : Type u} [Field k] [IsAlgClosed k] {L : Type u} [CommRing L] [HopfAlgebra k L]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k L Λ}
  {x : L} (hx : IsGroupLikeElem k x) {χ : Λ} (hχ : T.torus x = .single χ 1) {K : Type u} [Field K]
  [Algebra k K] {κ : Λ →+ ℤ}

include hχ in
/-- The value of a character at a translation. -/
theorem pointHom_loopTranslation :
    pointHom (loopTranslation T κ K) x = HahnSeries.single (κ χ) 1 := by
  have h : T.cocharacterHom κ x = .single (κ χ) 1 :=
    (congrArg (AddMonoidAlgebra.mapDomainBialgHom k κ) hχ).trans AddMonoidAlgebra.mapDomain_single
  change AddMonoidAlgebra.lift k K⸨X⸩ ℤ _ (T.cocharacterHom κ x) = _
  rw [h, AddMonoidAlgebra.lift_single, Algebra.smul_def, map_one, one_mul]
  exact (Units.val_zpow_eq_zpow_val (variableUnit K) (κ χ)).trans (RatFunc.single_zpow (κ χ)).symm

include hx hχ in
/-- The value of a character at a loop, from the position of the loop. -/
theorem exists_pointHom_inv_eq {g : LoopGroup k L K} {a b : ArcGroup k L K}
    (e : g = ArcGroup.toLoopGroup k L K a * loopTranslation T κ K *
      ArcGroup.toLoopGroup k L K b) : ∃ u : K⟦X⟧, IsUnit u ∧
        pointHom g⁻¹ x = HahnSeries.single (-κ χ) 1 * HahnSeries.ofPowerSeries ℤ K u := by
  have hunit (c : ArcGroup k L K) : IsUnit (pointHom c x) :=
    .of_mul_eq_one (pointHom c⁻¹ x) (by
      rw [← LoopChain.pointHom_mul_of_isGroupLikeElem hx, mul_inv_cancel, pointHom_one,
        hx.counit_eq_one, map_one])
  have harc (c : ArcGroup k L K) : pointHom (ArcGroup.toLoopGroup k L K c) x =
    HahnSeries.ofPowerSeries ℤ K (pointHom c x) := rfl
  refine ⟨pointHom b⁻¹ x * pointHom a⁻¹ x, (hunit _).mul (hunit _), ?_⟩
  have e' : (loopTranslation T κ K)⁻¹ = loopTranslation T (-κ) K := by
    rw [loopTranslation_eq_map, loopTranslation_eq_map, T.loopPoint_neg, map_inv]
  rw [e, mul_inv_rev, mul_inv_rev, e', ← map_inv, ← map_inv,
    LoopChain.pointHom_mul_of_isGroupLikeElem hx, LoopChain.pointHom_mul_of_isGroupLikeElem hx,
    pointHom_loopTranslation hχ, harc, harc, map_mul, AddMonoidHom.neg_apply]
  ring

end Degree

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {T : BorelTorus k H Λ} {l : Λ →+ ℤ}
  {L : Type u} [CommRing L] [HopfAlgebra k L] [ConnectedSpace (PrimeSpectrum L)]
  (hM : IsReductive k L) {φ : H →ₐc[k] L} {T' : BorelTorus k L Λ} (hT : T'.torus.comp φ = T.torus)
  (hpos : T'.positiveRoots = {α ∈ T.positiveRoots | l α = 0}) {μ : Λ →+ ℤ} {χ : Λ}
  (hχ : ∀ α ∈ T.positiveRoots, ∀ c, T.IsCoroot α c → 0 ≤ c χ ∧ (c χ = 0 ↔ l α = 0))

include hH hM hT hpos hχ

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- **The dominance orders of a Levi subgroup and the group** agree for cocharacters with one value
at a weight that is positive on the other coroots. -/
theorem dominanceLE_restrict_iff {κ : Λ →+ ℤ} :
    T'.DominanceLE κ μ ↔ T.DominanceLE κ μ ∧ κ χ = μ χ := by
  have := hH.1
  have := hM.1
  have hcoroot {α : Λ} (hα : α ∈ T'.positiveRoots) {c : Λ →+ ℤ} (hc : T'.IsCoroot α c) :
      T.IsCoroot α c ∧ c χ = 0 := by
    have hα' := hpos.subset hα
    have h := isCoroot_of_comp_eq hT (T.positiveRoots_subset hα'.1) hc
    exact ⟨h, (hχ α hα'.1 c h).2.2 hα'.2⟩
  constructor
  · intro h
    refine ⟨AddSubmonoid.closure_mono ?_ h, ?_⟩
    · rintro c ⟨α, hα, hc⟩
      exact ⟨α, (hpos.subset hα).1, (hcoroot hα hc).1⟩
    · have hle : AddSubmonoid.closure T'.positiveCoroots ≤
          AddMonoidHom.mker (AddMonoidHom.eval χ) :=
        AddSubmonoid.closure_le.2 fun c ⟨α, hα, hc⟩ => (hcoroot hα hc).2
      exact (sub_eq_zero.1 (hle h)).symm
  · rintro ⟨h, e⟩
    refine (AddSubmonoid.closure_induction (motive := fun c _ => 0 ≤ c χ ∧ (c χ = 0 →
      c ∈ AddSubmonoid.closure T'.positiveCoroots)) ?_ ⟨le_rfl, fun _ => zero_mem _⟩ ?_ h).2
        (sub_eq_zero.2 e.symm)
    · rintro c ⟨α, hα, hc⟩
      refine ⟨(hχ α hα c hc).1, fun h0 => AddSubmonoid.subset_closure ?_⟩
      have hα' : α ∈ T'.positiveRoots := hpos.superset ⟨hα, (hχ α hα c hc).2.1 h0⟩
      obtain ⟨ι, _, D, b, -, -, -, -, -, hev, -, -, -, hR, -⟩ := T'.exists_cellDatum hM
      obtain ⟨i, rfl⟩ := hR.range_root.superset (T'.positiveRoots_subset hα')
      have hi := BorelTorus.isCoroot_coroot hev hR i
      exact ⟨_, hα', by rwa [hc.unique T (hcoroot hα' hi).1]⟩
    · intro c d _ _ hc hd
      refine ⟨add_nonneg hc.1 hd.1, fun h0 => ?_⟩
      have h0' : c χ + d χ = 0 := h0
      exact add_mem (hc.2 (by have := hc.1; have := hd.1; omega))
        (hd.2 (by have := hc.1; have := hd.1; omega))

/-- **The Schubert varieties of a Levi subgroup** consist of its loops in those of the group that
have the largest degree. -/
theorem mem_schubertVariety_restrict_iff (hφ : Function.Surjective φ) (σ : MatrixRealisation k H)
    {N : ℕ} (hμ : T.IsDominant μ) (hN : σ.IsBounded N (T.loopPoint μ)) {x : L}
    (hx : IsGroupLikeElem k x) (hxχ : T'.torus x = .single χ 1) {K : Type u} [Field K] [Algebra k K]
    {g : LoopGroup k L K} (hg : (σ.restrict hφ).IsBounded N g) :
    ((σ.restrict hφ).loopPoint N g).left (IsLocalRing.closedPoint K) ∈
        (σ.restrict hφ).schubertVariety T' N μ ↔
      ((σ.restrict hφ).loopPoint N g).left (IsLocalRing.closedPoint K) ∈ σ.schubertVariety T N μ ∧
        ∃ u : K⟦X⟧, IsUnit u ∧
          pointHom g⁻¹ x = HahnSeries.single (-μ χ) 1 * HahnSeries.ofPowerSeries ℤ K u := by
  obtain ⟨κ, hκ, a, b, e⟩ := exists_cartan_extension T' K hM g
  obtain ⟨u, hu, hu'⟩ := exists_pointHom_inv_eq hx hxχ e
  have hμ' : T'.IsDominant μ := fun α hα => hμ α (hpos.subset hα).1
  have hN' : (σ.restrict hφ).IsBounded N (T'.loopPoint μ) :=
    (isBounded_restrict_iff hφ).2 ((comap_loopPoint hT μ).symm ▸ hN)
  have hmem := loopPoint_mem_schubertVariety_iff hM hμ' hN' hg e hκ
  rw [dominanceLE_restrict_iff hH hM hT hpos hχ] at hmem
  refine ⟨fun h => ⟨schubertVariety_restrict_subset hφ hT σ h, u, hu, (hmem.1 h).2 ▸ hu'⟩, ?_⟩
  rintro ⟨h, v, hv, hv'⟩
  have e' : Points.comap φ g = ArcGroup.toLoopGroup k H K (Points.comap φ a) *
      loopTranslation T κ K * ArcGroup.toLoopGroup k H K (Points.comap φ b) := by
    rw [e, map_mul, map_mul, loopTranslation_eq_map, loopTranslation_eq_map, ← comap_loopPoint hT]
    rfl
  have hg' : σ.IsBounded N (Points.comap φ g) := by
    rw [MatrixRealisation.isBounded_iff] at hg ⊢
    rwa [← map_inv]
  exact hmem.2 ⟨dominanceLE_of_loopPoint_mem hH hμ hN hg' e' h, neg_injective
    (eq_of_single_mul_eq hu hv (hu'.symm.trans hv'))⟩

end MainEquivalence

end
