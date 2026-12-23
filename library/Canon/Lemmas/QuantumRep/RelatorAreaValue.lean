/-
The area of the relator polygon of a point of Teichmüller space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Degree.One
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.Coordinates
import Canon.Lemmas.QuantumRep.InducedMarking.Reversal

/-!
# The value of the area of the relator polygon

The relator polygon of a point of the Teichmüller space of genus `g ≥ 2` has the area `4π(g - 1)`.
The area is the same for all points, since Teichmüller space is connected and the area is a multiple
of `2π`.  For one point it is found on the covering with `g - 1` sheets of the surface of genus two
made of right-angled hexagons, whose area is `4π`.

## Main results

* `FurtherTheory.Faithful.integral_cutoff_of_range_le`: integrals over a finite covering.
* `FurtherTheory.Faithful.relatorArea_eq`: the area of the relator polygon.
-/

open FurtherTheory.Faithful.Marking FlatConnection FockGoncharov LowDimensionalTopology.TwistedHodge
open Filter MeasureTheory QuantumRep.SUn
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped MatrixGroups Real

noncomputable section

namespace FurtherTheory.Faithful

section Covering

variable {Γ Δ : Type*} [Group Γ] [Group Δ] {ι : Γ →* SL(2, ℝ)} {κ : Δ →* SL(2, ℝ)} {χ χ' : ℂ → ℝ}

/-- The translates under a group of the cut-off of a subgroup sum to the index of the subgroup. -/
theorem IsCutoff.finsum_smul_of_range_le (hχ' : IsCutoff κ χ') (h : IsProperCocompact ι)
    (h' : IsProperCocompact κ) (hι : Function.Injective ι) (hκ : Function.Injective κ)
    (hle : κ.range ≤ ι.range) [(κ.range.comap ι).FiniteIndex] {z : ℂ} (hz : z ∈ upperHalfPlaneSet)
    (v : ℂ) : ∑ᶠ γ, χ' (moebius (ι γ) z) • v = (κ.range.comap ι).index * v := by
  set H := κ.range.comap ι
  choose s hs using fun δ => hle ⟨δ, rfl⟩
  have hsH : ∀ δ, s δ ∈ H := fun δ => ⟨δ, (hs δ).symm⟩
  let F : (Γ ⧸ H) × Δ → Γ := fun p => s p.2 * p.1.out⁻¹
  have hF : Function.Bijective F := by
    refine ⟨fun ⟨q, δ⟩ ⟨q', δ'⟩ e => ?_, fun γ => ?_⟩
    · have e' : q.out * (s δ)⁻¹ = q'.out * (s δ')⁻¹ := by
        have := congrArg (·⁻¹) e
        simpa [F] using this
      have hq : q = q' := by
        have := congrArg (QuotientGroup.mk : Γ → Γ ⧸ H) e'
        rwa [QuotientGroup.mk_mul_of_mem _ (inv_mem (hsH δ)),
          QuotientGroup.mk_mul_of_mem _ (inv_mem (hsH δ')), QuotientGroup.out_eq',
          QuotientGroup.out_eq'] at this
      subst hq
      have h1 : s δ = s δ' := inv_injective (mul_left_cancel e')
      rw [hκ ((hs δ).symm.trans ((congrArg ι h1).trans (hs δ')))]
    · let q : Γ ⧸ H := QuotientGroup.mk γ⁻¹
      obtain ⟨δ, hδ⟩ := inv_mem (QuotientGroup.eq.1 q.out_eq' : q.out⁻¹ * γ⁻¹ ∈ H)
      have h1 : s δ = (q.out⁻¹ * γ⁻¹)⁻¹ := hι ((hs δ).trans hδ)
      exact ⟨(q, δ), by simp [F, h1]⟩
  have hfin : (Function.support fun γ => χ' (moebius (ι γ) z) • v).Finite :=
    (h.1 {z} (tsupport χ') isCompact_singleton (by simpa using hz) hχ'.hasCompactSupport.isCompact
      hχ'.tsupport_subset).subset fun γ hγ =>
        ⟨z, rfl, subset_tsupport _ fun hn => hγ (by simp [hn])⟩
  rw [← finsum_eq_of_bijective F hF fun _ => rfl,
    finsum_curry _ (hfin.preimage hF.injective.injOn)]
  have hin : ∀ q : Γ ⧸ H, ∑ᶠ δ, χ' (moebius (ι (F (q, δ))) z) • v = v := fun q =>
    (finsum_congr fun δ => by rw [map_mul, hs, moebius_mul _ _ hz]).trans
      (hχ'.finsum_smul h' (moebius_mem (ι q.out⁻¹) hz) v)
  have := Fintype.ofFinite (Γ ⧸ H)
  rw [finsum_congr hin, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Subgroup.index, Nat.card_eq_fintype_card]

/-- **Integrals over a finite covering**: the integral of an invariant density over the covering
surface is that over the surface times the number of sheets. -/
theorem integral_cutoff_of_range_le (h : IsProperCocompact ι) (h' : IsProperCocompact κ)
    (hι : Function.Injective ι) (hκ : Function.Injective κ) (hle : κ.range ≤ ι.range)
    [(κ.range.comap ι).FiniteIndex] (hχ : IsCutoff ι χ) (hχ' : IsCutoff κ χ') {f : ℂ → ℂ}
    (hf : ContinuousOn f upperHalfPlaneSet) (hfγ : ∀ γ, ∀ z ∈ upperHalfPlaneSet,
      ‖deriv (moebius (ι γ)) z‖ ^ 2 • f (moebius (ι γ) z) = f z) :
    ∫ z, χ' z • f z = (κ.range.comap ι).index * ∫ z, χ z • f z := by
  rw [← integral_const_mul]
  refine Eq.trans (h.integral_cutoff_periodize hχ.contDiff.continuous hχ.hasCompactSupport
    hχ.tsupport_subset hχ.periodize_eq (q := fun z => χ' z • f z)
    (ContinuousOn.continuous_of_tsupport_subset (hχ'.contDiff.continuous.continuousOn.smul hf)
      isOpen_upperHalfPlaneSet ((tsupport_smul_subset_left _ _).trans hχ'.tsupport_subset))
    hχ'.hasCompactSupport.smul_right
    ((tsupport_smul_subset_left _ _).trans hχ'.tsupport_subset)).symm
      (integral_congr_ae (Eventually.of_forall fun z => ?_))
  by_cases hz : χ z = 0
  · simp [hz]
  have hz' := hχ.tsupport_subset (subset_tsupport _ hz)
  refine (congrArg (χ z • ·) ((finsum_congr fun γ => ?_).trans
    (hχ'.finsum_smul_of_range_le h h' hι hκ hle hz' (f z)))).trans (mul_smul_comm _ _ _).symm
  rw [smul_comm, hfγ γ z hz']

end Covering

variable {g : ℕ} {h h' : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- Representations that give one point of Teichmüller space have one area. -/
theorem relatorArea_eq_of_sameMarkedStructure (H : SameMarkedStructure h h') :
    relatorArea h UpperHalfPlane.I = relatorArea h' UpperHalfPlane.I := by
  obtain ⟨hh, hh', a, e⟩ := H
  obtain ⟨A, rfl⟩ := QuotientGroup.mk'_surjective _ a
  have ea : ∀ y (p : UpperHalfPlane), h' y • A • p = A • h y • p := fun y p => by
    have e' : QuotientGroup.mk' (Subgroup.center SL(2, ℝ)) (h' y) =
        QuotientGroup.mk' _ (A * h y * A⁻¹) := by
      rw [map_mul, map_mul, map_inv]
      exact e y
    rw [smul_eq_of_mk_eq e', mul_smul, mul_smul, inv_smul_smul]
  exact (relatorArea_conj hh.1 A ea _).symm.trans (relatorArea_eq_of_point hh'.1 _ _)

/-- All points of Teichmüller space have one area. -/
theorem relatorArea_eq_relatorArea (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hh' : IsTeichmullerPoint h') :
    relatorArea h UpperHalfPlane.I = relatorArea h' UpperHalfPlane.I := by
  obtain ⟨N, ⟨C⟩⟩ := exists_teichmullerCoordinates hg
  choose f hf using fun y => exists_inflate_eq (C.isTeichmullerPoint_lift y).1
  have hc : Continuous fun y => relatorArea (inflate (f y)) UpperHalfPlane.I :=
    continuous_relatorArea fun x => by
      simp only [← markedGenerator_inflate, hf]
      exact Continuous.subtype_mk
        (continuous_matrix fun i j => (C.contDiff_lift x i j).continuous) _
  simp only [hf] at hc
  have key := eq_zero_of_angle_eq_zero (x₀ := C.coord h')
    (f := fun y => relatorArea (C.lift y) UpperHalfPlane.I -
      relatorArea (C.lift (C.coord h')) UpperHalfPlane.I) (hc.sub continuous_const)
    (fun y => by rw [Real.Angle.coe_sub, relatorArea_angle (C.isTeichmullerPoint_lift _).1,
      relatorArea_angle (C.isTeichmullerPoint_lift _).1, sub_zero]) (sub_self _) (C.coord h)
  exact ((relatorArea_eq_of_sameMarkedStructure (C.same_lift_coord h hh)).symm.trans
    (sub_eq_zero.1 key)).trans (relatorArea_eq_of_sameMarkedStructure (C.same_lift_coord h' hh'))

/-- The relator polygon of the surface of genus two made of right-angled hexagons has the area
`4π`. -/
theorem relatorArea_extensionRep :
    relatorArea Hexagon.extensionRep UpperHalfPlane.I = 4 * π := by
  obtain ⟨k, hk⟩ := Real.Angle.coe_eq_zero_iff.1
    (relatorArea_angle Hexagon.extensionRep_centre UpperHalfPlane.I)
  rw [zsmul_eq_mul] at hk
  have hb : 2 * π < relatorArea Hexagon.extensionRep UpperHalfPlane.I ∧
      relatorArea Hexagon.extensionRep UpperHalfPlane.I < 6 * π := Hexagon.extensionArea_bounds
  have h1 : (1 : ℝ) < k := by nlinarith [Real.pi_pos, hb.1]
  have h3 : (k : ℝ) < 3 := by nlinarith [Real.pi_pos, hb.2]
  obtain rfl : k = 2 := by
    have h1' : 1 < k := by exact_mod_cast h1
    have h3' : k < 3 := by exact_mod_cast h3
    omega
  rw [← hk]
  push_cast
  ring

/-- The surface group of genus `m + 2` is a subgroup of index `m + 1` of that of genus two. -/
theorem exists_relatorGroup_index (m : ℕ) : ∃ φ : RelatorGroup (m + 2) →* RelatorGroup 2,
    Function.Injective φ ∧ φ.range.index = m + 1 := by
  have hS : Surface.IsOfType (Surface.standard 2) 2 0 0 :=
    Surface.isOfType_of_homeomorph_standard (Homeomorph.refl _)
  have := hS.connectedSpace
  obtain ⟨x⟩ : Nonempty (Surface.standard 2) := inferInstance
  obtain ⟨e⟩ :=
    GarsideBaxter.HigherTeichmuller.nonempty_fundamentalGroup_mulEquiv_surfaceGroup hS x
  obtain ⟨e'⟩ := nonempty_surfaceGroup_mulEquiv 2
  obtain ⟨e''⟩ := nonempty_surfaceGroup_mulEquiv (m + 2)
  let β₀ : Surface.surfaceGroup 2 →* Multiplicative (ZMod (m + 1)) :=
    Surface.surfaceGroup.ofHandles (fun _ => Multiplicative.ofAdd 1) (fun _ => 1) (by simp)
  let β := β₀.comp e.toMonoidHom
  have hβ : Function.Surjective β := fun q =>
    ⟨e.symm (Surface.surfaceGroup.genA 0 ^ (Multiplicative.toAdd q).val), by
      simp [β, β₀, ← ofAdd_nsmul, nsmul_eq_mul]⟩
  have hQ : Nat.card (Multiplicative (ZMod (m + 1))) = m + 1 :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod _)
  obtain ⟨k, hk, ⟨f⟩⟩ := exists_surfaceGroup_mulEquiv_ker hS x β hβ
  rw [hQ] at hk
  obtain rfl : k = m + 2 := by omega
  refine ⟨(e.trans e').toMonoidHom.comp (β.ker.subtype.comp (e''.symm.trans f).toMonoidHom),
    (e.trans e').injective.comp (Subtype.val_injective.comp (e''.symm.trans f).injective), ?_⟩
  rw [MonoidHom.range_comp, MonoidHom.range_comp,
    MonoidHom.range_eq_top.2 (e''.symm.trans f).surjective, ← MonoidHom.range_eq_map,
    Subgroup.range_subtype]
  refine (Subgroup.index_map_equiv _ (e.trans e')).trans ?_
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 hβ, Subgroup.card_top, hQ]

/-- In every genus above one there is a point of Teichmüller space with the area `4π(g - 1)`. -/
theorem exists_isTeichmullerPoint_relatorArea_eq (m : ℕ) :
    ∃ h : SurfaceGroupExtension (m + 2) →* SL(2, ℝ), IsTeichmullerPoint h ∧
      relatorArea h UpperHalfPlane.I = 4 * π * (m + 1) := by
  have h4 := relatorArea_extensionRep
  have hT : IsTeichmullerPoint Hexagon.extensionRep :=
    ⟨Hexagon.extensionRep_centre, Hexagon.extensionRep_comap_center,
      Hexagon.discreteTopology_range_extensionRep, h4 ▸ by positivity⟩
  obtain ⟨ι, hι, hp⟩ := exists_isProperCocompact le_rfl hT.1 hT.2.1 hT.2.2.1
  rw [← hι] at hT h4
  have hιf := (isTeichmullerPoint_inflate_iff.1 hT).1
  have hιi : Function.Injective ι := (injective_iff_map_eq_one _).2 fun γ hγ =>
    eq_one_of_mem_center hιf.1 (hγ ▸ one_mem _)
  obtain ⟨φ, hφ, hn⟩ := exists_relatorGroup_index m
  have hle : (ι.comp φ).range ≤ ι.range := by
    rintro _ ⟨δ, rfl⟩
    exact ⟨_, rfl⟩
  have := discreteTopology_range hιf.2
  have hd : DiscreteTopology (ι.comp φ).range := DiscreteTopology.of_subset this hle
  have hf : IsDiscreteFaithful (projectivise (ι.comp φ)) :=
    isDiscreteFaithful_projectivise hd fun γ hγ =>
      hφ ((eq_one_of_mem_center hιf.1 hγ).trans (map_one φ).symm)
  -- a point with the image of the subgroup, in one of the two orientations
  obtain ⟨h, hh, hr⟩ : ∃ h : SurfaceGroupExtension (m + 2) →* SL(2, ℝ), IsTeichmullerPoint h ∧
      h.range = (ι.comp φ).range := by
    have hk : (Subgroup.center SL(2, ℝ)).comap (inflate (ι.comp φ)) =
        Subgroup.zpowers (SurfaceGroupExtension.centre (m + 2)) := by
      rw [← ker_toSurfaceGroup]
      ext y
      refine ⟨fun hy => eq_one_of_mem_center hf.1 hy, fun hy => ?_⟩
      show (ι.comp φ) _ ∈ Subgroup.center SL(2, ℝ)
      rw [MonoidHom.mem_ker.1 hy, map_one]
      exact one_mem _
    have hd' : DiscreteTopology (inflate (ι.comp φ)).range := by rwa [range_inflate]
    obtain ⟨κ, hκ, hpκ⟩ := exists_isProperCocompact (by omega) (inflate_centre _) hk hd'
    rcases (hκ ▸ relatorArea_inflate_ne_zero (by omega) hpκ :
      relatorArea (inflate (ι.comp φ)) UpperHalfPlane.I ≠ 0).lt_or_gt with ha | ha
    · obtain ⟨h1, h2⟩ := isTeichmullerPoint_comp_reversal (inflate_centre _) hk hd' ha
      exact ⟨_, h1, h2.trans (range_inflate _)⟩
    · exact ⟨_, isTeichmullerPoint_inflate_iff.2 ⟨hf, ha⟩, range_inflate _⟩
  obtain ⟨κ, rfl, hpκ⟩ := exists_isProperCocompact (by omega) hh.1 hh.2.1 hh.2.2.1
  rw [range_inflate] at hr
  have hκi : Function.Injective κ := (injective_iff_map_eq_one _).2 fun γ hγ =>
    eq_one_of_mem_center (isTeichmullerPoint_inflate_iff.1 hh).1.1 (hγ ▸ one_mem _)
  have hidx : (κ.range.comap ι).index = m + 1 := by
    rw [hr, MonoidHom.range_comp, Subgroup.comap_map_eq_self_of_injective hιi, hn]
  have : (κ.range.comap ι).FiniteIndex := ⟨by omega⟩
  obtain ⟨χ, c1, c2, c3, c4, c5⟩ := hp.exists_cutoff
  obtain ⟨χ', d1, d2, d3, d4, d5⟩ := hpκ.exists_cutoff
  have hχ : IsCutoff ι χ := ⟨c1, c2, c3, c4, c5⟩
  have hχ' : IsCutoff κ χ' := ⟨d1, d2, d3, d4, d5⟩
  refine ⟨_, hh, ?_⟩
  have key := integral_cutoff_of_range_le hp hpκ hιi hκi (hr ▸ hle) hχ hχ'
    contDiffOn_areaDensity.continuousOn fun γ z hz => by
      rw [← movedDensity_areaDensity (ι γ) hz, Complex.real_smul]
  have hI : ∀ χ : ℂ → ℝ, ∫ z, χ z • areaDensity z = ((∫ z, χ z * (z.im ^ 2)⁻¹ : ℝ) : ℂ) :=
    fun χ => by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp [areaDensity]
  rw [hI, hI, hidx,
    ← relatorArea_eq_integral le_rfl hT (fun x => (markedGenerator_inflate _ x).symm) hp hχ,
    ← relatorArea_eq_integral (by omega) hh (fun x => (markedGenerator_inflate _ x).symm) hpκ hχ',
    h4] at key
  have key' : relatorArea (inflate κ) UpperHalfPlane.I = ((m + 1 : ℕ) : ℝ) * (4 * π) := by
    exact_mod_cast key
  rw [key']
  push_cast
  ring

/-- **The area of the relator polygon** of a point of the Teichmüller space of genus `g ≥ 2` is
`4π(g - 1)`. -/
theorem relatorArea_eq (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (p : UpperHalfPlane) :
    relatorArea h p = 4 * π * (g - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hg
  obtain ⟨h', hh', e⟩ := exists_isTeichmullerPoint_relatorArea_eq m
  rw [relatorArea_eq_of_point hh.1 UpperHalfPlane.I, relatorArea_eq_relatorArea hg hh hh', e]
  push_cast
  ring

end FurtherTheory.Faithful
