/-
The operator space of the plane with a marked point of colour one, at the level three.
-/
import Canon.Lemmas.QuantumRep.FatHole
import Canon.Lemmas.QuantumRep.FatTubeLoop
import Canon.Lemmas.Skein.PiercedCylinderLink
import Canon.Lemmas.Skein.EuclideanLinkingFunctional
import Canon.Lemmas.QuantumRep.Radical
import Canon.Lemmas.Manifold.OpensDiffeomorph

/-!
# The plane with a marked point of colour one

At a primitive twelfth root of unity `A`, the level `r = 3`, the colours are `0` and `1`, and
the scalar of the colour `1` is `-(A⁴ + A⁻⁴) = A² + A⁻² = 1`, while a trivial loop has the value
`-(A² + A⁻²) = -1`.  So a marked point of colour `1` cannot be filled in: the band around it is
the empty link, not minus the empty link.

To show that the empty link is not zero in the operator space of the plane with such a marked
point, the thickened punctured plane is mapped into `ℝ³` around a fat hole, and the flat unknot
is threaded through the hole.  The linking functional of `ℝ³` is applied to the image of a link
together with this unknot.  The band around the marked point is then on the side of a solid
cylinder that the unknot runs through once: it adds one component, and `2` to the total
self-linking number, so that the functional is multiplied by `-(A² + A⁻²) A⁶ = A² + A⁻²`, the
scalar of the colour `1`.  Further marked points of colour `0` change nothing: a disc around one
of them does not contain the hole, and its band is a trivial component beside the unknot.

## Main results

* `Skein.linkingValue_of_selfLinking_add_two`: the linking value of a link with one more
  component and total self-linking number larger by `2`.
* `QuantumRep.OperatorSpace.mk_empty_ne_zero_plane_of_colour_one_zero`: on the plane with the
  marked point `0` of colour `1` and any other marked points of colour `0` the class of the
  empty link is not zero when `A ^ 6 = -1`.
* `QuantumRep.OperatorSpace.mk_empty_ne_zero_plane_of_colour_one`: the case of the single
  marked point `0`.
-/

open Set Metric Function

open scoped Manifold ContDiff

namespace Skein

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- **A component that links the rest once.**  If a framed link `L'` has one component more than
`L` and its total self-linking number modulo `4` is larger by `2`, as when the new component has
no self-linking and links the others an odd number of times, then
`f L' = -(A² + A⁻²) A⁶ f L` for the linking values at a parameter with `A ^ 12 = 1`. -/
theorem linkingValue_of_selfLinking_add_two (hA : A ^ 12 = 1)
    {L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hc : L'.numComponentsB = L.numComponentsB + 1) (hs : L'.selfLinking = L.selfLinking + 2) :
    linkingValue R A 1 L' =
      (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) * (A : R) ^ 6 * linkingValue R A 1 L := by
  have hk : ((linkingUnit R A 1 ^ (2 : ℤ) : Rˣ) : R) = (A : R) ^ 6 := by
    rw [linkingUnit, mul_one, zpow_ofNat, neg_sq, ← zpow_natCast, ← zpow_mul]
    norm_num
  unfold linkingValue
  rw [hc, linkingUnit_pow_val hA 1 (z := 2) (by rw [hs]; norm_cast), hk]
  ring

end Skein

namespace QuantumRep

/-- **The operator space of the plane with a marked point of colour `1`.**  Let `A ^ 6 = -1`, as
at the primitive twelfth roots of unity of the level `r = 3`, whose colours are `0` and `1`.  On
the plane with marked points `P`, of which `0` has the colour `1` and the others the colour `0`,
the class of the empty link in the operator space is not zero.  The thickened plane punctured at
`0` is embedded in `ℝ³` around a fat hole, and the flat unknot is threaded through the hole
(`QuantumRep.exists_fatTube_embedding`).  The linking functional of `ℝ³`, applied to the image
of a link together with the unknot, vanishes on the radical.  It vanishes on the relations
around the marked point `0`: the band of such a relation is on the side of a solid cylinder
that the unknot runs through once and the rest of the link misses, so that it adds one
component and the linking `2` to the total self-linking number, and the factor
`-(A² + A⁻²) A⁶ = A² + A⁻²` of the functional is the scalar `-(A⁴ + A⁻⁴)` of the colour `1`.
It vanishes on the relations around another marked point: the disc of such a relation does not
contain `0`, so its band is on the side of a solid cylinder that misses the link and the
unknot, and it adds one component and no linking, as the scalar `-(A² + A⁻²)` of the colour `0`
requires. -/
theorem OperatorSpace.mk_empty_ne_zero_plane_of_colour_one_zero
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) {P : Set ℂ} (hP : (0 : ℂ) ∈ P) {A : ℂˣ}
    (hA : (A : ℂ) ^ 6 = -1) (c : ConnectedComponents (𝓘(ℝ, ℂ).boundary ℂ) → ℕ) (d : ℂ → ℕ)
    (hd : d 0 = 1) (hd' : ∀ p ∈ P, p ≠ 0 → d p = 0) :
    OperatorSpace.mk o P A c d ∅ ≠ 0 := by
  obtain ⟨G, hG, hper, hGinj, hlk, ⟨c₀, w₁, hw₁, hcore⟩, hj₀, hinj₀, ho₀, hdisjU⟩ :=
    exists_fatTube_embedding o
  set j₀ : punctured ({0} : Set ℂ) × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun q => G (Real.arctan q.2, fatCollar q.1) with hj₀def
  -- the plane punctured at `P` lies in the plane punctured at `0`
  have hPle : punctured P ≤ punctured ({0} : Set ℂ) := fun x hx h0 =>
    hx (closure_mono (singleton_subset_iff.2 hP) h0)
  have hincl : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (TopologicalSpace.Opens.inclusion hPle) :=
    contMDiff_inclusion hPle
  have hinclo : (o.restrictOpens (punctured P)).Preserves
      (o.restrictOpens (punctured ({0} : Set ℂ))) (TopologicalSpace.Opens.inclusion hPle) :=
    Manifold.Orientation.preserves_restrictOpens_of_comp (j := id) (fun _ => rfl)
      (fun v => (hincl v).mdifferentiableAt (by simp)) (fun _ _ => mdifferentiableAt_id)
      (fun x _ => o.preservesAt_id x)
  set ι : punctured P × ℝ → punctured ({0} : Set ℂ) × ℝ :=
    Prod.map (TopologicalSpace.Opens.inclusion hPle) id with hιdef
  have hι : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞ ι :=
    hincl.prodMap contMDiff_id
  have hιo : (Skein.thickenedOrientation (o.restrictOpens (punctured P))).Preserves
      (Skein.thickenedOrientation (o.restrictOpens (punctured ({0} : Set ℂ)))) ι :=
    Manifold.Orientation.Preserves.prodMap hinclo
      (Manifold.Orientation.Preserves.id Manifold3.realLine)
      (hincl.mdifferentiable (by simp)) mdifferentiable_id
  set j : punctured P × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun q => G (Real.arctan q.2, fatCollar q.1) with hjdef
  have hjι : j = j₀ ∘ ι := rfl
  have hj : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j := hj₀.comp hι
  have hinj : Injective j := hinj₀.comp ((inclusion_injective hPle).prodMap injective_id)
  have ho : (Skein.thickenedOrientation (o.restrictOpens (punctured P))).Preserves
      (Manifold.Orientation.euclidean 3) j := by
    rw [hjι]
    exact fun q => (ho₀ _).comp (hιo q) ((hj₀ _).mdifferentiableAt (by simp))
      ((hι q).mdifferentiableAt (by simp))
  have hdisjU' : Disjoint (range j) (Skein.bandSet Skein.flatUnknotBand) :=
    hdisjU.mono_left (range_comp_subset_range ι j₀)
  -- the parameter
  have hA12 : A ^ 12 = 1 := by
    refine Units.ext ?_
    rw [Units.val_pow_eq_pow_val, show 12 = 6 * 2 from rfl, pow_mul, hA]
    norm_num
  have hab : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  -- the flat unknot, a framed link outside the image of the thickened punctured plane
  set U : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
    ⟨Skein.bandSet Skein.flatUnknotBand, 1, Skein.flatUnknotBand,
      Skein.isBandFamily_flatUnknotBand, rfl⟩ with hU
  have hUcoe : (U : Set (EuclideanSpace ℝ (Fin 3))) = Skein.bandSet Skein.flatUnknotBand := rfl
  have hdisj : Disjoint (range j) (U : Set (EuclideanSpace ℝ (Fin 3))) := hdisjU'
  set o₃ := Skein.thickenedOrientation (o.restrictOpens (punctured P)) with ho₃
  set Φ : Skein.SkeinModule o₃ ℂ A →ₗ[ℂ] ℂ :=
    (Skein.linkingFunctional ℂ A hA12).comp
      (Skein.SkeinModule.unionRight o₃ (Manifold.Orientation.euclidean 3) ℂ A j U) with hΦ
  have hΦmk : ∀ L : Skein.FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
      Φ (Skein.SkeinModule.mk o₃ ℂ A L) = Skein.linkingValue ℂ A 1 ((L.map j).union U) := by
    intro L
    rw [hΦ, LinearMap.comp_apply, Skein.SkeinModule.unionRight_mk hj hinj ho hdisj,
      Skein.linkingFunctional_mk]
  -- the tube map in the coordinates of the thickened plane
  set J : ℂ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => G (Real.arctan p.2, p.1) with hJ
  have hJc : Continuous J :=
    hG.continuous.comp ((Real.continuous_arctan.comp continuous_snd).prodMk continuous_fst)
  have hJi : Injective J := by
    rintro ⟨w, t⟩ ⟨w', t'⟩ h
    obtain ⟨hw, k, hk⟩ := hGinj _ _ _ _ h
    have h1 := Real.arctan_lt_pi_div_two t
    have h2 := Real.neg_pi_div_two_lt_arctan t
    have h3 := Real.arctan_lt_pi_div_two t'
    have h4 := Real.neg_pi_div_two_lt_arctan t'
    have hk0 : k = 0 := by
      have hlt : |(k : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> nlinarith [Real.pi_pos]
      have : |k| < 1 := by exact_mod_cast hlt
      exact Int.abs_lt_one_iff.1 this
    rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
    exact Prod.ext hw (Real.arctan_injective hk)
  have hcoe : ∀ L : Skein.FramedLink (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
      ((L.map j : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
        Set (EuclideanSpace ℝ (Fin 3))) =
        (fun q : ℂ × ℝ => J (fatCollar q.1, q.2)) '' shadow L := by
    intro L
    rw [Skein.FramedLink.coe_map hj hinj ho L, shadow, image_image]
    rfl
  -- the edge of the flat unknot
  have hK := Skein.isBandFamily_flatUnknotBand.contDiff_edge_two_pi
  have hp := Skein.isBandFamily_flatUnknotBand.periodic_edge_two_pi
  rw [Ne, OperatorSpace.mk_eq_zero_iff]
  intro hmem
  have hle : relations o₃ A c d ≤ LinearMap.ker Φ := by
    unfold relations
    refine sup_le (fun x hx => ?_) (Submodule.span_le.mpr ?_)
    · rw [LinearMap.mem_ker, hΦ, LinearMap.comp_apply,
        mem_radical_iff.mp hx j U hj hinj ho hdisj, map_zero]
    rintro x (⟨L, L', e, he0, hec, hei, hcl, hL, hL', rfl⟩ | ⟨L, L', e, b, -⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      by_cases he0' : e 0 = 0
      swap
      · -- a marked point of colour `0`: the solid cylinder over the disc, beside the unknot
        rw [hd' _ he0 he0']
        have h0 : ∀ z ∈ closedBall (0 : ℂ) 1, e z ∈ punctured ({0} : Set ℂ) := by
          intro z hz
          have hne : e z ≠ 0 := by
            intro h
            have hmem0 : (0 : ℂ) ∈ e '' closedBall 0 1 ∩ closure P :=
              ⟨⟨z, hz, h⟩, subset_closure hP⟩
            rw [hcl] at hmem0
            exact he0' (mem_singleton_iff.1 hmem0).symm
          simpa [mem_punctured] using hne
        set Ψ : ℂ × ℝ → EuclideanSpace ℝ (Fin 3) :=
          fun p => J (fatCollar (e p.1), p.2) with hΨ
        have hΨj : ∀ (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) (t : ℝ),
            Ψ (z, t) = j₀ (⟨e z, h0 z hz⟩, t) := fun _ _ _ => rfl
        have hΨc : ContinuousOn Ψ Skein.solidCylinder := by
          refine hJc.comp_continuousOn (ContinuousOn.prodMk ?_ continuousOn_snd)
          refine continuousOn_fatCollar.comp (hec.comp continuousOn_fst fun p hp => hp.1) ?_
          intro p hp
          simpa [mem_punctured] using h0 p.1 hp.1
        have hΨi : InjOn Ψ Skein.solidCylinder := by
          rintro ⟨z, t⟩ ⟨hz, -⟩ ⟨z', t'⟩ ⟨hz', -⟩ h
          rw [hΨj z hz, hΨj z' hz'] at h
          have h' := hinj₀ h
          rw [Prod.mk.injEq, Subtype.mk.injEq] at h'
          exact Prod.ext (hei hz hz' h'.1) h'.2
        have hsideeq : Ψ '' (sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) =
            (fun q : ℂ × ℝ => J (fatCollar q.1, q.2)) ''
              ((e '' sphere (0 : ℂ) 1) ×ˢ Icc (-1) 1) := by
          ext x
          constructor
          · rintro ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
            exact ⟨(e z, t), ⟨⟨z, hz, rfl⟩, ht⟩, rfl⟩
          · rintro ⟨⟨_, t⟩, ⟨⟨z, hz, rfl⟩, ht⟩, rfl⟩
            exact ⟨(z, t), ⟨hz, ht⟩, rfl⟩
        have hdisjΨ : Disjoint (Ψ '' Skein.solidCylinder)
            (((L.map j).union U : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
              Set (EuclideanSpace ℝ (Fin 3))) := by
          rw [Skein.FramedLink.coe_map_union hj hinj ho L hdisj, hUcoe, disjoint_union_right]
          constructor
          · rw [Set.disjoint_left]
            rintro x ⟨⟨z, t⟩, ⟨hz, -⟩, rfl⟩ ⟨q, hq, h⟩
            rw [hΨj z hz] at h
            have h' : ι q = (⟨e z, h0 z hz⟩, t) := hinj₀ h
            have h1 : (q.1 : ℂ) = e z := congrArg (fun r => (r.1 : ℂ)) h'
            refine Set.disjoint_left.1 hL ⟨q, hq, rfl⟩ ⟨?_, mem_univ _⟩
            exact ⟨z, hz, h1.symm⟩
          · refine hdisjU.mono_left ?_
            rintro x ⟨⟨z, t⟩, ⟨hz, -⟩, rfl⟩
            exact ⟨(⟨e z, h0 z hz⟩, t), rfl⟩
        have hunion : (((L'.map j).union U : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
            Set (EuclideanSpace ℝ (Fin 3))) =
            (((L.map j).union U : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
              Set (EuclideanSpace ℝ (Fin 3))) ∪ Ψ '' (sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
          rw [Skein.FramedLink.coe_map_union hj hinj ho L' hdisj,
            Skein.FramedLink.coe_map_union hj hinj ho L hdisj,
            ← Skein.FramedLink.coe_map hj hinj ho L', ← Skein.FramedLink.coe_map hj hinj ho L,
            hcoe, hcoe, hL', image_union, hsideeq, union_right_comm]
        obtain ⟨hn, hs⟩ :=
          Skein.FramedLink.numComponents_selfLinking_cylinderUnion hΨc hΨi hdisjΨ hunion
        rw [map_sub, map_smul, hΦmk, hΦmk, Skein.linkingValue_trivialUnion 1 hn hs,
          peripheralValue, Units.val_inv_eq_inv_val, smul_eq_mul]
        ring
      -- the marked point `0`: the solid cylinder over the disc, filled across the hole
      rw [he0', hd]
      obtain ⟨η, hη, hsub⟩ := exists_closedBall_subset_image_ball hec hei
      rw [he0'] at hsub
      set Ψ : ℂ × ℝ → EuclideanSpace ℝ (Fin 3) :=
        fun p => J (fatCollarFill η (e p.1), p.2) with hΨ
      have hcyl : Skein.solidCylinder ⊆ closedBall (0 : ℂ) 1 ×ˢ (univ : Set ℝ) :=
        prod_mono subset_rfl (subset_univ _)
      have hΨc : ContinuousOn Ψ Skein.solidCylinder :=
        (continuousOn_fatCollarFill_cylinder hJc hec hη).mono hcyl
      have hΨi : InjOn Ψ Skein.solidCylinder :=
        (injOn_fatCollarFill_cylinder hJi hei hη).mono hcyl
      have hsideeq : Ψ '' (sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) =
          (fun q : ℂ × ℝ => J (fatCollar q.1, q.2)) '' ((e '' sphere (0 : ℂ) 1) ×ˢ Icc (-1) 1) :=
        image_sphere_fatCollarFill_cylinder hei hsub _
      -- the image of the link misses the solid cylinder
      have hmiss : Disjoint (Ψ '' (closedBall (0 : ℂ) 1 ×ˢ (univ : Set ℝ)))
          ((L.map j : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
            Set (EuclideanSpace ℝ (Fin 3))) := by
        rw [hcoe, Set.disjoint_right]
        rintro x ⟨⟨z, t⟩, hq, rfl⟩
        refine fatCollar_notMem_image_fatCollarFill_cylinder hJi hη hsub (fun hz => ?_) t
        exact Set.disjoint_left.1 hL hq ⟨hz, mem_univ _⟩
      -- the side of the cylinder lies in the image of the thickened punctured plane
      have hsiderange : Ψ '' (sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) ⊆ range j₀ := by
        rw [hsideeq]
        rintro x ⟨⟨_, t⟩, ⟨⟨ζ, hζ, rfl⟩, -⟩, rfl⟩
        have hne : e ζ ≠ 0 := by
          intro h0
          have := hei (sphere_subset_closedBall hζ) (mem_closedBall_self zero_le_one)
            (h0.trans he0'.symm)
          rw [this, mem_sphere_zero_iff_norm, norm_zero] at hζ
          exact zero_ne_one hζ
        exact ⟨(⟨e ζ, by simpa [mem_punctured] using hne⟩, t), rfl⟩
      -- the loop at height `1` on the side of the cylinder, in the complement of the edge
      have hζs : ∀ ζ : Circle, (ζ : ℂ) ∈ sphere (0 : ℂ) 1 := fun ζ =>
        mem_sphere_zero_iff_norm.2 (Circle.norm_coe ζ)
      have hloop : ∀ ζ : Circle, Ψ ((ζ : ℂ), 1) ∉
          range fun x : ℝ => Skein.flatUnknotBand 0 ((2 * Real.pi)⁻¹ * x, 1) := by
        intro ζ hmem
        have h1 : Ψ ((ζ : ℂ), 1) ∈ range j₀ :=
          hsiderange ⟨((ζ : ℂ), 1), ⟨hζs ζ, by constructor <;> norm_num⟩, rfl⟩
        refine Set.disjoint_left.1 hdisjU h1 ?_
        obtain ⟨x, hx⟩ := hmem
        rw [← hx]
        exact ⟨0, (2 * Real.pi)⁻¹ * x, 1, by norm_num, rfl⟩
      have hΨloop : Continuous fun ζ : Circle => Ψ ((ζ : ℂ), 1) := by
        have hc : Continuous fun ζ : Circle => (((ζ : ℂ), (1 : ℝ)) : ℂ × ℝ) := by fun_prop
        exact continuousOn_univ.1 (((continuousOn_fatCollarFill_cylinder hJc hec hη).comp
          hc.continuousOn) fun ζ _ => ⟨sphere_subset_closedBall (hζs ζ), mem_univ _⟩)
      set ℓ : C(Circle, ↥(range fun x : ℝ =>
          Skein.flatUnknotBand 0 ((2 * Real.pi)⁻¹ * x, 1))ᶜ) :=
        ⟨fun ζ => ⟨Ψ ((ζ : ℂ), 1), hloop ζ⟩, hΨloop.subtype_mk _⟩ with hℓ
      have hval := loopLinking_fatTube_disc hK hp hG hper hGinj hlk hw₁ hcore he0' hec hei ℓ
        fun ζ => by
          change J (fatCollarFill η (e (ζ : ℂ)), 1) = _
          rw [fatCollarFill_of_mem_sphere hei hsub (hζs ζ)]
      have hodd : Odd (Knot.loopLinking hK hp ℓ) := by
        rcases hval with h | h <;> rw [h]
        · exact odd_one
        · exact Odd.neg odd_one
      -- the two links of the relation, with the unknot
      have hX₀ : (((L.map j).union U : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
          Set (EuclideanSpace ℝ (Fin 3))) =
          ((L.map j : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
            Set (EuclideanSpace ℝ (Fin 3))) ∪ Skein.bandSet Skein.flatUnknotBand := by
        rw [Skein.FramedLink.coe_map_union hj hinj ho L hdisj,
          Skein.FramedLink.coe_map hj hinj ho L, hUcoe]
      have hYu : Disjoint ((L.map j : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
          Set (EuclideanSpace ℝ (Fin 3))) (Skein.bandSet Skein.flatUnknotBand) := by
        rw [Skein.FramedLink.coe_map hj hinj ho L]
        exact hdisjU'.mono_left (image_subset_range _ _)
      have hin : Disjoint (Ψ '' (ball (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1))
          ((L.map j : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
            Set (EuclideanSpace ℝ (Fin 3))) :=
        hmiss.mono_left (image_mono (prod_mono ball_subset_closedBall (subset_univ _)))
      have hside : Disjoint (Ψ '' (sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1))
          (((L.map j).union U : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
            Set (EuclideanSpace ℝ (Fin 3))) := by
        rw [hX₀, disjoint_union_right]
        exact ⟨hmiss.mono_left (image_mono (prod_mono sphere_subset_closedBall (subset_univ _))),
          hdisjU.mono_left hsiderange⟩
      have hX₁ : (((L'.map j).union U : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
          Set (EuclideanSpace ℝ (Fin 3))) =
          (((L.map j).union U : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
            Set (EuclideanSpace ℝ (Fin 3))) ∪ Ψ '' (sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
        rw [hX₀, Skein.FramedLink.coe_map_union hj hinj ho L' hdisj, hUcoe,
          ← Skein.FramedLink.coe_map hj hinj ho L', hcoe, hcoe, hL', image_union, hsideeq,
          union_right_comm]
      obtain ⟨hn, hs⟩ := Skein.FramedLink.numComponents_selfLinking_piercedCylinderUnion
        hΨc hΨi Skein.isBandFamily_flatUnknotBand hX₀ hYu hin hside hX₁ ℓ (fun ζ => rfl) hodd
      rw [map_sub, map_smul, hΦmk, hΦmk, Skein.linkingValue_of_selfLinking_add_two hA12 hn hs,
        peripheralValue, Units.val_inv_eq_inv_val, smul_eq_mul]
      have hinv : (A : ℂ) * (A : ℂ)⁻¹ = 1 := by rwa [Units.val_inv_eq_inv_val] at hab
      linear_combination (Skein.linkingValue ℂ A 1 ((L.map j).union U)) *
        ((-(A : ℂ) ^ 2 + (A : ℂ)⁻¹ ^ 4) * hA -
          ((A : ℂ) * (A : ℂ)⁻¹ + 1) *
            ((A : ℂ) ^ 4 + (A : ℂ) ^ 2 * ((A : ℂ) ^ 2 * (A : ℂ)⁻¹ ^ 2 + 1)) * hinv)
    · -- the plane has no boundary
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
      have he : 𝓘(ℝ, ℂ).boundary ℂ = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
      exact absurd ((congrArg (fun s : Set ℂ => (y : ℂ) ∈ s) he).mp y.2) (notMem_empty _)
  have h1 := hle hmem
  rw [LinearMap.mem_ker, hΦmk, Skein.linkingValue] at h1
  have hδ : -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 0 := by
    intro h0
    have h4 : (A : ℂ) ^ 4 = -1 := by
      linear_combination (-(A : ℂ) ^ 2) * h0 +
        (-(A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) - 1) * hab
    have h12 : (A : ℂ) ^ 12 = 1 := by
      rw [show 12 = 6 * 2 from rfl, pow_mul, hA]
      norm_num
    rw [show 12 = 4 * 3 from rfl, pow_mul, h4] at h12
    norm_num at h12
  exact mul_ne_zero (pow_ne_zero _ hδ) (pow_ne_zero _ (Units.ne_zero _)) h1

/-- **The plane with one marked point of colour `1`.**  Let `A ^ 6 = -1`.  On the plane with
the marked point `0` of colour `1` the class of the empty link in the operator space is not
zero. -/
theorem OperatorSpace.mk_empty_ne_zero_plane_of_colour_one (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ)
    {A : ℂˣ} (hA : (A : ℂ) ^ 6 = -1) (c : ConnectedComponents (𝓘(ℝ, ℂ).boundary ℂ) → ℕ)
    (d : ℂ → ℕ)
    (hd : d 0 = 1) : OperatorSpace.mk o ({0} : Set ℂ) A c d ∅ ≠ 0 :=
  OperatorSpace.mk_empty_ne_zero_plane_of_colour_one_zero o (mem_singleton 0) hA c d hd
    fun _ hp hp0 => absurd (mem_singleton_iff.1 hp) hp0

end QuantumRep
