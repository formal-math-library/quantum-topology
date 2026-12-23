import Canon.Other.Proofs.Lemmas.Knot.Tube.Radial
import Canon.Other.Proofs.Lemmas.Topology.Shrinking
import Canon.Other.Proofs.Manifold.Tube

/-!
# Regions that are star-shaped in the discs of a tube

An open region of `S¹ × ℂ` whose fibres over the circle are star-shaped about the origin, up to
their closure, is bounded by the graph of a continuous positive radius. So in the coordinates of a
tube it is carried to the round tube by a homeomorphism, and its complement in the sphere is the
exterior of the tube.

## Main results

* `Canon.exists_radius_of_starShaped`
* `Canon.exists_homeomorph_radialScale`
* `Canon.nonempty_homeomorph_knotExterior_of_starShaped`
-/

noncomputable section

open Set Filter Topology Metric

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A point of the plane off the origin is its length times its direction. -/
private theorem norm_smul_direction (w : ℂ) : ‖w‖ • (Circle.exp w.arg : ℂ) = w := by
  rw [Complex.real_smul, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

/-- A star-shaped open region with compact closure is the region below a continuous radius. -/
theorem exists_radius_of_starShaped {U A : Set (Circle × ℂ)} (hU : IsOpen U) (hA : IsCompact A)
    (hUA : U ⊆ A) (h0 : ∀ z, (z, 0) ∈ U)
    (hstar : ∀ p ∈ A, ∀ t ∈ Ico (0 : ℝ) 1, (p.1, t • p.2) ∈ U) :
    ∃ ρ : Circle × Circle → ℝ, Continuous ρ ∧ (∀ q, 0 < ρ q) ∧
      U = {p | ‖p.2‖ < ρ (p.1, Circle.exp p.2.arg)} := by
  let j : (Circle × Circle) × ℝ → Circle × ℂ := fun x => (x.1.1, x.2 • (x.1.2 : ℂ))
  have hj : Continuous j := by fun_prop
  obtain ⟨M, hM⟩ := (hA.image continuous_snd).isBounded.exists_norm_le
  have hbd : ∀ q r, 0 ≤ r → j (q, r) ∈ A → r ≤ M := fun q r hr h => by
    have := hM _ (mem_image_of_mem Prod.snd h)
    simp only [j, norm_smul, Real.norm_of_nonneg hr, Circle.norm_coe, mul_one] at this
    exact this
  have hmax : ∀ q, ∃ ρ, 0 ≤ ρ ∧ j (q, ρ) ∈ A ∧ ∀ r, 0 ≤ r → j (q, r) ∈ A → r ≤ ρ := fun q => by
    obtain ⟨ρ, hρ, hle⟩ := (isCompact_Icc.inter_right (hA.isClosed.preimage
      (hj.comp (Continuous.prodMk_right q)))).exists_isGreatest (s := Icc 0 (max M 0) ∩ _)
      ⟨0, ⟨le_rfl, le_max_right _ _⟩, hUA (by simpa [j] using h0 q.1)⟩
    exact ⟨ρ, hρ.1.1, hρ.2, fun r hr h => hle ⟨⟨hr, (hbd q r hr h).trans (le_max_left _ _)⟩, h⟩⟩
  choose ρ hρ0 hρA hρle using hmax
  have hlt : ∀ q r, 0 ≤ r → (j (q, r) ∈ U ↔ r < ρ q) := fun q r hr => by
    refine ⟨fun h => (hρle q r hr (hUA h)).lt_of_ne ?_, fun h => ?_⟩
    · rintro rfl
      obtain ⟨s, hs, hsU⟩ := (((hU.preimage (hj.comp (Continuous.prodMk_right q))).eventually_mem
        h).filter_mono nhdsWithin_le_nhds |>.and (eventually_mem_nhdsWithin (a := ρ q)
          (s := Ioi (ρ q)))).exists
      exact absurd (hρle q s ((hρ0 q).trans (mem_Ioi.1 hsU).le) (hUA hs)) (not_le.2 hsU)
    · have hp : 0 < ρ q := hr.trans_lt h
      have := hstar _ (hρA q) (r / ρ q) ⟨div_nonneg hr hp.le, (div_lt_one hp).2 h⟩
      simp only [j, smul_smul, div_mul_cancel₀ _ hp.ne'] at this ⊢
      exact this
  have hle : ∀ q r, 0 ≤ r → (j (q, r) ∈ A ↔ r ≤ ρ q) := fun q r hr =>
    ⟨hρle q r hr, fun h => h.lt_or_eq.elim (fun h => hUA ((hlt q r hr).2 h))
      fun h => h ▸ hρA q⟩
  have hpos : ∀ q, 0 < ρ q := fun q => (hlt q 0 le_rfl).1 (by simpa [j] using h0 q.1)
  refine ⟨ρ, continuous_iff_continuousAt.2 fun q => tendsto_order.2 ⟨fun a ha => ?_,
    fun a ha => ?_⟩, hpos, ?_⟩
  · rcases lt_or_ge a 0 with h | h
    · exact Eventually.of_forall fun q' => h.trans (hpos q')
    · exact ((hU.preimage (hj.comp (Continuous.prodMk_left a))).eventually_mem
        ((hlt q a h).2 ha)).mono fun q' h' => (hlt q' a h).1 h'
  · exact ((hA.isClosed.preimage (hj.comp (Continuous.prodMk_left a))).isOpen_compl.eventually_mem
      fun h => not_le.2 ha ((hle q a (hpos q |>.trans ha).le).1 h)).mono fun q' h' =>
        not_le.1 fun h => h' ((hle q' a (hpos q |>.trans ha).le).2 h)
  · ext ⟨z, w⟩
    rw [mem_ofPred_eq, ← hlt _ _ (norm_nonneg w)]
    simp only [j, norm_smul_direction]

/-- A homeomorphism of the space carries a round tube to the tube of a continuous positive radius
in the same coordinates. -/
theorem exists_homeomorph_radialScale {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : Circle × ℂ → X}
    (hf : IsOpenEmbedding f) {ρ : Circle × Circle → ℝ} (hρ : Continuous ρ)
    (hpos : ∀ q, 0 < ρ q) :
    ∃ H : X ≃ₜ X, H '' (f '' {p | ‖p.2‖ < 1}) =
      f '' {p | ‖p.2‖ < ρ (p.1, Circle.exp p.2.arg)} := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hρ.continuousOn
  set B := max C 0 + 2 with hB
  have hB1 : 0 < B - 1 := by linarith [le_max_right C 0]
  have hρB : ∀ q, ρ q < B := fun q => by
    linarith [(le_abs_self _).trans (hC q (mem_univ q)), le_max_left C 0]
  let χ : ℝ → ℝ := fun r => max 0 (min 1 ((B - r) / ((B - 1) * max r 1)))
  have hne : ∀ r : ℝ, (B - 1) * max r 1 ≠ 0 := fun r =>
    (mul_pos hB1 (lt_max_of_lt_right one_pos)).ne'
  have hχ : Continuous χ := by
    dsimp [χ]; fun_prop (disch := intros; apply hne)
  let hat : ℝ → ℝ := fun r => max 0 (min r ((B - r) / (B - 1)))
  have hrχ : ∀ r, 0 ≤ r → r * χ r = hat r := fun r hr => by
    simp only [χ, hat]
    rw [mul_max_of_nonneg _ _ hr, mul_min_of_nonneg _ _ hr, mul_zero, mul_one]
    rcases le_total r 1 with h | h
    · rw [max_eq_right h, mul_one]
      have hq : 1 ≤ (B - r) / (B - 1) := (one_le_div hB1).2 (by linarith)
      rw [min_eq_left (le_mul_of_one_le_right hr hq), min_eq_left (h.trans hq)]
    · rw [max_eq_left h]
      congr 2
      field_simp
  let P : Circle × Circle → ℝ → ℝ := fun q r => r + (ρ q - 1) * hat r
  have hP : ∀ q, StrictMono (P q) := fun q r s h => by
    have h1 : hat s - hat r ≤ s - r := by
      have : (B - s) / (B - 1) ≤ (B - r) / (B - 1) := by gcongr
      simp only [hat, max_def, min_def]
      split_ifs <;> linarith
    have h2 : -((s - r) / (B - 1)) ≤ hat s - hat r := by
      have e : (B - r) / (B - 1) - (B - s) / (B - 1) = (s - r) / (B - 1) := by ring
      have : 0 ≤ (s - r) / (B - 1) := div_nonneg (by linarith) hB1.le
      simp only [hat, max_def, min_def]
      split_ifs <;> linarith
    show r + (ρ q - 1) * hat r < s + (ρ q - 1) * hat s
    rcases le_or_gt 0 (ρ q - 1) with hc | hc
    · have h3 : (ρ q - 1) * ((s - r) / (B - 1)) < s - r := by
        rw [mul_div_assoc', div_lt_iff₀ hB1, mul_comm (s - r)]
        exact mul_lt_mul_of_pos_right (by linarith [hρB q]) (sub_pos.2 h)
      nlinarith [mul_le_mul_of_nonneg_left h2 hc]
    · nlinarith [mul_le_mul_of_nonpos_left h1 hc.le, mul_pos (hpos q) (sub_pos.2 h)]
  have hP0 : ∀ q, P q 0 = 0 := fun q => by
    simp [P, hat, min_eq_left (div_nonneg (by linarith : (0 : ℝ) ≤ B) hB1.le)]
  have hPB : ∀ q r, B ≤ r → P q r = r := fun q r h => by
    have : (B - r) / (B - 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hB1.le
    simp [P, hat, max_eq_left ((min_le_right _ _).trans this)]
  let φ : Circle × ℂ → Circle × ℂ := fun p =>
    (p.1, p.2 + χ ‖p.2‖ • ((radialScale ρ p).2 - p.2))
  have hφ : Continuous φ := continuous_fst.prodMk (continuous_snd.add
    ((hχ.comp continuous_snd.norm).smul ((continuous_radialScale hρ).snd.sub continuous_snd)))
  have hray : ∀ (z d : Circle) (r : ℝ), 0 ≤ r →
      φ (z, r • (d : ℂ)) = (z, P (z, d) r • (d : ℂ)) := fun z d r hr => by
    rcases hr.lt_or_eq with h | rfl
    · have hd : Circle.exp (r • (d : ℂ)).arg = d := by
        rw [Complex.real_smul, Complex.arg_real_mul _ h, Circle.exp_arg]
      refine Prod.ext rfl ?_
      simp only [φ, radialScale, hd, P, ← hrχ r hr, norm_smul, Real.norm_of_nonneg hr,
        Circle.norm_coe, mul_one]
      module
    · simp [φ, radialScale, hP0]
  have hsplit : ∀ p : Circle × ℂ, p = (p.1, ‖p.2‖ • (Circle.exp p.2.arg : ℂ)) := fun p =>
    Prod.ext rfl (norm_smul_direction p.2).symm
  have hfix : ∀ p, B ≤ ‖p.2‖ → φ p = p := fun p hp => by
    rw [hsplit p, hray _ _ _ (norm_nonneg _), hPB _ _ hp]
  have hPnn : ∀ q r, 0 ≤ r → 0 ≤ P q r := fun q r hr => hP0 q ▸ (hP q).monotone hr
  have hinj : Function.Injective φ := fun p p' e => by
    rw [hsplit p, hsplit p', hray _ _ _ (norm_nonneg _), hray _ _ _ (norm_nonneg _),
      Prod.mk.injEq] at e
    obtain ⟨hz, e⟩ := e
    have hn := congrArg norm e
    simp only [norm_smul, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg (hPnn _ _ (norm_nonneg _))] at hn
    rcases (norm_nonneg p.2).lt_or_eq with h | h
    · have hp : 0 < P (p.1, Circle.exp p.2.arg) ‖p.2‖ := hP0 _ ▸ hP _ h
      rw [← hn] at e
      have hd : Circle.exp p.2.arg = Circle.exp p'.2.arg :=
        Subtype.ext (smul_right_injective ℂ hp.ne' e)
      rw [← hz, ← hd] at hn
      rw [hsplit p, hsplit p', ← hz, ← hd, (hP _).injective hn]
    · rw [← h, hP0] at hn
      have h' : ‖p'.2‖ = 0 := (hP _).injective (hn.symm.trans (hP0 _).symm)
      exact Prod.ext hz (by rw [norm_eq_zero.1 h.symm, norm_eq_zero.1 h'])
  have hsurj : Function.Surjective φ := fun p => by
    set q := (p.1, Circle.exp p.2.arg)
    have hc : Continuous (P q) := by dsimp [P, hat]; fun_prop
    obtain ⟨r, hr, hrP⟩ := intermediate_value_Icc (le_max_of_le_left (norm_nonneg p.2))
      hc.continuousOn (a := 0) (b := max ‖p.2‖ B)
      ⟨(hP0 q).trans_le (norm_nonneg _), (le_max_left _ _).trans_eq (hPB q _ (le_max_right _ _)).symm⟩
    exact ⟨(p.1, r • (Circle.exp p.2.arg : ℂ)), by rw [hray _ _ _ hr.1, hrP, ← hsplit]⟩
  let K : Set (Circle × ℂ) := univ ×ˢ closedBall 0 B
  have hK : IsCompact K := isCompact_univ.prod (isCompact_closedBall 0 B)
  have hclosed : IsClosedMap φ := fun s hs => by
    have e : φ '' s = φ '' (s ∩ K) ∪ s ∩ {p | B ≤ ‖p.2‖} := by
      refine Subset.antisymm ?_ (union_subset (image_mono inter_subset_left)
        fun p hp => ⟨p, hp.1, hfix p hp.2⟩)
      rintro _ ⟨p, hp, rfl⟩
      by_cases h : B ≤ ‖p.2‖
      · exact Or.inr ⟨(hfix p h).symm ▸ hp, (hfix p h).symm ▸ h⟩
      · exact Or.inl ⟨p, ⟨hp, trivial, mem_closedBall_zero_iff.2 (le_of_not_ge h)⟩, rfl⟩
    rw [e]
    exact ((hK.inter_left hs).image hφ).isClosed.union
      (hs.inter (isClosed_le continuous_const continuous_snd.norm))
  have hhom : IsHomeomorph φ :=
    isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨hφ, hclosed, hinj, hsurj⟩
  obtain ⟨H, hH, -⟩ := exists_homeomorph_extend hf hhom.homeomorph hK fun p hp =>
    hfix p (le_of_not_ge fun h => hp ⟨trivial, mem_closedBall_zero_iff.2 h⟩)
  refine ⟨H, ?_⟩
  rw [← image_comp, show H ∘ f = f ∘ φ from funext hH, image_comp,
    ← image_radialScale hρ hpos]
  refine congrArg (f '' ·) (image_congr fun p (hp : ‖p.2‖ < 1) => Prod.ext rfl ?_)
  have h1 : χ ‖p.2‖ = 1 := by
    simp only [χ, max_eq_right hp.le, mul_one]
    rw [min_eq_left ((one_le_div hB1).2 (by linarith)), max_eq_right zero_le_one]
  show p.2 + χ ‖p.2‖ • ((radialScale ρ p).2 - p.2) = (radialScale ρ p).2
  rw [h1, one_smul, add_sub_cancel]

/-- The complement in the sphere of a region which is star-shaped in the discs of a tube in space
is homeomorphic to the exterior of the tube. -/
theorem nonempty_homeomorph_knotExterior_of_starShaped {f : Circle × ℂ → E}
    (hf : IsOpenEmbedding f) {U A : Set (Circle × ℂ)} (hU : IsOpen U) (hA : IsCompact A)
    (hUA : U ⊆ A) (h0 : ∀ z, (z, 0) ∈ U)
    (hstar : ∀ p ∈ A, ∀ t ∈ Ico (0 : ℝ) 1, (p.1, t • p.2) ∈ U) :
    Nonempty (knotExterior (fun p : SolidTorus => toSphereThree (f (p.1, p.2))) ≃ₜ
      ((toSphereThree '' (f '' U))ᶜ : Set SphereThree)) := by
  obtain ⟨ρ, hρ, hpos, rfl⟩ := exists_radius_of_starShaped hU hA hUA h0 hstar
  obtain ⟨H, hH⟩ := exists_homeomorph_radialScale (isOpenEmbedding_toSphereThree.comp hf) hρ hpos
  have hop : (fun p : SolidTorus => (p.1, (p.2 : ℂ))) '' SolidTorus.openPart =
      {p : Circle × ℂ | ‖p.2‖ < 1} := by
    ext ⟨z, w⟩
    simp only [mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨p, hp, _, h⟩ => h ▸ hp,
      fun h => ⟨(z, ⟨w, mem_closedBall_zero_iff.2 (le_of_lt h)⟩), h, rfl, rfl⟩⟩
  refine ⟨(H.image _).trans (Homeomorph.setCongr ?_)⟩
  rw [knotExterior, tubeExterior, iUnion_const, image_compl_eq H.bijective,
    ← image_comp toSphereThree, ← hH, ← hop, ← image_comp (toSphereThree ∘ f)]
  rfl

end Canon

end
