import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Relation
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Basic

/-!
# Isotopies and exact symplectomorphisms for a potential

On a submanifold with the form of a potential exact symplectomorphisms can be composed and inverted,
and Hamiltonian isotopy is an equivalence relation, for subsets and for maps.

## Main results

* `KahlerPotential.IsExactSymplectomorphism.comp` and `exists_symm`.
* `KahlerPotential.IsExactHamiltonianIsotopy.exists_reverse` and `exists_concat`.
* `KahlerPotential.AreHamiltonianIsotopic.refl`, `symm` and `trans`.
* `KahlerPotential.AreHamiltonianIsotopicMaps.refl`, `symm` and `trans`.
-/

open EmbeddedKahler Function Set SeidelSmith Topology
open scoped ContDiff

noncomputable section

namespace KahlerPotential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {Φ : E → ℝ} {Y : Set E}

/-- The two-form of a potential is linear in its first vector. -/
theorem kahlerForm_smul_left (hΦ : ContDiff ℝ 2 Φ) (c : ℝ) (y v w : E) :
    kahlerForm Φ y (c • v) w = c * kahlerForm Φ y v w := by
  rw [kahlerForm_eq hΦ, kahlerForm_eq hΦ, smul_comm Complex.I c]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

namespace IsExactHamiltonianIsotopy

variable {H H' : ℝ → E → ℝ} {Θ Θ' : ℝ → E → E}

theorem hasFDerivWithinAt (h : IsExactHamiltonianIsotopy Φ Y H Θ) (s : ℝ) {y : E} (hy : y ∈ Y) :
    HasFDerivWithinAt (H s) (fderivWithin ℝ (H s) Y y) Y y :=
  ((h.contDiffOn.comp (contDiff_prodMk_right s).contDiffOn fun _ hz => ⟨trivial, hz⟩)
    |>.differentiableOn (by simp) y hy).hasFDerivWithinAt

/-- A flow run with another speed is a flow. -/
theorem comp_time (h : IsExactHamiltonianIsotopy Φ Y H Θ) {a : ℝ → ℝ} {a' s : ℝ}
    (ha : HasDerivWithinAt a a' (Icc 0 1) s) (hm : MapsTo a (Icc 0 1) (Icc 0 1))
    (hs : s ∈ Icc (0 : ℝ) 1) {y : E} (hy : y ∈ Y) :
    ∃ V ∈ tangent Y (Θ (a s) y), HasDerivWithinAt (fun r => Θ (a r) y) V (Icc 0 1) s ∧
      ∀ w ∈ tangent Y (Θ (a s) y),
        kahlerForm Φ (Θ (a s) y) V w = a' * fderivWithin ℝ (H (a s)) Y (Θ (a s) y) w := by
  obtain ⟨V, hV, hd, hw⟩ := h.exists_velocity y hy (a s) (hm hs)
  exact ⟨a' • V, Submodule.smul_mem _ _ hV, hd.scomp s ha hm, fun w hw' => by
    rw [kahlerForm_smul_left (contDiff_infty.1 h.isSymplecticSubmanifold.contDiff 2), hw w hw']⟩

/-- The constant family is the flow of the function zero. -/
theorem refl (hY : KahlerPotential.IsSymplecticSubmanifold Φ Y) :
    IsExactHamiltonianIsotopy Φ Y (fun _ _ => 0) fun _ y => y :=
  ⟨hY, contDiffOn_const, fun _ _ => rfl, fun _ _ => bijOn_id Y, fun y _ s _ =>
    ⟨0, zero_mem _, hasDerivWithinAt_const s _ y, fun w _ => by
      rw [← zero_smul ℝ (0 : E), kahlerForm_smul_left (contDiff_infty.1 hY.contDiff 2)]
      simp⟩⟩

/-- **Reversal.**  The flow of `-H (1 - s)` runs a flow backwards. -/
theorem exists_reverse (h : IsExactHamiltonianIsotopy Φ Y H Θ) :
    ∃ Θ', IsExactHamiltonianIsotopy Φ Y (fun s y => -H (1 - s) y) Θ' ∧
      ∀ y ∈ Y, Θ' 1 (Θ 1 y) = y := by
  have hb := h.bijOn 1 (right_mem_Icc.2 zero_le_one)
  have hinv : InvOn (invFunOn (Θ 1) Y) (Θ 1) Y Y := hb.invOn_invFunOn
  have hg : MapsTo (invFunOn (Θ 1) Y) Y Y := hb.surjOn.mapsTo_invFunOn
  have hm : MapsTo (fun r : ℝ => 1 - r) (Icc 0 1) (Icc 0 1) := fun r hr =>
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  refine ⟨fun s y => Θ (1 - s) (invFunOn (Θ 1) Y y), ⟨h.isSymplecticSubmanifold, ?_,
    fun y hy => ?_, fun s hs => ?_, fun y hy s hs => ?_⟩, fun y hy => ?_⟩
  · exact (h.contDiffOn.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun p hp => ⟨trivial, hp.2⟩).neg
  · simpa using hinv.2 hy
  · exact (h.bijOn _ (hm hs)).comp (hinv.symm.bijOn hg hb.mapsTo)
  · obtain ⟨V, hV, hd, hw⟩ := h.comp_time (((hasDerivAt_id s).const_sub 1).hasDerivWithinAt) hm hs
      (hg hy)
    exact ⟨V, hV, hd, fun w hw' => (hw w hw').trans ((neg_one_mul _).trans
      (fderivWithin_eq_of_mem_tangent
        (h.hasFDerivWithinAt (1 - s) ((h.bijOn _ (hm hs)).mapsTo (hg hy))).neg hw').symm)⟩
  · simp only [sub_self, hinv.1 hy, h.map_zero y hy]

/-- **Concatenation.**  After a change of time two flows are performed one after the other. -/
theorem exists_concat (h : IsExactHamiltonianIsotopy Φ Y H Θ)
    (h' : IsExactHamiltonianIsotopy Φ Y H' Θ') :
    ∃ (H'' : ℝ → E → ℝ) (Θ'' : ℝ → E → E), IsExactHamiltonianIsotopy Φ Y H'' Θ'' ∧
      (∀ y, Θ'' 1 y = Θ' 1 (Θ 1 y)) ∧
      (HasCompactlySupportedPath Y H → HasCompactlySupportedPath Y H' →
        HasCompactlySupportedPath Y H'') := by
  have ha : ContDiff ℝ ∞ firstTime :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hb : ContDiff ℝ ∞ secondTime := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hY : ∀ s, MapsTo (Θ (firstTime s)) Y Y := fun s => (h.bijOn _ (firstTime_mem s)).mapsTo
  have hda := (contDiff_infty_iff_deriv.1 ha).2
  have hdb := (contDiff_infty_iff_deriv.1 hb).2
  refine ⟨fun s y => deriv firstTime s * H (firstTime s) y +
    deriv secondTime s * H' (secondTime s) y, fun s y => Θ' (secondTime s) (Θ (firstTime s) y),
    ⟨h.isSymplecticSubmanifold, ?_, fun y hy => ?_, fun s _ => ?_, fun y hy s hs => ?_⟩,
    fun y => by simp only [firstTime_one, secondTime_one], ?_⟩
  · exact ((hda.comp contDiff_fst).contDiffOn.mul (h.contDiffOn.comp ((ha.comp contDiff_fst).prodMk
      contDiff_snd).contDiffOn fun p hp => ⟨trivial, hp.2⟩)).add
        ((hdb.comp contDiff_fst).contDiffOn.mul (h'.contDiffOn.comp ((hb.comp contDiff_fst).prodMk
          contDiff_snd).contDiffOn fun p hp => ⟨trivial, hp.2⟩))
  · have h0 : firstTime 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have h1 : secondTime 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    simp only [h0, h1, h.map_zero y hy, h'.map_zero y hy]
  · exact (h'.bijOn _ (secondTime_mem s)).comp (h.bijOn _ (firstTime_mem s))
  · rcases lt_or_ge s (1 / 2) with hs' | hs'
    · have hb1 : secondTime =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [gt_mem_nhds (show s < 2 / 3 by linarith)] with r hr
        exact Real.smoothTransition.zero_of_nonpos (by linarith)
      have hb2 : deriv secondTime s = 0 := hb1.deriv_eq.trans (deriv_const s 0)
      have hz : ∀ r, secondTime r = 0 →
          Θ' (secondTime r) (Θ (firstTime r) y) = Θ (firstTime r) y := fun r hr => by
        rw [hr, h'.map_zero _ (hY r hy)]
      obtain ⟨V, hV, hd, hw⟩ := h.comp_time
        (ha.differentiable (by simp) s).hasDerivAt.hasDerivWithinAt (fun r _ => firstTime_mem r) hs
        hy
      simp only [hz s hb1.self_of_nhds]
      refine ⟨V, hV, hd.congr_of_eventuallyEq ((hb1.filter_mono nhdsWithin_le_nhds).mono hz)
        (hz s hb1.self_of_nhds), fun w hw' => ?_⟩
      rw [hw w hw', hb2]
      simp only [zero_mul, add_zero]
      exact (fderivWithin_eq_of_mem_tangent
        ((h.hasFDerivWithinAt _ (hY s hy)).const_mul (deriv firstTime s)) hw').symm
    · have ha2 : firstTime =ᶠ[𝓝 s] fun _ => 1 := by
        filter_upwards [lt_mem_nhds (show 1 / 3 < s by linarith)] with r hr
        exact Real.smoothTransition.one_of_one_le (by linarith)
      have ha3 : deriv firstTime s = 0 := ha2.deriv_eq.trans (deriv_const s 1)
      have hy1 : Θ 1 y ∈ Y := (h.bijOn 1 (right_mem_Icc.2 zero_le_one)).mapsTo hy
      obtain ⟨V, hV, hd, hw⟩ := h'.comp_time
        (hb.differentiable (by simp) s).hasDerivAt.hasDerivWithinAt (fun r _ => secondTime_mem r) hs
        hy1
      have hz : ∀ r, firstTime r = 1 →
          Θ' (secondTime r) (Θ (firstTime r) y) = Θ' (secondTime r) (Θ 1 y) := fun r hr => by
        rw [hr]
      simp only [hz s ha2.self_of_nhds]
      refine ⟨V, hV, hd.congr_of_eventuallyEq ((ha2.filter_mono nhdsWithin_le_nhds).mono hz)
        (hz s ha2.self_of_nhds), fun w hw' => ?_⟩
      rw [hw w hw', ha3]
      simp only [zero_mul, zero_add]
      exact (fderivWithin_eq_of_mem_tangent ((h'.hasFDerivWithinAt _
        ((h'.bijOn _ (secondTime_mem s)).mapsTo hy1)).const_mul (deriv secondTime s)) hw').symm
  · rintro ⟨K, hKY, hK, h0⟩ ⟨K', hKY', hK', h0'⟩
    refine ⟨K ∪ K', union_subset hKY hKY', hK.union hK', fun s _ y hy hyK => ?_⟩
    rw [mem_union, not_or] at hyK
    simp only [h0 _ (firstTime_mem s) y hy hyK.1, h0' _ (secondTime_mem s) y hy hyK.2, mul_zero,
      add_zero]

end IsExactHamiltonianIsotopy

namespace AreHamiltonianIsotopic

variable {L L' L'' : Set E}

/-- A subset is Hamiltonian isotopic to itself. -/
theorem refl (hY : KahlerPotential.IsSymplecticSubmanifold Φ Y) (h : L ⊆ Y) :
    KahlerPotential.AreHamiltonianIsotopic Φ Y L L :=
  ⟨h, _, _, ⟨.refl hY, ∅, empty_subset _, isCompact_empty, fun _ _ _ _ _ => rfl⟩, image_id L⟩

theorem subset (h : KahlerPotential.AreHamiltonianIsotopic Φ Y L L') : L' ⊆ Y := by
  obtain ⟨hL, H, Θ, hΘ, rfl⟩ := h
  exact (image_mono hL).trans (hΘ.1.bijOn 1 (right_mem_Icc.2 zero_le_one)).mapsTo.image_subset

/-- Hamiltonian isotopy is symmetric. -/
theorem symm (h : KahlerPotential.AreHamiltonianIsotopic Φ Y L L') :
    KahlerPotential.AreHamiltonianIsotopic Φ Y L' L := by
  refine ⟨h.subset, ?_⟩
  obtain ⟨hL, H, Θ, ⟨hΘ, K, hKY, hK, h0⟩, rfl⟩ := h
  obtain ⟨Θ', hΘ', h1⟩ := hΘ.exists_reverse
  refine ⟨_, Θ', ⟨hΘ', K, hKY, hK, fun s hs y hy hyK => ?_⟩, ?_⟩
  · simp only [h0 (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ y hy hyK, neg_zero]
  · rw [image_image, image_congr fun y hy => h1 y (hL hy), image_id']

/-- Hamiltonian isotopy is transitive. -/
theorem trans (h : KahlerPotential.AreHamiltonianIsotopic Φ Y L L')
    (h' : KahlerPotential.AreHamiltonianIsotopic Φ Y L' L'') :
    KahlerPotential.AreHamiltonianIsotopic Φ Y L L'' := by
  obtain ⟨hL, H, Θ, hΘ, rfl⟩ := h
  obtain ⟨-, H', Θ', hΘ', rfl⟩ := h'
  obtain ⟨H'', Θ'', hΘ'', h1, h2⟩ := hΘ.1.exists_concat hΘ'.1
  exact ⟨hL, H'', Θ'', ⟨hΘ'', h2 hΘ.2 hΘ'.2⟩, by simp only [h1, image_image]⟩

end AreHamiltonianIsotopic

namespace IsExactSymplectomorphism

variable {f g : E → E}

/-- The identity is an exact symplectomorphism. -/
protected theorem id (hY : KahlerPotential.IsSymplecticSubmanifold Φ Y) :
    KahlerPotential.IsExactSymplectomorphism Φ Y id := by
  have h : ∀ y ∈ Y, ∀ v ∈ tangent Y y, fderivWithin ℝ id Y y v = v := fun y _ v hv =>
    fderivWithin_eq_of_mem_tangent (hasFDerivWithinAt_id y Y) hv
  exact ⟨hY, contDiffOn_id, ⟨id, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, contDiffOn_id⟩,
    fun y hy v hv w hw => by rw [h y hy v hv, h y hy w hw, id], ⟨fun _ => 0, contDiffOn_const,
      fun y hy v hv => by
        rw [h y hy v hv, fderivWithin_eq_of_mem_tangent (hasFDerivWithinAt_const (0 : ℝ) y Y) hv]
        simp⟩, bijOn_id Y⟩

/-- An exact symplectomorphism has a smooth inverse that maps the submanifold to itself. -/
theorem exists_mapsTo_inverse (hf : KahlerPotential.IsExactSymplectomorphism Φ Y f) :
    ∃ g : E → E, MapsTo g Y Y ∧ InvOn g f Y Y ∧ ContDiffOn ℝ ∞ g Y := by
  obtain ⟨g, hinv, hg⟩ := hf.exists_inverse
  refine ⟨g, fun z hz => ?_, hinv, hg⟩
  obtain ⟨y, hy, rfl⟩ := hf.bijOn.surjOn hz
  rwa [hinv.1 hy]

/-- Composites of exact symplectomorphisms are exact symplectomorphisms. -/
theorem comp (hg : KahlerPotential.IsExactSymplectomorphism Φ Y g)
    (hf : KahlerPotential.IsExactSymplectomorphism Φ Y f) :
    KahlerPotential.IsExactSymplectomorphism Φ Y (g ∘ f) := by
  obtain ⟨f', hfY', hf', hfs'⟩ := hf.exists_mapsTo_inverse
  obtain ⟨g', hgY', hg', hgs'⟩ := hg.exists_mapsTo_inverse
  obtain ⟨k, hk, hkf⟩ := hf.exists_primitive
  obtain ⟨l, hl, hlg⟩ := hg.exists_primitive
  have hfY := hf.bijOn.mapsTo
  have hfd := hf.contDiffOn.differentiableOn (by simp)
  have hgd := hg.contDiffOn.differentiableOn (by simp)
  have hft : ∀ y ∈ Y, ∀ v ∈ tangent Y y, fderivWithin ℝ f Y y v ∈ tangent Y (f y) :=
    fun y hy v => fderivWithin_mem_tangent (hfd y hy) hfY
  have hd : ∀ y ∈ Y, ∀ v ∈ tangent Y y, fderivWithin ℝ (g ∘ f) Y y v =
      fderivWithin ℝ g Y (f y) (fderivWithin ℝ f Y y v) := fun y hy v hv =>
    fderivWithin_eq_of_mem_tangent
      ((hgd _ (hfY hy)).hasFDerivWithinAt.comp y (hfd y hy).hasFDerivWithinAt hfY) hv
  refine ⟨hf.isSymplecticSubmanifold, hg.contDiffOn.comp hf.contDiffOn hfY,
    ⟨f' ∘ g', hf'.comp hg' hfY hgY', hfs'.comp hgs' hgY'⟩, fun y hy v hv w hw => ?_,
    ⟨fun y => l (f y) + k y, (hl.comp hf.contDiffOn hfY).add hk, fun y hy v hv => ?_⟩,
    hg.bijOn.comp hf.bijOn⟩
  · rw [hd y hy v hv, hd y hy w hw, comp_apply,
      hg.kahlerForm_map _ (hfY hy) _ (hft y hy v hv) _ (hft y hy w hw),
      hf.kahlerForm_map y hy v hv w hw]
  · have h1 := fderivWithin_eq_of_mem_tangent
      (((hl.differentiableOn (by simp) _ (hfY hy)).hasFDerivWithinAt.comp y
        (hfd y hy).hasFDerivWithinAt hfY).add
          (hk.differentiableOn (by simp) y hy).hasFDerivWithinAt) hv
    refine Eq.trans ?_ h1.symm
    rw [add_apply, ContinuousLinearMap.comp_apply, ← hlg _ (hfY hy) _ (hft y hy v hv),
      ← hkf y hy v hv, hd y hy v hv]
    exact (sub_add_sub_cancel _ _ _).symm

/-- The inverse of an exact symplectomorphism is an exact symplectomorphism. -/
theorem exists_symm (hf : KahlerPotential.IsExactSymplectomorphism Φ Y f) :
    ∃ g : E → E, KahlerPotential.IsExactSymplectomorphism Φ Y g ∧ InvOn g f Y Y := by
  obtain ⟨g, hgY, hinv, hg⟩ := hf.exists_mapsTo_inverse
  obtain ⟨k, hk, hkf⟩ := hf.exists_primitive
  have hgd := hg.differentiableOn (by simp)
  have hgt : ∀ z ∈ Y, ∀ v ∈ tangent Y z, fderivWithin ℝ g Y z v ∈ tangent Y (g z) :=
    fun z hz v => fderivWithin_mem_tangent (hgd z hz) hgY
  have hd : ∀ z ∈ Y, ∀ v ∈ tangent Y z,
      fderivWithin ℝ f Y (g z) (fderivWithin ℝ g Y z v) = v := fun z hz v hv =>
    (fderivWithin_eq_of_mem_tangent ((hf.contDiffOn.differentiableOn (by simp) _
      (hgY hz)).hasFDerivWithinAt.comp z (hgd z hz).hasFDerivWithinAt hgY) hv).symm.trans
        (fderivWithin_eq_of_mem_tangent ((hasFDerivWithinAt_id z Y).congr hinv.2 (hinv.2 hz)) hv)
  refine ⟨g, ⟨hf.isSymplecticSubmanifold, hg, ⟨f, hinv.symm, hf.contDiffOn⟩,
    fun z hz v hv w hw => ?_, ⟨fun z => -k (g z), (hk.comp hg hgY).neg, fun z hz v hv => ?_⟩,
    hinv.symm.bijOn hgY hf.bijOn.mapsTo⟩, hinv⟩
  · rw [← hf.kahlerForm_map _ (hgY hz) _ (hgt z hz v hv) _ (hgt z hz w hw), hd z hz v hv,
      hd z hz w hw, hinv.2 hz]
  · have h1 := hkf _ (hgY hz) _ (hgt z hz v hv)
    rw [hd z hz v hv, hinv.2 hz] at h1
    exact ((neg_sub _ _).symm.trans (congrArg Neg.neg h1)).trans
      (fderivWithin_eq_of_mem_tangent ((hk.differentiableOn (by simp) _
        (hgY hz)).hasFDerivWithinAt.comp z (hgd z hz).hasFDerivWithinAt hgY).neg hv).symm

/-- A map that agrees with an exact symplectomorphism on the submanifold is one. -/
theorem congr (hf : KahlerPotential.IsExactSymplectomorphism Φ Y f) (h : EqOn f g Y) :
    KahlerPotential.IsExactSymplectomorphism Φ Y g := by
  obtain ⟨f', hfY', hf', hfs'⟩ := hf.exists_mapsTo_inverse
  obtain ⟨k, hk, hkf⟩ := hf.exists_primitive
  have hd : ∀ y ∈ Y, fderivWithin ℝ g Y y = fderivWithin ℝ f Y y := fun y hy =>
    fderivWithin_congr h.symm (h hy).symm
  refine ⟨hf.isSymplecticSubmanifold, hf.contDiffOn.congr h.symm,
    ⟨f', ⟨hf'.1.congr_right h, hf'.2.congr_right hfY' h⟩, hfs'⟩, fun y hy => ?_,
    ⟨k, hk, fun y hy => ?_⟩, hf.bijOn.congr h⟩
  · rw [hd y hy, ← h hy]
    exact hf.kahlerForm_map y hy
  · rw [hd y hy, ← h hy]
    exact hkf y hy

end IsExactSymplectomorphism

namespace AreHamiltonianIsotopicMaps

variable {f f' f'' g g' : E → E}

/-- An exact symplectomorphism is isotopic to itself. -/
theorem refl (hf : KahlerPotential.IsExactSymplectomorphism Φ Y f) :
    KahlerPotential.AreHamiltonianIsotopicMaps Φ Y f f :=
  ⟨hf, _, _, .refl hf.isSymplecticSubmanifold, fun _ _ => rfl⟩

/-- Isotopy of exact symplectomorphisms is symmetric. -/
theorem symm (h : KahlerPotential.AreHamiltonianIsotopicMaps Φ Y f f')
    (hf' : KahlerPotential.IsExactSymplectomorphism Φ Y f') :
    KahlerPotential.AreHamiltonianIsotopicMaps Φ Y f' f := by
  obtain ⟨hf, H, Θ, hΘ, h1⟩ := h
  obtain ⟨Θ', hΘ', h2⟩ := hΘ.exists_reverse
  exact ⟨hf', _, _, hΘ', fun y hy => by rw [← h1 y hy, h2 _ (hf.bijOn.mapsTo hy)]⟩

/-- Isotopy of maps is transitive. -/
theorem trans (h : KahlerPotential.AreHamiltonianIsotopicMaps Φ Y f f')
    (h' : KahlerPotential.AreHamiltonianIsotopicMaps Φ Y f' f'') :
    KahlerPotential.AreHamiltonianIsotopicMaps Φ Y f f'' := by
  obtain ⟨hf, H, Θ, hΘ, h1⟩ := h
  obtain ⟨-, H', Θ', hΘ', h2⟩ := h'
  obtain ⟨H'', Θ'', hΘ'', h3, -⟩ := hΘ.exists_concat hΘ'
  exact ⟨hf, _, _, hΘ'', fun y hy => by rw [h3, h1 y hy, h2 y hy]⟩

/-- Isotopy of maps is kept by an exact symplectomorphism that is performed first. -/
theorem comp_right (h : KahlerPotential.AreHamiltonianIsotopicMaps Φ Y f f')
    (hg : KahlerPotential.IsExactSymplectomorphism Φ Y g) :
    KahlerPotential.AreHamiltonianIsotopicMaps Φ Y (f ∘ g) (f' ∘ g) := by
  obtain ⟨hf, H, Θ, hΘ, h1⟩ := h
  exact ⟨hf.comp hg, H, Θ, hΘ, fun y hy => h1 _ (hg.bijOn.mapsTo hy)⟩

/-- Isotopic maps may be changed away from the submanifold. -/
theorem congr (h : KahlerPotential.AreHamiltonianIsotopicMaps Φ Y f f') (hf : EqOn f g Y)
    (hf' : EqOn f' g' Y) : KahlerPotential.AreHamiltonianIsotopicMaps Φ Y g g' := by
  obtain ⟨h1, H, Θ, hΘ, h2⟩ := h
  exact ⟨h1.congr hf, H, Θ, hΘ, fun y hy => by rw [← hf hy, h2 y hy, hf' hy]⟩

end AreHamiltonianIsotopicMaps

end KahlerPotential
