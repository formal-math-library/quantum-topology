import Canon.Other.Proofs.Lemmas.Analysis.CountableAvoidance
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.RegularTimes
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.FineOfMorse
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.MorseExistence
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.ShiftFamily
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.SliceAvoidance
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.StableMorse

/-!
# Fine surfaces are dense

Finitely many surfaces with generic ends are made fine at once by one small shift: a polynomial
shift puts all of them into Morse position, and a horizontal one, which keeps their critical
points, brings their moving slices at all other times into general position.

## Main results

* `LinkCobordism.exists_shift_forall_isFine`, `LinkCobordism.exists_isFine`.
-/

noncomputable section

open Set Filter Topology Function Module
open scoped ContDiff NNReal

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link}

/-- For a surface in Morse position countably many sets of small dimension contain the horizontal
fields that do not make it fine, once they are small enough to keep Morse position. -/
theorem IsMorsePosition.exists_sets_forall_isFine {T : LinkCobordism L₀ L₁} {w : SpaceTime → ℝ}
    (hw : ContDiff ℝ ∞ w) (hwne : ∀ p ∈ T.carrier, p.2 ∈ Ioo (0 : ℝ) 1 → w p ≠ 0) :
    ∃ (ι : Type) (_ : Countable ι) (bad : ι → Set (JetCoefficients SpaceTime 6)),
      (∀ i, dimH (bad i) < finrank ℝ (JetCoefficients SpaceTime 6)) ∧
      ∀ β, β ∉ ⋃ i, bad i → IsSmallShift (1 / 2) (horizontalField w β) →
        ∀ T' : LinkCobordism L₀ L₁,
          T'.carrier = (fun q => q + horizontalField w β q) '' T.carrier →
          (∀ p a b, T.IsPositiveFrame p a b → T'.IsPositiveFrame (p + horizontalField w β p)
            (a + fderiv ℝ (horizontalField w β) p a) (b + fderiv ℝ (horizontalField w β) p b)) →
          T'.IsMorsePosition → T'.IsFine := by
  set R := {τ : ℝ | τ ∈ Ioo (0 : ℝ) 1 ∧ ∀ p ∈ T.carrier, p.2 = τ → ¬ T.IsCriticalPoint p}
  have hfam : ∀ τ : R, ∃ a b : ℝ, τ.1 ∈ Ioo a b ∧ Icc a b ⊆ Icc 0 1 ∧
      ∃ F : CurveFamily, T.IsSliceFamily a b F := fun ⟨τ, hτ, hreg⟩ => by
    obtain ⟨δ, hδ, hF⟩ := T.exists_isSliceFamily_of_regular (Ioo_subset_Icc_self hτ) hreg
    have hm : 0 < min δ (min τ (1 - τ)) := lt_min hδ (lt_min hτ.1 (by linarith [hτ.2]))
    have := min_le_left δ (min τ (1 - τ))
    have := (min_le_right δ (min τ (1 - τ))).trans (min_le_left τ (1 - τ))
    have := (min_le_right δ (min τ (1 - τ))).trans (min_le_right τ (1 - τ))
    have hsub : Icc (τ - min δ (min τ (1 - τ))) (τ + min δ (min τ (1 - τ))) ⊆
        Icc (τ - δ) (τ + δ) ∩ Icc 0 1 := fun σ hσ =>
      ⟨⟨by linarith [hσ.1], by linarith [hσ.2]⟩, by linarith [hσ.1], by linarith [hσ.2]⟩
    exact ⟨_, _, ⟨by linarith, by linarith⟩, hsub.trans inter_subset_right,
      hF _ _ (by linarith) hsub⟩
  choose a b hτab hab F hF using hfam
  obtain ⟨J, hJ, hJU⟩ := TopologicalSpace.isOpen_iUnion_countable (fun τ : R => Ioo (a τ) (b τ))
    fun _ => isOpen_Ioo
  have := hJ.to_subtype
  refine ⟨J, inferInstance, fun x => {β | ¬ CurveFamily.IsNondegenerate fun i z => shadowPoint
    ((F x.1).spaceTimePoint (a x.1) (b x.1) i z +
      horizontalField w β ((F x.1).spaceTimePoint (a x.1) (b x.1) i z))},
    fun x => (hF x.1).dimH_setOf_not_isNondegenerate_lt hw (fun p hp hpt => hwne p hp
      ⟨lt_of_le_of_lt (hab x.1 ⟨le_rfl, (hF x.1).1.le⟩).1 hpt.1,
        hpt.2.trans_le (hab x.1 ⟨(hF x.1).1.le, le_rfl⟩).2⟩) le_rfl,
    fun β hβ hv T' hT' hfr hM => hM.isFine fun τ hτ hreg => ?_⟩
  have hkeep : ∀ q, (horizontalField w β q).2 = 0 := fun q => rfl
  have hτR : τ ∈ R := ⟨hτ, fun p hp hpτ hc =>
    hreg (p + horizontalField w β p) (hT' ▸ ⟨p, hp, rfl⟩) (by simpa [hkeep] using hpτ)
      ((isCriticalPoint_shift_iff hv le_rfl hkeep hT').2 hc)⟩
  obtain ⟨x, hx, hτx⟩ := mem_iUnion₂.1
    (hJU.symm.subset (mem_iUnion.2 ⟨⟨τ, hτR⟩, hτab ⟨τ, hτR⟩⟩))
  obtain ⟨e, he, hs, hs'⟩ := hv.exists_equiv le_rfl
  have hsnd : ∀ q, (e q).2 = q.2 := fun q => by simp [he, hkeep]
  have hD : ∀ p c, fderiv ℝ e p c = c + fderiv ℝ (horizontalField w β) p c := fun p c => by
    rw [he, (hv.hasFDerivAt p).fderiv]
    simp
  have hF' := (hF x).image hs (hs'.differentiable (by simp)) hsnd (T' := T') (by rw [he, hT'])
    fun p c d h => by
      rw [hD, hD, he]
      exact hfr p c d h
  set F' := (F x).image (a x) (b x) hs (hs'.differentiable (by simp)) hsnd
  have hnd : CurveFamily.IsNondegenerate F'.plane := by
    have h := fun h => hβ (mem_iUnion.2 ⟨⟨x, hx⟩, h⟩)
    simp only [mem_ofPred_eq] at h
    have e' : (fun (i : Fin (F x).numComponents) z => shadowPoint
        ((F x).spaceTimePoint (a x) (b x) i z +
          horizontalField w β ((F x).spaceTimePoint (a x) (b x) i z))) = F'.plane :=
      funext fun i => funext fun z => congrArg shadowPoint (congrFun he _).symm
    exact e' ▸ not_not.1 h
  have hlen : 0 < b x - a x := sub_pos.2 (hF x).1
  set s := (τ - a x) / (b x - a x) with hsdef
  have hts : a x + s * (b x - a x) = τ := by rw [hsdef, div_mul_cancel₀ _ hlen.ne']; ring
  have hs01 : s ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith [hτx.1]) hlen, by rw [div_lt_one hlen]; linarith [hτx.2]⟩
  rcases CurveFamily.IsNondegenerate.isGeneric_or_event hnd hs01 with hg | hev
  · exact Or.inl (hts ▸ hF'.isGenericOver_of_isGeneric _ hg)
  · exact Or.inr ⟨a x, b x, F', s, hF', hs01, hts, hev⟩

/-- One small shift makes finitely many surfaces with generic ends fine, carrying each with its
frames to a surface isotopic to it relative to the ends. -/
theorem exists_shift_forall_isFine {κ : Type*} [Finite κ] {A B : κ → Link}
    (S : ∀ j, LinkCobordism (A j) (B j))
    (h₀ : ∀ j, (S j).IsGenericOver 0 univ) (h₁ : ∀ j, (S j).IsGenericOver 1 univ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ v, IsSmallShift ε v ∧ ∀ j, ∃ T : LinkCobordism (A j) (B j),
      (S j).IsIsotopicRelBoundary T ∧
      T.carrier = (fun q => q + v q) '' (S j).carrier ∧
      (∀ p a b, (S j).IsPositiveFrame p a b →
        T.IsPositiveFrame (p + v p) (a + fderiv ℝ v p a) (b + fderiv ℝ v p b)) ∧
      T.IsFine := by
  obtain ⟨R, hR⟩ := ((isCompact_iUnion fun j => (S j).isCompact).isBounded.exists_norm_le)
  obtain ⟨w, hw, hwc, hwends, hwne⟩ := exists_innerWeight (R + 1)
  let X : JetCoefficients SpaceTime 4 → SpaceTime → SpaceTime := fun α p => w p • polyField α p
  let Z : JetCoefficients SpaceTime 4 × JetCoefficients SpaceTime 6 → SpaceTime → SpaceTime :=
    fun c q => X c.1 q + horizontalField w c.2 (q + X c.1 q)
  have hX : ContDiff ℝ ∞ (uncurry X) :=
    (hw.comp contDiff_snd).smul (contDiff_polyField (E := SpaceTime) 4)
  have hH : ContDiff ℝ ∞ (uncurry fun β => horizontalField (n := 6) w β) :=
    contDiff_horizontalField hw 6
  have hXK : ∀ α, ∀ q ∉ tsupport w, X α q = 0 := fun α q hq => by
    simp [X, image_eq_zero_of_notMem_tsupport hq]
  have hHK : ∀ β : JetCoefficients SpaceTime 6, ∀ q ∉ tsupport w, horizontalField w β q = 0 :=
    fun β q hq => by simp [horizontalField, image_eq_zero_of_notMem_tsupport hq]
  have hXends : ∀ α x, X α (x, 0) = 0 ∧ X α (x, 1) = 0 := fun α x => by simp [X, hwends]
  have hHends : ∀ (β : JetCoefficients SpaceTime 6) x,
      horizontalField w β (x, 0) = 0 ∧ horizontalField w β (x, 1) = 0 :=
    fun β x => by simp [horizontalField, hwends]
  have hZ : ContDiff ℝ ∞ (uncurry Z) := by
    have h1 : ContDiff ℝ ∞ fun c : (JetCoefficients SpaceTime 4 × JetCoefficients SpaceTime 6) ×
        SpaceTime => X c.1.1 c.2 :=
      hX.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    exact h1.add (hH.comp ((contDiff_snd.comp contDiff_fst).prodMk (contDiff_snd.add h1)))
  have hev : ∀ᶠ c in 𝓝 ((0 : JetCoefficients SpaceTime 4), (0 : JetCoefficients SpaceTime 6)),
      IsSmallShift ε (Z c) ∧ IsSmallShift (1 / 2) (X c.1) := by
    refine Eventually.and ?_ ((continuous_fst.tendsto
      ((0 : JetCoefficients SpaceTime 4), (0 : JetCoefficients SpaceTime 6))).eventually
      (p := fun α => IsSmallShift (1 / 2) (X α)) (eventually_isSmallShift hX
      (funext fun p => by simp [X, polyField]) hwc hXK hXends one_half_pos))
    refine eventually_isSmallShift hZ (funext fun q => ?_) hwc (fun c q hq => ?_)
      (fun c x => ?_) hε
    · simp [Z, X, horizontalField, polyField]
    · simp [Z, hXK c.1 q hq, hHK c.2 q hq]
    · simp [Z, (hXends c.1 x).1, (hXends c.1 x).2, (hHends c.2 x).1, (hHends c.2 x).2]
  rw [nhds_prod_eq] at hev
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 hev
  -- first stage
  have hSw : ∀ j, ∀ p ∈ (S j).carrier, p.2 ∈ Ioo (0 : ℝ) 1 → w p ≠ 0 := fun j p hp hi =>
    hwne p hi ((hR p (mem_iUnion.2 ⟨j, hp⟩)).trans (by linarith))
  obtain ⟨α, hαbad, hα⟩ := (dense_compl_iUnion_of_dimH_lt fun j =>
    (S j).dimH_setOf_not_isMorsePosition_lt (h₀ j) (h₁ j) hw (hSw j)).exists_mem_open
    isOpen_interior ⟨0, mem_interior_iff_mem_nhds.2 (hP.and (eventually_isSmallShift hX
      (funext fun p => by simp [X, polyField]) hwc hXK hXends one_half_pos))⟩
  obtain ⟨hαP, hαhalf⟩ := interior_subset hα
  choose T₁ hiso₁ hcar₁ hfr₁ using fun j => (S j).exists_shifted hαhalf le_rfl
  have hM : ∀ j, (T₁ j).IsMorsePosition := fun j => by_contra fun h =>
    hαbad (mem_iUnion.2 ⟨j, hαhalf, T₁ j, hcar₁ j, h⟩)
  have hTw : ∀ j, ∀ p ∈ (T₁ j).carrier, p.2 ∈ Ioo (0 : ℝ) 1 → w p ≠ 0 := fun j p hp hi => by
    rw [hcar₁ j] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    refine hwne _ hi ((norm_add_le q (X α q)).trans ?_)
    linarith [hR q (mem_iUnion.2 ⟨j, hq⟩), hαhalf.norm_le q]
  -- second stage
  choose δ hδ hstab using fun j => (hM j).exists_stable
  choose ι hι bad hbad hgood using fun j =>
    IsMorsePosition.exists_sets_forall_isFine (T := T₁ j) hw (hTw j)
  have hδev : ∀ j, ∀ᶠ β in 𝓝 (0 : JetCoefficients SpaceTime 6),
      IsSmallShift (δ j) (horizontalField w β) := fun j =>
    eventually_isSmallShift hH (funext fun p => by simp [horizontalField, polyField]) hwc hHK
      hHends (hδ j)
  obtain ⟨β, hβbad, hβ⟩ := (dense_compl_iUnion_of_dimH_lt
    (s := fun x : Σ j, ι j => bad x.1 x.2) fun x => hbad x.1 x.2).exists_mem_open
    isOpen_interior ⟨0, mem_interior_iff_mem_nhds.2 ((eventually_all.2 hδev).and (hQ.and
      (eventually_isSmallShift hH (funext fun p => by simp [horizontalField, polyField]) hwc hHK
        hHends one_half_pos)))⟩
  obtain ⟨hβδ, hβQ, hβhalf⟩ := interior_subset hβ
  refine ⟨Z (α, β), (hPQ hαP hβQ).1, fun j => ?_⟩
  obtain ⟨T, hiso, hcar, hfr⟩ := (T₁ j).exists_shifted hβhalf le_rfl
  refine ⟨T, (hiso₁ j).trans hiso, ?_, fun p c d h => ?_,
    hgood j β (fun h => ?_) hβhalf T hcar hfr (hstab j _ (hβδ j) (fun q => rfl) T hcar)⟩
  · rw [hcar, hcar₁ j, image_image]
    exact image_congr fun q _ => add_assoc _ _ _
  · have hd : fderiv ℝ (Z (α, β)) p = fderiv ℝ (X α) p + (fderiv ℝ (horizontalField w β)
        (p + X α p)).comp (ContinuousLinearMap.id ℝ SpaceTime + fderiv ℝ (X α) p) :=
      ((hαhalf.contDiff.differentiable (by simp) p).hasFDerivAt.add
        ((hβhalf.contDiff.differentiable (by simp) _).hasFDerivAt.comp p
          (hαhalf.hasFDerivAt p))).fderiv
    have := hfr _ _ _ (hfr₁ j p c d h)
    simpa [hd, Z, add_assoc] using this
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact hβbad (mem_iUnion.2 ⟨⟨j, i⟩, hi⟩)

/-- Every surface whose ends are in general position is isotopic relative to them to a fine
one. -/
theorem exists_isFine (S : LinkCobordism L₀ L₁) (h₀ : S.IsGenericOver 0 univ)
    (h₁ : S.IsGenericOver 1 univ) :
    ∃ T : LinkCobordism L₀ L₁, S.IsIsotopicRelBoundary T ∧ T.IsFine := by
  obtain ⟨_, -, h⟩ := exists_shift_forall_isFine (fun _ : Unit => S) (fun _ => h₀) (fun _ => h₁)
    one_pos
  obtain ⟨T, hiso, -, -, hT⟩ := h ()
  exact ⟨T, hiso, hT⟩

end Canon.LinkCobordism
