import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.ShiftLimits
import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.MotionAgreement

/-!
# Motions of columns near a resting one

Let a column of a surface rest outside its disc. A surface got by a small shift that has the same
slices at the two times moves nothing that is rigid outside the disc: every motion of its column
keeps the places of the crossings there, the points over them, the points over the rim and the
sets closed off from the rest of the link.

## Main results

* `LinkCobordism.exists_planeMap_eq_of_resting`: crossings keep their places;
* `LinkCobordism.exists_spaceMap_eq_of_crossing`, `LinkCobordism.exists_spaceMap_eq_of_rim`:
  points over crossings and over the rim stay;
* `LinkCobordism.exists_spaceMap_image_eq`: closed-off sets stay.
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology

namespace Canon.LinkCobordism

variable {L₀ L₁ L : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ} {A : Set (ℝ × ℝ)}

/-- The points of a nearby surface over a closed set where the slices rest are near the link. -/
theorem exists_near_image (hA : IsClosed A) (hAd : Disjoint A (openRoundDisc c r))
    (hrest : ∀ t ∈ Icc a b, ∀ x, (x 0, x 1) ∉ openRoundDisc c r →
      ((x, t) ∈ T.carrier ↔ x ∈ L.image))
    {O : Set (EuclideanSpace ℝ (Fin 3))} (hO : IsOpen O)
    (hLO : L.image ∩ cylinderOver A ⊆ O) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier →
        ∀ q ∈ S.carrier, q.2 ∈ Icc a b → shadowPoint q ∈ A → q.1 ∈ O := by
  have hB : IsClosed ({p | shadowPoint p ∈ A ∧ p.2 ∈ Icc a b} : Set SpaceTime) :=
    (hA.preimage (by unfold shadowPoint; fun_prop)).inter (isClosed_Icc.preimage continuous_snd)
  obtain ⟨ε, hε, hP⟩ := T.exists_size_forall hB (P := fun w x => (x + w x).1 ∈ O)
    fun δ w x p hw hδ hx hxp hp =>
      ((continuous_fst.tendsto p).comp (tendsto_add_shift hw hδ hxp)).eventually
        (hO.mem_nhds (hLO ⟨(hrest p.2 hp.2 p.1 (disjoint_left.1 hAd hp.1)).1
          (T.isCompact.isClosed.mem_of_tendsto hxp (Eventually.of_forall hx)), hp.1⟩))
  refine ⟨ε, hε, fun w hw S hS q hq hqt hqA => ?_⟩
  rw [hS] at hq
  obtain ⟨x, hx, rfl⟩ := hq
  exact hP w hw x hx ⟨x + w x, ⟨hqA, hqt⟩, by simpa using hε.le⟩

/-- Outside the disc two points of a nearby surface at one time lie over one place only near the
crossings of the link. -/
theorem exists_near_crossing (hcol : T.IsColumn c r a b)
    (hrest : ∀ t ∈ Icc a b, ∀ x, (x 0, x 1) ∉ openRoundDisc c r →
      ((x, t) ∈ T.carrier ↔ x ∈ L.image))
    {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hLO : ∀ x ∈ L.image, ∀ y ∈ L.image, x ≠ y → ((x 0, x 1) : ℝ × ℝ) = (y 0, y 1) →
      (x 0, x 1) ∉ openRoundDisc c r → (x 0, x 1) ∈ O) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier → ∀ q ∈ S.carrier, ∀ q' ∈ S.carrier,
        q.2 ∈ Icc a b → q'.2 = q.2 → shadowPoint q = shadowPoint q' → q ≠ q' →
          shadowPoint q ∉ openRoundDisc c r → shadowPoint q ∈ O := by
  have hB : IsClosed ({p | shadowPoint p ∈ (openRoundDisc c r)ᶜ ∩ Oᶜ ∧ p.2 ∈ Icc a b} :
      Set SpaceTime) :=
    (((isOpen_lt (by fun_prop) continuous_const : IsOpen (openRoundDisc c r)).isClosed_compl.inter
      hO.isClosed_compl).preimage (by unfold shadowPoint; fun_prop)).inter
        (isClosed_Icc.preimage continuous_snd)
  obtain ⟨ε, hε, hP⟩ := T.exists_size_forall hB (P := fun w x => ∀ y ∈ T.carrier,
      shadowTime (x + w x) = shadowTime (y + w y) → x = y) fun δ w x p hw hδ hx hxp hp => by
    have hpT := T.isCompact.isClosed.mem_of_tendsto hxp (Eventually.of_forall hx)
    refine T.eventually_forall_eq shadowTime hw hδ hx hxp ((hasNoVerticalTangent_iff T).1
      ((hcol.generic_outside p.2 hp.2).1 p ⟨hpT, rfl, hp.1.1⟩).2) fun q hq e => ?_
    simp only [shadowTime_apply, Prod.mk.injEq] at e
    obtain ⟨hsh, ht⟩ := e
    refine Prod.ext ?_ ht
    by_contra hne
    exact hp.1.2 (hLO p.1 ((hrest p.2 hp.2 p.1 hp.1.1).1 hpT) q.1
      ((hrest q.2 (ht ▸ hp.2) q.1 fun h => hp.1.1 (hsh ▸ h)).1 hq)
      (fun e => hne e.symm) hsh.symm hp.1.1)
  refine ⟨ε, hε, fun w hw S hS q hq q' hq' hqt ht hsh hne hout => ?_⟩
  by_contra hqO
  rw [hS] at hq hq'
  obtain ⟨x, hx, rfl⟩ := hq
  obtain ⟨y, hy, rfl⟩ := hq'
  exact hne (by rw [hP w hw x hx ⟨x + w x, ⟨⟨hout, hqO⟩, hqt⟩, by simpa using hε.le⟩ y hy
    (by simp only [shadowTime_apply, hsh, ht])])

/-- A moving point of a nearby surface that stays over a closed set stays in one of two separated
neighbourhoods of the link there. -/
theorem exists_spaceMap_mem_iff (hab : a ≤ b) (hA : IsClosed A)
    (hAd : Disjoint A (openRoundDisc c r))
    (hrest : ∀ t ∈ Icc a b, ∀ x, (x 0, x 1) ∉ openRoundDisc c r →
      ((x, t) ∈ T.carrier ↔ x ∈ L.image))
    {U W : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hW : IsOpen W) (hUW : Disjoint U W)
    (hLUW : L.image ∩ cylinderOver A ⊆ U ∪ W) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier →
        ∀ {c₀ : ℝ × ℝ} {ρ : ℝ} (M : S.ColumnMotion c r c₀ ρ a b) (x : EuclideanSpace ℝ (Fin 3)),
          (x, a) ∈ S.carrier → (∀ σ ∈ Icc a b, shadowPoint (M.flow (σ - a) (x, a)) ∈ A) →
            (x ∈ U ↔ M.spaceMap x ∈ U) := by
  obtain ⟨ε, hε, hnear⟩ := exists_near_image hA hAd hrest (hU.union hW) hLUW
  refine ⟨ε, hε, fun w hw S hS c₀ ρ M x hx hstay => ?_⟩
  set y : ℝ → EuclideanSpace ℝ (Fin 3) := fun σ => (M.flow (σ - a) (x, a)).1
  have hy : Continuous y := continuous_fst.comp (M.contDiff_flow.continuous.comp
    ((continuous_id.sub continuous_const).prodMk continuous_const))
  have ha : y a = x := by simp [y, M.flow_zero]
  have hb : y b = M.spaceMap x := rfl
  have hmov : S.IsMovingPart c r a b (shadowPoint (x, a)) := .inl (disjoint_left.1 hAd (by
    simpa [M.flow_zero] using hstay a (left_mem_Icc.2 hab)))
  have hsub : y '' Icc a b ⊆ U ∪ W := by
    rintro _ ⟨σ, hσ, rfl⟩
    obtain ⟨hmem, htime, -⟩ := M.orbit_mem (p := (x, a)) hx (left_mem_Icc.2 hab) hmov hσ
    exact hnear w hw S hS _ hmem (htime.symm ▸ hσ) (hstay σ hσ)
  suffices y a ∈ U ↔ y b ∈ U by rwa [ha, hb] at this
  rcases (isPreconnected_Icc.image y hy.continuousOn).subset_or_subset hU hW hUW hsub with h | h
  · exact iff_of_true (h ⟨a, left_mem_Icc.2 hab, rfl⟩) (h ⟨b, right_mem_Icc.2 hab, rfl⟩)
  · exact iff_of_false (disjoint_right.1 hUW (h ⟨a, left_mem_Icc.2 hab, rfl⟩))
      (disjoint_right.1 hUW (h ⟨b, right_mem_Icc.2 hab, rfl⟩))

/-- A crossing outside the disc keeps its place under the motions of nearby surfaces with the same
slices at the two times, and stays in any given neighbourhood on the way. -/
theorem exists_planeMap_eq_of_resting (hcol : T.IsColumn c r a b)
    (hrest : ∀ t ∈ Icc a b, ∀ x, (x 0, x 1) ∉ openRoundDisc c r →
      ((x, t) ∈ T.carrier ↔ x ∈ L.image))
    {D : LinkDiagram} (V : D.Drawing L) {x y : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ L.image)
    (hy : y ∈ L.image) (hxy : x ≠ y) (hsh : ((x 0, x 1) : ℝ × ℝ) = (y 0, y 1))
    (hout : (x 0, x 1) ∉ openRoundDisc c r) {G : Set (ℝ × ℝ)} (hG : G ∈ 𝓝 (x 0, x 1)) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier →
      (∀ t ∈ ({a, b} : Set ℝ), ∀ z, (z, t) ∈ S.carrier ↔ (z, t) ∈ T.carrier) →
        ∀ {c₀ : ℝ × ℝ} {ρ : ℝ} (M : S.ColumnMotion c r c₀ ρ a b),
          M.planeMap (x 0, x 1) = (x 0, x 1) ∧
            ∀ σ ∈ Icc a b, (M.planeFlow (σ - a) ((x 0, x 1), a)).1 ∈ G := by
  set P : ℝ × ℝ := (x 0, x 1)
  obtain ⟨U₀, W, hU₀, hW, hPU, hrestW, hdisj⟩ := SeparatedNhds.of_finite (finite_singleton P)
    ((finite_range V.crossingPoint).sdiff (t := {P})) disjoint_sdiff_self_right
  obtain ⟨G', hG', hG'o, hPG⟩ := _root_.mem_nhds_iff.1 hG
  set U := U₀ ∩ G'
  have hPU' : P ∈ U := ⟨hPU rfl, hPG⟩
  have hUW : Disjoint U W := hdisj.mono_left inter_subset_left
  have hab := hcol.lt.le
  obtain ⟨ε, hε, hnear⟩ := exists_near_crossing hcol hrest ((hU₀.inter hG'o).union hW)
    fun z hz z' hz' hne he _ => by
      obtain ⟨k, hk⟩ := V.exists_crossingPoint_eq hz hz' hne he
      rcases eq_or_ne ((z 0, z 1) : ℝ × ℝ) P with e | e
      · exact .inl (e ▸ hPU')
      · exact .inr (hrestW ⟨⟨k, hk⟩, e⟩)
  refine ⟨ε, hε, fun w hw S hS hends c₀ ρ M => ?_⟩
  set Q : ℝ → ℝ × ℝ := fun σ => (M.planeFlow (σ - a) (P, a)).1
  have hQ : Continuous Q := continuous_fst.comp (M.continuous_planeFlow.comp
    ((continuous_id.sub continuous_const).prodMk continuous_const))
  have hmemS : ∀ z ∈ L.image, (z 0, z 1) ∉ openRoundDisc c r → ((z, a) : SpaceTime) ∈ S.carrier :=
    fun z hz hzo => (hends a (by simp) z).2 ((hrest a (left_mem_Icc.2 hab) z hzo).2 hz)
  have hpair : ∀ σ ∈ Icc a b, ∃ q ∈ S.carrier, ∃ q' ∈ S.carrier, q.2 = σ ∧ q'.2 = q.2 ∧ q ≠ q' ∧
      shadowPoint q = shadowPoint q' ∧ shadowPoint q = Q σ ∧ Q σ ∉ openRoundDisc c r := by
    intro σ hσ
    obtain ⟨h₁, t₁, -⟩ := M.orbit_mem (p := (x, a)) (hmemS x hx hout) (left_mem_Icc.2 hab)
      (.inl hout) hσ
    obtain ⟨h₂, t₂, -⟩ := M.orbit_mem (p := (y, a)) (hmemS y hy (hsh ▸ hout))
      (left_mem_Icc.2 hab) (.inl (show (y 0, y 1) ∉ _ from hsh ▸ hout)) hσ
    refine ⟨_, h₁, _, h₂, t₁, t₂.trans t₁.symm, fun e => hxy ?_, ?_, M.shadowPoint_flow _ _,
      fun h => hout ((M.mem_openRoundDisc_iff _ (P, a)).1 h)⟩
    · have h := congrArg (M.flow (-(σ - a))) e
      simp only [← M.flow_add, neg_add_cancel, M.flow_zero, Prod.mk.injEq, and_true] at h
      exact h
    · rw [M.shadowPoint_flow, M.shadowPoint_flow]
      exact congrArg (fun R => (M.planeFlow (σ - a) (R, a)).1) hsh
  have hsub : Q '' Icc a b ⊆ U := by
    refine (isPreconnected_Icc.image Q hQ.continuousOn).subset_left_of_subset_union
      (hU₀.inter hG'o) hW hUW ?_ ⟨P, ⟨a, left_mem_Icc.2 hab, by simp [Q, M.planeFlow_zero]⟩, hPU'⟩
    rintro _ ⟨σ, hσ, rfl⟩
    obtain ⟨q, hq, q', hq', t₁, t₂, hne, he, hsq, ho⟩ := hpair σ hσ
    rw [← hsq] at ho ⊢
    exact hnear w hw S hS q hq q' hq' (t₁ ▸ hσ) t₂ he hne ho
  refine ⟨?_, fun σ hσ => hG' (hsub ⟨σ, hσ, rfl⟩).2⟩
  obtain ⟨q, hq, q', hq', t₁, t₂, hne, he, hsq, ho⟩ := hpair b (right_mem_Icc.2 hab)
  have hmem : ∀ q ∈ S.carrier, q.2 = b → shadowPoint q ∉ openRoundDisc c r → q.1 ∈ L.image := by
    rintro ⟨z, _⟩ hq rfl hzo
    exact (hrest _ (right_mem_Icc.2 hab) z hzo).1 ((hends _ (by simp) z).1 hq)
  obtain ⟨k, hk⟩ := V.exists_crossingPoint_eq (hmem q hq t₁ (hsq.symm ▸ ho))
    (hmem q' hq' (t₂.trans t₁) (he ▸ hsq.symm ▸ ho))
    (fun e => hne (Prod.ext e t₂.symm)) he
  have hb : Q b = M.planeMap P := rfl
  by_contra hne'
  refine disjoint_left.1 hUW (hsub ⟨b, right_mem_Icc.2 hab, rfl⟩) (hrestW ⟨⟨k, hk.trans hsq⟩, ?_⟩)
  exact fun e => hne' (hb ▸ e)

/-- A point over a crossing outside the disc stays under such motions. -/
theorem exists_spaceMap_eq_of_crossing (hcol : T.IsColumn c r a b)
    (hrest : ∀ t ∈ Icc a b, ∀ x, (x 0, x 1) ∉ openRoundDisc c r →
      ((x, t) ∈ T.carrier ↔ x ∈ L.image))
    {D : LinkDiagram} (V : D.Drawing L) {x y : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ L.image)
    (hy : y ∈ L.image) (hxy : x ≠ y) (hsh : ((x 0, x 1) : ℝ × ℝ) = (y 0, y 1))
    (hout : (x 0, x 1) ∉ openRoundDisc c r) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier →
      (∀ t ∈ ({a, b} : Set ℝ), ∀ z, (z, t) ∈ S.carrier ↔ (z, t) ∈ T.carrier) →
        ∀ {c₀ : ℝ × ℝ} {ρ : ℝ} (M : S.ColumnMotion c r c₀ ρ a b), M.spaceMap x = x := by
  set P : ℝ × ℝ := (x 0, x 1)
  have hab := hcol.lt.le
  have ha := left_mem_Icc.2 hab
  -- only the two points lie over the place
  have hfib : ∀ z ∈ L.image, ((z 0, z 1) : ℝ × ℝ) = P → z = x ∨ z = y := fun z hz hzP => by
    rcases (hcol.generic_outside a ha).2.2 (x, a) ⟨(hrest a ha x hout).2 hx, rfl, hout⟩
      (y, a) ⟨(hrest a ha y (hsh ▸ hout)).2 hy, rfl, show (y 0, y 1) ∉ _ from hsh ▸ hout⟩
      (z, a) ⟨(hrest a ha z (hzP ▸ hout)).2 hz, rfl, show (z 0, z 1) ∉ _ from hzP ▸ hout⟩
      hsh hzP.symm with e | e | e
    exacts [absurd (congrArg Prod.fst e) hxy, .inl (congrArg Prod.fst e).symm,
      .inr (congrArg Prod.fst e).symm]
  obtain ⟨U, W, hU, hW, hxU, hyW, hUW⟩ := t2_separation hxy
  -- near the place the link lies in the two neighbourhoods
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin 3) => ((z 0, z 1) : ℝ × ℝ) := by fun_prop
  have hcl : IsClosed ((fun z : EuclideanSpace ℝ (Fin 3) => ((z 0, z 1) : ℝ × ℝ)) ''
      (L.image \ (U ∪ W))) :=
    ((L.isCompact_image.diff (hU.union hW)).image hcont).isClosed
  have hPnot : P ∉ (fun z : EuclideanSpace ℝ (Fin 3) => ((z 0, z 1) : ℝ × ℝ)) ''
      (L.image \ (U ∪ W)) := by
    rintro ⟨z, ⟨hz, hzO⟩, hzP⟩
    rcases hfib z hz hzP with rfl | rfl
    exacts [hzO (.inl hxU), hzO (.inr hyW)]
  obtain ⟨η, hη, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hcl.isOpen_compl.mem_nhds hPnot)
  obtain ⟨ε₁, hε₁, hplane⟩ := exists_planeMap_eq_of_resting hcol hrest V hx hy hxy hsh hout
    (closedBall_mem_nhds P hη)
  obtain ⟨ε₂, hε₂, hspace⟩ := exists_spaceMap_mem_iff hab
    (A := closedBall P η ∩ (openRoundDisc c r)ᶜ)
    (isClosed_closedBall.inter (isOpen_lt (by fun_prop) continuous_const).isClosed_compl)
    (disjoint_left.2 fun z hz => hz.2) hrest hU hW hUW fun z hz => by
      by_contra hzO
      exact hball hz.2.1 ⟨z, ⟨hz.1, hzO⟩, rfl⟩
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun w hw S hS hends c₀ ρ M => ?_⟩
  obtain ⟨hP, hstay⟩ := hplane w (hw.mono (min_le_left _ _)) S hS hends M
  have hxS : ((x, a) : SpaceTime) ∈ S.carrier :=
    (hends a (by simp) x).2 ((hrest a ha x hout).2 hx)
  have hU' := (hspace w (hw.mono (min_le_right _ _)) S hS M x hxS fun σ hσ => by
    rw [M.shadowPoint_flow]
    exact ⟨hstay σ hσ, fun h => hout ((M.mem_openRoundDisc_iff _ (P, a)).1 h)⟩).1 hxU
  have hshadow : ((M.spaceMap x 0, M.spaceMap x 1) : ℝ × ℝ) = P :=
    (M.spaceMap_shadow x).trans hP
  have hmem : M.spaceMap x ∈ L.image := by
    refine (hrest b (right_mem_Icc.2 hab) _ (hshadow ▸ hout)).1 ((hends b (by simp) _).1 ?_)
    rw [← M.flow_eq_spaceMap]
    exact (M.orbit_mem (p := (x, a)) hxS ha (.inl hout) (right_mem_Icc.2 hab)).1
  exact (hfib _ hmem hshadow).resolve_right fun e => disjoint_left.1 hUW hU' (e.symm ▸ hyW)

/-- A point over the rim stays under such motions, the link having finitely many there. -/
theorem exists_spaceMap_eq_of_rim (hab : a ≤ b)
    (hrest : ∀ t ∈ Icc a b, ∀ x, (x 0, x 1) ∉ openRoundDisc c r →
      ((x, t) ∈ T.carrier ↔ x ∈ L.image))
    (hfin : {z ∈ L.image | (z 0 - c.1) ^ 2 + (z 1 - c.2) ^ 2 = r ^ 2}.Finite)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ L.image)
    (hxr : (x 0 - c.1) ^ 2 + (x 1 - c.2) ^ 2 = r ^ 2) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier →
      (∀ t ∈ ({a, b} : Set ℝ), ∀ z, (z, t) ∈ S.carrier ↔ (z, t) ∈ T.carrier) →
        ∀ {c₀ : ℝ × ℝ} {ρ : ℝ} (M : S.ColumnMotion c r c₀ ρ a b), M.spaceMap x = x := by
  set R : Set (ℝ × ℝ) := {z | (z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2 = r ^ 2}
  obtain ⟨U, W, hU, hW, hxU, hFW, hUW⟩ := SeparatedNhds.of_finite (finite_singleton x)
    (hfin.sdiff (t := {x})) disjoint_sdiff_self_right
  obtain ⟨ε, hε, hspace⟩ := exists_spaceMap_mem_iff (A := R) hab
    (isClosed_eq (by fun_prop) continuous_const)
    (disjoint_left.2 fun z (hz : _ = _) (h : _ < _) => h.ne hz) hrest hU hW hUW
    fun z ⟨hz, hzR⟩ => (em (z = x)).imp (fun e => hxU e) fun e => hFW ⟨⟨hz, hzR⟩, e⟩
  refine ⟨ε, hε, fun w hw S hS hends c₀ ρ M => ?_⟩
  have ha := left_mem_Icc.2 hab
  have hxo : (x 0, x 1) ∉ openRoundDisc c r := fun h : _ < _ => h.ne hxr
  have hxS : ((x, a) : SpaceTime) ∈ S.carrier :=
    (hends a (by simp) x).2 ((hrest a ha x hxo).2 hx)
  have hring : ∀ σ, shadowPoint (M.flow (σ - a) (x, a)) ∈ R := fun σ => by
    rw [M.shadowPoint_flow]
    exact le_antisymm (α := ℝ) ((M.mem_roundDisc_iff (σ - a) ((x 0, x 1), a)).2 hxr.le)
      (not_lt.1 fun h => hxo ((M.mem_openRoundDisc_iff (σ - a) ((x 0, x 1), a)).1 h))
  have hU' := (hspace w hw S hS M x hxS fun σ _ => hring σ).1 (hxU rfl)
  have hRb : ((M.spaceMap x 0, M.spaceMap x 1) : ℝ × ℝ) ∈ R := by
    have h := hring b
    rwa [M.flow_eq_spaceMap] at h
  have hmem : M.spaceMap x ∈ L.image := by
    refine (hrest b (right_mem_Icc.2 hab) _ fun h : _ < _ => h.ne hRb).1
      ((hends b (by simp) _).1 ?_)
    rw [← M.flow_eq_spaceMap]
    exact (M.orbit_mem (p := (x, a)) hxS ha (.inl hxo) (right_mem_Icc.2 hab)).1
  by_contra hne
  exact disjoint_left.1 hUW hU' (hFW ⟨⟨hmem, hRb⟩, hne⟩)

/-- A part of the link outside the disc that is closed off from the rest is carried onto itself by
such motions. -/
theorem exists_spaceMap_image_eq (hab : a ≤ b)
    (hrest : ∀ t ∈ Icc a b, ∀ x, (x 0, x 1) ∉ openRoundDisc c r →
      ((x, t) ∈ T.carrier ↔ x ∈ L.image))
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsCompact C)
    (hCL : C ⊆ L.image ∩ cylinderOver (openRoundDisc c r)ᶜ)
    (hrestC : IsClosed ((L.image ∩ cylinderOver (openRoundDisc c r)ᶜ) \ C)) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier →
      (∀ t ∈ ({a, b} : Set ℝ), ∀ z, (z, t) ∈ S.carrier ↔ (z, t) ∈ T.carrier) →
        ∀ {c₀ : ℝ × ℝ} {ρ : ℝ} (M : S.ColumnMotion c r c₀ ρ a b), M.spaceMap '' C = C := by
  obtain ⟨U, W, hU, hW, hCU, hRW, hUW⟩ := SeparatedNhds.of_isCompact_isClosed hC hrestC
    disjoint_sdiff_self_right
  obtain ⟨ε, hε, hspace⟩ := exists_spaceMap_mem_iff (A := (openRoundDisc c r)ᶜ) hab
    (isOpen_lt (by fun_prop) continuous_const).isClosed_compl disjoint_compl_left hrest hU hW hUW
    fun z hz => (em (z ∈ C)).imp (fun e => hCU e) fun e => hRW ⟨hz, e⟩
  refine ⟨ε, hε, fun w hw S hS hends c₀ ρ M => ?_⟩
  have hout : ∀ z, (M.spaceMap z 0, M.spaceMap z 1) ∈ openRoundDisc c r ↔
      (z 0, z 1) ∈ openRoundDisc c r := fun z => by
    rw [M.spaceMap_shadow]
    exact M.planeMap_mem_openRoundDisc_iff _
  -- a moved point over the outside is one of the link
  have hslice : ∀ z, (z 0, z 1) ∉ openRoundDisc c r →
      (((z, a) : SpaceTime) ∈ S.carrier ↔ ((M.spaceMap z, b) : SpaceTime) ∈ S.carrier) := by
    intro z hz
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← M.flow_eq_spaceMap]
      exact (M.orbit_mem (p := (z, a)) h (left_mem_Icc.2 hab) (.inl hz) (right_mem_Icc.2 hab)).1
    · have h' := (M.orbit_mem (p := (M.spaceMap z, b)) h (right_mem_Icc.2 hab)
        (.inl ((hout z).not.2 hz)) (left_mem_Icc.2 hab)).1
      rwa [← M.flow_eq_spaceMap, M.flow_time, add_sub_cancel, ← M.flow_add, sub_add_sub_cancel,
        sub_self, M.flow_zero] at h'
  have key : ∀ z, ((z, a) : SpaceTime) ∈ S.carrier → (z 0, z 1) ∉ openRoundDisc c r →
      (z ∈ C ↔ M.spaceMap z ∈ C) := by
    intro z hzS hzo
    have h := hspace w hw S hS M z hzS fun σ _ => by
      rw [M.shadowPoint_flow]
      exact fun h => hzo ((M.mem_openRoundDisc_iff _ ((z 0, z 1), a)).1 h)
    have hiff : ∀ t ∈ ({a, b} : Set ℝ), t ∈ Icc a b → ∀ z, (z 0, z 1) ∉ openRoundDisc c r →
        ((z, t) : SpaceTime) ∈ S.carrier → (z ∈ U ↔ z ∈ C) := fun t ht ht' z hz hS =>
      ⟨fun hzU => by_contra fun hzC => disjoint_left.1 hUW hzU
        (hRW ⟨⟨(hrest t ht' z hz).1 ((hends t ht z).1 hS), hz⟩, hzC⟩), fun hzC => hCU hzC⟩
    rwa [hiff a (by simp) (left_mem_Icc.2 hab) z hzo hzS,
      hiff b (by simp) (right_mem_Icc.2 hab) _ ((hout z).not.2 hzo) ((hslice z hzo).1 hzS)] at h
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact (key z ((hends a (by simp) z).2
      ((hrest a (left_mem_Icc.2 hab) z (hCL hz).2).2 (hCL hz).1)) (hCL hz).2).1 hz
  · obtain ⟨z, rfl⟩ := M.spaceMap.surjective y
    have hzo : (z 0, z 1) ∉ openRoundDisc c r := (hout z).not.1 (hCL hy).2
    exact ⟨z, (key z ((hslice z hzo).2 ((hends b (by simp) _).2
      ((hrest b (right_mem_Icc.2 hab) _ (hCL hy).2).2 (hCL hy).1))) hzo).2 hy, rfl⟩

end Canon.LinkCobordism
