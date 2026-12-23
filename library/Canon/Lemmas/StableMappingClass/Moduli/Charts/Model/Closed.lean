/-
Isomorphisms between converging model curves have limits, read at the test points.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.IsoLimit
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.Coordinates
import Canon.Lemmas.StableMappingClass.Moduli.Charts.ModelLimit
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Normalised.TestPoints
import Canon.Lemmas.StableMappingClass.Moduli.Charts.SliceData
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.OfLe
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.Pieces

/-!
# Limits of isomorphisms between model curves

Along a sequence of parameters tending to `w₀` there are maps of the model curve at `w₀` which are
nearly within for every radius and bound and are the identity at the test points.  So isomorphisms
between two converging sequences of model curves have a limit, which sends a test point into a
compact set of test points as soon as all of them do.

## Main results

* `CoverDiscs.IsModelCurve.exists_seq_maps`.
* `CoverDiscs.exists_nodalIso_carries`.
-/

open Set Metric Filter Topology Function

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C)

/-- A test point is off the inner halves of the collars and off the unit discs at the marks. -/
theorem testSet_off_collars {x : C.carrier} (hx : x ∈ F.testSet (3 / 2)) :
    (∀ s, x ∈ F.collar s → 5 / 4 ≤ ‖F.coord (.inl s) x‖) ∧ ∀ i, x ∉ F.markDisc i := by
  refine ⟨fun s hs => ?_, fun i hi => hx (.inr i)
    (image_mono (closedBall_subset_closedBall (by norm_num)) hi)⟩
  by_contra h
  exact hx (.inl s) ⟨_, mem_closedBall_zero_iff.2 (by linarith), (F.mem_collar hs).2.2.2⟩

/-- Seen in a model curve, a test point is not special. -/
theorem ofCore_notMem_special {w : Param F.crit C.nodes n} (hw : ‖w‖ < 1 / 8)
    (hN : ∃ f P r, F.Normalises f P r) {x : C.carrier}
    (hx : x ∈ F.testSet (3 / 2)) (hc : x ∈ F.core) :
    F.ofCore w hw ⟨x, hc⟩ ∉
      (F.curve w hN hw).branchSet ∪ range (F.curve w hN hw).mark := by
  rw [← Moduli.range_specialPoint]
  rintro ⟨p | i, h⟩
  · exact F.specialPoint_ne_ofCore w hw _ _ ((F.branch_eq w hw p).symm.trans h).symm
  · exact hx (.inr i) ⟨_, mem_closedBall_zero_iff.2 (by linarith [Param.norm_mark_lt hw i]),
      congrArg Subtype.val ((F.model w hw).inl_injective h)⟩

variable {F}

/-- **Maps along a sequence.**  Model curves at parameters tending to `w₀` are nearly within that
of `w₀` for every radius and bound, by one sequence of maps that are the identity at the test
points. -/
theorem IsModelCurve.exists_seq_maps {w₀ : Param F.crit C.nodes n} {hw₀ : ‖w₀‖ < 1 / 8}
    {D₀ : StableNodalCurve g n} {e₀ : F.Carrier w₀ hw₀ ≃ₜ D₀.carrier}
    {ι₀ : Fin D₀.nodes ≃ F.keptNode w₀} (hD₀ : F.IsModelCurve w₀ hw₀ D₀ e₀ ι₀)
    {w : ℕ → Param F.crit C.nodes n} {hw : ∀ k, ‖w k‖ < 1 / 8} {D : ℕ → StableNodalCurve g n}
    {e : ∀ k, F.Carrier (w k) (hw k) ≃ₜ (D k).carrier} {ι : ∀ k, Fin (D k).nodes ≃ F.keptNode (w k)}
    (hD : ∀ k, F.IsModelCurve (w k) (hw k) (D k) (e k) (ι k)) (hlim : Tendsto w atTop (𝓝 w₀)) :
    ∃ h : ∀ k, D₀.carrier → (D k).carrier,
      (∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > (0 : ℝ),
        ∀ᶠ k in atTop, IsNearlyWithinBy hD₀.modelCoord r ε (D k) (h k)) ∧
      ∀ᶠ k in atTop, ∀ x (hx : x ∈ F.core), x ∈ F.testSet (3 / 2) →
        h k (e₀ (F.ofCore w₀ hw₀ ⟨x, hx⟩)) = e k (F.ofCore (w k) (hw k) ⟨x, hx⟩) := by
  classical
  let P : ℕ → ℕ → Prop := fun j k => ∃ h,
    IsNearlyWithinBy hD₀.modelCoord (1 / (2 * ((j : ℝ) + 1))) (1 / ((j : ℝ) + 1)) (D k) h ∧
      ∀ x (hx : x ∈ F.core), x ∈ F.testSet (3 / 2) →
        h (e₀ (F.ofCore w₀ hw₀ ⟨x, hx⟩)) = e k (F.ofCore (w k) (hw k) ⟨x, hx⟩)
  have hP : ∀ j, ∀ᶠ k in atTop, P j k := fun j => by
    have h₁ : (1 : ℝ) / (2 * ((j : ℝ) + 1)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (by linarith [j.cast_nonneg (α := ℝ)])
    filter_upwards [hlim.eventually (hD₀.eventually_isNearlyWithinBy
      (r := 1 / (2 * ((j : ℝ) + 1))) (by positivity) h₁ (ε := 1 / ((j : ℝ) + 1)) (by positivity))]
      with k hk
    obtain ⟨h, hh, hfix⟩ := hk (hw k) _ _ _ (hD k)
    exact ⟨h, hh, fun x hx hx' =>
      hfix x hx (F.testSet_off_collars hx').1 (F.testSet_off_collars hx').2⟩
  obtain ⟨J, hJtop, hJ⟩ := exists_nat_tendsto_atTop (η := fun k : ℕ => 1 / ((k : ℝ) + 1))
    (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k => show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity⟩)
    (P := fun k j => P j k) hP
  have hex : ∀ k, ∃ h : D₀.carrier → (D k).carrier, P (J k) k →
      IsNearlyWithinBy hD₀.modelCoord (1 / (2 * ((J k : ℝ) + 1))) (1 / ((J k : ℝ) + 1)) (D k) h ∧
        ∀ x (hx : x ∈ F.core), x ∈ F.testSet (3 / 2) →
          h (e₀ (F.ofCore w₀ hw₀ ⟨x, hx⟩)) = e k (F.ofCore (w k) (hw k) ⟨x, hx⟩) := fun k => by
    by_cases hk : P (J k) k
    · obtain ⟨h, hh⟩ := hk
      exact ⟨h, fun _ => hh⟩
    · exact ⟨fun _ => (D k).connected.toNonempty.some.out, fun h => absurd h hk⟩
  choose h hh using hex
  refine ⟨h, fun r hr ε hε => ?_, hJ.mono fun k hk => (hh k hk).2⟩
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨i, hir, hiε⟩ := ((ht.eventually (gt_mem_nhds hr.1)).and
    (ht.eventually (gt_mem_nhds hε))).exists
  filter_upwards [hJ, hJtop.eventually_ge_atTop i] with k hk hik
  have hle : 1 / ((J k : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hik)
  have := D₀.compactSpace
  refine (IsNearlyWithinBy.of_le hD₀.isCoordinateSystem_modelCoord (by positivity) ?_ hr.2
    (hh k hk).1).mono (by linarith)
  calc 1 / (2 * ((J k : ℝ) + 1)) ≤ 1 / ((J k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith [(J k).cast_nonneg (α := ℝ)])
    _ ≤ r := by linarith

variable (F)

/-- **Limits of isomorphisms between model curves.**  Over an open set `U` on which the maps are
the inclusion of the test points, isomorphisms between curves of the family converging in `U` have
a limit, which sends a test point into a compact set of test points if all of them do. -/
theorem exists_nodalIso_carries (hN : ∃ f P r, F.Normalises f P r)
    {U : Set (Fin F.paramDim → ℂ)} (hUo : IsOpen U) (hU : ∀ a ∈ U, ‖F.paramEquiv a‖ < 1 / 8)
    (h₀ : ∀ (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8), C.carrier → F.Carrier w hw)
    (hh₀ : ∀ a ∈ U, ∀ x (hx : x ∈ F.testSet (3 / 2)),
      h₀ (F.familyParam a) (F.norm_familyParam_lt a) x = F.ofCore (F.familyParam a)
        (F.norm_familyParam_lt a) ⟨x, F.testSet_subset_core (by norm_num) hx⟩)
    (a b : Fin F.paramDim → ℂ) (p p' : ℕ → Fin F.paramDim → ℂ)
    (e : ∀ k, RiemannSurface.Biholomorph (F.curveFamily hN (p k)).carrier
      (F.curveFamily hN (p' k)).carrier)
    (ha : a ∈ U) (hb : b ∈ U) (hp : Tendsto p atTop (𝓝 a)) (hp' : Tendsto p' atTop (𝓝 b))
    (he : ∀ k, IsNodalIso (F.curveFamily hN (p k)) (F.curveFamily hN (p' k)) (e k)) :
    ∃ ε, IsNodalIso (F.curveFamily hN a) (F.curveFamily hN b) ε ∧
      ∀ x ∈ F.testSet (3 / 2), ∀ K, IsCompact K → K ⊆ F.testSet (3 / 2) →
        (∀ k, Carries (D := F.curveFamily hN)
          (fun v => h₀ (F.familyParam v) (F.norm_familyParam_lt v)) (e k) x K) →
        Carries (D := F.curveFamily hN)
          (fun v => h₀ (F.familyParam v) (F.norm_familyParam_lt v)) ε x K := by
  have hcore : F.testSet (3 / 2) ⊆ F.core := F.testSet_subset_core (by norm_num)
  have hw : ∀ {c} {q : ℕ → Fin F.paramDim → ℂ}, c ∈ U → Tendsto q atTop (𝓝 c) →
      Tendsto (fun k => F.familyParam (q k)) atTop (𝓝 (F.familyParam c)) := fun {c q} hc hq => by
    rw [F.familyParam_eq (hU c hc)]
    refine ((F.paramEquiv.continuous.tendsto c).comp hq).congr' ?_
    filter_upwards [hq.eventually (hUo.mem_nhds hc)] with k hk
    exact (F.familyParam_eq (hU _ hk)).symm
  have hmodel : ∀ v, F.IsModelCurve (F.familyParam v) (F.norm_familyParam_lt v)
      (F.curveFamily hN v) (Homeomorph.refl _) (F.keptEquiv (F.familyParam v)) := fun v =>
    isModelCurve_curve hN (F.norm_familyParam_lt v)
  let A := F.curveFamily hN a
  let B := F.curveFamily hN b
  obtain ⟨hA, hAw, hAfix⟩ := (hmodel a).exists_seq_maps (fun k => hmodel (p k)) (hw ha hp)
  obtain ⟨hB, hBw, hBfix⟩ := (hmodel b).exists_seq_maps (fun k => hmodel (p' k)) (hw hb hp')
  obtain ⟨φ, hφ, γ, hγ, hl⟩ := exists_subseq_tendsto_nodalIso (C := A) (C' := B)
    (hmodel a).isCoordinateSystem_modelCoord (hmodel b).isCoordinateSystem_modelCoord hAw hBw e he
  refine ⟨γ, hγ, fun x hx K hK hKE hc => ?_⟩
  set X : A.carrier := F.ofCore _ _ ⟨x, hcore hx⟩
  set S : Set B.carrier :=
    F.corePatch (F.familyParam b) (F.norm_familyParam_lt b) '' K
  have hXs : X ∉ A.branchSet ∪ range A.mark := F.ofCore_notMem_special _ hN hx _
  have hSs : Disjoint S (B.branchSet ∪ range B.mark) := by
    rw [disjoint_left]
    rintro _ ⟨y, hy, rfl⟩
    rw [F.corePatch_apply _ _ (hcore (hKE hy))]
    exact F.ofCore_notMem_special _ hN (hKE hy) _
  have hSc : IsCompact S := hK.image_of_continuousOn
    ((F.corePatch _ _).continuousOn.mono fun y hy => by
      rw [F.source_corePatch]; exact hcore (hKE hy))
  have hγs : γ.toEquiv X ∉ B.branchSet ∪ range B.mark := by
    rw [← IsNodalIso.image_special hγ, γ.toEquiv.injective.mem_set_image]
    exact hXs
  by_contra hne
  have hγS : γ.toEquiv X ∉ S := by
    rintro ⟨y, hy, hye⟩
    refine hne ⟨y, hy, ?_⟩
    simp only [hh₀ a ha x hx, hh₀ b hb y (hKE hy)]
    rw [F.corePatch_apply _ _ (hcore (hKE hy))] at hye
    exact hye
  have := B.compactSpace
  have hopen : IsOpen (S ∪ range (Moduli.specialPoint B))ᶜ :=
    (hSc.isClosed.union (finite_range _).isClosed).isOpen_compl
  obtain ⟨L, hL, hLs, hLc⟩ := local_compact_nhds (hopen.mem_nhds (x := γ.toEquiv X) <| by
    rw [Moduli.range_specialPoint]
    rintro (h | h)
    exacts [hγS h, hγs h])
  obtain ⟨N, hN', hev⟩ := hl X hXs L hL
  obtain ⟨r, hr, hr'⟩ : ∃ r ∈ Ioc (0 : ℝ) 1, L ∪ S ⊆ Moduli.core (hmodel b).modelCoord r := by
    have hd : Disjoint (L ∪ S) (range (Moduli.specialPoint B)) :=
      disjoint_union_left.2 ⟨disjoint_left.2 fun y hy h => hLs hy (Or.inr h),
        by rw [Moduli.range_specialPoint]; exact hSs⟩
    obtain ⟨r, h₁, h₂⟩ := ((((hmodel b).isCoordinateSystem_modelCoord.eventually_subset_core
      (hLc.union hSc) hd).filter_mono nhdsWithin_le_nhds).and
        (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).exists
    exact ⟨r, h₂, h₁⟩
  obtain ⟨m, hm, hAm, hBm, hnear, hpm, hpm'⟩ := (hev.and ((hφ.tendsto_atTop.eventually
    (hAfix.and (hBfix.and ((hBw r hr 1 one_pos).and
      ((hp.eventually (hUo.mem_nhds ha)).and (hp'.eventually (hUo.mem_nhds hb))))))))).exists
  obtain ⟨W, -, -, -, hKW, -, hinj, -⟩ := hnear
  obtain ⟨v, hv, hve⟩ := hm (mem_of_mem_nhds hN')
  obtain ⟨y, hy, hye⟩ := hc (φ m)
  simp only [hh₀ _ hpm x hx, hh₀ _ hpm' y (hKE hy)] at hye
  have hyS : F.ofCore (F.familyParam b) (F.norm_familyParam_lt b) ⟨y, hcore (hKE hy)⟩ ∈ S :=
    ⟨y, hy, F.corePatch_apply _ _ _⟩
  have key : hB (φ m) v = hB (φ m) (F.ofCore _ _ ⟨y, hcore (hKE hy)⟩) := by
    refine hve.trans ?_
    refine Eq.trans ?_ (hye.symm.trans (hBm y (hcore (hKE hy)) (hKE hy)).symm)
    exact congrArg (e (φ m)).toEquiv (hAm x (hcore hx) hx)
  have hvy := hinj (hKW (hr' (Or.inl hv))) (hKW (hr' (Or.inr hyS))) key
  exact hLs hv (Or.inl (hvy ▸ hyS))

end StableMappingClass.Moduli.CoverDiscs
