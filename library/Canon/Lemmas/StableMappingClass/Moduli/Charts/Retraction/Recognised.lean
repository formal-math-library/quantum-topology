/-
The curves of a family of covers are recognised as model covers.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.ContourMap.Collar
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.Closed
import Canon.Lemmas.StableMappingClass.Moduli.Charts.ModelLimit
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Normalised.Limit
import Canon.Lemmas.StableMappingClass.Moduli.Charts.RecognitionBase
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Retraction.Continuation
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Recognition.Main

/-!
# The curves of a family of covers are model covers

Along a family of covers by model curves the functions converge to `f` through the limit maps,
uniformly on compact sets off the special points and the poles: they do so at test points, by
continuity of the core values, hence everywhere by the perturbation theorem.  So recognition of
curves following a cover applies, and each member near the origin is isomorphic to the cover of a
model curve with parameters near `0`, by an isomorphism near the identity on the core.

## Main results

* `IsNearlyWithinBy.congr_coordinates`: only the inverse coordinates on the discs matter.
* `CoverDiscs.IsCoverFamily.tendstoUniformlyOn_limitMap`.
* `CoverDiscs.IsCoverFamily.eventually_exists_recognised`.
-/

open Set Metric Filter Topology Function Module
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- Coordinates with the same inverses on the discs give the same notion of being nearly
within. -/
theorem IsNearlyWithinBy.congr_coordinates {X ι : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {g n : ℕ} {z z' : (ι × Bool) ⊕ Fin n → OpenPartialHomeomorph X ℂ} {r ε : ℝ}
    {D : StableNodalCurve g n} {h : X → D.carrier} (hD : IsNearlyWithinBy z r ε D h)
    (hzz : ∀ s, EqOn (z s).symm (z' s).symm (closedBall 0 r)) :
    IsNearlyWithinBy z' r ε D h := by
  have hcore : core z r = core z' r := by
    ext x
    simp only [core, mem_ofPred_eq, ((hzz _).mono ball_subset_closedBall).image_eq]
  have hrim : ∀ s, rim (z s) r = rim (z' s) r := fun s =>
    ((hzz s).mono sphere_subset_closedBall).image_eq
  simpa only [IsNearlyWithinBy, hcore, hrim] using hD

namespace CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C)

/-- At zero the coordinates of the model curve at the special points are those of the discs. -/
theorem eqOn_modelCoord_base (s : (Fin C.nodes × Bool) ⊕ Fin n) :
    EqOn (F.isModelCurve_base.modelCoord s).symm (F.siteCoord s).symm (closedBall 0 1) := by
  intro u hu
  rw [mem_closedBall_zero_iff] at hu
  rcases s with p | i
  · refine F.baseMap_piecePatch ?_
    rw [pieceDom_zero]
    exact mem_ball_zero_iff.2 (hu.trans_lt (by norm_num))
  · rw [IsModelCurve.modelCoord_inr_symm]
    obtain ⟨-, h₂, -⟩ := IsModelCurve.markCoord_mem (F := F) F.norm_zero_lt i hu
    rw [show (0 : Param F.crit C.nodes n).2.2 i + u = u from zero_add u] at h₂ ⊢
    exact F.baseMap_corePatch h₂

/-- The special points of `C` are the centres of the discs at branches and marks. -/
theorem siteCentre_node :
    (fun k => (F.siteCentre (.inl (k, false)), F.siteCentre (.inl (k, true)))) = C.node :=
  funext fun k => Prod.ext (F.coord_branch k false) (F.coord_branch k true)

/-- **Diagonal choice for the limit maps.**  Along parameters tending to zero, none of them zero,
the model curves are nearly within `C` in the coordinates of the discs, outside discs shrinking to
the special points and up to bounds tending to zero. -/
theorem exists_radii_isNearlyWithinBy (hN : ∃ f P r, F.Normalises f P r)
    {H : ∀ (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8), C.carrier → F.Carrier w hw}
    (hH : ∀ r, 0 < r → r ≤ 1 / 2 → ∀ ε > (0 : ℝ), ∀ᶠ w in 𝓝 0, ∀ (hw : ‖w‖ < 1 / 8)
      (D : StableNodalCurve g n) (e : F.Carrier w hw ≃ₜ D.carrier)
      (ι : Fin D.nodes ≃ F.keptNode w), F.IsModelCurve w hw D e ι →
        IsNearlyWithinBy F.isModelCurve_base.modelCoord r ε D fun x => e (H w hw x))
    {α : Type*} {l : Filter α} {η : α → ℝ} (hη : Tendsto η l (𝓝[>] 0))
    {wf : α → Param F.crit C.nodes n} (hwf : Tendsto wf l (𝓝 0)) (hw : ∀ a, ‖wf a‖ < 1 / 8) :
    ∃ ρ ε : α → ℝ, Tendsto ρ l (𝓝[>] 0) ∧ Tendsto ε l (𝓝 0) ∧
      ∀ᶠ a in l, IsNearlyWithinBy F.siteCoord (ρ a) (ε a) (F.curve (wf a) hN (hw a))
        (H (wf a) (hw a)) := by
  have hP : ∀ M : ℕ, ∀ᶠ a in l, IsNearlyWithinBy F.siteCoord (1 / ((M : ℝ) + 3))
      (1 / ((M : ℝ) + 1)) (F.curve (wf a) hN (hw a)) (H (wf a) (hw a)) := fun M => by
    have hle : 1 / ((M : ℝ) + 3) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      linarith
    filter_upwards [hwf.eventually (hH _ (by positivity) hle (1 / ((M : ℝ) + 1))
      (by positivity))] with a ha
    exact (ha (hw a) _ _ _ (isModelCurve_curve hN (hw a))).congr_coordinates fun s =>
      (F.eqOn_modelCoord_base s).mono (closedBall_subset_closedBall (hle.trans (by norm_num)))
  obtain ⟨m, hm, hPm⟩ := exists_nat_tendsto_atTop hη hP
  refine ⟨_, _, tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun a =>
      mem_Ioi.2 (by positivity)⟩,
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hm, hPm⟩
  simp only [one_div]
  exact tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hm))

variable {F} {f : C.carrier → ℂ} {P : Finset C.carrier} {r : ℂ}

variable (hF : F.Normalises f P r) (hf0 : ∀ p ∈ P, f p = 0)
  (hmany : ∀ x, 2 * finrank ℂ (RiemannSurface.holomorphicOneForms C.carrier) + 1 + 2 * C.nodes ≤
    ((P : Set C.carrier) ∩ connectedComponent x).ncard)

omit hmany in
/-- With a pole on every component there is one. -/
theorem nonempty_poles (F : CoverDiscs C)
    (hP : ∀ x, ((P : Set C.carrier) ∩ connectedComponent x).ncard ≠ 0) : Nonempty P := by
  obtain ⟨p, hp, -⟩ := nonempty_of_ncard_ne_zero (hP (F.center (.inl (.inl ⟨0, F.crit_pos⟩))))
  exact ⟨⟨p, hp⟩⟩

include hF hmany in
/-- The functions with simple poles on a model curve are as many as on `C`, at least. -/
theorem Normalises.finrank_polarFunctions_le_node {w : Param F.crit C.nodes n} (hw : ‖w‖ < 1 / 8)
    {q : P → F.Carrier w hw} (hq : Injective q) :
    finrank ℂ (polarFunctions C.node fun p : P => (p : C.carrier)) ≤
      finrank ℂ (polarFunctions (F.node w hw) q) := by
  have h1 := hF.le_finrank_polarFunctions_node hw hq
  have h2 := hF.finrank_polarFunctions_add_genus hmany
  omega

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {G : ∀ (q : Param F.crit C.nodes n × V) (hq : ‖q.1‖ < 1 / 8), F.Carrier q.1 hq → ℂ}
  {O : Set (Param F.crit C.nodes n × V)} {pole : P → V → C.carrier}

/-- The poles of a member, on its model curve. -/
def IsCoverFamily.poles (hG : F.IsCoverFamily f P r pole G O) (a : O) (p : P) :
    F.Carrier a.1.1 (hG.norm_lt a a.2) :=
  F.ofCore a.1.1 (hG.norm_lt a a.2) ⟨pole p a.1.2, hG.pole_mem_core a.2 p⟩

omit hmany in
/-- The poles of the members are a family tending to the poles of `f`. -/
theorem IsCoverFamily.isPoleFamily_poles (hG : F.IsCoverFamily f P r pole G O)
    (hF : F.Normalises f P r)
    {H : ∀ (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8), C.carrier → F.Carrier w hw}
    (hH : ∀ᶠ w in 𝓝 0, ∀ hw : ‖w‖ < 1 / 8, (∀ (x : C.carrier) (hx : x ∈ F.core),
      (∀ s, x ∈ F.collar s → 5 / 4 ≤ ‖F.coord (.inl s) x‖) → (∀ i, x ∉ F.markDisc i) →
        H w hw x = F.ofCore w hw ⟨x, hx⟩) ∧ ∀ i, H w hw (C.mark i) = F.markPoint w hw i)
    {l : Filter O} (hl : Tendsto Subtype.val l (𝓝 (0 : Param F.crit C.nodes n × V))) :
    IsPoleFamily l (fun a : O => H a.1.1 (hG.norm_lt a a.2)) (fun p : P => (p : C.carrier))
      hG.poles := by
  refine F.isPoleFamily_ofCore (ι := P) hH (wf := fun a : O => ⟨a.1.1, hG.norm_lt a a.2⟩) ?_
    (fun p s hs => hF.pole_notMem p p.2 s
      (image_mono (closedBall_subset_closedBall (by norm_num)) hs))
    fun p => ?_
  · exact tendsto_subtype_rng.2 (((continuous_fst.tendsto' _ _ rfl).comp hl))
  · exact Tendsto.comp (g := pole p)
      (by simpa only [hG.pole_zero p] using (hG.pole_continuousAt p).tendsto)
      ((continuous_snd.tendsto' 0 0 rfl).comp hl)

include hF hf0 hmany in
/-- **Convergence.**  The members of a family of covers converge to `f` through the limit maps,
uniformly on compact sets off the special points and the poles. -/
theorem IsCoverFamily.tendstoUniformlyOn_limitMap (hG : F.IsCoverFamily f P r pole G O)
    {H : ∀ (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8), C.carrier → F.Carrier w hw}
    (hH : ∀ᶠ w in 𝓝 0, ∀ hw : ‖w‖ < 1 / 8, (∀ (x : C.carrier) (hx : x ∈ F.core),
      (∀ s, x ∈ F.collar s → 5 / 4 ≤ ‖F.coord (.inl s) x‖) → (∀ i, x ∉ F.markDisc i) →
        H w hw x = F.ofCore w hw ⟨x, hx⟩) ∧ ∀ i, H w hw (C.mark i) = F.markPoint w hw i)
    {l : Filter O} (hl : Tendsto Subtype.val l (𝓝 (0 : Param F.crit C.nodes n × V)))
    (hlim : IsCurveLimit l C.node (fun a : O => F.node a.1.1 (hG.norm_lt a a.2))
      (fun a : O => H a.1.1 (hG.norm_lt a a.2)) (range F.siteCentre))
    {K : Set C.carrier} (hK : IsCompact K) (hKd : Disjoint K (range F.siteCentre ∪ P)) :
    TendstoUniformlyOn (fun (a : O) x => G a (hG.norm_lt a a.2) (H a.1.1 (hG.norm_lt a a.2) x))
      f l K := by
  have := C.compactSpace
  have := F.nonempty_poles (P := P) fun x => by have := hmany x; omega
  let _ := fun a : O => F.riemannSurface_carrier a.1.1 (hG.norm_lt a a.2)
  have := fun a : O => F.compactSpace_carrier a.1.1 (hG.norm_lt a a.2)
  obtain ⟨Q⟩ := hlim.nonempty_poleCoordinates (p := fun p : P => (p : C.carrier))
    Subtype.val_injective fun p =>
      F.siteCentre_eq_specialPoint.symm ▸ hF.notMem_range_specialPoint p.2
  obtain ⟨y, -, hy, hev⟩ :=
    F.exists_testPoints_testSet (node := C.node) (p := fun p : P => (p : C.carrier))
  have hyB : ∀ i, y i ∉ range F.siteCentre ∪ range fun p : P => (p : C.carrier) := fun i => by
    rintro (⟨s, hs⟩ | hp)
    · exact (hy i).1 (Sum.map Sum.inr id s) ⟨0, mem_closedBall_self (by norm_num), hs⟩
    · exact (hy i).2 hp
  have hpf := hG.isPoleFamily_poles hF hH hl
  have hdim : ∀ᶠ a : O in l, finrank ℂ (polarFunctions C.node fun p : P => (p : C.carrier)) ≤
      finrank ℂ (polarFunctions (F.node a.1.1 (hG.norm_lt a a.2)) (hG.poles a)) :=
    Eventually.of_forall fun a => hF.finrank_polarFunctions_le_node hmany _ fun p p' he =>
      hG.pole_injective a a.2
        (congrArg Subtype.val ((F.model a.1.1 (hG.norm_lt a a.2)).inl_injective he))
  have hmem : ∀ᶠ a : O in l, G a (hG.norm_lt a a.2) ∈
      polarFunctions (F.node a.1.1 (hG.norm_lt a a.2)) (hG.poles a) :=
    Eventually.of_forall fun a => hG.mem_polar a a.2 _ (hG.pole_mem_core a.2)
  have hval : ∀ i, Tendsto (fun a : O => G a (hG.norm_lt a a.2)
      (H a.1.1 (hG.norm_lt a a.2) (y i))) l (𝓝 (f (y i))) := fun i => by
    have hyc : y i ∈ F.core := F.testSet_subset_core (by norm_num) (hy i).1
    have hyP : y i ∉ P := fun hp => (hy i).2 ⟨⟨_, hp⟩, rfl⟩
    have ht : Tendsto (fun a : O => F.coreValue G a (y i)) l (𝓝 (f (y i))) := by
      have hc : Tendsto (fun a : O => ((a : Param F.crit C.nodes n × V), y i)) l
          (𝓝 (0, y i)) := hl.prodMk_nhds tendsto_const_nhds
      have h0 : uncurry (F.coreValue G) (0, y i) = f (y i) := hG.coreValue_zero hyc
      have := (hG.continuousAt_coreValue hyc hyP).tendsto.comp hc
      rw [h0] at this
      exact this.congr fun a => rfl
    refine ht.congr' ?_
    filter_upwards [((continuous_fst.tendsto' 0 0 rfl).comp hl).eventually hH] with a ha
    have he : H a.1.1 (hG.norm_lt a a.2) (y i) = F.ofCore a.1.1 _ ⟨y i, hyc⟩ :=
      (ha (hG.norm_lt a a.2)).1 (y i) hyc (F.testSet_off_collars (hy i).1).1
        (F.testSet_off_collars (hy i).1).2
    rw [F.coreValue_apply G (hG.norm_lt a a.2) ⟨y i, hyc⟩, he]
  obtain ⟨hconv, -⟩ := Q.tendsto_of_values hlim hpf hyB hev hdim hmem
    (hF.mem_polarFunctions hf0) hval
  exact hconv K hK (by rwa [Subtype.range_val_subtype])

variable {H : ∀ (w : Param F.crit C.nodes n) (hw : ‖w‖ < 1 / 8), C.carrier → F.Carrier w hw}

include hF hf0 hmany in
/-- **Members near the origin are model covers.**  Near the origin every member is the cover of a
model curve with parameters near `0`, through an isomorphism which, read by the limit maps, is
near the identity on the core away from small discs at the marks. -/
theorem IsCoverFamily.eventually_exists_recognised (hG : F.IsCoverFamily f P r pole G O)
    (hH₁ : ∀ r, 0 < r → r ≤ 1 / 2 → ∀ ε > (0 : ℝ), ∀ᶠ w in 𝓝 0, ∀ (hw : ‖w‖ < 1 / 8)
      (D : StableNodalCurve g n) (e : F.Carrier w hw ≃ₜ D.carrier)
      (ι : Fin D.nodes ≃ F.keptNode w), F.IsModelCurve w hw D e ι →
        IsNearlyWithinBy F.isModelCurve_base.modelCoord r ε D fun x => e (H w hw x))
    (hH₂ : ∀ᶠ w in 𝓝 0, ∀ hw : ‖w‖ < 1 / 8, (∀ (x : C.carrier) (hx : x ∈ F.core),
      (∀ s, x ∈ F.collar s → 5 / 4 ≤ ‖F.coord (.inl s) x‖) → (∀ i, x ∉ F.markDisc i) →
        H w hw x = F.ofCore w hw ⟨x, hx⟩) ∧ ∀ i, H w hw (C.mark i) = F.markPoint w hw i)
    (hH₀ : H 0 F.norm_zero_lt = F.baseHomeomorph.symm)
    {W : Set (C.carrier × C.carrier)} (hW : IsOpen W) (hdiag : ∀ x, (x, x) ∈ W)
    {U : Set (Param F.crit C.nodes n)} (hU : U ∈ 𝓝 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ q : Param F.crit C.nodes n × V in 𝓝 0, ∀ hq : ‖q.1‖ < 1 / 8,
      ∃ w ∈ U, ∃ (hw : ‖w‖ < 1 / 8) (e : RiemannSurface.Biholomorph
          (F.curve w ⟨f, P, r, hF⟩ hw).carrier (F.curve q.1 ⟨f, P, r, hF⟩ hq).carrier),
        IsNodalIso _ _ e ∧ (∀ p, G q hq (e.toEquiv p) = F.coverFun f r w hw p) ∧
        ∀ x : F.core, (∀ i, (x : C.carrier) ∉ F.openDisc (.inr i) η) →
          ∃ y, ((x : C.carrier), y) ∈ W ∧ H q.1 hq y = e.toEquiv (F.ofCore w hw x) := by
  let wf : O → Param F.crit C.nodes n := fun a => a.1.1
  let hw : ∀ a : O, ‖wf a‖ < 1 / 8 := fun a => hG.norm_lt a a.2
  set l : Filter O := comap Subtype.val (𝓝[≠] (0 : Param F.crit C.nodes n × V))
  have hl : Tendsto Subtype.val l (𝓝 (0 : Param F.crit C.nodes n × V)) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have hwf : Tendsto wf l (𝓝 0) := (continuous_fst.tendsto' 0 0 rfl).comp hl
  have hnorm : Tendsto (fun a : O => ‖a.1‖) l (𝓝[>] 0) :=
    tendsto_norm_nhdsNE_zero.comp tendsto_comap
  obtain ⟨ρ, ε, hρ, hε, hnear⟩ :=
    F.exists_radii_isNearlyWithinBy ⟨f, P, r, hF⟩ hH₁ hnorm hwf hw
  have := C.compactSpace
  have hlim : IsCurveLimit l C.node (fun a : O => F.node (wf a) (hw a))
      (fun a : O => H (wf a) (hw a)) (range F.siteCentre) := by
    rw [← F.siteCentre_node]
    exact isCurveLimit_of_isNearlyWithinBy F.isCoordinateSystem_siteCoord hρ hε hnear
  have hev := hF.eventually_exists_nodalIso hf0
    (D := fun a => F.curve (wf a) ⟨f, P, r, hF⟩ (hw a)) (h := fun a => H (wf a) (hw a)) hρ hnear
    hlim (q := hG.poles) (hG.isPoleFamily_poles hF hH₂ hl) (G := fun a => G a (hw a))
    (fun a => hG.mem_polar a a.2 (hw a) (hG.pole_mem_core a.2))
    (fun K hK hKd => hG.tendstoUniformlyOn_limitMap hF hf0 hmany hH₂ hl hlim hK hKd)
    hW hdiag hU hη
  filter_upwards [eventually_nhdsWithin_iff.1 (eventually_comap.1 hev),
    hG.isOpen.mem_nhds hG.zero_mem] with q hq hqO hq'
  by_cases h0 : q = 0
  · subst h0
    refine ⟨0, mem_of_mem_nhds hU, F.norm_zero_lt, biholRefl _, isNodalIso_refl _, fun p => ?_,
      fun x _ => ⟨x, hdiag x, ?_⟩⟩
    · exact congrFun (hG.apply_zero 0 hG.zero_mem hq') p
    · refine (congrFun hH₀ _).trans (F.baseHomeomorph.symm_apply_eq.2 ?_)
      exact (F.baseHomeomorph_ofCore x).symm
  · exact hq h0 ⟨q, hqO⟩ rfl

end CoverDiscs

end StableMappingClass.Moduli
