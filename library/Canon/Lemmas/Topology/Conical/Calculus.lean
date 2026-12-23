/-
The calculus of derivatives along cone-loci.
-/
import Canon.Topology.Stratified.Conical.Space
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Derivatives along cone-loci

Being `C^k` along the cone-locus depends only on the values on the domain, passes to smaller
domains and is local; compositions and the identity are `C^k`, and so is a product with the
identity of a Euclidean factor.

## Main results

* `Topology.ConicallyContDiffAlong.mono`, `.congr`, `.comp`, `.id`, `.of_local`, `.lift`.
* `Topology.ConicallyContDiffAlong.of_contDiffOn`: over empty links, smooth maps of Euclidean
  spaces are `C^k` along.
-/

open Set Filter
open scoped NNReal

noncomputable section

namespace Topology

variable {Y Z Q : Type} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace Q]

/-- The times and tangents at which the quotient of a map defined on `U` is taken. -/
abbrev quotientDomain {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set (E × OpenCone Y)) : Set (ℝ≥0 × ((E × E) × OpenCone Y)) :=
  {q | 0 < q.1 ∧ (q.2.1.1, OpenCone.apex) ∈ U ∧ coneRay q ∈ U}

theorem quotientDomain_mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V : Set (E × OpenCone Y)} (h : V ⊆ U) : quotientDomain V ⊆ quotientDomain U :=
  fun _ hq => ⟨hq.1, h hq.2.1, h hq.2.2⟩

theorem tendsto_coneRay {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompactSpace Y]
    (x : (E × E) × OpenCone Y) :
    Tendsto coneRay (𝓝 ((0 : ℝ≥0), x)) (𝓝 (x.1.1, (OpenCone.apex : OpenCone Y))) := by
  refine Tendsto.prodMk_nhds ?_ (OpenCone.tendsto_nhds_apex ?_)
  · have hc : Continuous fun q : ℝ≥0 × ((E × E) × OpenCone Y) =>
        q.2.1.1 + (q.1 : ℝ) • q.2.1.2 := by fun_prop
    exact hc.tendsto' _ _ (by simp)
  · have hc : Continuous fun q : ℝ≥0 × ((E × E) × OpenCone Y) =>
        q.1 * OpenCone.radius q.2.2 :=
      continuous_fst.mul (OpenCone.continuous_radius.comp continuous_snd.snd)
    exact (hc.tendsto' _ _ (by simp)).congr fun q => (OpenCone.radius_scale _ _).symm

/-- Near a tangent based at the cone-locus in an open domain, the quotient is taken at times
arbitrarily close to `0`. -/
theorem neBot_quotientDomain {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompactSpace Y]
    {U : Set (E × OpenCone Y)} (hU : IsOpen U) {x : (E × E) × OpenCone Y}
    (hx : (x.1.1, OpenCone.apex) ∈ U) : (𝓝[quotientDomain U] ((0 : ℝ≥0), x)).NeBot := by
  have h : Tendsto (fun t : ℝ≥0 => (t, x)) (𝓝[>] 0) (𝓝 ((0 : ℝ≥0), x)) :=
    ((continuous_id.prodMk continuous_const).tendsto' _ _ rfl).mono_left inf_le_left
  refine Filter.NeBot.mono (Filter.map_neBot (f := 𝓝[>] (0 : ℝ≥0)) (m := fun t => (t, x))) ?_
  refine tendsto_nhdsWithin_iff.2 ⟨h, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    ((tendsto_coneRay x).comp h).eventually_mem (hU.mem_nhds hx)] with t ht ht'
  exact ⟨ht, hx, ht'⟩

namespace ConicallyContDiffAlong

theorem continuousOn {k : ℕ} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set (E × OpenCone Y)}
    {g : E × OpenCone Y → F × OpenCone Z} (h : ConicallyContDiffAlong k E F U g) :
    ContinuousOn g U := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

theorem mono {k : ℕ} : ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U V : Set (E × OpenCone Y)}
    {g : E × OpenCone Y → F × OpenCone Z}, ConicallyContDiffAlong k E F U g → V ⊆ U →
      ConicallyContDiffAlong k E F V g := by
  induction k with
  | zero => exact fun h hVU => ContinuousOn.mono h hVU
  | succ k ih =>
    intro E F _ _ _ _ U V g h hVU
    obtain ⟨hc, hl, Dg, hD, hlim⟩ := h
    exact ⟨hc.mono hVU, fun p hp => hl p (hVU hp), Dg, ih hD fun x hx => hVU hx, fun x hx =>
      ⟨(hlim x (hVU hx)).1,
        (hlim x (hVU hx)).2.mono_left (nhdsWithin_mono _ (quotientDomain_mono hVU))⟩⟩

theorem congr {k : ℕ} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set (E × OpenCone Y)}
    {g g' : E × OpenCone Y → F × OpenCone Z} (h : ConicallyContDiffAlong k E F U g)
    (he : EqOn g' g U) : ConicallyContDiffAlong k E F U g' := by
  cases k with
  | zero => exact ContinuousOn.congr h he
  | succ k =>
    obtain ⟨hc, hl, Dg, hD, hlim⟩ := h
    refine ⟨hc.congr he, fun p hp => by rw [he hp]; exact hl p hp, Dg, hD, fun x hx => ?_⟩
    refine ⟨by rw [he hx]; exact (hlim x hx).1, (hlim x hx).2.congr' ?_⟩
    exact eventually_nhdsWithin_of_forall fun q hq => by
      simp only [coneQuotient, he hq.2.1, he hq.2.2]

/-- The quotient of a composition is the quotient of the second map at the quotient of the
first. -/
theorem coneQuotient_comp {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : E × OpenCone Y → F × OpenCone Z) (h : F × OpenCone Z → G × OpenCone Q)
    (q : ℝ≥0 × ((E × E) × OpenCone Y)) (ht : 0 < q.1)
    (hl : (g (q.2.1.1, OpenCone.apex)).2 = OpenCone.apex) :
    coneRay (q.1, (((g (q.2.1.1, OpenCone.apex)).1, (coneQuotient g q).1),
        (coneQuotient g q).2)) = g (coneRay q) ∧
      coneQuotient (h ∘ g) q = coneQuotient h (q.1, (((g (q.2.1.1, OpenCone.apex)).1,
        (coneQuotient g q).1), (coneQuotient g q).2)) := by
  have ht' : (q.1 : ℝ) ≠ 0 := (NNReal.coe_pos.2 ht).ne'
  have hray : coneRay (q.1, (((g (q.2.1.1, OpenCone.apex)).1, (coneQuotient g q).1),
      (coneQuotient g q).2)) = g (coneRay q) := by
    refine Prod.ext ?_ ?_
    · simp only [coneRay, coneQuotient]
      rw [smul_smul, mul_inv_cancel₀ ht', one_smul, add_sub_cancel]
    · simp only [coneRay, coneQuotient]
      rw [OpenCone.scale_scale, mul_inv_cancel₀ ht.ne', OpenCone.scale_one]
  refine ⟨hray, ?_⟩
  have hapex : ((g (q.2.1.1, OpenCone.apex)).1, OpenCone.apex) = g (q.2.1.1, OpenCone.apex) :=
    Prod.ext rfl hl.symm
  simp only [coneQuotient, Function.comp_apply] at hray ⊢
  rw [hray, hapex]

theorem comp {k : ℕ} : ∀ {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set (E × OpenCone Y)} {V : Set (F × OpenCone Z)}
    {g : E × OpenCone Y → F × OpenCone Z} {h : F × OpenCone Z → G × OpenCone Q},
    ConicallyContDiffAlong k F G V h → ConicallyContDiffAlong k E F U g → MapsTo g U V →
      ConicallyContDiffAlong k E G U (h ∘ g) := by
  induction k with
  | zero => exact fun hh hg hUV => ContinuousOn.comp hh hg hUV
  | succ k ih =>
    intro E F G _ _ _ _ _ _ U V g h hh hg hUV
    obtain ⟨hgc, hgl, Dg, hgD, hglim⟩ := hg
    obtain ⟨hhc, hhl, Dh, hhD, hhlim⟩ := hh
    have hbase : ∀ p, (p, OpenCone.apex) ∈ U →
        ((g (p, OpenCone.apex)).1, OpenCone.apex) ∈ V := fun p hp => by
      have h' := hUV hp
      rwa [show g (p, OpenCone.apex) = ((g (p, OpenCone.apex)).1, OpenCone.apex) from
        Prod.ext rfl (hgl p hp)] at h'
    have hDmaps : MapsTo Dg {x | (x.1.1, OpenCone.apex) ∈ U}
        {y | (y.1.1, OpenCone.apex) ∈ V} := fun x hx => by
      show ((Dg x).1.1, OpenCone.apex) ∈ V
      rw [(hglim x hx).1]
      exact hbase _ hx
    refine ⟨hhc.comp hgc hUV, fun p hp => ?_, Dh ∘ Dg, ih hhD hgD hDmaps, fun x hx => ?_⟩
    · simp only [Function.comp_apply]
      rw [show g (p, OpenCone.apex) = ((g (p, OpenCone.apex)).1, OpenCone.apex) from
        Prod.ext rfl (hgl p hp)]
      exact hhl _ (hbase p hp)
    · obtain ⟨hg₁, hg₂⟩ := hglim x hx
      obtain ⟨hh₁, hh₂⟩ := hhlim (Dg x) (hDmaps hx)
      refine ⟨?_, ?_⟩
      · simp only [Function.comp_apply, hh₁, hg₁]
        rw [show g (x.1.1, OpenCone.apex) = ((g (x.1.1, OpenCone.apex)).1, OpenCone.apex) from
          Prod.ext rfl (hgl _ hx)]
      · refine (hh₂.comp (f := fun q : ℝ≥0 × ((E × E) × OpenCone Y) => (q.1,
          (((g (q.2.1.1, OpenCone.apex)).1, (coneQuotient g q).1), (coneQuotient g q).2))) ?_).congr' ?_
        · refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · refine Tendsto.prodMk_nhds (continuous_fst.tendsto' _ _ rfl |>.mono_left inf_le_left) ?_
            have hb : Tendsto (fun q : ℝ≥0 × ((E × E) × OpenCone Y) =>
                (g (q.2.1.1, OpenCone.apex)).1) (𝓝[quotientDomain U] (0, x))
                (𝓝 (Dg x).1.1) := by
              rw [hg₁]
              have hq : Tendsto (fun q : ℝ≥0 × ((E × E) × OpenCone Y) =>
                  (q.2.1.1, (OpenCone.apex : OpenCone Y))) (𝓝[quotientDomain U] (0, x))
                  (𝓝[U] (x.1.1, OpenCone.apex)) :=
                tendsto_nhdsWithin_iff.2
                  ⟨((continuous_snd.fst.fst.prodMk continuous_const).tendsto' _ _ rfl).mono_left
                    inf_le_left, eventually_nhdsWithin_of_forall fun q hq => hq.2.1⟩
              exact (continuous_fst.tendsto _).comp ((hgc _ hx).tendsto.comp hq)
            exact (hb.prodMk_nhds ((continuous_fst.tendsto _).comp hg₂)).prodMk_nhds
              ((continuous_snd.tendsto _).comp hg₂)
          · refine eventually_nhdsWithin_of_forall fun q hq => ⟨hq.1, hbase _ hq.2.1, ?_⟩
            rw [(coneQuotient_comp g h q hq.1 (hgl _ hq.2.1)).1]
            exact hUV hq.2.2
        · exact eventually_nhdsWithin_of_forall fun q hq =>
            (coneQuotient_comp g h q hq.1 (hgl _ hq.2.1)).2.symm

protected theorem id {k : ℕ} : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (E × OpenCone Y)}, ConicallyContDiffAlong k E E U id := by
  induction k with
  | zero => exact fun {_ _ _ _} => continuousOn_id
  | succ k ih =>
    intro E _ _ U
    refine ⟨continuousOn_id, fun _ _ => rfl, id, ih, fun x _ => ⟨rfl, ?_⟩⟩
    have h : Tendsto (fun q : ℝ≥0 × ((E × E) × OpenCone Y) => (q.2.1.2, q.2.2))
        (𝓝[quotientDomain U] (0, x)) (𝓝 (x.1.2, x.2)) :=
      ((continuous_snd.fst.snd.prodMk continuous_snd.snd).tendsto' _ _ rfl).mono_left inf_le_left
    refine h.congr' (eventually_nhdsWithin_of_forall fun q hq => Prod.ext ?_ ?_)
    · simp only [coneQuotient, coneRay, id_eq, add_sub_cancel_left]
      rw [inv_smul_smul₀ (NNReal.coe_pos.2 hq.1).ne']
    · simp only [coneQuotient, coneRay, id_eq]
      rw [OpenCone.scale_scale, inv_mul_cancel₀ hq.1.ne', OpenCone.scale_one]

/-- A continuous map is `C^k` along the cone-locus as soon as it is so near each point of the
cone-locus. -/
theorem of_local [CompactSpace Y] [T2Space Z] {k : ℕ} : ∀ {E F : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set (E × OpenCone Y)}
    {g : E × OpenCone Y → F × OpenCone Z}, IsOpen U → ContinuousOn g U →
      (∀ p, (p, OpenCone.apex) ∈ U → ∃ W, IsOpen W ∧ (p, OpenCone.apex) ∈ W ∧
        ConicallyContDiffAlong k E F (U ∩ W) g) →
      ConicallyContDiffAlong k E F U g := by
  induction k with
  | zero => exact fun _ hc _ => hc
  | succ k ih =>
    intro E F _ _ _ _ U g hU hc hloc
    choose W hW hpW hA using hloc
    choose hWc hWl D hD hlim using hA
    have hmem : ∀ {p} (hp : (p, OpenCone.apex) ∈ U), (p, OpenCone.apex) ∈ U ∩ W p hp :=
      fun hp => ⟨hp, hpW _ hp⟩
    classical
    let Dg : (E × E) × OpenCone Y → (F × F) × OpenCone Z := fun x =>
      if hx : (x.1.1, OpenCone.apex) ∈ U then D x.1.1 hx x else ((0, 0), OpenCone.apex)
    have hDg : ∀ {p} (hp : (p, OpenCone.apex) ∈ U) (x : (E × E) × OpenCone Y),
        (x.1.1, OpenCone.apex) ∈ U ∩ W p hp → Dg x = D p hp x := by
      intro p hp x hx
      simp only [Dg, dif_pos hx.1]
      obtain ⟨ha₁, ha₂⟩ := hlim _ hx.1 x (hmem hx.1)
      obtain ⟨hb₁, hb₂⟩ := hlim p hp x hx
      let V := (U ∩ W _ hx.1) ∩ (U ∩ W p hp)
      have := neBot_quotientDomain ((hU.inter (hW _ hx.1)).inter (hU.inter (hW p hp)))
        (x := x) ⟨hmem hx.1, hx⟩
      have h := tendsto_nhds_unique
        (ha₂.mono_left (nhdsWithin_mono _ (quotientDomain_mono (V := V) inter_subset_left)))
        (hb₂.mono_left (nhdsWithin_mono _ (quotientDomain_mono (V := V) inter_subset_right)))
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext (ha₁.trans hb₁.symm) h.1) h.2
    have hV : ∀ {p} (hp : (p, OpenCone.apex) ∈ U),
        IsOpen {x : (E × E) × OpenCone Y | (x.1.1, OpenCone.apex) ∈ U ∩ W p hp} := fun hp =>
      (hU.inter (hW _ hp)).preimage (continuous_fst.fst.prodMk continuous_const)
    have hDgA : ∀ {p} (hp : (p, OpenCone.apex) ∈ U), ConicallyContDiffAlong k (E × E) (F × F)
        {x | (x.1.1, OpenCone.apex) ∈ U ∩ W p hp} Dg := fun hp =>
      (hD _ hp).congr fun x hx => hDg hp x hx
    have hDgc : ContinuousOn Dg {x | (x.1.1, OpenCone.apex) ∈ U} := fun x hx =>
      (((hDgA hx).continuousOn).continuousAt ((hV hx).mem_nhds (hmem hx))).continuousWithinAt
    refine ⟨hc, fun p hp => hWl p hp p (hmem hp), Dg,
      ih (hU.preimage (continuous_fst.fst.prodMk continuous_const)) hDgc fun v hv =>
        ⟨_, hV hv, hmem hv, (hDgA hv).mono inter_subset_right⟩, fun x hx => ?_⟩
    obtain ⟨h₁, h₂⟩ := hlim _ hx x (hmem hx)
    rw [hDg hx x (hmem hx)]
    refine ⟨h₁, h₂.mono_left (nhdsWithin_le_of_mem ?_)⟩
    have hb : {q : ℝ≥0 × ((E × E) × OpenCone Y) |
        (q.2.1.1, OpenCone.apex) ∈ W _ hx ∧ coneRay q ∈ W _ hx} ∈ 𝓝 ((0 : ℝ≥0), x) :=
      Filter.inter_mem
        (((hW _ hx).preimage (continuous_snd.fst.fst.prodMk continuous_const)).mem_nhds (hpW _ hx))
        ((tendsto_coneRay x).eventually_mem ((hW _ hx).mem_nhds (hpW _ hx)))
    filter_upwards [mem_nhdsWithin_of_mem_nhds hb, self_mem_nhdsWithin] with q hq hq'
    exact ⟨hq'.1, ⟨hq'.2.1, hq.1⟩, hq'.2.2, hq.2⟩

/-- The product of a map with the identity of a Euclidean factor, read through linear
coordinates. -/
def lift {E F E' F' M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (ι : E' ≃L[ℝ] M × E) (κ : F' ≃L[ℝ] M × F) (g : E × OpenCone Y → F × OpenCone Z)
    (x : E' × OpenCone Y) : F' × OpenCone Z :=
  (κ.symm ((ι x.1).1, (g ((ι x.1).2, x.2)).1), (g ((ι x.1).2, x.2)).2)

theorem lift_contDiffAlong {k : ℕ} : ∀ {E F E' F' M : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup M]
    [NormedSpace ℝ M] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] (ι : E' ≃L[ℝ] M × E) (κ : F' ≃L[ℝ] M × F) {U : Set (E × OpenCone Y)}
    {g : E × OpenCone Y → F × OpenCone Z}, ConicallyContDiffAlong k E F U g →
      ConicallyContDiffAlong k E' F' {x | ((ι x.1).2, x.2) ∈ U} (lift ι κ g) := by
  have hmaps : ∀ {E E' M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup M]
      [NormedSpace ℝ M] [NormedAddCommGroup E'] [NormedSpace ℝ E'] (ι : E' ≃L[ℝ] M × E),
      Continuous fun x : E' × OpenCone Y => ((ι x.1).2, x.2) :=
    fun ι => (ι.continuous.comp continuous_fst).snd.prodMk continuous_snd
  have hcont : ∀ {E F E' F' M : Type} [NormedAddCommGroup E]
      [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup M]
      [NormedSpace ℝ M] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
      [NormedSpace ℝ F'] (ι : E' ≃L[ℝ] M × E) (κ : F' ≃L[ℝ] M × F) {U : Set (E × OpenCone Y)}
      {g : E × OpenCone Y → F × OpenCone Z}, ContinuousOn g U →
        ContinuousOn (lift ι κ g) {x | ((ι x.1).2, x.2) ∈ U} := by
    intro E F E' F' M _ _ _ _ _ _ _ _ _ _ ι κ U g hg
    have hg' := hg.comp (hmaps ι).continuousOn (mapsTo_preimage _ U)
    exact (κ.symm.continuous.comp_continuousOn
      ((ι.continuous.comp continuous_fst).fst.continuousOn.prodMk
        (continuous_fst.comp_continuousOn hg'))).prodMk (continuous_snd.comp_continuousOn hg')
  induction k with
  | zero => exact fun ι κ _ _ h => hcont ι κ h
  | succ k ih =>
    intro E F E' F' M _ _ _ _ _ _ _ _ _ _ ι κ U g h
    obtain ⟨hc, hl, Dg, hD, hlim⟩ := h
    let ι₂ : (E' × E') ≃L[ℝ] (M × M) × (E × E) :=
      (ι.prodCongr ι).trans (ContinuousLinearEquiv.prodProdProdComm ℝ M E M E)
    let κ₂ : (F' × F') ≃L[ℝ] (M × M) × (F × F) :=
      (κ.prodCongr κ).trans (ContinuousLinearEquiv.prodProdProdComm ℝ M F M F)
    refine ⟨hcont ι κ hc, fun p hp => hl _ hp, lift ι₂ κ₂ Dg, ih ι₂ κ₂ hD, fun x hx => ?_⟩
    obtain ⟨h₁, h₂⟩ := hlim (((ι x.1.1).2, (ι x.1.2).2), x.2) hx
    refine ⟨?_, ?_⟩
    · show κ.symm ((ι x.1.1).1, (Dg (((ι x.1.1).2, (ι x.1.2).2), x.2)).1.1) = _
      rw [h₁]
      rfl
    · let j : ℝ≥0 × ((E' × E') × OpenCone Y) → ℝ≥0 × ((E × E) × OpenCone Y) :=
        fun q => (q.1, (((ι q.2.1.1).2, (ι q.2.1.2).2), q.2.2))
      have hray : ∀ q, ((ι (coneRay q).1).2, (coneRay q).2) = coneRay (j q) := fun q => by
        simp [j, coneRay]
      have hj : Tendsto j (𝓝[quotientDomain {y | ((ι y.1).2, y.2) ∈ U}] (0, x))
          (𝓝[quotientDomain U] (0, (((ι x.1.1).2, (ι x.1.2).2), x.2))) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have hjc : Continuous j := by fun_prop
          exact (hjc.tendsto' _ _ rfl).mono_left inf_le_left
        · exact eventually_nhdsWithin_of_forall fun q hq => ⟨hq.1, hq.2.1, hray q ▸ hq.2.2⟩
      have hw : Tendsto (fun q : ℝ≥0 × ((E' × E') × OpenCone Y) => (ι q.2.1.2).1)
          (𝓝[quotientDomain {y | ((ι y.1).2, y.2) ∈ U}] (0, x)) (𝓝 (ι x.1.2).1) :=
        ((ι.continuous.comp continuous_snd.fst.snd).fst.tendsto' _ _ rfl).mono_left inf_le_left
      refine (((κ.symm.continuous.tendsto _).comp
        (hw.prodMk_nhds ((continuous_fst.tendsto _).comp (h₂.comp hj)))).prodMk_nhds
          ((continuous_snd.tendsto _).comp (h₂.comp hj))).congr' ?_
      refine eventually_nhdsWithin_of_forall fun q hq => ?_
      have ht : (q.1 : ℝ) ≠ 0 := (NNReal.coe_pos.2 hq.1).ne'
      refine Prod.ext ?_ ?_
      · show κ.symm ((ι q.2.1.2).1, (coneQuotient g (j q)).1) =
          (q.1 : ℝ)⁻¹ • (κ.symm ((ι (coneRay q).1).1, (g ((ι (coneRay q).1).2, (coneRay q).2)).1) -
            κ.symm ((ι q.2.1.1).1, (g ((ι q.2.1.1).2, OpenCone.apex)).1))
        rw [← map_sub, ← map_smul, hray q]
        congr 1
        refine Prod.ext ?_ rfl
        simp [coneRay, inv_smul_smul₀ ht]
      · show (coneQuotient g (j q)).2 =
          OpenCone.scale q.1⁻¹ (g ((ι (coneRay q).1).2, (coneRay q).2)).2
        rw [hray q]
        rfl

end ConicallyContDiffAlong

/-- The difference quotients `t⁻¹ (f (p + t v) - f p)` of a strictly differentiable map tend to
the value of the derivative as `t → 0` and the tangent `(p, v)` tends to the given one. -/
theorem tendsto_smul_sub_smul {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {L : E →L[ℝ] F} {p : E}
    (hstrict : HasStrictFDerivAt f L p) (U : Set (E × OpenCone Y)) (v : E) (c : OpenCone Y) :
    Tendsto (fun q : ℝ≥0 × ((E × E) × OpenCone Y) =>
        ((q.1 : ℝ))⁻¹ • (f (q.2.1.1 + (q.1 : ℝ) • q.2.1.2) - f q.2.1.1))
      (𝓝[quotientDomain U] (0, ((p, v), c))) (𝓝 (L v)) := by
  have hpair : Tendsto (fun q : ℝ≥0 × ((E × E) × OpenCone Y) =>
      (q.2.1.1 + (q.1 : ℝ) • q.2.1.2, q.2.1.1))
      (𝓝[quotientDomain U] (0, ((p, v), c))) (𝓝 (p, p)) := by
    have hc : Continuous fun q : ℝ≥0 × ((E × E) × OpenCone Y) =>
        (q.2.1.1 + (q.1 : ℝ) • q.2.1.2, q.2.1.1) := by fun_prop
    exact (hc.tendsto' _ _ (by simp)).mono_left inf_le_left
  have hv : Tendsto (fun q : ℝ≥0 × ((E × E) × OpenCone Y) => q.2.1.2)
      (𝓝[quotientDomain U] (0, ((p, v), c))) (𝓝 v) :=
    (continuous_snd.fst.snd.tendsto' _ _ rfl).mono_left inf_le_left
  have ho := hstrict.isLittleO.comp_tendsto hpair
  have hsmall : Tendsto (fun q : ℝ≥0 × ((E × E) × OpenCone Y) => ((q.1 : ℝ))⁻¹ •
      (f (q.2.1.1 + (q.1 : ℝ) • q.2.1.2) - f q.2.1.1 -
        L ((q.1 : ℝ) • q.2.1.2)))
      (𝓝[quotientDomain U] (0, ((p, v), c))) (𝓝 0) := by
    have h1 : (fun q : ℝ≥0 × ((E × E) × OpenCone Y) => ((q.1 : ℝ))⁻¹ •
        (f (q.2.1.1 + (q.1 : ℝ) • q.2.1.2) - f q.2.1.1 -
          L ((q.1 : ℝ) • q.2.1.2)))
        =o[𝓝[quotientDomain U] (0, ((p, v), c))]
        fun q => ((q.1 : ℝ))⁻¹ • ((q.1 : ℝ) • q.2.1.2) := by
      refine (Asymptotics.isBigO_refl (fun q : ℝ≥0 × ((E × E) × OpenCone Y) =>
        ((q.1 : ℝ))⁻¹) _).smul_isLittleO ?_
      simpa [Function.comp_def, add_sub_cancel_left] using ho
    have h2 : (fun q : ℝ≥0 × ((E × E) × OpenCone Y) =>
        ((q.1 : ℝ))⁻¹ • ((q.1 : ℝ) • q.2.1.2)) =O[𝓝[quotientDomain U] (0, ((p, v), c))]
        fun _ => (1 : ℝ) :=
      (hv.isBigO_one ℝ).congr' (eventually_nhdsWithin_of_forall fun q hq =>
        (inv_smul_smul₀ (NNReal.coe_pos.2 hq.1).ne' _).symm) (Eventually.of_forall fun _ => rfl)
    exact (Asymptotics.isLittleO_one_iff ℝ).1 (h1.trans_isBigO h2)
  have hlin : Tendsto (fun q : ℝ≥0 × ((E × E) × OpenCone Y) => L q.2.1.2)
      (𝓝[quotientDomain U] (0, ((p, v), c))) (𝓝 (L v)) :=
    ((L).continuous.tendsto _).comp hv
  refine ((hsmall.add hlin).congr' ?_).trans (by rw [zero_add])
  refine eventually_nhdsWithin_of_forall fun q hq => ?_
  simp only [map_smul, smul_sub, inv_smul_smul₀ (NNReal.coe_pos.2 hq.1).ne']
  abel_nf

/-- Over empty links, a map which is smooth in the Euclidean coordinate is `C^k` along the
cone-locus for every `k`. -/
theorem ConicallyContDiffAlong.of_contDiffOn [IsEmpty Y] [IsEmpty Z] {k : ℕ} :
    ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
      [NormedSpace ℝ F] {U : Set (E × OpenCone Y)} {g : E × OpenCone Y → F × OpenCone Z},
      IsOpen U →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => (g (p, OpenCone.apex)).1) {p | (p, OpenCone.apex) ∈ U} →
        ConicallyContDiffAlong k E F U g := by
  have hcont : ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
      [NormedSpace ℝ F] {U : Set (E × OpenCone Y)} {g : E × OpenCone Y → F × OpenCone Z},
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => (g (p, OpenCone.apex)).1) {p | (p, OpenCone.apex) ∈ U} →
        ContinuousOn g U := by
    intro E F _ _ _ _ U g hg
    have hmem : MapsTo (fun x : E × OpenCone Y => x.1) U {p | (p, OpenCone.apex) ∈ U} :=
      fun x hx => by
        show (x.1, OpenCone.apex) ∈ U
        rwa [← Subsingleton.elim x.2 OpenCone.apex]
    refine (((hg.continuousOn.comp continuous_fst.continuousOn hmem).prodMk
      (continuousOn_const (c := (OpenCone.apex : OpenCone Z))))).congr fun x _ => ?_
    exact Prod.ext (by simp only [Function.comp_apply]; rw [← Subsingleton.elim x.2 OpenCone.apex])
      (Subsingleton.elim _ _)
  induction k with
  | zero => exact fun _ hg => hcont hg
  | succ k ih =>
    intro E F _ _ _ _ U g hU hg
    let f : E → F := fun p => (g (p, OpenCone.apex)).1
    have hU₀ : IsOpen {p : E | (p, OpenCone.apex) ∈ U} :=
      hU.preimage (continuous_id.prodMk continuous_const)
    refine ⟨hcont hg, fun _ _ => Subsingleton.elim _ _,
      fun x => ((f x.1.1, fderiv ℝ f x.1.1 x.1.2), OpenCone.apex),
      ih (hU.preimage (continuous_fst.fst.prodMk continuous_const)) ?_, fun x hx => ⟨rfl, ?_⟩⟩
    · have hm : MapsTo (fun y : E × E => y.1) {y : E × E | (y.1, OpenCone.apex) ∈ U}
          {p | (p, OpenCone.apex) ∈ U} := fun y hy => hy
      exact (hg.comp contDiffOn_fst hm).prodMk
        (((hg.fderiv_of_isOpen hU₀ (by simp)).comp contDiffOn_fst hm).clm_apply contDiffOn_snd)
    · have hstrict : HasStrictFDerivAt f (fderiv ℝ f x.1.1) x.1.1 :=
        (hg.contDiffAt (hU₀.mem_nhds hx)).hasStrictFDerivAt (by simp)
      refine Tendsto.prodMk_nhds ?_ (tendsto_const_nhds.congr fun q => Subsingleton.elim _ _)
      refine (tendsto_smul_sub_smul hstrict U x.1.2 x.2).congr' ?_
      refine eventually_nhdsWithin_of_forall fun q hq => ?_
      have hray : coneRay q = (q.2.1.1 + (q.1 : ℝ) • q.2.1.2, OpenCone.apex) :=
        Prod.ext rfl (Subsingleton.elim _ _)
      simp only [coneQuotient, hray, f]

end Topology
