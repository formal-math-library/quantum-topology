import Canon.Lemmas.Topology.Conical.ExtendedStructures
import Canon.Lemmas.Topology.Conical.Folds.Sheets
import Canon.Lemmas.Topology.Conical.RadialLimits

/-!
# Open mapping cylinders of finite coverings are conically smooth

Let `p` be a finite covering of the manifold `X₀` by an open part of the manifold `X₁` that does not
meet the walls of `X₁`.  Then its open mapping cylinder has a conically smooth structure.  The
charts are those of `X₁ × (0, 1)` and, at the points of `X₀`, the sheet charts.

The height of a point of the cylinder and its image in `X₀` are coordinates on the cylinder.  In
these coordinates the sheet charts have derivatives along the rays from the cone-locus, so the
changes between them are conically smooth.

## Main results

* `Topology.HasRadialDeriv.of_sheets`: maps with smooth sheets have radial derivatives.
* `Topology.Fold.IsEvenAt.exists_isSheetChart`: the sheet charts.
* `Topology.Fold.IsOpenCylinder.exists_structure`: the conically smooth structure.
-/

open Set Filter Topology
open scoped NNReal ContDiff

noncomputable section

namespace Topology

open Conical

/-- A map of a basic over a finite set has radial derivatives along the cone-locus if its sheets are
smooth up to the cone-locus. -/
theorem HasRadialDeriv.of_sheets {K E M : Type} [TopologicalSpace K] [DiscreteTopology K] [Finite K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup M]
    [NormedSpace ℝ M] [CompleteSpace M] {ψ : E × OpenCone K → M}
    (h₀ : ContDiff ℝ ∞ fun q => ψ (q, OpenCone.apex)) {G : K → E × ℝ → M} {O : K → Set (E × ℝ)}
    (hO : ∀ j, IsOpen (O j)) (hO₀ : ∀ j q, (q, 0) ∈ O j)
    (hG : ∀ j, ContDiffOn ℝ ∞ (G j) (O j ∩ {z | 0 ≤ z.2}))
    (hψ : ∀ j q (t : ℝ≥0), ψ (q, OpenCone.mk t j) = G j (q, t)) :
    HasRadialDeriv univ ψ fun q x => fderiv ℝ (fun q => ψ (q, OpenCone.apex)) q x.1 +
      OpenCone.extend (fun j => derivWithin (fun t => G j (q, t)) (Ici 0) 0) x.2 := by
  rintro ⟨⟨q, v⟩, c⟩ -
  set D := fderiv ℝ (fun q => ψ (q, OpenCone.apex)) q
  set w : K → M := fun j => derivWithin (fun t => G j (q, t)) (Ici 0) 0
  have hD : HasStrictFDerivAt (fun q => ψ (q, OpenCone.apex)) D q :=
    h₀.contDiffAt.hasStrictFDerivAt (by simp)
  have hr := OpenCone.continuous_radius (X := K)
  have hw : Continuous (OpenCone.extend w) := OpenCone.continuous_iff.2 <|
    (NNReal.continuous_coe.comp continuous_fst).smul
      ((continuous_of_discreteTopology (f := w)).comp continuous_snd)
  have hlim {T : Type} [TopologicalSpace T] {f : ℝ≥0 × ((E × E) × OpenCone K) → T}
      (hf : Continuous f) :
      Tendsto f (𝓝[quotientDomain univ] (0, (q, v), c)) (𝓝 (f (0, (q, v), c))) :=
    (hf.tendsto _).mono_left inf_le_left
  have hG₀ (j q) : G j (q, 0) = ψ (q, OpenCone.apex) := by
    simpa using (hψ j q 0).symm
  -- the error over one sheet
  have he (j : K) : Tendsto (fun z : ℝ≥0 × ((E × E) × OpenCone K) => (z.1 : ℝ)⁻¹ •
      (G j (z.2.1.1 + (z.1 : ℝ) • z.2.1.2, z.1 * OpenCone.radius z.2.2) - G j (z.2.1.1, 0)) -
        (D z.2.1.2 + (OpenCone.radius z.2.2 : ℝ) • w j))
      (𝓝[quotientDomain univ] (0, (q, v), c)) (𝓝 0) := by
    obtain ⟨g, O', hO', hq, hg, hgG⟩ :=
      SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds (ContinuousLinearMap.snd ℝ E ℝ)
        (e := (0, 1)) rfl (hG j) ((hO j).mem_nhds (hO₀ j q))
    have hL := (hg.contDiffAt (hO'.mem_nhds hq)).hasStrictFDerivAt (by simp)
    set L := fderiv ℝ g (q, 0)
    have hLD : D = L.comp (.inl ℝ E ℝ) := by
      refine hD.hasFDerivAt.unique ((hL.hasFDerivAt.comp q
        (hasFDerivAt_prodMk_left q (0 : ℝ))).congr_of_eventuallyEq ?_)
      filter_upwards [(hO'.preimage (f := fun q : E => (q, (0 : ℝ))) (by fun_prop)).mem_nhds hq]
        with q' hq'
      exact ((hgG _ hq' le_rfl).trans (hG₀ j q')).symm
    have hLw : w j = L (0, 1) := by
      have h := (hL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasFDerivAt_prodMk_right q
        (0 : ℝ)).hasDerivAt).hasDerivWithinAt (s := Ici 0)
      refine (h.congr_of_eventuallyEq_of_mem ?_ self_mem_Ici).derivWithin
        (uniqueDiffWithinAt_Ici 0)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((hO'.preimage (f := fun t : ℝ => (q, t)) (by fun_prop)).mem_nhds hq)] with t ht ht'
      exact (hgG _ ht' ht).symm
    have h₁ := (tendsto_smul_sub_smul hL univ (v, (OpenCone.radius c : ℝ))
      (OpenCone.apex (X := PEmpty.{1}))).comp (tendsto_nhdsWithin_iff.2 ⟨hlim
        (f := fun z => (z.1, ((z.2.1.1, (0 : ℝ)), z.2.1.2, (OpenCone.radius z.2.2 : ℝ)),
          OpenCone.apex)) (by fun_prop), eventually_nhdsWithin_of_forall
            fun z (hz : z ∈ quotientDomain univ) => ⟨hz.1, trivial, trivial⟩⟩)
    have h₂ := hlim (f := fun z => L (z.2.1.2, (OpenCone.radius z.2.2 : ℝ))) (by fun_prop)
    have h₃ := hlim (f := fun z => ((z.2.1.1, (0 : ℝ)), z.2.1.1 + (z.1 : ℝ) • z.2.1.2,
      (z.1 : ℝ) * OpenCone.radius z.2.2)) (by fun_prop)
    refine (sub_self (L (v, (OpenCone.radius c : ℝ))) ▸ h₁.sub h₂).congr' ?_
    filter_upwards [h₃.eventually_mem ((hO'.prod hO').mem_nhds ⟨hq, by simpa using hq⟩)] with z hz
    have hz₁ := hgG _ hz.1 le_rfl
    have hz₂ := hgG _ hz.2 (mul_nonneg z.1.2 NNReal.zero_le_coe)
    have hz₃ : L (z.2.1.2, (OpenCone.radius z.2.2 : ℝ)) =
        L (z.2.1.2, 0) + (OpenCone.radius z.2.2 : ℝ) • L (0, 1) := by
      rw [← L.map_smul, ← L.map_add]
      simp
    simp [hLD, hLw, ← hz₁, ← hz₂, hz₃]
  have h₁ : Tendsto (fun z : ℝ≥0 × ((E × E) × OpenCone K) => (z.1 : ℝ)⁻¹ •
      (ψ (coneRay z) - ψ (z.2.1.1, OpenCone.apex)) - (D z.2.1.2 + OpenCone.extend w z.2.2))
      (𝓝[quotientDomain univ] (0, (q, v), c)) (𝓝 0) := by
    refine fun N hN => mem_map.2 ?_
    have h := (tendsto_smul_sub_smul hD univ v c).sub (hlim (f := fun z => D z.2.1.2) (by fun_prop))
    filter_upwards [eventually_all.2 fun j => (he j).eventually_mem hN,
      (sub_self (D v) ▸ h).eventually_mem hN] with z hz hz₀
    rcases OpenCone.eq_apex_or_eq_mk z.2.2 with h | ⟨t, j, -, h⟩
    · simpa [coneRay, h, show OpenCone.extend w OpenCone.apex = 0 from rfl] using hz₀
    · simpa [coneRay, h, hψ, hG₀, show OpenCone.extend w (OpenCone.mk t j) = (t : ℝ) • w j from rfl]
        using hz j
  simpa using h₁.add (hlim (f := fun z => D z.2.1.2 + OpenCone.extend w z.2.2) (by fun_prop))

namespace Fold

variable {V V' : Type} [NormedAddCommGroup V] [NormedAddCommGroup V'] {S : Type}
  [TopologicalSpace S] {X₀ : Set V'} {X₁ U A : Set V} {p : V → V'} {i₀ : X₀ → S}
  {i₁ : (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ)) → S}

/-- The height of a point of the cylinder and its image in `X₀` are coordinates on the cylinder. -/
theorem IsOpenCylinder.exists_apply_eq (h : IsOpenCylinder X₀ X₁ U p i₀ i₁) :
    ∃ Φ : S → V' × ℝ, (∀ x, Φ (i₀ x) = (x.1, 0)) ∧ ∀ z, Φ (i₁ z) = (p z.1.1, z.1.2) := by
  refine ⟨Function.extend i₁ (fun z => (p z.1.1, z.1.2)) (Function.extend i₀ (fun x => (x.1, 0)) 0),
    fun x => ?_, fun z => h.isOpenEmbedding.injective.extend_apply _ _ z⟩
  rw [Function.extend_apply' _ _ _ (h.range_eq.le (mem_range_self x)),
    h.injective.extend_apply]

/-- A sheet over `X₀` starts at a point over its base point. -/
theorem IsOpenCylinder.apply_eq_of_tendsto (h : IsOpenCylinder X₀ X₁ U p i₀ i₁)
    (hp : ContinuousOn p U) {x : X₀} {y : V} (hy : y ∈ U) {T : Type} {l : Filter T} [l.NeBot]
    {f : T → (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ))} (hf : Tendsto (fun t => (f t).1.1) l (𝓝 y))
    (hx : Tendsto (i₁ ∘ f) l (𝓝 (i₀ x))) : p y = x := by
  have key {O : Set V'} (hO : O ∈ 𝓝 x.1) : ∀ᶠ t in l, (f t).1.1 ∈ U ∧ p (f t).1.1 ∈ O := by
    filter_upwards [hx.eventually_mem ((h.hasBasis x).mem_of_mem (i := (O, 1)) ⟨hO, one_pos⟩)]
      with t ht
    rcases ht with ⟨y, -, hy⟩ | ⟨z, hz, hzt⟩
    · exact absurd ⟨_, hy.symm⟩ (h.range_eq.le (mem_range_self y))
    · exact h.isOpenEmbedding.injective hzt ▸ ⟨hz.1, hz.2.1⟩
  exact tendsto_nhds_unique (((hp y hy).tendsto).comp (tendsto_nhdsWithin_iff.2 ⟨hf,
    (key univ_mem).mono fun _ => And.left⟩)) fun O hO => (key hO).mono fun _ => And.right

variable [NormedSpace ℝ V] [NormedSpace ℝ V']

/-- In the coordinates of the cylinder a chart has radial derivatives with finite fibres. -/
theorem IsSheetChart.exists_hasRadialDeriv [FiniteDimensional ℝ V']
    (h : IsOpenCylinder X₀ X₁ U p i₀ i₁) (hU : ∃ O, IsOpen O ∧ X₁ ∩ O = U)
    (hp : ContDiffOn ℝ ∞ p U) {Φ : S → V' × ℝ} (hΦ₀ : ∀ x, Φ (i₀ x) = (x.1, 0))
    (hΦ₁ : ∀ z, Φ (i₁ z) = (p z.1.1, z.1.2)) {m k : ℕ}
    {ψ : EuclideanSpace ℝ (Fin m) × OpenCone (Fin k) → S} (hψ : IsSheetChart U A i₀ i₁ ψ) :
    ∃ D, HasRadialDeriv univ (Φ ∘ ψ) D ∧ ∀ q y, {x | D q x = y}.Finite := by
  obtain ⟨hψo, ⟨a, v, ha, hv, hav⟩, b, r, w, hbr, hb₀, -, -, hb⟩ := hψ
  choose hva ha₀ hψ₀ using hav
  choose hb₁ hψ₁ using fun j z hz => (hb j z hz).2.2
  obtain ⟨O, hO, rfl⟩ := hU
  have hbc (j) := (hbr j).1.continuousOn
  have hpa (j q) : p (b j (q, 0)) = a q := by
    have ht (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := by positivity
    refine h.apply_eq_of_tendsto hp.continuousOn (x := ⟨a q, ha₀ q⟩) (hb₀ j q).1 (l := atTop)
      (f := fun n : ℕ => ⟨_, hb₁ j (q, 1 / (n + 1)) (ht n)⟩) ?_ ?_
    · refine ((hbc j (q, 0) (le_refl (0 : ℝ))).tendsto).comp (tendsto_nhdsWithin_iff.2
        ⟨tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat,
          .of_forall fun n => (ht n).le⟩)
    · have hc : Continuous fun t : ℝ => ψ (q, OpenCone.mk t.toNNReal j) :=
        hψo.continuous.comp (continuous_const.prodMk (OpenCone.continuous_mk.comp
          (continuous_real_toNNReal.prodMk continuous_const)))
      refine ((hc.tendsto' 0 _ ?_).comp tendsto_one_div_add_atTop_nhds_zero_nat).congr fun n =>
        hψ₁ j _ (ht n)
      simp [hψ₀]
  have hΦ (q) : Φ (ψ (q, OpenCone.apex)) = (a q, 0) := by
    rw [hψ₀, hΦ₀]
  have hΦj (j q) (t : ℝ≥0) : Φ (ψ (q, OpenCone.mk t j)) = (p (b j (q, t)), t * r j (q, t)) := by
    rcases eq_zero_or_pos t with rfl | ht
    · simp [hΦ, hpa]
    · have := hψ₁ j (q, t) (NNReal.coe_pos.2 ht)
      rw [Real.toNNReal_coe] at this
      rw [this, hΦ₁]
  choose O' hO' hbO' using fun j => continuousOn_iff'.1 (hbc j) O hO
  have hO₀ (j q) : (q, (0 : ℝ)) ∈ O' j := ((hbO' j).le ⟨(hb₀ j q).1.2, le_refl (0 : ℝ)⟩).1
  have hG (j) : ContDiffOn ℝ ∞ (fun z => (p (b j z), z.2 * r j z)) (O' j ∩ {z | 0 ≤ z.2}) := by
    refine (hp.comp ((hbr j).1.mono inter_subset_right) fun z hz => ?_).prodMk
      (contDiff_snd.contDiffOn.mul ((hbr j).2.mono inter_subset_right))
    refine ⟨?_, ((hbO' j).ge hz).1⟩
    obtain ⟨q, t⟩ := z
    rcases (show 0 ≤ t from hz.2).eq_or_lt with rfl | h
    · exact (hb₀ j q).1.1
    · exact (hb₁ j _ h).1
  refine ⟨_, .of_sheets (ψ := Φ ∘ ψ) (by simpa [hΦ] using ha.prodMk contDiff_const)
    hO' hO₀ hG hΦj, fun q y => ?_⟩
  have hDa := (ha.differentiable (by simp) q).hasFDerivAt
  have ha' : Function.Injective (fderiv ℝ a q) := by
    have h₁ := (hv.differentiableOn (by simp) _ ⟨q, rfl⟩).hasFDerivWithinAt.comp_hasFDerivAt q hDa
      (.of_forall fun q => ⟨q, rfl⟩)
    exact Function.LeftInverse.injective fun u =>
      DFunLike.congr_fun (h₁.unique ((funext hva : v ∘ a = id) ▸ hasFDerivAt_id q)) u
  have hL : fderiv ℝ (fun q => (Φ ∘ ψ) (q, OpenCone.apex)) q = (fderiv ℝ a q).prod 0 :=
    (funext hΦ : (fun q => (Φ ∘ ψ) (q, OpenCone.apex)) = fun q => (a q, 0)) ▸
      (hDa.prodMk (hasFDerivAt_const 0 q)).fderiv
  have hW (j) : (derivWithin (fun t => (p (b j (q, t)), t * r j (q, t))) (Ici 0) 0).2 =
      r j (q, 0) := by
    have hd : DifferentiableWithinAt ℝ (fun t => (q, t)) (Ici (0 : ℝ)) 0 := by fun_prop
    have h₁ := ((hbr j).2.differentiableOn (by simp) (q, 0) (le_refl (0 : ℝ))).comp (0 : ℝ) hd
      fun t ht => ht
    have h₂ := ((differentiableWithinAt_inter ((hO' j).mem_nhds (hO₀ j q))).1 (inter_comm _ _ ▸
      (hG j).differentiableOn (by simp) (q, 0) ⟨hO₀ j q, le_refl (0 : ℝ)⟩)).comp (0 : ℝ) hd
        fun t ht => ht
    have h₃ := (hasDerivWithinAt_id (0 : ℝ) (Ici 0)).mul h₁.hasDerivWithinAt
    exact ((uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h₂.hasDerivWithinAt.snd h₃).trans (by simp)
  set W := fun j => derivWithin (fun t => (p (b j (q, t)), t * r j (q, t))) (Ici 0) 0
  rw [hL]
  have h₀ : {x : _ × OpenCone (Fin k) | x.2 = OpenCone.apex ∧
      (fderiv ℝ a q).prod 0 x.1 + OpenCone.extend W x.2 = y}.Subsingleton := by
    rintro ⟨u, _⟩ ⟨rfl, hu⟩ ⟨u', _⟩ ⟨rfl, rfl⟩
    exact Prod.ext (ha' (congrArg Prod.fst (add_right_cancel hu))) rfl
  have h₁ (j) : {x : _ × OpenCone (Fin k) | (∃ t, x.2 = OpenCone.mk t j) ∧
      (fderiv ℝ a q).prod 0 x.1 + OpenCone.extend W x.2 = y}.Subsingleton := by
    rintro ⟨u, _⟩ ⟨⟨t, rfl⟩, hu⟩ ⟨u', _⟩ ⟨⟨t', rfl⟩, rfl⟩
    have ht : t = t' := by
      simpa [OpenCone.extend, OpenCone.mk, W, hW, (hb₀ j q).2.ne'] using congrArg Prod.snd hu
    subst ht
    exact Prod.ext (ha' (congrArg Prod.fst (add_right_cancel hu))) rfl
  refine (h₀.finite.union (finite_iUnion fun j => (h₁ j).finite)).subset fun x hx => ?_
  rcases OpenCone.eq_apex_or_eq_mk x.2 with h | ⟨t, j, -, h⟩
  exacts [.inl ⟨h, hx⟩, .inr (mem_iUnion.2 ⟨j, ⟨t, h⟩, hx⟩)]

/-- Off the cone-locus a chart takes values in `X₁ × (0, 1)`, off the walls. -/
theorem IsSheetChart.exists_apply_eq {m k : ℕ}
    {ψ : EuclideanSpace ℝ (Fin m) × OpenCone (Fin k) → S} (hψ : IsSheetChart U A i₀ i₁ ψ)
    (q : EuclideanSpace ℝ (Fin m)) {t : ℝ≥0} (ht : 0 < t) (j : Fin k) :
    ∃ z, z.1.1 ∉ A ∧ i₁ z = ψ (q, OpenCone.mk t j) := by
  obtain ⟨-, -, b, r, w, -, -, -, -, hb⟩ := hψ
  obtain ⟨-, hA, h₀, h₁⟩ := hb j (q, t) (NNReal.coe_pos.2 ht)
  exact ⟨_, hA, Real.toNNReal_coe (r := t) ▸ h₁.symm⟩

/-- The cone-locus of a chart is its part in `X₀`. -/
theorem IsSheetChart.apply_mem_range_iff (h : IsOpenCylinder X₀ X₁ U p i₀ i₁) {m k : ℕ}
    {ψ : EuclideanSpace ℝ (Fin m) × OpenCone (Fin k) → S} (hψ : IsSheetChart U A i₀ i₁ ψ)
    (z : EuclideanSpace ℝ (Fin m) × OpenCone (Fin k)) :
    ψ z ∈ range i₁ ↔ z.2 ≠ OpenCone.apex := by
  obtain ⟨q, c⟩ := z
  rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨t, j, ht, rfl⟩
  · obtain ⟨a, v, -, -, ha⟩ := hψ.exists_base
    obtain ⟨-, h₀, h₁⟩ := ha q
    exact iff_of_false (h₁ ▸ h.range_eq.le (mem_range_self _)) fun h => h rfl
  · obtain ⟨z, -, hz⟩ := hψ.exists_apply_eq q ht j
    exact iff_of_true ⟨z, hz⟩ (mt OpenCone.mk_eq_apex_iff.1 ht.ne')

/-- The changes between the charts of an open mapping cylinder are `C^n` along the cone-locus. -/
theorem IsSheetChart.conicallyContDiffAlong [FiniteDimensional ℝ V']
    (h : IsOpenCylinder X₀ X₁ U p i₀ i₁) (hU : ∃ O, IsOpen O ∧ X₁ ∩ O = U)
    (hp : ContDiffOn ℝ ∞ p U) {m k k' : ℕ}
    {ψ : EuclideanSpace ℝ (Fin m) × OpenCone (Fin k) → S} (hψ : IsSheetChart U A i₀ i₁ ψ)
    {ψ' : EuclideanSpace ℝ (Fin m) × OpenCone (Fin k') → S} (hψ' : IsSheetChart U A i₀ i₁ ψ')
    {g : EuclideanSpace ℝ (Fin m) × OpenCone (Fin k) → EuclideanSpace ℝ (Fin m) × OpenCone (Fin k')}
    (hg : ∀ z, ψ z ∈ range ψ' → ψ' (g z) = ψ z) (n : ℕ) :
    ConicallyContDiffAlong n (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m))
      {z | ψ z ∈ range ψ'} g := by
  obtain ⟨Φ, hΦ₀, hΦ₁⟩ := h.exists_apply_eq
  obtain ⟨D, hD, -⟩ := hψ.exists_hasRadialDeriv h hU hp hΦ₀ hΦ₁
  obtain ⟨D', hD', hfin⟩ := hψ'.exists_hasRadialDeriv h hU hp hΦ₀ hΦ₁
  have hr := hψ'.apply_mem_range_iff h
  obtain ⟨a, v, ha, -, hav⟩ := hψ.exists_base
  obtain ⟨a', v', ha', hv', hav'⟩ := hψ'.exists_base
  have hbase (q) (hq : ψ (q, OpenCone.apex) ∈ range ψ') : ∃ q', a' q' = a q ∧
      g (q, OpenCone.apex) = (q', OpenCone.apex) := by
    have h₁ : g (q, OpenCone.apex) = ((g (q, OpenCone.apex)).1, OpenCone.apex) :=
      Prod.ext rfl <| not_not.1 fun h₁ => (hψ.apply_mem_range_iff h _).1 (hg _ hq ▸ (hr _).2 h₁) rfl
    obtain ⟨-, h₂, h₃⟩ := hav q
    obtain ⟨-, h₄, h₅⟩ := hav' (g (q, OpenCone.apex)).1
    exact ⟨_, congrArg Subtype.val (h.injective (h₅.symm.trans
      ((congrArg ψ' h₁).symm.trans ((hg _ hq).trans h₃)))), h₁⟩
  have hψc := hψ.isOpenEmbedding.continuous
  refine .of_hasRadialDeriv (hψ'.isOpenEmbedding.isOpen_range.preimage hψc) isOpen_univ
    (fun x _ => (hD x trivial).mono_left (nhdsWithin_mono _ (quotientDomain_mono (subset_univ _))))
      hD' (fun q _ => hfin q) (hψ'.isOpenEmbedding.isInducing.continuousOn_iff.2
        (hψc.continuousOn.congr hg)) (mapsTo_univ _ _) (fun x hx => congrArg Φ (hg x hx))
          (f := v' ∘ a) (hv'.comp ha.contDiffOn fun q hq => ?_) (fun q hq => ?_) n
  · obtain ⟨q', h, -⟩ := hbase q hq
    exact ⟨q', h⟩
  · obtain ⟨q', h, h'⟩ := hbase q hq
    rw [h', Function.comp_apply, ← h, (hav' q').1]

/-- Off the cone-locus a chart is one of `X₁ × (0, 1)`, off the walls. -/
theorem IsSheetChart.isChartNear (h : IsOpenCylinder X₀ X₁ U p i₀ i₁)
    {W : Set (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ))} {hW : IsClosed W} (hWA : W = {z | z.1.1 ∈ A})
    {s : ConicallySmoothStructure (StratifiedSpace.withWalls hW)} (hs : wallCharts hW ⊆ s.charts)
    {m k : ℕ} {ψ : EuclideanSpace ℝ (Fin m) × OpenCone (Fin k) → S}
    (hψ : IsSheetChart U A i₀ i₁ ψ) {z : EuclideanSpace ℝ (Fin m) × OpenCone (Fin k)}
    (hz : z.2 ≠ OpenCone.apex) :
    IsChartNear (Y := ⟨_, s⟩) i₁ (finiteSet (Fin k)).str ψ z := by
  obtain ⟨hψo, -, b, r, w, hbr, -, -, hw, hb⟩ := hψ
  choose hwb hbA hb₁ hψ₁ using hb
  obtain ⟨q, c⟩ := z
  obtain ⟨t, j, ht, rfl⟩ := (OpenCone.eq_apex_or_eq_mk c).resolve_left hz
  -- the half-line over the point `j`
  let η : BasicChart ConicallySmoothStructure (finiteStratifiedSpace (Fin k)) :=
    BasicChart.mapStr (fun _ => ConicalLevel.toStructure 1) (pointChart j)
  have hη : η ∈ (finiteSet (Fin k)).charts :=
    mem_image_of_mem _ ((exists_finiteSet (Fin k)).choose_spec ⟨j, rfl⟩)
  have hσ := (finiteSet (Fin k)).str.isSmoothOpenEmbedding_coneChart
    (E := EuclideanSpace ℝ (Fin m)) hη
  have : IsEmpty η.link.carrier := inferInstanceAs (IsEmpty PEmpty)
  let e : (EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin 0)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (m + 1)) := .ofFinrankEq (by simp)
  have hq : η.coneChart _ ((q, Real.log t, 0), OpenCone.apex) = (q, OpenCone.mk t j) := by
    show (q, OpenCone.mk (Real.exp (Real.log t)).toNNReal j) = _
    rw [Real.exp_log (NNReal.coe_pos.2 ht), Real.toNNReal_coe]
  rw [← hq]
  refine (isChartNear_comp_iff hσ).1 ?_
  -- the chart of `X₁ × (0, 1)`
  let f (x : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin m) × ℝ :=
    ((e.symm x).1, Real.exp (e.symm x).2.1)
  have hf : ContDiff ℝ ∞ f := by fun_prop
  have hf₀ (x) : 0 < (f x).2 := Real.exp_pos _
  let χ (x : EuclideanSpace ℝ (Fin (m + 1)) × OpenCone (∅ : Set ℤˣ)) :
    (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ)) := ⟨_, hb₁ j (f x.1) (hf₀ x.1)⟩
  have hχ : (⟨m + 1, finiteStratifiedSpace (∅ : Set ℤˣ), (finiteSet (∅ : Set ℤˣ)).str, χ⟩ :
      BasicChart ConicallySmoothStructure (StratifiedSpace.withWalls hW)) ∈ wallCharts hW := by
    refine ⟨m + 1, ∅, χ, rfl, ?_, ⟨⟨fun y => (b j (f y.1), (f y.1).2 * r j (f y.1)), ?_,
      fun x => rfl⟩, fun y => (e ((w j y).1, Real.log (w j y).2, 0), 0), ?_, fun x => ?_⟩,
        .inr ⟨rfl, fun x hx => hbA j _ (hf₀ x.1) (hWA.le hx)⟩⟩
    · refine .of_comp _ h.isOpenEmbedding ?_
      have hχψ : i₁ ∘ χ = ψ ∘ η.coneChart _ ∘ ((Homeomorph.prodUnique _ _).trans
          (e.symm.toHomeomorph.trans (Homeomorph.prodUnique _ _).symm)) :=
        funext fun x => (hψ₁ j (f x.1) (hf₀ x.1)).symm
      exact hχψ ▸ hψo.comp (hσ.1.comp (Homeomorph.isOpenEmbedding _))
    · have hf₁ := hf.comp (contDiff_fst (F := ℝ))
      exact (((hbr j).1.comp_contDiff hf₁ fun y => (hf₀ y.1).le).prodMk
        (hf₁.snd.mul ((hbr j).2.comp_contDiff hf₁ fun y => (hf₀ y.1).le))).contDiffOn
    · have hw' := (hw j).mono (t := range fun x => (χ x).1) <| by
        rintro _ ⟨x, rfl⟩
        exact ⟨f x.1, hf₀ x.1, rfl⟩
      refine (e.contDiff.comp_contDiffOn (hw'.fst.prodMk ((hw'.snd.log ?_).prodMk
        contDiffOn_const))).prodMk contDiffOn_const
      rintro _ ⟨x, rfl⟩
      exact (hwb j (f x.1) (hf₀ x.1)).symm ▸ (hf₀ x.1).ne'
    · have hx : e ((f x.1).1, Real.log (f x.1).2, 0) = x.1 := by
        simp only [f, Real.log_exp]
        rw [Subsingleton.elim 0 (e.symm x.1).2.2]
        exact e.apply_symm_apply x.1
      exact Prod.ext ((congrArg (fun y => e (y.1, Real.log y.2, 0)) (hwb j _ (hf₀ x.1))).trans hx)
        (OpenCone.isLinear_height.map_apex.symm.trans (congrArg _ (Subsingleton.elim _ x.2)))
  refine ⟨_, hs hχ, univ, fun y => (e y.1, OpenCone.apex), fun y => (e.symm y.1, OpenCone.apex),
    isOpen_univ, trivial, smoothOn_of_contDiffOn _ _ isOpen_univ e.contDiff.contDiffOn,
      (smoothOn_of_contDiffOn _ _ isOpen_univ e.symm.contDiff.contDiffOn).mono (subset_univ _),
        fun y _ => ⟨(hψ₁ j _ (hf₀ _)).symm.trans ?_, Prod.ext (e.symm_apply_apply _)
          (Subsingleton.elim _ _)⟩⟩
  exact congrArg (fun x => ψ (x.1, OpenCone.mk (Real.exp x.2.1).toNNReal j)) (e.symm_apply_apply _)

/-- A point of `X₀` over which the map is a finite covering has a chart. -/
theorem IsEvenAt.exists_isSheetChart (h : IsOpenCylinder X₀ X₁ U p i₀ i₁)
    (hU : ∃ O, IsOpen O ∧ X₁ ∩ O = U) (hUA : Disjoint U A) (hp : ContDiffOn ℝ ∞ p U)
    (hpX : MapsTo p U X₀) {m : ℕ} {x : X₀} (hx : IsEvenAt m X₀ U p x) :
    ∃ (k : ℕ) (ψ : EuclideanSpace ℝ (Fin m) × OpenCone (Fin k) → S),
      IsSheetChart U A i₀ i₁ ψ ∧ i₀ x ∈ range ψ := by
  obtain ⟨a, v, k, σ, ha, hv, hva, ⟨O, hO, hOa⟩, ⟨q₀, hq₀⟩, hσ, hσi, hσU⟩ := hx
  obtain ⟨O₁, hO₁, rfl⟩ := hU
  have ha₀ (q) : a q ∈ X₀ := (hOa.ge ⟨q, rfl⟩).1
  have hσ₁ (j q) : σ j q ∈ X₁ ∩ O₁ ∧ p (σ j q) = a q := (hσU _ _).2 ⟨j, rfl⟩
  have hX₁ (j q) (t : ℝ) (ht : 0 < t) : (σ j q, t * (1 + t)⁻¹) ∈ X₁ ×ˢ Ioo (0 : ℝ) 1 := by
    refine ⟨(hσ₁ j q).1.1, by positivity, ?_⟩
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    exact lt_one_add t
  obtain ⟨ψ, hψ₀, hψ₁⟩ : ∃ ψ : EuclideanSpace ℝ (Fin m) × OpenCone (Fin k) → S,
      (∀ q, ψ (q, OpenCone.apex) = i₀ ⟨a q, ha₀ q⟩) ∧ ∀ j q (t : ℝ≥0) (ht : 0 < (t : ℝ)),
        ψ (q, OpenCone.mk t j) = i₁ ⟨_, hX₁ j q t ht⟩ := by
    classical
    refine ⟨fun z => Quotient.lift (s := openConeSetoid (Fin k)) (Sum.elim
      (fun _ => i₀ ⟨a z.1, ha₀ z.1⟩) fun y => if h : 0 < (y.1 : ℝ) then i₁ ⟨_, hX₁ y.2 z.1 y.1 h⟩
        else i₀ ⟨a z.1, ha₀ z.1⟩) (fun y y' h => ?_) z.2, fun q => rfl, fun j q t ht => dif_pos ht⟩
    rcases h with rfl | ⟨h, h'⟩
    · rfl
    · rcases y with _ | y <;> rcases y' with _ | y' <;> simp_all
  have hl (t : ℝ) (ht : 0 < t) : t * (1 + t)⁻¹ / (1 - t * (1 + t)⁻¹) = t := by
    have : 1 + t ≠ 0 := by positivity
    field_simp
    ring
  have hl' (t : ℝ) (ht : t < 1) : t / (1 - t) * (1 + t / (1 - t))⁻¹ = t := by
    have := sub_pos.2 ht
    field_simp
    ring
  refine ⟨k, ψ, h.isSheetChart hp.continuousOn (a₀ := a) (v₀ := v) (a := fun j z => σ j z.1)
    (b := fun _ z => (1 + z.2)⁻¹) (v := fun _ y => (v (p y.1), y.2 / (1 - y.2))) ha hv ⟨O, hO, hOa⟩
      (fun q => ⟨hva q, ha₀ q, hψ₀ q⟩) (fun j => ⟨((hσ j).comp contDiff_fst).contDiffOn, ?_⟩)
        (fun j => ?_) (fun j => ?_) (fun j z hz => ⟨Prod.ext ((congrArg v (hσ₁ j z.1).2).trans
          (hva _)) (hl z.2 hz), hUA.notMem_of_mem_left (hσ₁ j z.1).1, hX₁ j z.1 z.2 hz, ?_⟩)
            (fun j z _ => (hσ₁ j z.1).1) (fun j q => ⟨(hσ₁ j q).2, by simp⟩)
              (fun i j z z' _ _ h => ?_) fun q N hN => ?_, (q₀, OpenCone.apex),
                (hψ₀ q₀).trans (congrArg i₀ (Subtype.ext hq₀))⟩
  · exact (contDiff_const.add contDiff_snd).contDiffOn.inv fun z (hz : 0 ≤ z.2) => by positivity
  · refine (hv.comp (hp.comp contDiff_fst.contDiffOn ?_) ?_).prodMk (contDiff_snd.contDiffOn.div
      (contDiff_const.sub contDiff_snd).contDiffOn ?_)
    · rintro _ ⟨z, -, rfl⟩
      exact (hσ₁ j z.1).1
    · rintro _ ⟨z, -, rfl⟩
      exact ⟨z.1, (hσ₁ j z.1).2.symm⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact (sub_pos.2 (hX₁ j z.1 z.2 hz).2.2).ne'
  · -- the sheet is the part of `U` over the image of `a` where the other sheets are elsewhere
    obtain ⟨O₂, hO₂, hO₂U⟩ := continuousOn_iff'.1 hp.continuousOn O hO
    have hvp : ContinuousOn (fun y i => σ i (v (p y)) - y) (O₂ ∩ (X₁ ∩ O₁)) := by
      refine continuousOn_pi.2 fun i => ((hσ i).continuous.comp_continuousOn (hv.continuousOn.comp
        (hp.continuousOn.mono inter_subset_right) fun y hy => ?_)).sub continuousOn_id
      exact hOa.le ⟨hpX hy.2, (hO₂U.ge hy).1⟩
    obtain ⟨O₃, hO₃, hO₃U⟩ := continuousOn_iff'.1 hvp {w | ∀ i, i ≠ j → w i ≠ 0} <| by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
        isOpen_ne.preimage (continuous_apply i)
    refine ⟨(O₁ ∩ O₂ ∩ O₃) ×ˢ univ, ((hO₁.inter hO₂).inter hO₃).prod isOpen_univ,
      Subset.antisymm ?_ ?_⟩
    · rintro ⟨y, t⟩ ⟨⟨hy, ht⟩, ⟨⟨hy₁, hy₂⟩, hy₃⟩, -⟩
      obtain ⟨q, hq⟩ := hOa.le ⟨hpX ⟨hy, hy₁⟩, (hO₂U.ge ⟨hy₂, hy, hy₁⟩).1⟩
      obtain ⟨i, hi⟩ := (hσU y q).1 ⟨⟨hy, hy₁⟩, hq.symm⟩
      obtain rfl : i = j := by_contra fun hij => (hO₃U.ge ⟨hy₃, hy₂, hy, hy₁⟩).1 i hij <| by
        simp only [← hq, hva, hi, sub_self]
      exact ⟨(q, t / (1 - t)), div_pos ht.1 (sub_pos.2 ht.2), Prod.ext hi (hl' t ht.2)⟩
    · rintro _ ⟨⟨q, t⟩, ht, rfl⟩
      have hq := (hO₂U.le ⟨mem_preimage.2 ((hσ₁ j q).2 ▸ (hOa.ge ⟨q, rfl⟩).2), (hσ₁ j q).1⟩).1
      refine ⟨hX₁ j q t ht, ⟨⟨(hσ₁ j q).1.2, hq⟩, (hO₃U.le ⟨fun i hij h => hij (hσi q ?_), hq,
        (hσ₁ j q).1⟩).1⟩, trivial⟩
      simpa only [(hσ₁ j q).2, hva, sub_eq_zero] using h
  · rw [Real.toNNReal_of_nonneg hz.le]
    exact hψ₁ j z.1 ⟨z.2, hz.le⟩ hz
  · have hz : z.1 = z'.1 := (hva _).symm.trans ((congrArg v ((hσ₁ i z.1).2.symm.trans
      ((congrArg p h).trans (hσ₁ j z'.1).2))).trans (hva _))
    exact hσi z.1 (h.trans (congrArg (σ j) hz.symm))
  · have hG : Tendsto (fun y : V' × ℝ => (v y.1, y.2 / (1 - y.2))) (𝓝[range a] (a q) ×ˢ 𝓝 0)
        (𝓝 (q, 0)) := by
      have h₁ := (hv.continuousOn _ ⟨q, rfl⟩).tendsto.comp
        (tendsto_fst (f := 𝓝[range a] (a q)) (g := 𝓝 (0 : ℝ)))
      have h₂ := (continuousAt_id.div (continuousAt_const.sub continuousAt_id)
        (by norm_num : (1 : ℝ) - id 0 ≠ 0)).tendsto.comp
          (tendsto_snd (f := 𝓝[range a] (a q)) (g := 𝓝 (0 : ℝ)))
      simpa [hva] using h₁.prodMk_nhds h₂
    obtain ⟨B, hB, C, hC, hBC⟩ := mem_prod_iff.1 (hG hN)
    obtain ⟨O₂, hO₂, hO₂B⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hB
    obtain ⟨τ, hτ, hτC⟩ := Metric.mem_nhds_iff.1 hC
    refine ⟨O₂ ∩ O, inter_mem hO₂ (hO.mem_nhds (hOa.ge ⟨q, rfl⟩).2), min τ 1, by positivity,
      fun y hy t hyO ht ht₁ => ?_⟩
    obtain ⟨q', hq'⟩ := hOa.le ⟨hpX hy, hyO.2⟩
    obtain ⟨j, hj⟩ := (hσU y q').1 ⟨hy, hq'.symm⟩
    have ht₂ := sub_pos.2 (ht₁.trans_le (min_le_right _ _))
    refine ⟨j, (q', t / (1 - t)), ?_, div_pos ht ht₂, Prod.ext hj ?_⟩
    · have h₁ : (p y, t) ∈ B ×ˢ C := ⟨hO₂B ⟨hyO.1, q', hq'⟩, hτC (by
        simpa [abs_of_pos ht] using ht₁.trans_le (min_le_left _ _))⟩
      simpa only [mem_preimage, ← hq', hva] using hBC h₁
    · exact hl' t (sub_pos.1 ht₂)

/-- **Open mapping cylinders of finite coverings are conically smooth.** The charts are those of
`X₁ × (0, 1)` and, at the points of `X₀`, the sheet charts. -/
theorem IsOpenCylinder.exists_structure [FiniteDimensional ℝ V'] {S : StratifiedSpace.{0}}
    (hS : S.HasRank 2) {X₀ : Set V'} {X₁ U A : Set V} {p : V → V'} {i₀ : X₀ → S.carrier}
    {i₁ : (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ)) → S.carrier} (h : IsOpenCylinder X₀ X₁ U p i₀ i₁)
    (hU : ∃ O, IsOpen O ∧ X₁ ∩ O = U) (hUA : Disjoint U A) (hp : ContDiffOn ℝ ∞ p U)
    (hpX : MapsTo p U X₀) {a b c : S.poset} (hac : a < c) (hbc : b < c)
    (h₀ : ∀ x, S.strat (i₀ x) = WithUpper.toUpper a)
    (h₁ : ∀ z, S.strat (i₁ z) = WithUpper.toUpper (open Classical in if z.1.1 ∈ A then b else c))
    {m : ℕ} (hX₀ : ∀ x ∈ X₀, IsEvenAt m X₀ U p x)
    {W : Set (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set (V × ℝ))} (hW : IsClosed W) (hWA : W = {z | z.1.1 ∈ A})
    (hX₁ : ∀ x, ∀ O ∈ 𝓝 x, ∃ φ ∈ wallCharts hW, x ∈ range φ.map ∧ range φ.map ⊆ O) :
    ∃ s : ConicallySmoothStructure S,
      (∀ φ ∈ wallCharts hW, (⟨φ.dim, φ.link, φ.str, i₁ ∘ φ.map⟩ :
        BasicChart ConicallySmoothStructure S) ∈ s.charts) ∧
      ∀ (k : ℕ) (ψ : EuclideanSpace ℝ (Fin m) × OpenCone (Fin k) → S.carrier),
        IsSheetChart U A i₀ i₁ ψ →
          (⟨m, finiteStratifiedSpace (Fin k), (finiteSet (Fin k)).str, ψ⟩ :
            BasicChart ConicallySmoothStructure S) ∈ s.charts := by
  obtain ⟨t, ht, -⟩ := existsUnique_wallCharts_subset hX₁
  let B := Σ k : ℕ, {ψ : EuclideanSpace ℝ (Fin m) × OpenCone (Fin k) → S.carrier //
    IsSheetChart U A i₀ i₁ ψ}
  have (b : B) : CompactSpace (finiteSet (Fin b.1)).carrier := inferInstance
  have hι : IsStratifiedOpenEmbedding (StratifiedSpace.withWalls hW).strat S.strat i₁ := by
    classical
    let base (P : WithUpper Prop) : WithUpper S.poset :=
      WithUpper.toUpper (if WithUpper.ofUpper P then c else b)
    have hmono : Monotone base := fun P Q hPQ => by
      by_cases hQ : WithUpper.ofUpper Q
      · simp only [base, if_pos hQ]
        split_ifs
        exacts [le_rfl, hbc.le]
      · exact (congrArg WithUpper.toUpper ((if_neg (mt hPQ hQ)).trans (if_neg hQ).symm)).le
    refine ⟨h.isOpenEmbedding, ⟨⟨i₁, h.isOpenEmbedding.continuous⟩,
      ⟨base, continuous_of_monotone_of_finite hmono⟩, fun z => (h₁ z).trans ?_⟩, rfl, ?_⟩
    · subst hWA
      by_cases hz : z.1.1 ∈ A <;> simp [base, hz]
    · rintro P - Q - hPQ
      have h₂ := congrArg WithUpper.ofUpper hPQ
      refine propext ⟨fun hP => by_contra fun hQ => hbc.ne' ?_, fun hQ => by_contra fun hP =>
        hbc.ne ?_⟩
      · exact (if_pos hP).symm.trans (h₂.trans (if_neg hQ))
      · exact (if_neg hP).symm.trans (h₂.trans (if_pos hQ))
  have hst (d : B) : ∃ base : C(WithUpper (WithBot PUnit.{1}), WithUpper S.poset),
      InjOn base (range (finiteStratifiedSpace (Fin d.1)).openConeStrat) ∧
        ∀ z ∈ univ, S.strat (d.2.1 z) =
          base ((finiteStratifiedSpace (Fin d.1)).openConeStrat z.2) := by
    let base (P : WithBot PUnit.{1}) : S.poset := (P.map fun _ => c).unbotD a
    have hmono {P Q} (hPQ : P ≤ Q) : base P ≤ base Q := by
      induction P using WithBot.recBotCoe <;> induction Q using WithBot.recBotCoe
      exacts [le_rfl, hac.le, absurd hPQ (WithBot.not_coe_le_bot _), le_rfl]
    have hinj {P Q} (hPQ : base P = base Q) : P = Q := by
      induction P using WithBot.recBotCoe <;> induction Q using WithBot.recBotCoe
      exacts [rfl, absurd hPQ hac.ne, absurd hPQ hac.ne', rfl]
    have : Finite (WithBot PUnit.{1}) := inferInstanceAs (Finite (Option PUnit.{1}))
    refine ⟨⟨fun P => WithUpper.toUpper (base (WithUpper.ofUpper P)),
      continuous_of_monotone_of_finite fun _ _ => hmono⟩, fun _ _ _ _ => hinj, fun ⟨q, x⟩ _ => ?_⟩
    rcases OpenCone.eq_apex_or_eq_mk x with rfl | ⟨r, j, hr, rfl⟩
    · obtain ⟨_, _, -, -, hq⟩ := d.2.2.exists_base
      obtain ⟨-, h₂, h₃⟩ := hq q
      exact (congrArg S.strat h₃).trans (h₀ _)
    · obtain ⟨z, hz, hzq⟩ := d.2.2.exists_apply_eq q hr j
      rw [StratifiedSpace.openConeStrat_mk _ hr.ne', ← hzq, h₁, if_neg hz]
      rfl
  obtain ⟨s, hs, hs'⟩ := ConicallySmoothStructure.exists_extension hS (Y := ⟨_, t⟩)
    (t.2.hasRank.unique (StratifiedSpace.hasRank_withWalls hW)).le hι (B := B) (n := fun _ => m)
    (L := fun b => finiteSet (Fin b.1)) (fun _ =>
      (Nat.cast_lt.2 Nat.one_lt_two : ((1 : ℕ) : ℕ∞) < (2 : ℕ))) (O := fun _ => univ)
    (ψ := fun b => b.2.1) (fun _ => isOpen_univ)
    (fun b => b.2.2.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal) hst
    (fun x hx => by
      obtain ⟨x, rfl⟩ := h.range_eq.ge hx
      obtain ⟨k, ψ, hψ, hψx⟩ := (hX₀ x x.2).exists_isSheetChart h hU hUA hp hpX
      exact ⟨⟨k, ψ, hψ⟩, image_univ.ge hψx⟩)
    (fun b z _ => b.2.2.apply_mem_range_iff h z) (fun b z _ hz => b.2.2.isChartNear h hWA ht hz)
    fun b b' g hg n => (b.2.2.conicallyContDiffAlong h hU hp b'.2.2 (fun z hz =>
      (hg z trivial (image_univ.ge hz)).2) n).mono fun z hz => image_univ.le hz.2
  exact ⟨s, fun φ hφ => hs φ (ht hφ), fun k ψ hψ => hs' ⟨k, ψ, hψ⟩ m (finiteSet (Fin k)) id
    inferInstance (Nat.cast_lt.2 Nat.one_lt_two : ((1 : ℕ) : ℕ∞) < (2 : ℕ)) ⟨.id, smoothOn_id _ _ _, fun g hg => (smoothOn_id _ _ _).congr
      fun x _ => hg x⟩ ⟨.id, ⟨.id _, .id _, fun _ => rfl⟩, rfl, Function.injective_id.injOn⟩
        (subset_univ _)⟩

end Fold

end Topology
