import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.FieldTransfer
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoreShift

/-!
# The collar shift of a field and the field itself

Where a pushed field is, on the subcomplex, a positive multiple of the field next to it, no
nonnegative combination of the two and the scaling field vanishes nearby. So the field is
homotopic to its collar shift, without zeros, off any set outside which this holds and it has no
zero.

## Main results

* `Canon.SmoothTriangulation.exists_isOpen_combination_ne_zero`;
* `Canon.SmoothTriangulation.areHomotopicOn_coreShift`.
-/

noncomputable section

open Set Filter Topology Metric
open scoped Manifold ContDiff

namespace Canon

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M]

/-- The zeros of a continuous family of tangent vectors form a closed set. -/
theorem isClosed_tangentFamily_eq_zero {α : Type*} [TopologicalSpace α] {p : α → M}
    {v : ∀ a, TangentSpace (𝓡 n) (p a)}
    (hv : Continuous fun a => (⟨p a, v a⟩ : TangentBundle (𝓡 n) M)) :
    IsClosed {a | v a = 0} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro a ha
  obtain ⟨hp, hs⟩ := (FiberBundle.continuousAt_totalSpace _ _).1 hv.continuousAt
  set e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _) (p a)
  have ha' : (e ⟨p a, v a⟩).2 ≠ 0 := by
    intro h
    refine ha ((e.linearEquivAt ℝ (p a) (FiberBundle.mem_baseSet_trivializationAt' _)).injective ?_)
    rw [map_zero, Bundle.Trivialization.linearEquivAt_apply]
    exact h
  filter_upwards [hs.eventually_ne ha', hp.preimage_mem_nhds (e.open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' _))] with b hb hb' h0
  refine hb ?_
  rw [show v b = 0 from h0]
  exact (e.linear ℝ hb').map_zero

/-- Fields whose segments avoid zero are homotopic without zeros. -/
theorem areHomotopicOn_of_segment {A : Set M} {u v : ∀ q : M, TangentSpace (𝓡 n) q}
    (hu : Continuous fun q : A => (⟨q, u q⟩ : TangentBundle (𝓡 n) M))
    (hv : Continuous fun q : A => (⟨q, v q⟩ : TangentBundle (𝓡 n) M))
    (h : ∀ q ∈ A, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • u q + s • v q ≠ 0) : AreHomotopicOn A u v := by
  refine ⟨fun s q => (1 - (s : ℝ)) • u q + (s : ℝ) • v q, ?_, fun s q => h q q.2 s s.2,
    fun q => by simp, fun q => by simp⟩
  exact continuous_tangentFamily_add
    (NonsingularVectorField.continuous_smul_family (hu.comp continuous_snd) (by fun_prop))
    (NonsingularVectorField.continuous_smul_family (hv.comp continuous_snd) (by fun_prop))

namespace SmoothTriangulation

variable [Nonempty M] {T' : SmoothTriangulation n M} {D : Finset (Fin T'.numVertices)}
  {W : (Fin T'.numVertices → ℝ) → Fin T'.numVertices → ℝ} {b R : ∀ q : M, TangentSpace (𝓡 n) q}

/-- Where a pushed field without zeros is, on the subcomplex, a positive multiple of the field
`b`, a nonnegative combination of it, `b` and the scaling field vanishes nearby only if the first
two weights are zero. -/
theorem exists_isOpen_combination_ne_zero [T2Space M] (hW : T'.IsParallel W) (hWc : Continuous W)
    {A : Set M} (hA : IsClosed A)
    (hb : Continuous fun q : A => (⟨q, b q⟩ : TangentBundle (𝓡 n) M)) {L : Set M}
    (hL : ∀ q ∈ L, T'.offWeight D q = 0 ∧ T'.pushField W q ≠ 0 ∧
      ∃ κ : ℝ, 0 < κ ∧ b q = κ • T'.pushField W q) :
    ∃ V, IsOpen V ∧ L ⊆ V ∧ ∀ q ∈ V ∩ A, ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ →
      α • T'.pushField W q + β • b q + γ • T'.pushField (scaleOff D) q = 0 → α = 0 ∧ β = 0 := by
  classical
  suffices h : ∀ q₀ ∈ L, ∃ V, IsOpen V ∧ q₀ ∈ V ∧ ∀ q ∈ V ∩ A, ∀ α β γ : ℝ, 0 ≤ α → 0 ≤ β → 0 ≤ γ →
      α • T'.pushField W q + β • b q + γ • T'.pushField (scaleOff D) q = 0 → α = 0 ∧ β = 0 by
    choose V hVo hqV hV using h
    exact ⟨⋃ q₀ : L, V q₀ q₀.2, isOpen_iUnion fun _ => hVo _ _,
      fun q hq => mem_iUnion.2 ⟨⟨q, hq⟩, hqV q hq⟩, fun q hq => by
        obtain ⟨q₀, hq₀⟩ := mem_iUnion.1 hq.1
        exact hV _ _ q ⟨hq₀, hq.2⟩⟩
  intro q₀ hq₀
  obtain ⟨hO, hne, κ, hκ, hbκ⟩ := hL q₀ hq₀
  set y₀ := (T'.homeo.symm q₀).1 with hy₀def
  obtain ⟨t₀, ht₀, hy₀⟩ := mem_iUnion₂.1 (T'.homeo.symm q₀).2
  -- a coordinate that decreases at the point
  obtain ⟨i, hi⟩ : ∃ i, W y₀ i < 0 := by
    by_contra! h
    refine hne ?_
    have h0 : W y₀ = 0 := funext fun v =>
      (Finset.sum_eq_zero_iff_of_nonneg fun v _ => h v).1 (hW t₀ ht₀ _ hy₀).1 v (Finset.mem_univ v)
    show mfderivWithin 𝓘(ℝ, Fin T'.numVertices → ℝ) (𝓡 n) T'.extend _ _ (W y₀) = 0
    rw [h0]
    exact map_zero _
  have hiD : i ∉ D := fun hiD => hi.ne ((hW t₀ ht₀ _ hy₀).2 i
    ((Finset.sum_eq_zero_iff_of_nonneg fun v _ => hy₀.1.1 v).1 hO i hiD))
  -- parallel vectors that do not increase that coordinate, paired with a weight for `b`
  let P : Finset (Fin T'.numVertices) →
      Set ((Fin T'.numVertices → ℝ) × (Fin T'.numVertices → ℝ) × ℝ) :=
    fun t => (closedSimplex t ∩ T'.extend ⁻¹' A) ×ˢ
      {w | w ∈ sphere 0 1 ∧ ∑ v, w.1 v = 0 ∧ (∀ v ∉ t, w.1 v = 0) ∧ w.1 i ≤ 0 ∧ 0 ≤ w.2}
  let Φ : ∀ t, P t → TangentBundle (𝓡 n) M := fun t z =>
    ⟨T'.extend z.1.1, mfderivWithin 𝓘(ℝ, Fin T'.numVertices → ℝ) (𝓡 n) T'.extend (closedSimplex t)
      z.1.1 z.1.2.1 + z.1.2.2 • b (T'.extend z.1.1)⟩
  let bad : Finset (Fin T'.numVertices) → Set M := fun t =>
    (fun z => T'.extend z.1) '' (Subtype.val '' {z : P t | (Φ t z).2 = 0})
  have hbad : ∀ t ∈ T'.complex.faces, IsClosed (bad t) := fun t ht => by
    have hP : IsCompact (P t) := by
      refine ((isCompact_stdSimplex ℝ _).of_isClosed_subset
        ((T'.contMDiffOn t ht).continuousOn.preimage_isClosed_of_isClosed
          (isClosed_closedSimplex t) hA) fun x hx => hx.1.1).prod ?_
      refine (isCompact_sphere 0 1).of_isClosed_subset ?_ fun w hw => hw.1
      simp only [Set.ofPred_and, ofPred_forall]
      exact isClosed_sphere.inter ((isClosed_eq (by fun_prop) continuous_const).inter
        ((isClosed_iInter fun v => isClosed_iInter fun _ =>
          isClosed_eq (by fun_prop) continuous_const).inter
        ((isClosed_le (by fun_prop) continuous_const).inter
          (isClosed_le continuous_const (by fun_prop)))))
    have := isCompact_iff_compactSpace.1 hP
    have hext : ContinuousOn T'.extend (closedSimplex t) := (T'.contMDiffOn t ht).continuousOn
    have hp : Continuous fun z : P t => T'.extend z.1.1 :=
      hext.comp_continuous (continuous_fst.comp continuous_subtype_val) fun z => z.2.1.1
    have hΦ : Continuous (Φ t) := continuous_tangentFamily_add
      (continuousOn_univ.1 (continuousOn_mfderivWithin_closedSimplex_apply (T'.contMDiffOn t ht)
        (g := fun z : P t => z.1.1) (W := fun z : P t => z.1.2.1)
        (Continuous.continuousOn (by fun_prop)) (fun z _ => z.2.1.1)
        (Continuous.continuousOn (by fun_prop)) (fun z _ => z.2.2.2.1) fun z _ => z.2.2.2.2.1))
      (NonsingularVectorField.continuous_smul_family
        (hb.comp (hp.subtype_mk fun z => z.2.1.2)) (by fun_prop))
    refine IsCompact.isClosed (IsCompact.image_of_continuousOn
      ((isClosed_tangentFamily_eq_zero hΦ).isCompact.image continuous_subtype_val)
      (hext.comp continuous_fst.continuousOn ?_))
    rintro _ ⟨z, -, rfl⟩
    exact z.2.1.1
  have hq₀bad : ∀ t ∈ T'.complex.faces, q₀ ∉ bad t := by
    rintro t ht ⟨_, ⟨⟨⟨y, w, s⟩, ⟨hy, hyA⟩, hw1, hw0, hwt, hwi, hs⟩, hz, rfl⟩, hyq⟩
    have hymem : y ∈ geometricRealization T'.complex := mem_iUnion₂.2 ⟨t, ht, hy⟩
    have hyy : (T'.homeo.symm q₀).1 = y := by
      rw [← hyq]
      show (T'.homeo.symm (T'.extend (⟨y, hymem⟩ : geometricRealization T'.complex).1)).1 = y
      rw [T'.extend_apply, T'.homeo.symm_apply_apply]
    have hWt := hW t ht y hy
    have hbq : b (T'.extend y) = κ • mfderivWithin 𝓘(ℝ, Fin T'.numVertices → ℝ) (𝓡 n) T'.extend
        (closedSimplex t) y (W y) := by
      have e := hbκ
      rw [← hyq] at e
      rw [e]
      congr 1
      show T'.pushField W (T'.extend (⟨y, hymem⟩ : geometricRealization T'.complex).1) = _
      rw [T'.extend_apply]
      exact pushField_homeo hW ht _ hy
    have hz' : mfderivWithin 𝓘(ℝ, Fin T'.numVertices → ℝ) (𝓡 n) T'.extend (closedSimplex t) y
        (w + (s * κ) • W y) = 0 := by
      simp only [Φ, mem_ofPred_eq, hbq, smul_smul] at hz
      exact (map_add _ _ _).trans (((congrArg _ (map_smul _ _ _))).trans hz)
    have h0 := T'.injective_mfderivWithin t ht y hy _ (by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hw0, hWt.1, mul_zero, add_zero])
      (fun v hv => by simp [show w v = 0 from hwt v hv, hWt.2 v (hy.2 v hv)]) hz'
    have hwi' : w i + s * κ * W y i = 0 := congrFun h0 i
    rw [← hyy, ← hy₀def] at hwi'
    have hs0 : s = 0 := by
      refine le_antisymm (not_lt.1 fun hs' => ?_) hs
      nlinarith [mul_pos (mul_pos hs' hκ) (neg_pos.2 hi)]
    have hw : w = 0 := by simpa [hs0] using h0
    rw [hw, hs0] at hw1
    simp at hw1
  have hY : Continuous fun q => (T'.homeo.symm q).1 := by fun_prop
  refine ⟨{q | W (T'.homeo.symm q).1 i < 0} ∩
      ⋂ t : {t // t ∈ T'.complex.faces}, (bad t.1)ᶜ, ?_, ⟨hi, mem_iInter.2 fun t => hq₀bad _ t.2⟩,
    fun q ⟨⟨hqi, hqb⟩, hqA⟩ α β γ hα hβ hγ h0 => ?_⟩
  · exact (isOpen_lt ((continuous_apply i).comp (hWc.comp hY)) continuous_const).inter
      (isOpen_iInter_of_finite fun t => (hbad _ t.2).isOpen_compl)
  obtain ⟨t, ht, hy⟩ := mem_iUnion₂.1 (T'.homeo.symm q).2
  set y := (T'.homeo.symm q).1 with hydef
  set w := α • W y + γ • scaleOff D y with hwdef
  have hcomb : T'.IsParallel fun y => α • W y + γ • scaleOff D y :=
    hW.combination (isParallel_scaleOff D) _ _
  obtain ⟨hw0, hwt⟩ := hcomb t ht y hy
  have hS : scaleOff D y i ≤ 0 := by
    rw [scaleOff, if_neg hiD]
    exact neg_nonpos.2 (mul_nonneg (hy.1.1 i) (Finset.sum_nonneg fun v _ => hy.1.1 v))
  have hwi : w i ≤ 0 := by
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hα hqi.le)
      (mul_nonpos_of_nonneg_of_nonpos hγ hS)
  have hqy : T'.extend y = q := by
    rw [hydef, T'.extend_apply, T'.homeo.apply_symm_apply]
  have heq : mfderivWithin 𝓘(ℝ, Fin T'.numVertices → ℝ) (𝓡 n) T'.extend (closedSimplex t) y w +
      β • b (T'.extend y) = 0 := by
    have e := pushField_homeo hcomb ht _ hy
    rw [T'.homeo.apply_symm_apply, pushField_combination] at e
    have key : ∀ (x : M), x = q → ∀ u : TangentSpace (𝓡 n) x,
        u = α • T'.pushField W x + γ • T'.pushField (scaleOff D) x → u + β • b x = 0 := by
      rintro x rfl u rfl
      rw [add_right_comm]
      exact h0
    refine key _ hqy _ (Eq.trans ?_ (show α • T'.pushField W q + γ • T'.pushField (scaleOff D) q = _
      from hqy.symm ▸ rfl))
    exact e.symm
  by_cases hwz : w = 0 ∧ β = 0
  · refine ⟨?_, hwz.2⟩
    have hsum : α * W y i + γ * scaleOff D y i = 0 := congrFun hwz.1 i
    by_contra hα0
    nlinarith [mul_pos (hα.lt_of_ne' hα0) (neg_pos.2 hqi), mul_nonpos_of_nonneg_of_nonpos hγ hS]
  · exfalso
    have hN : 0 < ‖(w, β)‖ := norm_pos_iff.2 fun h => hwz (Prod.mk_eq_zero.1 h)
    have hmem : (y, ‖(w, β)‖⁻¹ • (w, β)) ∈ P t := by
      refine ⟨⟨hy, show T'.extend y ∈ A from hqy.symm ▸ hqA⟩, ?_, ?_, fun v hv => ?_, ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hN.ne']
      · show ∑ v, ‖(w, β)‖⁻¹ * w v = 0
        rw [← Finset.mul_sum, show ∑ v, w v = 0 from hw0, mul_zero]
      · show ‖(w, β)‖⁻¹ * w v = 0
        rw [show w v = 0 from hwt v (hy.2 v hv), mul_zero]
      · exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hN.le) hwi
      · exact mul_nonneg (inv_nonneg.2 hN.le) hβ
    refine mem_iInter.1 hqb ⟨t, ht⟩ ⟨_, ⟨⟨_, hmem⟩, ?_, rfl⟩, hqy⟩
    show mfderivWithin 𝓘(ℝ, Fin T'.numVertices → ℝ) (𝓡 n) T'.extend (closedSimplex t) y
      (‖(w, β)‖⁻¹ • w) + (‖(w, β)‖⁻¹ * β) • b (T'.extend y) = 0
    refine (congrArg (· + _) (map_smul _ _ _)).trans ?_
    rw [mul_smul, ← smul_add, heq, smul_zero]

/-- On a set the collar shift, with a width that varies, is continuous where the field next to
the subcomplex is continuous and the second field is so off the subcomplex. -/
theorem continuous_coreShift_subtype {A : Set M} {X : ∀ q : M, TangentSpace (𝓡 n) q}
    (hb : Continuous fun q : A => (⟨q, b q⟩ : TangentBundle (𝓡 n) M))
    (hR : Continuous fun q : ↥(A ∩ {q | 0 < T'.offWeight D q}) =>
      (⟨q, R q⟩ : TangentBundle (𝓡 n) M))
    (hX : Continuous fun q : A => (⟨q, X q⟩ : TangentBundle (𝓡 n) M))
    (hS : Continuous fun q : A => (⟨q, T'.pushField (scaleOff D) q⟩ : TangentBundle (𝓡 n) M))
    {α : Type*} [TopologicalSpace α] {p : α → A} (hp : Continuous p) {e : α → ℝ}
    (he : Continuous e) (he0 : ∀ a, 0 < e a) :
    Continuous fun a => (⟨p a, T'.coreShift D (e a) b R X (p a)⟩ : TangentBundle (𝓡 n) M) := by
  have hO : Continuous fun a => T'.offWeight D (p a : M) :=
    (continuous_offWeight D).comp (continuous_subtype_val.comp hp)
  refine continuous_iff_continuousAt.2 fun a => ?_
  rcases lt_or_ge (T'.offWeight D (p a : M)) (e a) with hlt | hge
  · refine (hb.comp hp).continuousAt.congr ?_
    filter_upwards [(isOpen_lt hO he).mem_nhds (x := a) hlt] with x hx
    exact Bundle.TotalSpace.ext rfl (heq_of_eq (coreShift_of_le (he0 x) (le_of_lt hx)).symm)
  set U := {a | 0 < T'.offWeight D (p a : M)}
  have hi : IsOpenEmbedding (Subtype.val : U → α) :=
    (isOpen_lt continuous_const hO).isOpenEmbedding_subtypeVal
  refine (hi.continuousAt_iff (x := ⟨a, (he0 a).trans_le hge⟩)).1 (Continuous.continuousAt ?_)
  have hp' : Continuous fun x : U => p x.1 := hp.comp continuous_subtype_val
  have hc : ∀ k : ℕ, Continuous fun x : U =>
      (projIcc 0 1 zero_le_one (T'.offWeight D (p x.1 : M) / e x.1 - k) : ℝ) := fun k =>
    continuous_subtype_val.comp (continuous_projIcc.comp
      (((hO.comp continuous_subtype_val).div (he.comp continuous_subtype_val)
        fun x => (he0 x.1).ne').sub continuous_const))
  have hR' := hR.comp ((continuous_subtype_val.comp hp').subtype_mk
    (p := fun q => q ∈ A ∩ {q | 0 < T'.offWeight D q}) fun x : U => ⟨(p x.1).2, x.2⟩)
  exact continuous_tangentFamily_add
    (NonsingularVectorField.continuous_smul_family (continuous_tangentFamily_add
      (NonsingularVectorField.continuous_smul_family (continuous_tangentFamily_add
          (NonsingularVectorField.continuous_smul_family (hb.comp hp')
            (continuous_const.sub (hc 1)))
          (NonsingularVectorField.continuous_smul_family hR' (hc 1)))
        (continuous_const.sub (hc 2)))
      (NonsingularVectorField.continuous_smul_family (hS.comp hp') (hc 2)))
      (continuous_const.sub (hc 3)))
    (NonsingularVectorField.continuous_smul_family (hX.comp hp') (hc 3))

/-- On a closed set where a pushed field has no zero and is, on the subcomplex, a positive multiple
of the field `b`, it is homotopic without zeros to its collar shift, when near the subcomplex the
scaling field and the pushed field, and neighbouring fields of the collar, have no zero on their
segments and arbitrarily near it no convex combination of the fields of the collar vanishes. -/
theorem areHomotopicOn_coreShift [T2Space M] [IsManifold (𝓡 n) ∞ M] [CompactSpace M]
    (hW : T'.IsParallel W) (hWc : Continuous W) {e : ℝ} (he : 0 < e) {A : Set M} (hA : IsClosed A)
    (hb : Continuous fun q : A => (⟨q, b q⟩ : TangentBundle (𝓡 n) M))
    (hR : Continuous fun q : ↥(A ∩ {q | 0 < T'.offWeight D q}) =>
      (⟨q, R q⟩ : TangentBundle (𝓡 n) M))
    (hne : ∀ q ∈ A, T'.pushField W q ≠ 0)
    (hcore : ∀ q ∈ A, T'.offWeight D q = 0 → ∃ κ : ℝ, 0 < κ ∧ b q = κ • T'.pushField W q)
    (hSX : ∀ q ∈ A, 0 < T'.offWeight D q → T'.offWeight D q < 4 * e → ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • T'.pushField (scaleOff D) q + s • T'.pushField W q ≠ 0)
    (hbR : ∀ q ∈ A, 0 < T'.offWeight D q → T'.offWeight D q < 4 * e → ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • b q + s • R q ≠ 0)
    (hRS : ∀ q ∈ A, 0 < T'.offWeight D q → T'.offWeight D q < 4 * e → ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • R q + s • T'.pushField (scaleOff D) q ≠ 0)
    (hcollar : ∃ δ > 0, ∀ q ∈ A, 0 < T'.offWeight D q → T'.offWeight D q < δ →
      ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
        (1 - s) • ((1 - r) • b q + r • R q) + s • T'.pushField (scaleOff D) q ≠ 0) :
    AreHomotopicOn A (T'.pushField W) (T'.coreShift D e b R (T'.pushField W)) := by
  set O := T'.offWeight D
  set S := T'.pushField (scaleOff D)
  set X := T'.pushField W
  have hO : ∀ q, 0 ≤ O q := fun q => Finset.sum_nonneg fun v _ => by
    obtain ⟨t, -, hy⟩ := mem_iUnion₂.1 (T'.homeo.symm q).2
    exact hy.1.1 v
  have hOc : Continuous O := continuous_offWeight D
  have hXc : Continuous fun q : A => (⟨q, X q⟩ : TangentBundle (𝓡 n) M) :=
    continuous_pushField continuous_subtype_val (fun _ => hW) (hWc.comp (by fun_prop))
  have hSc : Continuous fun q : A => (⟨q, S q⟩ : TangentBundle (𝓡 n) M) :=
    continuous_pushField continuous_subtype_val (fun _ => isParallel_scaleOff D)
      ((continuous_scaleOff D).comp (by fun_prop))
  -- the statement at a small width, where all combinations are known; then the width grows
  obtain ⟨δ, hδ, hbRS'⟩ := hcollar
  set e₁ := min e (δ / 4)
  have he₁ : 0 < e₁ := lt_min he (by positivity)
  suffices hsmall : AreHomotopicOn A X (T'.coreShift D e₁ b R X) by
    refine hsmall.trans ?_
    let w : unitInterval → ℝ := fun s => (1 - (s : ℝ)) * e₁ + s * e
    have hw : ∀ s, 0 < w s := fun s => by
      nlinarith [s.2.1, s.2.2, mul_nonneg s.2.1 he.le, mul_nonneg (sub_nonneg.2 s.2.2) he₁.le]
    have hwe : ∀ s, w s ≤ e := fun s => by
      nlinarith [mul_le_mul_of_nonneg_left (min_le_left e (δ / 4)) (sub_nonneg.2 s.2.2)]
    refine ⟨fun s q => T'.coreShift D (w s) b R X q, ?_, fun s q => ?_, fun q => by simp [w],
      fun q => by simp [w]⟩
    · exact continuous_coreShift_subtype hb hR hXc hSc continuous_snd (e := fun a => w a.1)
        (by fun_prop) fun a => hw a.1
    show T'.coreShift D (w s) b R X q ≠ 0
    rcases (hO q).eq_or_lt with hz | hpos
    · rw [coreShift_of_le (hw s) (hz.ge.trans (hw s).le)]
      obtain ⟨κ, hκ, hbκ⟩ := hcore q q.2 hz.symm
      rw [hbκ]
      exact smul_ne_zero hκ.ne' (hne q q.2)
    rcases le_or_gt (4 * w s) (O q) with h4 | h4
    · rw [coreShift_of_ge (hw s) h4]
      exact hne q q.2
    have h4' : O q < 4 * e := h4.trans_le (by linarith [hwe s])
    exact coreShift_ne_zero (hw s) (hbR q q.2 hpos h4') (hRS q q.2 hpos h4')
      (hSX q q.2 hpos h4')
  have he₁e : 4 * e₁ ≤ 4 * e := by linarith [min_le_left e (δ / 4)]
  have hbRS : ∀ q ∈ A, 0 < O q → O q < 4 * e₁ → ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • ((1 - r) • b q + r • R q) + s • S q ≠ 0 := fun q hq h0 h4 =>
    hbRS' q hq h0 (h4.trans_le (by linarith [min_le_right e (δ / 4)]))
  replace hSX : ∀ q ∈ A, 0 < O q → O q < 4 * e₁ → ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • S q + s • X q ≠ 0 := fun q hq h0 h4 => hSX q hq h0 (h4.trans_le he₁e)
  clear hbR hRS he₁e hbRS'
  clear_value e₁
  clear he e
  rename' e₁ => e, he₁ => he
  have hbS : ∀ q ∈ A, 0 < O q → O q < 4 * e → ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • b q + s • S q ≠ 0 := fun q hq h0 h4 s hs => by
    simpa using hbRS q hq h0 h4 0 (left_mem_Icc.2 zero_le_one) s hs
  obtain ⟨V, hVo, hLV, hV⟩ := exists_isOpen_combination_ne_zero hW hWc hA hb
    (L := A ∩ {q | O q = 0}) fun q hq => ⟨hq.2, hne q hq.1, hcore q hq.1 hq.2⟩
  obtain ⟨e', he', he'e, he'V⟩ : ∃ e' > 0, 4 * e' ≤ e ∧ ∀ q ∈ A, O q < 4 * e' → q ∈ V := by
    rcases (A \ V).eq_empty_or_nonempty with h | h
    · exact ⟨e / 4, by positivity, by linarith, fun q hq _ => by_contra fun hqV =>
        (h ▸ (⟨hq, hqV⟩ : q ∈ A \ V) : q ∈ (∅ : Set M))⟩
    obtain ⟨q₀, hq₀, hmin⟩ := (hA.sdiff hVo).isCompact.exists_isMinOn h hOc.continuousOn
    have h0 : 0 < O q₀ := (hO q₀).lt_of_ne' fun h0 => hq₀.2 (hLV ⟨hq₀.1, h0⟩)
    refine ⟨min (e / 4) (O q₀ / 4), by positivity, by linarith [min_le_left (e / 4) (O q₀ / 4)],
      fun q hq hlt => by_contra fun hqV => ?_⟩
    have := hmin (⟨hq, hqV⟩ : q ∈ A \ V)
    rw [mem_ofPred_eq] at this
    linarith [min_le_right (e / 4) (O q₀ / 4)]
  let c : ℝ → ℕ → M → ℝ := fun e k q => projIcc 0 1 zero_le_one (O q / e - k)
  have hc : ∀ e k q, c e k q ∈ Icc (0 : ℝ) 1 := fun e k q => Subtype.coe_prop _
  have hcc : ∀ e k, Continuous (c e k) := fun e k => continuous_subtype_val.comp
    (continuous_projIcc.comp ((hOc.div_const e).sub continuous_const))
  have hc0 : ∀ {e : ℝ} {k : ℕ} {q}, 0 < e → O q ≤ k * e → c e k q = 0 := fun he h =>
    projIcc_offWeight_of_le he h
  have hc1 : ∀ {e : ℝ} {k : ℕ} {q}, 0 < e → (k + 1) * e ≤ O q → c e k q = 1 := fun he h =>
    projIcc_offWeight_of_ge he h
  -- the narrow and the wide collar without the second field, and the one between them
  let Y : ℝ → ℝ → ∀ q, TangentSpace (𝓡 n) q := fun e e' q =>
    (1 - c e 3 q) • ((1 - c e' 2 q) • b q + c e' 2 q • S q) + c e 3 q • X q
  have hYc : ∀ e e', Continuous fun q : A => (⟨q, Y e e' q⟩ : TangentBundle (𝓡 n) M) := fun e e' =>
    continuous_tangentFamily_add (NonsingularVectorField.continuous_smul_family
      (continuous_tangentFamily_add
        (NonsingularVectorField.continuous_smul_family hb
          (continuous_const.sub ((hcc e' 2).comp continuous_subtype_val)))
        (NonsingularVectorField.continuous_smul_family hSc
          ((hcc e' 2).comp continuous_subtype_val)))
      (continuous_const.sub ((hcc e 3).comp continuous_subtype_val)))
      (NonsingularVectorField.continuous_smul_family hXc ((hcc e 3).comp continuous_subtype_val))
  have hYX : ∀ {e e' q}, 0 < e → 4 * e ≤ O q → Y e e' q = X q := fun {e e' q} he h => by
    simp [Y, hc1 (k := 3) he (le_trans (by norm_num) h)]
  have hsame : ∀ (u : ℝ) {q : M} (x : TangentSpace (𝓡 n) q), (1 - u) • x + u • x = x :=
    fun u q x => by module
  have step1 : AreHomotopicOn A X (Y e' e') := by
    refine areHomotopicOn_of_segment hXc (hYc _ _) fun q hq s hs h => ?_
    rcases le_or_gt (4 * e') (O q) with hlarge | hsmall
    · rw [hYX he' hlarge, hsame s (X q)] at h
      exact hne q hq h
    have e1 : ((1 - s) + s * c e' 3 q) • X q + (s * (1 - c e' 3 q) * (1 - c e' 2 q)) • b q +
        (s * (1 - c e' 3 q) * c e' 2 q) • S q = 0 := by
      refine Eq.trans ?_ h
      simp only [Y]
      module
    obtain ⟨-, h3, h2⟩ := And.intro hs.1 (And.intro (hc e' 3 q) (hc e' 2 q))
    obtain ⟨hα, hβ⟩ := hV q ⟨he'V q hq hsmall, hq⟩ _ _ _
      (add_nonneg (sub_nonneg.2 hs.2) (mul_nonneg hs.1 h3.1))
      (mul_nonneg (mul_nonneg hs.1 (sub_nonneg.2 h3.2)) (sub_nonneg.2 h2.2))
      (mul_nonneg (mul_nonneg hs.1 (sub_nonneg.2 h3.2)) h2.1) e1
    rw [hα, hβ, zero_smul, zero_smul, zero_add, zero_add] at e1
    have hs1 : s = 1 := by nlinarith [mul_nonneg hs.1 h3.1, hs.2]
    have h31 : c e' 3 q = 0 := by rw [hs1] at hα; linarith
    rw [hs1, h31] at hβ e1
    have h21 : c e' 2 q = 1 := by linarith
    rw [h21, sub_zero, one_mul, one_mul, one_smul] at e1
    have hO0 : 0 < O q := by
      by_contra hO0
      have : c e' 2 q = 0 := hc0 (k := 2) he' (le_trans (not_lt.1 hO0) (by positivity))
      linarith
    exact hbS q hq hO0 (hsmall.trans_le (by linarith)) 1 (right_mem_Icc.2 zero_le_one)
      (by simpa using e1)
  have step2 : AreHomotopicOn A (Y e' e') (Y e e') := by
    refine areHomotopicOn_of_segment (hYc _ _) (hYc _ _) fun q hq s hs h => ?_
    rcases le_or_gt (4 * e) (O q) with hlarge | hsmall
    · rw [hYX he hlarge, hYX he' (by linarith), hsame s (X q)] at h
      exact hne q hq h
    rcases le_or_gt (O q) (3 * e') with hin | hout
    · rw [show Y e' e' q = (1 - c e' 2 q) • b q + c e' 2 q • S q by
          simp [Y, hc0 (k := 3) he' (by simpa using hin)],
        show Y e e' q = (1 - c e' 2 q) • b q + c e' 2 q • S q by
          simp [Y, hc0 (k := 3) he (hin.trans (by push_cast; linarith))],
        hsame s ((1 - c e' 2 q) • b q + c e' 2 q • S q)] at h
      rcases (hO q).eq_or_lt with hz | hpos
      · rw [hc0 (k := 2) he' (by rw [← hz]; positivity), sub_zero, one_smul, zero_smul,
          add_zero] at h
        obtain ⟨κ, hκ, hbκ⟩ := hcore q hq hz.symm
        exact hne q hq ((smul_eq_zero.1 (hbκ.symm.trans h)).resolve_left hκ.ne')
      · exact hbS q hq hpos hsmall _ (hc e' 2 q) h
    · refine hSX q hq ((by positivity : (0 : ℝ) < 3 * e').trans hout) hsmall
        ((1 - s) * c e' 3 q + s * c e 3 q) ⟨?_, ?_⟩ (Eq.trans ?_ h)
      · exact add_nonneg (mul_nonneg (sub_nonneg.2 hs.2) (hc e' 3 q).1)
          (mul_nonneg hs.1 (hc e 3 q).1)
      · nlinarith [mul_le_mul_of_nonneg_left (hc e' 3 q).2 (sub_nonneg.2 hs.2),
          mul_le_mul_of_nonneg_left (hc e 3 q).2 hs.1]
      · simp only [Y, hc1 (k := 2) (e := e') (q := q) he' (le_trans (by norm_num) hout.le),
          sub_self, zero_smul, one_smul, zero_add]
        module
  have step3 : AreHomotopicOn A (Y e e') (Y e e) := by
    refine areHomotopicOn_of_segment (hYc _ _) (hYc _ _) fun q hq s hs h => ?_
    rcases le_or_gt (3 * e) (O q) with hlarge | hsmall
    · rw [show Y e e' q = (1 - c e 3 q) • S q + c e 3 q • X q by
          simp [Y, hc1 (k := 2) (e := e') (q := q) he' (by push_cast; linarith)],
        show Y e e q = (1 - c e 3 q) • S q + c e 3 q • X q by
          simp [Y, hc1 (k := 2) he (le_trans (by norm_num) hlarge)],
        hsame s ((1 - c e 3 q) • S q + c e 3 q • X q)] at h
      rcases le_or_gt (4 * e) (O q) with h4 | h4
      · rw [hc1 (k := 3) he (le_trans (by norm_num) h4), sub_self, zero_smul, one_smul,
          zero_add] at h
        exact hne q hq h
      · exact hSX q hq (by linarith) h4 _ (hc e 3 q) h
    rcases (hO q).eq_or_lt with hz | hpos
    · simp only [Y, hc0 (k := 3) he (hsmall.le.trans_eq (by norm_num)),
        hc0 (e := e') (k := 2) (q := q) he' (by rw [← hz]; positivity),
        hc0 (e := e) (k := 2) (q := q) he (by rw [← hz]; positivity), sub_zero, one_smul,
        zero_smul, add_zero] at h
      rw [hsame s (b q)] at h
      obtain ⟨κ, hκ, hbκ⟩ := hcore q hq hz.symm
      exact hne q hq ((smul_eq_zero.1 (hbκ.symm.trans h)).resolve_left hκ.ne')
    · refine hbS q hq hpos (by linarith) ((1 - s) * c e' 2 q + s * c e 2 q) ⟨?_, ?_⟩
        (Eq.trans ?_ h)
      · exact add_nonneg (mul_nonneg (sub_nonneg.2 hs.2) (hc e' 2 q).1)
          (mul_nonneg hs.1 (hc e 2 q).1)
      · nlinarith [mul_le_mul_of_nonneg_left (hc e' 2 q).2 (sub_nonneg.2 hs.2),
          mul_le_mul_of_nonneg_left (hc e 2 q).2 hs.1]
      · simp only [Y, hc0 (k := 3) he (hsmall.le.trans_eq (by norm_num)), sub_zero, one_smul,
          zero_smul, add_zero]
        module
  have step4 : AreHomotopicOn A (Y e e) (T'.coreShift D e b R X) := by
    refine areHomotopicOn_of_segment (hYc _ _) ?_ fun q hq s hs h => ?_
    · exact continuous_coreShift_subtype hb hR hXc hSc continuous_id continuous_const fun _ => he
    rcases le_or_gt (4 * e) (O q) with hlarge | h4
    · rw [hYX he hlarge, coreShift_of_ge he hlarge, hsame s (X q)] at h
      exact hne q hq h
    rcases le_or_gt (3 * e) (O q) with h3 | h3
    · refine hSX q hq (by linarith) h4 (c e 3 q) (hc e 3 q) (Eq.trans ?_ h)
      simp only [Y, coreShift, c, hc1 (k := 2) he (le_trans (by norm_num) h3)]
      rw [show (projIcc 0 1 zero_le_one (T'.offWeight D q / e - (2 : ℕ)) : ℝ) = 1 from
        hc1 (k := 2) he (le_trans (by norm_num) h3)]
      module
    have e3 : c e 3 q = 0 := hc0 (k := 3) he (h3.le.trans_eq (by norm_num))
    rcases le_or_gt (O q) e with hin | hout
    · rw [coreShift_of_le he hin, show Y e e q = b q by
        simp [Y, e3, hc0 (k := 2) he (hin.trans (by push_cast; linarith))],
        hsame s (b q)] at h
      rcases (hO q).eq_or_lt with hz | hpos
      · obtain ⟨κ, hκ, hbκ⟩ := hcore q hq hz.symm
        exact hne q hq ((smul_eq_zero.1 (hbκ.symm.trans h)).resolve_left hκ.ne')
      · exact hbS q hq hpos h4 0 (left_mem_Icc.2 zero_le_one) (by simpa using h)
    · refine hbRS q hq (he.trans hout) h4 (s * c e 1 q) ⟨mul_nonneg hs.1 (hc e 1 q).1,
        mul_le_one₀ hs.2 (hc e 1 q).1 (hc e 1 q).2⟩ (c e 2 q) (hc e 2 q) (Eq.trans ?_ h)
      simp only [Y, coreShift]
      rw [show (projIcc 0 1 zero_le_one (T'.offWeight D q / e - (3 : ℕ)) : ℝ) = 0 from e3, e3]
      simp only [c, O]
      module
  exact ((step1.trans step2).trans step3).trans step4

end SmoothTriangulation

end Canon

end
