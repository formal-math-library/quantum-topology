/-
Collars of hypersurfaces in which a submanifold of codimension two is a product.
-/
import Canon.Lemmas.Manifold.EquationCurves
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LevelFamily
import Canon.Lemmas.Manifold.RegularLevelTube.Fields
import Canon.Lemmas.Manifold.SmoothFlow

/-!
# Collars and local equations

A closed hypersurface crosses a submanifold of codimension two transversally.  Then it has a collar
in which the submanifold is a product, with its local equations.  The lines of the collar are
integral curves of a field which multiplies the local equations by factors.  In the product of the
line with a manifold they can go along the line where the submanifold is a product.

## Main results

* `Manifold.IsEquationSystem.exists_collar_prod`
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]

/-- Near a point at which a real and a complex function are regular there is a field along which the
first grows with speed one and the second is constant. -/
theorem exists_local_levelField {U : Set M} (hU : IsOpen U) {f : M → ℂ}
    (hf : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ f U) {F : M → ℝ} (hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F) {p : M}
    (hp : p ∈ U) (hs : ∀ (r : ℝ) (c : ℂ), ∃ v : TangentSpace I p,
      mfderiv I 𝓘(ℝ, ℝ) F p v = r ∧ mfderiv I 𝓘(ℝ, ℂ) f p v = c) :
    ∃ O ∈ 𝓝 p, ∃ Y : (q : M) → TangentSpace I q,
      ContMDiffOn I I.tangent ∞ (fun q => (⟨q, Y q⟩ : TangentBundle I M)) O ∧
      ∀ q ∈ O, q ∈ U ∧ mfderiv I 𝓘(ℝ, ℝ) F q (Y q) = 1 ∧ derivAlong Y f q = 0 := by
  obtain ⟨g, hg, hgf⟩ : ∃ g : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ g ∧ ∀ᶠ q in 𝓝 p, g q = f q := by
    obtain ⟨r, -, hr⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) p).mem_iff.1
      (hU.mem_nhds hp)
    refine ⟨fun q => r q • f q, contMDiff_of_tsupport fun q hq => r.contMDiffAt.smul
      (hf.contMDiffAt (hU.mem_nhds (hr (tsupport_smul_subset_left (r : M → ℝ) f hq)))), ?_⟩
    filter_upwards [r.eventuallyEq_one] with q hq
    simp [hq]
  have hgd : ∀ q, MDifferentiableAt I 𝓘(ℝ, ℂ) g q := fun q => hg.mdifferentiableAt (by simp)
  let D : M → E →L[ℝ] ℂ := fun q => mfderiv I 𝓘(ℝ, ℂ) g q
  let G : Fin 3 → M → ℝ := ![F, fun q => (g q).re, fun q => (g q).im]
  have hG1 : ∀ q (v : E), mfderiv I 𝓘(ℝ, ℝ) (G 1) q v = (D q v).re := fun q v =>
    congrArg (fun L : E →L[ℝ] ℝ => L v)
      (Complex.reCLM.hasMFDerivAt.comp q (hgd q).hasMFDerivAt).mfderiv
  have hG2 : ∀ q (v : E), mfderiv I 𝓘(ℝ, ℝ) (G 2) q v = (D q v).im := fun q v =>
    congrArg (fun L : E →L[ℝ] ℝ => L v)
      (Complex.imCLM.hasMFDerivAt.comp q (hgd q).hasMFDerivAt).mfderiv
  have hG : ∀ l, ContMDiff I 𝓘(ℝ, ℝ) ∞ (G l) := fun l => by
    fin_cases l
    · exact hF
    · exact Complex.reCLM.contDiff.contMDiff.comp hg
    · exact Complex.imCLM.contDiff.contMDiff.comp hg
  obtain ⟨O, hO, hZ⟩ := exists_local_fields_mfderiv_eq_single hG fun w => by
    obtain ⟨v, hv, hv'⟩ := hs (w 0) ⟨w 1, w 2⟩
    have h1 : D p v = ⟨w 1, w 2⟩ :=
      (congrArg (fun L : E →L[ℝ] ℂ => L v) (EventuallyEq.mfderiv_eq hgf)).trans hv'
    refine ⟨v, fun l => ?_⟩
    fin_cases l
    · exact hv
    · exact (hG1 p v).trans (congrArg Complex.re h1)
    · exact (hG2 p v).trans (congrArg Complex.im h1)
  obtain ⟨Z, hZs, hZ⟩ := hZ 0
  refine ⟨O ∩ {q | q ∈ U ∧ ∀ᶠ r in 𝓝 q, g r = f r},
    inter_mem hO ((hU.eventually_mem hp).and hgf.eventually_nhds), Z, hZs.mono inter_subset_left,
    fun q hq => ⟨hq.2.1, hZ q hq.1 0, ?_⟩⟩
  rw [← derivAlong_congr hq.2.2]
  exact Complex.ext ((hG1 q (Z q)).symm.trans (hZ q hq.1 1))
    ((hG2 q (Z q)).symm.trans (hZ q hq.1 2))

variable [SigmaCompactSpace M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N] [CompactSpace N] {S : Set M} {ι : Type*} {U : ι → Set M}
  {f : ι → M → ℂ}

/-- **Fields across a hypersurface.**  The closed hypersurface `j` has the equation `F`, and it
crosses the submanifold `S` of codimension two transversally.  Then there is a field along which
`F` grows near the hypersurface, and which multiplies the local equations of `S` by factors.  It
may be given on a closed set `B`. -/
theorem IsEquationSystem.exists_crossingField (h : IsEquationSystem I S U f) (hS : IsClosed S)
    (hU : S ⊆ ⋃ i, U i) {F : M → ℝ} (hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F) {j : N → M}
    (hj : ContMDiff J I ∞ j) (hjF : ∀ x, F (j x) = 0)
    (hF0 : ∀ x, mfderiv I 𝓘(ℝ, ℝ) F (j x) ≠ 0)
    (ht : ∀ i x, j x ∈ U i → j x ∈ S → Surjective (mfderiv J 𝓘(ℝ, ℂ) (f i ∘ j) x)) {R : Set ℝ}
    (hR : Convex ℝ R) (hR1 : 1 ∈ R) {B : Set M} (hB : IsClosed B) {T : (q : M) → TangentSpace I q}
    (hT : ∀ p ∈ B, ∀ᶠ q in 𝓝 p, mfderiv I 𝓘(ℝ, ℝ) F q (T q) ∈ R ∧
      ContMDiffAt I I.tangent ∞ (fun q => (⟨q, T q⟩ : TangentBundle I M)) q ∧
        ∀ i, q ∈ U i → IsScaledAt T (f i) q) :
    ∃ W : (q : M) → TangentSpace I q,
      ContMDiff I I.tangent ∞ (fun q => (⟨q, W q⟩ : TangentBundle I M)) ∧
        (∀ q i, q ∈ U i → IsScaledAt W (f i) q) ∧ (∀ q ∈ B, W q = T q) ∧
          ∀ x, ∀ᶠ q in 𝓝 (j x), mfderiv I 𝓘(ℝ, ℝ) F q (W q) ∈ R := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hfs : ∀ {i} {x : M}, x ∈ U i → ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (f i) y :=
    fun {i x} hx => by
      filter_upwards [(h.isOpen i).mem_nhds hx] with y hy
      exact (h.contMDiffOn i).contMDiffAt ((h.isOpen i).mem_nhds hy)
  have hFd : ∀ x, MDifferentiableAt I 𝓘(ℝ, ℝ) F x := fun x => hF.mdifferentiableAt (by simp)
  have hjd' : ∀ x, MDifferentiableAt J I j x := fun x => hj.mdifferentiableAt (by simp)
  -- the points near which there is a field which scales the equations and crosses the levels
  set V : Set M := {p | ∃ A ∈ 𝓝 p, ∃ Y : (q : M) → TangentSpace I q,
    ContMDiffOn I I.tangent ∞ (fun q => (⟨q, Y q⟩ : TangentBundle I M)) A ∧
      ∀ q ∈ A, mfderiv I 𝓘(ℝ, ℝ) F q (Y q) = 1 ∧ ∀ i, q ∈ U i → IsScaledAt Y (f i) q}
  have hV : IsOpen V := isOpen_iff_mem_nhds.2 fun p ⟨A, hA, Y, hY⟩ =>
    (eventually_mem_nhds_iff.2 hA).mono fun q hq => ⟨A, hq, Y, hY⟩
  have hjV : ∀ x, j x ∈ V := fun x => by
    let D₀ : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) F (j x)
    let T : E' →L[ℝ] E := mfderiv J I j x
    obtain ⟨v₀, hv₀⟩ : ∃ v, D₀ v = 1 := by
      obtain ⟨v, hv⟩ : ∃ v, D₀ v ≠ 0 := by
        by_contra! h1
        exact hF0 x (ContinuousLinearMap.ext h1)
      exact ⟨(D₀ v)⁻¹ • v, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]⟩
    have hT (r : ℝ) (u : E') : D₀ (r • v₀ + T u) = r := by
      have h1 := mfderiv_comp_apply x (hFd (j x)) (hjd' x) u
      have h2 : F ∘ j = fun _ => (0 : ℝ) := funext hjF
      rw [h2, mfderiv_const] at h1
      have h3 : D₀ (T u) = 0 := h1.symm
      rw [map_add, map_smul, hv₀, h3, smul_eq_mul, mul_one, add_zero]
    by_cases hx : j x ∈ S
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hU hx)
      obtain ⟨A, hA, Y, hY, hYA⟩ := exists_local_levelField (h.isOpen i) (h.contMDiffOn i) hF hi
        fun r c => by
          let D : E →L[ℝ] ℂ := mfderiv I 𝓘(ℝ, ℂ) (f i) (j x)
          obtain ⟨u, hu⟩ := ht i x hi hx (c - r • D v₀)
          rw [mfderiv_comp_apply x ((hfs hi).self_of_nhds.mdifferentiableAt (by simp)) (hjd' x)]
            at hu
          refine ⟨r • v₀ + T u, hT r u, (map_add D _ _).trans ?_⟩
          rw [map_smul]
          exact (congrArg (r • D v₀ + ·) hu).trans (add_sub_cancel _ _)
      refine ⟨interior A, interior_mem_nhds.2 hA, Y, hY.mono interior_subset, fun q hq =>
        ⟨(hYA q (interior_subset hq)).2.1, fun k hk => ?_⟩⟩
      have hqi := (hYA q (interior_subset hq)).1
      refine .of_isConformalAt ?_ (hfs hqi) (h.isConformalAt hk hqi) ⟨0, ?_⟩
      · filter_upwards [isOpen_interior.mem_nhds hq] with r hr
        exact hY.contMDiffAt (mem_interior_iff_mem_nhds.1 hr)
      · filter_upwards [isOpen_interior.mem_nhds hq] with r hr
        exact ⟨contMDiffAt_const, by simp [(hYA r (interior_subset hr)).2.2]⟩
    · obtain ⟨A, hA, Y, hY, hYA⟩ := exists_local_field_mfderiv_eq_one hF (hF0 x)
      refine ⟨interior A ∩ Sᶜ, inter_mem (interior_mem_nhds.2 hA) (hS.isOpen_compl.mem_nhds hx), Y,
        hY.mono (inter_subset_left.trans interior_subset), fun q hq =>
          ⟨hYA q (interior_subset hq.1), fun k hk => ?_⟩⟩
      refine .of_ne_zero ?_ (hfs hk) fun h0 => hq.2 ((h.eq_zero_iff hk).1 h0)
      filter_upwards [isOpen_interior.mem_nhds hq.1] with r hr
      exact hY.contMDiffAt (mem_interior_iff_mem_nhds.1 hr)
  obtain ⟨A, hA, hjA, hAV⟩ := exists_compact_between (isCompact_range hj.continuous) hV
    (range_subset_iff.2 hjV)
  refine (exists_field_isScaledAt (I := I) (M := M)
    (t := fun q => {v | (q ∈ A → mfderiv I 𝓘(ℝ, ℝ) F q v ∈ R) ∧ (q ∈ B → v = T q)})
    (P := fun q => {g | ∃ i, q ∈ U i ∧ g = f i}) (fun q v hv w hw a b ha hb hab =>
      ⟨fun hq => ?_, fun hq => by rw [hv.2 hq, hw.2 hq, ← add_smul, hab, one_smul]⟩)
    fun p => ?_).imp fun W hW => ⟨hW.1, fun q i hi => (hW.2 q).2 _ ⟨i, hi, rfl⟩,
      fun q => (hW.2 q).1.2, fun x => mem_of_superset
        (mem_interior_iff_mem_nhds.1 (hjA ⟨x, rfl⟩)) fun q => (hW.2 q).1.1⟩
  · rw [map_add, map_smul, map_smul]
    exact hR (hv.1 hq) (hw.1 hq) ha hb hab
  · by_cases hp : p ∈ B
    · obtain ⟨O, hO, hOo, hpO⟩ := eventually_nhds_iff.1 (hT p hp)
      refine ⟨O, hOo.mem_nhds hpO, T, fun q hq => (hO q hq).2.1.contMDiffWithinAt, fun q hq =>
        ⟨⟨fun _ => (hO q hq).1, fun _ => rfl⟩, ?_⟩⟩
      rintro _ ⟨i, hi, rfl⟩
      exact (hO q hq).2.2 i hi
    by_cases hpA : p ∈ A
    · obtain ⟨O, hO, Y, hY, hYO⟩ := hAV hpA
      refine ⟨O ∩ Bᶜ, inter_mem hO (hB.isOpen_compl.mem_nhds hp), Y, hY.mono inter_subset_left,
        fun q hq => ⟨⟨fun _ => ?_, fun hqB => absurd hqB hq.2⟩, ?_⟩⟩
      · rw [(hYO q hq.1).1]
        exact hR1
      · rintro _ ⟨i, hi, rfl⟩
        exact (hYO q hq.1).2 i hi
    · exact ⟨Aᶜ ∩ Bᶜ, (hA.isClosed.isOpen_compl.inter hB.isOpen_compl).mem_nhds ⟨hpA, hp⟩,
        fun q => 0, (Bundle.contMDiff_zeroSection ℝ (TangentSpace I)).contMDiffOn, fun q hq =>
          ⟨⟨fun hqA => absurd hqA hq.1, fun hqB => absurd hqB hq.2⟩, fun g _ => ⟨0,
            .of_forall fun y => ⟨contMDiffAt_const, (map_zero _).trans (zero_mul _).symm⟩⟩⟩⟩

variable [I.Boundaryless] [FiniteDimensional ℝ E'] [J.Boundaryless] [IsManifold J ∞ N]

omit [T2Space M] [SigmaCompactSpace M] [CompactSpace N] [I.Boundaryless] in
/-- The flow of a field which crosses a hypersurface is a local diffeomorphism in the time and the
point of the hypersurface. -/
theorem isLocalDiffeomorphAt_flow {F : M → ℝ} (hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F) {j : N → M}
    (hj : ContMDiff J I ∞ j) (hd : Module.finrank ℝ E = Module.finrank ℝ E' + 1)
    (hjF : ∀ x, F (j x) = 0) {W : (q : M) → TangentSpace I q} {Θ : ℝ → M → M}
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => Θ p.1 p.2) (hΘ0 : ∀ x, Θ 0 x = x)
    (hΘW : ∀ x, IsMIntegralCurve (fun t => Θ t x) W) (hΘg : ∀ s t x, Θ (s + t) x = Θ s (Θ t x))
    {δ : ℝ} (hδ : δ ≠ 0) (p : ℝ × N) (hjd : Injective (mfderiv J I j p.2))
    (hW : mfderiv I 𝓘(ℝ, ℝ) F (j p.2) (W (j p.2)) ≠ 0) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞ (fun q : ℝ × N => Θ (q.1 * δ) (j q.2)) p := by
  set c : ℝ × N → M := fun q => Θ (q.1 * δ) (j q.2)
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod J) I ∞ c := hΘ.comp
    (((contDiff_id.mul contDiff_const).contMDiff.comp contMDiff_fst).prodMk (hj.comp contMDiff_snd))
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (.of_forall fun y => hc y) ?_
  let T : ℝ × E' →L[ℝ] E := mfderiv (𝓘(ℝ, ℝ).prod J) I c p
  -- the flow for the time of the point carries the hypersurface to the point
  have hL : ContMDiff I I ∞ (Θ (-(p.1 * δ))) := hΘ.comp (contMDiff_const.prodMk contMDiff_id)
  have hLc : ∀ q, Θ (-(p.1 * δ)) (c q) = Θ ((q.1 + -p.1) * δ) (j q.2) := fun q => by
    simp only [c, ← hΘg]
    ring_nf
  have h0 : Θ ((p.1 + -p.1) * δ) (j p.2) = j p.2 := by
    rw [add_neg_cancel, zero_mul, hΘ0]
  have h1 := ((((hΘW (j p.2)).comp_mul δ).comp_add (-p.1) p.1).congr_of_eventuallyEq
    (.of_forall fun z => hLc (z, p.2))).mfderiv
  have h2 := EventuallyEq.mfderiv_eq (I := J) (I' := I) (x := p.2) (f := j)
    (f₁ := fun z => Θ (-(p.1 * δ)) (c (p.1, z))) (.of_forall fun z => (hLc (p.1, z)).trans
      (by simp only [add_neg_cancel, zero_mul, hΘ0]))
  have h3 : ∀ v : ℝ × E', _ := fun v => (mfderiv_prod_eq_add_apply (v := v)
    ((hL.comp hc).mdifferentiableAt (by simp) (x := p))).symm.trans
      (mfderiv_comp_apply p (hL.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp)) v)
  have h4 : ∀ (A : ℝ →L[ℝ] E) (B B' : E' →L[ℝ] E) (C : E →L[ℝ] E) (D : E →L[ℝ] ℝ) (w : E),
      A = (1 : ℝ →L[ℝ] ℝ).smulRight (δ • w) → B = B' → (∀ v, A v.1 + B v.2 = C (T v)) →
      D w ≠ 0 → (∀ u, D (B' u) = 0) → Injective B' → Injective T :=
    fun A B B' C D w hA hB he hw hB' hi => (injective_iff_map_eq_zero T).2 fun v hv => by
      subst hA hB
      have h5 := he v
      rw [hv, map_zero] at h5
      have h6 := congrArg D h5
      rw [map_add, hB', map_zero, add_zero] at h6
      have h7 : v.1 = 0 := by
        simpa [hw, hδ] using h6
      rw [h7, map_zero, zero_add] at h5
      exact Prod.ext h7 (hi (h5.trans (map_zero B).symm))
  have h5 : Injective T := h4 _ _ _ _ (mfderiv I 𝓘(ℝ, ℝ) F (j p.2)) (W (j p.2))
    (h1.trans (congrArg (fun q => (1 : ℝ →L[ℝ] ℝ).smulRight (δ • W q : E)) h0)) h2 h3 hW
    (fun u => by
      have h6 := mfderiv_comp_apply p.2 (hF.mdifferentiableAt (by simp) (x := j p.2))
        (hj.mdifferentiableAt (by simp)) u
      rw [show F ∘ j = fun _ => (0 : ℝ) from funext hjF, mfderiv_const] at h6
      exact h6.symm) hjd
  exact ⟨h5, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := T.toLinearMap)
    (by rw [hd, Module.finrank_prod, Module.finrank_self, add_comm])).1 h5⟩

/-- **The collar along a field.**  Near the closed hypersurface `j` with the equation `F` the field
`Z` multiplies the local equations of `S` by factors, and `F` grows along `Z`.  The lines of the
collar are integral curves of a small multiple of the field. -/
theorem IsEquationSystem.eventually_exists_collar (h : IsEquationSystem I S U f) (hS : IsClosed S)
    (hU : S ⊆ ⋃ i, U i) {F : M → ℝ} (hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F) {j : N → M}
    (hj : ContMDiff J I ∞ j) (hinj : Injective j) (hjd : ∀ x, Injective (mfderiv J I j x))
    (hd : Module.finrank ℝ E = Module.finrank ℝ E' + 1) (hjF : ∀ x, F (j x) = 0)
    {Z : (q : M) → TangentSpace I q}
    (hZ : ContMDiff I I.tangent ∞ fun q => (⟨q, Z q⟩ : TangentBundle I M)) {O : Set M}
    (hO : IsOpen O) (hjO : ∀ x, j x ∈ O)
    (hZF : ∀ q ∈ O, mfderiv I 𝓘(ℝ, ℝ) F q (Z q) ∈ Ioi (0 : ℝ))
    (hZf : ∀ q ∈ O, ∀ i, q ∈ U i → IsScaledAt Z (f i) q) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ c : ℝ × N → M, (∀ x, c (0, x) = j x) ∧
      InjOn c (Ioo (-1) 1 ×ˢ univ) ∧
      (∀ x, IsMIntegralCurveOn (fun s => c (s, x)) (δ • Z) (Ioo (-1) 1)) ∧
      ∀ p : ℝ × N, p.1 ∈ Ioo (-1 : ℝ) 1 →
        c p ∈ O ∧ IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞ c p ∧ (F (c p) < 0 ↔ p.1 < 0) ∧
          (F (c p) = 0 ↔ p.1 = 0) ∧ (c p ∈ S ↔ j p.2 ∈ S) ∧ ∀ i k, c p ∈ U i → j p.2 ∈ U k →
            IsConformalAt (𝓘(ℝ, ℝ).prod J) (f i ∘ c) (fun q => f k (j q.2)) p := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hFd : ∀ x, MDifferentiableAt I 𝓘(ℝ, ℝ) F x := fun x => hF.mdifferentiableAt (by simp)
  obtain ⟨K, hK, hjK, hKO⟩ := exists_compact_between (isCompact_range hj.continuous) hO
    (range_subset_iff.2 hjO)
  obtain ⟨A, hA, hjA, hAK⟩ := exists_compact_between (isCompact_range hj.continuous)
    isOpen_interior hjK
  have hAO : A ⊆ O := hAK.trans (interior_subset.trans hKO)
  -- the field is cut off
  obtain ⟨W, hW, hW1⟩ := exists_field_isScaledAt (I := I) (M := M)
    (t := fun q => {v | (q ∈ A → v = Z q) ∧ (q ∉ K → v = 0)})
    (P := fun q => {g | ∃ i, q ∈ U i ∧ g = f i}) (fun q v hv w hw a b _ _ hab =>
      ⟨fun hq => by rw [hv.1 hq, hw.1 hq, ← add_smul, hab, one_smul],
        fun hq => by rw [hv.2 hq, hw.2 hq, smul_zero, smul_zero, add_zero]⟩) fun p => by
      by_cases hp : p ∈ A
      · refine ⟨interior K, isOpen_interior.mem_nhds (hAK hp), Z, hZ.contMDiffOn, fun q hq =>
          ⟨⟨fun _ => rfl, fun hqK => absurd (interior_subset hq) hqK⟩, ?_⟩⟩
        rintro _ ⟨i, hi, rfl⟩
        exact hZf q (hKO (interior_subset hq)) i hi
      · exact ⟨Aᶜ, hA.isClosed.isOpen_compl.mem_nhds hp, fun q => 0,
          (Bundle.contMDiff_zeroSection ℝ (TangentSpace I)).contMDiffOn, fun q hq =>
            ⟨⟨fun hqA => absurd hqA hq, fun _ => rfl⟩, fun g _ => ⟨0, .of_forall fun y =>
              ⟨contMDiffAt_const, (map_zero _).trans (zero_mul _).symm⟩⟩⟩⟩
  obtain ⟨Θ, hΘ, hΘ0, hΘW, hΘg, -⟩ := exists_contMDiff_flow hW hK
    (fun p _ => BoundarylessManifold.isInteriorPoint) fun x hx => (hW1 x).1.2 hx
  -- for a short time the points of the hypersurface stay where the function grows
  have hjc : Continuous fun p : ℝ × N => Θ p.1 (j p.2) :=
    hΘ.continuous.comp (continuous_fst.prodMk (hj.continuous.comp continuous_snd))
  obtain ⟨ε, hε, hεA⟩ : ∃ ε > 0, ∀ t, |t| < ε → ∀ x, Θ t (j x) ∈ A := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ (univ : Set N), Θ t (j x) ∈ A :=
      isCompact_univ.eventually_forall_of_forall_eventually fun x _ =>
        (hjc.continuousAt (x := ((0 : ℝ), x))).eventually_mem (by
          rw [hΘ0]
          exact mem_interior_iff_mem_nhds.1 (hjA ⟨x, rfl⟩))
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨ε, hε, fun t ht x => h2 (by simpa using ht) x (mem_univ x)⟩
  have hmono : ∀ x, StrictMonoOn (fun t => F (Θ t (j x))) (Ioo (-ε) ε) := fun x =>
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) (hF.continuous.comp (hΘ.continuous.comp
      (continuous_id.prodMk continuous_const))).continuousOn fun t ht => by
        rw [interior_Ioo] at ht
        have htA := hεA t (abs_lt.2 ht) x
        rw [(hasDerivAt_comp_of_hasMFDerivAt (hFd _) (hΘW (j x) t)).deriv, (hW1 _).1.1 htA]
        exact hZF _ (hAO htA)
  have hsign : ∀ t, |t| < ε → ∀ x, (F (Θ t (j x)) < 0 ↔ t < 0) ∧ (F (Θ t (j x)) = 0 ↔ t = 0) :=
    fun t ht x => by
      have h1 := (hmono x).lt_iff_lt (abs_lt.1 ht) (b := 0) ⟨neg_neg_of_pos hε, hε⟩
      have h2 := (hmono x).injOn.eq_iff (abs_lt.1 ht) (y := 0) ⟨neg_neg_of_pos hε, hε⟩
      simp only [hΘ0, hjF] at h1 h2
      exact ⟨h1, h2⟩
  filter_upwards [Ioo_mem_nhdsGT (half_pos hε)] with δ hδ
  have hδε : ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ s' ∈ Ioo (-1 : ℝ) 1, |s * δ - s' * δ| < ε :=
    fun s hs s' hs' => by
      rw [← sub_mul, abs_mul, abs_of_pos hδ.1]
      have h1 : |s - s'| < 2 := abs_lt.2 ⟨by linarith [hs.1, hs'.2], by linarith [hs.2, hs'.1]⟩
      nlinarith [hδ.1, hδ.2]
  have hδε' : ∀ s ∈ Ioo (-1 : ℝ) 1, |s * δ| < ε := fun s hs => by
    simpa using hδε s hs 0 (by simp)
  set c : ℝ × N → M := fun p => Θ (p.1 * δ) (j p.2)
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod J) I ∞ c := hΘ.comp
    (((contDiff_id.mul contDiff_const).contMDiff.comp contMDiff_fst).prodMk (hj.comp contMDiff_snd))
  have hinv : ∀ s s' x x', Θ s x = Θ s' x' → Θ (s - s') x = x' := fun s s' x x' he => by
    rw [sub_eq_neg_add, hΘg, he, ← hΘg, neg_add_cancel, hΘ0]
  have hcurve := h.isConformalAt_of_curves (J := 𝓘(ℝ, ℝ).prod J) (X := W) hS hU
    (Φ := fun q : ℝ × (ℝ × N) => Θ (q.1 * (q.2.1 * δ)) (j q.2.2)) (g := fun q => q.1 * δ)
    (hΘ.comp ((contDiff_mul.contMDiff.comp (contMDiff_fst.prodMk_space
      ((contDiff_id.mul contDiff_const).contMDiff.comp (contMDiff_fst.comp contMDiff_snd)))).prodMk
        (hj.comp (contMDiff_snd.comp contMDiff_snd))))
    ((contDiff_id.mul contDiff_const).contMDiff.comp contMDiff_fst)
    (fun p i hi => (hW1 _).2 _ ⟨i, hi, rfl⟩)
    (fun p => (hΘW (j p.2.2)).comp_mul (p.2.1 * δ) p.1) 1
  simp only [one_mul, zero_mul, hΘ0] at hcurve
  refine ⟨c, fun x => by simp only [c, zero_mul, hΘ0], ?_, fun x s hs => ?_, fun p hp =>
    ⟨hAO (hεA _ (hδε' _ hp) _), ?_, ?_, ?_, hcurve p⟩⟩
  · rintro ⟨s, x⟩ ⟨hs, -⟩ ⟨s', x'⟩ ⟨hs', -⟩ he
    have h1 := hinv _ _ _ _ he
    have h2 : s * δ - s' * δ = 0 := ((hsign _ (hδε s hs s' hs') x).2).1 (by rw [h1, hjF])
    rw [h2, hΘ0] at h1
    exact Prod.ext (mul_right_cancel₀ hδ.1.ne' (sub_eq_zero.1 h2)) (hinj h1)
  · exact ((hΘW (j x)).comp_mul δ s).hasMFDerivWithinAt.congr_mfderiv
      (congrArg (fun v : E => (1 : ℝ →L[ℝ] ℝ).smulRight (δ • v))
        ((hW1 _).1.1 (hεA _ (hδε' s hs) x)))
  · have hjA' : j p.2 ∈ A := interior_subset (hjA ⟨_, rfl⟩)
    refine isLocalDiffeomorphAt_flow hF hj hd hjF hΘ hΘ0 hΘW hΘg hδ.1.ne' p (hjd p.2) ?_
    rw [(hW1 _).1.1 hjA']
    exact ne_of_mem_of_not_mem (hZF _ (hAO hjA')) (self_notMem_Ioi (a := (0 : ℝ)))
  · rw [(hsign _ (hδε' _ hp) p.2).1, ← not_le, mul_nonneg_iff_of_pos_right hδ.1, not_le]
  · exact (hsign _ (hδε' _ hp) p.2).2.trans (mul_eq_zero_iff_right hδ.1.ne')

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [I.Boundaryless] in
/-- A function is smooth if a smooth one differs from it by a factor, or a factor and a
conjugation. -/
theorem IsConformalAt.eventually_contMDiffAt {f g : M → ℂ} {x : M} (h : IsConformalAt I f g x)
    (hg : ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ g y) :
    ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f y := by
  obtain ⟨a, ha, -, h | h⟩ := h
  · filter_upwards [ha, hg, h.eventually_nhds] with y hay hgy hy
    exact (contMDiffAt_complex_mul hay hgy).congr_of_eventuallyEq hy
  · filter_upwards [ha, hg, h.eventually_nhds] with y hay hgy hy
    exact (contMDiffAt_complex_mul hay (contMDiffAt_complex_conj hgy)).congr_of_eventuallyEq hy

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] in
/-- The field of the line multiplies a function by a factor if this function comes from the
manifold, up to a factor and conjugation. -/
theorem IsScaledAt.of_comp_snd {f : ℝ × M → ℂ} {g : M → ℂ} {p : ℝ × M}
    (hf : ∀ᶠ q in 𝓝 p, ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ f q)
    (h : IsConformalAt (𝓘(ℝ, ℝ).prod I) f (g ∘ Prod.snd) p) :
    IsScaledAt (I := 𝓘(ℝ, ℝ).prod I) (fun _ => ((1 : ℝ), (0 : E))) f p := by
  have hg := h.symm.eventually_contMDiffAt hf
  refine .of_isConformalAt (.of_forall contMDiff_timeField) hg h ⟨0, hg.mono fun q hq =>
    ⟨contMDiffAt_const, ?_⟩⟩
  have h1 := (hq.mdifferentiableAt (by simp)).hasMFDerivAt.comp q.1 ((hasMFDerivAt_id q.1).prodMk
    (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I) q.2 q.1))
  have h2 := h1.mfderiv.symm.trans (mfderiv_const (I := 𝓘(ℝ, ℝ)) (c := g q.2))
  simp only [Pi.zero_apply, zero_mul]
  exact congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) h2

/-- **Collars which respect local equations** in the product of the line with a manifold.  Where the
submanifold `S` is a product as well, the collar goes along the line, over the given closed parts
`C` and `C'` of the hypersurface. -/
theorem IsEquationSystem.exists_collar_prod {S : Set (ℝ × M)} {U : ι → Set (ℝ × M)}
    {f : ι → ℝ × M → ℂ} (h : IsEquationSystem (𝓘(ℝ, ℝ).prod I) S U f)
    (hS : IsClosed S) (hU : S ⊆ ⋃ i, U i) {F : ℝ × M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ F) {j : N → ℝ × M}
    (hj : ContMDiff J (𝓘(ℝ, ℝ).prod I) ∞ j) (hinj : Injective j)
    (hjd : ∀ x, Injective (mfderiv J (𝓘(ℝ, ℝ).prod I) j x))
    (hd : Module.finrank ℝ E = Module.finrank ℝ E') (hjF : ∀ x, F (j x) = 0)
    (hF0 : ∀ x, mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) F (j x) ≠ 0)
    (ht : ∀ i x, j x ∈ U i → j x ∈ S → Surjective (mfderiv J 𝓘(ℝ, ℂ) (f i ∘ j) x))
    {O : Set (ℝ × M)} (hO : IsOpen O) (hjO : ∀ x, j x ∈ O) {C C' : Set N} (hC : IsClosed C)
    (hC' : IsClosed C') (hCF : ∀ x ∈ C, 0 < deriv (fun t => F (t, (j x).2)) (j x).1)
    (hCF' : ∀ x ∈ C', deriv (fun t => F (t, (j x).2)) (j x).1 < 0)
    (hCf : ∀ x ∈ C ∪ C', ∀ i, j x ∈ U i →
      ∃ g : M → ℂ, IsConformalAt (𝓘(ℝ, ℝ).prod I) (f i) (g ∘ Prod.snd) (j x)) :
    ∃ (δ : ℝ) (c : ℝ × N → ℝ × M), 0 < δ ∧ (∀ x, c (0, x) = j x) ∧
      InjOn c (Ioo (-1) 1 ×ˢ univ) ∧
      (∀ s ∈ Ioo (-1 : ℝ) 1, ∀ x ∈ C, c (s, x) = ((j x).1 + δ * s, (j x).2)) ∧
      (∀ s ∈ Ioo (-1 : ℝ) 1, ∀ x ∈ C', c (s, x) = ((j x).1 - δ * s, (j x).2)) ∧
      ∀ p : ℝ × N, p.1 ∈ Ioo (-1 : ℝ) 1 →
        c p ∈ O ∧ IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod I) ∞ c p ∧
          (F (c p) < 0 ↔ p.1 < 0) ∧ (F (c p) = 0 ↔ p.1 = 0) ∧ (c p ∈ S ↔ j p.2 ∈ S) ∧
          ∀ i k, c p ∈ U i → j p.2 ∈ U k →
            IsConformalAt (𝓘(ℝ, ℝ).prod J) (f i ∘ c) (fun q => f k (j q.2)) p := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hfs : ∀ {i} {q : ℝ × M}, q ∈ U i →
      ∀ᶠ r in 𝓝 q, ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ (f i) r := fun {i q} hq => by
    filter_upwards [(h.isOpen i).mem_nhds hq] with r hr
    exact (h.contMDiffOn i).contMDiffAt ((h.isOpen i).mem_nhds hr)
  -- the speed of the function along the line
  let T : (q : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod I) q := fun _ => ((1 : ℝ), (0 : E))
  let D : ℝ × M → ℝ := fun q => mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) F q (T q)
  have hD : Continuous D := (contMDiffOn_univ.1 (contMDiffOn_mfderiv_apply_field hF
    contMDiff_timeField.contMDiffOn)).continuous
  have hDd : ∀ q, HasDerivAt (fun t => F (t, q.2)) (D q) q.1 := fun q =>
    hasDerivAt_comp_of_hasMFDerivAt (γ := fun t => (t, q.2)) (hF.mdifferentiableAt (by simp))
      (((hasMFDerivAt_id q.1).prodMk (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I) q.2
        q.1)).congr_mfderiv (ContinuousLinearMap.ext_ring (one_smul ℝ (T q)).symm))
  -- the field of the line scales the equations near the given parts
  have hT : ∀ x ∈ C ∪ C', ∀ᶠ q in 𝓝 (j x), ∀ i, q ∈ U i → IsScaledAt T (f i) q := fun x hx => by
    by_cases hxS : j x ∈ S
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hU hxS)
      obtain ⟨g, hg⟩ := hCf x hx i hi
      obtain ⟨k, hk⟩ := IsScaledAt.of_comp_snd (hfs hi) hg
      filter_upwards [hk.eventually_nhds, (h.isOpen i).mem_nhds hi] with q hq hqi l hl
      exact .of_isConformalAt (.of_forall contMDiff_timeField) (hfs hqi) (h.isConformalAt hl hqi)
        ⟨k, hq⟩
    · filter_upwards [hS.isOpen_compl.mem_nhds hxS] with q hq i hi
      exact .of_ne_zero (.of_forall contMDiff_timeField) (hfs hi)
        fun h0 => hq ((h.eq_zero_iff hi).1 h0)
  have hsgn : ∀ q, D q ≠ 0 → ∀ᶠ r in 𝓝 q, SignType.sign (D r) = SignType.sign (D q) := fun q hq =>
    ((continuousAt_sign_of_ne_zero hq).comp hD.continuousAt).eventually_mem
      ((isOpen_discrete {SignType.sign (D q)}).mem_nhds rfl)
  let V : Set (ℝ × M) := {q | ∀ᶠ r in 𝓝 q, D r ≠ 0 ∧ ∀ i, r ∈ U i → IsScaledAt T (f i) r}
  have hCV : j '' (C ∪ C') ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    refine (hD.continuousAt.eventually_ne ?_).and (hT x hx)
    rw [← (hDd _).deriv]
    exact hx.elim (fun hx => (hCF x hx).ne') fun hx => (hCF' x hx).ne
  obtain ⟨B, hB, hCB, hBV⟩ := exists_compact_between ((hC.union hC').isCompact.image hj.continuous)
    isOpen_setOfPred_eventually_nhds hCV
  obtain ⟨W, hW, hWf, hWB, hWF⟩ := h.exists_crossingField hS hU hF hj hjF hF0 ht
    (convex_Ioi 0) (mem_Ioi.2 one_pos) hB.isClosed (T := fun q => (SignType.sign (D q) : ℝ) • T q)
    fun p hp => by
      filter_upwards [hBV hp, (hsgn p (hBV hp).self_of_nhds.1).eventually_nhds] with q hq hqs
      have hq' : ∀ᶠ r in 𝓝 q,
          (SignType.sign (D r) : ℝ) • T r = (SignType.sign (D p) : ℝ) • T r :=
        hqs.mono fun r hr => by rw [hr]
      refine ⟨?_, ?_, fun i hi => ?_⟩
      · rw [map_smul]
        exact (abs_pos.2 hq.1).trans_eq (sign_mul_self (D q)).symm
      · refine ContMDiffAt.congr_of_eventuallyEq ((ContMDiff.smul_section (contMDiff_const
          (c := (SignType.sign (D p) : ℝ))) contMDiff_timeField).contMDiffAt) ?_
        filter_upwards [hq'] with r hr
        exact congrArg (Bundle.TotalSpace.mk' (ℝ × E) r) hr
      · obtain ⟨k, hk⟩ := hq.2 i hi
        refine ⟨fun r => ((SignType.sign (D p) : ℝ) : ℂ) * k r, ?_⟩
        filter_upwards [hk, hq'] with r hr hr'
        refine ⟨contMDiffAt_complex_mul contMDiffAt_const hr.1, (congrArg (mfderiv _ _ (f i) r)
          hr').trans ((map_smul _ _ _).trans ?_)⟩
        rw [mul_assoc, ← hr.2]
        exact Complex.real_smul
  -- over the given parts the field is constant
  have hW1 : ∀ (σ : ℝ) (C₀ : Set N), C₀ ⊆ C ∪ C' → (∀ x ∈ C₀, (SignType.sign (D (j x)) : ℝ) = σ) →
      ∀ x ∈ C₀, ∀ᶠ q in 𝓝 (j x), W q = ((σ, 0) : ℝ × E) := fun σ C₀ hC₀ hσ x hx => by
    have hxB := hCB ⟨x, hC₀ hx, rfl⟩
    filter_upwards [mem_interior_iff_mem_nhds.1 hxB,
      hsgn (j x) (hBV (interior_subset hxB)).self_of_nhds.1] with q hq hqs
    rw [hWB q hq, hqs, hσ x hx]
    exact Prod.ext (mul_one σ) (smul_zero σ)
  have hline : ∀ (σ : ℝ) (C₀ : Set N), IsClosed C₀ →
      (∀ x ∈ C₀, ∀ᶠ q in 𝓝 (j x), W q = ((σ, 0) : ℝ × E)) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ C₀, IsMIntegralCurveOn
        (fun s : ℝ => ((j x).1 + σ * (δ * s), (j x).2)) (δ • W) (Ioo (-1) 1) := by
    intro σ C₀ hC₀ hσ
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ C₀, W ((j x).1 + σ * t, (j x).2) = ((σ, 0) : ℝ × E) :=
      hC₀.isCompact.eventually_forall_of_forall_eventually fun x hx => by
        have h2 : Continuous fun z : ℝ × N => ((j z.2).1 + σ * z.1, (j z.2).2) := by
          have := hj.continuous
          fun_prop
        exact (h2.continuousAt (x := ((0 : ℝ), x))).eventually (by simpa using hσ x hx)
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
    filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ x hx s hs
    have h3 := h2 (y := δ * s) (by
      rw [dist_zero_right, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδ.1]
      nlinarith [abs_lt.2 hs, hδ.1, hδ.2]) x hx
    have h4 : HasDerivAt (fun s : ℝ => (j x).1 + σ * (δ * s)) (σ * (δ * 1)) s :=
      (((hasDerivAt_id s).const_mul δ).const_mul σ).const_add _
    refine (h4.hasFDerivAt.hasMFDerivAt.prodMk
      (hasMFDerivAt_const (j x).2 s)).hasMFDerivWithinAt.congr_mfderiv
        (ContinuousLinearMap.ext_ring ?_)
    refine Eq.trans ?_ (congrArg (fun w : ℝ × E => (1 : ℝ) • δ • w) h3).symm
    refine Prod.ext ?_ ?_
    · change (1 : ℝ) * (σ * (δ * 1)) = 1 * (δ * σ)
      ring
    · change (0 : E) = (1 : ℝ) • δ • (0 : E)
      rw [smul_zero, smul_zero]
  have hcol := h.eventually_exists_collar hS hU hF hj hinj hjd
    (by rw [Module.finrank_prod, Module.finrank_self, hd, add_comm]) hjF hW
    (O := O ∩ {q | ∀ᶠ y in 𝓝 q, mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) F y (W y) ∈ Ioi (0 : ℝ)})
    (hO.inter isOpen_setOfPred_eventually_nhds) (fun x => ⟨hjO x, hWF x⟩)
    (fun q hq => hq.2.self_of_nhds) fun q _ => hWf q
  obtain ⟨δ, ⟨⟨⟨c, hc0, hci, hcW, hc⟩, hδC⟩, hδC'⟩, hδ⟩ := (((hcol.and
    (hline 1 C hC (hW1 1 C subset_union_left fun x hx => by
      rw [sign_pos ((hCF x hx).trans_eq (hDd _).deriv), SignType.coe_one]))).and
    (hline (-1) C' hC' (hW1 (-1) C' subset_union_right fun x hx => by
      rw [sign_neg ((hDd _).deriv.symm.trans_lt (hCF' x hx)), SignType.coe_neg_one]))).and
        self_mem_nhdsWithin).exists
  have hδW : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent 1
      fun q => (⟨q, (δ • W) q⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M)) :=
    (ContMDiff.smul_section (contMDiff_const (c := δ)) hW).of_le (by simp)
  refine ⟨δ, c, hδ, hc0, hci, fun s hs x hx => ?_, fun s hs x hx => ?_, fun p hp =>
    ⟨(hc p hp).1.1, (hc p hp).2⟩⟩
  · refine (isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0) (by simp) hδW (hcW x)
      (hδC x hx) (by simp [hc0]) hs).trans ?_
    rw [one_mul]
  · refine (isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0) (by simp) hδW (hcW x)
      (hδC' x hx) (by simp [hc0]) hs).trans ?_
    rw [neg_one_mul, ← sub_eq_add_neg]

end Manifold
