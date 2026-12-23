/-
The gauged end weight of a stated tangle and the boundary relations of the stated skein module.
-/
import Canon.Lemmas.Skein.EndGauge
import Canon.Lemmas.Skein.EndWeightBoundary

/-!
# The gauged end weight and the boundary relations

The gauged end weight `Skein.StatedTangle.gaugedEndWeight` of a stated tangle of a surface, for a
gauge `G` of the ends over the boundary and a function `ρ` on the signs with `ρ(s)² s = 1`, and
the two boundary relations of the stated skein module.

* A trivial arc at the boundary with consecutive ends splits off as a factor: the union of a
  stated tangle `T` with a trivial arc whose higher end has the label `μ` and whose lower end
  the label `ν` has the gauged end weight `c₀ (ν - μ)` times that of `T`.
* For an exchange of states `(T₁, T₂, T₃)` at two consecutive ends, with the labels `μ`, `ν` on
  the higher and the lower end of `T₁`, the gauged end weights satisfy
  `w T₁ = w T₂ + c₀ (μ - ν) w T₃` when `3 = 0` in the ring of coefficients.

These are the relations of the end weight `Skein.StatedTangle.endWeight` of a surface with
connected boundary: on a component of the boundary with the sign `s` the two labels are
multiplied by `s`, and the two ends contribute the factor `ρ(s)²`.

## Main statements

* `Skein.EndGauge.notMem_uIcc`: the gauged heights over one component of the end locus do not
  separate those over another component.
* `Skein.StatedTangle.IsTrivialArcUnion.gaugedEndWeight_eq`
* `Skein.StatedTangle.IsStateExchange.gaugedEndWeight_eq`
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

section Gauge

variable {S : Type*} [TopologicalSpace S] {X : Set S}

/-- The gauged height of a point over one component of the end locus does not lie between the
gauged heights of two points over another component. -/
theorem EndGauge.notMem_uIcc (G : EndGauge X) {x y z : S} (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (hxy : connectedComponentIn X x = connectedComponentIn X y)
    (hxz : connectedComponentIn X x ≠ connectedComponentIn X z) (t u w : ℝ) :
    G.height (z, w) ∉ uIcc (G.height (x, t)) (G.height (y, u)) := by
  have hCX : connectedComponentIn X x ⊆ X := connectedComponentIn_subset X x
  have hpre : IsPreconnected (connectedComponentIn X x ×ˢ (univ : Set ℝ)) :=
    isPreconnected_connectedComponentIn.prod isPreconnected_univ
  have hcont : ContinuousOn (fun q : S × ℝ => G.height q - G.height (z, w))
      (connectedComponentIn X x ×ˢ (univ : Set ℝ)) :=
    (G.continuousOn_height.mono (prod_mono hCX subset_rfl)).sub continuousOn_const
  have hne : ∀ q ∈ connectedComponentIn X x ×ˢ (univ : Set ℝ),
      G.height q - G.height (z, w) ≠ 0 := by
    rintro ⟨q1, q2⟩ ⟨hq, -⟩ h0
    have hqq : connectedComponentIn X q1 = connectedComponentIn X x :=
      (connectedComponentIn_eq hq).symm
    exact G.height_ne q1 (hCX hq) z hz (by rw [hqq]; exact hxz) q2 w (sub_eq_zero.1 h0)
  have hxC : (x, t) ∈ connectedComponentIn X x ×ˢ (univ : Set ℝ) :=
    ⟨mem_connectedComponentIn hx, mem_univ _⟩
  have hyC : (y, u) ∈ connectedComponentIn X x ×ˢ (univ : Set ℝ) :=
    ⟨by rw [hxy]; exact mem_connectedComponentIn hy, mem_univ _⟩
  have hord := (hpre.image _ hcont).ordConnected
  intro hmem
  rcases mem_uIcc.1 hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨q, hq, hq0⟩ := hord.out (mem_image_of_mem _ hxC) (mem_image_of_mem _ hyC)
      (⟨sub_nonpos.2 h1, sub_nonneg.2 h2⟩ : (0 : ℝ) ∈ Icc _ _)
    exact hne q hq hq0
  · obtain ⟨q, hq, hq0⟩ := hord.out (mem_image_of_mem _ hyC) (mem_image_of_mem _ hxC)
      (⟨sub_nonpos.2 h1, sub_nonneg.2 h2⟩ : (0 : ℝ) ∈ Icc _ _)
    exact hne q hq hq0

end Gauge

section Add

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {R : Type*} [CommRing R]
  {m n' m' : ℕ} {c' : Fin n' → ℝ × ℝ → S × ℝ} {a' : Fin m' → ℝ × ℝ → S × ℝ}

/-- **The gauged weight of a tangle with two more ends**, read through a correspondence of its
ends with two ends `U ∋ u`, `V ∋ v` and the ends of another tangle: it is the weight of the
system of arcs of the other tangle with one more first arc, for the gauged heights and labels. -/
theorem IsTangleParam.gaugedWeight_comp_addEquiv (c₀ : R) (h' : IsTangleParam I X c' a')
    (G : EndGauge X) (σ' : Fin m' → Bool → ℤˣ) (g : Fin (m + 1) × Bool ≃ Fin m' × Bool)
    {u v : S × ℝ} (hu : u ∈ endSegment a' (g (0, false))) (hv : v ∈ endSegment a' (g (0, true)))
    (a : Fin m → ℝ × ℝ → S × ℝ)
    (hseg : ∀ k b, endSegment a' (g (k.succ, b)) = endSegment a (k, b)) {μ ν : ℤˣ}
    {σ : Fin m → Bool → ℤˣ} (hμ : σ' (g (0, false)).1 (g (0, false)).2 = μ)
    (hν : σ' (g (0, true)).1 (g (0, true)).2 = ν)
    (hσ : ∀ k b, σ' (g (k.succ, b)).1 (g (k.succ, b)).2 = σ k b) :
    EndWeight.weight c₀ (m + 1) (G.endHeight a' ∘ g) (G.endLabel a' σ' ∘ g) =
      EndWeight.weight c₀ (m + 1) (addHeight (G.height u) (G.height v) (G.endHeight a))
        (addLabel (G.sign u.1 * μ) (G.sign v.1 * ν) (G.endLabel a σ)) := by
  have hε : (G.endLabel a' σ' ∘ g) =
      addLabel (G.sign u.1 * μ) (G.sign v.1 * ν) (G.endLabel a σ) := by
    funext ⟨i, b⟩
    induction i using Fin.cases with
    | zero =>
      cases b
      · change G.sign _ * σ' (g (0, false)).1 (g (0, false)).2 = G.sign u.1 * μ
        rw [hμ, h'.fst_eq_of_mem_endSegment hu]
      · change G.sign _ * σ' (g (0, true)).1 (g (0, true)).2 = G.sign v.1 * ν
        rw [hν, h'.fst_eq_of_mem_endSegment hv]
    | succ k =>
      change G.sign _ * σ' (g (k.succ, b)).1 (g (k.succ, b)).2 = G.sign _ * σ k b
      rw [hσ k b, ← h'.fst_eq_of_mem_endSegment (hseg k b ▸ endMid_mem a (k, b))]
  rw [hε]
  refine EndWeight.weight_congr_order c₀ _ fun e e' => ?_
  have hpt : ∀ e : Fin (m + 1) × Bool, ∃ p ∈ endSegment a' (g e),
      G.height p = addHeight (G.height u) (G.height v) (G.endHeight a) e := by
    rintro ⟨i, b⟩
    induction i using Fin.cases with
    | zero =>
      cases b
      · exact ⟨u, hu, rfl⟩
      · exact ⟨v, hv, rfl⟩
    | succ k => exact ⟨a k (endParam b, 0), hseg k b ▸ endMid_mem a (k, b), rfl⟩
  by_cases hee : e = e'
  · subst hee
    simp
  · obtain ⟨p, hp, hp2⟩ := hpt e
    obtain ⟨p', hp', hp2'⟩ := hpt e'
    rw [← hp2, ← hp2']
    exact (h'.gauge_lt_iff G (fun hgg => hee (g.injective hgg)) hp hp').symm

/-- **The factor of the ends of a tangle with two more ends.** -/
theorem IsTangleParam.endFactor_addEquiv (h' : IsTangleParam I X c' a') (G : EndGauge X)
    (ρ : ℤˣ → R) (g : Fin (m + 1) × Bool ≃ Fin m' × Bool) {u v : S × ℝ}
    (hu : u ∈ endSegment a' (g (0, false))) (hv : v ∈ endSegment a' (g (0, true)))
    (a : Fin m → ℝ × ℝ → S × ℝ)
    (hseg : ∀ k b, endSegment a' (g (k.succ, b)) = endSegment a (k, b)) :
    G.endFactor ρ a' = ρ (G.sign u.1) * ρ (G.sign v.1) * G.endFactor ρ a := by
  have h1 : G.endFactor ρ a' =
      ∏ e : Fin (m + 1) × Bool, ρ (G.sign (a' (g e).1 (endParam (g e).2, 0)).1) :=
    (Fintype.prod_equiv g _ _ fun e => rfl).symm
  rw [h1, Fintype.prod_prod_type, Fin.prod_univ_succ, EndGauge.endFactor, Fintype.prod_prod_type]
  congr 1
  · rw [Fintype.prod_bool, ← h'.fst_eq_of_mem_endSegment hu, ← h'.fst_eq_of_mem_endSegment hv,
      mul_comm]
  · refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun b _ => ?_
    rw [← h'.fst_eq_of_mem_endSegment (hseg k b ▸ endMid_mem a (k, b))]

end Add

/-! ### The boundary relations -/

section Relations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {R : Type*} [CommRing R]

/-- The images of the boundary points of the half-plane under a chart of the surface at a
boundary point lie on one connected component of the boundary. -/
theorem IsOrientedHalfDisc.connectedComponentIn_eq {o : Manifold.Orientation I S}
    {ψ : EuclideanHalfSpace 2 → S} (hψ : IsOrientedHalfDisc o ψ) (b : ℝ) :
    connectedComponentIn (I.boundary S) (ψ (halfPlanePt 0 b)) =
      connectedComponentIn (I.boundary S) (ψ 0) := by
  have hcont : Continuous fun b : ℝ => ψ (halfPlanePt 0 b) :=
    hψ.1.continuous.comp (continuous_halfPlanePt.comp (continuous_const.prodMk continuous_id))
  have hpre : IsPreconnected ((fun b : ℝ => ψ (halfPlanePt 0 b)) '' univ) :=
    isPreconnected_univ.image _ hcont.continuousOn
  have hsub : (fun b : ℝ => ψ (halfPlanePt 0 b)) '' univ ⊆ I.boundary S := by
    rintro _ ⟨b, -, rfl⟩
    exact (hψ.2.2.2 _).2 (by rw [halfPlanePt_val_zero, max_self])
  have h0 : ψ 0 ∈ (fun b : ℝ => ψ (halfPlanePt 0 b)) '' univ :=
    ⟨0, mem_univ _, (congrArg ψ (eq_halfPlanePt_zero (x := 0) (b := 0) rfl rfl)).symm⟩
  exact (_root_.connectedComponentIn_eq
    (hpre.subset_connectedComponentIn h0 hsub (mem_image_of_mem _ (mem_univ b)))).symm

omit [IsManifold I ∞ S] in
/-- If no end lies between the images of the two standard ends, then no boundary point of the
set has a gauged height between the gauged heights of the two ends. -/
theorem NoEndBetween.gauge_notMem_uIcc {B : Set (S × ℝ)} {ψ : EuclideanHalfSpace 2 → S}
    {f : ℝ → ℝ}
    (hno : NoEndBetween I B (ψ 0) (Prod.map ψ f '' lowerEnd) (Prod.map ψ f '' upperEnd))
    (G : EndGauge (I.boundary S)) (hu : ψ (halfPlanePt 0 (-1)) ∈ I.boundary S)
    (hv : ψ (halfPlanePt 0 1) ∈ I.boundary S)
    (hcu : connectedComponentIn (I.boundary S) (ψ (halfPlanePt 0 (-1))) =
      connectedComponentIn (I.boundary S) (ψ 0))
    (hcv : connectedComponentIn (I.boundary S) (ψ (halfPlanePt 0 1)) =
      connectedComponentIn (I.boundary S) (ψ 0)) (hf : f 0 < f 1)
    {p : S × ℝ} (hp : p ∈ B) (hpb : p.1 ∈ I.boundary S) :
    G.height p ∉ uIcc (G.height (ψ (halfPlanePt 0 (-1)), f 1))
      (G.height (ψ (halfPlanePt 0 1), f 0)) := by
  by_cases hcc : connectedComponentIn (I.boundary S) p.1 =
      connectedComponentIn (I.boundary S) (ψ 0)
  · have hnot := hno p hp hpb hcc _ mem_image_lowerEnd _ mem_image_upperEnd
    have h1 : G.height p < G.height (ψ (halfPlanePt 0 1), f 0) ↔ p.2 < f 0 :=
      G.height_lt_iff p.1 hpb _ hv (hcc.trans hcv.symm) p.2 (f 0)
    have h2 : G.height (ψ (halfPlanePt 0 (-1)), f 1) < G.height p ↔ f 1 < p.2 :=
      G.height_lt_iff _ hu p.1 hpb (hcu.trans hcc.symm) (f 1) p.2
    have h0 : G.height (ψ (halfPlanePt 0 1), f 0) < G.height (ψ (halfPlanePt 0 (-1)), f 1) :=
      (G.height_lt_iff _ hv _ hu (hcv.trans hcu.symm) (f 0) (f 1)).2 hf
    intro hmem
    apply hnot
    rcases mem_uIcc.1 hmem with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact absurd (h3.trans h4) (not_le.2 h0)
    · exact ⟨not_lt.1 fun hlt => not_lt.2 h3 (h1.2 hlt),
        not_lt.1 fun hlt => not_lt.2 h4 (h2.2 hlt)⟩
  · exact G.notMem_uIcc hu hv hpb (hcu.trans hcv.symm) (fun h => hcc (h.symm.trans hcu)) _ _ _

variable [T2Space S]

/-- **A trivial arc with consecutive ends splits off.**  Let `ρ(s)² s = 1` for both signs `s`.  If
`T'` is the union of the stated tangle `T` with a trivial arc at the boundary whose higher end
has the label `μ` and whose lower end the label `ν`, then the gauged end weight of `T'` is
`c₀ (ν - μ)` times the gauged end weight of `T`. -/
theorem StatedTangle.IsTrivialArcUnion.gaugedEndWeight_eq (G : EndGauge (I.boundary S))
    (ρ : ℤˣ → R) (hρ : ∀ s : ℤˣ, ρ s ^ 2 * ((s : ℤ) : R) = 1) (c₀ : R)
    {o : Manifold.Orientation I S} {μ ν : ℤˣ}
    {T T' : StatedTangle I (I.boundary S) ℤˣ} (h : T.IsTrivialArcUnion o μ ν T') :
    T'.gaugedEndWeight G ρ c₀ =
      c₀ * (((ν : ℤ) : R) - ((μ : ℤ) : R)) * T.gaugedEndWeight G ρ c₀ := by
  obtain ⟨ψ, f, hψ, hf, hdisj, hno, hB', he'⟩ := h
  obtain ⟨n, m, c, a, σ, hpar, hB, he⟩ := T.2
  obtain ⟨n', m', c', a', σ', hpar', hB'', he''⟩ := T'.2
  have hfc : Continuous f := hf.1.continuous
  have hf01 : f 0 < f 1 := strictMono_of_deriv_pos hf.2 zero_lt_one
  have hbu : ψ (halfPlanePt 0 (-1)) ∈ I.boundary S :=
    (hψ.2.2.2 _).2 (by rw [halfPlanePt_val_zero, max_self])
  have hbv : ψ (halfPlanePt 0 1) ∈ I.boundary S :=
    (hψ.2.2.2 _).2 (by rw [halfPlanePt_val_zero, max_self])
  have hcu := hψ.connectedComponentIn_eq (-1)
  have hcv := hψ.connectedComponentIn_eq 1
  have hU : Disjoint (Prod.map ψ f '' upperEnd) (bandSystemSet c a) :=
    hB ▸ hdisj.mono_left (image_mono upperEnd_subset_standardHalfBall)
  have hV : Disjoint (Prod.map ψ f '' lowerEnd) (bandSystemSet c a) :=
    hB ▸ hdisj.mono_left (image_mono lowerEnd_subset_standardHalfBall)
  have hE : ⋃ e, endSegment a' e =
      Prod.map ψ f '' upperEnd ∪ Prod.map ψ f '' lowerEnd ∪ ⋃ e, endSegment a e := by
    rw [hpar'.iUnion_endSegment, ← hpar'.setOf_exists_mem_bandEnds σ', ← he'', he',
      setOf_exists_mem_addEnds, he, hpar.setOf_exists_mem_bandEnds σ, hpar.iUnion_endSegment]
  obtain ⟨g, hgU, hgV, hgk⟩ := hpar.exists_addEquiv hpar' (isConnected_image_upperEnd hfc)
    (isClosed_image_upperEnd hfc) (isConnected_image_lowerEnd hfc) (isClosed_image_lowerEnd hfc)
    (disjoint_image_upperEnd_lowerEnd hψ.2.2.1) hU hV hE
  have hσ' : bandEnds a' σ' = addEnds (bandEnds a σ) (Prod.map ψ f '' upperEnd)
      (Prod.map ψ f '' lowerEnd) μ ν := by
    rw [← he'', he', he]
  have hu : (ψ (halfPlanePt 0 (-1)), f 1) ∈ endSegment a' (g (0, false)) :=
    hgU ▸ mem_image_upperEnd
  have hv : (ψ (halfPlanePt 0 1), f 0) ∈ endSegment a' (g (0, true)) :=
    hgV ▸ mem_image_lowerEnd
  have hμ : σ' (g (0, false)).1 (g (0, false)).2 = μ :=
    hpar'.label_eq_of_mem_addEnds hσ' hu (Or.inl (Or.inr ⟨mem_image_upperEnd, rfl⟩))
  have hν : σ' (g (0, true)).1 (g (0, true)).2 = ν :=
    hpar'.label_eq_of_mem_addEnds hσ' hv (Or.inr ⟨mem_image_lowerEnd, rfl⟩)
  have hσk : ∀ k b, σ' (g (k.succ, b)).1 (g (k.succ, b)).2 = σ k b := fun k b =>
    hpar'.label_eq_of_mem_addEnds hσ' (hgk k b ▸ endMid_mem a (k, b))
      (Or.inl (Or.inl (mem_bandEnds_iff.2 ⟨(k, b), rfl, 0, ⟨by norm_num, by norm_num⟩, rfl⟩)))
  have hsubT : ∀ k : Fin m, a k '' bandRect ⊆ bandSystemSet c' a' := by
    intro k y hy
    rw [← hB'', hB', hB]
    exact Or.inl (Or.inr (mem_iUnion.2 ⟨k, hy⟩))
  have key : ∀ k : Fin m, (g (k.succ, false)).1 = (g (k.succ, true)).1 := by
    intro k
    have hJ : Joined (bandSystemSet c' a') (a k (endParam false, 0))
        (a k (endParam true, 0)) :=
      Joined.of_isPreconnected (hpar.isPreconnected_strip k le_rfl le_rfl) (hsubT k)
        ⟨_, endParam_mem_bandRect false ⟨by norm_num, by norm_num⟩, rfl⟩
        ⟨_, endParam_mem_bandRect true ⟨by norm_num, by norm_num⟩, rfl⟩
    exact (hpar'.joined_endSegment_iff (hgk k false ▸ endMid_mem a (k, false))
      (hgk k true ▸ endMid_mem a (k, true))).1 hJ
  have hg : ∀ i j : Fin (m + 1), i ≠ j → (g (i, false)).1 = (g (i, true)).1 ∨
      (g (j, false)).1 = (g (j, true)).1 := by
    intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ k => exact Or.inr (key k)
    | succ k => exact Or.inl (key k)
  have hb : ∀ e : Fin m × Bool, G.endHeight a e ∉
      uIcc (G.height (ψ (halfPlanePt 0 (-1)), f 1)) (G.height (ψ (halfPlanePt 0 1), f 0)) :=
    fun e => hno.gauge_notMem_uIcc G hbu hbv hcu hcv hf01
      (hB ▸ (hpar.endSegment_subset e (endMid_mem a e)).1) (hpar.end_mem e)
  have hlt : G.height (ψ (halfPlanePt 0 1), f 0) < G.height (ψ (halfPlanePt 0 (-1)), f 1) :=
    (G.height_lt_iff _ hbv _ hbu (hcv.trans hcu.symm) (f 0) (f 1)).2 hf01
  have hs : SignType.sign (G.height (ψ (halfPlanePt 0 1), f 0) -
      G.height (ψ (halfPlanePt 0 (-1)), f 1)) = -1 := sign_neg (sub_neg.2 hlt)
  have hsign : G.sign (ψ (halfPlanePt 0 1)) = G.sign (ψ (halfPlanePt 0 (-1))) :=
    G.sign_eq _ hbv _ hbu (hcv.trans hcu.symm)
  have hρ' := hρ (G.sign (ψ (halfPlanePt 0 (-1))))
  rw [T'.gaugedEndWeight_eq G ρ c₀ hpar' hB'' he'', T.gaugedEndWeight_eq G ρ c₀ hpar hB he,
    EndGauge.paramWeight, EndGauge.paramWeight,
    ← EndWeight.weight_comp_equiv c₀ (G.endHeight a') (G.endLabel a' σ') g hg,
    hpar'.gaugedWeight_comp_addEquiv c₀ G σ' g hu hv a hgk hμ hν hσk,
    weight_addHeight c₀ _ _ _ _ _ _ hb, hs, hpar'.endFactor_addEquiv G ρ g hu hv a hgk]
  dsimp only
  rw [hsign]
  simp only [SignType.coe_neg_one, Int.cast_neg, Int.cast_one, Units.val_mul, Int.cast_mul]
  linear_combination (c₀ * (((ν : ℤ) : R) - ((μ : ℤ) : R)) *
    (G.endFactor ρ a * EndWeight.weight c₀ m (G.endHeight a) (G.endLabel a σ))) * hρ'

/-- **The gauged end weights of an exchange of states.**  Let `ρ(s)² s = 1` for both signs `s`
and let `3 = 0` in the ring of coefficients.  For an exchange of states `(T₁, T₂, T₃)` at two
consecutive ends, where `T₁` has the label `μ` on the higher and the label `ν` on the lower of
the two ends, `T₂` has the two labels exchanged and `T₃` has a cap in place of the two strands,
the gauged end weight of `T₁` is that of `T₂` plus `c₀ (μ - ν)` times that of `T₃`. -/
theorem StatedTangle.IsStateExchange.gaugedEndWeight_eq (G : EndGauge (I.boundary S))
    (ρ : ℤˣ → R) (hρ : ∀ s : ℤˣ, ρ s ^ 2 * ((s : ℤ) : R) = 1) (c₀ : R) (h3 : (3 : R) = 0)
    {o : Manifold.Orientation I S} {μ ν : ℤˣ}
    {T₁ T₂ T₃ : StatedTangle I (I.boundary S) ℤˣ}
    (h : StatedTangle.IsStateExchange o μ ν T₁ T₂ T₃) :
    T₁.gaugedEndWeight G ρ c₀ =
      T₂.gaugedEndWeight G ρ c₀ +
        c₀ * (((μ : ℤ) : R) - ((ν : ℤ) : R)) * T₃.gaugedEndWeight G ρ c₀ := by
  obtain ⟨ψ, f, hψ, hf, h1B, h3B, hout, hB21, hno, he1, he2⟩ := h
  obtain ⟨n₃, m, c₃, a₃, σ₃, hpar₃, hB₃, he₃⟩ := T₃.2
  obtain ⟨n₁, m₁, c₁, a₁, σ₁, hpar₁, hB₁, he₁⟩ := T₁.2
  obtain ⟨σ₂, he₂⟩ := T₂.exists_labels_of_bands_eq hpar₁ (hB21.trans hB₁)
  have hfc : Continuous f := hf.1.continuous
  have hf01 : f 0 < f 1 := strictMono_of_deriv_pos hf.2 zero_lt_one
  have hbu : ψ (halfPlanePt 0 (-1)) ∈ I.boundary S :=
    (hψ.2.2.2 _).2 (by rw [halfPlanePt_val_zero, max_self])
  have hbv : ψ (halfPlanePt 0 1) ∈ I.boundary S :=
    (hψ.2.2.2 _).2 (by rw [halfPlanePt_val_zero, max_self])
  have hcu := hψ.connectedComponentIn_eq (-1)
  have hcv := hψ.connectedComponentIn_eq 1
  have hsign : G.sign (ψ (halfPlanePt 0 1)) = G.sign (ψ (halfPlanePt 0 (-1))) :=
    G.sign_eq _ hbv _ hbu (hcv.trans hcu.symm)
  have hcapB : ∀ y ∈ T₃.1.1, y ∈ Prod.map ψ f '' standardHalfBall →
      y ∈ Prod.map ψ f '' (endCap ∩ standardHalfBall) := fun y hy hyB => h3B ▸ ⟨hy, hyB⟩
  -- the two ends do not meet the third tangle
  have hU : Disjoint (Prod.map ψ f '' upperEnd) (bandSystemSet c₃ a₃) := by
    rw [← hB₃, image_upperEnd, Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩
    exact notMem_of_inter_eq_image_endCap hψ.2.2.1 h3B (by norm_num)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hV : Disjoint (Prod.map ψ f '' lowerEnd) (bandSystemSet c₃ a₃) := by
    rw [← hB₃, image_lowerEnd, Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩
    exact notMem_of_inter_eq_image_endCap hψ.2.2.1 h3B (by norm_num)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- the ends of the first tangle
  have hE : ⋃ e, endSegment a₁ e =
      Prod.map ψ f '' upperEnd ∪ Prod.map ψ f '' lowerEnd ∪ ⋃ e, endSegment a₃ e := by
    rw [hpar₁.iUnion_endSegment, ← hpar₁.setOf_exists_mem_bandEnds σ₁, ← he₁, he1,
      setOf_exists_mem_addEnds, he₃, hpar₃.setOf_exists_mem_bandEnds σ₃, hpar₃.iUnion_endSegment]
  obtain ⟨g, hgU, hgV, hgk⟩ := hpar₃.exists_addEquiv hpar₁ (isConnected_image_upperEnd hfc)
    (isClosed_image_upperEnd hfc) (isConnected_image_lowerEnd hfc) (isClosed_image_lowerEnd hfc)
    (disjoint_image_upperEnd_lowerEnd hψ.2.2.1) hU hV hE
  have hσ1 : bandEnds a₁ σ₁ = addEnds (bandEnds a₃ σ₃) (Prod.map ψ f '' upperEnd)
      (Prod.map ψ f '' lowerEnd) μ ν := by
    rw [← he₁, he1, he₃]
  have hσ2 : bandEnds a₁ σ₂ = addEnds (bandEnds a₃ σ₃) (Prod.map ψ f '' upperEnd)
      (Prod.map ψ f '' lowerEnd) ν μ := by
    rw [← he₂, he2, he₃]
  have hu : (ψ (halfPlanePt 0 (-1)), f 1) ∈ endSegment a₁ (g (0, false)) :=
    hgU ▸ mem_image_upperEnd
  have hv : (ψ (halfPlanePt 0 1), f 0) ∈ endSegment a₁ (g (0, true)) :=
    hgV ▸ mem_image_lowerEnd
  have hmidk : ∀ k b, a₃ k (endParam b, 0) ∈ endSegment a₁ (g (k.succ, b)) := fun k b =>
    hgk k b ▸ endMid_mem a₃ (k, b)
  have hmemk : ∀ (k : Fin m) (b : Bool) (μ' ν' : ℤˣ), a₃ k (endParam b, 0) ∈
      addEnds (bandEnds a₃ σ₃) (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ' ν'
        (σ₃ k b) := fun k b _ _ =>
    Or.inl (Or.inl (mem_bandEnds_iff.2 ⟨(k, b), rfl, 0, ⟨by norm_num, by norm_num⟩, rfl⟩))
  have hμ1 : σ₁ (g (0, false)).1 (g (0, false)).2 = μ :=
    hpar₁.label_eq_of_mem_addEnds hσ1 hu (Or.inl (Or.inr ⟨mem_image_upperEnd, rfl⟩))
  have hν1 : σ₁ (g (0, true)).1 (g (0, true)).2 = ν :=
    hpar₁.label_eq_of_mem_addEnds hσ1 hv (Or.inr ⟨mem_image_lowerEnd, rfl⟩)
  have hk1 : ∀ k b, σ₁ (g (k.succ, b)).1 (g (k.succ, b)).2 = σ₃ k b := fun k b =>
    hpar₁.label_eq_of_mem_addEnds hσ1 (hmidk k b) (hmemk k b μ ν)
  have hμ2 : σ₂ (g (0, false)).1 (g (0, false)).2 = ν :=
    hpar₁.label_eq_of_mem_addEnds hσ2 hu (Or.inl (Or.inr ⟨mem_image_upperEnd, rfl⟩))
  have hν2 : σ₂ (g (0, true)).1 (g (0, true)).2 = μ :=
    hpar₁.label_eq_of_mem_addEnds hσ2 hv (Or.inr ⟨mem_image_lowerEnd, rfl⟩)
  have hk2 : ∀ k b, σ₂ (g (k.succ, b)).1 (g (k.succ, b)).2 = σ₃ k b := fun k b =>
    hpar₁.label_eq_of_mem_addEnds hσ2 (hmidk k b) (hmemk k b ν μ)
  -- the weights of the system of the third tangle with one more arc
  have hb : ∀ e : Fin m × Bool, G.endHeight a₃ e ∉
      uIcc (G.height (ψ (halfPlanePt 0 (-1)), f 1)) (G.height (ψ (halfPlanePt 0 1), f 0)) :=
    fun e => hno.gauge_notMem_uIcc G hbu hbv hcu hcv hf01
      (hB₃ ▸ (hpar₃.endSegment_subset e (endMid_mem a₃ e)).1) (hpar₃.end_mem e)
  have hlt : G.height (ψ (halfPlanePt 0 1), f 0) < G.height (ψ (halfPlanePt 0 (-1)), f 1) :=
    (G.height_lt_iff _ hbv _ hbu (hcv.trans hcu.symm) (f 0) (f 1)).2 hf01
  have hs : SignType.sign (G.height (ψ (halfPlanePt 0 1), f 0) -
      G.height (ψ (halfPlanePt 0 (-1)), f 1)) = -1 := sign_neg (sub_neg.2 hlt)
  have W1 : EndWeight.weight c₀ (m + 1) (G.endHeight a₁ ∘ g) (G.endLabel a₁ σ₁ ∘ g) =
      c₀ * (((G.sign (ψ (halfPlanePt 0 (-1))) : ℤ) : R) * (((ν : ℤ) : R) - ((μ : ℤ) : R))) *
        EndWeight.weight c₀ m (G.endHeight a₃) (G.endLabel a₃ σ₃) := by
    rw [hpar₁.gaugedWeight_comp_addEquiv c₀ G σ₁ g hu hv a₃ hgk hμ1 hν1 hk1,
      weight_addHeight c₀ _ _ _ _ _ _ hb, hs]
    dsimp only
    rw [hsign]
    simp only [SignType.coe_neg_one, Int.cast_neg, Int.cast_one, Units.val_mul, Int.cast_mul]
    ring
  have W2 : EndWeight.weight c₀ (m + 1) (G.endHeight a₁ ∘ g) (G.endLabel a₁ σ₂ ∘ g) =
      c₀ * (((G.sign (ψ (halfPlanePt 0 (-1))) : ℤ) : R) * (((μ : ℤ) : R) - ((ν : ℤ) : R))) *
        EndWeight.weight c₀ m (G.endHeight a₃) (G.endLabel a₃ σ₃) := by
    rw [hpar₁.gaugedWeight_comp_addEquiv c₀ G σ₂ g hu hv a₃ hgk hμ2 hν2 hk2,
      weight_addHeight c₀ _ _ _ _ _ _ hb, hs]
    dsimp only
    rw [hsign]
    simp only [SignType.coe_neg_one, Int.cast_neg, Int.cast_one, Units.val_mul, Int.cast_mul]
    ring
  -- the arcs of the third tangle, but at most one, are arcs of the first
  have hCpre : IsPreconnected (Prod.map ψ f '' (endCap ∩ standardHalfBall)) :=
    isPreconnected_endCap_inter_standardHalfBall.image _
      ((hψ.1.continuous.prodMap hfc).continuousOn)
  have hC3 : Prod.map ψ f '' (endCap ∩ standardHalfBall) ⊆ bandSystemSet c₃ a₃ := by
    rw [← hB₃, ← h3B]
    exact inter_subset_left
  have hone : ∀ k k' : Fin m,
      (a₃ k '' bandRect ∩ Prod.map ψ f '' (endCap ∩ standardHalfBall)).Nonempty →
      (a₃ k' '' bandRect ∩ Prod.map ψ f '' (endCap ∩ standardHalfBall)).Nonempty → k = k' := by
    rintro k k' ⟨y, hy, hyC⟩ ⟨y', hy', hyC'⟩
    have hj : Joined (bandSystemSet c₃ a₃) y y' := Joined.of_isPreconnected hCpre hC3 hyC hyC'
    obtain ⟨p, hp, hpe⟩ := hpar₃.mem_arc_of_joined hy hj
    obtain ⟨p', hp', hpe'⟩ := hy'
    exact (hpar₃.1.2.2.2.1 k k' p hp p' hp' (hpe.trans hpe'.symm)).1
  have hresp : ∀ k : Fin m,
      ¬ (a₃ k '' bandRect ∩ Prod.map ψ f '' (endCap ∩ standardHalfBall)).Nonempty →
      (g (k.succ, false)).1 = (g (k.succ, true)).1 := by
    intro k hk
    have hsub : a₃ k '' bandRect ⊆ bandSystemSet c₁ a₁ := by
      intro y hy
      have hy3 : y ∈ T₃.1.1 := hB₃ ▸ Or.inr (mem_iUnion.2 ⟨k, hy⟩)
      have hyB : y ∉ Prod.map ψ f '' standardHalfBall := fun hyB =>
        hk ⟨y, hy, hcapB y hy3 hyB⟩
      have hy1 : y ∈ T₁.1.1 \ Prod.map ψ f '' standardHalfBall := hout ▸ ⟨hy3, hyB⟩
      exact hB₁ ▸ hy1.1
    have hJ : Joined (bandSystemSet c₁ a₁) (a₃ k (endParam false, 0))
        (a₃ k (endParam true, 0)) :=
      Joined.of_isPreconnected (hpar₃.isPreconnected_strip k le_rfl le_rfl) hsub
        ⟨_, endParam_mem_bandRect false ⟨by norm_num, by norm_num⟩, rfl⟩
        ⟨_, endParam_mem_bandRect true ⟨by norm_num, by norm_num⟩, rfl⟩
    exact (hpar₁.joined_endSegment_iff (hmidk k false) (hmidk k true)).1 hJ
  obtain ⟨kc, hkc⟩ : ∃ kc : Option (Fin m), ∀ k : Fin m, some k ≠ kc →
      (g (k.succ, false)).1 = (g (k.succ, true)).1 := by
    by_cases hex : ∃ k, (a₃ k '' bandRect ∩ Prod.map ψ f '' (endCap ∩ standardHalfBall)).Nonempty
    · obtain ⟨k₀, hk₀⟩ := hex
      exact ⟨some k₀, fun k hk => hresp k fun hkC => hk (congrArg some (hone k k₀ hkC hk₀))⟩
    · exact ⟨none, fun k _ => hresp k fun hkC => hex ⟨k, hkC⟩⟩
  -- a bijection that respects the first arc respects all arcs but at most one
  have hall : ∀ G : Fin (m + 1) × Bool ≃ Fin m₁ × Bool,
      (G (0, false)).1 = (G (0, true)).1 →
      (∀ k : Fin m, some k ≠ kc → (G (k.succ, false)).1 = (G (k.succ, true)).1) →
      ∀ i j : Fin (m + 1), i ≠ j → (G (i, false)).1 = (G (i, true)).1 ∨
        (G (j, false)).1 = (G (j, true)).1 := by
    intro G hG0 hGk i j hij
    by_contra hcon
    rw [not_or] at hcon
    have hexc : ∀ i : Fin (m + 1), ¬ (G (i, false)).1 = (G (i, true)).1 →
        ∃ k : Fin m, i = k.succ ∧ some k = kc := by
      intro i hi
      induction i using Fin.cases with
      | zero => exact absurd hG0 hi
      | succ k => exact ⟨k, rfl, by_contra fun hk => hi (hGk k hk)⟩
    obtain ⟨k, rfl, hk⟩ := hexc i hcon.1
    obtain ⟨k', rfl, hk'⟩ := hexc j hcon.2
    exact hij (congrArg Fin.succ (Option.some_injective _ (hk.trans hk'.symm)))
  have hrel : EndWeight.weight c₀ m₁ (G.endHeight a₁) (G.endLabel a₁ σ₁) =
      EndWeight.weight c₀ m₁ (G.endHeight a₁) (G.endLabel a₁ σ₂) +
        c₀ * (((G.sign (ψ (halfPlanePt 0 (-1))) : ℤ) : R) * (((μ : ℤ) : R) - ((ν : ℤ) : R))) *
          EndWeight.weight c₀ m (G.endHeight a₃) (G.endLabel a₃ σ₃) := by
    by_cases hA : (g (0, false)).1 = (g (0, true)).1
    · -- the two strands belong to one arc
      have hg := hall g hA hkc
      rw [← EndWeight.weight_comp_equiv c₀ (G.endHeight a₁) (G.endLabel a₁ σ₁) g hg,
        ← EndWeight.weight_comp_equiv c₀ (G.endHeight a₁) (G.endLabel a₁ σ₂) g hg, W1, W2]
      linear_combination (c₀ * (((G.sign (ψ (halfPlanePt 0 (-1))) : ℤ) : R) *
        (((ν : ℤ) : R) - ((μ : ℤ) : R))) *
        EndWeight.weight c₀ m (G.endHeight a₃) (G.endLabel a₃ σ₃)) * h3
    · -- the two strands belong to two different arcs
      obtain ⟨eU, heU⟩ : ∃ eU, g (0, false) = eU := ⟨_, rfl⟩
      obtain ⟨eV, heV⟩ : ∃ eV, g (0, true) = eV := ⟨_, rfl⟩
      rw [heU] at hμ1 hμ2
      rw [heV] at hν1 hν2
      rw [heU, heV] at hA
      have hne : eU ≠ eV := fun h => hA (congrArg Prod.fst h)
      have hnotU : ∀ (k : Fin m) (b : Bool), g (k.succ, b) ≠ eU := fun k b h =>
        Fin.succ_ne_zero k (congrArg Prod.fst (g.injective (h.trans heU.symm)))
      have hnotV : ∀ (k : Fin m) (b : Bool), g (k.succ, b) ≠ eV := fun k b h =>
        Fin.succ_ne_zero k (congrArg Prod.fst (g.injective (h.trans heV.symm)))
      -- the signs of the points under the two ends
      have hsU : G.sign (a₁ eU.1 (endParam eU.2, 0)).1 = G.sign (ψ (halfPlanePt 0 (-1))) := by
        rw [← hpar₁.fst_eq_of_mem_endSegment (heU ▸ hu)]
      have hsV : G.sign (a₁ eV.1 (endParam eV.2, 0)).1 = G.sign (ψ (halfPlanePt 0 (-1))) := by
        rw [← hpar₁.fst_eq_of_mem_endSegment (heV ▸ hv)]
        exact hsign
      -- the labels of the second tangle
      have hσt : G.endLabel a₁ σ₂ = G.endLabel a₁ σ₁ ∘ Equiv.swap eU eV := by
        funext e
        obtain ⟨⟨i, b⟩, rfl⟩ := g.surjective e
        rw [Function.comp_apply]
        induction i using Fin.cases with
        | zero =>
          cases b
          · rw [heU, Equiv.swap_apply_left, EndGauge.endLabel, EndGauge.endLabel, hsU, hsV,
              hμ2, hν1]
          · rw [heV, Equiv.swap_apply_right, EndGauge.endLabel, EndGauge.endLabel, hsU, hsV,
              hν2, hμ1]
        | succ k =>
          rw [Equiv.swap_apply_of_ne_of_ne (hnotU k b) (hnotV k b), EndGauge.endLabel,
            EndGauge.endLabel, hk2 k b, hk1 k b]
      have key := EndWeight.weight_add_swap_add_swap c₀ (G.endHeight a₁) (G.endLabel a₁ σ₁) hA
        (!eU.2) eV.2
      rw [Bool.not_not] at key
      -- the second tangle: the two heights exchanged
      have hT2 : EndWeight.weight c₀ m₁ (G.endHeight a₁) (G.endLabel a₁ σ₂) =
          -EndWeight.weight c₀ m₁ (G.endHeight a₁ ∘ Equiv.swap eU eV)
            (G.endLabel a₁ σ₁ ∘ Equiv.swap eU eV) := by
        have h1 := EndWeight.weight_comp_perm_heights c₀ (G.endHeight a₁ ∘ Equiv.swap eU eV)
          (G.endLabel a₁ σ₁ ∘ Equiv.swap eU eV) (Equiv.swap eU eV)
        have h2 : (G.endHeight a₁ ∘ Equiv.swap eU eV) ∘ Equiv.swap eU eV = G.endHeight a₁ := by
          funext e
          simp
        rw [h2, Equiv.Perm.sign_swap hne] at h1
        rw [hσt, h1]
        simp
      -- the cap: the other pairing of the four ends
      have hY : EndWeight.weight c₀ m₁ (G.endHeight a₁ ∘ Equiv.swap eU (eV.1, !eV.2))
          (G.endLabel a₁ σ₁ ∘ Equiv.swap eU (eV.1, !eV.2)) =
          c₀ * (((G.sign (ψ (halfPlanePt 0 (-1))) : ℤ) : R) * (((ν : ℤ) : R) - ((μ : ℤ) : R))) *
            EndWeight.weight c₀ m (G.endHeight a₃) (G.endLabel a₃ σ₃) := by
        have hVV : eV ≠ (eV.1, !eV.2) := fun h => by
          have := congrArg Prod.snd h
          simp at this
        have hG0 : ((g.trans (Equiv.swap eU (eV.1, !eV.2))) (0, false)).1 =
            ((g.trans (Equiv.swap eU (eV.1, !eV.2))) (0, true)).1 := by
          rw [Equiv.trans_apply, Equiv.trans_apply, heU, heV, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hne.symm hVV]
        have hGk : ∀ k : Fin m, some k ≠ kc →
            ((g.trans (Equiv.swap eU (eV.1, !eV.2))) (k.succ, false)).1 =
              ((g.trans (Equiv.swap eU (eV.1, !eV.2))) (k.succ, true)).1 := by
          intro k hk
          have h12 := hkc k hk
          have hne12 : g (k.succ, false) ≠ g (k.succ, true) := fun h => by
            have := congrArg Prod.snd (g.injective h)
            simp at this
          have hfix : ∀ b : Bool, g (k.succ, b) ≠ (eV.1, !eV.2) := by
            intro b hb'
            -- the other end of the arc would be the lower standard end
            have hother : g (k.succ, !b) = eV := by
              have h1 : (g (k.succ, !b)).1 = eV.1 := by
                have : (g (k.succ, !b)).1 = (g (k.succ, b)).1 := by
                  cases b
                  · exact h12.symm
                  · exact h12
                rw [this, hb']
              have h2 : (g (k.succ, !b)).2 = eV.2 := by
                have hdiff : g (k.succ, !b) ≠ g (k.succ, b) := fun h => by
                  have := congrArg Prod.snd (g.injective h)
                  simp at this
                by_contra hcon
                apply hdiff
                rw [hb']
                refine Prod.ext h1 ?_
                revert hcon
                generalize (g (k.succ, !b)).2 = x
                generalize eV.2 = y
                cases x <;> cases y <;> simp
              exact Prod.ext h1 h2
            exact hnotV k (!b) hother
          rw [Equiv.trans_apply, Equiv.trans_apply,
            Equiv.swap_apply_of_ne_of_ne (hnotU k false) (hfix false),
            Equiv.swap_apply_of_ne_of_ne (hnotU k true) (hfix true)]
          exact h12
        have h1 := EndWeight.weight_comp_equiv c₀ (G.endHeight a₁ ∘ Equiv.swap eU (eV.1, !eV.2))
          (G.endLabel a₁ σ₁ ∘ Equiv.swap eU (eV.1, !eV.2))
          (g.trans (Equiv.swap eU (eV.1, !eV.2))) (hall _ hG0 hGk)
        have h2 : (G.endHeight a₁ ∘ Equiv.swap eU (eV.1, !eV.2)) ∘
            (g.trans (Equiv.swap eU (eV.1, !eV.2))) = G.endHeight a₁ ∘ g := by
          funext e
          simp
        have h3' : (G.endLabel a₁ σ₁ ∘ Equiv.swap eU (eV.1, !eV.2)) ∘
            (g.trans (Equiv.swap eU (eV.1, !eV.2))) = G.endLabel a₁ σ₁ ∘ g := by
          funext e
          simp
        rw [h2, h3'] at h1
        rw [← h1, W1]
      rw [hT2]
      rw [hY] at key
      linear_combination key
  have hρ' := hρ (G.sign (ψ (halfPlanePt 0 (-1))))
  rw [T₁.gaugedEndWeight_eq G ρ c₀ hpar₁ hB₁ he₁,
    T₂.gaugedEndWeight_eq G ρ c₀ hpar₁ (hB21.trans hB₁) he₂,
    T₃.gaugedEndWeight_eq G ρ c₀ hpar₃ hB₃ he₃, EndGauge.paramWeight, EndGauge.paramWeight,
    EndGauge.paramWeight, hpar₁.endFactor_addEquiv G ρ g hu hv a₃ hgk, hrel]
  dsimp only
  rw [hsign]
  linear_combination (c₀ * (((μ : ℤ) : R) - ((ν : ℤ) : R)) *
    (G.endFactor ρ a₃ * EndWeight.weight c₀ m (G.endHeight a₃) (G.endLabel a₃ σ₃))) * hρ'

end Relations

end Skein
