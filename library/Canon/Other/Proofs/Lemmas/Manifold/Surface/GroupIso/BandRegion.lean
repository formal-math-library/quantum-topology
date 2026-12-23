import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutEuler
import Canon.Other.Proofs.Lemmas.Manifold.Surface.GroupIso.BorderedRigidity
import Canon.Other.Proofs.Lemmas.Manifold.Surface.GroupIso.Domain
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion

/-!
# Domains bordered by bands: boundary data, rigidity and fundamental groups

A compact connected domain bordered by bands in an oriented surface has boundary data at its
boundary points and is rigid rel boundary. A closed domain whose bands are disjoint and have cores
of infinite order maps injectively on fundamental groups into the surface.

## Main results

* `Canon.BandDomain.boundaryData`
* `Canon.BandDomain.exists_homeomorph_of_boundaryPathIso`
* `Canon.BandDomain.injective_fundamentalGroup_map`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval

namespace Canon

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]

/-- The loop running `m` times round a curve of period one. -/
def turnsPath {X : Type*} [TopologicalSpace X] (g : C(ℝ, X)) (hg : Periodic g 1) (m : ℤ) :
    Path (g 0) (g 0) where
  toFun t := g (t * m)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simpa using (hg.int_mul m 0)

/-- The loop running `m` times round a curve of period one is the `m`th power of one turn. -/
theorem fromPath_turnsPath {X : Type*} [TopologicalSpace X] (g : C(ℝ, X)) (hg : Periodic g 1)
    (m : ℤ) : FundamentalGroup.fromPath (.mk (turnsPath g hg m)) =
      FundamentalGroup.fromPath (.mk (turnsPath g hg 1)) ^ m := by
  let P : ℤ → FundamentalGroup X (g 0) := fun k =>
    FundamentalGroup.fromPath (.mk (turnsPath g hg k))
  have hadd : ∀ a b : ℤ, P (a + b) = P a * P b := fun a b => by
    have h1 : g 0 = g ((a : ℝ) + b) := by simpa using ((hg.int_mul (a + b)) 0).symm
    refine Path.Homotopic.Quotient.eq.2 ?_
    have key := ((SimplyConnectedSpace.paths_homotopic (Path.segment (0 : ℝ) (a + b : ℝ))
      ((Path.segment (0 : ℝ) (b : ℝ)).trans (Path.segment (b : ℝ) (a + b : ℝ)))).map g).pathCast
        (rfl : g 0 = g 0) h1
    convert key using 1
    · ext t
      simp [turnsPath, Path.segment_apply, AffineMap.lineMap_apply_module]
    · ext t
      simp only [Path.cast_coe, Path.map_coe, comp_apply, Path.trans_apply]
      split_ifs <;> simp [turnsPath, Path.segment_apply, AffineMap.lineMap_apply_module]
      rw [show (1 - (2 * (t : ℝ) - 1)) * b + (2 * (t : ℝ) - 1) * (a + b) =
        (2 * (t : ℝ) - 1) * a + (b : ℝ) * 1 by ring, hg.int_mul b]
  let φ : Multiplicative ℤ →* FundamentalGroup X (g 0) :=
    MonoidHom.mk' (fun k => P k.toAdd) fun a b => hadd _ _
  simpa [φ, P, ← ofAdd_zsmul] using map_zpow φ (Multiplicative.ofAdd 1) m

namespace IsAnnularBand

variable {e : ℝ × ℝ → M}

omit [IsManifold (𝓡 2) ∞ M] in
/-- A path in a band lifts to the plane from every point over its start. -/
theorem exists_path_lift (he : IsAnnularBand (𝓡 2) e) {a b : M} (γ : Path a b)
    (hγ : ∀ t, γ t ∈ range e) {p : ℝ × ℝ} (hp : e p = a) :
    ∃ L : C(I, ℝ × ℝ), L 0 = p ∧ ∀ t, e (L t) = γ t := by
  obtain ⟨B, hB, hBe⟩ := he.exists_isOpenEmbedding_circle
  have hmem : ∀ t, γ t ∈ range B := fun t => by
    obtain ⟨q, hq⟩ := hγ t
    exact ⟨_, (hBe q.1 q.2).trans hq⟩
  let w : C(I, Circle × ℝ) := ⟨fun t => hB.isEmbedding.toHomeomorph.symm ⟨γ t, hmem t⟩,
    hB.isEmbedding.toHomeomorph.symm.continuous.comp (γ.continuous.subtype_mk hmem)⟩
  have hBw : ∀ t, B (w t) = γ t := fun t =>
    congrArg Subtype.val (hB.isEmbedding.toHomeomorph.apply_symm_apply ⟨γ t, hmem t⟩)
  have hw0 : w 0 = (Circle.exp (2 * Real.pi * p.1), p.2) :=
    hB.injective (by rw [hBw, γ.source, hBe, hp])
  have h0 : (w 0).1 = Circle.exp (2 * Real.pi * p.1) := congrArg Prod.fst hw0
  let θ := Circle.isCoveringMap_exp.liftPath ⟨fun t => (w t).1, by fun_prop⟩ _ h0
  have hθ : ∀ t, Circle.exp (θ t) = (w t).1 := congrFun
    (Circle.isCoveringMap_exp.liftPath_lifts _ _ h0)
  refine ⟨⟨fun t => (θ t / (2 * Real.pi), (w t).2), by fun_prop⟩, Prod.ext ?_ ?_, fun t => ?_⟩
  · show θ 0 / _ = p.1
    rw [show θ 0 = _ from IsCoveringMap.liftPath_zero .., mul_div_cancel_left₀ _
      Real.two_pi_pos.ne']
  · show (w 0).2 = p.2
    exact congrArg Prod.snd hw0
  · show e (θ t / _, (w t).2) = _
    rw [← hBe, mul_div_cancel₀ _ Real.two_pi_pos.ne', hθ]
    exact hBw t

omit [IsManifold (𝓡 2) ∞ M] in
/-- A loop at the start of the core lifting to a path `m` periods long is the `m`th power of the
core. -/
theorem fromPath_eq_zpow_of_lift (he : IsAnnularBand (𝓡 2) e) (ℓ : Path (e (0, 0)) (e (0, 0)))
    (hℓ : ∀ t : I, ℓ t = e (t, 0)) (γ : Path (e (0, 0)) (e (0, 0))) (L : C(I, ℝ × ℝ)) (m : ℤ)
    (h0 : L 0 = (0, 0)) (h1 : L 1 = ((m : ℝ), 0)) (hL : ∀ t, γ t = e (L t)) :
    FundamentalGroup.fromPath (.mk γ) = FundamentalGroup.fromPath (.mk ℓ) ^ m := by
  let g : C(ℝ, M) := ⟨fun t => e (t, 0), he.contMDiff.continuous.comp (by fun_prop)⟩
  have hg : Periodic g 1 := fun t => he.periodic t 0
  let A : Path ((0 : ℝ), (0 : ℝ)) ((m : ℝ), 0) := ⟨L, h0, h1⟩
  have hm : e (0, 0) = e ((m : ℝ), 0) := by simpa using (he.apply_add_int 0 0 m).symm
  rw [show ℓ = turnsPath g hg 1 from Path.ext (funext fun t => by simp [hℓ, turnsPath, g])]
  refine Eq.trans (Path.Homotopic.Quotient.eq.2 ?_) (fromPath_turnsPath g hg m)
  have h := ((SimplyConnectedSpace.paths_homotopic A
    (Path.segment ((0 : ℝ), (0 : ℝ)) ((m : ℝ), 0))).map ⟨e, he.contMDiff.continuous⟩).pathCast
      (rfl : e (0, 0) = e (0, 0)) hm
  convert h using 1
  · ext t
    exact hL t
  · ext t
    simp [turnsPath, g, Path.segment_apply, AffineMap.lineMap_apply_module]

omit [IsManifold (𝓡 2) ∞ M] in
/-- A band with a core of infinite order maps injectively on fundamental groups. -/
theorem injective_map_range (he : IsAnnularBand (𝓡 2) e) (ℓ : Path (e (0, 0)) (e (0, 0)))
    (hℓ : ∀ t : I, ℓ t = e (t, 0))
    (hinf : ¬ IsOfFinOrder (FundamentalGroup.fromPath (.mk ℓ))) (x : range e) :
    Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(range e, M)) x) := by
  have hec : Continuous e := he.contMDiff.continuous
  rw [fundamentalGroup_map_injective_iff]
  intro p hp
  induction p using Path.Homotopic.Quotient.ind with | mk γ => ?_
  obtain ⟨q, hq⟩ := x.2
  obtain ⟨L, hL0, hLe⟩ :=
    he.exists_path_lift (γ.map continuous_subtype_val) (fun t => (γ t).2) hq
  replace hLe : ∀ t, e (L t) = (γ t).1 := hLe
  obtain ⟨hs, m, hm⟩ := he.injective_mod (L 0) (L 1) (by rw [hLe, hLe, γ.source, γ.target])
  have hL1 : L 1 = L 0 + ((m : ℝ), 0) := Prod.ext hm (by simp [hs])
  rcases eq_or_ne m 0 with rfl | hm0
  · have hL1' : L 1 = L 0 := by simpa [Prod.mk_zero_zero] using hL1
    refine Path.Homotopic.Quotient.eq.2 ⟨{
      toFun := fun q => ⟨e ((1 - (q.1 : ℝ)) • L q.2 + (q.1 : ℝ) • L 0), mem_range_self _⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun t => Subtype.ext (by simp [hLe])
      map_one_left := fun t => Subtype.ext (by simp [hLe])
      prop' := fun s t ht => Subtype.ext ?_ }⟩
    rcases ht with rfl | rfl
    · simp [← add_smul, hLe]
    · simp [hL1', ← add_smul, hLe]
  · exfalso
    let τ : Path (e (0, 0)) x.1 := ((Path.segment ((0 : ℝ), (0 : ℝ)) (L 0)).map hec).cast rfl
      (by rw [hLe, γ.source])
    let C : Path ((0 : ℝ), (0 : ℝ)) ((m : ℝ), 0) :=
      ((Path.segment ((0 : ℝ), (0 : ℝ)) (L 0)).trans ⟨L, rfl, rfl⟩).trans
        ((Path.segment ((m : ℝ), 0) (L 1)).symm)
    have e1 := he.fromPath_eq_zpow_of_lift ℓ hℓ
      ((τ.trans (γ.map continuous_subtype_val)).trans τ.symm) C.toContinuousMap m C.source
      C.target fun t => by
        show _ = e (C t)
        simp only [C, τ, Path.trans_apply, Path.symm_apply, Path.cast_coe, Path.map_coe, comp_apply]
        split_ifs
        · rfl
        · exact (hLe _).symm
        · simp only [Path.segment_apply, AffineMap.lineMap_apply_module, hL1]
          generalize ((σ _ : I) : ℝ) = s
          refine (he.apply_add_int _ _ m).symm.trans (congrArg e ?_)
          ext <;> simp
          ring
    have hp' : Path.Homotopic.Quotient.mk (γ.map continuous_subtype_val) =
        Path.Homotopic.Quotient.refl x.1 := hp
    refine hinf (isOfFinOrder_iff_zpow_eq_one.2 ⟨m, hm0, e1.symm.trans ?_⟩)
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, hp',
      Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_symm]
    rfl

end IsAnnularBand

namespace BandDomain

variable {ι : Type*} {e : ι → ℝ × ℝ → M} {S : Set M}

omit [IsManifold (𝓡 2) ∞ M] in
/-- A closed domain with disjoint bands, the cores of which have infinite order, maps injectively
on fundamental groups. -/
theorem injective_fundamentalGroup_map [T2Space M] (h : BandDomain e S) (hc : IsClosed S)
    (hd : Pairwise (Disjoint on fun i => range (e i)))
    (hcore : ∀ i (ℓ : Path (e i (0, 0)) (e i (0, 0))), (∀ t : I, ℓ t = e i (t, 0)) →
      ¬ IsOfFinOrder (FundamentalGroup.fromPath (.mk ℓ))) (x : S) :
    Injective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) x) := by
  classical
  set U : Set M := ⋃ i, range (e i)
  have ho : ∀ i, IsOpen (range (e i)) := fun i =>
    (h.isBand i).isLocalDiffeomorph.isOpenMap.isOpen_range
  have hUo : IsOpen U := isOpen_iUnion ho
  have hu : ∀ {i j z}, z ∈ range (e i) → z ∈ range (e j) → i = j := fun {i j z} hi hj =>
    by_contra fun hij => disjoint_left.1 (hd hij) hi hj
  let A : Set M := interior S ∪ U
  have hSA : S ⊆ A := fun z hz => (h.mem_or z hz).imp_right fun ⟨i, θ, hθ⟩ =>
    mem_iUnion.2 ⟨i, (θ, 0), hθ⟩
  let B : Set M := Sᶜ ∪ U
  have hA : IsOpen A := isOpen_interior.union hUo
  have hB : IsOpen B := hc.isOpen_compl.union hUo
  have hI : A ∩ B ⊆ U := by
    rintro z ⟨hz | hz, hz' | hz'⟩
    · exact absurd (interior_subset hz) hz'
    all_goals assumption
  have hinter : ∀ z : (A ∩ B : Set M), Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C((A ∩ B : Set M), M)) z) := fun z => by
    obtain ⟨i, hzi⟩ := mem_iUnion.1 (hI z.2)
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Path (e i (0, 0)) (e i (0, 0)), ∀ t : I, ℓ t = e i (t, 0) :=
      ⟨⟨⟨fun t => e i (t, 0), (h.isBand i).contMDiff.continuous.comp (by fun_prop)⟩, rfl,
        by simpa using (h.isBand i).periodic 0 0⟩, fun t => rfl⟩
    have hi := (h.isBand i).injective_map_range ℓ hℓ (hcore i ℓ hℓ)
    have hiAB : range (e i) ⊆ A ∩ B := fun y hy =>
      ⟨Or.inr (mem_iUnion.2 ⟨i, hy⟩), Or.inr (mem_iUnion.2 ⟨i, hy⟩)⟩
    rw [fundamentalGroup_map_injective_iff]
    intro p hp
    induction p using Path.Homotopic.Quotient.ind with | mk γ => ?_
    have hγ : ∀ t, (γ t).1 ∈ range (e i) := fun t => by
      have hsub := (isPreconnected_range γ.continuous).image Subtype.val
        continuous_subtype_val.continuousOn
      refine hsub.subset_left_of_subset_union (u := range (e i))
        (v := ⋃ j ∈ ({i} : Set ι)ᶜ, range (e j)) (ho i) (isOpen_biUnion fun j _ => ho j) ?_ ?_
        ⟨z.1, (⟨z, ⟨0, γ.source⟩, rfl⟩ : z.1 ∈ Subtype.val '' range γ), hzi⟩
        (⟨γ t, ⟨t, rfl⟩, rfl⟩ : (γ t).1 ∈ Subtype.val '' range γ)
      · exact disjoint_iUnion₂_right.2 fun j hj => hd (Ne.symm hj)
      · rintro _ ⟨w, -, rfl⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hI w.2)
        by_cases hji : j = i
        · exact Or.inl (hji ▸ hj)
        · exact Or.inr (mem_biUnion hji hj)
    let γ' : Path (⟨z.1, hzi⟩ : range (e i)) ⟨z.1, hzi⟩ :=
      pathInSet (γ.map continuous_subtype_val) hγ
    have hnull := (fundamentalGroup_map_injective_iff _ _).1 (hi ⟨z.1, hzi⟩) (.mk γ')
      ((congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)).trans hp)
    have := congrArg (fun q : Path.Homotopic.Quotient (⟨z.1, hzi⟩ : range (e i)) ⟨z.1, hzi⟩ =>
      q.map (⟨Set.inclusion hiAB, continuous_inclusion _⟩ : C(range (e i), (A ∩ B : Set M)))) hnull
    exact (congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)).trans this
  have key := fundamentalGroup_map_injective_of_union hA hB
    (eq_univ_of_forall fun z => if hz : z ∈ S then Or.inl (hSA hz) else Or.inr (Or.inl hz))
    (fun z O hO => by
      obtain ⟨V, hVO, hV, hzV, hs⟩ := exists_isOpen_isSimplyConnected_subset (𝓡 2) z O hO
      exact ⟨V, hV, hzV, hVO, hs.simplyConnectedSpace⟩)
    (fun z => fundamentalGroup_map_injective_of_comp
      (g := ⟨Subtype.val, continuous_subtype_val⟩) (hinter z))
    (fun z => fundamentalGroup_map_injective_of_comp
      (g := ⟨Subtype.val, continuous_subtype_val⟩) (hinter z))
  let r : M → S := fun z => if hz : z ∈ S then ⟨z, hz⟩ else
    if hz' : ∃ i q, e i q = z then
      ⟨e hz'.choose (hz'.choose_spec.choose.1, 0), (h.mem_iff _ _).2 le_rfl⟩ else x
  have hre : ∀ i q, (r (e i q)).1 = e i (q.1, max q.2 0) := fun i q => by
    by_cases hq : e i q ∈ S
    · simp [r, hq, max_eq_left ((h.mem_iff i q).1 hq)]
    · have hz' : ∃ j p, e j p = e i q := ⟨i, q, rfl⟩
      simp only [r, dif_neg hq, dif_pos hz']
      obtain hj : hz'.choose = i := hu ⟨_, hz'.choose_spec.choose_spec⟩ ⟨q, rfl⟩
      have hp := hz'.choose_spec.choose_spec
      generalize hz'.choose_spec.choose = p at hp ⊢
      rw [hj] at hp ⊢
      obtain ⟨-, m, hm⟩ := (h.isBand i).injective_mod _ _ hp
      rw [max_eq_right (not_le.1 (mt (h.mem_iff i q).2 hq)).le, hm,
        (h.isBand i).apply_add_int]
  have hrc : ∀ z ∈ A, ContinuousAt r z := by
    rintro z (hz | hz)
    · refine IsInducing.subtypeVal.continuousAt_iff.2 (continuousAt_id.congr
        (eventually_of_mem (isOpen_interior.mem_nhds hz) fun y hy => ?_))
      simp [r, interior_subset hy]
    · obtain ⟨i, q, rfl⟩ := mem_iUnion.1 hz
      obtain ⟨φ, hφq, hφ⟩ := (h.isBand i).isLocalDiffeomorph.isLocalHomeomorph q
      have hmem : e i q ∈ φ.target := hφ ▸ φ.map_source hφq
      refine IsInducing.subtypeVal.continuousAt_iff.2 (ContinuousAt.congr
        ((h.isBand i).contMDiff.continuous.continuousAt.comp (f := fun y =>
          ((φ.symm y).1, max (φ.symm y).2 0))
          (((continuous_fst.prodMk (continuous_snd.max continuous_const)).continuousAt).comp
            (φ.continuousAt_symm hmem)))
        (eventually_of_mem (φ.open_target.mem_nhds hmem) fun y hy => ?_))
      show e i ((φ.symm y).1, max (φ.symm y).2 0) = (r y).1
      rw [← hre, hφ, φ.right_inv hy]
  have hrA : Continuous fun z : A => r z :=
    continuous_iff_continuousAt.2 fun z => (hrc z z.2).comp continuous_subtype_val.continuousAt
  let j : C(S, A) := ⟨Set.inclusion hSA, continuous_inclusion _⟩
  have hj : Injective (FundamentalGroup.map j x) := fundamentalGroup_map_injective_of_comp
    (g := ⟨fun z : A => r z, hrA⟩) (by
      rw [show (⟨fun z : A => r z, hrA⟩ : C(A, S)).comp j = ContinuousMap.id S from
        ContinuousMap.ext fun y => by simp [r, j]]
      exact fundamentalGroup_map_id_injective x)
  intro p q hpq
  refine hj (key (j x) ?_)
  rw [← fundamentalGroup_map_comp_apply, ← fundamentalGroup_map_comp_apply]
  exact hpq

variable [T2Space M] [SecondCountableTopology M]

/-- A compact connected domain has boundary data at its boundary points. -/
theorem boundaryData (h : BandDomain e S) (o : ManifoldOrientation (𝓡 2) M) (hS : IsCompact S)
    [ConnectedSpace S] (a : manifoldBoundary 2 S) :
    Nonempty (BoundaryRelation
        (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 2 S, S)) a) ∧
      (Nonempty (BoundaryMarking
          (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 2 S, S)) a) ∨
        Subsingleton (FundamentalGroup S a.1) ∧
          ∀ y : manifoldBoundary 2 S, Joined a.1 y.1 → Joined a y) := by
  classical
  obtain ⟨P, Φ, hΦ⟩ := h.exists_markedSurface o hS
  have : ConnectedSpace P.carrier := Φ.symm.surjective.connectedSpace Φ.symm.continuous
  have hmem : ∀ x, x ∈ P.boundary ↔ Φ x ∈ manifoldBoundary 2 S := fun x =>
    (hΦ x).trans (h.mem_manifoldBoundary_iff (Φ x)).symm
  obtain ⟨α, _, Q, Ψ, hQ, hsep⟩ := P.exists_polygon
    ⟨Φ.symm a, (hmem _).2 (by simp [a.2])⟩ (finite_empty (α := P.carrier))
  let f : (Q.unshift : PolygonScheme Unit α PUnit.{1}).Realisation ≃ₜ P.carrier := Ψ
  refine boundaryData_of_polygon IsEmbedding.subtypeVal hsep isClopen_univ
    ((f.trans Φ).trans (Homeomorph.Set.univ S).symm) (fun x => ?_) (mem_univ a.1)
  show Φ (f x) ∈ range (Subtype.val : manifoldBoundary 2 S → S) ↔ _
  rw [Subtype.range_coe, ← hmem]
  exact (hQ.boundary x).trans (hsep.isFreePoint_iff x)

variable {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M']
  [IsManifold (𝓡 2) ∞ M'] [T2Space M'] [SecondCountableTopology M'] {ι' : Type*}
  {e' : ι' → ℝ × ℝ → M'} {S' : Set M'}

/-- Compact connected domains are rigid rel boundary. -/
theorem exists_homeomorph_of_boundaryPathIso (h : BandDomain e S) (h' : BandDomain e' S')
    (o : ManifoldOrientation (𝓡 2) M) (o' : ManifoldOrientation (𝓡 2) M') (hS : IsCompact S)
    (hS' : IsCompact S') [ConnectedSpace S] [ConnectedSpace S'] [Nonempty (manifoldBoundary 2 S)]
    {b : manifoldBoundary 2 S ≃ₜ manifoldBoundary 2 S'}
    (Θ : BoundaryPathIso (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 2 S, S))
      (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 2 S', S'))
      (b : C(manifoldBoundary 2 S, manifoldBoundary 2 S'))) :
    ∃ (g : S ≃ₜ S') (hg : ∀ x : manifoldBoundary 2 S, g x.1 = (b x).1),
      ∀ x y γ, Θ.toEquiv x y γ = quotientHomeomorphEquiv g (hg x) (hg y) γ := by
  obtain ⟨P, Φ, hΦ⟩ := h.exists_markedSurface o hS
  obtain ⟨Q, Ψ, hΨ⟩ := h'.exists_markedSurface o' hS'
  have : ConnectedSpace P.carrier := Φ.symm.surjective.connectedSpace Φ.symm.continuous
  have : ConnectedSpace Q.carrier := Ψ.symm.surjective.connectedSpace Ψ.symm.continuous
  let i : C(manifoldBoundary 2 S, P.carrier) := ⟨fun x => Φ.symm x.1, by fun_prop⟩
  let j : C(manifoldBoundary 2 S', Q.carrier) := ⟨fun x => Ψ.symm x.1, by fun_prop⟩
  have hr : range i = P.boundary := by
    ext p
    rw [hΦ, ← h.mem_manifoldBoundary_iff]
    exact ⟨fun ⟨x, hx⟩ => by simp [← hx, i], fun hp => ⟨⟨_, hp⟩, by simp [i]⟩⟩
  have hr' : range j = Q.boundary := by
    ext p
    rw [hΨ, ← h'.mem_manifoldBoundary_iff]
    exact ⟨fun ⟨x, hx⟩ => by simp [← hx, j], fun hp => ⟨⟨_, hp⟩, by simp [j]⟩⟩
  let Θ₁ : BoundaryPathIso i (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 2 S', S'))
      (b : C(manifoldBoundary 2 S, manifoldBoundary 2 S')) :=
    Θ.precompHomeomorph Φ (ContinuousMap.id _) fun x => Φ.apply_symm_apply x.1
  let Θ₂ : BoundaryPathIso i j (b : C(manifoldBoundary 2 S, manifoldBoundary 2 S')) :=
    Θ₁.compHomeomorph Ψ.symm (ContinuousMap.id _) fun x => rfl
  obtain ⟨g, hg, hgΘ⟩ := MarkedSurface.exists_homeomorph_of_boundaryPathIso
    (i := i) (i' := j) (Φ.symm.isEmbedding.comp IsEmbedding.subtypeVal)
    (Ψ.symm.isEmbedding.comp IsEmbedding.subtypeVal) hr hr' Θ₂
  refine ⟨(Φ.symm.trans g).trans Ψ, fun x => ?_, fun x y γ => ?_⟩
  · show Ψ (g (i x)) = _
    rw [hg]
    exact Ψ.apply_symm_apply _
  · apply (quotientHomeomorphEquiv Ψ.symm (x' := j (b x)) (y' := j (b y)) rfl rfl).injective
    have key := hgΘ x y (quotientHomeomorphEquiv Φ.symm (x' := i x) (y' := i y) rfl rfl γ)
    induction γ using Path.Homotopic.Quotient.ind with | mk γ => ?_
    refine (congrArg _ (congrArg (Θ.toEquiv x y) ?_)).trans (key.trans ?_)
    · exact congrArg Path.Homotopic.Quotient.mk
        (Path.ext (funext fun t => (Φ.apply_symm_apply _).symm))
    · exact congrArg Path.Homotopic.Quotient.mk
        (Path.ext (funext fun t => (Ψ.symm_apply_apply _).symm))

end BandDomain

end Canon
