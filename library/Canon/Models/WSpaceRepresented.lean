import Canon.AlgebraicTopology.Spectrum.Diagram.AbsoluteStable
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

open CategoryTheory Limits PointedTop MatrixGroupSpectrum OnePoint Metric Topology

noncomputable section

local macro "WT" : term =>
  `(InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
    (ContinuousFunctorOn.toFunctor (P := IsFiniteCW)))

namespace Models.WSpaceRepresented

/-- The radial map `y ↦ (1 - ‖y‖)⁻¹ • y` of the open unit cube onto `ℝⁿ`, sending the boundary to
`∞`: the characteristic map of the top cell of `Sⁿ = (ℝⁿ)⁺`. -/
noncomputable def cubeMap (n : ℕ) : PartialEquiv (Fin n → ℝ) (OnePoint (Fin n → ℝ)) where
  toFun y := if ‖y‖ < 1 then ((1 - ‖y‖)⁻¹ • y : Fin n → ℝ) else ∞
  invFun p := p.elim 0 fun x => (1 + ‖x‖)⁻¹ • x
  source := ball 0 1
  target := {∞}ᶜ
  map_source' y hy := by
    rw [mem_ball_zero_iff] at hy
    simp only [hy, ↓reduceIte, Set.mem_compl_iff, Set.mem_singleton_iff, coe_ne_infty,
      not_false_eq_true]
  map_target' p hp := by
    induction p using OnePoint.rec with
    | infty => exact absurd rfl hp
    | coe x =>
      rw [mem_ball_zero_iff]
      show ‖(1 + ‖x‖)⁻¹ • x‖ < 1
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ (by positivity)]
      linarith
  left_inv' y hy := by
    rw [mem_ball_zero_iff] at hy
    have h0 : 0 < 1 - ‖y‖ := by linarith
    simp only [hy, if_true]
    show (1 + ‖(1 - ‖y‖)⁻¹ • y‖)⁻¹ • (1 - ‖y‖)⁻¹ • y = y
    rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le, smul_smul]
    have : (1 + (1 - ‖y‖)⁻¹ * ‖y‖)⁻¹ * (1 - ‖y‖)⁻¹ = 1 := by
      field_simp
      ring
    rw [this, one_smul]
  right_inv' p hp := by
    induction p using OnePoint.rec with
    | infty => exact absurd rfl hp
    | coe x =>
      have h1 : ‖(1 + ‖x‖)⁻¹ • x‖ = ‖x‖ / (1 + ‖x‖) := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]; ring
      have hlt : ‖(1 + ‖x‖)⁻¹ • x‖ < 1 := by
        rw [h1, div_lt_one (by positivity)]; linarith
      show (if ‖(1 + ‖x‖)⁻¹ • x‖ < 1 then _ else _) = _
      rw [if_pos hlt]
      change (((1 - ‖(1 + ‖x‖)⁻¹ • x‖)⁻¹ • (1 + ‖x‖)⁻¹ • x : Fin n → ℝ) :
        OnePoint (Fin n → ℝ)) = (x : OnePoint (Fin n → ℝ))
      rw [h1]
      congr 1
      rw [smul_smul]
      have : (1 - ‖x‖ / (1 + ‖x‖))⁻¹ * (1 + ‖x‖)⁻¹ = 1 := by
        field_simp
        ring
      rw [this, one_smul]

/-- Inside the open cube, `cubeMap` is the radial map. -/
theorem cubeMap_apply_of_lt {n : ℕ} {y : Fin n → ℝ} (hy : ‖y‖ < 1) :
    cubeMap n y = (((1 - ‖y‖)⁻¹ • y : Fin n → ℝ) : OnePoint (Fin n → ℝ)) :=
  if_pos hy

/-- Off the open cube, `cubeMap` is `∞`. -/
theorem cubeMap_apply_of_le {n : ℕ} {y : Fin n → ℝ} (hy : 1 ≤ ‖y‖) : cubeMap n y = ∞ :=
  if_neg (not_lt.2 hy)

/-- `cubeMap` is continuous on the closed cube. -/
theorem cubeMap_continuousOn (n : ℕ) : ContinuousOn (cubeMap n) (closedBall 0 1) := by
  intro y _
  rcases lt_or_ge ‖y‖ 1 with hy | hy
  · refine ContinuousAt.continuousWithinAt ?_
    have hc : ContinuousAt (fun z : Fin n → ℝ => (((1 - ‖z‖)⁻¹ • z : Fin n → ℝ) :
        OnePoint (Fin n → ℝ))) y :=
      continuous_coe.continuousAt.comp (((continuousAt_const.sub continuous_norm.continuousAt).inv₀
        (by simp only [Pi.sub_apply]; linarith)).smul continuousAt_id)
    refine hc.congr ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
    exact (cubeMap_apply_of_lt hz).symm
  · rw [ContinuousWithinAt, cubeMap_apply_of_le hy, hasBasis_nhds_infty.tendsto_right_iff]
    rintro s ⟨-, hs⟩
    obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall 0
    have hR0 : 0 ≤ max R 0 := le_max_right _ _
    have hlt : max R 0 / (1 + max R 0) < ‖y‖ := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_const continuous_norm).mem_nhds hlt)]
      with z hz
    rcases lt_or_ge ‖z‖ 1 with hz1 | hz1
    · rw [cubeMap_apply_of_lt hz1]
      refine Or.inl ⟨_, fun hm => ?_, rfl⟩
      have h := mem_closedBall_zero_iff.1 (hR hm)
      have h0 : 0 < 1 - ‖z‖ := by linarith
      rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_le_iff₀ h0] at h
      rw [div_lt_iff₀ (by positivity)] at hz
      nlinarith [le_max_left R 0]
    · exact Or.inr (cubeMap_apply_of_le hz1)

/-- The inverse of `cubeMap` is continuous on `ℝⁿ`. -/
theorem cubeMap_continuousOn_symm (n : ℕ) : ContinuousOn (cubeMap n).symm (cubeMap n).target := by
  intro p hp
  induction p using OnePoint.rec with
  | infty => exact absurd rfl hp
  | coe x =>
    refine ContinuousAt.continuousWithinAt ?_
    rw [← Function.comp_id (cubeMap n).symm, ← isOpenEmbedding_coe.continuousAt_iff]
    exact (((continuous_const.add continuous_norm).inv₀ fun z => by
      simp only [Pi.add_apply]; positivity).smul continuous_id).continuousAt

/-- The `0`-cell `∞` of `Sⁿ`. -/
noncomputable def pointMap (n : ℕ) : PartialEquiv (Fin 0 → ℝ) (OnePoint (Fin n → ℝ)) where
  toFun _ := ∞
  invFun _ := 0
  source := ball 0 1
  target := {∞}
  map_source' _ _ := rfl
  map_target' _ _ := by simp only [Matrix.zero_empty, mem_ball, dist_self, zero_lt_one]
  left_inv' _ _ := Subsingleton.elim _ _
  right_inv' _ hp := hp.symm

/-- The cells of `Sⁿ`: one `0`-cell (`∞`) and one `n`-cell. -/
noncomputable def sphereCell (n m : ℕ) : Type := PLift (m = 0) ⊕ PLift (m = n)

/-- The characteristic maps of the cells of `Sⁿ`. -/
noncomputable def sphereMap (n : ℕ) :
    ∀ m, sphereCell n m → PartialEquiv (Fin m → ℝ) (OnePoint (Fin n → ℝ))
  | _, .inl ⟨rfl⟩ => pointMap n
  | _, .inr ⟨rfl⟩ => cubeMap n

/-- The only vector of `ℝ⁰` has norm `0`. -/
theorem norm_fin_zero (y : Fin 0 → ℝ) : ‖y‖ = 0 := by
  rw [Subsingleton.elim y 0, norm_zero]

/-- The open cube misses `∞` under `cubeMap`. -/
theorem cubeMap_image_ball (n : ℕ) : cubeMap n '' ball 0 1 ⊆ {∞}ᶜ :=
  fun _ ⟨_, hy, e⟩ => e ▸ (cubeMap n).map_source hy

/-- Each dimension has finitely many cells of `Sⁿ`. -/
theorem sphereCell_finite (n m : ℕ) : Finite (sphereCell n m) := by
  unfold sphereCell; infer_instance

attribute [local instance] sphereCell_finite

/-- `Sⁿ` has no cells above dimension `n`. -/
theorem sphereCell_eventually_isEmpty (n : ℕ) :
    ∀ᶠ m in Filter.atTop, IsEmpty (sphereCell n m) :=
  Filter.eventually_atTop.2 ⟨n + 1, fun m hm => ⟨by rintro (⟨⟨h⟩⟩ | ⟨⟨h⟩⟩) <;> omega⟩⟩

/-- Every cell of `Sⁿ` is parametrised by the open cube. -/
theorem sphereMap_source_eq (n m : ℕ) (i : sphereCell n m) : (sphereMap n m i).source = ball 0 1 :=
  by rcases i with ⟨⟨rfl⟩⟩ | ⟨⟨h⟩⟩ <;> (try subst m) <;> rfl

/-- The characteristic maps are continuous on the closed cube. -/
theorem sphereMap_continuousOn (n m : ℕ) (i : sphereCell n m) :
    ContinuousOn (sphereMap n m i) (closedBall 0 1) := by
  rcases i with ⟨⟨rfl⟩⟩ | ⟨⟨h⟩⟩ <;> (try subst m)
  · exact continuousOn_const
  · exact cubeMap_continuousOn n

/-- The inverses of the characteristic maps are continuous on the open cells. -/
theorem sphereMap_continuousOn_symm (n m : ℕ) (i : sphereCell n m) :
    ContinuousOn (sphereMap n m i).symm (sphereMap n m i).target := by
  rcases i with ⟨⟨rfl⟩⟩ | ⟨⟨h⟩⟩ <;> (try subst m)
  · exact continuousOn_const
  · exact cubeMap_continuousOn_symm n

/-- The open cells of `Sⁿ` are pairwise disjoint. -/
theorem sphereMap_pairwiseDisjoint (n : ℕ) :
    (Set.univ : Set (Σ m, sphereCell n m)).PairwiseDisjoint
      (fun ni ↦ sphereMap n ni.1 ni.2 '' ball 0 1) := by
  rintro ⟨m, ⟨⟨h⟩⟩ | ⟨⟨h⟩⟩⟩ - ⟨m', ⟨⟨h'⟩⟩ | ⟨⟨h'⟩⟩⟩ - hne <;> subst m <;> try subst m'
  · exact absurd rfl hne
  · exact Set.disjoint_left.2 fun p ⟨y, _, e⟩ hq => cubeMap_image_ball n hq e.symm
  · exact Set.disjoint_left.2 fun p hp ⟨y, _, e⟩ => cubeMap_image_ball n hp e.symm
  · exact absurd rfl hne

/-- The boundary of each cell of `Sⁿ` lies in the lower cells. -/
theorem sphereMap_mapsTo (n m : ℕ) (i : sphereCell n m) :
    Set.MapsTo (sphereMap n m i) (sphere 0 1)
      (⋃ (k < m) (j : sphereCell n k), sphereMap n k j '' closedBall 0 1) := by
  rcases i with ⟨⟨rfl⟩⟩ | ⟨⟨h⟩⟩ <;> (try subst m)
  · intro y hy
    rw [mem_sphere_zero_iff_norm, norm_fin_zero] at hy
    exact absurd hy zero_ne_one
  · intro y hy
    rw [mem_sphere_zero_iff_norm] at hy
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [norm_fin_zero] at hy; exact absurd hy zero_ne_one
    refine Set.mem_iUnion₂.2 ⟨0, hn, Set.mem_iUnion.2 ⟨.inl ⟨rfl⟩, 0,
      mem_closedBall_self zero_le_one, ?_⟩⟩
    exact (cubeMap_apply_of_le hy.ge).symm

/-- The closed cells cover `Sⁿ`. -/
theorem sphereMap_union (n : ℕ) :
    ⋃ (m : ℕ) (j : sphereCell n m), sphereMap n m j '' closedBall 0 1 = Set.univ := by
  refine Set.eq_univ_of_forall fun p => ?_
  induction p using OnePoint.rec with
  | infty => exact Set.mem_iUnion₂.2 ⟨0, .inl ⟨rfl⟩, 0, mem_closedBall_self zero_le_one, rfl⟩
  | coe x =>
    refine Set.mem_iUnion₂.2 ⟨n, .inr ⟨rfl⟩, (cubeMap n).symm x, ?_, ?_⟩
    · exact ball_subset_closedBall ((cubeMap n).map_target (coe_ne_infty x))
    · exact (cubeMap n).right_inv (coe_ne_infty x)

/-- The finite CW structure on `Sⁿ = (ℝⁿ)⁺`: the `0`-cell `∞` and the `n`-cell `cubeMap n`. -/
@[instance_reducible]
noncomputable def sphereCW (n : ℕ) : Topology.CWComplex (Set.univ : Set (OnePoint (Fin n → ℝ))) :=
  Topology.CWComplex.mkFinite _ (sphereCell n) (sphereMap n) (sphereCell_eventually_isEmpty n)
    inferInstance (sphereMap_source_eq n) (sphereMap_continuousOn n)
    (sphereMap_continuousOn_symm n) (sphereMap_pairwiseDisjoint n) (sphereMap_mapsTo n)
    (sphereMap_union n)

/-- The spheres `Sⁿ = (ℝⁿ)⁺` of `sphere ℝ` are finite CW complexes: they lie in `W`. -/
theorem sphere_isFiniteCW (n : ℕ) : IsFiniteCW ((sphere ℝ).level n) :=
  ⟨inferInstanceAs (T2Space (OnePoint (Fin n → ℝ))), sphereCW n,
    Topology.CWComplex.finite_mkFinite _ (sphereCell n) (sphereMap n)
      (sphereCell_eventually_isEmpty n) inferInstance (sphereMap_source_eq n)
      (sphereMap_continuousOn n) (sphereMap_continuousOn_symm n) (sphereMap_pairwiseDisjoint n)
      (sphereMap_mapsTo n) (sphereMap_union n)⟩

/-- The sphere `Sⁿ` as an object of `W`. -/
noncomputable def sphereW (n : ℕ) : FiniteCW.{0} := ⟨(sphere ℝ).level n, sphere_isFiniteCW n⟩

/-- Every object of `W` is compact. -/
theorem compactSpace_of_isFiniteCW {X : PointedTop.{0}} (h : IsFiniteCW X) :
    CompactSpace X.carrier := by
  obtain ⟨-, C, hC⟩ := h
  refine ⟨?_⟩
  have hfin : Finite (Σ n, Topology.RelCWComplex.cell (Set.univ : Set X.carrier) n) :=
    Topology.RelCWComplex.finite_cells_of_finite (C := Set.univ)
  have e : (Set.univ : Set X.carrier) =
      ⋃ p : Σ n, Topology.RelCWComplex.cell (Set.univ : Set X.carrier) n,
        Topology.RelCWComplex.closedCell p.1 p.2 := by
    rw [Set.iUnion_sigma]; exact (Topology.CWComplex.union (C := Set.univ)).symm
  rw [e]
  exact isCompact_iUnion fun p => Topology.RelCWComplex.isCompact_closedCell

/-- Composition `W(B, B') × W(A, B) → W(A, B')` is jointly continuous (`B` is compact Hausdorff). -/
theorem continuous_comp_hom (A B B' : FiniteCW.{0}) :
    Continuous fun p : (B.obj ⟶ B'.obj) × (A.obj ⟶ B.obj) => p.2 ≫ p.1 := by
  have := compactSpace_of_isFiniteCW B.property
  have : T2Space B.obj.carrier := B.property.1
  exact (ContinuousMap.continuous_comp'.comp ((continuous_subtype_val.comp continuous_snd).prodMk
    (continuous_subtype_val.comp continuous_fst))).subtype_mk _

/-- Composition with a jointly continuous family `T × B → B'` is jointly continuous. -/
theorem continuous_comp_family (A B B' : FiniteCW.{0}) {T : Type} [TopologicalSpace T]
    (f : T → (B.obj ⟶ B'.obj))
    (hf : Continuous fun p : T × B.obj.carrier => (f p.1).1 p.2) :
    Continuous fun p : T × (A.obj ⟶ B.obj) => p.2 ≫ f p.1 := by
  have hc : Continuous f :=
    (ContinuousMap.continuous_of_continuous_uncurry (fun t => (f t).1) hf).subtype_mk
      fun t => (f t).2
  have h : Continuous fun p : T × (A.obj ⟶ B.obj) => (f p.1, p.2) :=
    (hc.comp continuous_fst).prodMk continuous_snd
  exact (continuous_comp_hom A B B').comp h

open TopologicalSpace in
/-- A Hausdorff continuous image of a compact second countable space is second countable. -/
theorem secondCountable_of_surjective {K B : Type} [TopologicalSpace K] [TopologicalSpace B]
    [CompactSpace K] [SecondCountableTopology K] [T2Space B] {q : K → B} (hq : Continuous q)
    (hs : Function.Surjective q) : SecondCountableTopology B := by
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis K
  have hc : {t : Set (Set K) | t.Finite ∧ t ⊆ b}.Countable :=
    Set.countable_setOf_finite_subset hbc
  have hB : IsTopologicalBasis ((fun t : Set (Set K) => (q '' (⋃₀ t)ᶜ)ᶜ) ''
      {t : Set (Set K) | t.Finite ∧ t ⊆ b}) := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      have ho : IsOpen (⋃₀ t) := isOpen_sUnion fun v hv => hb.isOpen (ht.2 hv)
      exact (hq.isClosedMap _ ho.isClosed_compl).isOpen_compl
    · intro a u ha hu
      have hcomp : IsCompact (q ⁻¹' {a}) := (isClosed_singleton.preimage hq).isCompact
      obtain ⟨t, ht, htb, hat, htu⟩ : ∃ t : Set (Set K), t.Finite ∧ t ⊆ b ∧
          q ⁻¹' {a} ⊆ ⋃₀ t ∧ ⋃₀ t ⊆ q ⁻¹' u := by
        refine hcomp.induction_on (p := fun s => ∃ t : Set (Set K), t.Finite ∧ t ⊆ b ∧
          s ⊆ ⋃₀ t ∧ ⋃₀ t ⊆ q ⁻¹' u) ?_ ?_ ?_ ?_
        · exact ⟨∅, Set.finite_empty, Set.empty_subset _, Set.empty_subset _, by
            rw [Set.sUnion_empty]; exact Set.empty_subset _⟩
        · rintro s s' hss ⟨t, h1, h2, h3, h4⟩
          exact ⟨t, h1, h2, hss.trans h3, h4⟩
        · rintro s s' ⟨t, h1, h2, h3, h4⟩ ⟨t', h1', h2', h3', h4'⟩
          refine ⟨t ∪ t', h1.union h1', Set.union_subset h2 h2', ?_, ?_⟩
          · rw [Set.sUnion_union]; exact Set.union_subset_union h3 h3'
          · rw [Set.sUnion_union]; exact Set.union_subset h4 h4'
        · intro x hx
          have hxa : q x = a := hx
          have hxu : x ∈ q ⁻¹' u := by
            show q x ∈ u
            rw [hxa]; exact ha
          obtain ⟨v, hv, hxv, hvu⟩ := hb.exists_subset_of_mem_open hxu (hu.preimage hq)
          exact ⟨v, mem_nhdsWithin_of_mem_nhds ((hb.isOpen hv).mem_nhds hxv), {v},
            Set.finite_singleton v, Set.singleton_subset_iff.2 hv,
            fun y hy => Set.mem_sUnion.2 ⟨v, Set.mem_singleton v, hy⟩, by
              rw [Set.sUnion_singleton]; exact hvu⟩
      refine ⟨(q '' (⋃₀ t)ᶜ)ᶜ, ⟨t, ⟨ht, htb⟩, rfl⟩, ?_, ?_⟩
      · rintro ⟨x, hx, hxa⟩
        exact hx (hat (show x ∈ q ⁻¹' {a} from hxa))
      · intro y hy
        obtain ⟨x, rfl⟩ := hs y
        by_contra hyu
        exact hy ⟨x, fun hx => hyu (htu hx), rfl⟩
  exact ⟨⟨_, hc.image _, hB.eq_generateFrom⟩⟩

/-- Every object of `W` is second countable: it is a quotient of finitely many closed balls. -/
theorem secondCountable_of_isFiniteCW {X : PointedTop.{0}} (h : IsFiniteCW X) :
    SecondCountableTopology X.carrier := by
  obtain ⟨hT, C, hC⟩ := h
  have hfin : Finite (Σ n, Topology.RelCWComplex.cell (Set.univ : Set X.carrier) n) :=
    Topology.RelCWComplex.finite_cells_of_finite (C := Set.univ)
  have e : (Set.univ : Set X.carrier) =
      ⋃ p : Σ n, Topology.RelCWComplex.cell (Set.univ : Set X.carrier) n,
        Topology.RelCWComplex.closedCell p.1 p.2 := by
    rw [Set.iUnion_sigma]; exact (Topology.CWComplex.union (C := Set.univ)).symm
  have hK : ∀ p : (Σ n, Topology.RelCWComplex.cell (Set.univ : Set X.carrier) n),
      CompactSpace (Metric.closedBall (0 : Fin p.1 → ℝ) 1) :=
    fun p => isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let q : (Σ p : (Σ n, Topology.RelCWComplex.cell (Set.univ : Set X.carrier) n),
      (Metric.closedBall (0 : Fin p.1 → ℝ) 1)) → X.carrier :=
    fun z => (Topology.RelCWComplex.map z.1.1 z.1.2) z.2.1
  have hq : Continuous q := continuous_sigma fun p =>
    continuousOn_iff_continuous_restrict.1 (Topology.RelCWComplex.continuousOn p.1 p.2)
  have hs : Function.Surjective q := by
    intro x
    obtain ⟨p, y, hy, hyx⟩ := Set.mem_iUnion.1 (e.subset (Set.mem_univ x))
    exact ⟨⟨p, y, hy⟩, hyx⟩
  exact secondCountable_of_surjective hq hs

/-- `f ↦ Y(f)(y)` is continuous on `W(A, B)`: this space is second countable, so that continuity
can be tested on convergent sequences, that is, on the compact Hausdorff space `ℕ ∪ {∞}`. -/
theorem continuous_map_apply (A B : FiniteCW.{0}) (Y : WT) (y : Y.obj A) :
    Continuous fun f : A.obj ⟶ B.obj => (Y.map (ObjectProperty.homMk f)).1 y := by
  have := compactSpace_of_isFiniteCW A.property
  have : T2Space A.obj.carrier := A.property.1
  have := secondCountable_of_isFiniteCW A.property
  have := secondCountable_of_isFiniteCW B.property
  have : SecondCountableTopology C(A.obj.carrier, B.obj.carrier) := inferInstance
  have hi : Topology.IsInducing (fun f : A.obj ⟶ B.obj => f.1) := ⟨rfl⟩
  have : SecondCountableTopology (A.obj ⟶ B.obj) := by
    first
    | exact hi.secondCountableTopology
    | exact TopologicalSpace.secondCountableTopology_induced _ _ _
  refine continuous_iff_seqContinuous.2 ?_
  intro x p hx
  let g : OnePoint ℕ → (A.obj ⟶ B.obj) := fun s => Option.elim s p x
  have hg : Continuous g := by
    rw [OnePoint.continuous_iff_from_nat]
    exact hx
  have hv : Continuous fun q : OnePoint ℕ × A.obj.carrier => (g q.1).1 :=
    hi.continuous.comp (hg.comp continuous_fst)
  have hg' : Continuous fun q : OnePoint ℕ × A.obj.carrier => (g q.1).1 q.2 :=
    hv.eval continuous_snd
  have hY := Y.continuous_map A B g hg'
  have hp : Continuous fun s : OnePoint ℕ => (s, y) := continuous_id.prodMk continuous_const
  have h2 : Continuous fun s : OnePoint ℕ => (Y.map (ObjectProperty.homMk (g s))).1 y :=
    hY.comp hp
  rw [OnePoint.continuous_iff_from_nat] at h2
  exact h2

/-- The represented W-space `W(A, -)`: `B ↦ W(A, B)` (compact-open topology, based at the
constant map), `g ↦ g ∘ -`. -/
noncomputable def represented (A : FiniteCW.{0}) : ContinuousFunctorOn.{0, 0} IsFiniteCW where
  obj B := ⟨A.obj ⟶ B.obj, const A.obj B.obj⟩
  map {B B'} g := ⟨⟨fun f => f ≫ g.hom, (continuous_comp_hom A B B').comp
      (continuous_const.prodMk continuous_id)⟩, Subtype.ext (ContinuousMap.ext fun _ => g.hom.2)⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  continuous_map B B' := fun f hf => continuous_comp_family A B B' f hf
  map_const _ _ := rfl

/-- `W(A, -)`, the object of `WT` represented by `A`. -/
noncomputable def representedW (A : FiniteCW.{0}) : WT := represented A

/-- `S⁰` is discrete. -/
theorem sphereZero_discrete : DiscreteTopology ((sphere ℝ).level 0) :=
  inferInstanceAs (DiscreteTopology (OnePoint (Fin 0 → ℝ)))

attribute [local instance] sphereZero_discrete

/-- The non-basepoint `1 ∈ S⁰`. -/
noncomputable def one : (sphere ℝ).level 0 := ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))

/-- The unit `S⁰ → W(A, A)`, `1 ↦ id`, `∞ ↦ ∗`. -/
noncomputable def representedUnit (A : FiniteCW.{0}) :
    (sphere ℝ).level 0 ⟶ (representedW A).obj A :=
  ⟨⟨fun s => Option.elim s (const A.obj A.obj) fun _ => 𝟙 A.obj, continuous_of_discreteTopology⟩,
    rfl⟩

/-- The components `W(A, B) → Y(B)`, `f ↦ Y(f)(y)`, of the Yoneda extension of `y ∈ Y(A)`. -/
noncomputable def representedLiftApp (A : FiniteCW.{0}) (Y : WT) (y : Y.obj A) (B : FiniteCW.{0}) :
    (represented A).obj B ⟶ Y.obj B :=
  ⟨⟨fun f => (Y.map (ObjectProperty.homMk f)).1 y,
    continuous_map_apply A B Y y⟩, by
      show (Y.map (ObjectProperty.homMk (const A.obj B.obj))).1 _ = _
      rw [Y.map_const]; rfl⟩

/-- The Yoneda extension `W(A, -) → Y`, `f ↦ Y(f)(y)`, of `y = g(1) ∈ Y(A)`. -/
noncomputable def representedLift (A : FiniteCW.{0}) {Y : WT}
    (g : (sphere ℝ).level 0 ⟶ Y.obj A) : representedW A ⟶ Y :=
  ⟨(⟨representedLiftApp A Y (g.1 one), fun B B' h => by
      refine Subtype.ext (ContinuousMap.ext fun f => ?_)
      show (Y.map (ObjectProperty.homMk (f ≫ h.hom))).1 _ =
        (Y.map h).1 ((Y.map (ObjectProperty.homMk f)).1 _)
      rw [show (ObjectProperty.homMk (f ≫ h.hom) : A ⟶ B') = ObjectProperty.homMk f ≫ h from
        rfl, Y.map_comp]
      rfl⟩ : (represented A).toFunctor ⟶ Y.toFunctor)⟩

/-- The extension sends `f : A → B` to `Y(f)(g(1))`. -/
theorem representedLift_app (A : FiniteCW.{0}) {Y : WT} (g : (sphere ℝ).level 0 ⟶ Y.obj A)
    (B : FiniteCW.{0}) (f : A.obj ⟶ B.obj) :
    ((representedLift A g).hom.app B).1 f = (Y.map (ObjectProperty.homMk f)).1 (g.1 one) :=
  rfl

/-- The extension of `g` restricts to `g` along the unit. -/
theorem representedLift_unit (A : FiniteCW.{0}) {Y : WT} (g : (sphere ℝ).level 0 ⟶ Y.obj A) :
    representedUnit A ≫ (representedLift A g).hom.app A = g := by
  refine Subtype.ext (ContinuousMap.ext fun s => ?_)
  induction s using OnePoint.rec with
  | infty =>
    refine (representedLift_app A g A (const A.obj A.obj)).trans ?_
    rw [Y.map_const]; exact g.2.symm
  | coe x =>
    refine (representedLift_app A g A (𝟙 A.obj)).trans ?_
    rw [show (ObjectProperty.homMk (𝟙 A.obj) : A ⟶ A) = 𝟙 A from rfl, Y.map_id]
    exact congrArg g.1 (congrArg OnePoint.some (Subsingleton.elim (0 : Fin 0 → ℝ) x))

/-- A map out of `W(A, -)` is determined by its restriction along the unit. -/
theorem representedLift_unique (A : FiniteCW.{0}) {Y : WT} (g : (sphere ℝ).level 0 ⟶ Y.obj A)
    (φ : representedW A ⟶ Y) (h : representedUnit A ≫ φ.hom.app A = g) :
    φ = representedLift A g := by
  refine InducedCategory.hom_ext (NatTrans.ext (funext fun B => ?_))
  refine Subtype.ext (ContinuousMap.ext fun f => ?_)
  have hn := congrArg (fun k => k.1 (𝟙 A.obj))
    (φ.hom.naturality (ObjectProperty.homMk f : A ⟶ B))
  have hu := congrArg (fun k => k.1 one) h
  exact hn.trans (congrArg (Y.map (ObjectProperty.homMk f)).1 hu)

/-- The unit of `W(S¹, -)` does not send `1` to the basepoint: `id_{S¹}` is not constant (it moves
the point `0 ∈ ℝ¹`). -/
theorem representedUnit_one_ne_base :
    (representedUnit (sphereW 1)).1 one ≠ ((representedW (sphereW 1)).obj (sphereW 1)).base :=
  fun h => coe_ne_infty (0 : Fin 1 → ℝ)
    (congrArg (fun f : (sphereW 1).obj ⟶ (sphereW 1).obj =>
      f.1 ((0 : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ))) h)

section Smash

variable {X : Type} [TopologicalSpace X] {x₀ : X} {K : Type} [TopologicalSpace K]

/-- `(x, l)` lies in the wedge `X ∨ K₊` collapsed in `X ∧ K₊`. -/
def InWedge (x₀ : X) (z : X × (K ⊕ PUnit.{1})) : Prop := z.1 = x₀ ∨ z.2 = Sum.inr PUnit.unit

omit [TopologicalSpace X] [TopologicalSpace K] in
/-- Two points of `X × K₊` meet in `X ∧ K₊` iff they are equal or both lie in the wedge. -/
theorem smash_mk_eq_iff {z z' : X × (K ⊕ PUnit.{1})} :
    (Quot.mk _ z : SmashProduct x₀ (Sum.inr PUnit.unit : K ⊕ PUnit.{1})) = Quot.mk _ z' ↔
      z = z' ∨ (InWedge x₀ z ∧ InWedge x₀ z') := by
  constructor
  · intro h
    have h' := Quot.eqvGen_exact h
    clear h
    induction h' with
    | rel a b hab => exact Or.inr hab
    | refl => exact Or.inl rfl
    | symm a b _ ih => exact ih.imp Eq.symm And.symm
    | trans a b c _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | ⟨ha, hb⟩
      · exact ih₂
      · rcases ih₂ with rfl | ⟨-, hc⟩
        · exact Or.inr ⟨ha, hb⟩
        · exact Or.inr ⟨ha, hc⟩
  · rintro (rfl | ⟨h, h'⟩)
    · rfl
    · exact Quot.sound ⟨h, h'⟩

/-- An open set of `X × K₊` containing the whole wedge with any of its points has open image in
`X ∧ K₊`. -/
theorem isOpen_smash_image {S : Set (X × (K ⊕ PUnit.{1}))} (hS : IsOpen S)
    (hsat : ∀ z ∈ S, InWedge x₀ z → ∀ z', InWedge x₀ z' → z' ∈ S) :
    IsOpen ((Quot.mk _ '' S : Set (SmashProduct x₀ (Sum.inr PUnit.unit : K ⊕ PUnit.{1})))) := by
  refine isQuotientMap_quot_mk.isOpen_preimage.1 ?_
  convert hS using 1
  refine Set.ext fun z => ⟨fun ⟨z', hz', e⟩ => ?_, fun hz => ⟨z, hz, rfl⟩⟩
  rcases smash_mk_eq_iff.1 e with rfl | ⟨h, h'⟩
  · exact hz'
  · exact hsat z' hz' h z h'

/-- `W(B, B') × (X(B) ∧ K₊) → X(B') ∧ K₊` is continuous for `K` compact: a tube-lemma argument
around the wedge `{x₀} × K`. -/
theorem continuous_smash_eval [CompactSpace K] {P X' : Type} [TopologicalSpace P]
    [TopologicalSpace X'] {x₀' : X'} (e : P → X → X') (he : Continuous fun q : P × X => e q.1 q.2)
    (he0 : ∀ p, e p x₀ = x₀') :
    Continuous fun q : P × SmashProduct x₀ (Sum.inr PUnit.unit : K ⊕ PUnit.{1}) =>
      (SmashProduct.map (e q.1) id (he0 q.1) rfl q.2 :
        SmashProduct x₀' (Sum.inr PUnit.unit : K ⊕ PUnit.{1})) := by
  set G := fun q : P × SmashProduct x₀ (Sum.inr PUnit.unit : K ⊕ PUnit.{1}) =>
      (SmashProduct.map (e q.1) id (he0 q.1) rfl q.2 :
        SmashProduct x₀' (Sum.inr PUnit.unit : K ⊕ PUnit.{1})) with hG
  have hGπ : Continuous fun w : P × (X × (K ⊕ PUnit.{1})) => G (w.1, Quot.mk _ w.2) :=
    continuous_quot_mk.comp ((he.comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd))
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨p, q⟩ hpq
  obtain ⟨z, rfl⟩ := Quot.exists_rep q
  set Ω := (fun w : P × (X × (K ⊕ PUnit.{1})) => G (w.1, Quot.mk _ w.2)) ⁻¹' U with hΩdef
  have hΩ : IsOpen Ω := hU.preimage hGπ
  have hsat : ∀ p' z' z'', InWedge x₀ z' → InWedge x₀ z'' → (p', z') ∈ Ω → (p', z'') ∈ Ω :=
    fun p' z' z'' h' h'' hz => by
      have : (Quot.mk _ z' : SmashProduct x₀ (Sum.inr PUnit.unit : K ⊕ PUnit.{1})) =
        Quot.mk _ z'' := smash_mk_eq_iff.2 (Or.inr ⟨h', h''⟩)
      show G (p', Quot.mk _ z'') ∈ U
      rw [← this]; exact hz
  obtain ⟨V1, NM, hV1, hNM, hpV1, hzNM, hsub⟩ := isOpen_prod_iff.1 hΩ p z hpq
  by_cases hb : (p, ((x₀, Sum.inr PUnit.unit) : X × (K ⊕ PUnit.{1}))) ∈ Ω
  ·
    set Ω' := {w : (P × X) × (K ⊕ PUnit.{1}) | (w.1.1, (w.1.2, w.2)) ∈ Ω}
    have hΩ' : IsOpen Ω' := hΩ.preimage (continuous_fst.fst.prodMk
      (continuous_fst.snd.prodMk continuous_snd))
    obtain ⟨u, v, hu, -, hpu, hv, huv⟩ := generalized_tube_lemma (s := {(p, x₀)})
      isCompact_singleton (t := Set.univ) isCompact_univ hΩ' (by
        rintro ⟨⟨p', x'⟩, l⟩ ⟨h1, -⟩
        obtain ⟨h1, h2⟩ := Prod.mk.inj h1
        subst p' x'
        exact hsat p _ _ (Or.inr rfl) (Or.inl rfl) hb)
    obtain ⟨V2, N', hV2, hN', hpV2, hxN', hsub'⟩ := isOpen_prod_iff.1 hu p x₀ (hpu rfl)
    set S := NM ∪ N' ×ˢ Set.univ ∪ Set.univ ×ˢ {Sum.inr PUnit.unit}
    have hSΩ : ∀ p' ∈ V1 ∩ V2, ∀ z' ∈ S, (p', z') ∈ Ω := by
      rintro p' ⟨h1, h2⟩ z' ((hz' | ⟨hx', -⟩) | ⟨-, hl'⟩)
      · exact hsub (Set.mk_mem_prod h1 hz')
      · exact huv (Set.mk_mem_prod (hsub' (Set.mk_mem_prod h2 hx')) (hv (Set.mem_univ z'.2)))
      · refine hsat p' ((z'.1, Sum.inr PUnit.unit) : X × (K ⊕ PUnit.{1})) z' (Or.inr rfl)
          (Or.inr hl') ?_
        have := huv (Set.mk_mem_prod (hsub' (Set.mk_mem_prod h2 hxN'))
          (hv (Set.mem_univ (Sum.inr PUnit.unit))))
        exact hsat p' _ _ (Or.inl rfl) (Or.inr rfl) this
    refine ⟨(V1 ∩ V2) ×ˢ (Quot.mk _ '' S), ?_, (hV1.inter hV2).prod (isOpen_smash_image ?_ ?_),
      ⟨hpV1, hpV2⟩, z, Or.inl (Or.inl hzNM), rfl⟩
    · rintro ⟨p', q'⟩ ⟨hp', z', hz', rfl⟩
      exact hSΩ p' hp' z' hz'
    · exact ((hNM.union (hN'.prod isOpen_univ)).union (isOpen_univ.prod (by
        rw [← Set.image_singleton]; exact isOpenMap_inr _ (isOpen_discrete _))))
    · rintro z' - - z'' (hx'' | hl'')
      · exact Or.inl (Or.inr ⟨hx'' ▸ hxN', Set.mem_univ _⟩)
      · exact Or.inr ⟨Set.mem_univ _, hl''⟩
  · refine ⟨V1 ×ˢ (Quot.mk _ '' NM), ?_, hV1.prod (isOpen_smash_image hNM ?_), hpV1, z, hzNM,
      rfl⟩
    · rintro ⟨p', q'⟩ ⟨hp', z', hz', rfl⟩
      exact hsub (Set.mk_mem_prod hp' hz')
    · intro z' hz' h' z'' _
      exact absurd (hsat p z' _ h' (Or.inr rfl) (hsub (Set.mk_mem_prod hpV1 hz'))) hb

end Smash

/-- `f ∧ g` is continuous on smash products. -/
theorem continuous_smash_map {X X' Y Y' : Type} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace Y] [TopologicalSpace Y'] {x₀ : X} {y₀ : Y} {x₀' : X'} {y₀' : Y'}
    {f : X → X'} {g : Y → Y'} (hf : Continuous f) (hg : Continuous g) (hf0 : f x₀ = x₀')
    (hg0 : g y₀ = y₀') :
    Continuous (SmashProduct.map f g hf0 hg0 : SmashProduct x₀ y₀ → SmashProduct x₀' y₀') :=
  continuous_quot_lift _ (continuous_quot_mk.comp (hf.prodMap hg))

/-- Two maps of W-spaces agreeing levelwise and pointwise are equal. -/
theorem wHom_ext {X Y : WT} {f g : X ⟶ Y}
    (h : ∀ B (x : X.obj B), (f.hom.app B).1 x = (g.hom.app B).1 x) : f = g :=
  InducedCategory.hom_ext (NatTrans.ext (funext fun B => Subtype.ext (ContinuousMap.ext (h B))))

/-- The W-space `X ∧ K₊`, `B ↦ X(B) ∧ K₊`. -/
noncomputable def smashW (X : WT) (K : CompHaus.{0}) : ContinuousFunctorOn.{0, 0} IsFiniteCW where
  obj B := ⟨SmashProduct (X.obj B).base (Sum.inr PUnit.unit : K ⊕ PUnit.{1}),
    SmashProduct.base _ _⟩
  map {B B'} g := ⟨⟨SmashProduct.map (X.map g).1 id (X.map g).2 rfl,
      continuous_smash_map (X.map g).1.continuous continuous_id _ _⟩,
    congrArg (fun x => (Quot.mk _ (x, Sum.inr PUnit.unit) :
      SmashProduct (X.obj B').base (Sum.inr PUnit.unit : K ⊕ PUnit.{1}))) (X.map g).2⟩
  map_id B := Subtype.ext (ContinuousMap.ext (Quot.ind fun z => by
    show Quot.mk _ ((X.map (𝟙 B)).1 z.1, z.2) = Quot.mk _ z
    rw [X.map_id]; rfl))
  map_comp {B B' B''} g g' := Subtype.ext (ContinuousMap.ext (Quot.ind fun z => by
    show Quot.mk _ ((X.map (g ≫ g')).1 z.1, z.2) = Quot.mk _ ((X.map g').1 ((X.map g).1 z.1), z.2)
    rw [X.map_comp]; rfl))
  continuous_map B B' := fun f hf =>
    continuous_smash_eval (e := fun t x => (X.map (ObjectProperty.homMk (f t))).1 x)
      (X.continuous_map B B' f hf) fun t => (X.map (ObjectProperty.homMk (f t))).2
  map_const B B' := Subtype.ext (ContinuousMap.ext (Quot.ind fun z => by
    show Quot.mk _ ((X.map (ObjectProperty.homMk (const B.obj B'.obj))).1 z.1, z.2) =
      Quot.mk _ ((X.obj B').base, Sum.inr PUnit.unit)
    rw [X.map_const]
    exact Quot.sound ⟨Or.inl rfl, Or.inr rfl⟩))

/-- `X ∧ K₊`, the smash product of `X` with `K` with a disjoint basepoint added, as an object
of `WT`. -/
noncomputable def smashWObj (X : WT) (K : CompHaus.{0}) : WT := smashW X K

/-- `X ∧ g₊ : X ∧ K₊ → X ∧ L₊`. -/
noncomputable def smashMapRight (X : WT) {K L : CompHaus.{0}} (g : K ⟶ L) :
    smashWObj X K ⟶ smashWObj X L :=
  ⟨{ app _ := ⟨⟨SmashProduct.map id (Sum.map (ConcreteCategory.hom g) id) rfl rfl,
        continuous_smash_map continuous_id ((ConcreteCategory.hom g).continuous.sumMap
          continuous_id) _ _⟩, rfl⟩
     naturality _ _ _ := Subtype.ext (ContinuousMap.ext (Quot.ind fun _ => rfl)) }⟩

/-- `f ∧ K₊ : X ∧ K₊ → Y ∧ K₊`. -/
noncomputable def smashMapLeft {X Y : WT} (f : X ⟶ Y) (K : CompHaus.{0}) :
    smashWObj X K ⟶ smashWObj Y K :=
  ⟨{ app B := ⟨⟨SmashProduct.map (f.hom.app B).1 id (f.hom.app B).2 rfl,
        continuous_smash_map (f.hom.app B).1.continuous continuous_id _ _⟩,
        congrArg (fun x => (Quot.mk _ (x, Sum.inr PUnit.unit) :
          SmashProduct (Y.obj B).base (Sum.inr PUnit.unit : K ⊕ PUnit.{1}))) (f.hom.app B).2⟩
     naturality B B' g := Subtype.ext (ContinuousMap.ext (Quot.ind fun z => by
       show Quot.mk _ ((f.hom.app B').1 ((X.map g).1 z.1), z.2) =
         Quot.mk _ ((Y.map g).1 ((f.hom.app B).1 z.1), z.2)
       have := congrArg (fun k => k.1 z.1) (f.hom.naturality g)
       exact congrArg (fun x => Quot.mk _ (x, z.2)) this)) }⟩

/-- The bifunctor `(X, K) ↦ X ∧ K₊`. -/
noncomputable def smashBifunctor : WT ⥤ CompHaus.{0} ⥤ WT where
  obj X :=
    { obj K := smashWObj X K
      map g := smashMapRight X g
      map_id _ := wHom_ext fun _ => Quot.ind fun z => by
        show Quot.mk _ (z.1, Sum.map id id z.2) = Quot.mk _ z
        rw [Sum.map_id_id]; rfl
      map_comp _ _ := wHom_ext fun _ => Quot.ind fun z => by
        show Quot.mk _ (z.1, Sum.map _ id z.2) = Quot.mk _ (z.1, Sum.map _ id (Sum.map _ id z.2))
        rw [Sum.map_map]; rfl }
  map f :=
    { app K := smashMapLeft f K
      naturality _ _ _ := wHom_ext fun _ => Quot.ind fun _ => rfl }
  map_id X := NatTrans.ext (funext fun K => wHom_ext fun B => Quot.ind fun z => rfl)
  map_comp f g := NatTrans.ext (funext fun K => wHom_ext fun B => Quot.ind fun z => rfl)

/-- `X(B) ∧ ∗₊ → X(B)`, `x ∧ ∗ ↦ x`, `x ∧ + ↦ x₀`. -/
noncomputable def unsmashFun {X : Type} (x₀ : X) (z : X × (PUnit.{1} ⊕ PUnit.{1})) : X :=
  Sum.elim (fun _ => z.1) (fun _ => x₀) z.2

/-- `unsmashFun` sends the wedge to the basepoint. -/
theorem unsmashFun_of_inWedge {X : Type} {x₀ : X} {z : X × (PUnit.{1} ⊕ PUnit.{1})}
    (h : InWedge x₀ z) : unsmashFun x₀ z = x₀ := by
  rcases z with ⟨x, l | l⟩
  · rcases h with h | h
    · exact h
    · exact absurd h Sum.inl_ne_inr
  · rfl

/-- `unsmashFun` is continuous. -/
theorem continuous_unsmashFun {X : Type} [TopologicalSpace X] (x₀ : X) :
    Continuous (unsmashFun (X := X) x₀) := by
  have h : Continuous (Sum.elim (fun p : X × PUnit.{1} => p.1) fun _ : X × PUnit.{1} => x₀) :=
    continuous_sum_dom.2 ⟨continuous_fst, continuous_const⟩
  refine (h.comp (Homeomorph.prodSumDistrib (X := X) (Y := PUnit.{1})
    (Z := PUnit.{1})).continuous).congr fun z => ?_
  rcases z with ⟨x, l | l⟩ <;> rfl

/-- The levelwise homeomorphism `X(B) ≅ X(B) ∧ ∗₊`, `x ↦ x ∧ ∗`. -/
noncomputable def unitLevelIso (X : WT) (B : FiniteCW.{0}) :
    X.obj B ≅ (smashWObj X (CompHaus.of PUnit.{1})).obj B where
  hom := ⟨⟨fun x => Quot.mk _ (x, Sum.inl PUnit.unit),
    continuous_quot_mk.comp (continuous_id.prodMk continuous_const)⟩,
    Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩⟩
  inv := ⟨⟨Quot.lift (unsmashFun (X.obj B).base) fun a b h =>
      (unsmashFun_of_inWedge h.1).trans (unsmashFun_of_inWedge h.2).symm,
    continuous_quot_lift _ (continuous_unsmashFun _)⟩, rfl⟩
  hom_inv_id := rfl
  inv_hom_id := Subtype.ext (ContinuousMap.ext (Quot.ind fun z => by
    rcases z with ⟨x, l | l⟩
    · rfl
    · exact Quot.sound ⟨Or.inl rfl, Or.inr rfl⟩))

/-- `X ≅ X ∧ ∗₊`, `x ↦ x ∧ ∗` levelwise. -/
noncomputable def unitIsoW (X : WT) : X ≅ smashWObj X (CompHaus.of PUnit.{1}) :=
  InducedCategory.isoMk (NatIso.ofComponents (unitLevelIso X) fun _ => rfl)

/-- The natural isomorphism `X ≅ X ∧ ∗₊`. -/
noncomputable def unitIso : 𝟭 WT ≅ smashBifunctor.flip.obj (CompHaus.of PUnit.{1}) :=
  NatIso.ofComponents unitIsoW fun _ => rfl

/-- Off the basepoint, the two ends `x ∧ 0` and `x ∧ 1` of the cylinder `X(B) ∧ I₊` differ. -/
theorem smash_mk_zero_ne_one {X : Type} {x₀ x : X} (hx : x ≠ x₀) :
    (Quot.mk _ (x, Sum.inl 0) : SmashProduct x₀ (Sum.inr PUnit.unit : unitInterval ⊕ PUnit.{1})) ≠
      Quot.mk _ (x, Sum.inl 1) := by
  intro h
  rcases smash_mk_eq_iff.1 h with h | ⟨h | h, -⟩
  · exact zero_ne_one (Sum.inl_injective (congrArg Prod.snd h))
  · exact hx h
  · exact Sum.inl_ne_inr h

end Models.WSpaceRepresented
