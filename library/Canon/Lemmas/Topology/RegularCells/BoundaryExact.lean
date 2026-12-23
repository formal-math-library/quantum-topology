/-
The flags below a cell have the chains of a sphere.
-/
import Canon.Lemmas.Topology.RegularCells.FlagChains
import Canon.Lemmas.Topology.RegularCells.SphereChains

/-!
# Exactness of the chains of flags below a cell

The flags below a cell of dimension `k` triangulate its boundary sphere.  So their integral chains
are exact in the augmented sense below the degree `k - 1`, and the cycles of degree `k - 1` are
the multiples of the combination of the fundamental chains of the boundary cells.

* `Topology.RegularCells.IsBoundaryFlag`: the flags below a cell of a given size.
* `Topology.RegularCells.exists_flagBoundary_eq`: exactness.
* `Topology.RegularCells.exists_eq_mul_boundaryChain`: the top cycles.
-/

open Metric Set

noncomputable section

namespace Topology.RegularCells

section Extend

/-- A chain of simplices, extended by zero, has its simplicial boundary. -/
theorem simplexBoundary_eq_flagBoundary {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (T : TriangulationB Y) (q : ℕ) (z : Finset (Fin T.numVertices) → ℤ)
    (hz : ∀ s, z s ≠ 0 → s ∈ T.faces ∧ s.card = q + 2) (t : T.Simplex q) :
    T.simplexBoundary q (fun s => z s.1) t = flagBoundary z t.1 := by
  classical
  rw [TriangulationB.simplexBoundary, ← Finset.sum_product', flagBoundary]
  have hsign : ∀ (s : T.Simplex (q + 1)) (i : Fin (q + 2)),
      (-1 : ℤ) ^ (i : ℕ) = flagSign s.1 (s.vertex i) := by
    intro s i
    have : s.1.filter (· < s.vertex i) = (Finset.Iio i).map s.vertex.toEmbedding := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio, RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨hv, hlt⟩
        obtain ⟨j, hj⟩ : ∃ j, s.vertex j = v := by
          have h := Finset.range_orderEmbOfFin s.1 s.2.2
          exact h.ge hv
        exact ⟨j, s.vertex.lt_iff_lt.1 (hj ▸ hlt), hj⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨Finset.orderEmbOfFin_mem _ _ _, s.vertex.lt_iff_lt.2 hj⟩
    rw [flagSign, this, Finset.card_map, Fin.card_Iio]
  refine Finset.sum_bij_ne_zero (fun x _ _ => x.1.vertex x.2) (fun _ _ _ => Finset.mem_univ _)
    (fun x _ hx y _ hy h => ?_) (fun v _ hv => ?_) fun x _ hx => ?_
  · obtain ⟨s, i⟩ := x
    obtain ⟨s', i'⟩ := y
    simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at hx hy h
    have hs : s = s' := by
      refine Subtype.ext ?_
      have h1 : s.1 = insert (s.vertex i) t.1 := by
        rw [← hx.1]
        exact (Finset.insert_erase (Finset.orderEmbOfFin_mem _ _ _)).symm
      have h2 : s'.1 = insert (s'.vertex i') t.1 := by
        rw [← hy.1]
        exact (Finset.insert_erase (Finset.orderEmbOfFin_mem _ _ _)).symm
      rw [h1, h2, h]
    subst hs
    rw [s.vertex.injective h]
  · simp only [ne_eq, ite_eq_left_iff, Classical.not_imp, mul_eq_zero, not_or] at hv
    obtain ⟨hvt, -, hz0⟩ := hv
    obtain ⟨hf, hc⟩ := hz _ hz0
    let s : T.Simplex (q + 1) := ⟨insert v t.1, hf, hc⟩
    obtain ⟨i, hi⟩ : ∃ i, s.vertex i = v :=
      (Finset.range_orderEmbOfFin s.1 s.2.2).ge (Finset.mem_insert_self _ _)
    have hface : s.face i = t := Subtype.ext (by
      show s.1.erase (s.vertex i) = t.1
      rw [hi]
      exact Finset.erase_insert hvt)
    exact ⟨(s, i), Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      by simp [hface, hz0, s], hi⟩
  · obtain ⟨s, i⟩ := x
    simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at hx
    simp only [if_pos hx.1]
    have h1 : t.1 = s.1.erase (s.vertex i) := by rw [← hx.1]; rfl
    rw [h1, if_neg (Finset.notMem_erase _ _),
      Finset.insert_erase (a := s.vertex i) (Finset.orderEmbOfFin_mem _ _ _)]
    show _ = flagSign s.1 (s.vertex i) * z s.1
    rw [hsign]

end Extend

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Type*} [Fintype C] [DecidableEq C]
  {R : RegularCells X C} {n : ℕ}

/-- A set of vertices is a flag below the cell `c` with `q` cells. -/
def IsBoundaryFlag (R : RegularCells X C) (e : C ≃ Fin n) (c : C) (q : ℕ)
    (t : Finset (Fin n)) : Prop :=
  t.card = q ∧ (∀ v ∈ t, R.Below (e.symm v) c) ∧
    ∀ a ∈ t, ∀ b ∈ t, a ≠ b →
      R.Below (e.symm a) (e.symm b) ∨ R.Below (e.symm b) (e.symm a)

variable {e : C ≃ Fin n} {ε : C → C → ℤ}

/-- The combination of the fundamental chains of the boundary cells is supported on the flags
below the cell. -/
theorem isBoundaryFlag_of_boundaryChain_ne_zero (hε : R.IsIncidence ε)
    (he : ∀ a b, R.dim a < R.dim b → e a < e b) {q : ℕ} {c : C} {t : Finset (Fin n)}
    (h : ∑ f, ε f c * R.fundamentalChain e ε q f t ≠ 0) : IsBoundaryFlag R e c (q + 1) t := by
  obtain ⟨f, -, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨-, -, -, h4, h5, h6⟩ := of_fundamentalChain_ne_zero hε he q f t (right_ne_zero_of_mul hf)
  have hfc := (hε.support f c (left_ne_zero_of_mul hf)).2
  refine ⟨h4, fun v hv => ?_, fun a ha b hb hne => ?_⟩
  · by_cases hvf : v = e f
    · rwa [hvf, e.symm_apply_apply]
    · exact (h6 v hv hvf).trans hfc
  · exact h5.2 _ (Finset.mem_map_of_mem e.symm.toEmbedding ha) _
      (Finset.mem_map_of_mem e.symm.toEmbedding hb) fun h => hne (e.symm.injective h)

/-- The flags below a cell of dimension `m + 1` triangulate a sphere of dimension `m`. -/
theorem exists_boundary_sphere {c : C} {m : ℕ}
    (hc : R.dim c = m + 1) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (T : TriangulationB Y)
      (_ : Y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
      (ψ : Fin T.numVertices ↪o Fin n),
      (∀ (q : ℕ) (s : Finset (Fin T.numVertices)), IsBoundaryFlag R e c (q + 1)
        (s.map ψ.toEmbedding) ↔ s ∈ T.faces ∧ s.card = q + 1) ∧
      ∀ v, R.Below (e.symm v) c → v ∈ range ψ := by
  classical
  set Sc := Finset.univ.filter fun v : Fin n => R.Below (e.symm v) c with hSc
  let ψ : Fin Sc.card ↪o Fin n := Sc.orderEmbOfFin rfl
  have hmem : ∀ i, R.Below (e.symm (ψ i)) c := fun i =>
    (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem Sc rfl i)).2
  have hψ : ∀ v, R.Below (e.symm v) c → v ∈ range ψ := fun v hv => by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩
  let e' : {f // R.Below f c} ≃ Fin Sc.card :=
    (Equiv.ofBijective (fun i => (⟨e.symm (ψ i), hmem i⟩ : {f // R.Below f c}))
      ⟨fun i j h => ψ.injective (e.symm.injective (congrArg Subtype.val h)), fun f => by
        obtain ⟨i, hi⟩ := hψ (e f.1) (by rw [e.symm_apply_apply]; exact f.2)
        exact ⟨i, Subtype.ext (by simp [hi])⟩⟩).symm
  have : CompactSpace (R.cell c '' sphere 0 1) :=
    isCompact_iff_compactSpace.1 ((isCompact_sphere 0 1).image_of_continuousOn
      ((R.continuousOn_cell c).mono sphere_subset_closedBall))
  let hY : sphere (0 : Fin (R.dim c) → ℝ) 1 ≃ₜ R.cell c '' sphere 0 1 :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (fun v => ⟨R.cell c v, mem_image_of_mem _ v.2⟩)
        ⟨fun v w h => Subtype.ext (R.injOn_cell c (sphere_subset_closedBall v.2)
          (sphere_subset_closedBall w.2) (congrArg Subtype.val h)),
          fun x => ⟨⟨_, x.2.choose_spec.1⟩, Subtype.ext x.2.choose_spec.2⟩⟩)
      ((((R.continuousOn_cell c).mono sphere_subset_closedBall).domRestrict).subtype_mk _)
  have hfr : Module.finrank ℝ (Fin (R.dim c) → ℝ) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) := by simp [hc]
  refine ⟨sphere (0 : Fin (R.dim c) → ℝ) 1, inferInstance, inferInstance,
    TriangulationB.ofHomeomorph ((R.boundary c).flagComplex e')
      (((R.boundary c).triangulation e').toHomeomorph.trans hY.symm),
    sphereHomeomorphOfContinuousLinearEquiv (ContinuousLinearEquiv.ofFinrankEq hfr), ψ,
    fun q s => ?_, hψ⟩
  show _ ↔ (R.boundary c).IsFlag (s.map e'.symm.toEmbedding) ∧ s.card = q + 1
  constructor
  · rintro ⟨h1, -, h3⟩
    rw [Finset.card_map] at h1
    refine ⟨⟨Finset.map_nonempty.2 (Finset.card_pos.1 (by omega)), fun a ha b hb hne => ?_⟩, h1⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hb
    simp only [R.below_boundary_iff]
    exact h3 _ (Finset.mem_map_of_mem _ hi) _ (Finset.mem_map_of_mem _ hj) fun h =>
      hne (congrArg _ (ψ.injective h))
  · rintro ⟨⟨-, h2⟩, h1⟩
    refine ⟨by rw [Finset.card_map, h1], fun v hv => ?_, fun a ha b hb hne => ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hv
      exact hmem i
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hb
      have := h2 _ (Finset.mem_map_of_mem _ hi) _ (Finset.mem_map_of_mem _ hj) fun h =>
        hne (congrArg ψ (e'.symm.injective h))
      exact this.imp (fun h => (R.below_boundary_iff ..).1 h) fun h => (R.below_boundary_iff ..).1 h

omit [T2Space X] [DecidableEq C] [Fintype C] in
/-- The boundary of a function on the flags below a cell, read in a numbering of these flags. -/
theorem flagBoundary_map {m : ℕ} (ψ : Fin m ↪o Fin n) {c : C}
    (hψ : ∀ v, R.Below (e.symm v) c → v ∈ range ψ) {q : ℕ} {z : Finset (Fin n) → ℤ}
    (hz : ∀ s, z s ≠ 0 → IsBoundaryFlag R e c q s) (s : Finset (Fin m)) :
    flagBoundary (fun u => z (u.map ψ.toEmbedding)) s = flagBoundary z (s.map ψ.toEmbedding) := by
  classical
  refine Fintype.sum_of_injective ψ ψ.injective _ _ (fun v hv => ?_) fun i => ?_
  · split_ifs
    · rfl
    · rw [mul_eq_zero]
      exact Or.inr (by_contra fun h => hv (hψ v ((hz _ h).2.1 v (Finset.mem_insert_self _ _))))
  · have hsign : flagSign (insert i s) i = flagSign ((insert i s).map ψ.toEmbedding) (ψ i) := by
      rw [flagSign, flagSign, Finset.filter_map, Finset.card_map]
      simp
    simp only [Finset.map_insert] at hsign
    simp [Finset.map_insert, hsign]

/-- **Exactness of the flags below a cell.** -/
theorem exists_flagBoundary_eq {c : C} {q : ℕ}
    (hq : q + 1 < R.dim c) (z : Finset (Fin n) → ℤ)
    (hz : ∀ s, z s ≠ 0 → IsBoundaryFlag R e c (q + 1) s)
    (hcyc : ∀ t, IsBoundaryFlag R e c q t → flagBoundary z t = 0) :
    ∃ w : Finset (Fin n) → ℤ, (∀ s, w s ≠ 0 → IsBoundaryFlag R e c (q + 2) s) ∧
      ∀ t, IsBoundaryFlag R e c (q + 1) t → flagBoundary w t = z t := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, R.dim c = m + 1 := ⟨R.dim c - 1, by omega⟩
  obtain ⟨Y, _, _, T, hY, ψ, hface, hψ⟩ := exists_boundary_sphere (e := e) hm
  let Z : Finset (Fin T.numVertices) → ℤ := fun s => z (s.map ψ.toEmbedding)
  have hZ : ∀ s, Z s ≠ 0 → s ∈ T.faces ∧ s.card = q + 1 := fun s h => (hface q s).1 (hz _ h)
  have hw : ∃ w : T.Simplex (q + 1) → ℤ, T.simplexBoundary q w = fun s => Z s.1 := by
    cases q with
    | zero =>
      refine T.exists_eq_zero_sum_of_sphere hY (by omega) _ ?_
      have h0 := hcyc ∅ ⟨Finset.card_empty, by simp, by simp⟩
      rw [← Finset.map_empty ψ.toEmbedding, ← flagBoundary_map ψ hψ hz] at h0
      rw [← h0, flagBoundary]
      refine Fintype.sum_bijective (fun s : T.Simplex 0 => s.vertex 0) ⟨fun s s' h => ?_, fun v =>
        ⟨⟨{v}, T.singleton_mem v, Finset.card_singleton v⟩, ?_⟩⟩ _ _ fun s => ?_
      · have hs : ∀ s : T.Simplex 0, s.1 = {s.vertex 0} := fun s =>
          Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.orderEmbOfFin_mem _ _ _, fun x hx =>
            Finset.card_le_one.1 s.2.2.le x hx _ (Finset.orderEmbOfFin_mem _ _ _)⟩
        simp only at h
        exact Subtype.ext (by rw [hs s, hs s', h])
      · exact Finset.mem_singleton.1 (Finset.orderEmbOfFin_mem _ _ _)
      · have hs : s.1 = {s.vertex 0} :=
          Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.orderEmbOfFin_mem _ _ _, fun x hx =>
            Finset.card_le_one.1 s.2.2.le x hx _ (Finset.orderEmbOfFin_mem _ _ _)⟩
        simp [flagSign, Z, hs, Finset.filter_singleton]
    | succ q =>
      refine T.exists_boundary_eq_of_sphere hY (by omega) _ (funext fun t => ?_)
      rw [simplexBoundary_eq_flagBoundary T q Z hZ t]
      show flagBoundary (fun u => z (u.map ψ.toEmbedding)) t.1 = 0
      rw [flagBoundary_map ψ hψ hz]
      exact hcyc _ ((hface q t.1).2 ⟨t.2.1, t.2.2⟩)
  obtain ⟨w, hw⟩ := hw
  let W : Finset (Fin T.numVertices) → ℤ := fun s =>
    if h : s ∈ T.faces ∧ s.card = q + 2 then w ⟨s, h⟩ else 0
  let w' : Finset (Fin n) → ℤ := fun t =>
    if IsBoundaryFlag R e c (q + 2) t then W (Finset.univ.filter fun i => ψ i ∈ t) else 0
  have hw' : ∀ s, w' s ≠ 0 → IsBoundaryFlag R e c (q + 2) s := fun s h =>
    by_contra fun hn => h (if_neg hn)
  refine ⟨w', hw', fun t ht => ?_⟩
  have hpre : ∀ (t : Finset (Fin n)), (∀ v ∈ t, R.Below (e.symm v) c) →
      (Finset.univ.filter fun i => ψ i ∈ t).map ψ.toEmbedding = t := by
    intro t ht
    ext v
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    exact ⟨fun ⟨i, hi, hiv⟩ => hiv ▸ hi, fun hv =>
      (hψ v (ht v hv)).elim fun i hi => ⟨i, hi.symm ▸ hv, hi⟩⟩
  have hW : (fun u => w' (u.map ψ.toEmbedding)) = W := by
    funext u
    have hu : (Finset.univ.filter fun i => ψ i ∈ u.map ψ.toEmbedding) = u := by
      ext i
      simp
    by_cases hf : IsBoundaryFlag R e c (q + 2) (u.map ψ.toEmbedding)
    · simp only [w', if_pos hf, hu]
    · simp only [w', if_neg hf, W]
      rw [dif_neg fun h => hf ((hface (q + 1) u).2 h)]
  set u := Finset.univ.filter fun i => ψ i ∈ t with hu
  have hut : u.map ψ.toEmbedding = t := hpre t ht.2.1
  rw [← hut] at ht ⊢
  rw [← flagBoundary_map ψ hψ hw', hW]
  obtain ⟨hf, hcard⟩ := (hface q u).1 ht
  rw [← simplexBoundary_eq_flagBoundary T q W (fun s h => by_contra fun hn => h (dif_neg hn))
    ⟨u, hf, hcard⟩]
  have hWw : (fun s : T.Simplex (q + 1) => W s.1) = w := funext fun s => dif_pos s.2
  rw [hWw, hw]

/-- **The top cycles below a cell.** -/
theorem exists_eq_mul_boundaryChain (hε : R.IsIncidence ε)
    (he : ∀ a b, R.dim a < R.dim b → e a < e b) {c : C} {q : ℕ} (hc : R.dim c = q + 1)
    (z : Finset (Fin n) → ℤ) (hz : ∀ s, z s ≠ 0 → IsBoundaryFlag R e c (q + 1) s)
    (hcyc : ∀ t, IsBoundaryFlag R e c q t → flagBoundary z t = 0) :
    ∃ a, ∀ t, z t = a * ∑ f, ε f c * R.fundamentalChain e ε q f t := by
  classical
  obtain ⟨f₀, hf₀⟩ := hε.exists_unit c (by omega)
  have hf₀' : ε f₀ c ≠ 0 := fun h => by simp [h] at hf₀
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · -- an edge has at most two end points
    have hdim0 : ∀ v : Fin n, R.Below (e.symm v) c → R.dim (e.symm v) = 0 := fun v hv => by
      have := hv.dim_lt
      omega
    have hsub : (Finset.univ.filter fun f => R.Below f c).card ≤ 2 := by
      have hpre : ∀ f, R.Below f c → ∃ v ∈ sphere (0 : Fin (R.dim c) → ℝ) 1,
          R.cell c v = R.cell f 0 := fun f hf => hf ⟨0, mem_ball_self one_pos, rfl⟩
      choose! p hp hpc using hpre
      let i₀ : Fin (R.dim c) := ⟨0, by omega⟩
      refine (Finset.card_le_card_of_injOn (fun f => decide (0 < p f i₀))
        (fun _ _ => Finset.mem_univ _) fun f hf g hg h => ?_).trans (by simp)
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf hg
      have hu : ∀ f, R.Below f c → p f = (fun _ => 1) ∨ p f = fun _ => -1 := fun f hf => by
        have hn : ‖p f‖ = 1 := mem_sphere_zero_iff_norm.1 (hp f hf)
        have he' : ∀ i, i = i₀ := fun i => Fin.ext (by have := i.isLt; simp [i₀]; omega)
        have hn' : |p f i₀| = 1 := by
          refine le_antisymm (hn ▸ norm_le_pi_norm (p f) i₀) (hn ▸ ?_)
          exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => by
            rw [he' i]
            exact le_rfl
        rcases (abs_eq zero_le_one).1 hn' with h | h
        · exact Or.inl (funext fun i => by rw [he' i]; exact h)
        · exact Or.inr (funext fun i => by rw [he' i]; exact h)
      have hfg : p f = p g := by
        rcases hu f hf with h1 | h1 <;> rcases hu g hg with h2 | h2 <;>
          simp [h1, h2] at h ⊢ <;> linarith
      have := (hpc f hf).symm.trans ((congrArg (R.cell c) hfg).trans (hpc g hg))
      rw [← R.carrier_cell (c := f) (mem_ball_self one_pos), this,
        R.carrier_cell (mem_ball_self one_pos)]
    have hz1 : ∀ t, z t ≠ 0 → ∃ f, R.Below f c ∧ t = {e f} := fun t ht => by
      obtain ⟨h1, h2, -⟩ := hz t ht
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h1
      exact ⟨e.symm v, h2 v (Finset.mem_singleton_self v), by simp⟩
    have hchain : ∀ g, R.Below g c →
        ∑ f, ε f c * R.fundamentalChain e ε 0 f {e g} = ε g c := fun g hg => by
      rw [Finset.sum_eq_single g (fun f _ hf => by simp [fundamentalChain, Ne.symm hf]) (by simp)]
      have := hdim0 (e g) (by simpa using hg)
      simp_all [fundamentalChain]
    have hsum : ∀ g : C, ∀ h : C, R.Below g c → R.Below h c → g ≠ h →
        z {e g} + z {e h} = 0 ∧ ε g c + ε h c = 0 := by
      intro g h hg hh hne
      have hall : ∀ f, R.Below f c → f = g ∨ f = h := fun f hf => by
        by_contra hc'
        push Not at hc'
        have : ({f, g, h} : Finset C) ⊆ Finset.univ.filter fun f => R.Below f c := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> simp [hf, hg, hh]
        have hc3 := (Finset.card_le_card this).trans hsub
        rw [Finset.card_eq_three.2 ⟨f, g, h, hc'.1, hc'.2, hne, rfl⟩] at hc3
        omega
      refine ⟨?_, ?_⟩
      · have h0 := hcyc ∅ ⟨Finset.card_empty, by simp, by simp⟩
        rw [flagBoundary, Finset.sum_eq_add (e g) (e h) (fun he' => hne (e.injective he'))] at h0
        · simpa [flagSign, Finset.filter_singleton] using h0
        · intro v _ hv
          by_contra hv'
          have : z {v} ≠ 0 := fun hz0 => hv' (by simp [hz0])
          obtain ⟨f, hf, hfv⟩ := hz1 _ this
          rw [Finset.singleton_inj] at hfv
          rcases hall f hf with rfl | rfl
          exacts [hv.1 hfv, hv.2 hfv]
        all_goals simp
      · rw [← hε.edge c hc, Finset.sum_eq_add g h hne]
        · intro f _ hf
          by_contra hf'
          rcases hall f (hε.support f c hf').2 with rfl | rfl
          exacts [hf.1 rfl, hf.2 rfl]
        all_goals simp
    refine ⟨z {e f₀} * ε f₀ c, fun t => ?_⟩
    by_cases ht : ∃ f, R.Below f c ∧ t = {e f}
    · obtain ⟨g, hg, rfl⟩ := ht
      rw [hchain g hg]
      by_cases hgf : g = f₀
      · rw [hgf, mul_assoc, hf₀, mul_one]
      · obtain ⟨h1, h2⟩ := hsum g f₀ hg (hε.support f₀ c hf₀').2 hgf
        linear_combination h1 - z {e f₀} * ε f₀ c * h2 + z {e f₀} * hf₀
    · rw [by_contra fun h => ht (hz1 t h), Finset.sum_eq_zero, mul_zero]
      intro f _
      by_contra hf
      obtain ⟨hd, hfc⟩ := hε.support f c (left_ne_zero_of_mul hf)
      refine ht ⟨f, hfc, ?_⟩
      obtain ⟨-, hmem, -, hcard, -⟩ :=
        of_fundamentalChain_ne_zero hε he 0 f t (right_ne_zero_of_mul hf)
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hcard
      rw [Finset.mem_singleton.1 hmem]
  · obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    obtain ⟨Y, _, _, T, hY, ψ, hface, hψ⟩ := exists_boundary_sphere (e := e) hc
    have htop : IsEmpty (T.Simplex (p + 2)) := ⟨fun s => by
      obtain ⟨h1, h2, h3⟩ := (hface (p + 2) s.1).2 ⟨s.2.1, s.2.2⟩
      have hinj : Set.InjOn (fun v => R.dim (e.symm v)) (s.1.map ψ.toEmbedding : Set (Fin n)) :=
        fun a ha b hb h => by_contra fun hne => by
          rcases h3 a ha b hb hne with hab | hab <;> have := hab.dim_lt <;> simp only at h <;> omega
      have hle : (s.1.map ψ.toEmbedding).card ≤ (Finset.range (p + 2)).card :=
        Finset.card_le_card_of_injOn _ (fun v hv => Finset.mem_range.2 (hc ▸ (h2 v hv).dim_lt))
          hinj
      rw [h1, Finset.card_range] at hle
      omega⟩
    obtain ⟨z₀, hz₀⟩ := T.exists_generator_of_sphere hY htop
    have hgen : ∀ y : Finset (Fin n) → ℤ, (∀ s, y s ≠ 0 → IsBoundaryFlag R e c (p + 2) s) →
        (∀ t, IsBoundaryFlag R e c (p + 1) t → flagBoundary y t = 0) →
        ∃ a, ∀ s : T.Simplex (p + 1), y (s.1.map ψ.toEmbedding) = a * z₀ s := by
      intro y hy hy'
      obtain ⟨a, ha⟩ := hz₀ (fun s => y (s.1.map ψ.toEmbedding)) (funext fun t => by
        rw [simplexBoundary_eq_flagBoundary T p (fun s => y (s.map ψ.toEmbedding))
          (fun s h => (hface (p + 1) s).1 (hy _ h)) t, flagBoundary_map ψ hψ hy]
        exact hy' _ ((hface p t.1).2 ⟨t.2.1, t.2.2⟩))
      exact ⟨a, fun s => congrFun ha s⟩
    set b := fun t => ∑ f, ε f c * R.fundamentalChain e ε (p + 1) f t with hb
    have hbs : ∀ s, b s ≠ 0 → IsBoundaryFlag R e c (p + 2) s := fun s h =>
      isBoundaryFlag_of_boundaryChain_ne_zero hε he h
    have hbcyc : ∀ t, IsBoundaryFlag R e c (p + 1) t → flagBoundary b t = 0 := fun t ht => by
      rw [hb, flagBoundary_sum]
      simp only [fun f => flagBoundary_fundamentalChain hε he p f t ht.1, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun g _ => ?_
      simp only [mul_left_comm (ε _ c), ← mul_assoc, ← Finset.sum_mul, hε.mul_self, zero_mul]
    obtain ⟨a, ha⟩ := hgen z hz hcyc
    obtain ⟨a', ha'⟩ := hgen b hbs hbcyc
    obtain ⟨s₁, hs₁⟩ := exists_fundamentalChain_eq_unit hε he (p + 1) f₀
      (by have := (hε.support f₀ c hf₀').1; omega)
    have hs₁0 : R.fundamentalChain e ε (p + 1) f₀ s₁ ≠ 0 := fun h => by simp [h] at hs₁
    have hbs₁ : b s₁ = ε f₀ c * R.fundamentalChain e ε (p + 1) f₀ s₁ := by
      refine Finset.sum_eq_single f₀ (fun g _ hg => by_contra fun hgs => ?_) (by simp)
      obtain ⟨-, hg1, hg2, -⟩ :=
        of_fundamentalChain_ne_zero hε he _ g s₁ (right_ne_zero_of_mul hgs)
      obtain ⟨-, hf1, hf2, -⟩ := of_fundamentalChain_ne_zero hε he _ f₀ s₁ hs₁0
      exact hg (e.injective (le_antisymm (hf2 _ hg1) (hg2 _ hf1)))
    have hbb : b s₁ * b s₁ = 1 := by
      rw [hbs₁, mul_mul_mul_comm, hf₀, hs₁, one_mul]
    have hpre : ∀ t, IsBoundaryFlag R e c (p + 2) t →
        ∃ s : T.Simplex (p + 1), s.1.map ψ.toEmbedding = t := by
      intro t ht
      have h : (Finset.univ.filter fun i => ψ i ∈ t).map ψ.toEmbedding = t := by
        ext v
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          RelEmbedding.coe_toEmbedding]
        exact ⟨fun ⟨i, hi, hiv⟩ => hiv ▸ hi, fun hv =>
          (hψ v (ht.2.1 v hv)).elim fun i hi => ⟨i, hi.symm ▸ hv, hi⟩⟩
      exact ⟨⟨_, (hface (p + 1) _).1 (h.symm ▸ ht)⟩, h⟩
    obtain ⟨σ, hσ⟩ := hpre s₁ (hbs s₁ fun h => by simp [h] at hbb)
    have hunit : a' * a' = 1 := by
      rw [← hσ, ha'] at hbb
      exact Int.isUnit_mul_self (IsUnit.of_mul_eq_one (z₀ σ * (a' * z₀ σ)) (by linarith))
    refine ⟨a * a', fun t => ?_⟩
    by_cases ht : IsBoundaryFlag R e c (p + 2) t
    · obtain ⟨s, rfl⟩ := hpre t ht
      show _ = a * a' * b _
      rw [ha, ha']
      linear_combination -(a * z₀ s) * hunit
    · rw [by_contra fun h => ht (hz t h)]
      show (0 : ℤ) = a * a' * b t
      rw [by_contra fun h => ht (hbs t h), mul_zero]

end Topology.RegularCells
