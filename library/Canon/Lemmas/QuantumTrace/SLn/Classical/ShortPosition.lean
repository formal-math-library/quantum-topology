/-
Short-piece position of a closed curve on a triangulated surface with boundary.
-/
import Canon.Lemmas.QuantumTrace.SLn.Tighten.Clause
import Canon.Lemmas.QuantumTrace.Classical.ShortParams
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Manifold.CurveCrossings
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Short-piece position on a surface with boundary

Let `γ` be an immersed closed curve in the interior of a surface with a smooth ideal
triangulation, and `h` a height along `γ` which separates the strands over the double points by
more than `c`.  If the component of `γ` in the interior meets an interior edge, a diffeomorphism
smoothly isotopic to the identity carries `γ` to a curve which crosses the edges transversally
and is cut by them into pieces short in the parameters of `γ`.

The surface may have boundary edges and a single face, so crossings are not forced by the faces
of the ends of short intervals.  Instead a short interval after each point of a fine subdivision
is carried into a box around a point of an interior edge, with its ends on the two sides of the
edge; a push to a transverse position keeps it in the box and its ends on their sides.

## Main statements

* `Surface.IdealTriangulation.forall_notMem_edgeSet_of_component`: if the component meets no
  interior edge, the curve meets no edge.
* `Surface.IdealTriangulation.exists_diffeomorph_isCutStructure_short_of_interior`: the
  short-piece position.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {lam : IdealTriangulation S F E}
  {o : Manifold.Orientation (𝓡∂ 2) S}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A closed curve of the interior whose component there meets no interior edge meets no edge. -/
theorem forall_notMem_edgeSet_of_component {γ : ℝ → S} (hγ : Continuous γ)
    (hint : ∀ s, γ s ∈ (𝓡∂ 2).interior S)
    (hw : ¬ ∃ e, ¬ lam.IsBoundaryEdge e ∧
      (lam.edgeSet e ∩ connectedComponentIn ((𝓡∂ 2).interior S) (γ 0)).Nonempty) :
    ∀ s e, γ s ∉ lam.edgeSet e := fun s e he => by
  refine hw ⟨e, fun hb => ?_, γ s, he, ?_⟩
  · have h1 : γ s ∈ (𝓡∂ 2).boundary S := edgeSet_subset_boundary hb he
    rw [← ModelWithCorners.compl_interior] at h1
    exact h1 (hint s)
  · exact (isPreconnected_range hγ).subset_connectedComponentIn (mem_range_self 0)
      (range_subset_iff.2 hint) (mem_range_self s)

/-- Pairs of points are moved to pairs of points inside disjoint connected open sets. -/
private theorem exists_diffeomorph_pairs [T2Space S] {ι : Type*} [Finite ι] {B : ι → Set S}
    (hBo : ∀ k, IsOpen (B k)) (hBc : ∀ k, IsPreconnected (B k))
    (hBi : ∀ k, ∀ x ∈ B k, (𝓡∂ 2).IsInteriorPoint x) (hBd : Pairwise (Disjoint on B))
    {x y : ι → Bool → S} (hx : ∀ k, Injective (x k)) (hy : ∀ k, Injective (y k))
    (hxB : ∀ k b, x k b ∈ B k) (hyB : ∀ k b, y k b ∈ B k) :
    ∃ φ : S ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S, (∀ k b, φ (x k b) = y k b) ∧
      (∀ k, ∀ z ∈ B k, φ z ∈ B k) ∧
      (∀ o : Manifold.Orientation (𝓡∂ 2) S, o.Preserves o φ) ∧
      Manifold.IsSmoothlyIsotopicRefl φ := by
  classical
  cases nonempty_fintype ι
  have key : ∀ K : Finset ι, ∃ φ : S ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S,
      (∀ k ∈ K, ∀ b, φ (x k b) = y k b) ∧
      (∀ z, (∀ k ∈ K, z ∉ B k) → φ z = z) ∧ (∀ k, ∀ z ∈ B k, φ z ∈ B k) ∧
      (∀ o : Manifold.Orientation (𝓡∂ 2) S, o.Preserves o φ) ∧
      Manifold.IsSmoothlyIsotopicRefl φ := fun K => by
    induction K using Finset.induction_on with
    | empty =>
      exact ⟨Diffeomorph.refl (𝓡∂ 2) S ∞, fun k hk => absurd hk (Finset.notMem_empty k),
        fun z _ => rfl, fun k z hz => hz, fun o => Manifold.Orientation.Preserves.id o,
        Manifold.IsSmoothlyIsotopicRefl.refl⟩
    | insert j K hj ih =>
      obtain ⟨φ, hφ, hφf, hφB, hφo, hφi⟩ := ih
      obtain ⟨ψ, hψ, hψf, hψo, hψi⟩ :=
        Manifold.exists_diffeomorph_forall_apply_eq_of_isPreconnected (I := 𝓡∂ 2) (M := S)
          (by rw [finrank_euclideanSpace_fin]; norm_num) (hBo j) (hBc j) (hBi j) (hx j) (hy j)
          (hxB j) (hyB j)
      have hne : ∀ {k : ι}, k ≠ j → ∀ {z}, z ∈ B k → z ∉ B j := fun hk _ hz =>
        disjoint_left.1 (hBd hk) hz
      refine ⟨φ.trans ψ, fun k hk b => ?_, fun z hz => ?_, fun k z hz => ?_, fun o =>
        (hψo o).comp (hφo o) (ψ.contMDiff.mdifferentiable (by simp))
          (φ.contMDiff.mdifferentiable (by simp)), hφi.trans hψi⟩
      · show ψ (φ (x k b)) = y k b
        rcases Finset.mem_insert.1 hk with rfl | hk'
        · rw [hφf _ fun i hi => disjoint_left.1 (hBd fun h : k = i => hj (h.symm ▸ hi)) (hxB k b)]
          exact hψ b
        · rw [hφ k hk' b, hψf _ (hne (fun h : k = j => hj (h ▸ hk')) (hyB k b))]
      · show ψ (φ z) = z
        rw [hφf z fun i hi => hz i (Finset.mem_insert_of_mem hi),
          hψf z (hz j (Finset.mem_insert_self j K))]
      · show ψ (φ z) ∈ B k
        by_cases hk : k = j
        · subst hk
          by_contra hn
          have := ψ.injective (hψf _ hn)
          exact hn (this.symm ▸ hφB k z hz)
        · rw [hψf _ (hne hk (hφB k z hz))]
          exact hφB k z hz
  obtain ⟨φ, hφ, -, hφB, hφo, hφi⟩ := key Finset.univ
  exact ⟨φ, fun k b => hφ k (Finset.mem_univ k) b, hφB, hφo, hφi⟩

/-- **Short-piece position on a surface with boundary.**  Let `lam` be a smooth ideal
triangulation of a Hausdorff surface, `γ` an immersed smooth closed curve of period `1` in the
interior, whose component there meets an interior edge, and `h` a continuous height of period
`1` with `c < |h s - h s'|` whenever `γ s = γ s'` and `s`, `s'` do not differ by an integer.
Then a diffeomorphism `φ`, smoothly isotopic to the identity and preserving every orientation,
carries `γ` to a curve of the interior which crosses the edges transversally and has a cut structure
such that `γ` is injective on the union of any two consecutive pieces and such that, of two
pieces on which `γ` takes a common value at parameters that do not differ by an integer, one
lies above the other by more than `c` at all their parameters. -/
theorem exists_diffeomorph_isCutStructure_short_of_interior [T2Space S]
    (hlam : lam.IsSmooth (𝓡∂ 2) o) {γ : ℝ → S} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ)
    (hper : Periodic γ 1) (hreg : ∀ s, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ s ≠ 0)
    (hint : ∀ s, γ s ∈ (𝓡∂ 2).interior S)
    (hw : ∃ e, ¬ lam.IsBoundaryEdge e ∧
      (lam.edgeSet e ∩ connectedComponentIn ((𝓡∂ 2).interior S) (γ 0)).Nonempty)
    {h : ℝ → ℝ} (hh : Continuous h) (hhper : Periodic h 1) {c : ℝ}
    (hsep : ∀ s s', γ s = γ s' → (∃ n : ℤ, s' = s + n) ∨ c < |h s - h s'|) :
    ∃ (φ : S ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S) (m : ℕ) (t : ℤ → ℝ) (f : ℤ → F) (a b : ℤ → Fin 3)
      (y : ℤ → ℝ → Fin 3 → ℝ),
      (∀ o' : Manifold.Orientation (𝓡∂ 2) S, o'.Preserves o' φ) ∧
      Manifold.IsSmoothlyIsotopicRefl φ ∧
      (∀ s, φ (γ s) ∈ (𝓡∂ 2).interior S) ∧
      lam.IsEdgeTransverse (φ ∘ γ) ∧ lam.IsCutStructure (φ ∘ γ) m t f a b y ∧
      (∀ j, InjOn γ (Icc (t j) (t (j + 2)))) ∧
      ∀ j j' : ℤ, ∀ s ∈ Icc (t j) (t (j + 1)), ∀ s' ∈ Icc (t j') (t (j' + 1)),
        γ s = γ s' → (∃ n : ℤ, s' = s + n) ∨
          (∀ v ∈ Icc (t j) (t (j + 1)), ∀ v' ∈ Icc (t j') (t (j' + 1)), h v + c < h v') ∨
          ∀ v ∈ Icc (t j) (t (j + 1)), ∀ v' ∈ Icc (t j') (t (j' + 1)), h v' + c < h v := by
  classical
  have := lam.finite_edges
  obtain ⟨e₀, he₀, w, hwe, hwC⟩ := hw
  set W : Set S := ⋃ e : {e : E // ¬ lam.IsBoundaryEdge e}, lam.edgeSet e.1 with hWdef
  have hW : Skein.IsWallCurve (𝓡∂ 2) W := hlam.isWallCurve_iUnion_interiorEdges
  have hwW : w ∈ W := mem_iUnion.2 ⟨⟨e₀, he₀⟩, hwe⟩
  have hinto : IsOpen ((𝓡∂ 2).interior S) := (𝓡∂ 2).isOpen_interior (n := ∞) (by simp)
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 2) S
  set C := connectedComponentIn ((𝓡∂ 2).interior S) (γ 0) with hCdef
  have hCo : IsOpen C := hinto.connectedComponentIn
  have hCsub : C ⊆ (𝓡∂ 2).interior S := connectedComponentIn_subset _ _
  have hCi : ∀ x ∈ C, (𝓡∂ 2).IsInteriorPoint x := fun x hx => hCsub hx
  have hγC : ∀ s, γ s ∈ C := fun s =>
    (isPreconnected_range hγ.continuous).subset_connectedComponentIn (mem_range_self 0)
      (range_subset_iff.2 hint) (mem_range_self s)
  obtain ⟨e, hwe', -, heC, het, -, -, hei, heW⟩ :=
    hW.exists_openPartialHomeomorph finrank_euclideanSpace_fin hwW (hCo.mem_nhds hwC)
  -- points and boxes along the edge in the chart
  set P : ℝ → ℝ → S := fun a b => e.symm !₂[a, b] with hPdef
  have hPs : ∀ a b, P a b ∈ e.source := fun a b => e.map_target (het ▸ mem_univ _)
  have hPe : ∀ a b, e (P a b) = !₂[a, b] := fun a b => e.right_inv (het ▸ mem_univ _)
  have hloc : ∀ s, ∃ U ∈ 𝓝 s, InjOn γ U := fun s =>
    Manifold.exists_nhds_injOn_of_mfderiv_ne_zero ((hγ s).of_le (by simp)) (hreg s)
  obtain ⟨N, u, -, hN4, hu, huN, hudiff, hshort⟩ :=
    hper.exists_subdivision_forall_short hγ.continuous hloc hh hhper hsep
  have hN0 : (0 : ℤ) < N := by omega
  have hxinj : Injective fun k : Fin N => γ (u k) := fun k l hkl => by
    obtain ⟨n, hn⟩ := hudiff k l hkl
    have hk := k.isLt
    have hl := l.isLt
    have hn0 : n = 0 := by
      by_contra hne0
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · have : n * (N : ℤ) ≤ -1 * N := mul_le_mul_of_nonneg_right (by omega) hN0.le
        omega
      · have : 1 * (N : ℤ) ≤ n * N := mul_le_mul_of_nonneg_right (by omega) hN0.le
        omega
    rw [hn0] at hn
    exact Fin.ext (by omega)
  have hPinj : ∀ {a a' b b'}, P a b = P a' b' → a = a' ∧ b = b' := fun {a a' b b'} hP => by
    have h1 := congrArg e hP
    rw [hPe, hPe] at h1
    exact ⟨by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h1,
      by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1⟩
  obtain ⟨φ₁, hφ₁, hφ₁C, hφ₁o, hφ₁i⟩ :=
    Manifold.exists_diffeomorph_forall_apply_eq_of_isPreconnected (I := 𝓡∂ 2) (M := S)
      (by rw [finrank_euclideanSpace_fin]; norm_num) hCo isPreconnected_connectedComponentIn hCi
      (y := fun k : Fin N => P 0 (k : ℕ)) hxinj
      (fun k l hkl => Fin.ext (by exact_mod_cast (hPinj hkl).2)) (fun k => hγC _)
      fun k => heC (hPs _ _)
  set B : Fin N → Set S := fun k =>
    e.symm '' Metric.ball (!₂[(0 : ℝ), ((k : ℕ) : ℝ)]) (1 / 3) with hBdef
  have hBo : ∀ k, IsOpen (B k) := fun k =>
    e.symm.isOpen_image_of_subset_source Metric.isOpen_ball (by
      rw [OpenPartialHomeomorph.symm_source, het]
      exact subset_univ _)
  have hBs : ∀ k, B k ⊆ e.source := fun k => by
    rintro _ ⟨v, -, rfl⟩
    exact e.map_target (het ▸ mem_univ _)
  have hBe : ∀ k, ∀ z ∈ B k, e z ∈ Metric.ball (!₂[(0 : ℝ), ((k : ℕ) : ℝ)]) (1 / 3) := fun k => by
    rintro _ ⟨v, hv, rfl⟩
    rwa [e.right_inv (het ▸ mem_univ _)]
  have hBc : ∀ k, IsPreconnected (B k) := fun k =>
    (convex_ball _ _).isPreconnected.image _ (e.continuousOn_symm.mono (by simp [het]))
  have hBd : Pairwise (Disjoint on B) := fun k l hkl => disjoint_left.2 fun z hk hl => by
    have h1 : ((k : ℕ) : ℝ) ≠ (l : ℕ) := fun h => hkl (Fin.ext (by exact_mod_cast h))
    have h2 := (PiLp.dist_apply_le (e z) (!₂[(0 : ℝ), ((k : ℕ) : ℝ)]) 1).trans_lt (hBe k z hk)
    have h3 := (PiLp.dist_apply_le (e z) (!₂[(0 : ℝ), ((l : ℕ) : ℝ)]) 1).trans_lt (hBe l z hl)
    simp only [Real.dist_eq, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h2 h3
    rcases lt_or_gt_of_ne h1 with h | h
    · have : ((k : ℕ) : ℝ) + 1 ≤ (l : ℕ) := by exact_mod_cast Nat.cast_lt.1 h
      linarith [abs_lt.1 h2, abs_lt.1 h3]
    · have : ((l : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast Nat.cast_lt.1 h
      linarith [abs_lt.1 h2, abs_lt.1 h3]
  have hPB : ∀ (k : Fin N) (a : ℝ), |a| < 1 / 3 → P a (k : ℕ) ∈ B k := fun k a ha =>
    mem_image_of_mem _ (by
      simpa [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_sq_eq_abs] using ha)
  -- a short interval after each point stays in the box
  set γ₁ : ℝ → S := fun s => φ₁ (γ s) with hγ₁
  have hγ₁c : Continuous γ₁ := φ₁.continuous.comp hγ.continuous
  have hδ : ∀ k : Fin N, ∃ r > (0 : ℝ), r ≤ u ((k : ℤ) + 1) - u k ∧
      (∀ v ∈ Icc (u k) (u k + r), γ₁ v ∈ B k) ∧ γ₁ (u k + r) ≠ γ₁ (u k) := fun k => by
    obtain ⟨U, hU, hUinj⟩ := hloc (u k)
    have hBk : γ₁ ⁻¹' B k ∈ 𝓝 (u k) := hγ₁c.continuousAt.preimage_mem_nhds ((hBo k).mem_nhds (by
      show φ₁ (γ (u k)) ∈ B k
      rw [hφ₁ k]
      exact hPB k 0 (by norm_num)))
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU hBk)
    have hgap : 0 < u ((k : ℤ) + 1) - u k := sub_pos.2 (hu (lt_add_one _))
    refine ⟨min (r / 2) (u ((k : ℤ) + 1) - u k), lt_min (half_pos hr) hgap, min_le_right _ _,
      fun v hv => (hrs ?_).2, fun heq => ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hv.1])]
      linarith [hv.2, min_le_left (r / 2) (u ((k : ℤ) + 1) - u k)]
    · have hm : 0 < min (r / 2) (u ((k : ℤ) + 1) - u k) := lt_min (half_pos hr) hgap
      have h1 := hUinj (hrs (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
        linarith [min_le_left (r / 2) (u ((k : ℤ) + 1) - u k)])).1 (mem_of_mem_nhds hU)
        (φ₁.injective heq)
      linarith
  choose r hr hru hrB hrne using hδ
  -- the ends of the intervals go to the two sides
  obtain ⟨φ₂, hφ₂, hφ₂B, hφ₂o, hφ₂i⟩ := exists_diffeomorph_pairs hBo hBc
    (fun k z hz => hei z (hBs k hz)) hBd
    (x := fun k b => γ₁ (bif b then u k + r k else u k))
    (y := fun k b => P (bif b then 1 / 6 else -(1 / 6)) (k : ℕ))
    (fun k b b' hbb => by
      cases b <;> cases b'
      · rfl
      · exact absurd hbb.symm (hrne k)
      · exact absurd hbb (hrne k)
      · rfl)
    (fun k b b' hbb => by
      cases b <;> cases b'
      · rfl
      · exact absurd (hPinj hbb).1 (by norm_num)
      · exact absurd (hPinj hbb).1 (by norm_num)
      · rfl)
    (fun k b => hrB k _ (by cases b <;> simp [(hr k).le]))
    fun k b => hPB k _ (by cases b <;> norm_num)
  -- one family of closed curves with their open sets
  set γ₂ : ℝ → S := fun s => φ₂ (γ₁ s) with hγ₂
  have hγ₂sm : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ₂ :=
    φ₂.contMDiff.comp (φ₁.contMDiff.comp hγ)
  set σ : ℝ → ℝ := fun s => (1 - Real.cos (2 * Real.pi * s)) / 2 with hσ
  have hσI : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨show 0 ≤ (1 - Real.cos (2 * Real.pi * s)) / 2 by
        linarith [Real.cos_le_one (2 * Real.pi * s)],
      show (1 - Real.cos (2 * Real.pi * s)) / 2 ≤ 1 by
        linarith [Real.neg_one_le_cos (2 * Real.pi * s)]⟩
  set ι := Option (Fin N × Option Bool)
  set G : ι → ℝ → S := fun i => match i with
    | none => γ₂
    | some (k, none) => fun s => γ₂ (u k + r k * σ s)
    | some (k, some b) => fun _ => P (bif b then 1 / 6 else -(1 / 6)) (k : ℕ) with hG
  set V : ι → Set S := fun i => match i with
    | none => univ
    | some (k, none) => B k
    | some (k, some true) => B k ∩ (e.source ∩ e ⁻¹' {v | 0 < v 0})
    | some (k, some false) => B k ∩ (e.source ∩ e ⁻¹' {v | v 0 < 0}) with hV
  set en := Fintype.equivFin ι
  have hGsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (G i) := by
    rintro (_ | ⟨k, _ | b⟩)
    · exact hγ₂sm
    · refine hγ₂sm.comp (contMDiff_iff_contDiff.2 ?_)
      simp only [hσ]
      fun_prop
    · exact contMDiff_const
  have hGper : ∀ i, Periodic (G i) 1 := by
    rintro (_ | ⟨k, _ | b⟩) s
    · show φ₂ (φ₁ (γ (s + 1))) = φ₂ (φ₁ (γ s))
      rw [hper s]
    · show γ₂ (u k + r k * σ (s + 1)) = γ₂ (u k + r k * σ s)
      simp only [hσ, mul_add, mul_one, Real.cos_add_two_pi]
    · rfl
  have hopen : ∀ p : EuclideanSpace ℝ (Fin 2) → Prop, IsOpen {v | p v} →
      IsOpen (e.source ∩ e ⁻¹' {v | p v}) := fun p hp => e.isOpen_inter_preimage hp
  have hVo : ∀ i, IsOpen (V i) := by
    rintro (_ | ⟨k, _ | (_ | _)⟩)
    · exact isOpen_univ
    · exact hBo k
    · exact (hBo k).inter (hopen _ (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const))
    · exact (hBo k).inter (hopen _ (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)))
  have hγ₂B : ∀ (k : Fin N), ∀ v ∈ Icc (u k) (u k + r k), γ₂ v ∈ B k := fun k v hv =>
    hφ₂B k _ (hrB k v hv)
  have hGV : ∀ i s, G i s ∈ V i := by
    rintro (_ | ⟨k, _ | (_ | _)⟩) s
    · exact mem_univ _
    · exact hγ₂B k _ ⟨le_add_of_nonneg_right (mul_nonneg (hr k).le (hσI s).1),
        add_le_add_right (mul_le_of_le_one_right (hr k).le (hσI s).2) _⟩
    · refine ⟨hPB k _ (by norm_num), hPs _ _, ?_⟩
      show e (P _ _) 0 < 0
      rw [hPe]
      norm_num
    · refine ⟨hPB k _ (by norm_num), hPs _ _, ?_⟩
      show 0 < e (P _ _) 0
      rw [hPe]
      norm_num
  obtain ⟨φ₃, -, -, -, -, hφ₃o, hφ₃i, hφ₃V, hφ₃tr⟩ :=
    hW.exists_diffeomorph_isTransverseAtB (g := fun i => G (en.symm i))
      (fun i => hGsm _) (fun i => hGper _) (V := fun i => V (en.symm i)) (fun i => hVo _)
      fun i s => hGV _ s
  have hV3 : ∀ i s, φ₃ (G i s) ∈ V i := fun i s => by simpa using hφ₃V (en i) s
  have htr3 : ∀ s, φ₃ (γ₂ s) ∈ W →
      Skein.IsTransverseAtB (𝓡∂ 2) W (fun s => φ₃ (γ₂ s)) s := by
    intro s hs
    have := hφ₃tr (en none) s
    simp only [Equiv.symm_apply_apply] at this
    exact this hs
  -- the new curve
  set φ := (φ₁.trans φ₂).trans φ₃ with hφdef
  have hφint : ∀ z ∈ (𝓡∂ 2).interior S, φ z ∈ (𝓡∂ 2).interior S := fun z hz => by
    show (𝓡∂ 2).IsInteriorPoint (φ.toHomeomorph z)
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
      Skein.SurfaceDiagram.isBoundaryPoint_homeomorph_iff,
      ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    exact hz
  set γ' : ℝ → S := φ ∘ γ with hγ'
  have hγ'sm : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ' := φ.contMDiff.comp hγ
  have hγ'per : Periodic γ' 1 := fun s => congrArg φ (hper s)
  have hγ'i : ∀ s, γ' s ∈ (𝓡∂ 2).interior S := fun s => hφint _ (hint s)
  have htr : lam.IsEdgeTransverse γ' := isEdgeTransverse_of_interior hγ'i htr3
  -- a crossing in each short interval
  have hbox : ∀ k : Fin N, ∃ s ∈ Icc (u k) (u ((k : ℤ) + 1)), ∃ e', γ' s ∈ lam.edgeSet e' :=
    fun k => by
    have hends : ∀ b : Bool, γ₂ (bif b then u k + r k else u k) =
        P (bif b then 1 / 6 else -(1 / 6)) (k : ℕ) := fun b => hφ₂ k b
    have h0 : e (γ' (u k)) 0 < 0 := by
      have h := hV3 (some (k, some false)) 0
      rw [show G (some (k, some false)) 0 = γ₂ (u k) from (hends false).symm] at h
      exact h.2.2
    have h1 : 0 < e (γ' (u k + r k)) 0 := by
      have h := hV3 (some (k, some true)) 0
      rw [show G (some (k, some true)) 0 = γ₂ (u k + r k) from (hends true).symm] at h
      exact h.2.2
    have hle : u k ≤ u k + r k := le_add_of_nonneg_right (hr k).le
    have hin : ∀ v ∈ Icc (u k) (u k + r k), γ' v ∈ e.source := fun v hv => hBs k (by
      obtain ⟨s, -, hs⟩ : ∃ s ∈ Icc (0 : ℝ) (1 / 2), σ s = (v - u k) / r k := by
        refine intermediate_value_Icc (by norm_num) (Continuous.continuousOn ?_) ?_
        · simp only [hσ]
          fun_prop
        · simp only [hσ, mul_zero, Real.cos_zero,
            show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
          norm_num
          exact ⟨div_nonneg (by linarith [hv.1]) (hr k).le,
            (div_le_one (hr k)).2 (by linarith [hv.2])⟩
      have h := hV3 (some (k, none)) s
      rw [show G (some (k, none)) s = γ₂ v by
        show γ₂ (u k + r k * σ s) = γ₂ v
        rw [hs, mul_div_cancel₀ _ (hr k).ne', add_sub_cancel]] at h
      exact h)
    obtain ⟨v, hv, hv0⟩ := intermediate_value_Icc hle
      (f := fun v => e (γ' v) 0) ((PiLp.continuous_apply 2 _ 0).comp_continuousOn
        (e.continuousOn.comp hγ'sm.continuous.continuousOn hin)) ⟨h0.le, h1.le⟩
    obtain ⟨e', he'⟩ := mem_iUnion.1 ((heW _ (hin v hv)).2 hv0)
    exact ⟨v, ⟨hv.1, hv.2.trans (by linarith [hru k])⟩, e', he'⟩
  have hm : ∃ s e', γ' s ∈ lam.edgeSet e' := by
    obtain ⟨s, -, e', he'⟩ := hbox ⟨0, by omega⟩
    exact ⟨s, e', he'⟩
  obtain ⟨m, t, f, a, b, y, hcut⟩ := htr.exists_isCutStructure hlam hγ'sm hγ'per hm
  have hcross : ∀ k, ∃ j, t j ∈ Icc (u k) (u (k + 1)) := fun k => by
    obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = k % N :=
      ⟨(k % N).toNat, Int.toNat_of_nonneg (Int.emod_nonneg k hN0.ne')⟩
    have hiN : i < N := by
      have := Int.emod_lt_of_pos k hN0
      omega
    obtain ⟨s, hs, e', he'⟩ := hbox ⟨i, hiN⟩
    have hk : k = (i : ℤ) + k / N * N := by rw [hi, Int.emod_add_ediv_mul]
    have hk1 : u k = u (i : ℤ) + ((k / (N : ℤ) : ℤ) : ℝ) := by
      rw [← apply_add_intCast_mul_of_forall_add huN (i : ℤ) (k / N), ← hk]
    have hk2 : u (k + 1) = u ((i : ℤ) + 1) + ((k / (N : ℤ) : ℤ) : ℝ) := by
      rw [← apply_add_intCast_mul_of_forall_add huN ((i : ℤ) + 1) (k / N)]
      congr 1
      omega
    obtain ⟨j, hj⟩ := (hcut.mem_edgeSet_iff (s + ((k / (N : ℤ) : ℤ) : ℝ))).1
      ⟨e', by rwa [hγ'per.apply_add_intCast]⟩
    refine ⟨j, ?_⟩
    rw [hj, hk1, hk2]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨h1, h2⟩ := hshort t hcut.strictMono hcross
  exact ⟨φ, m, t, f, a, b, y,
    fun o' => (hφ₃o o').comp ((hφ₂o o').comp (hφ₁o o') (φ₂.contMDiff.mdifferentiable (by simp))
      (φ₁.contMDiff.mdifferentiable (by simp))) (φ₃.contMDiff.mdifferentiable (by simp))
      ((φ₁.trans φ₂).contMDiff.mdifferentiable (by simp)),
    (hφ₁i.trans hφ₂i).trans hφ₃i,
    hγ'i, htr, hcut, h1, h2⟩

end Surface.IdealTriangulation
