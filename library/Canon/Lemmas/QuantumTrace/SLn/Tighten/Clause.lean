/-
Every closed curve of a triangulated surface is contractible or freely homotopic to a tight one.
-/
import Canon.Lemmas.Manifold.InwardPush
import Canon.Lemmas.QuantumTrace.SLn.Tighten.GenericTight
import Canon.Lemmas.Surface.NormalCurve.Face
import Canon.Lemmas.Surface.NormalCurve.Transverse
import Canon.Lemmas.Surface.NormalCurvePieces
import Canon.Lemmas.SurfaceDiagram.Image
import Canon.Lemmas.Topology.Isotopy

/-!
# Tightening closed curves

A smooth closed curve of a surface with a smooth ideal triangulation is pushed off the boundary
and then to a curve crossing the edges transversally.  If it then meets no edge it is contractible;
otherwise it has the class of the route of its steps, which is trivial or conjugate to a route
without turning steps, and a generically immersed tight curve runs through the steps of the latter.

## Main statement

* `Surface.IdealTriangulation.IsSmooth.nullhomotopic_or_exists_isTightLoop`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace AddCircle

variable {X : Type*} [TopologicalSpace X]

/-- A free homotopy of periodic curves gives one of closed curves. -/
theorem homotopic_of_loopHomotopic {α β : C(AddCircle (1 : ℝ), X)}
    (h : Surface.LoopHomotopic (fun s : ℝ => α (s : AddCircle (1 : ℝ)))
      (fun s : ℝ => β (s : AddCircle (1 : ℝ)))) : α.Homotopic β := by
  obtain ⟨H, hH, h0, h1, hper⟩ := h
  exact homotopic_of_family ⟨fun z => H (z.1, z.2), by fun_prop⟩
    (fun u => by simpa using (hper u 0).symm) (fun t => h0 t) (fun t => h1 t)

end AddCircle

/-- A conjugate of a conjugate, compared with another conjugate of the same loop. -/
private theorem conj_conj {X : Type*} [TopologicalSpace X] {x y z w : X}
    (c : Path.Homotopic.Quotient x y) (d : Path.Homotopic.Quotient y z)
    (e : Path.Homotopic.Quotient w z) (ψ : Path.Homotopic.Quotient z z) :
    c.trans ((d.trans (ψ.trans d.symm)).trans c.symm) =
      ((c.trans d).trans e.symm).trans
        ((e.trans (ψ.trans e.symm)).trans ((c.trans d).trans e.symm).symm) := by
  have hsym : ∀ {p q r : X} (a : Path.Homotopic.Quotient p q) (b : Path.Homotopic.Quotient q r),
      (a.trans b).symm = b.symm.trans a.symm := by
    intro p q r a b
    induction a using Path.Homotopic.Quotient.ind with | mk a => ?_
    induction b using Path.Homotopic.Quotient.ind with | mk b => ?_
    simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
      Path.trans_symm]
  have hss : ∀ {p q : X} (a : Path.Homotopic.Quotient p q), a.symm.symm = a := by
    intro p q a
    induction a using Path.Homotopic.Quotient.ind with | mk a => ?_
    simp only [← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]
  rw [hsym, hsym, hss]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  simp only [← Path.Homotopic.Quotient.trans_assoc e.symm e, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {lam : IdealTriangulation S F E}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A curve of the interior which crosses the union of the interior edges transversally crosses
each edge transversally. -/
theorem isEdgeTransverse_of_interior [Finite E] {γ : ℝ → S} (hi : ∀ t, γ t ∈ (𝓡∂ 2).interior S)
    (htr : ∀ t, γ t ∈ ⋃ e : {e : E // ¬ lam.IsBoundaryEdge e}, lam.edgeSet e.1 →
      Skein.IsTransverseAtB (𝓡∂ 2)
        (⋃ e : {e : E // ¬ lam.IsBoundaryEdge e}, lam.edgeSet e.1) γ t) :
    lam.IsEdgeTransverse γ := by
  intro t e hte
  have hnb : ¬ lam.IsBoundaryEdge e := fun hb => by
    have h1 : γ t ∈ (𝓡∂ 2).boundary S := edgeSet_subset_boundary hb hte
    rw [← ModelWithCorners.compl_interior] at h1
    exact h1 (hi t)
  obtain ⟨U, hU, φ, hφ, hWU, d, hd, hder⟩ := htr t (mem_iUnion.2 ⟨⟨e, hnb⟩, hte⟩)
  set Z : Set S := ⋃ e' : {e' : E // e' ≠ e}, lam.edgeSet e'.1 with hZ
  have hZc : IsClosed Z := isClosed_iUnion_of_finite fun e' => lam.isClosed_edgeSet e'.1
  have hnZ : γ t ∉ Z := fun hz => by
    obtain ⟨e', he'⟩ := mem_iUnion.1 hz
    exact Set.disjoint_left.1 (lam.edgeSet_disjoint e'.2) he' hte
  refine ⟨U ∩ Zᶜ, Filter.inter_mem hU (hZc.isOpen_compl.mem_nhds hnZ), φ,
    hφ.mono inter_subset_left, Set.ext fun y => ⟨?_, ?_⟩, d, hd, hder⟩
  · rintro ⟨hye, hyU, hyZ⟩
    have h1 : y ∈ {z ∈ U | φ z = 0} := hWU ▸ ⟨mem_iUnion.2 ⟨⟨e, hnb⟩, hye⟩, hyU⟩
    exact ⟨⟨hyU, hyZ⟩, h1.2⟩
  · rintro ⟨⟨hyU, hyZ⟩, hy0⟩
    have h1 : y ∈ (⋃ e : {e : E // ¬ lam.IsBoundaryEdge e}, lam.edgeSet e.1) ∩ U :=
      hWU ▸ (⟨hyU, hy0⟩ : y ∈ {z ∈ U | φ z = 0})
    obtain ⟨e', he'⟩ := mem_iUnion.1 h1.1
    by_cases hee : e'.1 = e
    · exact ⟨hee ▸ he', hyU, hyZ⟩
    · exact absurd (mem_iUnion.2 ⟨⟨e'.1, hee⟩, he'⟩) hyZ

/-- A smooth closed curve is freely homotopic to one which crosses the edges transversally: it is
first pushed off the boundary. -/
theorem IsSmooth.exists_homotopic_isEdgeTransverse [T2Space S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (h : lam.IsSmooth (𝓡∂ 2) o)
    {α : C(AddCircle (1 : ℝ), S)}
    (hs : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun s : ℝ => α (s : AddCircle (1 : ℝ))) :
    ∃ β : C(AddCircle (1 : ℝ), S), α.Homotopic β ∧
      ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun s : ℝ => β (s : AddCircle (1 : ℝ))) ∧
      lam.IsEdgeTransverse fun s : ℝ => β (s : AddCircle (1 : ℝ)) := by
  have := lam.finite_edges
  obtain ⟨ψ, hψ, hψ0, -, hψi⟩ :=
    Manifold.exists_inward_push (I := 𝓡∂ 2) (isCompact_range α.continuous)
  let α' : C(AddCircle (1 : ℝ), S) := ⟨fun s => ψ 1 (α s),
    hψ.continuous.comp (continuous_const.prodMk α.continuous)⟩
  have hαα' : α.Homotopic α' := ⟨⟨⟨fun z => ψ z.1 (α z.2), hψ.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (α.continuous.comp continuous_snd))⟩,
    fun s => hψ0 _, fun s => rfl⟩⟩
  have hs' : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun s : ℝ => α' (s : AddCircle (1 : ℝ)) :=
    hψ.comp (contMDiff_const.prodMk hs)
  obtain ⟨φ, -, -, -, -, -, hφi, -, htr⟩ :=
    h.isWallCurve_iUnion_interiorEdges.exists_diffeomorph_isTransverseAtB
      (g := fun _ : Fin 1 => fun s : ℝ => α' (s : AddCircle (1 : ℝ))) (fun _ => hs')
      (fun _ s => by simp)
      (V := fun _ => univ) (fun _ => isOpen_univ) fun _ _ => mem_univ _
  refine ⟨(φ.toHomeomorph : C(S, S)).comp α', hαα'.trans ?_, φ.contMDiff.comp hs',
    isEdgeTransverse_of_interior (fun t => ?_) (htr 0)⟩
  · simpa using hφi.isotopicB.homotopic.comp (ContinuousMap.Homotopic.refl α')
  · show (𝓡∂ 2).IsInteriorPoint (φ.toHomeomorph (α' t))
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
      Skein.SurfaceDiagram.isBoundaryPoint_homeomorph_iff,
      ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    exact hψi 1 one_pos _ (mem_range_self _)

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- A cut structure, read on the natural numbers, is a cut curve. -/
theorem IsCutStructure.isLiftedLoop {γ : ℝ → S} (hγ : Continuous γ)
    (hp : Function.Periodic γ 1) {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3}
    {y : ℤ → ℝ → Fin 3 → ℝ} (h : lam.IsCutStructure γ m t f a b y) :
    lam.IsLiftedLoop γ m (fun j => t j) (fun j => f j) (fun j => a j) (fun j => b j)
      (fun j => y j) := by
  refine ⟨hγ, hp, h.pos, fun j => ?_, ?_, ?_, ?_, fun j => ?_, fun j => ?_, fun j => h.start j,
    fun j => ?_, fun j => ?_, ?_⟩
  · simpa using h.strictMono (lt_add_one (j : ℤ))
  · simpa using h.t_add 0
  · simpa using h.f_add 0
  · simpa using h.a_add 0
  · simpa using (h.contDiffOn j).continuousOn
  · simpa using h.lift j
  · simpa using h.stop j
  · exact ⟨by simpa using h.side_ne j, by simpa using h.side_eq j⟩
  · have h1 := h.t_add 0
    have h2 := h.y_add 0 (t 0)
    simp only [zero_add] at h1 h2
    simp only [Nat.cast_zero, h1, h2]

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The steps of a closed route without turning steps form a step cycle. -/
theorem IsRoute.isStepCycle {x y : S} {l : List (F × Fin 3 × Fin 3)}
    {φ : Path.Homotopic.Quotient x y} (h : lam.IsRoute x y l φ) (hc : lam.ClosesUp l)
    (hne : ∀ s ∈ l, s.2.1 ≠ s.2.2) :
    IsStepCycle lam.side (fun i : Fin l.length => l[i].1) (fun i => l[i].2.1)
      (fun i => l[i].2.2) := by
  have hmate : ∀ i : Fin l.length, lam.IsMate (exit l[i]) (entry l[next i]) := by
    intro i
    have hval : (next i : ℕ) = (i + 1) % l.length := by
      obtain ⟨n, hn⟩ : ∃ n, n + 1 = l.length := ⟨l.length - 1, by have := i.2; omega⟩
      revert i
      rw [← hn]
      intro i
      simp [next, finRotate_apply, Fin.val_add, Nat.add_mod]
    by_cases hi : (i : ℕ) + 1 < l.length
    · have h1 : (next i : ℕ) = i + 1 := by rw [hval, Nat.mod_eq_of_lt hi]
      have h2 : l = l.take i ++ l[(i : ℕ)] :: l[(i : ℕ) + 1] :: l.drop ((i : ℕ) + 2) := by
        rw [← List.drop_eq_getElem_cons hi, ← List.drop_eq_getElem_cons i.2, List.take_append_drop]
      have h3 := h.mate_of_adjacent _ _ _ _ h2
      simpa [Fin.getElem_fin, h1] using h3
    · have h1 : (i : ℕ) + 1 = l.length := le_antisymm i.2 (not_lt.1 hi)
      have h2 : (next i : ℕ) = 0 := by rw [hval, h1, Nat.mod_self]
      refine hc _ ?_ _ ?_
      · rw [Option.mem_def, List.getLast?_eq_getElem?, List.getElem?_eq_some_iff]
        exact ⟨by omega, by simp only [Fin.getElem_fin]; congr 1; omega⟩
      · rw [Option.mem_def, List.head?_eq_getElem?, List.getElem?_eq_some_iff]
        exact ⟨by omega, by simp only [Fin.getElem_fin, h2]⟩
  exact ⟨lam.side_le_two, fun i => hne _ (l.getElem_mem _), fun i => (hmate i).1,
    fun i => (hmate i).2⟩

/-- **Tightening.**  A generically immersed closed curve is contractible or freely homotopic to a
generically immersed tight curve. -/
theorem IsSmooth.nullhomotopic_or_exists_isTightLoop [T2Space S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (h : lam.IsSmooth (𝓡∂ 2) o)
    {α : C(AddCircle (1 : ℝ), S)} (hα : IsGenericLoop (𝓡∂ 2) α) :
    α.Nullhomotopic ∨ ∃ β : C(AddCircle (1 : ℝ), S), α.Homotopic β ∧
      IsGenericLoop (𝓡∂ 2) β ∧ ∃ l, lam.IsTightLoop β l := by
  obtain ⟨α', hαα, hsm, htr⟩ := h.exists_homotopic_isEdgeTransverse hα.1
  set γ : ℝ → S := fun s => α' (s : AddCircle (1 : ℝ)) with hγ
  have hper : Function.Periodic γ 1 := fun s => by simp [hγ]
  by_cases hm : ∃ s e, γ s ∈ lam.edgeSet e
  swap
  · push Not at hm
    obtain ⟨z, hz⟩ := exists_nullHomotopy_of_forall_notMem_edgeSet hsm.continuous hper hm
    exact Or.inl ⟨z, hαα.trans (AddCircle.homotopic_of_loopHomotopic hz)⟩
  obtain ⟨m, t, f, a, b, y, hcut⟩ := htr.exists_isCutStructure h hsm hper hm
  have hlift := hcut.isLiftedLoop hsm.continuous hper
  obtain ⟨c, φ, p, hφ, hp, hpc⟩ := hlift.exists_route
  rcases IsRoute.exists_reduced hlift.steps_ne_nil hlift.closesUp hφ with
    rfl | ⟨z, d, l, ψ, hl, hcl, hturn, hψ, rfl⟩
  · refine Or.inl ⟨_, hαα.trans (AddCircle.homotopic_of_conj (β := ContinuousMap.const _ _)
      (q := Path.refl _) (b := 0) hp (fun _ => rfl) c ?_)⟩
    rw [hpc, Path.Homotopic.Quotient.mk_refl]
  right
  have hne : NeZero l.length := ⟨fun h0 => hl (List.length_eq_zero_iff.1 h0)⟩
  obtain ⟨β, γ', t', y', hβ, hγβ, hlift', htight⟩ :=
    h.exists_genericTightLoop (hψ.isStepCycle hcl hturn)
  refine ⟨β, hαα.trans ?_, hβ, _, htight⟩
  obtain ⟨c', φ', p', hφ', hp', hpc'⟩ := hlift'.exists_route
  have hsteps : steps l.length (fun i => l[cycleIdx l.length i].1)
      (fun i => l[cycleIdx l.length i].2.1) (fun i => l[cycleIdx l.length i].2.2) = l := by
    refine List.ext_getElem (by simp [steps]) fun n h1 h2 => ?_
    simp [steps, cycleIdx_natCast h2]
  rw [hsteps] at hφ'
  have key : ∀ (w : S) (χ : Path.Homotopic.Quotient w w)
      (e : Path.Homotopic.Quotient (γ' (t' 0)) w), w = z → lam.IsRoute w w l χ →
      Path.Homotopic.Quotient.mk p' = e.trans (χ.trans e.symm) → α'.Homotopic β := by
    rintro w χ e rfl hχ he
    obtain rfl := IsRoute.class_eq lam hψ hχ
    refine AddCircle.homotopic_of_conj (fun s => hp s)
      (fun s => (hp' s).trans (hγβ _)) ((c.trans d).trans e.symm) ?_
    rw [hpc, he]
    exact conj_conj c d e _
  refine key _ φ' c' ?_ hφ' hpc'
  cases l with
  | nil => exact absurd rfl hl
  | cons s l => exact (hφ'.start_eq rfl).trans (hψ.start_eq rfl).symm

end Surface.IdealTriangulation
