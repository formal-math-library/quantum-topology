/-
The faces of a graph of arcs on a closed surface.
-/
import Canon.Lemmas.Surface.FaceEuler
import Canon.Lemmas.Surface.FanSectors

/-!
# The faces of a graph on a closed surface

When every component of a closed surface meets a graph of arcs, the complement has finitely many
components, the faces, each with a sector of a fan. Their Euler characteristics are at most one and
add up to that of the surface less the vertices plus the arcs, and on a face with the value one a
map to the circle has a logarithm.

## Main results

* `Surface.IsFan.exists_subset`: fans can be shrunk.
* `Surface.IsArcGraph.exists_faces`: the faces.
-/

open Set Function Topology Filter AlgebraicTopology
open scoped unitInterval

noncomputable section

namespace Surface

variable {S : Type} [TopologicalSpace S] {G : Set S} {e : ℂ → S} {k : ℕ}

/-- Positive multiples of the points of a star are in the star. -/
theorem smul_mem_star_iff {k : ℕ} {z : ℂ} {r : ℝ} (hr : 0 < r) :
    (r : ℂ) * z ∈ star k ↔ z ∈ star k := by
  have h : 0 < r ^ k := pow_pos hr k
  simp only [star, mul_pow, ← Complex.ofReal_pow, mem_ofPred_eq, Complex.im_ofReal_mul,
    Complex.re_ofReal_mul, mul_eq_zero, h.ne', false_or, mul_nonneg_iff_of_pos_left h]

/-- A fan shrinks into any neighbourhood of its centre. -/
theorem IsFan.exists_subset (h : IsFan G e k) {U : Set S} (hU : U ∈ 𝓝 (e 0)) :
    ∃ e', IsFan G e' k ∧ e' 0 = e 0 ∧ range e' ⊆ U ∧ range e' ⊆ range e ∧
      ∀ z, ∃ r : ℝ, 0 < r ∧ e' z = e ((r : ℂ) * z) := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1
    (h.isOpenEmbedding.continuous.continuousAt.preimage_mem_nhds hU)
  have hρ0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  let b : ℂ → ℂ := fun z => (ρ : ℂ) * OpenPartialHomeomorph.univUnitBall (E := ℂ) z
  have hb : IsOpenEmbedding b := (Homeomorph.mulLeft₀ (ρ : ℂ) hρ0).isOpenEmbedding.comp
    (OpenPartialHomeomorph.isOpenEmbedding _ rfl)
  have hbz : ∀ z, b z = (((ρ * (√(1 + ‖z‖ ^ 2))⁻¹ : ℝ)) : ℂ) * z := fun z => by
    simp [b, OpenPartialHomeomorph.univUnitBall_apply, Complex.real_smul, mul_assoc]
  have hpos : ∀ z : ℂ, 0 < ρ * (√(1 + ‖z‖ ^ 2))⁻¹ := fun z => by positivity
  refine ⟨e ∘ b, ⟨h.isOpenEmbedding.comp hb, h.two_le, fun z => ?_⟩, ?_, ?_,
    range_comp_subset_range b e, fun z => ⟨_, hpos z, congrArg e (hbz z)⟩⟩
  · rw [comp_apply, h.mem_iff, hbz, smul_mem_star_iff (hpos z)]
  · simp [hbz]
  · rintro _ ⟨z, rfl⟩
    refine hball (show b z ∈ Metric.ball (0 : ℂ) ρ from ?_)
    have hu : OpenPartialHomeomorph.univUnitBall (E := ℂ) z ∈ Metric.ball (0 : ℂ) 1 :=
      (OpenPartialHomeomorph.univUnitBall (E := ℂ)).map_source (x := z) (mem_univ z)
    rw [mem_ball_zero_iff] at hu ⊢
    simp only [b, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    exact mul_lt_of_lt_one_right hρ hu

variable {ι : Type*} {P : Finset S} {c : ι → C(I, S)}

/-- A graph of finitely many arcs is closed. -/
theorem isClosed_graph [T2Space S] [Finite ι] : IsClosed (graph P c) :=
  P.finite_toSet.isClosed.union (isClosed_iUnion_of_finite fun l =>
    (isCompact_range (c l).continuous).isClosed)

/-- The image of a sector lies in one component of the complement of the graph. -/
theorem IsFan.sector_subset_face (h : IsFan G e k) {u z : ℂ} (hu : u ^ k = 1)
    (hz : z ∈ sector k u) : e '' sector k u ⊆ connectedComponentIn Gᶜ (e z) :=
  ((convex_sector k u).isPreconnected.image e
    h.isOpenEmbedding.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem e hz) (image_subset_iff.2 fun w hw hG =>
        notMem_star_of_mem_sector h.two_le hu hw ((h.mem_iff w).1 hG))

/-- A face of a graph of arcs which meets every component is open, connected and not compact. -/
theorem face_isOpen_not_isCompact [T2Space S] [LocallyConnectedSpace S] [Finite ι]
    (hmeet : ∀ x, (connectedComponent x ∩ graph P c).Nonempty) {x : S} (hx : x ∈ (graph P c)ᶜ) :
    IsOpen (connectedComponentIn (graph P c)ᶜ x) ∧
      IsConnected (connectedComponentIn (graph P c)ᶜ x) ∧
      (closure (connectedComponentIn (graph P c)ᶜ x) ∩ graph P c).Nonempty ∧
      ¬IsCompact (connectedComponentIn (graph P c)ᶜ x) := by
  have hU : IsOpen (graph P c)ᶜ := isClosed_graph.isOpen_compl
  have hclose : (closure (connectedComponentIn (graph P c)ᶜ x) ∩ graph P c).Nonempty := by
    by_contra hne
    have hcl : IsClosed (connectedComponentIn (graph P c)ᶜ x) := by
      refine closure_subset_iff_isClosed.1 fun y hy => ?_
      exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hx))
        (fun w hw hw' => hne ⟨w, hw, hw'⟩) hy
    obtain ⟨y, hy, hyG⟩ := hmeet x
    exact connectedComponentIn_subset _ x
      (IsClopen.connectedComponent_subset ⟨hcl, hU.connectedComponentIn⟩
        (mem_connectedComponentIn hx) hy) hyG
  refine ⟨hU.connectedComponentIn, isConnected_connectedComponentIn_iff.2 hx, hclose, fun hc => ?_⟩
  obtain ⟨w, hw, hwG⟩ := hclose
  exact connectedComponentIn_subset (graph P c)ᶜ x (hc.isClosed.closure_eq ▸ hw) hwG

/-- A face has homology of finite type if the complement of the graph has. -/
theorem isHomologyFinite_face [LocallyConnectedSpace S] {G : Set S} (hG : IsClosed G) {M : ℕ}
    (hM : IsHomologyFinite ↥Gᶜ M) (x : S) :
    IsHomologyFinite ↥(connectedComponentIn Gᶜ x) M := by
  set A : Set ↥Gᶜ := Subtype.val ⁻¹' connectedComponentIn Gᶜ x
  have hA : IsOpen A := hG.isOpen_compl.connectedComponentIn.preimage continuous_subtype_val
  have hAc : IsOpen Aᶜ := by
    refine isOpen_iff_forall_mem_open.2 fun z hz =>
      ⟨Subtype.val ⁻¹' connectedComponentIn Gᶜ z, fun w hw hwA => hz ?_,
        hG.isOpen_compl.connectedComponentIn.preimage continuous_subtype_val,
        mem_connectedComponentIn z.2⟩
    show (z : S) ∈ connectedComponentIn Gᶜ x
    rw [connectedComponentIn_eq hwA, ← connectedComponentIn_eq hw]
    exact mem_connectedComponentIn z.2
  have : IsEmpty ↥(A ∩ Aᶜ) := ⟨fun w => w.2.2 w.2.1⟩
  have hfA := IsHomologyFinite.left_of_cover (U := A) (V := Aᶜ)
    (by rw [hA.interior_eq, hAc.interior_eq, union_compl_self]) hM
    (isHomologyFinite_of_isEmpty.mono (Nat.zero_le M))
  exact hfA.of_homeomorph
    (SingularHomology.subspaceHomeomorph A (connectedComponentIn_subset Gᶜ x) fun _ => Iff.rfl)

/-- **The faces of a graph of arcs** which meets every component of a closed surface. -/
theorem IsArcGraph.exists_faces [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [Fintype ι] (h : IsArcGraph P c) {N : ℕ}
    (hS : IsHomologyFinite S N) (hmeet : ∀ x, (connectedComponent x ∩ graph P c).Nonempty) :
    ∃ F : Finset (Set S),
      (∀ f ∈ F, ∃ x ∈ (graph P c)ᶜ, f = connectedComponentIn (graph P c)ᶜ x) ∧
      (∀ x ∈ (graph P c)ᶜ, connectedComponentIn (graph P c)ᶜ x ∈ F) ∧
      (∀ f ∈ F, eulerCharacteristic ↥f ≤ 1) ∧
      eulerCharacteristic S - P.card + Fintype.card ι = ∑ f ∈ F, eulerCharacteristic ↥f ∧
      (∀ f ∈ F, eulerCharacteristic ↥f = 1 → ∀ g : C(↥f, Circle),
        ∃ L : C(↥f, ℝ), ∀ x, Circle.exp (L x) = g x) := by
  classical
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have hG : IsClosed (graph P c) := isClosed_graph
  set U := (graph P c)ᶜ
  have hU : IsOpen U := hG.isOpen_compl
  have hclose : ∀ x ∈ U, (closure (connectedComponentIn U x) ∩ graph P c).Nonempty := fun x hx =>
    (face_isOpen_not_isCompact hmeet hx).2.2.1
  -- finitely many sectors
  choose! E K hE hE0 hK2 hEP using h.fan
  obtain ⟨T, hT, hTfin, hcov⟩ := hG.isCompact.elim_finite_subcover_image
    (b := graph P c) (c := fun x => range (E x))
    (fun x hx => (hE x hx).isOpenEmbedding.isOpen_range)
    (fun x hx => mem_iUnion₂.2 ⟨x, hx, 0, hE0 x hx⟩)
  set F₀ : Set (Set S) := {f | ∃ x ∈ U, f = connectedComponentIn U x}
  have hfin : F₀.Finite := by
    let J : Set (Set S) := ⋃ y ∈ T,
      (fun u => ⋃ z ∈ sector (K y) u, connectedComponentIn U (E y z)) '' {u : ℂ | u ^ K y = 1}
    refine Finite.subset (?_ : J.Finite) ?_
    · refine hTfin.biUnion fun y hy => Finite.image _ ?_
      refine (Polynomial.nthRoots (K y) (1 : ℂ)).toFinset.finite_toSet.subset fun u hu => ?_
      simpa [Polynomial.mem_nthRoots (lt_of_lt_of_le two_pos (hE y (hT hy)).two_le)] using hu
    rintro f ⟨x, hx, rfl⟩
    obtain ⟨w, hw, hwG⟩ := hclose x hx
    obtain ⟨y, hy, hwy⟩ := mem_iUnion₂.1 (hcov hwG)
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := mem_closure_iff.1 hw _
      (hE y (hT hy)).isOpenEmbedding.isOpen_range hwy
    have hzU : E y z ∉ graph P c := connectedComponentIn_subset U x hz
    obtain ⟨u, hu, hzu⟩ := exists_mem_sector (hE y (hT hy)).two_le
      fun hs => hzU (((hE y (hT hy)).mem_iff z).2 hs)
    refine mem_biUnion hy ⟨u, hu, ?_⟩
    rw [connectedComponentIn_eq hz]
    refine Subset.antisymm (iUnion₂_subset fun w hw => ?_) (subset_biUnion_of_mem
      (u := fun w => connectedComponentIn U (E y w)) hzu)
    exact (connectedComponentIn_eq ((hE y (hT hy)).sector_subset_face hu hzu
      (mem_image_of_mem _ hw))).ge
  set F := hfin.toFinset
  have hmemF : ∀ {f}, f ∈ F ↔ ∃ x ∈ U, f = connectedComponentIn U x := hfin.mem_toFinset
  have hdata : ∀ f ∈ F, IsOpen f ∧ IsConnected f ∧ f ⊆ U ∧ ¬IsCompact f := fun f hf => by
    obtain ⟨x, hx, rfl⟩ := hmemF.1 hf
    obtain ⟨h1, h2, -, h3⟩ := face_isOpen_not_isCompact hmeet hx
    exact ⟨h1, h2, connectedComponentIn_subset U x, h3⟩
  have hdisj : ∀ f ∈ F, ∀ f' ∈ F, f ≠ f' → Disjoint f f' := fun f hf f' hf' hne => by
    obtain ⟨x, -, rfl⟩ := hmemF.1 hf
    obtain ⟨y, -, rfl⟩ := hmemF.1 hf'
    exact disjoint_left.2 fun z h1 h2 =>
      hne ((connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm)
  obtain ⟨⟨M, hM⟩, hχ⟩ := h.eulerCharacteristic_compl hS
  -- each face is of finite type
  have hffin : ∀ f ∈ F, IsHomologyFinite ↥f M := fun f hf => by
    obtain ⟨x, hx, rfl⟩ := hmemF.1 hf
    exact isHomologyFinite_face hG hM x
  refine ⟨F, fun f hf => hmemF.1 hf, fun x hx => hmemF.2 ⟨x, hx, rfl⟩, fun f hf => ?_, ?_,
    fun f hf h1 g => ?_⟩
  · obtain ⟨ho, hc, -, hnc⟩ := hdata f hf
    have : ConnectedSpace ↥f := isConnected_iff_connectedSpace.1 hc
    have : NoncompactSpace ↥f :=
      not_compactSpace_iff.1 fun hh => hnc (isCompact_iff_compactSpace.2 hh)
    let O : TopologicalSpace.Opens S := ⟨f, ho⟩
    exact eulerCharacteristic_le_one (S := ↥O)
  · rw [← hχ, eulerCharacteristic_eq_sum_of_parts
      (fun f : ↥F => (Subtype.val ⁻¹' (f : Set S) : Set ↥U))
      (fun f => (hdata f f.2).1.preimage continuous_subtype_val)
      (fun f f' hne => (hdisj f f.2 f' f'.2 fun he => hne (Subtype.ext he)).preimage _)
      (eq_univ_of_forall fun z => mem_iUnion.2
        ⟨⟨_, hmemF.2 ⟨z, z.2, rfl⟩⟩, mem_connectedComponentIn z.2⟩)
      (fun f => (hffin f f.2).of_homeomorph
        (SingularHomology.subspaceHomeomorph _ (hdata f f.2).2.2.1 fun _ => Iff.rfl).symm),
      ← Finset.sum_coe_sort F]
    exact Finset.sum_congr rfl fun f _ => eulerCharacteristic_eq_of_homeomorph
      (SingularHomology.subspaceHomeomorph _ (hdata f f.2).2.2.1 fun _ => Iff.rfl)
  · obtain ⟨ho, hc, -, hnc⟩ := hdata f hf
    have : ConnectedSpace ↥f := isConnected_iff_connectedSpace.1 hc
    have : NoncompactSpace ↥f :=
      not_compactSpace_iff.1 fun hh => hnc (isCompact_iff_compactSpace.2 hh)
    let O : TopologicalSpace.Opens S := ⟨f, ho⟩
    exact exists_log_of_eulerCharacteristic_eq_one (S := ↥O) (hffin f hf) h1 g

end Surface

end
