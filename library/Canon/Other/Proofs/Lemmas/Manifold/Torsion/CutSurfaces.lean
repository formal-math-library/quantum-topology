import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PositiveGluing
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoreSurfaces
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoresTorsion
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CutRealComplex

/-!
# The surfaces of the cores in a complex cut along them

In the real complex of a space cut along circles that are the carried cores of a surgery, the
surface of a component is a chain of the cells off the circles, and its boundary is minus the
column of the linking matrix on the circles.

## Main results

* `Canon.Link.IsSurgeryGluing.coresLinkingCocycle_eq`, `exists_positiveGluing_extends`
* `Canon.EulerSpider.CircleCut.d_coreSurface`, `coreSurface_mem_cycles`, `weightedTop_mem_cycles`
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff Real

namespace Canon

open SolidTorus (coverManifoldOrientation)
open CellularChainComplex (realAugmentation)
open BasedChainComplex (joinChain subIncl)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M}

/-- The carried linking cocycles depend only on the exterior map. -/
theorem Link.IsSurgeryGluing.coresLinkingCocycle_eq {L : Link}
    {τ τ' : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
    {σ σ' : Fin L.numComponents → ℝ × ℂ → M} (g : L.IsSurgeryGluing o τ ψ σ)
    (g' : L.IsSurgeryGluing o τ' ψ σ') (i : Fin L.numComponents)
    {s : SingularSimplex ↥(tubeCores σ)ᶜ 1} {s' : SingularSimplex ↥(tubeCores σ')ᶜ 1}
    (h : (subtypeInclusion (tubeCores σ)ᶜ).comp s = (subtypeInclusion (tubeCores σ')ᶜ).comp s') :
    g.coresLinkingCocycle i s = g'.coresLinkingCocycle i s' := by
  refine congrArg (L.linkingCocycle i) (ContinuousMap.ext fun t => ?_)
  refine g.exteriorHomeomorph.injective (Subtype.ext ?_)
  show (g.exteriorHomeomorph (g.exteriorHomeomorph.symm (s t)) : M) =
    g.exteriorHomeomorph (g'.exteriorHomeomorph.symm (s' t))
  rw [g.exteriorHomeomorph.apply_symm_apply, g.coe_exteriorHomeomorph,
    ← g'.coe_exteriorHomeomorph, g'.exteriorHomeomorph.apply_symm_apply]
  exact DFunLike.congr_fun h t

/-- A gluing has one with positive tubes and the same cores, whose carried linking cocycles have
the same extensions. -/
theorem Link.IsSurgeryGluing.exists_positiveGluing_extends {L : Link}
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
    {σ : Fin L.numComponents → ℝ × ℂ → M} {k : Fin L.numComponents → ℤ}
    (g : L.IsSurgeryGluing o τ ψ σ) (hτ : L.HasTubeFramings τ k)
    {ε : Fin L.numComponents → ℤˣ} (hε : ∀ i, ((ε i : ℤ) : ℝ) = tubeSign (τ i)) :
    ∃ (τ' : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (σ' : Fin L.numComponents → ℝ × ℂ → M), L.HasTubeFramings τ' k ∧
      ∃ g' : L.IsSurgeryGluing o τ' ψ σ',
        (∀ i p, PreservesOrientationAt coverManifoldOrientation (standardOrientation 3) (τ' i) p) ∧
        (∀ i t, σ' i (t, 0) = σ i (((ε i : ℤ) : ℝ) * t, 0)) ∧
        (∀ i, range (fun t => σ' i (t, 0)) = range fun t => σ i (t, 0)) ∧
        ∀ b (f : SingularSimplex M 1 → ℤ),
          (∀ s, f ((subtypeInclusion (tubeCores σ)ᶜ).comp s) = g.coresLinkingCocycle b s) →
            ∀ s, f ((subtypeInclusion (tubeCores σ')ᶜ).comp s) = g'.coresLinkingCocycle b s := by
  obtain ⟨τ', σ', hτ', g', hp, hσ'⟩ := g.exists_positiveGluing hτ hε
  have hr : ∀ i, range (fun t => σ' i (t, 0)) = range fun t => σ i (t, 0) := fun i => by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨t, rfl⟩
      exact ⟨((ε i : ℤ) : ℝ) * t, (hσ' i t).symm⟩
    · rintro _ ⟨t, rfl⟩
      refine ⟨((ε i : ℤ) : ℝ) * t, ?_⟩
      show σ' i (_, 0) = σ i (t, 0)
      rw [hσ', ← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul]
  have hcores : tubeCores σ' = tubeCores σ := iUnion_congr hr
  refine ⟨τ', σ', hτ', g', hp, hσ', hr, fun b f hf s => ?_⟩
  have hmem : ∀ t, (s t : M) ∈ (tubeCores σ)ᶜ := fun t => hcores ▸ (s t).2
  let s₀ : SingularSimplex ↥(tubeCores σ)ᶜ 1 := ⟨fun t => ⟨s t, hmem t⟩,
    (continuous_subtype_val.comp s.continuous).subtype_mk hmem⟩
  exact (hf s₀).trans (g.coresLinkingCocycle_eq g' b rfl)

variable [T2Space M] [CWComplex (univ : Set M)]
  [RelCWComplex.Finite (univ : Set M)] {V : Type} [Fintype V] [LinearOrder V]
  {q : M → V → ℝ} {face : ∀ n, Cell M n → Finset V} {L : SpatialFramedLink}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M} {h : M ≃ₜ M} {Q : Fin L.numComponents → Finset V}
  {ε : Fin L.numComponents → ℤˣ} {δ : Fin L.numComponents → C(Circle, M)}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [RelCWComplex.Finite (univ : Set M)] in
/-- An open cell lies in a carried core exactly when its vertices do. -/
theorem IsSimplicialCells.openCell_subset_range_iff (hs : IsSimplicialCells q face)
    (hQ : ∀ i, h '' range (fun t => σ i (t, 0)) = q ⁻¹' closedSimplex (Q i))
    (hδ : ∀ i (t : ℝ), δ i (Circle.exp (2 * π * t)) = h (σ i (((ε i : ℤ) : ℝ) * t, 0)))
    {n : ℕ} (a : Cell M n) (i : Fin L.numComponents) :
    RelCWComplex.openCell (C := (univ : Set M)) n a ⊆ range (δ i) ↔ face n a ⊆ Q i := by
  have hr : range (δ i) = q ⁻¹' closedSimplex (Q i) := by
    rw [← hQ]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨w, rfl⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective w
      refine ⟨σ i (((ε i : ℤ) : ℝ) * (t / (2 * π)), 0), mem_range_self _, ?_⟩
      rw [← hδ, mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0)]
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      refine ⟨Circle.exp (2 * π * (((ε i : ℤ) : ℝ) * t)), ?_⟩
      rw [hδ, ← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul]
  rw [hr]
  constructor
  · intro hsub v hv
    by_contra hvQ
    obtain ⟨y, hy⟩ : ∃ y, y ∈ openSimplex (face n a) :=
      ⟨_, simplexBarycentre_mem_openSimplex (Finset.card_pos.1 (by rw [hs.card_face]; omega))⟩
    obtain ⟨p, hp, rfl⟩ := (hs.image_openCell n a).ge hy
    exact (hy.2 v hv).ne' ((hsub hp).2 v hvQ)
  · intro hsub p hp
    exact closedSimplex_mono hsub ((hs.image_openCell n a).le (mem_image_of_mem q hp)).1

variable [CompactSpace M] [ConnectedSpace M] [Fintype (Cell M 3)] [DecidableEq (Cell M 2)]

namespace EulerSpider.CircleCut

/-- The cycle of the triangles of a component, weighted by the linking cocycle of the component on
the halves of the dual edges, is a chain off the cores with minus the column of the linking matrix
as boundary. -/
theorem d_coreSurface (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    (g : L.toLink.IsSurgeryGluing o τ ψ σ) (hs : IsSimplicialCells q face)
    (hh : (h : C(M, M)).Homotopic (ContinuousMap.id M))
    (hQ : ∀ i, h '' range (fun t => σ i (t, 0)) = q ⁻¹' closedSimplex (Q i))
    (hε : ∀ i, ((ε i : ℤ) : ℝ) = tubeSign (τ i))
    (hδ : ∀ i (t : ℝ), δ i (Circle.exp (2 * π * t)) = h (σ i (((ε i : ℤ) : ℝ) * t, 0)))
    {x : M} {s : EulerSpider M x} (C : s.CircleCut δ) {m : ∀ n, Cell M n → ℤˣ}
    (hm : ∀ n a, CellCongr (hs.simplexOf a).toChain
      ((m n a : ℤ) • SingularSimplex.toChain ((cellMap n a).comp (simplexToCube n))))
    {n : Cell M 3 → ℤ}
    (hcyc : ∀ F, ∑ t, ∑ k : Fin 4, (if hs.facet t k = F then (-1) ^ (k : ℕ) * n t else 0) = 0)
    (hfund : IsFundamentalCycle o (∑ t, n t • (hs.simplexOf t).toChain))
    {f : SingularSimplex M 1 → ℤ} {b : Fin L.numComponents}
    (hf : ∀ s, f ((subtypeInclusion (tubeCores σ)ᶜ).comp s) = g.coresLinkingCocycle b s) :
    let S := faceCoefficient n hs.facet fun t k =>
      f (centreEdge ((h.symm : C(M, M)).comp (hs.simplexOf t)) k)
    C.complex.realComplex.d 1 (joinChain (C := C.complex.realComplex)
        (A := C.circlePart.baseChange realAugmentation)
        (B := C.restPart.baseChange realAugmentation) C.split 2
      (0, fun j => ((S (C.complex.order 2 ((C.split 2).symm (.inr j))) *
        m 2 (C.complex.order 2 ((C.split 2).symm (.inr j))) : ℤ) : ℝ))) =
      subIncl (C := C.complex.realComplex) (A := C.circlePart.baseChange realAugmentation)
        (B := C.restPart.baseChange realAugmentation) C.split 1
        (-∑ c, (L.linkingMatrix b c : ℝ) • fun e => (C.core c e : ℝ)) := by
  intro S
  classical
  have := finite_cell (X := M) 2
  have := Fintype.ofFinite (Cell M 2)
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨τ', σ', hτ', g', hp, hσ', hr, hext⟩ := g.exists_positiveGluing_extends hτ hε
  have hQ' : ∀ i, h '' range (fun t => σ' i (t, 0)) = q ⁻¹' closedSimplex (Q i) := fun i => by
    rw [hr, hQ]
  have hf' := hext b f hf
  have hinc : ∀ n (a : Cell M (n + 1)) (b : Cell M n), cellIncidence a b =
      (m n b : ℤ) * (m (n + 1) a : ℤ) * simplexIncidence (face n b) (face (n + 1) a) :=
    fun n a b => by
      rw [mul_comm (m n b : ℤ), mul_assoc, ← hs.mul_cellIncidence (hm (n + 1) a)
        (fun c => hm n c) b, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one,
        one_mul]
  have hfund' : IsFundamentalCycle o (∑ t, n t •
      SingularSimplex.toChain ((h.symm : C(M, M)).comp (hs.simplexOf t))) := by
    have hsymm : (h.symm : C(M, M)).Homotopic (ContinuousMap.id M) := by
      have h1 := (ContinuousMap.Homotopic.refl (h.symm : C(M, M))).comp hh
      rw [ContinuousMap.comp_id, Homeomorph.symm_comp_toContinuousMap] at h1
      exact h1.symm
    have h1 := hfund.pushChain_of_homotopic hsymm
    simpa [map_sum, map_zsmul, pushChain_toChain] using h1
  have hsub : ∀ {k} (a : Cell M k) i,
      RelCWComplex.openCell (C := (univ : Set M)) k a ⊆ range (δ i) ↔ face k a ⊆ Q i :=
    fun a i => hs.openCell_subset_range_iff hQ hδ a i
  have hQ₂ : ∀ i (F : Cell M 2), ¬ face 2 F ⊆ Q i := fun i F hF => by
    obtain ⟨j, rfl⟩ := (C.complex.order 2).surjective F
    have hl := (C.isLeft_split_iff 2 j).2 ⟨i, (hsub _ i).2 hF⟩
    obtain ⟨l, -⟩ := Sum.isLeft_iff.1 hl
    exact (Fin.cast (C.circlePart_rank 2 le_rfl) l).elim0
  refine funext fun (k : Fin (C.complex.complex.rank 1)) => ?_
  refine ((C.complex.realComplex_d_apply 1 _ k).trans (Finset.sum_congr rfl (g := fun j =>
    ((cellIncidence (C.complex.order 2 j) (C.complex.order 1 k) *
      (S (C.complex.order 2 j) * m 2 (C.complex.order 2 j)) : ℤ) : ℝ)) fun j _ => ?_)).trans ?_
  · show (((C.complex.orientation 1 k : ℤ) * (C.complex.orientation 2 j : ℤ) *
      cellIncidence (C.complex.order 2 j) (C.complex.order 1 k) : ℤ) : ℝ) *
        Sum.elim _ _ (C.split 2 j) = _
    obtain ⟨l | l, rfl⟩ := (C.split 2).symm.surjective j
    · exact (Fin.cast (C.circlePart_rank 2 le_rfl) l).elim0
    · rw [C.orientation_eq, C.orientation_eq, Equiv.apply_symm_apply]
      show _ * ((S (C.complex.order 2 ((C.split 2).symm (.inr l))) *
        m 2 (C.complex.order 2 ((C.split 2).symm (.inr l))) : ℤ) : ℝ) = _
      simp
  show _ = Sum.elim (-∑ c, (L.linkingMatrix b c : ℝ) • fun e => (C.core c e : ℝ))
    (fun _ => (0 : ℝ)) (C.split 1 k)
  rw [← Int.cast_sum,
    Equiv.sum_comp (C.complex.order 2) fun F =>
      cellIncidence F (C.complex.order 1 k) * (S F * m 2 F),
    hs.sum_cellIncidence_mul hinc]
  obtain ⟨e | e, rfl⟩ := (C.split 1).symm.surjective k
  · -- an edge of a core
    obtain ⟨a, u, v, huv, hv, hopen, hu, -⟩ := C.exists_times e
    have ha : RelCWComplex.openCell (C := (univ : Set M)) 1
        (C.complex.order 1 ((C.split 1).symm (.inl e))) ⊆ range (δ a) := by
      rw [hopen]
      rintro _ ⟨t, -, rfl⟩
      exact mem_range_self _
    have hδa : Injective (δ a) := fun w w' hw => by
      obtain ⟨t, rfl⟩ := Circle.exp_surjective w
      obtain ⟨t', rfl⟩ := Circle.exp_surjective w'
      have hπ : (2 * π) ≠ 0 := by positivity
      rw [← mul_div_cancel₀ t hπ, ← mul_div_cancel₀ t' hπ, hδ, hδ] at hw
      obtain ⟨-, k, hk⟩ := g.core_eq_imp a a _ _ (h.injective hw)
      refine Circle.exp_eq_exp.2 ⟨-((ε a : ℤ) * k), ?_⟩
      rcases Int.units_eq_one_or (ε a) with e' | e' <;> simp [e'] at hk ⊢ <;>
        field_simp at hk <;> linarith
    obtain ⟨htl, -⟩ := C.isGlued_tail e
    obtain ⟨θ, hθ, hθe, hθs⟩ := hs.exists_circleParameter hδa huv hv hopen
      (hu.trans htl.symm) (hm 1 _)
    rw [hs.edgeCoefficient_linking_core g' h hQ' hcyc hQ₂ hτ' (hp a) hfund' hf' θ hθ
      (fun P => by rw [hσ', ← hδ, hθe]), hθs]
    have hone : ∀ c, C.core c e = if c = a then (C.direction e : ℤ) else 0 := fun c => by
      rw [C.core_eq]
      refine if_congr ⟨fun hc => ?_, fun hc => hc ▸ ha⟩ rfl rfl
      obtain ⟨p, hp⟩ := RelCWComplex.openCell_nonempty (C := (univ : Set M)) 1
        (C.complex.order 1 ((C.split 1).symm (.inl e)))
      obtain ⟨w, hw⟩ := hc hp
      obtain ⟨w', hw'⟩ := ha hp
      obtain ⟨t, rfl⟩ := Circle.exp_surjective w
      obtain ⟨t', rfl⟩ := Circle.exp_surjective w'
      have hπ : (2 * π) ≠ 0 := by positivity
      rw [← mul_div_cancel₀ t hπ, hδ] at hw
      rw [← mul_div_cancel₀ t' hπ, hδ, ← hw] at hw'
      exact (g.core_eq_imp a c _ _ (h.injective hw')).1.symm
    rw [Equiv.apply_symm_apply, Sum.elim_inl]
    simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, hone, smul_eq_mul, Int.cast_ite,
      Int.cast_zero, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← L.isSymm_linkingMatrix.apply a b]
    rcases Int.units_eq_one_or (m 1 (C.complex.order 1 ((C.split 1).symm (.inl e))))
        with e' | e' <;>
      simp [e'] <;> ring
  · rw [hs.edgeCoefficient_linking_eq_zero g' h hQ' hcyc (fun i hi => by
      simpa using (C.isLeft_split_iff 1 _).2 ⟨i, (hsub _ i).2 hi⟩) hf', mul_zero,
      Equiv.apply_symm_apply, Sum.elim_inr]
    simp

/-- The weighted triangles of a component off the cores form a cycle of the other cells. -/
theorem coreSurface_mem_cycles (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    (g : L.toLink.IsSurgeryGluing o τ ψ σ) (hs : IsSimplicialCells q face)
    (hh : (h : C(M, M)).Homotopic (ContinuousMap.id M))
    (hQ : ∀ i, h '' range (fun t => σ i (t, 0)) = q ⁻¹' closedSimplex (Q i))
    (hε : ∀ i, ((ε i : ℤ) : ℝ) = tubeSign (τ i))
    (hδ : ∀ i (t : ℝ), δ i (Circle.exp (2 * π * t)) = h (σ i (((ε i : ℤ) : ℝ) * t, 0)))
    {x : M} {s : EulerSpider M x} (C : s.CircleCut δ) {m : ∀ n, Cell M n → ℤˣ}
    (hm : ∀ n a, CellCongr (hs.simplexOf a).toChain
      ((m n a : ℤ) • SingularSimplex.toChain ((cellMap n a).comp (simplexToCube n))))
    {n : Cell M 3 → ℤ}
    (hcyc : ∀ F, ∑ t, ∑ k : Fin 4, (if hs.facet t k = F then (-1) ^ (k : ℕ) * n t else 0) = 0)
    (hfund : IsFundamentalCycle o (∑ t, n t • (hs.simplexOf t).toChain))
    {f : SingularSimplex M 1 → ℤ} {b : Fin L.numComponents}
    (hf : ∀ s, f ((subtypeInclusion (tubeCores σ)ᶜ).comp s) = g.coresLinkingCocycle b s) :
    let S := faceCoefficient n hs.facet fun t k =>
      f (centreEdge ((h.symm : C(M, M)).comp (hs.simplexOf t)) k)
    (fun j => ((S (C.complex.order 2 ((C.split 2).symm (.inr j))) *
        m 2 (C.complex.order 2 ((C.split 2).symm (.inr j))) : ℤ) : ℝ)) ∈
      (C.restPart.baseChange realAugmentation).cycles 2 := by
  intro S
  have h1 := C.d_coreSurface hτ g hs hh hQ hε hδ hm hcyc hfund hf
  have h2 := (BasedChainComplex.d_joinChain (C := C.complex.realComplex)
    (A := C.circlePart.baseChange realAugmentation) (B := C.restPart.baseChange realAugmentation)
    C.split (BasedChainComplex.blockForm_baseChange C.split C.submatrix_differential
      realAugmentation) 1 0 _).symm.trans h1
  exact (BasedChainComplex.joinChain_inj _ h2).2

omit [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- The coefficients of a cycle of tetrahedra form a cycle of the other cells. -/
theorem weightedTop_mem_cycles (hs : IsSimplicialCells q face) {x : M} {s : EulerSpider M x}
    (C : s.CircleCut δ) {m : ∀ n, Cell M n → ℤˣ}
    (hm : ∀ n a, CellCongr (hs.simplexOf a).toChain
      ((m n a : ℤ) • SingularSimplex.toChain ((cellMap n a).comp (simplexToCube n))))
    {n : Cell M 3 → ℤ}
    (hcyc : ∀ F, ∑ t, ∑ k : Fin 4, (if hs.facet t k = F then (-1) ^ (k : ℕ) * n t else 0) = 0) :
    (fun j => ((n (C.complex.order 3 ((C.split 3).symm (.inr j))) *
        m 3 (C.complex.order 3 ((C.split 3).symm (.inr j))) : ℤ) : ℝ)) ∈
      (C.restPart.baseChange realAugmentation).cycles 3 := by
  classical
  set v : (C.restPart.baseChange realAugmentation).Chains 3 := fun j =>
    ((n (C.complex.order 3 ((C.split 3).symm (.inr j))) *
      m 3 (C.complex.order 3 ((C.split 3).symm (.inr j))) : ℤ) : ℝ) with hv
  have h1 : C.complex.realComplex.d 2 (joinChain (C := C.complex.realComplex)
      (A := C.circlePart.baseChange realAugmentation) (B := C.restPart.baseChange realAugmentation)
      C.split 3 (0, v)) = 0 := by
    refine funext fun (k : Fin (C.complex.complex.rank 2)) => ?_
    refine (C.complex.realComplex_d_apply 2 _ k).trans ?_
    have hsum : ∀ j : Fin (C.complex.complex.rank 3),
        joinChain (C := C.complex.realComplex) (A := C.circlePart.baseChange realAugmentation)
          (B := C.restPart.baseChange realAugmentation) C.split 3 (0, v) j =
        ((n (C.complex.order 3 j) * m 3 (C.complex.order 3 j) : ℤ) : ℝ) := fun j => by
      obtain ⟨l | l, rfl⟩ := (C.split 3).symm.surjective j
      · exact (Fin.cast (C.circlePart_rank 3 (by norm_num)) l).elim0
      · show Sum.elim _ _ (C.split 3 ((C.split 3).symm (.inr l))) = _
        rw [Equiv.apply_symm_apply]
        rfl
    refine (Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (hsum j)).trans ?_
    simp only [C.orientation_eq, Units.val_one, one_mul, ← Int.cast_mul, ← Int.cast_sum]
    rw [show (0 : C.complex.realComplex.Chains 2) k = ((0 : ℤ) : ℝ) from Int.cast_zero.symm]
    refine congrArg Int.cast ?_
    rw [Equiv.sum_comp (C.complex.order 3) fun t =>
      cellIncidence t (C.complex.order 2 k) * (n t * m 3 t)]
    set F := C.complex.order 2 k
    have hI : ∀ t, cellIncidence t F * (n t * m 3 t) = m 2 F *
        ∑ j : Fin 4, if hs.facet t j = F then (-1) ^ (j : ℕ) * n t else 0 := fun t => by
      have hinc : cellIncidence t F =
          (m 2 F : ℤ) * (m 3 t : ℤ) * simplexIncidence (face 2 F) (face 3 t) := by
        rw [mul_comm (m 2 F : ℤ), mul_assoc, ← hs.mul_cellIncidence (hm 3 t)
          (fun c => hm 2 c) F, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one,
          one_mul]
      rw [hinc, simplexIncidence_eq_sum (hs.card_face 3 t), Finset.mul_sum, Finset.mul_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : (face 3 t).erase ((face 3 t).orderEmbOfFin (hs.card_face 3 t) j) = face 2 F ↔
          hs.facet t j = F := by
        rw [← hs.face_facet]
        exact ⟨fun e => eq_of_heq (Sigma.mk.inj_iff.1 (hs.face_injective
          (a₁ := ⟨2, hs.facet t j⟩) (a₂ := ⟨2, F⟩) e)).2, fun e => e ▸ rfl⟩
      simp only [hj]
      split_ifs
      · rw [show ∀ a b c d : ℤ, a * b * c * (d * b) = b * b * (a * (c * d)) from
          fun _ _ _ _ => by ring, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
      · simp
    rw [Finset.sum_congr rfl fun t _ => hI t, ← Finset.mul_sum, hcyc, mul_zero]
  have h2 := ((BasedChainComplex.d_joinChain (C := C.complex.realComplex)
    (A := C.circlePart.baseChange realAugmentation) (B := C.restPart.baseChange realAugmentation)
    C.split (BasedChainComplex.blockForm_baseChange C.split C.submatrix_differential
      realAugmentation) 2 0 v).symm.trans h1).trans
    (map_zero (joinChain (C := C.complex.realComplex)
      (A := C.circlePart.baseChange realAugmentation)
      (B := C.restPart.baseChange realAugmentation) C.split 2)).symm
  exact (BasedChainComplex.joinChain_inj _ h2).2

end EulerSpider.CircleCut

end Canon

end
