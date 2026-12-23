import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShiftedSetup
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoreDegree
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CutArcSums
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CutCanonical
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CutData
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CutHomology

/-!
# The positive basis of a cut along the carried cores

A complex cut along the carried cores of a surgery has a basis of its homology that is positive for
the canonical orientation, and one of the cells off the cores by arcs between the cores, the
surfaces of the components and the fundamental cycle, at which the sign of the cut is
`(-1) ^ σ₊`. In particular this holds at a shifted setup of a surgery.

## Main results

* `Canon.EulerSpider.CircleCut.exists_positiveBasis_classes`
* `Canon.SpatialFramedLink.exists_setup_positiveBasis`
-/

noncomputable section

open Set Topology Function
open scoped Manifold ContDiff Real

namespace Canon

open CellularChainComplex (realAugmentation)
open BasedChainComplex (coreSum joinChain subIncl)
open SolidTorusCore

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [CWComplex (univ : Set M)] [RelCWComplex.Finite (univ : Set M)]
  [Fintype (Σ n, Cell M n)] [Fintype (Cell M 3)] [DecidableEq (Cell M 2)]
  {o : ManifoldOrientation (𝓡 3) M} {L : SpatialFramedLink}

namespace EulerSpider.CircleCut

variable {V : Type} [Fintype V] [LinearOrder V] {q : M → V → ℝ}
  {face : ∀ n, Cell M n → Finset V}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M} {h : M ≃ₜ M} {Q : Fin L.numComponents → Finset V}
  {ε : Fin L.numComponents → ℤˣ} {δ : Fin L.numComponents → C(Circle, M)}

omit [CompactSpace M] [ConnectedSpace M] [Fintype (Cell M 3)] [DecidableEq (Cell M 2)] in
open Classical in
/-- A cycle of the cells off the cores that joins the points of two cores is, as a function on the
cells, a chain of edges with boundary sum one on the one core, minus one on the other and zero on
the others. -/
theorem exists_cellChain_coreSum [Fintype (Cell M 0)] (g : L.toLink.IsSurgeryGluing o τ ψ σ)
    (hs : IsSimplicialCells q face)
    (hQ : ∀ i, h '' range (fun t => σ i (t, 0)) = q ⁻¹' closedSimplex (Q i))
    (hδ : ∀ i (t : ℝ), δ i (Circle.exp (2 * π * t)) = h (σ i (((ε i : ℤ) : ℝ) * t, 0)))
    {x₀ : M} {s : EulerSpider M x₀} (C : s.CircleCut δ) {m : ∀ n, Cell M n → ℤˣ}
    (hm : ∀ n a, CellCongr (hs.simplexOf a).toChain
      ((m n a : ℤ) • SingularSimplex.toChain ((cellMap n a).comp (simplexToCube n))))
    (z : (C.restPart.baseChange realAugmentation).cycles 1) {a b : Fin L.numComponents}
    {w : (C.circlePart.baseChange realAugmentation).Chains 1}
    (hw : C.complex.realComplex.d 0 (joinChain (C := C.complex.realComplex)
        (A := C.circlePart.baseChange realAugmentation)
        (B := C.restPart.baseChange realAugmentation) C.split 1
        (w, (z : (C.restPart.baseChange realAugmentation).Chains 1))) =
      subIncl (C := C.complex.realComplex) (A := C.circlePart.baseChange realAugmentation)
        (B := C.restPart.baseChange realAugmentation) C.split 0
        (Pi.single (C.point a) 1 - Pi.single (C.point b) 1)) :
    ∃ z' : (Σ n, Cell M n) → ℝ,
      (∀ j, (z : (C.restPart.baseChange realAugmentation).Chains 1) j =
        ((m 1 (C.complex.order 1 ((C.split 1).symm (.inr j))) : ℤ) : ℝ) *
          z' ⟨1, C.complex.order 1 ((C.split 1).symm (.inr j))⟩) ∧
      ∀ k, coreSum (fun a : Σ n, Cell M n => a.1)
        (fun r t => simplexIncidence (face r.1 r.2) (face t.1 t.2))
        (Finset.univ.filter fun x => x.1 = 0 ∧ face x.1 x.2 ⊆ Q k) z' =
          (if k = a then 1 else 0) - if k = b then 1 else 0 := by
  let E : Fin (C.restPart.rank 1) → Σ n, Cell M n := fun j =>
    ⟨1, C.complex.order 1 ((C.split 1).symm (.inr j))⟩
  have hE : Injective E := fun i j e => Sum.inr_injective
    ((C.split 1).symm.injective ((C.complex.order 1).injective (sigma_mk_injective e)))
  let u : Fin (C.restPart.rank 1) → ℝ := fun j =>
    ((m 1 (C.complex.order 1 ((C.split 1).symm (.inr j))) : ℤ) : ℝ)
  let z' : (Σ n, Cell M n) → ℝ :=
    extend E (fun j => u j * (z : (C.restPart.baseChange realAugmentation).Chains 1) j) 0
  have hz' : ∀ j, z' (E j) = u j * (z : (C.restPart.baseChange realAugmentation).Chains 1) j :=
    fun j => hE.extend_apply _ _ _
  have hu : ∀ j, u j * u j = 1 := fun j => by
    simp only [u, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  have hdisj : Pairwise fun k l => Disjoint (range (δ k)) (range (δ l)) := by
    intro k l hkl
    rw [Set.disjoint_left]
    rintro _ ⟨w, rfl⟩ ⟨w', hw⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    obtain ⟨t', rfl⟩ := Circle.exp_surjective w'
    have hπ : (2 * π) ≠ 0 := by positivity
    rw [← mul_div_cancel₀ t hπ, ← mul_div_cancel₀ t' hπ, hδ, hδ] at hw
    exact hkl (g.core_eq_imp l k _ _ (h.injective hw)).1.symm
  have hzero : ∀ p : Cell M 0, CellCongr (hs.simplexOf p).toChain
      ((1 : ℤ) • SingularSimplex.toChain ((cellMap 0 p).comp (simplexToCube 0))) := fun p => by
    refine CellCongr.of_eq ((congrArg SingularSimplex.toChain ?_).trans (one_zsmul _).symm)
    refine ContinuousMap.ext fun t => ?_
    have h1 := hs.range_simplexOf_subset p (mem_range_self t)
    have h2 : cellCenter 0 p ∈ RelCWComplex.closedCell (C := (univ : Set M)) 0 p :=
      RelCWComplex.openCell_subset_closedCell 0 p (cellCenter_mem_openCell ⟨0, p⟩)
    rw [RelCWComplex.closedCell_zero_eq_singleton, mem_singleton_iff] at h1 h2
    exact (h1.trans h2.symm).trans (congrArg (cellMap 0 p) (Subsingleton.elim _ _))
  refine ⟨z', fun j => ?_, fun k => ?_⟩
  · show _ = u j * z' (E j)
    refine Eq.trans ?_ (congrArg (u j * ·) (hz' j)).symm
    exact ((mul_assoc _ _ _).symm.trans ((congrArg (· * _) (hu j)).trans (one_mul _))).symm
  -- the sums on the cores
  have hπ' := BasedChainComplex.blockForm_baseChange C.split C.submatrix_differential
    (realAugmentation (G := Abelianization (FundamentalGroup M x₀)))
  have key := BasedChainComplex.d_joinChain (C := C.complex.realComplex)
    (A := C.circlePart.baseChange realAugmentation) (B := C.restPart.baseChange realAugmentation)
    C.split hπ' 0
  let y : (C.restPart.baseChange realAugmentation).Chains 1 := z
  let P : (Fin (C.complex.complex.rank 0) → ℝ) → Fin (C.circlePart.rank 0) → ℝ := fun y v =>
    y ((C.split 0).symm (.inl v))
  let dw : Fin (C.circlePart.rank 0) → ℝ := (C.circlePart.baseChange realAugmentation).d 0 w
  have hadd : P (C.complex.realComplex.d 0 (joinChain (C := C.complex.realComplex)
      (A := C.circlePart.baseChange realAugmentation)
      (B := C.restPart.baseChange realAugmentation) C.split 1 (w, y))) =
      dw + P (C.complex.realComplex.d 0 (joinChain (C := C.complex.realComplex)
          (A := C.circlePart.baseChange realAugmentation)
          (B := C.restPart.baseChange realAugmentation) C.split 1 (0, y))) := by
    funext v
    simp only [P, key, map_zero, zero_add, Pi.add_apply]
    show Sum.elim _ _ (C.split 0 ((C.split 0).symm (.inl v))) =
      _ + Sum.elim _ _ (C.split 0 ((C.split 0).symm (.inl v)))
    simp only [Equiv.apply_symm_apply]
    rfl
  have hsum := (congrArg (C.circleSum k) hadd).trans ((map_add (C.circleSum k) dw _).trans
    ((congrArg (· + _) (C.circleSum_d hdisj k w)).trans (zero_add _)))
  have hlhs : C.circleSum k (P (C.complex.realComplex.d 0 (joinChain (C := C.complex.realComplex)
      (A := C.circlePart.baseChange realAugmentation)
      (B := C.restPart.baseChange realAugmentation) C.split 1 (w, y)))) =
      (if k = a then 1 else 0) - if k = b then 1 else 0 := by
    rw [hw]
    refine Eq.trans (congrArg (C.circleSum k) (funext fun v => ?_ :
      _ = (Pi.single (C.point a) (1 : ℝ) - Pi.single (C.point b) 1 :
          Fin (C.circlePart.rank 0) → ℝ))) ?_
    · show Sum.elim _ _ (C.split 0 ((C.split 0).symm (.inl v))) = _
      rw [Equiv.apply_symm_apply]
      rfl
    · rw [map_sub, C.circleSum_point hdisj, C.circleSum_point hdisj]
  refine Eq.trans ?_ (hsum.symm.trans hlhs)
  refine Eq.trans ?_ (C.circleSum_d_joinChain k y).symm
  have hinc : ∀ (T : Cell M 1) (p : Cell M 0), cellIncidence T p =
      (m 1 T : ℤ) * simplexIncidence (face 0 p) (face 1 T) := fun T p => by
    rw [← one_mul (simplexIncidence _ _), ← hs.mul_cellIncidence (hm 1 T) hzero p, ← mul_assoc,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
  have hmem : ∀ p : Cell M 0, cellCenter 0 p ∈ range (δ k) ↔ face 0 p ⊆ Q k := fun p => by
    rw [← hs.openCell_subset_range_iff hQ hδ p k, openCell_zero_eq, singleton_subset_iff]
  unfold coreSum
  refine Finset.sum_bij' (fun x hx => (Finset.mem_filter.1 hx).2.1 ▸ x.2)
    (fun p _ => ⟨0, p⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d, p⟩ hx
    have h0 : d = 0 := (Finset.mem_filter.1 hx).2.1
    subst h0
    have hp := (Finset.mem_filter.1 hx).2.2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hmem p).2 hp⟩
  · exact fun p hp => Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl,
      (hmem p).1 (Finset.mem_filter.1 hp).2⟩
  · rintro ⟨d, p⟩ hx
    have h0 : d = 0 := (Finset.mem_filter.1 hx).2.1
    subst h0
    have hp := (Finset.mem_filter.1 hx).2.2
    rfl
  · exact fun p _ => rfl
  rintro ⟨d, p⟩ hx
  have h0 : d = 0 := (Finset.mem_filter.1 hx).2.1
  subst h0
  have hp := (Finset.mem_filter.1 hx).2.2
  rw [← Finset.sum_subset (s₁ := Finset.univ.map ⟨E, hE⟩)
    (fun t ht => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 ht
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
    (fun t _ ht => mul_eq_zero_of_right _ (extend_apply' (f := E) _ _ t fun ⟨j, hj⟩ =>
      ht (Finset.mem_map.2 ⟨j, Finset.mem_univ j, hj⟩))), Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.Embedding.coeFn_mk]
  rw [hz', hinc, Int.cast_mul]
  simp only [u, y]
  ring


open Classical in
/-- A cut along the carried cores has a positive basis, and one of the cells off the cores by
arcs, with their boundary sums on the cores, surfaces and the fundamental cycle, with the sign of
the cut `(-1) ^ σ₊`. -/
theorem exists_positiveBasis_classes (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    (g : L.toLink.IsSurgeryGluing o τ ψ σ) {η : HomologyOrientation M}
    (hη : IsCanonicalHomologyOrientation o η) (hs : IsSimplicialCells q face)
    (hh : (h : C(M, M)).Homotopic (ContinuousMap.id M))
    (hQ : ∀ i, h '' range (fun t => σ i (t, 0)) = q ⁻¹' closedSimplex (Q i))
    (hε : ∀ i, ((ε i : ℤ) : ℝ) = tubeSign (τ i))
    (hδ : ∀ i (t : ℝ), δ i (Circle.exp (2 * π * t)) = h (σ i (((ε i : ℤ) : ℝ) * t, 0)))
    {x₀ : M} {s : EulerSpider M x₀} (C : s.CircleCut δ) {m : ∀ n, Cell M n → ℤˣ}
    (hm : ∀ n a, CellCongr (hs.simplexOf a).toChain
      ((m n a : ℤ) • SingularSimplex.toChain ((cellMap n a).comp (simplexToCube n))))
    {N : ℕ} (hN : L.numComponents = N + 1) :
    ∃ (n : Cell M 3 → ℤ) (f : Fin L.numComponents → SingularSimplex M 1 → ℤ)
      (bQ₁ : (C.restPart.baseChange realAugmentation).betti 1 = N)
      (bQ₂ : (C.restPart.baseChange realAugmentation).betti 2 = N + 1)
      (arc : Fin N → (C.restPart.baseChange realAugmentation).cycles 1)
      (arc' : Fin N → (Σ n, Cell M n) → ℝ)
      (surface : Fin (N + 1) → (C.restPart.baseChange realAugmentation).cycles 2)
      (top : (C.restPart.baseChange realAugmentation).cycles 3)
      (hbC : C.complex.realComplex.HomologyBasis)
      (hbQ : (C.restPart.baseChange realAugmentation).HomologyBasis),
      (∀ F, ∑ t, ∑ k : Fin 4, (if hs.facet t k = F then (-1) ^ (k : ℕ) * n t else 0) = 0) ∧
      IsFundamentalCycle o (∑ t, n t • (hs.simplexOf t).toChain) ∧
      (∀ b s, f b ((subtypeInclusion (tubeCores σ)ᶜ).comp s) = g.coresLinkingCocycle b s) ∧
      C.complex.IsPositiveBasis η hbC ∧
      0 < (-1) ^ L.sigmaPos * ((BasedChainComplex.extensionSign C.split 3 : ℤ) : ℝ) *
        C.complex.realComplex.signRefinedTorsion hbC *
          ((C.circlePart.baseChange realAugmentation).signRefinedTorsion C.basis *
            (C.restPart.baseChange realAugmentation).signRefinedTorsion hbQ) ∧
      (C.restPart.baseChange realAugmentation).betti 0 = 0 ∧
      (C.restPart.baseChange realAugmentation).betti 3 = 1 ∧
      (∀ j, (C.restPart.baseChange realAugmentation).homologyMk 1 (arc (j.cast bQ₁)) = hbQ 1 j) ∧
      (∀ a j, (arc a : (C.restPart.baseChange realAugmentation).Chains 1) j =
        ((m 1 (C.complex.order 1 ((C.split 1).symm (.inr j))) : ℤ) : ℝ) *
          arc' a ⟨1, C.complex.order 1 ((C.split 1).symm (.inr j))⟩) ∧
      (∀ (a : Fin N) (b : Fin (N + 1)), coreSum (fun a : Σ n, Cell M n => a.1)
        (fun r t => simplexIncidence (face r.1 r.2) (face t.1 t.2))
        (Finset.univ.filter fun x => x.1 = 0 ∧ face x.1 x.2 ⊆ Q (b.cast hN.symm)) (arc' a) =
          (if b = a.castSucc then 1 else 0) - if b = Fin.last N then 1 else 0) ∧
      (∀ j, (C.restPart.baseChange realAugmentation).homologyMk 2 (surface (j.cast bQ₂)) =
        hbQ 2 j) ∧
      (∀ b j, (surface b : (C.restPart.baseChange realAugmentation).Chains 2) j =
        ((faceCoefficient n hs.facet (fun t k => f (b.cast hN.symm)
            (centreEdge ((h.symm : C(M, M)).comp (hs.simplexOf t)) k))
          (C.complex.order 2 ((C.split 2).symm (.inr j))) *
            m 2 (C.complex.order 2 ((C.split 2).symm (.inr j))) : ℤ) : ℝ)) ∧
      (∀ j, (C.restPart.baseChange realAugmentation).homologyMk 3 top = hbQ 3 j) ∧
      ∀ j, (top : (C.restPart.baseChange realAugmentation).Chains 3) j =
        ((n (C.complex.order 3 ((C.split 3).symm (.inr j))) *
          m 3 (C.complex.order 3 ((C.split 3).symm (.inr j))) : ℤ) : ℝ) := by
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨-, n, f, -, hcyc, hfund, hf⟩ := hs.exists_cutData g
  obtain ⟨bQ₁, bQ₂, arc, surface, top, hbQ, bQ₀, bQ₃, harc, darc, hsurface, surface_eq, htop,
    top_eq⟩ := C.exists_restBasis hτ g hs hh hQ hε hδ hm hcyc hfund hf hN
  obtain ⟨hbC, hpos, hsign⟩ := C.exists_isPositiveBasis hτ g hη hs hh hQ hε hδ hm hcyc hfund hf hN
    bQ₀ bQ₁ bQ₂ bQ₃ arc harc darc surface hsurface surface_eq top htop top_eq
  have := finite_cell (X := M) 0
  have := Fintype.ofFinite (Cell M 0)
  choose w hw using darc
  choose arc' arc_eq hone using fun a => exists_cellChain_coreSum g hs hQ hδ C hm (arc a) (hw a)
  refine ⟨n, f, bQ₁, bQ₂, arc, arc', surface, top, hbC, hbQ, hcyc, hfund, hf, hpos, hsign, bQ₀,
    bQ₃, harc, arc_eq, fun a b => ?_, hsurface, surface_eq, htop, top_eq⟩
  rw [hone]
  simp [Fin.ext_iff]

end EulerSpider.CircleCut

namespace SpatialFramedLink

variable {U : Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {ψ : SphereThree → M} {σ : Fin L.numComponents → ℝ × ℂ → M} {δ : Fin L.numComponents → ℝ}
  {τU : Fin U.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {T : SmoothTriangulation 3 M}
  {Q : Fin L.numComponents ⊕ Fin U.numComponents → Finset (Fin T.numVertices)}
  {fc : Fin L.numComponents ⊕ Fin U.numComponents → C(ℝ, ℂ)}
  {d : Fin L.numComponents ⊕ Fin U.numComponents → ℝ × ℝ → ℂ} {h g : M ≃ₜ M}

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [CWComplex (univ : Set M)]
  [RelCWComplex.Finite (univ : Set M)]
  [Fintype (Σ n, Cell M n)] [Fintype (Cell M 3)] [DecidableEq (Cell M 2)] in
/-- At a shifted setup the map that carries the cores onto the subcomplexes is homotopic to the
identity and has the images of the cores there. -/
theorem setup_carrier (S : Link.IsShiftedSetup δ ψ σ τU T Q fc d h g)
    {φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hφ : IsIsotopicToIdIn (𝓡 3) univ φ)
    (hφC : ∀ q ∈ T.simplex (Finset.univ.biUnion fun i => Q (Sum.inl i)), φ q = q) :
    ((g.trans φ.toHomeomorph : M ≃ₜ M) : C(M, M)).Homotopic (ContinuousMap.id M) ∧
      ∀ i, (g.trans φ.toHomeomorph) '' range (fun t => σ i (t, squeeze (δ i) 0)) =
        (fun p => (T.homeo.symm p : Fin T.numVertices → ℝ)) ⁻¹' closedSimplex (Q (Sum.inl i)) := by
  obtain ⟨Ψ, hΨ, -, hΨ0, hΨ1, -⟩ := id hφ
  have hφhom : ((φ.toHomeomorph : M ≃ₜ M) : C(M, M)).Homotopic (ContinuousMap.id M) :=
    ⟨(⟨{ toFun := fun p => Ψ (p.1 : ℝ) p.2
         continuous_toFun := hΨ.continuous.comp
           ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) },
        fun y => hΨ0 y, fun y => congrFun hΨ1 y⟩ :
      ContinuousMap.Homotopy (ContinuousMap.id M) (φ.toHomeomorph : C(M, M))).symm⟩
  refine ⟨hφhom.comp S.tori_homotopic, fun i => ?_⟩
  have heq : T.simplex (Q (Sum.inl i)) =
      (fun p => (T.homeo.symm p : Fin T.numVertices → ℝ)) ⁻¹' closedSimplex (Q (Sum.inl i)) :=
    Set.ext fun p => ⟨by
      rintro ⟨y, hy, rfl⟩
      simpa using hy, fun hp => ⟨T.homeo.symm p, hp, T.homeo.apply_symm_apply p⟩⟩
  rw [← heq, ← S.image_core i, ← range_comp, ← range_comp]
  refine congrArg range (funext fun t => ?_)
  have hg : g (σ i (t, 0)) = h (σ i (t, 0)) := by
    have h1 := S.tori_apply_tube i t 0
    have h2 := S.apply_tube (Sum.inl i) t 0
    simp only [Link.coresLinkTubes, Sum.elim_inl, squeeze_zero] at h1 h2
    rw [h1, h2]
  have hmem : h (σ i (t, 0)) ∈ T.simplex (Finset.univ.biUnion fun i => Q (Sum.inl i)) :=
    image_mono (preimage_mono (closedSimplex_mono
      (Finset.subset_biUnion_of_mem (fun i => Q (Sum.inl i)) (Finset.mem_univ i))))
        ((S.image_core i).subset ⟨_, ⟨t, rfl⟩, rfl⟩)
  simp only [comp_apply, squeeze_zero]
  show φ (g _) = _
  rw [hg, hφC _ hmem]

open Classical in
/-- The positive basis of a cut along the carried cores of a shifted setup, with the classes of
the cells off them. -/
theorem exists_setup_positiveBasis (S : Link.IsShiftedSetup δ ψ σ τU T Q fc d h g)
    (hτ : L.toLink.HasTubeFramings (fun i q => τ i (q.1, squeeze (δ i) q.2)) L.framingNumber)
    (gl : L.toLink.IsSurgeryGluing o (fun i q => τ i (q.1, squeeze (δ i) q.2)) ψ
      (fun i q => σ i (q.1, squeeze (δ i) q.2)))
    {η : HomologyOrientation M} (hη : IsCanonicalHomologyOrientation o η)
    (cell : (Σ n, Cell M n) ≃ {s // s ∈ T.complex.faces})
    (hcell : ∀ b, (cell b).1.card = b.1 + 1 ∧
      RelCWComplex.openCell b.1 b.2 = T.openSimplexImage (cell b).1)
    {φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hφ : IsIsotopicToIdIn (𝓡 3) univ φ)
    (hφC : ∀ q ∈ T.simplex (Finset.univ.biUnion fun i => Q (Sum.inl i)), φ q = q)
    {μ : ∀ n, Cell M n → ℤˣ}
    (hμc : ∀ n b, CellCongr ((T.toTriangulation.isSimplicialCells cell hcell).simplexOf b).toChain
      ((μ n b : ℤ) • SingularSimplex.toChain ((cellMap n b).comp (simplexToCube n))))
    {sgn : Fin L.numComponents → ℤˣ}
    (hsgn : ∀ i, ((sgn i : ℤ) : ℝ) = tubeSign (fun q => τ i (q.1, squeeze (δ i) q.2)))
    {δc : Fin L.numComponents → C(Circle, M)}
    (hδc : ∀ i (t : ℝ), δc i (Circle.exp (2 * π * t)) =
      φ (g (σ i (((sgn i : ℤ) : ℝ) * t, squeeze (δ i) 0))))
    {x : M} {s : EulerSpider M x} (K : s.CircleCut δc)
    {N : ℕ} (hN : L.numComponents = N + 1) :
    let hs := T.toTriangulation.isSimplicialCells cell hcell
    let m : M ≃ₜ M := g.trans φ.toHomeomorph
    ∃ (n : Cell M 3 → ℤ) (f : Fin L.numComponents → SingularSimplex M 1 → ℤ)
      (bQ₁ : (K.restPart.baseChange realAugmentation).betti 1 = N)
      (bQ₂ : (K.restPart.baseChange realAugmentation).betti 2 = N + 1)
      (arc : Fin N → (K.restPart.baseChange realAugmentation).cycles 1)
      (arc' : Fin N → (Σ n, Cell M n) → ℝ)
      (surface : Fin (N + 1) → (K.restPart.baseChange realAugmentation).cycles 2)
      (top : (K.restPart.baseChange realAugmentation).cycles 3)
      (hbC : K.complex.realComplex.HomologyBasis)
      (hbQ : (K.restPart.baseChange realAugmentation).HomologyBasis),
      (∀ F, ∑ t, ∑ k : Fin 4, (if hs.facet t k = F then (-1) ^ (k : ℕ) * n t else 0) = 0) ∧
      IsFundamentalCycle o (∑ t, n t • (hs.simplexOf t).toChain) ∧
      (∀ b s, f b ((subtypeInclusion (tubeCores fun i (q : ℝ × ℂ) =>
        σ i (q.1, squeeze (δ i) q.2))ᶜ).comp s) = gl.coresLinkingCocycle b s) ∧
      K.complex.IsPositiveBasis η hbC ∧
      0 < (-1) ^ L.sigmaPos * ((BasedChainComplex.extensionSign K.split 3 : ℤ) : ℝ) *
        K.complex.realComplex.signRefinedTorsion hbC *
          ((K.circlePart.baseChange realAugmentation).signRefinedTorsion K.basis *
            (K.restPart.baseChange realAugmentation).signRefinedTorsion hbQ) ∧
      (K.restPart.baseChange realAugmentation).betti 0 = 0 ∧
      (K.restPart.baseChange realAugmentation).betti 3 = 1 ∧
      (∀ j, (K.restPart.baseChange realAugmentation).homologyMk 1 (arc (j.cast bQ₁)) = hbQ 1 j) ∧
      (∀ a j, (arc a : (K.restPart.baseChange realAugmentation).Chains 1) j =
        ((μ 1 (K.complex.order 1 ((K.split 1).symm (.inr j))) : ℤ) : ℝ) *
          arc' a ⟨1, K.complex.order 1 ((K.split 1).symm (.inr j))⟩) ∧
      (∀ (a : Fin N) (b : Fin (N + 1)), coreSum (fun a : Σ n, Cell M n => a.1)
        (fun r t => simplexIncidence (cell r).1 (cell t).1)
        (Finset.univ.filter fun x => x.1 = 0 ∧ (cell x).1 ⊆ Q (Sum.inl (b.cast hN.symm)))
        (arc' a) = (if b = a.castSucc then 1 else 0) - if b = Fin.last N then 1 else 0) ∧
      (∀ j, (K.restPart.baseChange realAugmentation).homologyMk 2 (surface (j.cast bQ₂)) =
        hbQ 2 j) ∧
      (∀ b j, (surface b : (K.restPart.baseChange realAugmentation).Chains 2) j =
        ((faceCoefficient n hs.facet (fun t k => f (b.cast hN.symm)
            (centreEdge ((m.symm : C(M, M)).comp (hs.simplexOf t)) k))
          (K.complex.order 2 ((K.split 2).symm (.inr j))) *
            μ 2 (K.complex.order 2 ((K.split 2).symm (.inr j))) : ℤ) : ℝ)) ∧
      (∀ j, (K.restPart.baseChange realAugmentation).homologyMk 3 top = hbQ 3 j) ∧
      ∀ j, (top : (K.restPart.baseChange realAugmentation).Chains 3) j =
        ((n (K.complex.order 3 ((K.split 3).symm (.inr j))) *
          μ 3 (K.complex.order 3 ((K.split 3).symm (.inr j))) : ℤ) : ℝ) := by
  obtain ⟨hh, hQ⟩ := setup_carrier S hφ hφC
  exact K.exists_positiveBasis_classes hτ gl hη (T.toTriangulation.isSimplicialCells cell hcell)
    hh (Q := fun i => Q (Sum.inl i)) hQ hsgn hδc hμc hN

end SpatialFramedLink

end Canon

end
