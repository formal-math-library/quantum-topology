/-
The regulator of the element of a decoration is the Cheeger–Chern–Simons invariant.
-/
import Canon.Lemmas.Gauge.CheegerChernSimons.FlatConnectionValue
import Canon.Lemmas.ExtendedBloch.RegulatorHom
import Canon.Lemmas.Gauge.CheegerChernSimons.CubicIntegral
import Canon.Lemmas.Gauge.CheegerChernSimons.DevelopedChain
import Canon.Lemmas.Ptolemy.CellClass
import Canon.Lemmas.Ptolemy.CollarSystem
import Canon.Lemmas.Ptolemy.DecorationValue
import Canon.Lemmas.Ptolemy.PushValue
import Canon.Lemmas.Ptolemy.RelativeClass
import Canon.Lemmas.Ptolemy.SignPairing
import Canon.Lemmas.Ptolemy.TupleCells
import Canon.Lemmas.Gauge.CheegerChernSimons.DevelopingMap
import Canon.Lemmas.Ptolemy.RegulatorSteps

/-!
# The regulator of a decoration is the Cheeger–Chern–Simons invariant

A cocycle on chains of `SL(n, ℂ)` relative to cosets that agrees, up to faces, with the regulator
of the classes of coset tuples evaluates the cycle of decorated tetrahedra on the chain developed
from a relative fundamental chain, and there it is the integral of the cubic form of an adapted
flat connection.

## Main results

* `Ptolemy.regulator_eq_cheegerChernSimons_of_comparison`.
-/

open Set Topology Filter CuspChains SingularSubdivision TetrahedralGluing Finsupp EquivariantChain
open scoped Manifold ContDiff Real Matrix.Norms.L2Operator unitInterval

set_option maxSynthPendingDepth 3

universe u v

noncomputable section

namespace Ptolemy

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The points of a ball are joined over the collar to the boundary beside the ball. -/
theorem Collar.exists_joinedIn_beside (k : Collar M) {x₀ : M} {U : Set M}
    (hU : range k.toMap ⊆ U) {c : Cusp x₀} {z : CuspCover x₀} (hz : z ∈ k.ball c) :
    ∃ w, w.proj ∈ (𝓡∂ 3).boundary M ∧ JoinedIn (UniversalCover.proj ⁻¹' U) z.1 w ∧
      (Quot.mk _ w.proj : BoundaryCollapse M) = cuspCone c ∧
      ∀ᶠ z' in comap (Subtype.val : CuspCover x₀ → UniversalCover M x₀) (𝓝 w),
        z' ∈ k.ball c := by
  obtain ⟨⟨w, t⟩, rfl, ht, hwz⟩ := hz
  refine ⟨w.1, w.2, JoinedIn.symm ⟨⟨⟨fun s => k.lift x₀ (w, s * t),
    (k.lift x₀).continuous.comp (by fun_prop)⟩, ?_, ?_⟩, fun s => ?_⟩, (cuspCone_mk w).symm,
    k.eventually_mem_ball w.1 w.2⟩
  · show k.lift x₀ (w, 0 * t) = w.1
    rw [zero_mul, k.lift_zero]
  · show k.lift x₀ (w, 1 * t) = z.1
    rw [one_mul, hwz]
  · show (k.lift x₀ (w, s * t)).proj ∈ U
    rw [k.proj_lift]
    exact hU (mem_range_self _)

variable {τ : Type v} [Fintype τ] (g : TetrahedralGluing τ) {n : ℕ}

/-- **The regulator is the invariant**, given a chain map of coset tuples to a complex with a
value that extends the cocycle of `SL(n, ℂ)` and is the regulator of the classes up to faces. -/
theorem regulator_eq_cheegerChernSimons_of_comparison (o : Manifold.Orientation (𝓡∂ 3) M)
    (hord : g.IsOrdered) (h : g.space ≃ₜ BoundaryCollapse M)
    (hcone : BoundaryCollapse.conePoints M ⊆ h '' g.idealVertices) (ε : τ → ℤ)
    (hε : HasSigns o g (g.complementMap h hcone) ε) {x₀ : M} (hn : 2 ≤ n)
    {c ℓ : τ → Index n → ℂ} (hc : c ∈ variety g n) (hℓ : IsLogarithm g c ℓ)
    (d : DecoratedRepresentation g (g.complementMap h hcone) x₀ n) (hco : d.HasCoordinates c)
    {T : ℕ → Type} [∀ k, AddCommGroup (T k)]
    [∀ k, DistribMulAction (Matrix.SpecialLinearGroup (Fin n) ℂ) (T k)]
    {δ : ∀ k, T (k + 1) →+ T k} {ε' : T 0 →+ ℤ}
    (hδ : ∀ k (a : Matrix.SpecialLinearGroup (Fin n) ℂ) t, δ k (a • t) = a • δ k t)
    (hexact : ∀ k t, δ k t = 0 → ∃ u, δ (k + 1) u = t)
    (hexact₀ : ∀ t, ε' t = 0 → ∃ u, δ 0 u = t)
    (e : ∀ k, SChain (Matrix.SpecialLinearGroup (Fin n) ℂ) k →+ T k)
    (he : ∀ k (a : Matrix.SpecialLinearGroup (Fin n) ℂ)
      (f : C(Splx k, Matrix.SpecialLinearGroup (Fin n) ℂ)),
        e k (single (a • f) 1) = a • e k (single f 1))
    (hed : ∀ k (f : C(Splx (k + 1), Matrix.SpecialLinearGroup (Fin n) ℂ)),
      δ k (e (k + 1) (single f 1)) = e k (sbdry _ k (single f 1)))
    (point : Matrix.SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n → T 0)
    (hpoint : ∀ (a : Matrix.SpecialLinearGroup (Fin n) ℂ) y, point (a • y) = a • point y)
    (hpointε : ∀ y, ε' (point y) = 1)
    (he₀ : ∀ f : C(Splx 0, Matrix.SpecialLinearGroup (Fin n) ℂ),
      e 0 (single f 1) = point ((f (stdSimplex.vertex 0) :
        Matrix.SpecialLinearGroup (Fin n) ℂ) : _ ⧸ unipotentSubgroup n))
    (he₁ : ∀ k (f : C(Splx (k + 1), Matrix.SpecialLinearGroup (Fin n) ℂ)),
      (∀ s t, ((f s : Matrix.SpecialLinearGroup (Fin n) ℂ) : _ ⧸ unipotentSubgroup n) = f t) →
      e (k + 1) (single f 1) = 0)
    (V : T 3 →+ ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2))
    (hV : ∀ (a : Matrix.SpecialLinearGroup (Fin n) ℂ) t, V (a • t) = V t)
    (hVδ : ∀ t, V (δ 3 t) = 0)
    (hVe : ∀ z, V (e 3 z) = Gauge.chainCocycle n z)
    (ψ : ∀ k, (cosetTuples (G := Matrix.SpecialLinearGroup (Fin n) ℂ) (n := n)
      fun a => ⟨a, fun _ => rfl⟩).Simplex k → T k)
    (hψ : IsChainMap (G := Matrix.SpecialLinearGroup (Fin n) ℂ)
      (fun k x => (cosetTuples (G := Matrix.SpecialLinearGroup (Fin n) ℂ) (n := n)
        fun a => ⟨a, fun _ => rfl⟩).boundary k (single x 1)) δ ψ)
    (hψ₀ : ∀ y, ψ 0 ⟨fun _ => y, TupleSystem.single_mem _ y⟩ = point y)
    (η : (Fin 3 → Matrix.SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) →
      ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2))
    (hη : ∀ (a : Matrix.SpecialLinearGroup (Fin n) ℂ) y, η (a • y) = η y)
    (hR : ∀ x, V (ψ 3 x) = ExtendedBloch.regulatorHom (cosetClass x.1) +
      ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • η (x.1 ∘ i.succAbove)) :
    Gauge.IsFlatConnectionValue o d.rep
      (ExtendedBloch.regulatorHom (∑ t, ε t • simplexElement g hc hℓ t)) := by
  classical
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  have hgen := DecoratedRepresentation.isGeneric_of_hasCoordinates hc hco
  have hsign := fun f => HasSigns.partner_eq_neg_complementMap hord hε f
  -- a preliminary collar gives the boundary cosets, these a developing map
  obtain ⟨k₀, -⟩ := exists_collar_range_subset (M := M) isOpen_univ (subset_univ _)
  have hIS : ∀ k : Collar M, IsCollarSystem (k.ballSystem x₀)
      (Subtype.val : CuspCover x₀ → UniversalCover M x₀) cuspCone := fun k => k.isCollarSystem
  obtain ⟨D, hD, hDρ, hDB⟩ := d.exists_boundaryCoset (hIS k₀) fun w hw =>
    ⟨ConnectedComponents.mk ⟨w, hw⟩, (cuspCone_mk ⟨w, hw⟩).symm,
      k₀.eventually_mem_ball w hw⟩
  obtain ⟨U, A, F, hU, hBU, hA, hAU, hCCS, hF, hFloc, hFD, hprim⟩ :=
    Gauge.exists_developingMap (x₀ := x₀) d.rep D (fun p a c ha => hDρ p ⟨a, c⟩ ha)
      fun a b c γ hγ => hDB a b γ c (range_subset_iff.2 hγ)
  -- a point of an open tetrahedron and a collar off it
  obtain ⟨t₀⟩ : Nonempty τ := by
    obtain ⟨p, -⟩ := Quot.exists_rep (h.symm (Quot.mk _ x₀))
    exact ⟨p.1⟩
  set y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun _ => 1 / 4
  have hy₀ : y₀ ∈ openTetrahedron := fun i => by
    induction i using Fin.cases with
    | zero => simp [simplexPoint, y₀]; norm_num
    | succ i => simp [simplexPoint, y₀]
  set x := tetrahedronMap g (g.complementMap h hcone) t₀ y₀
  have hxB : x ∉ (𝓡∂ 3).boundary M := by
    show tetrahedronMap g (g.complementMap h hcone) t₀ y₀ ∉ _
    rw [tetrahedronMap_of_mem g _ (mem_domain_of_mem_openTetrahedron hy₀)]
    exact g.notMem_boundary_complementMap h hcone _
  obtain ⟨k, hk⟩ := exists_collar_range_subset (hU.sdiff isClosed_singleton)
    fun y hy => ⟨hBU hy, fun e => hxB ((mem_singleton_iff.1 e : y = x) ▸ hy)⟩
  have hkU : range k.toMap ⊆ U := hk.trans sdiff_subset
  have hnU : k.nhd ⊆ U := (image_subset_range _ _).trans hkU
  have hxk : x ∉ k.nhd := fun hx => (hk (image_subset_range _ _ hx)).2 rfl
  -- the relative fundamental chain
  obtain ⟨z, hzi, hzb, hzint, hzloc⟩ :=
    exists_relativeClass.{u, v} o k.isOpen_image k.boundary_subset_nhd
  have hlift : ∀ f : Manifold.SmoothSimplex (𝓡∂ 3) M 3,
      ∃ s : C(Splx 3, UniversalCover M x₀), ∀ t, (s t).proj = f.1 t := fun f =>
    UniversalCover.exists_lift_stdSimplex
      (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 3) M)
      ⟨f.1, f.continuous⟩
  choose s hs using hlift
  have hsB : ∀ f ∈ z.support, ∀ t, (s f t).proj ∉ (𝓡∂ 3).boundary M := fun f hf t hb => by
    rw [hs] at hb
    exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hzi f hf t) hb
  set zH : SChain (CuspCover x₀) 3 := ∑ f : z.support,
    single ⟨fun t => ⟨s f.1 t, hsB f.1 f.2 t⟩, (s f.1).continuous.subtype_mk _⟩ (z f.1) with hzH
  have hzproj : push (cuspCoverProj x₀) 3 zH = Manifold.toSChain 3 z := by
    conv_rhs => rw [← z.sum_single, Finsupp.sum, map_sum, ← Finset.sum_coe_sort]
    rw [hzH, map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [push_single]
    exact (congrArg (fun c : C(Splx 3, M) => single c (z f.1))
      (ContinuousMap.ext fun t => hs f.1 t)).trans Finsupp.mapDomain_single.symm
  -- the cosets at the cusps and the cells
  obtain ⟨v, -, hv, -⟩ := d.exists_ballCoset (hIS k)
  let ξ : ∀ t, Path.Homotopic.Quotient x₀ (g.complementMap h hcone (g.centre t)) := fun t =>
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _)
  let _ : MulAction (FundamentalGroup M x₀)
      (Matrix.SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) := MulAction.compHom _ d.rep
  obtain ⟨hvρ, cells, hcell, hglue, hcells⟩ := d.exists_tupleCells hord (hIS k) v hv ξ
  let Q := cosetTuples (G := FundamentalGroup M x₀) (n := n) fun p => ⟨d.rep p, fun _ => rfl⟩
  let _ : MulAction (FundamentalGroup M x₀) (Matrix.SpecialLinearGroup (Fin n) ℂ) :=
    MulAction.compHom _ d.rep
  have : ContinuousConstSMul (FundamentalGroup M x₀) (Matrix.SpecialLinearGroup (Fin n) ℂ) :=
    ⟨fun p => continuous_const_mul (d.rep p)⟩
  let _ : ∀ k, DistribMulAction (FundamentalGroup M x₀) (T k) := fun k =>
    DistribMulAction.compHom (T k) d.rep
  have hball : ∀ q, ∀ w ∈ (k.ballSystem x₀).ball q,
      ((F w.1 : Matrix.SpecialLinearGroup (Fin n) ℂ) : _ ⧸ unipotentSubgroup n) = v q :=
    fun q w hw => DecoratedRepresentation.mk_eq_ballCoset (hIS k) hv hD hFloc hFD
      (k.exists_joinedIn_beside hkU hw)
  have key := (k.ballSystem x₀).tupleCycle_eq_value_push (cuspProj x₀) Q
    eq_one_of_smul_eq_cuspCover isCoveringMap_cuspProj cuspProj_surjective cuspProj_eq_iff
    v hvρ (F.comp ⟨Subtype.val, continuous_subtype_val⟩) (fun p w => hF p w.1)
    (fun a => ((a : Matrix.SpecialLinearGroup (Fin n) ℂ) : _ ⧸ unipotentSubgroup n))
    hball (fun k p => hδ k (d.rep p)) hexact hexact₀ e (fun k p => he k (d.rep p)) hed
    point (fun p => hpoint (d.rep p)) hpointε he₀ he₁ ψ
    ⟨fun k p x => hψ.equivariant k (d.rep p) x, hψ.comm⟩ hψ₀ V (fun p => hV (d.rep p)) hVδ
    (fun x => ExtendedBloch.regulatorHom (cosetClass x)) η (fun p => hη (d.rep p)) hR
    cells (fun t => d.coset t (ξ t)) ε g.partner
    (fun t => hcell Q t (DecoratedRepresentation.cosetTuples_mem_of_isGeneric hgen t _))
    g.partner_partner hsign hglue zH fun W hWe hWb hW0 => ?hz
  case hz =>
    obtain ⟨b, r, hbr, hr⟩ := hzloc g h hcone ε hε t₀ y₀ hy₀ hxk
    refine k.eq_value_of_local cells ε zH (hzproj.symm ▸ hzb) hxB hxk ⟨b, r, ?_, hr⟩ W hWe hWb hW0
    rw [hzproj, ← hbr]
    refine congrArg _ (Finset.sum_congr rfl fun t _ => congrArg (single · (ε t)) ?_)
    ext u
    exact hcells t u
  rw [d.sum_zsmul_simplexElement hn hord ε hsign hc hco hℓ ξ, map_sum]
  simp only [map_zsmul]
  rw [key, hVe]
  have hpush : push (F.comp ⟨Subtype.val, continuous_subtype_val⟩) 3 zH =
      z.sum fun f m => single (F.comp (s f)) m := by
    rw [hzH, map_sum]
    refine Eq.trans ?_ (Finset.sum_coe_sort z.support fun f => single (F.comp (s f)) (z f))
    exact Finset.sum_congr rfl fun f _ => push_single _ _ _
  have hcub : ∀ y ∈ k.nhd, A.cubicFormOf (Gauge.traceCLM n) y = 0 := fun y hy =>
    Gauge.cubicFormOf_eq_zero_of_strictUpper (hAU y (hnU hy))
  rw [hpush, Gauge.chainCocycle_developedChain d.rep F hF hprim
    (fun τ' hτ' => Gauge.exists_coset_of_isLocallyConstant F hFloc τ' fun t => hnU (hτ' t))
    z hzb s fun f _ => hs f, ← hzint n A hcub, ← hA.cheegerChernSimons_eq o]
  exact hCCS o

end Ptolemy

end
