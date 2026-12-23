import Mathlib.Algebra.EuclideanDomain.Defs
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.CellDimension
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.CellSlice
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.IntersectionCohomologyInvariant

/-!
# The trace of a Schubert cell on the big-cell chart

In the orbit and slice coordinates `z`, `σ` of the big-cell chart at `t^ν` the closure of the cell
of `ν` is `σ = 0`.  The boundary of the cell is closed, kept by the jets and misses the centre; its
ideal on `σ = 0` is kept by the derivatives along `z`, so is zero or the unit ideal, hence the
unit ideal.  So the chart lies off the boundary and meets the cell in `σ = 0`.

## Main results

* `LanglandsSatake.eq_bot_or_eq_top_of_pderiv_mem`: ideals kept by all partial derivatives.
* `LanglandsSatake.disjoint_of_slice`: a kept closed set off the centre misses the chart.
* `LanglandsSatake.exists_cellChartTrace`: the coordinates and the trace of the cell.
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands
  SatakePackage.ClassicalLanglands MvPolynomial SatakePackage.MvPolynomial Topology

open LanglandsStatement LanglandsStatement.MatrixRealisation
  SatakePackage.LanglandsStatement.MatrixRealisation

namespace SatakePackage.LanglandsSatake

open SatakePackage

/-- In characteristic zero an ideal of polynomials kept by all partial derivatives is zero or the
unit ideal. -/
theorem eq_bot_or_eq_top_of_pderiv_mem {k : Type*} [Field k] [CharZero k] {α : Type*}
    {I : Ideal (MvPolynomial α k)} (hI : ∀ a, ∀ f ∈ I, pderiv a f ∈ I) : I = ⊥ ∨ I = ⊤ := by
  classical
  refine or_iff_not_imp_left.2 fun hne => ?_
  obtain ⟨f, hfI, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  suffices h : ∀ n, ∀ f ∈ I, f ≠ 0 → f.totalDegree ≤ n → I = ⊤ from h _ f hfI hf0 le_rfl
  intro n
  induction n with
  | zero =>
    intro f hfI hf0 hn
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hn)] at hfI hf0
    refine Ideal.eq_top_of_isUnit_mem I hfI ((isUnit_iff_ne_zero.2 fun h => hf0 ?_).map C)
    rw [h, map_zero]
  | succ n ih =>
    intro f hfI hf0 hn
    by_cases h0 : ∀ m ∈ f.support, m = 0
    · refine ih f hfI hf0 (Finset.sup_le fun m hm => ?_)
      simp [h0 m hm]
    push Not at h0
    obtain ⟨m, hm, hm0⟩ := h0
    obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.2 hm0
    have hma : m a ≠ 0 := Finsupp.mem_support_iff.1 ha
    have hm' : m - Finsupp.single a 1 + Finsupp.single a 1 = m :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hma))
    refine ih (pderiv a f) (hI a f hfI) (fun h => ?_) (Finset.sup_le fun q hq => ?_)
    · have := congrArg (coeff (m - Finsupp.single a 1)) h
      rw [coeff_pderiv, hm', coeff_zero] at this
      exact (mul_eq_zero.1 this).elim (mem_support_iff.1 hm) (Nat.cast_add_one_ne_zero _)
    · rw [mem_support_iff, coeff_pderiv] at hq
      have hle := Finset.le_sup (s := f.support) (f := fun m => m.sum fun _ e => e)
        (mem_support_iff.2 (left_ne_zero_of_mul hq))
      have := hle.trans hn
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl] at this
      omega

section Slice

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens} (hU : IsAffineOpen U) {d p : ℕ}
  (e : MvPolynomial (Fin d ⊕ Fin p) k ≃ₐ[k] Γ(X.left, U)) {v : Fin d → vectorFields X U}
  (hvσ : ∀ a l, vectorFieldApply (v a) (e (MvPolynomial.X (Sum.inr l))) = 0)
  (hvz : ∀ a, vectorFieldApply (v a) (e (MvPolynomial.X (Sum.inl a))) = 1)
  (hvz' : ∀ a b, b < a → vectorFieldApply (v a) (e (MvPolynomial.X (Sum.inl b))) = 0)
  {C : Set X.left} (hC : IsClosed C)
  (htan : ∀ a f, (∀ (x) (hx : x ∈ U), x ∈ C → f ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) →
    ∀ (x) (hx : x ∈ U), x ∈ C → vectorFieldApply (v a) f ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal)
  (hσ : ∀ x ∈ U, x ∈ C → ∀ l, x ∉ X.left.basicOpen (e (MvPolynomial.X (Sum.inr l))))
  {x₀ : X.left} (hx₀ : x₀ ∈ U) (hx₀C : x₀ ∉ C)
  (hx₀σ : ∀ l, x₀ ∉ X.left.basicOpen (e (MvPolynomial.X (Sum.inr l))))

include hU hvσ hvz hvz' hC htan hσ hx₀ hx₀C hx₀σ in
/-- **A closed set kept by the fields, inside `σ = 0` and off a point of it, misses the chart.** -/
theorem disjoint_of_slice : Disjoint C (U : Set X.left) := by
  let I : Ideal (MvPolynomial (Fin d ⊕ Fin p) k) :=
    ⨅ (x : X.left) (hx : x ∈ U) (_ : x ∈ C), (hU.primeIdealOf ⟨x, hx⟩).asIdeal.comap e
  have hmem : ∀ g, g ∈ I ↔
      ∀ (x) (hx : x ∈ U), x ∈ C → e g ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := fun g => by
    simp [I]
  let D : Fin d → Derivation k (MvPolynomial (Fin d ⊕ Fin p) k) (MvPolynomial (Fin d ⊕ Fin p) k) :=
    fun a => Derivation.mk'
      (e.symm.toLinearMap ∘ₗ (vectorFieldDerivation (v a)).toLinearMap ∘ₗ e.toLinearMap)
      fun p q => by simp [map_mul, smul_eq_mul]
  have hD : ∀ a g, e (D a g) = vectorFieldApply (v a) (e g) := fun a g =>
    e.apply_symm_apply _
  have hd : ∀ a, ∀ g ∈ I, pderiv (Sum.inl a) g ∈ I := fun a g hg =>
    pderiv_mem_of_derivation_mem (D := D)
      (fun a l => e.injective ((hD a _).trans ((hvσ a l).trans (map_zero e).symm)))
      (fun a => e.injective ((hD a _).trans ((hvz a).trans (map_one e).symm)))
      (fun a b h => e.injective ((hD a _).trans ((hvz' a b h).trans (map_zero e).symm)))
      (fun a g hg => (hmem _).2 fun x hx hxC => by
        rw [hD]
        exact htan a _ ((hmem g).1 hg) x hx hxC) a hg
  have hker : RingHom.ker (orbitEval k (Fin d) (Fin p)) ≤ I := by
    rw [ker_orbitEval, Ideal.span_le]
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    refine (hmem _).2 fun x hx hxC => ?_
    by_contra h
    exact hσ x hx hxC l ((Scheme.mem_basicOpen_iff_notMem_primeIdealOf hU ⟨x, hx⟩ _).2 h)
  rcases eq_bot_or_eq_top_of_pderiv_mem
      (I := I.comap (rename (R := k) (Sum.inl : Fin d → Fin d ⊕ Fin p)))
      (fun a f hf => by
        simp only [Ideal.mem_comap] at hf ⊢
        rw [← pderiv_rename Sum.inl_injective]
        exact hd a _ hf) with h | h
  · exfalso
    obtain ⟨g, hgC, hxg⟩ := hU.exists_basicOpen_le (V := ⟨Cᶜ, hC.isOpen_compl⟩) ⟨x₀, hx₀C⟩ hx₀
    obtain ⟨r, rfl⟩ := e.surjective g
    have hr : r ∈ I := (hmem r).2 fun x hx hxC => by
      by_contra h
      exact hgC ((Scheme.mem_basicOpen_iff_notMem_primeIdealOf hU ⟨x, hx⟩ _).2 h) hxC
    have hker' : r ∈ RingHom.ker (orbitEval k (Fin d) (Fin p)) := by
      have hsub : r - rename Sum.inl (orbitEval k (Fin d) (Fin p) r) ∈ I :=
        hker (by rw [RingHom.mem_ker, map_sub, orbitEval_rename, sub_self])
      have h0 := (sub_mem hr hsub)
      rw [sub_sub_cancel] at h0
      exact RingHom.mem_ker.2 ((Submodule.mem_bot _).1 (h ▸ Ideal.mem_comap.2 h0))
    rw [ker_orbitEval] at hker'
    have hp : e r ∈ (hU.primeIdealOf ⟨x₀, hx₀⟩).asIdeal := by
      refine (show Ideal.span (MvPolynomial.X '' Set.range (Sum.inr : Fin p → Fin d ⊕ Fin p)) ≤
        (hU.primeIdealOf ⟨x₀, hx₀⟩).asIdeal.comap e from Ideal.span_le.2 ?_) hker'
      rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
      by_contra h
      exact hx₀σ l ((Scheme.mem_basicOpen_iff_notMem_primeIdealOf hU ⟨x₀, hx₀⟩ _).2 h)
    exact (Scheme.mem_basicOpen_iff_notMem_primeIdealOf hU ⟨x₀, hx₀⟩ _).1 hxg hp
  · refine Set.disjoint_left.2 fun x hxC hx => ?_
    have h1 := (hmem _).1 (Ideal.mem_comap.1 (h ▸ Submodule.mem_top : (1 : MvPolynomial (Fin d) k) ∈
      I.comap (rename (R := k) (Sum.inl : Fin d → Fin d ⊕ Fin p)))) x hx hxC
    rw [map_one, map_one] at h1
    exact (hU.primeIdealOf ⟨x, hx⟩).isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)

end Slice

section Cell

attribute [local instance] zariskiTopologyPoints smooth_latticeAmbient isProper_latticeAmbient
  sectionsAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ} {ν : X →+ ℤ}

include hG

/-- The action and the projection pull the boundary of a cell back to the same set. -/
theorem preimage_ambientAction_boundary (hν : P.IsDominant ν) :
    (ρ.ambientAction N).left ⁻¹' (closure (ρ.schubertCell P N ν) \ ρ.schubertCell P N ν) =
      (ρ.ambientProjection N (JetAlgebra k H (2 * N))).left ⁻¹'
        (closure (ρ.schubertCell P N ν) \ ρ.schubertCell P N ν) := by
  have : Algebra.Smooth k H := hG.1
  have := ρ.smooth_ambientAction N
  have := ρ.smooth_ambientProjection N
  have h := ρ.preimage_ambientAction_schubertCell hG P (N := N) hν
  rw [Set.preimage_sdiff, Set.preimage_sdiff, h,
    (ρ.ambientAction N).left.isOpenMap.preimage_closure_eq_closure_preimage
      (ρ.ambientAction N).left.continuous,
    (ρ.ambientProjection N (JetAlgebra k H (2 * N))).left.isOpenMap
      |>.preimage_closure_eq_closure_preimage
        (ρ.ambientProjection N (JetAlgebra k H (2 * N))).left.continuous, h]

/-- **The trace of a cell on its chart**: in coordinates `z_1, …, z_d`, `σ_1, …, σ_p` of the
big-cell chart at `t^ν`, centred at `t^ν`, the closure of the cell of `ν` meets the chart in the
cell itself, which there is the set `σ = 0`, and `t^ν` lies in the cell. -/
theorem exists_cellChartTrace (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j))
    (hν : P.IsDominant ν) (hb : ρ.IsBounded N (P.loopPoint ν)) :
    ∃ (d p : ℕ) (c : CoordinateSystem k Γ((ρ.latticeAmbient N k).left, cellOpen F ν N)
        (Fin d ⊕ Fin p)),
      (d : ℤ) = ν P.twoRho ∧
      Function.Bijective
        (MvPolynomial.aeval c.coord : MvPolynomial (Fin d ⊕ Fin p) k →ₐ[k] _) ∧
      ρ.loopClosedPoint N (P.loopPoint ν) ∈ ρ.schubertCell P N ν ∧
      (∀ i, ρ.loopClosedPoint N (P.loopPoint ν) ∉
        (ρ.latticeAmbient N k).left.basicOpen (c.coord i)) ∧
      (cellOpen F ν N : Set (ρ.latticeAmbient N k).left) ⊆ coborder (ρ.schubertCell P N ν) ∧
      closure (ρ.schubertCell P N ν) ∩ cellOpen F ν N = ρ.schubertCell P N ν ∩ cellOpen F ν N ∧
      (∀ x ∈ cellOpen F ν N, x ∈ ρ.schubertCell P N ν ↔
        ∀ i ∈ Set.range (Sum.inr : Fin p → Fin d ⊕ Fin p),
          x ∉ (ρ.latticeAmbient N k).left.basicOpen (c.coord i)) ∧
      IsIrreducible (ρ.schubertCell P N ν ∩ cellOpen F ν N) := zeta% clean% by
  have : Algebra.Smooth k H := hG.1
  refine (exists_slice_cellFields F ν N hG hν hb).elim fun d h => h.elim fun p h => h.elim
    fun e h => h.elim fun v h => ?_
  obtain ⟨hd, horigin, hvσ, hvz, hvz', -, -, htanY⟩ := h
  have htan := htanY _ (ρ.preimage_ambientAction_schubertCell hG P hν)
  have hx₀ : ρ.loopClosedPoint N (P.loopPoint ν) ∈ ρ.schubertCell P N ν :=
    ((ρ.schubertCell_inter_closedPoints hG P hν).superset ⟨_, ⟨hb, 1, by simp⟩, rfl⟩).1
  have hU₀ := loopClosedPoint_mem_cellOpen F ν hb
  have hirr := ρ.isIrreducible_schubertCell hG P hν hb
  have hcl : closure (ρ.schubertCell P N ν) = ρ.schubertVariety P N ν := by
    refine subset_antisymm (closure_minimal Set.sdiff_subset isClosed_closure) (closure_mono ?_)
    rintro _ ⟨g, hg, rfl⟩
    exact ((ρ.schubertCell_inter_closedPoints hG P hν).superset ⟨g, hg, rfl⟩).1
  have hdim : topologicalKrullDim ↥(closure (ρ.schubertCell P N ν)) ≤ (d : ℕ) := by
    rw [hcl]
    exact ρ.topologicalKrullDim_schubertVariety_le hG P hν
      ((ρ.schubertPoints_nonempty_iff P).2 hb) hd
  have hiff := fun {x} (hx : x ∈ cellOpen F ν N) =>
    Semipurity.mem_closure_iff_of_slice (isAffineOpen_cellOpen F ν N) e hvσ hvz hvz' htan hU₀ hx₀
      horigin hirr hdim hx
  have hloc := ρ.isLocallyClosed_schubertCell P (N := N) ν
  have hdisj : Disjoint (closure (ρ.schubertCell P N ν) \ ρ.schubertCell P N ν)
      (cellOpen F ν N : Set (ρ.latticeAmbient N k).left) := by
    refine disjoint_of_slice (isAffineOpen_cellOpen F ν N) e hvσ hvz hvz' ?_
      (htanY _ (preimage_ambientAction_boundary hG P ρ hν)) (fun x hx hxC => (hiff hx).1 hxC.1)
      hU₀ (fun h => h.2 hx₀) fun l => horigin _
    have hopen := hloc.isOpen_coborder
    rw [coborder] at hopen
    exact ⟨hopen⟩
  have heq : closure (ρ.schubertCell P N ν) ∩ cellOpen F ν N =
      ρ.schubertCell P N ν ∩ cellOpen F ν N :=
    subset_antisymm (fun x hx => ⟨by_contra fun h => Set.disjoint_left.1 hdisj ⟨hx.1, h⟩ hx.2,
      hx.2⟩) (Set.inter_subset_inter_left _ subset_closure)
  refine ⟨d, p, CoordinateSystem.ofMvPolynomial e, hd,
    CoordinateSystem.bijective_aeval_ofMvPolynomial e, hx₀, horigin,
    fun x hx hx' => Set.disjoint_left.1 hdisj hx' hx, heq, fun x hx => ?_,
    ⟨⟨_, hx₀, hU₀⟩, fun u v hu hv => ?_⟩⟩
  · constructor
    · rintro hxc _ ⟨l, rfl⟩
      exact (hiff hx).1 (subset_closure hxc) l
    · intro h
      exact (heq.subset ⟨(hiff hx).2 fun l => h _ ⟨l, rfl⟩, hx⟩).1
  rintro ⟨a, ⟨ha, haU⟩, hau⟩ ⟨b, ⟨hb', hbU⟩, hbv⟩
  obtain ⟨z, hz, ⟨hzu, hzU⟩, hzv, -⟩ := hirr.2 _ _ (hu.inter (cellOpen F ν N).2)
    (hv.inter (cellOpen F ν N).2) ⟨a, ha, hau, haU⟩ ⟨b, hb', hbv, hbU⟩
  exact ⟨z, ⟨hz, hzU⟩, hzu, hzv⟩

end Cell

end SatakePackage.LanglandsSatake
