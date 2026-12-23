/-
Exact forms of degree three on the square of a manifold without first cohomology.
-/
import Canon.Lemmas.Manifold.Propagator.Cech
import Canon.Lemmas.Manifold.Propagator.ConvexCover
import Canon.Lemmas.Manifold.Propagator.Retraction

/-!
# Exactness on the square of a manifold

Let closed one-forms on the compact connected manifold `M` be exact and let `a` be a point.  A
closed three-form on `M × M` that pulls back to zero on `M × {a}` and on `{a} × M` is exact: on
the products of `M` with the members of a good cover it is exact because its slices are, the
two-dimensional classes that appear form a cocycle of degree one with values in the second
cohomology of `M`, which is a coboundary, and the constants left on the quadruples are a
coboundary by restriction to `{a} × M`.

## Main results

* `Manifold.exists_extDeriv_eq_sub_slice`: closed forms on a product with a contractible set.
* `Manifold.exists_extDeriv_eq_prod`: the exactness.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Slice

variable {k : ℕ} {U : Set M} {q q' : M}

/-- The slice inclusions are smooth. -/
theorem contMDiff_mk_right (q : M) : ContMDiff I (I.prod I) ∞ (fun x : M => (x, q)) :=
  contMDiff_id.prodMk contMDiff_const

/-- The inclusion of a vertical slice is smooth. -/
theorem contMDiff_mk_left (a : M) : ContMDiff I (I.prod I) ∞ (fun y : M => (a, y)) :=
  contMDiff_const.prodMk contMDiff_id

/-- A slice of a form pulled back from the first factor is the form. -/
theorem pullback_mk_right_pullback_fst (ν : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (q : M) :
    pullback I (I.prod I) (fun x : M => (x, q)) (pullback (I.prod I) I Prod.fst ν) = ν := by
  rw [← pullback_comp mdifferentiable_fst ((contMDiff_mk_right q).mdifferentiable (by simp))]
  exact pullback_id ν

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [I.Boundaryless]
  {ν : (p : M × M) → TangentSpace (I.prod I) p [⋀^Fin (k + 1)]→L[ℝ] ℝ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The slices at points of `U` of a form smooth over `U` are smooth. -/
theorem IsSmoothFormOn.slice {k : ℕ} {ν : (p : M × M) → TangentSpace (I.prod I) p [⋀^Fin k]→L[ℝ] ℝ}
    (hν : IsSmoothFormOn (I.prod I) (univ ×ˢ U) ν) (hq : q ∈ U) :
    IsSmoothForm I (Manifold.pullback I (I.prod I) (fun x : M => (x, q)) ν) :=
  (hν.pullback isOpen_univ (fun x _ => contMDiff_mk_right q x)
    fun x _ => ⟨mem_univ x, hq⟩).isSmoothForm

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The slices at points of `U` of a form closed over `U` are closed. -/
theorem extDeriv_slice {k : ℕ} {ν : (p : M × M) → TangentSpace (I.prod I) p [⋀^Fin k]→L[ℝ] ℝ}
    (hν : IsSmoothFormOn (I.prod I) (univ ×ˢ U) ν)
    (hd : ∀ p ∈ univ ×ˢ U, extDeriv (I.prod I) ν p = 0) (hq : q ∈ U) :
    extDeriv I (Manifold.pullback I (I.prod I) (fun x : M => (x, q)) ν) = 0 := funext fun x => by
  rw [hν.extDeriv_pullback isOpen_univ (fun x _ => contMDiff_mk_right q x)
    (fun y _ => (⟨mem_univ y, hq⟩ : (y, q) ∈ univ ×ˢ U)) (mem_univ x)]
  ext v
  rw [pullback_apply, hd _ ⟨mem_univ x, hq⟩]
  rfl

/-- **A closed form on the product with a contractible open set differs from the pull-back of
one of its slices by an exact form.** -/
theorem exists_extDeriv_eq_sub_slice (hU : IsOpen U) (hc : ContractsToPoints I U) (hq : q ∈ U)
    (hν : IsSmoothFormOn (I.prod I) (univ ×ˢ U) ν)
    (hd : ∀ p ∈ univ ×ˢ U, extDeriv (I.prod I) ν p = 0) :
    ∃ ζ, IsSmoothFormOn (I.prod I) (univ ×ˢ U) ζ ∧ ∀ p ∈ univ ×ˢ U, extDeriv (I.prod I) ζ p =
      ν p - pullback (I.prod I) I Prod.fst (pullback I (I.prod I) (fun x : M => (x, q)) ν) p := by
  obtain ⟨G, hG, h1, h0⟩ := hc q hq
  have hO : IsOpen (univ ×ˢ U : Set (M × M)) := isOpen_univ.prod hU
  obtain ⟨ζ, hζ, hζd⟩ := exists_extDeriv_eq_sub_pullback (I := I.prod I)
    (G := fun p : (M × M) × ℝ => (p.1.1, G (p.1.2, p.2))) hO (fun p hp t =>
      ⟨⟨mem_univ _, (hG _ hp.2 t).1⟩,
        (contMDiffAt_fst.comp _ contMDiffAt_fst).prodMk
          (ContMDiffAt.comp (g := G) (p, t) (hG _ hp.2 t).2
            ((contMDiffAt_snd.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd))⟩)
    (fun p hp => Prod.ext rfl (h1 _ hp.2)) hν hd
  refine ⟨ζ, hζ, fun p hp => ?_⟩
  rw [hζd p hp]
  congr 1
  rw [← pullback_comp ((contMDiff_mk_right q).mdifferentiable (by simp)) mdifferentiable_fst]
  have hh : (fun y : M × M => (y.1, G (y.2, (0 : ℝ)))) =ᶠ[𝓝 p]
      (fun x : M => (x, q)) ∘ Prod.fst :=
    eventually_of_mem (hO.mem_nhds hp) fun y hy => Prod.ext rfl (h0 _ hy.2)
  ext v
  rw [pullback_apply, pullback_apply, hh.mfderiv_eq]
  exact congrArg (fun z => ν z _) hh.self_of_nhds

/-- The slices of a closed form at two points of a contractible open set are cohomologous. -/
theorem exists_extDeriv_eq_slice_sub (hU : IsOpen U) (hc : ContractsToPoints I U) (hq : q ∈ U)
    (hq' : q' ∈ U) (hν : IsSmoothFormOn (I.prod I) (univ ×ˢ U) ν)
    (hd : ∀ p ∈ univ ×ˢ U, extDeriv (I.prod I) ν p = 0) :
    ∃ ξ, IsSmoothForm I ξ ∧ extDeriv I ξ = pullback I (I.prod I) (fun x : M => (x, q')) ν -
      pullback I (I.prod I) (fun x : M => (x, q)) ν := by
  obtain ⟨ζ, hζ, hζd⟩ := exists_extDeriv_eq_sub_slice hU hc hq hν hd
  refine ⟨pullback I (I.prod I) (fun x : M => (x, q')) ζ, hζ.slice hq', funext fun x => ?_⟩
  rw [hζ.extDeriv_pullback isOpen_univ (fun x _ => contMDiff_mk_right q' x)
    (fun y _ => (⟨mem_univ y, hq'⟩ : (y, q') ∈ univ ×ˢ U)) (mem_univ x), Pi.sub_apply]
  conv_rhs => arg 2; rw [← pullback_mk_right_pullback_fst
    (pullback I (I.prod I) (fun x : M => (x, q)) ν) q']
  ext v
  rw [pullback_apply, hζd _ ⟨mem_univ x, hq'⟩]
  rfl

/-- A closed form on the product with a contractible open set is exact there if its slices at
the points of the set are exact. -/
theorem exists_extDeriv_eq_of_slices (hU : IsOpen U) (hc : ContractsToPoints I U)
    (hν : IsSmoothFormOn (I.prod I) (univ ×ˢ U) ν)
    (hd : ∀ p ∈ univ ×ˢ U, extDeriv (I.prod I) ν p = 0)
    (hs : ∀ q ∈ U, ∃ ξ, IsSmoothForm I ξ ∧
      extDeriv I ξ = pullback I (I.prod I) (fun x : M => (x, q)) ν) :
    ∃ ζ, IsSmoothFormOn (I.prod I) (univ ×ˢ U) ζ ∧
      ∀ p ∈ univ ×ˢ U, extDeriv (I.prod I) ζ p = ν p := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · exact ⟨0, isSmoothFormOn_zero, fun p hp => hp.2.elim⟩
  obtain ⟨ζ, hζ, hζd⟩ := exists_extDeriv_eq_sub_slice hU hc hq hν hd
  obtain ⟨ξ, hξ, hξd⟩ := hs q hq
  have hξ' := (hξ.pullback (contMDiff_fst (I := I) (J := I) (M := M) (N := M))).isSmoothFormOn
    (univ ×ˢ U)
  refine ⟨ζ + pullback (I.prod I) I Prod.fst ξ, hζ.add hξ', fun p hp => ?_⟩
  rw [hζ.extDeriv_add hξ' hp, hζd p hp, extDeriv_pullback hξ contMDiff_fst, hξd, sub_add_cancel]

end Slice

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [CompactSpace M]
  [ConnectedSpace M]

/-- Closed forms on the square whose slice at one point vanishes have exact slices at every
point. -/
theorem exists_extDeriv_eq_slice (a : M) {m : ℕ}
    {T : (p : M × M) → TangentSpace (I.prod I) p [⋀^Fin (m + 1)]→L[ℝ] ℝ}
    (hT : IsSmoothForm (I.prod I) T) (hTd : extDeriv (I.prod I) T = 0)
    (hTa : pullback I (I.prod I) (fun x : M => (x, a)) T = 0) (q : M) :
    ∃ ξ, IsSmoothForm I ξ ∧ extDeriv I ξ = pullback I (I.prod I) (fun x : M => (x, q)) T := by
  obtain ⟨N, U, hUo, hcov, hgood⟩ := exists_contractsToPoints_cover I M
  have hU : ∀ i, ContractsToPoints I (U i) := fun i => by
    simpa using hgood {i} (Finset.singleton_nonempty i)
  let S := {q : M | ∃ ξ, IsSmoothForm I ξ ∧
    extDeriv I ξ = pullback I (I.prod I) (fun x : M => (x, q)) T}
  have hstep : ∀ i, ∀ z ∈ U i, ∀ z' ∈ U i, z ∈ S → z' ∈ S := by
    rintro i z hz z' hz' ⟨ξ, hξ, hξd⟩
    obtain ⟨ξ', hξ', hξd'⟩ := exists_extDeriv_eq_slice_sub (hUo i) (hU i) hz hz'
      (hT.isSmoothFormOn _) fun p _ => congrFun hTd p
    exact ⟨ξ' + ξ, hξ'.add hξ, by rw [extDeriv_add hξ' hξ, hξd', hξd, sub_add_cancel]⟩
  have hclopen : IsClopen S := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_),
      isOpen_iff_mem_nhds.2 fun z hz => ?_⟩ <;> obtain ⟨i, hi⟩ := hcov z
    · exact mem_of_superset ((hUo i).mem_nhds hi) fun z' hz' h => hz (hstep i z' hz' z hi h)
    · exact mem_of_superset ((hUo i).mem_nhds hi) fun z' hz' => hstep i z hi z' hz' hz
  have ha : a ∈ S := ⟨0, isSmoothForm_zero, by
    rw [hTa, ← zero_smul ℝ (0 : (x : M) → TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ), extDeriv_smul,
      zero_smul]⟩
  exact (Set.eq_univ_iff_forall.1 (hclopen.eq_univ ⟨a, ha⟩) q :)

/-- **Exactness on the square**: when closed one-forms on `M` are exact, a closed three-form on
`M × M` that pulls back to zero on `M × {a}` and on `{a} × M` is exact. -/
theorem exists_extDeriv_eq_prod (a : M)
    (hH1 : ∀ ν : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothForm I ν →
      extDeriv I ν = 0 → ∃ g, IsSmoothForm I g ∧ extDeriv I g = ν)
    {T : (p : M × M) → TangentSpace (I.prod I) p [⋀^Fin 3]→L[ℝ] ℝ}
    (hT : IsSmoothForm (I.prod I) T) (hTd : extDeriv (I.prod I) T = 0)
    (hTr : pullback I (I.prod I) (fun x : M => (x, a)) T = 0)
    (hTl : pullback I (I.prod I) (fun y : M => (a, y)) T = 0) :
    ∃ β, IsSmoothForm (I.prod I) β ∧ extDeriv (I.prod I) β = T := by
  classical
  obtain ⟨N, U, hUo, hcov, hgood⟩ := exists_contractsToPoints_cover I M
  have g1 : ∀ i, ContractsToPoints I (U i) := fun i => by
    simpa using hgood {i} (Finset.singleton_nonempty i)
  have g2 : ∀ i j, ContractsToPoints I (U i ∩ U j) := fun i j => by
    simpa [Finset.set_biInter_insert] using hgood {i, j} (Finset.insert_nonempty ..)
  have g3 : ∀ i j l, ContractsToPoints I (U i ∩ U j ∩ U l) := fun i j l => by
    simpa [Finset.set_biInter_insert, inter_assoc] using hgood {i, j, l} (Finset.insert_nonempty ..)
  have g4 : ∀ i j l m, ContractsToPoints I (U i ∩ U j ∩ U l ∩ U m) := fun i j l m => by
    simpa [Finset.set_biInter_insert, inter_assoc] using
      hgood {i, j, l, m} (Finset.insert_nonempty ..)
  have o2 := fun i j => (hUo i).inter (hUo j)
  have o3 := fun i j l => (o2 i j).inter (hUo l)
  -- primitives on the products with the members
  choose θ hθ hθd using fun i => exists_extDeriv_eq_of_slices (hUo i) (g1 i) (hT.isSmoothFormOn _)
    (fun p _ => congrFun hTd p) fun q _ => exists_extDeriv_eq_slice a hT hTd hTr q
  have hθ2 : ∀ i j, IsSmoothFormOn (I.prod I) (univ ×ˢ (U i ∩ U j)) (θ j - θ i) := fun i j =>
    ((hθ j).mono fun p hp => ⟨hp.1, hp.2.2⟩).sub ((hθ i).mono fun p hp => ⟨hp.1, hp.2.1⟩)
  have hθ2d : ∀ i j, ∀ p ∈ univ ×ˢ (U i ∩ U j), extDeriv (I.prod I) (θ j - θ i) p = 0 := by
    intro i j p hp
    rw [((hθ j).mono fun p hp => ⟨hp.1, hp.2.2⟩ : IsSmoothFormOn (I.prod I)
        (univ ×ˢ (U i ∩ U j)) (θ j)).extDeriv_sub ((hθ i).mono fun p hp => ⟨hp.1, hp.2.1⟩) hp,
      hθd j p ⟨hp.1, hp.2.2⟩, hθd i p ⟨hp.1, hp.2.1⟩, sub_self]
  -- the classes of their differences
  let Z := {ν : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ // IsSmoothForm I ν ∧ extDeriv I ν = 0}
  let cl : Z → deRhamCohomology I M 2 := fun ν => Submodule.Quotient.mk
    ⟨⟨ν.1, ν.2.1⟩, LinearMap.mem_ker.2 ν.2.2⟩
  have hcl : ∀ ν ν' : Z, cl ν = cl ν' ↔ ∃ ξ, IsSmoothForm I ξ ∧ extDeriv I ξ = ν.1 - ν'.1 := by
    intro ν ν'
    refine (Submodule.Quotient.eq _).trans ⟨?_, ?_⟩
    · rintro ⟨ξ, hξ⟩
      exact ⟨ξ.1, ξ.2, hξ⟩
    · rintro ⟨ξ, hξ, hξd⟩
      exact ⟨⟨ξ, hξ⟩, hξd⟩
  let D : ∀ i j q, q ∈ U i ∩ U j → Z := fun i j q hq =>
    ⟨pullback I (I.prod I) (fun x : M => (x, q)) (θ j - θ i), (hθ2 i j).slice hq,
      extDeriv_slice (hθ2 i j) (hθ2d i j) hq⟩
  let c : Fin N → Fin N → deRhamCohomology I M 2 := fun i j =>
    if h : (U i ∩ U j).Nonempty then cl (D i j h.some h.some_mem) else 0
  have hcD : ∀ i j q (hq : q ∈ U i ∩ U j), c i j = cl (D i j q hq) := fun i j q hq => by
    have h : (U i ∩ U j).Nonempty := ⟨q, hq⟩
    show (if h : _ then _ else _) = _
    rw [dif_pos h]
    exact (hcl _ _).2 (exists_extDeriv_eq_slice_sub (o2 i j) (g2 i j) hq h.some_mem
      (hθ2 i j) (hθ2d i j))
  obtain ⟨l, hl⟩ := exists_sub_eq_of_cocycle_module (fun i j => (U i ∩ U j).Nonempty)
    (fun i j m => (U i ∩ U j ∩ U m).Nonempty)
    (fun c hc => exists_sub_eq_of_cocycle hUo hcov (fun i => (g1 i).isPreconnected) hH1 c hc)
    c (fun i j m hx => by
      obtain ⟨q, ⟨hi, hj⟩, hm⟩ := hx
      rw [hcD i m q ⟨hi, hm⟩, hcD i j q ⟨hi, hj⟩, hcD j m q ⟨hj, hm⟩]
      refine ((congrArg Submodule.Quotient.mk (Subtype.ext (Subtype.ext ?_))).trans
        (Submodule.Quotient.mk_add _ (x := _) (y := _)))
      simp only [D, pullback_sub, Submodule.coe_add]
      abel)
  choose Λ hΛ using fun i => Submodule.Quotient.mk_surjective _ (l i)
  let L : Fin N → (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ := fun i => (Λ i).1.1
  have hL : ∀ i, IsSmoothForm I (L i) := fun i => (Λ i).1.2
  have hLd : ∀ i, extDeriv I (L i) = 0 := fun i => LinearMap.mem_ker.1 (Λ i).2
  -- primitives whose differences have exact slices
  set θ' := fun i => θ i - pullback (I.prod I) I Prod.fst (L i) with hθ'def
  have hpL : ∀ (i : Fin N) (W : Set (M × M)), IsSmoothFormOn (I.prod I) W
      (pullback (I.prod I) I Prod.fst (L i)) :=
    fun i W => ((hL i).pullback contMDiff_fst).isSmoothFormOn W
  have hθ' : ∀ i, IsSmoothFormOn (I.prod I) (univ ×ˢ U i) (θ' i) := fun i => (hθ i).sub (hpL i _)
  have hθ'd : ∀ i, ∀ p ∈ univ ×ˢ U i, extDeriv (I.prod I) (θ' i) p = T p := fun i p hp => by
    simp only [hθ'def]
    rw [(hθ i).extDeriv_sub (hpL i _) hp, hθd i p hp, extDeriv_pullback (hL i) contMDiff_fst,
      hLd, pullback_zero, Pi.zero_apply, sub_zero]
  have hθ'2 : ∀ i j, IsSmoothFormOn (I.prod I) (univ ×ˢ (U i ∩ U j)) (θ' j - θ' i) := fun i j =>
    ((hθ' j).mono fun p hp => ⟨hp.1, hp.2.2⟩).sub ((hθ' i).mono fun p hp => ⟨hp.1, hp.2.1⟩)
  have hexφ : ∀ i j, ∃ ζ, IsSmoothFormOn (I.prod I) (univ ×ˢ (U i ∩ U j)) ζ ∧
      ∀ p ∈ univ ×ˢ (U i ∩ U j), extDeriv (I.prod I) ζ p = (θ' j - θ' i) p := by
    intro i j
    refine exists_extDeriv_eq_of_slices (o2 i j) (g2 i j) (hθ'2 i j) (fun p hp => ?_)
      fun q hq => ?_
    · rw [((hθ' j).mono fun p hp => ⟨hp.1, hp.2.2⟩ : IsSmoothFormOn (I.prod I)
          (univ ×ˢ (U i ∩ U j)) (θ' j)).extDeriv_sub ((hθ' i).mono fun p hp => ⟨hp.1, hp.2.1⟩) hp,
        hθ'd j p ⟨hp.1, hp.2.2⟩, hθ'd i p ⟨hp.1, hp.2.1⟩, sub_self]
    · have h := hl i j ⟨q, hq⟩
      rw [hcD i j q hq, ← hΛ i, ← hΛ j] at h
      obtain ⟨ξ, hξ, hξd⟩ := (hcl _ ⟨L j - L i, (hL j).sub (hL i), LinearMap.mem_ker.1
        (Submodule.sub_mem _ (Λ j).2 (Λ i).2)⟩).1 (h.trans (Submodule.Quotient.mk_sub _).symm)
      refine ⟨ξ, hξ, hξd.trans ?_⟩
      simp only [D, hθ'def, pullback_sub, pullback_mk_right_pullback_fst]
      abel
  choose φ hφ hφd using hexφ
  -- primitives on the triples
  set δφ := fun i j m => φ j m - φ i m + φ i j with hδφdef
  have hφ3 : ∀ i j m, IsSmoothFormOn (I.prod I) (univ ×ˢ (U i ∩ U j ∩ U m)) (φ j m) ∧
      IsSmoothFormOn (I.prod I) (univ ×ˢ (U i ∩ U j ∩ U m)) (φ i m) ∧
      IsSmoothFormOn (I.prod I) (univ ×ˢ (U i ∩ U j ∩ U m)) (φ i j) := fun i j m =>
    ⟨(hφ j m).mono fun p hp => ⟨hp.1, hp.2.1.2, hp.2.2⟩,
      (hφ i m).mono fun p hp => ⟨hp.1, hp.2.1.1, hp.2.2⟩,
      (hφ i j).mono fun p hp => ⟨hp.1, hp.2.1⟩⟩
  have hexf : ∀ i j m, ∃ ζ, IsSmoothFormOn (I.prod I) (univ ×ˢ (U i ∩ U j ∩ U m)) ζ ∧
      ∀ p ∈ univ ×ˢ (U i ∩ U j ∩ U m), extDeriv (I.prod I) ζ p = δφ i j m p := by
    intro i j m
    obtain ⟨ha, hb, hc⟩ := hφ3 i j m
    have hs := (ha.sub hb).add hc
    have hd : ∀ p ∈ univ ×ˢ (U i ∩ U j ∩ U m), extDeriv (I.prod I) (δφ i j m) p = 0 := by
      intro p hp
      simp only [hδφdef]
      rw [(ha.sub hb).extDeriv_add hc hp, ha.extDeriv_sub hb hp,
        hφd j m p ⟨hp.1, hp.2.1.2, hp.2.2⟩, hφd i m p ⟨hp.1, hp.2.1.1, hp.2.2⟩,
        hφd i j p ⟨hp.1, hp.2.1⟩]
      simp only [Pi.sub_apply]
      abel
    exact exists_extDeriv_eq_of_slices (o3 i j m) (g3 i j m) hs hd fun q hq =>
      hH1 _ (hs.slice hq) (extDeriv_slice hs hd hq)
  choose f hf hfd using hexf
  -- restriction to the vertical slice at `a`
  have hj := fun y (_ : y ∈ (univ : Set M)) => contMDiff_mk_left (I := I) a y
  have hmaps : ∀ V : Set M, MapsTo (fun y : M => (a, y)) V (univ ×ˢ V) :=
    fun V y hy => ⟨mem_univ _, hy⟩
  set j' := fun y : M => (a, y) with hj'def
  have hres : ∀ {k : ℕ} {V : Set M} {η : (p : M × M) → TangentSpace (I.prod I) p [⋀^Fin k]→L[ℝ] ℝ},
      IsOpen V → IsSmoothFormOn (I.prod I) (univ ×ˢ V) η →
        IsSmoothFormOn I V (pullback I (I.prod I) j' η) ∧ ∀ y ∈ V,
          extDeriv I (pullback I (I.prod I) j' η) y =
            pullback I (I.prod I) j' (extDeriv (I.prod I) η) y :=
    fun hV h => ⟨h.pullback hV (fun y _ => hj y (mem_univ y)) (hmaps _),
      fun y hy => h.extDeriv_pullback hV (fun y _ => hj y (mem_univ y)) (hmaps _) hy⟩
  have hlam : ∀ i, ∃ ζ, IsSmoothFormOn I (U i) ζ ∧
      ∀ y ∈ U i, extDeriv I ζ y = pullback I (I.prod I) j' (θ' i) y := by
    intro i
    rcases (U i).eq_empty_or_nonempty with he | ⟨q, hq⟩
    · exact ⟨0, isSmoothFormOn_zero, by simp [he]⟩
    obtain ⟨G, hG, h1, h0⟩ := g1 i q hq
    obtain ⟨hs, hd⟩ := hres (hUo i) (hθ' i)
    refine exists_extDeriv_eq_of_const (hUo i) hG h1 h0 hs fun y hy => ?_
    rw [hd y hy, ← show pullback I (I.prod I) j' T y = 0 from congrFun hTl y]
    ext v
    rw [pullback_apply, pullback_apply, hθ'd i _ (hmaps _ hy)]
  choose lam hlam hlamd using hlam
  have hmu : ∀ i j, ∃ ζ, IsSmoothFormOn I (U i ∩ U j) ζ ∧ ∀ y ∈ U i ∩ U j,
      extDeriv I ζ y = (pullback I (I.prod I) j' (φ i j) - (lam j - lam i)) y := by
    intro i j
    rcases (U i ∩ U j).eq_empty_or_nonempty with he | ⟨q, hq⟩
    · exact ⟨0, isSmoothFormOn_zero, by simp [he]⟩
    obtain ⟨G, hG, h1, h0⟩ := g2 i j q hq
    obtain ⟨hs, hd⟩ := hres (o2 i j) (hφ i j)
    have hlj := (hlam j).mono (V := U i ∩ U j) inter_subset_right
    have hli := (hlam i).mono (V := U i ∩ U j) inter_subset_left
    refine exists_extDeriv_eq_of_const (o2 i j) hG h1 h0 (hs.sub (hlj.sub hli)) fun y hy => ?_
    rw [hs.extDeriv_sub (hlj.sub hli) hy, hlj.extDeriv_sub hli hy, hd y hy, hlamd j y hy.2,
      hlamd i y hy.1]
    ext v
    simp only [ContinuousAlternatingMap.sub_apply, pullback_apply, hφd i j _ (hmaps _ hy)]
    exact sub_self _
  choose mu hmu hmud using hmu
  -- the constants on the triples
  set r := fun i j m => pullback I (I.prod I) j' (f i j m) - (mu j m - mu i m + mu i j) with hrdef
  have hr : ∀ i j m, IsSmoothFormOn I (U i ∩ U j ∩ U m) (r i j m) ∧
      ∀ y ∈ U i ∩ U j ∩ U m, extDeriv I (r i j m) y = 0 := by
    intro i j m
    obtain ⟨hs, hd⟩ := hres (o3 i j m) (hf i j m)
    have h1 := (hmu j m).mono (V := U i ∩ U j ∩ U m) fun y hy => ⟨hy.1.2, hy.2⟩
    have h2 := (hmu i m).mono (V := U i ∩ U j ∩ U m) fun y hy => ⟨hy.1.1, hy.2⟩
    have h3 := (hmu i j).mono (V := U i ∩ U j ∩ U m) fun y hy => hy.1
    refine ⟨hs.sub ((h1.sub h2).add h3), fun y hy => ?_⟩
    simp only [hrdef]
    rw [hs.extDeriv_sub ((h1.sub h2).add h3) hy, (h1.sub h2).extDeriv_add h3 hy,
      h1.extDeriv_sub h2 hy, hd y hy, hmud j m y ⟨hy.1.2, hy.2⟩, hmud i m y ⟨hy.1.1, hy.2⟩,
      hmud i j y hy.1]
    ext v
    simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply,
      Pi.sub_apply, pullback_apply, hfd i j m _ (hmaps _ hy), hδφdef, Pi.add_apply]
    refine sub_eq_zero.2 ?_
    abel
  let b : Fin N → Fin N → Fin N → ℝ := fun i j m =>
    if h : (U i ∩ U j ∩ U m).Nonempty then r i j m h.some ![] else 0
  have hb : ∀ i j m, ∀ y ∈ U i ∩ U j ∩ U m, r i j m y ![] = b i j m := by
    intro i j m y hy
    have h : (U i ∩ U j ∩ U m).Nonempty := ⟨y, hy⟩
    simp only [b, dif_pos h]
    exact (hr i j m).1.eq_of_isPreconnected (o3 i j m) (g3 i j m).isPreconnected (hr i j m).2 hy
      h.some_mem
  let K : ℝ → (p : M × M) → TangentSpace (I.prod I) p [⋀^Fin 0]→L[ℝ] ℝ := fun x p =>
    ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (I.prod I) p) (Fin 0) x
  have hK : ∀ x W, IsSmoothFormOn (I.prod I) W (K x) := fun x W =>
    (isSmoothForm_constOfIsEmpty_const x).isSmoothFormOn W
  set f' := fun i j m => f i j m - K (b i j m) with hf'def
  have hf' : ∀ i j m, IsSmoothFormOn (I.prod I) (univ ×ˢ (U i ∩ U j ∩ U m)) (f' i j m) :=
    fun i j m => (hf i j m).sub (hK _ _)
  have hf'd : ∀ i j m, ∀ p ∈ univ ×ˢ (U i ∩ U j ∩ U m),
      extDeriv (I.prod I) (f' i j m) p = δφ i j m p := fun i j m p hp => by
    simp only [hf'def]
    rw [(hf i j m).extDeriv_sub (hK _ _) hp, hfd i j m p hp]
    simp only [K, extDeriv_constOfIsEmpty_const, Pi.zero_apply, sub_zero]
  -- the alternating sums on the quadruples vanish
  have hzero : ∀ i j m n, ∀ p ∈ univ ×ˢ (U i ∩ U j ∩ U m ∩ U n),
      f' j m n p - f' i m n p + f' i j n p - f' i j m p = 0 := by
    intro i j m n p hp
    set W := univ ×ˢ (U i ∩ U j ∩ U m ∩ U n) with hWdef
    have ha := (hf' j m n).mono (V := W) fun p hp => ⟨hp.1, ⟨hp.2.1.1.2, hp.2.1.2⟩, hp.2.2⟩
    have hb' := (hf' i m n).mono (V := W) fun p hp => ⟨hp.1, ⟨hp.2.1.1.1, hp.2.1.2⟩, hp.2.2⟩
    have hc := (hf' i j n).mono (V := W) fun p hp => ⟨hp.1, hp.2.1.1, hp.2.2⟩
    have he := (hf' i j m).mono (V := W) fun p hp => ⟨hp.1, hp.2.1⟩
    have hconn : IsPreconnected W := isPreconnected_univ.prod (g4 i j m n).isPreconnected
    have hWo : IsOpen W := isOpen_univ.prod ((o3 i j m).inter (hUo n))
    have hcl0 : ∀ z ∈ W, extDeriv (I.prod I) (f' j m n - f' i m n + f' i j n - f' i j m) z = 0 := by
      intro z hz
      rw [((ha.sub hb').add hc).extDeriv_sub he hz, (ha.sub hb').extDeriv_add hc hz,
        ha.extDeriv_sub hb' hz, hf'd j m n z ⟨hz.1, ⟨hz.2.1.1.2, hz.2.1.2⟩, hz.2.2⟩,
        hf'd i m n z ⟨hz.1, ⟨hz.2.1.1.1, hz.2.1.2⟩, hz.2.2⟩,
        hf'd i j n z ⟨hz.1, hz.2.1.1, hz.2.2⟩, hf'd i j m z ⟨hz.1, hz.2.1⟩]
      simp only [hδφdef, Pi.sub_apply, Pi.add_apply]
      abel
    obtain ⟨x, y⟩ := p
    have heq := (((ha.sub hb').add hc).sub he).eq_of_isPreconnected hWo hconn hcl0 hp
      (show (a, y) ∈ W from ⟨mem_univ _, hp.2⟩)
    ext v
    rw [Subsingleton.elim v ![]]
    refine heq.trans ?_
    obtain ⟨⟨⟨hi, hj⟩, hm⟩, hn⟩ := hp.2
    have e1 := hb j m n y ⟨⟨hj, hm⟩, hn⟩
    have e2 := hb i m n y ⟨⟨hi, hm⟩, hn⟩
    have e3 := hb i j n y ⟨⟨hi, hj⟩, hn⟩
    have e4 := hb i j m y ⟨⟨hi, hj⟩, hm⟩
    simp only [hrdef, Pi.sub_apply, Pi.add_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.add_apply] at e1 e2 e3 e4
    have hp' : ∀ i j m, pullback I (I.prod I) j' (f i j m) y ![] = f i j m (a, y) ![] :=
      fun i j m => congrArg (f i j m (a, y)) (Subsingleton.elim _ _)
    rw [hp'] at e1 e2 e3 e4
    show f j m n (a, y) ![] - b j m n - (f i m n (a, y) ![] - b i m n) +
      (f i j n (a, y) ![] - b i j n) - (f i j m (a, y) ![] - b i j m) = 0
    linarith
  obtain ⟨β, hβ, hβd⟩ := exists_extDeriv_eq_of_cech (I := I.prod I)
    (U := fun i => (univ ×ˢ U i : Set (M × M))) (fun i => isOpen_univ.prod (hUo i))
    (fun p => (hcov p.2).imp fun i hi => ⟨mem_univ _, hi⟩) (θ := θ') (φ := φ) (f := f') hθ' hθ'd
    (fun i j => (hφ i j).mono fun p hp => ⟨hp.1.1, hp.1.2, hp.2.2⟩)
    (fun i j p hp => hφd i j p ⟨hp.1.1, hp.1.2, hp.2.2⟩)
    (fun i j m => (hf' i j m).mono fun p hp => ⟨hp.1.1.1, ⟨hp.1.1.2, hp.1.2.2⟩, hp.2.2⟩)
    (fun i j m p hp => hf'd i j m p ⟨hp.1.1.1, ⟨hp.1.1.2, hp.1.2.2⟩, hp.2.2⟩)
    (fun i j m n p hp => hzero i j m n p
      ⟨hp.1.1.1.1, ⟨⟨hp.1.1.1.2, hp.1.1.2.2⟩, hp.1.2.2⟩, hp.2.2⟩)
  exact ⟨β, hβ, funext hβd⟩

end Manifold
