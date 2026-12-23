import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RestHomology
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.CircleCut

/-!
# The homology off a circle from that of the whole complex

When a complex is cut along a circle whose vertex and fundamental cycle both bound, the homology
of the quotient has as basis the classes of the complex, the chain that begins at the vertex and
the chain bounded by the circle.

## Main results

* `Canon.BasedChainComplex.exists_homologyBasis_of_circleCut`
-/

noncomputable section

open Module Matrix Finset

namespace Canon.BasedChainComplex

variable {F : Type*} [Field F] {C A Q : BasedChainComplex F}
  (π : ∀ i, Fin (C.rank i) ≃ Fin (A.rank i) ⊕ Fin (Q.rank i))

theorem eq_joinChain_add (i : ℕ) (v : C.Chains i) :
    ∃ u, v = subIncl π i u + joinChain π i (0, quotChain π i v) := by
  obtain ⟨x, y, rfl⟩ := exists_joinChain_eq π i v
  refine ⟨x, funext fun k => ?_⟩
  simp only [Pi.add_apply, subIncl, LinearMap.comp_apply, LinearMap.inl_apply, joinChain_apply,
    quotChain, LinearMap.coe_mk, AddHom.coe_mk]
  rcases hk : π i k with j | j
  · simp
  · simp

theorem quotChain_subIncl (i : ℕ) (u : A.Chains i) : quotChain π i (subIncl π i u) = 0 :=
  funext fun k => by simp [quotChain, subIncl, joinChain_apply]

theorem quotChain_joinChain (i : ℕ) (u : A.Chains i) (v : Q.Chains i) :
    quotChain π i (joinChain π i (u, v)) = v :=
  funext fun k => by simp [quotChain, joinChain_apply]

theorem exists_eq_subIncl {i : ℕ} {v : C.Chains i} (h : quotChain π i v = 0) :
    ∃ u, v = subIncl π i u := by
  obtain ⟨u, hu⟩ := eq_joinChain_add π i v
  exact ⟨u, by rw [hu, h, show joinChain π i (0, 0) = 0 from map_zero _, add_zero]⟩

variable {X : ∀ i, Matrix (Fin (A.rank i)) (Fin (Q.rank (i + 1))) F}
  (hπ : ∀ i, (C.differential i).submatrix (π i).symm (π (i + 1)).symm =
    fromBlocks (A.differential i) (X i) 0 (Q.differential i))

include hπ in
theorem quotChain_d (i : ℕ) (v : C.Chains (i + 1)) :
    quotChain π i (C.d i v) = Q.d i (quotChain π (i + 1) v) := by
  obtain ⟨x, y, rfl⟩ := exists_joinChain_eq π (i + 1) v
  rw [d_joinChain π hπ, quotChain_joinChain, quotChain_joinChain]

include hπ in
theorem quotChain_mem_cycles {i : ℕ} {v : C.Chains (i + 1)} {u : A.Chains i}
    (h : C.d i v = subIncl π i u) : quotChain π (i + 1) v ∈ Q.cycles (i + 1) := by
  show Q.d i _ = 0
  rw [← quotChain_d π hπ, h, quotChain_subIncl]

omit π in
/-- The coordinates of a class in a basis given by cycles. -/
theorem exists_sub_sum_mem_boundaries {D : BasedChainComplex F} {i k : ℕ} (hk : D.betti i = k)
    (hb : D.HomologyBasis) (z : Fin (D.betti i) → D.cycles i)
    (hz : ∀ j, D.homologyMk i (z j) = hb i j) {v : D.Chains i} (hv : v ∈ D.cycles i) :
    ∃ c : Fin k → F, v - ∑ a, c a • (z (a.cast hk.symm) : D.Chains i) ∈ D.boundaries i := by
  subst hk
  refine ⟨fun a => (hb i).repr (D.homologyMk i ⟨v, hv⟩) a, ?_⟩
  have h : D.homologyMk i (⟨v, hv⟩ -
      ∑ a, (hb i).repr (D.homologyMk i ⟨v, hv⟩) a • z a) = 0 := by
    simp [hz, Basis.sum_repr]
  simpa [Submodule.coe_sum] using (Submodule.Quotient.mk_eq_zero
    ((D.boundaries i).comap (D.cycles i).subtype)).1 h

omit π in
/-- Classes of cycles given by a basis are independent modulo boundaries. -/
theorem eq_zero_of_sum_mem_boundaries {D : BasedChainComplex F} {i k : ℕ} (hk : D.betti i = k)
    (hb : D.HomologyBasis) (z : Fin (D.betti i) → D.cycles i)
    (hz : ∀ j, D.homologyMk i (z j) = hb i j) {c : Fin k → F}
    (h : ∑ a, c a • (z (a.cast hk.symm) : D.Chains i) ∈ D.boundaries i) : c = 0 := by
  subst hk
  have h0 : D.homologyMk i (∑ a, c a • z a) = 0 :=
    (Submodule.Quotient.mk_eq_zero ((D.boundaries i).comap (D.cycles i).subtype)).2
      (by simpa [Submodule.coe_sum] using h)
  simp only [map_sum, map_smul, hz] at h0
  exact funext (Fintype.linearIndependent_iff.1 (hb i).linearIndependent c h0)

include hπ in
/-- The complex is cut along a circle `A` with the classes of the vertex `p` and of the cycle
`core`; the chains `L₁` and `L₂` lift their negative and itself. The quotient then has no homology
in degree zero, in degree one the arcs `z + L₁` and `L₁`, in degree two the surfaces `z` and `L₂`,
and in degree three the class of the whole complex. -/
theorem exists_homologyBasis_of_circleCut (hCL : C.length ≤ 3) (hA₂ : A.rank 2 = 0)
    (hA₃ : A.rank 3 = 0) {n : ℕ} (hbA : A.HomologyBasis) (hbC : C.HomologyBasis)
    (p : A.Chains 0) (core : A.cycles 1) (bA₀ : A.betti 0 = 1) (bA₁ : A.betti 1 = 1)
    (bC₀ : C.betti 0 = 0) (bC₁ : C.betti 1 = n) (bC₂ : C.betti 2 = n + 1) (bC₃ : C.betti 3 = 1)
    (hp : ∀ j, A.homologyMk 0 ⟨p, trivial⟩ = hbA 0 j)
    (hcore : ∀ j, A.homologyMk 1 core = hbA 1 j)
    (L₁ : C.Chains 1) (L₂ : C.Chains 2) (hd₁ : C.d 0 L₁ = subIncl π 0 (-p))
    (hd₂ : C.d 1 L₂ = subIncl π 1 (core : A.Chains 1))
    (z : ∀ i, Fin (C.betti i) → C.cycles i) (hz : ∀ i j, C.homologyMk i (z i j) = hbC i j) :
    ∃ (bQ₁ : Q.betti 1 = n + 1) (bQ₂ : Q.betti 2 = n + 2)
      (hbQ : Q.HomologyBasis) (arc : Fin (n + 1) → Q.cycles 1)
      (surface : Fin (n + 2) → Q.cycles 2) (μ : Q.cycles 3),
      Q.betti 0 = 0 ∧ Q.betti 3 = 1 ∧
      (∀ j, Q.homologyMk 1 (arc (j.cast bQ₁)) = hbQ 1 j) ∧
      (∀ j, Q.homologyMk 2 (surface (j.cast bQ₂)) = hbQ 2 j) ∧
      (∀ j, Q.homologyMk 3 μ = hbQ 3 j) ∧
      (arc (Fin.last n) : Q.Chains 1) = quotChain π 1 L₁ ∧
      (∀ a : Fin n, (arc a.castSucc : Q.Chains 1) =
        quotChain π 1 (z 1 (a.cast bC₁.symm) : C.Chains 1) + quotChain π 1 L₁) ∧
      (surface (Fin.last (n + 1)) : Q.Chains 2) = quotChain π 2 L₂ ∧
      (∀ a : Fin (n + 1), (surface a.castSucc : Q.Chains 2) =
        quotChain π 2 (z 2 (a.cast bC₂.symm) : C.Chains 2)) ∧
      ∀ j, (μ : Q.Chains 3) = quotChain π 3 (z 3 j : C.Chains 3) := by
  have hAinj : ∀ i (u : A.Chains i), subIncl π i u = 0 → u = 0 := fun i u h =>
    (joinChain_inj π (h.trans (map_zero (joinChain π i)).symm)).1
  have hzc : ∀ i j, C.d i (z (i + 1) j : C.Chains (i + 1)) = 0 := fun i j => (z (i + 1) j).2
  -- lifts of cycles of the quotient
  have lift : ∀ i (y : Q.Chains (i + 1)), y ∈ Q.cycles (i + 1) →
      ∃ u, C.d i (joinChain π (i + 1) (0, y)) = subIncl π i u := fun i y hy =>
    exists_eq_subIncl π (by rw [quotChain_d π hπ, quotChain_joinChain]; exact hy)
  have hdd : ∀ i (v : C.Chains (i + 2)), C.d i (C.d (i + 1) v) = 0 := fun i v => by
    simp [d, mulVec_mulVec, C.differential_mul i]
  -- degree zero
  have b₀ : Q.betti 0 = 0 := by
    have span₀ : ∀ y ∈ Q.cycles 0, ∃ c : Fin 0 → F,
        y - ∑ a, c a • (Fin.elim0 a : Q.Chains 0) ∈ Q.boundaries 0 := fun y _ => by
      obtain ⟨c, w, hw⟩ := exists_sub_sum_mem_boundaries bC₀ hbC (z 0) (hz 0)
        (v := joinChain π 0 (0, y)) trivial
      refine ⟨Fin.elim0, quotChain π 1 w, ?_⟩
      rw [← quotChain_d π hπ, hw]
      simp [quotChain_joinChain]
    exact (exists_basis_of_cycle_family (C := Q) (fun a : Fin 0 => ⟨a.elim0, a.elim0⟩)
      (fun c _ => funext fun a => a.elim0) span₀).1
  -- degree one
  let arcs : Fin (n + 1) → Q.Chains 1 := Fin.snoc
    (fun a => quotChain π 1 (z 1 (a.cast bC₁.symm) : C.Chains 1) + quotChain π 1 L₁)
    (quotChain π 1 L₁)
  have harcs : ∀ a, arcs a ∈ Q.cycles 1 := fun a => by
    cases a using Fin.lastCases with
    | last => simpa [arcs] using quotChain_mem_cycles π hπ hd₁
    | cast a =>
      simp only [arcs, Fin.snoc_castSucc]
      exact add_mem (quotChain_mem_cycles π hπ ((hzc 0 _).trans (map_zero _).symm))
        (quotChain_mem_cycles π hπ hd₁)
  have sumArcs : ∀ c : Fin (n + 1) → F, ∑ a, c a • arcs a =
      quotChain π 1 (∑ a : Fin n, c a.castSucc • (z 1 (a.cast bC₁.symm) : C.Chains 1) +
        (∑ a, c a) • L₁) := fun c => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := c)]
    simp [arcs, sum_add_distrib, ← Finset.sum_smul, add_smul, add_assoc]
  have span₁ : ∀ y ∈ Q.cycles 1, ∃ c : Fin (n + 1) → F,
      y - ∑ a, c a • arcs a ∈ Q.boundaries 1 := fun y hy => by
    obtain ⟨u, hu⟩ := lift 0 y hy
    obtain ⟨α, w, hw⟩ := exists_sub_sum_mem_boundaries bA₀ hbA (fun _ => ⟨p, trivial⟩) hp
      (v := u) trivial
    simp only [Fin.sum_univ_one] at hw
    have hcyc : joinChain π 1 (0, y) + α 0 • L₁ - subIncl π 1 w ∈ C.cycles 1 := by
      show C.d 0 _ = 0
      rw [map_sub, map_add, map_smul, hu, hd₁, d_subIncl π hπ, hw, ← map_smul, ← map_add,
        ← map_sub, ← map_zero (subIncl π 0)]
      congr 1
      simp
    obtain ⟨c, w', hw'⟩ := exists_sub_sum_mem_boundaries bC₁ hbC (z 1) (hz 1) hcyc
    refine ⟨Fin.snoc c (-(α 0) - ∑ a, c a), quotChain π 2 w', ?_⟩
    rw [← quotChain_d π hπ, hw', sumArcs]
    simp only [Fin.snoc_castSucc, Fin.sum_univ_castSucc, Fin.snoc_last, map_sub, map_add,
      map_smul, quotChain_joinChain, quotChain_subIncl]
    module
  have ind₁ : ∀ c : Fin (n + 1) → F, ∑ a, c a • arcs a ∈ Q.boundaries 1 → c = 0 := fun c hc => by
    obtain ⟨v, hv⟩ := hc
    rw [sumArcs] at hv
    set x := ∑ a : Fin n, c a.castSucc • (z 1 (a.cast bC₁.symm) : C.Chains 1)
    obtain ⟨u, hu⟩ := exists_eq_subIncl π
      (v := x + (∑ a, c a) • L₁ - C.d 1 (joinChain π 2 (0, v)))
      (by rw [map_sub, quotChain_d π hπ, quotChain_joinChain, hv, sub_self])
    have hdx : C.d 0 x = 0 := by simp [x, hzc]
    have hd' := congrArg (C.d 0) hu
    rw [map_sub, map_add, map_smul, hdx, hdd, hd₁, zero_add, sub_zero, d_subIncl π hπ,
      ← map_smul] at hd'
    have hd'' : (∑ a, c a) • -p = A.d 0 u := (joinChain_inj π hd').1
    have hα : ∑ a, c a = 0 := by
      have h := eq_zero_of_sum_mem_boundaries bA₀ hbA (fun _ => ⟨p, trivial⟩) hp
        (c := fun _ => -∑ a, c a) (by
          simp only [Fin.sum_univ_one]
          exact ⟨u, by rw [← hd'']; module⟩)
      simpa using congrFun h 0
    rw [hα, zero_smul, add_zero] at hu
    have hu' : u ∈ A.cycles 1 := by
      show A.d 0 u = 0
      rw [← hd'', hα, zero_smul]
    obtain ⟨β, hβ⟩ := exists_sub_sum_mem_boundaries bA₁ hbA (fun _ => core) hcore hu'
    simp only [Fin.sum_univ_one] at hβ
    have hβ' : u = β 0 • (core : A.Chains 1) := by
      obtain ⟨w, hw⟩ := hβ
      have : IsEmpty (Fin (A.rank 2)) := by rw [hA₂]; infer_instance
      rw [Subsingleton.elim w 0, map_zero, eq_comm, sub_eq_zero] at hw
      exact hw
    have h0 : (fun a : Fin n => c a.castSucc) = 0 := by
      refine eq_zero_of_sum_mem_boundaries bC₁ hbC (z 1) (hz 1)
        ⟨joinChain π 2 (0, v) + β 0 • L₂, ?_⟩
      rw [map_add, map_smul, hd₂, ← map_smul, ← hβ', ← hu]
      abel
    funext a
    cases a using Fin.lastCases with
    | last =>
      rw [Fin.sum_univ_castSucc] at hα
      simpa [fun a => congrFun h0 a] using hα
    | cast a => exact congrFun h0 a
  obtain ⟨b₁, hb₁, hb₁'⟩ := exists_basis_of_cycle_family (C := Q)
    (fun a => ⟨arcs a, harcs a⟩) ind₁ span₁
  -- degree two
  let surfs : Fin (n + 2) → Q.Chains 2 := Fin.snoc
    (fun a => quotChain π 2 (z 2 (a.cast bC₂.symm) : C.Chains 2)) (quotChain π 2 L₂)
  have hsurfs : ∀ a, surfs a ∈ Q.cycles 2 := fun a => by
    cases a using Fin.lastCases with
    | last => simpa [surfs] using quotChain_mem_cycles π hπ hd₂
    | cast a =>
      simp only [surfs, Fin.snoc_castSucc]
      exact quotChain_mem_cycles π hπ ((hzc 1 _).trans (map_zero _).symm)
  have sumSurfs : ∀ c : Fin (n + 2) → F, ∑ a, c a • surfs a =
      quotChain π 2 (∑ a : Fin (n + 1), c a.castSucc • (z 2 (a.cast bC₂.symm) : C.Chains 2) +
        c (Fin.last _) • L₂) := fun c => by
    rw [Fin.sum_univ_castSucc]
    simp [surfs]
  have span₂ : ∀ y ∈ Q.cycles 2, ∃ c : Fin (n + 2) → F,
      y - ∑ a, c a • surfs a ∈ Q.boundaries 2 := fun y hy => by
    obtain ⟨u, hu⟩ := lift 1 y hy
    have hu' : u ∈ A.cycles 1 := by
      refine hAinj 0 (A.d 0 u) ?_
      rw [← d_subIncl π hπ, ← hu, hdd]
    obtain ⟨β, w, hw⟩ := exists_sub_sum_mem_boundaries bA₁ hbA (fun _ => core) hcore hu'
    simp only [Fin.sum_univ_one] at hw
    have : IsEmpty (Fin (A.rank 2)) := by rw [hA₂]; infer_instance
    rw [Subsingleton.elim w 0, map_zero, eq_comm, sub_eq_zero] at hw
    have hcyc : joinChain π 2 (0, y) - β 0 • L₂ ∈ C.cycles 2 := by
      show C.d 1 _ = 0
      rw [map_sub, map_smul, hu, hd₂, ← map_smul, ← hw, sub_self]
    obtain ⟨c, w', hw'⟩ := exists_sub_sum_mem_boundaries bC₂ hbC (z 2) (hz 2) hcyc
    refine ⟨Fin.snoc c (β 0), quotChain π 3 w', ?_⟩
    rw [← quotChain_d π hπ, hw', sumSurfs]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, map_sub, map_add, map_smul, quotChain_joinChain]
    abel
  have ind₂ : ∀ c : Fin (n + 2) → F, ∑ a, c a • surfs a ∈ Q.boundaries 2 → c = 0 := fun c hc => by
    obtain ⟨v, hv⟩ := hc
    rw [sumSurfs] at hv
    set x := ∑ a : Fin (n + 1), c a.castSucc • (z 2 (a.cast bC₂.symm) : C.Chains 2)
    obtain ⟨u, hu⟩ := exists_eq_subIncl π
      (v := x + c (Fin.last _) • L₂ - C.d 2 (joinChain π 3 (0, v)))
      (by rw [map_sub, quotChain_d π hπ, quotChain_joinChain, hv, sub_self])
    have : IsEmpty (Fin (A.rank 2)) := by rw [hA₂]; infer_instance
    rw [Subsingleton.elim u 0, map_zero] at hu
    have hdx : C.d 1 x = 0 := by simp [x, hzc]
    have hd' := congrArg (C.d 1) hu
    rw [map_sub, map_add, map_smul, hdx, hdd, hd₂, zero_add, sub_zero, ← map_smul, map_zero]
      at hd'
    have hβ : c (Fin.last _) = 0 := by
      have h := eq_zero_of_sum_mem_boundaries bA₁ hbA (fun _ => core) hcore
        (c := fun _ => c (Fin.last (n + 1))) (by
          simp only [Fin.sum_univ_one, hAinj 1 _ hd']
          exact zero_mem _)
      exact congrFun h 0
    rw [hβ, zero_smul, add_zero, sub_eq_zero] at hu
    have h0 : (fun a : Fin (n + 1) => c a.castSucc) = 0 :=
      eq_zero_of_sum_mem_boundaries bC₂ hbC (z 2) (hz 2) ⟨_, hu.symm⟩
    funext a
    cases a using Fin.lastCases with
    | last => exact hβ
    | cast a => exact congrFun h0 a
  obtain ⟨b₂, hb₂, hb₂'⟩ := exists_basis_of_cycle_family (C := Q)
    (fun a => ⟨surfs a, hsurfs a⟩) ind₂ span₂
  -- degree three
  let top : Fin 1 → Q.Chains 3 := fun a => quotChain π 3 (z 3 (a.cast bC₃.symm) : C.Chains 3)
  have htop : ∀ a, top a ∈ Q.cycles 3 := fun a =>
    quotChain_mem_cycles π hπ ((hzc 2 _).trans (map_zero _).symm)
  have hA₃' : IsEmpty (Fin (A.rank 3)) := by rw [hA₃]; infer_instance
  have hA₂' : IsEmpty (Fin (A.rank 2)) := by rw [hA₂]; infer_instance
  have hjoin : ∀ v : C.Chains 3, joinChain π 3 (0, quotChain π 3 v) = v := fun v => by
    obtain ⟨u, hu⟩ := eq_joinChain_add π 3 v
    rw [Subsingleton.elim u 0, map_zero, zero_add] at hu
    exact hu.symm
  have span₃ : ∀ y ∈ Q.cycles 3, ∃ c : Fin (1) → F,
      y - ∑ a, c a • top a ∈ Q.boundaries 3 := fun y hy => by
    obtain ⟨u, hu⟩ := lift 2 y hy
    rw [Subsingleton.elim u 0, map_zero] at hu
    obtain ⟨c, w', hw'⟩ := exists_sub_sum_mem_boundaries bC₃ hbC (z 3) (hz 3)
      (v := joinChain π 3 (0, y)) hu
    refine ⟨c, quotChain π 4 w', ?_⟩
    rw [← quotChain_d π hπ, hw']
    simp [top, quotChain_joinChain]
  have ind₃ : ∀ c : Fin (1) → F, ∑ a, c a • top a ∈ Q.boundaries 3 → c = 0 := fun c hc => by
    obtain ⟨v, hv⟩ := hc
    have : IsEmpty (Fin (Q.rank 4)) := by
      have h : Q.rank 4 = 0 := by
        have := rank_eq_add π 4
        rw [C.rank_eq_zero 4 (by omega)] at this
        omega
      rw [h]; infer_instance
    rw [Subsingleton.elim v 0, map_zero] at hv
    refine eq_zero_of_sum_mem_boundaries bC₃ hbC (z 3) (hz 3) ?_
    rw [← hjoin (∑ a, c a • (z 3 (a.cast bC₃.symm) : C.Chains 3))]
    simp only [top, ← map_smul, ← map_sum] at hv
    rw [← hv]
    exact (map_zero (joinChain π 3)).symm ▸ zero_mem _
  obtain ⟨b₃, hb₃, hb₃'⟩ := exists_basis_of_cycle_family (C := Q)
    (fun a => ⟨top a, htop a⟩) ind₃ span₃
  -- assembly
  let hbQ : Q.HomologyBasis := fun i => match i with
    | 1 => hb₁
    | 2 => hb₂
    | 3 => hb₃
    | i => finBasis F _
  refine ⟨b₁, b₂, hbQ, fun a => ⟨arcs a, harcs a⟩, fun a => ⟨surfs a, hsurfs a⟩,
    ⟨top 0, htop 0⟩, b₀, b₃, hb₁', hb₂', fun j => ?_, ?_, fun a => ?_, ?_, fun a => ?_, fun j => ?_⟩
  · refine Eq.trans ?_ (hb₃' j)
    congr 2
    exact congrArg top (Subsingleton.elim _ _)
  · simp [arcs]
  · simp [arcs]
  · simp [surfs]
  · simp [surfs]
  · exact congrArg (fun a => quotChain π 3 (z 3 a : C.Chains 3))
      (Fin.ext (by have := j.2; simp; omega))

end Canon.BasedChainComplex

end
