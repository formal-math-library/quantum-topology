/-
The axioms of the Teichmüller TQFT determine it.
-/
import Canon.Lemmas.Analysis.SchwartzDensity
import Canon.Lemmas.Analysis.SchwartzProduct
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.DisjointUnion
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.Gluing
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.Nondegenerate
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Functor.Induction

/-!
# Uniqueness of the Teichmüller TQFT

A family of tempered distributions that is the partition function on single tetrahedra and is
natural for isomorphisms, multiplicative for disjoint unions and compatible with gluing is the
partition function: without gluings by induction on the number of tetrahedra, products of
functions of the coordinates being dense, and in general since every triangulation is glued from
its tetrahedra.

## Main results

* `QuantumTeichmuller.OrderedTriangulation.Shape.IsGluing.exists_gluingTest`
* `QuantumTeichmuller.OrderedTriangulation.eq_partitionFunction_of_axioms`
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped Real SchwartzMap ContDiff

namespace QuantumTeichmuller

namespace OrderedTriangulation

variable {X Y : OrderedTriangulation}

namespace Shape.IsGluing

variable {α : X.Shape} {β : Y.Shape} {e : X.Tet ≃ Y.Tet} (h : α.IsGluing β e)

/-- Every boundary face of what is glued is one of the gluing or an end of a seam. -/
theorem boundaryFace_cases (s : X.BoundaryFace) :
    (∃ r, h.boundaryFace r = s) ∨ (∃ d, h.seamSource d = s) ∨ ∃ d, h.seamTarget d = s := by
  by_cases hne : Y.partner (e s.1.1, s.1.2) = (e s.1.1, s.1.2)
  · exact Or.inl ⟨⟨_, hne⟩, Subtype.ext (by simp [boundaryFace])⟩
  rcases Int.units_eq_one_or (X.sideSign s.1) with h1 | h1
  · exact Or.inr (Or.inl ⟨⟨s.1, s.2, h1, hne⟩, rfl⟩)
  · refine Or.inr (Or.inr ⟨⟨h.mate s.1, h.partner_mate s.2, ?_, ?_⟩, Subtype.ext (h.mate_mate _)⟩)
    · rw [h.sideSign_mate hne, h1, neg_neg]
    · rw [h.e_mate, Y.partner_involutive]
      exact Ne.symm hne

/-- The test functions whose pairings define a gluing exist. -/
theorem exists_gluingTest (φ : 𝓢(Y.BoundaryFace → ℝ, ℂ)) (n : ℕ) :
    ∃ ψ : 𝓢(X.BoundaryFace → ℝ, ℂ), ∀ x, ψ x = φ (fun s => x (h.boundaryFace s)) *
      open Classical in
      ∏ s : X.BoundaryFace, ∏ s' : X.BoundaryFace,
        if s ≠ s' ∧ X.sideSign s.1 = 1 ∧
            Y.partner (e s.1.1, s.1.2) = (e s'.1.1, s'.1.2)
        then (((n + 1 : ℝ) * Real.exp
          (-Real.pi * (((n + 1) * (x s - x s')) ^ 2 + (x s / (n + 1)) ^ 2)) : ℝ) : ℂ)
        else 1 := by
  set m : ℝ := n + 1
  have hm : 0 < m := by positivity
  set c : ℝ := Real.sqrt (2 * π)
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  let pr : X.BoundaryFace → (X.BoundaryFace → ℝ) →L[ℝ] ℝ := fun s =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X.BoundaryFace => ℝ) s
  let P : (X.BoundaryFace → ℝ) →L[ℝ] Y.BoundaryFace → ℝ :=
    ContinuousLinearMap.pi fun s => pr (h.boundaryFace s)
  let Q : (X.BoundaryFace → ℝ) →L[ℝ] h.Seam ⊕ h.Seam → ℝ :=
    ContinuousLinearMap.pi (Sum.elim
      (fun d => (c * m) • (pr (h.seamSource d) - pr (h.seamTarget d)))
      fun d => (c / m) • pr (h.seamSource d))
  obtain ⟨g, hg⟩ := SchwartzMap.exists_eq_prod_gaussian (h.Seam ⊕ h.Seam)
  have hinj : Function.Injective fun x => (P x, Q x) := fun x y hxy => funext fun s => by
    have hP : ∀ r, x (h.boundaryFace r) = y (h.boundaryFace r) := fun r =>
      congrFun (congrArg Prod.fst hxy) r
    have hS : ∀ d, x (h.seamSource d) = y (h.seamSource d) := fun d => by
      have := congrFun (congrArg Prod.snd hxy) (.inr d)
      simpa [Q, pr, hc.ne', hm.ne'] using this
    have hT : ∀ d, x (h.seamTarget d) = y (h.seamTarget d) := fun d => by
      have := congrFun (congrArg Prod.snd hxy) (.inl d)
      simpa [Q, pr, hc.ne', hm.ne', hS d] using this
    rcases h.boundaryFace_cases s with ⟨r, rfl⟩ | ⟨d, rfl⟩ | ⟨d, rfl⟩
    exacts [hP r, hS d, hT d]
  obtain ⟨χ, hχ⟩ := SchwartzMap.exists_eq_mul_comp P Q hinj φ g
  refine ⟨((m : ℂ) ^ Fintype.card h.Seam) • χ, fun x => ?_⟩
  rw [smul_apply, hχ, hg, h.prod_pairs_eq, smul_eq_mul,
    mul_left_comm ((m : ℂ) ^ Fintype.card h.Seam)]
  refine congrArg (φ (P x) * ·) ?_
  rw [Fintype.prod_sum_type, ← Finset.prod_mul_distrib, ← Finset.card_univ,
    ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun d _ => ?_
  simp only [Q, pr, ContinuousLinearMap.pi_apply, Sum.elim_inl, Sum.elim_inr, smul_apply,
    sub_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3
  have hc2 : c ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
  have := hm.ne'
  field_simp
  rw [hc2]
  ring

end Shape.IsGluing

variable {b : ℂ} {Q : ℝ}

/-- A product of compactly supported functions of the coordinates has compact support. -/
theorem hasCompactSupport_prod_apply {ι : Type*} [Fintype ι] {g : ι → ℝ → ℂ}
    (hg : ∀ i, HasCompactSupport (g i)) : HasCompactSupport fun x : ι → ℝ => ∏ i, g i (x i) :=
  HasCompactSupport.intro (isCompact_univ_pi hg) fun x hx => by
    simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
    obtain ⟨i, hi⟩ := hx
    exact Finset.prod_eq_zero (Finset.mem_univ i) (image_eq_zero_of_notMem_tsupport hi)

/-- Products of test functions of the coordinates of the summands as one of a disjoint union. -/
theorem exists_prodTest (X Y : OrderedTriangulation)
    (g : (X.disjointUnion Y).BoundaryFace → ℝ → ℂ) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hgc : ∀ i, HasCompactSupport (g i)) :
    ∃ (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) (ψ : 𝓢(Y.BoundaryFace → ℝ, ℂ)),
      ∀ z : (X.disjointUnion Y).BoundaryFace → ℝ,
        ∏ i, g i (z i) = φ (fun s => z (boundaryFaceSum X Y (.inl s))) *
          ψ (fun s => z (boundaryFaceSum X Y (.inr s))) := by
  refine ⟨(hasCompactSupport_prod_apply fun s => hgc (boundaryFaceSum X Y (.inl s))).toSchwartzMap
    (contDiff_prod fun s _ => (hg (boundaryFaceSum X Y (.inl s))).comp (contDiff_apply ℝ ℝ s)),
    (hasCompactSupport_prod_apply fun s => hgc (boundaryFaceSum X Y (.inr s))).toSchwartzMap
    (contDiff_prod fun s _ => (hg (boundaryFaceSum X Y (.inr s))).comp (contDiff_apply ℝ ℝ s)),
    fun z => ?_⟩
  rw [← (boundaryFaceSum X Y).prod_comp, Fintype.prod_sum_type]
  rfl

/-- Test functions of the summands as one of a disjoint union. -/
theorem exists_unionTest (X Y : OrderedTriangulation) (φ : 𝓢(X.BoundaryFace → ℝ, ℂ))
    (ψ : 𝓢(Y.BoundaryFace → ℝ, ℂ)) : ∃ χ : 𝓢((X.disjointUnion Y).BoundaryFace → ℝ, ℂ),
      ∀ z, χ z = φ (fun s => z (boundaryFaceSum X Y (.inl s))) *
        ψ (fun s => z (boundaryFaceSum X Y (.inr s))) := by
  refine SchwartzMap.exists_eq_mul_comp
    (ContinuousLinearMap.pi fun s => ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : (X.disjointUnion Y).BoundaryFace => ℝ) (boundaryFaceSum X Y (.inl s)))
    (ContinuousLinearMap.pi fun s => ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : (X.disjointUnion Y).BoundaryFace => ℝ) (boundaryFaceSum X Y (.inr s)))
    (fun x y hxy => funext fun s => ?_) φ ψ
  obtain ⟨s | s, rfl⟩ := (boundaryFaceSum X Y).surjective s
  · exact congrFun (congrArg Prod.fst hxy) s
  · exact congrFun (congrArg Prod.snd hxy) s

/-- **The axioms determine the theory.**  A family with the tetrahedral value that is natural for
isomorphisms, multiplicative and compatible with gluing is `k` times the partition function on
admissible triangulations. -/
theorem eq_partitionFunction_of_axioms (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ)) (k : ℝ → ℂ)
    (hk0 : ∀ ℓ, k ℓ ≠ 0) (hk : ∀ ℓ ℓ', k (ℓ + ℓ') = k ℓ * k ℓ')
    (G : (X : OrderedTriangulation) → X.Shape → ℝ → 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ)
    (htet : ∀ (X : OrderedTriangulation) (α : X.Shape) (ℓ : ℝ),
      Fintype.card X.Tet = 1 → (∀ s, X.partner s = s) →
      ∀ φ, G X α ℓ φ = k ℓ * α.partitionFunction b φ)
    (hiso : ∀ (X Y : OrderedTriangulation) (α : X.Shape) (β : Y.Shape) (ℓ : ℝ)
      (B : X.BoundaryFace ≃ Y.BoundaryFace), X.IsAdmissible → Y.IsAdmissible →
      (∃ e, α.IsIsomorphism β e B) →
      ∀ (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) (ψ : 𝓢(Y.BoundaryFace → ℝ, ℂ)),
        (∀ y, ψ y = φ fun s => y (B s)) → G Y β ℓ ψ = G X α ℓ φ)
    (hunion : ∀ (X Y : OrderedTriangulation) (α : X.Shape) (β : Y.Shape) (ℓ ℓ' : ℝ),
      X.IsAdmissible → Y.IsAdmissible →
      ∀ (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) (ψ : 𝓢(Y.BoundaryFace → ℝ, ℂ))
        (χ : 𝓢((X.disjointUnion Y).BoundaryFace → ℝ, ℂ)),
        (∀ z, χ z = φ (fun s => z (boundaryFaceSum X Y (.inl s))) *
          ψ (fun s => z (boundaryFaceSum X Y (.inr s)))) →
        G (X.disjointUnion Y) (α.disjointUnion β) (ℓ + ℓ') χ = G X α ℓ φ * G Y β ℓ' ψ)
    (hglue : ∀ (X Y : OrderedTriangulation) (α : X.Shape) (β : Y.Shape) (ℓ : ℝ)
      (e : X.Tet ≃ Y.Tet) (h : α.IsGluing β e), X.IsAdmissible → Y.IsAdmissible →
      ∀ (φ : 𝓢(Y.BoundaryFace → ℝ, ℂ)) (ψ : ℕ → 𝓢(X.BoundaryFace → ℝ, ℂ)),
        (∀ n x, ψ n x = φ (fun s => x (h.boundaryFace s)) *
          open Classical in
          ∏ s : X.BoundaryFace, ∏ s' : X.BoundaryFace,
            if s ≠ s' ∧ X.sideSign s.1 = 1 ∧
                Y.partner (e s.1.1, s.1.2) = (e s'.1.1, s'.1.2)
            then (((n + 1 : ℝ) * Real.exp
              (-Real.pi * (((n + 1) * (x s - x s')) ^ 2 + (x s / (n + 1)) ^ 2)) : ℝ) : ℂ)
            else 1) →
        Tendsto (fun n => G X α ℓ (ψ n)) atTop (𝓝 (G Y β ℓ φ)))
    (X : OrderedTriangulation) (α : X.Shape) (ℓ : ℝ) (hX : X.IsAdmissible)
    (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) : G X α ℓ φ = k ℓ * α.partitionFunction b φ := by
  classical
  -- a union is determined by its summands
  have hU : ∀ (X Y : OrderedTriangulation) (α : X.Shape) (β : Y.Shape) (ℓ ℓ' : ℝ)
      (hX : X.IsAdmissible) (hY : Y.IsAdmissible),
      (∀ φ, G X α ℓ φ = k ℓ * α.partitionFunction b φ) →
      (∀ ψ, G Y β ℓ' ψ = k ℓ' * β.partitionFunction b ψ) →
      ∀ χ, G (X.disjointUnion Y) (α.disjointUnion β) (ℓ + ℓ') χ =
        k (ℓ + ℓ') * (α.disjointUnion β).partitionFunction b χ := by
    intro X Y α β ℓ ℓ' hX hY hGX hGY χ
    obtain ⟨Z, hZ⟩ := (α.disjointUnion β).exists_clm_of_isNondegenerate hQ hb
      (hX.disjointUnion hY).isNondegenerate
    suffices h : G (X.disjointUnion Y) (α.disjointUnion β) (ℓ + ℓ') - k (ℓ + ℓ') • Z = 0 by
      have := DFunLike.congr_fun h χ
      simpa [sub_eq_zero, hZ] using this
    refine SchwartzMap.eq_zero_of_forall_prod _ fun g hg hgc χ hχ => ?_
    obtain ⟨φ, ψ, hφψ⟩ := exists_prodTest X Y g hg hgc
    have hp : ∀ z, χ z = φ (fun s => z (boundaryFaceSum X Y (.inl s))) *
        ψ (fun s => z (boundaryFaceSum X Y (.inr s))) := fun z => by rw [hχ, hφψ]
    simp only [sub_apply, smul_apply, smul_eq_mul]
    rw [hunion X Y α β ℓ ℓ' hX hY φ ψ χ hp, hGX, hGY, hZ,
      Shape.partitionFunction_disjointUnion_of_isNondegenerate hQ hb hX.isNondegenerate
        hY.isNondegenerate α β φ ψ χ hp, hk]
    ring
  -- without gluings
  have hcut : ∀ (n : ℕ) (X : OrderedTriangulation) (α : X.Shape) (ℓ : ℝ),
      (∀ s, X.partner s = s) → Fintype.card X.Tet = n →
      ∀ φ, G X α ℓ φ = k ℓ * α.partitionFunction b φ := by
    refine forall_of_forall_boundary (fun X α ℓ hn φ => ?_) htet
      (fun X Y α β ℓ e B hX hY h hYv φ => ?_) hU
    · -- the empty triangulation next to one tetrahedron
      have hX : ∀ s, X.partner s = s := fun s => isEmptyElim s.1
      let T := unglued Unit fun _ => 1
      let τ : T.Shape := ⟨fun _ _ => π / 3, fun _ _ => by positivity,
        fun _ => by rw [Fin.sum_univ_three]; ring⟩
      have hT : ∀ s, T.partner s = s := fun _ => rfl
      have hTR := partner_disjointUnion_of_forall_boundary hX hT
      have h1 : Fintype.card (X.disjointUnion T).Tet = 1 := by
        show Fintype.card (X.Tet ⊕ Unit) = 1
        simp
      obtain ⟨ψ, hψ⟩ := τ.exists_partitionFunction_ne_zero hT hQ hb
      obtain ⟨χ, hχ⟩ := exists_unionTest X T φ ψ
      have key := htet (X.disjointUnion T) (α.disjointUnion τ) (ℓ + 0) h1 hTR χ
      have hα := isAdmissible_of_partner_eq hX
      have hτ := isAdmissible_of_partner_eq hT
      rw [hunion X T α τ ℓ 0 hα hτ φ ψ χ hχ, htet T τ 0 rfl hT,
        Shape.partitionFunction_disjointUnion_of_isNondegenerate hQ hb hα.isNondegenerate
          hτ.isNondegenerate α τ φ ψ χ hχ, hk] at key
      refine mul_right_cancel₀ (mul_ne_zero (hk0 0) hψ) ?_
      linear_combination key
    · let ψ : 𝓢(Y.BoundaryFace → ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (LinearEquiv.funCongrLeft ℝ ℝ B).toContinuousLinearEquiv φ
      have hψ : ∀ y, ψ y = φ fun s => y (B s) := fun y => rfl
      rw [← hiso X Y α β ℓ B hX hY ⟨e, h⟩ φ ψ hψ, hYv,
        Shape.partitionFunction_of_isIsomorphism h hY.isNondegenerate.1 ψ]
      simp only [hψ, Equiv.symm_apply_apply]
  -- gluing
  let X₀ := unglued X.Tet fun t => X.sign t
  let α₀ : X₀.Shape := ungluedShape α X.Tet id
  have h : α₀.IsGluing α (Equiv.refl X.Tet) :=
    ⟨fun t => ⟨rfl, rfl⟩, fun s hs => absurd rfl hs⟩
  have hX₀ : X₀.IsAdmissible := isAdmissible_of_partner_eq fun _ => rfl
  choose ψ hψ using h.exists_gluingTest φ
  refine tendsto_nhds_unique (hglue X₀ X α₀ α ℓ _ h hX₀ hX φ ψ hψ) ?_
  simp only [hcut _ X₀ α₀ ℓ (fun _ => rfl) rfl]
  exact (h.tendsto_partitionFunction_of_isNondegenerate hQ hb hX₀.isNondegenerate
    hX.isNondegenerate φ ψ hψ).const_mul _

end OrderedTriangulation

end QuantumTeichmuller

end
