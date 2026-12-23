import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldDegree.Linking
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoreEdgeMeridian

/-!
# An edge along the axis of a tube

A cochain without coboundary off a set that a positive tube meets in its axis has the same value
on a triangle and on a circle about the axis, and where an edge of tetrahedra forming a fundamental
cycle runs along the axis the loop of the halves of its dual edges has minus or plus that value.

## Main results

* `Canon.evalChain_coreTriangleLoop_eq_circle`
* `Canon.evalChain_centreEdge_axis`
-/

noncomputable section

open Set Function Module Topology
open scoped Manifold

namespace Canon

/-- A plane into the disc of a tube at a parameter. -/
def discAt (y : ℝ) : C(EuclideanSpace ℝ (Fin 2), ℝ × ℂ) :=
  ⟨fun v ↦ (y, ⟨v 0, v 1⟩), by
    refine continuous_const.prodMk (Complex.equivRealProdCLM.symm.continuous.comp
      (g := fun q : ℝ × ℝ ↦ (⟨q.1, q.2⟩ : ℂ)) (Continuous.prodMk ?_ ?_)) <;> fun_prop⟩

variable {M : Type} [TopologicalSpace M]

/-- A cochain without coboundary off a set met by a tube in its axis has the value of the triangle
about the axis on the circle about it. -/
theorem evalChain_coreTriangleLoop_eq_circle {Φ : C(ℝ × ℂ, M)} {K : Set M}
    (hK : ∀ p, Φ p ∈ K → p.2 = 0) {f : SingularSimplex M 1 → ℤ}
    (hf : ∀ w ∈ chainsWithin Kᶜ 2, evalChain f (singularBoundary M 1 w) = 0) (y : ℝ) :
    evalChain f (coreTriangleLoop Φ y) =
      evalChain f (pushChain (Φ.comp (discAt y)) 1 (FieldDegree.arc 0 1)) := by
  let G : C(EuclideanSpace ℝ (Fin 2), M) := Φ.comp (discAt y)
  have hG : MapsTo G ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) Kᶜ := fun v hv h ↦
    hv (by
      have h0 := hK _ h
      ext k
      fin_cases k
      exacts [congrArg Complex.re h0, congrArg Complex.im h0])
  obtain ⟨w, hw, hwe⟩ := FieldDegree.exists_boundary_circle_sub_triangle
  have hface : ∀ i : Fin 3,
      pushChain G 1 (SingularSimplex.toChain (FieldDegree.triangle.face i)) =
        tubePiece Φ (coreTriangle y ∘ i.succAbove) := fun i ↦ by
    rw [pushChain_toChain]
    refine congrArg SingularSimplex.toChain (ContinuousMap.ext fun s ↦ congrArg Φ ?_)
    show ((y, ⟨(FieldDegree.triangle.face i s) 0, (FieldDegree.triangle.face i s) 1⟩) : ℝ × ℂ) = _
    rw [show FieldDegree.triangle.face i s =
        straightSimplex (FieldDegree.triangleVertices ∘ i.succAbove) s from
      (straightSimplex_comp _ i.succAbove s).symm]
    have hs := stdSimplex.sum_eq_one s
    rw [Fin.sum_univ_two] at hs
    fin_cases i <;>
      simp [straightSimplex_apply, Fin.sum_univ_two, FieldDegree.triangleVertices, coreTriangle,
        Prod.ext_iff, Complex.ext_iff, Fin.succAbove] <;> linear_combination -y * hs
  have htri : pushChain G 1 (singularBoundary _ 1 FieldDegree.triangle.toChain) =
      coreTriangleLoop Φ y := by
    rw [singularBoundary_toChain, map_sum, Fin.sum_univ_three]
    simp only [map_zsmul, hface]
    rw [coreTriangleLoop,
      show coreTriangle y ∘ (0 : Fin 3).succAbove = ![coreTriangle y 1, coreTriangle y 2] from
        funext fun l ↦ by fin_cases l <;> rfl,
      show coreTriangle y ∘ (1 : Fin 3).succAbove = ![coreTriangle y 0, coreTriangle y 2] from
        funext fun l ↦ by fin_cases l <;> rfl,
      show coreTriangle y ∘ (2 : Fin 3).succAbove = ![coreTriangle y 0, coreTriangle y 1] from
        funext fun l ↦ by fin_cases l <;> rfl]
    simp [sub_eq_add_neg]
  have h0 := hf _ (pushChain_mem_chainsWithin G hG hw)
  rw [← pushChain_singularBoundary, hwe, map_sub, map_sub, htri, sub_eq_zero] at h0
  exact h0.symm

variable [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : ManifoldOrientation (𝓡 3) M} {ι κ E : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  [DecidableEq E] {n : ι → ℤ} {φ : ι → Fin 4 → κ} {φ' : κ → Fin 3 → E} {e : E}
  {s : ι → SingularSimplex M 3} {ρ : κ → SingularSimplex M 2} {u : ι → Fin 2 → Fin 4}

/-- Round an edge along the axis of a positive tube, injective over intervals of length one and
meeting a set in its axis alone, the loop of the halves of the dual edges has minus or plus the
value of the triangle about the axis, as the edge runs forwards or backwards, under every cochain
without coboundary off the set. -/
theorem evalChain_centreEdge_axis {Φ : C(ℝ × ℂ, M)}
    (hinj : ∀ x : ℝ, InjOn Φ (Ioo (x - 1 / 2) (x + 1 / 2) ×ˢ univ)) (hopen : IsOpenMap Φ)
    (hΦ : ∀ x, IsPositiveTubeAt o Φ x) {K : Set M} (hKΦ : ∀ p, Φ p ∈ K ↔ p.2 = 0)
    (hs : ∀ t k, (s t).face k = ρ (φ t k))
    (hcyc : ∀ G, ∑ t, ∑ k : Fin 4, (if φ t k = G then (-1) ^ (k : ℕ) * n t else 0) = 0)
    (hdd : ∀ t, ∑ k : Fin 4, (-1) ^ (k : ℕ) *
      ∑ j : Fin 3, (if φ' (φ t k) j = e then (-1) ^ (j : ℕ) else (0 : ℤ)) = 0)
    (hu : ∀ t k j, φ' (φ t k) j = e → k.succAbove ∘ j.succAbove = u t)
    (hfund : IsFundamentalCycle o (∑ t, n t • SingularSimplex.toChain (s t)))
    (hK : ∀ t k j z, φ' (φ t k) j = e → (∀ i, 0 < z (Fin.succAbove k i)) → s t z ∉ K)
    {f : SingularSimplex M 1 → ℤ}
    (hf : ∀ w ∈ chainsWithin Kᶜ 2, evalChain f (singularBoundary M 1 w) = 0)
    {v : ℤ} (hv : ∀ y, evalChain f (coreTriangleLoop Φ y) = v)
    (θ : C(ClosedSimplex 1, ℝ)) (hθ : Injective θ)
    (hγ : ∀ t k j P, φ' (φ t k) j = e → s t (stdSimplex.map (u t) P) = Φ (θ P, 0))
    {te : ClosedSimplex 1} (hte : ∀ i, 0 < te i)
    (hq : ∀ t z, s t z = Φ (θ te, 0) → z = stdSimplex.map (u t) te ∧
      ∀ k, (∀ i, u t i ≠ k) → ∃ j, φ' (φ t k) j = e) :
    evalChain f (∑ t, ∑ k : Fin 4, dualEdgeWeight n φ φ' e t k •
        SingularSimplex.toChain (centreEdge (s t) k)) =
      (if θ (simplexVertex 0) < θ (simplexVertex 1) then -1 else 1) * v := by
  have hte1 : 0 < te 1 ∧ te 1 < 1 :=
    ⟨hte 1, by linarith [hte 0, (Fin.sum_univ_two _).symm.trans (stdSimplex.sum_eq_one te)]⟩
  let pr : ClosedSimplex 1 ≃ₜ unitInterval := stdSimplexHomeomorphUnitInterval
  have hpr : ∀ R, (pr R : ℝ) = R 1 := fun R ↦ rfl
  let θ' : unitInterval → ℝ := θ ∘ pr.symm
  have hθ'c : Continuous θ' := θ.continuous.comp pr.symm.continuous
  have hmono : StrictMono θ' ∨ StrictAnti θ' :=
    hθ'c.strictMono_of_inj (hθ.comp pr.symm.injective)
  set x := θ te with hx
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 (hθ'c.continuousAt (x := pr te)) (1 / 2)
    (by norm_num)
  set d := min (δ / 2) (min (te 1) (1 - te 1))
  have hd : 0 < d ∧ d < δ ∧ d ≤ te 1 ∧ d ≤ 1 - te 1 :=
    ⟨lt_min (by positivity) (lt_min hte1.1 (by linarith)),
      (min_le_left _ _).trans_lt (by linarith), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  let P := pr.symm ⟨te 1 - d, by linarith, by linarith⟩
  let Q := pr.symm ⟨te 1 + d, by linarith, by linarith⟩
  have hP1 : P 1 = te 1 - d := by rw [← hpr, Homeomorph.apply_symm_apply]
  have hQ1 : Q 1 = te 1 + d := by rw [← hpr, Homeomorph.apply_symm_apply]
  have hin : ∀ R, |R 1 - te 1| ≤ d → θ R ∈ Ioo (x - 1 / 2) (x + 1 / 2) := fun R hR ↦ by
    have h : |θ R - x| < 1 / 2 := by
      simpa [θ', Real.dist_eq, hx] using hball (x := pr R) (by
        rw [Subtype.dist_eq, hpr, hpr, Real.dist_eq]; exact hR.trans_lt hd.2.1)
    exact ⟨by linarith [(abs_lt.1 h).1], by linarith [(abs_lt.1 h).2]⟩
  have hsign : (θ P - x) * (θ Q - x) < 0 ∧
      (θ P < θ Q ↔ θ (simplexVertex 0) < θ (simplexVertex 1)) := by
    have e : ∀ R, θ R = θ' (pr R) := fun R ↦ by simp [θ']
    have l1 : pr P < pr te := show (pr P : ℝ) < pr te by rw [hpr, hpr, hP1]; linarith
    have l2 : pr te < pr Q := show (pr te : ℝ) < pr Q by rw [hpr, hpr, hQ1]; linarith
    have l3 : pr (simplexVertex 0) < pr (simplexVertex 1) :=
      show (pr (simplexVertex 0) : ℝ) < pr (simplexVertex 1) by
        rw [hpr, hpr]; simp [simplexVertex]
    rw [hx, e P, e Q, e te, e (simplexVertex 0), e (simplexVertex 1)]
    rcases hmono with h | h
    · exact ⟨mul_neg_of_neg_of_pos (sub_neg.2 (h l1)) (sub_pos.2 (h l2)),
        iff_of_true (h (l1.trans l2)) (h l3)⟩
    · exact ⟨mul_neg_of_pos_of_neg (sub_pos.2 (h l1)) (sub_neg.2 (h l2)),
        iff_of_false (h (l1.trans l2)).not_gt (h l3).not_gt⟩
  have key := evalChain_centreEdge_loop (Φ := Φ) (convex_Ioo (x - 1 / 2) (x + 1 / 2))
    isOpen_Ioo (hinj x) hopen hs hcyc hdd hu hfund (fun p _ ↦ hKΦ p) hK hf
    (γ := fun P ↦ Φ (θ P, 0)) hγ hte hq
    (P := P) (Q := Q) (by linarith [hP1]) (by linarith [hQ1])
    (fun R h1 h2 ↦ ⟨(θ R, 0), ⟨hin R (abs_le.2 ⟨by linarith [hP1], by linarith [hQ1]⟩), trivial⟩,
      rfl⟩)
    (x := x) (a := θ P) (b := θ Q) rfl rfl rfl
    (hin P (by rw [hP1, abs_le]; constructor <;> linarith))
    (hin Q (by rw [hQ1, abs_le]; constructor <;> linarith)) hsign.1 (hΦ x)
  rw [key, hv]
  simp only [← hsign.2]

end Canon

end
