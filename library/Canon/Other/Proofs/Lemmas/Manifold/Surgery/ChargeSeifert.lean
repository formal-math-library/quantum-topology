import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeTurn
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeTurned
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldInvariantModB
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldInvariantTubes

/-!
# The charge on Seifert chains of the tubes

A chain in the complement of a link bounded by a longitude with multiples of the meridians of
thin tubes sweeps the locus of adapted fields as often as the component links it, the meridians
being null-homotopic off the locus. So the charge is twice the invariant of an adapted field less
one integer for each boundary cycle and filling.

## Main results

* `Canon.Link.IsChargeField.fieldInvariant_sub_turned_tubeBoundary`
* `Canon.Link.IsSurgeryGluing.exists_charge_eq_two_mul_sub`
-/

noncomputable section

open scoped Manifold ContDiff Topology Real
open Set Filter Metric

namespace Canon.Link

open FieldDegree

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
  {L C : Link} {o : ManifoldOrientation (𝓡 3) M} {τ : Fin L.numComponents → ℝ × ℂ →
      (EuclideanSpace ℝ (Fin 3))}
  {ψ : SphereThree → M} {σ : Fin L.numComponents → ℝ × ℂ → M} {v : NonsingularVectorField 3 M}
  {w : ∀ x : M, TangentSpace (𝓡 3) x}

/-- The image of a loop that runs in a simply connected space has cocycle zero. -/
theorem linkingCocycle_map_loop_eq_zero {D : Type} [TopologicalSpace D] [SimplyConnectedSpace D]
    {p : D} (l : Path p p) {f : D → ↥(C.sphereImage)ᶜ} (hf : Continuous f)
    (j : Fin C.numComponents) :
    C.linkingCocycle j (Hurewicz.pathSimplex (l.map hf)) = 0 :=
  (C.linkingCocycle_homotopic j ((SimplyConnectedSpace.paths_homotopic l (Path.refl p)).map
    ⟨f, hf⟩)).trans (C.linkingCocycle_refl j (f p))

/-- On a chain bounded by a longitude and multiples of meridians in thin tubes the invariants of an
adapted field and of its turn differ by the charge. -/
theorem IsChargeField.fieldInvariant_sub_turned_tubeBoundary (hg : L.IsSurgeryGluing o τ ψ σ)
    (hc : L.IsChargeField τ ψ σ v w C) (h : ∀ i j, AreDisjointLoops (C.curve j) (L.curve i))
    {i : Fin L.numComponents} {a : Fin L.numComponents → ℤ} {r : ℝ} (hr : 0 < r)
    (hr4 : r < 1 / 4) {S cb : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
        (hS : S ∈ chainsWithin L.complement 2)
    (hSb : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S = tubeBoundary hg.tubes i a r)
    (hcb : cb ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2)
    (hb : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 cb = fieldPush
        (pullVector (ψ ∘ toSphereThree) fun q => v q) 1
      (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S)) :
    fieldInvariant (pullVector (ψ ∘ toSphereThree) fun q => v q) S cb 0 -
        fieldInvariant (FieldDegree.turnedField (pullVector (ψ ∘ toSphereThree) fun q => v q)
          (pullVector (ψ ∘ toSphereThree) w) (turnWeight τ)) S cb 0 =
      locusCharge L C h i := by
  have hρC := (hc.isTurn hg).weight_eq_one
  have hρ := hg.tubes.continuous_turnWeight.continuousOn (s := L.complement)
  have hKC : Disjoint (thinCollar τ (1 / 4)) C.image := Set.disjoint_left.2 fun x hx hxC => by
    have h1 := (hρC x hxC).self_of_nhds
    rw [hg.tubes.turnWeight_eq_zero hx] at h1
    exact zero_ne_one h1
  have hin : ∀ j t, ∀ z : ℂ, ‖z‖ < 1 → τ j (t, z) ∈ C.complement := fun j t z hz hmem => by
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [hg.tubes.core] at hmem
      exact hc.image_subset_complement hmem (mem_iUnion.2 ⟨j, t, rfl⟩)
    · exact hc.apply_notMem_locus hg t hz0 hz hmem
  have hr1 : r < 1 := by linarith
  have hnr : ∀ t : ℝ, ‖(r : ℂ) * unitPoint t‖ = r := fun t => by
    rw [norm_mul, unitPoint, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
  have hr' : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  -- the cycle off the locus
  let e : C(unitInterval, ↥C.complement) :=
    ⟨fun t => ⟨τ i (t, r), hin i t r (hr'.trans_lt hr1)⟩, ((hg.tubes.smooth i).continuous.comp
      (continuous_subtype_val.prodMk continuous_const)).subtype_mk _⟩
  have : ContractibleSpace (closedBall (0 : ℂ) r) :=
    (convex_closedBall 0 r).contractibleSpace ⟨0, mem_closedBall_self hr.le⟩
  let disc : ∀ _ : Fin L.numComponents, C(closedBall (0 : ℂ) r, ↥C.complement) := fun j =>
    ⟨fun z => ⟨τ j (0, z), hin j 0 z ((mem_closedBall_zero_iff.1 z.2).trans_lt hr1)⟩,
      ((hg.tubes.smooth j).continuous.comp
        (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
  let rim : C(unitInterval, closedBall (0 : ℂ) r) :=
    ⟨fun t => ⟨r * unitPoint t, mem_closedBall_zero_iff.2 (hnr t).le⟩, by
      unfold unitPoint; fun_prop⟩
  let mer : ∀ _ : Fin L.numComponents, C(unitInterval, ↥C.complement) := fun j => (disc j).comp rim
  let y : singularChains ↥C.complement 1 :=
    (pathSimplex e).toChain + ∑ j, a j • (pathSimplex (mer j)).toChain
  have hmer : ∀ k j, evalChain (C.linkingCocycle k)
      (pushChain C.complementMap 1 (pathSimplex (mer j)).toChain) = 0 := fun k j => by
    let l : Path (rim 0) (rim 0) := ⟨rim, rfl, Subtype.ext (by simp [rim, unitPoint])⟩
    rw [pushChain_toChain, evalChain_toChain]
    exact linkingCocycle_map_loop_eq_zero l (C.complementMap.continuous.comp (disc j).continuous) k
  have hdis : ∀ j, AreDisjointLoops (C.curve j) fun t => τ i (t, r) := fun j =>
    ⟨(C.smooth j).of_le (by simp),
      ((hg.tubes.smooth i).comp (contDiff_id.prodMk contDiff_const)).of_le (by simp),
      C.periodic j, fun t => hg.tubes.periodic i t r,
      fun s t he => hin i t r (hr'.trans_lt hr1) (mem_iUnion.2 ⟨j, s, he⟩)⟩
  rw [(hc.isTurn_of_eventuallyEq_one hg hρ hρC).fieldInvariant_sub_turned
      (fun x hx => hg.tubes.turnWeight_eq_zero hx) hKC hS
      (hSb ▸ hg.tubes.tubeBoundary_mem_thinCollar i a hr hr4) hcb hb,
    hc.turn_degree_eq hg hρ hρC _ (y := y) (by
      rw [pushChain_singularBoundary, pushChain_chainRestriction hS, hSb]
      simp only [y, map_add, map_sum, map_zsmul, pushChain_toChain]
      rfl),
    neg_neg, locusCharge]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [y, map_add, map_sum, map_zsmul, hmer, smul_zero, Finset.sum_const_zero, add_zero]
  rw [pushChain_toChain, evalChain_toChain,
    ← linkingNumber_longitude_eq_of_thin hg.tubes (fun t s hs => hin i t _ (by
      rw [norm_mul, hr', Complex.norm_real, Real.norm_of_nonneg hs.1]; nlinarith [hs.2]))
      (h i j) (hdis j),
    ← linkingNumber_comm (hdis j)]
  exact C.linkingCocycle_eq_linkingNumber j (C.complementMap.comp e) (hdis j).symm fun t => rfl

/-- For a boundary cycle of a longitude and meridians in the collars and a filling there is an
integer `d` such that the charge is `2 I - d`, `I` the invariant of an adapted field, and such that
`d` is the sum of the invariants of any field equal to the fixed one in the collars and of its
turned opposite. -/
theorem IsSurgeryGluing.exists_charge_eq_two_mul_sub (hg : L.IsSurgeryGluing o τ ψ σ)
    {i : Fin L.numComponents} {a : Fin L.numComponents → ℤ} {r : ℝ} (hr : 0 < r)
    (hr4 : r < 1 / 4) {cb : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
        (hcb : cb ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2)
    (hb : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 cb =
      fieldPush (collarField τ) 1 (tubeBoundary hg.tubes i a r)) :
    ∃ d : ℤ,
      (∀ (g : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)))
          (P : Finset (EuclideanSpace ℝ (Fin 3))), IsSingularField L.complement g P →
        EqOn g (collarField τ) (thinCollar τ (3 / 4)) →
        ∀ S ∈ chainsWithin (L.complement \ ↑P) 2,
          singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S = tubeBoundary hg.tubes i a r → ∀ η :
              singularChains (EuclideanSpace ℝ (Fin 3)) 1,
          fieldInvariant (FieldDegree.turnedField g (collarRadial τ) (turnWeight τ)) S cb (-η) +
            fieldInvariant g S cb η = d) ∧
      ∀ (v : NonsingularVectorField 3 M) (w : ∀ x : M, TangentSpace (𝓡 3) x) (C : Link)
        (h : ∀ i j, AreDisjointLoops (C.curve j) (L.curve i)),
        L.IsChargeField τ ψ σ v w C →
        ∀ S ∈ chainsWithin L.complement 2,
          singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S = tubeBoundary hg.tubes i a r →
          locusCharge L C h i =
            2 * fieldInvariant (pullVector (ψ ∘ toSphereThree) fun q => v q) S cb 0 - d := by
  have hl := hg.tubes.tubeBoundary_mem_thinCollar i a hr hr4
  obtain ⟨d, hd, hdv⟩ :=
    hg.exists_invariant_sub_turned_eq hg.tubes.tubeSign_ne_zero hl hcb hb
  refine ⟨d, hd, fun v w C h hc S hS hSb => ?_⟩
  rw [← hdv v w C hc S hS hSb, hc.fieldInvariant_sub_turned_tubeBoundary hg h hr hr4 hS hSb hcb]
  rw [hb, hSb]
  exact fieldPush_congr ((hc.eqOn_collarField hg).mono (thinCollar_mono (by norm_num))).symm hl

end Canon.Link

end
