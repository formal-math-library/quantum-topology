/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.CoefficientTransfer.BoundarySeed
import Canon.Lemmas.Cluster.CoefficientTransfer.FullRank
import Canon.Lemmas.Cluster.CoefficientTransfer.Products
import Canon.Lemmas.FurtherTheory.MarkedSurface.ArcVariable
import Canon.Lemmas.MarkedSurface.BandGraph.EssentialLoopElement
import Canon.Lemmas.MarkedSurface.SnakeGraph.BoundaryCoefficients
import Canon.MarkedSurface.BandGraph.Collection

/-!
# The bangles basis from the lambda lengths

With the boundary segments as coefficients, the values of the snake and band graphs with all
labels weighted are, up to monomials in the boundary weights, the values at one seed of full rank
of homogeneous Laurent polynomials.  So if the products over compatible collections of these
values are independent over the Laurent polynomials in the boundary weights and span the
products of the values of arcs, and the values of loops are combinations of those products, then
the bangles are a basis of the cluster algebra at every seed of full rank.

## Main results

* `MarkedSurface.bangles_basis_of_weights`: the bangles basis from the weighted values.
-/

open Set Function Cluster ClusterAlgebra
open scoped Manifold ContDiff Classical

noncomputable section

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M}
  {P F : Type*} [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {S₀ : SemifieldSeed P F (Fin n)}

omit [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- A product with multiplicities of evaluations up to coefficients. -/
theorem finsuppProd_eq_coeff_mul {τ : Type*} (m : τ →₀ ℕ) {v : τ → F} {p : τ → P}
    {G : τ → AddMonoidAlgebra ℤ ((Fin n → ℤ) × (Fin n → ℤ))}
    (h : ∀ t, v t = SemifieldSeed.coeff (p t) * S₀.laurentEval (G t)) :
    (m.prod fun t k => v t ^ k) = SemifieldSeed.coeff (m.prod fun t k => p t ^ k) *
      S₀.laurentEval (m.prod fun t k => G t ^ k) := by
  simp only [map_finsuppProd, map_pow, ← Finsupp.prod_mul, ← mul_pow, ← h]

/-- **The variable of an arc outside the triangulation from any crossing sequence**, without
punctures. -/
theorem exists_eq_coeff_mul_snakeNumerator (hS : IsBordered o M)
    (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (R : Realisation o T) (hB₀ : S₀.B = R.matrix)
    {φ : {z : F // z ∈ S₀.clusterVariables} → TaggedArc (𝓡∂ 2) M}
    (hφ : IsClusterArcCorrespondence T S₀ φ) {a : Arc (𝓡∂ 2) M → F}
    (ha : ∀ z, a (φ z).arc = z.1) {γ : Arc (𝓡∂ 2) M} (hγ : γ ∉ range T) {d : ℕ}
    {c : CrossingPath R.triangulation.side d} (hc : c.IsCrossingSequence γ)
    {Pmin : Finset c.SnakeEdge} (hmin : c.IsMinimalMatching Pmin)
    {J : Finset c.SnakeEdge → Finset (Fin d)}
    (hJ : ∀ Q, c.IsPerfectMatching Q → c.IsHeightSet Pmin Q (J Q)) :
    ∃ p : P, a γ = SemifieldSeed.coeff p * S₀.laurentEval (c.snakeNumerator J) := by
  obtain ⟨z, rfl⟩ := (hφ.bijective_arc hbd).2 γ
  obtain ⟨V, hV, -, hsum⟩ := exists_arcElement hS R hB₀
  obtain ⟨s, -, -, hs⟩ := hsum _ hγ d c hc Pmin hmin J hJ
  rw [← (hV φ hφ).1 z (TaggedArc.notched_eq_empty_of_boundary hbd _), arcWeight_eq hbd R,
    arcCoefficient_eq hbd R] at hs
  refine ⟨s⁻¹, ?_⟩
  have hne : ∀ q : P, SemifieldSeed.coeff (F := F) q ≠ 0 := fun q =>
    ((Group.isUnit q).map _).ne_zero
  have hx : ∏ j, S₀.x (c.label j) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => S₀.algebraicIndependent.ne_zero _
  refine mul_left_cancel₀ (mul_ne_zero (hne s) hx) ?_
  rw [ha]
  refine hs.trans ((c.laurentEval_snakeNumerator S₀ J).symm.trans ?_)
  rw [map_inv]
  field_simp [hne s]

/-- **The element of a loop from any closed path of the loop.** -/
theorem IsLoopElement.exists_eq_coeff_mul_loopNumerator {R : Realisation o T}
    {ℓ : EssentialLoop (𝓡∂ 2) M} {ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})}
    (hζ : ℓ.IsParametrisation ζ) {z : F} (h : IsLoopElement R S₀ ζ 0 z) (hS : IsBordered o M)
    (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hT : Injective T)
    (hTri : IsIdealTriangulation (range T)) (hB₀ : S₀.B = R.matrix) {d : ℕ}
    {c : CrossingPath R.triangulation.side d} (hc : c.RunsAround ℓ) {Pmin : Finset c.SnakeEdge}
    (hmin : c.IsMinimalMatching Pmin) {J : Finset c.SnakeEdge → Finset (Fin d)}
    (hJ : ∀ Q ∈ c.goodMatchings, c.IsHeightSet Pmin Q (J Q)) :
    ∃ p : P, z = SemifieldSeed.coeff p * S₀.laurentEval (c.loopNumerator hc.1.1 J) := by
  obtain ⟨s, -, hs⟩ := h.sum_goodMatchings_eq hζ hS hbd hT hTri hB₀ hc hmin hJ
  refine ⟨s⁻¹, ?_⟩
  have hne : SemifieldSeed.coeff (F := F) s ≠ 0 := ((Group.isUnit s).map _).ne_zero
  have hx : ∏ j, S₀.x (c.label j) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => S₀.algebraicIndependent.ne_zero _
  refine mul_left_cancel₀ (mul_ne_zero hne hx) (hs.trans
    ((c.laurentEval_loopNumerator S₀ hc.1 J).symm.trans ?_))
  rw [map_inv]
  field_simp

/-- **The polynomial of a curve**: homogeneous, its value at the seed is the element of the arc
or loop up to a coefficient, and its value at the seed with the boundary segments as coefficients
is the weighted value up to a coefficient. -/
theorem exists_curvePolynomial (hS : IsBordered o M) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S)
    (hT : Injective T) (hTri : IsIdealTriangulation (range T)) (R : Realisation o T)
    (hB₀ : S₀.B = R.matrix) {K : Type*} [Field K] {w : Fin n ⊕ Fin R.segmentCount → K}
    {S₁ : SemifieldSeed (FreeTropicalSemifield (Fin R.segmentCount))
      (AmbientField (FreeTropicalSemifield (Fin R.segmentCount)) (Fin n)) (Fin n)}
    (hy₁ : ∀ j, S₁.y j =
      ∏ s, FreeTropicalSemifield.generator s ^ R.labelMatrix (Sum.inr s) j)
    (f : AmbientField (FreeTropicalSemifield (Fin R.segmentCount)) (Fin n) →+* K)
    (hfw : ⇑f ∘ Sum.elim S₁.x (fun s => SemifieldSeed.coeff (FreeTropicalSemifield.generator s)) =
      w)
    {A : Arc (𝓡∂ 2) M → K} {U : EssentialLoop (𝓡∂ 2) M → K}
    (hA₀ : ∀ i, A (T i) = w (Sum.inl i))
    (hA : ∀ γ ∉ range T, ∃ (d : ℕ) (c : CrossingPath R.triangulation.side d),
      c.IsCrossingSequence γ ∧ A γ = c.snakeValue w)
    (hU : ∀ ℓ, ∃ (d : ℕ) (c : CrossingPath R.triangulation.side d),
      c.RunsAround ℓ ∧ U ℓ = c.bandValue w)
    {φ : {z : F // z ∈ S₀.clusterVariables} → TaggedArc (𝓡∂ 2) M}
    (hφ : IsClusterArcCorrespondence T S₀ φ) {a : Arc (𝓡∂ 2) M → F}
    (ha : ∀ z, a (φ z).arc = z.1) (haT : ∀ i, a (T i) = S₀.x i)
    {u : EssentialLoop (𝓡∂ 2) M → F}
    (hu : ∀ ℓ, ∃ ζ, ℓ.IsParametrisation ζ ∧ IsLoopElement R S₀ ζ 0 (u ℓ))
    (c : CurveClass (𝓡∂ 2) M) :
    ∃ (G : AddMonoidAlgebra ℤ ((Fin n → ℤ) × (Fin n → ℤ))) (δ : Fin n → ℤ) (p : P)
      (p₁ : FreeTropicalSemifield (Fin R.segmentCount)),
      IsHomogeneousFor R.matrix δ G ∧
      Sum.elim a u c = SemifieldSeed.coeff p * S₀.laurentEval G ∧
      Sum.elim A U c = f (SemifieldSeed.coeff p₁ * S₁.laurentEval G) := by
  have hfold := R.not_isFolded_of_boundary hbd
  have hfx : ∀ i, f (S₁.x i) = w (Sum.inl i) := fun i => congrFun hfw (Sum.inl i)
  revert c
  rintro (γ | ℓ)
  · by_cases hγ : γ ∈ range T
    · obtain ⟨i, rfl⟩ := hγ
      refine ⟨AddMonoidAlgebra.single (fun j => if j = i then 1 else 0, 0) 1, _, 1, 1,
        IsHomogeneousFor.single _ _, ?_, ?_⟩ <;>
        simp [SemifieldSeed.laurentEval_single, SemifieldSeed.monomial, haT, hA₀, hfx,
          apply_ite, Finset.prod_ite_eq']
    · obtain ⟨d, c, hc, hval⟩ := hA γ hγ
      have hd : 0 < d := hc.one_le hγ
      obtain ⟨Pmin, hmin, -⟩ := c.existsUnique_isMinimalMatching hd
      choose! J hJ using fun Q hQ => (c.existsUnique_isHeightSet (P := Q) hmin hQ).exists
      obtain ⟨p, hp⟩ :=
        exists_eq_coeff_mul_snakeNumerator hS hbd R hB₀ hφ ha hγ hc hmin hJ
      obtain ⟨p₁, hp₁⟩ := c.exists_sum_perfectMatchings_div_eq S₁ _ hy₁ hd hmin hJ
      refine ⟨c.snakeNumerator J, _, p, p₁, c.isHomogeneousFor_snakeNumerator hfold hd hmin hJ,
        hp, ?_⟩
      rw [← hp₁, Sum.elim_inl, hval, ← hfw, ← c.map_snakeValue f]
      rfl
  · obtain ⟨d, c, hc, hval⟩ := hU ℓ
    obtain ⟨Pmin, hmin, -⟩ := c.existsUnique_isMinimalMatching hc.1.1
    choose! J hJ using fun Q (hQ : Q ∈ c.goodMatchings) =>
      (c.existsUnique_isHeightSet hmin (show c.IsPerfectMatching Q by
        simpa [CrossingPath.perfectMatchings] using (Finset.mem_filter.1 hQ).1)).exists
    obtain ⟨ζ, hζ, huℓ⟩ := hu ℓ
    obtain ⟨p, hp⟩ :=
      huℓ.exists_eq_coeff_mul_loopNumerator hζ hS hbd hT hTri hB₀ hc hmin hJ
    obtain ⟨p₁, hp₁⟩ := c.exists_bandValue_eq S₁ _ hy₁ hc.1 hmin hJ
    refine ⟨c.loopNumerator hc.1.1 J, _, p, p₁,
      c.isHomogeneousFor_loopNumerator hfold hc.1.1 hmin hJ, hp, ?_⟩
    rw [← hp₁, Sum.elim_inr, hval, ← hfw, ← c.map_bandValue f]

/-- **The bangles basis from the values with all labels weighted.**  Let `w` be algebraically
independent weights of all labels, let `A` and `U` give each arc and loop the value of one of its
snake and band graphs, let the bangles of these values be independent over the Laurent
polynomials in the boundary weights and span the products of arc values, and let each loop value
be a combination of those products.  Then at every seed of full rank the bangles are a basis. -/
theorem bangles_basis_of_weights (hS : IsBordered o M) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S)
    (hT : Injective T) (hTri : IsIdealTriangulation (range T)) (R : Realisation o T)
    {K : Type*} [Field K] {w : Fin n ⊕ Fin R.segmentCount → K} (hw : AlgebraicIndependent ℤ w)
    (A : Arc (𝓡∂ 2) M → K) (U : EssentialLoop (𝓡∂ 2) M → K)
    (hA₀ : ∀ i, A (T i) = w (Sum.inl i))
    (hA : ∀ γ ∉ range T, ∃ (d : ℕ) (c : CrossingPath R.triangulation.side d),
      c.IsCrossingSequence γ ∧ A γ = c.snakeValue w)
    (hU : ∀ ℓ, ∃ (d : ℕ) (c : CrossingPath R.triangulation.side d),
      c.RunsAround ℓ ∧ U ℓ = c.bandValue w)
    (hind : LinearIndependent ℤ
      fun t : CompatibleCollection (𝓡∂ 2) M × (Fin R.segmentCount → ℤ) =>
        (∏ s, w (Sum.inr s) ^ t.2 s) * CompatibleCollection.bangleProd A U t.1)
    (hspan : ∀ m : Arc (𝓡∂ 2) M →₀ ℕ, (m.prod fun γ k => A γ ^ k) ∈ Submodule.span ℤ
      (range fun t : CompatibleCollection (𝓡∂ 2) M × (Fin R.segmentCount → ℤ) =>
        (∏ s, w (Sum.inr s) ^ t.2 s) * CompatibleCollection.bangleProd A U t.1))
    (hloop : ∀ ℓ, U ℓ ∈ Submodule.span ℤ
      (range fun t : (Arc (𝓡∂ 2) M →₀ ℕ) × (Fin R.segmentCount → ℤ) =>
        (∏ s, w (Sum.inr s) ^ t.2 s) * t.1.prod fun γ k => A γ ^ k))
    {m : ℕ} {gen : Fin m → P} (hgen : IsTropicalSemifield gen)
    (C : Matrix (Fin m) (Fin n) ℤ) (hB₀ : S₀.B = R.matrix)
    (hy₀ : ∀ j, S₀.y j = ∏ i, gen i ^ C i j)
    (hrank : ((Matrix.fromRows S₀.B C).map (fun z : ℤ => (z : ℚ))).rank = n) :
    (∃ φ, IsClusterArcCorrespondence T S₀ φ ∧ Bijective fun z => (φ z).arc) ∧
    (∀ ℓ : EssentialLoop (𝓡∂ 2) M,
      ∃! z, ∃ ζ, ℓ.IsParametrisation ζ ∧ IsLoopElement R S₀ ζ 0 z) ∧
    ∀ (φ : {z : F // z ∈ S₀.clusterVariables} → TaggedArc (𝓡∂ 2) M)
      (a : Arc (𝓡∂ 2) M → F) (u : EssentialLoop (𝓡∂ 2) M → F),
      IsClusterArcCorrespondence T S₀ φ → (∀ z, a (φ z).arc = z.1) →
      (∀ ℓ, ∃ ζ, ℓ.IsParametrisation ζ ∧ IsLoopElement R S₀ ζ 0 (u ℓ)) →
      (∀ i, a (T i) = S₀.x i) ∧
      (∀ μ, CompatibleCollection.bangleProd a u μ ∈ S₀.clusterAlgebra) ∧
      Injective (CompatibleCollection.bangleProd a u) ∧
      LinearIndependent (MonoidAlgebra ℤ P) (CompatibleCollection.bangleProd a u) ∧
      Submodule.span (MonoidAlgebra ℤ P)
          (range (CompatibleCollection.bangleProd a u)) = S₀.clusterAlgebra.toSubmodule := by
  refine ⟨(FurtherTheory.MarkedSurface.exists_isClusterArcCorrespondence hS ⟨R, hB₀.symm⟩).imp
    fun φ hφ => ⟨hφ, hφ.bijective_arc hbd⟩, fun ℓ => ?_, fun φ a u hφ ha hu => ?_⟩
  · obtain ⟨d, c, hc, -⟩ := hU ℓ
    exact existsUnique_isLoopElement hS hbd hT hTri R hB₀ hc
  have hbij := hφ.bijective_arc hbd
  have haT := hφ.apply_arc hbd ha
  have hfold := R.not_isFolded_of_boundary hbd
  -- the seed with the boundary segments as coefficients
  obtain ⟨S₁, f, -, hy₁, hfx, hfp, hgen₁⟩ := exists_seed_of_algebraicIndependent hw
    (hB₀ ▸ S₀.skewSymmetrizable) (Matrix.of fun s j => R.labelMatrix (Sum.inr s) j)
  let P₁ := FreeTropicalSemifield (Fin R.segmentCount)
  have hfw : ⇑f ∘ Sum.elim S₁.x
      (fun s => SemifieldSeed.coeff (FreeTropicalSemifield.generator s)) = w :=
    funext fun l => by
      cases l <;> simp [hfx, hfp, FreeTropicalSemifield.generator, Finsupp.single_apply]
  have hS₀ : Injective fun e : Fin n → ℤ => (R.matrix.mulVec e, ∏ j, S₀.y j ^ e j) :=
    hB₀ ▸ injective_mulVec_prod_of_rank hgen hy₀ (by simpa using hrank)
  have hS₁ : Injective fun e : Fin n → ℤ => (R.matrix.mulVec e, ∏ j, S₁.y j ^ e j) := by
    refine injective_mulVec_prod_of_rank hgen₁ hy₁ ?_
    rw [← R.rank_labelMatrix hbd]
    congr 2
    ext (i | s) j
    exacts [(R.labelMatrix_inl hfold i j).symm, rfl]
  choose G δ p p₁ hG hp hp₁ using
    exists_curvePolynomial hS hbd hT hTri R hB₀ hy₁ f hfw hA₀ hA hU hφ ha haT hu
  let E : (CurveClass (𝓡∂ 2) M →₀ ℕ) → AddMonoidAlgebra ℤ ((Fin n → ℤ) × (Fin n → ℤ)) :=
    fun m => m.prod fun c k => G c ^ k
  let Eμ : CompatibleCollection (𝓡∂ 2) M → AddMonoidAlgebra ℤ ((Fin n → ℤ) × (Fin n → ℤ)) :=
    fun μ => E μ.1
  let Ea : (Arc (𝓡∂ 2) M →₀ ℕ) → AddMonoidAlgebra ℤ ((Fin n → ℤ) × (Fin n → ℤ)) :=
    fun m => m.prod fun γ k => G (Sum.inl γ) ^ k
  let qμ : CompatibleCollection (𝓡∂ 2) M → P := fun μ => μ.1.prod fun c k => p c ^ k
  let qa : (Arc (𝓡∂ 2) M →₀ ℕ) → P := fun m => m.prod fun γ k => p (Sum.inl γ) ^ k
  let rμ : CompatibleCollection (𝓡∂ 2) M → P₁ := fun μ => μ.1.prod fun c k => p₁ c ^ k
  let ra : (Arc (𝓡∂ 2) M →₀ ℕ) → P₁ := fun m => m.prod fun γ k => p₁ (Sum.inl γ) ^ k
  have hbμ : ∀ μ, CompatibleCollection.bangleProd a u μ =
      SemifieldSeed.coeff (qμ μ) * S₀.laurentEval (Eμ μ) :=
    fun μ => finsuppProd_eq_coeff_mul μ.1 hp
  have hba : ∀ m, (m.prod fun γ k => a γ ^ k) =
      SemifieldSeed.coeff (qa m) * S₀.laurentEval (Ea m) :=
    fun m => finsuppProd_eq_coeff_mul m fun γ => hp (Sum.inl γ)
  have hBμ : ∀ μ, CompatibleCollection.bangleProd A U μ =
      f (SemifieldSeed.coeff (rμ μ) * S₁.laurentEval (Eμ μ)) := fun μ => by
    rw [← finsuppProd_eq_coeff_mul μ.1 fun _ => rfl, map_finsuppProd]
    exact Finsupp.prod_congr fun c _ => by rw [map_pow, ← hp₁]
  have hBa : ∀ m, (m.prod fun γ k => A γ ^ k) =
      f (SemifieldSeed.coeff (ra m) * S₁.laurentEval (Ea m)) := fun m => by
    rw [← finsuppProd_eq_coeff_mul m fun _ => rfl, map_finsuppProd]
    exact Finsupp.prod_congr fun γ _ => by rw [map_pow, ← hp₁]; rfl
  let δμ : CompatibleCollection (𝓡∂ 2) M → Fin n → ℤ := fun μ => μ.1.sum fun c k => k • δ c
  let δa : (Arc (𝓡∂ 2) M →₀ ℕ) → Fin n → ℤ := fun m => m.sum fun γ k => k • δ (Sum.inl γ)
  have hEμ : ∀ μ, IsHomogeneousFor R.matrix (δμ μ) (Eμ μ) := fun μ =>
    IsHomogeneousFor.finsuppProd hG μ.1
  have hEa : ∀ m, IsHomogeneousFor R.matrix (δa m) (Ea m) :=
    IsHomogeneousFor.finsuppProd fun γ => hG (Sum.inl γ)
  clear_value Eμ Ea qμ qa rμ ra δμ δa
  -- independence
  have hli₁ : LinearIndependent (MonoidAlgebra ℤ P₁) fun μ => S₁.laurentEval (Eμ μ) :=
    S₁.linearIndependent_laurentEval_of_map f hfp hBμ hind
  have hli : LinearIndependent (MonoidAlgebra ℤ P) (CompatibleCollection.bangleProd a u) := by
    rw [funext hbμ]
    exact SemifieldSeed.linearIndependent_coeff_mul
      (S₀.linearIndependent_laurentEval hS₀ hEμ
        (S₁.linearIndependent_shift_of_laurentEval hS₁ hEμ hli₁)) qμ
  -- the products of arcs and the loops
  set N := Submodule.span (MonoidAlgebra ℤ P)
    (range (CompatibleCollection.bangleProd a u)) with hNdef
  have hN : N = Submodule.span (MonoidAlgebra ℤ P) (range fun μ => S₀.laurentEval (Eμ μ)) := by
    rw [hNdef, funext hbμ]
    exact SemifieldSeed.span_coeff_mul_eq qμ
  have hmono : ∀ m : Arc (𝓡∂ 2) M →₀ ℕ, (m.prod fun γ k => a γ ^ k) ∈ N := fun m => by
    rw [hN, hba, SemifieldSeed.coeff_mul_eq_smul]
    refine Submodule.smul_mem _ _ (S₀.laurentEval_mem_span
      (S₁.mem_span_of_laurentEval_mem_span hS₁ hEμ (hEa m) ?_))
    exact S₁.laurentEval_mem_span_of_map f hfp hBμ (q := ra m) (hBa m ▸ hspan m)
  have haA : ∀ γ, a γ ∈ S₀.clusterAlgebra := fun γ => by
    obtain ⟨z, rfl⟩ := hbij.2 γ
    exact ha z ▸ Algebra.subset_adjoin z.2
  have hmonoA : ∀ m : Arc (𝓡∂ 2) M →₀ ℕ, (m.prod fun γ k => a γ ^ k) ∈ S₀.clusterAlgebra :=
    fun m => prod_mem fun γ _ => pow_mem (haA γ) _
  have huA : ∀ ℓ, u ℓ ∈ S₀.clusterAlgebra := fun ℓ => by
    rw [show u ℓ = Sum.elim a u (Sum.inr ℓ) from rfl, hp]
    rw [SemifieldSeed.coeff_mul_eq_smul, ← Subalgebra.mem_toSubmodule]
    refine Submodule.smul_mem _ _ ?_
    have hle : Submodule.span (MonoidAlgebra ℤ P) (range fun m => S₀.laurentEval (Ea m)) ≤
        S₀.clusterAlgebra.toSubmodule := by
      rw [← SemifieldSeed.span_coeff_mul_eq qa, ← funext hba, Submodule.span_le]
      rintro _ ⟨m, rfl⟩
      exact hmonoA m
    refine hle (S₀.laurentEval_mem_span
      (S₁.mem_span_of_laurentEval_mem_span hS₁ hEa (hG _) ?_))
    exact S₁.laurentEval_mem_span_of_map f hfp hBa (q := p₁ (Sum.inr ℓ))
      (hp₁ (Sum.inr ℓ) ▸ hloop ℓ)
  have hmem : ∀ μ, CompatibleCollection.bangleProd a u μ ∈ S₀.clusterAlgebra := fun μ =>
    prod_mem fun c _ => pow_mem (by rcases c with γ | ℓ; exacts [haA γ, huA ℓ]) _
  refine ⟨haT, hmem, hli.injective, hli,
    le_antisymm (Submodule.span_le.2 (range_subset_iff.2 hmem)) ?_⟩
  rw [SemifieldSeed.clusterAlgebra, Algebra.adjoin_eq_span]
  refine Submodule.span_le.2 fun z hz => ?_
  suffices ∃ m : Arc (𝓡∂ 2) M →₀ ℕ, (m.prod fun γ k => a γ ^ k) = z by
    obtain ⟨m, rfl⟩ := this
    exact hmono m
  induction hz using Submonoid.closure_induction with
  | mem z hz => exact ⟨Finsupp.single (φ ⟨z, hz⟩).arc 1, by simp [ha]⟩
  | one => exact ⟨0, Finsupp.prod_zero_index⟩
  | mul x y _ _ hx hy =>
    obtain ⟨m, rfl⟩ := hx
    obtain ⟨m', rfl⟩ := hy
    exact ⟨m + m', Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _⟩

end MarkedSurface
