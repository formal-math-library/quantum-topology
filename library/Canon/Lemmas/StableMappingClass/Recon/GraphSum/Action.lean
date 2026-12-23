/-
The action of an R-matrix as the sums given by recursion on the edges.
-/
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Comparison

/-!
# The action of an `R`-matrix by recursion on the edges

Expanding all vectors at the legs and half-edges of a graph in a basis turns the term of `RΘ` into
a sum of coloured terms, whatever the basis the edges were written in.  So `RΘ` is the sum over
`N` of `graphCoeff` at the indices of the legs, weighted by the coordinates of `R⁻¹(ψ)v`.

Route: multilinearity at every vertex, and the coordinates of a tensor in two bases.

## Main definitions

* `StableMappingClass.Recon.edgeMatrix`, `legCoeff`: the numbers of the edges and of the legs.

## Main results

* `graphTerm_eq`: the term of a graph in coloured terms.
* `isRMatrixAction_iff`: the action.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli Finset TensorProduct

noncomputable section

namespace StableMappingClass.Recon

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {η : LinearMap.BilinForm ℂ V} {r r' : ℕ}

/-- The numbers of the edges in a basis. -/
def edgeMatrix (hη : η.Nondegenerate) (R : RMatrix η) (b : Module.Basis (Fin r) ℂ V)
    (x y : ℕ × Fin r) : ℂ :=
  (b.tensorProduct b).repr (R.edgeCoeff hη x.1 y.1) (x.2, y.2)

/-- The number of the indices of the legs: the coordinates of `R⁻¹(z)v`. -/
def legCoeff (R : RMatrix η) (b : Module.Basis (Fin r) ℂ V) {n : ℕ} (v : Fin n → V)
    (p : Fin n → ℕ × Fin r) : ℂ :=
  ∏ a, b.repr (R.invCoeff (p a).1 (v a)) (p a).2

omit [FiniteDimensional ℂ V] in
/-- The coordinates of a tensor in a second basis. -/
theorem sum_repr_mul_repr_mul_repr (b : Module.Basis (Fin r) ℂ V) (b' : Module.Basis (Fin r') ℂ V)
    (t : V ⊗[ℂ] V) (j j' : Fin r') :
    ∑ i : Fin r × Fin r,
        (b.tensorProduct b).repr t i * (b'.repr (b i.1) j * b'.repr (b i.2) j') =
      (b'.tensorProduct b').repr t (j, j') := by
  conv_rhs => rw [← (b.tensorProduct b).sum_repr t, map_sum]
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Finsupp.smul_apply, Module.Basis.tensorProduct_apply',
    Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, smul_eq_mul, mul_comm (b'.repr _ j')]

omit [FiniteDimensional ℂ V] in
/-- The contraction of all edges in a second basis. -/
theorem sum_edges (b : Module.Basis (Fin r) ℂ V) (b' : Module.Basis (Fin r') ℂ V) {E : ℕ}
    (t : Fin E → V ⊗[ℂ] V) (j : Fin E × Bool → Fin r') :
    ∑ i : Fin E × Bool → Fin r, (∏ e, (b.tensorProduct b).repr (t e) (i (e, false), i (e, true))) *
        ∏ h, b'.repr (b (i h)) (j h) =
      ∏ e, (b'.tensorProduct b').repr (t e) (j (e, false), j (e, true)) := by
  classical
  let φ : (Fin E × Bool → Fin r) ≃ (Fin E → Fin r × Fin r) :=
    (Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => Equiv.boolArrowEquivProd _)
  simp only [← sum_repr_mul_repr_mul_repr b b', Fintype.prod_sum]
  refine Fintype.sum_equiv φ _ _ fun i => ?_
  rw [Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a _ => by
    simp [φ, Equiv.boolArrowEquivProd, mul_comm]

variable {M : ModuliIntersectionData.{1}}
  (W : ∀ g n, MultilinearMap ℂ (fun _ : Fin n => V) (ComplexCohomology (M.space g n)))

omit [FiniteDimensional ℂ V] in
/-- The classes at a vertex are natural and even when the family is. -/
theorem isColouredFamily_vertexCoeff (hψ : PsiGluingFacts M)
    (hWeven : ∀ g m, 2 < 2 * g + m → ∀ v, IsEvenClass (W g m v))
    (hWrel : ∀ g m, 2 < 2 * g + m → ∀ (σ : Equiv.Perm (Fin m)) v,
      ComplexCohomology.pullback (M.relabel (g := g) σ).hom (W g m v) = W g m (v ∘ σ))
    (b : Module.Basis (Fin r) ℂ V) : IsColouredFamily (vertexCoeff M W b) where
  isEvenClass g m h c := (hWeven g m h _).mul (IsEvenClass.list_prod fun a ha => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    exact (isEvenClass_of_isPureDegree even_two ⟨M.psi i, rfl⟩).pow _)
  relabel g m h σ c := by
    have hpsi : ∀ i, IsEvenClass (M.psiClass (g := g) (i : Fin m)) := fun i =>
      isEvenClass_of_isPureDegree even_two ⟨M.psi i, rfl⟩
    rw [vertexCoeff, vertexCoeff, map_mul, hWrel g m h, psiProduct, psiProduct, map_list_prod,
      List.map_ofFn]
    refine congrArg (_ * ·) ?_
    simp only [Function.comp_def, map_pow, hψ.relabel g m h]
    refine Eq.trans ?_ (prod_map_eq_prod_ofFn
      (G := fun i => M.psiClass (g := g) (i : Fin m) ^ (c (σ i)).1)
      (fun i j => ((hpsi i).pow _).commute _) (List.nodup_ofFn.2 σ.symm.injective)
      fun i => List.mem_ofFn.2 ⟨σ i, σ.symm_apply_apply i⟩)
    rw [List.map_ofFn]
    simp [Function.comp_def]

omit [FiniteDimensional ℂ V] in
/-- A power of `ψ` above the dimension kills the class at a vertex. -/
theorem vertexCoeff_eq_zero (H : IntersectionFacts M) (b : Module.Basis (Fin r) ℂ V) {g m : ℕ}
    (h : 2 < 2 * g + m) (q : Fin m → ℕ × Fin r) (a : Fin m) (ha : 3 * g + m - 2 ≤ (q a).1) :
    vertexCoeff M W b g m q = 0 := by
  rw [vertexCoeff, psiProduct, List.prod_eq_zero, mul_zero]
  exact List.mem_ofFn.2 ⟨a, H.eq_zero_of_isPureDegree h
    (IsPureDegree.pow (⟨M.psi a, rfl⟩ : IsPureDegree 2 (M.psiClass a)) _) (by omega)⟩

/-- The classes at a vertex of vectors with powers of `ψ`. -/
def vectorCoeff (g m : ℕ) (q : Fin m → ℕ × V) : ComplexCohomology (M.space g m) :=
  W g m (fun a => (q a).2) * psiProduct M fun a => (q a).1

omit [FiniteDimensional ℂ V] in
/-- **Multilinearity at all vertices**: vectors at the slots expanded in a basis. -/
theorem colouredClass_vectorCoeff (b : Module.Basis (Fin r) ℂ V) {g n : ℕ} (Γ : StableGraph g n)
    (k : Γ.Slot → ℕ) (x : Γ.Slot → V) :
    colouredClass (vectorCoeff W) Γ (fun s => (k s, x s)) =
      ∑ j : Γ.Slot → Fin r, (∏ s, b.repr (x s) (j s)) •
        colouredClass (vertexCoeff M W b) Γ (fun s => (k s, j s)) := by
  classical
  let π : ∀ w, C((∀ w, M.space (Γ.genus w) (Γ.valence w)),
      M.space (Γ.genus w) (Γ.valence w)) := fun w => ⟨fun x => x w, continuous_apply w⟩
  let T : ∀ w, (Fin (Γ.valence w) → Fin r) →
      ComplexCohomology (∀ w, M.space (Γ.genus w) (Γ.valence w)) := fun w c =>
    (∏ a, b.repr (x (Γ.slot w a)) (c a)) • ComplexCohomology.pullback (π w)
      (vertexCoeff M W b (Γ.genus w) (Γ.valence w) fun a => (k (Γ.slot w a), c a))
  have hw : ∀ w, ComplexCohomology.pullback (π w) (vectorCoeff W (Γ.genus w) (Γ.valence w)
      fun a => (k (Γ.slot w a), x (Γ.slot w a))) = ∑ c, T w c := fun w => by
    have hx : W (Γ.genus w) (Γ.valence w) (fun a => x (Γ.slot w a)) =
        W (Γ.genus w) (Γ.valence w) fun a => ∑ i, b.repr (x (Γ.slot w a)) i • b i :=
      congrArg _ (funext fun a => (b.sum_repr _).symm)
    rw [vectorCoeff]
    simp only [hx, MultilinearMap.map_sum, MultilinearMap.map_smul_univ, Finset.sum_mul,
      smul_mul_assoc, map_sum, map_smul]
    rfl
  let e : (∀ w, Fin (Γ.valence w) → Fin r) ≃ (Γ.Slot → Fin r) :=
    (Equiv.piCurry _).symm.trans (Equiv.arrowCongr (Equiv.ofBijective _ (bijective_slot Γ))
      (Equiv.refl _))
  have h1 := (MultilinearMap.mkPiAlgebraFin ℂ Γ.numVertices
    (ComplexCohomology (∀ w, M.space (Γ.genus w) (Γ.valence w)))).map_sum T
  simp only [MultilinearMap.mkPiAlgebraFin_apply, ← hw] at h1
  refine h1.trans (Fintype.sum_equiv e _ _ fun c => ?_)
  have hc : ∀ w a, e c (Γ.slot w a) = c w a := fun w a => by
    have : (Equiv.ofBijective _ (bijective_slot Γ)).symm (Γ.slot w a) = ⟨w, a⟩ :=
      (Equiv.symm_apply_eq _).2 rfl
    simp [e, Equiv.arrowCongr, this]
    rfl
  simp only [T]
  rw [← MultilinearMap.mkPiAlgebraFin_apply (R := ℂ), MultilinearMap.map_smul_univ,
    MultilinearMap.mkPiAlgebraFin_apply]
  refine congrArg₂ (· • ·) ?_ ?_
  · rw [← (bijective_slot Γ).prod_comp, Fintype.prod_sigma]
    simp only [hc]
  · simp only [colouredClass, Function.comp_def, hc]
    rfl

variable {Θ : M.ClassFamily V} (hW : ∀ g n, 2 < 2 * g + n → ∀ v, Θ g n v = W g n v)
  {hη : η.Nondegenerate} (R : RMatrix η)

include hW in
/-- **The term of a graph in coloured terms**, for the edges written in any basis. -/
theorem graphTerm_eq (b : Module.Basis (Fin r) ℂ V) (b' : Module.Basis (Fin r') ℂ V) {g n : ℕ}
    (Γ : StableGraph g n) (v : Fin n → V) :
    M.graphTerm hη R b Θ Γ v =
      ∑ p ∈ Fintype.piFinset fun _ => nodeIndex g n r', legCoeff R b' v p •
        colouredTerm (vertexCoeff M W b') (edgeMatrix hη R b') Γ (nodeIndex g n r') p := by
  classical
  let c : (Γ.Slot → Fin (3 * g + n - 2)) → (Γ.Slot → Fin r') →
      ComplexCohomology (∀ w, M.space (Γ.genus w) (Γ.valence w)) := fun k j =>
    colouredClass (vertexCoeff M W b') Γ fun s => ((k s : ℕ), j s)
  let P : (Γ.Slot → Fin (3 * g + n - 2)) → (Γ.Slot → Fin r') → ℂ := fun k j =>
    (∏ e, edgeMatrix hη R b' ((k (.inr (e, false)) : ℕ), j (.inr (e, false)))
      ((k (.inr (e, true)) : ℕ), j (.inr (e, true)))) *
      legCoeff R b' v fun l => ((k (.inl l) : ℕ), j (.inl l))
  have h1 : M.graphTerm hη R b Θ Γ v = ∑ k, ∑ j, P k j • c k j := by
    rw [graphTerm]
    refine Finset.sum_congr rfl fun k _ => ?_
    calc _ = ∑ i : Fin Γ.numEdges × Bool → Fin r,
          (∏ e, edgeMatrix hη R b ((k (.inr (e, false)) : ℕ), i (e, false))
            ((k (.inr (e, true)) : ℕ), i (e, true))) • ∑ j, (∏ s, b'.repr (Sum.elim
              (fun l => R.invCoeff (k (.inl l)) (v l)) (fun h => b (i h)) s) (j s)) • c k j := by
          refine Finset.sum_congr rfl fun i _ => congrArg₂ (· • ·) rfl ?_
          rw [← colouredClass_vectorCoeff W b' Γ (fun s => (k s : ℕ))]
          refine congrArg List.prod (congrArg List.ofFn (funext fun w => congrArg _ ?_))
          rw [hW _ _ (Γ.two_lt_valence w)]
          rfl
      _ = _ := by
          simp only [Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_smul]
          refine congrArg (· • c k j) ?_
          simp only [P, edgeMatrix, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, legCoeff]
          rw [← sum_edges b b' (fun e => R.edgeCoeff hη (k (.inr (e, false)))
            (k (.inr (e, true)))) fun h => j (.inr h), Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => (mul_left_comm _ _ _).trans (mul_comm _ _)
  rw [h1]
  simp only [colouredTerm, Finset.smul_sum, smul_smul]
  rw [← Finset.sum_product', Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun kj _ => ⟨fun l => ((kj.1 (.inl l) : ℕ), kj.2 (.inl l)),
      fun s => ((kj.1 s : ℕ), kj.2 s)⟩)
    (fun F hF => (fun s => ⟨(F.2 s).1, ?_⟩, fun s => (F.2 s).2)) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_sigma, Fintype.mem_piFinset, mem_colourings, nodeIndex, mem_product,
      mem_range, mem_univ, and_true] at hF
    rcases s with l | x
    · rw [hF.2.1 l]
      exact hF.1 l
    · exact hF.2.2 x
  · intro kj _
    simp only [mem_sigma, Fintype.mem_piFinset, mem_colourings, nodeIndex, mem_product,
      mem_range, mem_univ, and_true]
    exact ⟨fun l => (kj.1 _).isLt, fun l => trivial, fun h => (kj.1 _).isLt⟩
  · intro F hF
    exact Finset.mem_product.2 ⟨mem_univ _, mem_univ _⟩
  · intro kj _
    rfl
  · rintro ⟨p, f⟩ hF
    simp only [mem_sigma, mem_colourings] at hF
    exact Sigma.ext (funext fun l => hF.2.1 l) (heq_of_eq rfl)
  · intro kj _
    exact congrArg (· • _) (mul_comm _ _)

variable (H : IntersectionFacts M) (G : GraphGlueFacts M) (hψ : PsiGluingFacts M)
  (hWeven : ∀ g m, 2 < 2 * g + m → ∀ v, IsEvenClass (W g m v))
  (hWrel : ∀ g m, 2 < 2 * g + m → ∀ (σ : Equiv.Perm (Fin m)) v,
    ComplexCohomology.pullback (M.relabel (g := g) σ).hom (W g m v) = W g m (v ∘ σ))

/-- The sum over the numbers of edges. -/
def actionSum (b : Module.Basis (Fin r) ℂ V) (hη : η.Nondegenerate) (g n : ℕ) (v : Fin n → V) :
    ComplexCohomology (M.space g n) :=
  ∑ N ∈ range (3 * g + n - 2), ∑ p ∈ Fintype.piFinset fun _ => nodeIndex g n r,
    legCoeff R b v p • graphCoeff M (edgeMatrix hη R b) (vertexCoeff M W b) N g n p

include hW H G hψ hWeven hWrel in
/-- **Push-forwards of the terms of the graphs sum to the sums by recursion.** -/
theorem sum_weight_smul_eq_actionSum (b : Module.Basis (Fin r) ℂ V)
    (b' : Module.Basis (Fin r') ℂ V) {g n : ℕ} (h : 2 < 2 * g + n) (v : Fin n → V)
    (β : StableGraph g n → ComplexCohomology (M.space g n))
    (hβ : ∀ Γ : StableGraph g n, IsPushforward (M.glueGraph Γ)
      (M.productIntegral Γ.genus Γ.valence) (M.integral g n) (M.graphTerm hη R b Θ Γ v) (β Γ)) :
    ∑ Γ : StableGraph g n, (Γ.weight : ℂ) • β Γ = actionSum W R b' hη g n v := by
  classical
  choose bs hbs using fun (Γ : StableGraph g n) (p : Fin n → ℕ × Fin r') =>
    G.exists_isPushforward g n Γ
      (colouredTerm (vertexCoeff M W b') (edgeMatrix hη R b') Γ (nodeIndex g n r') p)
  have hΓ : ∀ Γ : StableGraph g n, β Γ =
      ∑ p ∈ Fintype.piFinset fun _ => nodeIndex g n r', legCoeff R b' v p • bs Γ p := fun Γ => by
    have h1 := hβ Γ
    rw [graphTerm_eq W hW R b b'] at h1
    exact IsPushforward.unique (H.eq_zero_of_integral_mul g n h) h1
      (IsPushforward.sum fun p _ => IsPushforward.smul _ (hbs Γ p))
  calc ∑ Γ : StableGraph g n, (Γ.weight : ℂ) • β Γ
      = ∑ N ∈ range (3 * g + n - 2), ∑ Γ : StableGraph g n with Γ.numEdges = N,
          ∑ p ∈ Fintype.piFinset fun _ => nodeIndex g n r',
            legCoeff R b' v p • ((Γ.weight : ℂ) • bs Γ p) := by
        rw [Finset.sum_fiberwise_of_maps_to (g := fun Γ : StableGraph g n => Γ.numEdges)]
        · refine Finset.sum_congr rfl fun Γ _ => ?_
          rw [hΓ, Finset.smul_sum]
          exact Finset.sum_congr rfl fun p _ => smul_comm _ _ _
        · intro Γ _
          have := Γ.bounds
          exact mem_range.2 (by omega)
    _ = _ := by
        refine Finset.sum_congr rfl fun N _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.smul_sum]
        exact congrArg (legCoeff R b' v p • ·) (graphCoeff_eq_sum H G
          (isColouredFamily_vertexCoeff W hψ hWeven hWrel b')
          (fun g m h q a ha => vertexCoeff_eq_zero W H b' h q a ha) _ N g n h _
          Finset.Subset.rfl p (fun Γ => bs Γ p) fun Γ _ => hbs Γ p).symm

include hW H G hψ hWeven hWrel in
/-- **The action of an `R`-matrix is the sum over numbers of edges**, in any one basis. -/
theorem isRMatrixAction_iff (b : Module.Basis (Fin r) ℂ V) (Ω : M.ClassFamily V) :
    M.IsRMatrixAction hη R Θ Ω ↔
      ∀ g n, 2 < 2 * g + n → ∀ v, Ω g n v = actionSum W R b hη g n v := by
  constructor
  · intro hΩ g n h v
    obtain ⟨β, hβ, hv⟩ := hΩ g n h v _ b
    rw [hv, sum_weight_smul_eq_actionSum W hW R H G hψ hWeven hWrel b b h v β hβ]
  · intro hΩ g n h v r₁ b₁
    choose β hβ using fun Γ : StableGraph g n =>
      G.exists_isPushforward g n Γ (M.graphTerm hη R b₁ Θ Γ v)
    exact ⟨β, hβ, (hΩ g n h v).trans
      (sum_weight_smul_eq_actionSum W hW R H G hψ hWeven hWrel b₁ b h v β hβ).symm⟩

end StableMappingClass.Recon
