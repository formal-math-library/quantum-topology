/-
The signature of an oriented complex is that of the singular intersection form.
-/
import Canon.AlgebraicTopology.CochainCup
import Canon.Lemmas.Links2.Proofs.Triangulation.OrderAverage
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.SignatureTransfer
import Canon.Lemmas.Topology.PiecewiseLinear.Cochain.SingularClasses
import Canon.Lemmas.Topology.PiecewiseLinear.Proofs.RelativeOrder

/-!
# The signature in singular cohomology

The intersection form of an oriented complex takes the mean over all listings of the 4-simplices.
On relative cocycles it is the sum over the increasing listings for any numbering of the vertices.
So the signature is that of the form `a ↦ ⟨a ∪ a, [W, ∂W]⟩` on the relative singular cohomology.

## Main results

* `SimplicialCochain.intersectionForm_eq_sum`: the form on increasing listings.
* `SimplicialCochain.sum_single_mem_relativeCycles`: the fundamental class.
* `SimplicialCochain.signature_eq_singular`: the signature.
-/

open Geometry SimplicialComplex Equiv AlgebraicTopology CategoryTheory Simplicial Opposite

noncomputable section

namespace SimplicialCochain

section Form

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {W : SimplicialComplex ℝ E}
  {N : ℕ} {Φ : Fin N ↪ E}

/-- The signs of the 4-simplices on a tetrahedron add up to zero unless it lies in the boundary. -/
theorem isOrderedFace_boundary_of_sum_cons_ne_zero (hW : W.faces.Finite) (ω : W.Orientation 4)
    (hΦ : ∀ s ∈ W.faces, ∀ x ∈ s, x ∈ Set.range Φ) {h : Fin 4 → Fin N}
    (h0 : ∑ v, (ω.toFun (Φ ∘ (Fin.cons v h : Fin 5 → Fin N)) : ℝ) ≠ 0) :
    (W.boundary 4).IsOrderedFace (Φ ∘ h) := by
  classical
  by_contra hb
  have hc (v : Fin N) : Φ ∘ (Fin.cons v h : Fin 5 → Fin N) = Fin.cons (Φ v) (Φ ∘ h) :=
    funext fun x => by refine Fin.cases ?_ (fun y => ?_) x <;> simp
  refine h0 (Eq.trans ?_ (sum_tail hW ω (fun g => if g = Φ ∘ h then 1 else 0) fun g hg =>
    if_neg fun e : g = Φ ∘ h => hb (e ▸ hg)))
  rw [← Finset.sum_filter_of_ne (p := fun v => W.IsOrderedFace (Fin.cons (Φ v) (Φ ∘ h) : Fin 5 → E))
    fun v _ hv => by_contra fun hf => hv (by rw [hc, ω.toFun_eq_zero _ hf, Int.cast_zero])]
  refine Finset.sum_of_injOn (fun v => (Fin.cons (Φ v) (Φ ∘ h) : Fin 5 → E))
    (fun v _ w _ hvw => Φ.injective (congrFun hvw 0))
    (fun v hv => mem_listings.2 (Finset.mem_filter.1 hv).2) (fun x hx hn => ?_) fun v _ => ?_
  · refine mul_eq_zero_of_right _ (if_neg fun e => hn ?_)
    have hx' := mem_listings.1 hx
    obtain ⟨v, hv⟩ := hΦ _ hx'.2 (x 0) (Finset.mem_image_of_mem x (Finset.mem_univ 0))
    have e' : (Fin.cons (Φ v) (Φ ∘ h) : Fin 5 → E) = x := by rw [hv, ← e, Fin.cons_self_tail]
    exact ⟨v, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ v, e'.symm ▸ hx'⟩), e'⟩
  · rw [hc, Fin.tail_cons, if_pos rfl, mul_one]

/-- **The intersection form on increasing listings**: for any numbering of the vertices it is the
sum over the 4-simplices, each listed in the order of the numbering. -/
theorem intersectionForm_eq_sum (hW : W.faces.Finite) (ω : W.Orientation 4)
    (hΦ : ∀ s ∈ W.faces, ∀ x ∈ s, x ∈ Set.range Φ) (φ : W.relativeTwoCocycles) :
    ω.intersectionForm φ = ∑ f : Fin 5 ↪o Fin N, (ω.toFun (Φ ∘ f) : ℝ) *
      (φ.1 ![Φ (f 0), Φ (f 1), Φ (f 2)] * φ.1 ![Φ (f 2), Φ (f 3), Φ (f 4)]) := by
  classical
  let ε (g : Fin 5 → Fin N) : ℝ := ω.toFun (Φ ∘ g)
  let Z (g : Fin 3 → Fin N) : ℝ := φ.1 (Φ ∘ g)
  have hZ (a b c : Fin N) : Z ![a, b, c] = φ.1 ![Φ a, Φ b, Φ c] :=
    congrArg φ.1 (funext fun i => by fin_cases i <;> rfl)
  have hε : IsAlternating ε := fun g π => by
    simp only [ε]
    rw [← Function.comp_assoc, ω.toFun_comp_perm, Int.cast_mul]
  have hface {g : Fin 5 → Fin N} (hg : ε g ≠ 0) : W.IsOrderedFace (Φ ∘ g) :=
    by_contra fun h => hg (by simp only [ε]; rw [ω.toFun_eq_zero _ h, Int.cast_zero])
  let F (g : Fin 5 → Fin N) : ℝ := ε g * cupSquare Z g
  have hR (e : Fin N ≃ Fin N) : ∑ f : {f : Fin 5 → Fin N // StrictMono f}, F (e ∘ f.1) =
      ∑ f : {f : Fin 5 → Fin N // StrictMono f}, F f.1 := by
    refine sum_cupSquare_eq hε (fun g π => φ.2.2.2.1 (Φ ∘ g) π) (fun g hg j => ?_)
      (fun h hh q => ?_) e (Equiv.refl _)
    · exact φ.2.2.2.2 (Φ ∘ g ∘ j.succAbove)
        (isOrderedFace_comp (hface hg) Fin.succAbove_right_injective)
    · have hb := isOrderedFace_boundary_of_sum_cons_ne_zero hW ω hΦ hh
      by_cases hq : Function.Injective q
      · exact φ.2.2.1 _ (isOrderedFace_comp hb hq)
      · exact φ.2.1 _ fun hf => hq fun i j hij => hf.1 (congrArg (Φ ∘ h) hij)
  have hF := Published2.Links.Triangulation.factorial_mul_sum_strictMono (V := Fin N) (F := F)
    (Fintype.card_fin N) fun g hg => mul_eq_zero_of_left (by_contra fun h =>
      hg fun i j hij => (hface h).1 (congrArg Φ hij)) _
  have hcup : cupSum hW ω.toFun φ.1 φ.1 = ∑ g, F g := by
    rw [← Finset.sum_filter_of_ne (p := fun g => W.IsOrderedFace (Φ ∘ g))
      fun g _ hg => hface (left_ne_zero_of_mul hg)]
    refine (Finset.sum_of_injOn (Φ ∘ ·) (fun g _ g' _ h => funext fun i =>
      Φ.injective (congrFun h i)) (fun g hg => mem_listings.2 (Finset.mem_filter.1 hg).2)
      (fun v hv h => ?_) fun g _ => ?_).symm
    · have hv := mem_listings.1 hv
      choose g hg using fun i => hΦ _ hv.2 (v i) (Finset.mem_image_of_mem v (Finset.mem_univ i))
      obtain rfl : Φ ∘ g = v := funext hg
      exact (h ⟨g, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩), rfl⟩).elim
    · simp only [cupSquare, hZ]
      rfl
  rw [intersectionForm_eq_cupSum hW, hcup]
  have hF' := hF.symm.trans (congrArg _ (Finset.sum_congr rfl fun e _ => hR e))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    mul_left_comm] at hF'
  have h := mul_left_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) hF'
  rw [h, show ((Nat.factorial 5 : ℕ) : ℝ) = 120 by norm_num [Nat.factorial],
    inv_mul_cancel_left₀ (by norm_num)]
  refine Fintype.sum_equiv ⟨fun f => .ofStrictMono f.1 f.2, fun f => ⟨f, f.strictMono⟩,
    fun _ => rfl, fun _ => rfl⟩ _ _ fun f => ?_
  simp only [F, cupSquare, hZ]
  rfl

end Form

section Singular

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {W : SimplicialComplex ℝ E} {N : ℕ} {Φ : Fin N ↪ E}

omit [DecidableEq E] in
/-- The points of the faces are numbered. -/
theorem mem_range_of_mem (hΦ : Set.range Φ = W.vertices) :
    ∀ s ∈ W.faces, ∀ x ∈ s, x ∈ Set.range Φ :=
  fun _ hs x hx =>
    hΦ.ge (W.down_closed hs (Finset.singleton_subset_iff.2 hx) (Finset.singleton_nonempty x))

omit [DecidableEq E] in
/-- A complex with finitely many vertices is finite. -/
theorem finite_faces_of_range (hΦ : Set.range Φ = W.vertices) : W.faces.Finite :=
  (Finset.finite_toSet (Finset.univ.map Φ).powerset).subset fun s hs =>
    Finset.mem_coe.2 (Finset.mem_powerset.2 fun x hx =>
      by simpa using mem_range_of_mem hΦ s hs x hx)

/-- The combinations of the vertices of a face lie in the polyhedron. -/
theorem sum_smul_mem_space {K : SimplicialComplex ℝ E} {n : ℕ} {v : Fin (n + 1) → E}
    (hv : K.IsOrderedFace v) (t : stdSimplex ℝ (Fin (n + 1))) : ∑ i, t i • v i ∈ K.space :=
  SimplicialComplex.convexHull_subset_space hv.2 ((convex_convexHull ℝ _).sum_mem
    (fun i _ => t.2.1 i) t.2.2 fun i _ => subset_convexHull ℝ _
      (Finset.mem_coe.2 (Finset.mem_image_of_mem v (Finset.mem_univ i))))

/-- A listing of a face gives an affine singular simplex. -/
theorem exists_affine_simplex {n : ℕ} (hΦ : Set.range Φ = W.vertices) (f : Fin (n + 1) ↪o Fin N) :
    ∃ σ : (TopCat.toSSet.obj (TopCat.of W.space)) _⦋n⦌, W.IsOrderedFace (Φ ∘ f) →
      ∀ t, (TopCat.toSSetObjEquiv (TopCat.of W.space) (op ⦋n⦌) σ t : E) = ∑ i, t i • Φ (f i) := by
  by_cases hf : W.IsOrderedFace (Φ ∘ f)
  · refine ⟨(TopCat.toSSetObjEquiv (TopCat.of W.space) (op ⦋n⦌)).symm
      ⟨fun t => ⟨∑ i, t i • Φ (f i), sum_smul_mem_space hf t⟩,
        Continuous.subtype_mk (continuous_finsetSum _ fun i _ =>
          ((continuous_apply i).comp continuous_subtype_val).smul continuous_const) _⟩,
      fun _ t => ?_⟩
    rw [Equiv.apply_symm_apply]
    rfl
  · exact ⟨(TopCat.toSSetObjEquiv (TopCat.of W.space) (op ⦋n⦌)).symm (ContinuousMap.const _
      ⟨Φ (f 0), W.vertices_subset_space (hΦ.le (Set.mem_range_self _))⟩), fun h => (hf h).elim⟩

omit [DecidableEq E] in
/-- The faces of an affine simplex are affine. -/
theorem map_affine {m n : ℕ} {f : Fin (n + 1) → E}
    {σ : (TopCat.toSSet.obj (TopCat.of W.space)) _⦋n⦌}
    (hσ : ∀ t, (TopCat.toSSetObjEquiv (TopCat.of W.space) (op ⦋n⦌) σ t : E) = ∑ i, t i • f i)
    (g : ⦋m⦌ ⟶ ⦋n⦌) (t : stdSimplex ℝ (Fin (m + 1))) :
    (TopCat.toSSetObjEquiv (TopCat.of W.space) (op ⦋m⦌)
      ((TopCat.toSSet.obj (TopCat.of W.space)).map g.op σ) t : E) =
        ∑ i, t i • f (g.toOrderHom i) :=
  (hσ _).trans (sum_map_smul _ t f)

omit [DecidableEq E] in
/-- An affine simplex is given by its vertices. -/
theorem eq_of_affine {n : ℕ} {f : Fin (n + 1) → E}
    {σ τ : (TopCat.toSSet.obj (TopCat.of W.space)) _⦋n⦌}
    (hσ : ∀ t, (TopCat.toSSetObjEquiv (TopCat.of W.space) (op ⦋n⦌) σ t : E) = ∑ i, t i • f i)
    (hτ : ∀ t, (TopCat.toSSetObjEquiv (TopCat.of W.space) (op ⦋n⦌) τ t : E) = ∑ i, t i • f i) :
    σ = τ :=
  (TopCat.toSSetObjEquiv (TopCat.of W.space) (op ⦋n⦌)).injective
    (ContinuousMap.ext fun t => Subtype.ext ((hσ t).trans (hτ t).symm))

/-- **The fundamental class**: the sum of the 4-simplices of an oriented complex, with their signs
and each listed in the order of a numbering of the vertices, is a cycle relative to the boundary. -/
theorem sum_single_mem_relativeCycles (ω : W.Orientation 4) (hΦ : Set.range Φ = W.vertices)
    {σ : (Fin 5 ↪o Fin N) → (TopCat.toSSet.obj (TopCat.of W.space)) _⦋4⦌}
    (hσ : ∀ f : Fin 5 ↪o Fin N, W.IsOrderedFace (Φ ∘ f) → ∀ t,
      (TopCat.toSSetObjEquiv (TopCat.of W.space) (op ⦋4⦌) (σ f) t : E) = ∑ i, t i • Φ (f i)) :
    ∑ f, Finsupp.single (σ f) (ω.toFun (Φ ∘ f)) ∈
      relativeCycles W.space (Subtype.val ⁻¹' (W.boundary 4).space) 4 := by
  classical
  set S : Set W.space := Subtype.val ⁻¹' (W.boundary 4).space
  set z := ∑ f, Finsupp.single (σ f) (ω.toFun (Φ ∘ f))
  have key (η : singularCochain W.space ℝ 3) (hη : η ∈ relativeCochains ℝ W.space ℝ S 3) :
      Finsupp.linearCombination ℤ (singularCoboundary ℝ W.space ℝ 3 η) z = 0 := by
    choose τ hτ using exists_affine_simplex (W := W) (n := 3) hΦ
    let G (h : Fin 4 → Fin N) : ℝ := if hh : StrictMono h then η (τ (.ofStrictMono h hh)) else 0
    let ε (g : Fin 5 → Fin N) : ℝ := ω.toFun (Φ ∘ g)
    have hε : IsAlternating ε := fun g π => by
      simp only [ε]
      rw [← Function.comp_assoc, ω.toFun_comp_perm, Int.cast_mul]
    have hG (h : Fin 4 → Fin N) (hh : ∑ v, ε (Fin.cons v h) ≠ 0) : G h = 0 := by
      simp only [G]
      split_ifs with hm
      · have hb := isOrderedFace_boundary_of_sum_cons_ne_zero (finite_faces_of_range hΦ) ω
          (mem_range_of_mem hΦ) hh
        refine mem_relativeCochains_iff_forall.1 hη _ fun t => ?_
        refine Set.mem_preimage.2 ((hτ (.ofStrictMono h hm) ⟨hb.1, hb.2.1⟩ t).symm ▸ ?_)
        exact sum_smul_mem_space hb t
      · rfl
    have hs := sum_mul_coboundary_eq_zero hε hG (Equiv.refl (Fin N))
    rw [map_sum]
    refine Eq.trans (Fintype.sum_equiv ⟨fun f => ⟨f, f.strictMono⟩, fun f => .ofStrictMono f.1 f.2,
      fun _ => rfl, fun _ => rfl⟩ _ _ fun f => ?_) hs
    rw [Finsupp.linearCombination_single, zsmul_eq_mul]
    by_cases hf : W.IsOrderedFace (Φ ∘ f)
    · refine congrArg (_ * ·) ((singularCoboundary_apply_eq_sum _ _ _ _ _ _).trans
        ((Finset.sum_congr rfl fun j _ => ?_).trans (coboundary_apply G f).symm))
      have hj : StrictMono (f ∘ j.succAbove) := f.strictMono.comp j.strictMono_succAbove
      have e : τ (.ofStrictMono _ hj) = (TopCat.toSSet.obj (TopCat.of W.space)).δ j (σ f) :=
        eq_of_affine (hτ _ (isOrderedFace_comp hf j.succAbove_right_injective))
          (map_affine (hσ f hf) (SimplexCategory.δ j))
      have hG' : G (f ∘ j.succAbove) = η (τ (.ofStrictMono _ hj)) := dif_pos hj
      rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
      exact congrArg ((-1) ^ (j : ℕ) * ·) ((congrArg η e.symm).trans hG'.symm)
    · rw [ω.toFun_eq_zero _ hf, Int.cast_zero, zero_mul]
      exact (mul_eq_zero_of_left (show ε f = 0 by simp only [ε]; rw [ω.toFun_eq_zero _ hf,
        Int.cast_zero]) _).symm
  refine mem_relativeCycles.2 ((toOutside_eq_zero_iff _).1 (Finsupp.ext fun τ => ?_))
  have h := key (Pi.single τ.1 1) (mem_relativeCochains_iff_forall.2 fun σ hσ =>
    Pi.single_eq_of_ne (by rintro rfl; exact τ.2 hσ) 1)
  rw [linearCombination_singularCoboundary_eq] at h
  have h' (c : singularChain W.space 3) :
      Finsupp.linearCombination ℤ (Pi.single τ.1 1 : singularCochain W.space ℝ 3) c = c τ.1 := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_eq_single τ.1
      (fun σ _ h => by rw [Pi.single_eq_of_ne h, smul_zero])
      (fun h => by rw [Finsupp.notMem_support_iff.1 h, zero_smul]), Pi.single_eq_same, zsmul_one]
  rw [h'] at h
  exact Int.cast_eq_zero.1 h

/-- `Geometry.SimplicialComplex.Orientation.signature` of an oriented 4-dimensional complex `W` is
the signature of the form `a ↦ ⟨a ∪ a, [W, ∂W]⟩` on the singular cohomology `H²(W, ∂W; ℝ)`.

The fundamental class is the sum of the 4-simplices with their signs. Each of them is the affine
simplex with its vertices in the order of a numbering `Φ` of all vertices. -/
theorem signature_eq_singular (ω : W.Orientation 4) (hΦ : Set.range Φ = W.vertices) :
    ∃ (σ : (Fin 5 ↪o Fin N) → (TopCat.toSSet.obj (TopCat.of W.space)) _⦋4⦌)
      (z : relativeCycles W.space (Subtype.val ⁻¹' (W.boundary 4).space) 4)
      (Q : QuadraticForm ℝ
        (relativeCohomology ℝ W.space ℝ (Subtype.val ⁻¹' (W.boundary 4).space) 2)),
      (∀ f : Fin 5 ↪o Fin N, W.IsOrderedFace (Φ ∘ f) → ∀ t,
        (TopCat.toSSetObjEquiv (TopCat.of W.space) (op ⦋4⦌) (σ f) t : E) = ∑ i, t i • Φ (f i)) ∧
      z = ∑ f, Finsupp.single (σ f) (ω.toFun (Φ ∘ f)) ∧
      (∀ φ : relativeCocycles ℝ W.space ℝ (Subtype.val ⁻¹' (W.boundary 4).space) 2,
        Q (Submodule.Quotient.mk φ) =
          Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 φ.1 φ.1) z) ∧
      ω.signature = (sigPos Q : ℤ) - sigNeg Q := by
  have hV := mem_range_of_mem hΦ
  have hW := finite_faces_of_range hΦ
  have := finiteDimensional_relativeTwoCocycles hW
  obtain ⟨e, he⟩ := exists_relativeCohomology_equiv (L := W.boundary 4) hΦ (fun _ hs => hs.1) 1
  choose σ hσ using exists_affine_simplex (n := 4) hΦ
  let H := relativeCohomology ℝ W.space ℝ (Subtype.val ⁻¹' (W.boundary 4).space) 2
  let c : W.relativeTwoCocycles ≃ₗ[ℝ] cocycles W (W.boundary 4) 2 :=
    LinearEquiv.ofEq _ _ (relativeTwoCocycles_eq W)
  let p : W.relativeTwoCocycles →ₗ[ℝ] H :=
    e.symm.toLinearMap ∘ₗ Submodule.mkQ _ ∘ₗ c.toLinearMap
  have hp : Function.Surjective p :=
    e.symm.surjective.comp ((Submodule.mkQ_surjective _).comp c.surjective)
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hp)
  let Q : QuadraticForm ℝ H := ω.intersectionForm.comp s
  have hQ (χ : W.relativeTwoCocycles) : Q (p χ) = ω.intersectionForm χ := by
    refine intersectionForm_eq_of_sub_mem hW ω (s (p χ)) χ ?_
    exact (mk_eq_mk (φ := c (s (p χ))) (ψ := c χ)).1
      (e.symm.injective (LinearMap.congr_fun hs (p χ)))
  refine ⟨σ, ⟨_, sum_single_mem_relativeCycles ω hΦ hσ⟩, Q, hσ, rfl, fun φ => ?_, ?_⟩
  · obtain ⟨χ, hχ, h⟩ := he φ
    have hpχ : p (c.symm χ) = Submodule.Quotient.mk φ := (LinearEquiv.symm_apply_eq e).2 hχ.symm
    rw [← hpχ, hQ, intersectionForm_eq_sum hW ω hV, map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finsupp.linearCombination_single, zsmul_eq_mul]
    by_cases hf : W.IsOrderedFace (Φ ∘ f)
    · have key (g : Fin 3 ↪o Fin 5) (k : ⦋2⦌ ⟶ ⦋4⦌) (hg : ∀ i, k.toOrderHom i = g i) :
          χ.1 (Φ ∘ g.trans f) =
            φ.1 ((TopCat.toSSet.obj (TopCat.of W.space)).map k.op (σ f)) :=
        h (g.trans f) (isOrderedFace_comp hf g.injective) _ fun t =>
          (map_affine (hσ f hf) k t).trans (Finset.sum_congr rfl fun i _ => by rw [hg]; rfl)
      have h1 := key (Fin.castLEOrderEmb (by decide)) (frontFace 2 (2 + 2))
        fun i => by fin_cases i <;> rfl
      have h2 := key (Fin.natAddOrderEmb 2) (backFace 2 (2 + 2)) fun i => by fin_cases i <;> rfl
      refine congrArg (_ * ·) ?_
      refine Eq.trans ?_ (congrArg₂ (· * ·) h1 h2)
      refine congrArg₂ (· * ·) (congrArg χ.1 ?_) (congrArg χ.1 ?_) <;>
        exact funext fun i => by fin_cases i <;> rfl
    · rw [ω.toFun_eq_zero _ hf, Int.cast_zero, zero_mul, zero_mul]
  · have : FiniteDimensional ℝ H := Module.Finite.of_surjective p hp
    have hc : ω.intersectionForm.comp LinearMap.id = Q.comp p :=
      QuadraticMap.ext fun χ => (hQ χ).symm
    rw [Orientation.signature, QuadraticForm.sigPos_eq_of_comp_eq Function.surjective_id hp hc,
      QuadraticForm.sigNeg_eq_of_comp_eq Function.surjective_id hp hc]

end Singular

end SimplicialCochain
