import Canon.Lemmas.Soergel.BlockBimodule.SplitFrom
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebRing

/-!
# The universal property of the ring of a web

The symmetric polynomials in the variables of an edge map to the ring of a web. For the two edges of
a vertex, these maps agree on the polynomials that are symmetric in the blocks of the vertex. The
ring is universal with this property.

## Main definitions

* `WebsterWilliamson.Web.ring W R`: the ring of a web.
* `WebsterWilliamson.Web.edgeClass`: the symmetric polynomials in the variables of an edge.

## Main results

* `WebsterWilliamson.Web.existsUnique_algHom`: the universal property.
-/

open MvPolynomial Soergel

noncomputable section

namespace WebsterWilliamson.Web

variable {N : ℕ} (W : Web N) (R : Type) [CommRing R]

/-- The symmetric polynomials in the variables of an edge. -/
def edgePolynomial (x : W.Edge) : blockInvariants R (W.edge x) →ₐ[R] W.symmetricPolynomials R :=
  ((rename (Prod.mk x)).comp (Subalgebra.val _)).codRestrict _ fun f y i j hij ↦ by
    classical
    refine (rename_rename _ _ f.1).trans ?_
    obtain rfl | h := eq_or_ne y x
    · rw [(Prod.mk_right_injective y).swap_comp i j, ← rename_rename, f.2 i j hij]
      rfl
    · exact congrArg (rename · f.1) (funext fun q ↦ Equiv.swap_apply_of_ne_of_ne
        (fun h' ↦ h (congrArg Prod.fst h').symm) fun h' ↦ h (congrArg Prod.fst h').symm)

section Edges

variable [Fintype W.Edge] (x : W.Edge) (q : Fin N)

/-- The variables of a strand. -/
theorem filter_variableColour :
    (Finset.univ.filter fun a ↦ W.variableColour a = W.variableEquiv (x, q)) =
      (Finset.univ.filter fun i ↦ W.edge x i = q).map
        ⟨fun i ↦ W.variableEquiv (x, i), fun i j h ↦ by simpa using h⟩ := by
  ext a
  obtain ⟨⟨y, i⟩, rfl⟩ := W.variableEquiv.surjective a
  have h : W.variableColour (W.variableEquiv (y, i)) = W.variableEquiv (y, W.edge y i) := by
    rw [variableColour, Equiv.symm_apply_apply]
  rw [Finset.mem_filter_univ, Finset.mem_map, h, W.variableEquiv.apply_eq_iff_eq]
  refine ⟨fun h ↦ ?_, fun ⟨j, hj, h⟩ ↦ ?_⟩
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact ⟨i, (Finset.mem_filter_univ _).2 rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (W.variableEquiv.injective h)
    exact congrArg (Prod.mk _) (Finset.mem_filter.1 hj).2

theorem blockPoly_variableColour : Singular.blockPoly R W.variableColour (W.variableEquiv (x, q)) =
    (Singular.blockPoly R (W.edge x) q).map
      (rename fun i ↦ W.variableEquiv (x, i) : MvPolynomial (Fin N) R →ₐ[R] _).toRingHom := by
  rw [Singular.blockPoly, filter_variableColour, Finset.prod_map, Singular.blockPoly,
    Polynomial.map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by
    simp
    rfl

end Edges

/-- The elementary symmetric polynomials in the variables of a strand, up to signs. -/
def strandCoeff (s : W.Edge × Fin N) (r : ℕ) : blockInvariants R (W.edge s.1) :=
  ⟨(Singular.blockPoly R (W.edge s.1) s.2).coeff r,
    blockVar_mem_blockInvariants _ (μ := fun _ ↦ r + 1) ⟨s.2, r, r.lt_succ_self⟩⟩

section Generators

variable [Fintype W.Edge]

/-- The number of the variables of a strand. -/
def colourSize (a : Fin (Fintype.card W.Edge * N)) : ℕ :=
  (Finset.univ.filter fun b ↦ W.variableColour b = a).card

theorem colourSize_variableEquiv (x : W.Edge) (q : Fin N) :
    W.colourSize (W.variableEquiv (x, q)) = (Finset.univ.filter fun i ↦ W.edge x i = q).card := by
  rw [colourSize, filter_variableColour, Finset.card_map]

/-- The elementary symmetric polynomials in the variables of the strands generate the symmetric
polynomials. -/
def fromStrands : MvPolynomial (Singular.ColourVar W.colourSize) R →ₐ[R] W.symmetricPolynomials R :=
  aeval fun y ↦ W.edgePolynomial R _ (W.strandCoeff R (W.variableEquiv.symm y.1) y.2)

theorem rename_fromStrands (g : MvPolynomial (Singular.ColourVar W.colourSize) R) :
    rename W.variableEquiv (W.fromStrands R g).1 =
      aeval (Singular.blockVar R W.variableColour W.colourSize) g := by
  refine DFunLike.congr_fun (f := ((rename W.variableEquiv).comp (Subalgebra.val _)).comp
    (W.fromStrands R)) (algHom_ext fun ⟨a, r⟩ ↦ ?_) g
  obtain ⟨⟨x, q⟩, rfl⟩ := W.variableEquiv.surjective a
  rw [aeval_X, Singular.blockVar, blockPoly_variableColour, Polynomial.coeff_map]
  refine (congrArg (fun p : W.symmetricPolynomials R ↦ rename W.variableEquiv p.1)
    (aeval_X _ _)).trans ?_
  rw [Equiv.symm_apply_apply]
  exact rename_rename _ _ _

theorem bijective_fromStrands [IsDomain R] : Function.Bijective (W.fromStrands R) := by
  refine ⟨fun g g' h ↦ aeval_blockVar_injective W.variableColour (μ := W.colourSize)
    (fun _ ↦ rfl) ?_, fun p ↦ ?_⟩
  · rw [← rename_fromStrands, h, rename_fromStrands]
  · obtain ⟨g, hg⟩ := exists_aeval_blockVar_eq W.variableColour (μ := W.colourSize) (fun _ ↦ rfl)
      (W.rename_mem_blockInvariants.2 p.2)
    exact ⟨g, Subtype.ext (rename_injective _ W.variableEquiv.injective
      ((W.rename_fromStrands R g).trans hg))⟩

variable {R} {B : Type*} [CommRing B] [Algebra R B]

omit [Fintype W.Edge] in
/-- The elementary symmetric polynomials in the variables of the strands of an edge generate the
symmetric polynomials in the variables of the edge. -/
theorem blockInvariants_hom_ext [IsDomain R] {x : W.Edge}
    {φ ψ : blockInvariants R (W.edge x) →ₐ[R] B}
    (h : ∀ q, ∀ r < (Finset.univ.filter fun i ↦ W.edge x i = q).card,
      φ (W.strandCoeff R (x, q) r) = ψ (W.strandCoeff R (x, q) r)) : φ = ψ := by
  let μ (q : Fin N) := (Finset.univ.filter fun i ↦ W.edge x i = q).card
  obtain ⟨θ, hθ⟩ : ∃ θ : MvPolynomial (Singular.ColourVar μ) R →ₐ[R] blockInvariants R (W.edge x),
      ∀ y, θ (X y) = W.strandCoeff R (x, y.1) y.2 := ⟨aeval _, aeval_X _⟩
  have hθ' : (Subalgebra.val _).comp θ = aeval (Singular.blockVar R (W.edge x) μ) :=
    algHom_ext fun y ↦ by
      rw [aeval_X, AlgHom.comp_apply, hθ]
      rfl
  have hφ : φ.comp θ = ψ.comp θ := algHom_ext fun y ↦
    (congrArg φ (hθ y)).trans ((h y.1 y.2 y.2.2).trans (congrArg ψ (hθ y)).symm)
  refine AlgHom.ext fun f ↦ ?_
  obtain ⟨g, hg⟩ := exists_aeval_blockVar_eq (W.edge x) (μ := μ) (fun _ ↦ rfl) f.2
  have hf : θ g = f := Subtype.ext ((DFunLike.congr_fun hθ' g).trans hg)
  exact hf ▸ DFunLike.congr_fun hφ g

variable (R) in
/-- The symmetric polynomials are the tensor product of those in the variables of the edges. -/
theorem exists_comp_edgePolynomial_eq [IsDomain R]
    (ψ : ∀ x, blockInvariants R (W.edge x) →ₐ[R] B) :
    ∃ φ : W.symmetricPolynomials R →ₐ[R] B, ∀ x, φ.comp (W.edgePolynomial R x) = ψ x := by
  let Θ := AlgEquiv.ofBijective (W.fromStrands R) (W.bijective_fromStrands R)
  let ψ' (s : W.Edge × Fin N) (r : ℕ) : B := ψ _ (W.strandCoeff R s r)
  refine ⟨(aeval fun y ↦ ψ' (W.variableEquiv.symm y.1) y.2).comp Θ.symm.toAlgHom, fun x ↦
    W.blockInvariants_hom_ext fun q r hr ↦ ?_⟩
  have h : Θ.symm (W.edgePolynomial R x (W.strandCoeff R (x, q) r)) =
      X ⟨W.variableEquiv (x, q), r, W.colourSize_variableEquiv x q ▸ hr⟩ := by
    refine Θ.symm_apply_eq.2 ((aeval_X _ _).trans ?_).symm
    rw [Equiv.symm_apply_apply]
  refine (congrArg (aeval _) h).trans ((aeval_X _ _).trans ?_)
  exact congrArg (ψ' · r) (W.variableEquiv.symm_apply_apply (x, q))

/-- The symmetric polynomials in the variables of the edges generate all symmetric polynomials. -/
theorem symmetricPolynomials_hom_ext [IsDomain R] {φ ψ : W.symmetricPolynomials R →ₐ[R] B}
    (h : ∀ x, φ.comp (W.edgePolynomial R x) = ψ.comp (W.edgePolynomial R x)) : φ = ψ := by
  have h' : φ.comp (W.fromStrands R) = ψ.comp (W.fromStrands R) := algHom_ext fun y ↦ by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, fromStrands, aeval_X]
    exact DFunLike.congr_fun (h _) _
  refine AlgHom.ext fun p ↦ ?_
  obtain ⟨g, rfl⟩ := (W.bijective_fromStrands R).2 p
  exact DFunLike.congr_fun h' g

/-- An ideal of the symmetric polynomials consists of the symmetric elements of the ideal of
polynomials that it generates. -/
theorem mem_of_val_mem_map [IsDomain R] {J : Ideal (W.symmetricPolynomials R)}
    {z : W.symmetricPolynomials R} (h : z.1 ∈ J.map (W.symmetricPolynomials R).val) : z ∈ J := by
  classical
  let m (e : W.Edge × Fin N → ℕ) : MvPolynomial (W.Edge × Fin N) R := ∏ s, X s ^ e s
  have h0 : (0 : W.Edge × Fin N → ℕ) ∈ W.exponents := W.mem_exponents.2 fun _ ↦ Nat.zero_le _
  have hm : m 0 = 1 := Finset.prod_eq_one fun s _ ↦ pow_zero _
  obtain ⟨f, hf, hz⟩ : ∃ f : (W.Edge × Fin N → ℕ) → W.symmetricPolynomials R,
      (∀ e, f e ∈ J) ∧ z.1 = ∑ e ∈ W.exponents, (f e).1 * m e := by
    generalize z.1 = p at h
    induction h using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨q, hq, rfl⟩ := hp
      refine ⟨Pi.single 0 q, fun e ↦ ?_, ?_⟩
      · obtain rfl | he := eq_or_ne e 0
        · rwa [Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne he]
          exact zero_mem _
      · rw [Finset.sum_eq_single_of_mem 0 h0 fun e _ he ↦ by
          rw [Pi.single_eq_of_ne he, ZeroMemClass.coe_zero, zero_mul], Pi.single_eq_same, hm,
          mul_one]
        rfl
    | zero => exact ⟨0, fun _ ↦ zero_mem _, by simp⟩
    | add p q _ _ hp hq =>
      obtain ⟨f, hf, rfl⟩ := hp
      obtain ⟨g, hg, rfl⟩ := hq
      exact ⟨f + g, fun e ↦ add_mem (hf e) (hg e), by simp [add_mul, Finset.sum_add_distrib]⟩
    | smul a p _ hp =>
      obtain ⟨f, hf, rfl⟩ := hp
      choose g hg hg' using fun e ↦ W.exists_eq_sum (a * m e)
      refine ⟨fun e' ↦ ∑ e ∈ W.exponents, f e * ⟨g e e', hg e e'⟩, fun e' ↦
        sum_mem fun e _ ↦ J.mul_mem_right _ (hf e), ?_⟩
      simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, Finset.sum_mul]
      rw [Finset.sum_comm, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [mul_left_comm, hg' e, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e' _ ↦ (mul_assoc _ _ _).symm
  have key := W.eq_zero_of_sum_eq_zero (f := fun e ↦ (f e - if e = 0 then z else 0).1)
    (fun e _ ↦ Subtype.property _) (by
      simp only [AddSubgroupClass.coe_sub, sub_mul, Finset.sum_sub_distrib]
      rw [← hz, Finset.sum_eq_single_of_mem 0 h0 fun e _ he ↦ by
        rw [if_neg he, ZeroMemClass.coe_zero, zero_mul], if_pos rfl]
      exact sub_eq_zero.2 ((congrArg (z.1 * ·) hm).trans (mul_one _)).symm) 0 h0
  rw [if_pos rfl] at key
  exact sub_eq_zero.1 (Subtype.ext key) ▸ hf 0

end Generators

/-! ### The ring of a web -/

/-- The ring of a web: the symmetric polynomials modulo the relations of the vertices. -/
def ring : Type :=
  W.symmetricPolynomials R ⧸ (W.relations R).comap (W.symmetricPolynomials R).val

instance : CommRing (W.ring R) :=
  inferInstanceAs (CommRing (W.symmetricPolynomials R ⧸ Ideal.comap _ _))

instance : Algebra R (W.ring R) :=
  inferInstanceAs (Algebra R (W.symmetricPolynomials R ⧸ Ideal.comap _ _))

/-- The symmetric polynomials in the variables of an edge, as elements of the ring of a web. -/
def edgeClass (x : W.Edge) : blockInvariants R (W.edge x) →ₐ[R] W.ring R :=
  (Ideal.Quotient.mkₐ R _).comp (W.edgePolynomial R x)

/-- The polynomials that are symmetric in the blocks of a vertex, on the edge on its left. -/
abbrev leftInvariants (a : W.Vertex) :
    blockInvariants R (W.vertex a) →ₐ[R] blockInvariants R (W.edge (W.left a)) :=
  Subalgebra.inclusion (blockInvariants_mono (W.vertex_eq_of_left a))

/-- The polynomials that are symmetric in the blocks of a vertex, on the edge on its right. -/
abbrev rightInvariants (a : W.Vertex) :
    blockInvariants R (W.vertex a) →ₐ[R] blockInvariants R (W.edge (W.right a)) :=
  Subalgebra.inclusion (blockInvariants_mono (W.vertex_eq_of_right a))

theorem edgeClass_comp (a : W.Vertex) : (W.edgeClass R (W.left a)).comp (W.leftInvariants R a) =
    (W.edgeClass R (W.right a)).comp (W.rightInvariants R a) :=
  AlgHom.ext fun f ↦ Ideal.Quotient.eq.2 (Ideal.subset_span ⟨a, f.1, f.2, rfl⟩)

variable {R} {B : Type*} [CommRing B] [Algebra R B]

/-- **The universal property of the ring of a web.** Families of homomorphisms from the symmetric
polynomials of the edges that agree at the vertices factor uniquely through the ring. -/
theorem existsUnique_algHom [Fintype W.Edge] [IsDomain R]
    {ψ : ∀ x, blockInvariants R (W.edge x) →ₐ[R] B}
    (h : ∀ a, (ψ (W.left a)).comp (W.leftInvariants R a) =
      (ψ (W.right a)).comp (W.rightInvariants R a)) :
    ∃! φ : W.ring R →ₐ[R] B, ∀ x, φ.comp (W.edgeClass R x) = ψ x := by
  obtain ⟨φ, hφ⟩ := W.exists_comp_edgePolynomial_eq R ψ
  have key : (W.relations R).comap (W.symmetricPolynomials R).val ≤ RingHom.ker φ := by
    intro z hz
    refine W.mem_of_val_mem_map ((Ideal.span_le.2 ?_ : W.relations R ≤ _) hz)
    rintro _ ⟨a, f, hf, rfl⟩
    refine Ideal.mem_map_of_mem _ (x := W.edgePolynomial R _ (W.leftInvariants R a ⟨f, hf⟩) -
      W.edgePolynomial R _ (W.rightInvariants R a ⟨f, hf⟩)) ?_
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    exact (DFunLike.congr_fun (hφ _) _).trans ((DFunLike.congr_fun (h a) ⟨f, hf⟩).trans
      (DFunLike.congr_fun (hφ _) _).symm)
  refine ⟨Ideal.Quotient.liftₐ _ φ key, fun x ↦ (AlgHom.ext fun f ↦ ?_).trans (hφ x), fun φ' hφ' ↦
    Ideal.Quotient.algHom_ext _ (W.symmetricPolynomials_hom_ext fun x ↦ ?_)⟩
  · rfl
  · exact (hφ' x).trans (hφ x).symm

end WebsterWilliamson.Web
