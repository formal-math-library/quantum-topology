import Canon.NumberTheory.Automorphic.TraceFormula.SplitComponent
import Canon.AlgebraicGeometry.Group.Reductive.ParabolicSubgroup

universe u

open CategoryTheory
open scoped NumberField.AdeleRing

noncomputable section

namespace AlgebraicGeometry.AffineGroupScheme.ClosedSubgroup

variable {K : Type u} [Field K] [PerfectField K] {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
  [(G ⋙ forget GrpCat).IsCorepresentable]

/-- `F(M)`: the parabolic subgroups `Q` of `G` over `K` with `M ≤ Q`, recorded by their points.
See more: arthur-intro-trace-formula, §16, p. 92, unnumbered.
See more: clay-harmonic-analysis-trace-formula, §16, unnumbered, p. 91-92.
Catalogue: nt-def-the-sets-l-m-f-m-and-p-m. -/
def parabolicSubgroupsContaining (M : ClosedSubgroup G) :
    Set (∀ R : CommAlgCat.{u} K, Subgroup (G.obj R)) :=
  {S | ∃ Q : ClosedSubgroup G, Q.IsParabolic ∧
    (∀ R, (M.ι.app R).hom.range ≤ (Q.ι.app R).hom.range) ∧
    S = fun R => (Q.ι.app R).hom.range}

end AlgebraicGeometry.AffineGroupScheme.ClosedSubgroup

namespace AlgebraicGroup

section Restriction

variable {k : Type u} [CommRing k] {H G : CommAlgCat.{u} k ⥤ GrpCat.{u}}

/-- The restriction `X(G) → X(H)`, `χ ↦ χ ∘ f`, along `f : H → G`
(`X(M_{P₂}) → X(M_{P₁})`).
See more: arthur-intro-trace-formula, §5, unnumbered, p. 24.
See more: clay-harmonic-analysis-trace-formula, §5, unnumbered, p. 24.
Catalogue: nt-con-restriction-maps-and-the-decomposition-a-p1-a-p2-a-p2-p1-for. -/
def restrictCharacters (f : H ⟶ G) : CharacterGroup G →+ CharacterGroup H where
  toFun χ := .ofMul
    { app := fun R => ((Additive.toMul χ).app R).comp (f.app R).hom
      naturality := fun φ h => by
        have e := congrArg (fun q => q.hom h) (f.naturality φ)
        simp only [GrpCat.hom_comp, MonoidHom.coe_comp, Function.comp_apply] at e ⊢
        rw [e, (Additive.toMul χ).naturality] }
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The dual `𝔞_H → 𝔞_G`, `X ↦ X ∘ (χ ↦ χ ∘ f)`, of the restriction
(`𝔞_{P₁} ↠ 𝔞_{P₂}`).
See more: arthur-intro-trace-formula, §5, unnumbered, p. 24.
See more: clay-harmonic-analysis-trace-formula, §5, unnumbered, p. 24.
Catalogue: nt-con-restriction-maps-and-the-decomposition-a-p1-a-p2-a-p2-p1-for. -/
def splitComponentRestriction (f : H ⟶ G) :
    SplitComponentSpace H →ₗ[ℝ] SplitComponentSpace G where
  toFun X := X.comp (restrictCharacters f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `𝔞_{P₁}^{P₂}`: the kernel of `𝔞_H → 𝔞_G`, so that
`𝔞_{P₁} = 𝔞_{P₂} ⊕ 𝔞_{P₁}^{P₂}`.
See more: arthur-intro-trace-formula, §5, unnumbered, p. 24.
See more: clay-harmonic-analysis-trace-formula, §5, unnumbered, p. 24.
Catalogue: nt-con-restriction-maps-and-the-decomposition-a-p1-a-p2-a-p2-p1-for. -/
def relativeSplitComponentSpace (f : H ⟶ G) : Submodule ℝ (SplitComponentSpace H) :=
  LinearMap.ker (splitComponentRestriction f)

end Restriction

section Adelic

open NumberField

variable {F : Type} [Field F] [NumberField F] (G : CommAlgCat.{0} F ⥤ GrpCat.{0})
  [(G ⋙ forget GrpCat).IsCorepresentable]

open AlgebraicGeometry.AffineGroupScheme in
/-- A subgroup `K ≤ G(𝔸_F)` with `K ∩ H(𝔸) ⊆ H(𝔸)¹` for every closed subgroup `H`
(`|χ(k)| = 1` for `χ ∈ X(H)`): the consequence of compactness on which `H_P` is well defined.
Not the source's maximal compact `K` (no topology on `G(𝔸_F)` is available): `K = 1` is one.
See more: arthur-intro-trace-formula, §4, unnumbered, p. 24.
See more: clay-harmonic-analysis-trace-formula, §4, unnumbered, p. 24.
Catalogue: nt-con-the-map-h-p-g-a-a-p. -/
structure NormOneAdelicSubgroup where
  /-- The subgroup `K`. -/
  carrier : Subgroup (G.obj (.of F 𝔸[F]))
  mem_normOne : ∀ (H : ClosedSubgroup G) (h : H.group.obj (.of F 𝔸[F])),
    (H.ι.app _).hom h ∈ carrier → h ∈ normOneAdelicPoints H.group

open AlgebraicGeometry.AffineGroupScheme in
/-- A `NormOneAdelicSubgroup` `K` with a minimal parabolic `P₀` and `G(𝔸_F) = P₀(𝔸_F) K`,
the factorisation on which `H_{P₀}` is defined. Not the source's Iwasawa datum: `K` is neither
compact nor maximal.
See more: arthur-intro-trace-formula, §4, unnumbered, p. 24.
See more: clay-harmonic-analysis-trace-formula, §4, unnumbered, p. 24.
Catalogue: nt-con-the-map-h-p-g-a-a-p. -/
structure NormOneIwasawaDatum extends NormOneAdelicSubgroup G where
  /-- The minimal parabolic `P₀`. -/
  minimalParabolic : ClosedSubgroup G
  /-- `P₀` is a minimal parabolic subgroup of `G`. -/
  isMinimalParabolic : minimalParabolic.IsMinimalParabolic
  /-- `G(𝔸_F) = P₀(𝔸_F) K`: every `x` is `p k` with `p ∈ P₀(𝔸_F)` and `k ∈ K`. -/
  exists_mul : ∀ x : G.obj (.of F 𝔸[F]), ∃ p, ∃ k ∈ carrier,
    x = (minimalParabolic.ι.app _).hom p * k

variable {G} in
open AlgebraicGeometry.AffineGroupScheme in
/-- `H_P : G(𝔸_F) → 𝔞_P`, `H_P(pk) = H_P(p)` for `G(𝔸_F) = P(𝔸_F) K`
(`H_P(nmk) = H_{M_P}(m)`), `𝔞_P = Hom(X(P), ℝ)`; independent of the factorisation by
`mem_normOne`.
See more: arthur-intro-trace-formula, §4, unnumbered, p. 24.
See more: clay-harmonic-analysis-trace-formula, §4, unnumbered, p. 24.
Catalogue: nt-con-the-map-h-p-g-a-a-p. -/
def NormOneAdelicSubgroup.heightMap (K : NormOneAdelicSubgroup G) (P : ClosedSubgroup G)
    (hP : ∀ x : G.obj (.of F 𝔸[F]), ∃ p, ∃ k ∈ K.carrier, x = (P.ι.app _).hom p * k)
    (x : G.obj (.of F 𝔸[F])) : Multiplicative (SplitComponentSpace P.group) :=
  harishChandraMap P.group (Classical.choose (hP x))

end Adelic

end AlgebraicGroup

namespace Matrix.GeneralLinearGroup

variable {n : ℕ} (c : Composition n) (R : Type*) [CommRing R]

/-- The standard parabolic `P ≤ GL_n(R)` of `c = (n₁, …, n_p)`: block upper triangular
matrices.
See more: arthur-intro-trace-formula, §4, unnumbered example (G = GL(n)), p. 22.
See more: clay-harmonic-analysis-trace-formula, §4, unnumbered example (G = GL(n)), p. 22.
Catalogue: nt-con-block-upper-triangular-standard-parabolic-subgroups-of-gl-n. -/
def standardParabolic : Subgroup (GL (Fin n) R) where
  carrier := {g | (g : Matrix (Fin n) (Fin n) R).BlockTriangular c.index}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Units.val_mul] at ha hb ⊢
    exact ha.mul hb
  one_mem' := Matrix.blockTriangular_one
  inv_mem' {g} hg := by
    have := g.invertible
    simp only [Set.mem_ofPred_eq, Matrix.coe_units_inv] at hg ⊢
    exact Matrix.blockTriangular_inv_of_blockTriangular hg

/-- The canonical Levi `M_P = {diag(m₁, …, m_p) | m_i ∈ GL_{n_i}(R)}` of the standard
parabolic.
See more: arthur-intro-trace-formula, §4, unnumbered example (G = GL(n)), p. 22.
See more: clay-harmonic-analysis-trace-formula, §4, unnumbered example (G = GL(n)), p. 22.
Catalogue: nt-con-block-upper-triangular-standard-parabolic-subgroups-of-gl-n. -/
def standardLevi : Subgroup (GL (Fin n) R) where
  carrier := {g | ∀ i j, c.index i ≠ c.index j → (g : Matrix (Fin n) (Fin n) R) i j = 0}
  mul_mem' {a b} ha hb i j hij := by
    rw [Units.val_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases h : c.index i = c.index l
    · rw [hb l j (h ▸ hij), mul_zero]
    · rw [ha i l h, zero_mul]
  one_mem' i j hij := Matrix.one_apply_ne fun h => hij (congrArg c.index h)
  inv_mem' {g} hg i j hij := by
    have := g.invertible
    rw [Matrix.coe_units_inv]
    rcases hij.lt_or_gt with h | h
    · exact Matrix.blockTriangular_inv_of_blockTriangular (b := OrderDual.toDual ∘ c.index)
        (fun i j h' => hg i j fun e => h'.ne (by simp only [Function.comp_apply, e])) h
    · exact Matrix.blockTriangular_inv_of_blockTriangular (fun i j h' => hg i j h'.ne') h

/-- The unipotent radical `N_P`: block upper triangular with identity diagonal blocks.
See more: arthur-intro-trace-formula, §4, unnumbered example (G = GL(n)), p. 22.
See more: clay-harmonic-analysis-trace-formula, §4, unnumbered example (G = GL(n)), p. 22.
Catalogue: nt-con-block-upper-triangular-standard-parabolic-subgroups-of-gl-n. -/
def standardUnipotentRadical : Subgroup (GL (Fin n) R) :=
  have key : ∀ {A B : Matrix (Fin n) (Fin n) R}, A.BlockTriangular c.index →
      B.BlockTriangular c.index → ∀ i j, c.index i = c.index j → (A * B) i j =
        ∑ l ∈ Finset.univ.filter (fun l => c.index l = c.index i), A i l * B l j := by
    intro A B hA hB i j hij
    rw [Matrix.mul_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun l => c.index l = c.index i), add_eq_left]
    refine Finset.sum_eq_zero fun l hl => ?_
    rcases Ne.lt_or_gt (Finset.mem_filter.mp hl).2 with h | h
    · rw [hA h, zero_mul]
    · rw [hB (hij ▸ h), mul_zero]
  { carrier := {g | (g : Matrix (Fin n) (Fin n) R).BlockTriangular c.index ∧ ∀ i j,
      c.index i = c.index j →
        (g : Matrix (Fin n) (Fin n) R) i j = (1 : Matrix (Fin n) (Fin n) R) i j}
    mul_mem' := fun {a b} ha hb => ⟨by rw [Units.val_mul]; exact ha.1.mul hb.1,
      fun i j hij => by
      rw [Units.val_mul, key ha.1 hb.1 i j hij, ← Matrix.one_mul (1 : Matrix (Fin n) (Fin n) R),
        key Matrix.blockTriangular_one Matrix.blockTriangular_one i j hij]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl' := (Finset.mem_filter.mp hl).2
      rw [ha.2 i l hl'.symm, hb.2 l j (hl'.trans hij)]⟩
    one_mem' := ⟨Matrix.blockTriangular_one, fun _ _ _ => rfl⟩
    inv_mem' := fun {g} hg => by
      have := g.invertible
      have hi : ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R).BlockTriangular c.index := by
        rw [Matrix.coe_units_inv]; exact Matrix.blockTriangular_inv_of_blockTriangular hg.1
      refine ⟨hi, fun i j hij => ?_⟩
      have h1 : (((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) *
          (g : Matrix (Fin n) (Fin n) R)) i j = (1 : Matrix (Fin n) (Fin n) R) i j := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [key hi hg.1 i j hij] at h1
      rw [← h1]
      conv_lhs => rw [← Matrix.mul_one ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)]
      rw [key hi Matrix.blockTriangular_one i j hij]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [hg.2 l j ((Finset.mem_filter.mp hl).2.trans hij)] }

/-- The split component `A_P = {diag(a₁ I_{n₁}, …, a_p I_{n_p})}`: the centre of `M_P`.
See more: arthur-intro-trace-formula, §4, unnumbered example (G = GL(n)), p. 22.
See more: clay-harmonic-analysis-trace-formula, §4, unnumbered example (G = GL(n)), p. 22.
Catalogue: nt-con-block-upper-triangular-standard-parabolic-subgroups-of-gl-n. -/
def standardSplitComponent : Subgroup (GL (Fin n) R) :=
  (Subgroup.center (standardLevi c R)).map (standardLevi c R).subtype

/-- The rational character `χ_i(m) = det(m_i)` of `M_P`, `m = diag(m₁, …, m_p)`, for the block
`i` of `c`: the determinant of the `i`-th diagonal block, a homomorphism `M_P(R) → Rˣ` given by
one formula for every commutative ring `R` (natural in `R`). The `χ_i` are the basis of
`X(M_P)_ℚ` in the source.
See more: arthur-intro-trace-formula, §4, unnumbered example (G = GL(n)), p. 22.
See more: clay-harmonic-analysis-trace-formula, §4, unnumbered example (G = GL(n)), p. 22.
Catalogue: nt-con-block-upper-triangular-standard-parabolic-subgroups-of-gl-n. -/
def standardLeviBlockDet (i : Fin c.length) : standardLevi c R →* Rˣ :=
  have key : ∀ a b : standardLevi c R,
      (((a * b : standardLevi c R) : GL (Fin n) R) : Matrix (Fin n) (Fin n) R).toSquareBlock
        c.index i =
      ((a : GL (Fin n) R) : Matrix (Fin n) (Fin n) R).toSquareBlock c.index i *
        ((b : GL (Fin n) R) : Matrix (Fin n) (Fin n) R).toSquareBlock c.index i := by
    intro a b
    have h0 : ((a : GL (Fin n) R) : Matrix (Fin n) (Fin n) R).toBlock (fun l => c.index l = i)
        (fun l => ¬c.index l = i) = 0 := by
      ext x y
      exact a.2 x y fun h => y.2 (h.symm.trans x.2)
    change Matrix.toBlock _ _ _ = Matrix.toBlock _ _ _ * Matrix.toBlock _ _ _
    rw [Subgroup.coe_mul, Units.val_mul, Matrix.toBlock_mul_eq_add _ (fun l => c.index l = i),
      h0, Matrix.zero_mul, add_zero]
  have one : ((1 : Matrix (Fin n) (Fin n) R).toSquareBlock c.index i) = 1 :=
    Matrix.toBlock_one_self _
  { toFun := fun g =>
      ⟨(((g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R).toSquareBlock c.index i).det,
        Matrix.det ((((g⁻¹ : standardLevi c R) : GL (Fin n) R) :
          Matrix (Fin n) (Fin n) R).toSquareBlock c.index i),
        (by rw [← Matrix.det_mul, ← key, mul_inv_cancel, Subgroup.coe_one, Units.val_one, one,
          Matrix.det_one]),
        (by rw [← Matrix.det_mul, ← key, inv_mul_cancel, Subgroup.coe_one, Units.val_one, one,
          Matrix.det_one])⟩
    map_one' := Units.ext (by
      change Matrix.det ((((1 : standardLevi c R) : GL (Fin n) R) :
        Matrix (Fin n) (Fin n) R).toSquareBlock c.index i) = 1
      rw [Subgroup.coe_one, Units.val_one, one, Matrix.det_one])
    map_mul' := fun a b => Units.ext (by
      simp only [Units.val_mul]
      rw [key, Matrix.det_mul]) }

end Matrix.GeneralLinearGroup
