import Canon.Lemmas.Soergel.TwistedCoordinates
import Canon.Lemmas.MatrixFactorization.MatrixBaseChange

/-!
# Blocks of bimodule maps as homomorphisms of matrix representations

A complex of graded bimodules over `R = ℚ[x_1, …, x_n]` with twisted coordinates over `R` is
given by the matrices of the left multiplications and of the differential.  When the index set
of the coordinates is cut into blocks that the left multiplications preserve, each block is a
graded matrix representation of `R`, and a bimodule map between two such complexes is a matrix
of homomorphisms between the representations of the blocks.  This file extracts these blocks and
shows that a homotopy equivalence of complexes of bimodules becomes a family of homomorphisms of
matrix representations satisfying the identities of a homotopy equivalence, block by block.

## Main definitions

* `Soergel.Blocks D A h z`: a decomposition of the index set of the data `D` into blocks on which
  the representation `D.rep` restricts to the matrix representations `A β`.
* `Soergel.Blocks.blockHom`: the block of a bimodule map, a homomorphism of matrix
  representations.

## Main results

* `Soergel.Blocks.sum_blockHom_comp_eq`: two equal composites of bimodule maps have the same
  blocks; for a chain map this says that its blocks commute with the blocks of the
  differentials.
* `Soergel.Blocks.sum_blockHom_comp_eq_id_add`: the blocks of a homotopy between a composite
  and the identity satisfy the homotopy identity.
-/

noncomputable section

open MvPolynomial CategoryTheory MatrixFactorization

namespace Soergel

open BimoduleComplex

variable {n : ℕ} {w : MvPolynomial (Fin n) ℚ}

/-- A decomposition of the data `D` into blocks indexed by `B`: every index of `D` lies in
exactly one block, the representation `D.rep` preserves the blocks and restricts on the block
`β` to the graded matrix representation `A β`, whose degrees are the internal degrees of `D`
shifted by `z`, and the homological degree is the constant `h β` on the block `β`. -/
structure Blocks {C : Type} [Fintype C] [DecidableEq C] (D : DRep ℚ n C) {B : Type}
    (A : B → MatRep (Fin n) (Fin n) w w) (h : B → ℤ) (z : ℤ) where
  /-- the inclusion of a block -/
  incl : ∀ β, (A β).C → C
  bij : Function.Bijective fun x : Σ β, (A β).C => incl x.1 x.2
  rep : ∀ β (f : MvPolynomial (Fin n) ℚ) a' a,
    D.rep f (incl β a') (incl β a) = (A β).toAlgHom f a' a
  off : ∀ β β' (f : MvPolynomial (Fin n) ℚ) a' a, β ≠ β' → D.rep f (incl β' a') (incl β a) = 0
  ideg : ∀ β a, D.ideg (incl β a) + z = (A β).deg a
  hdeg : ∀ β a, D.hdeg (incl β a) = h β

namespace Blocks

variable {C C' C'' : Type} [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C']
  [Fintype C''] [DecidableEq C''] {D : DRep ℚ n C} {D' : DRep ℚ n C'} {D'' : DRep ℚ n C''}
  {B B' B'' : Type} {A : B → MatRep (Fin n) (Fin n) w w} {A' : B' → MatRep (Fin n) (Fin n) w w}
  {A'' : B'' → MatRep (Fin n) (Fin n) w w} {h : B → ℤ} {h' : B' → ℤ} {h'' : B'' → ℤ}
  {z : ℤ}

/-- The inclusion of a block is injective. -/
theorem incl_injective (𝔅 : Blocks D A h z) (β : B) : Function.Injective (𝔅.incl β) := by
  intro a a' haa
  have := 𝔅.bij.injective (a₁ := ⟨β, a⟩) (a₂ := ⟨β, a'⟩) haa
  exact eq_of_heq (Sigma.mk.inj this).2

/-- Two different blocks are disjoint. -/
theorem incl_ne (𝔅 : Blocks D A h z) {β β' : B} (hne : β ≠ β') (a : (A β).C) (a' : (A β').C) :
    𝔅.incl β a ≠ 𝔅.incl β' a' := by
  intro haa
  have := 𝔅.bij.injective (a₁ := ⟨β, a⟩) (a₂ := ⟨β', a'⟩) haa
  exact hne (Sigma.mk.inj this).1

/-- A sum over all indices is the sum over the blocks of the sums over each block. -/
theorem sum_eq [Fintype B] (𝔅 : Blocks D A h z) {M : Type*} [AddCommMonoid M] (g : C → M) :
    ∑ c, g c = ∑ β, ∑ a, g (𝔅.incl β a) :=
  (Fintype.sum_bijective _ 𝔅.bij (fun x : Σ β, (A β).C => g (𝔅.incl x.1 x.2)) g
    (fun _ => rfl)).symm.trans (Fintype.sum_sigma _)

/-- The block of a matrix between the blocks `β` and `β'`. -/
def blockMat (𝔅 : Blocks D A h z) (𝔅' : Blocks D' A' h' z)
    (F : Matrix C' C (MvPolynomial (Fin n) ℚ)) (β : B) (β' : B') :
    Matrix (A' β').C (A β).C (MvPolynomial (Fin n) ℚ) :=
  F.submatrix (𝔅'.incl β') (𝔅.incl β)

theorem blockMat_apply (𝔅 : Blocks D A h z) (𝔅' : Blocks D' A' h' z)
    (F : Matrix C' C (MvPolynomial (Fin n) ℚ)) (β : B) (β' : B') (a' : (A' β').C) (a : (A β).C) :
    blockMat 𝔅 𝔅' F β β' a' a = F (𝔅'.incl β' a') (𝔅.incl β a) := rfl

/-- The blocks of a product of matrices. -/
theorem blockMat_mul [Fintype B'] (𝔅 : Blocks D A h z) (𝔅' : Blocks D' A' h' z)
    (𝔅'' : Blocks D'' A'' h'' z) (F : Matrix C' C (MvPolynomial (Fin n) ℚ))
    (G : Matrix C'' C' (MvPolynomial (Fin n) ℚ)) (β : B) (β'' : B'') :
    blockMat 𝔅 𝔅'' (G * F) β β'' = ∑ β', blockMat 𝔅' 𝔅'' G β' β'' * blockMat 𝔅 𝔅' F β β' := by
  refine Matrix.ext fun a'' a => ?_
  rw [blockMat_apply, Matrix.mul_apply, 𝔅'.sum_eq, Matrix.sum_apply]
  rfl

/-- The diagonal blocks of the identity matrix are identity matrices. -/
theorem blockMat_one_self (𝔅 : Blocks D A h z) (β : B) : blockMat 𝔅 𝔅 1 β β = 1 := by
  refine Matrix.ext fun a' a => ?_
  rw [blockMat_apply, Matrix.one_apply, Matrix.one_apply]
  exact if_congr (𝔅.incl_injective β).eq_iff rfl rfl

/-- The other blocks of the identity matrix vanish. -/
theorem blockMat_one_of_ne (𝔅 : Blocks D A h z) {β β' : B} (hne : β ≠ β') :
    blockMat 𝔅 𝔅 1 β β' = 0 := by
  refine Matrix.ext fun a' a => ?_
  rw [blockMat_apply, Matrix.one_apply, if_neg (𝔅.incl_ne hne.symm a' a)]
  rfl

/-- The block of a matrix multiplied on the right by a matrix of the representation. -/
theorem blockMat_mul_rep [Fintype B] (𝔅 : Blocks D A h z) (𝔅' : Blocks D' A' h' z)
    (F : Matrix C' C (MvPolynomial (Fin n) ℚ)) (f : MvPolynomial (Fin n) ℚ) (β : B) (β' : B') :
    blockMat 𝔅 𝔅' (F * D.rep f) β β' = blockMat 𝔅 𝔅' F β β' * (A β).toAlgHom f := by
  classical
  refine Matrix.ext fun a' a => ?_
  rw [blockMat_apply, Matrix.mul_apply, 𝔅.sum_eq, Finset.sum_eq_single β]
  · rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [𝔅.rep]
    rfl
  · intro β₂ _ hne
    refine Finset.sum_eq_zero fun a₂ _ => ?_
    rw [𝔅.off β β₂ f a₂ a hne.symm, mul_zero]
  · intro hβ
    exact absurd (Finset.mem_univ β) hβ

/-- The block of a matrix multiplied on the left by a matrix of the representation. -/
theorem blockMat_rep_mul [Fintype B'] (𝔅 : Blocks D A h z) (𝔅' : Blocks D' A' h' z)
    (F : Matrix C' C (MvPolynomial (Fin n) ℚ)) (f : MvPolynomial (Fin n) ℚ) (β : B) (β' : B') :
    blockMat 𝔅 𝔅' (D'.rep f * F) β β' = (A' β').toAlgHom f * blockMat 𝔅 𝔅' F β β' := by
  classical
  refine Matrix.ext fun a' a => ?_
  rw [blockMat_apply, Matrix.mul_apply, 𝔅'.sum_eq, Finset.sum_eq_single β']
  · rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [𝔅'.rep]
    rfl
  · intro β₂ _ hne
    refine Finset.sum_eq_zero fun a₂ _ => ?_
    rw [𝔅'.off β₂ β' f a' a₂ hne, zero_mul]
  · intro hβ
    exact absurd (Finset.mem_univ β') hβ

section Hom

variable [Fintype B] [Fintype B'] [Fintype B''] {T T' T'' : BimoduleComplex ℚ n}

/-- The matrix of a finite sum of homomorphisms of matrix representations is the sum of the
matrices. -/
theorem _root_.MatrixFactorization.MatRep.sum_val {ρ ρ' : MatRep (Fin n) (Fin n) w w}
    {α : Type*} (s : Finset α) (Φ : α → (ρ ⟶ ρ')) : (∑ x ∈ s, Φ x).1 = ∑ x ∈ s, (Φ x).1 :=
  map_sum (MatRep.homs ρ ρ').subtype Φ s

/-- The block of a bimodule map between two complexes with twisted coordinates over `R`, between
the blocks `β` and `β'`: a homomorphism of graded matrix representations. -/
def blockHom (𝔅 : Blocks D A h z) (𝔅' : Blocks D' A' h' z) (κ : TCoords T (regular ℚ n) D)
    (κ' : TCoords T' (regular ℚ n) D') {b : ℤ} {f : T.carrier →ₗ[ℚ] T'.carrier}
    (hf : IsBimodHom T T' 0 b f) (β : B) (β' : B') : A β ⟶ A' β' :=
  ⟨blockMat 𝔅 𝔅' (κ.toRCoords.matOf κ'.toRCoords f) β β', by
    refine ⟨fun a' a => ?_, fun p => ?_⟩
    · have hm := κ.toRCoords.matOf_apply_mem κ'.toRCoords hf.isRHom (𝔅'.incl β' a') (𝔅.incl β a)
      rw [polyPiece, mem_weightedHomogeneousSubmodule] at hm
      have e : κ.toRCoords.ideg (𝔅.incl β a) + 0 - κ'.toRCoords.ideg (𝔅'.incl β' a') =
          0 + (A β).deg a - (A' β').deg a' := by
        show D.ideg _ + 0 - D'.ideg _ = _
        rw [← 𝔅.ideg, ← 𝔅'.ideg]
        ring
      exact e ▸ hm
    · rw [← blockMat_mul_rep, ← blockMat_rep_mul, ← κ.toRCoords_leftMat, ← κ'.toRCoords_leftMat,
        RCoords.matOf_mul_leftMat _ _ hf.xr hf.xl]⟩

theorem blockHom_val (𝔅 : Blocks D A h z) (𝔅' : Blocks D' A' h' z) (κ : TCoords T (regular ℚ n) D)
    (κ' : TCoords T' (regular ℚ n) D') {b : ℤ} {f : T.carrier →ₗ[ℚ] T'.carrier}
    (hf : IsBimodHom T T' 0 b f) (β : B) (β' : B') :
    (blockHom 𝔅 𝔅' κ κ' hf β β').1 = blockMat 𝔅 𝔅' (κ.toRCoords.matOf κ'.toRCoords f) β β' :=
  rfl

/-- The block of a bimodule map of homological degree `b` vanishes unless the homological
degrees of the two blocks differ by `b`. -/
theorem blockHom_eq_zero (𝔅 : Blocks D A h z) (𝔅' : Blocks D' A' h' z)
    (κ : TCoords T (regular ℚ n) D) (κ' : TCoords T' (regular ℚ n) D') {b : ℤ}
    {f : T.carrier →ₗ[ℚ] T'.carrier} (hf : IsBimodHom T T' 0 b f) {β : B} {β' : B'}
    (hne : h' β' ≠ h β + b) : blockHom 𝔅 𝔅' κ κ' hf β β' = 0 := by
  refine MatRep.hom_ext (Matrix.ext fun a' a => ?_)
  rw [blockHom_val, blockMat_apply]
  refine κ.toRCoords.matOf_apply_eq_zero κ'.toRCoords hf.isRHom ?_
  show D'.hdeg _ ≠ D.hdeg _ + b
  rwa [𝔅.hdeg, 𝔅'.hdeg]

/-- The diagonal blocks of the identity are identities. -/
theorem blockHom_id_self (𝔅 : Blocks D A h z) (κ : TCoords T (regular ℚ n) D) (β : B) :
    blockHom 𝔅 𝔅 κ κ (IsBimodHom.id T) β β = 𝟙 (A β) := by
  refine MatRep.hom_ext ?_
  rw [blockHom_val, RCoords.matOf_id, blockMat_one_self, MatRep.id_val]

/-- The other blocks of the identity vanish. -/
theorem blockHom_id_of_ne (𝔅 : Blocks D A h z) (κ : TCoords T (regular ℚ n) D) {β β' : B}
    (hne : β ≠ β') : blockHom 𝔅 𝔅 κ κ (IsBimodHom.id T) β β' = 0 := by
  refine MatRep.hom_ext ?_
  rw [blockHom_val, RCoords.matOf_id, blockMat_one_of_ne 𝔅 hne, MatRep.zero_val]

/-- The matrix of the sum over the middle blocks of the composites of the blocks of two bimodule
maps is the block of the matrix of the composite. -/
theorem sum_blockHom_comp_val (𝔅 : Blocks D A h z) (𝔅' : Blocks D' A' h' z)
    (𝔅'' : Blocks D'' A'' h'' z) (κ : TCoords T (regular ℚ n) D) (κ' : TCoords T' (regular ℚ n) D')
    (κ'' : TCoords T'' (regular ℚ n) D'') {b b' : ℤ} {f : T.carrier →ₗ[ℚ] T'.carrier}
    {g : T'.carrier →ₗ[ℚ] T''.carrier} (hf : IsBimodHom T T' 0 b f)
    (hg : IsBimodHom T' T'' 0 b' g) (β : B) (β'' : B'') :
    (∑ β', blockHom 𝔅 𝔅' κ κ' hf β β' ≫ blockHom 𝔅' 𝔅'' κ' κ'' hg β' β'').1 =
      blockMat 𝔅 𝔅'' (κ.toRCoords.matOf κ''.toRCoords (g ∘ₗ f)) β β'' := by
  rw [MatRep.sum_val, RCoords.matOf_comp κ.toRCoords κ'.toRCoords κ''.toRCoords f hg.xr,
    blockMat_mul 𝔅 𝔅' 𝔅'']
  rfl

/-- The blocks of two equal composites of bimodule maps. -/
theorem sum_blockHom_comp_eq {C₁ : Type} [Fintype C₁] [DecidableEq C₁] {D₁ : DRep ℚ n C₁}
    {B₁ : Type} [Fintype B₁] {A₁ : B₁ → MatRep (Fin n) (Fin n) w w} {h₁ : B₁ → ℤ}
    {T₁ : BimoduleComplex ℚ n} (𝔅 : Blocks D A h z) (𝔅' : Blocks D' A' h' z)
    (𝔅₁ : Blocks D₁ A₁ h₁ z) (𝔅'' : Blocks D'' A'' h'' z) (κ : TCoords T (regular ℚ n) D)
    (κ' : TCoords T' (regular ℚ n) D') (κ₁ : TCoords T₁ (regular ℚ n) D₁)
    (κ'' : TCoords T'' (regular ℚ n) D'') {b b' c c' : ℤ} {f : T.carrier →ₗ[ℚ] T'.carrier}
    {g : T'.carrier →ₗ[ℚ] T''.carrier} {f₁ : T.carrier →ₗ[ℚ] T₁.carrier}
    {g₁ : T₁.carrier →ₗ[ℚ] T''.carrier} (hf : IsBimodHom T T' 0 b f)
    (hg : IsBimodHom T' T'' 0 b' g) (hf₁ : IsBimodHom T T₁ 0 c f₁)
    (hg₁ : IsBimodHom T₁ T'' 0 c' g₁) (heq : g ∘ₗ f = g₁ ∘ₗ f₁) (β : B) (β'' : B'') :
    ∑ β', blockHom 𝔅 𝔅' κ κ' hf β β' ≫ blockHom 𝔅' 𝔅'' κ' κ'' hg β' β'' =
      ∑ β₁, blockHom 𝔅 𝔅₁ κ κ₁ hf₁ β β₁ ≫ blockHom 𝔅₁ 𝔅'' κ₁ κ'' hg₁ β₁ β'' := by
  refine MatRep.hom_ext ?_
  rw [sum_blockHom_comp_val, sum_blockHom_comp_val, heq]

/-- The blocks of a homotopy: if `g ∘ f - 1 = d ∘ s + s ∘ d` for bimodule maps `f`, `g`, `s` and
the differential `d`, the same identity holds block by block. -/
theorem sum_blockHom_comp_eq_id_add (𝔅 : Blocks D A h z) (𝔅' : Blocks D' A' h' z)
    (κ : TCoords T (regular ℚ n) D) (κ' : TCoords T' (regular ℚ n) D') {b b' c : ℤ}
    {f : T.carrier →ₗ[ℚ] T'.carrier} {g : T'.carrier →ₗ[ℚ] T.carrier}
    {s : T.carrier →ₗ[ℚ] T.carrier} (hf : IsBimodHom T T' 0 b f) (hg : IsBimodHom T' T 0 b' g)
    (hs : IsBimodHom T T 0 c s) (heq : ∀ m, g (f m) - m = T.d (s m) + s (T.d m)) (β β₂ : B) :
    ∑ β', blockHom 𝔅 𝔅' κ κ' hf β β' ≫ blockHom 𝔅' 𝔅 κ' κ hg β' β₂ =
      blockHom 𝔅 𝔅 κ κ (IsBimodHom.id T) β β₂ +
        (∑ β₁, blockHom 𝔅 𝔅 κ κ hs β β₁ ≫ blockHom 𝔅 𝔅 κ κ (IsBimodHom.d T) β₁ β₂ +
          ∑ β₁, blockHom 𝔅 𝔅 κ κ (IsBimodHom.d T) β β₁ ≫ blockHom 𝔅 𝔅 κ κ hs β₁ β₂) := by
  refine MatRep.hom_ext ?_
  have h1 : g ∘ₗ f = LinearMap.id + (T.d ∘ₗ s + s ∘ₗ T.d) := by
    ext m
    have := heq m
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply, LinearMap.id_coe,
      id_eq]
    rw [← this]
    abel
  rw [sum_blockHom_comp_val, MatRep.add_val, MatRep.add_val, sum_blockHom_comp_val,
    sum_blockHom_comp_val, blockHom_val, h1, RCoords.matOf_add, RCoords.matOf_add]
  rfl

end Hom

end Blocks

end Soergel
