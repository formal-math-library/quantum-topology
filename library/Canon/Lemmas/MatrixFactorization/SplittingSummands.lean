import Canon.Lemmas.MatrixFactorization.Splitting
import Canon.MatrixFactorization.Functors

/-!
# Splitting a complex with one term along a decomposition of that term

A cochain complex that consists of one object `M` in one degree `j` is split as soon as `M` is
written as a finite direct sum, by inclusions and projections of its summands
(`Splitting.singleOfSummands`); the matrix of its differential is zero.

The case that is used: a graded factorization with zero differential on a finite basis is the
direct sum of factorizations of rank one, one for every basis element
(`GradedFactorization.zeroDifferentialι`, `GradedFactorization.zeroDifferentialπ`,
`Splitting.ofZeroDifferential`). The summands may be indexed along a bijection onto the basis,
and the parity and the degree of each of them may be written in any form that is equal to the
parity and the degree of its basis element.
-/

open CategoryTheory

universe v u

namespace MatrixFactorization

section singleOfSummands

variable {C : Type u} [Category.{v} C] [Preadditive C] [Limits.HasZeroObject C]
  (M : C) (j : ℤ) {T : Type} [Fintype T] (N : T → C) (i : ∀ t, N t ⟶ M) (p : ∀ t, M ⟶ N t)
  (h1 : ∀ t, i t ≫ p t = 𝟙 (N t)) (h2 : ∀ t t', t ≠ t' → i t ≫ p t' = 0)
  (h3 : ∑ t, p t ≫ i t = 𝟙 M)

/-- The splitting of a complex with the one term `M`, in degree `j`, that comes from inclusions
`i t` and projections `p t` which make `M` the direct sum of the objects `N t`. -/
noncomputable def Splitting.singleOfSummands :
    Splitting ((HomologicalComplex.single C (ComplexShape.up ℤ) j).obj M) T where
  obj := N
  deg _ := j
  ι k t := if hk : k = j then
      i t ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) j M).inv ≫
        eqToHom (congrArg ((HomologicalComplex.single C (ComplexShape.up ℤ) j).obj M).X hk.symm)
    else 0
  π k t := if hk : k = j then
      eqToHom (congrArg ((HomologicalComplex.single C (ComplexShape.up ℤ) j).obj M).X hk) ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) j M).hom ≫ p t
    else 0
  ι_π_self t := by simp [h1]
  ι_π_of_ne k t t' ht := by
    by_cases hk : k = j
    · subst hk
      simp [h2 t t' ht]
    · simp [hk]
  ι_eq_zero k _ hk := dif_neg hk
  π_eq_zero k _ hk := dif_neg hk
  sum_π_ι k := by
    by_cases hk : k = j
    · subst hk
      simp only [dite_true, eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc]
      simp only [← Category.assoc, ← Preadditive.sum_comp]
      simp only [Category.assoc, ← Preadditive.comp_sum]
      rw [h3, Category.id_comp, Iso.hom_inv_id]
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) j M k hk).eq_of_src _ _

/-- The differential of a complex with one term is zero, so every entry of its matrix is. -/
@[simp]
theorem Splitting.singleOfSummands_mat (t t' : T) :
    (Splitting.singleOfSummands M j N i p h1 h2 h3).mat t t' = 0 :=
  Splitting.mat_eq_zero _ (by
    show j ≠ j + 1
    omega)

end singleOfSummands

namespace GradedFactorization

variable {ι : Type} {n : ℕ}

/-- Between free modules with their standard bases, the map that sends the basis element `g` to
the basis element `h` and the other basis elements to zero preserves parity and degree as soon
as `g` and `h` have the same parity and the same degree. -/
theorem isGradedMap_lsingle_comp_lapply {G H : Type} (pG : G → ZMod 2) (dG : G → ℤ)
    (pH : H → ZMod 2) (dH : H → ℤ) (g : G) (h : H) (hp : pH h = pG g) (hd : dH h = dG g) :
    IsGradedMap (Finsupp.basisSingleOne (R := MvPolynomial ι ℚ)) pG dG
      (Finsupp.basisSingleOne (R := MvPolynomial ι ℚ)) pH dH
      (Finsupp.lsingle (R := MvPolynomial ι ℚ) (M := MvPolynomial ι ℚ) h ∘ₗ Finsupp.lapply g)
      0 0 := by
  classical
  intro g' h'
  have key : (Finsupp.basisSingleOne (R := MvPolynomial ι ℚ)).repr
      ((Finsupp.lsingle (R := MvPolynomial ι ℚ) (M := MvPolynomial ι ℚ) h ∘ₗ Finsupp.lapply g)
        ((Finsupp.basisSingleOne (R := MvPolynomial ι ℚ)) g')) h'
      = if g' = g ∧ h = h' then 1 else 0 := by
    by_cases hg : g' = g <;> by_cases hh : h = h' <;> simp [hg, hh]
  rw [key]
  by_cases hc : g' = g ∧ h = h'
  · obtain ⟨rfl, rfl⟩ := hc
    refine ⟨fun hne => absurd (hp.trans (add_zero _).symm) hne, ?_⟩
    rw [if_pos ⟨rfl, rfl⟩, hd]
    simpa using HasDegree.one
  · rw [if_neg hc]
    exact ⟨fun _ => rfl, HasDegree.zero _⟩

variable (G : Type) (parity : G → ZMod 2) (deg : G → ℤ)

/-- The inclusion of the summand of the basis element `g` into a factorization with zero
differential. The summand is the factorization of rank one with zero differential whose parity
`ε` and degree `a` are those of `g`. -/
noncomputable def zeroDifferentialι (g : G) {ε : ZMod 2} {a : ℤ} (hε : parity g = ε)
    (ha : deg g = a) :
    zeroDifferential ι n Unit (fun _ => ε) (fun _ => a) ⟶ zeroDifferential ι n G parity deg :=
  ⟨Finsupp.lsingle g ∘ₗ Finsupp.lapply (),
    isGradedMap_lsingle_comp_lapply _ _ _ _ () g hε ha, by
    show _ ∘ₗ (0 : _ →ₗ[MvPolynomial ι ℚ] _) = (0 : _ →ₗ[MvPolynomial ι ℚ] _) ∘ₗ _
    rw [LinearMap.comp_zero, LinearMap.zero_comp]⟩

/-- The projection of a factorization with zero differential onto the summand of the basis
element `g`, the factorization of rank one with zero differential whose parity `ε` and degree
`a` are those of `g`. -/
noncomputable def zeroDifferentialπ (g : G) {ε : ZMod 2} {a : ℤ} (hε : parity g = ε)
    (ha : deg g = a) :
    zeroDifferential ι n G parity deg ⟶ zeroDifferential ι n Unit (fun _ => ε) (fun _ => a) :=
  ⟨Finsupp.lsingle () ∘ₗ Finsupp.lapply g,
    isGradedMap_lsingle_comp_lapply _ _ _ _ g () hε.symm ha.symm, by
    show _ ∘ₗ (0 : _ →ₗ[MvPolynomial ι ℚ] _) = (0 : _ →ₗ[MvPolynomial ι ℚ] _) ∘ₗ _
    rw [LinearMap.comp_zero, LinearMap.zero_comp]⟩

/-- The inclusion of a summand followed by its projection is the identity. -/
theorem zeroDifferentialι_π_self (g : G) {ε : ZMod 2} {a : ℤ} (hε : parity g = ε)
    (ha : deg g = a) :
    zeroDifferentialι (ι := ι) (n := n) G parity deg g hε ha
      ≫ zeroDifferentialπ G parity deg g hε ha = 𝟙 _ := by
  apply Subtype.ext
  show (Finsupp.lsingle () ∘ₗ Finsupp.lapply g) ∘ₗ (Finsupp.lsingle g ∘ₗ Finsupp.lapply ())
    = LinearMap.id
  ext u
  simp

/-- The inclusion of a summand followed by the projection onto another one is zero. -/
theorem zeroDifferentialι_π_of_ne {g g' : G} (h : g ≠ g') {ε ε' : ZMod 2} {a a' : ℤ}
    (hε : parity g = ε) (ha : deg g = a) (hε' : parity g' = ε') (ha' : deg g' = a') :
    zeroDifferentialι (ι := ι) (n := n) G parity deg g hε ha
      ≫ zeroDifferentialπ G parity deg g' hε' ha' = 0 := by
  apply Subtype.ext
  show (Finsupp.lsingle () ∘ₗ Finsupp.lapply g') ∘ₗ (Finsupp.lsingle g ∘ₗ Finsupp.lapply ())
    = 0
  ext u
  simp [h]

/-- The underlying map of a finite sum of homomorphisms is the sum of the underlying maps. -/
theorem sum_val {w : MvPolynomial ι ℚ} {M N : GradedFactorization ι n w} {α : Type}
    (s : Finset α) (f : α → (M ⟶ N)) : (∑ x ∈ s, f x).1 = ∑ x ∈ s, (f x).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, add_val, ih]

/-- The idempotents of the summands of all basis elements, listed along a bijection `e` onto
the basis, add up to the identity. -/
theorem sum_zeroDifferentialπ_ι [Fintype G] {T : Type} [Fintype T] (e : T ≃ G)
    (ε : T → ZMod 2) (a : T → ℤ) (hε : ∀ t, parity (e t) = ε t) (ha : ∀ t, deg (e t) = a t) :
    ∑ t, zeroDifferentialπ (ι := ι) (n := n) G parity deg (e t) (hε t) (ha t)
      ≫ zeroDifferentialι G parity deg (e t) (hε t) (ha t) = 𝟙 _ := by
  classical
  apply Subtype.ext
  rw [sum_val]
  show ∑ t : T, (Finsupp.lsingle (e t) ∘ₗ Finsupp.lapply ())
      ∘ₗ (Finsupp.lsingle () ∘ₗ Finsupp.lapply (e t))
    = (LinearMap.id : (G →₀ MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] (G →₀ MvPolynomial ι ℚ))
  rw [Equiv.sum_comp e fun g : G => (Finsupp.lsingle (R := MvPolynomial ι ℚ)
    (M := MvPolynomial ι ℚ) g ∘ₗ Finsupp.lapply ()) ∘ₗ (Finsupp.lsingle () ∘ₗ Finsupp.lapply g)]
  ext g' h
  simp [Finsupp.single_apply, Finsupp.finsetSum_apply]

end GradedFactorization

open GradedFactorization in
/-- The splitting of a factorization with zero differential on a finite basis, placed in the
cohomological degree `j`, into its summands of rank one. The summands are indexed by `T` along a
bijection `e` onto the basis, and the summand of `t` is written with the parity `ε t` and the
degree `a t`, which are those of the basis element `e t`. -/
noncomputable def Splitting.ofZeroDifferential {ι : Type} {n : ℕ} (G : Type) [Fintype G]
    (parity : G → ZMod 2) (deg : G → ℤ) (j : ℤ) {T : Type} [Fintype T] (e : T ≃ G)
    (ε : T → ZMod 2) (a : T → ℤ) (hε : ∀ t, parity (e t) = ε t) (ha : ∀ t, deg (e t) = a t) :
    Splitting ((HomologicalComplex.single (GradedFactorization ι n 0) (ComplexShape.up ℤ) j).obj
      (zeroDifferential ι n G parity deg)) T :=
  Splitting.singleOfSummands (zeroDifferential ι n G parity deg) j
    (fun t => zeroDifferential ι n Unit (fun _ => ε t) (fun _ => a t))
    (fun t => zeroDifferentialι G parity deg (e t) (hε t) (ha t))
    (fun t => zeroDifferentialπ G parity deg (e t) (hε t) (ha t))
    (fun t => zeroDifferentialι_π_self G parity deg (e t) (hε t) (ha t))
    (fun t t' h => zeroDifferentialι_π_of_ne G parity deg (fun h' => h (e.injective h'))
      (hε t) (ha t) (hε t') (ha t'))
    (sum_zeroDifferentialπ_ι G parity deg e ε a hε ha)

section ofZeroDifferential

open GradedFactorization

variable {ι : Type} {n : ℕ} (G : Type) [Fintype G] (parity : G → ZMod 2) (deg : G → ℤ) (j : ℤ)
  {T : Type} [Fintype T] (e : T ≃ G) (ε : T → ZMod 2) (a : T → ℤ)
  (hε : ∀ t, parity (e t) = ε t) (ha : ∀ t, deg (e t) = a t)

/-- Every entry of the matrix of the splitting of a factorization with zero differential, placed
in one cohomological degree, is zero. -/
@[simp]
theorem Splitting.ofZeroDifferential_mat (t t' : T) :
    (Splitting.ofZeroDifferential (ι := ι) (n := n) G parity deg j e ε a hε ha).mat t t' = 0 :=
  Splitting.singleOfSummands_mat ..

end ofZeroDifferential

end MatrixFactorization
