import Canon.Other.Proofs.Lemmas.Braid.Closure.Group
import Canon.Other.Proofs.Lemmas.Braid.Burau.Coloured
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.PointAtInfinity
import Canon.Other.Proofs.Lemmas.KnotPolynomial.LinkingHomTransport
import Canon.Other.Proofs.Lemmas.KnotPolynomial.PresentedOrderEqual
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# The multivariable Alexander polynomial of a closed braid

For a link with two or more components that projects to a closed-up braid word, the principal
minor of the coloured Burau matrix less the identity, at the inverse variables of the components
through the positions, is up to sign the difference of the last variable from one times a
multivariable Alexander polynomial of the link. For a knot it is an Alexander polynomial itself.

## See more

* J. S. Birman, *Braids, Links, and Mapping Class Groups*, Theorem 3.11.
-/

noncomputable section

namespace Canon.BraidWord

open Matrix AddMonoidAlgebra

variable {ι : Type}

/-- The monomials as units, at the opposite exponents: `v` acts as `t ^ (-v)`. -/
def inverseMonomialHom : Multiplicative (ι → ℤ) →* (AddMonoidAlgebra ℤ (ι → ℤ))ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun v => AddMonoidAlgebra.single (-v.toAdd) (1 : ℤ)
      map_one' := by simp [AddMonoidAlgebra.one_def]
      map_mul' := fun u v => by
        rw [single_mul_single, toAdd_mul, neg_add, one_mul] }

@[simp] theorem inverseMonomialHom_apply (v : Multiplicative (ι → ℤ)) :
    (inverseMonomialHom v : AddMonoidAlgebra ℤ (ι → ℤ)) = AddMonoidAlgebra.single (-v.toAdd) 1 :=
  rfl

/-- The variables of the positions: the inverse variable of the component through each. -/
def positionVariable [DecidableEq ι] {n : ℕ} (f : Fin n → ι) :
    Fin n → (AddMonoidAlgebra ℤ (ι → ℤ))ˣ :=
  inverseMonomialHom ∘ fun p => Multiplicative.ofAdd (Pi.single (f p) 1)

/-- The crossed homomorphism law read on the first coordinate of a homomorphism to the semidirect
product. -/
theorem left_map_mul_of_right_eq {R Q A π : Type*} [CommRing R] [AddCommGroup Q] [Module R Q]
    [CommGroup A] [Group π] {χ : A →* Rˣ} (ψ : π →* Multiplicative Q ⋊[unitAction χ Q] A)
    {φ : π →* A} (h : ∀ g, (ψ g).right = φ g) (g g' : π) :
    (ψ (g * g')).left.toAdd = (ψ g).left.toAdd + (χ (φ g) : R) • (ψ g').left.toAdd := by
  simp [SemidirectProduct.mul_left, h]

variable {m : ℕ} {w : BraidWord (m + 1)} {π : Type} [Group π] {k : ℕ}

/-- Generators through the positions that are cut out by the closing of the word have their
crossed homomorphisms cut out by the rows but the last of the coloured Burau matrix less one. -/
theorem closure_relations (μ : Fin (m + 1) → π) (hgen : Subgroup.closure (Set.range μ) = ⊤)
    (hμ : colourThrough w μ = μ)
    (hext : ∀ (G : Type) [Group G] (x : Fin (m + 1) → G), colourThrough w x = x →
      ∃ ψ : π →* G, ∀ p, ψ (μ p) = x p)
    (φ : π →* Multiplicative (Fin k → ℤ)) {f : Fin (m + 1) → Fin k}
    (hdeg : ∀ p, (φ (μ p)).toAdd = Pi.single (f p) 1) :
    labelThrough w (positionVariable f) = positionVariable f ∧
      (∀ (Q : Type) [AddCommGroup Q] [Module (AddMonoidAlgebra ℤ (Fin k → ℤ)) Q] (F : π → Q),
        (∀ g h, F (g * h) = F g + (AddMonoidAlgebra.single (-(φ g).toAdd) (1 : ℤ) :
          AddMonoidAlgebra ℤ (Fin k → ℤ)) • F h) →
          ∀ r, ∑ j, (burauMatrix w (positionVariable f) - 1).submatrix Fin.castSucc id r j •
            F (μ j) = 0) ∧
      ∀ (Q : Type) [AddCommGroup Q] [Module (AddMonoidAlgebra ℤ (Fin k → ℤ)) Q]
        (X : Fin (m + 1) → Q),
        (∀ r, ∑ j, (burauMatrix w (positionVariable f) - 1).submatrix Fin.castSucc id r j • X j =
            0) →
          ∃ F : π → Q, (∀ g h, F (g * h) = F g + (AddMonoidAlgebra.single (-(φ g).toAdd)
            (1 : ℤ) : AddMonoidAlgebra ℤ (Fin k → ℤ)) • F h) ∧ ∀ j, F (μ j) = X j := by
  classical
  let lab : Fin (m + 1) → Multiplicative (Fin k → ℤ) :=
    fun p => Multiplicative.ofAdd (Pi.single (f p) 1)
  have hT : positionVariable f = inverseMonomialHom ∘ lab := rfl
  have hlab : φ ∘ μ = lab := funext fun p => Multiplicative.toAdd.injective (hdeg p)
  have hfix : labelThrough w lab = lab := by
    rw [← colourThrough_eq_labelThrough, ← hlab, ← map_colourThrough, hμ]
  have hTfix : labelThrough w (positionVariable f) = positionVariable f := by
    rw [hT, ← map_labelThrough, hfix]
  set M := burauMatrix w (positionVariable f) with hM
  have hlast : ∀ {Q : Type} [AddCommGroup Q] [Module (AddMonoidAlgebra ℤ (Fin k → ℤ)) Q]
      (X : Fin (m + 1) → Q), (∀ r : Fin m, ∑ j, (M - 1) r.castSucc j • X j = 0) →
      ∀ r, ∑ j, (M - 1) r j • X j = 0 := by
    intro Q _ _ X h r
    refine Fin.lastCases ?_ h r
    set v : Fin (m + 1) → AddMonoidAlgebra ℤ (Fin k → ℤ) :=
      fun p => (tailProduct (positionVariable f) p : AddMonoidAlgebra ℤ _) with hv
    have hvM : v ᵥ* (M - 1) = 0 := by
      have := tailProduct_vecMul_burauMatrix w (positionVariable f)
      rw [hTfix] at this
      rw [Matrix.vecMul_sub, Matrix.vecMul_one, hM, this, sub_self]
    have h1 : ∑ p, v p • ∑ j, (M - 1) p j • X j = 0 := by
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.sum_smul, show ∑ p, v p * (M - 1) p j = (v ᵥ* (M - 1)) j from rfl, hvM,
        Pi.zero_apply, zero_smul]
    rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero fun p _ => by rw [h p, smul_zero], zero_add] at h1
    have hone : v (Fin.last m) = 1 := by
      simp [hv, tailProduct, Finset.prod_eq_one fun s hs =>
        absurd (Finset.mem_Ioi.1 hs) (not_lt.2 (Fin.le_last s))]
    rwa [hone, one_smul] at h1
  have hsum : ∀ {Q : Type} [AddCommGroup Q]
      [Module (AddMonoidAlgebra ℤ (Fin k → ℤ)) Q] (X : Fin (m + 1) → Q) r,
      ∑ j, (M - 1) r j • X j = (∑ j, M r j • X j) - X r := by
    intro Q _ _ X r
    simp [Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib, Matrix.one_apply]
  have hrel' : ∀ (Q : Type) [AddCommGroup Q]
      [Module (AddMonoidAlgebra ℤ (Fin k → ℤ)) Q]
      (F : π → Q), (∀ g h, F (g * h) = F g +
        (AddMonoidAlgebra.single (-(φ g).toAdd) (1 : ℤ) :
          AddMonoidAlgebra ℤ (Fin k → ℤ)) • F h) →
        ∀ r, ∑ j, (M - 1).submatrix Fin.castSucc id r j • F (μ j) = 0 := by
    intro Q _ _ F hF r
    let ψ : π →*
        Multiplicative Q ⋊[unitAction inverseMonomialHom Q] Multiplicative (Fin k → ℤ) :=
      { toFun := fun g => ⟨Multiplicative.ofAdd (F g), φ g⟩
        map_one' := by
          have h := hF 1 1
          rw [mul_one, map_one, toAdd_one, neg_zero, ← AddMonoidAlgebra.one_def, one_smul,
            left_eq_add] at h
          exact SemidirectProduct.ext (congrArg Multiplicative.ofAdd h) (map_one φ)
        map_mul' := fun g g' => SemidirectProduct.ext (Multiplicative.toAdd.injective (by
          simpa [SemidirectProduct.mul_left] using hF g g')) (map_mul φ g g') }
    have hψ : ψ ∘ μ = moduleColour inverseMonomialHom Q (F ∘ μ) lab :=
      funext fun p => SemidirectProduct.ext rfl (congrFun hlab p)
    have h := map_colourThrough ψ w μ
    rw [hμ, hψ, colourThrough_moduleColour] at h
    have h' := congrArg (fun y => y.left.toAdd) (congrFun h r.castSucc)
    simp only [moduleColour, toAdd_ofAdd, Function.comp_apply, ← hT, ← hM] at h'
    show ∑ j, (M - 1) r.castSucc j • F (μ j) = 0
    rw [hsum, ← h', sub_self]
  have hext' : ∀ (Q : Type) [AddCommGroup Q]
      [Module (AddMonoidAlgebra ℤ (Fin k → ℤ)) Q] (X : Fin (m + 1) → Q),
      (∀ r, ∑ j, (M - 1).submatrix Fin.castSucc id r j • X j = 0) →
        ∃ F : π → Q, (∀ g h, F (g * h) = F g +
          (AddMonoidAlgebra.single (-(φ g).toAdd) (1 : ℤ) :
            AddMonoidAlgebra ℤ (Fin k → ℤ)) • F h) ∧ ∀ j, F (μ j) = X j := by
    intro Q _ _ X hX
    have hall := hlast X hX
    have hcol : colourThrough w (moduleColour inverseMonomialHom Q X lab) =
        moduleColour inverseMonomialHom Q X lab := by
      rw [colourThrough_moduleColour, hfix, ← hT, ← hM]
      congr 1
      funext p
      exact sub_eq_zero.1 ((hsum X p).symm.trans (hall p))
    obtain ⟨ψ, hψ⟩ := hext _ _ hcol
    have hright : ∀ g, (ψ g).right = φ g := by
      refine DFunLike.congr_fun (MonoidHom.eq_of_eqOn_dense (f := SemidirectProduct.rightHom.comp ψ)
        (g := φ) hgen ?_)
      rintro _ ⟨p, rfl⟩
      show (ψ (μ p)).right = φ (μ p)
      rw [hψ]
      exact (congrFun hlab p).symm
    exact ⟨fun g => (ψ g).left.toAdd, left_map_mul_of_right_eq ψ hright,
      fun j => by simp [hψ, moduleColour]⟩
  exact ⟨hTfix, hrel', hext'⟩

/-- With generators to two or more axes the principal minor of the coloured Burau matrix less one
is the difference of the last variable from one times an Alexander polynomial. -/
theorem exists_isMultivariableAlexanderPolynomial_closure (μ : Fin (m + 1) → π)
    (hgen : Subgroup.closure (Set.range μ) = ⊤) (hμ : colourThrough w μ = μ)
    (hext : ∀ (G : Type) [Group G] (x : Fin (m + 1) → G), colourThrough w x = x →
      ∃ ψ : π →* G, ∀ p, ψ (μ p) = x p)
    (φ : π →* Multiplicative (Fin k → ℤ)) {f : Fin (m + 1) → Fin k}
    (hdeg : ∀ p, (φ (μ p)).toAdd = Pi.single (f p) 1) {a b : Fin (m + 1)} (hab : f a ≠ f b) :
    ∃ Δ, IsMultivariableAlexanderPolynomial φ Δ ∧ ∃ s : ℤˣ,
      ((burauMatrix w (positionVariable f) - 1).submatrix Fin.castSucc Fin.castSucc).det =
        (s : ℤ) • ((((positionVariable f (Fin.last m) : (AddMonoidAlgebra ℤ _)ˣ) :
          AddMonoidAlgebra ℤ (Fin k → ℤ)) - 1) * Δ) := by
  obtain ⟨-, hrel', hext'⟩ := closure_relations μ hgen hμ hext φ hdeg
  obtain ⟨Δ, hΔ, hminor⟩ := exists_isMultivariableAlexanderPolynomial_of_relations φ μ hgen
    ((burauMatrix w (positionVariable f) - 1).submatrix Fin.castSucc id) hrel' hext'
    (p := f a) (q := f b) hab 1 1 ((hdeg a).trans (by simp)) ((hdeg b).trans (by simp))
  obtain ⟨s, hs⟩ := hminor (Fin.last m)
  refine ⟨Δ, hΔ, s, ?_⟩
  rw [Fin.succAbove_last] at hs
  have e : ((positionVariable f (Fin.last m) : (AddMonoidAlgebra ℤ _)ˣ) :
      AddMonoidAlgebra ℤ (Fin k → ℤ)) =
      AddMonoidAlgebra.single (-(φ (μ (Fin.last m))).toAdd) 1 :=
    congrArg (fun v => AddMonoidAlgebra.single (-v) (1 : ℤ)) (hdeg (Fin.last m)).symm
  rw [e, ← hs]
  rfl

/-- With one axis the principal minor of the Burau matrix less one is an Alexander polynomial. -/
theorem isMultivariableAlexanderPolynomial_closure_knot (μ : Fin (m + 1) → π)
    (hgen : Subgroup.closure (Set.range μ) = ⊤) (hμ : colourThrough w μ = μ)
    (hext : ∀ (G : Type) [Group G] (x : Fin (m + 1) → G), colourThrough w x = x →
      ∃ ψ : π →* G, ∀ p, ψ (μ p) = x p)
    (φ : π →* Multiplicative (Fin k → ℤ)) {f : Fin (m + 1) → Fin k}
    (hdeg : ∀ p, (φ (μ p)).toAdd = Pi.single (f p) 1) (hk : k = 1) :
    IsMultivariableAlexanderPolynomial φ
      ((burauMatrix w (positionVariable f) - 1).submatrix Fin.castSucc Fin.castSucc).det := by
  obtain ⟨-, hrel', hext'⟩ := closure_relations μ hgen hμ hext φ hdeg
  have : Subsingleton (Fin k) := Fin.subsingleton_iff_le_one.2 hk.le
  have hall : ∀ p, (φ (μ p)).toAdd = Pi.single (f (Fin.last m)) 1 := fun p => (hdeg p).trans (by
    rw [Subsingleton.elim (f p) (f (Fin.last m))])
  have h := isMultivariableAlexanderPolynomial_det_of_relations φ μ hgen
    ((burauMatrix w (positionVariable f) - 1).submatrix Fin.castSucc id) hrel' hext'
    (fun e => by simpa using congrFun e (f (Fin.last m))) hall (Fin.last m)
  rwa [Fin.succAbove_last] at h

open Link in
/-- If an isotopy carries a link that projects to a closed-up word onto another link, the group of
the latter has generators through the positions, linking once the component that the isotopy
gives the position, and cut out by the closing of the word. -/
theorem exists_closure_generators_of_isotopy {L L' : Link} (V : w.closureDiagram.Visits L)
    {f : Fin (m + 1) → Fin L.numComponents} (hf : w.LabelsPositions L V.strand f)
    (e : Fin L.numComponents ≃ Fin L'.numComponents) (ψ : AmbientIsotopy)
    (g : Fin L.numComponents → CircleReparam)
    (H : ∀ i t, ψ.toFun 1 (L.curve i t) = L'.curve (e i) ((g i).toFun t)) :
    ∃ (x : ↥L'.complement) (φ : knotGroup L'.sphereImage (L'.complementMap x) →*
        Multiplicative (Fin L'.numComponents → ℤ)), L'.IsLinkingHom x φ ∧
      ∃ μ : Fin (m + 1) → knotGroup L'.sphereImage (L'.complementMap x),
        Subgroup.closure (Set.range μ) = ⊤ ∧ colourThrough w μ = μ ∧
        (∀ p, (φ (μ p)).toAdd = Pi.single (e (f p)) 1) ∧
        ∀ (G : Type) [Group G] (y : Fin (m + 1) → G), colourThrough w y = y →
          ∃ ψ : knotGroup L'.sphereImage (L'.complementMap x) →* G, ∀ p, ψ (μ p) = y p := by
  obtain ⟨x₀, hx₀⟩ := L.isPathConnected_upperRegion.nonempty
  obtain ⟨φ₀, hφ₀⟩ := L.exists_isLinkingHom x₀
  obtain ⟨μ, hgen, hμ, hdeg, hext⟩ := exists_closure_generators V hf hx₀ hφ₀
  set x := complementHomeomorph e ψ g H x₀
  obtain ⟨φ, hφ⟩ := L'.exists_isLinkingHom x
  let E : FundamentalGroup ↥L.complement x₀ →* knotGroup L'.sphereImage (L'.complementMap x) :=
    (FundamentalGroup.map L'.complementMap x).comp (FundamentalGroup.map
      (complementHomeomorph e ψ g H : C(↥L.complement, ↥L'.complement)) x₀)
  have hE : Function.Bijective E := (L'.bijective_map_complementMap x).comp
    (bijective_fundamentalGroup_map_homeomorph (complementHomeomorph e ψ g H) x₀)
  let E' := MulEquiv.ofBijective E hE
  refine ⟨x, φ, hφ, E' ∘ μ, ?_, ?_, fun p => funext fun i => ?_, fun G _ y hy => ?_⟩
  · rw [Set.range_comp, show (E' : FundamentalGroup ↥L.complement x₀ → _) = E'.toMonoidHom from rfl,
      ← MonoidHom.map_closure, hgen, Subgroup.map_top_of_surjective _ E'.surjective]
  · have h := map_colourThrough E'.toMonoidHom w μ
    rw [hμ] at h
    exact h.symm
  · obtain ⟨i, rfl⟩ := e.surjective i
    rw [show φ ((E' ∘ μ) p) = φ (FundamentalGroup.map L'.complementMap x (FundamentalGroup.map
      (complementHomeomorph e ψ g H : C(↥L.complement, ↥L'.complement)) x₀ (μ p))) from rfl,
      IsLinkingHom.apply_isotopy e ψ g H hφ₀ hφ (μ p) i, hdeg, Pi.single_apply, Pi.single_apply]
    simp only [e.apply_eq_iff_eq]
  · obtain ⟨χ, hχ⟩ := hext G y hy
    exact ⟨χ.comp E'.symm.toMonoidHom, fun p => by simpa using hχ p⟩

end Canon.BraidWord
