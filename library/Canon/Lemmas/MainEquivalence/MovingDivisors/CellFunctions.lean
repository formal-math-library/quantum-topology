import Canon.Lemmas.MainEquivalence.DeepBundles.UniversalBundle
import Canon.Lemmas.MainEquivalence.MovingDivisors.CellSystems
import Canon.Lemmas.MainEquivalence.MovingDivisors.FunctionValues
import Canon.Lemmas.MainEquivalence.ParabolicComodules.CellMatrices
import Canon.Lemmas.MainEquivalence.ParabolicComodules.LocalSections

/-!
# The universal point of a double coset of a Borel subgroup

Let `λ` be a cocharacter of a Borel subgroup of `G`.  The universal point `b λ (s) h` of `G` lives
over the functions on the product of the Borel subgroup, the affine line and `G`.  Its coefficients
at a representation, times a power of `s`, are such functions if they have no denominators.

## Main definitions and results

* `MainEquivalence.cellPoint`: the points `b λ (t) h`.
* `MainEquivalence.exists_universalCell`
* `MainEquivalence.exists_isCellSystem`: for a reductive group these points are described by
  matrices.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite WithConv
open ClassicalLanglands HopfAlgebra LanglandsStatement SatakeTheory.MainEquivalence
open Algebra.TensorProduct (includeLeft includeRight)
open scoped MonObj TensorProduct

namespace MainEquivalence

section Products

variable {k : Type u} [CommRing k] (A B C : Type u) [CommRing A] [Algebra k A] [CommRing B]
  [Algebra k B] [CommRing C] [Algebra k C]

/-- The product of three affine schemes. -/
def specTripleIso : (Spec (.of ((A ⊗[k] B) ⊗[k] C))).asOver (Spec (.of k)) ≅
    ((Spec (.of A)).asOver (Spec (.of k)) ⊗ (Spec (.of B)).asOver (Spec (.of k))) ⊗
      (Spec (.of C)).asOver (Spec (.of k)) :=
  specTensorIso _ _ ≪≫ whiskerRightIso (specTensorIso A B) _

/-- The first projection. -/
theorem specTripleIso_hom_fst_fst : (specTripleIso (k := k) A B C).hom ≫ fst _ _ ≫ fst _ _ =
    algHomEquivSpec (includeLeft.comp includeLeft) := by
  simp [specTripleIso, algHomEquivSpec_comp]

/-- The second projection. -/
theorem specTripleIso_hom_fst_snd : (specTripleIso (k := k) A B C).hom ≫ fst _ _ ≫ snd _ _ =
    algHomEquivSpec (includeLeft.comp includeRight) := by
  simp [specTripleIso, algHomEquivSpec_comp]

/-- The third projection. -/
theorem specTripleIso_hom_snd :
    (specTripleIso (k := k) A B C).hom ≫ snd _ _ = algHomEquivSpec includeRight := by
  simp [specTripleIso]

end Products

/-- The coordinate of the line on its product with two affine schemes is no zero divisor. -/
theorem coordinate_mem_nonZeroDivisors {k A B : Type u} [Field k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra k B] :
    ((1 : A) ⊗ₜ[k] AddMonoidAlgebra.single (1 : ℕ) (1 : k)) ⊗ₜ[k] (1 : B) ∈
      nonZeroDivisors ((A ⊗[k] AddMonoidAlgebra k ℕ) ⊗[k] B) := by
  have h := tmul_one_mem_nonZeroDivisors (k := k) (B := A)
    (mem_nonZeroDivisors_of_ne_zero (x := AddMonoidAlgebra.single (1 : ℕ) (1 : k)) (by simp))
  exact tmul_one_mem_nonZeroDivisors ((MulEquivClass.map_nonZeroDivisors
    (Algebra.TensorProduct.comm k (AddMonoidAlgebra k ℕ) A)).le ⟨_, h, rfl⟩)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ)
  (ν : Λ →+ ℤ)

/-- The product of a point of the Borel subgroup, a value of a cocharacter and a point of the
group. -/
def cellPoint {T : Type u} [CommRing T] [Algebra k T] (b : H ⧸ P.borel →ₐ[k] T)
    (t : AddMonoidAlgebra k ℤ →ₐ[k] T) (h : H →ₐ[k] T) : H →ₐ[k] T :=
  (toConv (b.comp (Bialgebra.Quotient.mkBialgHom (R := k) P.borel : H →ₐ[k] _)) *
    toConv (t.comp ((AddMonoidAlgebra.mapDomainBialgHom k ν).comp P.torus : H →ₐ[k] _)) *
      toConv h).ofConv

/-- These products are natural. -/
theorem comp_cellPoint {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
    (u : T →ₐ[k] T') (b : H ⧸ P.borel →ₐ[k] T) (t : AddMonoidAlgebra k ℤ →ₐ[k] T) (h : H →ₐ[k] T) :
    u.comp (cellPoint P ν b t h) = cellPoint P ν (u.comp b) (u.comp t) (u.comp h) := by
  rw [cellPoint, AlgHom.comp_convMul_distrib, AlgHom.comp_convMul_distrib]
  rfl

variable {P ν}

/-- These products on schemes. -/
theorem toSpecFunctions_comp_cellPoint {c : Contraction P.borelGroup}
    (hcν : c.cocharacter = groupMap ((AddMonoidAlgebra.mapDomainBialgHom k ν).comp
      P.torusRestriction)) {W : Over (Spec (CommRingCat.of k))}
    (b : H ⧸ P.borel →ₐ[k] globalFunctions W) (t : AddMonoidAlgebra k ℤ →ₐ[k] globalFunctions W)
    (h : H →ₐ[k] globalFunctions W) : toSpecFunctions W ≫ algHomEquivSpec (cellPoint P ν b t h) =
      ((toSpecFunctions W ≫ algHomEquivSpec b) ≫ P.borelInclusion) *
        ((toSpecFunctions W ≫ algHomEquivSpec t) ≫ c.cocharacter ≫ P.borelInclusion) *
          (toSpecFunctions W ≫ algHomEquivSpec h) := by
  have key {A : Type u} [CommRing A] [Algebra k A] (ψ : A →ₐ[k] globalFunctions W)
      (r : H →ₐ[k] A) : globalPointsEquiv W (toConv (ψ.comp r)) =
        (toSpecFunctions W ≫ algHomEquivSpec ψ) ≫ algHomEquivSpec r :=
    (congrArg (toSpecFunctions W ≫ ·) (algHomEquivSpec_comp ψ r)).trans
      (Category.assoc _ _ _).symm
  refine (map_mul (globalPointsEquiv W) _ _).trans (congrArg₂ (· * ·)
    ((map_mul (globalPointsEquiv W) _ _).trans (congrArg₂ (· * ·) (key b _) ?_)) rfl)
  refine (key t _).trans (congrArg (_ ≫ ·) ?_)
  rw [hcν]
  have h : ((AddMonoidAlgebra.mapDomainBialgHom k ν).comp P.torus :
        H →ₐ[k] AddMonoidAlgebra k ℤ) =
      ((AddMonoidAlgebra.mapDomainBialgHom k ν).comp P.torusRestriction :
        H ⧸ P.borel →ₐ[k] AddMonoidAlgebra k ℤ).comp (Ideal.Quotient.mkₐ k P.borel) :=
    AlgHom.ext fun _ => rfl
  exact (congrArg algHomEquivSpec h).trans (algHomEquivSpec_comp _ _)

section Coefficients

variable {R : Type u} [CommRing R] [Algebra k R] {s : R} {b : H ⧸ P.borel →ₐ[k] R} {h : H →ₐ[k] R}

variable (P ν s b h) in
/-- The product `b λ (s) h` over the fractions where `s` is invertible. -/
theorem exists_cellPoint : ∃ δ : H →ₐ[k] Localization.Away s,
    ∀ {T : Type u} [CommRing T] [Algebra k T] (u : Localization.Away s →ₐ[k] T)
      (t : AddMonoidAlgebra k ℤ →ₐ[k] T), t (.single 1 1) = u (algebraMap R _ s) →
        u.comp δ = cellPoint P ν ((u.comp (Algebra.algHom k R _)).comp b) t
          ((u.comp (Algebra.algHom k R _)).comp h) := by
  let j : R →ₐ[k] Localization.Away s := Algebra.algHom k R _
  let a : (Localization.Away s)ˣ := (IsLocalization.Away.algebraMap_isUnit s).unit
  let t₀ : AddMonoidAlgebra k ℤ →ₐ[k] Localization.Away s :=
    AddMonoidAlgebra.lift k _ ℤ ((Units.coeHom _).comp (zpowersHom _ a))
  refine ⟨cellPoint P ν (j.comp b) t₀ (j.comp h), fun {T} _ _ u t ht => ?_⟩
  have h₀ : t₀ (.single 1 1) = algebraMap R _ s :=
    (AddMonoidAlgebra.lift_single _ _ _).trans (by simp [a])
  have h₁ : u.comp t₀ = t :=
    AddMonoidAlgebra.algHom_ext' (MonoidHom.ext_mint ((congrArg u h₀).trans ht.symm)) (by ext)
  rw [comp_cellPoint, h₁]
  rfl

/-- Functions on the ring whose values are the coefficients of `b λ (s) h`, times a power of
`s`. -/
theorem exists_coefficients (hs : s ∈ nonZeroDivisors R) {δ : H →ₐ[k] Localization.Away s}
    (hδ : ∀ {T : Type u} [CommRing T] [Algebra k T] (u : Localization.Away s →ₐ[k] T)
      (t : AddMonoidAlgebra k ℤ →ₐ[k] T), t (.single 1 1) = u (algebraMap R _ s) →
        u.comp δ = cellPoint P ν ((u.comp (Algebra.algHom k R _)).comp b) t
          ((u.comp (Algebra.algHom k R _)).comp h))
    {D n : ℕ} {C : Fin (D + 1) → Fin (D + 1) → H}
    (h₁ : ∀ p q, algebraMap R _ s ^ n * δ (C p q) ∈ (algebraMap R (Localization.Away s)).range)
    (h₂ : Ideal.span {r | ∃ q, algebraMap R _ r = algebraMap R _ s ^ n * δ (C 0 q)} = ⊤) :
    ∃ r : Fin (D + 1) → Fin (D + 1) → R, Ideal.span (Set.range (r 0)) = ⊤ ∧
      ∀ {T : Type u} [CommRing T] [Algebra k T] (u : R →ₐ[k] T)
        (t : AddMonoidAlgebra k ℤ →ₐ[k] T), t (.single 1 1) = u s → ∀ p q,
          u (r p q) = u s ^ n * cellPoint P ν (u.comp b) t (u.comp h) (C p q) := by
  have hj := IsLocalization.injective (Localization.Away s) (Submonoid.powers_le.2 hs)
  choose r hr using h₁
  refine ⟨r, top_unique (h₂.ge.trans (Ideal.span_mono fun x ⟨q, hq⟩ =>
    ⟨q, hj ((hr 0 q).trans hq.symm)⟩)), fun {T} _ _ u t ht p q => ?_⟩
  have h₀ : IsUnit (AddMonoidAlgebra.single (1 : ℤ) (1 : k)) :=
    .of_mul_eq_one (.single (-1) 1) (by
      rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul]
      rfl)
  obtain ⟨v, hv⟩ := exists_liftAway u (ht ▸ h₀.map t)
  have h := hδ v t (ht.trans (hv _).symm)
  rw [show v.comp (Algebra.algHom k _ _) = u from AlgHom.ext hv] at h
  rw [← h, ← hv, ← hv, ← map_pow]
  exact (congrArg v (hr p q)).trans (map_mul _ _ _)

end Coefficients

section Functions

variable {c : Contraction P.borelGroup}
  (hcν : c.cocharacter = groupMap ((AddMonoidAlgebra.mapDomainBialgHom k ν).comp
    P.torusRestriction))

include hcν

/-- **The universal point** `b λ (s) h`: its coefficients are functions on the product of the Borel
subgroup, the line and the group. -/
theorem exists_universalCell : ∃ (R : CommAlgCat.{u} k) (s : R) (b : H ⧸ P.borel →ₐ[k] R)
    (h : H →ₐ[k] R), s ∈ nonZeroDivisors R ∧ ∀ {D n : ℕ} {C r : Fin (D + 1) → Fin (D + 1) → _},
      Ideal.span (Set.range (r 0)) = ⊤ → (∀ {T : Type u} [CommRing T] [Algebra k T] (u : R →ₐ[k] T)
        (t : AddMonoidAlgebra k ℤ →ₐ[k] T), t (.single 1 1) = u s → ∀ p q,
          u (r p q) = u s ^ n * cellPoint P ν (u.comp b) t (u.comp h) (C p q)) →
      ∃ Φ : Fin (D + 1) → Fin (D + 1) →
          ((P.borelGroup ⊗ lineMonoid k) ⊗ hopfGroup k H ⟶ lineMonoid k),
        (∀ p q {W : Over (Spec (CommRingCat.of k))} (b : W ⟶ P.borelGroup) (u : W ⟶ lineUnits k)
          (h : W ⟶ hopfGroup k H), lift (lift b (u ≫ lineUnitsInclusion k)) h ≫ Φ p q =
            (u ≫ lineUnitsInclusion k) ^ n * (((b ≫ P.borelInclusion) *
              (u ≫ c.cocharacter ≫ P.borelInclusion) * h) ≫ lineMonoidEquiv.symm (C p q))) ∧
        Ideal.span (Set.range fun q => coordinateOfMap (Φ 0 q)) = ⊤ := by
  let e := specTripleIso (k := k) (H ⧸ P.borel) (AddMonoidAlgebra k ℕ) H
  refine ⟨.of k (((H ⧸ P.borel) ⊗[k] AddMonoidAlgebra k ℕ) ⊗[k] H), (1 ⊗ₜ .single 1 1) ⊗ₜ 1,
    includeLeft.comp includeLeft, includeRight, coordinate_mem_nonZeroDivisors,
    fun {D n C r} hr hC => ⟨fun p q => e.inv ≫ (lineMonoidEquiv (k := k)).symm (r p q),
      fun p q {W} b t h => ?_, span_coordinateOfMap hr e.inv⟩⟩
  obtain ⟨u, hu⟩ := exists_toSpecFunctions_comp
    (A := ((H ⧸ P.borel) ⊗[k] AddMonoidAlgebra k ℕ) ⊗[k] H)
      (lift (lift b (t ≫ lineUnitsInclusion k)) h ≫ e.inv)
  obtain ⟨t, rfl⟩ := exists_toSpecFunctions_comp (A := AddMonoidAlgebra k ℤ) t
  have hg {Z : Over (Spec (CommRingCat.of k))}
      (g : (P.borelGroup ⊗ lineMonoid k) ⊗ hopfGroup k H ⟶ Z) :
      lift (lift b ((toSpecFunctions W ≫ algHomEquivSpec t) ≫ lineUnitsInclusion k)) h ≫ g =
        (toSpecFunctions W ≫ algHomEquivSpec u) ≫ e.hom ≫ g := by
    rw [hu]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hb := hg (fst _ _ ≫ fst _ _)
  have ht := hg (fst _ _ ≫ snd _ _)
  have hh := hg (snd _ _)
  rw [lift_fst_assoc, lift_fst, specTripleIso_hom_fst_fst, Category.assoc,
    ← algHomEquivSpec_comp] at hb
  rw [lift_fst_assoc, lift_snd, specTripleIso_hom_fst_snd] at ht
  rw [lift_snd, specTripleIso_hom_snd, Category.assoc, ← algHomEquivSpec_comp] at hh
  have hs : coordinateOfMap ((toSpecFunctions W ≫ algHomEquivSpec t) ≫ lineUnitsInclusion k) =
      u ((1 ⊗ₜ .single 1 1) ⊗ₜ 1) := by
    rw [ht, Category.assoc, ← algHomEquivSpec_comp, coordinateOfMap_toSpecFunctions_comp]
    rfl
  have hs' : t (.single 1 1) = u ((1 ⊗ₜ .single 1 1) ⊗ₜ 1) := by
    rw [← hs, lineUnitsInclusion, Category.assoc, ← algHomEquivSpec_comp,
      coordinateOfMap_toSpecFunctions_comp]
    exact congrArg t (by simp)
  refine coordinateOfMap_injective ?_
  rw [coordinateOfMap_mul, coordinateOfMap_pow, hs, ← Category.assoc, ← hu,
    coordinateOfMap_comp_symm, hC u t hs', hb, hh, ← toSpecFunctions_comp_cellPoint hcν]
  exact congrArg (_ * ·) (coordinateOfMap_comp_symm _ _).symm

end Functions

section

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ)
  {c : Contraction P.borelGroup} {ν : Λ →+ ℤ}
  (hcν : c.cocharacter = groupMap ((AddMonoidAlgebra.mapDomainBialgHom k ν).comp
    P.torusRestriction))

include hH hcν

/-- **Matrices that describe the points `b λ (s) h`** of a reductive group exist. -/
theorem exists_isCellSystem : ∃ (r : ℕ) (d : Fin r → ℕ)
    (C : ∀ i, Fin (d i + 1) → Fin (d i + 1) → H) (n : Fin r → ℕ), IsCellSystem P C n c := by
  obtain ⟨m, d, C, n, hC, hB, key⟩ := exists_cellMatrices hH P hcν
  refine ⟨m, d, C, n, hC, hB, fun i => ?_, fun {R s} hs δ f hf hf' p => ?_⟩
  · obtain ⟨R, s, b, h, hs, hR⟩ := exists_universalCell hcν
    obtain ⟨δ, hδ⟩ := exists_cellPoint P ν s b h
    have h₁ := (key s δ hs).2 fun p => ⟨1, p.isPrime.one_notMem, (Algebra.algHom k _ _).comp b,
      (Algebra.algHom k _ _).comp h, fun {T} _ _ u v t h₁ h₂ => congrArg toConv (by
        rw [hδ u t h₂, show u.comp (Algebra.algHom k _ _) = v.comp (Algebra.algHom k _ _) from
          AlgHom.ext h₁]
        rfl)⟩
    obtain ⟨r, hr, hr'⟩ := exists_coefficients hs hδ (h₁.1 i) (h₁.2 i)
    exact hR hr hr'
  · obtain ⟨δ, rfl⟩ := algHomEquivSpec.surjective δ
    have hδ (i p q) : algebraMap R (Localization.Away s) (f i p q) =
        algebraMap R _ s ^ n i * δ (C i p q) := by
      rw [hf, lineMonoidEquiv_comp, MulEquiv.apply_symm_apply]
    obtain ⟨a, ha, b, h, hbh⟩ := (key s δ hs).1 ⟨fun i p q => ⟨f i p q, hδ i p q⟩, fun i =>
      top_unique ((hf' i).ge.trans (Ideal.span_mono (Set.range_subset_iff.2 fun q =>
        ⟨q, hδ i 0 q⟩)))⟩ p
    refine ⟨a, ha, algHomEquivSpec b, algHomEquivSpec h, fun {W} x y u hxy hu => ?_⟩
    obtain ⟨x, rfl⟩ := exists_toSpecFunctions_comp (A := Localization.Away a) x
    obtain ⟨y, rfl⟩ := exists_toSpecFunctions_comp (A := Localization.Away s) y
    obtain ⟨u, rfl⟩ := exists_toSpecFunctions_comp (A := AddMonoidAlgebra k ℤ) u
    have hxy' : x.comp (Algebra.algHom k R _) = y.comp (Algebra.algHom k R _) :=
      eq_of_toSpecFunctions_comp ((congrArg (_ ≫ ·) (algHomEquivSpec_comp x _)).trans
        ((Category.assoc _ _ _).symm.trans (hxy.trans ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (algHomEquivSpec_comp y _).symm)))))
    have hu' : u.comp (AddMonoidAlgebra.mapDomainAlgHom k k (Nat.castAddMonoidHom ℤ)) =
        (y.comp (Algebra.algHom k R _)).comp (AddMonoidAlgebra.lift k R ℕ (powersHom R s)) := by
      refine eq_of_toSpecFunctions_comp ?_
      rw [algHomEquivSpec_comp, algHomEquivSpec_comp, algHomEquivSpec_comp]
      exact (Category.assoc _ _ _).symm.trans (hu.trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)))
    have hs' : u (.single 1 1) = y (Algebra.algHom k R _ s) := by
      have h := congrArg (fun f => f (AddMonoidAlgebra.single (1 : ℕ) (1 : k))) hu'
      simpa using h
    have h₁ : y.comp δ = cellPoint P ν (x.comp b) u (x.comp h) :=
      congrArg ofConv (hbh y x u (fun r => (congrArg (fun f => f r) hxy').symm) hs')
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((algHomEquivSpec_comp y δ).symm.trans
      (congrArg algHomEquivSpec h₁))).trans ((toSpecFunctions_comp_cellPoint hcν _ u _).trans ?_))
    rw [algHomEquivSpec_comp, algHomEquivSpec_comp]
    simp only [Category.assoc]
    rfl

end

end MainEquivalence
