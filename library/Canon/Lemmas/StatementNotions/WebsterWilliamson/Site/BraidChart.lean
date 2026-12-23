import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.BraidCoordinates
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.UnitCoordinates

/-!
# Charts of the quotient stack of a closed braid

For every set of letters of a braid word there is a chart of the quotient stack of the closed braid
on which the entries of the other letters are invertible, and on which the zeros of the entries of
any letters of the set are irreducible. The Frobenius automorphism acts on it.

## Main results

* `WebsterWilliamson.linearStack.isSmooth_coordinates`: the open part of an affine space where some
  coordinates are invertible is smooth over its quotient by a torus.
* `WebsterWilliamson.braidStack.exists_chart`: the charts.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson

open QuotientStack StatementNotions.WebsterWilliamson.Edge StatementNotions.WebsterWilliamson.Reduction

/-- A prime ideal generates a prime ideal in a polynomial ring. -/
theorem isPrime_map_C {A ι : Type} [CommRing A] (I : Ideal A) [I.IsPrime] :
    (I.map (MvPolynomial.C (σ := ι))).IsPrime := by
  conv => arg 1; rw [← Ideal.mk_ker (I := I), ← MvPolynomial.ker_map]
  exact RingHom.ker_isPrime _

namespace linearStack

variable {ι κ : Type} [Fintype κ] (χ : ι → κ → ℤ) {C : Set (Finset ι)} {U : Finset ι}
  (hU : ∀ J ∈ C, ∃ i ∈ J, i ∈ U) (k : Type) [Field k] (F : Type) [Field F] [Algebra k F]

/-- The coordinates as a point. -/
def coordinates : (linearStack χ C k).Points (UnitCoordinates F U) :=
  (⟨UnitCoordinates.coordinate F U, fun J hJ ↦ by
    obtain ⟨i, hi, hi'⟩ := hU J hJ
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, hi, rfl⟩)
      (UnitCoordinates.isUnit_coordinate F U hi')⟩ : openPoints C (UnitCoordinates F U))

/-- The open part of an affine space where some coordinates are invertible is smooth over the
quotient by a torus. -/
theorem isSmooth_coordinates [Algebra.FormallySmooth k F] :
    IsSmooth (coordinates χ hU k F) := by
  intro B _ _ I hI y f g h
  let y' : openPoints C B := y
  let g₀ : κ → (B ⧸ I)ˣ := g
  have h₀ (i : ι) : torusCharacter χ (B ⧸ I) i g₀ * f (UnitCoordinates.coordinate F U i) =
      Ideal.Quotient.mk I (y'.1 i) :=
    congrFun (congrArg (fun x : openPoints C (B ⧸ I) ↦ x.1) h) i
  have hu (b : B) : IsUnit (Ideal.Quotient.mk I b) ↔ IsUnit b :=
    IsNilpotent.isUnit_quotient_mk_iff ⟨2, hI⟩
  choose b hb using fun j ↦ Ideal.Quotient.mk_surjective (g₀ j : B ⧸ I)
  let g' (j : κ) : Bˣ := ((hu _).1 (hb j ▸ (g₀ j).isUnit) : IsUnit (b j)).unit
  have hg : (fun j ↦ Units.map (Ideal.Quotient.mk I).toMonoidHom (g' j)) = g₀ :=
    funext fun j ↦ Units.ext (hb j)
  have hχ (i : ι) : Ideal.Quotient.mk I (torusCharacter χ B i g') =
      torusCharacter χ (B ⧸ I) i g₀ := by
    rw [← hg, ← map_torusCharacter]
    rfl
  obtain ⟨e, he⟩ := Algebra.FormallySmooth.comp_surjective k F I hI
    (f.comp (IsScalarTower.toAlgHom k F _))
  obtain ⟨f', h₁, h₂⟩ := UnitCoordinates.exists_ringHom (U := U) e.toRingHom
    (v := fun i ↦ ((torusCharacter χ B i g')⁻¹ : Bˣ) * y'.1 i) fun i hi ↦
      (Units.isUnit _).mul ((hu _).1 (h₀ i ▸ (Units.isUnit _).mul
        ((UnitCoordinates.isUnit_coordinate F U hi).map f)))
  refine ⟨⟨f', fun c ↦ ?_⟩, g', AlgHom.coe_ringHom_injective
    (UnitCoordinates.ringHom_ext (fun c ↦ ?_) fun i ↦ ?_), hg, Subtype.ext (funext fun i ↦ ?_)⟩
  · exact (congrArg f' (IsScalarTower.algebraMap_apply k F _ c)).trans
      ((h₁ _).trans (e.commutes c))
  · exact (congrArg (Ideal.Quotient.mk I) (h₁ c)).trans congr($he c)
  · refine (congrArg (Ideal.Quotient.mk I) (h₂ i)).trans ?_
    rw [map_mul, ← h₀, ← hχ, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
    rfl
  · exact (congrArg ((torusCharacter χ B i g' : B) * ·) (h₂ i)).trans
      (Units.mul_inv_cancel_left (torusCharacter χ B i g') _)

end linearStack

namespace braidStack

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] (S : Finset (Fin w.length))

/-- The coordinates other than the entries of the letters in `S`. -/
def otherCoordinates : Finset (Coordinate w) :=
  Finset.univ.disjSum (Finset.univ \ S)

variable (k F) in
/-- The chart of the linear stack where the coordinates other than the entries of the letters in `S`
are invertible. -/
def linearChart (m : ℕ) : Chart (braidLinearStack w k) F :=
  have : Algebra.FormallyEtale k F := .of_isSeparable k F
  .mk (UnitCoordinates F (otherCoordinates S))
    (linearStack.coordinates coordinateExponent (by
      rintro _ ⟨b, rfl⟩
      exact ⟨.inl b, by simp, by simp [otherCoordinates]⟩) k F)
    (linearStack.isSmooth_coordinates _ _ k F) m

/-- The Frobenius automorphism of the chart of the linear stack. -/
theorem exists_end_linearChart (m : ℕ) : ∃ f : linearChart k F S m ⟶ linearChart k F S m,
    f.power = 1 := by
  let e := (algebraMap F (UnitCoordinates F (otherCoordinates S))).comp
    (Chart.frobenius k F).symm.toAlgHom.toRingHom
  obtain ⟨f, h₁, h₂⟩ := UnitCoordinates.exists_ringHom (U := otherCoordinates S) e
    fun i hi ↦ UnitCoordinates.isUnit_coordinate F _ hi
  have h₃ (c : k) : f (algebraMap k _ c) = algebraMap k _ c :=
    (congrArg f (IsScalarTower.algebraMap_apply k F _ c)).trans ((h₁ _).trans
      ((congrArg (algebraMap F _) ((Chart.frobenius k F).symm.commutes c)).trans
        (IsScalarTower.algebraMap_apply k F _ c).symm))
  exact ⟨.mk ⟨f, h₃⟩ 1
    (fun c ↦ (h₁ _).trans (congrArg (algebraMap F _) ((Chart.frobenius k F).symm_apply_apply c))) 1
    ((one_smul _ _).trans (Subtype.ext (funext fun i ↦ (h₂ i).symm))) le_rfl, rfl⟩

instance (q : Chart (braidLinearStack w k) F) {ι : Type} [Finite ι] :
    Algebra.FiniteType F (MvPolynomial ι q.ring) :=
  .trans (S := q.ring) inferInstance inferInstance

omit [Fintype k] in
/-- The entry of a letter is a coordinate of the linear stack. -/
theorem associated_value_letter {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    [Algebra A B] [IsScalarTower k A B] {y : (braidLinearStack w k).Points A}
    {x : (braidStack w k).Points B} {h : (braidLinearStack w k).Group B}
    (hx : (braidStackToLinearStack w k).IsUniversal y x h) (a : Fin w.length) :
    Associated ((letter w k a).value x)
      (algebraMap A B (SemiInvariant.value (linearStack.coordinate _ _ k (.inr a)) y)) := by
  let c : SemiInvariant (braidLinearStack w k) := linearStack.coordinate _ _ k (.inr a)
  have h₁ := c.associated_value_smul h ((braidStackToLinearStack w k).onPoints x)
  rw [hx.smul_onPoints, ← c.map_value] at h₁
  exact h₁.symm

/-- For every set of letters there is a chart of the quotient stack of a closed braid, with an
action of the Frobenius automorphism, on which the entries of the other letters are invertible and
the zeros of the entries of any letters of the set are connected. -/
theorem exists_chart (m : ℕ) : ∃ (p : Chart (braidStack w k) F) (f : p ⟶ p), p.level = m ∧
    f.power = 1 ∧ (∀ a ∉ S, IsUnit ((letter w k a).value p.point)) ∧
      ∀ S' ⊆ S, _root_.IsConnected (p.locus (letter w k '' S')) := by
  let q := linearChart k F S m
  have hφ : (braidStackToLinearStack w k).IsSmooth :=
    (isAffineBundle_braidStackToLinearStack w k).isSmooth
  obtain ⟨x, h, hx⟩ := isAffineBundle_braidStackToLinearStack w k q.ring q.point
  obtain ⟨f, hf⟩ := exists_end_linearChart (k := k) (F := F) S m
  obtain ⟨g, hg⟩ := (hx.bijective_projection hφ _).2 (hx.projection hφ ≫ f)
  let X (a : Fin w.length) : q.ring := UnitCoordinates.coordinate F (otherCoordinates S) (.inr a)
  have hx' (a : Fin w.length) : Associated ((letter w k a).value hx.chart.point)
      (MvPolynomial.C (X a)) := associated_value_letter hx a
  refine ⟨hx.chart, g, rfl, ?_, fun a ha ↦ ?_, fun S' hS' ↦ ?_⟩
  · have h₁ : g.power + 0 = 0 + f.power := congrArg Chart.Hom.power hg
    rwa [add_zero, zero_add, hf] at h₁
  · refine (hx' a).isUnit_iff.2 ((UnitCoordinates.isUnit_coordinate F _ ?_).map MvPolynomial.C)
    simpa [otherCoordinates] using ha
  · have h₁ : (Ideal.span (X '' S')).IsPrime :=
      UnitCoordinates.isPrime_span_coordinate Sum.inr fun a ha ↦ by
        simpa [otherCoordinates] using hS' ha
    let J : Ideal hx.chart.ring := (Ideal.span (X '' S')).map
      (MvPolynomial.C (σ := Fin w.length))
    have hJ : J.IsPrime := isPrime_map_C _
    have h₂ : hx.chart.locus (letter w k '' S') = PrimeSpectrum.zeroLocus J := by
      ext P
      refine Set.forall_mem_image.trans (.trans ?_ (Ideal.map_le_iff_le_comap.trans
        (Ideal.span_le.trans Set.image_subset_iff)).symm)
      exact forall₂_congr fun a _ ↦ P.asIdeal.mem_iff_of_associated (hx' a)
    rw [h₂]
    exact ((PrimeSpectrum.isIrreducible_zeroLocus_iff J).2 (hJ.radical.symm ▸ hJ)).isConnected

end braidStack

end WebsterWilliamson
