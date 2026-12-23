/-
Projective varieties as closed subvarieties of a projective space.
-/
import Canon.Lemmas.Supplements.ComplexVariety.HomogeneousCoord
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.RegularMap
import Canon.Lemmas.FurtherNotions.WeightFiltration.Cover.PairCone
import Canon.Lemmas.FurtherNotions.WeightFiltration.TorusQuotient.Quotient

/-!
# The Plücker and Segre embeddings

The products of the Plücker coordinates of two subspaces are homogeneous coordinates of a point of a
projective space.  They identify each closed set of pairs of subspaces with a closed subvariety of
this projective space.

## Main definitions

* `Supplements.productPoly e v w`: a product of Plücker coordinates, in terms of those at the
  members of a basis.

## Main results

* `Supplements.exists_equiv_segreCone`: the embedding in homogeneous coordinates.
* `Supplements.exists_isRegularMap_projectiveSpace`: a projective variety is isomorphic to a
  closed subvariety of a projective space.
-/

open FurtherTheory Module Module.Grassmannian MvPolynomial FurtherNotions FurtherNotions.WeightFiltration

namespace Supplements

attribute [local instance] Grassmannian.classicalTopology

variable {V ι : Type} [AddCommGroup V] [Module ℂ V] {a b n : ℕ}

/-- The product of a Plücker coordinate at `v` and one at `w`, as a polynomial in the products at
the members of a basis. -/
noncomputable def productPoly [Fintype ι] (e : Basis ι ℂ V) (v : Fin a → V) (w : Fin b → V) :
    MvPolynomial ((Fin a → ι) × (Fin b → ι)) ℂ :=
  ∑ K, C ((∏ j, e.repr (v j) (K.1 j)) * ∏ j, e.repr (w j) (K.2 j)) * X K

theorem eval_productPoly [Fintype ι] {e : Basis ι ℂ V} {x : (Fin a → ι) × (Fin b → ι) → ℂ}
    {φ : Fin a → Dual ℂ V} {ψ : Fin b → Dual ℂ V} {c : ℂ}
    (h : ∀ K, x K = c * (pluckerCoord φ (e ∘ K.1) * pluckerCoord ψ (e ∘ K.2))) (v w) :
    eval x (productPoly e v w) = c * (pluckerCoord φ v * pluckerCoord ψ w) := by
  rw [pluckerCoord_eq_sum e φ v, pluckerCoord_eq_sum e ψ w, Fintype.sum_mul_sum,
    ← Fintype.sum_prod_type', Finset.mul_sum, productPoly, map_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [map_mul, eval_C, eval_X, h]
  ring

variable (e : Basis ι ℂ V) (E : (Fin a → ι) × (Fin b → ι) ≃ Fin n)
  (Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b))

/-- The products of the coordinates of the members of `Z` form a cone. -/
theorem isPuncturedCone_segreCone [Finite ι] : IsPuncturedCone {x | x ∘ E ∈ segreCone e Z} where
  zero_notMem := by
    rintro ⟨W, -, φ, ψ, hφ, hψ, c, hc⟩
    obtain ⟨I, hI⟩ := exists_pluckerCoord_basis_ne_zero e hφ
    obtain ⟨J, hJ⟩ := exists_pluckerCoord_basis_ne_zero e hψ
    exact mul_ne_zero c.ne_zero (mul_ne_zero hI hJ) (hc (I, J)).symm
  smul_mem := by
    rintro c hc x ⟨W, hW, φ, ψ, hφ, hψ, u, hu⟩
    refine ⟨W, hW, φ, ψ, hφ, hψ, Units.mk0 c hc * u, fun K => ?_⟩
    rw [Units.val_mul, Units.val_mk0, mul_assoc, ← hu]
    rfl

variable {Z}

/-- The points with these coordinates form a closed set if `Z` is closed. -/
theorem isZariskiClosedPair_segreCone [Finite ι] (hZ : IsZariskiClosedPair Z) :
    IsZariskiClosedPair (conePoints {x | x ∘ E ∈ segreCone e Z}) := by
  refine isZariskiClosedPair_conePoints (isPuncturedCone_segreCone e E Z) ?_
  convert (isZariskiClosed_insert_segreCone e hZ).preimage_comp E using 1
  ext x
  exact or_congr_left (E.surjective.injective_comp_right.eq_iff' rfl).symm

/-- **The Plücker and Segre embeddings**: the products of the Plücker coordinates of two subspaces
are homogeneous coordinates, and the map that they define from `Z` to the set of the points with
these coordinates is bijective and regular in both directions. -/
theorem exists_equiv_segreCone [Finite ι] :
    ∃ s : Z ≃ conePoints {x | x ∘ E ∈ segreCone e Z},
      (∀ W φ ψ χ, W.1.1.IsCoframe φ → W.1.2.IsCoframe ψ → (s W).1.1.IsCoframe χ →
        ∃ c : ℂ, c ≠ 0 ∧ ∀ K, homogeneousCoord χ (E K) =
          c * (pluckerCoord φ (e ∘ K.1) * pluckerCoord ψ (e ∘ K.2))) ∧
      IsRegularPairMap _ _ s ∧ IsRegularPairMap _ _ s.symm := by
  have := Fintype.ofFinite ι
  have hf (U : conePoints {x | x ∘ E ∈ segreCone e Z}) : ∃ W : Z, ∀ φ ψ χ, W.1.1.IsCoframe φ →
      W.1.2.IsCoframe ψ → U.1.1.IsCoframe χ → ∃ c : ℂ, c ≠ 0 ∧ ∀ K, homogeneousCoord χ (E K) =
        c * (pluckerCoord φ (e ∘ K.1) * pluckerCoord ψ (e ∘ K.2)) := by
    obtain ⟨χ, hχ⟩ := exists_isCoframe U.1.1
    obtain ⟨W, hW, φ, ψ, hφ, hψ, c, hc⟩ := U.2 χ hχ
    refine ⟨⟨W, hW⟩, fun φ' ψ' χ' hφ' hψ' hχ' => ?_⟩
    obtain ⟨p, hp⟩ := hφ'.pluckerCoord_proportional hφ
    obtain ⟨q, hq⟩ := hψ'.pluckerCoord_proportional hψ
    obtain ⟨t, ht⟩ := exists_homogeneousCoord_eq_smul hχ hχ'
    have h K : homogeneousCoord χ' (E K) =
        t * c * p * q * (pluckerCoord φ' (e ∘ K.1) * pluckerCoord ψ' (e ∘ K.2)) := by
      rw [ht, Pi.smul_apply, smul_eq_mul, show homogeneousCoord χ (E K) = _ from hc K, hp, hq]
      ring
    refine ⟨_, fun h0 => homogeneousCoord_ne_zero hχ' (funext fun k => ?_), h⟩
    rw [← E.apply_symm_apply k, h, h0, zero_mul, Pi.zero_apply]
  choose f hf using hf
  have hbij : Function.Bijective f := by
    refine ⟨fun U U' h => ?_, fun W => ?_⟩
    · obtain ⟨φ, hφ⟩ := exists_isCoframe (f U).1.1
      obtain ⟨ψ, hψ⟩ := exists_isCoframe (f U).1.2
      obtain ⟨χ, hχ⟩ := exists_isCoframe U.1.1
      obtain ⟨χ', hχ'⟩ := exists_isCoframe U'.1.1
      obtain ⟨c, -, hc⟩ := hf U φ ψ χ hφ hψ hχ
      obtain ⟨d, hd0, hd⟩ := hf U' φ ψ χ' (h ▸ hφ) (h ▸ hψ) hχ'
      refine Subtype.ext (eq_of_homogeneousCoord_eq_smul hχ hχ' (c := c / d) (funext fun k => ?_))
      rw [← E.apply_symm_apply k, hc, Pi.smul_apply, hd, smul_eq_mul, ← mul_assoc (c / d),
        div_mul_cancel₀ _ hd0]
    · obtain ⟨φ, hφ⟩ := exists_isCoframe W.1.1
      obtain ⟨ψ, hψ⟩ := exists_isCoframe W.1.2
      let x (K : (Fin a → ι) × (Fin b → ι)) : ℂ :=
        1 * (pluckerCoord φ (e ∘ K.1) * pluckerCoord ψ (e ∘ K.2))
      obtain ⟨U, χ, hχ, hχx⟩ := exists_mem_conePoints (isPuncturedCone_segreCone e E Z)
        (x := x ∘ E.symm) ⟨W, W.2, φ, ψ, hφ, hψ, 1, fun K => by simp [x]⟩
      obtain ⟨φ', hφ'⟩ := exists_isCoframe (f U).1.1
      obtain ⟨ψ', hψ'⟩ := exists_isCoframe (f U).1.2
      obtain ⟨c, -, hc⟩ := hf U φ' ψ' χ hφ' hψ' hχ
      have key (v w) : c * (pluckerCoord φ' v * pluckerCoord ψ' w) =
          pluckerCoord φ v * pluckerCoord ψ w := by
        rw [← one_mul (pluckerCoord φ v * _), ← eval_productPoly (e := e) (x := x) (fun K => rfl),
          eval_productPoly fun K => by rw [← hc, hχx, Function.comp_apply, E.symm_apply_apply]]
      refine ⟨U, Subtype.ext (Prod.ext (eq_of_pluckerCoord_mul_eq hφ' hφ fun v v' => ?_)
        (eq_of_pluckerCoord_mul_eq hψ' hψ fun w w' => ?_))⟩
      · obtain ⟨w, hw⟩ := hψ.exists_pluckerCoord_ne_zero
        refine mul_right_cancel₀ hw ?_
        linear_combination pluckerCoord φ' v' * key v w - pluckerCoord φ' v * key v' w
      · obtain ⟨v, hv⟩ := hφ.exists_pluckerCoord_ne_zero
        refine mul_right_cancel₀ hv ?_
        linear_combination pluckerCoord ψ' w' * key v w - pluckerCoord ψ' w * key v w'
  have hs (W φ ψ χ) (hφ : W.1.1.IsCoframe φ) (hψ : W.1.2.IsCoframe ψ) :=
    hf ((Equiv.ofBijective f hbij).symm W) φ ψ χ
      (by rwa [Equiv.ofBijective_apply_symm_apply f hbij])
      (by rwa [Equiv.ofBijective_apply_symm_apply f hbij])
  refine ⟨(Equiv.ofBijective f hbij).symm, hs, fun W => ?_, fun U => ?_⟩
  · let F (v : Fin 1 → Fin n → ℂ) : MvPolynomial ((Fin a → V) ⊕ (Fin b → V)) ℂ :=
      ∑ K, C (v 0 (E K)) * (X (.inl (e ∘ K.1)) * X (.inr (e ∘ K.2)))
    have hF (φ ψ v) : eval (pairCoord φ ψ) (F v) =
        ∑ K, v 0 (E K) * (pluckerCoord φ (e ∘ K.1) * pluckerCoord ψ (e ∘ K.2)) := by
      simp [F, pairCoord]
    refine ⟨F, fun _ => 1, fun φ ψ hφ hψ => ⟨?_, fun i => i.elim0, by simp⟩,
      fun y φ ψ χ ψ' hφ hψ hχ hψ' => ⟨fun v v' => ?_, fun w w' => by simp [pluckerCoord]⟩⟩
    · obtain ⟨I, hI⟩ := exists_pluckerCoord_basis_ne_zero e hφ
      obtain ⟨J, hJ⟩ := exists_pluckerCoord_basis_ne_zero e hψ
      refine ⟨fun _ => Pi.single (E (I, J)) 1, ?_⟩
      simp only [hF]
      rw [Fintype.sum_eq_single (I, J) fun K hK => by
        rw [Pi.single_eq_of_ne (E.injective.ne hK), zero_mul], Pi.single_eq_same, one_mul]
      exact mul_ne_zero hI hJ
    · obtain ⟨c, -, hc⟩ := hs y φ ψ χ hφ hψ hχ
      have hv (v : Fin 1 → Fin n → ℂ) : pluckerCoord χ v =
          c * ∑ K, v 0 (E K) * (pluckerCoord φ (e ∘ K.1) * pluckerCoord ψ (e ∘ K.2)) := by
        rw [pluckerCoord_eq_sum_homogeneousCoord, ← E.sum_comp, Finset.mul_sum]
        exact Finset.sum_congr rfl fun K _ => by rw [hc, mul_left_comm]
      rw [hF, hF, hv, hv]
      ring
  · let r (K : (Fin a → ι) × (Fin b → ι)) : (Fin 1 → Fin n → ℂ) ⊕ (Fin 0 → Fin n → ℂ) :=
      .inl fun _ => Pi.single (E K) 1
    have hr (χ ψ' p) : eval (pairCoord χ ψ') (rename r p) = eval (homogeneousCoord χ ∘ E) p := by
      rw [eval_rename]
      exact congrArg (eval · p) (funext fun K => (homogeneousCoord_eq_pluckerCoord χ _).symm)
    obtain ⟨φ, hφ⟩ := exists_isCoframe (f U).1.1
    obtain ⟨ψ, hψ⟩ := exists_isCoframe (f U).1.2
    obtain ⟨I, hI⟩ := exists_pluckerCoord_basis_ne_zero e hφ
    obtain ⟨J, hJ⟩ := exists_pluckerCoord_basis_ne_zero e hψ
    refine ⟨fun v => rename r (productPoly e v (e ∘ J)),
      fun w => rename r (productPoly e (e ∘ I) w), fun χ ψ' hχ _ => ?_,
      fun y χ ψ' φ ψ hχ _ hφ hψ => ?_⟩
    · obtain ⟨c, hc0, hc⟩ := hf U φ ψ χ hφ hψ hχ
      simp only [hr, eval_productPoly (x := homogeneousCoord χ ∘ E) hc]
      have h0 := mul_ne_zero hc0 (mul_ne_zero hI hJ)
      exact ⟨⟨_, h0⟩, _, h0⟩
    · obtain ⟨c, -, hc⟩ := hf y φ ψ χ hφ hψ hχ
      simp only [hr, eval_productPoly (x := homogeneousCoord χ ∘ E) hc]
      exact ⟨fun v v' => by ring, fun w w' => by ring⟩

/-- **Projective varieties are closed in projective spaces**: a closed set of pairs of subspaces is
isomorphic, as a variety, to a closed subvariety of a projective space. -/
theorem exists_isRegularMap_projectiveSpace [FiniteDimensional ℂ V] (hZ : IsZariskiClosedPair Z) :
    ∃ (n : ℕ) (Z' : Set (Grassmannian ℂ (Fin n → ℂ) 1 × Grassmannian ℂ (Fin n → ℂ) 0))
      (hZ' : IsZariskiClosedPair Z') (s : Z ≃ Z'),
      (ComplexVariety.ofPair hZ).IsRegularMap (.ofPair hZ') (fun W => (s W : OnePoint Z')) ∧
      (ComplexVariety.ofPair hZ').IsRegularMap (.ofPair hZ) fun W => (s.symm W : OnePoint Z) := by
  let e := finBasis ℂ V
  let E := Fintype.equivFin ((Fin a → Fin (finrank ℂ V)) × (Fin b → Fin (finrank ℂ V)))
  obtain ⟨s, -, hs, hs'⟩ := exists_equiv_segreCone (Z := Z) e E
  have hZ' := isZariskiClosedPair_segreCone e E hZ
  exact ⟨_, _, hZ', s, (isRegularMap_ofPair_iff hZ).2 (isRegularOver_coe_iff.2 hs),
    (isRegularMap_ofPair_iff hZ').2 (isRegularOver_coe_iff.2 hs')⟩

end Supplements
