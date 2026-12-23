import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.PolynomialGroups
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.ClosedCoefficients
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.LinearGroups
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.WeilNumbers
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.ZeroSection
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ChernExistence

/-!
# Maps between sheaves on the quotient of an affine space by a torus

The maps from the functions on the zeros of some coordinates to the constant sheaf on the zeros of
others are polynomials in the characters of the torus.

## Main results

* `WebsterWilliamson.linearStack.exists_maps_equiv`: the maps and their compositions.
* `WebsterWilliamson.linearStack.map_regularFrobenius_eq_smul`: the Frobenius automorphism acts on
  the maps of each degree by a scalar.
-/

universe w v u

open CategoryTheory Abelian DerivedCategory TensorProduct

noncomputable section

namespace StatementNotions.WebsterWilliamson.Edge

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A] {R : Type}
  [CommRing R] [Linear R A] {K : Type} [Field K] [Algebra R K] {a : ℤ}

theorem map_eq_algebraMap_smul {X : A} {E : DerivedCategory A} {t : X ⟶ X} {r : R}
    (h : ∀ x : ShiftedHom ((singleFunctor A 0).obj X) E a, (singleFunctor A 0).map t ≫ x = r • x)
    (x : Maps R K X E a) : Maps.map t (𝟙 E) a x = algebraMap R K r • x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  | tmul y x => simp [Maps.map, h]

variable {ι κ N : Type} [DecidableEq ι] [Fintype κ] [DecidableEq N] {χ : ι → κ → ℤ} {f : N ↪ ι}
  {P : Finset ι ⥤ A} {L : Finset N ⥤ DerivedCategory A}
  {e : ∀ (J : Finset ι) (I : Finset N), Maps R K (P.obj J) (L.obj I) a ≃ₗ[K]
    evenPolynomials κ K (a - 2 * (J \ I.map f).card)}
  (heP : ∀ {J J' : Finset ι} (h : J ≤ J') (I : Finset N) x,
    (e J I (Maps.map (P.map (homOfLE h)) (𝟙 _) a x)).1 =
      (∏ j ∈ (J' \ J) \ I.map f, linearForm K (χ j)) * (e J' I x).1)
  (heL : ∀ (J : Finset ι) {I I' : Finset N} (h : I ≤ I') x,
    (e J I' (Maps.map (𝟙 _) (L.map (homOfLE h)) a x)).1 =
      (∏ i ∈ I' \ I with f i ∈ J, linearForm K (χ (f i))) * (e J I x).1)

include heP heL in
/-- If an endomorphism acts on the groups with coefficients on the whole space by a scalar, then it
does so on all groups. -/
theorem map_eq_smul {t : P ⟶ P} {s : K}
    (h : ∀ J (x : Maps R K (P.obj J) (L.obj ∅) a), Maps.map (t.app J) (𝟙 _) a x = s • x)
    (J : Finset ι) (I : Finset N) (x : Maps R K (P.obj J) (L.obj I) a) :
    Maps.map (t.app J) (𝟙 _) a x = s • x := by
  let J₀ := J \ I.map f
  let ρ : Maps R K (P.obj J) (L.obj I) a →ₗ[K] Maps R K (P.obj J₀) (L.obj I) a :=
    Maps.map (P.map (homOfLE Finset.sdiff_subset)) (𝟙 _) a
  let σ : Maps R K (P.obj J₀) (L.obj ∅) a →ₗ[K] Maps R K (P.obj J₀) (L.obj I) a :=
    Maps.map (𝟙 _) (L.map (homOfLE I.empty_subset)) a
  have h₁ (x) : (e J₀ I (ρ x)).1 = (e J I x).1 := by
    have : (J \ J₀) \ I.map f = ∅ := by
      ext
      simp [J₀]
    refine (heP _ I x).trans ?_
    rw [this, Finset.prod_empty, one_mul]
  have h₂ (y) : (e J₀ I (σ y)).1 = (e J₀ ∅ y).1 := by
    have : {i ∈ I \ ∅ | f i ∈ J₀} = ∅ := by
      ext
      simp +contextual [J₀]
    refine (heL J₀ _ y).trans ?_
    rw [this, Finset.prod_empty, one_mul]
  obtain ⟨y, hy⟩ : ∃ y, σ y = ρ x := by
    refine ⟨(e J₀ ∅).symm ⟨(e J I x).1, by simp [J₀]⟩,
      (e J₀ I).injective (Subtype.ext ?_)⟩
    rw [h₁, h₂, LinearEquiv.apply_symm_apply]
  refine (e J I).injective (Subtype.ext ?_)
  have h₃ : ρ (Maps.map (t.app J) (𝟙 _) a x) = s • ρ x := by
    refine (Maps.map_comm (t.naturality _) rfl x).trans ((congrArg _ hy.symm).trans ?_)
    refine (Maps.map_comm ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm) y).trans ?_
    exact (congrArg σ (h J₀ y)).trans ((map_smul σ s y).trans (congrArg _ hy))
  rw [← h₁, h₃, map_smul, map_smul, Submodule.coe_smul, Submodule.coe_smul, h₁]

end StatementNotions.WebsterWilliamson.Edge

namespace WebsterWilliamson.linearStack

open Charts QuotientStack StatementNotions.WebsterWilliamson StatementNotions.WebsterWilliamson.Edge

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {ι κ N : Type} [Finite ι] [DecidableEq ι] [Fintype κ] [DecidableEq N] {χ : ι → κ → ℤ} (K : Type)
  [Field K] [Algebra ℤ_[ℓ] K] {f : N ↪ ι}
  {d : N → SemiInvariant (linearStack χ ∅ k)} (hd : (fun i ↦ coordinate χ ∅ k (f i)) = d)

/-- The maps from the functions on the zeros of some coordinates to the constant sheaf. -/
theorem exists_shiftedHom_equiv {Z : Set (SemiInvariant (linearStack χ ∅ k))} (hZ : Z = ∅)
    (b a : ℤ) :
    ∃ e : ∀ J : Finset ι, ShiftedHom ((singleFunctor _ 0).obj
        ((regularFunctor F ℓ (coordinate χ ∅ k)).obj J)) ((singleFunctor _ 0).obj
          (constantSheaf F ℓ Z b)) a ≃ₗ[ℤ_[ℓ]] evenPolynomials κ ℤ_[ℓ] (a - 2 * J.card),
      ∀ {J J' : Finset ι} (h : J ≤ J') x, (e J ((singleFunctor _ 0).map
        ((regularFunctor F ℓ (coordinate χ ∅ k)).map (homOfLE h)) ≫ x)).1 =
          (∏ j ∈ J' \ J, linearForm ℤ_[ℓ] (χ j)) * (e J' x).1 := by
  subst hZ
  have (S : QuotientStack k) := HasExt.standard (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
  obtain ⟨c⟩ := nonempty_chernClasses k F ℓ
  exact Edge.exists_shiftedHom_equiv (fun n ↦ exists_ext_equiv c χ b n) a

include hd in
/-- The maps from the functions on the zeros of some coordinates to the constant sheaf on the zeros
of others are polynomials. -/
theorem exists_maps_equiv (b : ℤ) :
    ∃ e : ∀ (J : Finset ι) (I : Finset N) (a : ℤ),
        Maps ℤ_[ℓ] K ((regularFunctor F ℓ (coordinate χ ∅ k)).obj J)
          ((constantFunctor F ℓ d b ⋙ singleFunctor _ 0).obj I) a ≃ₗ[K]
            evenPolynomials κ K (a - 2 * (J \ I.map f).card),
      (∀ {J J' : Finset ι} (h : J ≤ J') (I : Finset N) a x,
        (e J I a (Maps.map ((regularFunctor F ℓ (coordinate χ ∅ k)).map (homOfLE h)) (𝟙 _) a x)).1 =
          (∏ j ∈ (J' \ J) \ I.map f, linearForm K (χ j)) * (e J' I a x).1) ∧
      ∀ (J : Finset ι) {I I' : Finset N} (h : I ≤ I') a x, (e J I' a (Maps.map (𝟙 _)
        ((constantFunctor F ℓ d b ⋙ singleFunctor _ 0).map (homOfLE h)) a x)).1 =
          (∏ i ∈ I' \ I with f i ∈ J, linearForm K (χ (f i))) * (e J I a x).1 := by
  subst hd
  exact Edge.exists_maps_equiv _ K _ (exists_shiftedHom_equiv
    ((congrArg _ Finset.coe_empty).trans (Set.image_empty _)) b)
    (fun _ _ a h ↦ bijective_comp_constantFunctor_map χ f
      (fun _ hi hi' ↦ Finset.disjoint_left.1 h hi' (Finset.mem_map_of_mem f hi)) b a)
    (fun J _ a _ hi ↦ bijective_regularFunctor_comp _ J f hi b a)

section Frobenius

/-- The Frobenius automorphism on the maps to the constant sheaf. -/
theorem map_regularFrobenius_comp {Z : Set (SemiInvariant (linearStack χ ∅ k))} (hZ : Z = ∅)
    {J : Finset ι} {n : ℕ} (x : ShiftedHom ((singleFunctor _ 0).obj
      ((regularFunctor F ℓ (coordinate χ ∅ k)).obj J)) ((singleFunctor _ 0).obj
        (constantSheaf F ℓ Z 0)) ((2 * n : ℕ) : ℤ)) :
    (singleFunctor _ 0).map ((regularFrobenius F ℓ (coordinate χ ∅ k)).app J) ≫ x =
      (Nat.card k ^ n : ℤ_[ℓ]) • x := by
  subst hZ
  have (S : QuotientStack k) := HasExt.standard (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
  obtain ⟨c⟩ := nonempty_chernClasses k F ℓ
  obtain ⟨x, rfl⟩ := (Ext.homLinearEquiv (R := ℤ_[ℓ])).surjective x
  have h := regularFrobenius_comp c (neg_add_cancel (n : ℤ)) x
  rw [neg_neg, zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec] at h
  refine Eq.trans ?_ ((congrArg (Ext.homLinearEquiv (R := ℤ_[ℓ])) h).trans (map_smul _ _ _))
  exact ((Ext.comp_hom _ x _).trans (by rw [Ext.mk₀_hom, ShiftedHom.mk₀_comp]; rfl)).symm

include hd in
/-- The Frobenius automorphism acts on the groups of each degree by a scalar. -/
theorem map_regularFrobenius_eq_smul (J : Finset ι) (I : Finset N) (a : ℤ)
    (x : Maps ℤ_[ℓ] K ((regularFunctor F ℓ (coordinate χ ∅ k)).obj J)
      ((constantFunctor F ℓ d 0 ⋙ singleFunctor _ 0).obj I) a) :
    Maps.map ((regularFrobenius F ℓ (coordinate χ ∅ k)).app J) (𝟙 _) a x =
      degreeScalar K (Nat.card k) a • x := by
  obtain ⟨e, heP, heL⟩ := exists_maps_equiv (F := F) (ℓ := ℓ) K hd 0
  refine map_eq_smul (e := fun J I ↦ e J I a) (fun h I x ↦ heP h I a x)
    (fun J _ _ h x ↦ heL J h a x) (fun J x ↦ ?_) J I x
  by_cases ha : ∃ n : ℕ, a = (2 * n : ℕ)
  · obtain ⟨n, rfl⟩ := ha
    have hs : degreeScalar K (Nat.card k) (2 * n : ℕ) =
        algebraMap ℤ_[ℓ] K (Nat.card k ^ n : ℤ_[ℓ]) := by
      rw [Nat.cast_mul, Nat.cast_two, degreeScalar_two_mul, zpow_natCast, map_pow, map_natCast]
    rw [hs]
    exact map_eq_algebraMap_smul (map_regularFrobenius_comp
      ((congrArg _ Finset.coe_empty).trans (Set.image_empty _))) x
  · have h : evenPolynomials κ K (a - 2 * (J \ (∅ : Finset N).map f).card) = ⊥ := by
      obtain h | h := Int.even_or_odd a
      · refine evenPolynomials_eq_bot ?_
        obtain ⟨m, rfl⟩ := h
        by_contra h
        exact ha ⟨m.toNat, by lia⟩
      · exact evenPolynomials_eq_bot_of_odd (h.sub_even (even_two_mul _))
    have h' (y : Maps ℤ_[ℓ] K ((regularFunctor F ℓ (coordinate χ ∅ k)).obj J)
        ((constantFunctor F ℓ d 0 ⋙ singleFunctor _ 0).obj ∅) a) : y = 0 :=
      (e J ∅ a).map_eq_zero_iff.1 (Subtype.ext ((Submodule.eq_bot_iff _).1 h _ (e J ∅ a y).2))
    exact (h' _).trans (h' _).symm

end Frobenius

end WebsterWilliamson.linearStack

