import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.LinearValues
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.UnitCharacter
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torus.ClassifyingStack
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torus.Cohomology

/-!
# The classes on a linear stack

Let a torus act on an affine space by characters. The classes on the common zeros of some
coordinates, with coefficients in the constant sheaf, are polynomials on the Lie algebra of the
torus. This is clear from their values if no character is trivial. In general, add a factor to the
torus that acts by multiplication. The classes for the given torus are those for the larger one,
modulo the multiples of a variable.

## Main results

* `WebsterWilliamson.linearStack.exists_ext_equiv`: the classes are polynomials.
* `WebsterWilliamson.linearStack.regularFrobenius_comp`: the Frobenius automorphism acts on the
  classes of each degree by a scalar.
-/

universe w

open CategoryTheory Abelian StatementNotions.EtaleCohomology MvPolynomial

noncomputable section

namespace WebsterWilliamson.linearStack

open Charts QuotientStack StatementNotions.WebsterWilliamson StatementNotions.WebsterWilliamson.Edge

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {ι κ : Type} [Finite ι] [DecidableEq ι] [Fintype κ]

section Base

variable {S T : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth) {d : ι → SemiInvariant T}
  {d' : ι → SemiInvariant S} (hd : (fun i ↦ (d i).pullback φ) = d')

omit [IsAlgClosed F] [Finite ι] [DecidableEq ι] in
include hd in
/-- The inverse image of the classes on the common zeros of semi-invariant functions. -/
theorem exists_extMap (b : ℤ) (n : ℕ) :
    ∃ r : ∀ J, Ext (C := Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ]))
        ((regularFunctor F ℓ d).obj J) (constantSheaf F ℓ ∅ b) n →ₗ[ℤ_[ℓ]]
          Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))
            ((regularFunctor F ℓ d').obj J) (constantSheaf F ℓ ∅ b) n,
      (∀ {J J'} (h : J ≤ J') x,
        r J (extRestriction ℤ_[ℓ] (regularFunctor F ℓ d) (constantSheaf F ℓ ∅ b) n h x) =
          extRestriction ℤ_[ℓ] (regularFunctor F ℓ d') (constantSheaf F ℓ ∅ b) n h (r J' x)) ∧
      (∀ J x, r J ((Ext.mk₀ ((regularFrobenius F ℓ d).app J)).comp x (zero_add n)) =
        (Ext.mk₀ ((regularFrobenius F ℓ d').app J)).comp (r J x) (zero_add n)) ∧
      (∀ J x, r J x = 0 ↔ x.mapExactFunctor (inverseImage hφ ℤ_[ℓ]) = 0) ∧
      ∀ J, Function.Surjective ((inverseImage hφ ℤ_[ℓ]).mapExtAddHom ((regularFunctor F ℓ d).obj J)
        (constantSheaf F ℓ ∅ b) n) → Function.Surjective (r J) := by
  subst hd
  let α : regularFunctor F ℓ d ⋙ inverseImage hφ ℤ_[ℓ] ≅
      regularFunctor F ℓ fun i ↦ (d i).pullback φ := inverseImageIso _ _ hφ d
  have hα : Functor.whiskerRight (regularFrobenius F ℓ d) (inverseImage hφ ℤ_[ℓ]) ≫ α.hom =
    α.hom ≫ regularFrobenius F ℓ fun i ↦ (d i).pullback φ := rfl
  exact ⟨fun J ↦ extMap ℤ_[ℓ] (inverseImage hφ ℤ_[ℓ]) (α.app J) (constantIso F hφ ℓ b) n,
    fun h x ↦ extMap_mk₀_comp _ _ _ (α.hom.naturality (homOfLE h)) x,
    fun J x ↦ extMap_mk₀_comp _ _ _ (NatTrans.congr_app hα J) x,
    fun J x ↦ extMap_eq_zero_iff _ _ x, fun J ↦ (surjective_extMap_iff _ _).2⟩

variable (χ : ι → κ → ℤ)

include c in
/-- There are no classes of odd degree. -/
theorem subsingleton_ext {n : ℕ} (hn : Odd n) (J : Finset ι) (b : ℤ) :
    Subsingleton (Ext (C := Sheaf (etaleTopology (linearStack χ ∅ k) F) (ModuleCat.{0} ℤ_[ℓ]))
      ((regularFunctor F ℓ (coordinate χ ∅ k)).obj J) (constantSheaf F ℓ ∅ b) n) := by
  classical
  refine subsingleton_ext_of_odd c (fun b n hn ↦ ?_) b hn J
  obtain ⟨m, rfl⟩ := hn
  have hφ := isAffineBundle_restrict χ k fun _ ↦ False
  have := subsingleton_of_forall_eq 0
    (c.eq_zero_of_odd (isFrame (fun i : {_i : ι // False} ↦ χ i) k) (origin _ k) (b := b) (n := m))
  let α : (inverseImage hφ.isSmooth ℤ_[ℓ]).obj (regularSheaf _ F ℓ) ≅
    (regularFunctor F ℓ (coordinate χ ∅ k)).obj ∅ := locallyConstantIso _ _ locus_restrict_false
  exact (bijective_extMap hφ.isSmooth α (bijective_mapExtAddHom_constantSheaf hφ _ ∅) b
    (2 * m + 1)).surjective.subsingleton

variable {χ}

/-- The classes have values. -/
theorem exists_linearValues (hχ : ∀ i, χ i ≠ 0) (b : ℤ) :
    ∃ v : ∀ n : ℕ, (κ → ℤ) → Ext (C := Sheaf (etaleTopology (linearStack χ ∅ k) F)
        (ModuleCat.{0} ℤ_[ℓ])) ((regularFunctor F ℓ (coordinate χ ∅ k)).obj ∅)
          (constantSheaf F ℓ ∅ (b + n)) (2 * n) →ₗ[ℤ_[ℓ]] ℤ_[ℓ],
      (∀ n J, HasValues (fun ψ ↦ v n ψ ∘ₗ extRestriction ℤ_[ℓ]
        (regularFunctor F ℓ (coordinate χ ∅ k)) _ _ (Finset.empty_subset J))
          (∏ j ∈ J, linearForm ℤ_[ℓ] (χ j))
            (evenPolynomials κ ℤ_[ℓ] ((2 * n : ℕ) - 2 * J.card))) ∧
      ∀ n (e ψ : κ → ℤ) y (h : b + n + 1 = b + (n + 1 : ℕ)),
        v (n + 1) ψ (y.comp (c.chern (exponentCharacter χ k ∅ e) h) rfl) =
          (∑ s, e s * ψ s : ℤ) * v n ψ y := by
  classical
  obtain ⟨v, hv, hv'⟩ :=
    c.exists_values (isFrame (fun i : {_i : ι // False} ↦ χ i) k) (origin _ k) b
  refine exists_values c hχ (fun n e ψ y h ↦ hv' _ e (fun A _ _ t ↦ ?_) n h ψ y) hv
  simp_rw [exponentCharacter_single]
  exact torusCharacter_apply _ _ _

end Base

omit [IsAlgClosed F] in
include c in
theorem bijective_mapExtAddHom_zero {S : QuotientStack k} (χ : Character S)
    (X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (b : ℤ) : Function.Bijective
      ((inverseImage χ.isSmooth_projection ℤ_[ℓ]).mapExtAddHom X (constantSheaf F ℓ ∅ b) 0) := by
  refine (Function.Bijective.of_comp_iff _ (Ext.mk₀_bijective _ _)).1 ?_
  have : (inverseImage χ.isSmooth_projection ℤ_[ℓ]).mapExtAddHom X (constantSheaf F ℓ ∅ b) 0 ∘
      Ext.mk₀ = Ext.mk₀ ∘ (inverseImage χ.isSmooth_projection ℤ_[ℓ]).map :=
    funext fun f ↦ Ext.mapExactFunctor_mk₀ _ _
  exact this ▸ (Ext.mk₀_bijective _ _).comp (c.bijective_map χ b X)

section Nontrivial

variable {χ : ι → κ → ℤ} (hχ : ∀ i, χ i ≠ 0) {e : κ → ℤ} {s : κ}
  (he : ∀ ψ : κ → ℤ, ∑ t, e t * ψ t = ψ s)

include hχ he in
theorem eq_zero_of_comp_chern {b b' : ℤ} (h : b + 1 = b') {n : ℕ} (J : Finset ι)
    (y : Ext (C := Sheaf (etaleTopology (linearStack χ ∅ k) F) (ModuleCat.{0} ℤ_[ℓ]))
      ((regularFunctor F ℓ (coordinate χ ∅ k)).obj J) (constantSheaf F ℓ ∅ b) n)
    (hy : y.comp (c.chern (exponentCharacter χ k ∅ e) h) rfl = 0) : y = 0 := by
  obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
  · obtain ⟨b, rfl⟩ : ∃ a : ℤ, b = a + m := ⟨b - m, by lia⟩
    obtain rfl : b + (m + 1 : ℕ) = b' := by rw [← h, Nat.cast_succ, add_assoc]
    obtain ⟨v, hv, hv'⟩ := exists_linearValues c hχ b
    exact (exists_equiv_of_class hχ (u := c.chern (exponentCharacter χ k ∅ e) h) (s := s)
      (fun ψ y ↦ by rw [hv', he]) (hv m) (hv (m + 1))).1 J y hy
  · have := subsingleton_ext c χ (n := 2 * m + 1) ⟨m, rfl⟩ J b
    exact Subsingleton.elim _ _

include c hχ he in
theorem exists_ext_equiv_of_ne_zero (b : ℤ) (n : ℕ) :
    (∀ J : Finset ι, Function.Surjective
      ((inverseImage (exponentCharacter χ k ∅ e).isSmooth_projection ℤ_[ℓ]).mapExtAddHom
        ((regularFunctor F ℓ (coordinate χ ∅ k)).obj J) (constantSheaf F ℓ ∅ b) n)) ∧
    ∃ i : ∀ J : Finset ι, Ext (C := Sheaf (etaleTopology (linearStack χ ∅ k) F)
        (ModuleCat.{0} ℤ_[ℓ])) ((regularFunctor F ℓ (coordinate χ ∅ k)).obj J)
          (constantSheaf F ℓ ∅ b) n ≃ₗ[ℤ_[ℓ]] evenPolynomials κ ℤ_[ℓ] (n - 2 * J.card),
      (∀ J x, x.mapExactFunctor
          (inverseImage (exponentCharacter χ k ∅ e).isSmooth_projection ℤ_[ℓ]) = 0 ↔
            X s ∣ (i J x).1) ∧
      ∀ {J J' : Finset ι} (h : J ≤ J') x, (i J (extRestriction ℤ_[ℓ]
        (regularFunctor F ℓ (coordinate χ ∅ k)) (constantSheaf F ℓ ∅ b) n h x)).1 =
          (∏ j ∈ J' \ J, linearForm ℤ_[ℓ] (χ j)) * (i J' x).1 := by
  refine ⟨fun J ↦ ?_, ?_⟩
  · cases n with
    | zero => exact (bijective_mapExtAddHom_zero c _ _ b).surjective
    | succ n =>
      exact (c.surjective_map_iff (exponentCharacter χ k ∅ e) (sub_add_cancel b 1) _ n).2
        (eq_zero_of_comp_chern c hχ he _ J)
  obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
  · cases m with
    | zero =>
      obtain ⟨b, rfl⟩ : ∃ a : ℤ, b = a + (0 : ℕ) := ⟨b, by simp⟩
      obtain ⟨v, hv, -⟩ := exists_linearValues c hχ b
      obtain ⟨i, -, hi⟩ := exists_equiv_of_hasValues hχ
        (fun h x ↦ extRestriction_extRestriction _ _ _ h x) (hv 0)
      refine ⟨i, fun J x ↦ ?_, hi⟩
      refine (map_eq_zero_iff _ (bijective_mapExtAddHom_zero c (exponentCharacter χ k ∅ e) _
        _).injective).trans ⟨?_, fun ⟨q, hq⟩ ↦ (i J).map_eq_zero_iff.1 (Subtype.ext ?_)⟩
      · rintro rfl
        rw [map_zero]
        exact dvd_zero _
      · have h := mem_of_X_mul_mem (hq ▸ (i J x).2)
        rw [evenPolynomials_eq_bot (by lia), Submodule.mem_bot] at h
        rw [hq, h, mul_zero]
        rfl
    | succ m =>
      obtain ⟨b, rfl⟩ : ∃ a : ℤ, b = a + (m + 1 : ℕ) := ⟨b - (m + 1 : ℕ), by lia⟩
      obtain ⟨v, hv, hv'⟩ := exists_linearValues c hχ b
      have h : b + m + 1 = b + (m + 1 : ℕ) := by rw [Nat.cast_succ, add_assoc]
      obtain ⟨i, hi, hi'⟩ := (exists_equiv_of_class hχ
        (u := c.chern (exponentCharacter χ k ∅ e) h) (s := s) (fun ψ y ↦ by rw [hv', he]) (hv m)
        (hv (m + 1))).2
      exact ⟨i, fun J x ↦ (c.map_eq_zero_iff _ h x).trans (hi J x), hi'⟩
  · have h₁ (J : Finset ι) := subsingleton_ext c χ (n := 2 * m + 1) ⟨m, rfl⟩ J b
    have h₂ (J : Finset ι) :
        Subsingleton (evenPolynomials κ ℤ_[ℓ] ((2 * m + 1 : ℕ) - 2 * J.card)) := by
      rw [evenPolynomials_eq_bot_of_odd ⟨m - J.card, by lia⟩]
      infer_instance
    refine ⟨fun J ↦ 0, fun J x ↦ iff_of_true ?_ (dvd_zero _), fun {J J'} h x ↦ by simp⟩
    rw [Subsingleton.elim x 0]
    exact map_zero (Functor.mapExtAddHom _ _ _ _)

end Nontrivial

section Frobenius

omit [IsAlgClosed F] in
/-- An automorphism of the values commutes with inverse images. -/
theorem map_valueEnd_comp_locallyConstantIso {S T : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth)
    {R : Type} [CommRing R] {M : ℕᵒᵖ ⥤ ModuleCat.{0} R} (θ : Aut M) {Z : Set (SemiInvariant T)}
    {Z' : Set (SemiInvariant S)} (h : ∀ p : Chart S F, ((chartMap hφ).obj p).locus Z = p.locus Z') :
    (inverseImage hφ R).map (valueEnd F θ Z) ≫ (locallyConstantIso hφ θ h).hom =
      (locallyConstantIso hφ θ h).hom ≫ valueEnd F θ Z' := rfl

variable {χ : ι → κ → ℤ} (b : ℤ) {n : ℕ}

omit [DecidableEq ι] in
include c in
theorem regularFrobenius_empty_comp (x : Ext (C := Sheaf (etaleTopology (linearStack χ ∅ k) F)
    (ModuleCat.{0} ℤ_[ℓ])) ((regularFunctor F ℓ (coordinate χ ∅ k)).obj ∅)
      (constantSheaf F ℓ ∅ (b + n)) (2 * n)) :
    (Ext.mk₀ ((regularFrobenius F ℓ (coordinate χ ∅ k)).app ∅)).comp x (zero_add _) =
      (((isUnit_natCard k ℓ).unit ^ (-b) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • x := by
  classical
  have hφ := isAffineBundle_restrict χ k fun _ ↦ False
  let α : (inverseImage hφ.isSmooth ℤ_[ℓ]).obj (regularSheaf _ F ℓ) ≅
    (regularFunctor F ℓ (coordinate χ ∅ k)).obj ∅ := locallyConstantIso _ _ locus_restrict_false
  have hα : (inverseImage hφ.isSmooth ℤ_[ℓ]).map (valueEnd F (regularAut ℓ) ∅) ≫ α.hom =
    α.hom ≫ (regularFrobenius F ℓ (coordinate χ ∅ k)).app ∅ :=
      map_valueEnd_comp_locallyConstantIso _ _ _
  obtain ⟨x, rfl⟩ := (bijective_extMap hφ.isSmooth α (bijective_mapExtAddHom_constantSheaf hφ _ ∅)
    (b + n) (2 * n)).surjective x
  exact (extMap_mk₀_comp _ _ _ hα x).symm.trans ((congrArg _ (c.valueEnd_comp
    (isFrame (fun i : {_i : ι // False} ↦ χ i) k) (origin _ k) x)).trans (map_smul _ _ _))

include c in
theorem regularFrobenius_comp_of_ne_zero (hχ : ∀ i, χ i ≠ 0) {J : Finset ι}
    (x : Ext (C := Sheaf (etaleTopology (linearStack χ ∅ k) F) (ModuleCat.{0} ℤ_[ℓ]))
      ((regularFunctor F ℓ (coordinate χ ∅ k)).obj J) (constantSheaf F ℓ ∅ (b + n)) (2 * n)) :
    (Ext.mk₀ ((regularFrobenius F ℓ (coordinate χ ∅ k)).app J)).comp x (zero_add _) =
      (((isUnit_natCard k ℓ).unit ^ (-b) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • x := by
  obtain ⟨v, hv, -⟩ := exists_linearValues c hχ b
  let P := regularFunctor F ℓ (coordinate χ ∅ k)
  let t : P ⟶ P := regularFrobenius F ℓ (coordinate χ ∅ k)
  let r := extRestriction ℤ_[ℓ] P (constantSheaf F ℓ ∅ (b + n)) (2 * n) J.empty_subset
  have h : r ((Ext.mk₀ (t.app J)).comp x (zero_add _)) =
      (Ext.mk₀ (t.app ∅)).comp (r x) (zero_add _) := by
    have := t.naturality (homOfLE J.empty_subset)
    simp [r, this]
  refine sub_eq_zero.1 ((hv n J).eq_zero _ fun ψ ↦ (congrArg (v n ψ) ?_).trans (map_zero _))
  refine (map_sub r _ _).trans (sub_eq_zero.2 ?_)
  exact h.trans ((regularFrobenius_empty_comp c b _).trans (map_smul r _ _).symm)

end Frobenius

section All

variable (χ : ι → κ → ℤ)

include c in
/-- The groups for the larger torus map onto those for the given one. -/
theorem exists_homogeneous_map (b : ℤ) (n : ℕ) :
    ∃ r : ∀ J, Ext (C := Sheaf (etaleTopology (linearStack (homogeneous χ) ∅ k) F)
        (ModuleCat.{0} ℤ_[ℓ])) ((regularFunctor F ℓ (coordinate (homogeneous χ) ∅ k)).obj J)
          (constantSheaf F ℓ ∅ b) n →ₗ[ℤ_[ℓ]]
        Ext (C := Sheaf (etaleTopology (linearStack χ ∅ k) F) (ModuleCat.{0} ℤ_[ℓ]))
          ((regularFunctor F ℓ (coordinate χ ∅ k)).obj J) (constantSheaf F ℓ ∅ b) n,
      (∀ {J J'} (h : J ≤ J') x, r J (extRestriction ℤ_[ℓ]
          (regularFunctor F ℓ (coordinate (homogeneous χ) ∅ k)) (constantSheaf F ℓ ∅ b) n h x) =
        extRestriction ℤ_[ℓ] (regularFunctor F ℓ (coordinate χ ∅ k)) (constantSheaf F ℓ ∅ b) n h
          (r J' x)) ∧
      (∀ J x, r J ((Ext.mk₀ ((regularFrobenius F ℓ (coordinate (homogeneous χ) ∅ k)).app J)).comp x
          (zero_add n)) = (Ext.mk₀ ((regularFrobenius F ℓ (coordinate χ ∅ k)).app J)).comp (r J x)
            (zero_add n)) ∧
      (∀ J x, r J x = 0 ↔ x.mapExactFunctor
        (inverseImage (scalingCharacter χ k).isSmooth_projection ℤ_[ℓ]) = 0) ∧
      ∀ J, Function.Surjective (r J) := by
  have hs := (exists_ext_equiv_of_ne_zero (F := F) c (homogeneous_ne_zero χ)
    (e := fun l ↦ l.elim 1 0) (s := none) (fun ψ ↦ by simp [Fintype.sum_option]) b n).1
  have hφ := isAffineBundle_unitSection χ k
  have hb (X) := bijective_mapExtAddHom_constantSheaf (F := F) (ℓ := ℓ) hφ X ∅ b n
  obtain ⟨r₁, h₁, h₂, h₃, h₄⟩ := exists_extMap (F := F) (ℓ := ℓ)
    (scalingCharacter χ k).isSmooth_projection (d := coordinate (homogeneous χ) ∅ k) rfl b n
  obtain ⟨r₁', h₁', h₂', h₃', h₄'⟩ := exists_extMap (F := F) (ℓ := ℓ) hφ.isSmooth
    (funext fun i ↦ pullback_unitSection χ k i) b n
  exact ⟨fun J ↦ r₁' J ∘ₗ r₁ J, fun h x ↦ (congrArg (r₁' _) (h₁ h x)).trans (h₁' h _),
    fun J x ↦ (congrArg (r₁' _) (h₂ J x)).trans (h₂' J _),
    fun J x ↦ ((h₃' J _).trans (map_eq_zero_iff _ (hb _).injective)).trans (h₃ J x),
    fun J ↦ (h₄' J (hb _).surjective).comp (h₄ J (hs J))⟩

include c in
theorem exists_ext_equiv (b : ℤ) (n : ℕ) :
    ∃ i : ∀ J : Finset ι, Ext (C := Sheaf (etaleTopology (linearStack χ ∅ k) F)
        (ModuleCat.{0} ℤ_[ℓ])) ((regularFunctor F ℓ (coordinate χ ∅ k)).obj J)
          (constantSheaf F ℓ ∅ b) n ≃ₗ[ℤ_[ℓ]] evenPolynomials κ ℤ_[ℓ] (n - 2 * J.card),
      ∀ {J J' : Finset ι} (h : J ≤ J') x, (i J (extRestriction ℤ_[ℓ]
        (regularFunctor F ℓ (coordinate χ ∅ k)) (constantSheaf F ℓ ∅ b) n h x)).1 =
          (∏ j ∈ J' \ J, linearForm ℤ_[ℓ] (χ j)) * (i J' x).1 := by
  obtain ⟨i, hi, hi'⟩ := (exists_ext_equiv_of_ne_zero (F := F) c (homogeneous_ne_zero χ)
    (e := fun l ↦ l.elim 1 0) (s := none) (fun ψ ↦ by simp [Fintype.sum_option]) b n).2
  obtain ⟨r, h₁, -, h₃, h₄⟩ := exists_homogeneous_map c χ b n
  exact exists_natural_equiv_killCompl (χ := homogeneous χ) hi' h₄
    (fun J x ↦ (h₃ J x).trans (hi J x)) h₁

variable {χ}

include c in
/-- The Frobenius automorphism acts on the groups of each degree by a scalar. -/
theorem regularFrobenius_comp {J : Finset ι} {b b' : ℤ} {n : ℕ} (hb : b + n = b')
    (x : Ext (C := Sheaf (etaleTopology (linearStack χ ∅ k) F) (ModuleCat.{0} ℤ_[ℓ]))
      ((regularFunctor F ℓ (coordinate χ ∅ k)).obj J) (constantSheaf F ℓ ∅ b') (2 * n)) :
    (Ext.mk₀ ((regularFrobenius F ℓ (coordinate χ ∅ k)).app J)).comp x (zero_add _) =
      (((isUnit_natCard k ℓ).unit ^ (-b) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • x := by
  subst hb
  obtain ⟨r, -, h₂, -, h₄⟩ := exists_homogeneous_map c χ (b + n) (2 * n)
  obtain ⟨x, rfl⟩ := h₄ J x
  exact (h₂ J x).symm.trans ((congrArg _ (regularFrobenius_comp_of_ne_zero c b
    (homogeneous_ne_zero χ) x)).trans (map_smul _ _ _))

end All

end WebsterWilliamson.linearStack
