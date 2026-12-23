import Canon.Lemmas.TensorCat.InvolutionBraidedRep
import Canon.TensorCat.VecG.Braided
import Canon.Lemmas.TensorCat.VecG.Fusion
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Presentable.Retracts
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

/-!
# Graded vector spaces inside the representations of the dual group

Let `S` be a bicharacter `χ` with vanishing sums and two involutions `z`, `x` of a finite
abelian group `G`.  A graded vector space becomes a representation, the element `a` acting on
the degree `g` by `χ g a`.  For a trivial `ω` the functor is monoidal, fully faithful and right
exact, its values are finitely presentable and separate morphisms, and the braiding of `S` on
the representations extends that of the graded vector spaces.

* `TensorCat.VecG.involutionRep S`: the functor.
* `TensorCat.VecG.exists_comp_comp_eq_self`: every morphism `f` of graded vector spaces is
  `f ≫ g ≫ f` for some `g`.
* `TensorCat.VecG.isFinitelyPresentable_involutionRep`, `TensorCat.VecG.hom_ext_involutionRep`:
  the values are finitely presentable and separate morphisms.
* `TensorCat.VecG.exists_braiding_involutionRep`: the braiding extends that of graded vector
  spaces.
-/

open CategoryTheory MonoidalCategory Limits groupCohomology
open scoped TensorProduct

namespace TensorCat

namespace VecG

variable {k : Type} [Field k] {G : Type} [CommGroup G]

/-- Every morphism `f` of graded vector spaces has a `g` with `f ≫ g ≫ f = f`: the part of
degree zero of a linear map with this property has it. -/
theorem exists_comp_comp_eq_self {ω : mulCocycles₃ G kˣ} {X Y : VecG k ω} (f : X ⟶ Y) :
    ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  classical
  set T := Matrix.toLin' (mat f) with hT
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.range T).subtype
    (Submodule.ker_subtype _)
  obtain ⟨R, hR⟩ := T.rangeRestrict.exists_rightInverse_of_surjective
    T.range_rangeRestrict
  have hQ : T ∘ₗ (R ∘ₗ P) ∘ₗ T = T := by
    have h1 : T = (LinearMap.range T).subtype ∘ₗ T.rangeRestrict := rfl
    calc T ∘ₗ (R ∘ₗ P) ∘ₗ T
        = (LinearMap.range T).subtype ∘ₗ (T.rangeRestrict ∘ₗ R) ∘ₗ
            (P ∘ₗ (LinearMap.range T).subtype) ∘ₗ T.rangeRestrict := rfl
      _ = T := by rw [hR, hP, LinearMap.id_comp, LinearMap.id_comp, ← h1]
  have hN : mat f * LinearMap.toMatrix' (R ∘ₗ P) * mat f = mat f := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
    exact hQ
  set N := LinearMap.toMatrix' (R ∘ₗ P) with hNdef
  refine ⟨ofMat (Matrix.of fun j i => if Y.deg j = X.deg i then N j i else 0)
    (fun j i h => if_neg h), hom_ext fun i l => ?_⟩
  by_cases hil : X.deg i = Y.deg l
  · conv_rhs => rw [← hN, Matrix.mul_assoc, Matrix.mul_apply]
    rw [mat_comp_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mat_comp_apply, Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    change mat f i j * ((if Y.deg j = X.deg i' then N j i' else 0) * mat f i' l) = _
    by_cases h1 : X.deg i = Y.deg j
    · by_cases h2 : X.deg i' = Y.deg l
      · rw [if_pos (h1.symm.trans (hil.trans h2.symm))]
      · simp [mat_eq_zero f h2]
    · simp [mat_eq_zero f h1]
  · rw [mat_eq_zero f hil, mat_eq_zero (f ≫ _) hil]

variable [Fintype G] (S : InvolutionDatum k G) {ω : mulCocycles₃ G kˣ}

/-- The action of the group on the space of an object. -/
def involutionAction (X : VecG k ω) : Representation k G (X.ι → k) where
  toFun a := LinearMap.pi fun i => (S.χ (X.deg i) a : k) • LinearMap.proj i
  map_one' := LinearMap.ext fun v => funext fun i => by simp
  map_mul' a b := LinearMap.ext fun v => funext fun i => by simp [mul_assoc]

theorem involutionAction_apply (X : VecG k ω) (a : G) (v : X.ι → k) (i : X.ι) :
    involutionAction S X a v i = (S.χ (X.deg i) a : k) * v i :=
  rfl

/-- The functor from graded vector spaces to the representations of the group. -/
noncomputable def involutionRep : VecG k ω ⥤ Rep.{0} k G where
  obj X := Rep.of (involutionAction S X)
  map {X Y} f := Rep.ofHom ⟨Matrix.vecMulLinear (mat f), fun a =>
    LinearMap.ext fun v => funext fun j => by
      simp only [LinearMap.comp_apply, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct,
        involutionAction_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : X.deg i = Y.deg j
      · rw [h, mul_assoc]
      · simp [mat_eq_zero f h]⟩
  map_id X := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v =>
    Matrix.vecMul_one v))
  map_comp f g := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v =>
    (Matrix.vecMul_vecMul v (mat f) (mat g)).symm))

theorem involutionRep_map_apply {X Y : VecG k ω} (f : X ⟶ Y) (v : X.ι → k) (j : Y.ι) :
    ((involutionRep S).map f).hom v j = ∑ i, v i * mat f i j :=
  rfl

instance : (involutionRep S (ω := ω)).Additive where
  map_add {_ _ f g} := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v =>
    Matrix.vecMul_add (mat f) (mat g) v))

/-- Over a field in which the order of the group is invertible the functor is full: a morphism
of representations has no entry between different degrees. -/
instance : (involutionRep S (ω := ω)).Full where
  map_surjective {X Y} T := by
    classical
    let L : (X.ι → k) →ₗ[k] (Y.ι → k) := T.hom.toLinearMap
    have hL : ∀ a v, L (involutionAction S X a v) = involutionAction S Y a (L v) := fun a v =>
      Rep.hom_comm_apply T a v
    refine ⟨ofMat (Matrix.of fun i j => L (Pi.single i 1) j) fun i j h => ?_,
      Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_))⟩
    · have hne : X.deg i * (Y.deg j)⁻¹ ≠ 1 := fun h1 => h (mul_inv_eq_one.1 h1)
      have hT : ∀ a, (S.χ (X.deg i * (Y.deg j)⁻¹) a : k) * L (Pi.single i 1) j =
          L (Pi.single i 1) j := fun a => by
        have h1 := congrFun (hL a (Pi.single i 1)) j
        have h2 : involutionAction S X a (Pi.single i 1) =
            (S.χ (X.deg i) a : k) • Pi.single i 1 := by
          funext l
          rw [involutionAction_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hl : l = i
          · subst hl; simp
          · simp [hl]
        rw [h2, map_smul, Pi.smul_apply, smul_eq_mul, involutionAction_apply] at h1
        rw [map_mul, MonoidHom.mul_apply, map_inv, MonoidHom.inv_apply, Units.val_mul,
          mul_comm (S.χ (X.deg i) a : k), mul_assoc, h1, Units.inv_mul_cancel_left]
      have h3 := Finset.sum_congr rfl (fun a (_ : a ∈ Finset.univ) => hT a)
      rw [← Finset.sum_mul, S.sum_eq_zero _ hne, zero_mul, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ] at h3
      exact (mul_eq_zero.1 h3.symm).resolve_left S.card_ne_zero
    · funext j
      have h : ∀ v : X.ι → k, ∑ i, v i * L (Pi.single i 1) j = L v j := fun v => by
        conv_rhs => rw [pi_eq_sum_univ' v, map_sum]
        simp [Finset.sum_apply]
      exact h v

instance : (involutionRep S (ω := ω)).Faithful where
  map_injective {X Y f g} h := hom_ext fun i j => by
    classical
    have h1 := congrFun (congrArg (fun T : (involutionRep S).obj X ⟶ (involutionRep S).obj Y =>
      T.hom (Pi.single i 1)) h) j
    simpa [involutionRep_map_apply, Pi.single_apply] using h1

omit [Fintype G] in
/-- An additive functor out of graded vector spaces of a finite group is right exact: every
cokernel there is split. -/
theorem preservesFiniteColimits_of_additive [Finite G] {D : Type*} [Category D] [Preadditive D]
    [HasZeroObject D] (Φ : VecG k ω ⥤ D) [Φ.Additive] : PreservesFiniteColimits Φ := by
  obtain ⟨_, -⟩ := IsLocallyFinite.abelian (k := k) (C := VecG k ω)
  have : ∀ {X Y : VecG k ω} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) Φ :=
    fun {X Y} f => ⟨fun {c} hc => by
      obtain ⟨g, hg⟩ := exists_comp_comp_eq_self f
      let π := Cofork.π c
      have hfπ : f ≫ π = 0 := CokernelCofork.condition c
      obtain ⟨s, hs⟩ := CokernelCofork.IsColimit.desc' hc (𝟙 Y - g ≫ f)
        (by rw [Preadditive.comp_sub, Category.comp_id, hg, sub_self])
      have hsπ : s ≫ π = 𝟙 _ := Cofork.IsColimit.hom_ext hc (by
        rw [reassoc_of% hs, Preadditive.sub_comp, Category.id_comp, Category.assoc, hfπ,
          comp_zero, sub_zero, Category.comp_id])
      refine ⟨(CokernelCofork.isColimitMapCoconeEquiv c Φ).symm
        (CokernelCofork.IsColimit.ofπ _ (by rw [← Functor.map_comp, hfπ, Functor.map_zero])
          (fun h _ => Φ.map s ≫ h)
          (fun h hh => ?_) (fun h hh m hm => ?_))⟩
      · rw [← Functor.map_comp_assoc, hs, Functor.map_sub, CategoryTheory.Functor.map_id, Functor.map_comp,
          Preadditive.sub_comp, Category.id_comp, Category.assoc, hh, comp_zero, sub_zero]
      · rw [← hm, ← Functor.map_comp_assoc, hsπ, CategoryTheory.Functor.map_id, Category.id_comp]⟩
  have : HasBinaryBiproducts (VecG k ω) := HasBinaryBiproducts.of_hasBinaryProducts
  exact Functor.preservesFiniteColimits_of_preservesCokernels _

/-- The functor is right exact. -/
theorem preservesFiniteColimits_involutionRep :
    PreservesFiniteColimits (involutionRep S (ω := ω)) :=
  preservesFiniteColimits_of_additive _

/-- The unit of the functor: the ground field is the space of the unit object. -/
noncomputable def involutionRepε :
    𝟙_ (Rep.{0} k G) ≅ (involutionRep S).obj (𝟙_ (VecG k ω)) :=
  Rep.mkIso (Representation.Equiv.mk (ρ := Representation.trivial k G k)
    (σ := involutionAction S (𝟙_ (VecG k ω))) (LinearEquiv.funUnique PUnit.{1} k k).symm
    fun a => LinearMap.ext fun c => funext fun u => by
      change c = (S.χ 1 a : k) * c
      simp)

/-- The tensor product of two coordinate spaces is the coordinate space of the pairs. -/
noncomputable def pairEquiv (X Y : VecG k ω) :
    (X.ι → k) ⊗[k] (Y.ι → k) ≃ₗ[k] (X.ι × Y.ι → k) :=
  ((Pi.basisFun k X.ι).tensorProduct (Pi.basisFun k Y.ι)).equivFun

omit [Fintype G] in
theorem pairEquiv_tmul (X Y : VecG k ω) (v : X.ι → k) (w : Y.ι → k) (p : X.ι × Y.ι) :
    pairEquiv X Y (v ⊗ₜ[k] w) p = v p.1 * w p.2 := by
  obtain ⟨i, j⟩ := p
  simp [pairEquiv, mul_comm]

/-- The tensor product of the spaces of two objects is the space of their tensor product. -/
noncomputable def involutionRepμ (X Y : VecG k ω) :
    (involutionRep S).obj X ⊗ (involutionRep S).obj Y ≅ (involutionRep S).obj (X ⊗ Y) :=
  Rep.mkIso (Representation.Equiv.mk
    (ρ := (involutionAction S X).tprod (involutionAction S Y)) (σ := involutionAction S (X ⊗ Y))
    (pairEquiv X Y)
    fun a => TensorProduct.ext' fun v w => funext fun (p : X.ι × Y.ι) => by
      change pairEquiv X Y (involutionAction S X a v ⊗ₜ[k] involutionAction S Y a w) p =
        (S.χ (X.deg p.1 * Y.deg p.2) a : k) * pairEquiv X Y (v ⊗ₜ[k] w) p
      simp [pairEquiv_tmul, involutionAction_apply]
      ring)

variable (h1 : ∀ a b c, ω.1 a b c = 1)

/-- The monoidal structure of the functor, for a trivial cocycle. -/
noncomputable def involutionRepCore : (involutionRep S (ω := ω)).CoreMonoidal where
  εIso := involutionRepε S
  μIso := involutionRepμ S
  μIso_hom_natural_left {X Y} f Z := Rep.hom_ext (Representation.IntertwiningMap.ext
    (TensorProduct.ext' fun (v : X.ι → k) (w : Z.ι → k) => funext fun (p : Y.ι × Z.ι) => by
      change pairEquiv Y Z (Matrix.vecMul v (mat f) ⊗ₜ[k] w) p =
        ∑ q : X.ι × Z.ι, pairEquiv X Z (v ⊗ₜ[k] w) q * mat (f ▷ Z) q p
      have hm : ∀ i j, mat (f ▷ Z) (i, j) p = if j = p.2 then mat f i p.1 else 0 :=
        fun i j => mat_whiskerRight f Z (i, j) p
      simp [pairEquiv_tmul, hm, Fintype.sum_prod_type, Matrix.vecMul, dotProduct, Finset.sum_mul,
        mul_right_comm]))
  μIso_hom_natural_right {X Y} Z f := Rep.hom_ext (Representation.IntertwiningMap.ext
    (TensorProduct.ext' fun (v : Z.ι → k) (w : X.ι → k) => funext fun (p : Z.ι × Y.ι) => by
      change pairEquiv Z Y (v ⊗ₜ[k] Matrix.vecMul w (mat f)) p =
        ∑ q : Z.ι × X.ι, pairEquiv Z X (v ⊗ₜ[k] w) q * mat (Z ◁ f) q p
      have hm : ∀ i j, mat (Z ◁ f) (i, j) p = if i = p.1 then mat f j p.2 else 0 :=
        fun i j => mat_whiskerLeft Z f (i, j) p
      simp [pairEquiv_tmul, hm, Fintype.sum_prod_type_right, Matrix.vecMul, dotProduct,
        Finset.mul_sum, mul_assoc]))
  associativity X Y Z := Rep.hom_ext (Representation.IntertwiningMap.ext
    (TensorProduct.ext_threefold fun (u : X.ι → k) (v : Y.ι → k) (w : Z.ι → k) =>
      funext fun (p : X.ι × Y.ι × Z.ι) => by
      change ∑ q : (X.ι × Y.ι) × Z.ι, pairEquiv (X ⊗ Y) Z (pairEquiv X Y (u ⊗ₜ[k] v) ⊗ₜ[k] w) q *
          mat (α_ X Y Z).hom q p =
        pairEquiv X (Y ⊗ Z) (u ⊗ₜ[k] pairEquiv Y Z (v ⊗ₜ[k] w)) p
      rw [Finset.sum_eq_single ((p.1, p.2.1), p.2.2)]
      · simp [pairEquiv_tmul, mat_associator_hom, h1, mul_assoc]
      · intro q _ hq
        rw [mat_associator_hom, if_neg, mul_zero]
        rintro rfl
        exact hq rfl
      · intro h
        exact absurd (Finset.mem_univ _) h))
  left_unitality X := Rep.hom_ext (Representation.IntertwiningMap.ext
    (TensorProduct.ext' fun (c : k) (v : X.ι → k) => funext fun (i : X.ι) => by
      change c * v i = ∑ q : PUnit × X.ι,
        pairEquiv (𝟙_ (VecG k ω)) X ((fun _ => c) ⊗ₜ[k] v) q * mat (λ_ X).hom q i
      simp [pairEquiv_tmul, mat_leftUnitor_hom, h1, Fintype.sum_prod_type]))
  right_unitality X := Rep.hom_ext (Representation.IntertwiningMap.ext
    (TensorProduct.ext' fun (v : X.ι → k) (c : k) => funext fun (i : X.ι) => by
      change c * v i = ∑ q : X.ι × PUnit,
        pairEquiv X (𝟙_ (VecG k ω)) (v ⊗ₜ[k] fun _ => c) q * mat (ρ_ X).hom q i
      simp [pairEquiv_tmul, mat_rightUnitor_hom, h1, Fintype.sum_prod_type, mul_comm c]))

/-- Two morphisms of representations agree if they do on the images of graded vector spaces:
every representation is spanned by the eigenvectors `∑ a, χ g a⁻¹ • a v`. -/
theorem hom_ext_involutionRep {M N : Rep.{0} k G} (a b : M ⟶ N)
    (h : ∀ (X : VecG k ω) (p : (involutionRep S).obj X ⟶ M), p ≫ a = p ≫ b) : a = b := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_))
  let w : G → M := fun g => ∑ s, (S.χ g s⁻¹ : k) • M.ρ s v
  have hw : ∀ g, a.hom (w g) = b.hom (w g) := fun g => by
    have hρ : ∀ t, M.ρ t (w g) = (S.χ g t : k) • w g := fun t => by
      simp only [w, map_sum, map_smul, InvolutionDatum.ρ_apply_ρ_apply, Finset.smul_sum, smul_smul]
      refine Fintype.sum_equiv (Equiv.mulLeft t) _ _ fun s => ?_
      simp [← Units.val_mul, ← map_mul, mul_comm t]
    let p : (involutionRep S).obj (single k ω g) ⟶ M :=
      Rep.ofHom ⟨(LinearMap.proj (R := k) (φ := fun _ : PUnit => k) PUnit.unit).smulRight (w g),
        fun t => LinearMap.ext fun f => by
          change ((S.χ g t : k) * f PUnit.unit) • w g = M.ρ t (f PUnit.unit • w g)
          rw [map_smul, hρ, smul_smul, mul_comm]⟩
    have hp := congrArg
      (fun T : (involutionRep S).obj (single k ω g) ⟶ N => T.hom fun _ => (1 : k)) (h _ p)
    change a.hom ((1 : k) • w g) = b.hom ((1 : k) • w g) at hp
    rwa [one_smul] at hp
  have hsum : ∑ g, w g = (Fintype.card G : k) • v := by
    simp only [w]
    rw [Finset.sum_comm, Finset.sum_eq_single 1]
    · simp [Nat.cast_smul_eq_nsmul]
    · intro s _ hs
      rw [← Finset.sum_smul, S.sum_eq_zero' _ (inv_ne_one.2 hs), zero_smul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have h2 := congrArg a.hom hsum
  have h3 := congrArg b.hom hsum
  rw [map_sum, map_smul] at h2 h3
  rw [Finset.sum_congr rfl fun g _ => hw g] at h2
  exact smul_right_injective _ S.card_ne_zero (h2.symm.trans h3)

omit [Fintype G] in
/-- The morphism out of a free representation sends a generator to the chosen vector. -/
theorem freeLift_hom_single {α : Type} (M : Rep.{0} k G) (v : α → M) (i : α) :
    (Rep.freeLift k G M v).hom (Finsupp.single i (MonoidAlgebra.single 1 1)) = v i := by
  change M.ρ.freeLift v _ = _
  rw [Representation.freeLift_single_single, map_one, one_smul]
  rfl

/-- The space of an object is a retract of a free representation, and so finitely presentable. -/
theorem isFinitelyPresentable_involutionRep (X : VecG k ω) :
    IsFinitelyPresentable.{0} ((involutionRep S).obj X) := by
  classical
  have := Cardinal.fact_isRegular_aleph0
  have hfree : IsFinitelyPresentable.{0} (Rep.free k G X.ι) := by
    rw [isFinitelyPresentable_iff_preservesFilteredColimits]
    have : IsFinitelyPresentable.{0} X.ι :=
      HasCardinalLT.isCardinalPresentable (hasCardinalLT_of_finite _ _ le_rfl)
    have e : forget₂ (Rep.{0} k G) (ModuleCat.{0} k) ⋙ forget (ModuleCat.{0} k) ⋙
        coyoneda.obj (Opposite.op X.ι) ≅ coyoneda.obj (Opposite.op (Rep.free k G X.ι)) :=
      NatIso.ofComponents (fun M => ((ConcreteCategory.homEquiv.trans (TypeCat.Fun.homEquiv _ _)).trans
        (Rep.freeLiftLEquiv k G X.ι M).toEquiv.symm).toIso)
        (fun {M N} f => by
          ext v
          refine Rep.free_ext k G _ _ _ fun i => ?_
          exact (freeLift_hom_single N _ i).trans
            (congrArg f.hom (freeLift_hom_single M _ i)).symm)
    exact ⟨fun J _ _ => preservesColimitsOfShape_of_natIso e⟩
  have : Invertible (Fintype.card G : k) := invertibleOfNonzero S.card_ne_zero
  let r : Rep.free k G X.ι ⟶ (involutionRep S).obj X :=
    Rep.freeLift k G _ fun i => (Pi.single i 1 : X.ι → k)
  let u : X.ι → Rep.free k G X.ι := fun i =>
    ∑ a, ((Fintype.card G : k)⁻¹ * (S.χ (X.deg i) a⁻¹ : k)) •
      (Rep.free k G X.ι).ρ a (Finsupp.single i (MonoidAlgebra.single 1 1))
  have hu : ∀ t i, (Rep.free k G X.ι).ρ t (u i) = (S.χ (X.deg i) t : k) • u i := fun t i => by
    simp only [u, map_sum, map_smul, Finset.smul_sum, smul_smul]
    refine Fintype.sum_equiv (Equiv.mulLeft t) _ _ fun s => ?_
    simp [map_mul, mul_comm t, mul_left_comm]
  let s : (involutionRep S).obj X ⟶ Rep.free k G X.ι :=
    Rep.ofHom ⟨Fintype.linearCombination k u, fun t => LinearMap.ext fun v => by
      change Fintype.linearCombination k u (involutionAction S X t v) =
        (Rep.free k G X.ι).ρ t (Fintype.linearCombination k u v)
      simp only [Fintype.linearCombination_apply, map_sum, map_smul, hu, smul_smul,
        involutionAction_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]⟩
  have hsr : s ≫ r = 𝟙 _ := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext ((Pi.basisFun k X.ι).ext fun i => ?_))
    funext j
    change r.hom (Fintype.linearCombination k u ((Pi.basisFun k X.ι) i)) j = _
    have hr : ∀ a, r.hom ((Rep.free k G X.ι).ρ a (Finsupp.single i (MonoidAlgebra.single 1 1))) =
        involutionAction S X a (Pi.single i 1) := fun a =>
      (Rep.hom_comm_apply r a _).trans
        (congrArg (((involutionRep S).obj X).ρ a) (freeLift_hom_single _ _ i))
    simp only [Pi.basisFun_apply, Fintype.linearCombination_apply_single, one_smul, u, map_sum,
      map_smul, hr]
    have key : (∑ a, ((Fintype.card G : k)⁻¹ * (S.χ (X.deg i) a⁻¹ : k)) *
        ((S.χ (X.deg i) a : k) * (Pi.single i 1 : X.ι → k) j)) = (Pi.single i 1 : X.ι → k) j := by
      simp [mul_assoc, S.card_ne_zero]
    refine Eq.trans ?_ key
    change (∑ a, ((Fintype.card G : k)⁻¹ * (S.χ (X.deg i) a⁻¹ : k)) •
      involutionAction S X a (Pi.single i 1)) j = _
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hj : j = i
    · subst hj; simp [involutionAction_apply]
    · simp [involutionAction_apply, hj]
  exact Retract.isCardinalPresentable ⟨s, r, hsr⟩ _

/-- The monoidal functor, for a trivial cocycle. -/
@[reducible]
noncomputable def involutionRepMonoidal : (involutionRep S (ω := ω)).Monoidal :=
  (involutionRepCore S h1).toMonoidal

theorem monoidal_μ_eq (X Y : VecG k ω) :
    letI := involutionRepMonoidal S h1
    Functor.LaxMonoidal.μ (involutionRep S) X Y = (involutionRepμ S X Y).hom :=
  rfl

variable (ζ : mulAbelianCocycles₃ G kˣ)

/-- For a trivial associator and the braiding scalars of the two involutions, the braiding of
the representations extends that of graded vector spaces along the functor. -/
theorem exists_braiding_involutionRep
    (h1 : ∀ a b c, (mulAbelianCocycles₃.toCocycle ζ).1 a b c = 1)
    (hc : ∀ g h, (ζ.1.2 g h : k) = (2 : k)⁻¹ * (1 + S.χ g S.z) +
      (2 : k)⁻¹ * (1 - S.χ g S.z) * S.χ h S.x) :
    letI := involutionRepMonoidal S h1
    ∃ _ : BraidedCategory (Rep.{0} k G), ∀ X Y : VecG k (mulAbelianCocycles₃.toCocycle ζ),
      Functor.LaxMonoidal.μ (involutionRep S) X Y ≫ (involutionRep S).map (β_ X Y).hom =
        (β_ ((involutionRep S).obj X) ((involutionRep S).obj Y)).hom ≫
          Functor.LaxMonoidal.μ (involutionRep S) Y X := by
  let := involutionRepMonoidal S h1
  refine ⟨S.braidedCategory, fun X Y => ?_⟩
  rw [monoidal_μ_eq, monoidal_μ_eq]
  refine Rep.hom_ext (Representation.IntertwiningMap.ext
    (TensorProduct.ext' fun (v : X.ι → k) (w : Y.ι → k) => funext fun (q : Y.ι × X.ι) => ?_))
  change ∑ p : X.ι × Y.ι, pairEquiv X Y (v ⊗ₜ[k] w) p * mat (β_ X Y).hom p q =
    (involutionRepμ S Y X).hom.hom ((S.braiding _ _).hom.hom (v ⊗ₜ[k] w)) q
  refine Eq.trans ?_ (congrFun (congrArg (involutionRepμ S Y X).hom.hom
    (S.braiding_hom_tmul ((involutionRep S).obj X) ((involutionRep S).obj Y) v w)) q).symm
  change _ = pairEquiv Y X ((2 : k)⁻¹ • (w ⊗ₜ[k] (v + involutionAction S X S.z v)) +
      (2 : k)⁻¹ • (involutionAction S Y S.x w ⊗ₜ[k] (v - involutionAction S X S.z v))) q
  rw [Finset.sum_eq_single (q.2, q.1)]
  · have hb : mat (β_ X Y).hom (q.2, q.1) q = (ζ.1.2 (X.deg q.2) (Y.deg q.1) : k) := if_pos rfl
    rw [hb, hc]
    simp [pairEquiv_tmul, involutionAction_apply]
    ring
  · intro p _ hp
    have hb : mat (β_ X Y).hom p q = 0 := if_neg fun h => hp (by rw [← h]; rfl)
    rw [hb, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end VecG

end TensorCat
