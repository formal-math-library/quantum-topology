/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/RepresentationTheory/Homological/FiniteCyclic.lean
  Copyright (c) 2025 Amelia Livingston. Authors: Amelia Livingston
-/
/-
Group homology from the resolution of length two of a presentation.
-/
import Canon.Lemmas.StableMappingClass.GroupHomology.FoxResolution

/-!
# Homology of a group with injective relation map

If the map from the relators to the generators of a presentation is injective on group rings,
the homology of the group vanishes above degree two (`StableMappingClass.Fox.isZero_of_le`).  If
moreover the relators are in the commutator subgroup of the free group, the second homology with
trivial coefficients is free on the relators (`StableMappingClass.Fox.secondHomologyEquiv`).
-/

universe u

open CategoryTheory Limits Finsupp Rep TensorProduct

noncomputable section

namespace StableMappingClass.Fox

variable (k : Type u) [CommRing k] {G : Type u} [Group G] {ι α : Type u} (x : ι → G)
  (r : α → FreeGroup ι) (hx : Function.Surjective (FreeGroup.lift x))
  (hker : (FreeGroup.lift x).ker = Subgroup.normalClosure (Set.range r))

open ZeroObject in
/-- The objects of the resolution: points, generators, relators, then zero. -/
def resX : ℕ → Rep k G
  | 0 => Rep.free k G PUnit.{u + 1}
  | 1 => Rep.free k G ι
  | 2 => Rep.free k G α
  | _ + 3 => 0

/-- The differentials of the resolution. -/
def resD : ∀ n : ℕ, resX k (G := G) (ι := ι) (α := α) (n + 1) ⟶
    resX k (G := G) (ι := ι) (α := α) n
  | 0 => d₁ k x
  | 1 => d₂ k x r
  | _ + 2 => 0

include hker in
/-- The squares of the differentials vanish. -/
theorem resD_comp : ∀ n, resD k x r (n + 1) ≫ resD k x r n = 0
  | 0 => d₂_d₁ x r hker
  | _ + 1 => zero_comp

/-- The complex `0 → k[G]^α → k[G]^ι → k[G] → 0`. -/
def resComplex : ChainComplex (Rep k G) ℕ :=
  ChainComplex.of (resX k (G := G) (ι := ι) (α := α)) (resD k x r) (resD_comp k x r hker)

/-- The differentials of the complex. -/
theorem resComplex_d (n : ℕ) : (resComplex k x r hker).d (n + 1) n = resD k x r n :=
  ChainComplex.of_d (resX k (G := G) (ι := ι) (α := α)) (resD k x r) n

/-- The augmentation kills the image of the generators. -/
theorem d₁_aug : d₁ k x ≫ (Rep.freeLift k G (Rep.trivial k G k) fun _ : PUnit.{u + 1} => (1 : k)) =
    0 := by
  refine free_ext k G _ _ _ fun i => ?_
  change (Representation.freeLift (Representation.trivial k G k) fun _ : PUnit.{u + 1} => (1 : k))
    ((d₁ k x).hom (gen i)) = 0
  rw [d₁_gen, map_sub, Representation.freeLift_single_single,
    Representation.freeLift_single_single]
  simp

/-- The augmentation of the complex. -/
def resπ : resComplex k x r hker ⟶ (ChainComplex.single₀ (Rep k G)).obj (Rep.trivial k G k) :=
  ((resComplex k x r hker).toSingle₀Equiv _).symm
    ⟨Rep.freeLift k G (Rep.trivial k G k) fun _ : PUnit.{u + 1} => (1 : k), by
      rw [resComplex_d]
      exact d₁_aug k x⟩

variable (hinj : Function.Injective (d₂ k x r).hom)

include hx hinj in
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The augmentation is a quasi-isomorphism. -/
theorem res_quasiIso : QuasiIso (resπ k x r hker) where
  quasiIsoAt m := by
    cases m with
    | zero =>
      simp only [resπ]
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ rfl rfl rfl]
      constructor
      · apply (forget₂ _ (ModuleCat k)).reflects_exact_of_faithful
        rw [ShortComplex.moduleCat_exact_iff]
        intro v hv
        obtain ⟨b, hb⟩ := exists_d₁_eq (k := k) x hx hv
        refine ⟨b, ?_⟩
        change ((resComplex k x r hker).d 1 0).hom b = v
        rw [resComplex_d]
        exact hb
      · rw [Rep.epi_iff_surjective]
        intro c
        refine ⟨single PUnit.unit (.single 1 c), ?_⟩
        refine (Representation.freeLift_single_single (Representation.trivial k G k) PUnit.unit 1 c
          fun _ => (1 : k)).trans ?_
        simp
    | succ m =>
      rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..),
          HomologicalComplex.exactAt_iff' _ (m + 2) (m + 1) m (by simp) (by simp)]
      match m with
      | 0 =>
        apply (forget₂ _ (ModuleCat k)).reflects_exact_of_faithful
        rw [ShortComplex.moduleCat_exact_iff]
        intro v hv
        change ((resComplex k x r hker).d 1 0).hom v = 0 at hv
        rw [resComplex_d] at hv
        obtain ⟨b, hb⟩ := exists_d₂_eq x r hx hker hv
        refine ⟨b, ?_⟩
        change ((resComplex k x r hker).d 2 1).hom b = v
        rw [resComplex_d]
        exact hb
      | 1 =>
        apply (forget₂ _ (ModuleCat k)).reflects_exact_of_faithful
        rw [ShortComplex.moduleCat_exact_iff]
        intro v hv
        change ((resComplex k x r hker).d 2 1).hom v = 0 at hv
        rw [resComplex_d] at hv
        refine ⟨0, ?_⟩
        change ((resComplex k x r hker).d 3 2).hom 0 = v
        rw [map_zero]
        exact hinj (by rw [map_zero]; exact hv.symm)
      | j + 2 => exact ShortComplex.exact_of_isZero_X₂ _ (isZero_zero _)

open ZeroObject in
/-- The free resolution of length two. -/
def resolution : ProjectiveResolution (Rep.trivial k G k) where
  complex := resComplex k x r hker
  projective n := match n with
    | 0 => Rep.free_projective.{u, u} (k := k) (G := G) (α := PUnit.{u + 1})
    | 1 => Rep.free_projective.{u, u} (k := k) (G := G) (α := ι)
    | 2 => Rep.free_projective.{u, u} (k := k) (G := G) (α := α)
    | _ + 3 => inferInstanceAs <| Projective (0 : Rep k G)
  π := resπ k x r hker
  quasiIso := res_quasiIso k x r hx hker hinj

include hx hker hinj in
open Classical in
open ZeroObject in
/-- **The homology vanishes above degree two.** -/
theorem isZero_of_le (A : Rep k G) {n : ℕ} (hn : 3 ≤ n) : IsZero (groupHomology A n) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
  refine IsZero.of_iso ?_ (groupHomologyIso A (j + 3) (resolution k x r hx hker hinj))
  refine HomologicalComplex.ExactAt.isZero_homology (HomologicalComplex.ExactAt.of_isZero ?_)
  change IsZero (((Rep.coinvariantsTensor k G).obj A).obj
    (resX k (G := G) (ι := ι) (α := α) (j + 3)))
  exact Functor.map_isZero _ (isZero_zero (Rep k G))

/-- A word in the commutator subgroup has derivative zero after passing to coinvariants with
trivial coefficients. -/
theorem mk_deriv_eq_zero (a : k) {w : FreeGroup ι} (hw : w ∈ commutator (FreeGroup ι)) :
    Representation.Coinvariants.mk
      ((Representation.trivial k G k).tprod (Representation.free k G ι))
      (a ⊗ₜ deriv (A := Rep.free k G ι) x (fun i => gen i) w) = 0 := by
  let ψ : FreeGroup ι →* Multiplicative (Representation.Coinvariants
      ((Representation.trivial k G k).tprod (Representation.free k G ι))) :=
    MonoidHom.mk' (fun w => Multiplicative.ofAdd (Representation.Coinvariants.mk _
      (a ⊗ₜ deriv (A := Rep.free k G ι) x (fun i => gen i) w))) fun v w => by
        rw [← ofAdd_add, deriv_mul, tmul_add, map_add]
        congr 2
        refine (Representation.Coinvariants.mk_eq_iff _).2 ?_
        refine Representation.Coinvariants.mem_ker_of_eq (FreeGroup.lift x v)
          (a ⊗ₜ deriv (A := Rep.free k G ι) x (fun i => gen i) w) _ ?_
        simp
  have h : ψ w = 1 := Abelianization.commutator_subset_ker ψ hw
  exact congrArg Multiplicative.toAdd h

include hx hker hinj in
open Classical in
open ZeroObject in
/-- **The second homology with trivial coefficients is free on relators among the
commutators.** -/
def secondHomologyEquiv (hcomm : ∀ a, r a ∈ commutator (FreeGroup ι)) :
    groupHomology (Rep.trivial k G k) 2 ≃ₗ[k] (α →₀ k) :=
  let K := (resolution k x r hx hker hinj).complex.coinvariantsTensorObj (Rep.trivial k G k)
  have h3 : K.d 3 2 = 0 := by
    change (((Rep.coinvariantsTensor k G).obj _).map ((resComplex k x r hker).d 3 2)) = 0
    rw [resComplex_d]
    exact Functor.map_zero _ _ _
  have h2 : K.d 2 1 = 0 := by
    change (((Rep.coinvariantsTensor k G).obj _).map ((resComplex k x r hker).d 2 1)) = 0
    rw [resComplex_d]
    refine ModuleCat.hom_ext (Representation.Coinvariants.hom_ext (TensorProduct.ext'
      fun a v => ?_))
    change Representation.Coinvariants.mk
      ((Representation.trivial k G k).tprod (Representation.free k G ι))
      (a ⊗ₜ (d₂ k x r).hom v) = 0
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u w hu hw =>
      exact (congrArg _ ((congrArg _ (map_add _ u w)).trans (tmul_add _ _ _))).trans
        ((map_add _ _ _).trans (by rw [hu, hw, add_zero]))
    | single b c =>
      induction c using MonoidAlgebra.induction_linear with
      | zero => simp
      | add u w hu hw =>
        rw [single_add]
        exact (congrArg _ ((congrArg _ (map_add _ _ _)).trans (tmul_add _ _ _))).trans
          ((map_add _ _ _).trans (by rw [hu, hw, add_zero]))
      | single g c =>
        rw [d₂, freeLift_single, tmul_smul, map_smul]
        have hm : Representation.Coinvariants.mk
            ((Representation.trivial k G k).tprod (Representation.free k G ι))
            (a ⊗ₜ (Representation.free k G ι) g
              (deriv (A := Rep.free k G ι) x (fun i => gen i) (r b))) = 0 := by
          refine Eq.trans ?_ (mk_deriv_eq_zero k x a (hcomm b))
          refine (Representation.Coinvariants.mk_eq_iff _).2 ?_
          refine Representation.Coinvariants.mem_ker_of_eq g
            (a ⊗ₜ deriv (A := Rep.free k G ι) x (fun i => gen i) (r b)) _ ?_
          simp
        rw [hm, smul_zero]
  ((groupHomologyIso (Rep.trivial k G k) 2 (resolution k x r hx hker hinj)) ≪≫
    (K.isoHomologyπ 3 2 (by simp) h3).symm ≪≫
    K.iCyclesIso 2 1 (by simp) h2).toLinearEquiv ≪≫ₗ
      Rep.coinvariantsTensorFreeLEquiv (Rep.trivial k G k) α

end StableMappingClass.Fox
