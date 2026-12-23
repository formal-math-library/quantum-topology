/-
Dual surgery systems of two manifolds with isometric forms.
-/
import Canon.Lemmas.SimplyConnectedFour.Proofs.Isometry.Realisation
import Canon.Lemmas.SimplyConnectedFour.Proofs.Isometry.SurgeryClasses
import Mathlib.LinearAlgebra.Pi

/-!
# Dual surgery systems

Two simply connected closed four-manifolds with isometric forms are surgeries of one manifold on
two families of spheres whose classes pair to the identity matrix: both are stabilised, and the
isometry carrying each first half of a pair of the one to the second half of that of the other is
induced by a diffeomorphism.

## Main results

* `IntegralForm.IsSystem.exists_splitEquiv`: a lattice split along a system.
* `SimplyConnectedFour.exists_zsmul_of_generators`: generators of the classes of the sphere.
* `SimplyConnectedFour.exists_dualSystems`: the two surgeries.
-/

open Set Function Manifold
open HandleCalculus HandleCalculus.Wall
open BordismB (IsStabilisation)
open IntegralForm
open scoped Manifold ContDiff

noncomputable section

/-- The two-sphere. -/
private abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

namespace IntegralForm

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] {B : LinearMap.BilinForm ℤ V}
  {B₀ : LinearMap.BilinForm ℤ W} {n : ℕ} {a b : Fin n → V}

/-- **A lattice split along a system**: if a map carries the orthogonal of the system
isometrically onto another lattice, the lattice is that one and the coordinates on the system. -/
theorem IsSystem.exists_splitEquiv {L : Submodule ℤ V} (hs : IsSystem B L a b) (hB : B.IsSymm)
    (hU : Bijective fun x => B x) (r : V →ₗ[ℤ] W)
    (hiso : ∀ z ∈ perp B (range a ∪ range b), ∀ z' ∈ perp B (range a ∪ range b),
      B₀ (r z) (r z') = B z z')
    (hsurj : ∀ x, ∃ z ∈ perp B (range a ∪ range b), r z = x) :
    ∃ E : V ≃ₗ[ℤ] W × (Fin n → ℤ) × (Fin n → ℤ),
      (∀ z z', B z z' = B₀ (E z).1 (E z').1 +
        ∑ i, ((E z).2.1 i * (E z').2.2 i + (E z).2.2 i * (E z').2.1 i)) ∧
      (∀ i, E (a i) = (0, 0, Pi.single i 1)) ∧ ∀ i, E (b i) = (0, Pi.single i 1, 0) := by
  classical
  let F : V →ₗ[ℤ] W × (Fin n → ℤ) × (Fin n → ℤ) :=
    (r ∘ₗ (LinearMap.id - alongSystem B a b)).prod
      ((LinearMap.pi fun i => B.flip (a i)).prod (LinearMap.pi fun i => B.flip (b i)))
  have hform : ∀ z z', B z z' = B₀ (F z).1 (F z').1 +
      ∑ i, ((F z).2.1 i * (F z').2.2 i + (F z).2.2 i * (F z').2.1 i) := by
    intro z z'
    show _ = B₀ (r (z - alongSystem B a b z)) (r (z' - alongSystem B a b z')) +
      ∑ i, (B z (a i) * B z' (b i) + B z (b i) * B z' (a i))
    rw [hiso _ (hs.sub_alongSystem_mem hB z) _ (hs.sub_alongSystem_mem hB z')]
    have h₁ : B (alongSystem B a b z) (z' - alongSystem B a b z') = 0 := by
      rw [alongSystem_apply z, map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have h := mem_perp_system.1 (hs.sub_alongSystem_mem hB z') i
      rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, hB.eq (a i), hB.eq (b i), h.1, h.2]
      simp
    have h₂ : B z (alongSystem B a b z') =
        ∑ i, (B z (a i) * B z' (b i) + B z (b i) * B z' (a i)) := by
      rw [alongSystem_apply z', map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [mul_comm]
    simp only [map_sub, LinearMap.sub_apply] at h₁ ⊢
    linarith
  have hval : ∀ i, F (a i) = (0, 0, Pi.single i 1) ∧ F (b i) = (0, Pi.single i 1, 0) := by
    intro i
    have hal : ∀ z, z = a i ∨ z = b i → alongSystem B a b z = z := by
      intro z hz
      rw [alongSystem_apply, Finset.sum_eq_single i]
      · rcases hz with rfl | rfl <;>
          simp [(hs.pair i).left, (hs.pair i).right, (hs.pair i).pairing,
            ((hs.pair i).symm hB).pairing]
      · intro j _ hji
        rcases hz with rfl | rfl <;> simp [hs.orth i j hji.symm]
      · simp
    constructor <;> refine Prod.ext ?_ (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
    · simp [F, hal (a i) (Or.inl rfl)]
    · rcases eq_or_ne i j with rfl | hne
      · simp [F, (hs.pair i).left]
      · simp [F, hs.orth i j hne]
    · rcases eq_or_ne i j with rfl | hne
      · simp [F, (hs.pair i).pairing]
      · simp [F, hs.orth i j hne, hne.symm]
    · simp [F, hal (b i) (Or.inr rfl)]
    · rcases eq_or_ne i j with rfl | hne
      · simp [F, ((hs.pair i).symm hB).pairing]
      · simp [F, hs.orth i j hne, hne.symm]
    · rcases eq_or_ne i j with rfl | hne
      · simp [F, (hs.pair i).right]
      · simp [F, hs.orth i j hne]
  have hbij : Bijective F := by
    refine ⟨(injective_iff_map_eq_zero F).2 fun z hz => eq_zero_of_forall hU fun y => ?_,
      fun ⟨x, p, q⟩ => ?_⟩
    · rw [hform, hz]
      simp
    · obtain ⟨z, hz, rfl⟩ := hsurj x
      have hz0 : alongSystem B a b z = 0 := by
        simp [alongSystem_apply, (mem_perp_system.1 hz _).1, (mem_perp_system.1 hz _).2]
      refine ⟨z + ∑ i, (q i • a i + p i • b i), ?_⟩
      simp only [map_add, map_sum, map_smul, (hval _).1, (hval _).2]
      refine Prod.ext ?_ (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
      · simp [F, hz0, Prod.fst_sum]
      · simp [F, (mem_perp_system.1 hz j).1, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply,
          Pi.single_apply]
      · simp [F, (mem_perp_system.1 hz j).2, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply,
          Pi.single_apply]
  exact ⟨LinearEquiv.ofBijective F hbij, hform, fun i => (hval i).1, fun i => (hval i).2⟩

end IntegralForm

namespace SimplyConnectedFour

variable {X Y : ClosedFour}

/-- Two generators of the second homology of the sphere differ by a sign. -/
theorem exists_zsmul_of_generators {γ δ : H₂ S2} (hγ : ∀ y, ∃ k : ℤ, y = k • γ)
    (hδ : ∀ y, ∃ k : ℤ, y = k • δ) : ∃ k : ℤ, k * k = 1 ∧ δ = k • γ := by
  obtain ⟨k, rfl⟩ := hγ δ
  obtain ⟨l, hl⟩ := hδ γ
  have hkk : k * k = 1 := by
    obtain ⟨f⟩ := AlgebraicTopology.nonempty_singularHomology_sphere_linearEquiv
      (M := ModuleCat.of ℤ (ULift.{0} ℤ)) (d := 2) two_ne_zero
    let ε : H₂ S2 ≃ₗ[ℤ] ℤ := f.trans ULift.moduleEquiv
    obtain ⟨m, hm⟩ := hγ (ε.symm 1)
    have h₁ := congrArg ε hm
    have h₂ := congrArg ε hl
    simp [map_zsmul] at h₁ h₂
    have hne : ε γ ≠ 0 := fun h0 => by simp [h0] at h₁
    have : l * k = 1 := mul_right_cancel₀ hne (by linear_combination -h₂)
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (mul_comm l k ▸ this : k * l = 1) with h3 | h3 <;>
      simp [h3]
  exact ⟨k, hkk, rfl⟩

/-- **Dual surgery systems.**  Two simply connected closed four-manifolds with isometric forms are
the surgeries of one manifold on two families of spheres with dual classes. -/
theorem exists_dualSystems [SimplyConnectedSpace X.carrier] [SimplyConnectedSpace Y.carrier]
    {P : LinearMap.BilinForm ℤ (H₂ X.carrier)} (hP : IsHomologyIntersectionForm X.orientation P)
    {Q : LinearMap.BilinForm ℤ (H₂ Y.carrier)} (hQ : IsHomologyIntersectionForm Y.orientation Q)
    (g : H₂ X.carrier ≃ₗ[ℤ] H₂ Y.carrier) (hg : ∀ x y, Q (g x) (g y) = P x y) :
    ∃ (n : ℕ) (M : ClosedFour) (U : Fin n → CircleModel → X.carrier)
      (G : Fin n → SphereModel → M.carrier) (K : X.carrier → M.carrier)
      (U' : Fin n → CircleModel → Y.carrier) (G' : Fin n → SphereModel → M.carrier)
      (K' : Y.carrier → M.carrier) (h : IsSurgerySystem X M U G K)
      (h' : IsSurgerySystem Y M U' G' K'),
      ∀ R : LinearMap.BilinForm ℤ (H₂ M.carrier), IsHomologyIntersectionForm M.orientation R →
        ∀ γ : H₂ S2, (∀ y, ∃ k : ℤ, y = k • γ) → HaveDualClasses R γ h.sphereTube h'.sphereTube := by
  obtain ⟨n, hn⟩ := exists_bound_diffeomorph_of_stablyDiffeomorphic
    (isStablyDiffeomorphic_of_formsIsometric ⟨P, Q, g, hP, hQ, form_injective hP, hg⟩)
  obtain ⟨x, hx⟩ := exists_isInteriorPoint X
  obtain ⟨X', hX', -⟩ := exists_stabilisation hx n
  obtain ⟨y, hy⟩ := exists_isInteriorPoint Y
  obtain ⟨Y', hY', -⟩ := exists_stabilisation hy n
  have := simplyConnectedSpace_stabilisation hX'
  have := simplyConnectedSpace_stabilisation hY'
  obtain ⟨R, hR, -⟩ := existsUnique_form X'.orientation
  obtain ⟨R', hR', -⟩ := existsUnique_form Y'.orientation
  obtain ⟨γ, hγ⟩ := exists_sphereGenerator
  obtain ⟨U, G, K, hK, b, r, hab, hiso, hsurj⟩ := exists_surgerySystem_classes hγ hP hX' hR
  obtain ⟨U', G', K', hK', b', r', hab', hiso', hsurj'⟩ := exists_surgerySystem_classes hγ hQ hY' hR'
  obtain ⟨E, hE, hEa, -⟩ := hab.exists_splitEquiv (classesForm_isSymm hR) (classesForm_bijective hR)
    r hiso hsurj
  obtain ⟨E', hE', -, hEb'⟩ := hab'.exists_splitEquiv (classesForm_isSymm hR')
    (classesForm_bijective hR') r' hiso' hsurj'
  let g₀ : Classes X ≃ₗ[ℤ] Classes Y :=
    ((classesEquiv X).symm.trans (g.toAddEquiv.trans (classesEquiv Y))).toIntLinearEquiv
  have hg₀ : ∀ x y, classesForm Q (g₀ x) (g₀ y) = classesForm P x y := fun x y => by
    obtain ⟨x, rfl⟩ := (classesEquiv X).surjective x
    obtain ⟨y, rfl⟩ := (classesEquiv X).surjective y
    simp [g₀, hg]
  let T : Classes X' ≃ₗ[ℤ] Classes Y' :=
    E.trans ((g₀.prodCongr (LinearEquiv.prodComm ℤ _ _)).trans E'.symm)
  have hT : ∀ z z', classesForm R' (T z) (T z') = classesForm R z z' := fun z z' => by
    rw [hE', hE]
    simp only [T, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.prodCongr_apply, LinearEquiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, hg₀]
    congr 1
    exact Finset.sum_congr rfl fun i _ => add_comm _ _
  have hTa : ∀ i, T (classesEquiv X' (coreClass γ (hK.sphereTube i))) = b' i := fun i => by
    rw [← E'.symm_apply_apply (b' i), hEb']
    simp [T, hEa]
  let T' : H₂ X'.carrier ≃ₗ[ℤ] H₂ Y'.carrier :=
    ((classesEquiv X').trans (T.toAddEquiv.trans (classesEquiv Y').symm)).toIntLinearEquiv
  have hT' : ∀ z, classesEquiv Y' (T' z) = T (classesEquiv X' z) := fun z => by simp [T']
  obtain ⟨φ, hφ, hφT⟩ := hn n le_rfl hX' hY' hR hR' T' fun z z' => by
    rw [← classesForm_apply (Q := R') (T' z), hT', hT', hT, classesForm_apply]
  have hM := hK.map φ hφ (fun x => x.elim) (fun x => x.elim)
  refine ⟨n, Y', U, _, _, U', G', K', hM, hK', fun R₁ hR₁ δ hδ i j => ?_⟩
  obtain rfl : R₁ = R' := (existsUnique_form Y'.orientation).unique hR₁ hR'
  have hi : classesEquiv Y' (coreClass γ (hM.sphereTube i)) = b' i := by
    rw [← push₂_coreClass γ (hK.sphereTube i) (hM.sphereTube i)
      (⟨φ, φ.continuous⟩ : C(X'.carrier, Y'.carrier)) fun _ => rfl, hφT, hT', hTa]
  obtain ⟨k, hkk, rfl⟩ := exists_zsmul_of_generators hγ hδ
  show R₁ (push₂ (coreMap (hM.sphereTube i)) (k • γ))
    (push₂ (coreMap (hK'.sphereTube j)) (k • γ)) = _
  rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul, LinearMap.smul_apply, smul_smul, hkk, one_smul]
  show R₁ (coreClass γ (hM.sphereTube i)) (coreClass γ (hK'.sphereTube j)) = _
  rw [← classesForm_apply (Q := R₁), hi]
  split_ifs with hij
  · subst hij
    exact ((hab'.pair i).symm (classesForm_isSymm hR₁)).pairing
  · exact (hab'.orth i j hij).2.2.1

end SimplyConnectedFour
