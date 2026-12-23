/-
A self-dual odd simple object of the Drinfeld centre.
-/
import Canon.Lemmas.ModularExtension.ChargedTruncation.FermionParity
import Canon.Lemmas.ModularExtension.ChargedTruncation.HalfBraidingFunctions
import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.Lemmas.TensorCat.InvertibleSimple
import Canon.Lemmas.TensorCat.SimpleDual
import Canon.Lemmas.TensorCat.SlightlyDegenerate

/-!
# A self-dual odd simple object of the Drinfeld centre

Duality acts on the functions on simple classes as on the simple objects of the Drinfeld centre
that represent them. When `f` is never the factor between a simple object and its dual, duality
has non-zero trace on the functions odd under `f`, so one of the odd simple objects is self-dual.

* `HigherFusion.exists_selfDual_odd`: such an object.
* `HigherFusion.exists_selfDual_charged`: in a slightly degenerate category such an object for
  the transparent fermion.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

noncomputable section

universe v u

namespace HigherFusion

/-- An endomorphism of a product without diagonal blocks has trace zero. -/
theorem trace_eq_zero_of_single {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    [∀ i, FiniteDimensional K (M i)] (T : (∀ i, M i) →ₗ[K] (∀ i, M i))
    (h : ∀ i x, T (Pi.single i x) i = 0) : LinearMap.trace K _ T = 0 := by
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basis fun i => Module.finBasis K (M i)) T,
    Matrix.trace]
  refine Finset.sum_eq_zero fun ⟨i, a⟩ _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basis_apply, Pi.basis_repr, h]
  simp

/-- If `e` never sends a point to `δ` of it and some point is fixed by `δ`, the difference of the
compositions with `δ` and with `e` has non-zero trace. -/
theorem trace_funLeft_sub_ne_zero {B : Type*} [Fintype B] [DecidableEq B] (δ e : B → B)
    (he : ∀ b, e b ≠ b) {u : B} (hu : δ u = u) :
    LinearMap.trace ℂ (B → ℂ) (LinearMap.funLeft ℂ ℂ δ - LinearMap.funLeft ℂ ℂ e) ≠ 0 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ B), Matrix.trace]
  have h : ∀ b, Matrix.diag (LinearMap.toMatrix (Pi.basisFun ℂ B) (Pi.basisFun ℂ B)
      (LinearMap.funLeft ℂ ℂ δ - LinearMap.funLeft ℂ ℂ e)) b = if δ b = b then 1 else 0 := by
    intro b
    simp [LinearMap.funLeft_apply, Pi.single_apply, he b]
  simp only [h, Finset.sum_boole, ne_eq, Nat.cast_eq_zero, Finset.card_eq_zero]
  exact Finset.nonempty_iff_ne_empty.1 ⟨u, by simp [hu]⟩

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [IsFusion ℂ C]
  [RightRigidCategory (DrinfeldCenter C)]

/-- Let `f` square to the unit, have double braiding `±1` with the simple objects of the
Drinfeld centre, and let no simple object have dual `f` times itself. Then a simple object of the
centre isomorphic to its dual has double braiding `-1` with `f`. -/
theorem exists_selfDual_odd {f : C} (hff : Nonempty (f ⊗ f ≅ 𝟙_ C))
    (hne : ∀ (b b' : C) [Simple b] [ExactPairing b b'], ¬ Nonempty (b' ≅ f ⊗ b))
    (hsign : ∀ (w : DrinfeldCenter C), Simple w →
      (β_ ((DrinfeldCenter.ofBraided C).obj f) w).hom ≫
          (β_ w ((DrinfeldCenter.ofBraided C).obj f)).hom = 𝟙 _ ∨
        (β_ ((DrinfeldCenter.ofBraided C).obj f) w).hom ≫
          (β_ w ((DrinfeldCenter.ofBraided C).obj f)).hom = -𝟙 _) :
    ∃ w : DrinfeldCenter C, Simple w ∧
      (β_ ((DrinfeldCenter.ofBraided C).obj f) w).hom ≫
          (β_ w ((DrinfeldCenter.ofBraided C).obj f)).hom = -𝟙 _ ∧
        Nonempty ((wᘁ : DrinfeldCenter C) ≅ w) := by
  classical
  have hZ : IsFusion ℂ (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion_of_charZero ℂ
  let _ := IsLocallyFinite.toAbelian ℂ (DrinfeldCenter C)
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  obtain ⟨t⟩ := hff
  have hfs : ∀ b : SimpleClass C, Simple (f ⊗ b.out) := fun b =>
    IsInvertible.simple_tensor_left ℂ (IsInvertible.of_tensorIso t t) b.out
  let φ : SimpleClass C → SimpleClass C := fun b =>
    have := hfs b; SimpleClass.mk (f ⊗ b.out)
  have hφ : ∀ b, Nonempty (f ⊗ b.out ≅ (φ b).out) := fun b => by
    have := hfs b
    exact ⟨(SimpleClass.nonempty_out_mk_iso (f ⊗ b.out)).some.symm⟩
  let δ : SimpleClass C → SimpleClass C := SimpleClass.dual ℂ
  have hδφ : ∀ b, φ (δ b) ≠ b := fun b h => by
    obtain ⟨q⟩ := SimpleClass.nonempty_exactPairing_out_dual ℂ b
    obtain ⟨e⟩ := hφ (δ b)
    rw [h] at e
    exact hne b.out (δ b).out ⟨(λ_ _).symm ≪≫ whiskerRightIso t.symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso f e⟩
  obtain ⟨n, w, i, hw, hL, huniv⟩ := exists_bijective_halfBraidingScalar (C := C)
  have : ∀ j, FiniteDimensional ℂ ((DrinfeldCenter.forget C).obj (w j) ⟶ 𝟙_ C) := fun j =>
    IsLocallyFinite.finite_hom (k := ℂ) _ _
  let L : (∀ j, (DrinfeldCenter.forget C).obj (w j) ⟶ 𝟙_ C) ≃ₗ[ℂ] (SimpleClass C → ℂ) :=
    LinearEquiv.ofBijective
    { toFun := fun p b => ∑ j, halfBraidingScalar (w j) (i j) (p j) b
      map_add' := fun p p' => funext fun b => by
        simp [halfBraidingScalar_add_right, Finset.sum_add_distrib]
      map_smul' := fun z p => funext fun b => by
        simp [halfBraidingScalar_smul_right, Finset.mul_sum] } hL
  let T : (SimpleClass C → ℂ) →ₗ[ℂ] (SimpleClass C → ℂ) :=
    LinearMap.funLeft ℂ ℂ δ - LinearMap.funLeft ℂ ℂ (φ ∘ δ)
  by_contra hno
  refine trace_funLeft_sub_ne_zero δ (φ ∘ δ) hδφ (SimpleClass.dual_unit ℂ (C := C)) ?_
  rw [← LinearMap.trace_conj' T L.symm]
  refine trace_eq_zero_of_single (M := fun j => (DrinfeldCenter.forget C).obj (w j) ⟶ 𝟙_ C) _
    fun j x => ?_
  have := hw j
  have hx : ∀ b, L (Pi.single j x) b = halfBraidingScalar (w j) (i j) x b := fun b => by
    refine (Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun l _ hl => ?_).trans
      (by rw [Pi.single_eq_same])
    rw [Pi.single_eq_of_ne hl, ← zero_smul ℂ (0 : (DrinfeldCenter.forget C).obj (w l) ⟶ 𝟙_ C),
      halfBraidingScalar_smul_right, zero_mul]
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm]
  rcases hsign (w j) inferInstance with h | h
  · have : T (L (Pi.single j x)) = 0 := funext fun b => by
      have hs := h.trans (one_smul ℂ (𝟙 _)).symm
      change L (Pi.single j x) (δ b) - L (Pi.single j x) (φ (δ b)) = 0
      rw [hx, hx, halfBraidingScalar_fermion _ _ hs (hφ (δ b)).some, one_mul, sub_self]
    rw [this, map_zero]
    rfl
  · let T₁ := (DrinfeldCenter.forget C).obj (w j)
    let T₂ := (DrinfeldCenter.forget C).obj (w j)ᘁ
    let _ : ExactPairing T₁ T₂ := CenterInduction.forgetPairing (w j) (w j)ᘁ
    let q : T₂ ⟶ 𝟙_ C := (ρ_ _).inv ≫ T₂ ◁ i j ≫ ε_ T₁ T₂
    obtain ⟨r, hr⟩ := huniv (w j)ᘁ (η_ T₁ T₂ ≫ x ▷ T₂ ≫ (λ_ _).hom)
    have : T (L (Pi.single j x)) =
        L (fun l => (2 : ℂ) • ((DrinfeldCenter.forget C).map (r l) ≫ q)) := funext fun b => by
      have hs := h.trans (neg_one_smul ℂ (𝟙 _)).symm
      change L (Pi.single j x) (δ b) - L (Pi.single j x) (φ (δ b)) =
        ∑ l, halfBraidingScalar (w l) (i l) _ b
      rw [hx, hx, halfBraidingScalar_fermion _ _ hs (hφ (δ b)).some]
      simp only [halfBraidingScalar_smul_right, ← halfBraidingScalar_map, ← Finset.mul_sum]
      have hd := halfBraidingScalar_dual (i j) x (w j)ᘁ (δ b)
      simp only [δ, SimpleClass.dual_dual] at hd
      rw [← hd]
      let S : (𝟙_ C ⟶ (DrinfeldCenter.forget C).obj (w j)ᘁ) →+ ℂ := AddMonoidHom.mk'
        (fun i' => halfBraidingScalar (w j)ᘁ i' q b)
        fun i' i'' => halfBraidingScalar_add_left i' q i'' b
      change S _ - (-1) * S _ = 2 * ∑ l, S (i l ≫ (DrinfeldCenter.forget C).map (r l))
      rw [← map_sum, ← hr]
      ring
    rw [this, L.symm_apply_apply]
    have h0 : r j = 0 := by
      by_contra hr0
      have : Simple (w j)ᘁ := IsMultitensor.simple_of_exactPairing ℂ (w j) (w j)ᘁ
      have : IsIso (r j) := isIso_of_hom_simple hr0
      exact hno ⟨w j, inferInstance, h, ⟨(asIso (r j)).symm⟩⟩
    simp [h0]

/-- In a slightly degenerate braided fusion category the Drinfeld centre has a self-dual simple
object with double braiding `-1` with the transparent fermion. -/
theorem exists_selfDual_charged (hC : IsSlightlyDegenerate ℂ C) :
    ∃ (f : C) (w : DrinfeldCenter C), mugerCenter C f ∧ Simple f ∧
      (β_ f f).hom = -𝟙 (f ⊗ f) ∧ Nonempty (f ⊗ f ≅ 𝟙_ C) ∧
      (∀ c : C, mugerCenter C c → Simple c → Nonempty (c ≅ 𝟙_ C) ∨ Nonempty (c ≅ f)) ∧
      Simple w ∧
      (β_ ((DrinfeldCenter.ofBraided C).obj f) w).hom ≫
          (β_ w ((DrinfeldCenter.ofBraided C).obj f)).hom = -𝟙 _ ∧
        Nonempty ((wᘁ : DrinfeldCenter C) ≅ w) := by
  obtain ⟨f, hf, hfs, hβ, ⟨t⟩, -, hcl⟩ := hC.exists_simple_fermion
  have hZ : IsFusion ℂ (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion_of_charZero ℂ
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := DrinfeldCenter C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := DrinfeldCenter C)
  let F := DrinfeldCenter.ofBraided C
  obtain ⟨w, hw, hm, hd⟩ := exists_selfDual_odd ⟨t⟩
    (fun b b' _ _ => not_nonempty_rightDual_iso_tensor (k := ℂ) two_ne_zero t hβ hf b b')
    fun w hw => doubleBraiding_eq_id_or_eq_neg_id ℂ
      (Functor.Monoidal.μIso F f f ≪≫ F.mapIso t ≪≫ (Functor.Monoidal.εIso F).symm)
  exact ⟨f, w, hf, hfs, hβ, ⟨t⟩, hcl, hw, hm, hd⟩

end HigherFusion

end
