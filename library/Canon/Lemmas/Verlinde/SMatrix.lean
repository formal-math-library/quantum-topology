/-
The S-matrix of the category of a quantum group by the characters of the Verlinde ring.
-/
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.ReshetikhinTuraev.Tilting.LevelQuotient
import Canon.Lemmas.Tilting.Character.Alcove
import Canon.Lemmas.Tilting.LowRank.FrobeniusPerron
import Canon.Lemmas.Tilting.LowRank.Twist
import Canon.Lemmas.Tilting.Modular.DoubleBraidingTrace
import Canon.Lemmas.Tilting.Modular.Transparent
import Canon.Lemmas.Tilting.Ribbon.QuantumGroup
import Canon.Lemmas.TensorCat.Premodular
import Canon.Lemmas.Verlinde.KacPeterson

/-!
# The S-matrix of the category of a quantum group and the Verlinde ring

Let `C` be the Cartan datum of a simple Lie algebra, `k` a level and `q = exp(πi/(m (k + h^∨)))`.
The `S`-matrix of the category of the quantum group at `q`, for the ribbon structure of the
R-matrix, has at two weights `x`, `σ` of level `k` the entry `d σ * χ_x (t_σ)`, the quantum
dimension of `σ` times the value at `σ` of the class `V_x` of the Verlinde ring.  The twist at `x`
is `q ^ (x, x + 2ρ)`.

## Main statements

* `Tilting.quantumGroupCategory.endScalar_sPairing_functor_obj`
* `Verlinde.exists_equiv_simpleClass`
* `Verlinde.exists_equiv_scalars_eq`
* `Verlinde.exists_equiv_sMatrix_eq`
-/

open CategoryTheory MonoidalCategory QuantumGroup

universe u v

namespace Tilting

variable {I : Type v} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k] (s : kˣ) [BraidedCategory (quantumGroupCategory C (s ^ C.index))]
  [RightRigidCategory (quantumGroupCategory C (s ^ C.index))]
  {θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))}

/-- The Hopf link of two classes in the category of a quantum group: if every endomorphism of
the tilting module `X` is a scalar and `X` has a vector of weight `x` with no weight above it,
it is the value of the character of `Y` at `x` times the dimension of `X`. -/
theorem quantumGroupCategory.endScalar_sPairing_functor_obj
    (hθ : quantumGroupCategory.IsRMatrixRibbon C s θ)
    (X Y : (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory) {x : I → ℤ}
    {v : X.obj.V} (hv : v ∈ RestrictedUq.weightSpace X.obj.ρ x) (hv0 : v ≠ 0)
    (hmax : ∀ y : I → ℤ, RestrictedUq.weightSpace X.obj.ρ y ≠ ⊥ →
      y - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → y = x)
    (hend : ∀ f : X.obj ⟶ X.obj, ∃ c : k, f = c • 𝟙 X.obj) :
    TensorCat.endScalar k (TensorCat.sPairing θ
        ((quantumGroupCategory.functor C (s ^ C.index)).obj X)
        ((quantumGroupCategory.functor C (s ^ C.index)).obj Y)) =
      characterAt C s Y.obj x *
        TensorCat.ribbonScalarDim k θ ((quantumGroupCategory.functor C (s ^ C.index)).obj X) := by
  have hC := hθ.isFiniteType
  obtain ⟨w, hw⟩ := hC.exists_isLongestWord
  obtain ⟨c, hc, hβ⟩ := (hθ.forall_isLongestWord w hw X Y).1
  obtain ⟨c', hc', hβ'⟩ := (hθ.forall_isLongestWord w hw Y X).1
  have hX := quantumGroupCategory.isTypeOne_of_tilting C _ X.property
  have hY := quantumGroupCategory.isTypeOne_of_tilting C _ Y.property
  -- the central operator is the scalar `χ_Y (x)`
  obtain ⟨a, ha⟩ := hend (centralOperator C s hC w Y.obj X.obj)
  have hz := centralOperator_apply_of_maximal C s hC hw hY hX hv hmax
  have haχ : a = characterAt C s Y.obj x := by
    rw [ha] at hz
    exact smul_left_injective k hv0 hz
  have htr : quantumGroupCategory.trace C (s ^ C.index) (X ⊗ Y) (c ≫ c') =
      a * quantumGroupCategory.trace C (s ^ C.index) X (𝟙 X) := by
    have hrep := isRepHom_doubleBraiding_of_isTypeOne hw hX hY
    have hp := Hopf.FDRep.quantumTraceB_partialTrace
      (RestrictedUq.isPivotalElem_K_twoRho C (s ^ C.index) hC)
      (⟨doubleBraiding C s w X.obj Y.obj, hrep⟩ : X.obj ⊗ Y.obj ⟶ X.obj ⊗ Y.obj)
    have h2 : centralOperator C s hC w Y.obj X.obj =
        Hopf.FDRep.partialTrace (RestrictedUq.isPivotalElem_K_twoRho C (s ^ C.index) hC)
          (⟨doubleBraiding C s w X.obj Y.obj, hrep⟩ : X.obj ⊗ Y.obj ⟶ X.obj ⊗ Y.obj) := by
      rw [centralOperator, dif_pos hrep]
    rw [← h2, ha] at hp
    have hd : (c ≫ c').hom.1 = doubleBraiding C s w X.obj Y.obj := by
      change c'.hom.1 ∘ₗ c.hom.1 = _
      rw [hc, hc', doubleBraiding]
    change Hopf.quantumTraceB (X.obj ⊗ Y.obj).ρ _ (c ≫ c').hom.1 = _
    rw [hd]
    exact hp.symm.trans (Hopf.quantumTrace_smul _ _ _ _)
  have hsp : TensorCat.sPairing θ ((quantumGroupCategory.functor C (s ^ C.index)).obj X)
      ((quantumGroupCategory.functor C (s ^ C.index)).obj Y) =
      TensorCat.ribbonTrace θ
        ((quantumGroupCategory.functor C (s ^ C.index)).map (c ≫ c')) := by
    rw [TensorCat.sPairing, hβ, hβ']
    exact congrArg _ ((quantumGroupCategory.functor C (s ^ C.index)).map_comp c c').symm
  rw [hsp, quantumGroupCategory.ribbonTrace_functor_map C s hθ,
    TensorCat.endScalar_smul_id k (quantumGroupCategory.id_unit_ne_zero C (s ^ C.index)), htr,
    haχ, quantumGroupCategory.ribbonScalarDim_functor_obj C s hθ]

end Tilting

namespace Verlinde

variable {I : Type v} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- **The simple objects of the category of a quantum group at level `k`**: they are the
indecomposable tilting modules whose highest weights have level `k`.  Their dimensions are the
quotients of the products of sines, the twist at `σ` is `q ^ (σ, σ + 2ρ)`, and the entry of the
S-matrix at `x` and `σ` is the dimension of `σ` times the value at `σ` of the class of `x` in the
Verlinde ring. -/
theorem exists_equiv_simpleClass (hC : C.IsSimple) (k : ℕ) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index)))
    [BraidedCategory (Tilting.quantumGroupCategory C (s ^ C.index))]
    [RightRigidCategory (Tilting.quantumGroupCategory C (s ^ C.index))]
    {θ : 𝟭 (Tilting.quantumGroupCategory C (s ^ C.index)) ≅
      𝟭 (Tilting.quantumGroupCategory C (s ^ C.index))}
    (hθ : Tilting.quantumGroupCategory.IsRMatrixRibbon C s θ) :
    ∃ e : {σ // σ ∈ levelWeights C k} ≃
        TensorCat.SimpleClass (Tilting.quantumGroupCategory C (s ^ C.index)),
      (∀ σ (T : (Tilting.quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory),
        Tilting.IsIndecomposableTilting C (s ^ C.index) σ.1 T.obj →
          Nonempty ((e σ).out ≅ (Tilting.quantumGroupCategory.functor C (s ^ C.index)).obj T)) ∧
      (∀ σ, TensorCat.ribbonScalarDim ℂ θ (e σ).out =
        (C.sinWeylDim (C.lacingNumber * (k + C.dualCoxeterNumber)) σ.1 : ℂ)) ∧
      (∀ σ, TensorCat.twistScalar ℂ θ (e σ).out =
        ((s ^ (C.scaledWeightForm σ.1 σ.1 + 2 * C.scaledWeightForm σ.1 C.rho) : ℂˣ) : ℂ)) ∧
      ∀ x σ, TensorCat.sMatrix ℂ θ (e σ) (e x) =
        (C.sinWeylDim (C.lacingNumber * (k + C.dualCoxeterNumber)) σ.1 : ℂ) *
          simpleClass C k x.1 σ := by
  classical
  set κ := k + C.dualCoxeterNumber with hκdef
  have hκ : C.dualCoxeterNumber ≤ κ := Nat.le_add_left _ _
  have hs' : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index)) := by
    rw [hs, Nat.cast_add]
  have hmem : ∀ {σ}, σ ∈ levelWeights C k ↔ σ ∈ C.alcove (C.lacingNumber * κ) := fun {σ} => by
    rw [← Finset.mem_coe, coe_levelWeights_eq_alcove hC k]
  obtain ⟨-, hS, hI, hE⟩ := Tilting.quantumGroupCategory.isFusion_of_eq_exp C hC hκ hs'
  choose T hT using fun x : {σ // σ ∈ levelWeights C k} => (hS x.1 (hmem.1 x.2)).1
  let F := Tilting.quantumGroupCategory.functor C (s ^ C.index)
  let φ : {σ // σ ∈ levelWeights C k} →
      TensorCat.SimpleClass (Tilting.quantumGroupCategory C (s ^ C.index)) :=
    fun x => Quotient.mk _ ⟨F.obj (T x), (hS x.1 (hmem.1 x.2)).2 _ (hT x)⟩
  have hφ : Function.Bijective φ := by
    refine ⟨fun x y h => Subtype.ext (hI x.1 (hmem.1 x.2) y.1 (hmem.1 y.2) (T x) (T y) (hT x)
      (hT y) (Quotient.exact h)), fun a => ?_⟩
    induction a using Quotient.ind with | _ X =>
    obtain ⟨x, hx, T', hT', ⟨e⟩⟩ := hE X.1 X.2
    obtain ⟨e'⟩ := Tilting.nonempty_iso_of_isIndecomposableTilting_of_isFiniteType C
      (s ^ C.index) hC.1 (hT ⟨x, hmem.2 hx⟩) hT'
    exact ⟨⟨x, hmem.2 hx⟩, Quotient.sound ⟨F.mapIso
      ((Tilting.quantumGroupCategory.tilting C (s ^ C.index)).isoMk e') ≪≫ e.symm⟩⟩
  have hal : ∀ x : {σ // σ ∈ levelWeights C k}, x.1 ∈ C.alcove (orderOf ((s ^ C.index) ^ 2)) :=
    fun x => by rw [(Tilting.orderOf_of_eq_exp C hC hκ hs').2]; exact hmem.1 x.2
  refine ⟨Equiv.ofBijective φ hφ, fun σ T' hT' => ?_, fun σ => ?_, fun σ => ?_, fun x σ => ?_⟩
  · obtain ⟨i⟩ := Quotient.exact (Quotient.out_eq (φ σ))
    obtain ⟨e'⟩ := Tilting.nonempty_iso_of_isIndecomposableTilting_of_isFiniteType C
      (s ^ C.index) hC.1 (hT σ) hT'
    exact ⟨i ≪≫ F.mapIso
      ((Tilting.quantumGroupCategory.tilting C (s ^ C.index)).isoMk e')⟩
  · obtain ⟨i⟩ := Quotient.exact (Quotient.out_eq (φ σ))
    exact (TensorCat.ribbonScalarDim_eq_of_iso ℂ θ i).trans
      (Tilting.quantumGroupCategory.ribbonScalarDim_functor_obj_eq_sinWeylDim C hC hκ hs' hθ
        (hmem.1 σ.2) (hT σ))
  · obtain ⟨i⟩ := Quotient.exact (Quotient.out_eq (φ σ))
    have := (hS σ.1 (hmem.1 σ.2)).2 _ (hT σ)
    exact (TensorCat.twistScalar_eq_of_iso ℂ θ i).trans
      (Tilting.quantumGroupCategory.twistScalar_functor_obj C s hC hθ (hal σ) (hT σ)
        (id_nonzero (F.obj (T σ))))
  · obtain ⟨i⟩ := Quotient.exact (Quotient.out_eq (φ σ))
    obtain ⟨j⟩ := Quotient.exact (Quotient.out_eq (φ x))
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 (hT σ).2.2.1
    change TensorCat.endScalar ℂ (TensorCat.sPairing θ (φ σ).out (φ x).out) = _
    erw [TensorCat.sPairing_congr θ i j]
    rw [Tilting.quantumGroupCategory.endScalar_sPairing_functor_obj
        C s hθ (T σ) (T x) hv hv0 (fun y hy hyx => (hC.1.eq_of_sub_mem_closure
          ((hT σ).2.2.2 y hy) hyx).symm)
        ((hT σ).exists_eq_smul_id_of_mem_alcove C hC s (hal σ)),
      Tilting.quantumGroupCategory.ribbonScalarDim_functor_obj_eq_sinWeylDim C hC hκ hs' hθ
        (hmem.1 σ.2) (hT σ), mul_comm]
    congr 1
    have hchar := Tilting.character_of_isIndecomposableTilting_of_mem_alcove C hC _ (hal x) (hT x)
    rw [simpleClass, ← hchar, Finsupp.sum, Tilting.characterAt,
      finsum_eq_sum_of_support_subset (s := (RestrictedUq.character (T x).obj.ρ).coeff.support)]
    · refine Finset.sum_congr rfl fun μ _ => ?_
      rw [RestrictedUq.coeff_character, Int.cast_natCast, torusCharacter,
        Units.val_zpow_eq_zpow_val, hs', ← Complex.exp_int_mul, hC.rootNorm_highestRoot]
      congr 2
      have hne : (C.lacingNumber : ℂ) * (κ : ℂ) * (C.index : ℂ) ≠ 0 := mul_ne_zero
        (mul_ne_zero (Nat.cast_ne_zero.2 hC.lacingNumber_pos.ne')
          (Nat.cast_ne_zero.2 (Nat.add_pos_right k (Nat.succ_pos _)).ne'))
        (Int.cast_ne_zero.2 (C.index_pos hC.1).ne')
      simp only [hκdef] at hne ⊢
      push_cast at hne ⊢
      field_simp
    · intro μ hμ
      rw [Finset.mem_coe, Finsupp.mem_support_iff, RestrictedUq.coeff_character]
      intro h0
      exact hμ (by simp [Int.natCast_eq_zero.1 h0])

/-- **The scalars of the category of a quantum group at level `k`**: the simple classes are
labelled by the weights of level `k`, the dimensions are the quotients of the products of sines,
the twist of `σ` is `q ^ (σ, σ + 2ρ)`, and the entry of the S-matrix at `x` and `σ` is the dimension
of `σ` times the value at `σ` of the class of `x` in the Verlinde ring. -/
theorem exists_equiv_scalars_eq (hC : C.IsSimple) (k : ℕ) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index)))
    [BraidedCategory (Tilting.quantumGroupCategory C (s ^ C.index))]
    [RightRigidCategory (Tilting.quantumGroupCategory C (s ^ C.index))]
    {θ : 𝟭 (Tilting.quantumGroupCategory C (s ^ C.index)) ≅
      𝟭 (Tilting.quantumGroupCategory C (s ^ C.index))}
    (hθ : Tilting.quantumGroupCategory.IsRMatrixRibbon C s θ) :
    ∃ e : {σ // σ ∈ levelWeights C k} ≃
        TensorCat.SimpleClass (Tilting.quantumGroupCategory C (s ^ C.index)),
      (∀ σ, TensorCat.ribbonScalarDim ℂ θ (e σ).out =
        (C.sinWeylDim (C.lacingNumber * (k + C.dualCoxeterNumber)) σ.1 : ℂ)) ∧
      (∀ σ, TensorCat.twistScalar ℂ θ (e σ).out =
        ((s ^ (C.scaledWeightForm σ.1 σ.1 + 2 * C.scaledWeightForm σ.1 C.rho) : ℂˣ) : ℂ)) ∧
      ∀ x σ, TensorCat.sMatrix ℂ θ (e σ) (e x) =
        (C.sinWeylDim (C.lacingNumber * (k + C.dualCoxeterNumber)) σ.1 : ℂ) *
          simpleClass C k x.1 σ :=
  (exists_equiv_simpleClass C hC k hs hθ).imp fun _ h => h.2

/-- **The S-matrix of the category of a quantum group at level `k`**: the simple classes are
labelled by the weights of level `k`, the dimensions are the quotients of the products of sines,
and the entry at `x` and `σ` is the dimension of `σ` times the value at `σ` of the class of
`x` in the Verlinde ring. -/
theorem exists_equiv_sMatrix_eq (hC : C.IsSimple) (k : ℕ) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index)))
    [BraidedCategory (Tilting.quantumGroupCategory C (s ^ C.index))]
    [RightRigidCategory (Tilting.quantumGroupCategory C (s ^ C.index))]
    {θ : 𝟭 (Tilting.quantumGroupCategory C (s ^ C.index)) ≅
      𝟭 (Tilting.quantumGroupCategory C (s ^ C.index))}
    (hθ : Tilting.quantumGroupCategory.IsRMatrixRibbon C s θ) :
    ∃ e : {σ // σ ∈ levelWeights C k} ≃
        TensorCat.SimpleClass (Tilting.quantumGroupCategory C (s ^ C.index)),
      (∀ σ, TensorCat.ribbonScalarDim ℂ θ (e σ).out =
        (C.sinWeylDim (C.lacingNumber * (k + C.dualCoxeterNumber)) σ.1 : ℂ)) ∧
      ∀ x σ, TensorCat.sMatrix ℂ θ (e σ) (e x) =
        (C.sinWeylDim (C.lacingNumber * (k + C.dualCoxeterNumber)) σ.1 : ℂ) *
          simpleClass C k x.1 σ :=
  (exists_equiv_scalars_eq C hC k hs hθ).imp fun _ h => ⟨h.1, h.2.2⟩

end Verlinde
