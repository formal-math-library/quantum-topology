/-
The dimensions of the category of a quantum group at the root of unity `exp(πi/(dκ))`: Weyl's
quotient of products of sines, positive, hence the Frobenius–Perron dimensions.
-/
import Canon.Lemmas.RootSystem.SinWeylProduct
import Canon.Lemmas.TensorCat.PositiveTwistFPdim
import Canon.Lemmas.TensorCat.QuotientRibbon
import Canon.Lemmas.Tilting.Linkage.Separation
import Canon.Lemmas.Tilting.LowRank.Dimension
import Canon.Lemmas.Tilting.LowRank.IntegerWeight
import Canon.Lemmas.Tilting.LowRank.SineDimension
import Canon.Lemmas.Tilting.Modular.Alcove
import Canon.Lemmas.Tilting.Ribbon.QuantumGroup
import Canon.TensorCat.Integral

/-!
# Dimensions of the category of a quantum group at `q = exp(πi/(dκ))`

Let `C` be the Cartan datum of a simple Lie algebra with lacing number `d` and index `D`, let
`κ` be at least the dual Coxeter number, `ℓ = dκ` and `s = exp(πi/(ℓD))`, so that
`q = s ^ D = exp(πi/ℓ)`.  The simple objects of `Tilting.quantumGroupCategory C q` are the
classes of the indecomposable tilting modules `T(x)`, `x` a weight of the Weyl alcove at `ℓ`.
Write `d(x) = ∏ β > 0, sin(π (β, x + ρ) / ℓ) / sin(π (β, ρ) / ℓ)`
(`QuantumGroup.CartanDatum.sinWeylDim C ℓ x`), a positive real number.

* `Tilting.quantumGroupCategory.trace_id_eq_sinWeylDim`: the trace of `K_{2ρ}` on `T(x)` is
  `d(x)`; for the ribbon structure of the R-matrix, with any duals, the dimension of the class
  of `T(x)` is `d(x)` (`Tilting.quantumGroupCategory.ribbonScalarDim_functor_obj_eq_sinWeylDim`)
  and the ribbon structure is positive (`Tilting.quantumGroupCategory.isPositiveTwist`).
* `Tilting.quantumGroupCategory.FPdim_functor_obj`: the Frobenius–Perron dimension of the class
  of `T(x)` is `d(x)`.
* `Tilting.quantumGroupCategory.isInvertible_functor_obj_iff`,
  `Tilting.quantumGroupCategory.isPointed_iff`: the class of `T(x)` is invertible exactly when
  `d(x) = 1`, and the category is pointed exactly when `d(x) = 1` for every weight `x` of the
  alcove.
* `Tilting.quantumGroupCategory.FPdimCat_eq_finsum`,
  `Tilting.quantumGroupCategory.isWeaklyIntegral_iff`: the Frobenius–Perron dimension of the
  category is the sum of the `d(x) ^ 2`, and the category is weakly integral exactly when this
  sum is an integer.
-/

universe v

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type v} [Fintype I] [DecidableEq I] (C : CartanDatum I)

variable {C}

variable (C)

/-- **The dimensions of the simple objects of the category of a quantum group.**  At
`q = exp(πi/(dκ))`, for the ribbon structure of the R-matrix with any right duals, the
dimension of the class of an indecomposable tilting module whose highest weight `x` lies in the
Weyl alcove is Weyl's quotient `∏ β > 0, sin(π (β, x + ρ) / ℓ) / sin(π (β, ρ) / ℓ)`,
`ℓ = dκ`. -/
theorem quantumGroupCategory.ribbonScalarDim_functor_obj_eq_sinWeylDim (hC : C.IsSimple)
    {κ : ℕ} (hκ : C.dualCoxeterNumber ≤ κ) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index)))
    [BraidedCategory (quantumGroupCategory C (s ^ C.index))]
    [RightRigidCategory (quantumGroupCategory C (s ^ C.index))]
    {θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))}
    (hθ : quantumGroupCategory.IsRMatrixRibbon C s θ)
    {x : I → ℤ} (hx : x ∈ C.alcove (C.lacingNumber * κ))
    {T : (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory}
    (hT : IsIndecomposableTilting C (s ^ C.index) x T.obj) :
    TensorCat.ribbonScalarDim ℂ θ ((quantumGroupCategory.functor C (s ^ C.index)).obj T) =
      (C.sinWeylDim (C.lacingNumber * κ) x : ℂ) := by
  rw [quantumGroupCategory.ribbonScalarDim_functor_obj C s hθ,
    quantumGroupCategory.trace_id_eq_sinWeylDim C hC hκ hs hx hT]

/-- **The ribbon structure of the R-matrix is positive at `q = exp(πi/(dκ))`.**  For the
braiding and the twist of the R-matrix, with any right duals for which the twist is a ribbon
structure, the dimension of every simple object of the category of the quantum group is a
positive real number. -/
theorem quantumGroupCategory.isPositiveTwist (hC : C.IsSimple) {κ : ℕ}
    (hκ : C.dualCoxeterNumber ≤ κ) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index)))
    [BraidedCategory (quantumGroupCategory C (s ^ C.index))]
    [RightRigidCategory (quantumGroupCategory C (s ^ C.index))]
    {θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))}
    (hθ : quantumGroupCategory.IsRMatrixRibbon C s θ) (hrib : TensorCat.IsRibbon θ) :
    TensorCat.IsPositiveTwist (RingHom.id ℂ) θ := by
  obtain ⟨hfus, -, -, hsimp⟩ := quantumGroupCategory.isFusion_of_eq_exp C hC hκ hs
  refine ⟨⟨hfus, hrib⟩, fun a => ?_⟩
  obtain ⟨x, hx, T, hT, ⟨e⟩⟩ := hsimp a.out inferInstance
  refine ⟨C.sinWeylDim (C.lacingNumber * κ) x, hC.sinWeylDim_pos
    (fun i => (hC.d_dvd_lacingNumber i).mul_right κ) (zero_mem_alcove_lacingNumber_mul hC hκ)
    hx, ?_⟩
  rw [RingHom.id_apply, TensorCat.ribbonScalarDim_eq_of_iso ℂ θ e,
    quantumGroupCategory.ribbonScalarDim_functor_obj_eq_sinWeylDim C hC hκ hs hθ hx hT]

/-- Transport of the ribbon structure of the tilting modules to a quotient.  Let `C` be a
Cartan datum of finite type and `s` a complex unit.  For every class `P` of representations
equal to the class of tilting modules at `q = s ^ D` and every tensor ideal `J` of the full
subcategory on `P`, the quotient by `J` has a braiding, right duals and an automorphism of the
identity functor which are the classes of the braidings and twists of the R-matrix, and which
form a ribbon structure. -/
theorem exists_isRibbon_quotient_of_eq_isTilting (hC : C.IsFiniteType) (s : ℂˣ)
    (P : ObjectProperty (Hopf.FDRep ℂ (RestrictedUq (RootDatum.rootLattice C) ℂ (s ^ C.index))))
    [P.IsMonoidal] (hP : P = isTilting C (s ^ C.index)) (J : TensorIdeal ℂ P.FullSubcategory) :
    ∃ (_ : BraidedCategory J.Quotient) (_ : RightRigidCategory J.Quotient)
      (θ : 𝟭 J.Quotient ≅ 𝟭 J.Quotient),
      (∀ w : List I, C.IsLongestWord w → ∀ X Y : P.FullSubcategory,
        (∃ b : X ⊗ Y ⟶ Y ⊗ X, b.hom.1 = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w ∧
          (β_ (J.quotientFunctor.obj X) (J.quotientFunctor.obj Y)).hom =
            J.quotientFunctor.map b) ∧
        ∃ t : X ⟶ X, t.hom.1 = RestrictedUq.twist C s X.obj.ρ w ∧
          θ.hom.app (J.quotientFunctor.obj X) = J.quotientFunctor.map t) ∧
      TensorCat.IsRibbon θ := by
  subst hP
  obtain ⟨hD, hM, br, θ, hw, hrib⟩ := exists_braidedCategory_isRibbon_of_isFiniteType C hC s
  have : Fact C.IsFiniteType := ⟨hC⟩
  exact ⟨inferInstance, inferInstance, TensorIdeal.Quotient.natIsoId J θ, fun w hw' X Y =>
    ⟨⟨(β_ X Y).hom, LinearMap.ext (hw w hw' X Y).1, rfl⟩,
      ⟨θ.hom.app X, LinearMap.ext (hw w hw' X X).2, rfl⟩⟩, hrib.quotient J⟩

/-- **The category of a quantum group is a ribbon category.**  For a Cartan datum of finite type
and every complex unit `s`, the category of the quantum group at `q = s ^ D` has a braiding,
right duals and an automorphism `θ` of its identity functor such that the braiding and `θ` are
those of the R-matrix and `θ` is a ribbon structure. -/
theorem quantumGroupCategory.exists_isRMatrixRibbon_isRibbon (hC : C.IsFiniteType) (s : ℂˣ) :
    ∃ (_ : BraidedCategory (quantumGroupCategory C (s ^ C.index)))
      (_ : RightRigidCategory (quantumGroupCategory C (s ^ C.index)))
      (θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))),
      quantumGroupCategory.IsRMatrixRibbon C s θ ∧ TensorCat.IsRibbon θ := by
  obtain ⟨b, r, θ, hw, hrib⟩ := exists_isRibbon_quotient_of_eq_isTilting C hC s
    (quantumGroupCategory.tilting C (s ^ C.index))
    (quantumGroupCategory.tilting_eq_isTilting_of_isFiniteType C (s ^ C.index) hC)
    (quantumGroupCategory.negligible C (s ^ C.index))
  exact ⟨b, r, θ, quantumGroupCategory.isRMatrixRibbon_of_forall C s (b := b) hC hw, hrib⟩

/-- **The Frobenius–Perron dimensions of the category of a quantum group.**  At
`q = exp(πi/(dκ))`, the Frobenius–Perron dimension of the class of an indecomposable tilting
module whose highest weight `x` lies in the Weyl alcove is Weyl's quotient
`∏ β > 0, sin(π (β, x + ρ) / ℓ) / sin(π (β, ρ) / ℓ)`, `ℓ = dκ`: the dimensions of the ribbon
structure of the R-matrix are positive and multiplicative. -/
theorem quantumGroupCategory.FPdim_functor_obj (hC : C.IsSimple) {κ : ℕ}
    (hκ : C.dualCoxeterNumber ≤ κ) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index)))
    {x : I → ℤ} (hx : x ∈ C.alcove (C.lacingNumber * κ))
    {T : (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory}
    (hT : IsIndecomposableTilting C (s ^ C.index) x T.obj) :
    TensorCat.FPdim ((quantumGroupCategory.functor C (s ^ C.index)).obj T) =
      C.sinWeylDim (C.lacingNumber * κ) x := by
  obtain ⟨br, rr, θ, hθ, hrib⟩ := quantumGroupCategory.exists_isRMatrixRibbon_isRibbon C hC.1 s
  have hpos := quantumGroupCategory.isPositiveTwist C hC hκ hs hθ hrib
  have hsimple : Simple ((quantumGroupCategory.functor C (s ^ C.index)).obj T) :=
    ((quantumGroupCategory.isFusion_of_eq_exp C hC hκ hs).2.1 x hx).2 T hT
  obtain ⟨e⟩ := TensorCat.SimpleClass.nonempty_out_mk_iso
    ((quantumGroupCategory.functor C (s ^ C.index)).obj T)
  have h := hpos.map_ribbonScalarDim_eq_FPdim
    (TensorCat.SimpleClass.mk ((quantumGroupCategory.functor C (s ^ C.index)).obj T))
  rw [RingHom.id_apply, TensorCat.ribbonScalarDim_eq_of_iso ℂ θ e,
    quantumGroupCategory.ribbonScalarDim_functor_obj_eq_sinWeylDim C hC hκ hs hθ hx hT,
    TensorCat.FrobeniusPerron.FPdim_eq_of_iso e] at h
  exact (Complex.ofReal_injective h).symm

/-- **The invertible simple objects of the category of a quantum group.**  At
`q = exp(πi/(dκ))`, the class of an indecomposable tilting module whose highest weight `x` lies
in the Weyl alcove is invertible exactly when Weyl's quotient at `x` is `1`. -/
theorem quantumGroupCategory.isInvertible_functor_obj_iff (hC : C.IsSimple) {κ : ℕ}
    (hκ : C.dualCoxeterNumber ≤ κ) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index)))
    {x : I → ℤ} (hx : x ∈ C.alcove (C.lacingNumber * κ))
    {T : (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory}
    (hT : IsIndecomposableTilting C (s ^ C.index) x T.obj) :
    TensorCat.IsInvertible ((quantumGroupCategory.functor C (s ^ C.index)).obj T) ↔
      C.sinWeylDim (C.lacingNumber * κ) x = 1 := by
  have := (quantumGroupCategory.isFusion_of_eq_exp C hC hκ hs).1
  rw [TensorCat.FrobeniusPerron.isInvertible_iff_FPdim_eq_one ℂ,
    quantumGroupCategory.FPdim_functor_obj C hC hκ hs hx hT]

/-- **Pointed categories of quantum groups.**  At `q = exp(πi/(dκ))`, the category of the
quantum group is pointed exactly when Weyl's quotient is `1` at every weight of the Weyl
alcove. -/
theorem quantumGroupCategory.isPointed_iff (hC : C.IsSimple) {κ : ℕ}
    (hκ : C.dualCoxeterNumber ≤ κ) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index))) :
    TensorCat.IsPointed (quantumGroupCategory C (s ^ C.index)) ↔
      ∀ x ∈ C.alcove (C.lacingNumber * κ), C.sinWeylDim (C.lacingNumber * κ) x = 1 := by
  obtain ⟨hfus, hex, -, hsimp⟩ := quantumGroupCategory.isFusion_of_eq_exp C hC hκ hs
  rw [TensorCat.FrobeniusPerron.isPointed_iff_forall_simple_FPdim_eq_one ℂ]
  constructor
  · intro h x hx
    obtain ⟨⟨T, hT⟩, hS⟩ := hex x hx
    rw [← quantumGroupCategory.FPdim_functor_obj C hC hκ hs hx hT]
    exact h _ (hS T hT)
  · intro h X hX
    obtain ⟨x, hx, T, hT, ⟨e⟩⟩ := hsimp X hX
    rw [TensorCat.FrobeniusPerron.FPdim_eq_of_iso e,
      quantumGroupCategory.FPdim_functor_obj C hC hκ hs hx hT]
    exact h x hx

/-- **The Frobenius–Perron dimension of the category of a quantum group.**  At
`q = exp(πi/(dκ))` it is the sum, over the weights `x` of the Weyl alcove, of the squares of
Weyl's quotients. -/
theorem quantumGroupCategory.FPdimCat_eq_finsum (hC : C.IsSimple) {κ : ℕ}
    (hκ : C.dualCoxeterNumber ≤ κ) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index)))
    [TensorCat.IsFusion ℂ (quantumGroupCategory C (s ^ C.index))] :
    TensorCat.FPdimCat ℂ (quantumGroupCategory C (s ^ C.index)) =
      ∑ᶠ x ∈ C.alcove (C.lacingNumber * κ), C.sinWeylDim (C.lacingNumber * κ) x ^ 2 := by
  have hord := (orderOf_of_eq_exp C hC hκ hs).2
  obtain ⟨φ, hφ⟩ : ∃ φ : C.alcove (C.lacingNumber * κ) ≃
      TensorCat.SimpleClass (quantumGroupCategory C (s ^ C.index)),
      ∀ (x : C.alcove (C.lacingNumber * κ))
        (T : (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory),
        IsIndecomposableTilting C (s ^ C.index) x.1 T.obj →
          Nonempty ((φ x).out ≅ (quantumGroupCategory.functor C (s ^ C.index)).obj T) := by
    have h := quantumGroupCategory.exists_equiv_simpleClass C (s ^ C.index) hC
      (fun hn => absurd (hord ▸ Dvd.intro κ rfl) hn)
      (fun _ => by rw [hord, Nat.mul_div_cancel_left κ hC.lacingNumber_pos]; exact hκ)
    rw [hord] at h
    exact h
  have hex := (quantumGroupCategory.isFusion_of_eq_exp C hC hκ hs).2.1
  rw [TensorCat.FPdimCat, ← finsum_comp_equiv φ, ← finsum_set_coe_eq_finsum_mem]
  refine finsum_congr fun x => ?_
  obtain ⟨T, hT⟩ := (hex x.1 x.2).1
  obtain ⟨e⟩ := hφ x T hT
  rw [TensorCat.FrobeniusPerron.FPdim_eq_of_iso e,
    quantumGroupCategory.FPdim_functor_obj C hC hκ hs x.2 hT]

/-- **Weakly integral categories of quantum groups.**  At `q = exp(πi/(dκ))`, the category of
the quantum group is weakly integral exactly when the sum, over the weights `x` of the Weyl
alcove, of the squares of Weyl's quotients is an integer. -/
theorem quantumGroupCategory.isWeaklyIntegral_iff (hC : C.IsSimple) {κ : ℕ}
    (hκ : C.dualCoxeterNumber ≤ κ) {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index))) :
    TensorCat.IsWeaklyIntegral ℂ (quantumGroupCategory C (s ^ C.index)) ↔
      ∃ n : ℤ, ∑ᶠ x ∈ C.alcove (C.lacingNumber * κ),
        C.sinWeylDim (C.lacingNumber * κ) x ^ 2 = n := by
  have hfus := (quantumGroupCategory.isFusion_of_eq_exp C hC hκ hs).1
  constructor
  · rintro ⟨_, n, hn⟩
    exact ⟨n, by rw [← quantumGroupCategory.FPdimCat_eq_finsum C hC hκ hs]; exact hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨hfus, n, by rw [quantumGroupCategory.FPdimCat_eq_finsum C hC hκ hs]; exact hn⟩

end Tilting
