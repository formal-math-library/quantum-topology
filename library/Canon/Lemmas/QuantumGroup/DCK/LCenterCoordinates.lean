/-
The Poisson bracket of the l-centre in coordinates.
-/
import Canon.Lemmas.QuantumGroup.DCK.BracketClosure
import Canon.Lemmas.QuantumGroup.DCK.BracketWeight
import Canon.Lemmas.RingTheory.LaurentCotangent

/-!
# The bracket of `Z₀` in coordinates

For a longest word `Z₀` is the monoid algebra of `(Fin N → ℕ) × (I →₀ ℤ) × (Fin N → ℕ)`, the
coordinates being the `ω (E_β) ^ l`, the `K_μ ^ l` and the `E_β ^ l`.

## Main definitions

* `Uq.lCenterEquiv`: the isomorphism.
* `Uq.lCenterBracket`: the Poisson bracket of `Z₀` in these coordinates.

## Main results

* `Uq.exists_centreBracket_posRootVector_negRootVector`:
  `{E_β ^ l, F_β ^ l} = c (K_β ^ l - K_β ^ (-l))` with `c ≠ 0`.
-/

noncomputable section

open AddMonoidAlgebra

namespace QuantumGroup

namespace Uq

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] {k : Type v} [Field k] [CharZero k]
  {C : CartanDatum I} {ζ : kˣ} {l : ℕ} (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l)
  (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l) {w : List I}
  (hw : C.IsLongestWord w)

/-- The isomorphism of the monoid algebra of the indices with `Z₀`. -/
def lCenterEquiv :
    AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) ≃ₐ[k]
      deConciniKacSpecialization.lCenter k C ζ w l :=
  (exists_algEquiv_lCenter hC hl hodd hd hζ hw).choose

include hC hl hodd hd hζ hw

omit [CharZero k] in
/-- The isomorphism on the monomials. -/
theorem coe_lCenterEquiv_single (s : (Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) (a : k) :
    (lCenterEquiv hC hl hodd hd hζ hw (single s a) :
        deConciniKacSpecialization k C ζ) =
      a • specMonomial hC (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ) hw (l • s) :=
  (exists_algEquiv_lCenter hC hl hodd hd hζ hw).choose_spec s a

omit [CharZero k] in
/-- The coordinate `x_r` is `E_β ^ l`. -/
theorem coe_lCenterEquiv_pos (r : Fin w.length) :
    (lCenterEquiv hC hl hodd hd hζ hw (single (0, 0, Pi.single r 1) 1) :
        deConciniKacSpecialization k C ζ) =
      deConciniKacSpecialization.posRootVector k C ζ w r ^ l := by
  rw [coe_lCenterEquiv_single, one_smul, Prod.smul_mk, Prod.smul_mk, smul_zero, smul_zero,
    ← Pi.single_smul, smul_eq_mul, mul_one, specMonomial_single_pos hC _ hw]

omit [CharZero k] in
/-- The coordinate `y_r` is `ω (E_β) ^ l`. -/
theorem coe_lCenterEquiv_neg (r : Fin w.length) :
    (lCenterEquiv hC hl hodd hd hζ hw (single (Pi.single r 1, 0, 0) 1) :
        deConciniKacSpecialization k C ζ) =
      chevalleySpec k C ζ (deConciniKacSpecialization.posRootVector k C ζ w r) ^ l := by
  rw [coe_lCenterEquiv_single, one_smul, Prod.smul_mk, Prod.smul_mk, smul_zero, smul_zero,
    ← Pi.single_smul, smul_eq_mul, mul_one, specMonomial_single_neg hC _ hw]

omit [CharZero k] in
/-- The torus coordinates are the `K_(l μ)`. -/
theorem coe_lCenterEquiv_torus (μ : I →₀ ℤ) :
    (lCenterEquiv hC hl hodd hd hζ hw (single (0, μ, 0) 1) :
        deConciniKacSpecialization k C ζ) =
      deConciniKacSpecialization.K k C ζ ((l : ℤ) • μ) := by
  rw [coe_lCenterEquiv_single, one_smul, Prod.smul_mk, Prod.smul_mk, smul_zero,
    specMonomial_torus hC _ hw, natCast_zsmul]

omit [CharZero k] in
/-- Elements of `Z₀` are central. -/
theorem coe_lCenterEquiv_mem_center
    (f : AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))) :
    (lCenterEquiv hC hl hodd hd hζ hw f : deConciniKacSpecialization k C ζ)
      ∈ Subalgebra.center k (deConciniKacSpecialization k C ζ) :=
  lCenter_le_center hC hl hodd hd hζ w (lCenterEquiv hC hl hodd hd hζ hw f).2

omit hw in
/-- **The Poisson bracket of `Z₀` in coordinates.** -/
def lCenterBracket (hw : C.IsLongestWord w) :
    PoissonAlgebra k
      (AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))) where
  bracket :=
    let e := lCenterEquiv hC hl hodd hd hζ hw
    have he := coe_lCenterEquiv_mem_center hC hl hodd hd hζ hw
    LinearMap.mk₂ k (fun f g => e.symm ⟨centreBracket (e f).1 (e g).1,
        centreBracket_mem_lCenter hC hl hodd hd hζ hw (e f).2 (e g).2⟩)
      (fun f f' g => e.injective (Subtype.ext (by
        simp only [AlgEquiv.apply_symm_apply, map_add, Subalgebra.coe_add]
        exact centreBracket_add_left (he f) (he f') (he g))))
      (fun c f g => e.injective (Subtype.ext (by
        simp only [AlgEquiv.apply_symm_apply, map_smul, SetLike.val_smul]
        exact centreBracket_smul_left c (he f) (he g))))
      (fun f g g' => e.injective (Subtype.ext (by
        simp only [AlgEquiv.apply_symm_apply, map_add, Subalgebra.coe_add]
        rw [centreBracket_swap (add_mem (he g) (he g')) (he f),
          centreBracket_add_left (he g) (he g') (he f), centreBracket_swap (he g) (he f),
          centreBracket_swap (he g') (he f), neg_add])))
      (fun c f g => e.injective (Subtype.ext (by
        simp only [AlgEquiv.apply_symm_apply, map_smul, SetLike.val_smul]
        rw [centreBracket_swap (Subalgebra.smul_mem _ (he g) c) (he f),
          centreBracket_smul_left c (he g) (he f), centreBracket_swap (he g) (he f), smul_neg])))
  bracket_self f := by
    refine (lCenterEquiv hC hl hodd hd hζ hw).injective (Subtype.ext ?_)
    simp only [LinearMap.mk₂_apply, AlgEquiv.apply_symm_apply, map_zero, ZeroMemClass.coe_zero]
    have he := coe_lCenterEquiv_mem_center hC hl hodd hd hζ hw
    exact congrArg Subtype.val
      ((centrePoisson k C ζ).bracket_self ⟨_, he f⟩)
  jacobi f g h := by
    refine (lCenterEquiv hC hl hodd hd hζ hw).injective (Subtype.ext ?_)
    simp only [LinearMap.mk₂_apply, AlgEquiv.apply_symm_apply, map_add, Subalgebra.coe_add]
    have he := coe_lCenterEquiv_mem_center hC hl hodd hd hζ hw
    exact congrArg Subtype.val
      ((centrePoisson k C ζ).jacobi ⟨_, he f⟩ ⟨_, he g⟩ ⟨_, he h⟩)
  leibniz f g h := by
    refine (lCenterEquiv hC hl hodd hd hζ hw).injective (Subtype.ext ?_)
    simp only [LinearMap.mk₂_apply, AlgEquiv.apply_symm_apply, map_add, map_mul,
      Subalgebra.coe_add, Subalgebra.coe_mul]
    have he := coe_lCenterEquiv_mem_center hC hl hodd hd hζ hw
    exact congrArg Subtype.val
      ((centrePoisson k C ζ).leibniz ⟨_, he f⟩ ⟨_, he g⟩ ⟨_, he h⟩)

/-- The bracket in coordinates is the bracket of the centre. -/
theorem coe_lCenterEquiv_bracket
    (f g : AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))) :
    (lCenterEquiv hC hl hodd hd hζ hw ((lCenterBracket hC hl hodd hd hζ hw).bracket f g) :
        deConciniKacSpecialization k C ζ) =
      centreBracket (lCenterEquiv hC hl hodd hd hζ hw f :
          deConciniKacSpecialization k C ζ)
        (lCenterEquiv hC hl hodd hd hζ hw g :
          deConciniKacSpecialization k C ζ) := by
  simp [lCenterBracket]

omit hw in
/-- **The bracket of `E_β ^ l` and `F_β ^ l`.** -/
theorem exists_centreBracket_posRootVector_negRootVector (r : Fin w.length) :
    ∃ c : k, c ≠ 0 ∧
      centreBracket (deConciniKacSpecialization.posRootVector k C ζ w r ^ l)
          (deConciniKacSpecialization.negRootVector k C ζ w r ^ l) =
        c • (deConciniKacSpecialization.K k C ζ
            ((l : ℤ) • C.wordRoot w r) -
          deConciniKacSpecialization.K k C ζ
            ((l : ℤ) • -C.wordRoot w r)) := by
  have hgood := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
  rw [(specRootVector_eq_foldr hgood hC w r).1, (specRootVector_eq_foldr hgood hC w r).2,
    CartanDatum.wordRoot, ← foldr_pow, ← foldr_pow]
  set T : I → _ := braidSpec (k := k) (ζ := ζ) hC hgood
  have hTK : ∀ i ν, T i (deConciniKacSpecialization.K k C ζ ν) =
      deConciniKacSpecialization.K k C ζ (C.rootLatticeReflection i ν) :=
    fun i => (braidSpec_self_values hC hgood i).2.2
  have hE : ∀ j, deConciniKacSpecialization.E k C ζ j ^ l ∈
      Subalgebra.center k (deConciniKacSpecialization k C ζ) ∧
    deConciniKacSpecialization.F k C ζ j ^ l ∈
      Subalgebra.center k (deConciniKacSpecialization k C ζ) := fun j => by
    obtain ⟨u, hu⟩ := C.exists_isLongestWord_iff.2 hC
    exact ⟨lCenter_le_center hC hl hodd hd hζ u
      (generator_pow_mem_lCenter hC hl hodd hd hζ hu j).1,
      lCenter_le_center hC hl hodd hd hζ u (generator_pow_mem_lCenter hC hl hodd hd hζ hu j).2⟩
  obtain ⟨c, hc0, hc⟩ := exists_dckPoisson_E_pow_F_pow hl hd hodd hζ hgood (w.get r)
  refine ⟨c, hc0, ?_⟩
  induction w.take r with
  | nil =>
    obtain ⟨hEj, hFj⟩ := hE (w.get r)
    rw [← dckLocalMk_localE, ← map_pow] at hEj ⊢
    rw [← dckLocalMk_localF, ← map_pow] at hFj ⊢
    rw [List.foldr_nil, List.foldr_nil, centreBracket_mk hEj hFj, hc, CartanDatum.wordProd_nil]
    simp [Finsupp.smul_single, ← Finsupp.single_neg]
  | cons i v ih =>
    rw [List.foldr_cons, List.foldr_cons, ← braidSpec_centreBracket hC hgood i
      (foldr_mem_center T v (hE _).1) (foldr_mem_center T v (hE _).2), ih, map_smul, map_sub,
      hTK, hTK, map_zsmul, map_zsmul, map_neg, CartanDatum.wordProd_cons]
    rfl

end Uq

end QuantumGroup
