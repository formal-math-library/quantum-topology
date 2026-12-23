/-
Tests for twisting maps of complexes of graded bimodules.
-/
import Canon.Lemmas.Soergel.Model.TwistMap
import Canon.Lemmas.FurtherTheory.SoergelTwist

/-!
# Tests for twisting maps

The maps that twist a direct sum are the degree-one cycles of the complex of homomorphisms; those
out of `Y[1]` are the degree-zero chain maps out of `Y`, and give their mapping cones. Examples are
the identity into a shift, a differential, multiplication by a variable and the two maps of a
crossing; counterexamples fail each of the conditions in turn.
-/

noncomputable section

namespace Soergel.BimoduleComplex.TwistMapSanity

open CategoryTheory TensorProduct MvPolynomial FurtherTheory.SoergelTwist

variable {k : Type} [CommRing k] {n : ℕ} {M N : BimoduleComplex k n}

/-! ### Twists and twisted differentials -/

/-- A linear map is a twisting map exactly when it is the datum of a cone. -/
theorem exists_iff_coneData (f : M.carrier →ₗ[k] N.carrier) :
    (∃ φ : TwistMap M N, φ.toFun = f) ↔ M.IsHom N 1 f ∧ N.d ∘ₗ f + f ∘ₗ M.d = 0 := by
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨⟨fun i => LinearMap.ext (φ.isBimodHom.xl i),
      fun i => LinearMap.ext (φ.isBimodHom.xr i), fun a b m hm => ?_⟩,
      LinearMap.ext fun m => ?_⟩
    · simpa using φ.isBimodHom.mem a b m hm
    · simpa [add_comm] using φ.anti m
  · rintro ⟨hf, hd⟩
    refine ⟨⟨f, ⟨fun i m => LinearMap.congr_fun (hf.1 i) m,
      fun i m => LinearMap.congr_fun (hf.2.1 i) m, fun a b m hm => ?_⟩, fun m => ?_⟩, rfl⟩
    · simpa using hf.2.2 a b m hm
    · simpa [add_comm] using LinearMap.congr_fun hd m

/-- A map of bimodules of bidegree `(0, 1)` is a twisting map exactly when, placed below the
diagonal of the differential of `M ⊕ N`, it gives an operator of square zero: the Maurer–Cartan
equation. -/
theorem exists_iff_twisted_square (f : M.carrier →ₗ[k] N.carrier)
    (hf : IsBimodHom M N 0 1 f) :
    (∃ φ : TwistMap M N, φ.toFun = f) ↔
      ∀ x y, f (M.d x) + N.d (f x + N.d y) = 0 := by
  constructor
  · rintro ⟨φ, rfl⟩ x y
    rw [map_add, N.d_d_apply, add_zero]
    exact φ.anti x
  · intro h
    refine ⟨⟨f, hf, fun m => ?_⟩, rfl⟩
    simpa using h m 0

/-- The zero map is a twisting map. -/
theorem exists_zero_toFun : ∃ φ : TwistMap M N, φ.toFun = 0 :=
  ⟨⟨0, ⟨fun _ _ => by simp, fun _ _ => by simp, fun _ _ _ _ => by simp⟩, fun _ => by simp⟩, rfl⟩

/-- The twisting maps are closed under sums. -/
theorem exists_add_toFun (φ ψ : TwistMap M N) :
    ∃ χ : TwistMap M N, χ.toFun = φ.toFun + ψ.toFun := by
  refine ⟨⟨φ.toFun + ψ.toFun, ⟨fun i m => ?_, fun i m => ?_, fun p q m hm => ?_⟩, fun m => ?_⟩,
    rfl⟩
  · simp [φ.isBimodHom.xl, ψ.isBimodHom.xl]
  · simp [φ.isBimodHom.xr, ψ.isBimodHom.xr]
  · exact add_mem (φ.isBimodHom.mem p q m hm) (ψ.isBimodHom.mem p q m hm)
  · simp only [LinearMap.add_apply, map_add]
    rw [add_add_add_comm, φ.anti, ψ.anti, add_zero]

/-- For a bimodule map `h` of bidegree `(0, 0)` the difference `d ∘ h - h ∘ d` is a twisting map:
the boundaries in the complex of homomorphisms are cycles. -/
theorem exists_boundary (h : M.carrier →ₗ[k] N.carrier) (hh : IsBimodHom M N 0 0 h) :
    ∃ φ : TwistMap M N, φ.toFun = N.d ∘ₗ h - h ∘ₗ M.d := by
  refine ⟨⟨N.d ∘ₗ h - h ∘ₗ M.d, ⟨fun i m => ?_, fun i m => ?_, fun p q m hm => ?_⟩, fun m => ?_⟩,
    rfl⟩
  · simp [hh.xl, N.d_xl_apply, M.d_xl_apply]
  · simp [hh.xr, N.d_xr_apply, M.d_xr_apply]
  · refine sub_mem ?_ ?_
    · simpa using N.d_mem _ _ _ (hh.mem p q m hm)
    · simpa using hh.mem _ _ _ (M.d_mem p q m hm)
  · simp [M.d_d_apply, N.d_d_apply]

/-- A twisting map raises the homological degree by one and keeps the internal degree. -/
theorem mem_piece (φ : TwistMap M N) {a b : ℤ} {m : M.carrier} (hm : m ∈ M.piece a b) :
    φ.toFun m ∈ N.piece a (b + 1) := by
  simpa using φ.isBimodHom.mem a b m hm

/-- A map commuting with the differentials is a twisting map only if twice its composite with the
differential vanishes. -/
theorem two_smul_eq_zero_of_comm (φ : TwistMap M N)
    (h : ∀ m, φ.toFun (M.d m) = N.d (φ.toFun m)) (m : M.carrier) :
    (2 : k) • N.d (φ.toFun m) = 0 := by
  rw [two_smul]
  simpa [h] using φ.anti m

/-! ### Degree-zero chain maps and their mapping cones -/

/-- The twisting maps from `Y[1]` to `Z` are exactly the chain maps of degree zero from `Y`
to `Z`. -/
theorem exists_shift_down_iff_chainMap (Y Z : BimoduleComplex k n)
    (g : Y.carrier →ₗ[k] Z.carrier) :
    (∃ φ : TwistMap (Y.shift 0 (-1)) Z, φ.toFun = g) ↔
      Y.IsHom Z 0 g ∧ g ∘ₗ Y.d = Z.d ∘ₗ g := by
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨⟨fun i => LinearMap.ext (φ.isBimodHom.xl i),
      fun i => LinearMap.ext (φ.isBimodHom.xr i), fun a b m hm => ?_⟩,
      LinearMap.ext fun m => ?_⟩
    · have h := φ.isBimodHom.mem a (b - 1) m
        ((mem_shift_down_piece Y a (b - 1) m).2 (by rwa [sub_add_cancel]))
      rw [add_zero, sub_add_cancel] at h
      rw [add_zero]
      exact h
    · have e : φ.toFun ((Y.shift 0 (-1)).d m) = -φ.toFun (Y.d m) :=
        (congrArg φ.toFun (shift_down_d Y m)).trans (map_neg φ.toFun (Y.d m))
      exact neg_add_eq_zero.1 ((congrArg (· + Z.d (φ.toFun m)) e).symm.trans (φ.anti m))
  · rintro ⟨hg, hc⟩
    refine ⟨⟨g, ⟨fun i m => LinearMap.congr_fun (hg.1 i) m,
      fun i m => LinearMap.congr_fun (hg.2.1 i) m, fun a b m hm => ?_⟩, fun m => ?_⟩, rfl⟩
    · have h := hg.2.2 a (b + 1) m ((mem_shift_down_piece Y a b m).1 hm)
      rw [add_zero] at h
      rw [add_zero]
      exact h
    · have e : g ((Y.shift 0 (-1)).d m) = -Z.d (g m) :=
        (congrArg g (shift_down_d Y m)).trans
          ((map_neg g (Y.d m)).trans (congrArg Neg.neg (LinearMap.congr_fun hc m)))
      exact (congrArg (· + Z.d (g m)) e).trans (neg_add_cancel _)

/-- For a chain map `g : Y → Z` of degree zero, `(Y[1] → Z)` is the usual mapping cone: in each
internal degree it is Mathlib's mapping cone of the restriction of `g`. -/
theorem exists_mappingCone (Y Z : BimoduleComplex k n) (g : Y.carrier →ₗ[k] Z.carrier)
    (hg : Y.IsHom Z 0 g) (hc : g ∘ₗ Y.d = Z.d ∘ₗ g) :
    ∃ (φ : TwistMap (Y.shift 0 (-1)) Z) (hf : (Y.shift 0 (-1)).IsHom Z 1 φ.toFun)
      (hd : Z.d ∘ₗ φ.toFun + φ.toFun ∘ₗ (Y.shift 0 (-1)).d = 0), φ.toFun = g ∧
      ∀ a, Nonempty ((cone (Y.shift 0 (-1)) Z φ.toFun hf hd).strand a ≅
        CochainComplex.mappingCone (strandMap hg hc a)) := by
  obtain ⟨φ, rfl⟩ := (exists_shift_down_iff_chainMap Y Z g).2 ⟨hg, hc⟩
  obtain ⟨hf, hd⟩ := (exists_iff_coneData φ.toFun).1 ⟨φ, rfl⟩
  exact ⟨φ, hf, hd, rfl, fun a => ⟨coneMappingConeIso Y Z φ.toFun hg hc hf hd a⟩⟩

/-- The twisted differential of the identity `Y[1] → Y` has no homology. -/
theorem exists_id_cone_exact (Y : BimoduleComplex k n) :
    ∃ φ : TwistMap (Y.shift 0 (-1)) Y, φ.toFun = (LinearMap.id : Y.carrier →ₗ[k] Y.carrier) ∧
      ∀ x y, (Y.shift 0 (-1)).d x = 0 → φ.toFun x + Y.d y = 0 →
        ∃ x' y', (Y.shift 0 (-1)).d x' = x ∧ φ.toFun x' + Y.d y' = y := by
  obtain ⟨φ, hφ⟩ := (exists_shift_down_iff_chainMap Y Y LinearMap.id).2
    ⟨⟨fun _ => rfl, fun _ => rfl, fun a b m hm => by rw [add_zero]; exact hm⟩, rfl⟩
  refine ⟨φ, hφ, fun x y _ hy => ⟨y, 0, ?_, ?_⟩⟩
  · have hy' := (congrArg (· + Y.d y) (LinearMap.congr_fun hφ x)).symm.trans hy
    exact (shift_down_d Y y).trans (eq_neg_of_add_eq_zero_left hy').symm
  · rw [map_zero, add_zero]
    exact LinearMap.congr_fun hφ y

/-- Multiplication by `x` from `ℚ[x]` moved up by two internal and down by one homological degree
is a twisting map. It is injective and misses `1`: the twisted complex resolves `ℚ[x]/(x)`. -/
theorem exists_variable_cone :
    ∃ φ : TwistMap ((regular ℚ 1).shift 2 (-1)) (regular ℚ 1),
      (∀ f : MvPolynomial (Fin 1) ℚ, φ.toFun f = MvPolynomial.X 0 * f) ∧
        Function.Injective φ.toFun ∧
        ¬ ∃ f, φ.toFun f = (1 : MvPolynomial (Fin 1) ℚ) := by
  refine ⟨⟨(regular ℚ 1).xl 0, ⟨fun i m => (regular ℚ 1).xl_comm_apply 0 i m,
    fun i m => (regular ℚ 1).xl_xr_comm_apply 0 i m, fun p q m hm => ?_⟩, fun m => ?_⟩,
    fun f => rfl, fun u v h => ?_, ?_⟩
  · have h := (regular ℚ 1).xl_mem 0 (p - 2) (q - -1) m hm
    rw [sub_add_cancel, sub_neg_eq_add] at h
    rw [add_zero]
    exact h
  · have e : ((regular ℚ 1).shift 2 (-1)).d = 0 := shift_d_eq_zero _ _ _ rfl
    rw [e, LinearMap.zero_apply]
    exact (congrArg (· + _) (map_zero ((regular ℚ 1).xl 0))).trans (zero_add _)
  · exact mul_left_cancel₀ (a := (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ))
      (MvPolynomial.X_ne_zero 0) (b := u) (c := v) h
  · rintro ⟨(f : MvPolynomial (Fin 1) ℚ), hf⟩
    have h := congrArg MvPolynomial.constantCoeff
      (show (MvPolynomial.X 0 * f : MvPolynomial (Fin 1) ℚ) = 1 from hf)
    simp at h

/-! ### Examples with differentials, and crossings -/

/-- The identity from a complex into its shift by one homological degree is a twisting map. -/
theorem exists_shift_up_id (M : BimoduleComplex k n) :
    ∃ φ : TwistMap M (M.shift 0 1), φ.toFun = (LinearMap.id : M.carrier →ₗ[k] M.carrier) := by
  refine ⟨⟨LinearMap.id, isBimodHom_id_shift M 0 1, fun m => ?_⟩, rfl⟩
  change M.d m + (((1 : ℤ).negOnePow : ℤ) : k) • M.d m = 0
  simp

/-- The differential of a complex is a twisting map of the complex to itself. -/
theorem exists_differential (M : BimoduleComplex k n) : ∃ φ : TwistMap M M, φ.toFun = M.d := by
  refine ⟨⟨M.d, ⟨M.d_xl_apply, M.d_xr_apply, fun p q m hm => ?_⟩, fun m => ?_⟩, rfl⟩
  · simpa using M.d_mem p q m hm
  · simp [M.d_d_apply]

/-- Every complex is the sum of its shifted terms twisted by its differential, which is a twisting
map of that sum to itself with square zero. -/
theorem exists_differential_termSum (M : BimoduleComplex k n) :
    ∃ φ : TwistMap (termSum M) (termSum M), (∀ m : M.carrier, φ.toFun m = M.d m) ∧
      ∀ m : M.carrier, (termSum M).d m = 0 ∧ φ.toFun (φ.toFun m) = 0 := by
  refine ⟨⟨(M.d : (termSum M).carrier →ₗ[k] (termSum M).carrier),
    ⟨M.d_xl_apply, M.d_xr_apply, fun p q m hm => ?_⟩, fun m => ?_⟩, fun _ => rfl,
    fun m => ⟨rfl, M.d_d_apply m⟩⟩
  · change M.d m ∈ M.piece (p + 0) (q + 1)
    rw [add_zero]
    exact M.d_mem p q m hm
  · change M.d (0 : M.carrier) + 0 = 0
    rw [map_zero, add_zero]

/-- The multiplication map of a positive crossing is a twisting map, not zero over `ℚ`, and its
cone is the Rouquier complex of the crossing. -/
theorem exists_positive_crossing (i : Fin (n - 1)) :
    ∃ (φ : TwistMap (soergel ℚ n i) ((regular ℚ n).shift (-1) 1))
      (hf : (soergel ℚ n i).IsHom ((regular ℚ n).shift (-1) 1) 1 φ.toFun)
      (hd : ((regular ℚ n).shift (-1) 1).d ∘ₗ φ.toFun + φ.toFun ∘ₗ (soergel ℚ n i).d = 0),
      φ.toFun ≠ 0 ∧
        cone (soergel ℚ n i) ((regular ℚ n).shift (-1) 1) φ.toFun hf hd = positiveEH ℚ n i := by
  have hf : (soergel ℚ n i).IsHom ((regular ℚ n).shift (-1) 1) 1 (mulMap ℚ n i) :=
    ⟨mulMap_comp_xl ℚ n i, mulMap_comp_xr ℚ n i, fun a b m hm => by
      have h := mulMap_mem ℚ n i _ _ m hm
      rwa [show a + 1 = a - -1 by ring, show b = b + 1 - 1 by ring] at h⟩
  obtain ⟨φ, hφ⟩ := (exists_iff_coneData (M := soergel ℚ n i)
    (N := (regular ℚ n).shift (-1) 1) (mulMap ℚ n i)).2
    ⟨hf, comp_add_comp_eq_zero _ _ _ rfl (shift_d_eq_zero _ _ _ rfl)⟩
  obtain ⟨hf', hd'⟩ := (exists_iff_coneData φ.toFun).1 ⟨φ, rfl⟩
  refine ⟨φ, hf', hd', fun h0 => ?_, ?_⟩
  · have h1 : mulMap ℚ n i (1 ⊗ₜ[invariants ℚ n i] 1) = 0 :=
      LinearMap.congr_fun (hφ.symm.trans h0) _
    rw [mulMap_tmul, mul_one] at h1
    exact one_ne_zero h1
  · revert hf' hd'
    rw [hφ]
    intro hf' hd'
    rfl

/-- The map `1 ↦ x_i ⊗ 1 - 1 ⊗ x_(i+1)` of a negative crossing is a twisting map, and its cone
is the Rouquier complex of the crossing. -/
theorem exists_negative_crossing (i : Fin (n - 1)) :
    ∃ (φ : TwistMap ((regular k n).shift 1 (-1)) (soergel k n i))
      (hf : ((regular k n).shift 1 (-1)).IsHom (soergel k n i) 1 φ.toFun)
      (hd : (soergel k n i).d ∘ₗ φ.toFun + φ.toFun ∘ₗ ((regular k n).shift 1 (-1)).d = 0),
      cone ((regular k n).shift 1 (-1)) (soergel k n i) φ.toFun hf hd = negativeEH k n i := by
  have hf : ((regular k n).shift 1 (-1)).IsHom (soergel k n i) 1 (unitMap k n i) :=
    ⟨unitMap_comp_xl k n i, unitMap_comp_xr k n i, fun a b m hm => by
      have h := unitMap_mem k n i _ _ m hm
      rwa [show a - 1 + 1 = a by ring, show b - -1 = b + 1 by ring] at h⟩
  obtain ⟨φ, hφ⟩ := (exists_iff_coneData (M := (regular k n).shift 1 (-1))
    (N := soergel k n i) (unitMap k n i)).2
    ⟨hf, comp_add_comp_eq_zero _ _ _ (shift_d_eq_zero _ _ _ rfl) rfl⟩
  obtain ⟨hf', hd'⟩ := (exists_iff_coneData φ.toFun).1 ⟨φ, rfl⟩
  refine ⟨φ, hf', hd', ?_⟩
  revert hf' hd'
  rw [hφ]
  intro hf' hd'
  rfl

/-! ### Maps that fail the conditions -/

/-- The identity of the polynomial ring is no twisting map: it keeps the homological degree. -/
theorem not_exists_id :
    ¬ ∃ φ : TwistMap (regular ℚ 1) (regular ℚ 1), φ.toFun = LinearMap.id := by
  rintro ⟨φ, hφ⟩
  have h := φ.isBimodHom.mem 0 0 _ one_mem_piece
  rw [hφ] at h
  exact one_not_mem_piece (n := 1) (by norm_num) h

/-- A map of bidegree `(0, 1)` that commutes with non-zero differentials is no twisting map: on
the cone of the identity of `ℚ[x]`, the sign of the homological degree, into the shift. -/
theorem not_exists_commuting :
    IsBimodHom idCone (idCone.shift 0 1) 0 1 idConeSign ∧
      (∀ m, idConeSign (idCone.d m) = (idCone.shift 0 1).d (idConeSign m)) ∧
      ¬ ∃ φ : TwistMap idCone (idCone.shift 0 1), φ.toFun = idConeSign := by
  refine ⟨idConeSign_isBimodHom, idConeSign_d, ?_⟩
  rintro ⟨φ, hφ⟩
  let v : idCone.carrier := ((1, 0) : MvPolynomial (Fin 1) ℚ × MvPolynomial (Fin 1) ℚ)
  have h := φ.anti v
  rw [hφ] at h
  replace h := (congrArg (idConeSign (idCone.d v) + ·) (idConeSign_d v)).trans h
  have e := (congrArg idConeSign (idCone_d_apply 1 0)).symm
  have h' := (congrArg₂ (· + ·) e e).trans h
  have h2 : (1 : MvPolynomial (Fin 1) ℚ) + 1 = 0 := congrArg Prod.snd h'
  norm_num at h2

/-- Multiplication by `x` is a twisting map only if the shift makes up its internal degree. -/
theorem not_exists_internal_degree :
    ¬ ∃ φ : TwistMap (regular ℚ 1) ((regular ℚ 1).shift 0 1),
      φ.toFun = (regular ℚ 1).xl 0 := by
  rintro ⟨φ, hφ⟩
  have h := φ.isBimodHom.mem 0 0 _ one_mem_piece
  rw [hφ] at h
  change (MvPolynomial.X 0 * 1 : MvPolynomial (Fin 1) ℚ) ∈
    (regular ℚ 1).piece (0 + 0 - 0) (0 + 1 - 1) at h
  norm_num at h
  exact not_mem_piece_of_ne (X_mem_polyPiece ℚ 1 0) (MvPolynomial.X_ne_zero 0) (by norm_num) h

/-- If a twisting map from the polynomial ring to the shifted ring with permuted actions fixes
every polynomial, both permutations fix every variable. -/
theorem X_eq_of_fix (l r : Fin n → Fin n)
    (φ : TwistMap (regular k n) ((polyBimod k l r).shift 0 1))
    (hφ : ∀ f : MvPolynomial (Fin n) k, φ.toFun f = f) (i : Fin n) :
    (MvPolynomial.X i : MvPolynomial (Fin n) k) = MvPolynomial.X (l i) ∧
      (MvPolynomial.X i : MvPolynomial (Fin n) k) = MvPolynomial.X (r i) := by
  constructor
  · have h := (regular_xl_apply i (1 : MvPolynomial (Fin n) k)).symm.trans
      ((hφ ((regular k n).xl i (1 : MvPolynomial (Fin n) k))).symm.trans
        ((φ.isBimodHom.xl i (1 : MvPolynomial (Fin n) k)).trans
          ((congrArg (((polyBimod k l r).shift 0 1).xl i) (hφ 1)).trans
            (polyBimod_shift_xl_apply l r 0 1 i 1))))
    exact ((mul_one (MvPolynomial.X i : MvPolynomial (Fin n) k)).symm.trans h).trans
      (mul_one (MvPolynomial.X (l i) : MvPolynomial (Fin n) k))
  · have h := (regular_xr_apply i (1 : MvPolynomial (Fin n) k)).symm.trans
      ((hφ ((regular k n).xr i (1 : MvPolynomial (Fin n) k))).symm.trans
        ((φ.isBimodHom.xr i (1 : MvPolynomial (Fin n) k)).trans
          ((congrArg (((polyBimod k l r).shift 0 1).xr i) (hφ 1)).trans
            (polyBimod_shift_xr_apply l r 0 1 i 1))))
    exact ((mul_one (MvPolynomial.X i : MvPolynomial (Fin n) k)).symm.trans h).trans
      (mul_one (MvPolynomial.X (r i) : MvPolynomial (Fin n) k))

/-- The identity of `ℚ[x, y]` is no twisting map into the ring with the right actions exchanged:
it respects the left action and the degrees only. -/
theorem not_exists_left_linear_only :
    ¬ ∃ φ : TwistMap (regular ℚ 2) ((polyBimod ℚ id (Equiv.swap 0 1)).shift 0 1),
      ∀ f : MvPolynomial (Fin 2) ℚ, φ.toFun f = f := by
  rintro ⟨φ, hφ⟩
  have h := (X_eq_of_fix id (Equiv.swap (0 : Fin 2) 1) φ hφ 0).2
  rw [Equiv.swap_apply_left, MvPolynomial.X_inj] at h
  exact zero_ne_one h

/-- The identity of `ℚ[x, y]` is no twisting map into the ring with the left actions exchanged:
it respects the right action and the degrees only. -/
theorem not_exists_right_linear_only :
    ¬ ∃ φ : TwistMap (regular ℚ 2) ((polyBimod ℚ (Equiv.swap 0 1) id).shift 0 1),
      ∀ f : MvPolynomial (Fin 2) ℚ, φ.toFun f = f := by
  rintro ⟨φ, hφ⟩
  have h := (X_eq_of_fix (Equiv.swap (0 : Fin 2) 1) id φ hφ 0).1
  rw [Equiv.swap_apply_left, MvPolynomial.X_inj] at h
  exact zero_ne_one h

end Soergel.BimoduleComplex.TwistMapSanity

end
