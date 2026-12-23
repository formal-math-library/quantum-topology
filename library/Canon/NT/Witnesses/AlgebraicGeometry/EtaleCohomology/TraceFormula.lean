import Canon.AlgebraicGeometry.EtaleCohomology.TraceFormula
import Canon.AlgebraicGeometry.EtaleCohomology.TraceFormula.Sanity

open CategoryTheory Limits TraceFormulaSanity

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.EtaleCohomology.TraceFormula

/-- Complexes over `ℤ/ℓⁿ` read over `ℤ_ℓ`. -/
local notation "res[" ℓ ", " n "]" =>
  Functor.mapHomologicalComplex (ModuleCat.restrictScalars (PadicInt.toZModPow (p := ℓ) n))
    (ComplexShape.up ℤ)

/-- One copy of the ring in degree `0`. -/
abbrev dZero : ℤ → ℕ := fun r => if r = 0 then 1 else 0

theorem diagComplex_dZero_isPerfect (R : Type) [CommRing R] : (diagComplex R dZero).IsPerfect := by
  have hz : ∀ i : ℤ, i ≠ 0 → IsZero ((diagComplex R dZero).X i) := fun i hi =>
    @ModuleCat.isZero_of_subsingleton R _ _ (by
      change Subsingleton (Fin (dZero i) → R)
      rw [show dZero i = 0 from if_neg hi]
      infer_instance)
  refine ⟨⟨0, 0, ?_, ?_⟩, fun r => ⟨?_, ?_⟩⟩
  · rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact hz i (by omega)
  · rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    exact hz i (by omega)
  · exact (inferInstance : Module.Finite R (Fin (dZero r) → R))
  · exact (inferInstance : Module.Projective R (Fin (dZero r) → R))

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Reduction `ℤ/ℓ^{n+2} → ℤ/ℓ^{n+1}`. -/
abbrev red (n : ℕ) : ZMod (ℓ ^ (n + 1 + 1)) →+* ZMod (ℓ ^ (n + 1)) :=
  ZMod.castHom (pow_dvd_pow ℓ (Nat.le_succ _)) _

theorem red_toZModPow (n : ℕ) (x : ℤ_[ℓ]) :
    red ℓ n (PadicInt.toZModPow (n + 1 + 1) x) = PadicInt.toZModPow (n + 1) x :=
  RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow (n + 1) (n + 1 + 1) (Nat.le_succ _)) x

/-- The kernel of reduction is `ℓ^{n+1} ℤ/ℓ^{n+2}`. -/
theorem red_eq_zero_iff (n : ℕ) (x : ZMod (ℓ ^ (n + 1 + 1))) :
    red ℓ n x = 0 ↔ ∃ y, (ℓ : ZMod (ℓ ^ (n + 1 + 1))) ^ (n + 1) * y = x := by
  constructor
  · intro h
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at h
    obtain ⟨q, hq⟩ := h
    exact ⟨q, by rw [← ZMod.natCast_zmod_val x, hq]; push_cast; ring⟩
  · rintro ⟨y, rfl⟩
    rw [map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

/-- The complex `ℤ/ℓ^{n+1}` in degree `0`. -/
abbrev pointComplex (n : ℕ) : CochainComplex (ModuleCat.{0} (ZMod (ℓ ^ (n + 1)))) ℤ :=
  diagComplex _ dZero

/-- Reduction `(ℤ/ℓ^{n+2})^k → (ℤ/ℓ^{n+1})^k`, a `ℤ_ℓ`-linear map. -/
def redLin (n k : ℕ) :
    (ModuleCat.restrictScalars (PadicInt.toZModPow (p := ℓ) (n + 1 + 1))).obj
        (ModuleCat.of _ (Fin k → ZMod (ℓ ^ (n + 1 + 1)))) →ₗ[ℤ_[ℓ]]
      (ModuleCat.restrictScalars (PadicInt.toZModPow (p := ℓ) (n + 1))).obj
        (ModuleCat.of _ (Fin k → ZMod (ℓ ^ (n + 1)))) where
  toFun v := fun i => red ℓ n ((show Fin k → ZMod (ℓ ^ (n + 1 + 1)) from v) i)
  map_add' v w := funext fun i => map_add (red ℓ n) (v i) (w i)
  map_smul' c v := funext fun i => by
    change red ℓ n (PadicInt.toZModPow (n + 1 + 1) c * v i) =
      PadicInt.toZModPow (n + 1) c * red ℓ n (v i)
    rw [map_mul, red_toZModPow]

/-- Degreewise reduction `P_{n+1} → P_n` of the complexes read over `ℤ_ℓ`. -/
def redHom (n : ℕ) :
    (res[ℓ, n + 1 + 1]).obj (pointComplex ℓ (n + 1)) ⟶ (res[ℓ, n + 1]).obj (pointComplex ℓ n) where
  f r := ConcreteCategory.ofHom (C := ModuleCat ℤ_[ℓ])
    (X := ((res[ℓ, n + 1 + 1]).obj (pointComplex ℓ (n + 1))).X r)
    (Y := ((res[ℓ, n + 1]).obj (pointComplex ℓ n)).X r) (redLin ℓ n (dZero r))
  comm' _ _ _ := by
    simp only [Functor.mapHomologicalComplex_obj_d, Functor.map_zero]
    exact comp_zero.trans zero_comp.symm

/-- The `ℓ`-adic system of perfect models of a point: `ℤ/ℓ^{n+1}` in degree `0`, its own perfect
model, with reduction as transitions and as `τ_n`; its limit is `P•(Spec k̄, ℤ_ℓ) = ℤ_ℓ[0]`.
Original citation: Milne (2013), Lectures on Étale Cohomology, p. 171.
See more: Stacks Project, Tag 03V4. -/
def adicPointSystem : CochainComplex.AdicPerfectSystem ℓ (pointComplex ℓ) (redHom ℓ) where
  model _ := idModel _ _ (diagComplex_dZero_isPerfect _)
  transition := redHom ℓ
  surjective n r v :=
    ⟨fun i => (ZMod.ringHom_surjective (red ℓ n) (v i)).choose,
      funext fun i => (ZMod.ringHom_surjective (red ℓ n) (v i)).choose_spec⟩
  ker_eq n r := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    change (fun i => red ℓ n (v i)) = 0 ↔ _
    rw [funext_iff]
    simp only [Pi.zero_apply, red_eq_zero_iff]
    constructor
    · intro h
      choose y hy using h
      exact ⟨y, funext fun i => by
        change PadicInt.toZModPow (n + 1 + 1) ((ℓ : ℤ_[ℓ]) ^ (n + 1)) * y i = v i
        rw [map_pow, map_natCast, hy]⟩
    · rintro ⟨y, rfl⟩ i
      refine ⟨y i, ?_⟩
      change _ = PadicInt.toZModPow (n + 1 + 1) ((ℓ : ℤ_[ℓ]) ^ (n + 1)) * y i
      rw [map_pow, map_natCast]
  compat _ := Homotopy.ofEq (by simp [idModel])

/-- The degree-`0` term of the first model of `adicPointSystem` is `ℤ/ℓ`, which is nonzero. -/
theorem adicPointSystem_model_zero_nontrivial :
    Nontrivial ↑(((adicPointSystem ℓ).model 0).complex.X 0) := by
  change Nontrivial (Fin 1 → ZMod (ℓ ^ (0 + 1)))
  have : Fact (1 < ℓ ^ (0 + 1)) := ⟨by simpa using (Fact.out : ℓ.Prime).one_lt⟩
  infer_instance

/-- The `3`-adic system of perfect models of a point: `ℤ/3^{n+1}` in degree `0` with reduction as
transitions, the instance of `adicPointSystem` at `ℓ = 3`. Its limit is `ℤ_3` in degree `0`.
Original citation: Milne, Lectures on Étale Cohomology, p. 171.
See more: Stacks Project, Tag 03V4 (`P•(U, ℤ_ℓ)` for `U` a point); Sharifi, Homological Algebra,
Example 1.4.39; Sharifi, Abstract Algebra, Example 9.4.37. -/
def adicPointSystemThree : CochainComplex.AdicPerfectSystem 3 (pointComplex 3) (redHom 3) :=
  adicPointSystem 3

end NT.Witnesses.AlgebraicGeometry.EtaleCohomology.TraceFormula
