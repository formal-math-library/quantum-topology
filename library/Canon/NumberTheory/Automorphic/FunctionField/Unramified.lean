import Canon.RepresentationTheory.Smooth.SphericalHecke.Unramified
import Canon.NumberTheory.Automorphic.FunctionField.CuspForm
import Canon.LinearAlgebra.TensorProduct.Restricted

open Matrix Matrix.GeneralLinearGroup Filter

noncomputable section

universe u

namespace Rat.AdelicGL2

local notation "𝔸f" => IsDedekindDomain.FiniteAdeleRing ℤ ℚ
local notation "𝐆" => GL (Fin 2) ℝ × GL (Fin 2) 𝔸f

/-- The maximal compact subgroup `K = O(2) × ∏_p GL_2(ℤ_p)` of `GL_2(A) = GL_2(ℝ) × GL_2(A^f)`: the
set `maximalCompact` as a subgroup (`O(2)`, not `SO(2)`).
See more: frenkel-lectures-langlands-cft, §1.6, p. 18, prose.
Catalogue: rt-def-maximal-compact-subgroup-gl2-adeles. -/
def maximalCompactSubgroup : Subgroup 𝐆 where
  carrier := maximalCompact
  one_mem' := ⟨by rw [Prod.fst_one, Units.val_one]; exact one_mem _, fun i j v => by
    rw [Prod.snd_one, inv_one, Units.val_one, Matrix.one_apply]
    split_ifs <;> exact ⟨by first | exact one_mem _ | exact zero_mem _,
      by first | exact one_mem _ | exact zero_mem _⟩⟩
  mul_mem' {a b} ha hb := by
    have e : ∀ (c d : GL (Fin 2) 𝔸f) (i j : Fin 2) (v : IsDedekindDomain.HeightOneSpectrum ℤ),
        (c * d) i j v = c i 0 v * d 0 j v + c i 1 v * d 1 j v := fun c d i j v => by
      rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]; rfl
    refine ⟨by rw [Prod.fst_mul, Units.val_mul]; exact mul_mem ha.1 hb.1, fun i j v => ?_⟩
    rw [Prod.snd_mul, _root_.mul_inv_rev, e, e]
    exact ⟨add_mem (mul_mem (ha.2 i 0 v).1 (hb.2 0 j v).1) (mul_mem (ha.2 i 1 v).1 (hb.2 1 j v).1),
      add_mem (mul_mem (hb.2 i 0 v).2 (ha.2 0 j v).2) (mul_mem (hb.2 i 1 v).2 (ha.2 1 j v).2)⟩
  inv_mem' {a} ha := ⟨by
      rw [Prod.fst_inv, Units.inv_eq_of_mul_eq_one_right (mem_unitaryGroup_iff.1 ha.1)]
      exact Unitary.star_mem ha.1,
    fun i j v => ⟨by rw [Prod.snd_inv]; exact (ha.2 i j v).2,
      by rw [Prod.snd_inv, inv_inv]; exact (ha.2 i j v).1⟩⟩

/-- `K' = ∏_p K'_p = K_0(N)`, `N = ∏_p p^{n_p}`: the `k` in the finite part `∏_p GL_2(ℤ_p)` of `K`
with `diag(N, 1) k diag(N, 1)⁻¹` (lower-left entry `c / N`) in it too, i.e. `c ≡ 0 mod N`.
See more: frenkel-lectures-langlands-cft, p. 20, prose.
Catalogue: rt-def-level-subgroup-k-p-invariant-vector-ramified-prime. -/
def levelSubgroup (N : ℕ+) : Subgroup (GL (Fin 2) 𝔸f) :=
  maximalCompactSubgroup.map (MonoidHom.snd _ _) ⊓
    (maximalCompactSubgroup.map (MonoidHom.snd _ _)).comap (MulAut.conj
      (fundamentalCocharacter 𝔸f 2 1 (Units.map (algebraMap ℚ 𝔸f).toMonoidHom
        (Units.mk0 ((N : ℕ) : ℚ) (by exact_mod_cast N.ne_zero))))).toMonoidHom

end Rat.AdelicGL2

/-- `K'_p = Γ₀(p^m) = {[[a, b], [c, d]] ∈ GL_2(ℤ_p) : c ≡ 0 mod p^m}`: the `k ∈ GL_2(ℤ_p)` with
`diag(p^m, 1) k diag(p^m, 1)⁻¹` (lower-left entry `p^{-m} c`) in `GL_2(ℤ_p)`.
See more: frenkel-lectures-langlands-cft, p. 20, prose.
Catalogue: rt-def-level-subgroup-k-p-invariant-vector-ramified-prime. -/
def Matrix.GeneralLinearGroup.padicGammaZero (p : ℕ) [Fact p.Prime] (m : ℕ) :
    Subgroup (GL (Fin 2) ℚ_[p]) :=
  (PadicInt.subring p).generalLinearGroup (Fin 2) ⊓
    ((PadicInt.subring p).generalLinearGroup (Fin 2)).comap (MulAut.conj
      (fundamentalCocharacter ℚ_[p] 2 1 (Units.mk0 (p : ℚ_[p])
        (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) ^ m))).toMonoidHom

/-- `n_p`: the least `m` with a nonzero `Γ₀(p^m)`-fixed vector (junk `0` if none).
See more: frenkel-lectures-langlands-cft, p. 20, prose.
Catalogue: rt-def-level-subgroup-k-p-invariant-vector-ramified-prime. -/
def Representation.conductorExponentGL2 {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (p : ℕ) [Fact p.Prime] (ρ : Representation k (GL (Fin 2) ℚ_[p]) V) : ℕ :=
  sInf {m | ρ.sphericalVectors (padicGammaZero p m) ≠ ⊥}

/-- `u` is upper unitriangular, a point of the unipotent radical `N` of the upper Borel.
See more: gaitsgory-outline-gl2, §5.3.2-5.3.4.
Catalogue: rt-def-adelic-double-quotient-good-y-classically. -/
def Matrix.GeneralLinearGroup.IsUnitriangular {R : Type*} [CommRing R] {n : ℕ}
    (u : GL (Fin n) R) : Prop :=
  (u : Matrix (Fin n) (Fin n) R).BlockTriangular id ∧ ∀ i, u i i = 1

namespace FunctionField

variable {k F : Type u} [Field k] [Field F] [Algebra k F] (E : Type u) [Field E] (n : ℕ)

/-- The local component `g ↦ g_x : GL_n(A) → GL_n(K_x)`.
See more: gaitsgory-outline-gl2, §5.3.2-5.3.4.
Catalogue: rt-def-adelic-double-quotient-good-y-classically. -/
def Place.localGL (x : Place k F) : GL (Fin n) (AdeleRing k F) →* GL (Fin n) x.Completion :=
  GeneralLinearGroup.map (RestrictedProduct.evalRingHom (fun y : Place k F => y.Completion) x)

variable (k F)

/-- `N(K) ⊆ GL_n(A)`: the rational upper unitriangular matrices.
See more: gaitsgory-outline-gl2, §5.3.2-5.3.4.
Catalogue: rt-def-adelic-double-quotient-good-y-classically. -/
def rationalUnipotent : Set (GL (Fin n) (AdeleRing k F)) :=
  {u | u ∈ rationalAdelicGL k F n ∧ IsUnitriangular u}

/-- The `g ∈ G(A)` ⸢good at `Y`⸣: `g_y ∈ N(K_y) G(O_y)` for `y ∈ Y` (the preimage of
`G(A^Y)/G(O^Y) × ∏_{y ∈ Y} N(K_y)/N(O_y)`); `Y = ∅` gives all of `G(A)`.
See more: gaitsgory-outline-gl2, §5.3.2-5.3.4.
Catalogue: rt-def-adelic-double-quotient-good-y-classically. -/
def goodAt (Y : Finset (Place k F)) : Set (GL (Fin n) (AdeleRing k F)) :=
  {g | ∀ y ∈ Y, ∃ u κ : GL (Fin n) y.Completion, IsUnitriangular u ∧
    κ ∈ y.integers.generalLinearGroup (Fin n) ∧ y.localGL n g = u * κ}

/-- `N(K)\G(A)/G(O)` ⸢good at `Y`⸣: the image of `goodAt n Y` in the double quotient.
See more: gaitsgory-outline-gl2, §5.3.2-5.3.4.
Catalogue: rt-def-adelic-double-quotient-good-y-classically. -/
def doubleQuotientGoodAt (Y : Finset (Place k F)) :
    Set (DoubleCoset.Quotient (rationalUnipotent k F n) (integralAdelicGL k F n : Set _)) :=
  Quotient.mk (DoubleCoset.setoid _ _) '' goodAt k F n Y

/-- The cover `N(K)\(G(A^Y)/G(O^Y) × ∏_{y ∈ Y} N(K_y))`: the image in `N(K)\G(A)/G(O^Y)`
(`G(O^Y)`: integral `κ` with `κ_y = 1` on `Y`) of the `g` with `g_y ∈ N(K_y)` for `y ∈ Y`.
See more: gaitsgory-outline-gl2, §5.3.2-5.3.4.
Catalogue: rt-def-adelic-double-quotient-good-y-classically. -/
def doubleQuotientGoodAtCover (Y : Finset (Place k F)) :
    Set (DoubleCoset.Quotient (rationalUnipotent k F n)
      {κ | κ ∈ integralAdelicGL k F n ∧ ∀ y ∈ Y, y.localGL n κ = 1}) :=
  Quotient.mk (DoubleCoset.setoid _ _) '' {g | ∀ y ∈ Y, IsUnitriangular (y.localGL n g)}

variable {k F}

/-- The Iwahori subgroup `I_y ⊆ GL_n(O_y)`: the `g` whose reduction mod `π_y` is upper triangular.
See more: frenkel-lectures-langlands-cft, §9.8, p. 120, prose, unnumbered.
Catalogue: rt-con-bun-g-y-g-out-g-i-y. -/
def Place.iwahori (y : Place k F) : Subgroup (GL (Fin n) y.Completion) :=
  ((borel (Fin n) y.ResidueField).comap (map (IsLocalRing.residue y.integers))).map
    (map y.integers.subtype)

/-- `G_out = GL_n(O(X \ y)) ⊆ GL_n(K_y)`: the `γ ∈ GL_n(F)` with `γ` and `γ⁻¹` integral at every
place `x ≠ y`, embedded by `F → K_y`.
See more: frenkel-lectures-langlands-cft, §9.8, p. 120, prose, unnumbered.
Catalogue: rt-con-bun-g-y-g-out-g-i-y. -/
def Place.outsideGL (y : Place k F) : Subgroup (GL (Fin n) y.Completion) :=
  (⨅ (x : Place k F) (_ : x ≠ y), x.1.toSubring.generalLinearGroup (Fin n)).map (map
    (UniformSpace.Completion.coeRingHom.comp (WithVal.equiv y.valuation).symm.toRingHom))

/-- `Autom(X)`: `E`-valued (`Q̄_ℓ`) functions on `G(O)\G(A)/G(K)`, `f(κ g γ) = f(g)`.
See more: gaitsgory-recent-progress-bourbaki, §2.1.1.
Catalogue: rt-def-space-automorphic-functions-autom. -/
def automorphicFunctions : Submodule E (GL (Fin n) (AdeleRing k F) → E) where
  carrier := {f | ∀ κ ∈ integralAdelicGL k F n, ∀ γ ∈ rationalAdelicGL k F n, ∀ g,
    f (κ * g * γ) = f g}
  zero_mem' _ _ _ _ _ := rfl
  add_mem' hf hf' κ hκ γ hγ g := by simp only [Pi.add_apply, hf κ hκ γ hγ g, hf' κ hκ γ hγ g]
  smul_mem' c f hf κ hκ γ hγ g := by simp only [Pi.smul_apply, hf κ hκ γ hγ g]

/-- `π ≅ ⊗'_x π_x` (`π` a space of functions on `GL_n(A)`, `ρ_x` on `V_x`, vectors `e_x` with
`e_x` nonzero and spherical for almost all `x`): an `E`-linear equivalence `⊗'_{e_x} V_x ≃ π` from
the restricted tensor product, turning `(ρ_x(g_x))_x` on pure tensors into right translation by `g`.
See more: laumon-1987-fourier-weil, p. 180, prose (paragraph after Définition (3.1.2.1)).
See more: frenkel-lectures-langlands-cft, p. 30, prose.
Catalogue: rt-con-restricted-tensor-product-decomposition-automorphic-represen. -/
structure RestrictedTensorDecomposition (π : Submodule E (GL (Fin n) (AdeleRing k F) → E))
    {V : Place k F → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module E (V x)]
    (ρ : ∀ x : Place k F, Representation E (GL (Fin n) x.Completion) (V x)) (e : ∀ x, V x) where
  /-- `⊗'_{e_x} V_x ≃ π`. -/
  equiv : RestrictedTensorProduct E V e ≃ₗ[E] π
  /-- `e_x` is nonzero and `GL_n(O_x)`-fixed for almost all `x`. -/
  spherical : ∀ᶠ x in cofinite,
    e x ≠ 0 ∧ e x ∈ (ρ x).sphericalVectors (x.integers.generalLinearGroup (Fin n))
  /-- `⊗_x ρ_x(g_x) w_x` is the right translate by `g` of `⊗_x w_x`. -/
  equivariant : ∀ g (w w' : RestrictedTensorProduct.Tuple e),
    (∀ x, w'.1 x = ρ x (x.localGL n g) (w.1 x)) → ∀ h,
      (equiv (RestrictedTensorProduct.tprod E e w') : GL (Fin n) (AdeleRing k F) → E) h =
        (equiv (RestrictedTensorProduct.tprod E e w) : GL (Fin n) (AdeleRing k F) → E) (h * g)

/-- `f_π`: the function in `π` of `v = ⊗_x e_x` (any `π` and `e_x`; `π` everywhere unramified when
every `e_x` is nonzero and spherical, a hypothesis of the characterisations).
See more: frenkel-lectures-langlands-cft, §3.2, p. 35-36, prose.
Catalogue: rt-def-automorphic-function-f-associated-unramified-representation. -/
def RestrictedTensorDecomposition.unramifiedFunction {E : Type u} [Field E] {n : ℕ}
    {π : Submodule E (GL (Fin n) (AdeleRing k F) → E)}
    {V : Place k F → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module E (V x)]
    {ρ : ∀ x : Place k F, Representation E (GL (Fin n) x.Completion) (V x)} {e : ∀ x, V x}
    (D : RestrictedTensorDecomposition E n π ρ e) : GL (Fin n) (AdeleRing k F) → E :=
  D.equiv (RestrictedTensorProduct.tprod E e ⟨e, Eventually.of_forall fun _ => rfl⟩)

/-- `f` is `f_σ` for an everywhere unramified `σ` with Frobenius eigenvalues `σ x` at `x`: `f = f_π`
for a decomposition `π ≅ ⊗'_x π_x` of a space of left `GL_n(F)`-invariant functions whose local
components have the Satake parameters `σ x` (normalised by `N`), with `e_x` nonzero and spherical
at every `x`.
See more: frenkel-langlands-loop-groups, §10.5.1, unnumbered (p. 367, prose, equation (10.5-2)).
Catalogue: rt-con-automorphic-function-f-attached-unramified-global-parameter. -/
def IsAutomorphicFunctionOfParameter (N : PlaceNormalization E k F) (σ : Place k F → Multiset Eˣ)
    (f : GL (Fin n) (AdeleRing k F) → E) : Prop :=
  ∃ (π : Submodule E (GL (Fin n) (AdeleRing k F) → E)) (V : Place k F → Type u)
    (_ : ∀ x, AddCommGroup (V x)) (_ : ∀ x, Module E (V x))
    (ρ : ∀ x : Place k F, Representation E (GL (Fin n) x.Completion) (V x)) (e : ∀ x, V x)
    (D : RestrictedTensorDecomposition E n π ρ e),
    (∀ φ ∈ π, ∀ γ ∈ rationalAdelicGL k F n, ∀ g, φ (γ * g) = φ g) ∧ IsSatakeCollection N ρ σ ∧
    (∀ x, e x ≠ 0) ∧
    (∀ x, e x ∈ (ρ x).sphericalVectors (x.integers.generalLinearGroup (Fin n))) ∧
    f = D.unramifiedFunction

/-- `W_σ((g_x)_x) = ∏_x W_x(g_x)` for local functions `W_x` (`W_{σ(Fr_x),x}` in the source); a
`finprod`, junk `1` if infinitely many factors differ from `1`.
See more: fgkv-geometric-whittaker, formula (2.4), §2.2.
Catalogue: rt-con-global-whittaker-function. -/
def globalWhittaker (W : ∀ x : Place k F, GL (Fin n) x.Completion → E)
    (g : GL (Fin n) (AdeleRing k F)) : E :=
  ∏ᶠ x, W x (x.localGL n g)

end FunctionField
