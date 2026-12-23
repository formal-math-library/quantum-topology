import Canon.NumberTheory.Automorphic.GlobalField.Place
import Canon.AlgebraicGeometry.Variety.AdelicPoints
import Mathlib.Algebra.Ring.Idempotent
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo

open scoped RestrictedProduct

noncomputable section

namespace Matrix.GeneralLinearGroup

variable {R : Type*} [CommRing R]

/-- `Γ₀(I) = {(a b; c d) ∈ GL(2, R) : c ∈ I}`, the units of the monoid of matrices whose
lower-left entry lies in the ideal `I`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §11, unnumbered (K_p^D and K̂_p^D), p. 191.
Catalogue: nt-def-principal-congruence-subgroup-4. -/
def Gamma0 (I : Ideal R) : Subgroup (GL (Fin 2) R) :=
  Submonoid.units
    { carrier := {m | m 1 0 ∈ I}
      one_mem' := by simp only [Set.mem_ofPred_eq, one_apply_ne one_ne_zero, zero_mem]
      mul_mem' := fun {m n} hm hn => by
        simp only [Set.mem_ofPred_eq, mul_apply, Fin.sum_univ_two] at hm hn ⊢
        exact I.add_mem (I.mul_mem_right _ hm) (I.mul_mem_left _ hn) }

/-- `Γ₁(I) = {(a b; c d) ∈ GL(2, R) : c ∈ I, a - 1 ∈ I, d - 1 ∈ I}`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §11, unnumbered (K_p^D and K̂_p^D), p. 191.
Catalogue: nt-def-principal-congruence-subgroup-4. -/
def Gamma1 (I : Ideal R) : Subgroup (GL (Fin 2) R) :=
  Submonoid.units
    { carrier := {m | m 1 0 ∈ I ∧ m 0 0 - 1 ∈ I ∧ m 1 1 - 1 ∈ I}
      one_mem' := by
        simp only [Set.mem_ofPred_eq, one_apply_ne one_ne_zero, one_apply_eq, sub_self,
          zero_mem, and_self]
      mul_mem' := fun {m n} hm hn => by
        simp only [Set.mem_ofPred_eq, mul_apply, Fin.sum_univ_two] at hm hn ⊢
        refine ⟨I.add_mem (I.mul_mem_right _ hm.1) (I.mul_mem_left _ hn.1), ?_, ?_⟩
        · rw [show m 0 0 * n 0 0 + m 0 1 * n 1 0 - 1 =
            (m 0 0 - 1) * n 0 0 + (n 0 0 - 1) + m 0 1 * n 1 0 by ring]
          exact I.add_mem (I.add_mem (I.mul_mem_right _ hm.2.1) hn.2.1) (I.mul_mem_left _ hn.1)
        · rw [show m 1 0 * n 0 1 + m 1 1 * n 1 1 - 1 =
            m 1 0 * n 0 1 + ((m 1 1 - 1) * n 1 1 + (n 1 1 - 1)) by ring]
          exact I.add_mem (I.mul_mem_right _ hm.1)
            (I.add_mem (I.mul_mem_right _ hm.2.2) hn.2.2) }

end Matrix.GeneralLinearGroup

namespace Matrix

variable {n A : Type*} [Fintype n] [DecidableEq n] [CommRing A]

/-- For an idempotent `e`, the monoid map `m ↦ e • m + (1 - e) • 1`: the matrix agreeing with `m`
on the factor `eA` and with the identity on `(1 - e)A`. With `e = 1_S` it is `g ↦ g_S`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §11, unnumbered (decomposition
g = g_S·ĝ_S), p. 191.
Catalogue: nt-con-decomposition-of-an-adelic-point-of-gl-2-relative-to-a-finit. -/
def idempotentHom (e : A) (he : IsIdempotentElem e) : Matrix n n A →* Matrix n n A where
  toFun m := e • m + (1 - e) • 1
  map_one' := by rw [← add_smul, add_sub_cancel, one_smul]
  map_mul' m m' := by
    have h1 : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
    have h2 : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.eq, sub_self]
    simp only [add_mul, mul_add, smul_mul_smul_comm, he.eq, h1, h2, he.one_sub.eq, zero_smul,
      add_zero, zero_add, Matrix.mul_one, Matrix.one_mul]

end Matrix

namespace RestrictedProduct

variable {V : Type*} (K : V → Type*) [∀ v, Field (K v)] {C : V → Type*}
  [∀ v, SetLike (C v) (K v)] [∀ v, SubringClass (C v) (K v)] (O : ∀ v, C v)
  {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- The idempotent adèle `1_S`: component `1` at `v ∈ S` and `0` at `v ∉ S`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §11, unnumbered (decomposition
g = g_S·ĝ_S), p. 191.
Catalogue: nt-con-decomposition-of-an-adelic-point-of-gl-2-relative-to-a-finit. -/
def indicatorAdele (T : Set V) : Πʳ v, [K v, O v] :=
  ⟨fun v => if v ∈ T then 1 else 0,
    Filter.Eventually.of_forall fun v => by dsimp only; split_ifs; exacts [one_mem _, zero_mem _]⟩

/-- `G_S = {g ∈ GL(n, A) : g_v = 1 for v ∉ S}` (so `Ĝ_S = glSupportedIn Sᶜ`).
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §11, unnumbered (decomposition
g = g_S·ĝ_S), p. 191.
Catalogue: nt-con-decomposition-of-an-adelic-point-of-gl-2-relative-to-a-finit. -/
def glSupportedIn (T : Set V) : Subgroup (GL ι (Πʳ v, [K v, O v])) :=
  ⨅ (v) (_ : v ∉ T), (Matrix.GeneralLinearGroup.map (evalRingHom K v)).ker

open Classical in
/-- `g ↦ g_S`: keep `g_v` at `v ∈ S`, put `1` at `v ∉ S`; `ĝ_S = glRestrict Sᶜ g` and
`g = g_S · ĝ_S`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §11, unnumbered (decomposition
g = g_S·ĝ_S), p. 191.
Catalogue: nt-con-decomposition-of-an-adelic-point-of-gl-2-relative-to-a-finit. -/
def glRestrict (T : Set V) : GL ι (Πʳ v, [K v, O v]) →* GL ι (Πʳ v, [K v, O v]) :=
  Units.map <| Matrix.idempotentHom (indicatorAdele K O T) <| Subtype.ext <| funext fun v => by
    change (if v ∈ T then (1 : K v) else 0) * (if v ∈ T then 1 else 0) = if v ∈ T then 1 else 0
    split_ifs <;> simp only [mul_one, mul_zero]

variable [∀ v, IsLocalRing (O v)]

/-- `K_p^D = {(a b; c d) ∈ GL(2, O_p) : c ≡ 0 mod 𝔪_p^m}` inside `GL(2, F_p)`, `m = m_p`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §11, unnumbered (K_p^D and K̂_p^D), p. 191.
Catalogue: nt-def-principal-congruence-subgroup-4. -/
def localGamma0 (v : V) (m : ℕ) : Subgroup (GL (Fin 2) (K v)) :=
  (Matrix.GeneralLinearGroup.Gamma0 (IsLocalRing.maximalIdeal (O v) ^ m)).map
    (Matrix.GeneralLinearGroup.map (SubringClass.subtype (O v)))

/-- `K̂_p^D = {(a b; c d) ∈ K_p^D : a ≡ d ≡ 1 mod 𝔪_p^m}` inside `GL(2, F_p)`, `m = m_p`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §11, unnumbered (K_p^D and K̂_p^D), p. 191.
Catalogue: nt-def-principal-congruence-subgroup-4. -/
def localGamma1 (v : V) (m : ℕ) : Subgroup (GL (Fin 2) (K v)) :=
  (Matrix.GeneralLinearGroup.Gamma1 (IsLocalRing.maximalIdeal (O v) ^ m)).map
    (Matrix.GeneralLinearGroup.map (SubringClass.subtype (O v)))

/-- `G_S^D = {g ∈ G_A : g_p ∈ K_p^D for every p ∈ S}` for the divisor `D = ∏ p^{m_p}`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §11, unnumbered (G_S^D), p. 191.
Catalogue: nt-def-the-open-subgroup-g-s-d-of-ga. -/
def congruenceGamma0 (D : V →₀ ℕ) (T : Set V) : Subgroup (GL (Fin 2) (Πʳ v, [K v, O v])) :=
  ⨅ v ∈ T, (localGamma0 K O v (D v)).comap (Matrix.GeneralLinearGroup.map (evalRingHom K v))

/-- `K_S^D = ∏_{p ∈ S} K_p^D`, as the subgroup of `G_S ⊆ G_A` of the `g` with `g_p ∈ K_p^D` at
`p ∈ S` and `g_v = 1` at `v ∉ S`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §11, unnumbered (K_S^D and K̂_S^D), p. 191.
Catalogue: nt-def-global-at-s-congruence-subgroups-k-s-d-and-k-s-d. -/
def productGamma0 (D : V →₀ ℕ) (T : Set V) : Subgroup (GL (Fin 2) (Πʳ v, [K v, O v])) :=
  glSupportedIn K O T ⊓ congruenceGamma0 K O D T

/-- `K̂_S^D = ∏_{p ∈ S} K̂_p^D`, as the subgroup of `G_S ⊆ G_A` of the `g` with `g_p ∈ K̂_p^D` at
`p ∈ S` and `g_v = 1` at `v ∉ S`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §11, unnumbered (K_S^D and K̂_S^D), p. 191.
Catalogue: nt-def-global-at-s-congruence-subgroups-k-s-d-and-k-s-d. -/
def productGamma1 (D : V →₀ ℕ) (T : Set V) : Subgroup (GL (Fin 2) (Πʳ v, [K v, O v])) :=
  glSupportedIn K O T ⊓
    ⨅ v ∈ T, (localGamma1 K O v (D v)).comap (Matrix.GeneralLinearGroup.map (evalRingHom K v))

end RestrictedProduct

namespace RestrictedProduct

variable {V : Type*} (K : V → Type*) [∀ v, Field (K v)] {C : V → Type*}
  [∀ v, SetLike (C v) (K v)] [∀ v, SubringClass (C v) (K v)] (O : ∀ v, C v)

/-- The Siegel domain `S(ω₁, ω₂, c, v)`: the `g = (1 x; 0 1)(a 0; 0 a)(b b₁ 0; 0 1) k` with
`x ∈ ω₁`, `a ∈ I`, `b ∈ ω₂`, `b₁ ∈ F_v^×` (the idèle `t` trivial off `v`) with `|b₁|_v ≥ c`, and
`k ∈ K = ∏_w K_w`.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §10, unnumbered, p. 167.
Catalogue: nt-def-siegel-domain. -/
def siegelSet (v : V) (absv : AbsoluteValue (K v) ℝ) (Kloc : ∀ w, Subgroup (GL (Fin 2) (K w)))
    (ω₁ : Set (Πʳ w, [K w, O w])) (ω₂ : Set (Πʳ w, [K w, O w])ˣ) (c : ℝ) :
    Set (GL (Fin 2) (Πʳ w, [K w, O w])) :=
  {g | ∃ x ∈ ω₁, ∃ a : (Πʳ w, [K w, O w])ˣ, ∃ b ∈ ω₂, ∃ t ∈ unitsSupportedIn K O {v},
    c ≤ absv ((t : Πʳ w, [K w, O w]) v) ∧ ∃ k : GL (Fin 2) (Πʳ w, [K w, O w]),
      (∀ w, Matrix.GeneralLinearGroup.map (evalRingHom K w) k ∈ Kloc w) ∧
      (g : Matrix (Fin 2) (Fin 2) (Πʳ w, [K w, O w])) =
        (Matrix.GeneralLinearGroup.upperRightHom x : Matrix (Fin 2) (Fin 2) _) *
          Matrix.scalar (Fin 2) (a : Πʳ w, [K w, O w]) *
          Matrix.diagonal ![((b * t : (Πʳ w, [K w, O w])ˣ) : Πʳ w, [K w, O w]), 1] *
          (k : Matrix (Fin 2) (Fin 2) _)}

end RestrictedProduct
