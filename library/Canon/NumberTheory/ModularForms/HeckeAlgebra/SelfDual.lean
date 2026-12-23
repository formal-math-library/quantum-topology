import Canon.NumberTheory.ModularForms.HeckeAlgebra.Integral
import Canon.NumberTheory.ModularForms.Newform.Companion
import Canon.NumberTheory.ModularForms.ModularParametrization
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
import Mathlib.RingTheory.Localization.FractionRing

open CongruenceSubgroup TensorProduct CategoryTheory
open scoped MatrixGroups ModularForm

universe u v w

/-- A self-dual `T`-module of rank `d`: `L` finite free over `O`, `(T ⊗_O K) ⊗_T L` free of rank `d`
over `T ⊗_O K` (`K = Frac O`), `⟨,⟩ : L × L → O` perfect `O`-bilinear with `⟨t x, y⟩ = ⟨x, t y⟩`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 126, prose.
Catalogue: nt-def-self-dual-t-module-of-rank-d. -/
structure Module.IsSelfDualOfRank (O : Type u) (T : Type v) (L : Type w) [CommRing O] [CommRing T]
    [Algebra O T] [AddCommGroup L] [Module O L] [Module T L] [IsScalarTower O T L] (d : ℕ)
    (pairing : L →ₗ[O] L →ₗ[O] O) : Prop where
  finite : Module.Finite O L
  free : Module.Free O L
  genericFree :
    Nonempty (Module.Basis (Fin d) (T ⊗[O] FractionRing O) ((T ⊗[O] FractionRing O) ⊗[T] L))
  isPerfPair : pairing.IsPerfPair
  adjoint : ∀ (t : T) (x y : L), pairing (t • x) y = pairing x (t • y)

/-- For `π : T → O`, with `℘ = ker π` (`RingHom.ker π`), the ideal `I = Ann_T(℘)`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 125, prose.
Catalogue: nt-def-the-ideals-and-i-associated-to-t-o. -/
def AlgHom.kerAnnihilator {O : Type u} {T : Type v} [CommRing O] [CommRing T] [Algebra O T]
    (π : T →ₐ[O] O) : Ideal T :=
  Submodule.annihilator (RingHom.ker π)

variable {O : Type u} {T : Type v} {M : Type w} [CommRing O] [CommRing T] [AddCommGroup M]
  [Module O M]

/-- The `m`-part of `M` for a commutative `T` acting by `ρ`: the `x` killed, for every maximal
`m' ≠ m`, by some `s ∉ m'`. For `T` finite over a complete local `O`, the summand `M_m = e_m M`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 127, prose.
Catalogue: nt-con-lt-t-j-z-o-m-as-a-self-dual-t-module-of-rank-2-via-the-weil. -/
def Module.End.supportedAt (ρ : T →* Module.End O M) (m : Ideal T) : Submodule O M where
  carrier := {x | ∀ m' : Ideal T, m'.IsMaximal → m' ≠ m → ∃ s ∉ m', ρ s x = 0}
  zero_mem' := fun m' h _ => ⟨1, (Ideal.ne_top_iff_one m').1 h.ne_top, map_zero _⟩
  add_mem' := fun {x y} hx hy m' h hne => by
    obtain ⟨s, hs, hsx⟩ := hx m' h hne
    obtain ⟨r, hr, hry⟩ := hy m' h hne
    refine ⟨s * r, fun hsr => (h.isPrime.mem_or_mem hsr).elim hs hr, ?_⟩
    have e1 : ρ (s * r) x = 0 := by rw [mul_comm, map_mul, Module.End.mul_apply, hsx, map_zero]
    have e2 : ρ (s * r) y = 0 := by rw [map_mul, Module.End.mul_apply, hry, map_zero]
    rw [map_add, e1, e2, add_zero]
  smul_mem' := fun c {x} hx m' h hne => by
    obtain ⟨s, hs, hsx⟩ := hx m' h hne
    exact ⟨s, hs, by rw [map_smul, hsx, smul_zero]⟩

variable [Algebra O T]

/-- An `O`-lattice with Hecke data: `T` acts `O`-linearly, `w` is an involution, the intersection
pairing `e` is perfect, and `x ↦ e(w x, ·)` is `T`-linear: `e(w(t x), y) = e(w x, t y)`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 126–127, prose.
Catalogue: nt-con-lt-t-j-z-o-m-as-a-self-dual-t-module-of-rank-2-via-the-weil. -/
structure HeckeLattice (O : Type u) (T : Type v) (M : Type w) [CommRing O] [CommRing T]
    [Algebra O T] [AddCommGroup M] [Module O M] where
  act : T →ₐ[O] Module.End O M
  atkinLehner : M ≃ₗ[O] M
  atkinLehner_involutive : ∀ x, atkinLehner (atkinLehner x) = x
  intersection : LinearMap.BilinForm O M
  isPerfPair : intersection.IsPerfPair
  adjoint : ∀ (t : T) (x y : M),
    intersection (atkinLehner (act t x)) y = intersection (atkinLehner x) (act t y)

namespace HeckeLattice

variable (D : HeckeLattice O T M) (m : Ideal T)

/-- `L_T = (T_ℓ J ⊗ O)_m`: the `m`-part of the lattice.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 126–127, prose.
Catalogue: nt-con-lt-t-j-z-o-m-as-a-self-dual-t-module-of-rank-2-via-the-weil. -/
def tateModule : Submodule O M :=
  Module.End.supportedAt (D.act : T →* Module.End O M) m

/-- `L_T` is a `T`-module: the `m`-part is stable under `T`, as `act t` commutes with each `act s`.
For `T = O` it agrees only propositionally with the `O`-module structure of the submodule, hence
the low priority.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 126–127, prose.
Catalogue: nt-con-lt-t-j-z-o-m-as-a-self-dual-t-module-of-rank-2-via-the-weil. -/
instance (priority := 100) instModuleTateModule : Module T (D.tateModule m) where
  smul t x := ⟨D.act t x, fun m' h hne => by
    obtain ⟨s, hs, hsx⟩ := x.2 m' h hne
    refine ⟨s, hs, ?_⟩
    change D.act s (D.act t (x : M)) = 0
    rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]
    change D.act t ((D.act : T →* Module.End O M) s x) = 0
    rw [hsx, map_zero]⟩
  one_smul x := Subtype.ext (by
    change D.act 1 (x : M) = x
    rw [map_one, Module.End.one_apply])
  mul_smul a b x := Subtype.ext (by
    change D.act (a * b) (x : M) = D.act a (D.act b x)
    rw [map_mul, Module.End.mul_apply])
  smul_zero t := Subtype.ext (map_zero (D.act t))
  smul_add t x y := Subtype.ext (map_add (D.act t) (x : M) y)
  add_smul a b x := Subtype.ext (by
    change D.act (a + b) (x : M) = D.act a x + D.act b x
    rw [map_add, LinearMap.add_apply])
  zero_smul x := Subtype.ext (by
    change D.act 0 (x : M) = 0
    rw [map_zero, LinearMap.zero_apply])

/-- The `T`-action on `L_T` extends the `O`-action.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 126–127, prose.
Catalogue: nt-con-lt-t-j-z-o-m-as-a-self-dual-t-module-of-rank-2-via-the-weil. -/
instance instIsScalarTowerTateModule : IsScalarTower O T (D.tateModule m) where
  smul_assoc o t x := Subtype.ext (by
    change D.act (o • t) (x : M) = o • D.act t x
    rw [map_smul, LinearMap.smul_apply])

/-- `L_T` is a `T_m`-module: every `s ∉ m` acts bijectively on the `m`-part, since the annihilator
of `x` lies in no maximal ideal `m' ≠ m`, so `Ann(x) + (s) = T`. (No semilocality is needed; for
`T` semilocal, `L_T = e_m M` and this is the `T_m`-structure of the summand.)
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 126–127, prose.
Catalogue: nt-con-lt-t-j-z-o-m-as-a-self-dual-t-module-of-rank-2-via-the-weil. -/
noncomputable instance instModuleLocalizationTateModule [m.IsPrime] :
    Module (Localization.AtPrime m) (D.tateModule m) :=
  have hunit : ∀ s : m.primeCompl, IsUnit (((Module.toModuleEnd O (S := T) (D.tateModule m) :
      T →* Module.End O (D.tateModule m)).comp m.primeCompl.subtype) s) := fun s => by
    refine (Module.End.isUnit_iff _).2 ?_
    have key : ∀ x : D.tateModule m, ∃ i a : T, i • x = 0 ∧ i + a * s = 1 := by
      intro x
      have htop : Submodule.annihilator (Submodule.span T {x}) ⊔ Ideal.span {(s : T)} = ⊤ := by
        by_contra hne
        obtain ⟨m', hm', hle⟩ := Ideal.exists_le_maximal _ hne
        by_cases he : m' = m
        · rw [he] at hle
          exact s.2 (hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
        · obtain ⟨t, ht, htx⟩ := x.2 m' hm' he
          exact ht (hle (Ideal.mem_sup_left
            ((Submodule.mem_annihilator_span_singleton _ _).2 (Subtype.ext htx))))
      obtain ⟨i, hi, j, hj, hij⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top (x := 1))
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hj
      exact ⟨i, a, (Submodule.mem_annihilator_span_singleton _ _).1 hi, hij⟩
    refine ⟨fun y z h => ?_, fun x => ?_⟩
    · change (s : T) • y = (s : T) • z at h
      obtain ⟨i, a, hi, hia⟩ := key (y - z)
      have h0 : (s : T) • (y - z) = 0 := by rw [smul_sub, h, sub_self]
      rw [← sub_eq_zero, ← one_smul T (y - z), ← hia, add_smul, hi, mul_smul, h0, smul_zero,
        zero_add]
    · obtain ⟨i, a, hi, hia⟩ := key x
      refine ⟨a • x, ?_⟩
      change (s : T) • a • x = x
      rw [smul_smul, mul_comm, eq_sub_of_add_eq' hia, sub_smul, one_smul, hi, sub_zero]
  Module.compHom _ (OreLocalization.universalHom (Module.toModuleEnd O (S := T) (D.tateModule m))
    (IsUnit.liftRight ((Module.toModuleEnd O (S := T) (D.tateModule m) : T →* Module.End O _).comp
      m.primeCompl.subtype) hunit) fun s => by exact (IsUnit.coe_liftRight _ hunit s).symm)

/-- The `T_m`-action on `L_T` extends the `T`-action.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 126–127, prose.
Catalogue: nt-con-lt-t-j-z-o-m-as-a-self-dual-t-module-of-rank-2-via-the-weil. -/
instance instIsScalarTowerLocalizationTateModule [m.IsPrime] :
    IsScalarTower T (Localization.AtPrime m) (D.tateModule m) :=
  IsScalarTower.of_algebraMap_smul fun t x => by
    refine LinearMap.congr_fun (OreLocalization.universalHom_commutes
      (Module.toModuleEnd O (S := T) (D.tateModule m)) _ ?_ (r := t)) x
    exact fun s => (IsUnit.coe_liftRight ((Module.toModuleEnd O (S := T) (D.tateModule m) :
      T →* Module.End O (D.tateModule m)).comp m.primeCompl.subtype) _ s).symm

/-- The `T_m`-action on `L_T` extends the `O`-action.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 126–127, prose.
Catalogue: nt-con-lt-t-j-z-o-m-as-a-self-dual-t-module-of-rank-2-via-the-weil. -/
instance instIsScalarTowerLocalizationTateModule' [m.IsPrime] :
    IsScalarTower O (Localization.AtPrime m) (D.tateModule m) :=
  IsScalarTower.of_algebraMap_smul fun o x => by
    rw [IsScalarTower.algebraMap_apply O T (Localization.AtPrime m), algebraMap_smul,
      algebraMap_smul]

/-- `⟨x, y⟩_T = e(w x, y)` on `L_T` (`e` the Weil pairing, `w = w_N`).
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 126–127, prose.
Catalogue: nt-con-lt-t-j-z-o-m-as-a-self-dual-t-module-of-rank-2-via-the-weil. -/
def tatePairing : D.tateModule m →ₗ[O] D.tateModule m →ₗ[O] O :=
  (D.intersection ∘ₗ (D.atkinLehner : M →ₗ[O] M)).compl₁₂ (D.tateModule m).subtype
    (D.tateModule m).subtype

/-- The transposed action `t ↦ t^∨` of `T` on `H¹ = Hom_O(M, O)`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 127, prose.
Catalogue: nt-con-lh-h-1-x-o-m-as-a-self-dual-t-module-of-rank-2-via-cup-produ. -/
def dualAct : T →* Module.End O (Module.Dual O M) where
  toFun t := (D.act t).dualMap
  map_one' := by ext f x; simp only [map_one, LinearMap.dualMap_apply, Module.End.one_apply]
  map_mul' a b := by ext f x; simp only [LinearMap.dualMap_apply, Module.End.mul_apply,
    mul_comm a b, map_mul]

/-- `L_H = H¹(X, O)_m`, the `m`-part of `Hom_O(M, O)` under the transposed action.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 127, prose.
Catalogue: nt-con-lh-h-1-x-o-m-as-a-self-dual-t-module-of-rank-2-via-cup-produ. -/
def cohomologyModule : Submodule O (Module.Dual O M) :=
  Module.End.supportedAt D.dualAct m

/-- `L_H` is a `T`-module under the transposed action: the `m`-part is stable under `T`. For `T = O`
it agrees only propositionally with the `O`-module structure of the submodule, hence the low
priority.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 127, prose.
Catalogue: nt-con-lh-h-1-x-o-m-as-a-self-dual-t-module-of-rank-2-via-cup-produ. -/
instance (priority := 100) instModuleCohomologyModule : Module T (D.cohomologyModule m) where
  smul t ξ := ⟨D.dualAct t ξ, fun m' h hne => by
    obtain ⟨s, hs, hsξ⟩ := ξ.2 m' h hne
    refine ⟨s, hs, ?_⟩
    rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply, hsξ,
      map_zero]⟩
  one_smul ξ := Subtype.ext (by
    change D.dualAct 1 (ξ : Module.Dual O M) = ξ
    rw [map_one, Module.End.one_apply])
  mul_smul a b ξ := Subtype.ext (by
    change D.dualAct (a * b) (ξ : Module.Dual O M) = D.dualAct a (D.dualAct b ξ)
    rw [map_mul, Module.End.mul_apply])
  smul_zero t := Subtype.ext (map_zero (D.dualAct t))
  smul_add t ξ ζ := Subtype.ext (map_add (D.dualAct t) (ξ : Module.Dual O M) ζ)
  add_smul a b ξ := Subtype.ext (LinearMap.ext fun x => by
    change (ξ : Module.Dual O M) (D.act (a + b) x) =
      (ξ : Module.Dual O M) (D.act a x) + (ξ : Module.Dual O M) (D.act b x)
    rw [map_add, LinearMap.add_apply, map_add])
  zero_smul ξ := Subtype.ext (LinearMap.ext fun x => by
    change (ξ : Module.Dual O M) (D.act 0 x) = 0
    rw [map_zero, LinearMap.zero_apply, map_zero])

/-- The `T`-action on `L_H` extends the `O`-action.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 127, prose.
Catalogue: nt-con-lh-h-1-x-o-m-as-a-self-dual-t-module-of-rank-2-via-cup-produ. -/
instance instIsScalarTowerCohomologyModule : IsScalarTower O T (D.cohomologyModule m) where
  smul_assoc o t ξ := Subtype.ext (LinearMap.ext fun x => by
    change (ξ : Module.Dual O M) (D.act (o • t) x) = o • (ξ : Module.Dual O M) (D.act t x)
    rw [map_smul, LinearMap.smul_apply, map_smul])

/-- `L_H` is a `T_m`-module: every `s ∉ m` acts bijectively on the `m`-part (as for `L_T`).
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 127, prose.
Catalogue: nt-con-lh-h-1-x-o-m-as-a-self-dual-t-module-of-rank-2-via-cup-produ. -/
noncomputable instance instModuleLocalizationCohomologyModule [m.IsPrime] :
    Module (Localization.AtPrime m) (D.cohomologyModule m) :=
  have hunit : ∀ s : m.primeCompl, IsUnit (((Module.toModuleEnd O (S := T) (D.cohomologyModule m) :
      T →* Module.End O (D.cohomologyModule m)).comp m.primeCompl.subtype) s) := fun s => by
    refine (Module.End.isUnit_iff _).2 ?_
    have key : ∀ ξ : D.cohomologyModule m, ∃ i a : T, i • ξ = 0 ∧ i + a * s = 1 := by
      intro ξ
      have htop : Submodule.annihilator (Submodule.span T {ξ}) ⊔ Ideal.span {(s : T)} = ⊤ := by
        by_contra hne
        obtain ⟨m', hm', hle⟩ := Ideal.exists_le_maximal _ hne
        by_cases he : m' = m
        · rw [he] at hle
          exact s.2 (hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
        · obtain ⟨t, ht, htξ⟩ := ξ.2 m' hm' he
          exact ht (hle (Ideal.mem_sup_left
            ((Submodule.mem_annihilator_span_singleton _ _).2 (Subtype.ext htξ))))
      obtain ⟨i, hi, j, hj, hij⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top (x := 1))
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hj
      exact ⟨i, a, (Submodule.mem_annihilator_span_singleton _ _).1 hi, hij⟩
    refine ⟨fun y z h => ?_, fun ξ => ?_⟩
    · change (s : T) • y = (s : T) • z at h
      obtain ⟨i, a, hi, hia⟩ := key (y - z)
      have h0 : (s : T) • (y - z) = 0 := (smul_sub (s : T) y z).trans (by rw [h, sub_self])
      rw [← sub_eq_zero, ← one_smul T (y - z), ← hia, add_smul, hi, mul_smul, h0, smul_zero,
        zero_add]
    · obtain ⟨i, a, hi, hia⟩ := key ξ
      refine ⟨a • ξ, ?_⟩
      change (s : T) • a • ξ = ξ
      rw [smul_smul, mul_comm, eq_sub_of_add_eq' hia]
      have h1 := add_smul (1 - i) i ξ
      rw [sub_add_cancel, one_smul, hi, add_zero] at h1
      exact h1.symm
  Module.compHom _ (OreLocalization.universalHom
    (Module.toModuleEnd O (S := T) (D.cohomologyModule m))
    (IsUnit.liftRight ((Module.toModuleEnd O (S := T) (D.cohomologyModule m) :
      T →* Module.End O _).comp m.primeCompl.subtype) hunit)
    fun s => by exact (IsUnit.coe_liftRight _ hunit s).symm)

/-- The `T_m`-action on `L_H` extends the `T`-action.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 127, prose.
Catalogue: nt-con-lh-h-1-x-o-m-as-a-self-dual-t-module-of-rank-2-via-cup-produ. -/
instance instIsScalarTowerLocalizationCohomologyModule [m.IsPrime] :
    IsScalarTower T (Localization.AtPrime m) (D.cohomologyModule m) :=
  IsScalarTower.of_algebraMap_smul fun t ξ => by
    refine LinearMap.congr_fun (OreLocalization.universalHom_commutes
      (Module.toModuleEnd O (S := T) (D.cohomologyModule m)) _ ?_ (r := t)) ξ
    exact fun s => (IsUnit.coe_liftRight ((Module.toModuleEnd O (S := T) (D.cohomologyModule m) :
      T →* Module.End O (D.cohomologyModule m)).comp m.primeCompl.subtype) _ s).symm

/-- The `T_m`-action on `L_H` extends the `O`-action.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 127, prose.
Catalogue: nt-con-lh-h-1-x-o-m-as-a-self-dual-t-module-of-rank-2-via-cup-produ. -/
instance instIsScalarTowerLocalizationCohomologyModule' [m.IsPrime] :
    IsScalarTower O (Localization.AtPrime m) (D.cohomologyModule m) :=
  IsScalarTower.of_algebraMap_smul fun o ξ => by
    rw [IsScalarTower.algebraMap_apply O T (Localization.AtPrime m), algebraMap_smul,
      algebraMap_smul]

/-- `⟨ξ, ζ⟩_H = (ξ ∪ w^* ζ)[X] = ξ(PD(ζ ∘ w))`, `PD : H¹ ≅ H₁` inverse to `γ ↦ e(γ, ·)`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 127, prose.
Catalogue: nt-con-lh-h-1-x-o-m-as-a-self-dual-t-module-of-rank-2-via-cup-produ. -/
noncomputable def cohomologyPairing :
    D.cohomologyModule m →ₗ[O] D.cohomologyModule m →ₗ[O] O :=
  haveI := D.isPerfPair
  ((LinearMap.id : Module.Dual O M →ₗ[O] Module.Dual O M).compl₂
      (((LinearMap.toPerfPair D.intersection).symm : Module.Dual O M →ₗ[O] M) ∘ₗ
        (D.atkinLehner : M →ₗ[O] M).dualMap)).compl₁₂
    (D.cohomologyModule m).subtype (D.cohomologyModule m).subtype

variable {T' : Type*} {M' : Type*} [CommRing T'] [Algebra O T'] [AddCommGroup M'] [Module O M']

/-- Level-raising data from level `N' = Np²` to `N`, `p ≠ ℓ`: `α_*, β_*, γ_* : H₁' → H₁` (from
`τ ↦ τ`, `τ ↦ pτ`, `τ ↦ p²τ`), so that `L'_T → (L_T)³`, intertwining the Hecke actions away from
`p` through `T'^{(p)} → T` (`T'^{(p)} ⊆ T'` the operators away from `p`); `p` prime and `p ∈ Oˣ`;
`T_p ∈ T`; and the `T`-linear projection `e_m : M → L_T`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, §4.4, p. 131, prose.
Catalogue: nt-con-degeneracy-maps-t-t-h-h-between-level-n-and-level-n-hecke-mo. -/
structure Degeneracy (D' : HeckeLattice O T' M') (m' : Ideal T') where
  (alpha beta gamma : M' →ₗ[O] M)
  prime : ℕ
  prime_prime : prime.Prime
  isUnit_prime : IsUnit (prime : O)
  heckeOp : T
  awayFrom : Subalgebra O T'
  heckeMap : awayFrom →ₐ[O] T
  alpha_comm : ∀ t : awayFrom, alpha ∘ₗ D'.act (t : T') = D.act (heckeMap t) ∘ₗ alpha
  beta_comm : ∀ t : awayFrom, beta ∘ₗ D'.act (t : T') = D.act (heckeMap t) ∘ₗ beta
  gamma_comm : ∀ t : awayFrom, gamma ∘ₗ D'.act (t : T') = D.act (heckeMap t) ∘ₗ gamma
  proj : M →ₗ[O] D.tateModule m
  proj_apply : ∀ x : D.tateModule m, proj x = x
  proj_act : ∀ (t : T) (x : M), proj (D.act t x) = t • proj x

/-- `φ_T : L'_T → L_T`, `p ≠ ℓ`: the row `(1, −p⁻¹T_p, p⁻¹)` applied to `(α_*, β_*, γ_*)`
(`p⁻¹ = Ring.inverse p`, the true inverse since `p ∈ Oˣ`).
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, §4.4, p. 131, prose.
Catalogue: nt-con-degeneracy-maps-t-t-h-h-between-level-n-and-level-n-hecke-mo. -/
noncomputable def Degeneracy.phiT {D : HeckeLattice O T M} {m : Ideal T} {D' : HeckeLattice O T' M'}
    {m' : Ideal T'} (Φ : D.Degeneracy m D' m') : D'.tateModule m' →ₗ[O] D.tateModule m :=
  Φ.proj ∘ₗ (Φ.alpha - Ring.inverse (Φ.prime : O) • (D.act Φ.heckeOp ∘ₗ Φ.beta) +
    Ring.inverse (Φ.prime : O) • Φ.gamma) ∘ₗ (D'.tateModule m').subtype

/-- `φ'_H = φ_T^∨ : Hom_O(L_T, O) → Hom_O(L'_T, O)`, i.e. `H¹(X, O)_m → H¹(X', O)_{m'}`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, §4.4, p. 131, prose.
Catalogue: nt-con-degeneracy-maps-t-t-h-h-between-level-n-and-level-n-hecke-mo. -/
noncomputable def Degeneracy.phiH' {D : HeckeLattice O T M} {m : Ideal T}
    {D' : HeckeLattice O T' M'} {m' : Ideal T'} (Φ : D.Degeneracy m D' m') :
    Module.Dual O (D.tateModule m) →ₗ[O] Module.Dual O (D'.tateModule m') :=
  Φ.phiT.dualMap

end HeckeLattice

/-- `S₂(Γ_H(N), ℤ)`: the integral forms `M₂(Γ_H(N), ℤ)` that are cusp forms (Mathlib's
`ModularForm.cuspFormSubmodule`), so that `S₂(Γ_H(N), A) = A ⊗_ℤ S₂(Γ_H(N), ℤ)`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 120–121, prose.
Catalogue: nt-con-differential-modular-form-modules-a-a-a-a. -/
noncomputable def ModularForm.integralCuspForms (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) :
    AddSubgroup (ModularForm.integralForms N H) :=
  (ModularForm.cuspFormSubmodule (GammaH N H) 2).toAddSubgroup.comap
    (ModularForm.integralForms N H).subtype

namespace ComplementaryLemmas

/-- `u : O ⊗ H₁(X₀(M), ℤ) → O ⊗ H₁(X₀(N), ℤ)` is the map induced by `τ ↦ g τ`, for `g ∈ GL(2, ℚ)`
with `det g > 0` and `g Γ₀(M) g⁻¹ ⊆ Γ₀(N)`: the period of `f` along the image of a cycle is the
period of the pull-back `f ∣[2] g` along the cycle. The pull-back is written as
`CuspForm.traceTranslate N M g`, where the trace has a single term. -/
def IsInducedBy {N M : ℕ} [NeZero N] [NeZero M] {O : Type*} [CommRing O] (g : GL (Fin 2) ℚ)
    (u : O ⊗[ℤ] ModularCurve.jacobianPeriodLattice M →ₗ[O]
      O ⊗[ℤ] ModularCurve.jacobianPeriodLattice N) : Prop :=
  ∃ hg : 0 < (g.map (Rat.castHom ℝ)).det.val, ∀ φ : ModularCurve.jacobianPeriodLattice M,
    ∃ ψ : ModularCurve.jacobianPeriodLattice N,
      (ψ : Module.Dual ℂ (CuspForm (Gamma0 N) 2)) =
        (φ : Module.Dual ℂ (CuspForm (Gamma0 M) 2)) ∘ₗ CuspForm.traceTranslate N M g hg ∧
      u ((1 : O) ⊗ₜ[ℤ] φ) = (1 : O) ⊗ₜ[ℤ] ψ

/-- `e` is the intersection form of `X₀(N)` on `H₁(X₀(N), ℤ)`, by Riemann's bilinear relations: if
the periods along `φ` and `ψ` are `h ↦ ⟨h, F⟩` and `h ↦ ⟨h, G⟩`, with the Petersson product, then
`4π² e(φ, ψ) = Im ⟨F, G⟩`. -/
def IsIntersectionForm (N : ℕ) [NeZero N]
    (e : LinearMap.BilinForm ℤ (ModularCurve.jacobianPeriodLattice N)) : Prop :=
  ∀ (φ ψ : ModularCurve.jacobianPeriodLattice N) (F G : CuspForm (Gamma0 N) 2),
    (∀ h, (φ : Module.Dual ℂ (CuspForm (Gamma0 N) 2)) h =
      CuspForm.peterssonProduct (Gamma0 N) 2 h F) →
    (∀ h, (ψ : Module.Dual ℂ (CuspForm (Gamma0 N) 2)) h =
      CuspForm.peterssonProduct (Gamma0 N) 2 h G) →
    4 * Real.pi ^ 2 * (e φ ψ : ℝ) = (CuspForm.peterssonProduct (Gamma0 N) 2 F G).im

/-- The Atkin–Lehner matrices `W = (ℓx y; Nz ℓw)` at `ℓ`, with `x, y, z, w ∈ ℤ` and `det W = ℓ`. -/
def atkinLehnerMatrices (N ℓ : ℕ) : Set (GL (Fin 2) ℚ) :=
  {W | W.det.val = ℓ ∧ ∃ x y z w : ℤ, W.val = !![(ℓ * x : ℚ), y; N * z, ℓ * w]}

/-- The functions `f` on the upper half plane that have a `q`-expansion with coefficients in the
subring `R` of `ℂ`: `f(τ) = Σ aₙ qⁿ` for all `τ`, with `aₙ ∈ R` and `q = e^{2πiτ}`. -/
def expansionsIn (R : Subring ℂ) : AddSubgroup (UpperHalfPlane → ℂ) where
  carrier := {f | ∃ a : ℕ → R, ∀ τ : UpperHalfPlane,
    HasSum (fun n ↦ (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n) (f τ)}
  zero_mem' := ⟨0, fun τ ↦ by simp⟩
  add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, fun τ ↦ by simpa [add_mul] using! (ha τ).add (hb τ)⟩
  neg_mem' := fun ⟨a, ha⟩ ↦ ⟨-a, fun τ ↦ by simpa using! (ha τ).neg⟩

/-- `Ω̃_R` for `R = ℤ[ℓ/N]`: the forms `f ∈ M₂(Γ_H(N))` such that `f` and all `f ∣[2] W`, for the
Atkin–Lehner matrices `W` at `ℓ`, have `q`-expansions with coefficients in `R`. Here `ℓ` divides `N`
once and `Γ_H(N)` is `Γ₀(ℓ)` at `ℓ`. The fibre of the model at `ℓ` then has two components, which
`W` interchanges and one of which contains the cusp `∞`; a differential is regular if it is so at
the generic points of both, and the `q`-expansions of `f` and `f ∣[2] W` decide this. -/
def regularForms (N ℓ : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) :
    AddSubgroup (ModularForm (GammaH N H) 2) where
  carrier := {f | ⇑f ∈ expansionsIn (Subring.closure {((N / ℓ : ℕ) : ℂ)⁻¹}) ∧
    ∀ W ∈ atkinLehnerMatrices N ℓ,
      ⇑f ∣[(2 : ℤ)] W.map (Rat.castHom ℝ) ∈ expansionsIn (Subring.closure {((N / ℓ : ℕ) : ℂ)⁻¹})}
  zero_mem' := ⟨zero_mem _, fun W _ ↦ by
    rw [FunLike.coe_zero, SlashAction.zero_slash]
    exact zero_mem _⟩
  add_mem' := fun ⟨hf, hf'⟩ ⟨hg, hg'⟩ ↦ ⟨add_mem hf hg, fun W hW ↦ by
    rw [FunLike.coe_add, SlashAction.add_slash]
    exact add_mem (hf' W hW) (hg' W hW)⟩
  neg_mem' := fun ⟨hf, hf'⟩ ↦ ⟨neg_mem hf, fun W hW ↦ by
    rw [FunLike.coe_neg, SlashAction.neg_slash]
    exact neg_mem (hf' W hW)⟩

/-- `Ω_R`: the cusp forms in `Ω̃_R`. -/
def regularCuspForms (N ℓ : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) :
    AddSubgroup (regularForms N ℓ H) :=
  (ModularForm.cuspFormSubmodule (GammaH N H) 2).toAddSubgroup.comap (regularForms N ℓ H).subtype

end ComplementaryLemmas

namespace ModularCurve

/-- `H₁(X₀(N), ℤ) ⊗ O = T_ℓ(J₀(N)) ⊗ O` with Hecke data: `T = T_O` acts faithfully, `heckeOp n`
acts on `1 ⊗ φ` as the transpose of `T_n` on `S₂(Γ₀(N))`, the `T_n` generate `T`, the involution is
`w_*` for `w = w_N : τ ↦ -1/(Nτ)`, and `e` is the base change of the intersection form of the
complex curve `X₀(N)`, which is the Weil pairing up to the sign in the convention for the latter.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 126–127, prose.
Catalogue: nt-con-lt-t-j-z-o-m-as-a-self-dual-t-module-of-rank-2-via-the-weil. -/
structure HeckeHomology (N : ℕ) [NeZero N] (O : Type u) (T : Type v) [CommRing O] [CommRing T]
    [Algebra O T] extends HeckeLattice O T (O ⊗[ℤ] jacobianPeriodLattice N) where
  act_injective : Function.Injective act
  heckeOp : ℕ → T
  act_heckeOp : ∀ (n : ℕ) (φ : jacobianPeriodLattice N), ∃ ψ : jacobianPeriodLattice N,
    (ψ : Module.Dual ℂ (CuspForm (Gamma0 N) 2)) =
      (φ : Module.Dual ℂ (CuspForm (Gamma0 N) 2)) ∘ₗ CuspForm.gamma0Hecke N n ∧
    act (heckeOp n) ((1 : O) ⊗ₜ[ℤ] φ) = (1 : O) ⊗ₜ[ℤ] ψ
  adjoin_heckeOp : Algebra.adjoin O (Set.range heckeOp) = ⊤
  atkinLehner_induced : ComplementaryLemmas.IsInducedBy
    (ModularForm.atkinLehnerMatrix ⟨N, NeZero.pos N⟩) atkinLehner.toLinearMap
  intersection_baseChange : ∃ e : LinearMap.BilinForm ℤ (jacobianPeriodLattice N),
    ComplementaryLemmas.IsIntersectionForm N e ∧ intersection = e.baseChange O
  intersection_alternating : ∀ x, intersection x x = 0

/-- Level raising between the homology lattices of levels `N` and `N' = Np²`, `p ∤ N`, `p ≠ ℓ`:
the maps `α_*, β_*, γ_*` induced by `τ ↦ τ`, `τ ↦ pτ`, `τ ↦ p²τ` (so `L'_T → (L_T)³`), with
`T_p = heckeOp p` (level `N`), the Hecke algebra away from `p` generated by the level-`N'`
operators `heckeOp' n`, `n` prime to `p`, and `T' → T` sending `heckeOp' n ↦ heckeOp n`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, §4.4, p. 130–131, prose.
Catalogue: nt-con-degeneracy-maps-t-t-h-h-between-level-n-and-level-n-hecke-mo. -/
structure HeckeHomology.Degeneracy {N N' : ℕ} [NeZero N] [NeZero N'] {O : Type u} {T : Type v}
    {T' : Type w} [CommRing O] [CommRing T] [Algebra O T] [CommRing T'] [Algebra O T']
    (D : HeckeHomology N O T) (m : Ideal T) (D' : HeckeHomology N' O T') (m' : Ideal T') extends
    HeckeLattice.Degeneracy D.toHeckeLattice m D'.toHeckeLattice m' where
  level_eq : N' = N * prime ^ 2
  not_dvd_level : ¬ prime ∣ N
  alpha_induced : ComplementaryLemmas.IsInducedBy (ModularForm.degeneracyMatrix 1) alpha
  beta_induced : ComplementaryLemmas.IsInducedBy
    (ModularForm.degeneracyMatrix ⟨prime, prime_prime.pos⟩) beta
  gamma_induced : ComplementaryLemmas.IsInducedBy
    (ModularForm.degeneracyMatrix ⟨prime ^ 2, pow_pos prime_prime.pos 2⟩) gamma
  heckeOp_eq : heckeOp = D.heckeOp prime
  awayFrom_eq : awayFrom = Algebra.adjoin O (D'.heckeOp '' {n | n.Coprime prime})
  heckeMap_heckeOp : ∀ (n : ℕ) (hn : D'.heckeOp n ∈ awayFrom), n.Coprime prime →
    heckeMap ⟨D'.heckeOp n, hn⟩ = D.heckeOp n

/-- `Ω_A, Ω'_A` (`H⁰(X_A, Ω¹)`) inside `Ω̃_A, Ω̃'_A` (`H⁰(X_A, Ω¹(D))`), for `A` a `ℤ[1/N]`-algebra,
`X = X_H(N)`, `X' = X_{H'}(N)`, with `Ω̃_A ≅ M₂(Γ_H(N), A) = A ⊗ M₂(Γ_H(N), ℤ)` and
`Ω_A ≅ S₂(Γ_H(N), A) = A ⊗ S₂(Γ_H(N), ℤ)` by `q`-expansion, compatibly with `Ω_A ↪ Ω̃_A`.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 121, prose.
Catalogue: nt-con-differential-modular-form-modules-a-a-a-a. -/
structure DifferentialModules (N : ℕ) [NeZero N] (H H' : Subgroup (ZMod N)ˣ) (A : Type u)
    [CommRing A] where
  isUnit_level : IsUnit (N : A)
  (Ω Ω' Ωlog Ωlog' : ModuleCat.{u} A)
  toLog : Ω ⟶ Ωlog
  toLog' : Ω' ⟶ Ωlog'
  injective_toLog : Function.Injective toLog.hom
  injective_toLog' : Function.Injective toLog'.hom
  qExpansion : Ωlog ≅ ModuleCat.of A (A ⊗[ℤ] ModularForm.integralForms N H)
  qExpansion' : Ωlog' ≅ ModuleCat.of A (A ⊗[ℤ] ModularForm.integralForms N H')
  cuspExpansion : Ω ≅ ModuleCat.of A (A ⊗[ℤ] ModularForm.integralCuspForms N H)
  cuspExpansion' : Ω' ≅ ModuleCat.of A (A ⊗[ℤ] ModularForm.integralCuspForms N H')
  toLog_qExpansion : toLog ≫ qExpansion.hom = cuspExpansion.hom ≫
    ModuleCat.ofHom ((ModularForm.integralCuspForms N H).toIntSubmodule.subtype.baseChange A)
  toLog_qExpansion' : toLog' ≫ qExpansion'.hom = cuspExpansion'.hom ≫
    ModuleCat.ofHom ((ModularForm.integralCuspForms N H').toIntSubmodule.subtype.baseChange A)

/-- For `ℓ` prime, `ℓ ∣ N`, `A` a `ℤ[ℓ/N]`-algebra (`N/ℓ ∈ Aˣ`): the modules of regular
differentials on the Deligne–Rapoport model `X_A`, `X'_A`. When `ℓ ∈ Aˣ` they are the modules `Ω_A`
of `DifferentialModules`. When `ℓ ∉ Aˣ`, `ℓ` divides `N` once, `Γ_H(N)` and `Γ_{H'}(N)` are `Γ₀(ℓ)`
at `ℓ`, and the modules are the base changes `A ⊗_R Ω_R = A ⊗_ℤ Ω_R`, `R = ℤ[ℓ/N]`, of the regular
differentials over `R`. The model is not built here: `Ω_R` is given by `q`-expansions at two cusps.
See more: Darmon–Diamond–Taylor, *Fermat's Last Theorem*, p. 122, prose.
Catalogue: nt-con-regular-model-x-of-the-modular-curve-over-z-n-m-and-the-shea. -/
structure RegularDifferentialModules (N ℓ : ℕ) [NeZero N] (H H' : Subgroup (ZMod N)ˣ) (A : Type u)
    [CommRing A] where
  prime_ell : ℓ.Prime
  dvd_level : ℓ ∣ N
  isUnit_level_div : IsUnit ((N / ℓ : ℕ) : A)
  (Ω Ω' Ωlog Ωlog' : ModuleCat.{u} A)
  toLog : Ω ⟶ Ωlog
  toLog' : Ω' ⟶ Ωlog'
  injective_toLog : Function.Injective toLog.hom
  injective_toLog' : Function.Injective toLog'.hom
  not_sq_dvd_level : ¬ IsUnit (ℓ : A) → ¬ ℓ ^ 2 ∣ N
  ker_le : ¬ IsUnit (ℓ : A) → (ZMod.unitsMap (Nat.div_dvd_of_dvd dvd_level)).ker ≤ H ⊓ H'
  baseChange : ¬ IsUnit (ℓ : A) →
    (Ω ≅ ModuleCat.of A (A ⊗[ℤ] ComplementaryLemmas.regularCuspForms N ℓ H))
  baseChange' : ¬ IsUnit (ℓ : A) →
    (Ω' ≅ ModuleCat.of A (A ⊗[ℤ] ComplementaryLemmas.regularCuspForms N ℓ H'))
  baseChangeLog : ¬ IsUnit (ℓ : A) →
    (Ωlog ≅ ModuleCat.of A (A ⊗[ℤ] ComplementaryLemmas.regularForms N ℓ H))
  baseChangeLog' : ¬ IsUnit (ℓ : A) →
    (Ωlog' ≅ ModuleCat.of A (A ⊗[ℤ] ComplementaryLemmas.regularForms N ℓ H'))
  toLog_baseChange : ∀ h, toLog ≫ (baseChangeLog h).hom = (baseChange h).hom ≫ ModuleCat.ofHom
    ((ComplementaryLemmas.regularCuspForms N ℓ H).subtype.toIntLinearMap.baseChange A)
  toLog_baseChange' : ∀ h, toLog' ≫ (baseChangeLog' h).hom = (baseChange' h).hom ≫ ModuleCat.ofHom
    ((ComplementaryLemmas.regularCuspForms N ℓ H').subtype.toIntLinearMap.baseChange A)
  differentialModules : IsUnit (ℓ : A) → DifferentialModules N H H' A
  differentialModules_Ω : ∀ h, (differentialModules h).Ω = Ω
  differentialModules_Ω' : ∀ h, (differentialModules h).Ω' = Ω'
  differentialModules_Ωlog : ∀ h, (differentialModules h).Ωlog = Ωlog
  differentialModules_Ωlog' : ∀ h, (differentialModules h).Ωlog' = Ωlog'
  differentialModules_toLog : ∀ h, (differentialModules h).toLog =
    eqToHom (differentialModules_Ω h) ≫ toLog ≫ eqToHom (differentialModules_Ωlog h).symm
  differentialModules_toLog' : ∀ h, (differentialModules h).toLog' =
    eqToHom (differentialModules_Ω' h) ≫ toLog' ≫ eqToHom (differentialModules_Ωlog' h).symm

end ModularCurve
