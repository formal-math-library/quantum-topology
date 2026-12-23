import Canon.Other.Proofs.Lemmas.Braid.BlockSwap
import Canon.Other.Proofs.Lemmas.FiniteType.BraidClosure.Compose
import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.CommutatorLevels
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.Basic
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.ClosureClass
import Mathlib.Data.Fin.Tuple.Basic

/-!
# The monoid of `Y_n`-classes from closed braids

Suppose that two braids with framing numbers, put side by side, present a connected sum of the
homology spheres that they present. Braids side by side may change places by a conjugation and
are associative, so connected sum is commutative and associative on `Y_n`-classes as soon as it
respects them, and the classes form a commutative monoid in which juxtaposition is the product.

## Main results

* `Canon.SphereYClass.exists_commMonoid_of_braids`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

open BraidGroup

namespace SphereYClass

variable {n : ℕ}

/-- Connected sums give a commutative monoid of `Y_n`-classes, with the class of `S` as one and
braids side by side as the product, when they respect the classes and every homology sphere is
presented by a braid, two braids side by side presenting a connected sum and no strand presenting
`S`. -/
theorem exists_commMonoid_of_braids (S : OrientedHomologySphere)
    (hcongr : ∀ M M' N N' P P' : OrientedHomologySphere,
      IsOrientedConnectedSum M.orientation N.orientation P.orientation →
      IsOrientedConnectedSum M'.orientation N'.orientation P'.orientation →
      mk n M = mk n M' → mk n N = mk n N' → mk n P = mk n P')
    (hexists : ∀ c : HomologySphereClass, ∃ (m : ℕ) (β : BraidGroup m) (φ : Fin m → ℤ),
      IsClosureClass β φ c)
    (hside : ∀ (m k : ℕ) (β : BraidGroup m) (φ : Fin m → ℤ) (γ : BraidGroup k) (ψ : Fin k → ℤ)
      (c d : HomologySphereClass), IsClosureClass β φ c → IsClosureClass γ ψ d →
      ∃ M N P : OrientedHomologySphere, M.toClass = c ∧ N.toClass = d ∧
        IsOrientedConnectedSum M.orientation N.orientation P.orientation ∧
        IsClosureClass (inclusion (Nat.le_add_right m k) β * shift m le_rfl γ) (Fin.append φ ψ)
          P.toClass)
    (hempty : IsClosureClass (1 : BraidGroup 0) Fin.elim0 S.toClass) :
    ∃ _ : CommMonoid (SphereYClass n), (1 : SphereYClass n) = mk n S ∧
      (∀ M N P : OrientedHomologySphere,
        IsOrientedConnectedSum M.orientation N.orientation P.orientation →
          mk n M * mk n N = mk n P) ∧
      ∀ (m k : ℕ) (β : BraidGroup m) (φ : Fin m → ℤ) (γ : BraidGroup k) (ψ : Fin k → ℤ)
        (c d e : HomologySphereClass), IsClosureClass β φ c → IsClosureClass γ ψ d →
        IsClosureClass (inclusion (Nat.le_add_right m k) β * shift m le_rfl γ) (Fin.append φ ψ) e →
          ofClass n c * ofClass n d = ofClass n e := by
  have hsum : ∀ {m k : ℕ} {β : BraidGroup m} {φ : Fin m → ℤ} {γ : BraidGroup k} {ψ : Fin k → ℤ}
      {M N P : OrientedHomologySphere} {e : HomologySphereClass},
      IsClosureClass β φ M.toClass → IsClosureClass γ ψ N.toClass →
      IsOrientedConnectedSum M.orientation N.orientation P.orientation →
      IsClosureClass (inclusion (Nat.le_add_right m k) β * shift m le_rfl γ) (Fin.append φ ψ) e →
        ofClass n e = mk n P := by
    intro m k β φ γ ψ M N P e hM hN hP he
    obtain ⟨M', N', P', eM, eN, hP', he'⟩ := hside m k β φ γ ψ _ _ hM hN
    rw [he.unique he', ofClass_toClass]
    exact hcongr _ _ _ _ _ _ hP' hP (congrArg (ofClass n) eM) (congrArg (ofClass n) eN)
  have hswap : ∀ {N m k : ℕ} {β : BraidGroup m} {φ : Fin m → ℤ} {γ : BraidGroup k}
      {ψ : Fin k → ℤ} {e : HomologySphereClass} (hN : k + m = N) {χ : Fin N → ℤ},
      (∀ p, χ p = Fin.append ψ φ (p.cast hN.symm)) →
      IsClosureClass (inclusion (show k ≤ N by omega) γ * shift k (show k + m ≤ N by omega) β) χ
        e →
      IsClosureClass (inclusion (Nat.le_add_right k m) γ * shift k le_rfl β) (Fin.append ψ φ)
        e := by
    intro N m k β φ γ ψ e hN χ hχ h
    subst hN
    rwa [show χ = Fin.append ψ φ from funext hχ] at h
  have hcomm : ∀ M N P P' : OrientedHomologySphere,
      IsOrientedConnectedSum M.orientation N.orientation P.orientation →
      IsOrientedConnectedSum N.orientation M.orientation P'.orientation → mk n P = mk n P' := by
    intro M N P P' hP hP'
    obtain ⟨m, β, φ, hM⟩ := hexists M.toClass
    obtain ⟨k, γ, ψ, hN⟩ := hexists N.toClass
    obtain ⟨-, -, Q, -, -, -, hQ⟩ := hside m k β φ γ ψ _ _ hM hN
    obtain ⟨g, hg₁, hg₂, hg⟩ := exists_blockSwap (N := m + k) (m := m) (k := k) rfl
    have h := (isClosureClass_conj g).2 hQ
    rw [hg] at h
    rw [← hsum hM hN hP hQ]
    refine hsum hN hM hP' (hswap (add_comm k m) (fun p => ?_) h)
    rcases lt_or_ge (p : ℕ) k with hp | hp
    · have e : toPerm g p = Fin.natAdd m ⟨p, hp⟩ := Fin.ext (by simpa using hg₁ ⟨p, hp⟩)
      rw [Function.comp_apply, e, Fin.append_right,
        show p.cast (add_comm m k) = Fin.castAdd m ⟨p, hp⟩ from Fin.ext rfl, Fin.append_left]
    · have hpm : (p : ℕ) - k < m := by omega
      have e : toPerm g p = Fin.castAdd k ⟨(p : ℕ) - k, hpm⟩ := Fin.ext (by
        have := hg₂ ⟨(p : ℕ) - k, hpm⟩
        simpa [show k + ((p : ℕ) - k) = p by omega] using this)
      rw [Function.comp_apply, e, Fin.append_left,
        show p.cast (add_comm m k) = Fin.natAdd k ⟨(p : ℕ) - k, hpm⟩ from
          Fin.ext (by simp; omega), Fin.append_right]
  have hcast : ∀ {m m' : ℕ} (hm : m = m') {β : BraidGroup m} {φ : Fin m → ℤ}
      {e : HomologySphereClass}, IsClosureClass β φ e →
      IsClosureClass (inclusion hm.le β) (φ ∘ Fin.cast hm.symm) e := by
    intro m m' hm β φ e h
    subst hm
    rwa [show inclusion (le_refl m) β = β from DFunLike.congr_fun
      (hom_ext (φ := inclusion (le_refl m)) (ψ := MonoidHom.id _) fun i => by simp) β,
      show φ ∘ Fin.cast rfl = φ from funext fun p => by simp]
  have hassoc : ∀ M N L P Q R R' : OrientedHomologySphere,
      IsOrientedConnectedSum M.orientation N.orientation P.orientation →
      IsOrientedConnectedSum P.orientation L.orientation R.orientation →
      IsOrientedConnectedSum N.orientation L.orientation Q.orientation →
      IsOrientedConnectedSum M.orientation Q.orientation R'.orientation →
        mk n R = mk n R' := by
    intro M N L P Q R R' hP hR hQ hR'
    obtain ⟨m, β, φ, hM⟩ := hexists M.toClass
    obtain ⟨k, γ, ψ, hN⟩ := hexists N.toClass
    obtain ⟨l, δ, χ, hL⟩ := hexists L.toClass
    obtain ⟨-, -, P₀, -, -, -, hP₀⟩ := hside m k β φ γ ψ _ _ hM hN
    obtain ⟨-, -, Q₀, -, -, -, hQ₀⟩ := hside k l γ ψ δ χ _ _ hN hL
    obtain ⟨P₁, L₁, R₁, eP₁, eL₁, hR₁, hR₁'⟩ := hside (m + k) l _ _ δ χ _ _ hP₀ hL
    obtain ⟨M₂, Q₂, R₂, eM₂, eQ₂, hR₂, hR₂'⟩ := hside m (k + l) β φ _ _ _ _ hM hQ₀
    have h₁ : mk n R₁ = mk n R := hcongr _ _ _ _ _ _ hR₁ hR
      ((congrArg (ofClass n) eP₁).trans (hsum hM hN hP hP₀)) (congrArg (ofClass n) eL₁)
    have h₂ : mk n R₂ = mk n R' := hcongr _ _ _ _ _ _ hR₂ hR'
      (congrArg (ofClass n) eM₂) ((congrArg (ofClass n) eQ₂).trans (hsum hN hL hQ hQ₀))
    rw [← h₁, ← h₂]
    have h := hcast (add_assoc m k l) hR₁'
    rw [map_mul, map_mul, map_mul, inclusion_inclusion, inclusion_inclusion,
      inclusion_shift_eq, inclusion_shift_eq, inclusion_shift_eq] at h
    rw [map_mul, shift_inclusion, shift_shift, ← mul_assoc] at hR₂'
    have e : Fin.append (Fin.append φ ψ) χ ∘ Fin.cast (add_assoc m k l).symm =
        Fin.append φ (Fin.append ψ χ) := by
      rw [Fin.append_assoc]
      funext p
      simp
    rw [e] at h
    exact congrArg (ofClass n) (h.unique hR₂')
  have hone : ∀ M P : OrientedHomologySphere,
      IsOrientedConnectedSum S.orientation M.orientation P.orientation → mk n P = mk n M := by
    intro M P hP
    obtain ⟨m, β, φ, hM⟩ := hexists M.toClass
    rw [← ofClass_toClass M]
    refine (hsum hempty hM hP ?_).symm
    have h := hcast (zero_add m).symm hM
    rw [map_one, one_mul, Fin.elim0_append]
    convert h using 2
    refine hom_ext fun i => ?_
    simp
  obtain ⟨inst, h1, hmul⟩ := exists_commMonoid S hcongr hcomm hassoc hone
  refine ⟨inst, h1, hmul, fun m k β φ γ ψ c d e hc hd he => ?_⟩
  obtain ⟨M, rfl⟩ : ∃ M : OrientedHomologySphere, M.toClass = c := Quot.exists_rep c
  obtain ⟨N, rfl⟩ : ∃ N : OrientedHomologySphere, N.toClass = d := Quot.exists_rep d
  obtain ⟨P, hP⟩ := exists_orientedHomologySphere_connectedSum M N
  exact (hmul M N P hP).trans (hsum hc hd hP he).symm

end SphereYClass

end Canon
