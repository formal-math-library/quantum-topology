import Canon.Lemmas.RepresentationTheory.CellAction.Cells

/-!
# Linked cells

`Links 𝒞` records, for vertices `v`, `w` of distinct letters joined by an edge, how the cell
functor at `v` of a twist at the letter of `w` is made of the cell functors at the targets: the
coefficients of the two coordinates in the transport to `w`, of its section, and the laws they
satisfy.
-/

open MvPolynomial

namespace CellAction

variable {k S V : Type} [Field k] [NeZero (2 : k)] [Fintype S] [DecidableEq S]

/-- A family of subgroups indexed by degree, on which a homogeneous polynomial of degree `n`
raises the index by `2 * n`. -/
def IsGradedFamily {M : Type} [AddCommGroup M] [Module (MvPolynomial S k) M]
    (P : ℤ → AddSubgroup M) : Prop :=
  ∀ {r : MvPolynomial S k} {n : ℕ}, r.IsHomogeneous n → ∀ {a : ℤ} {m : M},
    m ∈ P a → r • m ∈ P (a + 2 * n)

/-- The vertices of a given letter linked to each vertex, with the coefficients that identify
the cell functor of a twist at that letter with the sum of the cell functors at these vertices. -/
structure Links {Ω : Weights k S} (𝒞 : Cells Ω V) where
  targets : V → S → Finset V
  π_eq : ∀ {v t w}, w ∈ targets v t → 𝒞.π w = t
  symm : ∀ {v t w}, w ∈ targets v t → v ∈ targets w (𝒞.π v)
  letter_ne : ∀ {v t w}, w ∈ targets v t → 𝒞.π v ≠ t
  sndCoeff : V → V → MvPolynomial S k
  fstCoeff : V → V → MvPolynomial S k
  invFst : V → V → MvPolynomial S k
  invSnd : V → V → MvPolynomial S k
  isSolution_transport : ∀ {v t w}, w ∈ targets v t →
    ∀ {M N : Type} [AddCommGroup M] [Module (MvPolynomial S k) M] [AddCommGroup N]
      [Module (MvPolynomial S k) N] {u : M →+ N}, Ω.IsTwist t u → ∀ {x y : M},
      𝒞.IsSolution v (u x + Ω.root t • u y) →
        𝒞.IsSolution w (sndCoeff v w • y + fstCoeff v w • x)
  negligible_iff : ∀ {v t}, 𝒞.π v ≠ t →
    ∀ {M N : Type} [AddCommGroup M] [Module (MvPolynomial S k) M] [AddCommGroup N]
      [Module (MvPolynomial S k) N] {u : M →+ N}, Ω.IsTwist t u → ∀ {x y : M},
      𝒞.IsSolution v (u x + Ω.root t • u y) →
        (𝒞.Negligible v (u x + Ω.root t • u y) ↔
          ∀ w ∈ targets v t, 𝒞.Negligible w (sndCoeff v w • y + fstCoeff v w • x))
  isSolution_inv : ∀ {v t w}, w ∈ targets v t →
    ∀ {M N : Type} [AddCommGroup M] [Module (MvPolynomial S k) M] [AddCommGroup N]
      [Module (MvPolynomial S k) N] {u : M →+ N}, Ω.IsTwist t u → ∀ {m : M},
      𝒞.IsSolution w m → 𝒞.IsSolution v (u (invFst v w • m) + Ω.root t • u (invSnd v w • m))
  coeff_inv : ∀ {v t w}, w ∈ targets v t →
    sndCoeff v w * invSnd v w + fstCoeff v w * invFst v w = 1
  coeff_inv_of_ne : ∀ {v t w w'}, w ∈ targets v t → w' ∈ targets v t → w ≠ w' →
    sndCoeff v w' * invSnd v w + fstCoeff v w' * invFst v w = 0
  coeff_mem : ∀ {v t w}, w ∈ targets v t →
    ∀ {M : Type} [AddCommGroup M] [Module (MvPolynomial S k) M] {P : ℤ → AddSubgroup M},
      IsGradedFamily (k := k) (S := S) P → ∀ {a : ℤ} {x y : M}, x ∈ P (a + 1) → y ∈ P (a - 1) →
        sndCoeff v w • y + fstCoeff v w • x ∈ P (a + 𝒞.depth v - 𝒞.depth w)
  inv_mem : ∀ {v t w}, w ∈ targets v t →
    ∀ {M : Type} [AddCommGroup M] [Module (MvPolynomial S k) M] {P : ℤ → AddSubgroup M},
      IsGradedFamily (k := k) (S := S) P → ∀ {a : ℤ} {m : M},
      m ∈ P (a + 𝒞.depth v - 𝒞.depth w) →
        invFst v w • m ∈ P (a + 1) ∧ invSnd v w • m ∈ P (a - 1)
  back : ∀ {v t w}, w ∈ targets v t → ∃ κ : k, κ ≠ 0 ∧
    ∀ v' ∈ targets w (𝒞.π v), ∀ {M N : Type} [AddCommGroup M] [Module (MvPolynomial S k) M]
      [AddCommGroup N] [Module (MvPolynomial S k) N] {u : M →+ N},
      ∀ h : Ω.IsTwist (𝒞.π v) u, ∀ {m : M}, 𝒞.IsSolution v m →
        𝒞.Negligible v' (sndCoeff w v' •
            h.snd ((sndCoeff v w + fstCoeff v w * Ω.root t) • u m) +
          fstCoeff w v' • h.fst ((sndCoeff v w + fstCoeff v w * Ω.root t) • u m) -
            (C (open Classical in if v' = v then κ else 0) : MvPolynomial S k) • m)

namespace Links

variable {Ω : Weights k S} {𝒞 : Cells Ω V} (Λ : Links 𝒞) {M N : Type} [AddCommGroup M]
  [Module (MvPolynomial S k) M] [AddCommGroup N] [Module (MvPolynomial S k) N]
  {v w : V} {t : S} {u : M →+ N} (h : Ω.IsTwist t u)

/-- The transport from the cell functor of a twist at `v` to that of the module at `w`. -/
noncomputable def transport (v w : V) : N →+ M where
  toFun e := Λ.sndCoeff v w • h.snd e + Λ.fstCoeff v w • h.fst e
  map_zero' := by
    have h1 := h.coord_u 0
    rw [map_zero] at h1
    rw [h1.1, h1.2, smul_zero, smul_zero, add_zero]
  map_add' e e' := by
    rw [(h.coord_add e e').1, (h.coord_add e e').2, smul_add, smul_add]
    abel

theorem transport_pair (x y : M) :
    Λ.transport h v w (u x + Ω.root t • u y) = Λ.sndCoeff v w • y + Λ.fstCoeff v w • x := by
  simp [transport, (h.coord_pair x y).1, (h.coord_pair x y).2]

theorem transport_map {M' N' : Type} [AddCommGroup M'] [Module (MvPolynomial S k) M']
    [AddCommGroup N'] [Module (MvPolynomial S k) N'] {u' : M' →+ N'} (h' : Ω.IsTwist t u')
    (f : M →ₗ[MvPolynomial S k] M') (F : N →ₗ[MvPolynomial S k] N')
    (hF : ∀ m, F (u m) = u' (f m)) (e : N) :
    Λ.transport h' v w (F e) = f (Λ.transport h v w e) := by
  obtain ⟨h1, h2⟩ := h.coord_map h' f F hF e
  simp [transport, h1, h2]

theorem transport_smul {r : MvPolynomial S k} (hr : Ω.refl t r = r) (e : N) :
    Λ.transport h v w (r • e) = r • Λ.transport h v w e :=
  Λ.transport_map h h (LinearMap.lsmul (MvPolynomial S k) M r)
    (LinearMap.lsmul (MvPolynomial S k) N r) (fun m => by simp [h.invLinear r hr]) e

theorem isSolution_transport' (hw : w ∈ Λ.targets v t) {e : N} (he : 𝒞.IsSolution v e) :
    𝒞.IsSolution w (Λ.transport h v w e) := by
  rw [← h.fst_add_snd e] at he ⊢
  rw [transport_pair]
  exact Λ.isSolution_transport hw h he

theorem negligible_iff_transport (hne : 𝒞.π v ≠ t) {e : N} (he : 𝒞.IsSolution v e) :
    𝒞.Negligible v e ↔ ∀ w ∈ Λ.targets v t, 𝒞.Negligible w (Λ.transport h v w e) := by
  rw [← h.fst_add_snd e] at he ⊢
  simp only [transport_pair]
  exact Λ.negligible_iff hne h he

/-- The section of the transport. -/
noncomputable def transportInv (_h : Ω.IsTwist t u) (v w : V) (m : M) : N :=
  u (Λ.invFst v w • m) + Ω.root t • u (Λ.invSnd v w • m)

theorem transport_transportInv (hw : w ∈ Λ.targets v t) (m : M) :
    Λ.transport h v w (Λ.transportInv h v w m) = m := by
  rw [transportInv, transport_pair, smul_smul, smul_smul, ← add_smul, Λ.coeff_inv hw, one_smul]

theorem transport_transportInv_of_ne {w' : V} (hw : w ∈ Λ.targets v t)
    (hw' : w' ∈ Λ.targets v t) (hne : w ≠ w') (m : M) :
    Λ.transport h v w' (Λ.transportInv h v w m) = 0 := by
  rw [transportInv, transport_pair, smul_smul, smul_smul, ← add_smul,
    Λ.coeff_inv_of_ne hw hw' hne, zero_smul]

/-- The sum of the sections, one for each target. -/
noncomputable def transportInvSum (v : V) (f : V → M) : N :=
  ∑ w ∈ Λ.targets v t, Λ.transportInv h v w (f w)

theorem transport_transportInvSum (hw : w ∈ Λ.targets v t) (f : V → M) :
    Λ.transport h v w (Λ.transportInvSum h v f) = f w := by
  rw [transportInvSum, map_sum, Finset.sum_eq_single w]
  · exact Λ.transport_transportInv h hw _
  · exact fun w' hw' hne => Λ.transport_transportInv_of_ne h hw' hw hne _
  · exact fun hn => absurd hw hn

theorem isSolution_transportInvSum {f : V → M}
    (hf : ∀ w ∈ Λ.targets v t, 𝒞.IsSolution w (f w)) :
    𝒞.IsSolution v (Λ.transportInvSum h v f) :=
  Cells.IsSolution.sum _ fun w hw => Λ.isSolution_inv hw h (hf w hw)

/-- The scalar by which the transport acts on `u (root • m) + root • u m`. -/
noncomputable def unitCoeff (v w : V) : MvPolynomial S k :=
  Λ.sndCoeff v w + Λ.fstCoeff v w * Ω.root (𝒞.π w)

theorem transport_unit (hw : w ∈ Λ.targets v t) (m : M) :
    Λ.transport h v w (u (Ω.root t • m) + Ω.root t • u m) = Λ.unitCoeff v w • m := by
  rw [transport_pair, unitCoeff, Λ.π_eq hw, add_smul, mul_smul]

/-- Transporting a unit to a neighbour and back gives a non-zero multiple of the identity at the
vertex, and nothing at the others. -/
theorem exists_back (hw : w ∈ Λ.targets v t) : ∃ κ : k, κ ≠ 0 ∧
    ∀ v' ∈ Λ.targets w (𝒞.π v), ∀ {M N : Type} [AddCommGroup M] [Module (MvPolynomial S k) M]
      [AddCommGroup N] [Module (MvPolynomial S k) N] {u : M →+ N},
      ∀ h : Ω.IsTwist (𝒞.π v) u, ∀ {m : M}, 𝒞.IsSolution v m →
        𝒞.Negligible v' (Λ.transport h w v' (Λ.unitCoeff v w • u m) -
          (C (open Classical in if v' = v then κ else 0) : MvPolynomial S k) • m) := by
  obtain ⟨κ, hκ, hb⟩ := Λ.back hw
  refine ⟨κ, hκ, fun v' hv' M N _ _ _ _ u h m hm => ?_⟩
  rw [unitCoeff, Λ.π_eq hw]
  exact hb v' hv' h hm

end Links

end CellAction
