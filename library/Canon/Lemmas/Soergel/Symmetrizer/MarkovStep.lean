import Canon.Lemmas.Braid.MarkovConj
import Canon.Lemmas.Soergel.Stabilisation
import Canon.Lemmas.Soergel.ExtendTensor
import Canon.Lemmas.Soergel.Symmetrizer.BlockCalculus
import Canon.Lemmas.Soergel.Symmetrizer.GrowthRule
import Canon.Lemmas.Soergel.Symmetrizer.SelfExt

/-!
# The Markov step of the Elias–Hogancamp recursion

In the computation of the homology of the torus links by Elias and Hogancamp, a strand that
closes up next to a symmetrizer `K_l` joins it: the symmetrizer `K_{l+1}` is the mapping cone of a
chain map `q (F(Y) ⊗ K_l[y]) → F(X) ⊗ K_l[y]`, where `X = σ_0 ⋯ σ_{l-1}` carries the new strand
across the `l` strands of `K_l` and `Y` is the same braid with all crossings changed, and in each
of the two vertices the new strand is removed by the second Markov move, at the price of a
shift. This file proves that step for the triply graded homology, first for arbitrary complexes
with the properties used, then for the blocks of a family of symmetrizers.

## Main results

* `Soergel.BimoduleComplex.IsCone.isFreeOfParity_tensor`: the parity argument for a mapping cone
  whose two ends have free homology in the homological degrees of one parity.
* `Soergel.HHH.nonempty_linearEquiv_inclSucc_mul_mul`: stabilisation inside a trace: for a
  crossing `s` that satisfies the second Markov move, the homology of `F(u s v) ⊗ E[y]` is that
  of `F(u v) ⊗ E`, shifted.
* `Soergel.HHH.nonempty_linearEquiv_markov_vertex`: the homology of a vertex of the cone.
* `Soergel.HHH.isFreeOfParity_markov_of_isCone`: the Markov step for arbitrary complexes `E` on
  `m + 1` strands and `E'` on `m + 2` strands.
* `Soergel.KFamily.isFreeOfParity_markov`, `Soergel.KFamily.isEvenFree_markov`: **the Markov
  step** for the blocks of a family of symmetrizers: for `1 ≤ l ≤ n`, a braid word `u` on `n`
  strands and `c = σ_l ⋯ σ_{n-1}`, the ranks of the homology of `F(c u c⁻¹) ⊗ E'`, with `E'` the
  normalised symmetrizer on the first `l + 1` of `n + 1` strands, are those of `F(u) ⊗ E`, with
  `E` the normalised symmetrizer on the first `l` of `n` strands, in the tridegrees
  `(a + 2 l, j, b - 2 l)` and `(a + 2, j - 1, b)`.
-/

noncomputable section

namespace Soergel

open BimoduleComplex Braid.BraidGroup

variable {k : Type} [CommRing k]

section Parity

variable {n : ℕ}

/-- Only the parity of `p` matters in `HHH.IsFreeOfParity M p`. -/
theorem HHH.IsFreeOfParity.congr_parity {M : BimoduleComplex k n} {p p' : ℤ}
    (h : HHH.IsFreeOfParity M p) (hp : Even (p' - p)) : HHH.IsFreeOfParity M p' := by
  intro a j b
  obtain ⟨h1, h2, h3⟩ := h a j b
  refine ⟨h1, h2, fun hb => h3 ?_⟩
  have e : b + p = b + p' - (p' - p) := by ring
  rw [e]
  exact hb.sub_even hp

/-- Transport of freeness and parity along isomorphisms of the triply graded homologies that
shift the homological degree by `d`, possibly between complexes over different numbers of
variables and with any change of the two other degrees. -/
theorem HHH.IsFreeOfParity.of_nonempty_linearEquiv {n' : ℕ} {M : BimoduleComplex k n}
    {N : BimoduleComplex k n'} {p : ℤ} (h : HHH.IsFreeOfParity N p) (d : ℤ)
    (e : ∀ a j b : ℤ, ∃ a' j' : ℤ, Nonempty (HHH M a j b ≃ₗ[k] HHH N a' j' (b + d))) :
    HHH.IsFreeOfParity M (p + d) := by
  intro a j b
  obtain ⟨a', j', ⟨e⟩⟩ := e a j b
  obtain ⟨h1, h2, h3⟩ := h a' j' (b + d)
  refine ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm, fun hb => ?_⟩
  have : Subsingleton (HHH N a' j' (b + d)) := h3 (by rwa [add_assoc, add_comm d p])
  exact e.toEquiv.subsingleton

/-- **The parity argument for a cone with known ends.** If the triply graded homologies of `A`
and of `B` are free and concentrated in the homological degrees of one parity, then so is that
of the complex `(A → B)`, and its ranks are the sums of the ranks of those of `A` and `B`. -/
theorem HHH.isFreeOfParity_cone [Nontrivial k] (A B : BimoduleComplex k n)
    (f : A.carrier →ₗ[k] B.carrier) (hf : A.IsHom B 1 f) (hd : B.d ∘ₗ f + f ∘ₗ A.d = 0) (p : ℤ)
    (hA : HHH.IsFreeOfParity A p) (hB : HHH.IsFreeOfParity B p) :
    HHH.IsFreeOfParity (cone A B f hf hd) p ∧
      ∀ a j b : ℤ, Module.finrank k (HHH (cone A B f hf hd) a j b) =
        Module.finrank k (HHH B a j b) + Module.finrank k (HHH A a j b) := by
  have key : ∀ a j b : ℤ, (Module.Free k (HHH (cone A B f hf hd) a j b) ∧
      Module.Finite k (HHH (cone A B f hf hd) a j b) ∧
      Module.finrank k (HHH (cone A B f hf hd) a j b) =
        Module.finrank k (HHH B a j b) + Module.finrank k (HHH A a j b)) ∧
      (Odd (b + p) → Subsingleton (HHH (cone A B f hf hd) a j b)) := by
    intro a j b
    obtain ⟨α, β, δ, h1, h2, h3⟩ := HHH.exists_cone_exact A B f hf hd a j
    have hδ : ∀ b (x : HHH A a j b), δ b x = 0 := by
      intro b x
      rcases Int.even_or_odd (b + p) with hb | hb
      · have := (hB a j (b + 1)).2.2 (by
          have e : b + 1 + p = b + p + 1 := by ring
          rw [e]
          exact hb.add_one)
        exact Subsingleton.elim _ _
      · have := (hA a j b).2.2 hb
        rw [Subsingleton.elim x 0, map_zero]
    have hβ : Function.Surjective (β b) := fun z => (h2 b z).1 (hδ b z)
    have hα : Function.Injective (α b) := by
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by ring⟩
      refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      obtain ⟨z, rfl⟩ := (h3 b' x).1 hx
      exact hδ b' z
    have i1 := (hA a j b).1
    have i2 := (hA a j b).2.1
    have i3 := (hB a j b).1
    have i4 := (hB a j b).2.1
    refine ⟨free_finite_finrank_of_shortExact hα hβ (h1 b), fun hb => ?_⟩
    have hA' := (hA a j b).2.2 hb
    have hB' := (hB a j b).2.2 hb
    refine ⟨fun y y' => ?_⟩
    have h0 : ∀ y : HHH (cone A B f hf hd) a j b, y = 0 := by
      intro y
      obtain ⟨x, rfl⟩ := (h1 b y).1 (Subsingleton.elim _ _)
      rw [Subsingleton.elim x 0, map_zero]
    rw [h0 y, h0 y']
  exact ⟨fun a j b => ⟨(key a j b).1.1, (key a j b).1.2.1, (key a j b).2⟩,
    fun a j b => (key a j b).1.2.2⟩

/-- **The parity argument for a mapping cone tensored with a complex.** Let `C` be the mapping
cone of a chain map `A → B`. If the triply graded homologies of `T⁻¹ A ⊗ G` and of `B ⊗ G` are
free and concentrated in the homological degrees of one parity, then so is that of `C ⊗ G`, and
its ranks are the sums of the ranks of the two. -/
theorem BimoduleComplex.IsCone.isFreeOfParity_tensor [Nontrivial k] {C A B : BimoduleComplex k n}
    (hcone : IsCone C A B) (G : BimoduleComplex k n) (p : ℤ)
    (hA : HHH.IsFreeOfParity ((A.shift 0 (-1)).tensor G) p)
    (hB : HHH.IsFreeOfParity (B.tensor G) p) :
    HHH.IsFreeOfParity (C.tensor G) p ∧
      ∀ a j b : ℤ, Module.finrank k (HHH (C.tensor G) a j b) =
        Module.finrank k (HHH (B.tensor G) a j b) +
          Module.finrank k (HHH ((A.shift 0 (-1)).tensor G) a j b) := by
  obtain ⟨φ, e⟩ := hcone
  have hf : (A.shift 0 (-1)).IsHom B 1 φ.toFun := (isBimodHom_zero_iff_isHom 1 _).1 φ.isBimodHom
  have hd : B.d ∘ₗ φ.toFun + φ.toFun ∘ₗ (A.shift 0 (-1)).d = 0 :=
    LinearMap.ext fun v => by
      have h := φ.anti v
      rw [add_comm] at h
      exact h
  have eC : ∀ a j b : ℤ, Nonempty (HHH (C.tensor G) a j b ≃ₗ[k]
      HHH (coneTensor (A.shift 0 (-1)) B G φ.toFun hf hd) a j b) := fun a j b =>
    (HtpyEquiv.trans (e.tensor (HtpyEquiv.refl G))
      ⟨HtpyData.coneTensor _ _ G φ.toFun hf hd⟩).homotopyEquivalent.nonempty_linearEquiv_HHH a j b
  obtain ⟨hC, hrank⟩ := HHH.isFreeOfParity_cone _ _ _
    (isHom_tensorRightMap _ _ G φ.toFun hf) (tensorRightMap_anticomm _ _ G φ.toFun hf hd) p hA hB
  refine ⟨?_, fun a j b => ?_⟩
  · have := hC.of_nonempty_linearEquiv 0 fun a j b => ⟨a, j, by
      rw [add_zero]; exact eC a j b⟩
    rwa [add_zero] at this
  · obtain ⟨e₁⟩ := eC a j b
    rw [e₁.finrank_eq, hrank a j b]

end Parity

section Conjugation

variable {n : ℕ}

/-- Absorbing a braid: if `F(x) ⊗ E` is a shift of `E`, then the triply graded homology of
`F(w x) ⊗ E` is that of `F(w) ⊗ E` with the degrees shifted. -/
theorem HHH.nonempty_linearEquiv_mul_of_htpyEquiv_shift {E : BimoduleComplex k n}
    {x : Braid.BraidGroup n} {r s : ℤ}
    (hx : HtpyEquiv ((rouquierBraid k n x).tensor E) (E.shift r s)) (w : Braid.BraidGroup n)
    (a j b : ℤ) :
    Nonempty (HHH ((rouquierBraid k n (w * x)).tensor E) a j b ≃ₗ[k]
      HHH ((rouquierBraid k n w).tensor E) (a - r) j (b - s)) := by
  have h1 : HtpyEquiv ((rouquierBraid k n (w * x)).tensor E)
      (((rouquierBraid k n w).tensor E).shift r s) :=
    (((htpyEquiv_rouquierBraid_mul k n w x).tensor (HtpyEquiv.refl E)).trans
      (HtpyEquiv.assoc _ _ _)).trans
      (((HtpyEquiv.refl _).tensor hx).trans (HtpyEquiv.tensorShift _ _ _ _))
  obtain ⟨e₁⟩ := h1.homotopyEquivalent.nonempty_linearEquiv_HHH a j b
  obtain ⟨e₂⟩ := Crossing.HHH_shift_nonempty_linearEquiv
    ((rouquierBraid k n w).tensor E) r s a j b
  exact ⟨e₁.trans e₂⟩

end Conjugation

section Stabilisation

variable {m : ℕ}

/-- A complex with a model free on the right keeps one when a variable is added. -/
theorem BimoduleComplex.RightFreeUpToHtpy.extend {n : ℕ} {M : BimoduleComplex k n}
    (h : M.RightFreeUpToHtpy) : M.extend.RightFreeUpToHtpy := by
  obtain ⟨X, hX, hM⟩ := h
  exact ⟨X.extend, hX.extend, hM.extend⟩

/-- A complex with a model free on the right keeps one when its degrees are shifted. -/
theorem BimoduleComplex.RightFreeUpToHtpy.shift {n : ℕ} {M : BimoduleComplex k n}
    (h : M.RightFreeUpToHtpy) (a b : ℤ) : (M.shift a b).RightFreeUpToHtpy := by
  obtain ⟨X, hX, hM⟩ := h
  exact ⟨X.shift a b, hX.shift a b, hM.shift a b⟩

/-- **Stabilisation inside a trace.** Let `s` be a braid on `m + 2` strands such that the triply
graded homology of `F(s) ⊗ M[y]` is that of `M` with the degrees shifted by `(p, q, t)`, for
every complex `M` on `m + 1` strands. Then, for braids `u`, `v` on `m + 1` strands read on
`m + 2` strands and a complex `E` with a model free on the right, the triply graded homology of
`F(u s v) ⊗ E[y]` is that of `F(u v) ⊗ E` with the degrees shifted by `(p, q, t)`. -/
theorem HHH.nonempty_linearEquiv_inclSucc_mul_mul {E : BimoduleComplex k (m + 1)}
    (hE : E.RightFreeUpToHtpy) {s : Braid.BraidGroup (m + 2)} {p q t : ℤ}
    (hs : ∀ (M : BimoduleComplex k (m + 1)) (a j b : ℤ),
      Nonempty (HHH ((rouquierBraid k (m + 2) s).tensor M.extend) a j b ≃ₗ[k]
        HHH M (a + p) (j + q) (b + t)))
    (u v : Braid.BraidGroup (m + 1)) (a j b : ℤ) :
    Nonempty (HHH ((rouquierBraid k (m + 2)
        (inclSucc (m + 1) u * s * inclSucc (m + 1) v)).tensor E.extend) a j b ≃ₗ[k]
      HHH ((rouquierBraid k (m + 1) (u * v)).tensor E) (a + p) (j + q) (b + t)) := by
  have hvE : ((rouquierBraid k (m + 1) v).tensor E).RightFreeUpToHtpy :=
    exists_rightFree_htpyEquiv_rouquierBraid_tensor v hE
  have h1 : HtpyEquiv ((rouquierBraid k (m + 2)
        (inclSucc (m + 1) u * s * inclSucc (m + 1) v)).tensor E.extend)
      ((rouquierBraid k (m + 2) (inclSucc (m + 1) u)).tensor
        ((rouquierBraid k (m + 2) s).tensor ((rouquierBraid k (m + 1) v).tensor E).extend)) :=
    ((((htpyEquiv_rouquierBraid_mul k (m + 2) (inclSucc (m + 1) u * s) (inclSucc (m + 1) v)).trans
      ((htpyEquiv_rouquierBraid_mul k (m + 2) (inclSucc (m + 1) u) s).tensor
        (HtpyEquiv.refl _))).tensor (HtpyEquiv.refl E.extend)).trans
      ((HtpyEquiv.assoc _ _ _).trans (HtpyEquiv.assoc _ _ _))).trans
      ((HtpyEquiv.refl _).tensor ((HtpyEquiv.refl _).tensor
        (((htpyEquiv_rouquierBraid_inclSucc k (m + 1) v).tensor (HtpyEquiv.refl E.extend)).trans
          (HtpyEquiv.extend_tensor _ _).symm)))
  have h2 : HtpyEquiv
      (((rouquierBraid k (m + 2) s).tensor ((rouquierBraid k (m + 1) v).tensor E).extend).tensor
        (rouquierBraid k (m + 2) (inclSucc (m + 1) u)))
      ((rouquierBraid k (m + 2) s).tensor
        (((rouquierBraid k (m + 1) v).tensor E).tensor (rouquierBraid k (m + 1) u)).extend) :=
    (HtpyEquiv.assoc _ _ _).trans ((HtpyEquiv.refl _).tensor
      (((HtpyEquiv.refl _).tensor (htpyEquiv_rouquierBraid_inclSucc k (m + 1) u)).trans
        (HtpyEquiv.extend_tensor _ _).symm))
  have h3 : HtpyEquiv
      ((rouquierBraid k (m + 1) u).tensor ((rouquierBraid k (m + 1) v).tensor E))
      ((rouquierBraid k (m + 1) (u * v)).tensor E) :=
    (HtpyEquiv.assoc _ _ _).symm.trans
      ((htpyEquiv_rouquierBraid_mul k (m + 1) u v).symm.tensor (HtpyEquiv.refl E))
  obtain ⟨e₁⟩ := h1.homotopyEquivalent.nonempty_linearEquiv_HHH a j b
  obtain ⟨e₂⟩ := HHH.nonempty_linearEquiv_tensor_comm
    (exists_rightFree_htpyEquiv_rouquierBraid (inclSucc (m + 1) u))
    (exists_rightFree_htpyEquiv_rouquierBraid_tensor s hvE.extend) a j b
  obtain ⟨e₃⟩ := h2.homotopyEquivalent.nonempty_linearEquiv_HHH a j b
  obtain ⟨e₄⟩ := hs (((rouquierBraid k (m + 1) v).tensor E).tensor (rouquierBraid k (m + 1) u))
    a j b
  obtain ⟨e₅⟩ := HHH.nonempty_linearEquiv_tensor_comm hvE
    (exists_rightFree_htpyEquiv_rouquierBraid u) (a + p) (j + q) (b + t)
  obtain ⟨e₆⟩ := h3.homotopyEquivalent.nonempty_linearEquiv_HHH (a + p) (j + q) (b + t)
  exact ⟨e₁.trans (e₂.trans (e₃.trans (e₄.trans (e₅.trans e₆))))⟩

/-- The second Markov move for a positive crossing of the last two strands, for the Rouquier
complex of the generator. -/
theorem HHH.nonempty_linearEquiv_σ_tensor_extend (M : BimoduleComplex k (m + 1))
    {i : Fin (m + 2 - 1)} (hi : i.val = m) (a j b : ℤ) :
    Nonempty (HHH ((rouquierBraid k (m + 2) (σ i)).tensor M.extend) a j b ≃ₗ[k]
      HHH M (a + 1) (j + 0) (b + -1)) := by
  obtain rfl : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hi
  obtain ⟨e₁⟩ := (((htpyEquiv_rouquierBraid_σ k (m + 2) _).tensor (HtpyEquiv.refl M.extend)).trans
    (positiveEH_tensor k (m + 2) _ M.extend)).homotopyEquivalent.nonempty_linearEquiv_HHH a j b
  obtain ⟨e₂⟩ := HHH.nonempty_linearEquiv_Fp_extend M a j b
  rw [add_zero, ← sub_eq_add_neg]
  exact ⟨e₁.trans e₂⟩

/-- The second Markov move for a negative crossing of the last two strands, for the Rouquier
complex of the inverse of the generator. -/
theorem HHH.nonempty_linearEquiv_σ_inv_tensor_extend (M : BimoduleComplex k (m + 1))
    {i : Fin (m + 2 - 1)} (hi : i.val = m) (a j b : ℤ) :
    Nonempty (HHH ((rouquierBraid k (m + 2) (σ i)⁻¹).tensor M.extend) a j b ≃ₗ[k]
      HHH M (a + 3) (j + -1) (b + 0)) := by
  obtain rfl : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hi
  obtain ⟨e₁⟩ := (((htpyEquiv_rouquierBraid_σ_inv k (m + 2) _).tensor
    (HtpyEquiv.refl M.extend)).trans
    (negativeEH_tensor k (m + 2) _ M.extend)).homotopyEquivalent.nonempty_linearEquiv_HHH a j b
  obtain ⟨e₂⟩ := HHH.nonempty_linearEquiv_Fm_extend M a j b
  rw [add_zero, ← sub_eq_add_neg]
  exact ⟨e₁.trans e₂⟩

/-- **A vertex of the Markov step.** Let `E` be a complex on `m + 1` strands with a model free
on the right, `c` a braid on `m + 2` strands that commutes with `E[y]`, and `X` a braid on
`m + 2` strands whose conjugate `c⁻¹ X c` is `(x e) s e⁻¹` for braids `x`, `e` on `m + 1` strands
and a braid `s` satisfying the second Markov move with the shift `(p, q, t)`. If `E` absorbs
`F(x)` with the shift `(r, r')`, then the triply graded homology of
`F(c w c⁻¹) ⊗ F(X) ⊗ E[y]` is that of `F(w) ⊗ E` with the degrees shifted. -/
theorem HHH.nonempty_linearEquiv_markov_vertex {E : BimoduleComplex k (m + 1)}
    (hE : E.RightFreeUpToHtpy) {c X s : Braid.BraidGroup (m + 2)}
    {x e : Braid.BraidGroup (m + 1)} (hc : c ∈ commutingBraids E.extend)
    (hX : c⁻¹ * X * c = inclSucc (m + 1) (x * e) * s * (inclSucc (m + 1) e)⁻¹) {p q t : ℤ}
    (hs : ∀ (M : BimoduleComplex k (m + 1)) (a j b : ℤ),
      Nonempty (HHH ((rouquierBraid k (m + 2) s).tensor M.extend) a j b ≃ₗ[k]
        HHH M (a + p) (j + q) (b + t)))
    {r r' : ℤ} (hx : HtpyEquiv ((rouquierBraid k (m + 1) x).tensor E) (E.shift r r'))
    (w : Braid.BraidGroup (m + 1)) (a j b : ℤ) :
    Nonempty (HHH ((rouquierBraid k (m + 2) (c * inclSucc (m + 1) w * c⁻¹)).tensor
        ((rouquierBraid k (m + 2) X).tensor E.extend)) a j b ≃ₗ[k]
      HHH ((rouquierBraid k (m + 1) w).tensor E) (a + p - r) (j + q) (b + t - r')) := by
  have hX' : X = c * (inclSucc (m + 1) (x * e) * s * (inclSucc (m + 1) e)⁻¹) * c⁻¹ := by
    rw [← hX]; simp [mul_assoc]
  have key : c * inclSucc (m + 1) w * c⁻¹ * X =
      c * (inclSucc (m + 1) (w * x * e) * s * inclSucc (m + 1) e⁻¹) * c⁻¹ := by
    rw [hX', map_mul, map_mul, map_mul, map_inv]; simp [mul_assoc]
  have h0 : HtpyEquiv ((rouquierBraid k (m + 2) (c * inclSucc (m + 1) w * c⁻¹)).tensor
        ((rouquierBraid k (m + 2) X).tensor E.extend))
      ((rouquierBraid k (m + 2)
        (c * (inclSucc (m + 1) (w * x * e) * s * inclSucc (m + 1) e⁻¹) * c⁻¹)).tensor
          E.extend) := by
    rw [← key]
    exact (HtpyEquiv.assoc _ _ _).symm.trans
      ((htpyEquiv_rouquierBraid_mul k (m + 2) _ X).symm.tensor (HtpyEquiv.refl E.extend))
  obtain ⟨e₀⟩ := h0.homotopyEquivalent.nonempty_linearEquiv_HHH a j b
  obtain ⟨e₁⟩ := HHH.nonempty_linearEquiv_conj_tensor hE.extend hc
    (inclSucc (m + 1) (w * x * e) * s * inclSucc (m + 1) e⁻¹) a j b
  have h2 := HHH.nonempty_linearEquiv_inclSucc_mul_mul hE hs (w * x * e) e⁻¹ a j b
  rw [mul_inv_cancel_right] at h2
  obtain ⟨e₂⟩ := h2
  obtain ⟨e₃⟩ := HHH.nonempty_linearEquiv_mul_of_htpyEquiv_shift hx w (a + p) (j + q) (b + t)
  exact ⟨e₀.trans (e₁.trans (e₂.trans e₃))⟩

/-- **The Markov step, for arbitrary complexes.** Let `E` be a complex on `m + 1` strands and
`E'` a complex on `m + 2` strands, both with models free on the right, such that `E'` is the
mapping cone of a chain map `q (F(Y) ⊗ E[y]) → F(X) ⊗ E[y]` for braids `X`, `Y` on `m + 2`
strands. Let `c` be a braid that commutes with `E[y]` and conjugates `X` to `(x e) σ e⁻¹` and `Y`
to `(y e) σ⁻¹ e⁻¹`, with `σ` the last generator and `x`, `y`, `e` braids on `m + 1` strands such
that `E` absorbs `F(x)` with the shift `(-r, r)` and `F(y)` with the shift `(r, -r)`. If the
triply graded homology of `F(w) ⊗ E` is free and concentrated in the homological degrees of one
parity, then so is that of `F(c w c⁻¹) ⊗ E'`, and its rank in tridegree `(a, j, b)` is the sum of
the ranks of the former in the tridegrees `(a + 1 + r, j, b - 1 - r)` and
`(a + 1 - r, j - 1, b + 1 + r)`. -/
theorem HHH.isFreeOfParity_markov_of_isCone [Nontrivial k] {E : BimoduleComplex k (m + 1)}
    {E' : BimoduleComplex k (m + 2)} (hE : E.RightFreeUpToHtpy) (hE' : E'.RightFreeUpToHtpy)
    {c X Y : Braid.BraidGroup (m + 2)} {x y e : Braid.BraidGroup (m + 1)}
    {i : Fin (m + 2 - 1)} (hi : i.val = m)
    (hcone : IsCone E' (((rouquierBraid k (m + 2) Y).tensor E.extend).shift 2 0)
      ((rouquierBraid k (m + 2) X).tensor E.extend))
    (hc : c ∈ commutingBraids E.extend)
    (hX : c⁻¹ * X * c = inclSucc (m + 1) (x * e) * σ i * (inclSucc (m + 1) e)⁻¹)
    (hY : c⁻¹ * Y * c = inclSucc (m + 1) (y * e) * (σ i)⁻¹ * (inclSucc (m + 1) e)⁻¹) {r : ℤ}
    (hx : HtpyEquiv ((rouquierBraid k (m + 1) x).tensor E) (E.shift (-r) r))
    (hy : HtpyEquiv ((rouquierBraid k (m + 1) y).tensor E) (E.shift r (-r)))
    (w : Braid.BraidGroup (m + 1)) (p : ℤ)
    (h : HHH.IsFreeOfParity ((rouquierBraid k (m + 1) w).tensor E) p) :
    HHH.IsFreeOfParity
        ((rouquierBraid k (m + 2) (c * inclSucc (m + 1) w * c⁻¹)).tensor E') (p + r + 1) ∧
      ∀ a j b : ℤ, Module.finrank k
          (HHH ((rouquierBraid k (m + 2) (c * inclSucc (m + 1) w * c⁻¹)).tensor E') a j b) =
        Module.finrank k (HHH ((rouquierBraid k (m + 1) w).tensor E) (a + 1 + r) j (b - 1 - r)) +
          Module.finrank k
            (HHH ((rouquierBraid k (m + 1) w).tensor E) (a + 1 - r) (j - 1) (b + 1 + r)) := by
  obtain ⟨G, hG⟩ : ∃ G : BimoduleComplex k (m + 2),
      G = rouquierBraid k (m + 2) (c * inclSucc (m + 1) w * c⁻¹) := ⟨_, rfl⟩
  have hGfree : G.RightFreeUpToHtpy := hG ▸ exists_rightFree_htpyEquiv_rouquierBraid _
  have hXfree : ((rouquierBraid k (m + 2) X).tensor E.extend).RightFreeUpToHtpy :=
    exists_rightFree_htpyEquiv_rouquierBraid_tensor X hE.extend
  have hYfree : ((rouquierBraid k (m + 2) Y).tensor E.extend).RightFreeUpToHtpy :=
    exists_rightFree_htpyEquiv_rouquierBraid_tensor Y hE.extend
  -- the two vertices
  have eB : ∀ a j b : ℤ, Nonempty (HHH (((rouquierBraid k (m + 2) X).tensor E.extend).tensor G)
      a j b ≃ₗ[k] HHH ((rouquierBraid k (m + 1) w).tensor E) (a + 1 + r) j (b - 1 - r)) := by
    intro a j b
    obtain ⟨e₁⟩ := HHH.nonempty_linearEquiv_tensor_comm hXfree hGfree a j b
    have h2 := HHH.nonempty_linearEquiv_markov_vertex hE hc hX
      (fun M a j b => HHH.nonempty_linearEquiv_σ_tensor_extend M hi a j b) hx w a j b
    rw [← hG, add_zero, sub_neg_eq_add, ← sub_eq_add_neg] at h2
    obtain ⟨e₂⟩ := h2
    exact ⟨e₁.trans e₂⟩
  have eA : ∀ a j b : ℤ, Nonempty
      (HHH (((((rouquierBraid k (m + 2) Y).tensor E.extend).shift 2 0).shift 0 (-1)).tensor G)
        a j b ≃ₗ[k]
      HHH ((rouquierBraid k (m + 1) w).tensor E) (a + 1 - r) (j - 1) (b + 1 + r)) := by
    intro a j b
    have h1 : HtpyEquiv
        (((((rouquierBraid k (m + 2) Y).tensor E.extend).shift 2 0).shift 0 (-1)).tensor G)
        (((((rouquierBraid k (m + 2) Y).tensor E.extend).tensor G).shift 2 0).shift 0 (-1)) :=
      HtpyEquiv.trans ⟨HtpyData.shiftTensor _ G 0 (-1)⟩
        (HtpyEquiv.shift ⟨HtpyData.shiftTensor _ G 2 0⟩ 0 (-1))
    obtain ⟨e₁⟩ := h1.homotopyEquivalent.nonempty_linearEquiv_HHH a j b
    obtain ⟨e₂⟩ := HHH.nonempty_linearEquiv_shift
      ((((rouquierBraid k (m + 2) Y).tensor E.extend).tensor G).shift 2 0)
      0 (-1) a j b a (b + 1) (by ring) (by ring)
    obtain ⟨e₃⟩ := HHH.nonempty_linearEquiv_shift
      (((rouquierBraid k (m + 2) Y).tensor E.extend).tensor G)
      2 0 a j (b + 1) (a - 2) (b + 1) (by ring) (by ring)
    obtain ⟨e₄⟩ := HHH.nonempty_linearEquiv_tensor_comm hYfree hGfree (a - 2) j (b + 1)
    have h5 := HHH.nonempty_linearEquiv_markov_vertex hE hc hY
      (fun M a j b => HHH.nonempty_linearEquiv_σ_inv_tensor_extend M hi a j b) hy w
      (a - 2) j (b + 1)
    rw [← hG, show a - 2 + 3 - r = a + 1 - r by ring, ← sub_eq_add_neg,
      show b + 1 + 0 - -r = b + 1 + r by ring] at h5
    obtain ⟨e₅⟩ := h5
    exact ⟨e₁.trans (e₂.trans (e₃.trans (e₄.trans e₅)))⟩
  -- the cone
  have eC : ∀ a j b : ℤ, Nonempty (HHH (G.tensor E') a j b ≃ₗ[k] HHH (E'.tensor G) a j b) :=
    fun a j b => HHH.nonempty_linearEquiv_tensor_comm hGfree hE' a j b
  have hpA : HHH.IsFreeOfParity
      (((((rouquierBraid k (m + 2) Y).tensor E.extend).shift 2 0).shift 0 (-1)).tensor G)
      (p + r + 1) :=
    (h.of_nonempty_linearEquiv (1 + r) fun a j b => ⟨a + 1 - r, j - 1, by
      have h := eA a j b
      rwa [show b + 1 + r = b + (1 + r) by ring] at h⟩).congr_parity ⟨0, by ring⟩
  have hpB : HHH.IsFreeOfParity (((rouquierBraid k (m + 2) X).tensor E.extend).tensor G)
      (p + r + 1) :=
    (h.of_nonempty_linearEquiv (-1 - r) fun a j b => ⟨a + 1 + r, j, by
      have h := eB a j b
      rwa [show b - 1 - r = b + (-1 - r) by ring] at h⟩).congr_parity ⟨r + 1, by ring⟩
  obtain ⟨hC, hrank⟩ := hcone.isFreeOfParity_tensor G (p + r + 1) hpA hpB
  rw [← hG]
  refine ⟨?_, fun a j b => ?_⟩
  · have := hC.of_nonempty_linearEquiv 0 fun a j b => ⟨a, j, by
      rw [add_zero]; exact eC a j b⟩
    rwa [add_zero] at this
  · obtain ⟨e₁⟩ := eC a j b
    obtain ⟨e₂⟩ := eB a j b
    obtain ⟨e₃⟩ := eA a j b
    rw [e₁.finrank_eq, hrank a j b, e₂.finrank_eq, e₃.finrank_eq]

end Stabilisation

section Block

open Symmetrizer Garside

namespace KFamily

variable (fam : KFamily k)

/-- A run of generators of the added strands commutes with a block. -/
theorem ascRun_σNat_mem_commutingBraids_block {l N : ℕ} (h : l ≤ N) (a j : ℕ) (ha : l ≤ a) :
    ascRun (σNat N) a j ∈ commutingBraids (fam.block l N) := by
  induction j with
  | zero => exact one_mem _
  | succ j ih =>
    rw [ascRun_succ]
    exact mul_mem ih (fam.σNat_mem_commutingBraids_block h _ (by omega))

/-- A block on `l + 1` strands absorbs the Rouquier complex of the braid `σ_0 ⋯ σ_{l-1}` of its
first `l` crossings, with a shift by `l` steps. -/
theorem htpyEquiv_rouquierBraid_ascRun_tensor_block {l N : ℕ} (h : l + 1 ≤ N) :
    HtpyEquiv ((rouquierBraid k N (ascRun (σNat N) 0 l)).tensor (fam.block (l + 1) N))
      ((fam.block (l + 1) N).shift (-(l : ℤ)) l) := by
  have h1 := fam.htpyEquiv_rouquierEH_word_tensor_block h (risingNat 0 l true) fun x hx => by
    have := fst_lt_of_mem_risingNat hx
    omega
  rw [word_risingNat (l + 1) 0 l true, wordExp_rising (l + 1) 0 l true (by omega), if_pos rfl]
    at h1
  exact ((htpyEquiv_rouquierBraid_of_mk_eq
    (by rw [mk_word, evalWord_risingNat_true])).tensor (HtpyEquiv.refl _)).trans h1

/-- A block on `l + 1` strands absorbs the Rouquier complex of the braid `σ_0⁻¹ ⋯ σ_{l-1}⁻¹` of
the inverses of its first `l` crossings, with a shift by `l` steps. -/
theorem htpyEquiv_rouquierBraid_inv_descRun_tensor_block {l N : ℕ} (h : l + 1 ≤ N) :
    HtpyEquiv ((rouquierBraid k N (descRun (σNat N) 0 l)⁻¹).tensor (fam.block (l + 1) N))
      ((fam.block (l + 1) N).shift (l : ℤ) (-(l : ℤ))) := by
  have h1 := fam.htpyEquiv_rouquierEH_word_tensor_block h (risingNat 0 l false) fun x hx => by
    have := fst_lt_of_mem_risingNat hx
    omega
  rw [word_risingNat (l + 1) 0 l false, wordExp_rising (l + 1) 0 l false (by omega),
    if_neg Bool.false_ne_true, neg_neg] at h1
  exact ((htpyEquiv_rouquierBraid_of_mk_eq
    (by rw [mk_word, evalWord_risingNat_false])).tensor (HtpyEquiv.refl _)).trans h1

/-- The Markov step for a block on `l + 1` of `m + 1` strands. -/
theorem isFreeOfParity_markov_succ [Nontrivial k] {m l : ℕ} (hl : l ≤ m) (u : List (ℕ × Bool))
    (hu : ∀ x ∈ u, x.1 + 1 < m + 1) (p : ℤ)
    (h : HHH.IsFreeOfParity
      ((rouquierEH k (m + 1) (word (m + 1) u)).tensor (fam.block (l + 1) (m + 1))) p) :
    HHH.IsFreeOfParity ((rouquierEH k (m + 2) (word (m + 2)
        (risingNat (l + 1) (m - l) true ++ u ++ fallingNat (l + 1) (m - l) false))).tensor
          (fam.block (l + 2) (m + 2))) p ∧
      ∀ a j b : ℤ,
        Module.finrank k (HHH ((rouquierEH k (m + 2) (word (m + 2)
          (risingNat (l + 1) (m - l) true ++ u ++ fallingNat (l + 1) (m - l) false))).tensor
            (fam.block (l + 2) (m + 2))) a j b) =
          Module.finrank k (HHH ((rouquierEH k (m + 1) (word (m + 1) u)).tensor
              (fam.block (l + 1) (m + 1))) (a + 2 * ((l : ℤ) + 1)) j (b - 2 * ((l : ℤ) + 1))) +
            Module.finrank k (HHH ((rouquierEH k (m + 1) (word (m + 1) u)).tensor
              (fam.block (l + 1) (m + 1))) (a + 2) (j - 1) b) := by
  have hE : (fam.block (l + 1) (m + 1)).RightFreeUpToHtpy :=
    fam.rightFreeUpToHtpy_block (by omega)
  have hE' : ((fam.block (l + 2) (m + 2)).shift ((l : ℤ) + 1)
      (-((l : ℤ) + 1))).RightFreeUpToHtpy :=
    (fam.rightFreeUpToHtpy_block (by omega)).shift _ _
  have hext : fam.block (l + 1) (m + 2) = (fam.block (l + 1) (m + 1)).extend :=
    fam.block_succ (by omega)
  have hc : ascRun (σNat (m + 2)) (l + 1) (m - l) ∈
      commutingBraids (fam.block (l + 1) (m + 1)).extend := by
    rw [← hext]
    exact fam.ascRun_σNat_mem_commutingBraids_block (by omega) _ _ le_rfl
  have hcone : IsCone ((fam.block (l + 2) (m + 2)).shift ((l : ℤ) + 1) (-((l : ℤ) + 1)))
      (((rouquierBraid k (m + 2) (descRun (σNat (m + 2)) 0 (l + 1))⁻¹).tensor
        (fam.block (l + 1) (m + 1)).extend).shift 2 0)
      ((rouquierBraid k (m + 2) (ascRun (σNat (m + 2)) 0 (l + 1))).tensor
        (fam.block (l + 1) (m + 1)).extend) := by
    rw [← hext]
    have h0 := (fam.isCone_block_succ (l := l + 1) (N := m + 2) (by omega) (by omega)).shift
      ((l : ℤ) + 1) (-((l : ℤ) + 1))
    refine h0.congr ?_ ?_
    · exact (HtpyEquiv.shift_shift _ _ _ _ _ (by push_cast; ring) (by push_cast; ring)).trans
        (((htpyEquiv_rouquierBraid_of_mk_eq
          (by rw [mk_word, evalWord_risingNat_false])).symm.tensor (HtpyEquiv.refl _)).shift 2 0)
    · exact ((HtpyEquiv.shift_shift _ _ _ _ _ (by push_cast; ring)
        (by push_cast; ring)).trans (HtpyEquiv.shift_zero _)).trans
        ((htpyEquiv_rouquierBraid_of_mk_eq
          (by rw [mk_word, evalWord_risingNat_true])).symm.tensor (HtpyEquiv.refl _))
  obtain ⟨hpar, hrank⟩ := HHH.isFreeOfParity_markov_of_isCone hE hE'
    (i := (⟨m, by omega⟩ : Fin (m + 2 - 1))) rfl hcone hc
    (inv_ascRun_mul_ascRun_mul_ascRun_σNat hl rfl)
    (inv_ascRun_mul_inv_descRun_mul_ascRun_σNat hl rfl)
    (fam.htpyEquiv_rouquierBraid_ascRun_tensor_block (by omega))
    (fam.htpyEquiv_rouquierBraid_inv_descRun_tensor_block (by omega))
    (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk (word (m + 1) u))) p
    (h.of_linearEquiv' fun a j b => ((htpyEquiv_rouquierBraid_mk k (m + 1) _).tensor
      (HtpyEquiv.refl _)).homotopyEquivalent.nonempty_linearEquiv_HHH a j b)
  have hmk : Braid.BraidGroup.mk (m + 2) (FreeGroup.mk (word (m + 2)
      (risingNat (l + 1) (m - l) true ++ u ++ fallingNat (l + 1) (m - l) false))) =
      ascRun (σNat (m + 2)) (l + 1) (m - l) *
        inclSucc (m + 1) (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk (word (m + 1) u))) *
          (ascRun (σNat (m + 2)) (l + 1) (m - l))⁻¹ := by
    rw [mk_word, mk_word, inclSucc_evalWord hu, evalWord_append, evalWord_append,
      evalWord_risingNat_true, evalWord_fallingNat_false]
  have eG : ∀ a j b : ℤ, Nonempty (HHH ((rouquierEH k (m + 2) (word (m + 2)
        (risingNat (l + 1) (m - l) true ++ u ++ fallingNat (l + 1) (m - l) false))).tensor
          (fam.block (l + 2) (m + 2))) a j b ≃ₗ[k]
      HHH ((rouquierBraid k (m + 2) (ascRun (σNat (m + 2)) (l + 1) (m - l) *
        inclSucc (m + 1) (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk (word (m + 1) u))) *
          (ascRun (σNat (m + 2)) (l + 1) (m - l))⁻¹)).tensor
        ((fam.block (l + 2) (m + 2)).shift ((l : ℤ) + 1) (-((l : ℤ) + 1))))
        (a + ((l : ℤ) + 1)) j (b + -((l : ℤ) + 1))) := by
    intro a j b
    have h1 : HtpyEquiv ((rouquierBraid k (m + 2) (ascRun (σNat (m + 2)) (l + 1) (m - l) *
        inclSucc (m + 1) (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk (word (m + 1) u))) *
          (ascRun (σNat (m + 2)) (l + 1) (m - l))⁻¹)).tensor
        ((fam.block (l + 2) (m + 2)).shift ((l : ℤ) + 1) (-((l : ℤ) + 1))))
        (((rouquierEH k (m + 2) (word (m + 2)
          (risingNat (l + 1) (m - l) true ++ u ++ fallingNat (l + 1) (m - l) false))).tensor
            (fam.block (l + 2) (m + 2))).shift ((l : ℤ) + 1) (-((l : ℤ) + 1))) :=
      (HtpyEquiv.tensorShift _ _ _ _).trans
        (((htpyEquiv_rouquierBraid_of_mk_eq hmk).tensor (HtpyEquiv.refl _)).shift _ _)
    obtain ⟨e₁⟩ := h1.homotopyEquivalent.nonempty_linearEquiv_HHH
      (a + ((l : ℤ) + 1)) j (b + -((l : ℤ) + 1))
    obtain ⟨e₂⟩ := HHH.nonempty_linearEquiv_shift ((rouquierEH k (m + 2) (word (m + 2)
          (risingNat (l + 1) (m - l) true ++ u ++ fallingNat (l + 1) (m - l) false))).tensor
            (fam.block (l + 2) (m + 2))) ((l : ℤ) + 1) (-((l : ℤ) + 1))
      (a + ((l : ℤ) + 1)) j (b + -((l : ℤ) + 1)) a b (by ring) (by ring)
    exact ⟨(e₁.trans e₂).symm⟩
  have eD : ∀ a j b : ℤ, Module.finrank k (HHH ((rouquierBraid k (m + 1)
        (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk (word (m + 1) u)))).tensor
          (fam.block (l + 1) (m + 1))) a j b) =
      Module.finrank k (HHH ((rouquierEH k (m + 1) (word (m + 1) u)).tensor
        (fam.block (l + 1) (m + 1))) a j b) := by
    intro a j b
    obtain ⟨e⟩ := ((htpyEquiv_rouquierBraid_mk k (m + 1) (word (m + 1) u)).tensor
      (HtpyEquiv.refl (fam.block (l + 1) (m + 1)))).homotopyEquivalent.nonempty_linearEquiv_HHH
        a j b
    exact e.finrank_eq
  refine ⟨?_, fun a j b => ?_⟩
  · exact (hpar.of_nonempty_linearEquiv (-((l : ℤ) + 1)) fun a j b =>
      ⟨_, _, eG a j b⟩).congr_parity ⟨0, by ring⟩
  · obtain ⟨e₁⟩ := eG a j b
    rw [e₁.finrank_eq, hrank, eD, eD,
      show a + ((l : ℤ) + 1) + 1 + l = a + 2 * ((l : ℤ) + 1) by ring,
      show b + -((l : ℤ) + 1) - 1 - l = b - 2 * ((l : ℤ) + 1) by ring,
      show a + ((l : ℤ) + 1) + 1 - l = a + 2 by ring,
      show b + -((l : ℤ) + 1) + 1 + l = b by ring]


/-- **The Markov step**, with a parity. For `1 ≤ l ≤ n` and a braid word `u` on `n` strands, let
the new strand `n`, moved next to the block by `c = σ_l ⋯ σ_{n-1}`, join the block of the
first `l` strands. If the triply graded homology of `F(u) ⊗ E`, with `E` the normalised
symmetrizer on the first `l` of `n` strands, is free and concentrated in the homological degrees
of one parity, then so is that of `F(c u c⁻¹) ⊗ E'`, with `E'` the normalised symmetrizer on the
first `l + 1` of `n + 1` strands, and its rank in tridegree `(a, j, b)` is the sum of the ranks
of the former in the tridegrees `(a + 2 l, j, b - 2 l)` and `(a + 2, j - 1, b)`. -/
theorem isFreeOfParity_markov [Nontrivial k] {l n : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (u : List (ℕ × Bool)) (hu : ∀ x ∈ u, x.1 + 1 < n) (p : ℤ)
    (h : HHH.IsFreeOfParity ((rouquierEH k n (word n u)).tensor (fam.block l n)) p) :
    HHH.IsFreeOfParity ((rouquierEH k (n + 1) (word (n + 1)
        (risingNat l (n - l) true ++ u ++ fallingNat l (n - l) false))).tensor
          (fam.block (l + 1) (n + 1))) p ∧
      ∀ a j b : ℤ,
        Module.finrank k (HHH ((rouquierEH k (n + 1) (word (n + 1)
          (risingNat l (n - l) true ++ u ++ fallingNat l (n - l) false))).tensor
            (fam.block (l + 1) (n + 1))) a j b) =
          Module.finrank k
              (HHH ((rouquierEH k n (word n u)).tensor (fam.block l n)) (a + 2 * l) j (b - 2 * l)) +
            Module.finrank k
              (HHH ((rouquierEH k n (word n u)).tensor (fam.block l n)) (a + 2) (j - 1) b) := by
  obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_add_right]
  push_cast
  rw [show m + 1 + 1 = m + 2 from rfl, show l + 1 + 1 = l + 2 from rfl]
  exact fam.isFreeOfParity_markov_succ (by omega) u hu p h

/-- **The Markov step.** For `1 ≤ l ≤ n` and a braid word `u` on `n` strands, let the new strand
`n`, moved next to the block by `c = σ_l ⋯ σ_{n-1}`, join the block of the first `l` strands. If
the triply graded homology of `F(u) ⊗ E`, with `E` the normalised symmetrizer on the first `l` of
`n` strands, is free and concentrated in even homological degrees, then so is that of
`F(c u c⁻¹) ⊗ E'`, with `E'` the normalised symmetrizer on the first `l + 1` of `n + 1` strands,
and its rank in tridegree `(a, j, b)` is the sum of the ranks of the former in the tridegrees
`(a + 2 l, j, b - 2 l)` and `(a + 2, j - 1, b)`: the Poincaré series is multiplied by
`t ^ l + a`. -/
theorem isEvenFree_markov [Nontrivial k] {l n : ℕ} (hl : 1 ≤ l) (hln : l ≤ n)
    (u : List (ℕ × Bool)) (hu : ∀ x ∈ u, x.1 + 1 < n)
    (h : HHH.IsEvenFree ((rouquierEH k n (word n u)).tensor (fam.block l n))) :
    HHH.IsEvenFree ((rouquierEH k (n + 1) (word (n + 1)
        (risingNat l (n - l) true ++ u ++ fallingNat l (n - l) false))).tensor
          (fam.block (l + 1) (n + 1))) ∧
      ∀ a j b : ℤ,
        Module.finrank k (HHH ((rouquierEH k (n + 1) (word (n + 1)
          (risingNat l (n - l) true ++ u ++ fallingNat l (n - l) false))).tensor
            (fam.block (l + 1) (n + 1))) a j b) =
          Module.finrank k
              (HHH ((rouquierEH k n (word n u)).tensor (fam.block l n)) (a + 2 * l) j (b - 2 * l)) +
            Module.finrank k
              (HHH ((rouquierEH k n (word n u)).tensor (fam.block l n)) (a + 2) (j - 1) b) := by
  obtain ⟨h1, h2⟩ := fam.isFreeOfParity_markov hl hln u hu 0
    ((HHH.isEvenFree_iff_isFreeOfParity_zero _).1 h)
  exact ⟨(HHH.isEvenFree_iff_isFreeOfParity_zero _).2 h1, h2⟩

end KFamily

end Block

end Soergel
