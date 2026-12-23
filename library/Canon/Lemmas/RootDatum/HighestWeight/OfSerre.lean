import Canon.Lemmas.RootDatum.HighestWeight.SerreRelation
import Canon.Lemmas.RootDatum.HighestWeight.Singular
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Representations from copies of `sl₂` and the Serre relations

A finite-dimensional graded space with a copy of `sl₂` for each simple root, whose raising
operators satisfy the Serre relations, is a weighted representation: the Serre relation says that
in the adjoint `sl₂`-module of a simple root `i` the operator `e j` has height at most
`-⟨αⱼ, αᵢ^∨⟩`, so it is a lowest vector and commutes with `f i`. If a single weight vector killed
by the raising operators generates the space under the lowering operators, the representation is
irreducible; so it is when all the vectors killed by the raising operators lie on one line.

## Main definitions and results

* `LinearMap.apply_eq_zero_of_sl₂_pow_succ`: a vector of weight `-n` killed by `E ^ (n + 1)` is
  killed by `F` in a finite-dimensional module over the operators of `sl₂`.
* `RootPairing.Base.WeightRep.ofSerre`, `RootPairing.Base.WeightRep.ofSerreLowering`: the
  representation, from the relations of the raising, or of the lowering operators.
* `RootPairing.Base.WeightRep.IsSingular.isSimple_of_lowerSpan_eq_top`: cyclic representations
  are irreducible.
* `RootPairing.Base.WeightRep.IsSingular.isSimple_of_forall_mem`: so are those with one singular
  line.
-/

noncomputable section

open Function

namespace LinearMap

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M] {H E F : Module.End k M}

/-- The weight of the images under the powers of the lowering operator. -/
theorem apply_pow_sl₂_lower (hHF : H * F - F * H = -2 • F) {c : k} {x : M}
    (hx : H x = c • x) : ∀ p : ℕ, H ((F ^ p) x) = (c - 2 * p) • (F ^ p) x
  | 0 => by simpa using hx
  | p + 1 => by
    have h := LinearMap.congr_fun hHF ((F ^ p) x)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, apply_pow_sl₂_lower hHF hx p,
      map_smul, LinearMap.smul_apply] at h
    rw [pow_succ', Module.End.mul_apply, sub_eq_iff_eq_add.1 h]
    push_cast
    module

/-- The commutator of a power of the raising operator with the lowering operator. -/
theorem pow_sl₂_raise_apply (hHE : H * E - E * H = 2 • E) (hEF : E * F - F * E = H) {c : k}
    {x : M} (hx : H x = c • x) : ∀ p : ℕ,
      (E ^ (p + 1)) (F x) = F ((E ^ (p + 1)) x) + ((p + 1 : k) * (c + p)) • (E ^ p) x
  | 0 => by
    have h := LinearMap.congr_fun hEF x
    simp only [LinearMap.sub_apply, Module.End.mul_apply, hx] at h
    simp [sub_eq_iff_eq_add'.1 h]
  | p + 1 => by
    have hH : ∀ q : ℕ, H ((E ^ q) x) = (c + 2 * q) • (E ^ q) x := by
      intro q
      induction q with
      | zero => simpa using hx
      | succ q ih =>
        have h := LinearMap.congr_fun hHE ((E ^ q) x)
        simp only [LinearMap.sub_apply, Module.End.mul_apply, ih, map_smul,
          LinearMap.smul_apply] at h
        rw [pow_succ', Module.End.mul_apply, sub_eq_iff_eq_add.1 h]
        push_cast
        module
    have h := LinearMap.congr_fun hEF ((E ^ (p + 1)) x)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, hH] at h
    rw [pow_succ', Module.End.mul_apply, pow_sl₂_raise_apply hHE hEF hx p, map_add, map_smul,
      sub_eq_iff_eq_add.1 h, Module.End.mul_apply,
      show E ((E ^ p) x) = (E ^ (p + 1)) x by rw [pow_succ', Module.End.mul_apply]]
    push_cast
    module

variable [CharZero k] [FiniteDimensional k M]

/-- A power of the lowering operator kills each weight vector. -/
theorem exists_pow_sl₂_lower_eq_zero (hHF : H * F - F * H = -2 • F) {c : k} {x : M}
    (hx : H x = c • x) : ∃ p : ℕ, (F ^ p) x = 0 := by
  by_contra! h
  have hinj : Injective fun p : ℕ => c - 2 * p := fun p q hpq => by simpa using hpq
  refine (Set.infinite_range_of_injective hinj).mono ?_ (Module.End.finite_hasEigenvalue H)
  rintro _ ⟨p, rfl⟩
  exact Module.End.hasEigenvalue_of_hasEigenvector
    (Module.End.hasEigenvector_iff.2
      ⟨Module.End.mem_eigenspace_iff.2 (apply_pow_sl₂_lower hHF hx p), h p⟩)

/-- **A vector of weight `-n` killed by `E ^ (n + 1)` is killed by `F`.** -/
theorem apply_eq_zero_of_sl₂_pow_succ (hHE : H * E - E * H = 2 • E)
    (hHF : H * F - F * H = -2 • F) (hEF : E * F - F * E = H) {n : ℕ} {x : M}
    (hx : H x = -(n : k) • x) (he : (E ^ (n + 1)) x = 0) : F x = 0 := by
  obtain ⟨r, hr⟩ := exists_pow_sl₂_lower_eq_zero hHF hx
  induction r generalizing n x with
  | zero => rw [show x = 0 by simpa using hr, map_zero]
  | succ r ih =>
    have hw : H (F x) = -((n + 2 : ℕ) : k) • F x := by
      have h := apply_pow_sl₂_lower hHF hx 1
      rw [pow_one] at h
      rw [h]
      push_cast
      module
    have hE : (E ^ (n + 2)) (F x) = 0 := by
      rw [pow_sl₂_raise_apply hHE hEF hx (n + 1), he, smul_zero, add_zero, pow_succ',
        Module.End.mul_apply, he, map_zero, map_zero]
    have hF : F (F x) = 0 := ih hw (by rw [pow_succ', Module.End.mul_apply, hE, map_zero])
      (by rwa [← Module.End.mul_apply, ← pow_succ])
    suffices ∀ d p : ℕ, p + d = n + 2 → (E ^ p) (F x) = 0 by
      simpa using this (n + 2) 0 (zero_add _)
    intro d
    induction d with
    | zero => intro p hp; obtain rfl : p = n + 2 := hp; exact hE
    | succ d ihd =>
      intro p hp
      have h := pow_sl₂_raise_apply hHE hEF hw p
      rw [hF, map_zero, ihd (p + 1) (by omega), map_zero, zero_add, eq_comm, smul_eq_zero] at h
      refine h.resolve_left (mul_ne_zero (Nat.cast_add_one_ne_zero p) ?_)
      rw [neg_add_eq_sub, sub_ne_zero, Ne, Nat.cast_inj]
      omega

end LinearMap

namespace RootPairing.Base.WeightRep

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  {k : Type*} [Field k] [CharZero k] {b : P.Base} {V : Type*} [AddCommGroup V] [Module k V]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **The Serre relation makes the operators of different simple roots commute.** Here `e i`,
`f i` satisfy the relations of `sl₂` on the weights, `e j` moves the weights by `αⱼ`, and
`(ad (e i)) ^ (1 - ⟨αⱼ, αᵢ^∨⟩) (e j) = 0`. -/
theorem f_mul_e_comm_of_serre [Finite ι] [FiniteDimensional k V] {wt : X → Submodule k V}
    (hsup : ⨆ μ, wt μ = ⊤) {e f : b.support → Module.End k V}
    (he : ∀ (i : b.support) μ, ∀ x ∈ wt μ, e i x ∈ wt (μ + P.root i))
    (hf : ∀ (i : b.support) μ, ∀ x ∈ wt μ, f i x ∈ wt (μ - P.root i))
    (hcomm : ∀ i μ, ∀ x ∈ wt μ, e i (f i x) - f i (e i x) = ((P.coroot' i μ : ℤ) : k) • x)
    {i j : b.support} (hij : i ≠ j)
    (hserre : (LieAlgebra.ad k (Module.End k V) (e i) ^ serreExponent i j) (e j) = 0) :
    f i * e j = e j * f i := by
  have hext : ∀ {g g' : Module.End k V}, (∀ μ, ∀ x ∈ wt μ, g x = g' x) → g = g' :=
    fun {g g'} h => LinearMap.ext fun x =>
      (iSup_le fun μ y hy => h μ y hy : ⨆ μ, wt μ ≤ LinearMap.eqLocus g g')
        (hsup ▸ Submodule.mem_top)
  set h : Module.End k V := ⁅e i, f i⁆ with hh
  have hval : ∀ μ, ∀ x ∈ wt μ, h x = ((P.coroot' i μ : ℤ) : k) • x := fun μ x hx => by
    rw [hh, Ring.lie_def]; exact hcomm i μ x hx
  have hshift : ∀ (g : Module.End k V) (d : X) (c : ℤ), (∀ μ, ∀ x ∈ wt μ, g x ∈ wt (μ + d)) →
      P.coroot' i d = c → ⁅h, g⁆ = (c : k) • g := fun g d c hg hc => hext fun μ x hx => by
    rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      LinearMap.smul_apply, hval _ _ (hg μ x hx), hval μ x hx, map_smul, map_add, hc]
    push_cast
    module
  have hii : P.coroot' i (P.root i) = 2 := by rw [P.root_coroot'_eq_pairing, P.pairing_same]
  have hE := hshift _ _ 2 (he i) hii
  have hF := hshift (f i) (-P.root i) (-2)
    (fun μ x hx => by rw [← sub_eq_add_neg]; exact hf i μ x hx) (by rw [map_neg, hii])
  have hn := serreExponent_eq i j hij
  obtain ⟨n, hn'⟩ : ∃ n, serreExponent i j = n + 1 := by
    have := b.pairingIn_le_zero_of_ne (Subtype.coe_ne_coe.2 hij.symm) j.2 i.2
    rw [show P.pairingIn ℤ j i = P.pairing j i from P.algebraMap_pairingIn ℤ (j : ι) i] at this
    exact ⟨serreExponent i j - 1, by omega⟩
  rw [hn'] at hserre hn
  have hJ := hshift (e j) (P.root j) (-n) (he j) (by rw [P.root_coroot'_eq_pairing]; omega)
  set A := LieAlgebra.ad k (Module.End k V) with hA
  have hlie : ∀ a c : Module.End k V, A a * A c - A c * A a = A ⁅a, c⁆ := fun a c => by
    rw [LieHom.map_lie, Ring.lie_def]
  have key : A (f i) (e j) = 0 := by
    refine LinearMap.apply_eq_zero_of_sl₂_pow_succ (H := A h) (E := A (e i)) ?_ ?_ ?_ ?_ hserre
    · rw [hlie, hE, map_smul]; norm_num [two_smul]
    · rw [hlie, hF, map_smul]; norm_num [two_smul]
    · rw [hlie]
    · rw [hA, LieAlgebra.ad_apply, hJ]; push_cast; rfl
  rwa [hA, LieAlgebra.ad_apply, Ring.lie_def, sub_eq_zero] at key

open Classical in
/-- **The representation given by copies of `sl₂` whose raising operators satisfy the Serre
relations.** -/
def ofSerre [Finite ι] [FiniteDimensional k V] (wt : X → Submodule k V)
    (e f : b.support → Module.End k V) (hind : iSupIndep wt) (hsup : ⨆ μ, wt μ = ⊤)
    (he : ∀ (i : b.support) μ, ∀ x ∈ wt μ, e i x ∈ wt (μ + P.root i))
    (hf : ∀ (i : b.support) μ, ∀ x ∈ wt μ, f i x ∈ wt (μ - P.root i))
    (hcomm : ∀ i μ, ∀ x ∈ wt μ, e i (f i x) - f i (e i x) = ((P.coroot' i μ : ℤ) : k) • x)
    (hserre : ∀ i j, i ≠ j →
      (LieAlgebra.ad k (Module.End k V) (e i) ^ serreExponent i j) (e j) = 0) :
    WeightRep k b V where
  wt := wt
  e := e
  f := f
  iSupIndep_wt := hind
  iSup_wt := hsup
  e_mem := he
  f_mem := hf
  comm i j μ x hx := by
    split_ifs with h
    · subst h; exact hcomm i μ x hx
    · rw [← Module.End.mul_apply, ← Module.End.mul_apply,
        f_mul_e_comm_of_serre hsup he hf hcomm (Ne.symm h) (hserre j i (Ne.symm h)), sub_self]

/-- **The representation given by copies of `sl₂` whose lowering operators satisfy the Serre
relations.** -/
def ofSerreLowering [Finite ι] [FiniteDimensional k V] (wt : X → Submodule k V)
    (e f : b.support → Module.End k V) (hind : iSupIndep wt) (hsup : ⨆ μ, wt μ = ⊤)
    (he : ∀ (i : b.support) μ, ∀ x ∈ wt μ, e i x ∈ wt (μ + P.root i))
    (hf : ∀ (i : b.support) μ, ∀ x ∈ wt μ, f i x ∈ wt (μ - P.root i))
    (hcomm : ∀ i μ, ∀ x ∈ wt μ, e i (f i x) - f i (e i x) = ((P.coroot' i μ : ℤ) : k) • x)
    (hserre : ∀ i j, i ≠ j →
      (LieAlgebra.ad k (Module.End k V) (f i) ^ serreExponent i j) (f j) = 0) :
    WeightRep k b V where
  wt := wt
  e := e
  f := f
  iSupIndep_wt := hind
  iSup_wt := hsup
  e_mem := he
  f_mem := hf
  comm i j μ x hx := by
    split_ifs with h
    · subst h; exact hcomm i μ x hx
    · have hneg : ⨆ ν, wt (-ν) = ⊤ := (neg_surjective.iSup_comp wt).trans hsup
      exact sub_eq_zero.2 <| (ofSerre (fun ν => wt (-ν)) f e (hind.comp neg_injective) hneg
        (fun i ν y hy => by rw [neg_add, ← sub_eq_add_neg]; exact hf i _ y hy)
        (fun i ν y hy => by rw [neg_sub, sub_eq_neg_add]; exact he i _ y hy)
        (fun i ν y hy => by
          rw [← neg_sub (e i (f i y)), hcomm i _ y hy, map_neg, Int.cast_neg, neg_smul, neg_neg])
        hserre).opposite.e_f_apply_of_ne h x

/-- A representation generated by a singular vector is irreducible. -/
theorem IsSingular.isSimple_of_lowerSpan_eq_top [Fintype ι] [P.IsReduced]
    [FiniteDimensional k V] {ρ : WeightRep k b V} {μ : X} {v : V} (hv : ρ.IsSingular μ v)
    (h0 : v ≠ 0) (htop : ρ.lowerSpan v = ⊤) : ρ.IsSimple := by
  refine ⟨⟨⟨v, 0, h0⟩⟩, fun S hS => ?_⟩
  have hS' : (restrict hv.isStable_lowerSpan).IsStable (S.comap (ρ.lowerSpan v).subtype) :=
    { le_iSup := by
        intro x hx
        have hle : S ≤ (⨆ ν, S.comap (ρ.lowerSpan v).subtype ⊓
            (restrict hv.isStable_lowerSpan).wt ν).map (ρ.lowerSpan v).subtype := by
          refine hS.le_iSup.trans (iSup_le fun ν y hy => ?_)
          exact ⟨⟨y, htop ▸ Submodule.mem_top⟩, Submodule.mem_iSup_of_mem ν hy, rfl⟩
        obtain ⟨y, hy, hyx⟩ := hle hx
        rwa [← show y = x from Subtype.ext hyx]
      e_mem := fun i x hx => hS.e_mem i x hx
      f_mem := fun i x hx => hS.f_mem i x hx }
  refine ((hv.isSimple_lowerSpan h0).eq_bot_or_eq_top _ hS').imp (fun h => ?_) fun h => ?_
  · refine eq_bot_iff.2 fun x hx => ?_
    have h' : (⟨x, htop ▸ Submodule.mem_top⟩ : ρ.lowerSpan v) ∈
        S.comap (ρ.lowerSpan v).subtype := hx
    rw [h, Submodule.mem_bot] at h'
    exact congrArg Subtype.val h'
  · refine eq_top_iff.2 fun x _ => ?_
    have h' : (⟨x, htop ▸ Submodule.mem_top⟩ : ρ.lowerSpan v) ∈
        S.comap (ρ.lowerSpan v).subtype := h ▸ Submodule.mem_top
    exact h'

/-- A representation whose singular vectors lie on one line is irreducible. -/
theorem IsSingular.isSimple_of_forall_mem [Fintype ι] [P.IsReduced] [FiniteDimensional k V]
    {ρ : WeightRep k b V} {μ : X} {v : V} (hv : ρ.IsSingular μ v) (h0 : v ≠ 0)
    (hline : ∀ ν x, ρ.IsSingular ν x → x ∈ Submodule.span k {v}) : ρ.IsSimple := by
  refine hv.isSimple_of_lowerSpan_eq_top h0
    (eq_top_of_forall_lowerVec_mem (ρ := ρ) (K := ρ.lowerSpan v) fun ν x hx w => ?_)
  induction w with
  | nil => exact Submodule.span_le.2 (by simpa using ρ.self_mem_lowerSpan v) (hline ν x hx)
  | cons i w ih => exact hv.isStable_lowerSpan.f_mem i _ ih

end RootPairing.Base.WeightRep
