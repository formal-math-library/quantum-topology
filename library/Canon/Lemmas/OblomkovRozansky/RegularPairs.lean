/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.EquationPresentations
import Canon.Lemmas.OblomkovRozansky.PathReversal
import Canon.Lemmas.OblomkovRozansky.RegularUpTo
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Nullstellensatz

/-!
# Regular pairs on the loci of crossings

Exchanging the copies moves the pair `d`, `e` of a crossing to entries of `X̃`. If polynomials in
the coordinates generate the functions vanishing on the exchanged subset and these two entries
are regular after them, the pair is regular. This is so on the locus of a crossing of other
strands, whose equation is linear in entries that the pair can avoid.

## Main results

* `OblomkovRozansky.IsRegularPair.of_polynomials`.
* `OblomkovRozansky.isRegularPair_crossingLocus`.
-/

noncomputable section

open Matrix MatrixFactorization MvPolynomial

namespace OblomkovRozansky

section Polynomials

variable {σ : Type*} {D c g : MvPolynomial σ ℂ} {s : Set (MvPolynomial σ ℂ)} {v : σ}

/-- What is generated off `E = 0` is generated off `D * E = 0`. -/
theorem CutsOutIdeal.mul_left {E : MvPolynomial σ ℂ} (h : CutsOutIdeal E s)
    (D : MvPolynomial σ ℂ) : CutsOutIdeal (D * E) s := fun p hp => by
  obtain ⟨m, hm⟩ := h (D * p) fun x hx hE => by
    rw [map_mul]
    by_cases hD : eval x D = 0
    · rw [hD, zero_mul]
    · rw [hp x hx (by rw [map_mul]; exact mul_ne_zero hD hE), mul_zero]
  refine ⟨m + 1, ?_⟩
  rw [show (D * E) ^ (m + 1) * p = D ^ m * E * (E ^ m * (D * p)) by ring]
  exact Ideal.mul_mem_left _ _ hm

/-- Appending a polynomial linear in a variable free of the others, with coefficient regular
after it, keeps generating. -/
theorem CutsOutIdeal.insert_linear_of_regular (hs : CutsOutIdeal D s)
    (hsv : s ⊆ (freeOf ℂ v : Set (MvPolynomial σ ℂ))) (hc : c ∈ freeOf ℂ v)
    (hr : g - c * X v ∈ freeOf ℂ v) (hDv : D ∈ freeOf ℂ v)
    (hreg : IsRegularUpTo D (insert g s) c) : CutsOutIdeal D (insert g s) := fun p hp => by
  have h' : CutsOutIdeal (c * D) (insert g s) :=
    (hs.mul_left c).insert_linear (κ := Unit) (fun _ => v) (fun _ => c) (fun _ => hsv)
      (fun _ => hc) (fun _ => hr) (fun _ => mul_mem hc hDv)
      (Ideal.le_radical (Ideal.mem_sup_right
        (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨(), rfl⟩))))
  obtain ⟨m, hm⟩ := h' p fun x hx hD => hp x hx fun h => hD (by rw [map_mul, h, mul_zero])
  rw [mul_pow, mul_assoc] at hm
  suffices ∀ (k : ℕ) f, c ^ k * f ∈ Ideal.span (insert g s) →
      ∃ n, D ^ n * f ∈ Ideal.span (insert g s) by
    obtain ⟨n, hn⟩ := this m _ hm
    exact ⟨n + m, by rwa [pow_add, mul_assoc]⟩
  intro k
  induction k with
  | zero => exact fun f hf => ⟨0, by simpa using hf⟩
  | succ k ih =>
    intro f hf
    obtain ⟨n, hn⟩ := hreg (c ^ k * f) (by rwa [← mul_assoc, ← pow_succ'])
    obtain ⟨n', hn'⟩ := ih (D ^ n * f) (by rwa [mul_left_comm])
    exact ⟨n' + n, by rwa [pow_add, mul_assoc]⟩

/-- The two polynomials after one linear in a variable free of the others whose coefficient is
regular: both stay regular, one after the other. -/
theorem isRegularUpTo_after_linear {F d : MvPolynomial σ ℂ} {w w' : σ} {cd : MvPolynomial σ ℂ}
    (hsv : s ⊆ (freeOf ℂ v : Set (MvPolynomial σ ℂ))) (hc : c ∈ freeOf ℂ v)
    (hr : F - c * X v ∈ freeOf ℂ v) (hdv : d ∈ freeOf ℂ v) (hwv : w' ≠ v)
    (hreg : IsRegularUpTo D s c) (hcd : IsUnit cd) (hcdw : cd ∈ freeOf ℂ w)
    (hd : d - cd * X w ∈ freeOf ℂ w) (hsw : s ⊆ (freeOf ℂ w : Set (MvPolynomial σ ℂ)))
    (hcw : c ∈ freeOf ℂ w) (hww : w' ≠ w) (hsw' : s ⊆ (freeOf ℂ w' : Set (MvPolynomial σ ℂ)))
    (hcw' : c ∈ freeOf ℂ w') :
    IsRegularUpTo D (insert F s) d ∧ IsRegularUpTo D (insert d (insert F s)) (X w') := by
  have he : (X w' : MvPolynomial σ ℂ) ∈ freeOf ℂ v := X_mem_freeOf hwv
  have he' : (X w' : MvPolynomial σ ℂ) ∈ freeOf ℂ w := X_mem_freeOf hww
  have hF : ∀ {T : Set (MvPolynomial σ ℂ)}, T ⊆ (freeOf ℂ v : Set (MvPolynomial σ ℂ)) →
      IsRegularUpTo D T c → IsRegularUpTo D T F := fun hT h =>
    IsRegularUpTo.of_linear hT hc hr h
  have hd' : ∀ {T : Set (MvPolynomial σ ℂ)}, T ⊆ (freeOf ℂ w : Set (MvPolynomial σ ℂ)) →
      IsRegularUpTo D T d := fun hT => isRegularUpTo_of_isUnit hT hcd hcdw hd
  have hce : IsRegularUpTo D (insert (X w') s) c :=
    hreg.swap (isRegularUpTo_X (Set.insert_subset hcw' hsw'))
  have hced : IsRegularUpTo D (insert d (insert (X w') s)) c :=
    hce.swap (hd' (Set.insert_subset hcw (Set.insert_subset he' hsw)))
  have hFd : IsRegularUpTo D (insert F s) d :=
    (hd' hsw).swap (hF (Set.insert_subset hdv hsv)
      (hreg.swap (hd' (Set.insert_subset hcw hsw))))
  have hFe : IsRegularUpTo D (insert F s) (X w') :=
    (isRegularUpTo_X hsw').swap (hF (Set.insert_subset he hsv) hce)
  have hFed : IsRegularUpTo D (insert F (insert (X w') s)) d :=
    (hd' (Set.insert_subset he' hsw)).swap
      (hF (Set.insert_subset hdv (Set.insert_subset he hsv)) hced)
  rw [Set.insert_comm] at hFed
  exact ⟨hFd, hFe.swap hFed⟩

end Polynomials

section Coordinates

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {σ : Type} {φ : MvPolynomial σ ℂ →ₐ[ℂ] S.leftInvariants} {D : MvPolynomial σ ℂ}
  (hφ : IsInvariantCoordinates φ D) {T : Set (MvPolynomial σ ℂ)}
include hφ

/-- The determinant is in the radical of polynomials without common zeros on the space. -/
theorem IsInvariantCoordinates.mem_radical [Finite σ]
    (h : ∀ z : S.Point, (∀ q ∈ T, (φ q : S.Point → ℂ) z = 0) → False) :
    D ∈ (Ideal.span T).radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff]
  intro x hx
  by_contra hD
  rw [aeval_eq_eval] at hD
  obtain ⟨z, hz⟩ := hφ.exists_point x hD
  refine h z fun q hq => (hz q).trans ?_
  have := (mem_zeroLocus_iff.1 hx) q (Ideal.subset_span hq)
  rwa [aeval_eq_eval] at this

/-- The invariant functions vanishing on the common zeros of polynomials generating their ideal
are in the ideal of their functions. -/
theorem IsInvariantCoordinates.mem_map_span (hT : CutsOutIdeal D T) {a : S.leftInvariants}
    (ha : ∀ z : S.Point, (∀ q ∈ T, (φ q : S.Point → ℂ) z = 0) → (a : S.Point → ℂ) z = 0) :
    a ∈ (Ideal.span T).map φ := by
  let := φ.toRingHom.toAlgebra
  have := hφ.localization
  obtain ⟨k, p, hp⟩ := IsLocalization.Away.surj D a
  change a * φ D ^ k = φ p at hp
  obtain ⟨m, hm⟩ := hT p fun x hx hD => by
    obtain ⟨z, hz⟩ := hφ.exists_point x hD
    have h := congrFun (congrArg Subtype.val hp) z
    rw [← hz p, ← h]
    show (a : S.Point → ℂ) z * _ = 0
    rw [ha z fun q hq => (hz q).trans (hx q hq), zero_mul]
  have hmap := Ideal.mem_map_of_mem φ hm
  rw [map_mul, map_pow, ← hp, mul_left_comm, ← pow_add] at hmap
  exact (Ideal.mul_unit_mem_iff_mem _ (hφ.isUnit_det.pow (m + k))).1 hmap

omit hφ in
/-- The functions of an ideal vanish at the common zeros of its generators. -/
theorem eq_zero_of_mem_map_span {a : S.leftInvariants} (ha : a ∈ (Ideal.span T).map φ)
    {z : S.Point} (hz : ∀ q ∈ T, (φ q : S.Point → ℂ) z = 0) : (a : S.Point → ℂ) z = 0 := by
  have hle : (Ideal.span T).map φ ≤
      RingHom.ker ((Pi.evalRingHom _ z).comp S.leftInvariants.val.toRingHom) := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨q, hq, rfl⟩
    exact hz q hq
  exact hle ha

end Coordinates

variable {n : ℕ}

/-- The variable of an entry of `X̃` in the frame of the first copy. -/
abbrev startX (k l : Fin n) : FrameVar n (0 : Fin 2) :=
  frameXVar 0 k l

/-- The variable of an entry of `u` in the frame of the first copy. -/
abbrev startU (k l : Fin n) : FrameVar n (0 : Fin 2) :=
  frameGVar (c := (0 : Fin 2)) (k := 1) Fin.zero_ne_one.symm k l

theorem frameHom_startX (k l : Fin n) (z : (configurationSpace n 2).Point) :
    (frameHom n (0 : Fin 2) (X (startX k l))).1 z = framedX z k l :=
  frameHom_frameXVar k l z

theorem frameHom_startU (k l : Fin n) (z : (configurationSpace n 2).Point) :
    (frameHom n (0 : Fin 2) (X (startU k l))).1 z = transition z k l := by
  rw [startU, ← frameG_apply_of_ne, frameHom_frameG]
  rfl

/-- The variables below the diagonal of `X̃`, and of `u` outside given places. -/
def lowerVars (P : Set (Fin n × Fin n)) : Set (FrameVar n (0 : Fin 2)) :=
  {v | (∃ k l, l < k ∧ v = startX k l) ∨ ∃ k l, l < k ∧ (k, l) ∉ P ∧ v = startU k l}

variable {P : Set (Fin n × Fin n)}

theorem forall_lowerVars_iff {z : (configurationSpace n 2).Point} :
    (∀ q ∈ X '' lowerVars P, (frameHom n (0 : Fin 2) q).1 z = 0) ↔
      (∀ k l : Fin n, l < k → framedX z k l = 0) ∧
        ∀ k l : Fin n, l < k → (k, l) ∉ P → transition z k l = 0 := by
  refine ⟨fun h => ⟨fun k l hlk => ?_, fun k l hlk hne => ?_⟩, fun h q hq => ?_⟩
  · rw [← frameHom_startX]
    exact h _ ⟨_, .inl ⟨k, l, hlk, rfl⟩, rfl⟩
  · rw [← frameHom_startU]
    exact h _ ⟨_, .inr ⟨k, l, hlk, hne, rfl⟩, rfl⟩
  · obtain ⟨v, ⟨k, l, hlk, rfl⟩ | ⟨k, l, hlk, hne, rfl⟩, rfl⟩ := hq
    · rw [frameHom_startX, h.1 k l hlk]
    · rw [frameHom_startU, h.2 k l hlk hne]

/-- The variables kept are free of an entry of `X̃` on or above the diagonal. -/
theorem lowerVars_free_startX {k l : Fin n} (h : k ≤ l) :
    X '' lowerVars P ⊆ (freeOf ℂ (startX k l) : Set (MvPolynomial (FrameVar n (0 : Fin 2)) ℂ)) := by
  rintro _ ⟨v, ⟨k', l', hlk, rfl⟩ | ⟨k', l', hlk, -, rfl⟩, rfl⟩
  · refine X_mem_freeOf fun e => ?_
    simp only [Sum.inl.injEq, Prod.mk.injEq] at e
    exact (h.trans_lt (e.2 ▸ hlk)).ne' e.1
  · exact X_mem_freeOf (by simp)

/-- The variables kept are free of an entry of `u` that is not among them. -/
theorem lowerVars_free_startU {k l : Fin n} (h : l < k → (k, l) ∈ P) :
    X '' lowerVars P ⊆ (freeOf ℂ (startU k l) : Set (MvPolynomial (FrameVar n (0 : Fin 2)) ℂ)) := by
  rintro _ ⟨v, ⟨k', l', hlk, rfl⟩ | ⟨k', l', hlk, hne, rfl⟩, rfl⟩
  · exact X_mem_freeOf (by simp)
  · refine X_mem_freeOf fun e => ?_
    simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e.2
    exact hne (h hlk)

theorem frameDet_free_startX (k l : Fin n) :
    frameDet n (0 : Fin 2) ∈ freeOf ℂ (startX k l) :=
  frameDet_mem_freeOf_frameXVar k l

/-- The variables below the diagonal generate. -/
theorem cutsOutIdeal_lowerVars :
    CutsOutIdeal (frameDet n (0 : Fin 2)) (X '' lowerVars P) := by
  simpa using (cutsOutIdeal_variables (K := lowerVars P) (D := 1) (by simp)).mul_left
    (frameDet n (0 : Fin 2))

/-- Polynomials in the frame of the first copy that generate the functions vanishing on the
subset with the copies exchanged, and after which the pair is regular, make it regular. -/
theorem IsRegularPair.of_polynomials {j : Fin (n - 1)}
    {Z Z' : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point}
    (hswap : ∀ w, swapPoint w ∈ Z' ↔ w ∈ Z) {T : Set (MvPolynomial (FrameVar n (0 : Fin 2)) ℂ)}
    (hT : CutsOutIdeal (frameDet n (0 : Fin 2)) T)
    (hZ' : ∀ z, z ∈ Z' ↔ ∀ q ∈ T, (frameHom n (0 : Fin 2) q).1 z = 0)
    (hd : IsRegularUpTo (frameDet n (0 : Fin 2)) T
      (X (startX (leftStrand j) (leftStrand j)) - X (startX (rightStrand j) (rightStrand j))))
    (he : IsRegularUpTo (frameDet n (0 : Fin 2))
      (insert (X (startX (leftStrand j) (leftStrand j)) -
        X (startX (rightStrand j) (rightStrand j))) T)
      (X (startX (leftStrand j) (rightStrand j)))) :
    IsRegularPair j Z := by
  have hφ := isInvariantCoordinates_frameHom n (0 : Fin 2)
  let := (frameHom n (0 : Fin 2)).toRingHom.toAlgebra
  have := hφ.localization
  let d : MvPolynomial (FrameVar n (0 : Fin 2)) ℂ :=
    X (startX (leftStrand j) (leftStrand j)) - X (startX (rightStrand j) (rightStrand j))
  have hd' : ∀ w, (middleDiff j).1 w = (frameHom n (0 : Fin 2) d).1 (swapPoint w) := fun w => by
    rw [map_sub]
    show _ = (frameHom n (0 : Fin 2) _).1 _ - (frameHom n (0 : Fin 2) _).1 _
    rw [frameHom_startX, frameHom_startX]
    show (framePoint 1 w).X _ _ - (framePoint 1 w).X _ _ = _
    rw [framePoint_X]
    rfl
  have he' : ∀ w, (middleUpper j).1 w =
      (frameHom n (0 : Fin 2) (X (startX (leftStrand j) (rightStrand j)))).1 (swapPoint w) :=
    fun w => by
      rw [frameHom_startX]
      show (framePoint 1 w).X _ _ = _
      rw [framePoint_X]
      rfl
  let pull : (configurationSpace n 2).leftInvariants → (configurationSpace n 2).leftInvariants :=
    fun a => ⟨_, comp_swapPoint_mem a.2⟩
  have hmem : ∀ w ∈ Z', swapPoint w ∈ Z := fun w hw => (hswap _).1 (by rwa [swapPoint_swapPoint])
  refine ⟨fun a ha w hw => ?_, fun a b hab => ?_⟩
  · have h : algebraMap _ _ d * pull a ∈ (Ideal.span T).map (frameHom n (0 : Fin 2)) :=
      hφ.mem_map_span hT fun z hz => by
        have := ha _ (hmem z ((hZ' z).2 hz))
        rw [hd', swapPoint_swapPoint] at this
        exact this
    have h' := hd.map (T := (configurationSpace n 2).leftInvariants) h
    have := eq_zero_of_mem_map_span h' ((hZ' _).1 ((hswap w).2 hw))
    rwa [show (pull a).1 (swapPoint w) = a.1 w from congrArg a.1 (swapPoint_swapPoint w)] at this
  · have h : algebraMap _ _ (X (startX (leftStrand j) (rightStrand j))) * pull b -
        algebraMap _ _ d * pull a ∈ (Ideal.span T).map (frameHom n (0 : Fin 2)) :=
      hφ.mem_map_span hT fun z hz => by
        have := hab _ (hmem z ((hZ' z).2 hz))
        rw [hd', he', swapPoint_swapPoint] at this
        exact sub_eq_zero.2 this
    have h₁ : (Ideal.span T).map (algebraMap _ (configurationSpace n 2).leftInvariants) ≤
        (Ideal.span (insert d T)).map (algebraMap _ (configurationSpace n 2).leftInvariants) :=
      Ideal.map_mono (Ideal.span_mono (Set.subset_insert _ _))
    have h₂ := he.map (T := (configurationSpace n 2).leftInvariants) (z := pull b) (by
      rw [← sub_add_cancel (algebraMap _ _ (X (startX (leftStrand j) (rightStrand j))) * pull b)
        (algebraMap _ _ d * pull a)]
      exact add_mem (h₁ h) (Ideal.mul_mem_right _ _
        (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_insert _ _)))))
    rw [Ideal.span_insert, Ideal.map_sup, Ideal.map_span, Set.image_singleton,
      Submodule.mem_sup] at h₂
    obtain ⟨y, hy, t, ht, hyt⟩ := h₂
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    refine ⟨pull q, fun w hw => ?_⟩
    have := congrFun (congrArg Subtype.val hyt) (swapPoint w)
    change q.1 (swapPoint w) * (frameHom n (0 : Fin 2) d).1 (swapPoint w) + t.1 (swapPoint w) =
      b.1 (swapPoint (swapPoint w)) at this
    rw [eq_zero_of_mem_map_span ht ((hZ' _).1 ((hswap w).2 hw)), add_zero,
      swapPoint_swapPoint, ← hd'] at this
    rw [← this, mul_comm]

/-- The equation of a crossing in the coordinates. -/
def startCrossing (i : Fin (n - 1)) : MvPolynomial (FrameVar n (0 : Fin 2)) ℂ :=
  X (startU (leftStrand i) (leftStrand i)) *
      (X (startX (leftStrand i) (leftStrand i)) - X (startX (rightStrand i) (rightStrand i))) +
    X (startU (rightStrand i) (leftStrand i)) * X (startX (leftStrand i) (rightStrand i))

theorem frameHom_startCrossing (i : Fin (n - 1)) (z : (configurationSpace n 2).Point) :
    (frameHom n (0 : Fin 2) (startCrossing i)).1 z =
      transition z (leftStrand i) (leftStrand i) *
          (framedX z (leftStrand i) (leftStrand i) - framedX z (rightStrand i) (rightStrand i)) +
        transition z (rightStrand i) (leftStrand i) *
          framedX z (leftStrand i) (rightStrand i) := by
  simp only [startCrossing, map_add, map_mul, map_sub]
  show (frameHom n (0 : Fin 2) _).1 z * ((frameHom n (0 : Fin 2) _).1 z -
    (frameHom n (0 : Fin 2) _).1 z) + (frameHom n (0 : Fin 2) _).1 z *
      (frameHom n (0 : Fin 2) _).1 z = _
  simp only [frameHom_startX, frameHom_startU]

theorem startX_ne {k l k' l' : Fin n} (h : k ≠ k' ∨ l ≠ l') : startX k l ≠ startX k' l' :=
  fun e => by
  simp only [Sum.inl.injEq, Prod.mk.injEq] at e
  exact h.elim (fun h => h e.1) fun h => h e.2

/-- The equation of a crossing is free of an entry of `X̃` it does not involve. -/
theorem startCrossing_free {i : Fin (n - 1)} {k l : Fin n}
    (h₁ : leftStrand i ≠ k ∨ leftStrand i ≠ l) (h₂ : rightStrand i ≠ k ∨ rightStrand i ≠ l)
    (h₃ : leftStrand i ≠ k ∨ rightStrand i ≠ l) :
    startCrossing i ∈ freeOf ℂ (startX k l) :=
  add_mem (mul_mem (X_mem_freeOf (by simp))
      (sub_mem (X_mem_freeOf (startX_ne h₁)) (X_mem_freeOf (startX_ne h₂))))
    (mul_mem (X_mem_freeOf (by simp)) (X_mem_freeOf (startX_ne h₃)))

/-- The equation of a crossing is linear in two entries whose coefficients are the first column of
its block. -/
theorem startCrossing_linear (i : Fin (n - 1)) (k : Fin 2) :
    startCrossing i -
        ![X (startU (leftStrand i) (leftStrand i)),
            X (startU (rightStrand i) (leftStrand i))] k *
          X (![startX (leftStrand i) (leftStrand i),
            startX (leftStrand i) (rightStrand i)] k) ∈
      freeOf ℂ (![startX (leftStrand i) (leftStrand i),
        startX (leftStrand i) (rightStrand i)] k) := by
  have hlr := (leftStrand_lt_rightStrand i).ne
  fin_cases k
  · show startCrossing i - X (startU (leftStrand i) (leftStrand i)) *
      X (startX (leftStrand i) (leftStrand i)) ∈ freeOf ℂ (startX (leftStrand i) (leftStrand i))
    rw [show startCrossing i - X (startU (leftStrand i) (leftStrand i)) *
        X (startX (leftStrand i) (leftStrand i)) =
      -(X (startU (leftStrand i) (leftStrand i)) * X (startX (rightStrand i) (rightStrand i))) +
        X (startU (rightStrand i) (leftStrand i)) *
          X (startX (leftStrand i) (rightStrand i)) by rw [startCrossing]; ring]
    exact add_mem (neg_mem (mul_mem (X_mem_freeOf (by simp))
        (X_mem_freeOf (startX_ne (.inl hlr.symm)))))
      (mul_mem (X_mem_freeOf (by simp)) (X_mem_freeOf (startX_ne (.inr hlr.symm))))
  · show startCrossing i - X (startU (rightStrand i) (leftStrand i)) *
      X (startX (leftStrand i) (rightStrand i)) ∈ freeOf ℂ (startX (leftStrand i) (rightStrand i))
    rw [startCrossing, add_sub_cancel_right]
    exact mul_mem (X_mem_freeOf (by simp))
      (sub_mem (X_mem_freeOf (startX_ne (.inr hlr))) (X_mem_freeOf (startX_ne (.inl hlr.symm))))

/-- **The pair is regular on the locus of a crossing of other strands.** -/
theorem isRegularPair_crossingLocus {i j : Fin (n - 1)} (hij : i ≠ j) :
    IsRegularPair j (crossingLocus i) := by
  let D := frameDet n (0 : Fin 2)
  let P : Set (Fin n × Fin n) := {(rightStrand i, leftStrand i)}
  let T : Set (MvPolynomial (FrameVar n (0 : Fin 2)) ℂ) :=
    insert (startCrossing i) (X '' lowerVars P)
  have hlr := leftStrand_lt_rightStrand i
  have hlow : ∀ z, (∀ q ∈ X '' lowerVars P, (frameHom n (0 : Fin 2) q).1 z = 0) ↔
      (∀ k l : Fin n, l < k → framedX z k l = 0) ∧
        ∀ k l : Fin n, l < k → (k, l) ≠ (rightStrand i, leftStrand i) → transition z k l = 0 :=
    fun z => by simpa [P] using forall_lowerVars_iff (P := P) (z := z)
  have hfam : ∀ k : Fin 2, X '' lowerVars P ⊆
      (freeOf ℂ (![startX (leftStrand i) (leftStrand i),
        startX (leftStrand i) (rightStrand i)] k) :
          Set (MvPolynomial (FrameVar n (0 : Fin 2)) ℂ)) := fun k => by
    fin_cases k
    · exact lowerVars_free_startX le_rfl
    · exact lowerVars_free_startX hlr.le
  have hcut : CutsOutIdeal D T :=
    cutsOutIdeal_lowerVars.insert_linear _ _ hfam
      (fun k => by fin_cases k <;> exact X_mem_freeOf (by simp)) (startCrossing_linear i)
      (fun k => by fin_cases k <;> exact frameDet_free_startX _ _) (by
      rw [← Ideal.span_union]
      refine (isInvariantCoordinates_frameHom n (0 : Fin 2)).mem_radical fun z hz => ?_
      obtain ⟨-, hu⟩ := (hlow z).1 fun q hq => hz q (Or.inl hq)
      rcases exists_transition_ne_zero (i := i) (mem_parabolicLocus.2 hu) with h | h
      · exact h ((frameHom_startU _ _ z).symm.trans (hz _ (Or.inr ⟨0, rfl⟩)))
      · exact h ((frameHom_startU _ _ z).symm.trans (hz _ (Or.inr ⟨1, rfl⟩))))
  have hZ : ∀ z, z ∈ crossingLocus i ↔ ∀ q ∈ T, (frameHom n (0 : Fin 2) q).1 z = 0 := fun z => by
    simp only [T, Set.forall_mem_insert, hlow, frameHom_startCrossing]
    rw [mem_crossingLocus, forall_crossingRow_eq_zero_iff]
    tauto
  have hij' : i.val ≠ j.val := fun e => hij (Fin.ext e)
  -- one diagonal entry of the pair and its upper entry avoid the equation
  have hne : ∀ k l : Fin n, (k.val ≠ i.val ∨ l.val ≠ i.val) →
      (k.val ≠ i.val + 1 ∨ l.val ≠ i.val + 1) → (k.val ≠ i.val ∨ l.val ≠ i.val + 1) →
      startCrossing i ∈ freeOf ℂ (startX k l) := fun k l h₁ h₂ h₃ => by
    refine startCrossing_free ?_ ?_ ?_ <;>
      simp only [ne_eq, Fin.ext_iff, leftStrand, rightStrand] <;> omega
  have hle : leftStrand j ≤ rightStrand j := (leftStrand_lt_rightStrand j).le
  have hneq := (leftStrand_lt_rightStrand j).ne
  have hlj : (leftStrand j).val = j.val := rfl
  have hrj : (rightStrand j).val = j.val + 1 := rfl
  refine IsRegularPair.of_polynomials (fun w => swapPoint_mem_crossingLocus_iff) hcut hZ ?_ ?_
  · by_cases h : j.val + 1 = i.val
    · refine isRegularUpTo_of_isUnit (v := startX (leftStrand j) (leftStrand j))
        (Set.insert_subset (hne _ _ (by omega) (by omega) (by omega))
          (lowerVars_free_startX le_rfl)) isUnit_one (one_mem _) ?_
      rw [one_mul, sub_sub_cancel_left]
      exact neg_mem (X_mem_freeOf (startX_ne (.inl hneq.symm)))
    · refine isRegularUpTo_of_isUnit (v := startX (rightStrand j) (rightStrand j))
        (Set.insert_subset (hne _ _ (by omega) (by omega) (by omega))
          (lowerVars_free_startX le_rfl)) isUnit_one.neg (neg_mem (one_mem _)) ?_
      rw [neg_one_mul, sub_neg_eq_add, sub_add_cancel]
      exact X_mem_freeOf (startX_ne (.inl hneq))
  · refine isRegularUpTo_X (Set.insert_subset (sub_mem (X_mem_freeOf (startX_ne (.inr hneq)))
      (X_mem_freeOf (startX_ne (.inl hneq.symm)))) (Set.insert_subset
      (hne _ _ (by omega) (by omega) (by omega)) (lowerVars_free_startX hle)))

end OblomkovRozansky
