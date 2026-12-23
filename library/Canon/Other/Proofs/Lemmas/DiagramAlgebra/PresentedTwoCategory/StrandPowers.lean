import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.GrothendieckGroup
import Canon.Other.Proofs.Lemmas.Algebra.NilHeckeDecomposition
import Canon.Other.Proofs.Lemmas.Category.Split.Sum
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.ParallelStrands
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Classes of the powers of a nilHecke strand

In a presented linear 2-category let a dot of degree `δ` and a crossing of degree `-δ` on strands
of one label satisfy the nilHecke relations. The idempotent of the first `n` strands splits into
`n + 1` copies of that of the first `n + 1`, so a power of the label has as class a sum, indexed by
the inversion vectors `f j ≤ j` of permutations, of shifted classes of the summand cut out by the
staircase followed by the longest word.

## Main statements

* `Canon.TwoPresentation.IsNilHeckeStrand.ofPath_replicate_eq_sum`
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents

namespace Canon

universe w

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]

namespace TwoPresentation

open GradedTwoQuiver

variable {S : TwoPresentation.{w} k L X Γ} {lam mu : X}

section summands

/-- The summand of a shifted path cut out by an idempotent 2-arrow. -/
def pathSummand {M : S.ShiftedPath lam mu} (e : M ⟶ M) (he : e ≫ e = e) :
    Completion S lam mu where
  X := (Mat_.embedding _).obj M
  p := (Mat_.embedding _).map e
  idem := by rw [← Functor.map_comp, he]

variable {M N : S.ShiftedPath lam mu}

/-- The map of summands given by a 2-arrow that the idempotents fix. -/
def pathSummandHom {e : M ⟶ M} {he : e ≫ e = e} {f : N ⟶ N} {hf : f ≫ f = f} (u : M ⟶ N)
    (hu : e ≫ u = u) (hu' : u ≫ f = u) : pathSummand e he ⟶ pathSummand f hf where
  f := (Mat_.embedding _).map u
  comm := by
    show (Mat_.embedding _).map e ≫ (Mat_.embedding _).map u ≫ (Mat_.embedding _).map f = _
    rw [← Functor.map_comp, ← Functor.map_comp, hu', hu]

/-- The whole path is the summand of its identity. -/
lemma ofPath_eq_pathSummand (w : List L) (h : lam + S.quiver.pathWeight w = mu) :
    K0.ofPath w h = K0.of (pathSummand (𝟙 (⟨w, h, 0⟩ : S.ShiftedPath lam mu))
      (Category.id_comp _)) := by
  refine SplitK0.of_eq_of_iso
    { hom := ⟨𝟙 _, ?_⟩
      inv := ⟨𝟙 _, ?_⟩
      hom_inv_id := Karoubi.hom_ext _ _ ?_
      inv_hom_id := Karoubi.hom_ext _ _ ?_ }
  all_goals simp [pathSummand, Completion.of]

/-- An idempotent that is an orthogonal sum of products through other idempotents splits its
summand. -/
lemma of_pathSummand_eq_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {N : ι → S.ShiftedPath lam mu}
    {e : M ⟶ M} (he : e ≫ e = e) {f : ∀ r, N r ⟶ N r} (hf : ∀ r, f r ≫ f r = f r)
    (u : ∀ r, M ⟶ N r) (v : ∀ r, N r ⟶ M)
    (hu : ∀ r, e ≫ u r = u r) (hu' : ∀ r, u r ≫ f r = u r)
    (hv : ∀ r, f r ≫ v r = v r) (hv' : ∀ r, v r ≫ e = v r)
    (hsum : ∑ r ∈ s, u r ≫ v r = e) (hself : ∀ r ∈ s, v r ≫ u r = f r)
    (hne : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → v r ≫ u r' = 0) :
    K0.of (pathSummand e he) = ∑ r ∈ s, K0.of (pathSummand (f r) (hf r)) := by
  refine SplitK0.of_eq_sum s (fun r => pathSummandHom (u r) (hu r) (hu' r))
    (fun r => pathSummandHom (v r) (hv r) (hv' r)) (Karoubi.hom_ext _ _ ?_)
    (fun r hr => Karoubi.hom_ext _ _ ?_) fun r hr r' hr' h => Karoubi.hom_ext _ _ ?_
  · simp only [Karoubi.sum_hom, Karoubi.comp_f, pathSummandHom]
    refine (Finset.sum_congr rfl fun r _ => ((Mat_.embedding _).map_comp (u r) (v r)).symm).trans ?_
    exact ((Mat_.embedding _).map_sum (fun r => u r ≫ v r) s).symm.trans (congrArg _ hsum)
  · exact ((Mat_.embedding _).map_comp _ _).symm.trans (congrArg _ (hself r hr))
  · exact ((Mat_.embedding _).map_comp _ _).symm.trans
      ((congrArg _ (hne r hr r' hr' h)).trans (Functor.map_zero _ _ _))

/-- Two idempotents that factor through each other cut out summands of one class. -/
lemma of_pathSummand_eq {e : M ⟶ M} (he : e ≫ e = e) {f : N ⟶ N} (hf : f ≫ f = f) (u : M ⟶ N)
    (v : N ⟶ M) (hu : e ≫ u = u) (hu' : u ≫ f = u) (hv : f ≫ v = v) (hv' : v ≫ e = v)
    (huv : u ≫ v = e) (hvu : v ≫ u = f) :
    K0.of (pathSummand e he) = K0.of (pathSummand f hf) :=
  SplitK0.of_eq_of_iso
    { hom := pathSummandHom u hu hu'
      inv := pathSummandHom v hv hv'
      hom_inv_id := Karoubi.hom_ext _ _
        (((Mat_.embedding _).map_comp _ _).symm.trans (congrArg _ huv))
      inv_hom_id := Karoubi.hom_ext _ _
        (((Mat_.embedding _).map_comp _ _).symm.trans (congrArg _ hvu)) }

end summands

section degrees

variable {w : List L} {δ : Γ} {t x : ℕ → S.quiver.DiagramAlgebra k}
  (ht : ∀ a, t a ∈ S.quiver.homogeneousDiagrams k lam w w (-δ))
  (hx : ∀ a, x a ∈ S.quiver.homogeneousDiagrams k lam w w δ)
include ht hx

omit hx in
lemma longestWord_mem_degree (j : ℕ) :
    longestWord t j ∈ S.quiver.homogeneousDiagrams k lam w w (j.choose 2 • -δ) := by
  induction j with
  | zero => simpa [longestWord] using one_mem_homogeneousDiagrams (k := k) lam w
  | succ j ih =>
    have hd : descendingWord t j ∈ S.quiver.homogeneousDiagrams k lam w w (j • -δ) := by
      clear ih
      induction j with
      | zero => simpa [descendingWord] using one_mem_homogeneousDiagrams (k := k) lam w
      | succ l ihl => exact mul_mem_homogeneousDiagrams (ht l) ihl (succ_nsmul' _ _).symm
    refine mul_mem_homogeneousDiagrams ih hd ?_
    rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm j, add_nsmul]

omit ht in
lemma staircase_mem_degree (j : ℕ) :
    staircase x j ∈ S.quiver.homogeneousDiagrams k lam w w (j.choose 2 • δ) := by
  induction j with
  | zero => simpa [staircase] using one_mem_homogeneousDiagrams (k := k) lam w
  | succ j ih =>
    have hd : initialProduct x j ∈ S.quiver.homogeneousDiagrams k lam w w (j • δ) := by
      clear ih
      induction j with
      | zero => simpa [initialProduct] using one_mem_homogeneousDiagrams (k := k) lam w
      | succ l ihl => exact mul_mem_homogeneousDiagrams ihl (hx l) (succ_nsmul _ _).symm
    refine mul_mem_homogeneousDiagrams hd ih ?_
    rw [Nat.choose_succ_succ', Nat.choose_one_right, add_nsmul]

omit ht in
lemma elementaryWord_mem_degree : ∀ j s : ℕ,
    elementaryWord x j s ∈ S.quiver.homogeneousDiagrams k lam w w (s • δ)
  | j, 0 => by cases j <;> simpa [elementaryWord] using one_mem_homogeneousDiagrams (k := k) lam w
  | 0, _ + 1 => Submodule.zero_mem _
  | j + 1, s + 1 => add_mem
      (mul_mem_homogeneousDiagrams (hx j) (elementaryWord_mem_degree j s) (succ_nsmul' _ _).symm)
      (elementaryWord_mem_degree j (s + 1))

lemma nilHeckeIdempotent_mem_degree (j : ℕ) :
    nilHeckeIdempotent t x j ∈ S.quiver.homogeneousDiagrams k lam w w 0 :=
  mul_mem_homogeneousDiagrams (longestWord_mem_degree ht j) (staircase_mem_degree hx j) (by simp)

lemma splitLeft_mem_degree (j r : ℕ) :
    splitLeft t x j r ∈ S.quiver.homogeneousDiagrams k lam w w (r • δ) := by
  have hp : (-x j) ^ r ∈ S.quiver.homogeneousDiagrams k lam w w (r • δ) := by
    induction r with
    | zero => simpa using one_mem_homogeneousDiagrams (k := k) lam w
    | succ r ih =>
      rw [pow_succ]
      exact mul_mem_homogeneousDiagrams ih (neg_mem (hx j)) (succ_nsmul _ _).symm
  exact mul_mem_homogeneousDiagrams
    (mul_mem_homogeneousDiagrams (nilHeckeIdempotent_mem_degree ht hx j) hp rfl)
    (nilHeckeIdempotent_mem_degree ht hx (j + 1)) (by simp)

lemma splitRight_mem_degree (j r : ℕ) (hr : r ≤ j) :
    splitRight t x j r ∈ S.quiver.homogeneousDiagrams k lam w w (r • -δ) := by
  refine mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams
    (longestWord_mem_degree ht (j + 1)) (elementaryWord_mem_degree hx j (j - r)) rfl)
    (staircase_mem_degree hx j) rfl) (nilHeckeIdempotent_mem_degree ht hx j) ?_
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Nat.choose_succ_succ', Nat.choose_one_right, Nat.add_sub_cancel_left]
  simp only [add_nsmul, smul_neg]
  abel

end degrees

section maps

variable {A B : Type*} [Ring A] [Ring B] (φ : A →+* B) (t x : ℕ → A)

lemma map_elementaryWord' : ∀ j s,
    φ (elementaryWord x j s) = elementaryWord (fun a => φ (x a)) j s
  | j, 0 => by cases j <;> simp [elementaryWord]
  | 0, _ + 1 => by simp [elementaryWord]
  | j + 1, s + 1 => by
    simp [elementaryWord, map_elementaryWord' j s, map_elementaryWord' j (s + 1)]

lemma map_nilHeckeIdempotent' (n : ℕ) :
    φ (nilHeckeIdempotent t x n) =
      nilHeckeIdempotent (fun a => φ (t a)) (fun a => φ (x a)) n := by
  rw [nilHeckeIdempotent, map_mul, map_longestWord, map_staircase, nilHeckeIdempotent]

lemma map_splitLeft' (n r : ℕ) :
    φ (splitLeft t x n r) = splitLeft (fun a => φ (t a)) (fun a => φ (x a)) n r := by
  simp [splitLeft, map_nilHeckeIdempotent']

lemma map_splitRight' (n r : ℕ) :
    φ (splitRight t x n r) = splitRight (fun a => φ (t a)) (fun a => φ (x a)) n r := by
  simp [splitRight, map_longestWord, map_elementaryWord', map_staircase, map_nilHeckeIdempotent']

end maps

section powers

variable {w : List L} (hw : lam + S.quiver.pathWeight w = mu) {δ : Γ} {N : ℕ}
  {τ y : ℕ → S.endDiagrams w}
  (hN : NilHeckeRelations (A := S.EndRing lam w) N
    (fun a => S.toEndRing lam w (τ a)) (fun a => S.toEndRing lam w (y a)))
  (hτ : ∀ a, (τ a : S.quiver.DiagramAlgebra k) ∈ S.quiver.homogeneousDiagrams k lam w w (-δ))
  (hy : ∀ a, (y a : S.quiver.DiagramAlgebra k) ∈ S.quiver.homogeneousDiagrams k lam w w δ)

/-- The endomorphism of a combination of diagrams as an element of the diagram algebra. -/
abbrev endVal (w : List L) : S.endDiagrams w →+* S.quiver.DiagramAlgebra k :=
  (S.endDiagrams w).val.toRingHom

/-- A combination of diagrams from `w` to itself as a 2-arrow between two shifts of `w`. -/
def pathHom (s s' : Γ) (P : S.quiver.DiagramAlgebra k)
    (hP : P ∈ S.quiver.homogeneousDiagrams k lam w w (s - s')) :
    (⟨w, hw, s⟩ : S.ShiftedPath lam mu) ⟶ ⟨w, hw, s'⟩ :=
  ShiftedPath.homMk P hP

lemma pathHom_comp {s s' s'' : Γ} (P Q : S.quiver.DiagramAlgebra k)
    (hP : P ∈ S.quiver.homogeneousDiagrams k lam w w (s - s'))
    (hQ : Q ∈ S.quiver.homogeneousDiagrams k lam w w (s' - s'')) :
    pathHom hw s s' P hP ≫ pathHom hw s' s'' Q hQ = pathHom hw s s'' (P * Q)
      (mul_mem_homogeneousDiagrams hP hQ (sub_add_sub_cancel _ _ _)) :=
  ShiftedPath.homMk_comp (M := (⟨w, hw, s⟩ : S.ShiftedPath lam mu)) (N := ⟨w, hw, s'⟩)
    (M' := ⟨w, hw, s''⟩) P Q hP hQ

lemma pathHom_eq {s s' : Γ} {P Q : S.quiver.DiagramAlgebra k}
    (hP : P ∈ S.quiver.homogeneousDiagrams k lam w w (s - s'))
    (hQ : Q ∈ S.quiver.homogeneousDiagrams k lam w w (s - s')) (h : S.Congr lam w w P Q) :
    pathHom hw s s' P hP = pathHom hw s s' Q hQ :=
  ShiftedPath.homMk_eq (M := (⟨w, hw, s⟩ : S.ShiftedPath lam mu)) (N := ⟨w, hw, s'⟩) hP hQ h

/-- Endomorphisms with one image in the ring of endomorphisms give one 2-arrow. -/
lemma pathHom_eq_of_toEndRing {s s' : Γ} {p q : S.endDiagrams w} {P Q : S.quiver.DiagramAlgebra k}
    (hp : endVal w p = P) (hq : endVal w q = Q)
    (hP : P ∈ S.quiver.homogeneousDiagrams k lam w w (s - s'))
    (hQ : Q ∈ S.quiver.homogeneousDiagrams k lam w w (s - s'))
    (e : S.toEndRing lam w p = S.toEndRing lam w q) :
    pathHom hw s s' P hP = pathHom hw s s' Q hQ :=
  pathHom_eq hw hP hQ (by rw [← hp, ← hq]; exact (toEndRing_eq_iff S).1 e)

/-- A product of two endomorphisms, compared with a third. -/
lemma pathHom_comp_eq {s s' s'' : Γ} {p q r : S.endDiagrams w}
    (hP : endVal w p ∈ S.quiver.homogeneousDiagrams k lam w w (s - s'))
    (hQ : endVal w q ∈ S.quiver.homogeneousDiagrams k lam w w (s' - s''))
    (hR : endVal w r ∈ S.quiver.homogeneousDiagrams k lam w w (s - s''))
    (e : S.toEndRing lam w (p * q) = S.toEndRing lam w r) :
    pathHom hw s s' _ hP ≫ pathHom hw s' s'' _ hQ = pathHom hw s s'' _ hR :=
  (pathHom_comp hw _ _ hP hQ).trans
    (pathHom_eq_of_toEndRing hw (map_mul _ _ _) rfl _ _ e)

include hτ hy in
lemma nilHeckeIdempotent_mem_shift (n : ℕ) (s : Γ) :
    endVal w (nilHeckeIdempotent τ y n) ∈ S.quiver.homogeneousDiagrams k lam w w (s - s) := by
  rw [sub_self, map_nilHeckeIdempotent']
  exact nilHeckeIdempotent_mem_degree hτ hy n

/-- The idempotent of the first `n` strands as a 2-arrow. -/
def strandIdempotent (n : ℕ) (s : Γ) :
    (⟨w, hw, s⟩ : S.ShiftedPath lam mu) ⟶ ⟨w, hw, s⟩ :=
  pathHom hw s s _ (nilHeckeIdempotent_mem_shift hτ hy n s)

include hN in
lemma strandIdempotent_idem {n : ℕ} (hn : n ≤ N) (s : Γ) :
    strandIdempotent hw hτ hy n s ≫ strandIdempotent hw hτ hy n s =
      strandIdempotent hw hτ hy n s :=
  pathHom_comp_eq hw _ _ _ (by
    rw [map_mul, map_nilHeckeIdempotent']
    exact (hN.mono hn).isIdempotentElem)

include hN in
lemma of_strandIdempotent_succ {n : ℕ} (hn : n + 1 ≤ N) (s : Γ) :
    K0.of (pathSummand _ (strandIdempotent_idem hw hN hτ hy (Nat.le_of_succ_le hn) s)) =
      ∑ r : Fin (n + 1),
        K0.of (pathSummand _ (strandIdempotent_idem hw hN hτ hy hn (s - (r : ℕ) • δ))) := by
  classical
  have H := hN.mono hn
  have mu' : ∀ r : Fin (n + 1), endVal w (splitLeft τ y n r) ∈
      S.quiver.homogeneousDiagrams k lam w w (s - (s - (r : ℕ) • δ)) := fun r => by
    rw [sub_sub_cancel, map_splitLeft']
    exact splitLeft_mem_degree hτ hy n r
  have mv : ∀ r : Fin (n + 1), endVal w (splitRight τ y n r) ∈
      S.quiver.homogeneousDiagrams k lam w w (s - (r : ℕ) • δ - s) := fun r => by
    rw [sub_sub_cancel_left, ← smul_neg, map_splitRight']
    exact splitRight_mem_degree hτ hy n r (by omega)
  refine of_pathSummand_eq_sum Finset.univ _
    (fun r : Fin (n + 1) => strandIdempotent_idem hw hN hτ hy hn (s - (r : ℕ) • δ))
    (fun r => pathHom hw _ _ _ (mu' r)) (fun r => pathHom hw _ _ _ (mv r))
    (fun r => pathHom_comp_eq hw _ _ _ ?_) (fun r => pathHom_comp_eq hw _ _ _ ?_)
    (fun r => pathHom_comp_eq hw _ _ _ ?_) (fun r => pathHom_comp_eq hw _ _ _ ?_)
    ?_ (fun r _ => pathHom_comp_eq hw _ _ _ ?_) (fun r _ r' _ hne => ?_)
  · simp only [map_mul, map_nilHeckeIdempotent', map_splitLeft']
    exact H.nilHeckeIdempotent_mul_splitLeft r
  · simp only [map_mul, map_nilHeckeIdempotent', map_splitLeft']
    exact H.splitLeft_mul_nilHeckeIdempotent r
  · simp only [map_mul, map_nilHeckeIdempotent', map_splitRight']
    exact H.nilHeckeIdempotent_mul_splitRight r
  · simp only [map_mul, map_nilHeckeIdempotent', map_splitRight']
    exact H.splitRight_mul_nilHeckeIdempotent r
  · have hs : ∀ r : Fin (n + 1),
        endVal w (splitLeft τ y n r) * endVal w (splitRight τ y n r) ∈
          S.quiver.homogeneousDiagrams k lam w w (s - s) := fun r =>
      mul_mem_homogeneousDiagrams (mu' r) (mv r) (sub_add_sub_cancel _ _ _)
    have hc : ∀ r : Fin (n + 1),
        pathHom hw s (s - (r : ℕ) • δ) _ (mu' r) ≫ pathHom hw _ s _ (mv r) =
          pathHom hw s s _ (hs r) := fun r => pathHom_comp hw _ _ _ _
    have hsum : ∑ r : Fin (n + 1), pathHom hw s s _ (hs r) =
        pathHom hw s s _ (sum_mem fun r (_ : r ∈ Finset.univ) => hs r) :=
      ((map_sum (Submodule.mkQ (S.homogeneousRelations lam w w (s - s)))
        (fun r => (⟨_, hs r⟩ : S.quiver.homogeneousDiagrams k lam w w (s - s)))
          Finset.univ).symm).trans (congrArg Submodule.Quotient.mk (Subtype.ext (by simp)))
    refine ((Finset.sum_congr rfl fun r _ => hc r).trans hsum).trans
      (pathHom_eq_of_toEndRing hw
        (p := ∑ r : Fin (n + 1), splitLeft τ y n r * splitRight τ y n r) ?_ rfl _ _ ?_)
    · simp [map_sum]
    simp only [map_sum, map_mul, map_nilHeckeIdempotent', map_splitLeft', map_splitRight']
    rw [← H.sum_splitLeft_mul_splitRight, Finset.sum_range]
  · simp only [map_mul, map_nilHeckeIdempotent', map_splitLeft', map_splitRight']
    rw [H.splitRight_mul_splitLeft (by omega) (by omega), if_pos rfl]
  · have h0 : endVal w (0 : S.endDiagrams w) ∈ S.quiver.homogeneousDiagrams k lam w w
        (s - (r : ℕ) • δ - (s - (r' : ℕ) • δ)) := by rw [map_zero]; exact zero_mem _
    refine (pathHom_comp_eq hw (mv r) (mu' r') h0 ?_).trans
      ((Submodule.Quotient.mk_eq_zero _).2 ?_)
    · simp only [map_mul, map_zero, map_splitLeft', map_splitRight']
      rw [H.splitRight_mul_splitLeft (by omega) (by omega), if_neg fun e' => hne (Fin.ext e')]
    · show (⟨endVal w (0 : S.endDiagrams w), h0⟩ :
        S.quiver.homogeneousDiagrams k lam w w _) ∈ _
      convert Submodule.zero_mem _ using 1
      exact Subtype.ext (map_zero _)

include hN in
lemma of_strandIdempotent_zero {n : ℕ} (hn : n ≤ N) :
    K0.of (pathSummand _ (strandIdempotent_idem hw hN hτ hy (Nat.zero_le N) 0)) =
      ∑ f : (∀ j : Fin n, Fin (j.1 + 1)), K0.of (pathSummand _
        (strandIdempotent_idem hw hN hτ hy hn (-((∑ j, (f j : ℕ)) • δ)))) := by
  induction n with
  | zero =>
    have e : ∀ f : (∀ j : Fin 0, Fin (j.1 + 1)), -((∑ j, (f j : ℕ)) • δ) = 0 := fun f => by simp
    rw [Fintype.sum_unique]
    rw! [e]
    rfl
  | succ n ih =>
    rw [ih (by omega),
      Finset.sum_congr rfl fun f _ => of_strandIdempotent_succ hw hN hτ hy hn _,
      ← Equiv.sum_comp (Fin.snocEquiv fun j : Fin (n + 1) => Fin (j.1 + 1))
        fun f => K0.of (pathSummand _
          (strandIdempotent_idem hw hN hτ hy hn (-((∑ j, (f j : ℕ)) • δ)))),
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun f _ => ?_
    have e : -((∑ j, (f j : ℕ)) • δ) - (r : ℕ) • δ =
        -((∑ j, ((Fin.snocEquiv fun j : Fin (n + 1) => Fin (j.1 + 1)) (r, f) j : ℕ)) • δ) := by
      simp [Fin.snocEquiv, Fin.sum_univ_castSucc, add_nsmul, sub_eq_add_neg, add_comm]
    rw! [e]
    rfl

include hN in
/-- The staircase followed by the longest word cuts out the same class as the reversed product,
shifted by the degree of the staircase. -/
lemma of_strandIdempotent_eq_swap {s s' : Γ} (hs : s' - s = N.choose 2 • δ)
    (hm : endVal w (staircase y N * longestWord τ N) ∈
      S.quiver.homogeneousDiagrams k lam w w (s' - s'))
    (hi : pathHom hw s' s' _ hm ≫ pathHom hw s' s' _ hm = pathHom hw s' s' _ hm) :
    K0.of (pathSummand _ (strandIdempotent_idem hw hN hτ hy le_rfl s)) =
      K0.of (pathSummand _ hi) := by
  set L' := longestWord τ N with hL'
  set x' := staircase y N with hx'
  have hLxL : S.toEndRing lam w (L' * x' * L') = S.toEndRing lam w L' := by
    simp only [hL', hx', map_mul, map_longestWord, map_staircase]
    exact hN.longestWord_staircase_longestWord
  have mu₁ : endVal w L' ∈ S.quiver.homogeneousDiagrams k lam w w (s - s') := by
    rw [← neg_sub, hs, ← smul_neg, map_longestWord]
    exact longestWord_mem_degree hτ N
  have mx : endVal w x' ∈ S.quiver.homogeneousDiagrams k lam w w (s' - s) := by
    rw [hs, map_staircase]
    exact staircase_mem_degree hy N
  have mv₁ : endVal w (x' * L' * x') ∈ S.quiver.homogeneousDiagrams k lam w w (s' - s) := by
    rw [map_mul]
    exact mul_mem_homogeneousDiagrams hm mx (sub_add_sub_cancel _ _ _)
  refine of_pathSummand_eq _ _ (pathHom hw _ _ _ mu₁) (pathHom hw _ _ _ mv₁)
    (pathHom_comp_eq hw _ _ _ ?_) (pathHom_comp_eq hw _ _ _ ?_)
    (pathHom_comp_eq hw _ _ _ ?_) (pathHom_comp_eq hw _ _ _ ?_)
    (pathHom_comp_eq hw _ _ _ ?_) (pathHom_comp_eq hw _ _ _ ?_)
  · exact hLxL
  · rw [← mul_assoc]; exact hLxL
  · rw [show x' * L' * (x' * L' * x') = x' * (L' * x' * L') * x' by simp only [mul_assoc],
      map_mul, map_mul, hLxL, ← map_mul, ← map_mul]
  · rw [show x' * L' * x' * (nilHeckeIdempotent τ y N) = x' * (L' * x' * L') * x' by
        simp only [nilHeckeIdempotent, ← hL', ← hx', mul_assoc],
      map_mul, map_mul, hLxL, ← map_mul, ← map_mul]
  · rw [show L' * (x' * L' * x') = L' * x' * L' * x' by simp only [mul_assoc],
      map_mul, hLxL, ← map_mul]
    rfl
  · rw [show x' * L' * x' * L' = x' * (L' * x' * L') by simp only [mul_assoc],
      map_mul, hLxL, ← map_mul]

include hN hτ hy in
/-- A path with nilHecke endomorphisms on all `N` strands is the sum, over the vectors `f` with
`f j ≤ j`, of the shifts by `(N choose 2) - ∑ f j` times `δ` of the summand cut out by the
staircase followed by the longest word. -/
theorem ofPath_eq_sum_swap {P : S.quiver.DiagramAlgebra k}
    (hP : S.Congr lam w w (endVal w (staircase y N * longestWord τ N)) P)
    (hm : ∀ s : Γ, P ∈ S.quiver.homogeneousDiagrams k lam w w (s - s))
    (hi : S.Congr lam w w (P * P) P) :
    K0.ofPath w hw = ∑ f : (∀ j : Fin N, Fin (j.1 + 1)),
      K0.of (pathSummand
        (M := (⟨w, hw, N.choose 2 • δ - (∑ j, (f j : ℕ)) • δ⟩ : S.ShiftedPath lam mu))
        (ShiftedPath.homMk P (hm _)) (ShiftedPath.homMk_eq _ _ hi)) := by
  have hm' : ∀ s : Γ, endVal w (staircase y N * longestWord τ N) ∈
      S.quiver.homogeneousDiagrams k lam w w (s - s) := fun s => by
    rw [sub_self, map_mul, map_staircase, map_longestWord]
    exact mul_mem_homogeneousDiagrams (staircase_mem_degree hy N) (longestWord_mem_degree hτ N)
      (by simp)
  refine (ofPath_eq_pathSummand _ hw).trans (Eq.trans ?_
    ((of_strandIdempotent_zero hw hN hτ hy le_rfl).trans (Finset.sum_congr rfl fun f _ => ?_)))
  · congr 2
    exact pathHom_eq (P := 1) hw (by simpa using one_mem_homogeneousDiagrams (k := k) lam _) _
      (Congr.of_eq (by simp [nilHeckeIdempotent, longestWord, staircase]))
  · refine (of_strandIdempotent_eq_swap hw hN hτ hy
      (s' := N.choose 2 • δ - (∑ j, (f j : ℕ)) • δ) (by simp) (hm' _)
      (pathHom_comp_eq hw _ _ _ ((toEndRing_eq_iff _).2 ?_))).trans ?_
    · show S.Congr lam w w (endVal w (staircase y N * longestWord τ N *
        (staircase y N * longestWord τ N))) (endVal w (staircase y N * longestWord τ N))
      rw [map_mul (endVal w)]
      exact ((hP.mul_left (homogeneousDiagrams_le _ _ _ _ (hm' 0))).trans
        (hP.mul_right (homogeneousDiagrams_le _ _ _ _ (hm 0)))).trans (hi.trans hP.symm)
    · congr 2
      exact pathHom_eq hw _ _ hP

end powers

namespace IsNilHeckeStrand

variable {l : L} {d c : S.quiver.Gen} {δ : Γ} (h : S.IsNilHeckeStrand l d c)
  (hd : ∀ μ, S.quiver.degree μ d = δ) (hc : ∀ μ, S.quiver.degree μ c = -δ)
include h hd hc

/-- A power of the label is the sum, over the vectors `f` with `f j ≤ j`, of the shifts by
`(m choose 2) - ∑ f j` times `δ` of the summand cut out by the staircase followed by the longest
word. -/
theorem ofPath_replicate_eq_sum (m : ℕ)
    (hw : lam + S.quiver.pathWeight (List.replicate m l) = mu) :
    ∃ hm : ∀ s : Γ, S.quiver.staircaseLongest k l d c m ∈ S.quiver.homogeneousDiagrams k lam
        (List.replicate m l) (List.replicate m l) (s - s),
      K0.ofPath (List.replicate m l) hw = ∑ f : (∀ j : Fin m, Fin (j.1 + 1)),
        K0.of (pathSummand
          (M := (⟨_, hw, m.choose 2 • δ - (∑ j, (f j : ℕ)) • δ⟩ : S.ShiftedPath lam mu))
          (ShiftedPath.homMk (S.quiver.staircaseLongest k l d c m) (hm _))
          (ShiftedPath.homMk_eq _ _ (h.isIdempotent_staircaseLongest lam m))) := by
  have hdeg : ∀ (g : S.quiver.Gen) (n : ℕ) (e : Γ), (∀ μ, S.quiver.degree μ g = e) →
      S.quiver.source g = List.replicate n l → S.quiver.target g = List.replicate n l →
      ∀ a, S.quiver.onStrands k l g n m a ∈ S.quiver.homogeneousDiagrams k lam
        (List.replicate m l) (List.replicate m l) e := by
    intro g n e he hs ht a
    unfold GradedTwoQuiver.onStrands
    split
    · rw [GradedTwoQuiver.homogeneousDiagrams, MonoidAlgebra.supported_eq_span_single]
      refine Submodule.subset_span ⟨FreeMonoid.of ⟨_, g, _⟩, ⟨?_, ?_⟩, rfl⟩
      · rw [FreeMonoid.toList_of]
        refine ⟨?_, ?_⟩ <;>
          simp [IsDiagram, Slice.source, Slice.target, hs, ht,
            List.replicate_append_replicate] <;> omega
      · simp [diagramDegree, Slice.degree, he]
    · exact zero_mem _
  let τ : ℕ → S.endDiagrams (List.replicate m l) := fun a => ⟨_, h.cross_mem m a⟩
  let y : ℕ → S.endDiagrams (List.replicate m l) := fun a => ⟨_, h.dot_mem m a⟩
  have hN := h.nilHeckeRelations lam m
  have hτ : ∀ a, (τ a : S.quiver.DiagramAlgebra k) ∈ S.quiver.homogeneousDiagrams k lam
      (List.replicate m l) (List.replicate m l) (-δ) :=
    hdeg c 2 (-δ) hc h.source_cross h.target_cross
  have hy : ∀ a, (y a : S.quiver.DiagramAlgebra k) ∈ S.quiver.homogeneousDiagrams k lam
      (List.replicate m l) (List.replicate m l) δ := hdeg d 1 δ hd h.source_dot h.target_dot
  have hm0 := h.staircaseLongest_mem hd hc lam m
  have iM : endVal _ (staircase y m * longestWord τ m) = S.quiver.staircaseLongest k l d c m := by
    rw [map_mul, map_staircase, map_longestWord]; rfl
  have hm : ∀ s : Γ, S.quiver.staircaseLongest k l d c m ∈ S.quiver.homogeneousDiagrams k lam
      (List.replicate m l) (List.replicate m l) (s - s) := fun s => by rw [sub_self]; exact hm0
  exact ⟨hm, ofPath_eq_sum_swap hw hN hτ hy (Congr.of_eq iM) hm
    (h.isIdempotent_staircaseLongest lam m)⟩

end IsNilHeckeStrand

end TwoPresentation

end Canon

end
