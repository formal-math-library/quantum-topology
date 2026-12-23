import Canon.Other.Proofs.DiagramAlgebra.QuiverHeckeCategory
import Canon.Other.Proofs.Lemmas.Category.SerreChain
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.StrandBlocks

/-!
# A strand crossing a bundle of strands of another colour

In the monoidal category of quiver Hecke algebras a strand of colour `i` crosses `n` parallel
strands of colour `j`. Crossing twice is the product of the polynomials `Q i j (u, y l)`, a
polynomial in the dot `u` whose coefficients are combinations of dots on the bundle, and the two
braid moves of a second strand of colour `i` differ by its divided difference.

## Main statements

* `Canon.QuiverHecke.thickDown_mul_thickUp`, `Canon.QuiverHecke.thickUp_mul_thickDown`: the double
  crossing.
* `Canon.QuiverHecke.thickBraid`: the difference of the braid moves.
* `Canon.QuiverHecke.staircaseLongest_mem_passingUp`: the idempotent of the divided power of the
  bundle passes the strand.
-/

noncomputable section

open Finset

namespace Canon

namespace TwoPresentation

open GradedTwoQuiver

universe w

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]
  {S : TwoPresentation.{w} k L X Γ} {lam : X} {x x' y z : List L}
  {a b b' c : S.quiver.DiagramAlgebra k}

namespace Congr

lemma finset_sum {ι : Type*} {s : Finset ι} {f g : ι → S.quiver.DiagramAlgebra k}
    (h : ∀ n ∈ s, S.Congr lam x y (f n) (g n)) :
    S.Congr lam x y (∑ n ∈ s, f n) (∑ n ∈ s, g n) := by
  show _ - _ ∈ _
  rw [← sum_sub_distrib]
  exact Submodule.sum_mem _ h

lemma smul (r : k) (h : S.Congr lam x y a b) : S.Congr lam x y (r • a) (r • b) := by
  show _ - _ ∈ _
  rw [← smul_sub]
  exact Submodule.smul_mem _ r h

/-- A congruence between the outer factors of a product. -/
lemma mid (ha : a ∈ S.quiver.diagrams k x x') (h : S.Congr lam x' y b b')
    (hc : c ∈ S.quiver.diagrams k y z) : S.Congr lam x z (a * b * c) (a * b' * c) :=
  ((h.mul_right hc).mul_left ha |> fun h' => by simpa only [mul_assoc] using h')

/-- An endomorphism that slides through an arrow does so with all its powers. -/
lemma pow_slide {σ : S.quiver.DiagramAlgebra k} (ha : a ∈ S.quiver.diagrams k x x)
    (hb : b ∈ S.quiver.diagrams k y y) (h : S.Congr lam x y (a * σ) (σ * b)) :
    ∀ n : ℕ, S.Congr lam x y (a ^ n * σ) (σ * b ^ n)
  | 0 => of_eq (by simp)
  | n + 1 => by
    refine (of_eq (by rw [pow_succ, mul_assoc])).trans ((mul_left (pow_mem_diagrams ha n) h).trans
      ((of_eq (mul_assoc _ _ _).symm).trans (((pow_slide ha hb h n).mul_right hb).trans
        (of_eq (by rw [pow_succ, mul_assoc])))))

end Congr

end TwoPresentation

namespace QuiverHecke

open GradedTwoQuiver TwoPresentation Generator

universe u

variable {I : Type u} {k Γ : Type*} [CommRing k] [AddCommGroup Γ] (deg : Generator I → Γ)

variable {deg}

@[simp] lemma whisker_dotAt (u v l : List I) (i : I) (r : List I) :
    (quiver deg).whisker k u v (dotAt k deg l i r) = dotAt k deg (u ++ l) i (r ++ v) := by
  simp [dotAt, GradedTwoQuiver.slice, GradedTwoQuiver.whisker, Slice.whisker]

@[simp] lemma whisker_crossAt (u v l : List I) (i j : I) (r : List I) :
    (quiver deg).whisker k u v (crossAt k deg l i j r) = crossAt k deg (u ++ l) i j (r ++ v) := by
  simp [crossAt, GradedTwoQuiver.slice, GradedTwoQuiver.whisker, Slice.whisker]

lemma dotAt_mem {l r w : List I} {i : I} (h : l ++ i :: r = w) :
    dotAt k deg l i r ∈ (quiver deg).diagrams k w w :=
  slice_mem_diagrams_of_eq _ _ _ (by simp [← h, Generator.source]) (by simp [← h, Generator.target])

lemma dotAt_pow_mem {l r w : List I} {i : I} (h : l ++ i :: r = w) (a : ℕ) :
    dotAt k deg l i r ^ a ∈ (quiver deg).diagrams k w w :=
  pow_mem_diagrams (dotAt_mem h) a

lemma crossAt_mem {l r x y : List I} {i j : I} (hx : l ++ i :: j :: r = x)
    (hy : l ++ j :: i :: r = y) : crossAt k deg l i j r ∈ (quiver deg).diagrams k x y :=
  slice_mem_diagrams_of_eq _ _ _ (by simp [← hx, Generator.source])
    (by simp [← hy, Generator.target])

lemma whisker_mem {u v x y x' y' : List I} {a : (quiver deg).DiagramAlgebra k}
    (ha : a ∈ (quiver deg).diagrams k x y) (hx : u ++ x ++ v = x') (hy : u ++ y ++ v = y') :
    (quiver deg).whisker k u v a ∈ (quiver deg).diagrams k x' y' :=
  hx ▸ hy ▸ whisker_mem_diagrams u v ha

variable {Q : I → I → MvPolynomial (Fin 2) k} {lam : PUnit.{1}}

/-- Two combinations of diagrams on separated strands pass each other. -/
lemma congr_far {p p' q q' : List I} {a b : (quiver deg).DiagramAlgebra k}
    (ha : a ∈ (quiver deg).diagrams k p p') (hb : b ∈ (quiver deg).diagrams k q q')
    (u m v : List I) {x y : List I} (hx : u ++ p ++ m ++ q ++ v = x)
    (hy : u ++ p' ++ m ++ q' ++ v = y) :
    (presentation deg Q).Congr lam x y
      ((quiver deg).whisker k u (m ++ q ++ v) a * (quiver deg).whisker k (u ++ p' ++ m) v b)
      ((quiver deg).whisker k (u ++ p ++ m) v b * (quiver deg).whisker k u (m ++ q' ++ v) a) :=
  hx ▸ hy ▸ slide (S := presentation deg Q) ha hb

/-- A relation with more strands on both sides. -/
lemma congr_whisker {x y : List I} {a b : (quiver deg).DiagramAlgebra k} {x' y' : List I}
    (h : ∀ mu, (presentation deg Q).Congr mu x y a b) (u v : List I) (hx : u ++ x ++ v = x')
    (hy : u ++ y ++ v = y') :
    (presentation deg Q).Congr lam x' y' ((quiver deg).whisker k u v a)
      ((quiver deg).whisker k u v b) :=
  hx ▸ hy ▸ (h _).whisker u v

/-- A congruence multiplied on the left by a combination of diagrams. -/
lemma congr_mul_left {x y z : List I} {a b b' : (quiver deg).DiagramAlgebra k}
    (ha : a ∈ (quiver deg).diagrams k x y) (h : (presentation deg Q).Congr lam y z b b') :
    (presentation deg Q).Congr lam x z (a * b) (a * b') :=
  Congr.mul_left ha h

/-- A congruence between the outer factors of a product of diagrams. -/
lemma congr_mid {x x' y z : List I} {a b b' c : (quiver deg).DiagramAlgebra k}
    (ha : a ∈ (quiver deg).diagrams k x x') (h : (presentation deg Q).Congr lam x' y b b')
    (hc : c ∈ (quiver deg).diagrams k y z) :
    (presentation deg Q).Congr lam x z (a * b * c) (a * b' * c) :=
  Congr.mid ha h hc

section thick

variable (deg) (Q) (i j : I) (k)

/-- A strand of colour `i` moves from the left of `n` strands of colour `j` to their right. -/
def thickDown : ℕ → (quiver deg).DiagramAlgebra k
  | 0 => 1
  | n + 1 => crossAt k deg [] i j (List.replicate n j) * (quiver deg).whisker k [j] [] (thickDown n)

/-- A strand of colour `i` moves from the right of `n` strands of colour `j` to their left. -/
def thickUp : ℕ → (quiver deg).DiagramAlgebra k
  | 0 => 1
  | n + 1 => (quiver deg).whisker k [j] [] (thickUp n) * crossAt k deg [] j i (List.replicate n j)

variable {k}

/-- The coefficient of `u ^ r` in `Q i j (u, v)` at the dot of a strand of colour `j`. -/
def crossingCoeff (r : ℕ) : (quiver deg).DiagramAlgebra k :=
  ∑ e ∈ (Q i j).support with e 0 = r,
    MvPolynomial.coeff e (Q i j) • dotAt k deg [] j [] ^ e 1

/-- The coefficient of `u ^ l` in the product of the `Q i j (u, y)` over the dots `y` of `n`
strands of colour `j`, for `Q i j` of degree at most `d` in `u`. -/
def thickCoeff (d : ℕ) : ℕ → ℕ → (quiver deg).DiagramAlgebra k
  | 0, l => if l = 0 then 1 else 0
  | n + 1, l => ∑ r ∈ range (d + 1), ∑ s ∈ range (n * d + 1),
      if r + s = l then
        (quiver deg).whisker k [j] [] (thickCoeff d n s) * (quiver deg).whisker k []
          (List.replicate n j) (crossingCoeff deg Q i j r)
      else 0

variable {i j deg Q}

lemma thickDown_mem : ∀ n, thickDown k deg i j n ∈
    (quiver deg).diagrams k (i :: List.replicate n j) (List.replicate n j ++ [i])
  | 0 => one_mem_diagrams _
  | n + 1 => mul_mem_diagrams (y := j :: i :: List.replicate n j)
      (crossAt_mem (by simp [List.replicate_succ]) rfl)
      (whisker_mem (thickDown_mem n) (by simp) (by simp [List.replicate_succ]))

lemma thickUp_mem : ∀ n, thickUp k deg i j n ∈
    (quiver deg).diagrams k (List.replicate n j ++ [i]) (i :: List.replicate n j)
  | 0 => one_mem_diagrams _
  | n + 1 => mul_mem_diagrams (y := j :: i :: List.replicate n j)
      (whisker_mem (thickUp_mem n) (by simp [List.replicate_succ]) (by simp))
      (crossAt_mem rfl (by simp [List.replicate_succ]))

lemma crossingCoeff_mem (r : ℕ) :
    crossingCoeff deg Q i j r ∈ (quiver deg).diagrams k [j] [j] :=
  Submodule.sum_mem _ fun _ _ =>
    Submodule.smul_mem _ _ (dotAt_pow_mem rfl _)

lemma thickCoeff_mem (d : ℕ) : ∀ n l, thickCoeff deg Q i j d n l ∈
    (quiver deg).diagrams k (List.replicate n j) (List.replicate n j)
  | 0, l => by
    rw [thickCoeff]
    split_ifs
    exacts [one_mem_diagrams _, zero_mem _]
  | n + 1, l => Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun s _ => by
    split_ifs
    · exact mul_mem_diagrams (y := List.replicate (n + 1) j)
        (whisker_mem (thickCoeff_mem d n s) (by simp [List.replicate_succ])
          (by simp [List.replicate_succ]))
        (whisker_mem (crossingCoeff_mem r) (by simp [List.replicate_succ])
          (by simp [List.replicate_succ]))
    · exact zero_mem _

/-- A sum against the coefficients of `n + 1` strands, over the coefficients of one strand and of
the other `n`. -/
lemma sum_thickCoeff_succ (d n : ℕ) (g : ℕ → (quiver deg).DiagramAlgebra k) (u v : List I) :
    ∑ l ∈ range ((n + 1) * d + 1), g l * (quiver deg).whisker k u v
      (thickCoeff deg Q i j d (n + 1) l) =
      ∑ r ∈ range (d + 1), ∑ s ∈ range (n * d + 1), g (r + s) *
        ((quiver deg).whisker k (u ++ [j]) v (thickCoeff deg Q i j d n s) *
          (quiver deg).whisker k u (List.replicate n j ++ v) (crossingCoeff deg Q i j r)) := by
  classical
  simp only [thickCoeff, map_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  rw [mem_range] at hr hs
  rw [sum_eq_single (r + s) (fun l _ hl => by rw [if_neg (Ne.symm hl), map_zero, mul_zero])
    fun h => absurd (mem_range.2 (by rw [Nat.succ_mul]; omega)) h, if_pos rfl, map_mul,
    whisker_whisker, whisker_whisker]
  simp

variable {d : ℕ}

/-- The value of `Q i j` is a polynomial in the first argument. -/
lemma sum_support_eq {A : Type*} [Semiring A] [Algebra k A] {p : MvPolynomial (Fin 2) k}
    (hd : ∀ e ∈ p.support, e 0 ≤ d) (f g : ℕ → A) :
    ∑ e ∈ p.support, MvPolynomial.coeff e p • (f (e 0) * g (e 1)) =
      ∑ r ∈ range (d + 1), f r *
        ∑ e ∈ p.support with e 0 = r, MvPolynomial.coeff e p • g (e 1) := by
  rw [← sum_fiberwise_of_maps_to (g := fun e : Fin 2 →₀ ℕ => e 0)
    (t := range (d + 1)) fun e he => mem_range.2 (Nat.lt_succ_of_le (hd e he))]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun e he => by rw [(mem_filter.1 he).2, mul_smul_comm]

/-- The same with the second argument in front. -/
lemma sum_support_eq' {A : Type*} [Semiring A] [Algebra k A] {p : MvPolynomial (Fin 2) k}
    (hd : ∀ e ∈ p.support, e 0 ≤ d) (f g : ℕ → A) :
    ∑ e ∈ p.support, MvPolynomial.coeff e p • (g (e 1) * f (e 0)) =
      ∑ r ∈ range (d + 1),
        (∑ e ∈ p.support with e 0 = r, MvPolynomial.coeff e p • g (e 1)) * f r := by
  rw [← sum_fiberwise_of_maps_to (g := fun e : Fin 2 →₀ ℕ => e 0)
    (t := range (d + 1)) fun e he => mem_range.2 (Nat.lt_succ_of_le (hd e he))]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun e he => by rw [(mem_filter.1 he).2, smul_mul_assoc]

/-- The coefficient in the whiskered form. -/
lemma whisker_crossingCoeff (u v : List I) (r : ℕ) :
    (quiver deg).whisker k u v (crossingCoeff deg Q i j r) = ∑ e ∈ (Q i j).support with e 0 = r,
      MvPolynomial.coeff e (Q i j) • dotAt k deg u j v ^ e 1 := by
  simp [crossingCoeff]

section slides

variable (hij : i ≠ j)
include hij

/-- A dot slides through a strand moving to the right. -/
lemma dot_mul_thickDown : ∀ n (lam : PUnit.{1}),
    (presentation deg Q).Congr lam (i :: List.replicate n j) (List.replicate n j ++ [i])
      (dotAt k deg [] i (List.replicate n j) * thickDown k deg i j n)
      (thickDown k deg i j n * dotAt k deg (List.replicate n j) i [])
  | 0, _ => Congr.of_eq (by simp [thickDown])
  | n + 1, lam => by
    have h₁ : (presentation deg Q).Congr lam (i :: List.replicate (n + 1) j)
        (j :: i :: List.replicate n j)
        (dotAt k deg [] i (List.replicate (n + 1) j) * crossAt k deg [] i j (List.replicate n j))
        (crossAt k deg [] i j (List.replicate n j) * dotAt k deg [j] i (List.replicate n j)) := by
      simpa [List.replicate_succ] using congr_whisker (lam := lam)
        (fun mu => Congr.of_relation_sub (Relation.dotSlideLeft (deg := deg) (Q := Q) mu hij))
        [] (List.replicate n j) rfl rfl
    have h₂ : (presentation deg Q).Congr lam (j :: i :: List.replicate n j)
        (j :: (List.replicate n j ++ [i]))
        (dotAt k deg [j] i (List.replicate n j) * (quiver deg).whisker k [j] []
          (thickDown k deg i j n))
        ((quiver deg).whisker k [j] [] (thickDown k deg i j n) * dotAt k deg
          (j :: List.replicate n j) i []) := by
      simpa using congr_whisker (lam := lam) (dot_mul_thickDown n) [j] []
        (x' := j :: i :: List.replicate n j) (y' := j :: (List.replicate n j ++ [i]))
        (by simp) (by simp)
    simp only [thickDown, List.replicate_succ, List.cons_append] at h₁ ⊢
    rw [← mul_assoc]
    refine (h₁.mul_right (whisker_mem (thickDown_mem n) (by simp) (by simp))).trans ?_
    rw [mul_assoc, mul_assoc]
    exact congr_mul_left (crossAt_mem rfl rfl) h₂

/-- A dot slides through a strand moving to the left. -/
lemma dot_mul_thickUp : ∀ n (lam : PUnit.{1}),
    (presentation deg Q).Congr lam (List.replicate n j ++ [i]) (i :: List.replicate n j)
      (dotAt k deg (List.replicate n j) i [] * thickUp k deg i j n)
      (thickUp k deg i j n * dotAt k deg [] i (List.replicate n j))
  | 0, _ => Congr.of_eq (by simp [thickUp])
  | n + 1, lam => by
    have h₁ : (presentation deg Q).Congr lam (j :: i :: List.replicate n j)
        (i :: List.replicate (n + 1) j)
        (dotAt k deg [j] i (List.replicate n j) * crossAt k deg [] j i (List.replicate n j))
        (crossAt k deg [] j i (List.replicate n j) *
          dotAt k deg [] i (List.replicate (n + 1) j)) := by
      simpa [List.replicate_succ] using congr_whisker (lam := lam)
        (fun mu => Congr.of_relation_sub (Relation.dotSlideRight (deg := deg) (Q := Q) mu hij.symm))
        [] (List.replicate n j) rfl rfl
    have h₂ : (presentation deg Q).Congr lam (j :: (List.replicate n j ++ [i]))
        (j :: i :: List.replicate n j)
        (dotAt k deg (j :: List.replicate n j) i [] * (quiver deg).whisker k [j] []
          (thickUp k deg i j n))
        ((quiver deg).whisker k [j] [] (thickUp k deg i j n) * dotAt k deg [j] i
          (List.replicate n j)) := by
      simpa using congr_whisker (lam := lam) (dot_mul_thickUp n) [j] []
        (x' := j :: (List.replicate n j ++ [i])) (y' := j :: i :: List.replicate n j)
        (by simp) (by simp)
    simp only [thickUp, List.replicate_succ, List.cons_append] at h₁ ⊢
    rw [← mul_assoc]
    refine (h₂.mul_right (crossAt_mem (l := []) (r := List.replicate n j) rfl rfl)).trans ?_
    rw [mul_assoc, mul_assoc]
    exact congr_mul_left (whisker_mem (thickUp_mem n) (by simp) (by simp)) h₁

end slides

section squares

variable (hij : i ≠ j) (hd : ∀ e ∈ (Q i j).support, e 0 ≤ d)
include hij hd

/-- Crossing the bundle and back, from the left. -/
theorem thickDown_mul_thickUp : ∀ n (lam : PUnit.{1}),
    (presentation deg Q).Congr lam (i :: List.replicate n j) (i :: List.replicate n j)
      (thickDown k deg i j n * thickUp k deg i j n)
      (∑ l ∈ range (n * d + 1),
        dotAt k deg [] i (List.replicate n j) ^ l * (quiver deg).whisker k [i] []
          (thickCoeff deg Q i j d n l))
  | 0, _ => Congr.of_eq (by simp [thickDown, thickUp, thickCoeff])
  | n + 1, lam => by
    set J := List.replicate n j with hJ
    set y := dotAt k deg [] i (j :: J)
    set q := fun r => (quiver deg).whisker k [i] J (crossingCoeff deg Q i j r)
    set c := fun s => (quiver deg).whisker k [i, j] [] (thickCoeff deg Q i j d n s)
    have hy : y ∈ (quiver deg).diagrams k (i :: j :: J) (i :: j :: J) := dotAt_mem rfl
    have hc : ∀ s, c s ∈ (quiver deg).diagrams k (i :: j :: J) (i :: j :: J) := fun s =>
      whisker_mem (thickCoeff_mem d n s) (by simp [hJ]) (by simp [hJ])
    have hq : ∀ r, q r ∈ (quiver deg).diagrams k (i :: j :: J) (i :: j :: J) := fun r =>
      whisker_mem (crossingCoeff_mem r) (by simp) (by simp)
    have hC : crossAt k deg [] i j J ∈ (quiver deg).diagrams k (i :: j :: J) (j :: i :: J) :=
      crossAt_mem rfl rfl
    have hC' : crossAt k deg [] j i J ∈ (quiver deg).diagrams k (j :: i :: J) (i :: j :: J) :=
      crossAt_mem rfl rfl
    have h₀ := (thickDown_mul_thickUp n lam).whisker [j] []
      (x := i :: J) (y := i :: J) |> fun h => (h : (presentation deg Q).Congr lam _ _ _ _)
    simp only [map_mul, map_sum, map_pow, whisker_dotAt, whisker_whisker, List.append_nil,
      List.cons_append, List.nil_append] at h₀
    have h₁ : (presentation deg Q).Congr lam (i :: j :: J) (i :: j :: J)
        (crossAt k deg [] i j J * crossAt k deg [] j i J) (∑ r ∈ range (d + 1), y ^ r * q r) := by
      have h := congr_whisker (lam := lam) (fun mu =>
        Congr.of_relation_sub (Relation.crossSquare (deg := deg) (Q := Q) mu i j)) [] J
        (x' := i :: j :: J) (y' := i :: j :: J) rfl rfl
      simp only [map_mul, whisker_crossAt, KLR.map_evalPair, whisker_dotAt, List.nil_append,
        List.append_nil] at h
      rw [KLR.evalPair, sum_support_eq hd (fun r => dotAt k deg [] i ([j] ++ J) ^ r)
        (fun s => dotAt k deg [i] j J ^ s)] at h
      simp only [y, q, whisker_crossingCoeff]
      exact h
    refine (Congr.of_eq (show _ = crossAt k deg [] i j J *
      ((quiver deg).whisker k [j] [] (thickDown k deg i j n) * (quiver deg).whisker k [j] []
        (thickUp k deg i j n)) *
        crossAt k deg [] j i J by simp only [thickDown, thickUp, mul_assoc, hJ])).trans ?_
    refine (congr_mid hC h₀ hC').trans ?_
    rw [List.replicate_succ, sum_thickCoeff_succ, mul_sum, sum_mul]
    refine (Congr.finset_sum (g := fun s => y ^ s * c s *
      (crossAt k deg [] i j J * crossAt k deg [] j i J)) fun s _ => ?_).trans ?_
    · have e₁ := Congr.pow_slide (S := presentation deg Q) (lam := lam) hy
        (dotAt_mem (l := [j]) (r := J) rfl) (show (presentation deg Q).Congr lam (i :: j :: J)
          (j :: i :: J) (y * crossAt k deg [] i j J)
            (crossAt k deg [] i j J * dotAt k deg [j] i J) by
          simpa [y] using congr_whisker (lam := lam) (fun mu =>
            Congr.of_relation_sub (Relation.dotSlideLeft (deg := deg) (Q := Q) mu hij)) [] J
            (x' := i :: j :: J) (y' := j :: i :: J) rfl rfl) s
      have e₂ : (presentation deg Q).Congr lam (i :: j :: J) (j :: i :: J)
          (crossAt k deg [] i j J * (quiver deg).whisker k [j, i] [] (thickCoeff deg Q i j d n s))
          (c s * crossAt k deg [] i j J) := by
        simpa [c, hJ] using congr_far (lam := lam) (Q := Q)
          (crossAt_mem (deg := deg) (l := []) (r := []) (i := i) (j := j) rfl rfl)
          (thickCoeff_mem (deg := deg) (Q := Q) (i := i) (j := j) d n s) [] [] []
          (x := i :: j :: J) (y := j :: i :: J) (by simp [hJ]) (by simp [hJ])
      rw [← mul_assoc]
      refine ((e₁.symm.mul_right (whisker_mem (u := [j, i]) (v := []) (thickCoeff_mem d n s)
        (y' := j :: i :: J) (by simp [hJ]) (by simp [hJ]))).mul_right hC').trans ?_
      rw [mul_assoc (y ^ s) (crossAt k deg [] i j J)]
      refine ((congr_mul_left (pow_mem_diagrams hy s) e₂).mul_right hC').trans
        (Congr.of_eq (by simp only [mul_assoc]))
    · rw [sum_comm]
      refine Congr.finset_sum fun s _ => ?_
      refine (congr_mul_left (mul_mem_diagrams (pow_mem_diagrams hy s) (hc s)) h₁).trans ?_
      rw [mul_sum]
      refine Congr.finset_sum fun r _ => ?_
      have e : (presentation deg Q).Congr lam (i :: j :: J) (i :: j :: J)
          (c s * y ^ r) (y ^ r * c s) := by
        have := congr_far (lam := lam) (Q := Q)
          (dotAt_pow_mem (deg := deg) (l := []) (r := []) (i := i) rfl r)
          (thickCoeff_mem (deg := deg) (Q := Q) (i := i) (j := j) d n s) [] [j] []
          (x := i :: j :: J) (y := i :: j :: J) (by simp [hJ]) (by simp [hJ])
        simpa [y, c, hJ] using this.symm
      rw [show y ^ s * c s * (y ^ r * q r) = y ^ s * (c s * y ^ r) * q r by simp only [mul_assoc]]
      refine (congr_mid (pow_mem_diagrams hy s) e (hq r)).trans (Congr.of_eq ?_)
      simp only [y, c, q, List.singleton_append, List.append_nil, ← mul_assoc]
      rw [← pow_add, Nat.add_comm s r]

/-- Crossing the bundle and back, from the right. -/
theorem thickUp_mul_thickDown (hswap : MvPolynomial.rename (Equiv.swap 0 1) (Q i j) = Q j i) :
    ∀ n (lam : PUnit.{1}),
    (presentation deg Q).Congr lam (List.replicate n j ++ [i]) (List.replicate n j ++ [i])
      (thickUp k deg i j n * thickDown k deg i j n)
      (∑ l ∈ range (n * d + 1),
        dotAt k deg (List.replicate n j) i [] ^ l * (quiver deg).whisker k [] [i]
          (thickCoeff deg Q i j d n l))
  | 0, _ => Congr.of_eq (by simp [thickDown, thickUp, thickCoeff])
  | n + 1, lam => by
    set J := List.replicate n j with hJ
    set y := dotAt k deg (j :: J) i []
    set q := fun r => (quiver deg).whisker k [] (J ++ [i]) (crossingCoeff deg Q i j r)
    set c := fun s => (quiver deg).whisker k [j] [i] (thickCoeff deg Q i j d n s)
    set U := (quiver deg).whisker k [j] [] (thickUp k deg i j n)
    set V := (quiver deg).whisker k [j] [] (thickDown k deg i j n)
    have hy : y ∈ (quiver deg).diagrams k (j :: (J ++ [i])) (j :: (J ++ [i])) := dotAt_mem rfl
    have hc : ∀ s, c s ∈ (quiver deg).diagrams k (j :: (J ++ [i])) (j :: (J ++ [i])) := fun s =>
      whisker_mem (thickCoeff_mem d n s) (by simp [hJ]) (by simp [hJ])
    have hq : ∀ r, q r ∈ (quiver deg).diagrams k (j :: (J ++ [i])) (j :: (J ++ [i])) := fun r =>
      whisker_mem (crossingCoeff_mem r) (by simp) (by simp)
    have hU : U ∈ (quiver deg).diagrams k (j :: (J ++ [i])) (j :: i :: J) :=
      whisker_mem (thickUp_mem n) (by simp [hJ]) (by simp [hJ])
    have hV : V ∈ (quiver deg).diagrams k (j :: i :: J) (j :: (J ++ [i])) :=
      whisker_mem (thickDown_mem n) (by simp [hJ]) (by simp [hJ])
    have h₀ := (thickUp_mul_thickDown hswap n lam).whisker [j] []
      (x := J ++ [i]) (y := J ++ [i]) |> fun h => (h : (presentation deg Q).Congr lam _ _ _ _)
    simp only [map_mul, map_sum, map_pow, whisker_dotAt, whisker_whisker, List.append_nil,
      List.cons_append, List.nil_append] at h₀
    have h₁ : (presentation deg Q).Congr lam (j :: i :: J) (j :: i :: J)
        (crossAt k deg [] j i J * crossAt k deg [] i j J)
        (∑ r ∈ range (d + 1), (quiver deg).whisker k [] (i :: J) (crossingCoeff deg Q i j r) *
          dotAt k deg [j] i J ^ r) := by
      have h := congr_whisker (lam := lam) (fun mu =>
        Congr.of_relation_sub (Relation.crossSquare (deg := deg) (Q := Q) mu j i)) [] J
        (x' := j :: i :: J) (y' := j :: i :: J) rfl rfl
      simp only [map_mul, whisker_crossAt, KLR.map_evalPair, whisker_dotAt, List.nil_append,
        List.append_nil] at h
      rw [KLR.evalPair, ← hswap, MvPolynomial.support_rename_of_injective (Equiv.injective _),
        sum_image fun _ _ _ _ he => Finsupp.mapDomain_injective (Equiv.injective _) he] at h
      simp only [MvPolynomial.coeff_rename_mapDomain _ (Equiv.injective _),
        Finsupp.mapDomain_equiv_apply, Equiv.symm_swap, Equiv.swap_apply_left,
        Equiv.swap_apply_right] at h
      rw [sum_support_eq' hd (fun r => dotAt k deg [j] i J ^ r)
        (fun s => dotAt k deg [] j ([i] ++ J) ^ s)] at h
      simp only [whisker_crossingCoeff]
      exact h
    refine (Congr.of_eq (show _ = U *
      (crossAt k deg [] j i J * crossAt k deg [] i j J) * V by
        simp only [thickDown, thickUp, mul_assoc, U, V, hJ])).trans ?_
    refine (congr_mid hU h₁ hV).trans ?_
    rw [List.replicate_succ, sum_thickCoeff_succ, mul_sum, sum_mul]
    refine Congr.finset_sum fun r _ => ?_
    -- carry the dots out of the loop
    have e₁ : (presentation deg Q).Congr lam (j :: (J ++ [i])) (j :: i :: J)
        (U * (quiver deg).whisker k [] (i :: J) (crossingCoeff deg Q i j r)) (q r * U) := by
      simpa [U, q, hJ] using (congr_far (lam := lam) (Q := Q)
        (crossingCoeff_mem (deg := deg) (Q := Q) (i := i) (j := j) r)
        (thickUp_mem (k := k) (deg := deg) (i := i) (j := j) n) [] [] []
        (x := j :: (J ++ [i])) (y := j :: i :: J) (by simp [hJ]) (by simp [hJ])).symm
    have e₂ := Congr.pow_slide (S := presentation deg Q) (lam := lam) hy
      (dotAt_mem (l := [j]) (r := J) rfl) (show (presentation deg Q).Congr lam (j :: (J ++ [i]))
        (j :: i :: J) (y * U) (U * dotAt k deg [j] i J) by
        simpa [y, U, hJ] using congr_whisker (lam := lam) (dot_mul_thickUp hij n) [j] []
          (x' := j :: (J ++ [i])) (y' := j :: i :: J) (by simp [hJ]) (by simp [hJ])) r
    have hd' : dotAt k deg [j] i J ^ r ∈ (quiver deg).diagrams k (j :: i :: J) (j :: i :: J) :=
      dotAt_pow_mem (l := [j]) (r := J) rfl r
    rw [← mul_assoc]
    refine ((e₁.mul_right hd').mul_right hV).trans ?_
    rw [mul_assoc (q r)]
    refine ((congr_mul_left (hq r) e₂.symm).mul_right hV).trans ?_
    rw [show q r * (y ^ r * U) * V = q r * y ^ r * (U * V) by simp only [mul_assoc]]
    refine (congr_mul_left (mul_mem_diagrams (hq r) (pow_mem_diagrams hy r)) h₀).trans ?_
    rw [mul_sum]
    refine Congr.finset_sum fun s _ => ?_
    have e₃ : (presentation deg Q).Congr lam (j :: (J ++ [i])) (j :: (J ++ [i]))
        (q r * y ^ (r + s)) (y ^ (r + s) * q r) := by
      simpa [q, y, hJ] using congr_far (lam := lam) (Q := Q)
        (crossingCoeff_mem (deg := deg) (Q := Q) (i := i) (j := j) r)
        (dotAt_pow_mem (deg := deg) (l := []) (r := []) (i := i) rfl (r + s))
        [] J [] (x := j :: (J ++ [i])) (y := j :: (J ++ [i])) (by simp) (by simp)
    have e₄ : (presentation deg Q).Congr lam (j :: (J ++ [i])) (j :: (J ++ [i]))
        (q r * c s) (c s * q r) := by
      simpa [q, c, hJ] using congr_far (lam := lam) (Q := Q)
        (crossingCoeff_mem (deg := deg) (Q := Q) (i := i) (j := j) r)
        (thickCoeff_mem (deg := deg) (Q := Q) (i := i) (j := j) d n s) [] [] [i]
        (x := j :: (J ++ [i])) (y := j :: (J ++ [i])) (by simp [hJ]) (by simp [hJ])
    rw [show q r * y ^ r * (y ^ s * c s) = q r * y ^ (r + s) * c s by
      simp only [pow_add, mul_assoc]]
    refine (e₃.mul_right (hc s)).trans ?_
    rw [mul_assoc]
    exact congr_mul_left (pow_mem_diagrams hy _) e₄

end squares

section braid

/-- The sum `Σ x ^ r * y ^ (l - 1 - r)` of the dots of two strands of colour `i` on either side of
`n` strands of colour `j`. -/
def dotDifference (n l : ℕ) (i j : I) : (quiver deg).DiagramAlgebra k :=
  ∑ r ∈ range l, dotAt k deg [] i (List.replicate n j ++ [i]) ^ r *
    dotAt k deg (i :: List.replicate n j) i [] ^ (l - 1 - r)

variable (hij : i ≠ j) (hd : ∀ e ∈ (Q i j).support, e 0 ≤ d)
  (hswap : MvPolynomial.rename (Equiv.swap 0 1) (Q i j) = Q j i)
include hij hd hswap

/-- The correction of the braid relation of the first three strands, in normal form. -/
lemma thickBraid_first (n : ℕ) (lam : PUnit.{1}) :
    (presentation deg Q).Congr lam (i :: j :: (List.replicate n j ++ [i]))
      (i :: j :: (List.replicate n j ++ [i]))
      ((quiver deg).whisker k [i, j] [] (thickUp k deg i j n) *
        (∑ r ∈ range (d + 1),
          (∑ a ∈ range r, dotAt k deg [] i (j :: i :: List.replicate n j) ^ a *
            dotAt k deg [i, j] i (List.replicate n j) ^ (r - 1 - a)) *
            (quiver deg).whisker k [i] (i :: List.replicate n j) (crossingCoeff deg Q i j r)) *
        (quiver deg).whisker k [i, j] [] (thickDown k deg i j n))
      (∑ r ∈ range (d + 1), ∑ s ∈ range (n * d + 1),
        (∑ a ∈ range r, dotAt k deg [] i (j :: (List.replicate n j ++ [i])) ^ a *
          dotAt k deg (i :: j :: List.replicate n j) i [] ^ (r - 1 - a)) *
          dotAt k deg (i :: j :: List.replicate n j) i [] ^ s *
          ((quiver deg).whisker k [i, j] [i] (thickCoeff deg Q i j d n s) *
            (quiver deg).whisker k [i] (List.replicate n j ++ [i]) (crossingCoeff deg Q i j r))) :=
              by
  set J := List.replicate n j with hJ
  set W := i :: j :: (J ++ [i]) with hW
  set x := dotAt k deg [] i (j :: (J ++ [i]))
  set y := dotAt k deg (i :: j :: J) i []
  set q := fun r => (quiver deg).whisker k [i] (J ++ [i]) (crossingCoeff deg Q i j r)
  set c := fun s => (quiver deg).whisker k [i, j] [i] (thickCoeff deg Q i j d n s)
  have hx : x ∈ (quiver deg).diagrams k W W := dotAt_mem rfl
  have hy : y ∈ (quiver deg).diagrams k W W := dotAt_mem rfl
  have hc : ∀ s, c s ∈ (quiver deg).diagrams k W W := fun s =>
    whisker_mem (thickCoeff_mem d n s) (by simp [W, hJ]) (by simp [W, hJ])
  have hq : ∀ r, q r ∈ (quiver deg).diagrams k W W := fun r =>
    whisker_mem (crossingCoeff_mem r) (by simp [W]) (by simp [W])
  set U := (quiver deg).whisker k [i, j] [] (thickUp k deg i j n)
  set V := (quiver deg).whisker k [i, j] [] (thickDown k deg i j n)
  set x' := dotAt k deg [i, j] i J
  have hU : U ∈ (quiver deg).diagrams k W (i :: j :: i :: J) :=
    whisker_mem (thickUp_mem n) (by simp [W, hJ]) (by simp [hJ])
  have hV : V ∈ (quiver deg).diagrams k (i :: j :: i :: J) W :=
    whisker_mem (thickDown_mem n) (by simp [hJ]) (by simp [W, hJ])
  simp only [mul_sum, sum_mul]
  refine Congr.finset_sum fun r _ => ?_
  rw [sum_comm]
  refine Congr.finset_sum fun a _ => ?_
  set w := i :: j :: i :: J
  set b := r - 1 - a
  have f₁ : (presentation deg Q).Congr lam W w
      (U * dotAt k deg [] i (j :: i :: J) ^ a) (x ^ a * U) := by
    simpa [U, x, W, w, hJ] using (congr_far (lam := lam) (Q := Q)
      (dotAt_pow_mem (deg := deg) (k := k) (l := []) (r := []) (i := i) rfl a)
      (thickUp_mem (k := k) (deg := deg) (i := i) (j := j) n) [] [j] []
      (x := W) (y := w) (by simp [W, hJ]) (by simp [w, hJ])).symm
  have f₂ := Congr.pow_slide (S := presentation deg Q) (lam := lam) hy
    (dotAt_mem (l := [i, j]) (r := J) rfl) (show (presentation deg Q).Congr lam W w
      (y * U) (U * x') by
      simpa [y, U, x', W, w, hJ] using congr_whisker (lam := lam) (dot_mul_thickUp hij n)
        [i, j] [] (x' := W) (y' := w) (by simp [W, hJ]) (by simp [w, hJ])) b
  have f₃ : (presentation deg Q).Congr lam W w
      (U * (quiver deg).whisker k [i] (i :: J) (crossingCoeff deg Q i j r)) (q r * U) := by
    simpa [U, q, W, w, hJ] using (congr_far (lam := lam) (Q := Q)
      (crossingCoeff_mem (deg := deg) (Q := Q) (i := i) (j := j) r)
      (thickUp_mem (k := k) (deg := deg) (i := i) (j := j) n) [i] [] []
      (x := W) (y := w) (by simp [W, hJ]) (by simp [w, hJ])).symm
  have m₁ : dotAt k deg [] i (j :: i :: J) ^ a ∈ (quiver deg).diagrams k w w :=
    dotAt_pow_mem (l := []) (r := j :: i :: J) rfl a
  have m₂ : x' ^ b ∈ (quiver deg).diagrams k w w := dotAt_pow_mem (l := [i, j]) (r := J) rfl b
  have m₃ : (quiver deg).whisker k [i] (i :: J) (crossingCoeff deg Q i j r) ∈ (quiver deg).diagrams
    k w w :=
    whisker_mem (crossingCoeff_mem r) (by simp [w]) (by simp [w])
  rw [← mul_assoc U, ← mul_assoc U]
  refine (((f₁.mul_right m₂).mul_right m₃).mul_right hV).trans ?_
  rw [mul_assoc (x ^ a)]
  refine (((congr_mul_left (pow_mem_diagrams hx a) f₂.symm).mul_right m₃).mul_right hV).trans ?_
  rw [show x ^ a * (y ^ b * U) * (quiver deg).whisker k [i] (i :: J) (crossingCoeff deg Q i j r) * V
    =
    x ^ a * y ^ b * (U * (quiver deg).whisker k [i] (i :: J) (crossingCoeff deg Q i j r)) * V by
      simp only [mul_assoc]]
  have mxy : x ^ a * y ^ b ∈ (quiver deg).diagrams k W W :=
    mul_mem_diagrams (pow_mem_diagrams hx a) (pow_mem_diagrams hy b)
  refine ((congr_mul_left mxy f₃).mul_right hV).trans ?_
  have f₄ := congr_whisker (lam := lam) (thickUp_mul_thickDown (deg := deg) hij hd hswap n) [i, j]
    []
    (x' := W) (y' := W) (by simp [W, hJ]) (by simp [W, hJ])
  simp only [map_mul, map_sum, map_pow, whisker_dotAt, whisker_whisker, List.append_nil,
    List.cons_append, List.nil_append] at f₄
  rw [show x ^ a * y ^ b * (q r * U) * V = x ^ a * y ^ b * q r * (U * V) by
    simp only [mul_assoc]]
  refine (congr_mul_left (mul_mem_diagrams mxy (hq r)) f₄).trans ?_
  rw [mul_sum]
  refine Congr.finset_sum fun s _ => ?_
  have f₅ : (presentation deg Q).Congr lam W W (q r * y ^ s) (y ^ s * q r) := by
    simpa [q, y, W, hJ] using congr_far (lam := lam) (Q := Q)
      (crossingCoeff_mem (deg := deg) (Q := Q) (i := i) (j := j) r)
      (dotAt_pow_mem (deg := deg) (k := k) (l := []) (r := []) (i := i) rfl s)
      [i] J [] (x := W) (y := W) (by simp [W]) (by simp [W])
  have f₆ : (presentation deg Q).Congr lam W W (q r * c s) (c s * q r) := by
    simpa [q, c, W, hJ] using congr_far (lam := lam) (Q := Q)
      (crossingCoeff_mem (deg := deg) (Q := Q) (i := i) (j := j) r)
      (thickCoeff_mem (deg := deg) (Q := Q) (i := i) (j := j) d n s) [i] [] [i]
      (x := W) (y := W) (by simp [W, hJ]) (by simp [W, hJ])
  rw [show x ^ a * y ^ b * q r * (y ^ s * c s) = x ^ a * y ^ b * (q r * y ^ s) * c s by
    simp only [mul_assoc]]
  refine (congr_mid mxy f₅ (hc s)).trans ?_
  rw [show x ^ a * y ^ b * (y ^ s * q r) * c s = x ^ a * y ^ b * y ^ s * (q r * c s) by
    simp only [mul_assoc]]
  exact congr_mul_left (mul_mem_diagrams mxy (pow_mem_diagrams hy s)) f₆

omit hswap in
/-- The difference for the other strands, carried across the first crossings, in normal form. -/
lemma thickBraid_rest (n : ℕ) (lam : PUnit.{1}) :
    (presentation deg Q).Congr lam (i :: j :: (List.replicate n j ++ [i]))
      (i :: j :: (List.replicate n j ++ [i]))
      (crossAt k deg [] i j (List.replicate n j ++ [i]) *
        (∑ s ∈ range (n * d + 1), (∑ a ∈ range s,
          dotAt k deg [j] i (List.replicate n j ++ [i]) ^ a *
            dotAt k deg (j :: i :: List.replicate n j) i [] ^ (s - 1 - a)) *
            (quiver deg).whisker k [j, i] [i] (thickCoeff deg Q i j d n s)) *
        crossAt k deg [] j i (List.replicate n j ++ [i]))
      (∑ r ∈ range (d + 1), ∑ s ∈ range (n * d + 1),
        dotAt k deg [] i (j :: (List.replicate n j ++ [i])) ^ r *
          (∑ a ∈ range s, dotAt k deg [] i (j :: (List.replicate n j ++ [i])) ^ a *
            dotAt k deg (i :: j :: List.replicate n j) i [] ^ (s - 1 - a)) *
          ((quiver deg).whisker k [i, j] [i] (thickCoeff deg Q i j d n s) *
            (quiver deg).whisker k [i] (List.replicate n j ++ [i]) (crossingCoeff deg Q i j r))) :=
              by
  set J := List.replicate n j with hJ
  set W := i :: j :: (J ++ [i]) with hW
  set x := dotAt k deg [] i (j :: (J ++ [i]))
  set y := dotAt k deg (i :: j :: J) i []
  set q := fun r => (quiver deg).whisker k [i] (J ++ [i]) (crossingCoeff deg Q i j r)
  set c := fun s => (quiver deg).whisker k [i, j] [i] (thickCoeff deg Q i j d n s)
  have hx : x ∈ (quiver deg).diagrams k W W := dotAt_mem rfl
  have hy : y ∈ (quiver deg).diagrams k W W := dotAt_mem rfl
  have hc : ∀ s, c s ∈ (quiver deg).diagrams k W W := fun s =>
    whisker_mem (thickCoeff_mem d n s) (by simp [W, hJ]) (by simp [W, hJ])
  have hq : ∀ r, q r ∈ (quiver deg).diagrams k W W := fun r =>
    whisker_mem (crossingCoeff_mem r) (by simp [W]) (by simp [W])
  set C₁ := crossAt k deg [] i j (J ++ [i])
  set C₂ := crossAt k deg [] j i (J ++ [i])
  have hC₂ : C₂ ∈ (quiver deg).diagrams k (j :: i :: (J ++ [i])) W := crossAt_mem rfl rfl
  have h₁ : (presentation deg Q).Congr lam W W (C₁ * C₂)
      (∑ r ∈ range (d + 1), x ^ r * q r) := by
    have h := congr_whisker (lam := lam) (fun mu =>
      Congr.of_relation_sub (Relation.crossSquare (deg := deg) (Q := Q) mu i j)) [] (J ++ [i])
      (x' := W) (y' := W) (by simp [W]) (by simp [W])
    simp only [map_mul, whisker_crossAt, KLR.map_evalPair, whisker_dotAt, List.nil_append,
      List.append_nil] at h
    rw [KLR.evalPair, sum_support_eq hd (fun r => dotAt k deg [] i ([j] ++ (J ++ [i])) ^ r)
      (fun s => dotAt k deg [i] j (J ++ [i]) ^ s)] at h
    simp only [x, q, whisker_crossingCoeff]
    exact h
  simp only [mul_sum, sum_mul]
  rw [sum_comm (s := range (d + 1))]
  refine Congr.finset_sum fun s _ => ?_
  rw [sum_comm]
  refine Congr.finset_sum fun a _ => ?_
  set b := s - 1 - a
  set v := j :: i :: (J ++ [i])
  have f₁ := Congr.pow_slide (S := presentation deg Q) (lam := lam) hx
    (dotAt_mem (l := [j]) (r := J ++ [i]) rfl) (show (presentation deg Q).Congr lam W v
      (x * C₁) (C₁ * dotAt k deg [j] i (J ++ [i])) by
      simpa [x, C₁, W, v] using congr_whisker (lam := lam) (fun mu =>
        Congr.of_relation_sub (Relation.dotSlideLeft (deg := deg) (Q := Q) mu hij)) []
        (J ++ [i]) (x' := W) (y' := v) (by simp [W]) (by simp [v])) a
  have f₂ : (presentation deg Q).Congr lam W v
      (C₁ * dotAt k deg (j :: i :: J) i [] ^ b) (y ^ b * C₁) := by
    simpa [C₁, y, W, v] using congr_far (lam := lam) (Q := Q)
      (crossAt_mem (deg := deg) (k := k) (l := []) (r := []) (i := i) (j := j) rfl rfl)
      (dotAt_pow_mem (deg := deg) (k := k) (l := []) (r := []) (i := i) rfl b)
      [] J [] (x := W) (y := v) (by simp [W]) (by simp [v])
  have f₃ : (presentation deg Q).Congr lam W v
      (C₁ * (quiver deg).whisker k [j, i] [i] (thickCoeff deg Q i j d n s)) (c s * C₁) := by
    simpa [C₁, c, W, v, hJ] using congr_far (lam := lam) (Q := Q)
      (crossAt_mem (deg := deg) (k := k) (l := []) (r := []) (i := i) (j := j) rfl rfl)
      (thickCoeff_mem (deg := deg) (Q := Q) (i := i) (j := j) d n s) [] [] [i]
      (x := W) (y := v) (by simp [W, hJ]) (by simp [v, hJ])
  have m₂ : dotAt k deg (j :: i :: J) i [] ^ b ∈ (quiver deg).diagrams k v v :=
    dotAt_pow_mem (l := j :: i :: J) (r := []) rfl b
  have m₃ : (quiver deg).whisker k [j, i] [i] (thickCoeff deg Q i j d n s) ∈ (quiver deg).diagrams k
    v v :=
    whisker_mem (thickCoeff_mem d n s) (by simp [v, hJ]) (by simp [v, hJ])
  rw [← mul_assoc C₁, ← mul_assoc C₁]
  refine (((f₁.symm.mul_right m₂).mul_right m₃).mul_right hC₂).trans ?_
  rw [mul_assoc (x ^ a)]
  refine (((congr_mul_left (pow_mem_diagrams hx a) f₂).mul_right m₃).mul_right hC₂).trans ?_
  rw [show x ^ a * (y ^ b * C₁) * (quiver deg).whisker k [j, i] [i] (thickCoeff deg Q i j d n s) *
    C₂ =
    x ^ a * y ^ b * (C₁ * (quiver deg).whisker k [j, i] [i] (thickCoeff deg Q i j d n s)) * C₂ by
      simp only [mul_assoc]]
  have mxy : x ^ a * y ^ b ∈ (quiver deg).diagrams k W W :=
    mul_mem_diagrams (pow_mem_diagrams hx a) (pow_mem_diagrams hy b)
  refine ((congr_mul_left mxy f₃).mul_right hC₂).trans ?_
  rw [show x ^ a * y ^ b * (c s * C₁) * C₂ = x ^ a * y ^ b * c s * (C₁ * C₂) by
    simp only [mul_assoc]]
  refine (congr_mul_left (mul_mem_diagrams mxy (hc s)) h₁).trans ?_
  rw [mul_sum]
  refine Congr.finset_sum fun r _ => ?_
  have f₄ : (presentation deg Q).Congr lam W W (c s * x ^ r) (x ^ r * c s) := by
    simpa [c, x, W, hJ] using (congr_far (lam := lam) (Q := Q)
      (dotAt_pow_mem (deg := deg) (k := k) (l := []) (r := []) (i := i) rfl r)
      (thickCoeff_mem (deg := deg) (Q := Q) (i := i) (j := j) d n s) [] [j] [i]
      (x := W) (y := W) (by simp [W, hJ]) (by simp [W, hJ])).symm
  have f₅ : (presentation deg Q).Congr lam W W (y ^ b * x ^ r) (x ^ r * y ^ b) := by
    simpa [x, y, W] using (congr_far (lam := lam) (Q := Q)
      (dotAt_pow_mem (deg := deg) (k := k) (l := []) (r := []) (i := i) rfl r)
      (dotAt_pow_mem (deg := deg) (k := k) (l := []) (r := []) (i := i) rfl b)
      [] (j :: J) [] (x := W) (y := W) (by simp [W]) (by simp [W])).symm
  rw [show x ^ a * y ^ b * c s * (x ^ r * q r) = x ^ a * y ^ b * (c s * x ^ r) * q r by
    simp only [mul_assoc]]
  refine (congr_mid mxy f₄ (hq r)).trans ?_
  rw [show x ^ a * y ^ b * (x ^ r * c s) * q r = x ^ a * (y ^ b * x ^ r) * (c s * q r) by
    simp only [mul_assoc]]
  refine (congr_mid (pow_mem_diagrams hx a) f₅ (mul_mem_diagrams (hc s) (hq r))).trans
    (Congr.of_eq ?_)
  rw [← mul_assoc (x ^ r), ← pow_add, ← mul_assoc (x ^ a), ← pow_add, Nat.add_comm a r]

/-- The braid moves of a strand across two strands separated by the bundle differ by the divided
difference of the double crossing. -/
theorem thickBraid : ∀ n (lam : PUnit.{1}),
    (presentation deg Q).Congr lam (i :: (List.replicate n j ++ [i]))
      (i :: (List.replicate n j ++ [i]))
      ((quiver deg).whisker k [] [i] (thickDown k deg i j n) * crossAt k deg (List.replicate n j) i
        i [] *
        (quiver deg).whisker k [] [i] (thickUp k deg i j n))
      ((quiver deg).whisker k [i] [] (thickUp k deg i j n) * crossAt k deg [] i i
        (List.replicate n j) *
          (quiver deg).whisker k [i] [] (thickDown k deg i j n) +
        ∑ l ∈ range (n * d + 1),
          dotDifference (deg := deg) n l i j * (quiver deg).whisker k [i] [i]
            (thickCoeff deg Q i j d n l))
  | 0, _ => Congr.of_eq (by simp [thickDown, thickUp, dotDifference])
  | n + 1, lam => by
    set J := List.replicate n j with hJ
    set W := i :: j :: (J ++ [i])
    set x := dotAt k deg [] i (j :: (J ++ [i]))
    set y := dotAt k deg (i :: j :: J) i []
    set q := fun r => (quiver deg).whisker k [i] (J ++ [i]) (crossingCoeff deg Q i j r)
    set c := fun s => (quiver deg).whisker k [i, j] [i] (thickCoeff deg Q i j d n s)
    set U := (quiver deg).whisker k [i, j] [] (thickUp k deg i j n)
    set V := (quiver deg).whisker k [i, j] [] (thickDown k deg i j n)
    set C₁ := crossAt k deg [] i j (J ++ [i])
    set C₂ := crossAt k deg [] j i (J ++ [i])
    have hx : x ∈ (quiver deg).diagrams k W W := dotAt_mem rfl
    have hy : y ∈ (quiver deg).diagrams k W W := dotAt_mem rfl
    have hc : ∀ s, c s ∈ (quiver deg).diagrams k W W := fun s =>
      whisker_mem (thickCoeff_mem d n s) (by simp [W, hJ]) (by simp [W, hJ])
    have hq : ∀ r, q r ∈ (quiver deg).diagrams k W W := fun r =>
      whisker_mem (crossingCoeff_mem r) (by simp [W]) (by simp [W])
    have hC₁ : C₁ ∈ (quiver deg).diagrams k W (j :: i :: (J ++ [i])) := crossAt_mem rfl rfl
    have hC₂ : C₂ ∈ (quiver deg).diagrams k (j :: i :: (J ++ [i])) W := crossAt_mem rfl rfl
    have hU : U ∈ (quiver deg).diagrams k W (i :: j :: i :: J) :=
      whisker_mem (thickUp_mem n) (by simp [W, hJ]) (by simp [hJ])
    have hV : V ∈ (quiver deg).diagrams k (i :: j :: i :: J) W :=
      whisker_mem (thickDown_mem n) (by simp [hJ]) (by simp [W, hJ])
    have h₀ := (thickBraid n lam).whisker [j] []
      (x := i :: (J ++ [i])) (y := i :: (J ++ [i]))
      |> fun h => (h : (presentation deg Q).Congr lam _ _ _ _)
    simp only [map_add, map_mul, map_sum, map_pow, dotDifference, whisker_dotAt, whisker_crossAt,
      whisker_whisker, List.append_nil, List.cons_append, List.nil_append] at h₀
    -- the braid relation of the first three strands
    set x' := dotAt k deg [i, j] i J
    set R := crossAt k deg [i] j i J * crossAt k deg [] i i (j :: J) * crossAt k deg [i] i j J
    set D : (quiver deg).DiagramAlgebra k := ∑ r ∈ range (d + 1),
      (∑ a ∈ range r, dotAt k deg [] i (j :: i :: J) ^ a * x' ^ (r - 1 - a)) *
        (quiver deg).whisker k [i] (i :: J) (crossingCoeff deg Q i j r)
    have h₂ : (presentation deg Q).Congr lam (i :: j :: i :: J) (i :: j :: i :: J)
        (crossAt k deg [] i j (i :: J) * crossAt k deg [j] i i J * crossAt k deg [] j i (i :: J))
        (R + D) := by
      have h := congr_whisker (lam := lam) (fun mu => (Congr.of_relation_sub
        (show Relation deg Q mu [i, j, i] [i, j, i]
          (crossAt k deg [] i j [i] * crossAt k deg [j] i i [] * crossAt k deg [] j i [i] -
            (crossAt k deg [i] j i [] * crossAt k deg [] i i [j] * crossAt k deg [i] i j [] +
              KLR.dividedDiff (Q i j) (dotAt k deg [] i [j, i]) (dotAt k deg [i] j [i])
                (dotAt k deg [i, j] i []))) by
          rw [← sub_sub]; exact Relation.braidDifference mu hij) :
        (presentation deg Q).Congr mu [i, j, i] [i, j, i] _ _)) [] J
        (x' := i :: j :: i :: J) (y' := i :: j :: i :: J) rfl rfl
      simp only [map_add, map_mul, whisker_crossAt, KLR.map_dividedDiff, whisker_dotAt,
        List.nil_append, List.cons_append] at h
      rw [KLR.dividedDiff, sum_support_eq hd
        (fun r => ∑ a ∈ range r, dotAt k deg [] i (j :: i :: J) ^ a *
          dotAt k deg [i, j] i J ^ (r - 1 - a))
        (fun s => dotAt k deg [i] j (i :: J) ^ s)] at h
      simp only [R, D, x', whisker_crossingCoeff]
      exact h
    have e₁ : (presentation deg Q).Congr lam W (j :: i :: i :: J)
        (C₁ * (quiver deg).whisker k [j, i] [] (thickUp k deg i j n))
          (U * crossAt k deg [] i j (i :: J)) := by
      simpa [C₁, U, W, hJ] using congr_far (lam := lam) (Q := Q)
        (crossAt_mem (deg := deg) (k := k) (l := []) (r := []) (i := i) (j := j) rfl rfl)
        (thickUp_mem (k := k) (deg := deg) (i := i) (j := j) n) [] [] []
        (x := W) (y := j :: i :: i :: J) (by simp [W, hJ]) (by simp [hJ])
    have e₂ : (presentation deg Q).Congr lam (j :: i :: i :: J) W
        ((quiver deg).whisker k [j, i] [] (thickDown k deg i j n) * C₂)
          (crossAt k deg [] j i (i :: J) * V) := by
      simpa [C₂, V, W, hJ] using (congr_far (lam := lam) (Q := Q)
        (crossAt_mem (deg := deg) (k := k) (l := []) (r := []) (i := j) (j := i) rfl rfl)
        (thickDown_mem (k := k) (deg := deg) (i := i) (j := j) n) [] [] []
        (x := j :: i :: i :: J) (y := W) (by simp [hJ]) (by simp [W, hJ])).symm
    refine (Congr.of_eq (show _ = C₁ *
      ((quiver deg).whisker k [j] [i] (thickDown k deg i j n) * crossAt k deg (j :: J) i i [] *
        (quiver deg).whisker k [j] [i] (thickUp k deg i j n)) * C₂ by
      simp [thickDown, thickUp, C₁, C₂, hJ, mul_assoc, List.replicate_succ, whisker_whisker])).trans
        ?_
    refine (congr_mid hC₁ h₀ hC₂).trans ?_
    rw [mul_add, add_mul]
    -- the first summand gives the other move and a correction
    have hmain : (presentation deg Q).Congr lam W W
        (C₁ * ((quiver deg).whisker k [j, i] [] (thickUp k deg i j n) * crossAt k deg [j] i i J *
          (quiver deg).whisker k [j, i] [] (thickDown k deg i j n)) * C₂) (U * R * V + U * D * V) :=
            by
      have hm : crossAt k deg [j] i i J ∈
          (quiver deg).diagrams k (j :: i :: i :: J) (j :: i :: i :: J) := crossAt_mem rfl rfl
      rw [show C₁ * ((quiver deg).whisker k [j, i] [] (thickUp k deg i j n) * crossAt k deg [j] i i
        J *
          (quiver deg).whisker k [j, i] [] (thickDown k deg i j n)) * C₂ =
        C₁ * (quiver deg).whisker k [j, i] [] (thickUp k deg i j n) * (crossAt k deg [j] i i J *
          ((quiver deg).whisker k [j, i] [] (thickDown k deg i j n) * C₂)) by simp only [mul_assoc]]
      refine (e₁.mul_right (mul_mem_diagrams hm (mul_mem_diagrams
        (whisker_mem (thickDown_mem n) (y' := j :: i :: (J ++ [i])) (by simp [hJ]) (by simp [hJ]))
        hC₂))).trans ?_
      have hUC : U * crossAt k deg [] i j (i :: J) ∈
          (quiver deg).diagrams k W (j :: i :: i :: J) :=
        mul_mem_diagrams hU (crossAt_mem (l := []) (r := i :: J) rfl rfl)
      refine (congr_mul_left hUC (congr_mul_left hm e₂)).trans ?_
      rw [show U * crossAt k deg [] i j (i :: J) * (crossAt k deg [j] i i J *
          (crossAt k deg [] j i (i :: J) * V)) = U * (crossAt k deg [] i j (i :: J) *
          crossAt k deg [j] i i J * crossAt k deg [] j i (i :: J)) * V by simp only [mul_assoc],
        ← add_mul, ← mul_add]
      exact congr_mid hU h₂ hV
    refine (Congr.add hmain (Congr.refl _)).trans ?_
    rw [add_assoc]
    refine Congr.add (Congr.of_eq ?_) ?_
    · simp [R, U, V, thickUp, thickDown, hJ, mul_assoc, List.replicate_succ, whisker_whisker]
    -- both corrections in normal form
    refine (Congr.add (thickBraid_first hij hd hswap n lam)
      (thickBraid_rest hij hd n lam)).trans (Congr.of_eq ?_)
    rw [sum_thickCoeff_succ, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    simp only [List.cons_append, List.nil_append, dotDifference, List.replicate_succ]
    rw [SerreChain.geomSum_add, add_mul]

end braid

section natural

variable (hij : i ≠ j)
include hij

/-- A crossing of two strands of colour `i` passes their moves across the bundle. -/
theorem thickUp_pair : ∀ n (lam : PUnit.{1}),
    (presentation deg Q).Congr lam (List.replicate n j ++ [i, i]) (i :: i :: List.replicate n j)
      (crossAt k deg (List.replicate n j) i i [] *
        ((quiver deg).whisker k [] [i] (thickUp k deg i j n) *
          (quiver deg).whisker k [i] [] (thickUp k deg i j n)))
      ((quiver deg).whisker k [] [i] (thickUp k deg i j n) *
          (quiver deg).whisker k [i] [] (thickUp k deg i j n) *
        crossAt k deg [] i i (List.replicate n j))
  | 0, _ => Congr.of_eq (by simp [thickUp])
  | n + 1, lam => by
    set J := List.replicate n j with hJ
    set V := j :: (J ++ [i, i]) with hV
    set P := (quiver deg).whisker k [j] [i] (thickUp k deg i j n) *
      (quiver deg).whisker k [j, i] [] (thickUp k deg i j n)
    set c₁ := crossAt k deg [] j i (i :: J)
    set c₂ := crossAt k deg [i] j i J
    have hP : P ∈ (quiver deg).diagrams k V (j :: i :: i :: J) :=
      mul_mem_diagrams (y := j :: i :: (J ++ [i]))
        (whisker_mem (thickUp_mem n) (by simp [V, hJ]) (by simp [hJ]))
        (whisker_mem (thickUp_mem n) (by simp [hJ]) (by simp [hJ]))
    have hc₁ : c₁ ∈ (quiver deg).diagrams k (j :: i :: i :: J) (i :: j :: i :: J) :=
      crossAt_mem (l := []) (r := i :: J) rfl rfl
    have hc₂ : c₂ ∈ (quiver deg).diagrams k (i :: j :: i :: J) (i :: i :: j :: J) :=
      crossAt_mem (l := [i]) (r := J) rfl rfl
    -- both moves, with the crossings of the first strand collected at the end
    have e₁ : (presentation deg Q).Congr lam V (i :: i :: j :: J)
        ((quiver deg).whisker k [] [i] (thickUp k deg i j (n + 1)) *
          (quiver deg).whisker k [i] [] (thickUp k deg i j (n + 1))) (P * (c₁ * c₂)) := by
      have e : (presentation deg Q).Congr lam (j :: i :: (J ++ [i])) (i :: j :: i :: J)
          (crossAt k deg [] j i (J ++ [i]) * (quiver deg).whisker k [i, j] [] (thickUp k deg i j n))
          ((quiver deg).whisker k [j, i] [] (thickUp k deg i j n) * c₁) := by
        simpa [c₁, hJ] using congr_far (lam := lam) (Q := Q)
          (crossAt_mem (deg := deg) (k := k) (l := []) (r := []) (i := j) (j := i) rfl rfl)
          (thickUp_mem (k := k) (deg := deg) (i := i) (j := j) n) [] [] []
          (x := j :: i :: (J ++ [i])) (y := i :: j :: i :: J) (by simp [hJ]) (by simp [hJ])
      have h := congr_mid (whisker_mem (u := [j]) (v := [i]) (x' := V)
        (y' := j :: i :: (J ++ [i])) (thickUp_mem (k := k) (deg := deg) (i := i) (j := j) n)
        (by simp [V, hJ]) (by simp [hJ])) e hc₂
      simp only [P, mul_assoc] at h ⊢
      refine (Congr.of_eq ?_).trans h
      simp [thickUp, c₂, hJ, mul_assoc, whisker_whisker]
    have e₂ : (presentation deg Q).Congr lam V (j :: i :: i :: J)
        (crossAt k deg (j :: J) i i [] * P) (P * crossAt k deg [j] i i J) := by
      have h := congr_whisker (lam := lam) (thickUp_pair n) [j] []
        (x' := V) (y' := j :: i :: i :: J) (by simp [V, hJ]) (by simp [hJ])
      simpa [P, hJ, whisker_whisker] using h
    have e₃ : (presentation deg Q).Congr lam (j :: i :: i :: J) (i :: i :: j :: J)
        (c₁ * c₂ * crossAt k deg [] i i (j :: J)) (crossAt k deg [j] i i J * c₁ * c₂) := by
      simpa [c₁, c₂] using congr_whisker (lam := lam) (fun mu => Congr.of_relation_sub
        (Relation.braid (deg := deg) (Q := Q) mu j i i fun h => absurd h hij.symm)) [] J
        (x' := j :: i :: i :: J) (y' := i :: i :: j :: J) rfl rfl
    simp only [List.replicate_succ, List.cons_append, ← hJ]
    have hi : crossAt k deg (j :: J) i i [] ∈ (quiver deg).diagrams k V V :=
      crossAt_mem (by simp [V]) (by simp [V])
    refine (congr_mul_left hi e₁).trans ?_
    rw [← mul_assoc]
    refine (e₂.mul_right (mul_mem_diagrams hc₁ hc₂)).trans ?_
    rw [mul_assoc, ← mul_assoc (crossAt k deg [j] i i J)]
    refine (congr_mul_left hP e₃.symm).trans ?_
    rw [← mul_assoc P]
    exact (e₁.mul_right (crossAt_mem (l := []) (r := j :: J) rfl rfl)).symm

omit hij in
variable (deg Q i j) in
/-- The endomorphisms of the bundle that pass a strand moving to the left. -/
def passingUp (n : ℕ) : Subring ((quiver deg).DiagramAlgebra k) where
  carrier := {a | a ∈ (quiver deg).diagrams k (List.replicate n j) (List.replicate n j) ∧
    ∀ lam, (presentation deg Q).Congr lam (List.replicate n j ++ [i]) (i :: List.replicate n j)
      ((quiver deg).whisker k [] [i] a * thickUp k deg i j n)
      (thickUp k deg i j n * (quiver deg).whisker k [i] [] a)}
  one_mem' := ⟨one_mem_diagrams _, fun _ => Congr.of_eq (by simp)⟩
  zero_mem' := ⟨zero_mem _, fun _ => Congr.of_eq (by simp)⟩
  add_mem' {a b} ha hb := ⟨add_mem ha.1 hb.1, fun lam => by
    simpa [add_mul, mul_add] using (ha.2 lam).add (hb.2 lam)⟩
  neg_mem' {a} ha := ⟨neg_mem ha.1, fun lam => by
    simpa using (ha.2 lam).smul (-1 : k)⟩
  mul_mem' {a b} ha hb := ⟨mul_mem_diagrams ha.1 hb.1, fun lam => by
    have h₁ := congr_mul_left (whisker_mem (u := []) (v := [i]) ha.1 rfl rfl) (hb.2 lam)
    have h₂ := (ha.2 lam).mul_right (whisker_mem (u := [i]) (v := []) hb.1 (by simp) (by simp) :
      (quiver deg).whisker k [i] [] b ∈
        (quiver deg).diagrams k (i :: List.replicate n j) (i :: List.replicate n j))
    simp only [mul_assoc, map_mul] at h₁ h₂ ⊢
    exact h₁.trans h₂⟩

omit hij in
/-- An endomorphism that passes still does with one more strand in front. -/
lemma whisker_mem_passingUp {n : ℕ} {a : (quiver deg).DiagramAlgebra k}
    (ha : a ∈ passingUp deg Q i j n) :
    (quiver deg).whisker k [j] [] a ∈ passingUp deg Q i j (n + 1) := by
  set J := List.replicate n j with hJ
  refine ⟨whisker_mem ha.1 (by simp [List.replicate_succ]) (by simp [List.replicate_succ]),
    fun lam => ?_⟩
  have e₁ : (presentation deg Q).Congr lam (j :: (J ++ [i])) (j :: i :: J)
      ((quiver deg).whisker k [j] [i] a * (quiver deg).whisker k [j] [] (thickUp k deg i j n))
      ((quiver deg).whisker k [j] [] (thickUp k deg i j n) *
        (quiver deg).whisker k [j, i] [] a) := by
    simpa [hJ, whisker_whisker] using congr_whisker (lam := lam) ha.2 [j] []
      (x' := j :: (J ++ [i])) (y' := j :: i :: J) (by simp [hJ]) (by simp [hJ])
  have e₂ : (presentation deg Q).Congr lam (j :: i :: J) (i :: j :: J)
      ((quiver deg).whisker k [j, i] [] a * crossAt k deg [] j i J)
      (crossAt k deg [] j i J * (quiver deg).whisker k [i, j] [] a) := by
    simpa [hJ] using (congr_far (lam := lam) (Q := Q)
      (crossAt_mem (deg := deg) (k := k) (l := []) (r := []) (i := j) (j := i) rfl rfl)
      ha.1 [] [] [] (x := j :: i :: J) (y := i :: j :: J) (by simp [hJ]) (by simp [hJ])).symm
  simp only [thickUp, whisker_whisker, List.replicate_succ, List.cons_append, List.nil_append,
    List.append_nil, ← hJ, ← mul_assoc]
  refine (e₁.mul_right (crossAt_mem (l := []) (r := J) rfl rfl)).trans ?_
  rw [mul_assoc, mul_assoc]
  exact congr_mul_left (whisker_mem (thickUp_mem n) (by simp [hJ]) (by simp [hJ])) e₂

/-- The dots of the bundle pass a strand moving to the left. -/
lemma dot_mem_passingUp : ∀ n p,
    (quiver deg).onStrands k j (dot j) 1 n p ∈ passingUp deg Q i j n
  | 0, p => by
    rw [onStrands, if_neg (by omega)]
    exact zero_mem _
  | n + 1, 0 => by
    set J := List.replicate n j with hJ
    have e₀ : (quiver deg).onStrands k j (dot j) 1 (n + 1) 0 = dotAt k deg [] j J := by
      simp [onStrands, dotAt, hJ]
    refine ⟨by rw [e₀]; exact dotAt_mem (by simp [hJ, List.replicate_succ]), fun lam => ?_⟩
    have e₁ : (presentation deg Q).Congr lam (j :: (J ++ [i])) (j :: i :: J)
        (dotAt k deg [] j (J ++ [i]) * (quiver deg).whisker k [j] [] (thickUp k deg i j n))
        ((quiver deg).whisker k [j] [] (thickUp k deg i j n) * dotAt k deg [] j (i :: J)) := by
      simpa [hJ] using congr_far (lam := lam) (Q := Q)
        (dotAt_mem (deg := deg) (k := k) (l := []) (r := []) (i := j) rfl)
        (thickUp_mem (k := k) (deg := deg) (i := i) (j := j) n) [] [] []
        (x := j :: (J ++ [i])) (y := j :: i :: J) (by simp [hJ]) (by simp [hJ])
    have e₂ : (presentation deg Q).Congr lam (j :: i :: J) (i :: j :: J)
        (dotAt k deg [] j (i :: J) * crossAt k deg [] j i J)
        (crossAt k deg [] j i J * dotAt k deg [i] j J) := by
      simpa using congr_whisker (lam := lam) (fun mu => Congr.of_relation_sub
        (Relation.dotSlideLeft (deg := deg) (Q := Q) mu hij.symm)) [] J
        (x' := j :: i :: J) (y' := i :: j :: J) rfl rfl
    rw [e₀]
    simp only [whisker_dotAt, List.append_nil, thickUp, ← hJ,
      List.replicate_succ, List.cons_append, ← mul_assoc]
    refine (e₁.mul_right (crossAt_mem (l := []) (r := J) rfl rfl)).trans ?_
    rw [mul_assoc, mul_assoc]
    exact congr_mul_left (whisker_mem (thickUp_mem n) (by simp [hJ]) (by simp [hJ])) e₂
  | n + 1, p + 1 => by
    have h := whisker_mem_passingUp (dot_mem_passingUp n p)
    have e := whisker_replicate_left (S := presentation deg Q) (l := j) (dot j) 1 1 n p
    rw [List.replicate_one, Nat.add_comm 1 n, Nat.add_comm 1 p] at e
    exact e ▸ h

omit hij in
/-- The crossings of the bundle pass a strand moving to the left. -/
lemma cross_mem_passingUp : ∀ n p,
    (quiver deg).onStrands k j (cross j j) 2 n p ∈ passingUp deg Q i j n
  | 0, p => by
    rw [onStrands, if_neg (by omega)]
    exact zero_mem _
  | 1, 0 => by
    rw [onStrands, if_neg (by omega)]
    exact zero_mem _
  | n + 2, 0 => by
    set J := List.replicate n j with hJ
    have e₀ : (quiver deg).onStrands k j (cross j j) 2 (n + 2) 0 = crossAt k deg [] j j J := by
      simp [onStrands, crossAt, hJ]
    have hm : crossAt k deg [] j j J ∈
        (quiver deg).diagrams k (List.replicate (n + 2) j) (List.replicate (n + 2) j) :=
      crossAt_mem (by simp [hJ, List.replicate_succ]) (by simp [hJ, List.replicate_succ])
    refine ⟨e₀.symm ▸ hm, fun lam => ?_⟩
    set c₁ := crossAt k deg [j] j i J
    set c₂ := crossAt k deg [] j i (j :: J)
    have e₁ : (presentation deg Q).Congr lam (j :: j :: (J ++ [i])) (j :: j :: i :: J)
        (crossAt k deg [] j j (J ++ [i]) * (quiver deg).whisker k [j, j] [] (thickUp k deg i j n))
        ((quiver deg).whisker k [j, j] [] (thickUp k deg i j n) *
          crossAt k deg [] j j (i :: J)) := by
      simpa [hJ] using congr_far (lam := lam) (Q := Q)
        (crossAt_mem (deg := deg) (k := k) (l := []) (r := []) (i := j) (j := j) rfl rfl)
        (thickUp_mem (k := k) (deg := deg) (i := i) (j := j) n) [] [] []
        (x := j :: j :: (J ++ [i])) (y := j :: j :: i :: J) (by simp [hJ]) (by simp [hJ])
    have e₂ : (presentation deg Q).Congr lam (j :: j :: i :: J) (i :: j :: j :: J)
        (crossAt k deg [] j j (i :: J) * c₁ * c₂) (c₁ * c₂ * crossAt k deg [i] j j J) := by
      simpa [c₁, c₂] using congr_whisker (lam := lam) (fun mu => Congr.of_relation_sub
        (Relation.braid (deg := deg) (Q := Q) mu j j i fun _ => rfl)) [] J
        (x' := j :: j :: i :: J) (y' := i :: j :: j :: J) rfl rfl
    have hc₁ : c₁ ∈ (quiver deg).diagrams k (j :: j :: i :: J) (j :: i :: j :: J) :=
      crossAt_mem (l := [j]) (r := J) rfl rfl
    have hc₂ : c₂ ∈ (quiver deg).diagrams k (j :: i :: j :: J) (i :: j :: j :: J) :=
      crossAt_mem (l := []) (r := j :: J) rfl rfl
    rw [e₀]
    simp only [whisker_crossAt, List.append_nil, List.nil_append, thickUp, map_mul,
      whisker_whisker, List.replicate_succ, List.cons_append, ← hJ]
    rw [mul_assoc _ (crossAt k deg [j] j i J), ← mul_assoc]
    refine (e₁.mul_right (mul_mem_diagrams hc₁ hc₂)).trans ?_
    rw [mul_assoc, ← mul_assoc (crossAt k deg [] j j (i :: J))]
    refine (congr_mul_left (whisker_mem (thickUp_mem n) (by simp [hJ]) (by simp [hJ])) e₂).trans
      (Congr.of_eq ?_)
    simp only [c₁, c₂, mul_assoc]
  | n + 1, p + 1 => by
    have h := whisker_mem_passingUp (cross_mem_passingUp n p)
    have e := whisker_replicate_left (S := presentation deg Q) (l := j) (cross j j) 2 1 n p
    rw [List.replicate_one, Nat.add_comm 1 n, Nat.add_comm 1 p] at e
    exact e ▸ h

/-- The idempotent of the divided power of the bundle passes a strand moving to the left. -/
lemma staircaseLongest_mem_passingUp (n : ℕ) :
    (quiver deg).staircaseLongest k j (dot j) (cross j j) n ∈ passingUp deg Q i j n := by
  let D : ℕ → passingUp deg Q i j n := fun p => ⟨_, dot_mem_passingUp hij n p⟩
  let T : ℕ → passingUp deg Q i j n := fun p => ⟨_, cross_mem_passingUp n p⟩
  have h := SetLike.coe_mem (staircase D n * longestWord T n)
  have e₁ := map_staircase (passingUp deg Q i j n).subtype D n
  have e₂ := map_longestWord (passingUp deg Q i j n).subtype T n
  rw [Subring.coe_mul] at h
  simp only [Subring.coe_subtype] at e₁ e₂
  rw [e₁, e₂] at h
  exact h

end natural

/-- The top coefficient of the bundle is a power of that of one strand. -/
lemma thickCoeff_top {t : k} (hd : ∀ e ∈ (Q i j).support, e 0 ≤ d)
    (htop : ∀ e ∈ (Q i j).support, e 0 = d → e = Finsupp.single 0 d)
    (ht : MvPolynomial.coeff (Finsupp.single 0 d) (Q i j) = t) :
    ∀ n, thickCoeff deg Q i j d n (n * d) = t ^ n • 1
  | 0 => by simp [thickCoeff]
  | n + 1 => by
    classical
    have hc : crossingCoeff deg Q i j d = t • 1 := by
      rw [crossingCoeff, sum_eq_single (Finsupp.single 0 d)
        (fun e he hne => absurd (htop e (mem_filter.1 he).1 (mem_filter.1 he).2) hne)
        fun hn => ?_]
      · rw [ht]; simp
      · rw [MvPolynomial.notMem_support_iff.1 fun h => hn (mem_filter.2 ⟨h, by simp⟩), zero_smul]
    rw [thickCoeff, sum_eq_single d (fun r hr hne => sum_eq_zero fun s hs => if_neg ?_)
      (fun hn => absurd (mem_range.2 d.lt_succ_self) hn),
      sum_eq_single (n * d) (fun s _ hne => if_neg ?_)
        (fun hn => absurd (mem_range.2 (Nat.lt_succ_self _)) hn),
      if_pos (by rw [Nat.succ_mul, Nat.add_comm]), thickCoeff_top hd htop ht n, hc, pow_succ]
    · simp [smul_smul, mul_comm]
    · rw [Nat.succ_mul]; omega
    · rw [mem_range] at hr hs; rw [Nat.succ_mul]; omega

end thick

end QuiverHecke

end Canon
