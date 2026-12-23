import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.DiagramSummand
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.StrandPowers

/-!
# Powers of two labels that commute

An invertible 2-arrow `p n → n p` of degree zero gives one `p ^ a n ^ b → n ^ b p ^ a`. An
endomorphism of adjacent strands passes it as soon as it passes the arrow for one strand on the
other side, and summands cut out by idempotents that pass it commute in the Grothendieck group.

## Main definitions

* `Canon.TwoPresentation.LabelSwap`: the invertible arrow, with its powers.
* `Canon.TwoPresentation.LabelSwap.leftPassing`, `rightPassing`: the endomorphisms that pass.

## Main statements

* `Canon.TwoPresentation.LabelSwap.mul_of_pathSummand_comm`: the summands commute.
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents

namespace Canon

universe w

namespace TwoPresentation

open GradedTwoQuiver

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]

/-- An invertible 2-arrow of degree zero from `p n` to `n p`. -/
structure LabelSwap (S : TwoPresentation.{w} k L X Γ) (p n : L) where
  /-- The arrow. -/
  hom : S.quiver.DiagramAlgebra k
  /-- Its inverse. -/
  inv : S.quiver.DiagramAlgebra k
  hom_mem : ∀ lam, hom ∈ S.quiver.homogeneousDiagrams k lam [p, n] [n, p] 0
  inv_mem : ∀ lam, inv ∈ S.quiver.homogeneousDiagrams k lam [n, p] [p, n] 0
  hom_inv : ∀ lam, S.Congr lam [p, n] [p, n] (hom * inv) 1
  inv_hom : ∀ lam, S.Congr lam [n, p] [n, p] (inv * hom) 1

variable {S : TwoPresentation.{w} k L X Γ} {lam mu nu : X}
  {a b c s t : S.quiver.DiagramAlgebra k} {x y z x' y' : List L}

lemma whisker_mem_degree_zero (ha : ∀ lam, a ∈ S.quiver.homogeneousDiagrams k lam x y 0)
    (u v : List L) (hx : u ++ x ++ v = x') (hy : u ++ y ++ v = y') :
    ∀ lam, S.quiver.whisker k u v a ∈ S.quiver.homogeneousDiagrams k lam x' y' 0 := fun _ =>
  hx ▸ hy ▸ whisker_mem_homogeneousDiagrams u v rfl (ha _)

lemma whisker_mem_diagrams_of_eq (ha : a ∈ S.quiver.diagrams k x y) (u v : List L)
    (hx : u ++ x ++ v = x') (hy : u ++ y ++ v = y') :
    S.quiver.whisker k u v a ∈ S.quiver.diagrams k x' y' :=
  hx ▸ hy ▸ whisker_mem_diagrams u v ha

lemma Congr.whisker_of_eq (h : ∀ lam, S.Congr lam x y a b) (u v : List L)
    (hx : u ++ x ++ v = x') (hy : u ++ y ++ v = y') :
    S.Congr lam x' y' (S.quiver.whisker k u v a) (S.quiver.whisker k u v b) :=
  hx ▸ hy ▸ (h _).whisker u v

/-- What slides through two arrows slides through their product. -/
lemma Congr.slide_comp (hs : s ∈ S.quiver.diagrams k x y)
    (ht : t ∈ S.quiver.diagrams k y z) (h₁ : S.Congr lam x y (a * s) (s * b))
    (h₂ : S.Congr lam y z (b * t) (t * c)) :
    S.Congr lam x z (a * (s * t)) (s * t * c) := by
  refine (Congr.of_eq (mul_assoc a s t).symm).trans ((h₁.mul_right ht).trans ?_)
  rw [mul_assoc, mul_assoc]
  exact Congr.mul_left hs h₂

/-- A product of invertible arrows is invertible. -/
lemma Congr.cancel_middle {s' t' : S.quiver.DiagramAlgebra k}
    (hs : s ∈ S.quiver.diagrams k x y) (hs' : s' ∈ S.quiver.diagrams k y x)
    (h₁ : S.Congr lam x x (s * s') 1) (h₂ : S.Congr lam y y (t * t') 1) :
    S.Congr lam x x (s * t * (t' * s')) 1 := by
  rw [show s * t * (t' * s') = s * (t * t') * s' by simp only [mul_assoc]]
  refine ((Congr.mul_left hs h₂).mul_right hs').trans ?_
  rwa [mul_one]

/-- Idempotents that correspond under an isomorphism cut out summands of one class. -/
lemma of_pathSummand_eq_of_conj {M N : S.ShiftedPath lam mu} {e : M ⟶ M} (he : e ≫ e = e)
    {f : N ⟶ N} (hf : f ≫ f = f) (u : M ⟶ N) (v : N ⟶ M) (huv : u ≫ v = 𝟙 M) (hvu : v ≫ u = 𝟙 N)
    (hcomm : e ≫ u = u ≫ f) :
    K0.of (pathSummand e he) = K0.of (pathSummand f hf) := by
  have hcomm' : f ≫ v = v ≫ e := by
    calc f ≫ v = v ≫ (u ≫ f) ≫ v := by simp [← Category.assoc, hvu]
      _ = v ≫ e := by rw [← hcomm, Category.assoc, huv, Category.comp_id]
  refine of_pathSummand_eq he hf (e ≫ u) (f ≫ v) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← Category.assoc, he]
  · rw [Category.assoc, ← hcomm, ← Category.assoc, he]
  · rw [← Category.assoc, hf]
  · rw [Category.assoc, ← hcomm', ← Category.assoc, hf]
  · rw [Category.assoc, ← Category.assoc u, ← hcomm, Category.assoc, huv, Category.comp_id, he]
  · rw [Category.assoc, ← Category.assoc v, ← hcomm', Category.assoc, hvu, Category.comp_id, hf]

/-- Two composites of summands have one class when an isomorphism of the composite paths carries
the idempotents of the one to those of the other. -/
lemma mul_of_pathSummand_eq_of_conj {mu' : X} {M₁ : S.ShiftedPath mu nu} {M₂ : S.ShiftedPath lam mu}
    {N₁ : S.ShiftedPath mu' nu} {N₂ : S.ShiftedPath lam mu'} {e₁ : M₁ ⟶ M₁} {e₂ : M₂ ⟶ M₂}
    {f₁ : N₁ ⟶ N₁} {f₂ : N₂ ⟶ N₂} (he₁ : e₁ ≫ e₁ = e₁) (he₂ : e₂ ≫ e₂ = e₂)
    (hf₁ : f₁ ≫ f₁ = f₁) (hf₂ : f₂ ≫ f₂ = f₂) (u : M₁.hcomp M₂ ⟶ N₁.hcomp N₂)
    (v : N₁.hcomp N₂ ⟶ M₁.hcomp M₂) (huv : u ≫ v = 𝟙 _) (hvu : v ≫ u = 𝟙 _)
    (hcomm : ShiftedPath.hcompHom e₁ e₂ ≫ u = u ≫ ShiftedPath.hcompHom f₁ f₂) :
    K0.mul S lam mu nu (K0.of (pathSummand e₁ he₁)) (K0.of (pathSummand e₂ he₂)) =
      K0.mul S lam mu' nu (K0.of (pathSummand f₁ hf₁)) (K0.of (pathSummand f₂ hf₂)) := by
  rw [K0.mul_of_of, K0.mul_of_of, of_hcomp_pathSummand, of_hcomp_pathSummand]
  exact of_pathSummand_eq_of_conj _ _ u v huv hvu hcomm

namespace LabelSwap

variable {p n : L} (σ : S.LabelSwap p n)

/-- The swap of one `p` with `b` letters `n`. -/
def single : ℕ → S.quiver.DiagramAlgebra k
  | 0 => 1
  | b + 1 => S.quiver.whisker k [] (List.replicate b n) σ.hom *
      S.quiver.whisker k [n] [] (single b)

/-- The inverse of `single`. -/
def singleInv : ℕ → S.quiver.DiagramAlgebra k
  | 0 => 1
  | b + 1 => S.quiver.whisker k [n] [] (singleInv b) *
      S.quiver.whisker k [] (List.replicate b n) σ.inv

/-- The swap of `a` letters `p` with `b` letters `n`. -/
def powers : ℕ → ℕ → S.quiver.DiagramAlgebra k
  | 0, _ => 1
  | a + 1, b => S.quiver.whisker k [p] [] (powers a b) *
      S.quiver.whisker k [] (List.replicate a p) (σ.single b)

/-- The inverse of `powers`. -/
def powersInv : ℕ → ℕ → S.quiver.DiagramAlgebra k
  | 0, _ => 1
  | a + 1, b => S.quiver.whisker k [] (List.replicate a p) (σ.singleInv b) *
      S.quiver.whisker k [p] [] (powersInv a b)

lemma single_mem : ∀ (b : ℕ) (lam : X), σ.single b ∈
    S.quiver.homogeneousDiagrams k lam (p :: List.replicate b n) (List.replicate b n ++ [p]) 0
  | 0, lam => one_mem_homogeneousDiagrams lam _
  | b + 1, lam => mul_mem_homogeneousDiagrams (y := n :: p :: List.replicate b n)
      (whisker_mem_degree_zero σ.hom_mem [] _ (by simp [List.replicate_succ]) (by simp) lam)
      (whisker_mem_degree_zero (single_mem b) [n] [] (by simp)
        (by simp [List.replicate_succ]) lam) (add_zero 0)

lemma singleInv_mem : ∀ (b : ℕ) (lam : X), σ.singleInv b ∈
    S.quiver.homogeneousDiagrams k lam (List.replicate b n ++ [p]) (p :: List.replicate b n) 0
  | 0, lam => one_mem_homogeneousDiagrams lam _
  | b + 1, lam => mul_mem_homogeneousDiagrams (y := n :: p :: List.replicate b n)
      (whisker_mem_degree_zero (singleInv_mem b) [n] [] (by simp [List.replicate_succ])
        (by simp) lam)
      (whisker_mem_degree_zero σ.inv_mem [] _ (by simp) (by simp [List.replicate_succ]) lam)
      (add_zero 0)

lemma powers_mem : ∀ (a b : ℕ) (lam : X), σ.powers a b ∈
    S.quiver.homogeneousDiagrams k lam (List.replicate a p ++ List.replicate b n)
        (List.replicate b n ++ List.replicate a p) 0
  | 0, b, lam => by
    simpa [powers] using one_mem_homogeneousDiagrams (k := k) lam (List.replicate b n)
  | a + 1, b, lam => mul_mem_homogeneousDiagrams
      (y := p :: List.replicate b n ++ List.replicate a p)
      (whisker_mem_degree_zero (powers_mem a b) [p] [] (by simp [List.replicate_succ])
        (by simp) lam)
      (whisker_mem_degree_zero (σ.single_mem b) [] _ (by simp)
        (by simp [List.replicate_succ]) lam) (add_zero 0)

lemma powersInv_mem : ∀ (a b : ℕ) (lam : X), σ.powersInv a b ∈
    S.quiver.homogeneousDiagrams k lam (List.replicate b n ++ List.replicate a p)
        (List.replicate a p ++ List.replicate b n) 0
  | 0, b, lam => by
    simpa [powersInv] using one_mem_homogeneousDiagrams (k := k) lam (List.replicate b n)
  | a + 1, b, lam => mul_mem_homogeneousDiagrams
      (y := p :: List.replicate b n ++ List.replicate a p)
      (whisker_mem_degree_zero (σ.singleInv_mem b) [] _ (by simp [List.replicate_succ])
        (by simp) lam)
      (whisker_mem_degree_zero (powersInv_mem a b) [p] [] (by simp)
        (by simp [List.replicate_succ]) lam) (add_zero 0)

lemma hom_diagrams : σ.hom ∈ S.quiver.diagrams k [p, n] [n, p] :=
  homogeneousDiagrams_le _ _ _ _ (σ.hom_mem 0)

lemma inv_diagrams : σ.inv ∈ S.quiver.diagrams k [n, p] [p, n] :=
  homogeneousDiagrams_le _ _ _ _ (σ.inv_mem 0)

lemma single_diagrams (b : ℕ) :
    σ.single b ∈ S.quiver.diagrams k (p :: List.replicate b n) (List.replicate b n ++ [p]) :=
  homogeneousDiagrams_le _ _ _ _ (σ.single_mem b 0)

lemma singleInv_diagrams (b : ℕ) :
    σ.singleInv b ∈ S.quiver.diagrams k (List.replicate b n ++ [p]) (p :: List.replicate b n) :=
  homogeneousDiagrams_le _ _ _ _ (σ.singleInv_mem b 0)

lemma powers_diagrams (a b : ℕ) :
    σ.powers a b ∈ S.quiver.diagrams k (List.replicate a p ++ List.replicate b n)
        (List.replicate b n ++ List.replicate a p) :=
  homogeneousDiagrams_le _ _ _ _ (σ.powers_mem a b 0)

lemma powersInv_diagrams (a b : ℕ) :
    σ.powersInv a b ∈ S.quiver.diagrams k (List.replicate b n ++ List.replicate a p)
        (List.replicate a p ++ List.replicate b n) :=
  homogeneousDiagrams_le _ _ _ _ (σ.powersInv_mem a b 0)

lemma single_mul_singleInv : ∀ (b : ℕ) (lam : X),
    S.Congr lam (p :: List.replicate b n) (p :: List.replicate b n)
      (σ.single b * σ.singleInv b) 1
  | 0, _ => Congr.of_eq (by simp [single, singleInv])
  | b + 1, lam => by
    refine Congr.cancel_middle (y := n :: p :: List.replicate b n) ?_ ?_ ?_ ?_
    · exact whisker_mem_diagrams_of_eq σ.hom_diagrams [] _ (by simp [List.replicate_succ]) rfl
    · exact whisker_mem_diagrams_of_eq σ.inv_diagrams [] _ rfl (by simp [List.replicate_succ])
    · simpa [map_mul] using Congr.whisker_of_eq (lam := lam) σ.hom_inv [] (List.replicate b n)
        (x' := p :: List.replicate (b + 1) n) (y' := p :: List.replicate (b + 1) n)
        (by simp [List.replicate_succ]) (by simp [List.replicate_succ])
    · simpa [map_mul] using Congr.whisker_of_eq (lam := lam) (single_mul_singleInv b) [n] []
        (x' := n :: p :: List.replicate b n) (y' := n :: p :: List.replicate b n)
        (by simp) (by simp)

lemma singleInv_mul_single : ∀ (b : ℕ) (lam : X),
    S.Congr lam (List.replicate b n ++ [p]) (List.replicate b n ++ [p])
      (σ.singleInv b * σ.single b) 1
  | 0, _ => Congr.of_eq (by simp [single, singleInv])
  | b + 1, lam => by
    refine Congr.cancel_middle (y := n :: p :: List.replicate b n) ?_ ?_ ?_ ?_
    · exact whisker_mem_diagrams_of_eq (σ.singleInv_diagrams b) [n] []
        (by simp [List.replicate_succ]) (by simp)
    · exact whisker_mem_diagrams_of_eq (σ.single_diagrams b) [n] []
        (by simp) (by simp [List.replicate_succ])
    · simpa [map_mul] using Congr.whisker_of_eq (lam := lam) (singleInv_mul_single b) [n] []
        (x' := List.replicate (b + 1) n ++ [p]) (y' := List.replicate (b + 1) n ++ [p])
        (by simp [List.replicate_succ]) (by simp [List.replicate_succ])
    · simpa [map_mul] using Congr.whisker_of_eq (lam := lam) σ.inv_hom [] (List.replicate b n)
        (x' := n :: p :: List.replicate b n) (y' := n :: p :: List.replicate b n) rfl rfl

lemma powers_mul_powersInv : ∀ (a b : ℕ) (lam : X),
    S.Congr lam (List.replicate a p ++ List.replicate b n)
        (List.replicate a p ++ List.replicate b n) (σ.powers a b * σ.powersInv a b) 1
  | 0, _, _ => Congr.of_eq (by simp [powers, powersInv])
  | a + 1, b, lam => by
    refine Congr.cancel_middle (y := p :: List.replicate b n ++ List.replicate a p) ?_ ?_ ?_ ?_
    · exact whisker_mem_diagrams_of_eq (σ.powers_diagrams a b) [p] []
        (by simp [List.replicate_succ]) (by simp)
    · exact whisker_mem_diagrams_of_eq (σ.powersInv_diagrams a b) [p] []
        (by simp) (by simp [List.replicate_succ])
    · simpa [map_mul] using Congr.whisker_of_eq (lam := lam) (powers_mul_powersInv a b) [p] []
        (x' := (List.replicate (a + 1) p ++ List.replicate b n)) (y' := (List.replicate
            (a + 1) p ++ List.replicate b n))
        (by simp [List.replicate_succ]) (by simp [List.replicate_succ])
    · simpa [map_mul] using Congr.whisker_of_eq (lam := lam) (σ.single_mul_singleInv b) []
        (List.replicate a p) (x' := p :: List.replicate b n ++ List.replicate a p)
        (y' := p :: List.replicate b n ++ List.replicate a p) rfl rfl

lemma powersInv_mul_powers : ∀ (a b : ℕ) (lam : X),
    S.Congr lam (List.replicate b n ++ List.replicate a p)
        (List.replicate b n ++ List.replicate a p) (σ.powersInv a b * σ.powers a b) 1
  | 0, _, _ => Congr.of_eq (by simp [powers, powersInv])
  | a + 1, b, lam => by
    refine Congr.cancel_middle (y := p :: List.replicate b n ++ List.replicate a p) ?_ ?_ ?_ ?_
    · exact whisker_mem_diagrams_of_eq (σ.singleInv_diagrams b) [] _
        (by simp [List.replicate_succ]) (by simp)
    · exact whisker_mem_diagrams_of_eq (σ.single_diagrams b) [] _
        (by simp) (by simp [List.replicate_succ])
    · simpa [map_mul] using Congr.whisker_of_eq (lam := lam) (σ.singleInv_mul_single b) []
        (List.replicate a p) (x' := (List.replicate b n ++ List.replicate (a + 1) p)) (y' :=
            (List.replicate b n ++ List.replicate (a + 1) p))
        (by simp [List.replicate_succ]) (by simp [List.replicate_succ])
    · simpa [map_mul] using Congr.whisker_of_eq (lam := lam) (powersInv_mul_powers a b) [p] []
        (x' := p :: List.replicate b n ++ List.replicate a p)
        (y' := p :: List.replicate b n ++ List.replicate a p) (by simp) (by simp)

/-- No letters `n` to pass. -/
lemma powers_zero_right : ∀ a, σ.powers a 0 = 1
  | 0 => rfl
  | a + 1 => by simp [powers, single, powers_zero_right a]

/-- The swap of `a₁ + a₂` letters `p`, the last `a₂` first. -/
lemma powers_add_left (a₂ b : ℕ) : ∀ a₁, σ.powers (a₁ + a₂) b =
    S.quiver.whisker k (List.replicate a₁ p) [] (σ.powers a₂ b) *
      S.quiver.whisker k [] (List.replicate a₂ p) (σ.powers a₁ b)
  | 0 => by simp [powers]
  | a₁ + 1 => by
    rw [show a₁ + 1 + a₂ = a₁ + a₂ + 1 by omega, powers, powers_add_left a₂ b a₁, powers,
      map_mul, map_mul, ← mul_assoc]
    simp [whisker_whisker, List.replicate_succ, List.replicate_append_replicate]

/-- The swap with `b + 1` letters `n`, the first one first. -/
lemma powers_succ_right (b : ℕ) : ∀ (a : ℕ) (lam : X),
    S.Congr lam (List.replicate a p ++ List.replicate (b + 1) n) (List.replicate
        (b + 1) n ++ List.replicate a p) (σ.powers a (b + 1))
      (S.quiver.whisker k [] (List.replicate b n) (σ.powers a 1) *
        S.quiver.whisker k [n] [] (σ.powers a b))
  | 0, _ => Congr.of_eq (by simp [powers])
  | a + 1, lam => by
    set J := List.replicate b n
    set P := List.replicate a p
    set A := S.quiver.whisker k [p] J (σ.powers a 1)
    set B := S.quiver.whisker k [p, n] [] (σ.powers a b)
    set B' := S.quiver.whisker k [n, p] [] (σ.powers a b)
    set T := S.quiver.whisker k [] (J ++ P) σ.hom
    set T' := S.quiver.whisker k [] (P ++ J) σ.hom
    set U := S.quiver.whisker k [n] P (σ.single b)
    have hA : A ∈ S.quiver.diagrams k (p :: (P ++ n :: J)) (p :: n :: (P ++ J)) :=
      whisker_mem_diagrams_of_eq (σ.powers_diagrams a 1) [p] J (by simp [P]) (by simp [P])
    have hU : U ∈ S.quiver.diagrams k (n :: p :: (J ++ P)) (n :: (J ++ (p :: P))) :=
      whisker_mem_diagrams_of_eq (σ.single_diagrams b) [n] P (by simp [J]) (by simp [J])
    have hs : S.Congr lam (p :: n :: (P ++ J)) (n :: p :: (J ++ P)) (B * T) (T' * B') := by
      simpa [T, T', B, B'] using (slide (S := S) (lam := lam) (u := []) (m := []) (v := [])
        σ.hom_diagrams (σ.powers_diagrams a b)).symm
    have hIH : S.Congr lam (p :: (P ++ n :: J)) (p :: n :: (J ++ P))
        (S.quiver.whisker k [p] [] (σ.powers a (b + 1))) (A * B) := by
      simpa [A, B, map_mul, whisker_whisker] using Congr.whisker_of_eq (lam := lam)
        (powers_succ_right b a) [p] [] (x' := p :: (P ++ n :: J)) (y' := p :: n :: (J ++ P))
        (by simp [P, J, List.replicate_succ]) (by simp [P, J, List.replicate_succ])
    have hTU : T * U ∈ S.quiver.diagrams k (p :: n :: (J ++ P)) (n :: (J ++ (p :: P))) :=
      mul_mem_diagrams (y := n :: p :: (J ++ P))
        (whisker_mem_diagrams_of_eq σ.hom_diagrams [] _ rfl rfl) hU
    have e₁ : σ.powers (a + 1) (b + 1) =
        S.quiver.whisker k [p] [] (σ.powers a (b + 1)) * (T * U) := by
      simp [powers, single, map_mul, whisker_whisker, T, U, J, P]
    have e₂ : S.quiver.whisker k [] J (σ.powers (a + 1) 1) *
        S.quiver.whisker k [n] [] (σ.powers (a + 1) b) = A * T' * (B' * U) := by
      simp [powers, single, map_mul, whisker_whisker, A, T', B', U, P]
    have hfin : S.Congr lam (p :: (P ++ n :: J)) (n :: (J ++ (p :: P))) (A * B * (T * U))
        (A * T' * (B' * U)) := by
      simpa only [mul_assoc] using Congr.mul_left hA (hs.mul_right hU)
    rw [e₁, e₂]
    simpa [List.replicate_succ, J, P] using (hIH.mul_right hTU).trans hfin

/-- The swap with `b₁ + b₂` letters `n`, the first `b₁` first. -/
lemma powers_add_right (a b₂ : ℕ) : ∀ (b₁ : ℕ) (lam : X),
    S.Congr lam (List.replicate a p ++ List.replicate (b₁ + b₂) n) (List.replicate
        (b₁ + b₂) n ++ List.replicate a p) (σ.powers a (b₁ + b₂))
      (S.quiver.whisker k [] (List.replicate b₂ n) (σ.powers a b₁) *
        S.quiver.whisker k (List.replicate b₁ n) [] (σ.powers a b₂))
  | 0, _ => Congr.of_eq (by simp [powers_zero_right])
  | b₁ + 1, lam => by
    rw [show b₁ + 1 + b₂ = b₁ + b₂ + 1 by omega]
    refine (σ.powers_succ_right (b₁ + b₂) a lam).trans ?_
    set K := List.replicate b₂ n
    set J := List.replicate b₁ n
    set P := List.replicate a p
    have hA : S.quiver.whisker k [] (J ++ K) (σ.powers a 1) ∈
        S.quiver.diagrams k (P ++ n :: (J ++ K)) (n :: (P ++ (J ++ K))) :=
      whisker_mem_diagrams_of_eq (σ.powers_diagrams a 1) [] _ (by simp [P]) (by simp [P])
    have hC : S.quiver.whisker k (n :: J) [] (σ.powers a b₂) ∈
        S.quiver.diagrams k (n :: (J ++ (P ++ K))) (n :: (J ++ (K ++ P))) :=
      whisker_mem_diagrams_of_eq (σ.powers_diagrams a b₂) _ [] (by simp [P, K]) (by simp [P, K])
    have h₁ := Congr.whisker_of_eq (lam := lam) (powers_add_right a b₂ b₁) [n] []
      (x' := n :: (P ++ (J ++ K))) (y' := n :: (J ++ (K ++ P)))
      (by simp [P, J, K, List.replicate_append_replicate])
      (by simp [P, J, K, ← List.replicate_append_replicate])
    have h₂ := Congr.whisker_of_eq (lam := lam) (σ.powers_succ_right b₁ a) [] K
      (x' := P ++ n :: (J ++ K)) (y' := n :: (J ++ (P ++ K)))
      (by simp [P, J, K, List.replicate_succ]) (by simp [P, J, K, List.replicate_succ])
    rw [map_mul] at h₁ h₂
    simp only [whisker_whisker, List.nil_append, List.append_nil, List.singleton_append] at h₁ h₂
    rw [← List.replicate_append_replicate (n := b₁) (m := b₂)]
    have hfin := (Congr.mul_left hA h₁).trans
      ((Congr.of_eq (mul_assoc _ _ _).symm).trans (h₂.symm.mul_right hC))
    simpa [List.replicate_succ, ← List.replicate_append_replicate, P, J, K]
      using hfin

/-- The endomorphisms of `p ^ a` that pass the swap with `n ^ b`. -/
def leftPassing (a b : ℕ) : Subring (S.quiver.DiagramAlgebra k) where
  carrier := {x | x ∈ S.quiver.diagrams k (List.replicate a p) (List.replicate a p) ∧
    ∀ lam, S.Congr lam (List.replicate a p ++ List.replicate b n)
        (List.replicate b n ++ List.replicate a p)
      (S.quiver.whisker k [] (List.replicate b n) x * σ.powers a b)
      (σ.powers a b * S.quiver.whisker k (List.replicate b n) [] x)}
  one_mem' := ⟨one_mem_diagrams _, fun _ => Congr.of_eq (by simp)⟩
  zero_mem' := ⟨zero_mem _, fun _ => Congr.of_eq (by simp)⟩
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, fun lam => by
    simpa [add_mul, mul_add] using (hx.2 lam).add (hy.2 lam)⟩
  neg_mem' hx := ⟨neg_mem hx.1, fun lam => by
    simpa using (Congr.of_eq (rfl : (0 : S.quiver.DiagramAlgebra k) = 0)).sub (hx.2 lam)⟩
  mul_mem' {x y} hx hy := ⟨mul_mem_diagrams hx.1 hy.1, fun lam => by
    rw [map_mul, map_mul, mul_assoc]
    refine (Congr.mul_left ?_ (hy.2 lam)).trans ?_
    · exact whisker_mem_diagrams_of_eq hx.1 [] _ rfl rfl
    rw [← mul_assoc, ← mul_assoc]
    exact (hx.2 lam).mul_right (whisker_mem_diagrams_of_eq hy.1 _ [] (by simp) (by simp))⟩

/-- The endomorphisms of `n ^ b` that pass the swap with `p ^ a`. -/
def rightPassing (a b : ℕ) : Subring (S.quiver.DiagramAlgebra k) where
  carrier := {x | x ∈ S.quiver.diagrams k (List.replicate b n) (List.replicate b n) ∧
    ∀ lam, S.Congr lam (List.replicate a p ++ List.replicate b n)
        (List.replicate b n ++ List.replicate a p)
      (S.quiver.whisker k (List.replicate a p) [] x * σ.powers a b)
      (σ.powers a b * S.quiver.whisker k [] (List.replicate a p) x)}
  one_mem' := ⟨one_mem_diagrams _, fun _ => Congr.of_eq (by simp)⟩
  zero_mem' := ⟨zero_mem _, fun _ => Congr.of_eq (by simp)⟩
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, fun lam => by
    simpa [add_mul, mul_add] using (hx.2 lam).add (hy.2 lam)⟩
  neg_mem' hx := ⟨neg_mem hx.1, fun lam => by
    simpa using (Congr.of_eq (rfl : (0 : S.quiver.DiagramAlgebra k) = 0)).sub (hx.2 lam)⟩
  mul_mem' {x y} hx hy := ⟨mul_mem_diagrams hx.1 hy.1, fun lam => by
    rw [map_mul, map_mul, mul_assoc]
    refine (Congr.mul_left ?_ (hy.2 lam)).trans ?_
    · exact whisker_mem_diagrams_of_eq hx.1 _ [] (by simp) (by simp)
    rw [← mul_assoc, ← mul_assoc]
    exact (hx.2 lam).mul_right (whisker_mem_diagrams_of_eq hy.1 [] _ rfl rfl)⟩

variable {g : S.quiver.DiagramAlgebra k}

/-- Passing one strand, an endomorphism passes every number of them. -/
lemma mem_leftPassing_of_one {c : ℕ} (hg : g ∈ σ.leftPassing c 1) :
    ∀ b, g ∈ σ.leftPassing c b := by
  intro b
  refine ⟨hg.1, ?_⟩
  induction b with
  | zero => exact fun lam => Congr.of_eq (by simp [powers_zero_right])
  | succ b ih =>
    intro lam
    set J := List.replicate b n
    set P := List.replicate c p
    have hA : S.quiver.whisker k [] J (σ.powers c 1) ∈
        S.quiver.diagrams k (P ++ n :: J) (n :: (P ++ J)) :=
      whisker_mem_diagrams_of_eq (σ.powers_diagrams c 1) [] _ (by simp [P]) (by simp [P])
    have hB : S.quiver.whisker k [n] [] (σ.powers c b) ∈
        S.quiver.diagrams k (n :: (P ++ J)) (n :: (J ++ P)) :=
      whisker_mem_diagrams_of_eq (σ.powers_diagrams c b) [n] [] (by simp [P, J])
        (by simp [P, J])
    have h₁ := Congr.whisker_of_eq (lam := lam) hg.2 [] J (x' := P ++ n :: J)
      (y' := n :: (P ++ J)) (by simp [P]) (by simp [P])
    have h₂ := Congr.whisker_of_eq (lam := lam) ih [n] [] (x' := n :: (P ++ J))
      (y' := n :: (J ++ P)) (by simp [P, J]) (by simp [P, J])
    simp only [map_mul, whisker_whisker, List.nil_append, List.append_nil,
      List.singleton_append, List.replicate_one] at h₁ h₂
    have h := Congr.slide_comp hA hB h₁ h₂
    have hC := σ.powers_succ_right b c lam
    have hL : S.quiver.whisker k [] (n :: J) g ∈
        S.quiver.diagrams k (P ++ n :: J) (P ++ n :: J) :=
      whisker_mem_diagrams_of_eq hg.1 [] _ rfl rfl
    have hR : S.quiver.whisker k (n :: J) [] g ∈
        S.quiver.diagrams k (n :: (J ++ P)) (n :: (J ++ P)) :=
      whisker_mem_diagrams_of_eq hg.1 _ [] (by simp [P]) (by simp [P])
    simp only [List.replicate_succ, List.cons_append] at hC ⊢
    exact (Congr.mul_left hL hC).trans (h.trans (hC.symm.mul_right hR))

/-- Passing one strand, an endomorphism passes every number of them. -/
lemma mem_rightPassing_of_one {c : ℕ} (hg : g ∈ σ.rightPassing 1 c) :
    ∀ a, g ∈ σ.rightPassing a c := by
  intro a
  refine ⟨hg.1, ?_⟩
  induction a with
  | zero => exact fun lam => Congr.of_eq (by simp [powers])
  | succ a ih =>
    intro lam
    set J := List.replicate c n
    set P := List.replicate a p
    have hA : S.quiver.whisker k [p] [] (σ.powers a c) ∈
        S.quiver.diagrams k (p :: (P ++ J)) (p :: (J ++ P)) :=
      whisker_mem_diagrams_of_eq (σ.powers_diagrams a c) [p] [] (by simp [P, J])
        (by simp [P, J])
    have hB : S.quiver.whisker k [] P (σ.single c) ∈
        S.quiver.diagrams k (p :: (J ++ P)) (J ++ p :: P) :=
      whisker_mem_diagrams_of_eq (σ.single_diagrams c) [] P (by simp [J]) (by simp [J])
    have h₁ := Congr.whisker_of_eq (lam := lam) ih [p] [] (x' := p :: (P ++ J))
      (y' := p :: (J ++ P)) (by simp [P, J]) (by simp [P, J])
    have h₂ := Congr.whisker_of_eq (lam := lam) hg.2 [] P (x' := p :: (J ++ P))
      (y' := J ++ p :: P) (by simp [J]) (by simp [J])
    simp only [powers, map_mul, map_one, one_mul, whisker_whisker, List.replicate_zero,
      List.nil_append, List.append_nil, List.singleton_append, List.replicate_one] at h₁ h₂
    simpa [powers, List.replicate_succ, P, J] using
      Congr.slide_comp hA hB h₁ h₂

/-- An endomorphism of adjacent letters `p` that passes does so among more of them. -/
lemma whisker_mem_leftPassing {c b : ℕ} (hg : g ∈ σ.leftPassing c b) (u v : ℕ) :
    S.quiver.whisker k (List.replicate u p) (List.replicate v p) g ∈
      σ.leftPassing (u + (c + v)) b := by
  set U := List.replicate u p
  set P := List.replicate c p
  set V := List.replicate v p
  set J := List.replicate b n
  have hm : List.replicate (u + (c + v)) p = U ++ (P ++ V) := by
    simp [U, P, V, List.replicate_append_replicate]
  refine ⟨hm ▸ whisker_mem_diagrams_of_eq hg.1 U V (by simp [P]) (by simp [P]), fun lam => ?_⟩
  set t₁ := S.quiver.whisker k (U ++ P) [] (σ.powers v b)
  set t₂ := S.quiver.whisker k U V (σ.powers c b)
  set t₃ := S.quiver.whisker k [] (P ++ V) (σ.powers u b)
  have ht₁ : t₁ ∈ S.quiver.diagrams k (U ++ (P ++ (V ++ J))) (U ++ (P ++ (J ++ V))) :=
    whisker_mem_diagrams_of_eq (σ.powers_diagrams v b) _ [] (by simp [V, J]) (by simp [V, J])
  have ht₂ : t₂ ∈ S.quiver.diagrams k (U ++ (P ++ (J ++ V))) (U ++ (J ++ (P ++ V))) :=
    whisker_mem_diagrams_of_eq (σ.powers_diagrams c b) U V (by simp [P, J]) (by simp [P, J])
  have ht₃ : t₃ ∈ S.quiver.diagrams k (U ++ (J ++ (P ++ V))) (J ++ (U ++ (P ++ V))) :=
    whisker_mem_diagrams_of_eq (σ.powers_diagrams u b) [] _ (by simp [U, J]) (by simp [U, J])
  have h₁ : S.Congr lam (U ++ (P ++ (V ++ J))) (U ++ (P ++ (J ++ V)))
      (S.quiver.whisker k U (V ++ J) g * t₁) (t₁ * S.quiver.whisker k U (J ++ V) g) := by
    simpa [t₁, V, J] using slide (S := S) (lam := lam) (u := U) (m := []) (v := []) hg.1
      (σ.powers_diagrams v b)
  have h₂ : S.Congr lam (U ++ (P ++ (J ++ V))) (U ++ (J ++ (P ++ V)))
      (S.quiver.whisker k U (J ++ V) g * t₂) (t₂ * S.quiver.whisker k (U ++ J) V g) := by
    have := Congr.whisker_of_eq (lam := lam) hg.2 U V (x' := U ++ (P ++ (J ++ V)))
      (y' := U ++ (J ++ (P ++ V))) (by simp [P, J]) (by simp [P, J])
    simpa [t₂, map_mul, whisker_whisker, J] using this
  have h₃ : S.Congr lam (U ++ (J ++ (P ++ V))) (J ++ (U ++ (P ++ V)))
      (S.quiver.whisker k (U ++ J) V g * t₃) (t₃ * S.quiver.whisker k (J ++ U) V g) := by
    simpa [t₃, P, U, J, -List.replicate_append_replicate] using (slide (S := S) (lam := lam)
        (u := []) (m := []) (v := V)
      (σ.powers_diagrams u b) hg.1).symm
  have h := Congr.slide_comp (mul_mem_diagrams ht₁ ht₂) ht₃ (Congr.slide_comp ht₁ ht₂ h₁ h₂) h₃
  have e : σ.powers (u + (c + v)) b = t₁ * t₂ * t₃ := by
    simp [powers_add_left, map_mul, whisker_whisker, mul_assoc, t₁, t₂, t₃, U, P, V,
      List.replicate_append_replicate]
  rw [e]
  simpa [hm, whisker_whisker, J] using h

/-- An endomorphism of adjacent letters `n` that passes does so among more of them. -/
lemma whisker_mem_rightPassing {a c : ℕ} (hg : g ∈ σ.rightPassing a c) (u v : ℕ) :
    S.quiver.whisker k (List.replicate u n) (List.replicate v n) g ∈
      σ.rightPassing a (u + (c + v)) := by
  set U := List.replicate u n
  set Q := List.replicate c n
  set V := List.replicate v n
  set P := List.replicate a p
  have hm : List.replicate (u + (c + v)) n = U ++ (Q ++ V) := by
    simp [U, Q, V, List.replicate_append_replicate]
  refine ⟨hm ▸ whisker_mem_diagrams_of_eq hg.1 U V (by simp [Q]) (by simp [Q]), fun lam => ?_⟩
  set t₁ := S.quiver.whisker k [] (Q ++ V) (σ.powers a u)
  set t₂ := S.quiver.whisker k U V (σ.powers a c)
  set t₃ := S.quiver.whisker k (U ++ Q) [] (σ.powers a v)
  have ht₁ : t₁ ∈ S.quiver.diagrams k (P ++ (U ++ (Q ++ V))) (U ++ (P ++ (Q ++ V))) :=
    whisker_mem_diagrams_of_eq (σ.powers_diagrams a u) [] _ (by simp [P, U]) (by simp [P, U])
  have ht₂ : t₂ ∈ S.quiver.diagrams k (U ++ (P ++ (Q ++ V))) (U ++ (Q ++ (P ++ V))) :=
    whisker_mem_diagrams_of_eq (σ.powers_diagrams a c) U V (by simp [P, Q]) (by simp [P, Q])
  have ht₃ : t₃ ∈ S.quiver.diagrams k (U ++ (Q ++ (P ++ V))) (U ++ (Q ++ (V ++ P))) :=
    whisker_mem_diagrams_of_eq (σ.powers_diagrams a v) _ [] (by simp [P, V]) (by simp [P, V])
  have h₁ : S.Congr lam (P ++ (U ++ (Q ++ V))) (U ++ (P ++ (Q ++ V)))
      (S.quiver.whisker k (P ++ U) V g * t₁) (t₁ * S.quiver.whisker k (U ++ P) V g) := by
    simpa [t₁, P, U, Q, -List.replicate_append_replicate] using (slide (S := S) (lam := lam)
        (u := []) (m := []) (v := V)
      (σ.powers_diagrams a u) hg.1).symm
  have h₂ : S.Congr lam (U ++ (P ++ (Q ++ V))) (U ++ (Q ++ (P ++ V)))
      (S.quiver.whisker k (U ++ P) V g * t₂) (t₂ * S.quiver.whisker k U (P ++ V) g) := by
    have := Congr.whisker_of_eq (lam := lam) hg.2 U V (x' := U ++ (P ++ (Q ++ V)))
      (y' := U ++ (Q ++ (P ++ V))) (by simp [P, Q]) (by simp [P, Q])
    simpa [t₂, map_mul, whisker_whisker, P] using this
  have h₃ : S.Congr lam (U ++ (Q ++ (P ++ V))) (U ++ (Q ++ (V ++ P)))
      (S.quiver.whisker k U (P ++ V) g * t₃) (t₃ * S.quiver.whisker k U (V ++ P) g) := by
    simpa [t₃, P, V] using slide (S := S) (lam := lam) (u := U) (m := []) (v := []) hg.1
      (σ.powers_diagrams a v)
  have h := Congr.slide_comp (mul_mem_diagrams ht₁ ht₂) ht₃ (Congr.slide_comp ht₁ ht₂ h₁ h₂) h₃
  have hE : S.Congr lam (P ++ (U ++ (Q ++ V))) (U ++ (Q ++ (V ++ P)))
      (σ.powers a (u + (c + v))) (t₁ * t₂ * t₃) := by
    have e₁ := σ.powers_add_right a (c + v) u lam
    have e₂ := Congr.whisker_of_eq (lam := lam) (σ.powers_add_right a v c) U []
      (x' := U ++ (P ++ (Q ++ V))) (y' := U ++ (Q ++ (V ++ P)))
      (by simp [P, Q, V, List.replicate_append_replicate])
      (by simp [P, Q, V, ← List.replicate_append_replicate])
    simp only [hm, ← List.replicate_append_replicate (n := c) (m := v),
      List.append_assoc] at e₁
    refine e₁.trans ?_
    have e₃ := Congr.mul_left ht₁ e₂
    simpa [t₁, t₂, t₃, map_mul, whisker_whisker, mul_assoc, U, Q, V] using e₃
  have hgL : S.quiver.whisker k (P ++ U) V g ∈
      S.quiver.diagrams k (P ++ (U ++ (Q ++ V))) (P ++ (U ++ (Q ++ V))) :=
    whisker_mem_diagrams_of_eq hg.1 _ _ (by simp [Q]) (by simp [Q])
  have hgR : S.quiver.whisker k U (V ++ P) g ∈
      S.quiver.diagrams k (U ++ (Q ++ (V ++ P))) (U ++ (Q ++ (V ++ P))) :=
    whisker_mem_diagrams_of_eq hg.1 _ _ (by simp [Q]) (by simp [Q])
  have h' := (Congr.mul_left hgL hE).trans (h.trans (hE.symm.mul_right hgR))
  simpa [hm, whisker_whisker, P] using h'

/-- What is congruent to an endomorphism that passes passes. -/
lemma mem_rightPassing_of_congr {a b : ℕ} {x y : S.quiver.DiagramAlgebra k}
    (hx : x ∈ σ.rightPassing a b)
    (hy : y ∈ S.quiver.diagrams k (List.replicate b n) (List.replicate b n))
    (h : ∀ lam, S.Congr lam (List.replicate b n) (List.replicate b n) x y) :
    y ∈ σ.rightPassing a b := by
  refine ⟨hy, fun lam => ?_⟩
  have h₁ := Congr.whisker_of_eq (lam := lam) h (List.replicate a p) []
    (x' := List.replicate a p ++ List.replicate b n)
    (y' := List.replicate a p ++ List.replicate b n) (by simp) (by simp)
  have h₂ := Congr.whisker_of_eq (lam := lam) h [] (List.replicate a p)
    (x' := List.replicate b n ++ List.replicate a p)
    (y' := List.replicate b n ++ List.replicate a p) rfl rfl
  exact (h₁.symm.mul_right (σ.powers_diagrams a b)).trans
    ((hx.2 lam).trans (Congr.mul_left (σ.powers_diagrams a b) h₂))

/-- Idempotents that pass the swap cut out summands that commute. -/
theorem mul_of_pathSummand_comm {nu' : X} (a b : ℕ) (s t : Γ) {e f : S.quiver.DiagramAlgebra k}
    (he : e ∈ σ.leftPassing a b) (hf : f ∈ σ.rightPassing a b)
    (hP : mu + S.quiver.pathWeight (List.replicate a p) = nu)
    (hN : lam + S.quiver.pathWeight (List.replicate b n) = mu)
    (hP' : lam + S.quiver.pathWeight (List.replicate a p) = nu')
    (hN' : nu' + S.quiver.pathWeight (List.replicate b n) = nu)
    (he₀ : ∀ lam, e ∈ S.quiver.homogeneousDiagrams k lam (List.replicate a p)
      (List.replicate a p) 0)
    (hf₀ : ∀ lam, f ∈ S.quiver.homogeneousDiagrams k lam (List.replicate b n)
      (List.replicate b n) 0)
    (hee : ∀ lam, S.Congr lam (List.replicate a p) (List.replicate a p) (e * e) e)
    (hff : ∀ lam, S.Congr lam (List.replicate b n) (List.replicate b n) (f * f) f) :
    K0.mul S lam mu nu
        (K0.of (pathSummand (ShiftedPath.homMk (M := (⟨_, hP, s⟩ : S.ShiftedPath mu nu))
          (N := ⟨_, hP, s⟩) e (by simpa using he₀ mu))
          ((ShiftedPath.homMk_comp _ _ _ _).trans (ShiftedPath.homMk_eq _ _ (hee mu)))))
        (K0.of (pathSummand (ShiftedPath.homMk (M := (⟨_, hN, t⟩ : S.ShiftedPath lam mu))
          (N := ⟨_, hN, t⟩) f (by simpa using hf₀ lam))
          ((ShiftedPath.homMk_comp _ _ _ _).trans (ShiftedPath.homMk_eq _ _ (hff lam))))) =
      K0.mul S lam nu' nu
        (K0.of (pathSummand (ShiftedPath.homMk (M := (⟨_, hN', t⟩ : S.ShiftedPath nu' nu))
          (N := ⟨_, hN', t⟩) f (by simpa using hf₀ nu'))
          ((ShiftedPath.homMk_comp _ _ _ _).trans (ShiftedPath.homMk_eq _ _ (hff nu')))))
        (K0.of (pathSummand (ShiftedPath.homMk (M := (⟨_, hP', s⟩ : S.ShiftedPath lam nu'))
          (N := ⟨_, hP', s⟩) e (by simpa using he₀ lam))
          ((ShiftedPath.homMk_comp _ _ _ _).trans (ShiftedPath.homMk_eq _ _ (hee lam))))) := by
  set P := List.replicate a p
  set J := List.replicate b n
  set G := S.quiver.whisker k [] J e * S.quiver.whisker k P [] f
  set G' := S.quiver.whisker k [] P f * S.quiver.whisker k J [] e
  have hed := homogeneousDiagrams_le _ _ _ _ (he₀ 0)
  have hfd := homogeneousDiagrams_le _ _ _ _ (hf₀ 0)
  have hGG : S.Congr lam (P ++ J) (J ++ P) (G * σ.powers a b) (σ.powers a b * G') := by
    have hl : S.quiver.whisker k [] J e ∈ S.quiver.diagrams k (P ++ J) (P ++ J) :=
      whisker_mem_diagrams_of_eq hed [] J rfl rfl
    have hr : S.quiver.whisker k [] P f ∈ S.quiver.diagrams k (J ++ P) (J ++ P) :=
      whisker_mem_diagrams_of_eq hfd [] P rfl rfl
    have hi : S.Congr lam (J ++ P) (J ++ P)
        (S.quiver.whisker k J [] e * S.quiver.whisker k [] P f) G' :=
      Congr.symm (interchange lam hfd hed)
    have h := ((Congr.mul_left hl (hf.2 lam)).trans
      ((Congr.of_eq (mul_assoc _ _ _).symm).trans ((he.2 lam).mul_right hr)))
    simp only [G, mul_assoc] at h ⊢
    exact h.trans (Congr.mul_left (σ.powers_diagrams a b) hi)
  refine mul_of_pathSummand_eq_of_conj _ _ _ _
    (ShiftedPath.homMk (σ.powers a b)
      (by simpa [ShiftedPath.hcomp, add_comm] using σ.powers_mem a b lam))
    (ShiftedPath.homMk (σ.powersInv a b)
      (by simpa [ShiftedPath.hcomp, add_comm] using σ.powersInv_mem a b lam)) ?_ ?_ ?_
  · exact (ShiftedPath.homMk_comp _ _ _ _).trans
      (ShiftedPath.homMk_eq _ (by simpa [ShiftedPath.hcomp, P, J] using
        one_mem_homogeneousDiagrams (k := k) lam (P ++ J))
        (σ.powers_mul_powersInv a b lam))
  · exact (ShiftedPath.homMk_comp _ _ _ _).trans
      (ShiftedPath.homMk_eq _ (by simpa [ShiftedPath.hcomp, P, J] using
        one_mem_homogeneousDiagrams (k := k) lam (J ++ P))
        (σ.powersInv_mul_powers a b lam))
  · refine (Submodule.Quotient.eq _).2 ?_
    exact hGG

end LabelSwap

end TwoPresentation

end Canon

end
