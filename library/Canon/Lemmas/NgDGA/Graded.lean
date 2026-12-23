import Canon.Lemmas.NgDGA.TwistedDerivation
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Free algebras on graded generators

For degrees on the generators of a free algebra this file defines the homogeneous elements, with
degrees in any commutative monoid, and, for natural degrees, the parity automorphism and the
signed derivation with given values on the generators,
and proves that identities between such derivations may be checked on generators.
-/

namespace NgDGA

variable {R : Type*} [CommRing R] {X Y : Type*}

/-- The homogeneous elements of degree `k`: the span of the words of total degree `k`. -/
noncomputable def homog (R : Type*) [CommRing R] {M : Type*} [AddCommMonoid M] (deg : X → M)
    (k : M) :
    Submodule R (FreeAlgebra R X) :=
  Submodule.span R
    {p | ∃ w : List X, (w.map deg).sum = k ∧ p = (w.map (FreeAlgebra.ι R)).prod}

section Homog

variable {M : Type*} [AddCommMonoid M] {deg : X → M} {deg' : Y → M}

/-- A generator is homogeneous of its degree. -/
theorem ι_mem_homog (deg : X → M) (x : X) : FreeAlgebra.ι R x ∈ homog R deg (deg x) :=
  Submodule.subset_span ⟨[x], by simp, by simp⟩

/-- Scalars are homogeneous of degree zero. -/
theorem algebraMap_mem_homog (r : R) :
    algebraMap R (FreeAlgebra R X) r ∈ homog R deg 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], by simp, by simp⟩)

/-- One is homogeneous of degree zero. -/
theorem one_mem_homog : (1 : FreeAlgebra R X) ∈ homog R deg 0 := by
  simpa using algebraMap_mem_homog (R := R) (X := X) (deg := deg) 1

/-- Degrees add under multiplication. -/
theorem mul_mem_homog {k l : M} {p q : FreeAlgebra R X} (hp : p ∈ homog R deg k)
    (hq : q ∈ homog R deg l) : p * q ∈ homog R deg (k + l) := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    induction hq using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, hv, rfl⟩ := hy
      exact Submodule.subset_span ⟨u ++ v, by simp [hu, hv], by simp⟩
    | zero => simp
    | add a b _ _ iha ihb => rw [mul_add]; exact add_mem iha ihb
    | smul r a _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ih
  | zero => simp
  | add a b _ _ iha ihb => rw [add_mul]; exact add_mem iha ihb
  | smul r a _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ih

/-- An algebra map whose values on the generators are homogeneous of their degrees preserves
degrees. -/
theorem map_mem_homog {F : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y}
    (hF : ∀ x, F (FreeAlgebra.ι R x) ∈ homog R deg' (deg x)) {k : M} {p : FreeAlgebra R X}
    (hp : p ∈ homog R deg k) : F p ∈ homog R deg' k := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl, rfl⟩ := hx
    induction u with
    | nil => simpa using one_mem_homog (R := R) (X := Y) (deg := deg')
    | cons a l ih => simpa using mul_mem_homog (hF a) ih
  | zero => simp
  | add a b _ _ iha ihb => rw [map_add]; exact add_mem iha ihb
  | smul r a _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih

/-- Natural degrees read as integers have the same homogeneous elements. -/
theorem homog_intCast (deg : X → ℕ) (k : ℕ) :
    homog R (fun x => (deg x : ℤ)) (k : ℤ) = homog R deg k := by
  refine congrArg (Submodule.span R) (Set.ext fun p => exists_congr fun w => and_congr_left fun _ => ?_)
  have h : (w.map fun x => (deg x : ℤ)).sum = ((w.map deg).sum : ℕ) := by
    rw [Nat.cast_list_sum, List.map_map]; rfl
  rw [h, Nat.cast_inj]

end Homog

variable {deg : X → ℕ} {deg' : Y → ℕ}

/-- The parity automorphism: a generator of degree `k` goes to `(-1) ^ k` times itself. -/
noncomputable def parity (R : Type*) [CommRing R] (deg : X → ℕ) :
    FreeAlgebra R X →ₐ[R] FreeAlgebra R X :=
  FreeAlgebra.lift R fun x => (-1 : R) ^ deg x • FreeAlgebra.ι R x

/-- The parity of a generator. -/
@[simp]
theorem parity_ι (deg : X → ℕ) (x : X) :
    parity R deg (FreeAlgebra.ι R x) = (-1 : R) ^ deg x • FreeAlgebra.ι R x := by
  simp [parity]

/-- The parity of a homogeneous element of degree `k`. -/
theorem parity_of_mem_homog {k : ℕ} {p : FreeAlgebra R X} (hp : p ∈ homog R deg k) :
    parity R deg p = (-1 : R) ^ k • p := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl, rfl⟩ := hx
    induction u with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul, ih, parity_ι,
        smul_mul_smul_comm, pow_add]
  | zero => simp
  | add a b _ _ iha ihb => simp [iha, ihb]
  | smul r a _ ih => rw [map_smul, ih, smul_comm]

/-- The parity automorphism is an involution. -/
theorem parity_comp_parity (deg : X → ℕ) :
    (parity R deg).comp (parity R deg) = AlgHom.id R _ := by
  ext x
  simp [smul_smul, ← mul_pow]

/-- The signed derivation of a free algebra with prescribed values on the generators. -/
noncomputable def signedDer (deg : X → ℕ) (d : X → FreeAlgebra R X) :
    FreeAlgebra R X →ₗ[R] FreeAlgebra R X :=
  twistedDer (parity R deg) (AlgHom.id R _) d

/-- A signed derivation takes the prescribed value on a generator. -/
@[simp]
theorem signedDer_ι (deg : X → ℕ) (d : X → FreeAlgebra R X) (x : X) :
    signedDer deg d (FreeAlgebra.ι R x) = d x :=
  twistedDer_ι ..

/-- A signed derivation kills scalars. -/
@[simp]
theorem signedDer_algebraMap (deg : X → ℕ) (d : X → FreeAlgebra R X) (r : R) :
    signedDer deg d (algebraMap R _ r) = 0 :=
  twistedDer_algebraMap ..

/-- The signed Leibniz rule. -/
theorem signedDer_mul (deg : X → ℕ) (d : X → FreeAlgebra R X) (p q : FreeAlgebra R X) :
    signedDer deg d (p * q) = parity R deg p * signedDer deg d q + signedDer deg d p * q :=
  twistedDer_mul ..

/-- The signed Leibniz rule for a left factor of degree `k`. -/
theorem signedDer_mul_of_mem {d : X → FreeAlgebra R X} {k : ℕ} {p : FreeAlgebra R X}
    (hp : p ∈ homog R deg k) (q : FreeAlgebra R X) :
    signedDer deg d (p * q) =
      (-1 : R) ^ k • (p * signedDer deg d q) + signedDer deg d p * q := by
  rw [signedDer_mul, parity_of_mem_homog hp, smul_mul_assoc]

/-- A map that respects degrees commutes with the differentials once it does so on the
generators. -/
theorem intertwine {d : X → FreeAlgebra R X} {d' : Y → FreeAlgebra R Y}
    {F : FreeAlgebra R X →ₐ[R] FreeAlgebra R Y}
    (hF : ∀ x, F (FreeAlgebra.ι R x) ∈ homog R deg' (deg x))
    (h : ∀ x, signedDer deg' d' (F (FreeAlgebra.ι R x)) = F (d x)) (p : FreeAlgebra R X) :
    signedDer deg' d' (F p) = F (signedDer deg d p) := by
  induction p using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 x => simpa using h x
  | mul a b ha hb =>
    have hpar : (parity R deg').comp F = F.comp (parity R deg) := by
      ext x
      simp [parity_of_mem_homog (hF x)]
    have hpar' := DFunLike.congr_fun hpar a
    simp only [AlgHom.comp_apply] at hpar'
    simp [map_mul, signedDer_mul, ha, hb, hpar', map_add]
  | add a b ha hb => simp [ha, hb]

/-- A signed derivation of odd values anticommutes with the parity automorphism. -/
theorem signedDer_parity {d : X → FreeAlgebra R X}
    (hpar : ∀ x, parity R deg (d x) = -((-1 : R) ^ deg x • d x)) (q : FreeAlgebra R X) :
    signedDer deg d (parity R deg q) = -parity R deg (signedDer deg d q) := by
  induction q using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 x => simp [hpar, neg_neg]
  | mul a b ha hb =>
    have := DFunLike.congr_fun (parity_comp_parity (R := R) deg) a
    simp only [AlgHom.comp_apply, AlgHom.id_apply] at this
    simp [map_mul, signedDer_mul, ha, hb, this, map_add]
    abel
  | add a b ha hb => simp [ha, hb]; abel

/-- A signed derivation of odd values squares to zero once it does so on the generators. -/
theorem signedDer_signedDer {d : X → FreeAlgebra R X}
    (hpar : ∀ x, parity R deg (d x) = -((-1 : R) ^ deg x • d x))
    (h : ∀ x, signedDer deg d (d x) = 0) (p : FreeAlgebra R X) :
    signedDer deg d (signedDer deg d p) = 0 := by
  have anti := signedDer_parity hpar
  induction p using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 x => simpa using h x
  | mul a b ha hb =>
    have := DFunLike.congr_fun (parity_comp_parity (R := R) deg) a
    simp only [AlgHom.comp_apply, AlgHom.id_apply] at this
    simp [signedDer_mul, map_add, anti, this, ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- A signed derivation that lowers the degree of every generator by one lowers all degrees by
one. -/
theorem signedDer_mem_homog {d : X → FreeAlgebra R X}
    (hd : ∀ x, d x ∈ homog R deg (deg x - 1)) (hd0 : ∀ x, deg x = 0 → d x = 0) {k : ℕ}
    {p : FreeAlgebra R X} (hp : p ∈ homog R deg k) :
    signedDer deg d p ∈ homog R deg (k - 1) := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl, rfl⟩ := hx
    have key : ∀ u : List X, signedDer deg d (u.map (FreeAlgebra.ι R)).prod ∈
        homog R deg ((u.map deg).sum - 1) ∧
        ((u.map deg).sum = 0 → signedDer deg d (u.map (FreeAlgebra.ι R)).prod = 0) := by
      intro u
      induction u with
      | nil =>
        have h1 : signedDer deg d (1 : FreeAlgebra R X) = 0 := twistedDer_one ..
        simp [h1]
      | cons a l ih =>
        have hw : (l.map (FreeAlgebra.ι R)).prod ∈ homog R deg (l.map deg).sum :=
          Submodule.subset_span ⟨l, rfl, rfl⟩
        simp only [List.map_cons, List.prod_cons, List.sum_cons]
        rw [signedDer_mul_of_mem (ι_mem_homog deg a), signedDer_ι]
        refine ⟨add_mem (Submodule.smul_mem _ _ ?_) ?_, fun h => ?_⟩
        · rcases hl : (l.map deg).sum with _ | m
          · simp [ih.2 hl]
          · have h := mul_mem_homog (ι_mem_homog (R := R) deg a) ih.1
            rw [hl] at h
            simpa [Nat.add_sub_assoc] using h
        · rcases ha : deg a with _ | m
          · simp [hd0 a ha]
          · have h := mul_mem_homog (hd a) hw
            rw [ha] at h
            simpa [Nat.succ_add] using h
        · simp [hd0 a (by omega), ih.2 (by omega)]
    exact (key u).1
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

/-- A signed derivation killing the generators of degree zero kills all elements of degree
zero. -/
theorem signedDer_eq_zero_of_mem_homog_zero {d : X → FreeAlgebra R X}
    (hd0 : ∀ x, deg x = 0 → d x = 0) {p : FreeAlgebra R X} (hp : p ∈ homog R deg 0) :
    signedDer deg d p = 0 := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    induction u with
    | nil =>
      have h1 : signedDer deg d (1 : FreeAlgebra R X) = 0 := twistedDer_one ..
      simp [h1]
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons] at hu
      simp [signedDer_mul, hd0 a (by omega), ih (by omega)]
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul r a _ ha => simp [ha]

end NgDGA
