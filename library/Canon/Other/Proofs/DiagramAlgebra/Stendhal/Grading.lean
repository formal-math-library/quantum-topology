import Canon.Other.Proofs.DiagramAlgebra.Stendhal
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The grading of Webster's tensor product algebras

A dot on a black strand of colour `i` has degree `i · i`, a crossing of black strands of colours
`i` and `j` has degree `-(i · j)`, and a crossing of a black strand of colour `i` with a red one
labelled `lam m` has degree `d i * lam m i`. Degrees add under composition.
-/

noncomputable section

namespace Canon.Stendhal

universe u v

variable {I : Type u} {ν : I →₀ ℕ} {ℓ : ℕ}

/-- The degree of a dot in position `a` of a triple. -/
def dotDegree (D : CartanDatum I) (l : List (Option I)) (a : ℕ) : ℤ :=
  match l[a]? with
  | some (some i) => D.dot i i
  | _ => 0

/-- The value on the coroot `h i` of the weight of the red strand that has `m` red strands to its
left. -/
def redValue (lam : Fin ℓ → I → ℕ) (m : ℕ) (i : I) : ℕ :=
  if h : m < ℓ then lam ⟨m, h⟩ i else 0

/-- The degree of the crossing of the strands in positions `a` and `a + 1` of a triple. -/
def crossingDegree (D : CartanDatum I) (lam : Fin ℓ → I → ℕ) (l : List (Option I)) (a : ℕ) : ℤ :=
  match l[a]?, l[a + 1]? with
  | some (some i), some (some j) => -D.dot i j
  | some (some i), some none => D.d i * redValue lam (redCount (l.take a)) i
  | some none, some (some i) => D.d i * redValue lam (redCount (l.take a)) i
  | _, _ => 0

variable {k : Type v} [CommRing k] {D : CartanDatum I} (P : KLRParameters D k)
  (lam : Fin ℓ → I → ℕ) (ν)

/-- Composites of elementary diagrams with their degrees: dots have degree `i · i`, crossings of
black strands `-(i · j)` and crossings of a black strand with a red one `d i * lam m i`, and degrees
add under composition.


-/
inductive HasDegree : StendhalAlgebra P lam ν → ℤ → Prop
  | e (w : Triple ν ℓ) : HasDegree (StendhalAlgebra.e P lam w) 0
  | x (a : ℕ) (w : Triple ν ℓ) :
      HasDegree (StendhalAlgebra.x P lam ν a * StendhalAlgebra.e P lam w) (dotDegree D w.1 a)
  | tau (a : ℕ) (w : Triple ν ℓ) :
      HasDegree (StendhalAlgebra.tau P lam ν a * StendhalAlgebra.e P lam w)
        (crossingDegree D lam w.1 a)
  | mul {r s : StendhalAlgebra P lam ν} {m n : ℤ} :
      HasDegree r m → HasDegree s n → HasDegree (r * s) (m + n)

lemma mul_mem_span_hasDegree {m n : ℤ} {a b : StendhalAlgebra P lam ν}
    (ha : a ∈ Submodule.span k {r | HasDegree ν P lam r m})
    (hb : b ∈ Submodule.span k {r | HasDegree ν P lam r n}) :
    a * b ∈ Submodule.span k {r | HasDegree ν P lam r (m + n)} := by
  have h := Submodule.mul_mem_mul ha hb
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨r, hr, s, hs, rfl⟩
  exact HasDegree.mul hr hs

lemma one_mem_span_hasDegree :
    (1 : StendhalAlgebra P lam ν) ∈ Submodule.span k {r | HasDegree ν P lam r 0} := by
  rw [← map_one (StendhalAlgebra.mk P lam ν),
    ← StendhalAlgebra.mk_rel P lam ν (Rel.sum_e (P := P) (lam := lam) (ν := ν)), map_sum]
  exact sum_mem fun w _ => Submodule.subset_span (HasDegree.e w)

end Canon.Stendhal

namespace Canon.StendhalAlgebra

universe u v

variable {I : Type u} {k : Type v} [CommRing k] {D : CartanDatum I} (P : KLRParameters D k)
  {ℓ : ℕ} (lam : Fin ℓ → I → ℕ) (ν : I →₀ ℕ)

/-- The homogeneous part of degree `n` of `T̃^lam`: the span of the diagrams of degree `n`, where
a dot on a black strand of colour `i` has degree `i · i`, a crossing of black strands of colours
`i`, `j` degree `-(i · j)` and a crossing with a red strand labelled `lam m` degree
`d i * lam m i`.

-/
def degreePiece (n : ℤ) : Submodule k (StendhalAlgebra P lam ν) :=
  Submodule.span k {r | Stendhal.HasDegree ν P lam r n}

instance : SetLike.GradedMonoid (degreePiece P lam ν) where
  one_mem := Stendhal.one_mem_span_hasDegree ν P lam
  mul_mem _ _ _ _ := Stendhal.mul_mem_span_hasDegree ν P lam

end Canon.StendhalAlgebra

namespace Canon.TensorProductAlgebra

universe u v

variable {I : Type u} {k : Type v} [CommRing k] {D : CartanDatum I} (P : KLRParameters D k)
  {ℓ : ℕ} (lam : Fin ℓ → I → ℕ) (ν : I →₀ ℕ)

/-- The homogeneous part of degree `n` of `T^lam`: the image of that of `T̃^lam`.


-/
def degreePiece (n : ℤ) : Submodule k (TensorProductAlgebra P lam ν) :=
  (StendhalAlgebra.degreePiece P lam ν n).map (ofStendhal P lam ν).toLinearMap

instance : SetLike.GradedMonoid (degreePiece P lam ν) where
  one_mem := ⟨1, SetLike.GradedOne.one_mem, map_one (ofStendhal P lam ν)⟩
  mul_mem := by
    rintro i j _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, SetLike.GradedMul.mul_mem ha hb, map_mul (ofStendhal P lam ν) a b⟩

variable {ν}

lemma e_mem_degreePiece (w : Stendhal.Triple ν ℓ) : e P lam w ∈ degreePiece P lam ν 0 :=
  ⟨_, Submodule.subset_span (Stendhal.HasDegree.e w), rfl⟩

lemma e_mul_self (w : Stendhal.Triple ν ℓ) : e P lam w * e P lam w = e P lam w := by
  classical
  have h := StendhalAlgebra.mk_rel P lam ν (Stendhal.Rel.e_mul_e (P := P) (lam := lam) w w)
  rw [map_mul, if_pos rfl] at h
  exact (map_mul _ _ _).symm.trans (congrArg (ofStendhal P lam ν) h)

end Canon.TensorProductAlgebra
