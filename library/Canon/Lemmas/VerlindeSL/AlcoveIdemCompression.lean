/-
Compression by the idempotent of a path of alcove diagrams.
-/
import Canon.Lemmas.KazhdanWenzl.WordPathIdempotent
import Canon.Lemmas.VerlindeSL.AlcoveIdem

/-!
# Compression by the idempotents of alcove paths

Let `q` be a complex unit with `q ^ 2` of order `l > n`. The standard tableau of a path of
alcove diagrams of `SL_n` at level `l - n` is regular at `q ^ 2`, so between two copies of the
idempotent `VerlindeSL.alcoveIdem` of the path every element of the Hecke algebra acts on words
as a multiple of the idempotent (`VerlindeSL.alcoveIdem_comp_heckeEnd_comp`).
-/

open CategoryTheory QuantumGroup KazhdanWenzl

namespace VerlindeSL

variable {q : ℂˣ} {n l : ℕ}

/-- Between two copies of the idempotent of a path of alcove diagrams every element of the Hecke
algebra acts on words as a multiple of the idempotent. -/
theorem alcoveIdem_comp_heckeEnd_comp (hl : orderOf (q ^ 2) = l) (hnl : n < l) (m : ℕ)
    (μ : Alc n l m) (s : PieriPath (Alc.edge n l) m μ)
    (x : HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m) :
    ∃ c : ℂ, alcoveIdem q n l m μ s ≫ OqSL.heckeEnd q n m x ≫ alcoveIdem q n l m μ s =
      c • alcoveIdem q n l m μ s :=
  OqSL.exists_pathIdem_comp_comp q n (Alc.isRegular_pathStd hl hnl.le s) x

end VerlindeSL
