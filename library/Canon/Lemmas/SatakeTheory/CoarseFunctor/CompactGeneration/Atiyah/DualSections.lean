/-
Derivations of families and the dual numbers: sections and frames.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.DualFamily
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.Frames

/-!
# Sections over the dual numbers

Let `E` be the trivial deformation of a family of torsors `T'` over the dual numbers.  A map
`h + ε x` of families acts on sections by `h + ε x`, and the frames of `E` over a frame of `T'` are
its twists by the matrices `1 + ε M`.

* `SatakeTheory.CoarseFunctor.IsExpansion.mapPair_eq`: the action of `h + ε x` on sections.
* `SatakeTheory.CoarseFunctor.twistFrame_one_add_epsilon`: the twist by `1 + ε M`.
-/

noncomputable section

open TensorProduct TrivSqZeroExt
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] {f : R →ₐ[k] R'}
  {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'} {h : TwoChartTorsor.Hom f T T'} {n : ℕ}
  {c : Fin n → Fin n → H} {E : TwoChartTorsor H C (TrivSqZeroExt R' R')}
  {s : TwoChartTorsor.Hom (inlAlgHom k R' R') T' E}

/-- The map `h + ε x` on sections. -/
theorem IsExpansion.mapPair_eq {x : FamilyDerivation h} {g : R →ₐ[k] TrivSqZeroExt R' R'}
    {F : TwoChartTorsor.Hom g T E} (hx : IsExpansion s x F) (v : T.P₀.rows c × T.P₁.rows c) :
    F.mapPair v = s.mapPair (h.mapPair v) + E.baseSMul c (inr 1) (s.mapPair (x.mapPair v)) := by
  refine Prod.ext (Subtype.ext (funext fun j ↦ (hx.map₀_eq _).trans ?_))
    (Subtype.ext (funext fun j ↦ (hx.map₁_eq _).trans ?_))
  · exact congrArg (s.map₀ _ + ·) (Algebra.smul_def _ _).symm
  · exact congrArg (s.map₁ _ + ·) (Algebra.smul_def _ _).symm

variable (s) in
/-- Multiplication with `ε` is injective on the sections of the family. -/
theorem eq_of_baseSMul_epsilon {u v : T'.P₀.rows c × T'.P₁.rows c}
    (huv : E.baseSMul c (inr 1) (s.mapPair u) = E.baseSMul c (inr 1) (s.mapPair v)) : u = v := by
  refine Prod.ext (Subtype.ext (funext fun j ↦ ?_)) (Subtype.ext (funext fun j ↦ ?_))
  · refine (isDualBase_tensorProduct k R' C.A₀).eq_of_epsilon_mul_eq s.hom₀ ?_
    have h₁ := congrFun (congrArg (fun x ↦ (x.1 : Fin n → E.P₀)) huv) j
    exact (Algebra.smul_def _ _).symm.trans (h₁.trans (Algebra.smul_def _ _))
  · refine (isDualBase_tensorProduct k R' C.A₁).eq_of_epsilon_mul_eq s.hom₁ ?_
    have h₁ := congrFun (congrArg (fun x ↦ (x.2 : Fin n → E.P₁)) huv) j
    exact (Algebra.smul_def _ _).symm.trans (h₁.trans (Algebra.smul_def _ _))

/-- The matrix `1 + ε M` is invertible. -/
theorem isUnit_one_add_epsilon {a : ℕ} (M : Matrix (Fin a) (Fin a) R) :
    IsUnit (1 + (inr 1 : TrivSqZeroExt R R) • M.map (inlAlgHom k R R)) :=
  IsNilpotent.isUnit_one_add ⟨2, by
    rw [smul_pow, sq (inr 1 : TrivSqZeroExt R R), inr_mul_inr, zero_smul]⟩

variable (s) in
/-- The twist by `1 + ε M`. -/
theorem twistFrame_one_add_epsilon {a : ℕ} (M : Matrix (Fin a) (Fin a) R')
    (v : Fin a → T'.P₀.rows c × T'.P₁.rows c) (j : Fin a) :
    E.twistFrame c (1 + (inr 1 : TrivSqZeroExt R' R') • M.map (inlAlgHom k R' R'))
        (s.mapPair ∘ v) j =
      s.mapPair (v j) + E.baseSMul c (inr 1) (s.mapPair (T'.twistFrame c M v j)) := by
  rw [twistFrame_add, twistFrame_one, twistFrame_smul]
  exact congrArg (fun x ↦ s.mapPair (v j) + E.baseSMul c (inr 1) x)
    (congrFun (s.mapPair_twistFrame M v) j).symm

/-- The twist by `1 + ε M` reduces to the frame it started from. -/
theorem mapPair_twistFrame_epsilon {r : TwoChartTorsor.Hom (fstHom k R' R') E T'}
    (hrs : (r.comp s).maps = (TwoChartTorsor.Hom.id T').maps) {a : ℕ}
    (M : Matrix (Fin a) (Fin a) R') (v : Fin a → T'.P₀.rows c × T'.P₁.rows c) :
    r.mapPair ∘ E.twistFrame c (1 + (inr 1 : TrivSqZeroExt R' R') • M.map (inlAlgHom k R' R'))
      (s.mapPair ∘ v) = v := by
  have h₁ : (1 + (inr 1 : TrivSqZeroExt R' R') • M.map (inlAlgHom k R' R')).map
      (fstHom k R' R') = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  rw [r.mapPair_twistFrame, h₁, twistFrame_one, Hom.mapPair_comp_eq hrs, Hom.mapPair_id]

/-- The dual numbers reduce to the parameters. -/
theorem fstHom_surjective (R : Type u) [CommRing R] [Algebra k R] :
    Function.Surjective (fstHom k R R) :=
  fun x ↦ ⟨inl x, rfl⟩

/-- The dual numbers are a nilpotent thickening. -/
theorem ker_fstHom_le (R : Type u) [CommRing R] [Algebra k R] :
    RingHom.ker (fstHom k R R) ≤ nilradical (TrivSqZeroExt R R) := fun x hx ↦
  ⟨2, by
    have h₁ : x.fst = 0 := hx
    ext <;> simp [sq, snd_mul, h₁]⟩

end SatakeTheory.CoarseFunctor
