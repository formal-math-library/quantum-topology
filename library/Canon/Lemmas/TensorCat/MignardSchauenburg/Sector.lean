/-
Central objects of a sector of the centre of a twisted pointed category.
-/
import Canon.Lemmas.TensorCat.FusionMultiplicity
import Canon.Lemmas.TensorCat.MignardSchauenburg.Cocycle
import Canon.Lemmas.TensorCat.MignardSchauenburg.MonomialBraiding
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple

/-!
# Sectors of the centre of a twisted pointed category

Let `π` map a group `G` to the cyclic group of order `p`. A sector datum is a graded basis whose
degrees have the same image `k` in the cyclic group, with a matrix representation of `G` that
moves degrees by conjugation. It gives, for every `u`, an object of the centre of the graded
vector spaces twisted by `inflCocycle π u`; the matrix of its half-braiding at the line of
degree `g` is that of the representation times the root of unity with exponent `u [k] [π g]`.
Thus morphisms between these objects do not depend on `u`.

* `Sector.obj`: the object of a sector datum.
* `Sector.IsIntertwiner`: the matrices that are morphisms between two such objects.
* `Sector.simple_obj_of_forall_scalar`: simplicity from scalar intertwiners.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace MignardSchauenburg

open groupCohomology DrinfeldCenter VecG

variable {p : ℕ} {G : Type} [Group G]

/-- A graded basis in one sector with a representation of `G` moving degrees by conjugation. -/
structure Sector (π : G →* Multiplicative (ZMod p)) where
  /-- The image of the degrees. -/
  k : ZMod p
  /-- The basis. -/
  ι : Type
  /-- The basis is finite. -/
  [fintype : Fintype ι]
  /-- Equality of basis vectors is decidable. -/
  [decEq : DecidableEq ι]
  /-- The degrees. -/
  deg : ι → G
  /-- All degrees have the image `k`. -/
  map_deg : ∀ i, (π (deg i)).toAdd = k
  /-- The representation. -/
  N : G →* Matrix ι ι ℂ
  /-- The representation moves degrees by conjugation. -/
  N_deg : ∀ g i j, deg i * g ≠ g * deg j → N g i j = 0

namespace Sector

instance instFintypeι {π : G →* Multiplicative (ZMod p)} (S : Sector π) : Fintype S.ι := S.fintype

instance instDecidableEqι {π : G →* Multiplicative (ZMod p)} (S : Sector π) : DecidableEq S.ι :=
  S.decEq

variable [NeZero p] {π : G →* Multiplicative (ZMod p)} (S T : Sector π) (u : ℕ)

/-- The central object of a sector datum. -/
def obj : DrinfeldCenter (VecG ℂ (inflCocycle π u)) :=
  inflatedObj π (inflRoot p u) (inflRoot_pow_sq p u) S.deg S.N S.N_deg

/-- The root of unity of the half-braiding in the sector `k` at `g`. -/
def phase (k : ZMod p) (g : G) (π : G →* Multiplicative (ZMod p)) : ℂˣ :=
  rootChar (p ^ 2) ((u * (k.val * (π g).toAdd.val) : ℕ) : ZMod (p ^ 2))

/-- The phase in the sector `0` is trivial. -/
theorem phase_zero (g : G) : phase u 0 g π = 1 := by
  simp [phase]

/-- The matrices at lines of the object of a sector datum. -/
theorem centerLineMat_obj (g : G) (i j : S.ι) :
    centerLineMat (S.obj u) g i j = (phase u S.k g π : ℂ) * S.N g i j := by
  refine (centerLineMat_inflatedObj π (inflRoot p u) (inflRoot_pow_sq p u) S.deg S.N S.N_deg
    g i j).trans ?_
  rw [inflatedScalar_inflRoot, S.map_deg, phase]

variable {S T}

variable (S T) in
/-- A matrix that preserves degrees and intertwines the representations. -/
def IsIntertwiner (A : Matrix S.ι T.ι ℂ) : Prop :=
  (∀ i j, S.deg i ≠ T.deg j → A i j = 0) ∧ ∀ g, A * T.N g = S.N g * A

omit [NeZero p] in
/-- An intertwiner between different sectors vanishes. -/
theorem eq_zero_of_deg {A : Matrix S.ι T.ι ℂ} (h : ∀ i j, S.deg i ≠ T.deg j → A i j = 0)
    (hk : S.k ≠ T.k) : A = 0 :=
  Matrix.ext fun i j => h i j fun e => hk (by rw [← S.map_deg i, ← T.map_deg j, e])

/-- The matrix of a morphism of objects of sector data is an intertwiner. -/
theorem isIntertwiner_centerMat {u : ℕ} (f : S.obj u ⟶ T.obj u) :
    IsIntertwiner S T (centerMat f) := by
  have hd : ∀ i j, S.deg i ≠ T.deg j → centerMat f i j = 0 := fun i j h => mat_eq_zero _ h
  refine ⟨hd, fun g => ?_⟩
  by_cases hk : S.k = T.k
  swap
  · rw [eq_zero_of_deg hd hk, Matrix.zero_mul, Matrix.mul_zero]
  have hT : centerLineMat (T.obj u) g = (phase u S.k g π : ℂ) • T.N g :=
    Matrix.ext fun i j => by rw [hk]; exact centerLineMat_obj T u g i j
  have hS : centerLineMat (S.obj u) g = (phase u S.k g π : ℂ) • S.N g :=
    Matrix.ext fun i j => centerLineMat_obj S u g i j
  let A : Matrix S.ι T.ι ℂ := centerMat f
  have h : A * ((phase u S.k g π : ℂ) • T.N g) = ((phase u S.k g π : ℂ) • S.N g) * A := by
    rw [← hT, ← hS]
    exact mat_mul_centerLineMat f g
  rw [Matrix.mul_smul, Matrix.smul_mul] at h
  exact smul_right_injective _ (Units.ne_zero _) h

/-- A morphism between objects of sector data vanishes when every intertwiner does. -/
theorem hom_eq_zero (h : ∀ A, IsIntertwiner S T A → A = 0) {u : ℕ} (f : S.obj u ⟶ T.obj u) :
    f = 0 :=
  DrinfeldCenter.hom_ext (VecG.hom_ext fun i j => by
    rw [forget_map_zero, mat_zero]
    exact congrFun (congrFun (h _ (isIntertwiner_centerMat f)) i) j)

/-- The identity of the object of a non-empty sector datum is not zero. -/
theorem id_ne_zero [Nonempty S.ι] (u : ℕ) : 𝟙 (S.obj u) ≠ 0 := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty S.ι›
  have h' := congrArg (fun f : S.obj u ⟶ S.obj u => mat ((DrinfeldCenter.forget _).map f) i i) h
  simp only [forget_map_zero, CategoryTheory.Functor.map_id] at h'
  refine one_ne_zero (α := ℂ) ?_
  calc (1 : ℂ) = _ := (mat_id_apply_self ((DrinfeldCenter.forget _).obj (S.obj u)) i).symm
    _ = _ := h'
    _ = 0 := rfl

/-- Two objects of sector data between which every intertwiner vanishes are not isomorphic. -/
theorem isEmpty_iso [Nonempty S.ι] (h : ∀ A, IsIntertwiner S T A → A = 0) (u : ℕ) :
    IsEmpty (S.obj u ≅ T.obj u) :=
  ⟨fun e => id_ne_zero (S := S) u (by rw [← e.hom_inv_id, hom_eq_zero h e.hom, Limits.zero_comp])⟩

/-- The object of a non-empty sector datum is simple when every intertwiner is a scalar. -/
theorem simple_obj_of_forall_scalar [Finite G] [Nonempty S.ι]
    (h : ∀ A, IsIntertwiner S S A → ∃ c : ℂ, A = c • 1) (u : ℕ) : Simple (S.obj u) := by
  have : Fintype G := Fintype.ofFinite G
  have hF : IsFusion ℂ (DrinfeldCenter (VecG ℂ (inflCocycle π u))) :=
    isFusion_drinfeldCenter (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  refine simple_of_finrank_end_eq_one ℂ (S.obj u) ?_
  refine finrank_eq_one (𝟙 _) (id_ne_zero u) fun f => ?_
  obtain ⟨c, hc⟩ := h _ (isIntertwiner_centerMat f)
  refine ⟨c, DrinfeldCenter.hom_ext (VecG.hom_ext fun i j => ?_)⟩
  rw [forget_map_smul, CategoryTheory.Functor.map_id, mat_smul, mat_id]
  exact (congrFun (congrFun hc i) j).symm

omit [NeZero p] in
/-- A diagonal intertwiner is a scalar when the representation moves every basis vector to
every other. -/
theorem exists_eq_smul_one_of_transitive {A : Matrix S.ι S.ι ℂ} (hA : IsIntertwiner S S A)
    (hdiag : ∀ i j, i ≠ j → A i j = 0) (htrans : ∀ i j, ∃ g, S.N g i j ≠ 0) :
    ∃ c : ℂ, A = c • 1 := by
  rcases isEmpty_or_nonempty S.ι with h | ⟨⟨i₀⟩⟩
  · exact ⟨0, Matrix.ext fun i => isEmptyElim i⟩
  refine ⟨A i₀ i₀, Matrix.ext fun i j => ?_⟩
  by_cases hij : i = j
  · subst hij
    obtain ⟨g, hg⟩ := htrans i₀ i
    have h1 := congrFun (congrFun (hA.2 g) i₀) i
    simp only [Matrix.mul_apply] at h1
    rw [Fintype.sum_eq_single i₀ (fun x hx => by rw [hdiag _ _ (Ne.symm hx), zero_mul]),
      Fintype.sum_eq_single i (fun x hx => by rw [hdiag _ _ hx, mul_zero]), mul_comm] at h1
    simp [mul_left_cancel₀ hg h1]
  · simp [hdiag i j hij, Matrix.one_apply_ne hij]

end Sector

end MignardSchauenburg

end TensorCat
