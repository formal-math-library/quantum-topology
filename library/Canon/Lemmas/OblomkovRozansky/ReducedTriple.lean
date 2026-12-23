/-
The space of three points on the reduced space, with its projection.
-/
import Canon.Lemmas.FurtherTheory.OblomkovSlice.Convolution
import Canon.Lemmas.MatrixFactorization.ProductSpace
import Canon.MatrixFactorization.Equivariant.Fibre
import Canon.OblomkovRozansky.ReducedSpace

/-!
# The space `𝒳̄_3` and its projection

Factorizations on the reduced space `𝒳̄_2 = 𝔟 × G × 𝔫` are multiplied on `𝒳̄_3 = 𝔟 × G² × 𝔫`, the
space of the points `(X, g₁₂, g₂₃, Y)`, with an action of three copies of the Borel subgroup `B`.
The projection `π̄₁₃ (X, g₁₂, g₂₃, Y) = (X, g₁₂ g₂₃, Y)` forgets the middle copy.

## Main definitions

* `OblomkovRozansky.ReducedTriple.tripleSpace`: the space `𝒳̄_3`.
* `OblomkovRozansky.ReducedTriple.reducedProjection`: the projection `π̄₁₃`.
-/

noncomputable section

open FurtherTheory FurtherTheory.GSlice MatrixFactorization
open LinearAlgebraicGroup (regularFunctions)

namespace OblomkovRozansky.ReducedTriple

variable {n : ℕ}

theorem entry_mem (i j : Fin n) :
    (fun g : GL (Fin n) ℂ => g.val i j) ∈ regularFunctions (Fin n) ℂ :=
  Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩)

theorem detInv_mem : (fun g : GL (Fin n) ℂ => (g.val.det)⁻¹) ∈ regularFunctions (Fin n) ℂ :=
  Algebra.subset_adjoin (Or.inr rfl)

/-- A regular function of a matrix with regular entries and regular inverse determinant. -/
theorem comp_mem {Z : Type*} {S : Subalgebra ℂ (Z → ℂ)} {g : Z → GL (Fin n) ℂ}
    (hg : ∀ i j, (fun z => (g z).val i j) ∈ S) (hdet : (fun z => ((g z).val.det)⁻¹) ∈ S)
    {b : GL (Fin n) ℂ → ℂ} (hb : b ∈ regularFunctions (Fin n) ℂ) : (fun z => b (g z)) ∈ S := by
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨p, rfl⟩ | rfl
    exacts [hg p.1 p.2, hdet]
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- A regular function of `(X, g, Y)`. -/
theorem comp_mk_mem {Z : Type*} {S : Subalgebra ℂ (Z → ℂ)} {w : Z → ReducedPoint n}
    (hX : ∀ i j, (fun z => (w z).X i j) ∈ S) (hg : ∀ i j, (fun z => (w z).g.val i j) ∈ S)
    (hdet : (fun z => ((w z).g.val.det)⁻¹) ∈ S) (hY : ∀ i j, (fun z => (w z).Y i j) ∈ S)
    {a : ReducedPoint n → ℂ} (ha : a ∈ reducedRing n) : (fun z => a (w z)) ∈ S := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨p, rfl⟩ | ⟨p, rfl⟩) | rfl) | ⟨p, rfl⟩
    exacts [hX p.1 p.2, hg p.1 p.2, hdet, hY p.1 p.2]
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The point `(0, g, 0)`. -/
def zeroPoint (g : GL (Fin n) ℂ) : ReducedPoint n :=
  .mk 0 g 0 (fun _ _ _ => rfl) fun _ _ _ => rfl

/-- Two copies of `B` act on `G` by `b g b'⁻¹`, and this is regular. -/
theorem comp_conj_mem (e : Fin 2 ↪o Fin 3) {b : GL (Fin n) ℂ → ℂ}
    (hb : b ∈ regularFunctions (Fin n) ℂ) :
    (fun p : EquivGroup Unit n 3 × GL (Fin n) ℂ =>
      b ((p.1.2.1 (e 0) : GL (Fin n) ℂ) * p.2 * (p.1.2.1 (e 1) : GL (Fin n) ℂ)⁻¹)) ∈
        prodRing (equivGroupRing unitFunctions n 3) (regularFunctions (Fin n) ℂ) :=
  prodRing_comp_map (R₁' := regularFunctions (Fin n) ℂ) (restrictHom Unit n e) zeroPoint
    (fun _ => mem_equivGroupRing_comp_restrictHom e)
    (fun _ => comp_mk_mem (w := zeroPoint) (fun _ _ => zero_mem _) entry_mem detInv_mem
      (fun _ _ => zero_mem _))
    (reducedRing_smul (a := fun z => b z.g) (comp_mem g_mem_reducedRing detInv_mem_reducedRing hb))

/-- The group `G`, on which the copies `b₁` and `b₂` of `B` act by `b₁ g b₂⁻¹`. -/
def groupSpace (n : ℕ) : BorelSpace Unit unitFunctions n 3 where
  Point := GL (Fin n) ℂ
  action :=
    { smul := fun h g => (h.2.1 0 : GL (Fin n) ℂ) * g * (h.2.1 1 : GL (Fin n) ℂ)⁻¹
      one_smul := fun g => by
        show ((1 : borelSubgroup n) : GL (Fin n) ℂ) * g *
          ((1 : borelSubgroup n) : GL (Fin n) ℂ)⁻¹ = g
        simp
      mul_smul := fun h k g => by
        show ((h.2.1 0 * k.2.1 0 : borelSubgroup n) : GL (Fin n) ℂ) * g *
          ((h.2.1 1 * k.2.1 1 : borelSubgroup n) : GL (Fin n) ℂ)⁻¹ =
            (h.2.1 0 : GL (Fin n) ℂ) * ((k.2.1 0 : GL (Fin n) ℂ) * g * (k.2.1 1 : GL (Fin n) ℂ)⁻¹) *
              (h.2.1 1 : GL (Fin n) ℂ)⁻¹
        simp [mul_assoc] }
  ring := regularFunctions (Fin n) ℂ
  variety := (isAlgebraicMonoid_regularFunctions _).2
  regular_inv _ _ := Algebra.mem_top
  regular_smul _ := comp_conj_mem Fin.castSuccOrderEmb

/-- The points `(X, g₁₂, g₂₃, Y)` of `𝔟 × G² × 𝔫`, written `((X, g₁₂, Y), g₂₃)`. -/
def TriplePoint (n : ℕ) : Type :=
  ReducedPoint n × GL (Fin n) ℂ

/-- The copies `1` and `3` of `B`. -/
abbrev outerHom (n : ℕ) : EquivGroup Unit n 3 →* EquivGroup Unit n 2 :=
  restrictHom Unit n (Fin.succAboveOrderEmb 1)

/-- The action `(Ad_(b₁) X, b₁ g₁₂ b₂⁻¹, b₂ g₂₃ b₃⁻¹, Ad_(b₃) Y)` of `B³`, with the weights of
`T_sc` on `X` and `Y`. -/
instance : SMul (EquivGroup Unit n 3) (TriplePoint n) where
  smul h p :=
    (.mk (((h.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) •
        ((h.2.1 0 : GL (Fin n) ℂ).val * p.1.X * ((h.2.1 0 : GL (Fin n) ℂ)⁻¹).val))
      ((h.2.1 0 : GL (Fin n) ℂ) * p.1.g * (h.2.1 1 : GL (Fin n) ℂ)⁻¹)
      (((h.2.2.1 ^ 2 * h.2.2.2 ^ 2 : ℂˣ) : ℂ) •
        ((h.2.1 2 : GL (Fin n) ℂ).val * p.1.Y * ((h.2.1 2 : GL (Fin n) ℂ)⁻¹).val))
      (ReducedPoint.upper_smul (outerHom n h) p.1)
      (ReducedPoint.strictlyUpper_smul (outerHom n h) p.1),
      (h.2.1 1 : GL (Fin n) ℂ) * p.2 * (h.2.1 2 : GL (Fin n) ℂ)⁻¹)

theorem triple_smul_X (h : EquivGroup Unit n 3) (p : TriplePoint n) :
    (h • p).1.X = (outerHom n h • p.1).X := by
  rw [ReducedPoint.smul_X]
  rfl

theorem triple_smul_Y (h : EquivGroup Unit n 3) (p : TriplePoint n) :
    (h • p).1.Y = (outerHom n h • p.1).Y := by
  rw [ReducedPoint.smul_Y]
  rfl

theorem triple_smul_g₁₂ (h : EquivGroup Unit n 3) (p : TriplePoint n) :
    (h • p).1.g = (h.2.1 0 : GL (Fin n) ℂ) * p.1.g * (h.2.1 1 : GL (Fin n) ℂ)⁻¹ :=
  rfl

theorem triple_smul_g₁₂_eq (h : EquivGroup Unit n 3) (p : TriplePoint n) :
    (h • p).1.g = (restrictHom Unit n Fin.castSuccOrderEmb h • p.1).g := by
  rw [ReducedPoint.smul_g]
  rfl

theorem triple_smul_g₂₃ (h : EquivGroup Unit n 3) (p : TriplePoint n) :
    (h • p).2 = (h.2.1 1 : GL (Fin n) ℂ) * p.2 * (h.2.1 2 : GL (Fin n) ℂ)⁻¹ :=
  rfl

instance : MulAction (EquivGroup Unit n 3) (TriplePoint n) where
  one_smul p := by
    refine Prod.ext (ReducedPoint.ext ?_ ?_ ?_) ?_
    · rw [triple_smul_X, map_one, one_smul]
    · simp [triple_smul_g₁₂]
    · rw [triple_smul_Y, map_one, one_smul]
    · simp [triple_smul_g₂₃]
  mul_smul h k p := by
    refine Prod.ext (ReducedPoint.ext ?_ ?_ ?_) ?_
    · rw [triple_smul_X, triple_smul_X, map_mul, mul_smul, ReducedPoint.smul_X,
        ReducedPoint.smul_X _ (k • p).1, triple_smul_X]
    · simp [triple_smul_g₁₂, mul_assoc]
    · rw [triple_smul_Y, triple_smul_Y, map_mul, mul_smul, ReducedPoint.smul_Y,
        ReducedPoint.smul_Y _ (k • p).1, triple_smul_Y]
    · simp [triple_smul_g₂₃, mul_assoc]

theorem comp_pair_mem {Z : Type*} {S : Subalgebra ℂ (Z → ℂ)} {u : Z → ReducedPoint n × GL (Fin n) ℂ}
    (h₁ : ∀ a ∈ reducedRing n, (fun z => a (u z).1) ∈ S)
    (h₂ : ∀ b ∈ regularFunctions (Fin n) ℂ, (fun z => b (u z).2) ∈ S)
    {f : ReducedPoint n × GL (Fin n) ℂ → ℂ}
    (hf : f ∈ prodRing (reducedRing n) (regularFunctions (Fin n) ℂ)) : (fun z => f (u z)) ∈ S := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    exacts [h₁ a ha, h₂ b hb]
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The space `𝒳̄_3 = 𝔟 × G² × 𝔫`, with the polynomials in the entries of `X`, `g₁₂`, `g₂₃` and `Y`
and in the inverse determinants. -/
def tripleSpace (n : ℕ) : BorelSpace Unit unitFunctions n 3 where
  Point := TriplePoint n
  ring := prodRing (reducedRing n) (regularFunctions (Fin n) ℂ)
  variety := isCoordinateRing_reducedRing.prod (isAlgebraicMonoid_regularFunctions _).2
  regular_inv _ _ := Algebra.mem_top
  regular_smul a ha := by
    have outer {a : ReducedPoint n → ℂ} (ha : a ∈ reducedRing n) (e : Fin 2 ↪o Fin 3) :
        (fun p : EquivGroup Unit n 3 × TriplePoint n => a (restrictHom Unit n e p.1 • p.2.1)) ∈
          prodRing (equivGroupRing unitFunctions n 3)
            (prodRing (reducedRing n) (regularFunctions (Fin n) ℂ)) :=
      prodRing_comp_map (restrictHom Unit n e) Prod.fst
        (fun _ => mem_equivGroupRing_comp_restrictHom e) (fun _ => fst_mem_prodRing)
        (reducedRing_smul ha)
    refine comp_pair_mem (u := fun p : EquivGroup Unit n 3 × TriplePoint n => p.1 • p.2)
      (fun a ha => comp_mk_mem (w := fun p : EquivGroup Unit n 3 × TriplePoint n => (p.1 • p.2).1)
        (fun i j => ?_) (fun i j => ?_) ?_ (fun i j => ?_) ha) (fun b hb => ?_) ha
    · simp only [triple_smul_X]
      exact outer (X_mem_reducedRing i j) (Fin.succAboveOrderEmb 1)
    · simp only [triple_smul_g₁₂_eq]
      exact outer (g_mem_reducedRing i j) Fin.castSuccOrderEmb
    · simp only [triple_smul_g₁₂_eq]
      exact outer detInv_mem_reducedRing Fin.castSuccOrderEmb
    · simp only [triple_smul_Y]
      exact outer (Y_mem_reducedRing i j) (Fin.succAboveOrderEmb 1)
    · exact prodRing_comp_map (fun h => h) Prod.snd (fun _ h => h) (fun _ => snd_mem_prodRing)
        (comp_conj_mem (Fin.succOrderEmb 2) hb)

/-- The coordinates `((X, g₁₂ g₂₃, Y), g₁₂)` of a point of `𝒳̄_3`. -/
def tripleEquiv : TriplePoint n ≃ ReducedPoint n × GL (Fin n) ℂ where
  toFun p := (.mk p.1.X (p.1.g * p.2) p.1.Y p.1.upper p.1.strictlyUpper, p.1.g)
  invFun p := (.mk p.1.X p.2 p.1.Y p.1.upper p.1.strictlyUpper, p.2⁻¹ * p.1.g)
  left_inv _ := Prod.ext (ReducedPoint.ext rfl rfl rfl) (inv_mul_cancel_left _ _)
  right_inv _ := Prod.ext (ReducedPoint.ext rfl (mul_inv_cancel_left _ _) rfl) rfl

theorem tripleEquiv_X (p : TriplePoint n) : (tripleEquiv p).1.X = p.1.X := rfl

theorem tripleEquiv_g (p : TriplePoint n) : (tripleEquiv p).1.g = p.1.g * p.2 := rfl

theorem tripleEquiv_Y (p : TriplePoint n) : (tripleEquiv p).1.Y = p.1.Y := rfl

theorem tripleEquiv_smul (h : EquivGroup Unit n 3) (p : TriplePoint n) :
    (tripleEquiv (h • p)).1 = outerHom n h • (tripleEquiv p).1 := by
  refine ReducedPoint.ext ?_ ?_ ?_
  · rw [tripleEquiv_X, triple_smul_X, ReducedPoint.smul_X, ReducedPoint.smul_X, tripleEquiv_X]
  · rw [tripleEquiv_g, triple_smul_g₁₂, triple_smul_g₂₃, ReducedPoint.smul_g, tripleEquiv_g]
    show _ = (h.2.1 0 : GL (Fin n) ℂ) * (p.1.g * p.2) * (h.2.1 2 : GL (Fin n) ℂ)⁻¹
    group
  · rw [tripleEquiv_Y, triple_smul_Y, ReducedPoint.smul_Y, ReducedPoint.smul_Y, tripleEquiv_Y]

theorem comp_tripleEquiv_mem {f : ReducedPoint n × GL (Fin n) ℂ → ℂ}
    (hf : f ∈ prodRing (reducedRing n) (regularFunctions (Fin n) ℂ)) :
    (fun p => f (tripleEquiv p)) ∈ (tripleSpace n).ring := by
  refine comp_pair_mem (u := tripleEquiv) (fun a ha => comp_mk_mem
    (w := fun p => (tripleEquiv p).1) (fun i j => fst_mem_prodRing (X_mem_reducedRing i j))
    (matrixMul_mem (fun i j => fst_mem_prodRing (g_mem_reducedRing i j))
      fun i j => snd_mem_prodRing (entry_mem i j)) ?_
    (fun i j => fst_mem_prodRing (Y_mem_reducedRing i j)) ha)
    (fun b hb => fst_mem_prodRing (comp_mem g_mem_reducedRing detInv_mem_reducedRing hb)) hf
  have e : (fun p : TriplePoint n => ((tripleEquiv p).1.g.val.det)⁻¹) =
      (fun p => (p.1.g.val.det)⁻¹) * fun p => (p.2.val.det)⁻¹ := funext fun p => by
    rw [tripleEquiv_g, Units.val_mul, Matrix.det_mul, mul_inv]
    rfl
  rw [e]
  exact mul_mem (fst_mem_prodRing detInv_mem_reducedRing) (snd_mem_prodRing detInv_mem)

theorem comp_tripleEquiv_symm_mem {f : TriplePoint n → ℂ} (hf : f ∈ (tripleSpace n).ring) :
    (fun p => f (tripleEquiv.symm p)) ∈
      prodRing (reducedRing n) (regularFunctions (Fin n) ℂ) := by
  refine comp_pair_mem (u := tripleEquiv.symm) (fun a ha => comp_mk_mem
    (w := fun p => (tripleEquiv.symm p).1) (fun i j => fst_mem_prodRing (X_mem_reducedRing i j))
    (fun i j => snd_mem_prodRing (entry_mem i j)) (snd_mem_prodRing detInv_mem)
    (fun i j => fst_mem_prodRing (Y_mem_reducedRing i j)) ha)
    (fun b hb => comp_mem (g := fun p => (tripleEquiv.symm p).2) (matrixMul_mem
      (fun i j => snd_mem_prodRing (regularFunctions_inv_mem (entry_mem i j)))
      fun i j => fst_mem_prodRing (g_mem_reducedRing i j)) ?_ hb) hf
  have e : (fun p : ReducedPoint n × GL (Fin n) ℂ => ((p.2⁻¹ * p.1.g).val.det)⁻¹) =
      (fun p => ((p.2⁻¹).val.det)⁻¹) * fun p => (p.1.g.val.det)⁻¹ := funext fun p => by
    rw [Units.val_mul, Matrix.det_mul, mul_inv]
    rfl
  exact e ▸ mul_mem (snd_mem_prodRing (regularFunctions_inv_mem detInv_mem))
    (fst_mem_prodRing detInv_mem_reducedRing)

/-- The projection `π̄₁₃ : 𝒳̄_3 → 𝒳̄_2`, with the fibre `G`. -/
def reducedProjection (n : ℕ) :
    BorelSpace.Projection (tripleSpace n) (reducedSpace n) where
  copy := 1
  fibre := groupSpace n
  equiv := tripleEquiv
  equiv_smul h p := Prod.ext (tripleEquiv_smul h p) (triple_smul_g₁₂ h p)
  ring_iff a := ⟨comp_tripleEquiv_symm_mem, fun ha =>
    (funext fun p => congrArg a (tripleEquiv.symm_apply_apply p) :
      (fun p => a (tripleEquiv.symm (tripleEquiv p))) = a) ▸ comp_tripleEquiv_mem ha⟩

end OblomkovRozansky.ReducedTriple

end
