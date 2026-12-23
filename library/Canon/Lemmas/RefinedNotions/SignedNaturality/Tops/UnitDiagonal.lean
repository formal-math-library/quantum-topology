/-
Triangular matrices of signed triangles with units on the diagonal.
-/
import Canon.Lemmas.FloerAnalysis.HS.SmallTranslateIso
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Maps

/-!
# Matrices with units on the diagonal

A matrix that is triangular along a bijection of the indices, with units on the diagonal, has a
bijective map.  The signed triangles through the top corner of circles and a small translate of them
have such a matrix, as soon as those from each generator to its translate count a unit.

## Main definitions

* `RefinedNotions.SignedNaturality.HasUnitDiagonal`: triangular matrices with units on the diagonal.

## Main results

* `RefinedNotions.SignedNaturality.HasUnitDiagonal.bijective`: their maps are bijective.
* `RefinedNotions.SignedNaturality.SignRule.hasUnitDiagonal_of_translate`: small translates.
-/

open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace RefinedNotions.SignedNaturality

section Matrix

variable {R G G' : Type*} [CommRing R]

/-- Along a bijection of the indices the entries of the matrix are units on the diagonal, and those
off the diagonal form no cycle. -/
def HasUnitDiagonal (c : G → G' → R) : Prop :=
  ∃ e : G ≃ G', (∀ x, IsUnit (c x (e x))) ∧
    ∀ x, ¬ Relation.TransGen (fun y z => y ≠ z ∧ c y (e z) ≠ 0) x x

variable {c : G → G' → R}

/-- **The map of a triangular matrix** with units on the diagonal is bijective. -/
theorem HasUnitDiagonal.bijective [Finite G] (h : HasUnitDiagonal c) :
    Function.Bijective (matrixMap c) := by
  obtain ⟨e, hu, hc⟩ := h
  have : Finite G' := .of_equiv G e
  choose u hu using hu
  let w : G' → Rˣ := fun v => (u (e.symm v))⁻¹
  have hw : ∀ s v, matrixMap (fun x v => c x v * w v) s v = matrixMap c s v * w v := fun s v => by
    have := Fintype.ofFinite G
    simp only [matrixMap_apply, finsum_eq_sum_of_fintype, Finset.sum_mul, mul_assoc]
  have key : Function.Bijective (matrixMap fun x v => c x v * (w v : R)) := by
    have hd : ∀ x v, matrixMap (fun x v => c x v * (w v : R)) (Finsupp.single x 1) v =
        c x v * w v := fun x v => by rw [matrixMap_single_apply, one_mul]
    exact HS.bijective_of_acyclic e _ (fun x => by simp [hd, w, ← hu]) fun x hx =>
      hc x (Relation.TransGen.mono (fun y z hyz => ⟨hyz.1, fun h0 => hyz.2 (by
        rw [hd, h0, zero_mul])⟩) _ _ hx)
  refine ⟨fun s t hst => key.1 (Finsupp.ext fun v => ?_), fun t => ?_⟩
  · rw [hw, hw, hst]
  · obtain ⟨s, hs⟩ := key.2 (Finsupp.equivFunOnFinite.symm fun v => t v * w v)
    refine ⟨s, Finsupp.ext fun v => (w v).isUnit.mul_right_cancel ?_⟩
    rw [← hw, hs, Finsupp.equivFunOnFinite_symm_apply_apply]

/-- Some rows and columns that the entries respect. -/
theorem HasUnitDiagonal.restrict [Nontrivial R] (h : HasUnitDiagonal c) {S : Set G} {S' : Set G'}
    (hS : ∀ x v, c x v ≠ 0 → (x ∈ S ↔ v ∈ S')) :
    HasUnitDiagonal fun (x : S) (v : S') => c x v := by
  obtain ⟨e, hu, hc⟩ := h
  refine ⟨e.subtypeEquiv fun x => hS x _ (hu x).ne_zero, fun x => hu x, fun x hx => hc x ?_⟩
  exact Relation.TransGen.lift (p := fun y z => y ≠ z ∧ c y (e z) ≠ 0) Subtype.val
    (fun y z hyz => ⟨fun h => hyz.1 (Subtype.ext h), hyz.2⟩) _ _ hx

end Matrix

section Rigid

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {i j l : Fin N}

/-- Triangles that count are rigid and avoid the basepoint. -/
theorem mem_rigidTriangles (hk : D.k = 1) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {K : D.FamilyOn} {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    (t : {t : Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) K x y v //
      IsTriangleMultiplicity (D.w m) t.1.1 0}) : t.1.2.1 ∈ rigidTriangles (range ∘ D.curve i)
        (range ∘ D.curve j) (range ∘ D.curve l) D.w K x.1 y.1 v.1 := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  refine ⟨t.1.1.1, fun m' n => ?_, fun μ => ?_, t.1.2.2⟩
  · rw [Subsingleton.elim m' m]
    exact ⟨fun h => (existsUnique_isTriangleMultiplicity (D.w_notMem_circle' m i)
      (D.w_notMem_circle' m j) (D.w_notMem_circle' m l) t.1.1.1).unique h t.2, fun h => h ▸ t.2⟩
  · exact ⟨fun h => (Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
      (D.transverse j l hjl) (D.transverse i l hil) t.1.1.1).unique h t.1.1.2, fun h => h ▸ t.1.1.2⟩

/-- Where the triangles count there are some. -/
theorem SignRule.nonempty_rigidTriangles {σ : SignRule D.Surface D.d} (hk : D.k = 1) (hij : i ≠ j)
    (hjl : j ≠ l) (hil : i ≠ l) {K : D.FamilyOn} {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} (h : σ.triangles m K x y v ≠ 0) :
    (rigidTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K x.1 y.1
      v.1).Nonempty := by
  by_contra hno
  exact h (finsum_eq_zero_of_forall_eq_zero fun t =>
    (hno ⟨_, mem_rigidTriangles hk hij hjl hil t⟩).elim)

end Rigid

variable {Q : MultiDiagram 4}

/-- **The triangles of a small translate**: it is enough that those from each generator to its
translate count a unit. -/
theorem SignRule.hasUnitDiagonal_of_translate (σ : SignRule Q.Surface Q.d) (hk : Q.k = 1)
    (m : Fin Q.k) (Δ : MultiAnalyticData Q) {J₁ J₂ J₃ : Q.PathOn} {T : ℝ} {K : Q.FamilyOn}
    (hK : IsTriangleFamily (range ∘ Q.curve 0) (range ∘ Q.curve 1) (range ∘ Q.curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ T K) {θ'' : Q.Generator 1 3} {E : Set Q.Surface}
    {e : Q.Generator 0 1 ≃ Q.Generator 0 3}
    (htr : HS.HasTranslateTriangles (Q.curve 0) (Q.curve 1) (Q.curve 3) (range Q.w) E θ''.1 e)
    (hu : ∀ x, IsUnit (σ.triangles m K x θ'' (e x))) :
    HasUnitDiagonal fun (x : Q.Generator 0 1) (v : Q.Generator 0 3) =>
      σ.triangles m K x θ'' v := by
  refine ⟨e, hu, fun x hx => htr.acyclic x (Relation.TransGen.mono (fun y z hyz => ⟨hyz.1, ?_⟩) _ _
    hx)⟩
  obtain ⟨u, ψ, hψ, -, hu⟩ := SignRule.nonempty_rigidTriangles hk (by decide) (by decide)
    (by decide) hyz.2
  obtain ⟨f, hf, hw, hpos, -⟩ := HS.exists_nonneg_domain_of_mem_moduli (D := Q) (i := 0) (j := 1)
    (l := 3) Δ hK hψ hu
  exact ⟨f, hf, hw, hpos⟩

end RefinedNotions.SignedNaturality
