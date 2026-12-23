import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Injectivity.Evaluation

/-!
# Entries of 2-arrows in a representation

An element of the ring of 2-arrows between finitely many paths acts between any two of them. The
entries multiply as matrices, and those of an element of the layer are those of its two factors,
the left one at the object reached by the right path.

## Main definitions

* `Canon.CategorifiedQuantumGroup.pathEntry`: the entry.

## Main statements

* `Canon.CategorifiedQuantumGroup.pathEntry_layerMap`: the entries of the layer.
-/

noncomputable section

open CategoryTheory TensorProduct

namespace Canon

universe u v w v' w'

variable {I : Type u} {X k : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  [Field k] {D : CartanDatum I} {R : RootDatum D X} {P : KLRParameters D k}
  {C : Type v} [Category.{w} C] [Preadditive C] [Linear k C]
  {C' : Type v'} [Category.{w'} C'] [Preadditive C'] [Linear k C']

namespace CategorifiedQuantumGroup

open TwoPresentation KLR SignedIndex
open GradedTwoQuiver hiding degree source target

open scoped Classical

variable {F : GeneratorMap (presentation R P) (TwoKacMoody.Brundan.A R P)}
  {A : TwoKacMoody.Action k C I} {lam : X} {M : C} {HasWeight : C → X → Prop}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {π : ι → SignedSequence I}

variable (F A M) in
/-- The morphism that an element of the ring of 2-arrows gives between two of the paths. -/
def pathEntry (a : (presentation R P).PathRing lam π) (s t : ι) :
    A.pathObj (π s) M ⟶ A.pathObj (π t) M :=
  actionHom F A lam M (π s) (π t)
    (((PathRing.mk_surjective a).choose : Matrix ι ι ((quiver R).DiagramAlgebra k)) s t)

variable (hF : F.Respects) (hA : A.IsRepresentation R.toGeneralized P.Q HasWeight)
  (hM : HasWeight M lam)

include hF hA hM

lemma actionHom_congr {x y : SignedSequence I} {a b : (quiver R).DiagramAlgebra k}
    (h : (presentation R P).Congr lam x y a b) :
    actionHom F A lam M x y a = actionHom F A lam M x y b := by
  rw [← sub_eq_zero, ← map_sub, actionHom_apply]
  exact hA.eval_relations hM (hF.relations h)

lemma pathEntry_mk (N : (presentation R P).pathMatrices π) (s t : ι) :
    pathEntry F A M (PathRing.mk (lam := lam) N) s t =
      actionHom F A lam M (π s) (π t) ((N : Matrix ι ι ((quiver R).DiagramAlgebra k)) s t) :=
  actionHom_congr hF hA hM
    (PathRing.mk_eq_iff.1 (PathRing.mk_surjective (PathRing.mk (lam := lam) N)).choose_spec s t)

lemma pathEntry_add (a b : (presentation R P).PathRing lam π) (s t : ι) :
    pathEntry F A M (a + b) s t = pathEntry F A M a s t + pathEntry F A M b s t := by
  obtain ⟨N, rfl⟩ := PathRing.mk_surjective a
  obtain ⟨N', rfl⟩ := PathRing.mk_surjective b
  rw [← map_add, pathEntry_mk hF hA hM, pathEntry_mk hF hA hM, pathEntry_mk hF hA hM]
  exact map_add _ _ _

lemma pathEntry_smul (c : k) (a : (presentation R P).PathRing lam π) (s t : ι) :
    pathEntry F A M (c • a) s t = c • pathEntry F A M a s t := by
  obtain ⟨N, rfl⟩ := PathRing.mk_surjective a
  rw [← map_smul, pathEntry_mk hF hA hM, pathEntry_mk hF hA hM]
  exact LinearMap.map_smul _ _ _

lemma pathEntry_zero (s t : ι) :
    pathEntry F A M (0 : (presentation R P).PathRing lam π) s t = 0 := by
  rw [← zero_smul k (0 : (presentation R P).PathRing lam π), pathEntry_smul hF hA hM, zero_smul]

/-- Entries multiply as matrices. -/
theorem pathEntry_mul (a b : (presentation R P).PathRing lam π) (s t : ι) :
    pathEntry F A M (a * b) s t = ∑ r, pathEntry F A M a s r ≫ pathEntry F A M b r t := by
  obtain ⟨N, rfl⟩ := PathRing.mk_surjective a
  obtain ⟨N', rfl⟩ := PathRing.mk_surjective b
  rw [← map_mul, pathEntry_mk hF hA hM]
  show actionHom F A lam M _ _ ((N.1 * N'.1) s t) = _
  rw [Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [pathEntry_mk hF hA hM, pathEntry_mk hF hA hM]
  exact actionHom_mul (N.2 s r) (N'.2 r t)

/-- The entries of a single diagram. -/
lemma pathEntry_single {s t : ι} {a : (quiver R).DiagramAlgebra k}
    (ha : a ∈ (quiver R).diagrams k (π s) (π t)) (s' t' : ι) :
    pathEntry F A M (PathRing.mk (lam := lam) (PathRing.single (S := presentation R P) s t a ha))
      s' t' = if s = s' ∧ t = t' then actionHom F A lam M (π s') (π t') a else 0 := by
  rw [pathEntry_mk hF hA hM]
  show actionHom F A lam M _ _ (Matrix.single s t a s' t') = _
  rw [Matrix.single_apply]
  split_ifs with h
  · rfl
  · exact map_zero _

lemma pathEntry_one (s : ι) :
    pathEntry F A M (1 : (presentation R P).PathRing lam π) s s = 𝟙 _ := by
  rw [← map_one (PathRing.mk (S := presentation R P) (lam := lam) (π := π)),
    pathEntry_mk hF hA hM]
  show actionHom F A lam M _ _ ((1 : Matrix ι ι ((quiver R).DiagramAlgebra k)) s s) = _
  rw [Matrix.one_apply_eq, actionHom_apply, map_one, TwoKacMoody.Action.eval_one]

section juxtaposed

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
  {π₁ : ι₁ → SignedSequence I}
  {π₂ : ι₂ → SignedSequence I} {mu : X}
  (hw : ∀ u, lam + (presentation R P).quiver.pathWeight (π₂ u) = mu)
  {B B' : Type*} [Ring B] [Algebra k B] [Ring B'] [Algebra k B']
  (φ : B →ₐ[k] (presentation R P).PathRing mu π₁)
  (ψ : B' →ₐ[k] (presentation R P).PathRing lam π₂)

/-- Side by side, the left factor acts at the object that the right path reaches. -/
theorem pathEntry_juxtaposeHom (b : B) (b' : B') (p q : ι₁ × ι₂) :
    pathEntry F A M (PathRing.juxtaposeHom hw φ ψ (b ⊗ₜ b')) p q =
      eqToHom (A.pathObj_append (π₁ p.1) (π₂ p.2) M) ≫
        pathEntry F A (A.pathObj (π₂ p.2) M) (φ b) p.1 q.1 ≫
          A.pathMap (π₁ q.1) (pathEntry F A M (ψ b') p.2 q.2) ≫
            eqToHom (A.pathObj_append (π₁ q.1) (π₂ q.2) M).symm := by
  obtain ⟨N, hN⟩ := PathRing.mk_surjective (φ b)
  obtain ⟨N', hN'⟩ := PathRing.mk_surjective (ψ b')
  have hμ : HasWeight (A.pathObj (π₂ p.2) M) mu := by
    have := hA.pathObj_weight (deg := TwoKacMoody.Generator.degree R) hM (π₂ p.2)
    have e := F.pathWeight_eq (π₂ p.2)
    rw [← hw p.2, e]
    exact this
  show pathEntry F A M (PathRing.juxtapose hw (φ b ⊗ₜ ψ b')) p q = _
  rw [← hN, ← hN', PathRing.juxtapose_mk, pathEntry_mk hF hA hM, pathEntry_mk hF hA hμ,
    pathEntry_mk hF hA hM]
  show actionHom F A lam M (π₁ p.1 ++ π₂ p.2) (π₁ q.1 ++ π₂ q.2)
    ((leftMatrix π₂ N.1 * rightMatrix π₁ N'.1) p q) = _
  rw [leftMatrix_mul_rightMatrix_apply]
  refine (actionHom_beside (N.2 p.1 q.1) (N'.2 p.2 q.2)).trans ?_
  rw [show lam + (quiver R).pathWeight (π₂ p.2) = mu from hw p.2]

end juxtaposed

/-- The entries of the layer: the upward factor at the object of the downward sequence, then the
downward factor. -/
theorem pathEntry_layerMap {ν ν' : I →₀ ℕ} (a : KLRAlgebra P ν) (b : KLRAlgebra P ν')
    (s t : Seq ν) (s' t' : Seq ν') :
    ∃ e₁ e₂, pathEntry F A M (layerMap R P lam ν ν' (a ⊗ₜ b)) (s, (s', ())) (t, (t', ())) =
      eqToHom e₁ ≫ pathEntry F A (A.pathObj (downwardSequence s') M)
          (upwardKLR R P (downwardWeight R lam ν') ν a) s t ≫
        A.pathMap (upwardSequence t)
          (pathEntry F A M (downwardKLR R P lam ν' b) s' t') ≫ eqToHom e₂ := by
  have he : ∀ {L L' : C} (e : L = L') (c : (presentation R P).PathRing
      (downwardWeight R lam ν') (upwardSequence (I := I) (ν := ν))),
      pathEntry F A L c s t = eqToHom (congrArg (A.pathObj _) e) ≫ pathEntry F A L' c s t ≫
        eqToHom (congrArg (A.pathObj _) e.symm) := by
    rintro L _ rfl c
    simp
  have hnil : A.pathObj (downwardSequence s' ++ emptyPaths (I := I) ()) M =
      A.pathObj (downwardSequence s') M := congrArg (A.pathObj · M) (List.append_nil _)
  obtain ⟨e₁, e₂, h⟩ : ∃ e₁ e₂, pathEntry F A M (PathRing.juxtaposeHom
      (π₂ := emptyPaths (I := I)) (seqWeight_emptyPaths (R := R) P lam)
      (downwardKLR R P lam ν') (AlgHom.id k (CircleRing R P lam)) (b ⊗ₜ 1)) (s', ()) (t', ()) =
        eqToHom e₁ ≫ pathEntry F A M (downwardKLR R P lam ν' b) s' t' ≫ eqToHom e₂ := by
    refine ⟨congrArg (A.pathObj · M) (List.append_nil _),
      (congrArg (A.pathObj · M) (List.append_nil _)).symm, ?_⟩
    rw [pathEntry_juxtaposeHom hF hA hM, AlgHom.id_apply, pathEntry_one hF hA hM,
      TwoKacMoody.Action.pathMap_id]
    simp
  refine ⟨(A.pathObj_append _ _ M).trans (congrArg (A.pathObj _) hnil),
    (congrArg (A.pathObj _)
      (congrArg (A.pathObj · M) (List.append_nil (downwardSequence t'))).symm).trans
      (A.pathObj_append _ _ M).symm, ?_⟩
  rw [layerMap_tmul]
  refine (pathEntry_juxtaposeHom hF hA hM (seqWeight_downward_empty (R := R) P lam ν')
    (upwardKLR R P (downwardWeight R lam ν') ν) _ a (b ⊗ₜ 1) (s, (s', ())) (t, (t', ()))).trans ?_
  rw [he hnil, h]
  simp only [TwoKacMoody.Action.pathMap_comp, TwoKacMoody.Action.pathMap_eqToHom, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- An element of the layer that the evaluation kills has entries killed by the functor. -/
theorem map_pathEntry_eq_zero (Φ : C ⥤ C') [Φ.Additive] [Φ.Linear k] {ν ν' : I →₀ ℕ}
    {x : LayerAlgebra P ν ν'}
    (h : (actionEval hF hA hM Φ ν ν').hom (layerMap R P lam ν ν' x) = 0)
    (s t : Seq ν × (Seq ν' × Unit)) :
    Φ.map (pathEntry F A M (layerMap R P lam ν ν' x) s t) = 0 := by
  obtain ⟨N, hN⟩ := PathRing.mk_surjective (layerMap R P lam ν ν' x)
  rw [← hN] at h ⊢
  rw [PathEval.hom_mk] at h
  rw [pathEntry_mk hF hA hM]
  suffices H : ∀ s' t', s' = s → t' = t → (actionEval hF hA hM Φ ν ν').map s' t'
      ((N : Matrix _ _ ((quiver R).DiagramAlgebra k)) s' t') = 0 from H s t rfl rfl
  intro s' t' hs ht
  obtain ⟨i, rfl⟩ := (Fintype.equivFin _).symm.surjective s'
  obtain ⟨j, rfl⟩ := (Fintype.equivFin _).symm.surjective t'
  exact ((actionEval hF hA hM Φ ν ν').matrixHom_apply N i j).symm.trans
    (congrFun (congrFun (congrArg MulOpposite.unop h) i) j)

end CategorifiedQuantumGroup

end Canon

end
