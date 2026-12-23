/-
Contractions along triangles, in the frames of the tetrahedral composites.
-/
import Canon.Lemmas.RelativeModular.StateSum.Algebra.Copairing
import Canon.Lemmas.RelativeModular.StateSum.Algebra.Symbol

/-!
# Contractions in the frames of tetrahedral composites

In the composite of a tetrahedron with ordered vertices the bent vectors sit in the frames that
start one vertex before or after the first vertex of `faceFrame`. The contraction along a face in
such a frame runs over dual bases in the sense of `IsTrivalentAmbidextrous.DualBases`, and these
resolve the identity when the third end runs over a complete system.

## Main results

* `RelativeModular.sum_copairing_turn`: a change of frame in a contraction.
* `RelativeModular.basesAt`, `RelativeModular.sum_basesAt_eq_id`.
* `RelativeModular.tetraSymbol_eq_ordered`: the symbol as the composite of the ordered vertices.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory StringDiagram

universe w₁ w v u

namespace RelativeModular

open PivotalCategoryB TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G]
  {𝒞 : G → ObjectProperty C} {X : Set G} {d : C → k}

attribute [local instance] leftDualPairing GenericEnd.pairing GenericEnd.pairing'

variable (hC : IsAmbidextrousSpherical k 𝒞 X d)

/-- A contraction written with the dual vectors of the next first vertex. -/
theorem sum_copairing_turn (x y z : GenericEnd k 𝒞 X)
    (F F' : TriangleVectors k 𝒞 X →ₗ[k] k) :
    ∑ r, F (triangleVec hC x y z r) * F' (triangleCovec hC x y z r) =
      ∑ s, F ((turnTriangles k 𝒞 X).symm (triangleVec hC y z x s)) *
        F' (turnTriangles k 𝒞 X (triangleCovec hC y z x s)) := by
  have h := congrArg (TensorProduct.lift ((LinearMap.mul k k).compl₁₂
    (F ∘ₗ (turnTriangles k 𝒞 X).symm.toLinearMap)
    (F' ∘ₗ (turnTriangles k 𝒞 X).toLinearMap))) (copairing_turn hC x y z)
  simpa using h.symm

/-- Three contractions written with the dual vectors of the next first vertices. -/
theorem sum_copairing_turn_three (x y z x₂ y₂ z₂ x₃ y₃ z₃ : GenericEnd k 𝒞 X)
    (P Q R : TriangleVectors k 𝒞 X →ₗ[k] TriangleVectors k 𝒞 X →ₗ[k] k) :
    ∑ a, ∑ b, ∑ c, P (triangleVec hC x y z a) (triangleVec hC x₂ y₂ z₂ b) *
        Q (triangleVec hC x₃ y₃ z₃ c) (triangleCovec hC x₂ y₂ z₂ b) *
        R (triangleCovec hC x₃ y₃ z₃ c) (triangleCovec hC x y z a) =
      ∑ a, ∑ c, ∑ b, P ((turnTriangles k 𝒞 X).symm (triangleVec hC y z x a))
            ((turnTriangles k 𝒞 X).symm (triangleVec hC y₂ z₂ x₂ b)) *
        Q ((turnTriangles k 𝒞 X).symm (triangleVec hC y₃ z₃ x₃ c))
            (turnTriangles k 𝒞 X (triangleCovec hC y₂ z₂ x₂ b)) *
        R (turnTriangles k 𝒞 X (triangleCovec hC y₃ z₃ x₃ c))
            (turnTriangles k 𝒞 X (triangleCovec hC y z x a)) := by
  let τ := turnTriangles k 𝒞 X
  calc
    _ = ∑ a, ∑ b, ∑ c, P (triangleVec hC x y z a) (triangleVec hC x₂ y₂ z₂ b) *
        Q (τ.symm (triangleVec hC y₃ z₃ x₃ c)) (triangleCovec hC x₂ y₂ z₂ b) *
        R (τ (triangleCovec hC y₃ z₃ x₃ c)) (triangleCovec hC x y z a) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have h := sum_copairing_turn hC x₃ y₃ z₃ (Q.flip (triangleCovec hC x₂ y₂ z₂ b))
        (R.flip (triangleCovec hC x y z a))
      simp only [LinearMap.flip_apply] at h
      simp only [mul_assoc, ← Finset.mul_sum]
      exact congrArg _ h
    _ = ∑ a, ∑ c, ∑ b, P (triangleVec hC x y z a) (τ.symm (triangleVec hC y₂ z₂ x₂ b)) *
        Q (τ.symm (triangleVec hC y₃ z₃ x₃ c)) (τ (triangleCovec hC y₂ z₂ x₂ b)) *
        R (τ (triangleCovec hC y₃ z₃ x₃ c)) (triangleCovec hC x y z a) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_comm.trans
        (Finset.sum_congr rfl fun c _ => ?_)
      simp only [← Finset.sum_mul]
      exact congrArg (· * _) (sum_copairing_turn hC x₂ y₂ z₂ (P (triangleVec hC x y z a))
        (Q (τ.symm (triangleVec hC y₃ z₃ x₃ c))))
    _ = _ := by
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [mul_right_comm _ (Q _ _)]
      simp only [← Finset.sum_mul]
      exact congrArg (· * _) (sum_copairing_turn hC x y z
        (P.flip (τ.symm (triangleVec hC y₂ z₂ x₂ b)))
        (R (τ (triangleCovec hC y₃ z₃ x₃ c))))

omit hC [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C] [AddCommGroup G] in
/-- A multilinear map in two of its places. -/
noncomputable def twoSlots (m : MultilinearMap k (fun _ : Fin 4 => TriangleVectors k 𝒞 X) k)
    (v : Fin 4 → TriangleVectors k 𝒞 X) (i j : Fin 4) (hij : i ≠ j) :
    TriangleVectors k 𝒞 X →ₗ[k] TriangleVectors k 𝒞 X →ₗ[k] k where
  toFun a := m.toLinearMap (Function.update v i a) j
  map_add' a a' := LinearMap.ext fun b => by
    simp [Function.update_comm hij]
  map_smul' r a := LinearMap.ext fun b => by
    simp [Function.update_comm hij]

/-- Dual bases at a triangle with the reversed second end given. -/
noncomputable def basesAt (x y z x' y' z' : GenericEnd k 𝒞 X) (hx : x.flip = x')
    (hy : y.flip = y') (hz : z.flip = z') :
    hC.isTrivalentAmbidextrous.DualBases (y'.isGenericSimple_obj hC) (x.obj ⊗ z.obj) where
  card := triangleRank hC x y z
  into r := splitAt x y z y' hy (triangleVec hC x y z r x y z)
  out r := mergeAt x z x' y' z' hx hz (triangleCovec hC x y z r z' y' x')
  value_comp r s := by
    subst hx hy hz
    exact trianglePairing_vec hC x y z r s
  expand_into g := by
    subst hx hy hz
    have h := (isAtTriangle_single ((splitEquiv k (A := x.obj) (B := z.obj) (D := y.obj)
        y.flip.obj).symm g)).expand hC
    have h' := congrArg (fun v => splitAt x y z _ rfl (v x y z)) h
    simp only [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, singleTriangle_self] at h'
    refine (((splitEquiv k (A := x.obj) (B := z.obj) (D := y.obj) y.flip.obj).apply_symm_apply
        g).symm.trans h').trans
      (Finset.sum_congr rfl fun r _ => congrArg (· • _) ?_)
    rw [trianglePairing_apply, singleTriangle_self,
      ← hC.isTrivalentAmbidextrous.value_eq_mul_endScalar (y.flip.isGenericSimple_obj hC)]
    exact congrArg
      (fun f => hC.isTrivalentAmbidextrous.value (y.flip.isGenericSimple_obj hC) (f ≫ _))
      ((splitEquiv k (A := x.obj) (B := z.obj) (D := y.obj) y.flip.obj).apply_symm_apply g)
  expand_out f := by
    subst hx hy hz
    have h := (isAtTriangle_single ((mergeEquiv k (X := x.obj) (Z := z.obj)).symm f)).expand_flip
      (x := x) (y := y) (z := z) hC
    have h' := congrArg
      (fun v => mergeAt x z x.flip y.flip z.flip rfl rfl (v z.flip y.flip x.flip)) h
    simp only [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, singleTriangle_self] at h'
    refine (((mergeEquiv k (X := x.obj) (Z := z.obj)).apply_symm_apply f).symm.trans h').trans
      (Finset.sum_congr rfl fun r _ => congrArg (· • _) ?_)
    rw [trianglePairing_apply, singleTriangle_self,
      ← hC.isTrivalentAmbidextrous.value_eq_mul_endScalar (y.flip.isGenericSimple_obj hC)]
    exact congrArg
      (fun f => hC.isTrivalentAmbidextrous.value (y.flip.isGenericSimple_obj hC) (_ ≫ f))
      ((mergeEquiv k (X := x.obj) (Z := z.obj)).apply_symm_apply f)

/-- Over a complete system the dual bases resolve the identity of a product of generic degree. -/
theorem sum_basesAt_eq_id {g : G} {S : Finset (GenericEnd k 𝒞 X)}
    (hS : IsCompleteSystem k 𝒞 X g S) (hg : g ∉ X) (x z x' z' : GenericEnd k 𝒞 X)
    (hx : x.flip = x') (hz : z.flip = z') (hxz : x.deg + z.deg = g) :
    ∑ j : S, d j.1.obj • ∑ r,
        (basesAt hC x j.1.flip z x' j.1 z' hx j.1.flip_flip hz).out r ≫
          (basesAt hC x j.1.flip z x' j.1 z' hx j.1.flip_flip hz).into r =
      𝟙 (x.obj ⊗ z.obj) := by
  obtain ⟨n, W, b, hb, ⟨hl⟩, hW⟩ := hC.generic_semisimple g hg (x.obj ⊗ z.obj)
    (hxz ▸ hC.grading.tensor_mem (x.mem_deg hC) (z.mem_deg hC))
  refine FurtherTheory.IsTrivalentAmbidextrous.sum_dualBases (h := hC.isTrivalentAmbidextrous)
    (fun U V hU hV he f => ?_) (fun j : S => j.1.isGenericSimple_obj hC)
    (fun i j hij => ⟨fun e => ?_⟩)
    (fun t => b.ι t ≫ eqToHom hb) (fun t => eqToHom hb.symm ≫ b.π t) ?_ (fun t => ?_) _
  · by_contra hf
    have := hC.isIso_of_ne_zero hU hV f hf
    exact he.false (asIso f)
  · exact hij (Subtype.ext (hS.2.1 _ i.2 _ j.2 e))
  · calc ∑ t, (eqToHom hb.symm ≫ b.π t) ≫ b.ι t ≫ eqToHom hb
        = eqToHom hb.symm ≫ (∑ t, b.π t ≫ b.ι t) ≫ eqToHom hb := by
          simp [Preadditive.comp_sum, Preadditive.sum_comp]
      _ = _ := by rw [IsBilimit.total hl]; simp
  · obtain ⟨j, hj, e⟩ := hS.2.2 (W t) (hW t).1 (hW t).2
    exact ⟨⟨j, hj⟩, e⟩

/-- The symbol as the composite with the vertices in increasing order: the six colours and their
reversals are named. -/
theorem tetraSymbol_eq_ordered {e : Fin 4 → Fin 4 → GenericEnd k 𝒞 X}
    (he : ∀ a b, a ≠ b → e b a = (e a b).flip) (v : Fin 4 → TriangleVectors k 𝒞 X) :
    tetraSymbol hC e v =
      hC.isTrivalentAmbidextrous.value ((e 0 3).isGenericSimple_obj hC) (tetraComp
      (splitAt (e 1 3) (e 3 0) (e 0 1) (e 0 3) (he 3 0 (by decide)).symm
        (turnTriangles k 𝒞 X (v 2) _ _ _))
      (splitAt (e 2 3) (e 3 1) (e 1 2) (e 1 3) (he 3 1 (by decide)).symm
        (turnTriangles k 𝒞 X (v 0) _ _ _))
      (mergeAt (e 1 2) (e 0 1) (e 2 1) (e 0 2) (e 1 0) (he 1 2 (by decide)).symm
        (he 0 1 (by decide)).symm ((turnTriangles k 𝒞 X).symm (v 3) _ _ _))
      (mergeAt (e 2 3) (e 0 2) (e 3 2) (e 0 3) (e 2 0) (he 2 3 (by decide)).symm
        (he 0 2 (by decide)).symm ((turnTriangles k 𝒞 X).symm (v 1) _ _ _))) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 2 1
  have hn : ∀ a j, σ (faceFrame a j) = faceFrame (σ a) (j + ![0, 1, 2, 1] a) := by
    decide +kernel
  rw [← tetraSymbol_relabel hC e he σ ![0, 1, 2, 1] hn v,
    tetraSymbol_eq_tetraComp hC (fun a b h => he _ _ (σ.injective.ne h)),
    hC.isTrivalentAmbidextrous.value_eq_mul_endScalar ((e 0 3).isGenericSimple_obj hC)]
  have h2 : ∀ w : TriangleVectors k 𝒞 X, turnTriangles k 𝒞 X (turnTriangles k 𝒞 X w) =
      (turnTriangles k 𝒞 X).symm w := fun w => by
    rw [LinearEquiv.eq_symm_apply, turnTriangles_three]
  have hs : ∀ a, σ a = ![2, 0, 1, 3] a := by decide +kernel
  simp only [hs]
  rw [← h2, ← h2]
  rfl

end RelativeModular
