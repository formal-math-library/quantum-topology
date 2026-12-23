import Canon.Lemmas.TensorCat.GroupTheoretical.CenterLines
import Canon.Lemmas.TensorCat.MignardSchauenburg.Transport
import Canon.TensorCat.VecG.Pivotal

/-!
# Matrix entries of braidings and shifts in the centre of `Vec_G^ω`

The braiding and the double braiding of two central objects in terms of the matrices of their
half-braidings at lines; the matrix of a shift of a diagonal morphism `η ⊗ X ⟶ X` out of a
one-dimensional `η`; polynomials in an endomorphism with a diagonal matrix.
-/

universe u v

open CategoryTheory MonoidalCategory groupCohomology

namespace TensorCat

namespace VecG

open DrinfeldCenter

variable {k : Type u} [CommRing k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}

/-- The matrix of the underlying morphism of a morphism of the centre. -/
noncomputable abbrev centerMat {X Y : DrinfeldCenter (VecG k ω)} (f : X ⟶ Y) :
    Matrix (centerι X) (centerι Y) k :=
  mat ((forget (VecG k ω)).map f)

/-- The entries of the braiding of two central objects. -/
theorem centerMat_braiding (X Y : DrinfeldCenter (VecG k ω)) (i : centerι X) (y : centerι Y)
    (y' : centerι Y) (j : centerι X) :
    centerMat (β_ X Y).hom (i, y) (y', j) =
      if y = y' then centerLineMat X (centerDeg Y y) i j else 0 :=
  mat_halfBraiding X _ i y y' j

/-- The entries of the double braiding of two central objects. -/
theorem centerMat_doubleBraiding (X Y : DrinfeldCenter (VecG k ω)) (i i' : centerι X)
    (y y' : centerι Y) :
    centerMat ((β_ X Y).hom ≫ (β_ Y X).hom) (i, y) (i', y') =
      centerLineMat X (centerDeg Y y) i i' * centerLineMat Y (centerDeg X i') y y' := by
  classical
  unfold centerMat
  rw [Functor.map_comp]
  refine (mat_comp_tensor_apply _ _ _ _ _ _).trans ?_
  refine (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
    congrArg₂ (· * ·) (centerMat_braiding X Y i y b a) (centerMat_braiding Y X b a i' y')).trans ?_
  refine (Fintype.sum_eq_single y fun b hb => Finset.sum_eq_zero fun a _ => ?_).trans ?_
  · rw [if_neg (Ne.symm hb), zero_mul]
  refine (Fintype.sum_eq_single i' fun a ha => ?_).trans ?_
  · rw [if_neg ha, mul_zero]
  rw [if_pos rfl, if_pos rfl]

/-- The product of a Kronecker delta with another one. -/
theorem ite_mul_ite_one {α β : Type*} (a a' : α) (b b' : β) (x : k)
    {_ : Decidable (a = a')} {_ : Decidable (b = b')} {_ : Decidable (a = a' ∧ b = b')} :
    (if a = a' then x else 0) * (if b = b' then 1 else 0) =
      if a = a' ∧ b = b' then x else 0 := by
  by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> simp [h1, h2]

/-- A triple sum that has one non-zero term. -/
theorem sum_sum_sum_eq_single {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → k) (a : α) (b : β) (c : γ)
    (h : ∀ a' b' c', ¬(a' = a ∧ b' = b ∧ c' = c) → f a' b' c' = 0) :
    ∑ a', ∑ b', ∑ c', f a' b' c' = f a b c := by
  rw [Fintype.sum_eq_single a fun a' ha => Finset.sum_eq_zero fun b' _ =>
      Finset.sum_eq_zero fun c' _ => h a' b' c' fun h' => ha h'.1,
    Fintype.sum_eq_single b fun b' hb => Finset.sum_eq_zero fun c' _ =>
      h a b' c' fun h' => hb h'.2.1,
    Fintype.sum_eq_single c fun c' hc => h a b c' fun h' => hc h'.2.2]

open scoped Classical in
/-- The shift of a diagonal morphism `η ⊗ X ⟶ X` out of a one-dimensional `η` that acts trivially
at the degrees of `X`: up to the scalar on the second factor it is diagonal, with the scalar on
the first factor. -/
theorem centerMat_isShift {η X : DrinfeldCenter (VecG k ω)} {φ : η ⊗ X ⟶ X}
    {R : End (X ⊗ X)} (h : IsShift φ R) (e₀ : centerι η) (he : ∀ e : centerι η, e = e₀)
    (c : centerι X → k) (hφ : ∀ i i', centerMat φ (e₀, i) i' = if i = i' then c i else 0)
    (hη : ∀ i, centerLineMat η (centerDeg X i) e₀ e₀ = 1)
    (hω : ∀ i y, ω.1 (centerDeg X i) (centerDeg η e₀) (centerDeg X y) = 1)
    (i y i' y' : centerι X) :
    c y * centerMat R (i, y) (i', y') = if i = i' ∧ y = y' then c i else 0 := by
  have e := congrArg (fun f : (η ⊗ X) ⊗ X ⟶ X ⊗ X =>
    mat ((forget (VecG k ω)).map f) ((e₀, i), y) (i', y')) h
  simp only [Functor.map_comp] at e
  have hL : mat ((forget (VecG k ω)).map (φ ▷ X)) ((e₀, i), y) (i', y') =
      if i = i' ∧ y = y' then c i else 0 :=
    ((mat_whiskerRight_apply ((forget (VecG k ω)).map φ) _ _ _ _ _).trans
      (congrArg (· * _) (hφ i i'))).trans (ite_mul_ite_one i i' y y' (c i))
  refine ((hL.symm.trans e).trans ?_).symm
  refine (mat_comp_tensor₃_apply ((forget (VecG k ω)).obj X) ((forget (VecG k ω)).obj η)
    ((forget (VecG k ω)).obj X) _ _ _ _).trans ?_
  refine (sum_sum_sum_eq_single _ i e₀ y fun a b w hne => ?_).trans ?_
  · refine mul_eq_zero_of_left ?_ _
    refine (mat_whiskerRight_apply ((forget (VecG k ω)).map (β_ η X).hom) _ _ _ _ _).trans ?_
    refine (congrArg (· * _) (centerMat_braiding η X e₀ i a b)).trans ?_
    by_cases h1 : i = a
    · exact mul_eq_zero_of_right _ (if_neg fun h2 => hne ⟨h1.symm, he b, h2.symm⟩)
    · exact mul_eq_zero_of_left (if_neg h1) _
  refine (congrArg₂ (· * ·) ((mat_whiskerRight_apply ((forget (VecG k ω)).map (β_ η X).hom)
    _ _ _ _ _).trans ((congrArg₂ (· * ·) ((centerMat_braiding η X e₀ i i e₀).trans
      ((if_pos rfl).trans (hη i))) (if_pos rfl)).trans (one_mul 1))) ?_).trans (one_mul _)
  refine (mat_associator_hom_comp _ _ _ _ _ _).trans ?_
  refine (congrArg₂ (· * ·) (congrArg Units.val (hω i y) |>.trans Units.val_one)
    (mat_whiskerLeft_comp _ _ _ _)).trans ((one_mul _).trans ?_)
  refine (Fintype.sum_eq_single y fun z hz => ?_).trans ?_
  · exact mul_eq_zero_of_left ((hφ y z).trans (if_neg (Ne.symm hz))) _
  · exact congrArg (· * _) ((hφ y y).trans (if_pos rfl))

open scoped Classical in
/-- A polynomial in an endomorphism with a diagonal matrix has the diagonal matrix of the values
of the polynomial. -/
theorem centerMat_aeval {k : Type u} [Field k] {ω : mulCocycles₃ G kˣ}
    {X : DrinfeldCenter (VecG k ω)} (R : End X) (r : centerι X → k)
    (hR : ∀ p q, centerMat R p q = if p = q then r p else 0) (P : Polynomial k)
    (p q : centerι X) :
    centerMat (Polynomial.aeval R P) p q = if p = q then P.eval (r p) else 0 := by
  classical
  induction P using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add]
    refine (congrFun (congrFun ((congrArg mat (forget_map_add _ _)).trans (mat_add _ _)) p) q).trans
      ?_
    rw [Matrix.add_apply]
    refine (congrArg₂ (· + ·) ha hb).trans ?_
    by_cases h : p = q <;> simp [h]
  | monomial n a =>
    have hn : ∀ p q, centerMat (R ^ n) p q = if p = q then r p ^ n else 0 := by
      induction n with
      | zero =>
        intro p q
        simp only [pow_zero]
        exact (congrArg (fun f => mat f p q) ((forget (VecG k ω)).map_id X)).trans
          (mat_id_apply _ p q)
      | succ m hm =>
        intro p q
        rw [pow_succ]
        change mat ((forget (VecG k ω)).map (R ≫ R ^ m)) p q = _
        rw [Functor.map_comp, mat_comp_apply]
        refine (Finset.sum_congr rfl fun z _ => congrArg₂ (· * ·) (hR p z) (hm z q)).trans ?_
        by_cases h : p = q <;> simp [h, pow_succ']
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    refine (congrFun (congrFun ((congrArg mat (forget_map_smul k a _)).trans (mat_smul _ _)) p)
      q).trans ?_
    rw [Matrix.smul_apply]
    refine (congrArg (a • ·) (hn p q)).trans ?_
    by_cases h : p = q <;> simp [h]

/-- The matrix at a line of a tensor product of any two central objects. -/
theorem centerLineMat_tensor_apply (X Y : DrinfeldCenter (VecG k ω)) (g : G) (a : centerι X)
    (b : centerι Y) (c : centerι X) (d : centerι Y) :
    centerLineMat (X ⊗ Y) g (a, b) (c, d) =
      ((ω.1 (centerDeg X a) (centerDeg Y b) g * (ω.1 (centerDeg X a) g (centerDeg Y d))⁻¹ *
          ω.1 g (centerDeg X c) (centerDeg Y d) : kˣ) : k) *
        (centerLineMat X g a c * centerLineMat Y g b d) := by
  classical
  refine (congrArg (fun e => mat e ((a, b), PUnit.unit) (PUnit.unit, (c, d)))
    (halfBraiding_tensorObj X Y (single k ω g))).trans ?_
  refine (mat_associator_hom_comp _ _ _ _ _ _).trans ?_
  refine (congrArg (_ * ·) (mat_comp_tensor_apply _ _ _ _ _ _)).trans ?_
  refine (congrArg (_ * ·) ((Fintype.sum_eq_single a fun a' ha =>
    Finset.sum_eq_zero fun q _ => ?_).trans (Fintype.sum_eq_single (PUnit.unit, d) fun q hq =>
      ?_))).trans ?_
  · refine mul_eq_zero_of_left ?_ _
    exact (mat_whiskerLeft_apply ((forget (VecG k ω)).obj X)
      (halfBraiding Y (single k ω g)).hom a a' (b, PUnit.unit) q).trans
        (mul_eq_zero_of_left (if_neg (Ne.symm ha)) _)
  · obtain ⟨⟨⟩, z⟩ := q
    refine mul_eq_zero_of_right _ ((mat_associator_inv_comp _ _ _ _ _ _).trans
      (mul_eq_zero_of_right _ ((mat_comp_associator_hom _ _ _ _ _ _).trans
        (mul_eq_zero_of_left ((mat_whiskerRight_apply (halfBraiding X (single k ω g)).hom _
          (a, PUnit.unit) (PUnit.unit, c) z d).trans (mul_eq_zero_of_right _ (if_neg ?_))) _))))
    exact fun hz => hq (by rw [hz])
  refine (congrArg₂ (fun x y => (ω.1 (centerDeg X a) (centerDeg Y b) g : k) * (x * y))
    ((mat_whiskerLeft_apply ((forget (VecG k ω)).obj X)
      (halfBraiding Y (single k ω g)).hom a a (b, PUnit.unit) (PUnit.unit, d)).trans
        ((congrArg (· * _) (if_pos rfl)).trans (one_mul _)))
    ((mat_associator_inv_comp _ _ _ _ _ _).trans (congrArg (_ * ·)
      ((mat_comp_associator_hom _ _ _ _ _ _).trans (congrArg (· * _)
        ((mat_whiskerRight_apply (halfBraiding X (single k ω g)).hom _ (a, PUnit.unit)
          (PUnit.unit, c) d d).trans ((congrArg (_ * ·) (if_pos rfl)).trans (mul_one _)))))))).trans
    ?_
  change (ω.1 (centerDeg X a) (centerDeg Y b) g : k) * (centerLineMat Y g b d *
    ((((ω.1 (centerDeg X a) g (centerDeg Y d))⁻¹ : kˣ) : k) *
      (centerLineMat X g a c * (ω.1 g (centerDeg X c) (centerDeg Y d) : k)))) = _
  push_cast
  ring

end VecG

end TensorCat
