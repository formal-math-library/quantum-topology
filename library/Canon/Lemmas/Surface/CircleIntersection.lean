/-
Intersection numbers of closed curves in an oriented manifold, and of the coordinate circles of
the torus.
-/
import Canon.Surface.Torus
import Canon.Lemmas.Manifold.Intersection
import Canon.Lemmas.Surface.TorusOrientation

/-!
# Intersection numbers of closed curves

A closed curve is a map from the circle, which is oriented counterclockwise.  The first part of
this file is about two closed curves in an oriented manifold: exchanging them changes the sign
of their intersection number, the number is zero unless the manifold is a surface, and for
transverse curves of class `C¹` in a Hausdorff surface it is a finite sum of signs `1` and `-1`.

The second part computes examples on the torus `Circle × Circle` with its standard orientation.
The horizontal circle `z ↦ (z, c)` and the vertical circle `w ↦ (d, w)`, each run
counterclockwise, meet in the single point `(d, c)`, and they meet there transversally.  Their
intersection number is `1` for the horizontal circle followed by the vertical one and `-1` in
the other order; two different horizontal circles, or two different vertical circles, are
disjoint.
-/

open scoped Manifold
open Module

noncomputable section

namespace Manifold

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]

omit [FiniteDimensional ℝ EA] [IsManifold IA 1 A] [FiniteDimensional ℝ EB] [IsManifold IB 1 B]
  [IsManifold IN 1 N] in
/-- Transversality does not depend on the order of the two maps. -/
theorem Transverse.symm {f : A → N} {g : B → N} (h : Transverse IA IB IN f g) :
    Transverse IB IA IN g f := by
  intro b a hba
  rw [sumDeriv_swap]
  exact (h a b hba.symm).comp (LinearEquiv.prodComm ℝ EB EA).surjective

omit [FiniteDimensional ℝ EA] [IsManifold IA 1 A] [IsManifold IN 1 N] in
/-- The chain rule for a map precomposed with a bijection of a manifold that is differentiable
in both directions: it holds also where the map is not differentiable, both sides being zero. -/
theorem mfderiv_comp_equiv (φ : A ≃ A) (hφ : MDifferentiable IA IA φ)
    (hφ' : MDifferentiable IA IA φ.symm) (f : A → N) (a : A) :
    mfderiv IA IN (f ∘ φ) a = (mfderiv IA IN f (φ a)).comp (mfderiv IA IA φ a) := by
  by_cases hf : MDifferentiableAt IA IN f (φ a)
  · exact mfderiv_comp a hf (hφ a)
  · have hfφ : ¬ MDifferentiableAt IA IN (f ∘ φ) a := by
      intro h
      apply hf
      have hcomp : f = (f ∘ φ) ∘ φ.symm := by
        funext y
        simp
      rw [hcomp]
      refine MDifferentiableAt.comp (φ a) ?_ (hφ' (φ a))
      rwa [φ.symm_apply_apply]
    rw [mfderiv_zero_of_not_mdifferentiableAt hfφ, mfderiv_zero_of_not_mdifferentiableAt hf]
    exact (ContinuousLinearMap.zero_comp _).symm

omit [FiniteDimensional ℝ EA] [IsManifold IA 1 A] [FiniteDimensional ℝ EB] [IsManifold IB 1 B]
  [IsManifold IN 1 N] in
/-- Precomposing the first map with `φ` precomposes the sum of the differentials with the
differential `D` of `φ` on the first factor, when the chain rule holds. -/
theorem sumDeriv_comp_left (f : A → N) (g : B → N) (φ : A → A) (a : A) (b : B)
    (D : EA ≃ₗ[ℝ] EA) (hD : ∀ v, D v = mfderiv IA IA φ a v)
    (hchain : mfderiv IA IN (f ∘ φ) a = (mfderiv IA IN f (φ a)).comp (mfderiv IA IA φ a)) :
    sumDeriv IA IB IN (f ∘ φ) g a b =
      (sumDeriv IA IB IN f g (φ a) b).comp
        ((D.prodCongr (LinearEquiv.refl ℝ EB) : (EA × EB) ≃ₗ[ℝ] EA × EB) :
          (EA × EB) →ₗ[ℝ] EA × EB) := by
  apply LinearMap.ext
  rintro ⟨u, v⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.prodCongr_apply,
    LinearEquiv.refl_apply]
  rw [sumDeriv_apply, sumDeriv_apply, hchain, hD]
  rfl

open scoped Classical in
/-- Precomposing the first map with a map `φ` that carries the orientation `o₁` at `a` to the
orientation `o₂` at `φ a` does not change the sign of a pair: the pair `(a, b)` for `f ∘ φ` has
the sign of the pair `(φ a, b)` for `f`. -/
theorem intersectionSign_comp_left (o₁ o₂ : Orientation IA A) (oB : Orientation IB B)
    (oN : Orientation IN N) (f : A → N) (g : B → N) (φ : A → A) (a : A) (b : B)
    (hφ : o₁.PreservesAt o₂ φ a)
    (hchain : mfderiv IA IN (f ∘ φ) a = (mfderiv IA IN f (φ a)).comp (mfderiv IA IA φ a)) :
    intersectionSign o₁ oB oN (f ∘ φ) g a b = intersectionSign o₂ oB oN f g (φ a) b := by
  obtain ⟨D, hD, hor⟩ : ∃ D : EA ≃ₗ[ℝ] EA, (∀ v, D v = mfderiv IA IA φ a v) ∧
      _root_.Orientation.congr D
        (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from o₁.toFun a) =
        (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from o₂.toFun (φ a)) := hφ
  have hsum := sumDeriv_comp_left (IB := IB) f g φ a b D hD hchain
  by_cases h : f (φ a) = g b ∧ Function.Bijective (sumDeriv IA IB IN f g (φ a) b)
  · have hb' : Function.Bijective (sumDeriv IA IB IN (f ∘ φ) g a b) := by
      rw [hsum]
      exact h.2.comp (D.prodCongr (LinearEquiv.refl ℝ EB)).bijective
    have h' : (f ∘ φ) a = g b ∧ Function.Bijective (sumDeriv IA IB IN (f ∘ φ) g a b) :=
      ⟨h.1, hb'⟩
    have he : LinearEquiv.ofBijective _ hb' =
        (D.prodCongr (LinearEquiv.refl ℝ EB)).trans (LinearEquiv.ofBijective _ h.2) := by
      apply LinearEquiv.toLinearMap_injective
      exact hsum
    unfold intersectionSign
    rw [dif_pos h, dif_pos h']
    change (if _root_.Orientation.congr (LinearEquiv.ofBijective _ hb')
        (_root_.Orientation.prod
          (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from o₁.toFun a)
          (show _root_.Orientation ℝ EB (Fin (finrank ℝ EB)) from oB.toFun b)) =
        (show _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) from oN.toFun (f (φ a)))
          then (1 : ℤ) else -1) =
      (if _root_.Orientation.congr (LinearEquiv.ofBijective _ h.2)
          (_root_.Orientation.prod
            (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from o₂.toFun (φ a))
            (show _root_.Orientation ℝ EB (Fin (finrank ℝ EB)) from oB.toFun b)) =
          (show _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) from oN.toFun (f (φ a)))
            then (1 : ℤ) else -1)
    rw [he, _root_.Orientation.congr_trans_apply, _root_.Orientation.congr_prodCongr_prod,
      _root_.Orientation.congr_refl_apply, hor]
  · have h' : ¬ ((f ∘ φ) a = g b ∧ Function.Bijective (sumDeriv IA IB IN (f ∘ φ) g a b)) := by
      rintro ⟨h1, h2⟩
      refine h ⟨h1, ?_⟩
      rw [hsum] at h2
      exact (Function.Bijective.of_comp_iff _
        (D.prodCongr (LinearEquiv.refl ℝ EB)).bijective).1 h2
    unfold intersectionSign
    rw [dif_neg h, dif_neg h']

/-- Precomposing the first map with a bijection `φ` of its domain that is differentiable in both
directions and carries the orientation `o₁` to the orientation `o₂` does not change the
intersection number, when the domain of `f ∘ φ` is oriented by `o₁` and that of `f` by `o₂`. -/
theorem intersectionNumber_comp_left (o₁ o₂ : Orientation IA A) (oB : Orientation IB B)
    (oN : Orientation IN N) (f : A → N) (g : B → N) (φ : A ≃ A)
    (hφ : MDifferentiable IA IA φ) (hφ' : MDifferentiable IA IA φ.symm)
    (hor : o₁.Preserves o₂ φ) :
    intersectionNumber o₁ oB oN (f ∘ φ) g = intersectionNumber o₂ oB oN f g := by
  unfold intersectionNumber
  rw [← finsum_comp_equiv (φ.prodCongr (Equiv.refl B))
    (f := fun p : A × B => intersectionSign o₂ oB oN f g p.1 p.2)]
  exact finsum_congr fun p => intersectionSign_comp_left o₁ o₂ oB oN f g φ p.1 p.2 (hor p.1)
    (mfderiv_comp_equiv φ hφ hφ' f p.1)

omit [FiniteDimensional ℝ EA] [FiniteDimensional ℝ EB] [IsManifold IB 1 B] [IsManifold IN 1 N] in
/-- Transversality is kept when the first map is precomposed with a bijection of its domain
that is differentiable in both directions and has invertible differentials. -/
theorem Transverse.comp_left {f : A → N} {g : B → N} (h : Transverse IA IB IN f g)
    (o₁ o₂ : Orientation IA A) (φ : A ≃ A) (hφ : MDifferentiable IA IA φ)
    (hφ' : MDifferentiable IA IA φ.symm) (hor : o₁.Preserves o₂ φ) :
    Transverse IA IB IN (f ∘ φ) g := by
  intro a b hab
  obtain ⟨D, hD, -⟩ : ∃ D : EA ≃ₗ[ℝ] EA, (∀ v, D v = mfderiv IA IA φ a v) ∧
      _root_.Orientation.congr D
        (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from o₁.toFun a) =
        (show _root_.Orientation ℝ EA (Fin (finrank ℝ EA)) from o₂.toFun (φ a)) := hor a
  rw [sumDeriv_comp_left (IB := IB) f g φ a b D hD (mfderiv_comp_equiv φ hφ hφ' f a)]
  exact (h (φ a) b hab).comp (D.prodCongr (LinearEquiv.refl ℝ EB)).surjective

end Manifold

namespace Surface

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I 1 F]

/-- Exchanging two closed curves changes the sign of their intersection number. -/
theorem intersectionNumber_circle_swap (o : Manifold.Orientation I F) (f g : Circle → F) :
    Manifold.intersectionNumber circleOrientation circleOrientation o g f =
      -Manifold.intersectionNumber circleOrientation circleOrientation o f g := by
  rw [Manifold.intersectionNumber_swap]
  simp

omit [FiniteDimensional ℝ E] in
/-- In a manifold whose dimension is not two, no pair of parameters of two closed curves has a
sign, and the intersection number of the curves is zero. -/
theorem intersectionNumber_circle_eq_zero_of_finrank_ne (o : Manifold.Orientation I F)
    (f g : Circle → F) (hE : finrank ℝ E ≠ 2) :
    Manifold.intersectionNumber circleOrientation circleOrientation o f g = 0 := by
  unfold Manifold.intersectionNumber
  refine finsum_eq_zero_of_forall_eq_zero fun p => ?_
  apply Manifold.intersectionSign_of_not_bijective
  intro hb
  apply hE
  rw [← (LinearEquiv.ofBijective _ hb).finrank_eq]
  simp

/-- Two transverse closed curves of class `C¹` in a Hausdorff surface without boundary meet in
finitely many pairs of parameters, each of these pairs has sign `1` or `-1`, and the
intersection number of the curves is the sum of these signs. -/
theorem exists_finset_intersectionNumber_circle [T2Space F] [I.Boundaryless]
    (o : Manifold.Orientation I F) {f g : Circle → F} (hE : finrank ℝ E = 2)
    (hf : ContMDiff (𝓡 1) I 1 f) (hg : ContMDiff (𝓡 1) I 1 g)
    (h : Manifold.Transverse (𝓡 1) (𝓡 1) I f g) :
    ∃ s : Finset (Circle × Circle), (∀ p, p ∈ s ↔ f p.1 = g p.2) ∧
      (∀ p ∈ s, Manifold.intersectionSign circleOrientation circleOrientation o f g p.1 p.2 = 1 ∨
        Manifold.intersectionSign circleOrientation circleOrientation o f g p.1 p.2 = -1) ∧
      Manifold.intersectionNumber circleOrientation circleOrientation o f g =
        ∑ p ∈ s, Manifold.intersectionSign circleOrientation circleOrientation o f g p.1 p.2 := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 1)) + finrank ℝ (EuclideanSpace ℝ (Fin 1)) =
      finrank ℝ E := by
    rw [hE]
    simp
  have hfin : {p : Circle × Circle | f p.1 = g p.2}.Finite := h.finite_setOf_eq hf hg hdim
  refine ⟨hfin.toFinset, fun p => by simp, fun p hp => ?_, ?_⟩
  · exact h.intersectionSign_eq_one_or circleOrientation circleOrientation o hdim
      (by simpa using hp)
  · refine Manifold.intersectionNumber_eq_sum circleOrientation circleOrientation o f g _
      fun p hp => Manifold.intersectionSign_of_ne ?_
    simpa using hp

/-- Inversion of the circle is differentiable. -/
theorem mdifferentiable_circle_inv :
    MDifferentiable (𝓡 1) (𝓡 1) (Equiv.inv Circle) :=
  (contMDiff_inv (𝓡 1) 1).mdifferentiable one_ne_zero

/-- Reversing the direction of the first of two closed curves changes the sign of their
intersection number. -/
theorem intersectionNumber_circle_inv_left (o : Manifold.Orientation I F) (f g : Circle → F) :
    Manifold.intersectionNumber circleOrientation circleOrientation o (fun z => f z⁻¹) g =
      -Manifold.intersectionNumber circleOrientation circleOrientation o f g := by
  rw [← Manifold.intersectionNumber_neg_left]
  exact Manifold.intersectionNumber_comp_left circleOrientation (-circleOrientation)
    circleOrientation o f g (Equiv.inv Circle) mdifferentiable_circle_inv
    mdifferentiable_circle_inv reverses_circleOrientation_inv

omit [FiniteDimensional ℝ E] [IsManifold I 1 F] in
/-- Reversing the direction of the first of two transverse closed curves keeps them
transverse. -/
theorem transverse_circle_inv_left {f g : Circle → F}
    (h : Manifold.Transverse (𝓡 1) (𝓡 1) I f g) :
    Manifold.Transverse (𝓡 1) (𝓡 1) I (fun z => f z⁻¹) g :=
  h.comp_left circleOrientation (-circleOrientation) (Equiv.inv Circle)
    mdifferentiable_circle_inv mdifferentiable_circle_inv reverses_circleOrientation_inv

end General


/-- At any two parameters, the sum of the differentials of the horizontal circle `z ↦ (z, c)` and
of the vertical circle `w ↦ (d, w)` of the torus is the identity of the tangent plane. -/
theorem sumDeriv_horizontal_vertical (c d a b : Circle) :
    Manifold.sumDeriv (𝓡 1) (𝓡 1) ((𝓡 1).prod (𝓡 1)) (fun z : Circle => (z, c))
      (fun w : Circle => (d, w)) a b = LinearMap.id := by
  apply LinearMap.ext
  rintro ⟨u, v⟩
  rw [Manifold.sumDeriv_apply, mfderiv_prod_left, mfderiv_prod_right]
  change (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) u +
    (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) v = (u, v)
  simp

/-- A horizontal and a vertical circle of the torus are transverse. -/
theorem transverse_horizontal_vertical (c d : Circle) :
    Manifold.Transverse (𝓡 1) (𝓡 1) ((𝓡 1).prod (𝓡 1)) (fun z : Circle => (z, c))
      (fun w : Circle => (d, w)) := by
  intro a b _
  rw [sumDeriv_horizontal_vertical]
  exact Function.surjective_id

/-- A vertical and a horizontal circle of the torus are transverse. -/
theorem transverse_vertical_horizontal (c d : Circle) :
    Manifold.Transverse (𝓡 1) (𝓡 1) ((𝓡 1).prod (𝓡 1)) (fun w : Circle => (d, w))
      (fun z : Circle => (z, c)) := by
  intro b a _
  rw [Manifold.sumDeriv_swap, sumDeriv_horizontal_vertical]
  intro p
  exact ⟨(p.2, p.1), rfl⟩

open scoped Classical in
/-- At the point `(d, c)` where they meet, the horizontal circle `z ↦ (z, c)` followed by the
vertical circle `w ↦ (d, w)` has sign `1` for the standard orientations of the circle and of the
torus. -/
theorem intersectionSign_horizontal_vertical (c d : Circle) :
    Manifold.intersectionSign circleOrientation circleOrientation torusOrientation
      (fun z : Circle => (z, c)) (fun w : Circle => (d, w)) d c = 1 := by
  have hb : Function.Bijective (Manifold.sumDeriv (𝓡 1) (𝓡 1) ((𝓡 1).prod (𝓡 1))
      (fun z : Circle => (z, c)) (fun w : Circle => (d, w)) d c) := by
    rw [sumDeriv_horizontal_vertical]
    exact Function.bijective_id
  unfold Manifold.intersectionSign
  rw [dif_pos ⟨rfl, hb⟩]
  rw [Manifold.Orientation.reindex_finCongr_self]
  have hiff := _root_.Orientation.map_eq_iff_det_pos
    (_root_.Orientation.prod
      (show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 1))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) from circleOrientation.toFun d)
      (show _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 1))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) from circleOrientation.toFun c))
    (LinearEquiv.ofBijective _ hb) (by simp)
  have hdet : LinearMap.det ((LinearEquiv.ofBijective _ hb :
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≃ₗ[ℝ]
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) = 1 := by
    have : ((LinearEquiv.ofBijective _ hb :
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≃ₗ[ℝ]
          (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →ₗ[ℝ]
          (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) = LinearMap.id :=
      sumDeriv_horizontal_vertical c d d c
    rw [this, LinearMap.det_id]
  exact if_pos (hiff.2 (by rw [hdet]; exact one_pos))

/-- The horizontal circle `z ↦ (z, c)` of the torus followed by the vertical circle `w ↦ (d, w)`
has intersection number `1` for the standard orientations: the two circles meet once, in
`(d, c)`, and the counterclockwise velocity of the first followed by that of the second is a
positive basis. -/
theorem intersectionNumber_horizontal_vertical (c d : Circle) :
    Manifold.intersectionNumber circleOrientation circleOrientation torusOrientation
      (fun z : Circle => (z, c)) (fun w : Circle => (d, w)) = 1 := by
  rw [Manifold.intersectionNumber_eq_single circleOrientation circleOrientation torusOrientation
    d c (fun a' b' h => ⟨congrArg Prod.fst h, (congrArg Prod.snd h).symm⟩)]
  exact intersectionSign_horizontal_vertical c d

/-- In the other order, the vertical circle `w ↦ (d, w)` of the torus followed by the horizontal
circle `z ↦ (z, c)` has intersection number `-1`. -/
theorem intersectionNumber_vertical_horizontal (c d : Circle) :
    Manifold.intersectionNumber circleOrientation circleOrientation torusOrientation
      (fun w : Circle => (d, w)) (fun z : Circle => (z, c)) = -1 := by
  rw [Manifold.intersectionNumber_swap, intersectionNumber_horizontal_vertical]
  simp

/-- At any two parameters, the sum of the differentials of two horizontal circles of the torus
sends `(u, v)` to `(u + v, 0)`. -/
theorem sumDeriv_horizontal_horizontal (c c' a b : Circle) (u v : EuclideanSpace ℝ (Fin 1)) :
    Manifold.sumDeriv (𝓡 1) (𝓡 1) ((𝓡 1).prod (𝓡 1)) (fun z : Circle => (z, c))
      (fun z : Circle => (z, c')) a b (u, v) = (u + v, 0) := by
  rw [Manifold.sumDeriv_apply, mfderiv_prod_left, mfderiv_prod_left]
  change (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) u +
    (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))) v =
      (u + v, 0)
  simp

/-- A horizontal circle of the torus is not transverse to itself: where the circle meets itself
the two tangent lines coincide. -/
theorem not_transverse_horizontal_self (c : Circle) :
    ¬ Manifold.Transverse (𝓡 1) (𝓡 1) ((𝓡 1).prod (𝓡 1))
      (fun z : Circle => (z, c)) (fun z : Circle => (z, c)) := by
  intro h
  obtain ⟨⟨u, v⟩, huv⟩ := h 1 1 rfl ((0, EuclideanSpace.single 0 1) :
    EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
  rw [sumDeriv_horizontal_horizontal] at huv
  have h2 : (0 : EuclideanSpace ℝ (Fin 1)) = EuclideanSpace.single 0 1 := congrArg Prod.snd huv
  have h3 := congrFun (congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x.ofLp) h2) 0
  simp at h3

/-- Two different horizontal circles of the torus are disjoint. -/
theorem horizontal_ne_horizontal {c c' : Circle} (h : c ≠ c') (a b : Circle) :
    ((a, c) : Circle × Circle) ≠ (b, c') :=
  fun hab => h (congrArg Prod.snd hab)

/-- Two different vertical circles of the torus are disjoint. -/
theorem vertical_ne_vertical {d d' : Circle} (h : d ≠ d') (a b : Circle) :
    ((d, a) : Circle × Circle) ≠ (d', b) :=
  fun hab => h (congrArg Prod.fst hab)

end Surface
