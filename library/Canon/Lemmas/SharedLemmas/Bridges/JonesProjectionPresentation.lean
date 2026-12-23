/-
Planar algebras presented on labelled tangles as shaded subfactor planar algebras.
-/
import Canon.Lemmas.SharedLemmas.Bridges.JonesProjection
import Canon.Lemmas.SharedLemmas.PresentationOperations.Levels

/-!
# Jones projections of presented planar algebras

The construction of a subfactor from boxes starts with a spherical C*-planar algebra presented on
labelled tangles. Each such planar algebra is a shaded subfactor planar algebra: there are
operations of shaded tangles whose levels are the given ones, with the same products, units,
adjoints, inclusions and Jones projections. So in every case `PlanarAlgebraB.GJS.IsRep.jones` is the
official Jones projection `ShadedPlanar.Operations.jonesProjection`, read in the algebra of boxes.

## Main results

* `SharedLemmas.exists_operations`: the shaded subfactor planar algebra of a presentation.
* `SharedLemmas.exists_operations_jones`: the Jones projections agree.
-/

noncomputable section

namespace SharedLemmas

open PlanarAlgebraB PlanarAlgebraB.GJS PresentedBoxes
open PlanarEmbedding.SubfactorCalculus (EndBox)
open ShadedPlanar (Colour Operations IsSubfactor)

universe u v

variable {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra ℂ (P k)]
  {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} {Φ : Presentation ℂ L P incl}
  [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] {δ : ℝ}

/-- The cup below the cap is two cups side by side. -/
theorem val_levelHom_jones (h : Std Φ δ) (k : ℕ) : EndBox.val (levelHom h (k + 2) ((δ : ℂ)⁻¹ •
      Φ.toFun (k + 2) (MonoidAlgebra.of ℂ _ (TangleB.ofWord _ (valid_jonesTangle k))))) =
    (δ : ℂ)⁻¹ • (subfactorCalculus h).doubleCup k := by
  rw [map_smul, levelHom_toFun, combValue_of, map_smul, val_value]
  refine congrArg ((δ : ℂ)⁻¹ • ·) ?_
  have hU : Valid (L := L) false (k + k) (nestCups k) 0 :=
    (valid_nestCups false 0 k).cast (Nat.zero_add _) rfl
  have e := cap_cup_succ h (p := k)
    (boxOf_mem_gr (Φ := Φ) (valid_cup_cons hU (Nat.le_add_left k k))) (by omega)
  rw [cup_boxOf, cap_boxOf] at e
  show boxOf Φ false (Slice.cup k :: Slice.cap k :: nestCups (k + 2)) = _
  rw [← cup_boxOf, nestCups_succ, nestCups_succ, e, ← cup_boxOf, ← nestWith_eq_boxOf]
  rfl

/-- **Every planar algebra of the construction is a shaded subfactor planar algebra**, with the same
levels, products, units, adjoints, inclusions and Jones projections. -/
theorem exists_operations (h : Std Φ δ) :
    ∃ (Q : Colour → Type u) (_ : ∀ c, AddCommGroup (Q c)) (_ : ∀ c, Module ℂ (Q c))
      (O : Operations Q) (e : ∀ k, P k ≃ₗ[ℂ] Q (false, k)),
      IsSubfactor O δ ∧ (∀ k, e k 1 = O.unit false k) ∧
      (∀ k x y, e k (x * y) = O.mul (e k x) (e k y)) ∧
      (∀ k x, e k (star x) = O.star (e k x)) ∧
      (∀ k x, e (k + 1) (incl k x) = O.incl (e k x)) ∧
      ∀ k, e (k + 2) ((δ : ℂ)⁻¹ • Φ.toFun (k + 2)
        (MonoidAlgebra.of ℂ _ (TangleB.jonesE (k + 2) (k + 1)))) = O.jonesProjection k := by
  set K := subfactorCalculus h
  have he : ∀ k (x : P k), boxesEquiv K k ((boxesEquiv K k).symm (levelHom h k x)) =
    levelHom h k x := fun k x => (boxesEquiv K k).apply_symm_apply _
  refine ⟨_, inferInstance, inferInstance, operations K, fun k =>
    (LinearEquiv.ofBijective (levelHom h k).toAlgHom.toLinearMap (levelHom_bijective h k)).trans
      (boxesEquiv K k).symm, isSubfactor_operations K, fun k => ?_, fun k x y => ?_, fun k x => ?_,
    fun k x => ?_, fun k => ?_⟩
  · exact (boxesEquiv K k).injective
      ((he k 1).trans ((map_one (levelHom h k)).trans (boxesEquiv_unit K k).symm))
  · refine (boxesEquiv K k).injective ((he k _).trans ((map_mul (levelHom h k) x y).trans ?_))
    rw [← he k x, ← he k y]
    exact (boxesEquiv_mul K _ _).symm
  · refine (boxesEquiv K k).injective ((he k _).trans ((map_star (levelHom h k) x).trans ?_))
    rw [← he k x]
    exact (boxesEquiv_star K _).symm
  · refine (boxesEquiv K (k + 1)).injective ((he (k + 1) _).trans ((levelHom_incl h x).trans ?_))
    rw [← he k x]
    exact (boxesEquiv_incl K _).symm
  · refine (boxesEquiv K (k + 2)).injective ((he (k + 2) _).trans (EndBox.ext ?_))
    rw [TangleB.jonesE_succ le_rfl (valid_jonesTangle k)]
    exact (val_levelHom_jones h k).trans (boxesEquiv_jonesProjection K k).symm

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {vec : V L →ₗ[ℂ] K} {π : List (Slice L) → K →L[ℂ] K}

/-- The `k`-th level of a planar algebra inside the algebra of its boxes: the value of a
combination of tangles on `k` strings goes to the element of the combination. -/
theorem exists_levelHom (R : IsRep Φ vec π) (h : Std Φ δ) (k : ℕ) :
    ∃ θ : P k →⋆ₐ[ℂ] (R.data h).alg, Function.Injective θ ∧
      ∀ a ∈ Hom (L := L) k k, θ (evL Φ k a) = R.elt h a := by
  choose f hf hfe using exists_mem_hom_evL_eq Φ k
  have key : ∀ a ∈ Hom (L := L) k k, ∀ x, evL Φ k a = x → R.elt h (f x) = R.elt h a :=
    fun a ha x hx => (elt_eq_elt_iff R h (hf x) ha).2 ((hfe x).trans hx.symm)
  have hbox : ∀ x, f x ∈ boxes k := fun x => hom_le_boxes le_rfl (hf x)
  have h1 : evL Φ k (1 : V L) = 1 := by rw [← WordCalc.wd_nil, evL_wd, ev_nil]
  let g : P k →ₗ[ℂ] (R.data h).alg :=
    { toFun := fun x => R.elt h (f x)
      map_add' := fun x y => by
        rw [← R.elt_add h (hbox x) (hbox y)]
        exact key _ (add_mem (hf x) (hf y)) _ (by rw [map_add, hfe, hfe])
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← R.elt_smul h c (hbox x)]
        exact key _ (Submodule.smul_mem _ c (hf x)) _ (by rw [map_smul, hfe]) }
  have hg1 : g 1 = 1 := (key 1 (one_mem_hom k) 1 h1).trans (R.elt_one h)
  have hgm : ∀ x y, g (x * y) = g x * g y := fun x y =>
    (key _ (mul_mem_hom (hf x) (hf y)) _ (by rw [evL_mul Φ (hf x) (hf y), hfe, hfe])).trans
      (R.elt_mul h (hf x) (hf y))
  refine ⟨{ AlgHom.ofLinearMap g hg1 hgm with
      map_star' := fun x => ?_ }, fun x y hxy => ?_, fun a ha => key a ha _ rfl⟩
  · show R.elt h (f (star x)) = star (R.elt h (f x))
    rw [R.star_elt h (hf x)]
    exact key _ (starL_mem_hom (hf x)) _ (by rw [evL_starL Φ h, hfe])
  · rw [← hfe x, ← hfe y]
    exact (elt_eq_elt_iff R h (hf x) (hf y)).1 hxy

/-- **The Jones projections of the tower of boxes are those of a shaded subfactor planar
algebra**, for every planar algebra to which the construction applies. -/
theorem exists_operations_jones (R : IsRep Φ vec π) (h : Std Φ δ) :
    ∃ (Q : Colour → Type u) (_ : ∀ c, AddCommGroup (Q c)) (_ : ∀ c, Module ℂ (Q c))
      (O : Operations Q) (ι : ∀ k, Q (false, k) →ₗ[ℂ] (R.data h).alg),
      IsSubfactor O δ ∧ (∀ k, Function.Injective (ι k)) ∧ (∀ k, ι k (O.unit false k) = 1) ∧
      (∀ k a b, ι k (O.mul a b) = ι k a * ι k b) ∧ (∀ k a, ι k (O.star a) = star (ι k a)) ∧
      (∀ k a, ι (k + 1) (O.incl a) = ι k a) ∧
      ∀ k, ι (k + 2) (O.jonesProjection k) = R.jones h k := by
  obtain ⟨Q, _, _, O, e, hO, e1, em, es, ei, ej⟩ := exists_operations h
  choose θ hθ hθe using exists_levelHom R h
  refine ⟨Q, inferInstance, inferInstance, O, fun k => (θ k).toAlgHom.toLinearMap ∘ₗ
    (e k).symm.toLinearMap, hO, fun k => (hθ k).comp (e k).symm.injective, fun k => ?_,
    fun k a b => ?_, fun k a => ?_, fun k a => ?_, fun k => ?_⟩
  · show θ k ((e k).symm (O.unit false k)) = 1
    rw [← e1, LinearEquiv.symm_apply_apply, map_one]
  · obtain ⟨x, rfl⟩ := (e k).surjective a
    obtain ⟨y, rfl⟩ := (e k).surjective b
    show θ k ((e k).symm _) = θ k ((e k).symm _) * θ k ((e k).symm _)
    rw [← em]
    simp only [LinearEquiv.symm_apply_apply, map_mul]
  · obtain ⟨x, rfl⟩ := (e k).surjective a
    show θ k ((e k).symm _) = star (θ k ((e k).symm _))
    rw [← es]
    simp only [LinearEquiv.symm_apply_apply, map_star]
  · obtain ⟨x, rfl⟩ := (e k).surjective a
    show θ (k + 1) ((e (k + 1)).symm _) = θ k ((e k).symm _)
    rw [← ei]
    simp only [LinearEquiv.symm_apply_apply]
    obtain ⟨a, ha, rfl⟩ := exists_mem_hom_evL_eq Φ k x
    rw [← evL_succ Φ ha, hθe k a ha, hθe (k + 1) a (hom_le_succ k k ha)]
  · show θ (k + 2) ((e (k + 2)).symm _) = _
    rw [← ej, LinearEquiv.symm_apply_apply, map_smul,
      TangleB.jonesE_succ le_rfl (valid_jonesTangle k), ← ev_of_valid Φ (valid_jonesTangle k),
      ← evL_wd, hθe _ _ (wd_cup_cap_mem_hom k)]
    rfl

end SharedLemmas

end
