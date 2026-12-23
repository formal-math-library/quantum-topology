/-
Mapping classes keep the intersection form; twists of separating annuli act trivially.
-/
import Canon.Lemmas.Manifold.HomeomorphLocalCycle
import Canon.Lemmas.Manifold.HomologyIntersectionFormMap
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation
import Canon.Lemmas.Surface.SeparatingTwist
import Canon.Surface.SymplecticBasis

/-!
# Mapping classes and the intersection form

An orientation-preserving homeomorphism that fixes the boundary pointwise carries fundamental
cycles to fundamental cycles, so every mapping class, with or without marked points, keeps the
intersection form on first homology, and its matrix in a symplectic basis is symplectic.  Nothing
is assumed about smoothness of the class.  The twist of a separating annulus acts as the identity.

## Main results

* `Surface.HomeoMod.apply_homologyAction`: every class keeps the intersection form.
* `Surface.HomeoMod.toMatrix_homologyAction_mem_symplecticGroup`: the matrices are symplectic.
* `Surface.HomeoMod.homologyAction_eq_one_of_separating_twist`: separating twists act trivially.
-/

open CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff Matrix

noncomputable section

namespace Surface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type} [TopologicalSpace S] [ChartedSpace H S]

section Form

variable [IsManifold I 1 S] {o : Manifold.Orientation I S} {P : Set S}

omit [FiniteDimensional ℝ E] [IsManifold I 1 S] in
/-- A member of the group of homeomorphisms carries interior points to interior points and only
them. -/
theorem isInteriorPoint_iff_of_mem_fixing {f : S ≃ₜ S}
    (hf : f ∈ Homeomorph.fixing (I.boundary S)) (x : S) :
    I.IsInteriorPoint x ↔ I.IsInteriorPoint (f x) := by
  rw [I.isInteriorPoint_iff_not_isBoundaryPoint, I.isInteriorPoint_iff_not_isBoundaryPoint]
  refine not_congr ⟨fun h => ?_, fun h => ?_⟩
  · rwa [hf x h]
  · have h' : f (f x) = f x := hf (f x) h
    rwa [f.injective h'] at h

/-- **Every mapping class keeps the intersection form.** -/
theorem HomeoMod.apply_homologyAction
    {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
    (hQ : Manifold.IsHomologyIntersectionForm o (k := 1) Q) (φ : HomeoMod o P) (x y) :
    Q (HomeoMod.homologyAction o φ x) (HomeoMod.homologyAction o φ y) = Q x y := by
  induction φ using QuotientGroup.induction_on with | H f => ?_
  refine hQ.apply_map hQ ((f : S ≃ₜ S) : C(S, S)) ((f : S ≃ₜ S).symm : C(S, S))
    (ContinuousMap.ext fun z => (f : S ≃ₜ S).symm_apply_apply z) (fun z hz => ?_)
    (fun μ hμ => hμ.push_homeomorphPreserves (f : S ≃ₜ S) f.2.1 hμ.1
      (isInteriorPoint_iff_of_mem_fixing f.2.2.1)) x y
  have h : (f : S ≃ₜ S) z = z := f.2.2.1 z hz
  have h' : (f : S ≃ₜ S).symm z = z := (f : S ≃ₜ S).injective (by
    rw [Homeomorph.apply_symm_apply, h])
  exact (show (f : S ≃ₜ S).symm z ∈ I.boundary S from h'.symm ▸ hz)

/-- **The matrix of every mapping class in a symplectic basis is symplectic.** -/
theorem HomeoMod.toMatrix_homologyAction_mem_symplecticGroup {g : ℕ}
    {b : Module.Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
    (hb : IsSymplecticBasis o b) (φ : HomeoMod o P) :
    LinearMap.toMatrix b b (HomeoMod.homologyAction o φ) ∈
      Matrix.symplecticGroup (Fin g) ℤ := by
  obtain ⟨Q, hQ, hval⟩ := hb
  have hG : LinearMap.BilinForm.toMatrix b Q = -Matrix.J (Fin g) ℤ := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, hval, Matrix.neg_apply]
  have h : Q.comp (HomeoMod.homologyAction o φ) (HomeoMod.homologyAction o φ) = Q :=
    LinearMap.ext₂ fun x y => HomeoMod.apply_homologyAction hQ φ x y
  have hm := LinearMap.BilinForm.toMatrix_comp b b Q (HomeoMod.homologyAction o φ)
    (HomeoMod.homologyAction o φ)
  rw [h, hG] at hm
  rw [SymplecticGroup.mem_iff']
  simpa [Matrix.mul_neg, Matrix.neg_mul] using hm.symm

end Form

variable [IsManifold I ∞ S] [T2Space S]

/-- **The twist of a separating annulus acts as the identity on first homology**: the annulus `e`
separates the surface by the height `h`, and the class of the diffeomorphism which is the twist
on it and the identity elsewhere is sent to `1`. -/
theorem HomeoMod.homologyAction_eq_one_of_separating_twist (o : Manifold.Orientation I S)
    {e : Circle × Set.Icc (0 : ℝ) 1 → S} (he : Function.Injective e)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) I ∞ e)
    (hbij : ∀ p, Function.Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) I e p))
    {h : S → ℝ} (hc : Continuous h) (hhe : ∀ p, h (e p) = p.2)
    (hrange : ∀ x, h x ∈ Set.Icc (0 : ℝ) 1 → x ∈ Set.range e)
    (f : diffeoGroup o (∅ : Set S)) (hfe : ∀ p, (f : S ≃ₜ S) (e p) = e (AnnulusTwist.twist 1 p))
    (hfo : ∀ x, x ∉ Set.range e → (f : S ≃ₜ S) x = x) :
    HomeoMod.homologyAction o (QuotientGroup.mk ⟨f, diffeoGroup_le_homeoGroup ∅ f.2⟩ :
      HomeoMod o (∅ : Set S)) = 1 := by
  have hid := Surface.homologyAction_eq_one_of_separating_twist o (P := (∅ : Set S)) he hsm hbij
    (Set.disjoint_empty _) hc hhe hrange f hfe hfo
  let ι : TopCat.of ↥(∅ : Set S)ᶜ ≅ TopCat.of S :=
    TopCat.isoOfHomeo ((Homeomorph.setCongr Set.compl_empty).trans (Homeomorph.Set.univ S))
  have hsq : TopCat.ofHom (Homeomorph.complRestrict (f : S ≃ₜ S) f.2.2) ≫ ι.hom =
      ι.hom ≫ TopCat.ofHom ((f : S ≃ₜ S) : C(S, S)) := rfl
  have hF := congrArg ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).map hsq
  rw [Functor.map_comp, Functor.map_comp] at hF
  unfold Surface.homologyAction at hid
  rw [hid, Category.id_comp] at hF
  have h1 := (cancel_epi _).1 (hF.symm.trans (Category.comp_id _).symm)
  exact congrArg ModuleCat.Hom.hom h1

end Surface
