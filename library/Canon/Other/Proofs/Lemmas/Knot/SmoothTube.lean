import Canon.Other.Proofs.Lemmas.Knot.SphereChart
import Canon.Other.Proofs.Lemmas.Knot.TubularNeighbourhood
import Canon.Other.Proofs.Skein.LocalizedSkeinModule
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Smooth tubes about knots in the sphere

Every knot has a smooth tube in the three-sphere: the tube of framed coordinates in space, carried
into the sphere by inverse stereographic projection.
-/

noncomputable section

open Set Filter Topology Real
open scoped Manifold ContDiff

namespace Canon

private abbrev cylinder : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1) × ℂ)
    (ModelProd (EuclideanSpace ℝ (Fin 1)) ℂ) :=
  (𝓡 1).prod 𝓘(ℝ, ℂ)

/-- Near every point of the circle the covering by the line has a smooth inverse. -/
lemma exists_contMDiffAt_angle (z₀ : Circle) :
    ∃ s : Circle → ℝ, ContMDiffAt (𝓡 1) 𝓘(ℝ) ∞ s z₀ ∧
      ∀ z, Circle.exp (2 * π * s z) = z := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  refine ⟨fun z => (Complex.arg ((z * z₀⁻¹ : Circle) : ℂ) + Complex.arg z₀) / (2 * π), ?_,
    fun z => ?_⟩
  · have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun z : Circle => (z : ℂ) * ((z₀⁻¹ : Circle) : ℂ) :=
      ((contDiff_id.mul contDiff_const).contMDiff
        (f := fun w : ℂ => w * ((z₀⁻¹ : Circle) : ℂ))).comp contMDiff_coe_sphere
    have ha : ContDiffAt ℝ ∞ (fun w : ℂ => (Complex.arg w + Complex.arg z₀) / (2 * π))
        ((z₀ : ℂ) * ((z₀⁻¹ : Circle) : ℂ)) := by
      refine ((ContDiffAt.congr_of_eventuallyEq ?_ (.of_eq (funext fun w =>
        (Complex.log_im w).symm))).add contDiffAt_const).div_const _
      exact Complex.imCLM.contDiff.contDiffAt.comp _
        ((Complex.contDiffAt_log (by simp [Complex.one_mem_slitPlane])).restrict_scalars ℝ)
    exact (ha.contMDiffAt.comp z₀ (hc z₀)).congr_of_eventuallyEq
      (.of_eq (funext fun z => by simp))
  · rw [mul_div_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0), Circle.exp_add, Circle.exp_arg,
      Circle.exp_arg, inv_mul_cancel_right]

/-- The case of any smooth map of space into the sphere with injective differential. -/
private lemma contMDiff_comp_of_lift {T : EuclideanSpace ℝ (Fin 3) → SphereThree}
    (hT : ContMDiff (𝓡 3) (𝓡 3) ∞ T) (hTd : ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) T x))
    {F : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
    {g : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (hgs : ContDiff ℝ ∞ g)
    (hgq : ∀ a : ℝ × ℂ, F (Circle.exp (2 * π * a.1), a.2) = g a)
    (hgd : ∀ a, Function.Injective (fderiv ℝ g a)) :
    ContMDiff cylinder (𝓡 3) ∞ (T ∘ F) ∧
      ∀ p, Function.Injective (mfderiv cylinder (𝓡 3) (T ∘ F) p) := by
  let f : Circle × ℂ → SphereThree := T ∘ F
  let q : ℝ × ℂ → Circle × ℂ := fun a => (Circle.exp (2 * π * a.1), a.2)
  have hq : ContMDiff 𝓘(ℝ, ℝ × ℂ) cylinder ∞ q :=
    (contMDiff_circleExp.comp (contDiff_const.mul contDiff_fst).contMDiff).prodMk
      contDiff_snd.contMDiff
  have hgm : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T ∘ g) :=
    hT.comp hgs.contMDiff
  have hlift : ∀ p : Circle × ℂ, ∃ σ : Circle × ℂ → ℝ × ℂ,
      ContMDiffAt cylinder 𝓘(ℝ, ℝ × ℂ) ∞ σ p ∧ ∀ p', q (σ p') = p' := fun p => by
    obtain ⟨s, hs, hse⟩ := exists_contMDiffAt_angle p.1
    exact ⟨fun p' => (s p'.1, p'.2),
      (hs.comp p contMDiff_fst.contMDiffAt).prodMk_space contMDiff_snd.contMDiffAt,
      fun p' => Prod.ext (hse p'.1) rfl⟩
  have hfg : f ∘ q = T ∘ g := funext fun a => congrArg T (hgq a)
  have hf : ContMDiff cylinder (𝓡 3) ∞ f := fun p => by
    obtain ⟨σ, hσ, hσq⟩ := hlift p
    have e : f = (T ∘ g) ∘ σ := funext fun p' => by rw [← hfg]; simp [hσq]
    rw [e]
    exact (hgm _).comp p hσ
  refine ⟨hf, fun p => ?_⟩
  obtain ⟨σ, -, hσq⟩ := hlift p
  rw [← hσq p]
  set a := σ p
  have hcomp := mfderiv_comp a (hf.mdifferentiableAt (by simp) (x := q a))
    (hq.mdifferentiableAt (by simp))
  rw [hfg, mfderiv_comp a (hT.mdifferentiableAt (by simp))
    (hgs.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv] at hcomp
  let A : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (mfderiv (𝓡 3) (𝓡 3) T (g a)).comp (fderiv ℝ g a)
  have hA : Function.Injective A :=
    (hTd (g a)).comp (hgd a)
  let B : (EuclideanSpace ℝ (Fin 1) × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv cylinder (𝓡 3) f (q a)
  have hB : Function.Surjective B.toLinearMap := fun y => by
    obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := A.toLinearMap) (by simp [Complex.finrank_real_complex])).1 hA y
    exact ⟨mfderiv 𝓘(ℝ, ℝ × ℂ) cylinder q a x,
      (congrArg (fun T => T x) hcomp).symm.trans hx⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := B.toLinearMap) (by simp [Complex.finrank_real_complex])).2 hB

/-- A map of `S¹ × ℂ` into space that is smooth with injective differential when read on `ℝ × ℂ`
becomes, in the sphere, a smooth map with injective differential. -/
lemma contMDiff_toSphereThree_comp_of_lift {F : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
    {g : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (hgs : ContDiff ℝ ∞ g)
    (hgq : ∀ a : ℝ × ℂ, F (Circle.exp (2 * π * a.1), a.2) = g a)
    (hgd : ∀ a, Function.Injective (fderiv ℝ g a)) :
    ContMDiff cylinder (𝓡 3) ∞ (toSphereThree ∘ F) ∧
      ∀ p, Function.Injective (mfderiv cylinder (𝓡 3) (toSphereThree ∘ F) p) :=
  contMDiff_comp_of_lift contMDiff_toSphereThree mfderiv_toSphereThree_injective hgs hgq hgd

/-- Every knot has a smooth tube in the three-sphere. -/
theorem Knot.exists_isSmoothTube (K : Knot) : ∃ f, K.IsSmoothTube f := by
  obtain ⟨F, hF, hc, hg⟩ := K.1.exists_tubeMaps
  have : Subsingleton (Fin K.1.numComponents) := Fin.subsingleton_iff_le_one.2 K.2.le
  let i : Fin K.1.numComponents := ⟨0, Nat.one_pos.trans_eq K.2.symm⟩
  obtain ⟨g, hgs, hgq, hgd⟩ := hg i
  let f : Circle × ℂ → SphereThree := toSphereThree ∘ F i
  have hfi : IsOpenEmbedding (F i) := hF.comp (f := fun p : Circle × ℂ => (i, p))
    (.of_continuous_injective_isOpenMap (by fun_prop) (fun _ _ e => (Prod.ext_iff.1 e).2)
      fun s hs => by
        convert (isOpen_discrete ({i} : Set (Fin K.1.numComponents))).prod hs using 1
        ext ⟨j, z, w⟩
        simp [eq_comm, and_comm])
  obtain ⟨hf, hfd⟩ := contMDiff_toSphereThree_comp_of_lift hgs hgq fun a => (hgd a).1
  refine ⟨f, isOpenEmbedding_toSphereThree.comp hfi, hf, hfd, ?_⟩
  rw [show (fun z => f (z, 0)) = toSphereThree ∘ fun z => F i (z, 0) from rfl, range_comp, hc i,
    Link.sphereImage, Link.image]
  refine congrArg _ (Subset.antisymm (subset_iUnion (fun j => range (K.1.curve j)) i)
    (iUnion_subset fun j => ?_))
  rw [Subsingleton.elim j i]

end Canon

end
