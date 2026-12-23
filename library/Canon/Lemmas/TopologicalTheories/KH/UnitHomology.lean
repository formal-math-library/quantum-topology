/-
An integral complex with infinite cyclic homology has one-dimensional homology over every field.
-/
import Canon.Lemmas.Khovanov.ReducedRank
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Complexes with infinite cyclic homology

An integer matrix of square zero whose homology is infinite cyclic contracts onto one class: the
identity is `M * H + H * M` plus the projection on that class.  This survives every change of
coefficients, so over every field the homology has dimension one.  In particular reduced
Khovanov homology that is infinite cyclic over the integers has dimension one over every field.

## Main results

* `FarTopology.KH.exists_contraction`.
* `FarTopology.KH.finrank_homology_eq_one`.
* `FarTopology.KH.finrank_reducedHomology_eq_one_of_addEquiv_int`.
-/

open scoped DirectSum Matrix

namespace FarTopology.KH

variable {S : Type*} [Fintype S] [DecidableEq S]

omit [DecidableEq S] in
/-- **The contraction.**  An integral complex with infinite cyclic homology is homotopy
equivalent to one copy of the integers. -/
theorem exists_contraction (d : Module.End ℤ (S → ℤ)) (hd : d * d = 0)
    (e : (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) ≃+ ℤ) :
    ∃ (h : Module.End ℤ (S → ℤ)) (u : S → ℤ) (w : (S → ℤ) →ₗ[ℤ] ℤ),
      w u = 1 ∧ d u = 0 ∧ w ∘ₗ d = 0 ∧ ∀ x, d (h x) + h (d x) + w x • u = x := by
  have hdd : ∀ x, d (d x) = 0 := fun x => LinearMap.congr_fun hd x
  -- a section over the boundaries
  obtain ⟨s, hs⟩ := Module.projective_lifting_property d.rangeRestrict LinearMap.id
    d.surjective_rangeRestrict
  have hs' : ∀ b : LinearMap.range d, d (s b) = b := fun b =>
    congrArg Subtype.val (LinearMap.congr_fun hs b)
  -- the retraction on the cycles
  let π : (S → ℤ) →ₗ[ℤ] LinearMap.ker d :=
    (LinearMap.id - s ∘ₗ d.rangeRestrict).codRestrict _ fun x => by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, LinearMap.id_apply,
        LinearMap.comp_apply, hs', sub_eq_zero]
      rfl
  have hπ : ∀ x, (π x : S → ℤ) = x - s (d.rangeRestrict x) := fun x => rfl
  set q := e.toAddMonoidHom.toIntLinearMap ∘ₗ
    ((LinearMap.range d).submoduleOf (LinearMap.ker d)).mkQ with hq
  obtain ⟨u, hu⟩ : ∃ u : LinearMap.ker d, q u = 1 := by
    obtain ⟨u, hu⟩ := Submodule.mkQ_surjective _ (e.symm 1)
    exact ⟨u, by simp [hq, hu]⟩
  have hqb : ∀ z : LinearMap.ker d, q z = 0 → (z : S → ℤ) ∈ LinearMap.range d := fun z hz =>
    (Submodule.Quotient.mk_eq_zero ((LinearMap.range d).submoduleOf (LinearMap.ker d))
      (x := z)).1 (e.map_eq_zero_iff.1 hz)
  have hmem : ∀ x, (π x : S → ℤ) - q (π x) • (u : S → ℤ) ∈ LinearMap.range d := fun x =>
    hqb (π x - q (π x) • u) (by simp [map_sub, map_smul, hu])
  let h : Module.End ℤ (S → ℤ) := s ∘ₗ LinearMap.codRestrict (LinearMap.range d)
    ((LinearMap.ker d).subtype ∘ₗ (π - (q ∘ₗ π).smulRight u)) hmem
  have hπd : ∀ x, (π (d x) : S → ℤ) = d x := fun x => by
    rw [hπ, show d.rangeRestrict (d x) = 0 from Subtype.ext (hdd x), map_zero, sub_zero]
  have hq0 : ∀ x, q (π (d x)) = 0 := fun x => by
    simp only [hq, LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [(Submodule.Quotient.mk_eq_zero _).2]
    · exact map_zero e
    · show (π (d x) : S → ℤ) ∈ LinearMap.range d
      rw [hπd]
      exact ⟨x, rfl⟩
  have hu0 : d u = 0 := u.2
  have hπu : π u = u := Subtype.ext (by
    rw [hπ, show d.rangeRestrict u = 0 from Subtype.ext hu0, map_zero, sub_zero])
  refine ⟨h, u, q ∘ₗ π, by rw [LinearMap.comp_apply, hπu, hu], hu0, LinearMap.ext hq0,
    fun x => ?_⟩
  have h1 : d (h x) = (π x : S → ℤ) - q (π x) • (u : S → ℤ) := (hs' _).trans rfl
  have h2 : h (d x) = s (d.rangeRestrict x) := by
    refine congrArg s (Subtype.ext ?_)
    show (π (d x) : S → ℤ) - q (π (d x)) • (u : S → ℤ) = d x
    rw [hq0, zero_smul, sub_zero, hπd]
  rw [h1, h2, hπ]
  simp only [LinearMap.comp_apply]
  abel

/-- **The homology over a field has dimension one.** -/
theorem finrank_homology_eq_one (M : Matrix S S ℤ) (hM : M * M = 0)
    (e : (LinearMap.ker M.mulVecLin ⧸
      (LinearMap.range M.mulVecLin).submoduleOf (LinearMap.ker M.mulVecLin)) ≃+ ℤ)
    (F : Type*) [Field F] :
    Module.finrank F (LinearMap.ker (M.map fun z => (z : F)).mulVecLin ⧸
      (LinearMap.range (M.map fun z => (z : F)).mulVecLin).submoduleOf
        (LinearMap.ker (M.map fun z => (z : F)).mulVecLin)) = 1 := by
  have hM' : ∀ x, M *ᵥ (M *ᵥ x) = 0 := fun x => by
    rw [Matrix.mulVec_mulVec, hM, Matrix.zero_mulVec]
  obtain ⟨h, u, w, hwu, hMu, hwM, hid⟩ := exists_contraction M.mulVecLin (LinearMap.ext hM') e
  set H := LinearMap.toMatrix' h with hH
  set W : S → ℤ := fun i => w (Pi.single i 1) with hW
  have hw : ∀ x, w x = W ⬝ᵥ x := fun x => by
    have e := congrArg w (pi_eq_sum_univ' x)
    simp only [map_sum, map_smul, smul_eq_mul] at e
    exact e.trans (Finset.sum_congr rfl fun i _ => mul_comm _ _)
  have hmat : M * H + H * M + Matrix.vecMulVec u W = 1 := by
    refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
    have := hid x
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← LinearMap.toMatrix'_mulVec h,
      ← LinearMap.toMatrix'_mulVec h, hw] at this
    simpa [Matrix.toLin'_apply, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.vecMulVec_mulVec, hH, LinearMap.toMatrix'_mulVec] using this
  have hWM : W ᵥ* M = 0 := funext fun i => by
    have := LinearMap.congr_fun hwM (Pi.single i 1)
    rw [LinearMap.comp_apply, hw, Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec] at this
    simpa using this
  set f := Int.castRingHom F
  set MF := M.map fun z => (z : F) with hMF
  have hmatF : MF * H.map f + H.map f * MF + Matrix.vecMulVec (f ∘ u) (f ∘ W) = 1 := by
    have := congrArg (fun A : Matrix S S ℤ => A.map f) hmat
    rwa [Matrix.map_add _ (map_add f), Matrix.map_add _ (map_add f), Matrix.map_mul,
      Matrix.map_mul, Matrix.map_one _ (map_zero f) (map_one f),
      show (Matrix.vecMulVec u W).map f = Matrix.vecMulVec (f ∘ u) (f ∘ W) from
        Matrix.ext fun i j => map_mul f (u i) (W j)] at this
  let φ : LinearMap.ker MF.mulVecLin →ₗ[F] F :=
    { toFun := fun x => (f ∘ W) ⬝ᵥ (x : S → F)
      map_add' := fun x y => dotProduct_add _ _ _
      map_smul' := fun r x => dotProduct_smul _ _ _ }
  have hWu : (f ∘ W) ⬝ᵥ (f ∘ u) = 1 := by
    rw [← RingHom.map_dotProduct, ← hw, hwu, map_one]
  have huF : MF *ᵥ (f ∘ u) = 0 := funext fun i =>
    (RingHom.map_mulVec f M u i).symm.trans ((congrArg f (congrFun hMu i)).trans (map_zero f))
  have hsurj : Function.Surjective φ := fun c =>
    ⟨c • ⟨f ∘ u, huF⟩, by rw [map_smul]; show c • ((f ∘ W) ⬝ᵥ (f ∘ u)) = c; rw [hWu]; simp⟩
  have hker : LinearMap.ker φ =
      (LinearMap.range MF.mulVecLin).submoduleOf (LinearMap.ker MF.mulVecLin) := by
    refine le_antisymm (fun x hx => ?_) ?_
    · have h0 : MF *ᵥ (x : S → F) = 0 := x.2
      have h1 := congrArg (fun A => A *ᵥ (x : S → F)) hmatF
      simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.vecMulVec_mulVec, h0,
        Matrix.mulVec_zero, add_zero, Matrix.one_mulVec] at h1
      rw [show (f ∘ W) ⬝ᵥ (x : S → F) = 0 from hx] at h1
      exact ⟨H.map f *ᵥ (x : S → F), by simpa using h1⟩
    · rintro ⟨-, -⟩ ⟨y, rfl⟩
      show (f ∘ W) ⬝ᵥ (MF *ᵥ y) = 0
      rw [Matrix.dotProduct_mulVec, show (f ∘ W) ᵥ* MF = 0 from funext fun i =>
        (RingHom.map_vecMul f M W i).symm.trans ((congrArg f (congrFun hWM i)).trans (map_zero f)),
        zero_dotProduct]
  rw [← hker, (φ.quotKerEquivOfSurjective hsurj).finrank_eq, Module.finrank_self]

/-- **Infinite cyclic reduced Khovanov homology has dimension one over every field.** -/
theorem finrank_reducedHomology_eq_one_of_addEquiv_int {D : Diagram.PD} (o : D.Orientation)
    (p : D.Edge)
    (e : (DirectSum (ℤ × ℤ) fun ij => KhovanovB.reducedHomology ℤ D o p ij.1 ij.2) ≃+ ℤ)
    (F : Type) [Field F] :
    Module.finrank F (⨁ b : ℤ × ℤ, KhovanovB.reducedHomology F D o p b.1 b.2) = 1 := by
  classical
  obtain ⟨eZ⟩ := KhovanovB.nonempty_directSum_reducedHomology_equiv_total p ℤ o
  obtain ⟨eF⟩ := KhovanovB.nonempty_directSum_reducedHomology_equiv_total p F o
  have hd : ∀ (R : Type) [CommRing R], KhovanovB.reducedDifferential R D p =
      (((Matrix.of (KhovanovB.reducedIncidence D p))ᵀ).map fun z => (z : R)).mulVecLin :=
    fun R _ => LinearMap.ext fun g => funext fun y => by
      simp [KhovanovB.reducedDifferential, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
  set M := (Matrix.of (KhovanovB.reducedIncidence D p))ᵀ with hMdef
  have hdZ : KhovanovB.reducedDifferential ℤ D p = M.mulVecLin :=
    (hd ℤ).trans (congrArg _ (Matrix.ext fun _ _ => Int.cast_id))
  have hM : M * M = 0 := Matrix.toLin'.injective (LinearMap.ext fun x => by
    rw [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, map_zero, LinearMap.zero_apply,
      ← Matrix.mulVecLin_apply, ← Matrix.mulVecLin_apply, ← hdZ]
    exact KhovanovB.range_reducedDifferential_le_ker_of_commRing p ℤ ⟨x, rfl⟩)
  rw [eF.finrank_eq]
  have e' := (eZ.toAddEquiv.symm.trans e)
  rw [hdZ] at e'
  rw [hd F]
  exact finrank_homology_eq_one M hM e' F

end FarTopology.KH
