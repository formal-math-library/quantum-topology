/-
`Y₀` and its square are points.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.FixedPoints
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientFree
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.PointLike

/-!
# The point `Y₀`

The variety of chains of length zero is a point, and so is its square; the structure sheaf of the
diagonal of the square, twisted by `j`, is the line of weight `j`.

## Main results

* the instance `IsPointLike (chartDiagram (Nat.zero_le N) d w)`
* `KernelCalculus.CautisKamnitzer.nonempty_twist_diagonalSheaf_iso_pointLikeLine`
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram

noncomputable section

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

open KernelCalculus

variable (N : ℕ) (d : ℤ) (w : Fin 2 → ℤ)

/-- The only open of `Y₀` is its only chart. -/
instance subsingleton_chartSet_zero : Subsingleton (ChartSet 0) :=
  ⟨fun U V => Subtype.ext (U.2.eq_univ.trans V.2.eq_univ.symm)⟩

instance isPointLike_chartDiagram_zero : IsPointLike (chartDiagram (Nat.zero_le N) d w) where
  subsingleton := inferInstance
  bijective_algebraMap U := by
    obtain ⟨K, -, -⟩ := exists_word_point (Nat.zero_le N) (![] : Fin 0 → Fin 2)
    obtain ⟨φ, -, -⟩ := (isUniversalFor_chartChain (Nat.zero_le N) U).2 ℂ K fun s _ i => by
      obtain rfl := Fin.fin_one_eq_zero i
      rw [K.space_zero]
      exact ⟨0, Matrix.ext fun r => r.elim0, by
        rw [Matrix.mulVecLin_zero, LinearMap.range_zero]⟩
    have e : (Algebra.ofId ℂ (chartOverlap (Nat.zero_le N) U)).comp φ = AlgHom.id ℂ _ :=
      (isUniversalFor_chartChain (Nat.zero_le N) U).algHom_ext
        (Chain.subsingleton_zero.elim _ _)
    exact ⟨Function.LeftInverse.injective (g := φ) fun r => φ.commutes r,
      fun g => ⟨φ g, DFunLike.congr_fun e g⟩⟩

instance : Nonempty (ChartSet 0) := ⟨⟨Finset.univ, Finset.univ_nonempty⟩⟩

/-- The weight pieces of the diagonal of the point: a line in weight zero. -/
theorem finrank_diagonalSheaf_point
    (A : ((chartDiagram (Nat.zero_le N) d w).prod (chartDiagram (Nat.zero_le N) d w)).Site) :
    Module.Finite ℂ ((diagonalSheaf (Nat.zero_le N) d w).obj.obj A) ∧
      Module.finrank ℂ ((diagonalSheaf (Nat.zero_le N) d w).obj.obj A) =
        if A.wt = 0 then 1 else 0 := by
  let Z := (chartDiagram (Nat.zero_le N) d w).prod (chartDiagram (Nat.zero_le N) d w)
  let M : Z.Modules := diagonalSheaf (Nat.zero_le N) d w
  obtain ⟨x, hx⟩ := (Subquotient.isFreeOn_unit (X := Z) A.pos).exists_generator_restrictTo
    (locusIdeal (Nat.zero_le N) (Nat.zero_le N) fun _ _ K K' => K = K')
    fun h y hy => res_mem_locusIdeal _ _ _ h y hy
  obtain ⟨hsurj, hker⟩ := hx A le_rfl
  by_cases h : A.wt = 0
  · rw [if_pos h]
    have hA : A = (⟨A.pos, 0⟩ : Z.Site) := site_eq_of_wt_eq h
    let L : ℂ →ₗ[ℂ] M.obj.obj A :=
      LinearMap.toSpanSingleton ℂ _ (M.obj.map (eqToHom hA.symm) x)
    have hL : ∀ f : (⟨A.pos, 0⟩ : Z.Site) ⟶ A, M.obj.map f x = L (siteScalar f) := fun f => by
      have hf : f = siteScalar f • eqToHom hA.symm := siteScalar_ext <| by
        rw [siteScalar_smul]
        have : siteScalar (eqToHom hA.symm : (⟨A.pos, 0⟩ : Z.Site) ⟶ A) = 1 := by
          obtain ⟨q, k⟩ := A
          change k = 0 at h
          subst h
          exact siteScalar_id _
        rw [this, mul_one]
      conv_lhs => rw [hf, modules_map_smul]
      rfl
    have hbij : Function.Bijective L := by
      refine ⟨(injective_iff_map_eq_zero L).2 fun r hr => ?_, fun y => ?_⟩
      · by_contra h0
        let f : (⟨A.pos, 0⟩ : Z.Site) ⟶ A := r • eqToHom hA.symm
        have hs : M.obj.map f x = 0 := by
          rw [modules_map_smul]
          exact hr
        let φ : Z.ring A.pos →ₐ[ℂ] ℂ := (Z.constEquiv A.pos).symm.toAlgHom
        have h1 := (hker f).1 hs ℂ φ (Chain.subsingleton_zero.elim _ _)
        refine h0 ?_
        have h2 : φ f.1 = r * φ (eqToHom hA.symm : (⟨A.pos, 0⟩ : Z.Site) ⟶ A).1 :=
          map_smul φ r _
        have h3 : φ (eqToHom hA.symm : (⟨A.pos, 0⟩ : Z.Site) ⟶ A).1 = 1 := by
          obtain ⟨q, k⟩ := A
          change k = 0 at h
          subst h
          exact map_one φ
        exact ((h2.trans ((congrArg (r * ·) h3).trans (mul_one r))).symm.trans h1 : r = 0)
      · obtain ⟨f, hf⟩ := hsurj y
        exact ⟨siteScalar f, (hL f).symm.trans hf⟩
    let e := LinearEquiv.ofBijective L hbij
    exact ⟨Module.Finite.equiv e, e.finrank_eq.symm.trans (Module.finrank_self ℂ)⟩
  · rw [if_neg h]
    have : Subsingleton (M.obj.obj A) := subsingleton_of_forall_eq 0 fun y => by
      obtain ⟨f, hf⟩ := hsurj y
      rw [← hf, show f = 0 from siteScalar_ext ((siteScalar_eq_zero
        (A := (⟨A.pos, 0⟩ : Z.Site)) (Ne.symm h) f).trans (map_zero _).symm)]
      show (M.obj.map (0 : (⟨A.pos, 0⟩ : Z.Site) ⟶ A)) x = 0
      rw [modules_map_zero]
      rfl
    exact ⟨inferInstance, Module.finrank_zero_of_subsingleton⟩

/-- The structure sheaf of the diagonal of the point, twisted by `j`, is the line of weight
`j`. -/
theorem nonempty_twist_diagonalSheaf_iso_pointLikeLine (j : ℤ) :
    Nonempty ((((chartDiagram (Nat.zero_le N) d w).prod
          (chartDiagram (Nat.zero_le N) d w)).twist j).obj (diagonalSheaf (Nat.zero_le N) d w) ≅
      pointLikeLine _ j) := by
  let Z := (chartDiagram (Nat.zero_le N) d w).prod (chartDiagram (Nat.zero_le N) d w)
  let e := (pointLikeEquivalence Z).trans pointEquivalence
  let H : GradedObject ℤ (ModuleCat.{0} ℂ) :=
    e.functor.obj ((Z.twist j).obj (diagonalSheaf (Nat.zero_le N) d w))
  have hH (i : ℤ) : Module.Finite ℂ (H i) ∧ Module.finrank ℂ (H i) = if i = j then 1 else 0 := by
    refine ⟨(finrank_diagonalSheaf_point N d w _).1,
      (finrank_diagonalSheaf_point N d w _).2.trans ?_⟩
    exact if_congr sub_eq_zero rfl rfl
  have hline (i : ℤ) : Module.Finite ℂ (GradedVectorPoint.line ℂ j i) ∧
      Module.finrank ℂ (GradedVectorPoint.line ℂ j i) = if i = j then 1 else 0 := by
    by_cases hi : i = j
    · subst hi
      rw [if_pos rfl]
      let l := (GradedObject.singleObjApplyIso i (ModuleCat.of ℂ ℂ)).toLinearEquiv
      exact ⟨Module.Finite.equiv l.symm, l.finrank_eq.trans (Module.finrank_self ℂ)⟩
    · rw [if_neg hi]
      have := ModuleCat.subsingleton_of_isZero (GradedVectorPoint.isZero_line_apply ℂ hi)
      exact ⟨inferInstance, Module.finrank_zero_of_subsingleton⟩
  obtain ⟨u⟩ := (GradedVectorPoint.nonempty_iso_iff_finrank (fun i => (hH i).1)
    fun i => (hline i).1).2 fun i => (hH i).2.trans (hline i).2.symm
  exact ⟨e.unitIso.app _ ≪≫ e.inverse.mapIso u⟩

end KernelCalculus.CautisKamnitzer
