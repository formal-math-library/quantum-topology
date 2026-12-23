import Canon.Lemmas.VonNeumann.CentralCorner.StandardForm
import Canon.Lemmas.VonNeumann.CentralDecomposition
import Canon.Lemmas.VonNeumann.ConnesFusion.Invertible
import Canon.Lemmas.VonNeumann.NormalHom.Basic
import Canon.Lemmas.VonNeumann.NormalHom.CompletelyAdditive
import Canon.Lemmas.VonNeumann.NormalHom.Kernel
import Canon.Lemmas.VonNeumann.StandardForm.Uniqueness
import Canon.VonNeumann.Generated
import Canon.Lemmas.VonNeumann.AdjunctionTriangle

/-!
# Adjunctions along a surjection of algebras

A surjective normal homomorphism `N → Q` is an isomorphism on a central corner of `N`, so the
standard space of `Q` is that corner of the standard space of `N`. A bimodule over `Q` seen over
`N` has the same bounded vectors and the same fusions, and adjoint bimodules stay adjoint.

## Main results

* `VonNeumannAlgebra.StandardForm.exists_isometry_of_surjective`: the corner.
* `VonNeumannAlgebra.Bimodule.Adjunction.nonempty_pullback`: adjunctions are pulled back.
-/

universe u

open CategoryTheory
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

open StandardForm

variable {H K L : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {Q : VonNeumannAlgebra L}

/-- A surjective normal homomorphism is an isomorphism on a central corner. -/
theorem NormalStarAlgHom.exists_bijective_centralCorner (σ : NormalStarAlgHom N Q)
    (hσ : Function.Surjective σ) :
    ∃ (z : K →L[ℂ] K) (hz : z ∈ centreAlgebra N) (_ : IsStarProjection z)
      (ρ : NormalStarAlgHom (centralCorner hz) Q), Function.Bijective ρ ∧
      σ (centralElement hz) = 1 ∧ ∀ n, ρ (cornerMap hz n) = σ n := by
  obtain ⟨z, hzp, hzc, hz1, hzker, -⟩ :=
    IsNormalMap.exists_central_projection_ker σ.rep σ.isNormalMap_rep
  have hz : (z : K →L[ℂ] K) ∈ centreAlgebra N := (mem_centreAlgebra N).2 ⟨z.2,
    mem_commutant_iff.2 fun g hg => congrArg Subtype.val (hzc ⟨g, hg⟩).eq⟩
  have hp : IsStarProjection (z : K →L[ℂ] K) :=
    ⟨congrArg Subtype.val hzp.isIdempotentElem.eq, congrArg Subtype.val hzp.isSelfAdjoint.star_eq⟩
  have hσz : σ.toStarAlgHom (centralElement hz) = 1 := Subtype.ext hz1
  let s := σ.toStarAlgHom
  have hσx : ∀ x, s (cornerExtend hz hp (cornerMap hz x)) = s x := fun x => by
    rw [show cornerExtend hz hp (cornerMap hz x) = x * centralElement hz from
      Subtype.ext (cornerExtend_cornerMap hz hp x), map_mul]
    exact (congrArg (s x * ·) hσz).trans (mul_one _)
  let f : (centralCorner hz).toStarSubalgebra →⋆ₐ[ℂ] Q.toStarSubalgebra :=
    { toFun := fun y => s (cornerExtend hz hp y)
      map_one' := (congrArg s (cornerExtend_one hz hp)).trans hσz
      map_mul' := fun x y => (congrArg s (cornerExtend_map_mul hz hp x y)).trans (map_mul s _ _)
      map_zero' := (congrArg s (map_zero (cornerExtend hz hp))).trans (map_zero s)
      map_add' := fun x y => (congrArg s (map_add (cornerExtend hz hp) x y)).trans (map_add s _ _)
      commutes' := fun c => (congrArg s (congrArg (cornerExtend hz hp)
          (AlgHomClass.commutes (cornerMap hz) c).symm)).trans
            ((hσx _).trans (AlgHomClass.commutes s c))
      map_star' := fun x => (congrArg s (cornerExtend_star hz hp x)).trans (map_star s _) }
  have hf : Function.Bijective f := by
    refine ⟨fun x y hxy => ?_, fun q => ?_⟩
    · have hxy' : s (cornerExtend hz hp x - cornerExtend hz hp y) = 0 :=
        (map_sub s _ _).trans (sub_eq_zero.2 hxy)
      have h := (hzker _).1 (congrArg Subtype.val hxy')
      have e : ∀ u, cornerExtend hz hp u * z = cornerExtend hz hp u := fun u =>
        cornerExtend_mul_centralElement hz hp u
      have h' : cornerExtend hz hp x = cornerExtend hz hp y := sub_eq_zero.1
        ((congrArg₂ (· - ·) (e x) (e y)).symm.trans ((sub_mul _ _ _).symm.trans h))
      exact (cornerMap_cornerExtend hz hp x).symm.trans
        ((congrArg (cornerMap hz) h').trans (cornerMap_cornerExtend hz hp y))
    · obtain ⟨n, rfl⟩ := hσ q
      exact ⟨cornerMap hz n, hσx n⟩
  exact ⟨_, hz, hp, ⟨f, isNormalMap_of_bijective f hf⟩, hf, hσz, hσx⟩

/-- The standard space of a quotient is a central corner of the standard space. -/
theorem StandardForm.exists_isometry_of_surjective (T : StandardForm N) (T₀ : StandardForm Q)
    (σ : NormalStarAlgHom N Q) (hσ : Function.Surjective σ) :
    ∃ (z : N.toStarSubalgebra) (v : T₀.space →L[ℂ] T.space), σ z = 1 ∧
      (ContinuousLinearMap.adjoint v) ∘L v = 1 ∧
      v ∘L ContinuousLinearMap.adjoint v = (T.right z).unop ∧
      (∀ n w, v (T₀.rep (σ n) w) = T.rep n (v w)) ∧
      ∀ n w, v ((T₀.right (σ n)).unop w) = (T.right n).unop (v w) := by
  obtain ⟨z, hz, hp, ρ, hf, hσz, hρ⟩ := σ.exists_bijective_centralCorner hσ
  have hr : Set.range (T₀.rep.comp ρ.toStarAlgHom) = Set.range T₀.rep :=
    hf.surjective.range_comp T₀.rep
  have hbi : ∀ w ∈ (Set.range (T₀.rep.comp ρ.toStarAlgHom)).centralizer.centralizer,
      w ∈ Set.range (T₀.rep.comp ρ.toStarAlgHom) := by
    rw [hr]
    cases T₀
    assumption
  have hright : ∀ q w, (T₀.right q).unop w = T₀.J (T₀.rep (star q) (T₀.J w)) := by
    cases T₀
    assumption
  have hcomm : ∀ w : T₀.space →L[ℂ] T₀.space,
      w ∈ (Set.range T₀.rep).centralizer ↔ ∃ q, (T₀.right q).unop = w := by
    cases T₀
    assumption
  have hcomm' : ∀ w : T₀.space →L[ℂ] T₀.space,
      w ∈ (Set.range (T₀.rep.comp ρ.toStarAlgHom)).centralizer ↔
        ∃ y, (T₀.right (ρ.toStarAlgHom y)).unop = w := by
    rw [hr]
    exact fun w => (hcomm w).trans hf.surjective.exists
  have hcentral : ∀ c : Q.toStarSubalgebra, (c : L →L[ℂ] L) ∈ Q.commutant →
      (T₀.right c).unop = T₀.rep c := by
    cases T₀
    assumption
  have hcone : ∀ q : Q.toStarSubalgebra, ∀ w ∈ T₀.cone,
      T₀.rep q ((T₀.right (star q)).unop w) ∈ T₀.cone := by
    cases T₀
    assumption
  let T₁ : StandardForm (VonNeumannAlgebra.centralCorner hz) := by
    refine' { space := T₀.space, rep := T₀.rep.comp ρ.toStarAlgHom, J := T₀.J,
              right := T₀.right.comp ρ.toStarAlgHom, cone := T₀.cone, .. }
    all_goals first
      | exact T₀.rep_injective.comp hf.injective
      | exact hbi
      | exact hcomm'
      | exact fun y w => (hright (ρ.toStarAlgHom y) w).trans
          (congrArg (fun q => T₀.J (T₀.rep q (T₀.J w))) (map_star ρ.toStarAlgHom y).symm)
      | exact fun c hc => hcentral (ρ.toStarAlgHom c) (mem_commutant_iff.2 fun g hg => by
          obtain ⟨x, hx⟩ := hf.surjective ⟨g, hg⟩
          obtain rfl : ((ρ.toStarAlgHom x : Q.toStarSubalgebra) : L →L[ℂ] L) = g :=
            congrArg Subtype.val hx
          have h : x * c = c * x := Subtype.ext (mem_commutant_iff.1 hc x x.2)
          exact congrArg Subtype.val ((map_mul ρ.toStarAlgHom x c).symm.trans
            ((congrArg ρ.toStarAlgHom h).trans (map_mul ρ.toStarAlgHom c x))))
      | (cases T₀; assumption)
      | exact (T₀.toBimodule.restrict ρ ρ).6
      | exact (T₀.toBimodule.restrict ρ ρ).8
      | exact (T₀.toBimodule.restrict ρ ρ).7
      | exact (T₀.toBimodule.restrict ρ ρ).9
      | exact (T₀.toBimodule.restrict ρ ρ).10
      | exact (T₀.toBimodule.restrict ρ ρ).5
      | exact (T₀.toBimodule.restrict ρ ρ).4
      | exact fun y w hw => Set.mem_of_eq_of_mem
          (congrArg (fun q : Q.toStarSubalgebra =>
            T₀.rep (ρ.toStarAlgHom y) ((T₀.right q).unop w)) (map_star ρ.toStarAlgHom y))
          (hcone (ρ.toStarAlgHom y) w hw)
  obtain ⟨W', hW, -, hWr, -⟩ := T₁.exists_unitary (T.centralCorner hz hp)
  let W : T₀.space ≃ₗᵢ[ℂ] fixedSpace (T.rep (centralElement hz)) := W'
  refine ⟨centralElement hz, (fixedSpace (T.rep (centralElement hz))).subtypeL ∘L
    (W.toContinuousLinearEquiv : T₀.space →L[ℂ] fixedSpace (T.rep (centralElement hz))),
    hσz, ?_, ?_, fun n w => ?_, fun n w => ?_⟩
  · refine ContinuousLinearMap.ext fun w => ext_inner_left ℂ fun u => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    exact W.inner_map_map u w
  · refine ContinuousLinearMap.ext fun w => ?_
    have hv : ∀ w, ContinuousLinearMap.adjoint
        ((fixedSpace (T.rep (centralElement hz))).subtypeL ∘L
          (W.toContinuousLinearEquiv : T₀.space →L[ℂ] fixedSpace (T.rep (centralElement hz)))) w =
        W.symm ((fixedSpace (T.rep (centralElement hz))).orthogonalProjectionOnto w) := fun w =>
      ext_inner_left ℂ fun u => by
        rw [ContinuousLinearMap.adjoint_inner_right, ← W.inner_map_map, W.apply_symm_apply,
          Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
        rfl
    refine (congrArg (fun u => ((W u : fixedSpace (T.rep (centralElement hz))) : T.space))
      (hv w)).trans ?_
    refine (congrArg Subtype.val (W.apply_symm_apply _)).trans ?_
    refine (Submodule.coe_orthogonalProjectionOnto_apply _ w).trans ?_
    exact (DFunLike.congr_fun (starProjection_fixedSpace
      (T.isStarProjection_rep_centralElement hz hp)) w).trans
        (DFunLike.congr_fun (T.right_centralElement hz) w).symm
  · have h := congrArg Subtype.val (hW (cornerMap hz n) w)
    rw [← hρ n]
    exact h.trans (T.rep_cornerExtend_cornerMap_apply hz hp n (W w))
  · have h := congrArg Subtype.val (hWr (cornerMap hz n) w)
    rw [← hρ n]
    exact h.trans (T.right_cornerExtend_cornerMap_apply hz hp n (W w))

namespace Bimodule.Adjunction

/-- **Pullback of an adjunction.** Bimodules adjoint over `Q` are adjoint over `N` along a
surjective normal homomorphism `N → Q`. -/
theorem nonempty_pullback {S : StandardForm M} {T₀ : StandardForm Q} {X₀ : Bimodule M Q}
    {Y₀ : Bimodule Q M} (a : Adjunction S T₀ X₀ Y₀) (T : StandardForm N)
    (σ : NormalStarAlgHom N Q) (hσ : Function.Surjective σ) :
    Nonempty (Adjunction S T (X₀.pullRight σ) (Y₀.restrict σ (NormalStarAlgHom.id M))) := by
  obtain ⟨z, v, hσz, hvv, hvz, hvl, hvr⟩ := T.exists_isometry_of_surjective T₀ σ hσ
  set X := X₀.pullRight σ
  set Y := Y₀.restrict σ (NormalStarAlgHom.id M)
  have hvl' : ∀ n, v ∘L T₀.rep (σ n) = T.rep n ∘L v := fun n =>
    ContinuousLinearMap.ext (hvl n)
  have hvr' : ∀ n, v ∘L (T₀.right (σ n)).unop = (T.right n).unop ∘L v := fun n =>
    ContinuousLinearMap.ext (hvr n)
  have hvl'' : ∀ n, ContinuousLinearMap.adjoint v ∘L T.rep n =
      T₀.rep (σ n) ∘L ContinuousLinearMap.adjoint v := fun n => by
    have h := congrArg ContinuousLinearMap.adjoint (hvl' (star n))
    simp only [ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.star_eq_adjoint,
      map_star, star_star] at h
    simpa only [← ContinuousLinearMap.star_eq_adjoint] using h.symm
  have hvr'' : ∀ n, ContinuousLinearMap.adjoint v ∘L (T.right n).unop =
      (T₀.right (σ n)).unop ∘L ContinuousLinearMap.adjoint v := fun n => by
    have h := congrArg ContinuousLinearMap.adjoint (hvr' (star n))
    simp only [ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.star_eq_adjoint,
      map_star, MulOpposite.unop_star, star_star] at h
    simpa only [← ContinuousLinearMap.star_eq_adjoint] using h.symm
  -- bounded vectors over `N` are those over `Q`
  have hmem : ∀ ξ : T.boundedVectors X, (ξ : T.space →L[ℂ] X₀.space) ∘L v ∈
      T₀.boundedVectors X₀ := fun ξ => mem_boundedVectors.2 fun q => by
    obtain ⟨n, rfl⟩ := hσ q
    rw [ContinuousLinearMap.comp_assoc, hvr', ← ContinuousLinearMap.comp_assoc,
      mem_boundedVectors.1 ξ.2 n, ContinuousLinearMap.comp_assoc]
    rfl
  let down : T.boundedVectors X → T₀.boundedVectors X₀ := fun ξ => ⟨_, hmem ξ⟩
  have hfix : ∀ ξ : T.boundedVectors X,
      (ξ : T.space →L[ℂ] X₀.space) ∘L (v ∘L ContinuousLinearMap.adjoint v) = ξ := fun ξ => by
    rw [hvz, mem_boundedVectors.1 ξ.2 z]
    show (X₀.right (σ z)).unop ∘L _ = _
    rw [hσz, map_one, MulOpposite.unop_one]
    exact ContinuousLinearMap.id_comp _
  have hup : ∀ ξ₀ : T₀.boundedVectors X₀, ∃ ξ, down ξ = ξ₀ := fun ξ₀ => by
    refine ⟨⟨ξ₀.1 ∘L ContinuousLinearMap.adjoint v, mem_boundedVectors.2 fun n => ?_⟩,
      Subtype.ext ?_⟩
    · rw [ContinuousLinearMap.comp_assoc, hvr'', ← ContinuousLinearMap.comp_assoc,
        mem_boundedVectors.1 ξ₀.2 (σ n), ContinuousLinearMap.comp_assoc]
      rfl
    · show (ξ₀.1 ∘L ContinuousLinearMap.adjoint v) ∘L v = ξ₀.1
      rw [ContinuousLinearMap.comp_assoc, hvv]
      exact ContinuousLinearMap.comp_id _
  have hinner : ∀ ξ ξ' : T.boundedVectors X, innerN (down ξ) (down ξ') = σ (innerN ξ ξ') :=
    fun ξ ξ' => T₀.rep_injective <| by
      calc T₀.rep (innerN (down ξ) (down ξ'))
          = ContinuousLinearMap.adjoint v ∘L T.rep (innerN ξ ξ') ∘L v := by
            rw [rep_innerN, rep_innerN]
            show ContinuousLinearMap.adjoint (_ ∘L v) ∘L (_ ∘L v) = _
            rw [ContinuousLinearMap.adjoint_comp]
            simp only [ContinuousLinearMap.comp_assoc]
        _ = T₀.rep (σ (innerN ξ ξ')) := by
            rw [← hvl', ← ContinuousLinearMap.comp_assoc, hvv]
            exact ContinuousLinearMap.id_comp _
  -- the two fusions
  let F : RelativeTensorProduct T X Y :=
    { toBimodule := a.fusion.toBimodule
      tmul := fun ξ η => a.fusion.tmul (down ξ) η
      inner_tmul := fun ξ ξ' η η' => (a.fusion.inner_tmul _ _ η η').trans
        (congrArg (fun n => ⟪η, Y₀.left n η'⟫_ℂ) (hinner ξ ξ'))
      dense_span := a.fusion.dense_span.mono (Submodule.span_mono (by
        rintro _ ⟨⟨ξ₀, η⟩, rfl⟩
        obtain ⟨ξ, hξ⟩ := hup ξ₀
        exact ⟨(ξ, η), congrArg (fun ζ => a.fusion.tmul ζ η) hξ⟩))
      left_tmul := fun x ξ ξ' η h => a.fusion.left_tmul x _ _ η (by
        show (ξ'.1) ∘L v = _
        rw [h, ContinuousLinearMap.comp_assoc])
      tmul_right := fun m ξ η => a.fusion.tmul_right m (down ξ) η }
  let F' : RelativeTensorProduct S Y X :=
    { toBimodule := a.fusion'.toBimodule.restrict σ σ
      tmul := fun η x => a.fusion'.tmul ⟨η.1, η.2⟩ x
      inner_tmul := fun η η' x x' => a.fusion'.inner_tmul ⟨η.1, η.2⟩ ⟨η'.1, η'.2⟩ x x'
      dense_span := a.fusion'.dense_span.mono (Submodule.span_mono (by
        rintro _ ⟨⟨η, x⟩, rfl⟩
        exact ⟨(⟨η.1, η.2⟩, x), rfl⟩))
      left_tmul := fun n η η' x h => a.fusion'.left_tmul (σ n) _ _ x h
      tmul_right := fun n η x => a.fusion'.tmul_right (σ n) ⟨η.1, η.2⟩ x }
  let s : T.toBimodule ⟶ F'.toBimodule :=
    ⟨a.unit.toCLM ∘L ContinuousLinearMap.adjoint v, fun n => by
      refine ContinuousLinearMap.ext fun w => ?_
      exact (congrArg a.unit.toCLM (DFunLike.congr_fun (hvl'' n) w)).trans
        (DFunLike.congr_fun (a.unit.comp_left (σ n)) _), fun n => by
      refine ContinuousLinearMap.ext fun w => ?_
      exact (congrArg a.unit.toCLM (DFunLike.congr_fun (hvr'' n) w)).trans
        (DFunLike.congr_fun (a.unit.comp_right (σ n)) _)⟩
  let r : F.toBimodule ⟶ S.toBimodule :=
    ⟨a.counit.toCLM, a.counit.comp_left, a.counit.comp_right⟩
  refine ⟨.ofTriangle F F' s r (fun ξ => ?_) fun η => ?_⟩
  · obtain ⟨Z, hZ, hZs⟩ := a.triangle (down ξ)
    refine ⟨Z, fun η m x hm => hZ ⟨η.1, η.2⟩ m x hm, fun w => ?_⟩
    exact (hZs _).trans (DFunLike.congr_fun (hfix ξ) w)
  · obtain ⟨Z, hZ, hZs⟩ := a.triangle' ⟨η.1, η.2⟩
    refine ⟨Z, fun ξ n y hn => hZ (down ξ) (σ n) y fun w => ?_, hZs⟩
    have hn' : T.rep n (v w) = v (ContinuousLinearMap.adjoint a.unit.toCLM
        (a.fusion'.tmul ⟨η.1, η.2⟩ ((ξ : T.space →L[ℂ] X₀.space) (v w)))) := by
      rw [hn (v w)]
      refine (DFunLike.congr_fun (ContinuousLinearMap.adjoint_comp a.unit.toCLM
        (ContinuousLinearMap.adjoint v)) _).trans ?_
      exact DFunLike.congr_fun (ContinuousLinearMap.adjoint_adjoint v) _
    have h := congrArg (ContinuousLinearMap.adjoint v) hn'
    rw [← hvl n w] at h
    exact ((DFunLike.congr_fun hvv _).symm.trans h).trans (DFunLike.congr_fun hvv _)

end Bimodule.Adjunction

end VonNeumannAlgebra
