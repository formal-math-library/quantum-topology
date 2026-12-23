/-
Linear forms on the Lie algebra that put two Borel subgroups in opposite position.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Conjugate
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Normalizer
import Canon.Lemmas.ClassicalLanglands.SquareRoot.TangentConvolution
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.NilpotentVector

/-!
# Linear forms on the Lie algebra and opposite Borel subgroups

Let `B` be a Borel subgroup of a reductive group with a maximal torus in it. The unipotent elements
of `B` carry every Borel subalgebra to one that contains the Lie algebra of the torus. So a linear
form that is generic on the unipotent radical of `B`, and vanishes on the Lie algebra of another
Borel subgroup, puts the two in opposite position: the simple root vectors are not in the second
one.

## Main results

* `HopfAlgebra.RootDecomposition.exists_base_adjoint_mem`: Borel subalgebras and the torus.
* `HopfAlgebra.IsReductive.exists_mul_eq_of_linearForm`: opposite Borel subgroups.
-/

noncomputable section

open FurtherTheory.KostantSection Module RootPairing WithConv

universe u v

namespace HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

namespace RootDecomposition

variable {X : Type u} [AddCommGroup X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι : Type v}
  {Y : Type u} [AddCommGroup Y] {R : RootDatum ι X Y}

/-- The span of the torus and of root vectors, after an automorphism of the group. -/
private theorem map_mem_torusRootSpan (F : RootDecomposition φ R) (e : H ≃ₐc[k] H) {S : Set ι}
    {ξ : PointDerivation k H} (hξ : ξ ∈ F.torusRootSpan S) :
    PointDerivation.map (e : H →ₐc[k] H) ξ ∈ (F.comp e).torusRootSpan S := by
  refine (sup_le ?_ (Submodule.span_le.2 ?_) : F.torusRootSpan S ≤
    ((F.comp e).torusRootSpan S).comap (PointDerivation.map (e : H →ₐc[k] H)).toLinearMap) hξ
  · rintro _ ⟨l, rfl⟩
    exact Submodule.mem_sup_left ⟨l, torusLie_comp e l⟩
  · rintro _ ⟨i, hi, rfl⟩
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, hi, rfl⟩)

/-- A base for which the simple roots of another one are negative is the opposite one. -/
private theorem isPos_iff_not_of_support [Finite ι] {a b : R.Base}
    (h : ∀ i ∈ b.support, ¬ a.IsPos i) (i : ι) : a.IsPos i ↔ ¬ b.IsPos i := by
  have key (i : ι) (hi : b.IsPos i) : a.height i < 0 := by
    refine hi.induction_on_add (p := fun i ↦ a.height i < 0) (fun j hj ↦ ?_)
      fun i j m hm hi hj ↦ ?_
    · have := a.height_ne_zero j
      have := mt a.isPos_iff.2 (h j hj)
      omega
    · have := a.height_ne_zero j
      have := mt a.isPos_iff.2 (h j hj)
      rw [a.height_add hm]
      omega
  refine ⟨fun hi hi' ↦ (key i hi').not_gt (a.isPos_iff.1 hi), fun hi ↦ ?_⟩
  let := R.indexNeg
  have := key _ ((Base.IsPos.neg_iff_not b i).2 hi)
  rw [a.height_reflectionPerm_self] at this
  exact a.isPos_iff.2 (by omega)

variable [CharZero k] [R.IsReduced] {F : RootDecomposition φ R} {b : R.Base}
  {y : PointDerivation k (AddMonoidAlgebra k X)} {e : PointDerivation k H}

/-- The elements of degree at most `-m` are combinations of root vectors of height at least `m`. -/
private theorem mem_heightSpan_of_mem_lowerPart [Module.Free ℤ X] [Finite ι]
    (hF : IsPrincipalFrame F b y e) {m : ℕ} (hm : 0 < m) {x : PointDerivation k H}
    (hx : x ∈ lowerPart (k := k) (halfNeutral k (-PointDerivation.map φ y)) (-m)) :
    x ∈ F.heightSpan b m := by
  refine weightPart_induction _ (p := fun x ↦ x ∈ F.heightSpan b m) (fun n hn x hx ↦ ?_)
    (zero_mem _) (fun _ _ ↦ add_mem) hx
  obtain ⟨l, rfl⟩ := exists_torusVector_eq y
  have hn' : n ≤ -m := hn
  rw [weightPiece_halfNeutral_neg, mem_weightPiece_halfNeutral, map_torusVector] at hx
  refine Submodule.span_mono (Set.image_mono fun i hi ↦ ?_)
    (F.mem_rootSpan_of_lie_torusLie (by exact_mod_cast (by omega : 2 * -n ≠ 0)) hx)
  have h := hF.root_eq_height i
  rw [characterDifferential_torusVector, show l (R.root i) = _ from hi] at h
  have : (2 * -n : ℤ) = 2 * b.height i := by exact_mod_cast h
  change (m : ℤ) ≤ b.height i
  omega

variable [IsAlgClosed k] [Algebra.FiniteType k H]

/-- For `h` the sum of the positive coroots and `u` of positive height, a unipotent element carries
`h + u` to `h`. -/
private theorem exists_isShiftUnipotent (hF : IsPrincipalFrame F b y e) {u : PointDerivation k H}
    (hu : u ∈ lowerPart (k := k) (halfNeutral k (-PointDerivation.map φ y)) (-1)) :
    ∃ v, IsShiftUnipotent (halfNeutral k (-PointDerivation.map φ y)) (Set.Iic (-1))
        (lieAdjointRepresentation k H v) ∧
      lieAdjointRepresentation k H v (PointDerivation.map φ y + u) = PointDerivation.map φ y := by
  set h := PointDerivation.map φ y
  have htop := iSup_weightPiece_halfNeutral_neg (k := k) hF.iSup_weightPiece_eq_top
  have h0 : h ∈ weightPiece (k := k) (halfNeutral k (-h)) 0 := by
    rw [weightPiece_halfNeutral_neg, neg_zero]
    exact IsPrincipalFrame.map_mem_weightPiece_zero y
  obtain ⟨Q, hQ⟩ := exists_graded_inverse (halfNeutral k (-h)) htop (P := LieAlgebra.ad k _ h)
    (fun n z hz ↦ by simpa using lie_mem_weightPiece _ h0 hz) fun n hn z hz hz0 ↦ by
      rw [weightPiece_halfNeutral_neg, mem_weightPiece_halfNeutral] at hz
      exact (smul_eq_zero_iff_right (by exact_mod_cast (by omega : 2 * -n ≠ 0))).1
        (hz.symm.trans hz0)
  obtain ⟨τ, -, hτ⟩ := exists_elimination (halfNeutral k (-h)) htop
    (hasExponentials_adjointRepresentation (k := k) (H := H)) h0 (C := ⊥) Q fun n hn w hw ↦ by
      obtain ⟨h1, h2⟩ := hQ n hn w hw
      exact ⟨by rwa [sub_zero], (Submodule.mem_bot k).2 (sub_eq_zero.2 h2.symm)⟩
  obtain ⟨h1, -, v, hv, hv'⟩ := hτ u (by rwa [zero_sub])
  exact ⟨v, hv, by rw [hv', (Submodule.mem_bot k).1 h1, add_zero]⟩

variable [ConnectedSpace (PrimeSpectrum H)] [Module.Free ℤ X] [Finite ι]

/-- **Borel subalgebras and the torus.** A unipotent element `v` of a Borel subgroup carries a
conjugate of a Borel subalgebra to one that contains the torus: `v` keeps the Lie algebra of the
first Borel subgroup and moves its simple root vectors by terms of larger height. -/
theorem exists_base_adjoint_mem (F : RootDecomposition φ R) (b c : R.Base)
    (g : WithConv (H →ₐ[k] k)) :
    ∃ (v : WithConv (H →ₐ[k] k)) (a : R.Base),
      (∀ ξ ∈ F.borelSubalgebra b, lieAdjointRepresentation k H v ξ ∈ F.borelSubalgebra b) ∧
      (∀ i ∈ b.support, lieAdjointRepresentation k H v⁻¹ (F.rootVec i) - F.rootVec i ∈
        F.heightSpan b 2) ∧
      ∀ ξ ∈ F.borelSubalgebra a,
        lieAdjointRepresentation k H (v * g)⁻¹ ξ ∈ F.borelSubalgebra c := by
  have := Fintype.ofFinite ι
  have hF := F.isPrincipalFrame_twoRho b
  set t := SatakeTheory.twoRhoCheckMap k b
  have ht (i : ι) : t (R.root i) ≠ 0 := by
    rw [SatakeTheory.twoRhoCheckMap_root]
    exact Int.cast_ne_zero.2 (mul_ne_zero two_ne_zero (b.height_ne_zero i))
  set ρ := lieAdjointRepresentation k H
  set d := halfNeutral k (-PointDerivation.map φ (torusVector k X t))
  have hroot (i : ι) : F.rootVec i ∈ weightPiece (k := k) d (-b.height i) := by
    rw [weightPiece_halfNeutral_neg, neg_neg]
    exact hF.rootVec_mem_weightPiece i
  have hJ := F.isBorel c
  have := hJ.prop.1.1
  obtain ⟨x, hx, u, hu, hxu⟩ := Submodule.mem_sup.1
    ((F.comp (pointConjugationEquiv g⁻¹.ofConv)).torusLie_mem_sup b hJ t)
  have hu' : -ρ g u ∈ lowerPart (k := k) d (-1) := by
    refine neg_mem ((Submodule.span_le.2 ?_ : _ ≤ (lowerPart (k := k) d (-1)).comap (ρ g)) hu)
    rintro _ ⟨i, hi, rfl⟩
    have h : ρ g ((F.comp (pointConjugationEquiv g⁻¹.ofConv)).rootVec i) = F.rootVec i :=
      (congrArg (ρ g) (map_pointConjugationEquiv _ _)).trans (ρ.self_inv_apply g _)
    exact weightPiece_le_lowerPart _ (by have := b.isPos_iff.1 hi; omega) (h ▸ hroot i)
  obtain ⟨v, hv, hv'⟩ := exists_isShiftUnipotent hF hu'
  have hgx : ρ (v * g) x = torusLie φ t := by
    rw [map_mul, Module.End.mul_apply, show ρ g x = PointDerivation.map φ (torusVector k X t) +
      -ρ g u from ?_, hv', map_torusVector]
    rw [← sub_eq_add_neg, eq_sub_iff_add_eq, ← map_add, hxu, torusLie_comp,
      map_pointConjugationEquiv, map_torusVector]
    exact ρ.self_inv_apply g _
  let F' := F.comp (pointConjugationEquiv (v * g)⁻¹.ofConv)
  have hx' : torusLie (φ.comp (pointConjugationEquiv (v * g)⁻¹.ofConv : H →ₐc[k] H)) t = x := by
    rw [torusLie_comp, map_pointConjugationEquiv, ← hgx]
    exact ρ.inv_self_apply _ x
  obtain ⟨a, ha⟩ := F'.exists_base_idealLie_le hJ.prop.2
    (F'.torusLie_mem_idealLie b hJ ht (hx' ▸ hx))
  have := F'.isSolvable_borelSubalgebra a
  refine ⟨v, a, fun ξ hξ ↦ ?_, fun i hi ↦ ?_, fun ξ hξ ↦ ?_⟩
  · have key {n : ℤ} (hn : n ≤ 0) {z : PointDerivation k H} (hz : z ∈ weightPiece (k := k) d n)
        (hzb : z ∈ F.borelSubalgebra b) : ρ v z ∈ F.borelSubalgebra b := by
      have h := mem_heightSpan_of_mem_lowerPart hF one_pos (lowerPart_mono _ (by omega)
        ((isShiftUnipotent_Iic_iff d (j := 1)).1 hv n z hz))
      exact sub_add_cancel (ρ v z) z ▸ add_mem (Submodule.mem_sup_right h) hzb
    refine (sup_le ?_ (Submodule.span_le.2 ?_) : F.torusRootSpan {i | b.IsPos i} ≤
      (F.borelSubalgebra b).toSubmodule.comap (ρ v)) hξ
    · rintro _ ⟨m, rfl⟩
      refine key le_rfl ?_ (F.torusLie_mem_borelSubalgebra b m)
      rw [torusLieHom_apply, ← map_torusVector, weightPiece_halfNeutral_neg, neg_zero]
      exact IsPrincipalFrame.map_mem_weightPiece_zero _
    · rintro _ ⟨i, hi, rfl⟩
      exact key (by have := b.isPos_iff.1 hi; omega) (hroot i)
        ((F.rootVec_mem_borelSubalgebra_iff b).2 hi)
  · exact mem_heightSpan_of_mem_lowerPart hF two_pos (lowerPart_mono _ (by
      rw [Base.height_one_of_mem_support hi]; norm_num)
      ((isShiftUnipotent_Iic_iff d (j := 1)).1 (isShiftUnipotent_inv d hv) _ _ (hroot i)))
  · have h := map_mem_torusRootSpan F (pointConjugationEquiv (v * g)⁻¹.ofConv) hξ
    rw [map_pointConjugationEquiv] at h
    exact (F.mem_borelSubalgebra_iff_forall_borelIdeal c).2 (le_idealLie_of_isSolvable hJ ha h)

end RootDecomposition

/-- The adjoint actions on tangent vectors and on point derivations. -/
private theorem tangentAdjoint_pointTangent (g : Points k H k) (ξ : PointDerivation k H) :
    tangentAdjoint g (pointTangent k H ξ) =
      pointTangent k H (lieAdjointRepresentation k H g.val ξ) := by
  have hg : g.toConvForm * g⁻¹.toConvForm = 1 := by
    rw [← Points.toConvForm_mul, mul_inv_cancel, Points.toConvForm_one]
  have h : toConv (PointDerivation.toForm k H (PointDerivation.adjoint g.toAlgHom ξ)) *
      g.toConvForm = g.toConvForm * toConv (PointDerivation.toForm k H ξ) := by
    rw [PointDerivation.toConv_toForm_adjoint, mul_assoc, Points.toConvForm,
      toConv_pointInv_mul_toLinearMap, mul_one]
  refine Subtype.ext (WithConv.toConv_injective (?_ : toConv (tangentAdjoint g _ : H →ₗ[k] k) =
    toConv (PointDerivation.toForm k H (PointDerivation.adjoint g.toAlgHom ξ))))
  rw [← mul_one (toConv (tangentAdjoint g _ : H →ₗ[k] k)), ← hg, ← mul_assoc,
    toConv_tangentAdjoint_mul, ← mul_one (toConv (PointDerivation.toForm k H _)), ← hg, ← mul_assoc,
    h]
  rfl

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- A Borel subgroup with the torus of a root decomposition is that of a base. -/
private theorem exists_base_eq {Q : BorelTorus k H Λ} {φ : H →ₐc[k] AddMonoidAlgebra k Λ}
    {ι : Type v} [Finite ι] {Y : Type u} [AddCommGroup Y] {R : RootDatum ι Λ Y} [R.IsReduced]
    (F : RootDecomposition φ R) (h : Q.torus = φ) :
    ∃ c : R.Base, Q.borel = F.borelIdeal c ∧ Q.positiveRoots = R.root '' {i | c.IsPos i} := by
  subst h
  obtain ⟨c, hc⟩ := F.exists_base_borel_eq (P := Q)
  exact ⟨c, hc, F.positiveRoots_eq hc⟩

variable [ConnectedSpace (PrimeSpectrum H)]

/-- **Generic linear forms and opposite Borel subgroups.** If a linear form is zero on the conjugate
of the opposite Borel subalgebra by `g`, and on the positive root vectors that are not simple, but
not on the simple ones, then `g` is a product of points of the two Borel subgroups. -/
theorem IsReductive.exists_mul_eq_of_linearForm (hH : IsReductive k H) {P : Pinning k H Λ}
    {Q : BorelTorus k H Λ} (hQ : Q.torus = P.torus)
    (hQ' : ∀ α, α ∈ Q.positiveRoots ↔ -α ∈ P.positiveRoots) {l : tangentSpace k H k →ₗ[k] k}
    (h₁ : ∀ α : P.simpleRoots, l (pointTangent k H (P.rootVector α)) ≠ 0)
    (h₂ : ∀ β ∈ P.positiveRoots, β ∉ P.simpleRoots → ∀ e ∈ P.weightSpace β,
      l (pointTangent k H e) = 0)
    {g : Points k H k} (hg : ∀ e ∈ Q.borelLie, l (tangentAdjoint g (pointTangent k H e)) = 0) :
    ∃ b u : Points k H k, (∀ a ∈ P.borel, b.val.ofConv a = 0) ∧
      (∀ a ∈ Q.borel, u.val.ofConv a = 0) ∧ g = b * u := by
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hH.exists_rootDecomposition P.torus_surjective
    fun ξ hξ ↦ hH.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective
      P.isMaximalTorus hξ
  obtain ⟨b, hb⟩ := F.exists_base_borel_eq
  obtain ⟨c, hcQ, hcpos⟩ := exists_base_eq F hQ
  have hpos := F.positiveRoots_eq hb
  obtain ⟨v, a, hv, hv', ha⟩ := F.exists_base_adjoint_mem b c g.val
  have hneg (i : ι) (hi : i ∈ b.support) : ¬ a.IsPos i := fun hai ↦ by
    have h2 : F.heightSpan b 2 ≤ LinearMap.ker (l ∘ₗ (pointTangent k H).toLinearMap) :=
      Submodule.span_le.2 (by
        rintro _ ⟨j, hj, rfl⟩
        have hj' : (2 : ℤ) ≤ b.height j := hj
        refine h₂ _ (hpos ▸ ⟨j, b.isPos_iff.2 (by omega), rfl⟩) (fun h ↦ ?_) _
          (P.mem_weightSpace_iff_forall_lie.2 fun l ↦ F.lie_torus l j)
        have hj₀ := R.root.injective.mem_set_image.1 (F.simpleRoots_eq hb ▸ h)
        rw [Base.height_one_of_mem_support hj₀] at hj'
        omega)
    have h := hg _ (Q.mem_borelLie.2 fun x hx ↦ (F.mem_borelSubalgebra_iff_forall_borelIdeal c).1
      (ha _ ((F.rootVec_mem_borelSubalgebra_iff a).2 hai)) x (hcQ ▸ hx))
    rw [tangentAdjoint_pointTangent, mul_inv_rev, map_mul, Module.End.mul_apply,
      Representation.self_inv_apply, ← sub_add_cancel (lieAdjointRepresentation k H v⁻¹ _)
      (F.rootVec i), map_add, map_add, show l (pointTangent k H _) = 0 from h2 (hv' i hi),
      zero_add] at h
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1
      (F.mem_span_rootVec (P.mem_weightSpace_iff_forall_lie.1 (P.rootVector_mem (R.root i))))
    exact h₁ ⟨R.root i, F.simpleRoots_eq hb ▸ ⟨i, hi, rfl⟩⟩ (by rw [← hr, map_smul, map_smul, h,
      smul_zero])
  have hac : {i | c.IsPos i} = {i | a.IsPos i} := by
    ext i
    have h := hQ' (R.root i)
    rw [hpos, hcpos, ← R.reflection_apply_self, ← R.root_reflectionPerm] at h
    let := R.indexNeg
    have h' := (Base.IsPos.neg_iff_not b i).trans
      (RootDecomposition.isPos_iff_not_of_support hneg i).symm
    exact ((R.root.injective.mem_set_image (s := {i | c.IsPos i})).symm.trans
      (h.trans (R.root.injective.mem_set_image (s := {i | b.IsPos i})))).trans h'
  have := (F.isBorel b).prop.1.1
  have := (F.isBorel c).prop.1.1
  let v' : Points k H k := .ofAlgHom k H v.ofConv
  have hb' := F.mem_pointsOn_borelIdeal b (z := v') hv
  have hc' := F.mem_pointsOn_borelIdeal c (z := (v' * g)⁻¹) fun ξ hξ ↦ by
    rw [Units.val_inv_eq_inv_val]
    exact ha ξ (hac ▸ hξ : ξ ∈ F.torusRootSpan {i | a.IsPos i})
  exact ⟨v'⁻¹, v' * g, fun x hx ↦ apply_eq_zero_of_mem_pointsOn (inv_mem hb') (hb ▸ hx),
    fun x hx ↦ apply_eq_zero_of_mem_pointsOn (inv_mem_iff.1 hc') (hcQ ▸ hx), by group⟩

end HopfAlgebra
