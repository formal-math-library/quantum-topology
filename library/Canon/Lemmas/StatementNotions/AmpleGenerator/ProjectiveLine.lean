import Canon.Lemmas.SatakeTheory.CohomologyNotions.ProjectiveLineTwist
import Canon.Lemmas.StatementNotions.AmpleGenerator.AffineGenerator
import Canon.Lemmas.StatementNotions.AmpleLineBundle.Twist

/-!
# Line bundles on the projective line

A line bundle on a scheme covered by two affine open sets without Picard group is given by a unit on
their intersection. For the projective line this unit is a constant times a power of the coordinate,
so every line bundle is a power of `𝒪(1)` or inverse to one.

## Main results

* `StatementNotions.exists_hasTransition`: the unit of a line bundle.
* `StatementNotions.zpowers_twist_one`: the line bundles on the projective line.
-/

universe u

noncomputable section

attribute [local instance] DerivedGeometry.sectionsAlgebra

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Scheme Scheme.Modules SatakeTheory

namespace StatementNotions

section TwoOpens

variable {X : Scheme.{u}} {M N : X.Modules} {U V : X.Opens} {u u' : Γ(X, U ⊓ V)}

variable (M u) in
/-- The sheaf has generators on `U` and `V` whose quotient on the intersection is `u`. -/
def HasTransition : Prop :=
  ∃ (e : Γ(M, U)) (e' : Γ(M, V)), IsGenerator M e ∧ IsGenerator M e' ∧
    M.res inf_le_right e' = u • M.res inf_le_left e

/-- Every line bundle is given by a unit. -/
theorem exists_hasTransition (hM : M.IsInvertible) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    [Subsingleton (CommRing.Pic Γ(X, U))] [Subsingleton (CommRing.Pic Γ(X, V))] :
    ∃ u : Γ(X, U ⊓ V), IsUnit u ∧ HasTransition M u := by
  obtain ⟨e, he⟩ := exists_isGenerator hM hU
  obtain ⟨e', he'⟩ := exists_isGenerator hM hV
  obtain ⟨u, hu⟩ := (he _ inf_le_left).2 (M.res inf_le_right e')
  obtain ⟨v, hv⟩ := (he' _ inf_le_right).2 (M.res inf_le_left e)
  refine ⟨u, IsUnit.of_mul_eq_one v ((he _ inf_le_left).1 ?_), e, e', he, he', hu.symm⟩
  dsimp only at hu hv ⊢
  rw [mul_comm, mul_smul, hu, hv, one_smul]

/-- The structure sheaf is given by one. -/
theorem hasTransition_structureModule : HasTransition (structureModule X) (1 : Γ(X, U ⊓ V)) := by
  refine ⟨_, _, isGenerator_one U, isGenerator_one V, ?_⟩
  rw [one_smul]
  exact (map_one (X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op).hom).trans
    (map_one (X.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op).hom).symm

/-- The unit of a tensor product is the product. -/
theorem HasTransition.tensorObj (h : HasTransition M u) (h' : HasTransition N u') :
    HasTransition (Scheme.Modules.tensorObj M N) (u * u') := by
  obtain ⟨a, b, ha, hb, h⟩ := h
  obtain ⟨a', b', ha', hb', h'⟩ := h'
  refine ⟨_, _, ha.tmul ha', hb.tmul hb', (res_tmul _ b b').trans ?_⟩
  refine Eq.trans ?_ (congrArg ((u * u') • ·) (res_tmul _ a a')).symm
  refine (congrArg₂ tmul h h').trans ?_
  rw [smul_tmul_left, tmul_smul_right, smul_smul]

/-- The unit of a tensor power is the power. -/
theorem HasTransition.tensorPower (h : HasTransition M u) :
    ∀ n, HasTransition (Scheme.Modules.tensorPower M n) (u ^ n)
  | 0 => pow_zero u ▸ hasTransition_structureModule
  | n + 1 => pow_succ u n ▸ (h.tensorPower n).tensorObj h

/-- The unit may be changed by a unit on one of the open sets. -/
theorem HasTransition.of_mul {c : Γ(X, U)} (hc : IsUnit c)
    (h : HasTransition M (u * X.presheaf.map (homOfLE inf_le_left).op c)) : HasTransition M u := by
  obtain ⟨e, e', he, he', h⟩ := h
  exact ⟨c • e, e', he.smul hc, he', by rw [h, mul_smul, res_smul]⟩

/-- The unit determines the sheaf. -/
theorem HasTransition.nonempty_iso (h : HasTransition M u) (h' : HasTransition N u) (hu : IsUnit u)
    (hcov : U ⊔ V = ⊤) : Nonempty (M ≅ N) := by
  obtain ⟨a, b, ha, hb, h⟩ := h
  obtain ⟨a', b', ha', hb', h'⟩ := h'
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  let T : Bool → X.Opens := fun i => bif i then V else U
  let e : ∀ i, Γ(M, T i) := fun | false => a | true => b
  let e' : ∀ i, Γ(N, T i) := fun | false => a' | true => b'
  have hT : ⨆ i, T i = ⊤ := top_le_iff.1 (hcov.ge.trans (sup_le (le_iSup T false) (le_iSup T true)))
  have hr : RelatedAlike e e' := by
    rintro (_ | _) (_ | _) x hx
    · exact ⟨_, le_rfl, 1, hx, (one_smul _ _).symm, (one_smul _ _).symm⟩
    · refine ⟨U ⊓ V, le_rfl, v, hx, ?_, ?_⟩
      · exact (by rw [h, smul_smul, hv, one_smul] : M.res inf_le_left a = v • M.res inf_le_right b)
      · exact (by rw [h', smul_smul, hv, one_smul] :
          N.res inf_le_left a' = v • N.res inf_le_right b')
    · exact ⟨U ⊓ V, inf_comm U V ▸ le_rfl, u, ⟨hx.2, hx.1⟩, h, h'⟩
    · exact ⟨_, le_rfl, 1, hx, (one_smul _ _).symm, (one_smul _ _).symm⟩
  exact (existsUnique_iso_of_generators hT (by rintro (_ | _) <;> assumption)
    (by rintro (_ | _) <;> assumption) hr).exists.nonempty

end TwoOpens

/-- **Every line bundle on the projective line is a power of `𝒪(1)` or inverse to one.** -/
theorem zpowers_twist_one (k : Type u) [Field k] :
    Subgroup.zpowers (LineClass.mk _ (isInvertible_twist (projectiveLineCharts k) 1)) = ⊤ := by
  refine top_unique fun c _ => ?_
  obtain ⟨M, hM, rfl⟩ := LineClass.mk_surjective c
  let X := (projectiveLine k).left
  let D := projectiveLineCharts k
  let o : D.index := (0 : Fin 2)
  let l : D.index := (1 : Fin 2)
  have hpic : ∀ i : Fin 2, Subsingleton (CommRing.Pic Γ(X, D.chart i)) := fun i => by
    let φ := (chartFunctions k i).toRingEquiv
    have := φ.symm.toMulEquiv.isDomain (Polynomial k)
    have := IsPrincipalIdealRing.of_surjective φ.toRingHom φ.surjective
    infer_instance
  have := hpic 0
  have := hpic 1
  let r : Γ(X, D.chart o) →+* Γ(X, D.chart o ⊓ D.chart l) :=
    (X.presheaf.map (homOfLE inf_le_left).op).hom
  let t : Γ(X, D.chart o) := D.ratio o l
  have ht : IsUnit (r t) := by
    have h := D.ratio_mul o l o
    rw [D.ratio_self, map_one] at h
    exact IsUnit.of_mul_eq_one _ h
  have hθ : HasTransition (D.twist 1) (r t) :=
    ⟨D.twistGenerator 1 o, D.twistGenerator 1 l, fun _ h => D.bijective_smul_twistGenerator 1 h,
      fun _ h => D.bijective_smul_twistGenerator 1 h,
      (D.res_twistGenerator 1 inf_le_left inf_le_right).trans
        (congrArg (· • _) (congrArg r (pow_one t)))⟩
  obtain ⟨u, hu, hMu⟩ := exists_hasTransition hM (D.isAffineOpen_chart o) (D.isAffineOpen_chart l)
  let _ := r.toAlgebra
  have : IsLocalization.Away t Γ(X, D.chart o ⊓ D.chart l) :=
    (D.isAffineOpen_chart o).isLocalization_of_eq_basicOpen t _ (D.basicOpen_ratio o l).symm
  obtain ⟨a, f, hf⟩ := IsLocalization.Away.surj t u
  obtain ⟨n, hn⟩ := (IsLocalization.Away.algebraMap_isUnit_iff (S := Γ(X, D.chart o ⊓ D.chart l))
    t).1 (hf ▸ hu.mul (ht.pow a))
  have := (chartFunctions k 0).symm.toMulEquiv.isDomain (Polynomial k)
  have hX : chartFunctions k 0 Polynomial.X = t := chartFunctions_X k 0
  have hp : Prime t :=
    hX ▸ (MulEquiv.prime_iff (chartFunctions k 0).toMulEquiv).2 Polynomial.prime_X
  obtain ⟨i, -, c, hc⟩ := (dvd_prime_pow hp _).1 hn
  have h : r t ^ i = u * r t ^ a * r c := by
    rw [← map_pow r t i, ← hc, map_mul]
    exact congrArg (· * _) hf.symm
  have hcov : D.chart o ⊔ D.chart l = ⊤ := by
    refine top_unique (D.iSup_chart.ge.trans (iSup_le fun i => ?_))
    obtain rfl | rfl : i = o ∨ i = l := by
      revert i
      exact (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1)
    exacts [le_sup_left, le_sup_right]
  obtain ⟨e⟩ := HasTransition.nonempty_iso (hMu.tensorObj (hθ.tensorPower a))
    ((h ▸ hθ.tensorPower i).of_mul c.isUnit) (hu.mul (ht.pow a)) hcov
  obtain ⟨ha, ea⟩ := exists_mk_tensorPower_eq (isInvertible_twist D 1) a
  obtain ⟨hi, ei⟩ := exists_mk_tensorPower_eq (isInvertible_twist D 1) i
  have he : LineClass.mk M hM * LineClass.mk _ ha = LineClass.mk _ hi :=
    LineClass.mk_eq_mk_iff.2 ⟨e⟩
  rw [ea, ei] at he
  exact (Subgroup.mul_mem_cancel_right _ (pow_mem (Subgroup.mem_zpowers _) a)).1
    (he ▸ pow_mem (Subgroup.mem_zpowers _) i)

end StatementNotions
