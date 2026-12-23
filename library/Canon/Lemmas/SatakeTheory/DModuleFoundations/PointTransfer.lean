import Canon.ClassicalLanglands.DModule.Transfer
import Canon.Lemmas.ClassicalLanglands.SixOperations.PointModules

/-!
# The transfer bimodules of a map to the point

For a smooth scheme `Y` over a field of characteristic zero and its map `p` to the point, the
sections of `D_{Y→pt}` are the functions on `Y` and those of `D_{pt←Y}` are the top forms of `Y`, on
which the differential operators act through their transposes.

## Main results

* `ClassicalLanglands.Point.bijective_functionOperators_one`: `D_{Y→pt} ≃ O_Y`.
* `ClassicalLanglands.Point.bijective_formOperators_unitForm`: `D_{pt←Y} ≃ ω_Y`.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k]

/-- Along a map to the point, operators out of a module which is free on one generator are the
images of the generator. -/
theorem OperatorSetting.bijective_eval_generator {Y : TopCat.{u}}
    {f : Y ⟶ (Point.point k).left.toTopCat} (S : OperatorSetting f k)
    (hA : ∀ V, Function.Surjective (algebraMap k (S.A V))) (hN : Subsingleton (S.N ⊥))
    {m₀ : S.M ⊤} (hm : Function.Bijective fun c : k => c • m₀) (U : Opens Y) :
    Function.Bijective fun φ : S.operators U => φ.1 ⟨(⊤, U), le_rfl, le_top⟩ m₀ := by
  have hbot : ∀ p : OperatorIndex f U, p.1.1 = ⊥ → Subsingleton (S.N p.1.2) := by
    rintro ⟨⟨V, U'⟩, h, h'⟩ rfl
    obtain rfl : U' = ⊥ := eq_bot_iff.2 h'
    exact hN
  refine ⟨fun φ ψ h => OperatorSetting.operators_ext ?_, fun n => ?_⟩
  · rintro ⟨⟨V, U'⟩, h₁, h₂⟩ m
    obtain rfl | rfl := Point.eq_bot_or_eq_top V
    · exact (hbot ⟨(⊥, U'), h₁, h₂⟩ rfl).elim _ _
    · obtain ⟨c, rfl⟩ := hm.2 m
      have key (χ : S.operators U) : χ.1 ⟨(⊤, U'), h₁, h₂⟩ (c • m₀) =
          c • S.resN h₁ (χ.1 ⟨(⊤, U), le_rfl, le_top⟩ m₀) := by
        rw [map_smul, χ.2.1 ⟨(⊤, U), le_rfl, le_top⟩ ⟨(⊤, U'), h₁, h₂⟩ le_rfl h₁, S.resM_id]
      exact (key φ).trans ((congrArg (fun x => c • S.resN h₁ x) h).trans (key ψ).symm)
  · have hℓ : ∀ V : Opens (Point.point k).left, ∃ ℓ : S.M V →ₗ[k] k, V ≠ ⊥ →
        (∀ m, m = ℓ m • S.resM le_top m₀) ∧ ∀ c : k, ℓ (c • S.resM le_top m₀) = c := by
      intro V
      obtain rfl | rfl := Point.eq_bot_or_eq_top V
      · exact ⟨0, fun h => (h rfl).elim⟩
      · let e : k ≃ₗ[k] S.M ⊤ := LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ m₀) hm
        refine ⟨e.symm, fun _ => ?_⟩
        rw [S.resM_id]
        exact ⟨fun m => (e.apply_symm_apply m).symm, fun c => e.symm_apply_apply c⟩
    choose ℓ hℓ using hℓ
    let φ : S.Family U := fun p => (ℓ p.1.1).smulRight (S.resN p.2.1 n)
    refine ⟨⟨φ, fun p q hV hU m => ?_, fun x _ => ⟨⊤, trivial, 0, fun p _ a m => ?_⟩⟩, ?_⟩
    · by_cases hq : q.1.1 = ⊥
      · exact (hbot q hq).elim _ _
      · have hp : p.1.1 ≠ ⊥ := fun hp => hq (eq_bot_iff.2 (hV.trans_eq hp))
        have hm' : S.resM hV m = ℓ p.1.1 m • S.resM le_top m₀ := by
          conv_lhs => rw [(hℓ p.1.1 hp).1 m]
          rw [map_smul, S.resM_res]
        change S.resN hU (ℓ p.1.1 m • S.resN p.2.1 n) = ℓ q.1.1 (S.resM hV m) • S.resN q.2.1 n
        rw [hm', (hℓ q.1.1 hq).2, map_smul, S.resN_res]
    · obtain ⟨c, rfl⟩ := hA p.1.1 a
      change φ p (S.qM p.1.1 (algebraMap k _ c) m) = S.qN p.2.2 (algebraMap k _ c) (φ p m)
      rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
        Module.algebraMap_end_apply, map_smul]
    · have h := (hℓ ⊤ fun h => by
        obtain ⟨x⟩ := (inferInstance : Nonempty (Point.point k).left)
        exact (h ▸ trivial : x ∈ (⊥ : Opens (Point.point k).left))).2 1
      rw [one_smul, S.resM_id] at h
      change ℓ ⊤ m₀ • S.resN le_rfl n = n
      rw [h, one_smul, S.resN_id]

section ZeroDimensional

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- Where the functions are the constants there are no vector fields. -/
theorem subsingleton_vectorFields (h : ∀ V : X.left.Opens,
    Function.Surjective (algebraMap k Γ(X.left, V))) (U : X.left.Opens) :
    Subsingleton (vectorFields X U) := by
  refine subsingleton_of_forall_eq 0 fun θ => Subtype.ext (Subtype.ext (funext fun W =>
    LinearMap.ext fun s => ?_))
  obtain ⟨c, rfl⟩ := h W.1 s
  have h1 : θ.1.1 W 1 = 0 := by simpa using θ.2 W 1 1
  change θ.1.1 W (algebraMap k Γ(X.left, W.1) c) = 0
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]

/-- The form which is one in dimension zero. -/
def unitForm (U : X.left.Opens) : TopForm X U :=
  ⟨fun i => match i with
    | ⟨0, _⟩ => AlternatingMap.constLinearEquivOfIsEmpty 1
    | ⟨_ + 1, _⟩ => 0,
  fun n W W' h v => by
    cases n with
    | zero => exact map_one _
    | succ n => exact map_zero _⟩

theorem eval_smul_unitForm {U : X.left.Opens} (c : k)
    (W : {W : X.left.Opens // W ≤ U ⊓ dimensionLocus X 0}) (v : Fin 0 → vectorFields X W.1) :
    (c • unitForm U).eval 0 W v = algebraMap k Γ(X.left, W.1) c := by
  rw [smul_eq_algebraMap_smul]
  refine (eval_formSMul _ (unitForm U) 0 W v).trans ?_
  rw [AlgHom.commutes]
  exact mul_one _

/-- Where there are no vector fields a form is its value in dimension zero. -/
theorem topForm_ext_of_subsingleton {U : X.left.Opens} (hU : U ≤ dimensionLocus X 0)
    (hv : ∀ V : X.left.Opens, Subsingleton (vectorFields X V)) {η θ : TopForm X U}
    (h : η.eval 0 ⟨U, le_inf le_rfl hU⟩ Fin.elim0 = θ.eval 0 ⟨U, le_inf le_rfl hU⟩ Fin.elim0) :
    η = θ := by
  refine TopForm.ext fun n W v => ?_
  have hW : W.1 ≤ U := W.2.trans inf_le_left
  by_cases hn : n = 0
  · subst hn
    have key (ζ : TopForm X U) : ζ.eval 0 W v =
        restrictSections X hW (ζ.eval 0 ⟨U, le_inf le_rfl hU⟩ Fin.elim0) :=
      ((ζ.restrict_eval (W := ⟨U, le_inf le_rfl hU⟩) (W' := W) hW Fin.elim0).trans
        (congrArg (ζ.eval 0 W) (funext fun i => i.elim0))).symm
    exact (key η).trans ((congrArg (restrictSections X hW) h).trans (key θ).symm)
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    obtain rfl : v = 0 := funext fun i => (hv W.1).elim _ _
    exact ((η.eval n W).map_zero).trans ((θ.eval n W).map_zero).symm

/-- If only the constants are functions, the top forms are the multiples of the form one. -/
theorem bijective_smul_unitForm {U : X.left.Opens} (hU : U ≤ dimensionLocus X 0)
    (hk : Function.Injective (algebraMap k Γ(X.left, U)))
    (hk' : ∀ V : X.left.Opens, Function.Surjective (algebraMap k Γ(X.left, V))) :
    Function.Bijective fun c : k => c • unitForm U := by
  let W₀ : {W : X.left.Opens // W ≤ U ⊓ dimensionLocus X 0} := ⟨U, le_inf le_rfl hU⟩
  refine ⟨fun c d h => hk ?_, fun η => ?_⟩
  · rw [← eval_smul_unitForm c W₀ Fin.elim0, ← eval_smul_unitForm d W₀ Fin.elim0]
    exact congrArg (fun η : TopForm X U => η.eval 0 W₀ Fin.elim0) h
  · obtain ⟨c, hc⟩ := hk' U (η.eval 0 W₀ Fin.elim0)
    exact ⟨c, topForm_ext_of_subsingleton hU (subsingleton_vectorFields hk')
      ((eval_smul_unitForm c W₀ Fin.elim0).trans hc)⟩

end ZeroDimensional

namespace Point

variable {Y : Over (Spec (CommRingCat.of k))} (p : Y ⟶ point k)

/-- The sections of `D_{Y→pt}` are the functions on `Y`. -/
theorem bijective_functionOperators_one (U : Y.left.Opens) :
    Function.Bijective fun φ : (functionSetting p).operators U =>
      (φ.1 ⟨(⊤, U), le_rfl, le_top⟩ (1 : Γ((point k).left, ⊤)) : Γ(Y.left, U)) := by
  refine (functionSetting p).bijective_eval_generator algebraMap_surjective
    (inferInstanceAs (Subsingleton Γ(Y.left, ⊥))) (m₀ := (1 : Γ((point k).left, ⊤))) ?_ U
  have h : (fun c : k => c • (1 : Γ((point k).left, ⊤))) = algebraMap k _ :=
    funext fun c => (Algebra.algebraMap_eq_smul_one c).symm
  exact h ▸ algebraMap_top_bijective

/-- The sections of `D_{pt←Y}` are the top forms of `Y`. -/
theorem bijective_formOperators_unitForm (U : Y.left.Opens) :
    Function.Bijective fun φ : (formSetting p).operators U =>
      (φ.1 ⟨(⊤, U), le_rfl, le_top⟩ (unitForm (X := point k) ⊤) : TopForm Y U) := by
  refine (formSetting p).bijective_eval_generator algebraMap_surjective
    ⟨fun η θ => TopForm.ext_nhds fun x hx => hx.elim⟩ (m₀ := unitForm (X := point k) ⊤) ?_ U
  refine bijective_smul_unitForm (le_sSup ?_) algebraMap_top_bijective.1 algebraMap_surjective
  exact inferInstanceAs (SmoothOfRelativeDimension 0 ((⊤ : (point k).left.Opens).ι ≫ 𝟙 _))

end Point

end ClassicalLanglands
