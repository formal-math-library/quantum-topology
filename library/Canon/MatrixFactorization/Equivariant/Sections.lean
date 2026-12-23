import Canon.Lemmas.OblomkovRozansky.RegularOperators

/-!
# The parts without generators

The total operator of an equivariant factorization and the maps act on the forms without generators
through the parts without generators of their fields, at each point on its own.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace

namespace FurtherTheory

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']

/-- Operators that depend regularly on the point, applied to regular maps. -/
def pointwise (L : S.Point → W →ₗ[ℂ] W') (hL : ∀ w, (fun z => L z w) ∈ regularMaps S.ring W') :
    S.regularModule W →ₗ[S.ring] S.regularModule W' where
  toFun m := ⟨fun z => L z (m.1 z), apply_mem_regularMaps hL m.2⟩
  map_add' _ _ := Subtype.ext (funext fun z => map_add (L z) _ _)
  map_smul' _ _ := Subtype.ext (funext fun z => map_smul (L z) _ _)

theorem act_apply_empty (σ : W →ₗ[ℂ] W) (σ' : W' →ₗ[ℂ] W') (f : S.Field W W')
    (m : Finset (Root n ℓ) → S.Point → W) (z : S.Point) :
    S.act σ σ' f m ∅ z = f ∅ z (m ∅ z) := by
  rw [act, Forms.mul]
  simp

variable {F : S.Point → ℂ} {X Y Z : MixedFactorization S F}

theorem total_apply_empty (X : MixedFactorization S F)
    (m : Finset (Root n ℓ) → S.Point → X.carrier) (z : S.Point) :
    X.total m ∅ z = X.diff ∅ z (m ∅ z) := by
  have hce : S.ce X.rep m ∅ z = 0 := by
    simp only [ce, ceOn, bracketForm, Finset.sum_apply, Pi.sub_apply, Forms.ext_apply]
    simp
  show S.ce X.rep m ∅ z + S.act X.sign X.sign X.diff m ∅ z = _
  rw [hce, zero_add, act_apply_empty]

theorem diff_diff_empty (X : MixedFactorization S F) {m : S.Point → X.carrier}
    (hm : m ∈ regularMaps S.ring X.carrier) (z : S.Point) :
    X.diff ∅ z (X.diff ∅ z (m z)) = F z • m z := by
  have e : X.total (X.total (Forms.single ∅ m)) ∅ z = F z • Forms.single ∅ m ∅ z :=
    congrFun (congrFun (X.total_total _ (single_mem_cochains ∅ hm)) ∅) z
  rwa [total_apply_empty, total_apply_empty, Forms.single_apply_self] at e

theorem field_diff_empty (f : X ⟶ Y) {m : S.Point → X.carrier}
    (hm : m ∈ regularMaps S.ring X.carrier) (z : S.Point) :
    f.field ∅ z (X.diff ∅ z (m z)) = Y.diff ∅ z (f.field ∅ z (m z)) := by
  have e := congrFun (congrFun (f.comm _ (single_mem_cochains ∅ hm)) ∅) z
  rwa [act_apply_empty, total_apply_empty, total_apply_empty, act_apply_empty,
    Forms.single_apply_self] at e

theorem sign_diff_empty (X : MixedFactorization S F) (z : S.Point) (w : X.carrier) :
    X.sign (X.diff ∅ z w) = -X.diff ∅ z (X.sign w) := by
  simpa using X.homogeneous.parity ∅ z w

theorem sign_field_empty (f : X ⟶ Y) (z : S.Point) (w : X.carrier) :
    f.field ∅ z (X.sign w) = Y.sign (f.field ∅ z w) := by
  simpa using (f.homogeneous.parity ∅ z w).symm

theorem id_field_empty (X : MixedFactorization S F) (z : S.Point) (w : X.carrier) :
    EquivariantFactorization.Hom.field (𝟙 X) ∅ z w = w := by
  rw [EquivariantFactorization.id_field, idField, Forms.single_apply_self, LinearMap.id_apply]

theorem comp_field_empty (f : X ⟶ Y) (g : Y ⟶ Z) (z : S.Point) (w : X.carrier) :
    (f ≫ g).field ∅ z w = g.field ∅ z (f.field ∅ z w) := by
  rw [EquivariantFactorization.comp_field, compField, Forms.mul]
  simp

end FurtherTheory
