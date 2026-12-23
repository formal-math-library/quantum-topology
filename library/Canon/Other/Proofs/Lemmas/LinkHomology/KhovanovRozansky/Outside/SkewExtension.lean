import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Maps that commute up to sign with creation and annihilation operators

A finite family of pairs of operators `a i`, `a' i`, each with `a' a + a a' = 1` and squares `0`,
commuting up to sign among themselves, makes a space the tensor product of exterior algebras and
of the common kernel of the `a' i`. A map that commutes up to sign with two such families is
determined by its values on that kernel, and these values can be prescribed.
-/

namespace Canon.LinkHomology.KhovanovRozansky.Outside

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- The map `f` commutes with the operators `A` and `B` up to the factor `ε`. -/
def Skew (f : V →ₗ[ℚ] W) (A : (V →ₗ[ℚ] V)) (B : (W →ₗ[ℚ] W)) (ε : ℚ) : Prop :=
  f ∘ₗ A = ε • B ∘ₗ f

namespace Skew

variable {f g : V →ₗ[ℚ] W} {A A₁ A₂ : (V →ₗ[ℚ] V)} {B B₁ B₂ : (W →ₗ[ℚ] W)} {ε δ : ℚ}

lemma apply (h : Skew f A B ε) (v : V) : f (A v) = ε • B (f v) := LinearMap.congr_fun h v

lemma of_apply (h : ∀ v, f (A v) = ε • B (f v)) : Skew f A B ε := LinearMap.ext h

lemma add (h₁ : Skew f A₁ B₁ ε) (h₂ : Skew f A₂ B₂ ε) : Skew f (A₁ + A₂) (B₁ + B₂) ε :=
  .of_apply fun v => by simp [h₁.apply, h₂.apply, smul_add]

lemma comp (h₁ : Skew f A₁ B₁ ε) (h₂ : Skew f A₂ B₂ δ) :
    Skew f (A₁ ∘ₗ A₂) (B₁ ∘ₗ B₂) (ε * δ) :=
  .of_apply fun v => by simp [h₁.apply, h₂.apply, mul_smul]

lemma sum {ι : Type*} (s : Finset ι) {A : ι → (V →ₗ[ℚ] V)} {B : ι → (W →ₗ[ℚ] W)}
    (h : ∀ i ∈ s, Skew f (A i) (B i) ε) : Skew f (∑ i ∈ s, A i) (∑ i ∈ s, B i) ε :=
  .of_apply fun v => by
    simp only [LinearMap.sum_apply, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i hi => (h i hi).apply v

lemma map_sub (h₁ : Skew f A B ε) (h₂ : Skew g A B ε) : Skew (f - g) A B ε :=
  .of_apply fun v => by simp [h₁.apply, h₂.apply, smul_sub]

lemma map_smul (h : Skew f A B ε) (q : ℚ) : Skew (q • f) A B ε :=
  .of_apply fun v => by simp [h.apply, smul_comm q ε]

lemma map_comp {U : Type*} [AddCommGroup U] [Module ℚ U] {k : W →ₗ[ℚ] U} {C : (U →ₗ[ℚ] U)}
    (h : Skew k B C δ) (h' : Skew f A B ε) : Skew (k ∘ₗ f) A C (δ * ε) :=
  .of_apply fun v => by simp [h.apply, h'.apply, smul_smul, mul_comm δ ε]

end Skew

/-- A family of pairs of operators that commute up to the signs `η`, each pair with squares zero
and anticommutator one. -/
structure IsFermionFamily {ι : Type*} (up down : ι → (V →ₗ[ℚ] V)) (η : ι → ι → ℚ) :
    Prop where
  up_up : ∀ i, up i ∘ₗ up i = 0
  down_down : ∀ i, down i ∘ₗ down i = 0
  down_up_add_up_down : ∀ i, down i ∘ₗ up i + up i ∘ₗ down i = LinearMap.id
  sign_sq : ∀ i j, η i j * η i j = 1
  skew_up_up : ∀ i j, i ≠ j → Skew (up i) (up j) (up j) (η i j)
  skew_up_down : ∀ i j, i ≠ j → Skew (up i) (down j) (down j) (η i j)
  skew_down_up : ∀ i j, i ≠ j → Skew (down i) (up j) (up j) (η i j)
  skew_down_down : ∀ i j, i ≠ j → Skew (down i) (down j) (down j) (η i j)

/-- One step of the extension: the map that agrees with the part of `f` between the kernels of
`down` and `down'` and commutes with the pairs up to the sign `ε`. -/
def extendStep (up down : (V →ₗ[ℚ] V)) (up' down' : (W →ₗ[ℚ] W)) (ε : ℚ) (f : V →ₗ[ℚ] W) :
    V →ₗ[ℚ] W :=
  down' ∘ₗ up' ∘ₗ f ∘ₗ down ∘ₗ up + ε • (up' ∘ₗ down' ∘ₗ up' ∘ₗ f ∘ₗ down)

section Step

variable {up down : (V →ₗ[ℚ] V)} {up' down' : (W →ₗ[ℚ] W)} {ε : ℚ} (f : V →ₗ[ℚ] W)

lemma extendStep_skew (hu : up ∘ₗ up = 0) (hd : down ∘ₗ down = 0)
    (h1 : down ∘ₗ up + up ∘ₗ down = LinearMap.id) (hu' : up' ∘ₗ up' = 0)
    (hd' : down' ∘ₗ down' = 0) (h1' : down' ∘ₗ up' + up' ∘ₗ down' = LinearMap.id)
    (hε : ε * ε = 1) :
    Skew (extendStep up down up' down' ε f) up up' ε ∧
      Skew (extendStep up down up' down' ε f) down down' ε := by
  have e1 : ∀ v, up (up v) = 0 := LinearMap.congr_fun hu
  have e2 : ∀ v, down (down v) = 0 := LinearMap.congr_fun hd
  have e1' : ∀ w, up' (up' w) = 0 := LinearMap.congr_fun hu'
  have e2' : ∀ w, down' (down' w) = 0 := LinearMap.congr_fun hd'
  have e3 : ∀ v, down (up (down v)) = down v := fun v => by
    have h := LinearMap.congr_fun h1 (down v)
    simpa [e2] using h
  have e3' : ∀ w, down' (up' (down' w)) = down' w := fun w => by
    have h := LinearMap.congr_fun h1' (down' w)
    simpa [e2'] using h
  refine ⟨.of_apply fun v => ?_, .of_apply fun v => ?_⟩
  · simp [extendStep, e1, e1']
  · simp [extendStep, e2, e2', e3, e3', smul_smul, hε]

lemma extendStep_skew_of_skew {C : (V →ₗ[ℚ] V)} {C' : (W →ₗ[ℚ] W)} {η δ : ℚ}
    (hη : η * η = 1) (hu : Skew up C C η) (hd : Skew down C C η) (hu' : Skew up' C' C' η)
    (hd' : Skew down' C' C' η) (hf : Skew f C C' δ) :
    Skew (extendStep up down up' down' ε f) C C' δ := by
  refine .of_apply fun v => ?_
  simp only [extendStep, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    hu.apply, hd.apply, hf.apply, map_smul, hu'.apply, hd'.apply, map_add, smul_add, smul_smul]
  congr 1
  · congr 1
    linear_combination (δ * η * η + δ) * hη
  · congr 1
    linear_combination (ε * δ * η * η + ε * δ) * hη

lemma extendStep_apply_of_down (h1 : down ∘ₗ up + up ∘ₗ down = LinearMap.id)
    (h1' : down' ∘ₗ up' + up' ∘ₗ down' = LinearMap.id) {v : V} (hv : down v = 0)
    (hw : down' (f v) = 0) : extendStep up down up' down' ε f v = f v := by
  have hp : down (up v) = v := by simpa [hv] using LinearMap.congr_fun h1 v
  have hq : down' (up' (f v)) = f v := by simpa [hw] using LinearMap.congr_fun h1' (f v)
  simp [extendStep, hp, hq, hv]

end Step

section Family

variable {ι : Type*} [Fintype ι] {up down : ι → (V →ₗ[ℚ] V)} {up' down' : ι → (W →ₗ[ℚ] W)}
  {η : ι → ι → ℚ} {ε : ι → ℚ}

omit [Fintype ι] in
lemma IsFermionFamily.down_apply_up (h : IsFermionFamily up down η) {i j : ι} (hij : i ≠ j)
    {v : V} (hv : down j v = 0) : down j (up i v) = 0 := by
  have e := (h.skew_up_down i j hij).apply v
  rw [hv, map_zero] at e
  exact (smul_eq_zero.1 e.symm).resolve_left fun h0 => by simpa [h0] using h.sign_sq i j

omit [Fintype ι] in
lemma IsFermionFamily.down_apply_down (h : IsFermionFamily up down η) {i j : ι} (hij : i ≠ j)
    {v : V} (hv : down j v = 0) : down j (down i v) = 0 := by
  have e := (h.skew_down_down i j hij).apply v
  rw [hv, map_zero] at e
  exact (smul_eq_zero.1 e.symm).resolve_left fun h0 => by simpa [h0] using h.sign_sq i j

/-- Two maps that commute up to sign with the families and agree on the common kernel of the
`down i` are equal. -/
theorem IsFermionFamily.ext_of_skew (h : IsFermionFamily up down η) {f g : V →ₗ[ℚ] W}
    (hf : ∀ i, Skew f (up i) (up' i) (ε i)) (hg : ∀ i, Skew g (up i) (up' i) (ε i))
    (hker : ∀ v, (∀ i, down i v = 0) → f v = g v) : f = g := by
  classical
  suffices ∀ (I : Finset ι) (v : V), (∀ i ∉ I, down i v = 0) → f v = g v from
    LinearMap.ext fun v => this Finset.univ v fun i hi => absurd (Finset.mem_univ i) hi
  intro I
  induction I using Finset.induction_on with
  | empty => exact fun v hv => hker v fun i => hv i (Finset.notMem_empty i)
  | @insert i I hi ih =>
    intro v hv
    have hd : ∀ w, ∀ j ∉ I, j ≠ i → down j w = 0 → down j (up i w) = 0 ∧ down j (down i w) = 0 :=
      fun w j _ hji hw => ⟨h.down_apply_up hji.symm hw, h.down_apply_down hji.symm hw⟩
    have hv' : ∀ j ∉ I, j ≠ i → down j v = 0 := fun j hj hji =>
      hv j fun hmem => (Finset.mem_insert.1 hmem).elim hji hj
    have hsplit : down i (up i v) + up i (down i v) = v :=
      LinearMap.congr_fun (h.down_up_add_up_down i) v
    have hself : ∀ w, down i (down i w) = 0 := LinearMap.congr_fun (h.down_down i)
    have hp : ∀ j ∉ I, down j (down i (up i v)) = 0 := fun j hj => by
      by_cases hji : j = i
      · subst hji; exact hself _
      · exact (hd _ j hj hji (hd v j hj hji (hv' j hj hji)).1).2
    have hq : ∀ j ∉ I, down j (down i v) = 0 := fun j hj => by
      by_cases hji : j = i
      · subst hji; exact hself _
      · exact (hd v j hj hji (hv' j hj hji)).2
    rw [← hsplit, map_add, map_add, ih _ hp, (hf i).apply, (hg i).apply, ih _ hq]

/-- A map that sends the common kernel of the `down i` to that of the `down' i` extends from it to
a map that commutes up to the signs `ε` with the families, and up to the same factors as before
with operators that commute with both families. -/
theorem IsFermionFamily.exists_skew_extension (h : IsFermionFamily up down η)
    (h' : IsFermionFamily up' down' η) (hε : ∀ i, ε i * ε i = 1) {κ : Type*}
    (C : κ → (V →ₗ[ℚ] V)) (C' : κ → (W →ₗ[ℚ] W)) (δ : κ → ℚ)
    (hC : ∀ k i, Skew (up i) (C k) (C k) 1 ∧ Skew (down i) (C k) (C k) 1)
    (hC' : ∀ k i, Skew (up' i) (C' k) (C' k) 1 ∧ Skew (down' i) (C' k) (C' k) 1)
    (g : V →ₗ[ℚ] W) (hg : ∀ k, Skew g (C k) (C' k) (δ k))
    (hgk : ∀ v, (∀ i, down i v = 0) → ∀ i, down' i (g v) = 0) :
    ∃ f : V →ₗ[ℚ] W, (∀ i, Skew f (up i) (up' i) (ε i) ∧ Skew f (down i) (down' i) (ε i)) ∧
      (∀ k, Skew f (C k) (C' k) (δ k)) ∧ ∀ v, (∀ i, down i v = 0) → f v = g v := by
  classical
  suffices ∀ I : Finset ι, ∃ f : V →ₗ[ℚ] W,
      (∀ i ∈ I, Skew f (up i) (up' i) (ε i) ∧ Skew f (down i) (down' i) (ε i)) ∧
        (∀ k, Skew f (C k) (C' k) (δ k)) ∧ ∀ v, (∀ i, down i v = 0) → f v = g v by
    obtain ⟨f, hf⟩ := this Finset.univ
    exact ⟨f, fun i => hf.1 i (Finset.mem_univ i), hf.2⟩
  intro I
  induction I using Finset.induction_on with
  | empty => exact ⟨g, by simp, hg, fun v _ => rfl⟩
  | @insert i I hi ih =>
    obtain ⟨f, hfI, hfC, hfker⟩ := ih
    refine ⟨extendStep (up i) (down i) (up' i) (down' i) (ε i) f, fun j hj => ?_, fun k => ?_,
      fun v hv => ?_⟩
    · obtain rfl | hjI := Finset.mem_insert.1 hj
      · exact extendStep_skew f (h.up_up j) (h.down_down j) (h.down_up_add_up_down j) (h'.up_up j)
          (h'.down_down j) (h'.down_up_add_up_down j) (hε j)
      · have hij : i ≠ j := fun e => hi (e ▸ hjI)
        exact ⟨extendStep_skew_of_skew f (h.sign_sq i j) (h.skew_up_up i j hij)
            (h.skew_down_up i j hij) (h'.skew_up_up i j hij) (h'.skew_down_up i j hij)
            (hfI j hjI).1,
          extendStep_skew_of_skew f (h.sign_sq i j) (h.skew_up_down i j hij)
            (h.skew_down_down i j hij) (h'.skew_up_down i j hij) (h'.skew_down_down i j hij)
            (hfI j hjI).2⟩
    · exact extendStep_skew_of_skew f (one_mul 1) (hC k i).1 (hC k i).2 (hC' k i).1 (hC' k i).2
        (hfC k)
    · rw [extendStep_apply_of_down f (h.down_up_add_up_down i) (h'.down_up_add_up_down i) (hv i)
        (by rw [hfker v hv]; exact hgk v hv i), hfker v hv]

end Family

end Canon.LinkHomology.KhovanovRozansky.Outside
