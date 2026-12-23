import Canon.Other.Proofs.Lemmas.Category.Split.GrothendieckExact
import Canon.Other.Proofs.Lemmas.Category.Split.Sum
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Split Grothendieck groups of categories with scalar layers

Let finitely many families `M c d` of objects of an idempotent complete `k`-linear category be
ordered by `c`, and call a layer scalar when, up to maps through the families before it, the
endomorphisms of each `M c d` are the scalars, faithfully, and a composite `M c d ⟶ M c d' ⟶ M c d`
with `d ≠ d'` vanishes. If every layer is scalar or redundant and finitely generated projective
`k`-modules are stably free, the classes of the scalar layers generate the classes of all summands
of sums of the objects: the diagonal block of an idempotent is then a matrix of scalars, whose
image has a multiple of `[M c d]` as its class.

## Main definitions

* `Canon.IsScalarLayer`: a scalar layer.

## Main statements

* `Canon.SplitK0.of_mem_of_layers`
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace Canon

universe w v u

section matrices

variable {k : Type w} [CommRing k]

/-- The matrix of a linear map for the action on row vectors. -/
private def rowMatrix {m n : Type} [Fintype m] [DecidableEq m] [Fintype n]
    (f : (m → k) →ₗ[k] n → k) : Matrix m n k :=
  (LinearMap.toMatrix' f).transpose

private lemma rowMatrix_comp {m n p : Type} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] [Fintype p] (f : (m → k) →ₗ[k] n → k) (g : (n → k) →ₗ[k] p → k) :
    rowMatrix (g ∘ₗ f) = rowMatrix f * rowMatrix g := by
  rw [rowMatrix, LinearMap.toMatrix'_comp, Matrix.transpose_mul, rowMatrix, rowMatrix]

private lemma rowMatrix_id {m : Type} [Fintype m] [DecidableEq m] :
    rowMatrix (LinearMap.id : (m → k) →ₗ[k] m → k) = 1 := by
  rw [rowMatrix, LinearMap.toMatrix'_id, Matrix.transpose_one]

private lemma rowMatrix_add {m n : Type} [Fintype m] [DecidableEq m] [Fintype n]
    (f g : (m → k) →ₗ[k] n → k) : rowMatrix (f + g) = rowMatrix f + rowMatrix g := by
  rw [rowMatrix, map_add, Matrix.transpose_add, rowMatrix, rowMatrix]

private lemma rowMatrix_zero {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] :
    rowMatrix (0 : (m → k) →ₗ[k] n → k) = 0 := by
  rw [rowMatrix, map_zero, Matrix.transpose_zero]

/-- The image of an idempotent matrix, if stably free, is stably the image of an identity
matrix. -/
lemma exists_matrices_of_isStablyFree {n : Type} [Fintype n] [DecidableEq n] {E : Matrix n n k}
    (hE : E * E = E)
    (hk : ∀ (P : Type w) [AddCommGroup P] [Module k P] [Module.Finite k P]
      [Module.Projective k P], Module.IsStablyFree k P) :
    ∃ (a b : ℕ) (A : Matrix n (Fin b) k) (B : Matrix (Fin b) n k)
      (A' : Matrix (Fin a) (Fin b) k) (B' : Matrix (Fin b) (Fin a) k),
      A * B = E ∧ A' * B' = 1 ∧ A * B' = 0 ∧ A' * B = 0 ∧ B * E * A + B' * A' = 1 := by
  let g : (n → k) →ₗ[k] n → k := E.transpose.toLin'
  have hg : rowMatrix g = E := by
    rw [rowMatrix, LinearMap.toMatrix'_toLin', Matrix.transpose_transpose]
  have hgg : ∀ x, g (g x) = g x := fun x => by
    show E.transpose.toLin' (E.transpose.toLin' x) = E.transpose.toLin' x
    rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, ← Matrix.transpose_mul, hE]
  let P := LinearMap.range g
  have hsub : ∀ p : P, g.rangeRestrict (p : n → k) = p := fun p => by
    obtain ⟨_, x, rfl⟩ := p
    exact Subtype.ext (hgg x)
  have hproj : Module.Projective k P :=
    Module.Projective.of_split P.subtype g.rangeRestrict (LinearMap.ext hsub)
  have := hk P
  obtain ⟨N, _, _, _, _, _⟩ := Module.IsStablyFree.exist_free_prod k P
  let eN := (Module.Free.chooseBasis k N).reindex (Fintype.equivFin _) |>.equivFun
  let eS := (Module.Free.chooseBasis k (P × N)).reindex (Fintype.equivFin _) |>.equivFun
  let α := eS.toLinearMap ∘ₗ LinearMap.inl k P N ∘ₗ g.rangeRestrict
  let β := P.subtype ∘ₗ LinearMap.fst k P N ∘ₗ eS.symm.toLinearMap
  let α' := eS.toLinearMap ∘ₗ LinearMap.inr k P N ∘ₗ eN.symm.toLinearMap
  let β' := eN.toLinearMap ∘ₗ LinearMap.snd k P N ∘ₗ eS.symm.toLinearMap
  refine ⟨_, _, rowMatrix α, rowMatrix β, rowMatrix α', rowMatrix β', ?_, ?_, ?_, ?_, ?_⟩
  · rw [← rowMatrix_comp]
    refine (congrArg rowMatrix (LinearMap.ext fun x => ?_)).trans hg
    simp [α, β]
  · rw [← rowMatrix_comp, ← rowMatrix_id]
    exact congrArg rowMatrix (LinearMap.ext fun x => by simp [α', β'])
  · rw [← rowMatrix_comp, ← rowMatrix_zero]
    exact congrArg rowMatrix (LinearMap.ext fun x => by simp [α, β'])
  · rw [← rowMatrix_comp, ← rowMatrix_zero]
    exact congrArg rowMatrix (LinearMap.ext fun x => by simp [α', β])
  · conv_lhs => rw [← hg]
    rw [← rowMatrix_comp, ← rowMatrix_comp, ← rowMatrix_comp, ← rowMatrix_add, ← rowMatrix_id]
    refine congrArg rowMatrix (LinearMap.ext fun x => ?_)
    have hp : g.rangeRestrict (g ((eS.symm x).1 : n → k)) = (eS.symm x).1 := by
      rw [show g ((eS.symm x).1 : n → k) = ((eS.symm x).1 : n → k) from
        congrArg Subtype.val (hsub _)]
      exact hsub _
    simp only [α, β, α', β', LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, LinearMap.inl_apply, LinearMap.inr_apply, LinearEquiv.coe_coe,
      Submodule.coe_subtype, hp, LinearMap.id_apply, LinearEquiv.symm_apply_apply]
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    exact eS.apply_symm_apply x

end matrices

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace IsSumThrough

variable {s t : C → Prop} {W X Y : C} {f : X ⟶ Y}

lemma zero : IsSumThrough s (0 : X ⟶ Y) :=
  ⟨PEmpty, inferInstance, PEmpty.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim,
    Finset.sum_empty⟩

lemma sum {κ : Type*} (S : Finset κ) {F : κ → (X ⟶ Y)} (h : ∀ i ∈ S, IsSumThrough s (F i)) :
    IsSumThrough s (∑ i ∈ S, F i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h

lemma mono (h : IsSumThrough s f) (hst : ∀ Z, s Z → t Z) : IsSumThrough t f := by
  obtain ⟨ι, _, Z, u, v, hZ, e⟩ := h
  exact ⟨ι, inferInstance, Z, u, v, fun i => hst _ (hZ i), e⟩

lemma neg (h : IsSumThrough s f) : IsSumThrough s (-f) := by
  simpa using h.comp_left (-𝟙 X)

lemma sub {g : X ⟶ Y} (hf : IsSumThrough s f) (hg : IsSumThrough s g) :
    IsSumThrough s (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- If every composite through an object of `t` is a sum through `s`, so is every composite with
a sum through `t` in the middle. -/
lemma comp_comp {a : W ⟶ X} {Z : C} {b : Y ⟶ Z} (h : IsSumThrough t f)
    (ht : ∀ V, t V → ∀ (p : W ⟶ V) (q : V ⟶ Z), IsSumThrough s (p ≫ q)) :
    IsSumThrough s (a ≫ f ≫ b) := by
  obtain ⟨ι, _, V, p, q, hV, rfl⟩ := h
  rw [Preadditive.sum_comp, Preadditive.comp_sum]
  exact sum _ fun i _ => by
    rw [Category.assoc, ← Category.assoc a]
    exact ht _ (hV i) _ _

end IsSumThrough

variable {k : Type w} [CommRing k] [Linear k C]

variable (k) in
/-- The family `M` is a scalar layer over the class `s`: modulo maps through `s`, endomorphisms
of each object are scalars, faithfully, and a map to another object followed by a map back
vanishes. -/
structure IsScalarLayer {δ : Type*} (s : C → Prop) (M : δ → C) : Prop where
  scalar : ∀ d (f : M d ⟶ M d), ∃ r : k, IsSumThrough s (f - r • 𝟙 (M d))
  faithful : ∀ d (r : k), IsSumThrough s (r • 𝟙 (M d)) → r = 0
  orthogonal : ∀ d d', d ≠ d' → ∀ (f : M d ⟶ M d') (g : M d' ⟶ M d), IsSumThrough s (f ≫ g)

namespace SplitK0

variable [HasFiniteBiproducts C] [IsIdempotentComplete C]

/-- An idempotent matrix of scalars on an object has an image, whose class is a multiple of that
of the object. -/
lemma exists_scalar_image
    (hk : ∀ (P : Type w) [AddCommGroup P] [Module k P] [Module.Finite k P]
      [Module.Projective k P], Module.IsStablyFree k P)
    (M : C) {n : Type} [Fintype n] [DecidableEq n] {E : Matrix n n k} (hE : E * E = E) :
    ∃ (Y : C) (i : n → (Y ⟶ M)) (q : n → (M ⟶ Y)), ∑ r, i r ≫ q r = 𝟙 Y ∧
      (∀ r r', q r ≫ i r' = E r r' • 𝟙 M) ∧ of Y ∈ AddSubgroup.zmultiples (of M) := by
  let Z : C := ⨁ fun _ : n => M
  let e : Z ⟶ Z := biproduct.matrix fun r r' => E r r' • 𝟙 M
  have he : e ≫ e = e := by
    refine biproduct.hom_ext' _ _ fun r => biproduct.hom_ext _ _ fun r' => ?_
    simp only [e, Category.assoc, biproduct.ι_matrix_assoc, biproduct.matrix_π,
      biproduct.lift_desc, biproduct.ι_desc, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, smul_smul, ← Finset.sum_smul]
    conv_rhs => rw [← hE, Matrix.mul_apply]
    simp [mul_comm]
  obtain ⟨Y, inc, pr, h₁, h₂⟩ := IsIdempotentComplete.idempotents_split Z e he
  let i (r : n) : Y ⟶ M := inc ≫ biproduct.π _ r
  let q (r : n) : M ⟶ Y := biproduct.ι (fun _ : n => M) r ≫ pr
  have hiq : ∑ r, i r ≫ q r = 𝟙 Y := by
    simp only [i, q, Category.assoc, ← Preadditive.comp_sum]
    simp only [← Category.assoc (biproduct.π _ _), ← Preadditive.sum_comp, biproduct.total]
    simpa using h₁
  have hqi : ∀ r r', q r ≫ i r' = E r r' • 𝟙 M := fun r r' => by
    simp only [i, q, Category.assoc, ← Category.assoc pr, h₂]
    simp [e]
  refine ⟨Y, i, q, hiq, hqi, ?_⟩
  obtain ⟨a, b, A, B, A', B', hAB, hA'B', hAB', hA'B, htot⟩ := exists_matrices_of_isStablyFree hE hk
  let p : (⨁ fun _ : Fin b => M) ⟶ Y := biproduct.desc fun t => ∑ r, B t r • q r
  let j : Y ⟶ (⨁ fun _ : Fin b => M) := biproduct.lift fun t => ∑ r, A r t • i r
  let p' (l : Fin a) : (⨁ fun _ : Fin b => M) ⟶ M := biproduct.desc fun t => B' t l • 𝟙 M
  let j' (l : Fin a) : M ⟶ (⨁ fun _ : Fin b => M) := biproduct.lift fun t => A' l t • 𝟙 M
  have hone : ∑ r, ∑ r', (E r r') • (i r ≫ q r') = 𝟙 Y := by
    calc ∑ r, ∑ r', (E r r') • (i r ≫ q r') = ∑ r, ∑ r', i r ≫ (q r ≫ i r') ≫ q r' := by
          simp only [hqi, Linear.smul_comp, Linear.comp_smul, Category.id_comp]
      _ = (∑ r, i r ≫ q r) ≫ ∑ r', i r' ≫ q r' := by
          simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
          exact Finset.sum_comm
      _ = 𝟙 Y := by rw [hiq, Category.id_comp]
  have htotal : p ≫ j + ∑ l, p' l ≫ j' l = 𝟙 _ := by
    refine biproduct.hom_ext' _ _ fun t => biproduct.hom_ext _ _ fun t' => ?_
    simp only [p, j, p', j', Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc,
      biproduct.ι_desc_assoc, biproduct.lift_π, Preadditive.comp_add, Preadditive.add_comp,
      Linear.smul_comp, Linear.comp_smul, hqi, Category.id_comp, smul_smul, ← Finset.sum_smul,
      ← add_smul]
    have h := congrFun (congrFun htot t) t'
    simp only [Matrix.mul_assoc, Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply] at h
    simp only [mul_comm] at h ⊢
    rcases eq_or_ne t t' with rfl | hne
    · rw [if_pos rfl] at h
      rw [biproduct.ι_π_self, h, one_smul]
    · rw [if_neg hne] at h
      rw [biproduct.ι_π_ne _ hne, h, zero_smul]
  have hY' : j ≫ p = 𝟙 Y := by
    rw [biproduct.lift_desc, ← hone, ← hAB]
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul,
      Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    simp only [mul_comm (B _ _)]
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl fun r _ => Finset.sum_comm).trans Finset.sum_comm
  have hMY : ∀ l, j' l ≫ p = 0 := fun l => by
    rw [biproduct.lift_desc]
    simp only [Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
      smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [← Finset.sum_smul]
    have h := congrFun (congrFun hA'B l) r
    rw [Matrix.mul_apply, Matrix.zero_apply] at h
    simp only [mul_comm] at h ⊢
    rw [h, zero_smul]
  have hYM : ∀ l, j ≫ p' l = 0 := fun l => by
    rw [biproduct.lift_desc]
    simp only [Linear.comp_smul, Category.comp_id, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [← Finset.sum_smul]
    have h := congrFun (congrFun hAB' r) l
    rw [Matrix.mul_apply, Matrix.zero_apply] at h
    simp only [mul_comm] at h ⊢
    rw [h, zero_smul]
  have hMM : ∀ l l', j' l ≫ p' l' = (if l = l' then (1 : k) else 0) • 𝟙 M := fun l l' => by
    rw [biproduct.lift_desc, ← Matrix.one_apply, ← hA'B', Matrix.mul_apply]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
      ← Finset.sum_smul, mul_comm]
  have hW : of (⨁ fun _ : Fin b => M) = ∑ o : Option (Fin a), of (o.elim Y fun _ => M) := by
    refine of_eq_sum _ (fun o => match o with | none => p | some l => p' l)
      (fun o => match o with | none => j | some l => j' l) ?_ ?_ ?_
    · rw [Fintype.sum_option]
      exact htotal
    · rintro (_ | l) -
      · exact hY'
      · show j' l ≫ p' l = 𝟙 M
        rw [hMM, if_pos rfl, one_smul]
    · rintro (_ | l) - (_ | l') - hne
      · exact absurd rfl hne
      · exact hYM l'
      · exact hMY l
      · show j' l ≫ p' l' = 0
        rw [hMM, if_neg fun e => hne (congrArg some e), zero_smul]
  have hW' : of (⨁ fun _ : Fin b => M) = b • of M := by
    refine (of_eq_sum (Y := fun _ : Fin b => M) Finset.univ (biproduct.π fun _ : Fin b => M)
      (biproduct.ι fun _ : Fin b => M) biproduct.total (fun t _ => biproduct.ι_π_self _ t)
      fun t _ t' _ h => biproduct.ι_π_ne (fun _ : Fin b => M) h).trans ?_
    simp
  rw [hW', Fintype.sum_option] at hW
  simp only [Option.elim_none, Option.elim_some, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin] at hW
  refine ⟨(b : ℤ) - a, ?_⟩
  show ((b : ℤ) - a) • of M = of Y
  rw [sub_smul, natCast_zsmul, natCast_zsmul, hW, add_sub_cancel_right]

variable {G : AddSubgroup (SplitK0 C)}

/-- One scalar layer adds only its own classes. -/
lemma of_mem_of_isScalarLayer
    (hk : ∀ (P : Type w) [AddCommGroup P] [Module k P] [Module.Finite k P]
      [Module.Projective k P], Module.IsStablyFree k P)
    {δ : Type*} {s : C → Prop} {M : δ → C} (hM : IsScalarLayer k s M)
    (hs : ∀ X, IsSummandOfSum s X → of X ∈ G) (hd : ∀ d, of (M d) ∈ G) {X : C}
    (hX : IsSummandOfSum (fun Z => s Z ∨ ∃ d, Z = M d) X) : of X ∈ G := by
  classical
  suffices key : ∀ (Δ : Finset δ) (X : C),
      IsSummandOfSum (fun Z => s Z ∨ ∃ d ∈ Δ, Z = M d) X → of X ∈ G by
    obtain ⟨ι, _, Z, u, v, hZ, hsum⟩ := hX
    have hw : ∀ i, ∃ Δ : Finset δ, s (Z i) ∨ ∃ d ∈ Δ, Z i = M d := fun i =>
      (hZ i).elim (fun h => ⟨∅, .inl h⟩) fun ⟨d, h⟩ => ⟨{d}, .inr ⟨d, by simp, h⟩⟩
    choose Δ hΔ using hw
    exact key (Finset.univ.biUnion Δ) X ⟨ι, inferInstance, Z, u, v, fun i => (hΔ i).imp_right
      fun ⟨d, h, e⟩ => ⟨d, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, h⟩, e⟩, hsum⟩
  intro Δ
  induction Δ using Finset.induction_on with
  | empty => exact fun X hX => hs X (hX.mono fun Z hZ => hZ.resolve_right (by simp))
  | insert D Δ hD ih =>
    intro X hX
    let t : C → Prop := fun Z => s Z ∨ ∃ d ∈ Δ, Z = M d
    obtain ⟨ι, _, Z, u, v, hZ, hsum⟩ := hX
    -- the part through `M D` and the rest
    let n := {i : ι // Z i = M D}
    let a (r : n) : X ⟶ M D := u r.1 ≫ eqToHom r.2
    let b (r : n) : M D ⟶ X := eqToHom r.2.symm ≫ v r.1
    let w : X ⟶ X := ∑ i ∈ Finset.univ.filter (fun i => ¬Z i = M D), u i ≫ v i
    have hab : ∑ r, a r ≫ b r + w = 𝟙 X := by
      rw [← hsum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => Z i = M D)
        (fun i => u i ≫ v i)]
      congr 1
      rw [Finset.sum_subtype (Finset.univ.filter fun i => Z i = M D)
        (p := fun i => Z i = M D) (fun i => by simp) (fun i => u i ≫ v i)]
      exact Finset.sum_congr rfl fun r _ => by simp [a, b]
    have hw : IsSumThrough t w := IsSumThrough.sum _ fun i hi => by
      refine ⟨Unit, inferInstance, fun _ => Z i, fun _ => u i, fun _ => v i, fun _ => ?_, by simp⟩
      refine (hZ i).imp_right fun ⟨d, hd', e⟩ => ⟨d, ?_, e⟩
      exact (Finset.mem_insert.1 hd').resolve_left fun hdD =>
        (Finset.mem_filter.1 hi).2 (e.trans (congrArg M hdD))
    have hmid : ∀ (f : M D ⟶ X) (g : X ⟶ M D), IsSumThrough s (f ≫ w ≫ g) := fun f g => by
      refine hw.comp_comp fun V hV p q => ?_
      rcases hV with hV | ⟨d, hd', rfl⟩
      · exact IsSumThrough.of_factor (.of_mem hV) p q
      · exact hM.orthogonal D d (fun e => hD (e ▸ hd')) p q
    choose E hE using fun r r' : n => hM.scalar D (b r ≫ a r')
    have hidem : Matrix.of E * Matrix.of E = Matrix.of E := by
      ext r r'
      refine sub_eq_zero.1 (hM.faithful D _ ?_)
      have e₁ : b r ≫ a r' = ∑ q, (b r ≫ a q) ≫ b q ≫ a r' + b r ≫ w ≫ a r' := by
        conv_lhs => rw [← Category.id_comp (a r'), ← hab]
        simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.sum_comp,
          Preadditive.comp_sum, Category.assoc]
      have e₂ : ∀ q, IsSumThrough s ((b r ≫ a q) ≫ b q ≫ a r' - (E r q * E q r') • 𝟙 (M D)) := by
        intro q
        have := ((hE r q).comp_right (b q ≫ a r')).add ((hE q r').comp_left (E r q • 𝟙 (M D)))
        simpa [Preadditive.sub_comp, Preadditive.comp_sub, smul_sub, smul_smul, mul_comm] using this
      have h := ((hE r r').sub (IsSumThrough.sum Finset.univ fun q _ => e₂ q)).sub
        (hmid (b r) (a r'))
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul] at h
      convert h using 1
      rw [Matrix.mul_apply, sub_smul, e₁]
      simp only [Matrix.of_apply]
      abel
    obtain ⟨Y, i, q, hiq, hqi, hY⟩ := exists_scalar_image hk (M D) hidem
    let φ : X ⟶ Y := ∑ r, a r ≫ q r
    let ψ : Y ⟶ X := ∑ r, i r ≫ b r
    have hrow : ∀ r, IsSumThrough t (b r - ∑ r', E r r' • b r') := fun r => by
      have e : b r = ∑ r', (b r ≫ a r') ≫ b r' + b r ≫ w := by
        conv_lhs => rw [← Category.comp_id (b r), ← hab]
        simp only [Preadditive.comp_add, Preadditive.comp_sum, Category.assoc]
      have h := (IsSumThrough.sum Finset.univ fun r' _ =>
        ((hE r r').mono (t := t) fun _ => Or.inl).comp_right (b r')).add (hw.comp_left (b r))
      convert h using 1
      conv_lhs => rw [e]
      simp only [Preadditive.sub_comp, Linear.smul_comp, Category.id_comp, Finset.sum_sub_distrib]
      abel
    have hfg : IsSumThrough t (𝟙 X - φ ≫ ψ) := by
      have h := hw.add (IsSumThrough.sum Finset.univ fun r _ => (hrow r).comp_left (a r))
      convert h using 1
      have e : φ ≫ ψ = ∑ r, a r ≫ ∑ r', E r r' • b r' := by
        simp only [φ, ψ, Preadditive.sum_comp, Category.assoc, Preadditive.comp_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
        rw [← Category.assoc (q r), hqi, Linear.smul_comp, Category.id_comp, Matrix.of_apply]
      rw [e, ← hab]
      simp only [Preadditive.comp_sub, Finset.sum_sub_distrib]
      abel
    have hgf : IsSumThrough t (𝟙 Y - ψ ≫ φ) := by
      have h := IsSumThrough.sum Finset.univ fun r _ => IsSumThrough.sum Finset.univ fun r' _ =>
        (((hE r r').mono (t := t) fun _ => Or.inl).comp_left (i r)).comp_right (q r')
      convert h.neg using 1
      have e : ∑ r, ∑ r', i r ≫ (E r r' • 𝟙 (M D)) ≫ q r' = 𝟙 Y := by
        calc ∑ r, ∑ r', i r ≫ (E r r' • 𝟙 (M D)) ≫ q r'
            = ∑ r, ∑ r', i r ≫ (q r ≫ i r') ≫ q r' := by simp only [hqi, Matrix.of_apply]
          _ = (∑ r, i r ≫ q r) ≫ ∑ r', i r' ≫ q r' := by
            simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
            exact Finset.sum_comm
          _ = 𝟙 Y := by rw [hiq, Category.id_comp]
      rw [← e]
      simp only [φ, ψ, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc,
        Preadditive.sub_comp, Preadditive.comp_sub, Finset.sum_sub_distrib, neg_sub]
      congr 1
      exact Finset.sum_comm
    have hclosure : AddSubgroup.closure {z | ∃ M' : C, IsSummandOfSum t M' ∧ of M' = z} ≤ G :=
      (AddSubgroup.closure_le G).2 fun _ ⟨M', hM', e⟩ => e ▸ ih M' hM'
    have hsub := hclosure (of_sub_of_mem_closure φ ψ hfg hgf)
    have hYG : of Y ∈ G := by
      obtain ⟨z, hz⟩ := hY
      exact hz ▸ G.zsmul_mem (hd D) z
    simpa using G.add_mem hsub hYG

/-- When every layer is scalar or redundant over the layers before it, and finitely generated
projective modules over the scalars are stably free, a subgroup with the classes of the scalar
layers contains the class of every summand of a sum of the objects. -/
theorem of_mem_of_layers
    (hk : ∀ (P : Type w) [AddCommGroup P] [Module k P] [Module.Finite k P]
      [Module.Projective k P], Module.IsStablyFree k P)
    {N : ℕ} {δ : Type*} (M : Fin N → δ → C)
    (h : ∀ c, (∀ d, IsSummandOfSum (fun Z => ∃ c' < c, ∃ d', Z = M c' d') (M c d)) ∨
      IsScalarLayer k (fun Z => ∃ c' < c, ∃ d', Z = M c' d') (M c) ∧ ∀ d, of (M c d) ∈ G)
    {X : C} (hX : IsSummandOfSum (fun Z => ∃ c d, Z = M c d) X) : of X ∈ G := by
  suffices key : ∀ (n : ℕ), n ≤ N → ∀ X : C,
      IsSummandOfSum (fun Z => ∃ c : Fin N, (c : ℕ) < n ∧ ∃ d, Z = M c d) X → of X ∈ G from
    key N le_rfl X (hX.mono fun Z ⟨c, d, e⟩ => ⟨c, c.2, d, e⟩)
  intro n
  induction n with
  | zero =>
    intro _ X hX
    obtain ⟨ι, _, Z, u, v, hZ, hsum⟩ := hX
    have : IsEmpty ι := ⟨fun i => by obtain ⟨c, hc, -⟩ := hZ i; exact Nat.not_lt_zero _ hc⟩
    have h0 : ∑ r ∈ (∅ : Finset Empty), (0 : X ⟶ X) ≫ 𝟙 X = 𝟙 X := by
      rw [Finset.sum_empty, ← hsum, Finset.univ_eq_empty, Finset.sum_empty]
    rw [of_eq_sum (Y := fun _ => X) ∅ (fun _ => 0) (fun _ => 𝟙 X) h0 (by simp) (by simp)]
    simp
  | succ n ih =>
    intro hn X hX
    let c : Fin N := ⟨n, hn⟩
    have hset : ∀ Z, (∃ c' < c, ∃ d', Z = M c' d') ↔
        ∃ c' : Fin N, (c' : ℕ) < n ∧ ∃ d', Z = M c' d' := fun Z => Iff.rfl
    have hcase : ∀ Z, (∃ c' : Fin N, (c' : ℕ) < n + 1 ∧ ∃ d', Z = M c' d') →
        (∃ c' < c, ∃ d', Z = M c' d') ∨ ∃ d', Z = M c d' := fun Z ⟨c', hc', hd'⟩ => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with hlt | heq
      · exact .inl ⟨c', hlt, hd'⟩
      · obtain rfl : c' = c := Fin.ext heq
        exact .inr hd'
    have hlow := ih (Nat.le_of_succ_le hn)
    rcases h c with hred | ⟨hlayer, hd⟩
    · refine hlow X ((hX.mono hcase).trans fun Z hZ =>
        hZ.elim (fun h' => .of_mem ((hset Z).1 h')) fun ⟨d, e⟩ => ?_)
      exact e ▸ hred d
    · exact of_mem_of_isScalarLayer hk hlayer hlow hd (hX.mono hcase)

end SplitK0

end Canon

end
