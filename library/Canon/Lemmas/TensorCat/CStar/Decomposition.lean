import Canon.Lemmas.TensorCat.AndersonMooreVafa
import Canon.Lemmas.TensorCat.CStar.Inner
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.SimpleClass

/-!
# C*-categories: isometric decompositions

In a semisimple locally finite `ℂ`-linear category with a dagger that satisfies the two
positivity laws (`TensorCat.IsCStarCat`), every object `Y` has an isometric decomposition
(`TensorCat.IsometricDecomposition`): isometries `v a` from chosen simple objects to `Y` with
orthogonal ranges and `∑ a, (v a)† ≫ v a = 𝟙 Y`. The summands are orthonormal bases of the spaces
of morphisms from the chosen simple objects to `Y`, one basis for each class of simple objects
that occurs in `Y`.

## Main results

* `TensorCat.nonempty_isometricDecomposition`: existence;
  `TensorCat.exists_isometricDecomposition_of_orthonormal`: with summands taken from given
  orthonormal bases.
* `TensorCat.IsometricDecomposition.hom_ext`, `hom_ext'`: morphisms out of `Y` and into `Y` are
  detected on the summands.
* `TensorCat.IsometricDecomposition.eq_sum_sum`: a morphism is the sum of its matrix
  coefficients; `comp_comp_dagger_eq_zero_of_ne`: those between different classes vanish.
* `TensorCat.IsometricDecomposition.card_cls`: the number of summands of a class.
* `TensorCat.IsometricDecomposition.exists_unitary_of_cls_eq`: the matrix coefficients between
  two summands of one class are the multiples of a unitary.
-/

universe v u

open CategoryTheory

namespace TensorCat

open DaggerCategory

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [IsLocallyFinite ℂ D]
  [IsSemisimple D] [DaggerCategory D] [IsCStarCat D]

omit [IsSemisimple D] [DaggerCategory D] [IsCStarCat D] in
/-- A morphism between the chosen simple objects of two different classes is zero. -/
theorem SimpleClass.hom_out_eq_zero_of_ne {i j : SimpleClass D} (h : i ≠ j) (f : i.out ⟶ j.out) :
    f = 0 := by
  have : Limits.HasKernels D := IsLocallyFinite.hasKernels ℂ D
  by_contra hf
  have := isIso_of_hom_simple hf
  exact h (SimpleClass.eq_of_nonempty_out_iso ⟨asIso f⟩)

omit [IsLocallyFinite ℂ D] [IsSemisimple D] [IsCStarCat D] in
/-- The dagger of an isomorphism given by an equality of objects. -/
theorem DaggerCategory.dagger_eqToHom {X Y : D} (h : X = Y) :
    dagger (eqToHom h) = eqToHom h.symm := by
  subst h
  exact dagger_id X

omit [IsCStarCat D] in
/-- Orthonormal bases `w i` of the morphisms from the chosen simple objects to `Y`, one for each
class `i`, form an isometric decomposition of `Y`: every summand is one of the `w i b`. -/
theorem exists_isometricDecomposition_of_orthonormal (Y : D) {m : SimpleClass D → ℕ}
    (w : ∀ i : SimpleClass D, Fin (m i) → (i.out ⟶ Y))
    (hw₁ : ∀ i a b, w i a ≫ dagger (w i b) = if a = b then 𝟙 i.out else 0)
    (hw₂ : ∀ i (u : i.out ⟶ Y), ∑ a, (u ≫ dagger (w i a)) ≫ w i a = u) :
    ∃ d : IsometricDecomposition Y, ∀ a, ∃ b, d.v a = w (d.cls a) b := by
  classical
  obtain ⟨n, s, ι, π, -, -, hsum⟩ :=
    IsSemisimpleObject.exists_decomposition_out (exists_bicone_simple ℂ Y)
  -- the first occurrences of the classes in the list `s`
  let P : Fin n → Prop := fun j => ∀ j', j' < j → s j' ≠ s j
  have hP : ∀ j₁ : Fin n, ∃ j₀ : Fin n, P j₀ ∧ s j₀ = s j₁ := by
    intro j₁
    have hne : (Finset.univ.filter fun j => s j = s j₁).Nonempty :=
      ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    refine ⟨(Finset.univ.filter fun j => s j = s j₁).min' hne, fun j' hj' h => ?_,
      (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2⟩
    have hmem : j' ∈ Finset.univ.filter fun j => s j = s j₁ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.trans (Finset.mem_filter.mp
        (Finset.min'_mem _ hne)).2⟩
    exact absurd (Finset.min'_le _ j' hmem) (not_le.mpr hj')
  have hPne : ∀ j j' : {j : Fin n // P j}, j ≠ j' → s j.1 ≠ s j'.1 := by
    intro j j' hjj' h
    rcases lt_trichotomy j.1 j'.1 with hlt | heq | hgt
    · exact j'.2 j.1 hlt h
    · exact hjj' (Subtype.ext heq)
    · exact j.2 j'.1 hgt h.symm
  let d : IsometricDecomposition Y :=
    { J := Σ j : {j : Fin n // P j}, Fin (m (s j.1))
      fintype := inferInstance
      decEq := inferInstance
      cls := fun a => s a.1.1
      v := fun a => w (s a.1.1) a.2
      comp_dagger_self := fun a => by rw [hw₁, if_pos rfl]
      comp_dagger_of_ne := by
        rintro ⟨j, x⟩ ⟨j', y⟩ hab
        by_cases hjj' : j = j'
        · subst hjj'
          have hxy : x ≠ y := fun h => hab (by rw [h])
          show w (s j.1) x ≫ dagger (w (s j.1) y) = 0
          rw [hw₁, if_neg hxy]
        · exact SimpleClass.hom_out_eq_zero_of_ne (hPne j j' hjj') _
      sum_dagger_comp := by
        -- the sum fixes every morphism from a chosen simple object of the list
        have key : ∀ (j₁ : Fin n) (u : (s j₁).out ⟶ Y),
            u ≫ ∑ a : (Σ j : {j : Fin n // P j}, Fin (m (s j.1))),
              dagger (w (s a.1.1) a.2) ≫ w (s a.1.1) a.2 = u := by
          intro j₁ u
          obtain ⟨j₀, hj₀, hs⟩ := hP j₁
          revert u
          rw [← hs]
          intro u
          rw [Fintype.sum_sigma, Preadditive.comp_sum,
            Finset.sum_eq_single (⟨j₀, hj₀⟩ : {j : Fin n // P j})]
          · show u ≫ ∑ x, dagger (w (s j₀) x) ≫ w (s j₀) x = u
            rw [Preadditive.comp_sum]
            simp only [← Category.assoc]
            exact hw₂ (s j₀) u
          · intro j _ hj
            rw [Preadditive.comp_sum]
            refine Finset.sum_eq_zero fun x _ => ?_
            rw [← Category.assoc, SimpleClass.hom_out_eq_zero_of_ne (hPne _ _ hj.symm)
              (u ≫ dagger (w (s j.1) x)), Limits.zero_comp]
          · intro h
            exact absurd (Finset.mem_univ _) h
        calc (∑ a : (Σ j : {j : Fin n // P j}, Fin (m (s j.1))),
              dagger (w (s a.1.1) a.2) ≫ w (s a.1.1) a.2)
            = (∑ j, π j ≫ ι j) ≫ ∑ a : (Σ j : {j : Fin n // P j},
                Fin (m (s j.1))),
                  dagger (w (s a.1.1) a.2) ≫ w (s a.1.1) a.2 := by
              rw [hsum, Category.id_comp]
          _ = ∑ j, π j ≫ ι j := by
              rw [Preadditive.sum_comp]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Category.assoc, key j (ι j)]
          _ = 𝟙 Y := hsum }
  exact ⟨d, fun a => ⟨a.2, rfl⟩⟩

/-- Every object has an isometric decomposition into chosen simple objects. -/
theorem nonempty_isometricDecomposition (Y : D) : Nonempty (IsometricDecomposition Y) := by
  choose w hw₁ hw₂ _ using fun i : SimpleClass D => exists_orthonormal_hom i.out Y
  obtain ⟨d, -⟩ := exists_isometricDecomposition_of_orthonormal Y w hw₁ hw₂
  exact ⟨d⟩

namespace IsometricDecomposition

variable {Y : D} (d : IsometricDecomposition Y)

omit [IsLocallyFinite ℂ D] [IsSemisimple D] [IsCStarCat D] in
/-- Morphisms out of `Y` are detected on the summands. -/
theorem hom_ext {Z : D} {x y : Y ⟶ Z} (h : ∀ a, d.v a ≫ x = d.v a ≫ y) : x = y := by
  rw [← Category.id_comp x, ← Category.id_comp y, ← d.sum_dagger_comp, Preadditive.sum_comp,
    Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun a _ => by rw [Category.assoc, Category.assoc, h a]

omit [IsLocallyFinite ℂ D] [IsSemisimple D] [IsCStarCat D] in
/-- Morphisms into `Y` are detected on the summands. -/
theorem hom_ext' {Z : D} {x y : Z ⟶ Y} (h : ∀ a, x ≫ dagger (d.v a) = y ≫ dagger (d.v a)) :
    x = y := by
  rw [← Category.comp_id x, ← Category.comp_id y, ← d.sum_dagger_comp, Preadditive.comp_sum,
    Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [← Category.assoc, ← Category.assoc, h a]

omit [IsSemisimple D] [IsCStarCat D] in
/-- The matrix coefficient between summands of different classes vanishes. -/
theorem comp_comp_dagger_eq_zero_of_ne {Y' : D} (d' : IsometricDecomposition Y') (x : Y ⟶ Y')
    (a : d.J) (b : d'.J) (h : d.cls a ≠ d'.cls b) : d.v a ≫ x ≫ dagger (d'.v b) = 0 :=
  SimpleClass.hom_out_eq_zero_of_ne h _

omit [IsLocallyFinite ℂ D] [IsSemisimple D] [IsCStarCat D] in
/-- Every morphism is the sum of its matrix coefficients. -/
theorem eq_sum_sum {Y' : D} (d' : IsometricDecomposition Y') (x : Y ⟶ Y') :
    x = ∑ a, ∑ b, dagger (d.v a) ≫ (d.v a ≫ x ≫ dagger (d'.v b)) ≫ d'.v b := by
  have h1 : ∀ a, ∑ b, dagger (d.v a) ≫ (d.v a ≫ x ≫ dagger (d'.v b)) ≫ d'.v b =
      (dagger (d.v a) ≫ d.v a) ≫ x := by
    intro a
    have h2 : ∀ b, dagger (d.v a) ≫ (d.v a ≫ x ≫ dagger (d'.v b)) ≫ d'.v b =
        ((dagger (d.v a) ≫ d.v a) ≫ x) ≫ dagger (d'.v b) ≫ d'.v b := fun b => by
      simp only [Category.assoc]
    rw [Finset.sum_congr rfl fun b _ => h2 b, ← Preadditive.comp_sum, d'.sum_dagger_comp,
      Category.comp_id]
  rw [Finset.sum_congr rfl fun a _ => h1 a, ← Preadditive.sum_comp, d.sum_dagger_comp,
    Category.id_comp]

omit [IsSemisimple D] [IsCStarCat D] in
/-- The summands of a class `i` are as many as the dimension of `Hom(i, Y)`. -/
theorem card_cls (i : SimpleClass D) :
    Nat.card {a : d.J // d.cls a = i} = Module.finrank ℂ (i.out ⟶ Y) := by
  classical
  -- the summands of class `i`, as morphisms out of the chosen object of `i`
  let w : {a : d.J // d.cls a = i} → (i.out ⟶ Y) := fun a =>
    eqToHom (congrArg SimpleClass.out a.2.symm) ≫ d.v a.1
  have horth : ∀ a b, w a ≫ dagger (w b) = if a = b then 𝟙 i.out else 0 := by
    intro a b
    show (eqToHom _ ≫ d.v a.1) ≫ dagger (eqToHom _ ≫ d.v b.1) = _
    rw [dagger_comp, dagger_eqToHom, Category.assoc]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, reassoc_of% (d.comp_dagger_self a.1), eqToHom_trans, eqToHom_refl]
    · rw [if_neg hab, reassoc_of% (d.comp_dagger_of_ne a.1 b.1 fun h => hab (Subtype.ext h)),
        Limits.zero_comp, Limits.comp_zero]
  have hli : LinearIndependent ℂ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc b
    have h1 := congrArg (fun f => f ≫ dagger (w b)) hc
    simp only [Preadditive.sum_comp, Linear.smul_comp, horth, Limits.zero_comp] at h1
    rw [Finset.sum_eq_single b (fun a _ hab => by rw [if_neg hab, smul_zero])
      (fun h => absurd (Finset.mem_univ b) h), if_pos rfl] at h1
    by_contra hcb
    exact id_nonzero i.out (by
      rw [← one_smul ℂ (𝟙 i.out), ← inv_mul_cancel₀ hcb, mul_smul, h1, smul_zero])
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range w) := by
    intro u _
    have hu : u = ∑ a, (u ≫ dagger (d.v a)) ≫ d.v a := by
      simp only [Category.assoc]
      rw [← Preadditive.comp_sum, d.sum_dagger_comp, Category.comp_id]
    rw [hu]
    refine Submodule.sum_mem _ fun a _ => ?_
    by_cases ha : d.cls a = i
    · obtain ⟨c, hc⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple ℂ i.out inferInstance
        (u ≫ dagger (d.v a) ≫ eqToHom (congrArg SimpleClass.out ha))
      have h2 : (u ≫ dagger (d.v a)) ≫ d.v a = c • w ⟨a, ha⟩ :=
        calc (u ≫ dagger (d.v a)) ≫ d.v a
            = (u ≫ dagger (d.v a) ≫ eqToHom (congrArg SimpleClass.out ha)) ≫
                eqToHom (congrArg SimpleClass.out ha.symm) ≫ d.v a := by
              simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          _ = c • w ⟨a, ha⟩ := by
              rw [hc, Linear.smul_comp, Category.id_comp]
      rw [h2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · rw [SimpleClass.hom_out_eq_zero_of_ne (Ne.symm ha) (u ≫ dagger (d.v a)), Limits.zero_comp]
      exact Submodule.zero_mem _
  exact (Module.finrank_eq_nat_card_basis (Module.Basis.mk hli hsp)).symm

omit [IsSemisimple D] [IsCStarCat D] in
/-- A diagonal matrix coefficient of an endomorphism is the multiple of the identity by
its `daggerInner`. -/
theorem comp_comp_dagger_self (x : End Y) (a : d.J) :
    d.v a ≫ x ≫ dagger (d.v a) = daggerInner (d.v a ≫ x) (d.v a) • 𝟙 (d.cls a).out := by
  rw [← Category.assoc]
  exact comp_dagger_eq_daggerInner_smul _ _

omit [IsSemisimple D] [IsCStarCat D] in
/-- Two summands of the same class are related by a partial isometry. -/
theorem exists_unitary_of_cls_eq (a b : d.J) (h : d.cls a = d.cls b) :
    ∃ t : (d.cls a).out ⟶ (d.cls b).out, t ≫ dagger t = 𝟙 _ ∧ dagger t ≫ t = 𝟙 _ ∧
      ∀ x : End Y, ∃ c : ℂ, d.v a ≫ x ≫ dagger (d.v b) = c • t := by
  refine ⟨eqToHom (congrArg SimpleClass.out h), ?_, ?_, fun x => ?_⟩
  · rw [dagger_eqToHom, eqToHom_trans, eqToHom_refl]
  · rw [dagger_eqToHom, eqToHom_trans, eqToHom_refl]
  · obtain ⟨c, hc⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple ℂ (d.cls a).out inferInstance
      ((d.v a ≫ x ≫ dagger (d.v b)) ≫ eqToHom (congrArg SimpleClass.out h.symm))
    refine ⟨c, ?_⟩
    have h2 := congrArg (fun f => f ≫ eqToHom (congrArg SimpleClass.out h)) hc
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, Linear.smul_comp,
      Category.id_comp] at h2
    exact h2

end IsometricDecomposition

end TensorCat
