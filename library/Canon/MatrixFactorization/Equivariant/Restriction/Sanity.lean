import Canon.Lemmas.FurtherTheory.OblomkovRozansky.FormFactorization
import Canon.MatrixFactorization.Equivariant.Restriction
import Canon.MatrixFactorization.Equivariant.Sections
import Canon.OblomkovRozansky.Space

/-!
# Tests of the restriction of the group

* Along the identity nothing changes, and a composite is done in two steps.  Along an increasing
  embedding the restriction is the pullback along the identity, where the other copies of the Borel
  subgroup act trivially.
* The differential stays.  A correction with one form is the sum of those of the copies that become
  one; for the diagonal `B → B²` each form of a correction may come from either copy, with a sign.
  On three strands: the form of a root of either copy becomes that of the root, the product of the
  forms of one root in both copies becomes zero, and two forms that change places give a sign.
* The exponents of a line add up.  Lines on which different copies of `B` act are not isomorphic,
  but become the same line for the diagonal.
* On `𝒳_2` there is a factorization that is equivariant for the diagonal alone.
-/

noncomputable section

open CategoryTheory Matrix OblomkovRozansky
open FurtherTheory (act_apply_empty borelPoint comp_field_empty field_diff_empty formFactorization
  formField formField_of_ne formField_self formRep formRep_apply id_field_empty powerLine
  powerWeight simpleRoot total_apply_empty)

namespace MatrixFactorization.RestrictionSanity

open EquivariantHomotopyCategory (restrictGroup)

variable {n ℓ ℓ' ℓ'' : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
  {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ}

/-! ### General laws -/

/-- A factorization is determined by its representation, its sign and its differential. -/
theorem eq_of_rep_diff (Z : MixedFactorization S F)
    {ρ : Representation ℂ (EquivGroup G n ℓ) Z.carrier} (hρ : ρ = Z.rep)
    {d : S.Field Z.carrier Z.carrier} (hd : d = Z.diff) (h₁ h₂ h₃ h₄ h₅) :
    (⟨Z.carrier, ρ, h₁, Z.sign, Z.sign_sign, h₂, d, h₃, h₄, h₅, nofun⟩ :
      MixedFactorization S F) = Z := by
  subst hρ hd
  rfl

section Functors

variable {G' : Type} [Group G'] {R₀' : Subalgebra ℂ (G' → ℂ)} {S' : BorelSpace G' R₀' n ℓ'}
  {F' : S'.Point → ℂ} {Φ Ψ : MixedFactorization S F ⥤ MixedFactorization S' F'}
  (h : ∀ X, Φ.obj X = Ψ.obj X)
  (h' : ∀ {X Y : MixedFactorization S F} (f : X ⟶ Y), HEq (Φ.map f).field (Ψ.map f).field)

include h h'

/-- Functors are equal if they agree on objects and on fields. -/
theorem functor_eq : Φ = Ψ := by
  have key {X Y X' Y' : MixedFactorization S' F'} (_ : X = X') (_ : Y = Y') {f : X ⟶ Y}
      {g : X' ⟶ Y'} (h : HEq f.field g.field) : HEq f g := by
    subst X' Y'
    exact heq_of_eq (EquivariantFactorization.Hom.ext (eq_of_heq h))
  exact CategoryTheory.Functor.hext h fun X Y f => key (h X) (h Y) (h' f)

/-- They are then equal on the homotopy categories. -/
theorem lift_eq {Φ' Ψ' : LargeHomotopyCategory S F (split := false) ⥤
    LargeHomotopyCategory S' F' (split := false)}
    (hΦ : CategoryTheory.Quotient.functor _ ⋙ Φ' = Φ ⋙ CategoryTheory.Quotient.functor _)
    (hΨ : CategoryTheory.Quotient.functor _ ⋙ Ψ' = Ψ ⋙ CategoryTheory.Quotient.functor _) :
    Φ' = Ψ' :=
  CategoryTheory.Quotient.lift_unique' _ _ _ (hΦ.trans (functor_eq h h' ▸ hΨ.symm))

end Functors

/-- Property. Along the identity nothing changes. -/
theorem restrictGroup_id : restrictGroup (S := S) (F := F) id = 𝟭 _ :=
  lift_eq (Φ := EquivariantFactorization.restrictGroup id) (Ψ := 𝟭 (MixedFactorization S F))
    (fun X => eq_of_rep_diff X rfl (Forms.reindex_id X.diff) _ _ _ _ _)
    (fun f => heq_of_eq (Forms.reindex_id f.field)) rfl rfl

theorem restrictForms_comp (c : Fin ℓ → Fin ℓ') (c' : Fin ℓ' → Fin ℓ'') {W : Type}
    [AddCommGroup W] [Module ℂ W] (m : Finset (Root n ℓ) → S.Point → W) :
    BorelSpace.restrictForms (S := S) (c' ∘ c) m =
      BorelSpace.restrictForms (S := S.restrictGroup c) c' (BorelSpace.restrictForms c m) :=
  (Forms.reindex_reindex (fun a : Root n ℓ => a.moveTo (c a.copy)) id
    (fun a : Root n ℓ' => a.moveTo (c' a.copy)) id m).symm

/-- Property. The restriction along a composite is done in two steps. -/
theorem restrictGroup_comp (c : Fin ℓ → Fin ℓ') (c' : Fin ℓ' → Fin ℓ'') :
    restrictGroup (S := S) (F := F) (c' ∘ c) = restrictGroup c ⋙ restrictGroup c' :=
  lift_eq (Φ := EquivariantFactorization.restrictGroup (F := F) (c' ∘ c))
    (Ψ := EquivariantFactorization.restrictGroup (F := F) c ⋙
      EquivariantFactorization.restrictGroup (S := S.restrictGroup c) (F := F) c')
    (fun X => eq_of_rep_diff ((X.restrictGroupObj c).restrictGroupObj c') rfl
      (restrictForms_comp c c' X.diff) _ _ _ _ _)
    (fun f => by
      have h := restrictForms_comp c c' f.field
      exact heq_of_eq h) rfl rfl

/-- The identity, as a map from the space with more copies. -/
def forgetCopies (S : BorelSpace G R₀ n ℓ) (c : Fin ℓ ↪o Fin ℓ') :
    BorelSpace.Morphism (S.restrictGroup c) S where
  toFun := id
  copies := c
  regular _ ha := ha
  map_smul _ _ := rfl

/-- Property. Along an increasing embedding, where the other copies act trivially, the restriction
is the pullback along the identity. -/
theorem restrictGroup_orderEmbedding (c : Fin ℓ ↪o Fin ℓ') :
    restrictGroup (S := S) (F := F) c = (forgetCopies S c).pullbackHomotopy := by
  have h {W : Type} [AddCommGroup W] [Module ℂ W] (m : Finset (Root n ℓ) → S.Point → W) :
      BorelSpace.restrictForms (S := S) c m = (forgetCopies S c).comap m :=
    (Forms.comap_eq_reindex id (Root.mapCopy c) (Root.mapCopy_strictMono c) m).symm
  exact lift_eq (Φ := EquivariantFactorization.restrictGroup (F := F) c)
    (Ψ := (forgetCopies S c).pullback (F := F))
    (fun X => eq_of_rep_diff ((forgetCopies S c).pullbackObj X) rfl (h X.diff) _ _ _ _ _)
    (fun f => heq_of_eq (h f.field)) rfl rfl

/-- Property. A correction with one form is the sum of those of the copies that become its copy. -/
theorem diff_root (X : MixedFactorization S F) (c : Fin ℓ → Fin ℓ') (a : Root n ℓ')
    (z : S.Point) : (X.restrictGroupObj c).diff {a} z =
      ∑ k with c k = a.copy, X.diff {a.moveTo k} z := by
  let e (b : Root n ℓ) : Root n ℓ' := b.moveTo (c b.copy)
  have h₁ (b : Root n ℓ) (hb : e b = a) : Forms.reindexCoeff e {b} {a} = 1 := by
    rw [Forms.reindexCoeff, ← insert_empty_eq b, Forms.monomialImage_insert e (by simp),
      Forms.monomialImage_empty, hb, Forms.ext_apply]
    simp [Forms.shuffle, Forms.single_apply_self]
  refine (Forms.reindex_apply e id X.diff {a} z).trans ?_
  symm
  refine Finset.sum_bij_ne_zero (fun k _ _ => {a.moveTo k}) (fun _ _ _ => Finset.mem_univ _)
    ?_ ?_ ?_
  · intro k _ _ k' _ _ h
    exact congrArg Root.copy (Finset.singleton_injective h)
  · intro A _ hA
    have h := left_ne_zero_of_smul hA
    obtain ⟨h, h'⟩ := Forms.eq_image_of_reindexCoeff_ne_zero e h
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 (h'.symm.trans (Finset.card_singleton a))
    have hb : a = e b := by simpa using h
    have hb' : a.moveTo b.copy = b := by rw [hb]
    refine ⟨b.copy, by simp [hb, e], ?_, by rw [hb']⟩
    rw [hb']
    exact right_ne_zero_of_smul hA
  · intro k hk _
    rw [h₁ _ (Root.ext' (Finset.mem_filter.1 hk).2 rfl rfl), one_smul]
    rfl

/-- Property. The differential stays. -/
theorem diff_empty (X : MixedFactorization S F) (c : Fin ℓ → Fin ℓ') (z : S.Point) :
    (X.restrictGroupObj c).diff ∅ z = X.diff ∅ z := by
  refine (Forms.reindex_apply _ id X.diff ∅ z).trans ?_
  rw [Finset.sum_eq_single ∅]
  · simp [Forms.reindexCoeff, Forms.single_apply_self]
  · intro A _ hA
    rw [Forms.reindexCoeff_eq_zero, zero_smul]
    exact Or.inr fun h => hA (Finset.card_eq_zero.1 h.symm)
  · simp

/-- Property. For the diagonal `B → B²` each form of a correction may come from either copy, with
the sign of the shuffle. -/
theorem diff_diagonal {S : BorelSpace G R₀ n 2} {F : S.Point → ℂ} (X : MixedFactorization S F)
    (c : Fin 2 → Fin 1) (U : Finset (Root n 1)) (z : S.Point) : (X.restrictGroupObj c).diff U z =
      ∑ A ∈ U.powerset, Forms.shuffle A (U \ A) • X.diff (splitRoots A U) z := by
  have e : (fun a : Root n 2 => a.moveTo (c a.copy)) = fun a => a.moveTo 0 :=
    funext fun a => congrArg a.moveTo (Subsingleton.elim _ _)
  exact congrFun (congrFun ((congrArg (fun e => Forms.reindex e id X.diff) e).trans
    (mergeForms_eq_reindex id X.diff).symm) U) z

/-! ### Corrections by the root of `GL 2` -/

/-- The root of the copy `k` of the Borel subgroup of `GL 2`. -/
abbrev copyRoot (k : Fin ℓ) : Root 2 ℓ :=
  ⟨k, 0, 1, Fin.zero_lt_one⟩

/-- The factorization of `0` over a point with the correction `r ξ_T`, up to homotopy. -/
abbrev correction (T : Finset (Root 2 ℓ)) (r : ℂ) :
    LargeHomotopyCategory (split := false) (borelPoint 2 ℓ) fun _ => 0 :=
  (CategoryTheory.Quotient.functor _).obj (formFactorization (T := T)
    (fun a _ => by have := a.row_lt_col; omega) r)

/-- Example. For the diagonal `B → B²` the corrections by the roots of the two copies become the
same, the correction by the root of `B`. -/
theorem restrictGroup_correction (c : Fin 2 → Fin 1) (k : Fin 2) (r : ℂ) :
    (restrictGroup c).obj (correction {copyRoot k} r) = correction {copyRoot 0} r := by
  have h : (formRep {copyRoot k}).comp (copiesHom Unit 2 c) = formRep {copyRoot 0} :=
    MonoidHom.ext fun h => LinearMap.ext fun w => by
      have e : FurtherTheory.formWeight {copyRoot k} (copiesHom Unit 2 c h) =
          FurtherTheory.formWeight {copyRoot 0} h := by
        simp [FurtherTheory.formWeight, monomialWeight, rootWeight, copiesHom,
          FurtherTheory.EquivariantSplitting.torusPart, Subsingleton.elim (c k) 0]
      rw [MonoidHom.comp_apply, formRep_apply, formRep_apply, e]
  have h' : BorelSpace.restrictForms (S := borelPoint 2 2) c (formField {copyRoot k} r) =
      formField {copyRoot 0} r := by
    refine (Forms.reindex_single _ _ _ _).trans ?_
    have e : (copyRoot k).moveTo (c (copyRoot k).copy) = copyRoot 0 :=
      congrArg copyRoot (Subsingleton.elim (c k) 0)
    rw [← insert_empty_eq, Forms.monomialImage_insert _ (by simp), Forms.monomialImage_empty,
      Forms.ext_single, e]
    simp [Forms.shuffle, formField]
  exact congrArg (CategoryTheory.Quotient.functor _).obj
    (eq_of_rep_diff (formFactorization (T := {copyRoot 0}) _ r) h h' _ _ _ _ _)

/-- Example. The two roots become one root, so the correction by both of them becomes zero. -/
theorem diff_correction_pair (c : Fin 2 → Fin 1) (r : ℂ) :
    (correction {copyRoot (ℓ := 2) 0, copyRoot 1} r).as.diff {copyRoot 0, copyRoot 1} () (0, 1) =
        (r, 0) ∧
      ((restrictGroup c).obj (correction {copyRoot 0, copyRoot 1} r)).as.diff = 0 := by
  refine ⟨(formField_self _ _ _ _).trans (by simp), ?_⟩
  have hlt : copyRoot (ℓ := 2) 0 < copyRoot 1 := by decide
  refine (Forms.reindex_single _ _ _ _).trans ?_
  rw [Forms.monomialImage_insert _ (by simpa using hlt), ← insert_empty_eq (copyRoot 1),
    Forms.monomialImage_insert _ (by simp),
    show c (copyRoot (ℓ := 2) 0).copy = c (copyRoot (ℓ := 2) 1).copy from Subsingleton.elim _ _]
  exact Forms.ext_ext_self _ _

/-- Property. On the homotopy categories the differential stays. -/
theorem restrictGroup_diff_empty (X : LargeHomotopyCategory S F (split := false))
    (c : Fin ℓ → Fin ℓ') (z : S.Point) :
    ((restrictGroup c).obj X).as.diff ∅ z = X.as.diff ∅ z :=
  diff_empty X.as c z

/-- Property. A correction with one form is the sum of those of the copies that become its copy. -/
theorem restrictGroup_diff_root (X : LargeHomotopyCategory S F (split := false))
    (c : Fin ℓ → Fin ℓ') (a : Root n ℓ') (z : S.Point) : ((restrictGroup c).obj X).as.diff {a} z =
      ∑ k with c k = a.copy, X.as.diff {a.moveTo k} z :=
  diff_root X.as c a z

/-- Property. For the diagonal `B → B²` each form of a correction may come from either copy, with
the sign of the shuffle. -/
theorem restrictGroup_diff_diagonal {S : BorelSpace G R₀ n 2} {F : S.Point → ℂ}
    (X : LargeHomotopyCategory S F (split := false)) (c : Fin 2 → Fin 1) (U : Finset (Root n 1))
    (z : S.Point) : ((restrictGroup c).obj X).as.diff U z =
      ∑ A ∈ U.powerset, Forms.shuffle A (U \ A) • X.as.diff (splitRoots A U) z :=
  diff_diagonal X.as c U z

/-! ### Corrections on three strands -/

/-- The simple roots of the copies of `B ⊂ GL 3`, by the copy and the place on the diagonal. -/
abbrev simpleRoots (s : Finset (Fin 2 × Fin 2)) : Finset (Root 3 2) :=
  s.image fun p => simpleRoot p.1 p.2

/-- The factorization of `0` over a point, of rank two, whose correction is the product of the forms
of the simple roots in `s`. -/
def rootLine (s : Finset (Fin 2 × Fin 2)) :
    LargeHomotopyCategory (split := false) (borelPoint 3 2) fun _ => 0 :=
  (CategoryTheory.Quotient.functor _).obj (formFactorization (T := simpleRoots s)
    (fun a ha => by obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 ha; rfl) 1)

theorem sum_formField {T : Finset (Root 3 2)} {U : Finset (Root 3 1)}
    (h : ∀ A ∈ U.powerset, splitRoots A U ≠ T) :
    ∑ A ∈ U.powerset, Forms.shuffle A (U \ A) • formField T 1 (splitRoots A U) () = 0 :=
  Finset.sum_eq_zero fun A hA => by
    rw [formField_of_ne T (h A hA)]
    exact smul_zero _

theorem diff_rootLine (c : Fin 2 → Fin 1) {s : Finset (Fin 2 × Fin 2)} (V A : Finset (Root 3 1))
    (hA : A ∈ V.powerset)
    (h : ∀ U, ∀ B ∈ U.powerset, splitRoots B U = simpleRoots s ↔ U = V ∧ B = A) :
    ((restrictGroup c).obj (rootLine s)).as.diff = formField V (Forms.shuffle A (V \ A)) := by
  funext U z
  refine (restrictGroup_diff_diagonal (rootLine s) c U z).trans ?_
  rcases eq_or_ne U V with rfl | hU
  · have h₁ : ∑ B ∈ U.powerset, Forms.shuffle B (U \ B) • formField (simpleRoots s) 1
        (splitRoots B U) () = formField U (Forms.shuffle A (U \ A)) U () := by
      rw [Finset.sum_eq_single_of_mem A hA fun B hB hBA => by
        rw [formField_of_ne _ fun e => hBA ((h U B hB).1 e).2]
        exact smul_zero _, (h U A hA).2 ⟨rfl, rfl⟩]
      exact LinearMap.ext fun w => by simp [formField_self]
    exact h₁
  · rw [formField_of_ne V hU]
    exact sum_formField fun B hB e => hU ((h U B hB).1 e).1

/-- Example. For the diagonal `B → B²` the form of a simple root of either copy becomes the form of
this root. -/
theorem diff_rootLine_single (c : Fin 2 → Fin 1) (k i : Fin 2) :
    ((restrictGroup c).obj (rootLine {(k, i)})).as.diff = formField {simpleRoot 0 i} 1 := by
  have h : ∀ k i : Fin 2, ∀ U, ∀ B ∈ U.powerset, splitRoots B U = simpleRoots {(k, i)} ↔
    U = {simpleRoot 0 i} ∧ B = if k = 0 then {simpleRoot 0 i} else ∅ := by decide
  refine (diff_rootLine c {simpleRoot 0 i} _ ?_ (h k i)).trans ?_ <;> split_ifs <;> simp <;> rfl

/-- Example. The product of the forms of one simple root in both copies becomes zero. -/
theorem diff_rootLine_same (c : Fin 2 → Fin 1) (i : Fin 2) :
    ((restrictGroup c).obj (rootLine {(0, i), (1, i)})).as.diff = 0 := by
  have h : ∀ i, ∀ U : Finset (Root 3 1), ∀ A ∈ U.powerset,
    splitRoots A U ≠ simpleRoots {(0, i), (1, i)} := by decide
  exact funext fun U => funext fun z => (restrictGroup_diff_diagonal (rootLine _) c U z).trans
    (sum_formField (h i U))

/-- Example. The product of the forms of the second root in the first copy and of the first root in
the second copy gets a sign. -/
theorem diff_rootLine_swap (c : Fin 2 → Fin 1) :
    ((restrictGroup c).obj (rootLine {(0, 1), (1, 0)})).as.diff =
      formField {simpleRoot 0 0, simpleRoot 0 1} (-1) := by
  have h : (({simpleRoot 0 1} ×ˢ ({simpleRoot 0 0, simpleRoot 0 1} \ {simpleRoot 0 1} :
    Finset (Root 3 1))).filter fun p => p.2 < p.1).card = 1 := by decide
  refine (diff_rootLine c {simpleRoot 0 0, simpleRoot 0 1} {simpleRoot 0 1} (by decide)
    (by decide)).trans ?_
  rw [Forms.shuffle, h, pow_one]

/-! ### Lines -/

/-- Example. If the copies of `B` act on a line by powers of their entries, then after the
restriction each copy acts by the sum of the exponents of the copies that become this one. -/
theorem restrictGroupObj_powerLine (c : Fin ℓ → Fin ℓ') (m : Fin ℓ → ℕ) :
    (powerLine m).restrictGroupObj c = powerLine fun k => ∑ j with c j = k, m j := by
  have h : (powerLine m).rep.comp (copiesHom Unit 1 c) =
      (powerLine fun k => ∑ j with c j = k, m j).rep := MonoidHom.ext fun h =>
    congrArg (fun r : ℂ => r • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) (by
      show ∏ j, (h.2.1 (c j) : GL (Fin 1) ℂ).val 0 0 ^ m j =
        ∏ k, (h.2.1 k : GL (Fin 1) ℂ).val 0 0 ^ ∑ j with c j = k, m j
      rw [← Finset.prod_fiberwise Finset.univ c]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2])
  have h' := Forms.reindex_single_empty (fun a : Root 1 ℓ => a.moveTo (c a.copy))
    (id : Unit → Unit) fun _ => (0 : ℂ →ₗ[ℂ] ℂ)
  exact eq_of_rep_diff (powerLine fun k => ∑ j with c j = k, m j) h h' _ _ _ _ _

/-- Isomorphic factorizations have homotopy equivalent fibres. -/
theorem exists_of_iso {X Y : MixedFactorization S F}
    (e : (CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj X ≅
      (CategoryTheory.Quotient.functor _).obj Y) :
    ∃ (f : X ⟶ Y) (g : Y ⟶ X) (k : S.Point → Module.End ℂ X.carrier), ∀ z v,
      v = g.field ∅ z (f.field ∅ z v) + (X.diff ∅ z (k z v) + k z (X.diff ∅ z v)) := by
  obtain ⟨f, hf⟩ := (CategoryTheory.Quotient.functor _).map_surjective e.hom
  obtain ⟨g, hg⟩ := (CategoryTheory.Quotient.functor _).map_surjective e.inv
  have h := e.hom_inv_id
  rw [← hf, ← hg, ← Functor.map_comp] at h
  obtain ⟨k, -, hk⟩ :=
    (Quotient.functor_map_eq_iff _ _ _).1 ((CategoryTheory.Functor.map_id _ _).trans h.symm)
  refine ⟨f, g, k ∅, fun z v => ?_⟩
  have h := congrFun (congrFun (hk _ (BorelSpace.const_mem_cochains v)) ∅) z
  rw [Pi.add_apply, Pi.add_apply, act_apply_empty, total_apply_empty, act_apply_empty,
    act_apply_empty, total_apply_empty, Forms.single_apply_self, Pi.sub_apply, Pi.sub_apply,
    LinearMap.sub_apply, id_field_empty, comp_field_empty] at h
  rw [← h, add_sub_cancel]

/-- The line over a point on which the copy `k` of `B` acts by its entry, up to homotopy. -/
abbrev copyLine (k : Fin 2) : LargeHomotopyCategory (split := false) (borelPoint 1 2) fun _ => 0 :=
  (CategoryTheory.Quotient.functor _).obj (powerLine (Pi.single k 1))

/-- Example. The lines of the two copies are not isomorphic. -/
theorem not_iso_copyLine : ¬ Nonempty (copyLine 0 ≅ copyLine 1) := by
  rintro ⟨e⟩
  obtain ⟨f, g, k, h⟩ := exists_of_iso e
  let s : StrongGroup Unit 1 2 := (1, ![fun _ => Units.mk0 2 two_ne_zero, 1], 1)
  have hs (j : Fin 2) (v : (powerLine (ℓ := 2) (Pi.single j 1)).carrier) :
      (powerLine (Pi.single j 1)).rep (strongIncl Unit 1 2 s) v =
        (if j = 0 then 2 else 1 : ℂ) • v := by
    refine congrArg (fun r : ℂ => r • v) ?_
    fin_cases j <;> simp [powerWeight, Fin.prod_univ_two, s, strongIncl]
  have hf (v : (powerLine (ℓ := 2) (Pi.single 0 1)).carrier) : f.field ∅ () v = 0 := by
    have h := f.homogeneous.equivariant s ∅ () v
    rw [hs, hs, map_smul, monomialWeight_empty] at h
    have h : (2 : ℂ) • f.field ∅ () v = f.field ∅ () v := by simpa using! h
    rwa [two_smul, add_eq_left] at h
  have h₀ (v : (powerLine (ℓ := 2) (Pi.single 0 1)).carrier) :
      (powerLine (Pi.single 0 1)).diff ∅ () v = 0 :=
    LinearMap.congr_fun (congrFun (Forms.single_apply_self (I := Root 1 2) ∅
      fun _ : Unit => (0 : ℂ →ₗ[ℂ] ℂ)) ()) v
  let v : (powerLine (ℓ := 2) (Pi.single 0 1)).carrier := (1 : ℂ)
  have h := h () v
  rw [hf, h₀, h₀, map_zero, map_zero, add_zero, add_zero] at h
  exact one_ne_zero (α := ℂ) h

/-- Example. For the diagonal `B → B²` they become the same line. -/
theorem restrictGroup_copyLine (c : Fin 2 → Fin 1) :
    (restrictGroup c).obj (copyLine 0) = (restrictGroup c).obj (copyLine 1) := by
  refine congrArg (CategoryTheory.Quotient.functor _).obj
    ((restrictGroupObj_powerLine c _).trans (Eq.trans ?_ (restrictGroupObj_powerLine c _).symm))
  congr 1
  funext k
  simp [Subsingleton.elim (c _) k]

/-! ### A factorization that is equivariant for the diagonal alone -/

/-- A factorization is exact at a point if its differential there has no homology. -/
def IsExactAt (X : MixedFactorization S F) (z : S.Point) : Prop :=
  ∀ v, X.diff ∅ z v = 0 → ∃ u, X.diff ∅ z u = v

theorem isExactAt_of_iso {X Y : MixedFactorization S F}
    (e : (CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).obj X ≅
      (CategoryTheory.Quotient.functor _).obj Y) {z : S.Point} (h : IsExactAt Y z) :
    IsExactAt X z := by
  obtain ⟨f, g, k, hk⟩ := exists_of_iso e
  intro v hv
  have hf := field_diff_empty f (const_mem_regularMaps v) z
  rw [hv, map_zero] at hf
  obtain ⟨u, hu⟩ := h _ hf.symm
  refine ⟨g.field ∅ z u + k z v, ?_⟩
  have hg := field_diff_empty g (const_mem_regularMaps u) z
  rw [map_add, ← hg, hu]
  conv_rhs => rw [hk z v, hv, map_zero, add_zero]

theorem isExactAt_smul {X : MixedFactorization S F} (s : StrongGroup G n ℓ) {z : S.Point}
    (h : IsExactAt X (strongIncl G n ℓ s • z)) : IsExactAt X z := by
  have e (v : X.carrier) : X.diff ∅ (strongIncl G n ℓ s • z) (X.rep (strongIncl G n ℓ s) v) =
      X.rep (strongIncl G n ℓ s) ((s.2.2.2 : ℂ) • X.diff ∅ z v) := by
    have h := X.homogeneous.equivariant s ∅ z v
    simpa using h
  intro v hv
  obtain ⟨u, hu⟩ := h (X.rep (strongIncl G n ℓ s) v) (by rw [e, hv, smul_zero, map_zero])
  refine ⟨(s.2.2.2 : ℂ) • X.rep (strongIncl G n ℓ s)⁻¹ u, ?_⟩
  have h := e (X.rep (strongIncl G n ℓ s)⁻¹ u)
  rw [Representation.self_inv_apply, hu] at h
  rw [map_smul, ← Representation.inv_self_apply X.rep (strongIncl G n ℓ s) v, h,
    Representation.inv_self_apply]

/-- The determinant of `g₁⁻¹ g₂`. -/
def ratio (z : ConfigPoint 1 2) : ℂˣ :=
  (GeneralLinearGroup.det (z.g 0))⁻¹ * GeneralLinearGroup.det (z.g 1)

theorem ratio_smul (c : Fin 2 → Fin 1) (h : EquivGroup (GL (Fin 1) ℂ) 1 1) (z : ConfigPoint 1 2) :
    ratio (copiesHom (GL (Fin 1) ℂ) 1 c h • z) = ratio z := by
  simp only [ratio, smul_g, copiesHom, MonoidHom.coe_mk, OneHom.coe_mk, Function.comp_apply,
    Subsingleton.elim (c _) 0, map_mul, map_inv]
  rw [← div_eq_inv_mul, mul_div_mul_right_eq_div, mul_div_mul_left_eq_div, div_eq_inv_mul]

theorem ratio_mem : (fun z => (ratio z : ℂ)) ∈ configRing 1 2 := by
  have h := mul_mem (detInv_mem_configRing (n := 1) (ℓ := 2) 0)
    (matrixDet_mem (g_mem_configRing (n := 1) (ℓ := 2) 1))
  convert h using 1
  funext z
  simp [ratio]

/-- The Koszul complex of `det (g₁⁻¹ g₂) - 1` on `𝒳_2`, for one strand. -/
def diagonalKoszul (c : Fin 2 → Fin 1) :
    MixedFactorization ((configurationSpace 1 2).restrictGroup c) (potential 1) :=
  EquivariantFactorization.ofStrict (W := ℂ × ℂ) _ _
    { toFun := fun h => LinearMap.prodMap LinearMap.id ((h.2.2.2 : ℂ) • LinearMap.id)
      map_one' := by ext <;> simp
      map_mul' := fun g h => by ext <;> simp }
    (fun w => by
      have h : (fun h : EquivGroup (GL (Fin 1) ℂ) 1 1 => (h.2.2.2 : ℂ)) ∈
          equivGroupRing (LinearAlgebraicGroup.regularFunctions (Fin 1) ℂ) 1 1 :=
        Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      convert add_mem (const_mem_regularMaps ((w.1, 0) : ℂ × ℂ))
        (smul_vec_mem_regularMaps h ((0, w.2) : ℂ × ℂ)) using 1
      funext h
      simp)
    (LinearMap.prodMap LinearMap.id (-LinearMap.id)) (fun w => by simp) (fun h w => by simp)
    (fun z => (((ratio z : ℂ) - 1) • LinearMap.snd ℂ ℂ ℂ).prod 0)
    (fun w => by
      have h : (fun z : ConfigPoint 1 2 => (((ratio z : ℂ) - 1) * w.2, (0 : ℂ))) =
          fun z => ((ratio z : ℂ) - 1) • ((w.2, 0) : ℂ × ℂ) := by simp
      exact h ▸ smul_vec_mem_regularMaps (sub_mem ratio_mem (one_mem _)) _)
    (fun z w => by simp)
    (fun s (z : ConfigPoint 1 2) w => Prod.ext
      ((congrArg (fun r : ℂˣ => ((r : ℂ) - 1) * ((s.2.2.2 : ℂ) * w.2))
        (ratio_smul c (strongIncl _ 1 1 s) z)).trans (mul_left_comm _ _ _)) (by simp))
    (fun a => absurd a.row_lt_col (by simp [Subsingleton.elim a.row a.col]))
    (fun z w => by
      have h (k : Fin 2) : (z : ConfigPoint 1 2).Y k = 0 :=
        Matrix.ext fun i j => z.Y_strict k i j (Subsingleton.elim j i).le
      simp [potential, h])

theorem diff_diagonalKoszul (c : Fin 2 → Fin 1) (z : ConfigPoint 1 2) (v : ℂ × ℂ) :
    (diagonalKoszul c).diff ∅ z v = (((ratio z : ℂ) - 1) * v.2, (0 : ℂ)) :=
  LinearMap.congr_fun (congrFun (Forms.single_apply_self ∅ fun z : ConfigPoint 1 2 =>
    (((ratio z : ℂ) - 1) • LinearMap.snd ℂ ℂ ℂ).prod 0) z) v

theorem isExactAt_diagonalKoszul (c : Fin 2 → Fin 1) (z : ConfigPoint 1 2) :
    IsExactAt (diagonalKoszul c) z ↔ ratio z ≠ 1 := by
  have h := diff_diagonalKoszul c z
  refine ⟨fun h' e => ?_, fun e v hv => ?_⟩
  · obtain ⟨u, hu⟩ := h' (1, 0) ((h _).trans (Prod.ext (mul_zero _) rfl))
    have hu := congrArg Prod.fst ((h u).symm.trans hu)
    simp [e] at hu
  · have e : (ratio z : ℂ) - 1 ≠ 0 := sub_ne_zero.2 fun h => e (Units.ext h)
    have hv : v.2 = 0 :=
      (mul_eq_zero.1 (congrArg Prod.fst ((h v).symm.trans hv))).resolve_left e
    exact ⟨(0, ((ratio z : ℂ) - 1)⁻¹ * v.1),
      (h _).trans (Prod.ext (mul_inv_cancel_left₀ e _) hv.symm)⟩

/-- Example. It is not isomorphic to the restriction of a factorization on which both copies of `B`
act. -/
theorem not_iso_diagonalKoszul (c : Fin 2 → Fin 1)
    (Y : LargeHomotopyCategory (configurationSpace 1 2) (potential 1) (split := false)) :
    ¬ Nonempty ((restrictGroup c).obj Y ≅
      (CategoryTheory.Quotient.functor _).obj (diagonalKoszul c)) := by
  rintro ⟨e⟩
  have h (z : ConfigPoint 1 2) : IsExactAt Y.as z ↔ ratio z ≠ 1 := by
    rw [← isExactAt_diagonalKoszul c]
    have h' : IsExactAt (Y.as.restrictGroupObj c) z ↔ IsExactAt Y.as z :=
      Iff.of_eq (congrArg (fun d : Module.End ℂ Y.as.carrier => ∀ v, d v = 0 → ∃ u, d u = v)
        (diff_empty Y.as c z))
    exact h'.symm.trans ⟨isExactAt_of_iso e.symm, isExactAt_of_iso e⟩
  let s : StrongGroup (GL (Fin 1) ℂ) 1 2 := (1, ![1, fun _ => Units.mk0 2 two_ne_zero], 1)
  let z : ConfigPoint 1 2 := ⟨0, 1, 0, fun _ _ _ _ => rfl⟩
  refine (h z).1 (isExactAt_smul s ((h (strongIncl _ 1 2 s • z)).2 fun h => ?_))
    (by simp [ratio, z])
  have h := congrArg (fun r : ℂˣ => (r : ℂ)) h
  simp [ratio, s, z, smul_g, strongIncl] at h

end MatrixFactorization.RestrictionSanity

end
