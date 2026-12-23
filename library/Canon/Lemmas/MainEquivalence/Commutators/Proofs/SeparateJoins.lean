import Canon.Lemmas.MainEquivalence.Commutators.Proofs.ReversedReadings
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.TripleMaps
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.ValuedColours

/-!
# Joins of colours where the labels are apart

Two representations over one label each are joined in two orders.  Both joins give the same sheaf
over two labels, and they agree where the labels are apart, since the readings of representations do
not see the orders of operations.  So the two maps of joins that a map of Hecke colours gives agree
there as well.

## Main results

* `SatakeTheory.MainEquivalence.SheafPair.total_join_comp`: the two joins.
* `SatakeTheory.MainEquivalence.SheafPair.comp_eq_comp_of_isMap`: the two maps of joins.
-/

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement InfinityCat InfinityCat.Operators LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor FactorisationOperad
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (Labels wholeObj)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- The join of two colours in the other order. -/
theorem reverseHom_joinPair {r s n : ℕ} {φ : Fin (r + 1) → Fin (n + 1)}
    {ψ : Fin (s + 1) → Fin (n + 1)} (h : AreJointlySurjective φ ψ) :
    reverseHom (joinPair.{w} h (Equiv.swap 0 1)) = joinPair h (Equiv.refl _) := by
  have key : ∀ a a' : Fin 2, (Equiv.swap 0 1 a').val < (Equiv.swap 0 1 a).val ↔ a.val < a'.val := by
    decide
  exact Hom.ext_of rfl (fun _ _ _ _ _ => rfl) fun _ _ a a' =>
    ⟨fun ⟨h, h', e⟩ => ⟨h', h, (key a a').1 e⟩, fun ⟨h, h', e⟩ => ⟨h', h, (key a a').2 e⟩⟩

/-- The order of two colours with one label each is forgotten where their labels are apart. -/
theorem reverseHom_joinPair_separateLabels {φ ψ : Fin 1 → Fin 2} (h : AreJointlySurjective φ ψ)
    (o : Equiv.Perm (Fin 2)) : reverseHom (joinPair.{w} h o ≫ separateLabels 1) =
      joinPair h o ≫ separateLabels 1 := by
  refine reverseOrders_map_eq _ ?_
  rintro b (j : Fin 2) (a : Fin 2) (a' : Fin 2) ⟨ha, ha', h'⟩
  have hne : φ 0 ≠ ψ 0 := fun e => by
    obtain ⟨x, hx⟩ : ∃ x, x ≠ φ 0 := exists_ne _
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := h x
    · exact hx (congrArg φ (Subsingleton.elim _ _))
    · exact hx ((congrArg ψ (Subsingleton.elim _ _)).trans e.symm)
  have key (a : Fin 2) (ha : Meets (joinPair.{w} h o ≫ separateLabels 1).index
      (Hom.label (joinPair.{w} h o ≫ separateLabels 1)) b j a) : ![φ 0, ψ 0] a = j := by
    obtain ⟨-, _, _, _, i, hi⟩ := (meets_comp_iff _ _).1 ha
    match a, i, hi with
    | 0, i, hi => exact (congrArg φ (Subsingleton.elim (α := Fin 1) _ _)).trans hi
    | 1, i, hi => exact (congrArg ψ (Subsingleton.elim (α := Fin 1) _ _)).trans hi
  have e : a = a' := by
    have h₁ := (key a ha).trans (key a' ha').symm
    match a, a', h₁ with
    | 0, 0, _ => rfl
    | 1, 1, _ => rfl
    | 0, 1, h₁ => exact absurd h₁ hne
    | 1, 0, h₁ => exact absurd h₁.symm hne
  obtain ⟨_, _, _, _, _, _, _, _, h'⟩ | ⟨_, _, _, _, h'⟩ := h'
  · exact absurd h' (e ▸ lt_irrefl _)
  · exact h'

/-- Two maps of joins agree after an operation that does not tell the joins apart. -/
theorem comp_eq_comp_of_joins {𝒳 : Type*} [Category* 𝒳] {Q : 𝒳 ⥤ FactorisationOperad.{w}}
    {Y Z Z' : FactorisationOperad.{w}} {r : Y ⟶ Z} {s : Z ⟶ Z'} {T T' O O' z z' : 𝒳} {t : T ⟶ T'}
    {a a' : T ⟶ O} {b b' : T' ⟶ O'} {v : O ⟶ z} {v' : O' ⟶ z'} {f g : O ⟶ O'}
    (hf : Q.IsHomLift (𝟙 Z) f) (hg : Q.IsHomLift (𝟙 Z) g) (ha : Q.IsStronglyCocartesian r a)
    (hv : Q.IsStronglyCocartesian s v) (hv' : Q.IsHomLift s v') (e : a ≫ f = t ≫ b)
    (e' : a' ≫ g = t ≫ b') (h : a ≫ v = a' ≫ v) (h' : b ≫ v' = b' ≫ v') : f ≫ v' = g ≫ v' := by
  have hs := (Category.id_comp s).trans (Category.comp_id s).symm
  obtain ⟨f', hf', ef⟩ := exists_fac hv (isHomLift_comp hf hv' rfl) hs
  obtain ⟨g', hg', eg⟩ := exists_fac hv (isHomLift_comp hg hv' rfl) hs
  rw [← ef, ← eg, eq_of_fac (isStronglyCocartesian_comp ha hv rfl) hf' hg' (by
    rw [Category.assoc, ef, reassoc_of% e, h', ← reassoc_of% e', ← eg, h, Category.assoc])]

section Values

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

variable (X W) in
/-- Pullback along the values at the labels keeps the values of operations. -/
theorem keepsOperations_pullFromValues : KeepsOperations
    (indexFunctor (sheafFamily.proj (valuedTuples.toOperation X W) (valuedTuples.toAlgebras X W)))
    (indexFunctor (representationFamily.proj X W)) (mapHo (pullFromValues X W)) :=
  ⟨pullFromValues_comp_indexFunctor X W, fun _ _ f x => keepsAt_pullFromValues X W f x⟩

variable [SSet.Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {A V : ColoursQCoh hm (spreadPrestack X W (Labels.{u} 0))} {φ ψ : Fin 1 → Fin 2}
  (h : AreJointlySurjective φ ψ)

private theorem comp_eq_comp_of_map {𝒳 𝒴 : Type*} [Category* 𝒳] [Category* 𝒴] {G : 𝒳 ⥤ 𝒴}
    {T J J' : 𝒳} {f f' : T ⟶ J} {ρ : J ⟶ J'} {o z : 𝒴} {θ : G.obj J ⟶ o} {a a' : G.obj T ⟶ o}
    {v : o ⟶ z} {χ : G.obj J' ⟶ z} (h : G.map f ≫ θ = a) (h' : G.map f' ≫ θ = a')
    (e : f ≫ ρ = f' ≫ ρ) (hχ : G.map ρ ≫ χ = θ ≫ v) : a ≫ v = a' ≫ v := by
  rw [← h, ← h', Category.assoc, Category.assoc, ← hχ, ← G.map_comp_assoc, e, G.map_comp_assoc]

/-- The two joins of a tuple that is pulled back agree where the labels are apart. -/
theorem total_join_comp_of_values
    {T : ((SSet.truncation 2).obj (sheafFamily (valuedTuples.toOperation X W)
      (valuedTuples.toAlgebras X W))).HomotopyCategory}
    {p : (mapHo (pullFromValues X W)).obj T ⟶ ((representationReading X W hm).colour 0).obj A}
    {q : (mapHo (pullFromValues X W)).obj T ⟶ ((representationReading X W hm).colour 0).obj V}
    (hp : (indexFunctor (representationFamily.proj X W)).IsStronglyCocartesian
      (positionMap (pairColours 0 0) (0 : Fin 2)) p)
    (hq : (indexFunctor (representationFamily.proj X W)).IsStronglyCocartesian
      (positionMap (pairColours 0 0) (1 : Fin 2)) q) {z}
    {v : ((representationReading X W hm).colour 1).obj
      ((sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A) ⟶ z}
    (hv : (indexFunctor (representationFamily.proj X W)).IsHomLift (separateLabels 1) v) :
    ((SheafPair.mk (R := representationReading X W hm) _ p q hp hq).join h
        (Equiv.swap 0 1)).total ≫ v =
      ((SheafPair.mk (R := representationReading X W hm) _ p q hp hq).join h
        (Equiv.refl _)).total ≫ v := by
  let F := SheafPair.mk (R := representationReading X W hm) _ p q hp hq
  let G := mapHo (pullFromValues X W)
  let τ := valuedReversal X W
  have hG := keepsOperations_pullFromValues X W
  have hV := hasTuples_valuedSheaves X W
  have hT := (Functor.congr_obj hG.comp_eq T).symm.trans F.obj_tuple
  obtain ⟨J, f, hf⟩ := hV.hasImages (joinPair h (Equiv.swap 0 1)) T hT
  have hJ := IsHomLift.codomain_eq (indexFunctor (sheafFamily.proj (valuedTuples.toOperation X W)
    (valuedTuples.toAlgebras X W))) (joinPair h (Equiv.swap 0 1)) f
  obtain ⟨J', ρ, hρ⟩ := hV.hasImages (separateLabels 1) J hJ
  have e : τ.map f ≫ ρ = f ≫ ρ := by
    have hs : reverseHom (separateLabels.{u + 1} 1) = separateLabels 1 :=
      reverseOrders_map_eq _ fun _ _ _ _ h => h
    rw [← τ.map_eq_of_isHomLift (isHomLift_comp hf.toIsHomLift hρ.toIsHomLift rfl)
      (reverseHom_joinPair_separateLabels h (Equiv.swap 0 1)), τ.map_comp,
      τ.map_eq_of_isHomLift hρ.toIsHomLift hs]
  obtain ⟨θ, hθ, eθ⟩ := exists_fac (hG.keepsAt _ _ _ hf)
    (F.isStronglyCocartesian_join h (Equiv.swap 0 1)).toIsHomLift (Category.comp_id _).symm
  let x : BaseChange (CommonLabels.forget (Fin 2)) (indexFunctor (sheafFamily.proj
    (valuedTuples.toOperation X W) (valuedTuples.toAlgebras X W))) := ⟨pairLabels φ ψ, T, hT⟩
  let y : BaseChange (CommonLabels.forget (Fin 2)) (indexFunctor (sheafFamily.proj
    (valuedTuples.toOperation X W) (valuedTuples.toAlgebras X W))) :=
      ⟨CommonLabels.whole 1, J, hJ⟩
  let f' : x ⟶ y := ⟨pairedJoin h (Equiv.swap 0 1), f, hf.toIsHomLift⟩
  let t : (pullChange X W 1).obj y ⟶ ((representationReading X W hm).point 1).obj
    ((sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A) := ⟨𝟙 (CommonLabels.whole 1), θ, hθ⟩
  have h₁ : (pullChange X W 1).map f' ≫ t = F.join h (Equiv.swap 0 1) :=
    BaseChange.Hom.ext ((Category.comp_id _).trans (F.base_join h _).symm) eθ
  have h₂ : (pullChange X W 1).map ((reverseChange τ (Fin 2)).map f') ≫ t =
      F.join h (Equiv.refl _) := by
    refine (F.existsUnique_join h (Equiv.refl _)).unique ⟨?_, ?_⟩
      ⟨F.base_join h _, F.ofHom_join h _⟩
    · exact (Category.comp_id _).trans (Subtype.ext (reverseHom_joinPair h))
    · exact (SheafOp.ofHom_comp _ _ t).trans ((congrArg (fun g => OpTo.comp g (SheafOp.ofHom _ t))
        (read_reverseChange f')).trans ((SheafOp.ofHom_comp _ _ t).symm.trans
          ((congrArg (SheafOp.ofHom _) h₁).trans (F.ofHom_join h _))))
  obtain ⟨χ, hχ, eχ⟩ := exists_fac (hG.keepsAt _ _ _ hρ) (isHomLift_comp hθ hv rfl)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
  exact comp_eq_comp_of_map eθ (congrArg BaseChange.Hom.total h₂) e.symm eχ

variable [IsSeparated X.hom] (hW : IsDerivedStack W.obj)

include hW in
/-- **The two joins of a pair of representations** over one label each agree where the labels are
apart. -/
theorem SheafPair.total_join_comp (E : SheafPair (representationReading X W hm) A V) {z}
    {v : ((representationReading X W hm).colour 1).obj
      ((sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A) ⟶ z}
    (hv : (indexFunctor (representationFamily.proj X W)).IsHomLift (separateLabels 1) v) :
    (E.join h (Equiv.swap 0 1)).total ≫ v = (E.join h (Equiv.refl _)).total ≫ v := by
  let R := representationReading X W hm
  have hG := keepsOperations_pullFromValues X W
  obtain ⟨a, i, hi⟩ := exists_pullFromValues_iso X hW ⟨(R.colour 0).obj A,
    ((R.point 0).obj A).obj_total⟩
  obtain ⟨b, j, hj⟩ := exists_pullFromValues_iso X hW ⟨(R.colour 0).obj V,
    ((R.point 0).obj V).obj_total⟩
  obtain ⟨T, π, -, hπ⟩ := (hasTuples_valuedSheaves X W).exists_tuple (pairColours 0 0)
    (fun c : Fin 2 => match c with
      | 0 => a.1
      | 1 => b.1) fun c : Fin 2 => match c with
      | 0 => a.2
      | 1 => b.2
  have hp := (hG.keepsAt _ _ _ (hπ (0 : Fin 2))).comp_right_id
    (.of_isIso _ (𝟙 (wholeObj.{u} 0)) i.hom)
  have hq := (hG.keepsAt _ _ _ (hπ (1 : Fin 2))).comp_right_id
    (.of_isIso _ (𝟙 (wholeObj.{u} 0)) j.hom)
  let F : SheafPair R A V := ⟨_, _, _, hp, hq⟩
  obtain ⟨t, -, -, -, ht⟩ := E.exists_map (hasTuples_representationFamily X W) F (𝟙 A) (𝟙 V)
  have h₁ : (sheafRelabel ψ).map (𝟙 V) ⊗ₘ (sheafRelabel φ).map (𝟙 A) = 𝟙 _ := by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, id_tensorHom_id]
  have key (o : Equiv.Perm (Fin 2)) : (E.join h o).total = t ≫ (F.join h o).total :=
    ((ht h o).trans ((congrArg (_ ≫ (R.colour 1).map ·) h₁).trans
      ((congrArg (_ ≫ ·) ((R.colour 1).map_id _)).trans (Category.comp_id _)))).symm
  exact (congrArg (· ≫ v) (key _)).trans ((Category.assoc _ _ _).trans
    ((congrArg (t ≫ ·) (total_join_comp_of_values h hp hq hv)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ v) (key _)).symm)))

variable {𝒳 : Type*} [Category* 𝒳] {Q : 𝒳 ⥤ FactorisationOperad.{u + 1}}
  {Φ : ((SSet.truncation 2).obj (representationFamily X W)).HomotopyCategory ⥤ 𝒳}
  (hΦ : KeepsOperations (indexFunctor (representationFamily.proj X W)) Q Φ)
  {A' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} 0))}

include hW in
/-- **The two maps of joins of a map of images agree where the labels are apart.** -/
theorem SheafPair.comp_eq_comp_of_isMap (hQ : HasTuples Q)
    {E : SheafPair (representationReading X W hm) A V}
    {E' : SheafPair (representationReading X W hm) A' V}
    {κ : (colourImage (representationReading X W hm) hΦ 0).obj A ⟶
      (colourImage (representationReading X W hm) hΦ 0).obj A'} {f g}
    (hf : (E.image hΦ h (Equiv.swap 0 1)).IsMap (E'.image hΦ h (Equiv.swap 0 1)) κ f)
    (hg : (E.image hΦ h (Equiv.refl _)).IsMap (E'.image hΦ h (Equiv.refl _)) κ g) {z : 𝒳}
    {u : ((colourImage (representationReading X W hm) hΦ 1).obj
      ((sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A')).1 ⟶ z}
    (hu : Q.IsStronglyCocartesian (separateLabels 1) u) : f.1 ≫ u = g.1 ≫ u := by
  let R := representationReading X W hm
  have hP : HasImages (indexFunctor (representationFamily.proj X W)) :=
    (hasTuples_representationFamily X W).hasImages
  obtain ⟨t, ht, e⟩ := hf
  obtain ⟨t', ht', e'⟩ := hg
  obtain rfl := ((E.image hΦ h (Equiv.swap 0 1)).existsUnique_isTupleMap hQ
    (E'.image hΦ h (Equiv.swap 0 1)) κ).unique ht ht'
  obtain ⟨z₀, v, hv⟩ := hP (separateLabels 1) _
    ((R.point 1).obj ((sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A)).obj_total
  obtain ⟨z₁, v', hv'⟩ := hP (separateLabels 1) _
    ((R.point 1).obj ((sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A')).obj_total
  have hw' := hΦ.keepsAt _ _ _ hv'
  obtain ⟨i, hi, rfl⟩ := exists_fac hw' hu.toIsHomLift (Category.comp_id _).symm
  have key : f.1 ≫ Φ.map v' = g.1 ≫ Φ.map v' := comp_eq_comp_of_joins f.2 g.2
    (SheafPair.image hΦ E h (Equiv.swap 0 1)).isStronglyCocartesian_arrow
    (hΦ.keepsAt _ _ _ hv) hw'.toIsHomLift e e'
    ((Φ.map_comp _ _).symm.trans ((congrArg Φ.map
      (E.total_join_comp h hW hv.toIsHomLift)).trans (Φ.map_comp _ _)))
    ((Φ.map_comp _ _).symm.trans ((congrArg Φ.map
      (E'.total_join_comp h hW hv'.toIsHomLift)).trans (Φ.map_comp _ _)))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ i) key).trans (Category.assoc _ _ _))

end Values

end SatakeTheory.MainEquivalence
