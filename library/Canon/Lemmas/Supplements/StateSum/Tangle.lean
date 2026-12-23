/-
The values of coloured framed tangles in the category of finite matrices.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.RelationModel
import Canon.Lemmas.Tangle.Coloured.ValueRules

/-!
# Tangles in the category of finite matrices

The finite complex matrices, with the exchange of factors as braiding and the trivial twist, form
a ribbon category.  An index of the object of a coloured word is a choice of an index for every
letter.  The value of a coloured class of framed tangles without closed components has the entry
`1` at two such choices when the two ends of every string have the same index, and `0` otherwise.

## Main definitions

* `Supplements.StateSum.labels`: the indices of the letters of a coloured word.

## Main results

* `Supplements.StateSum.hasValue_apply`: the entries of the value of a tangle.
-/

open CategoryTheory MonoidalCategory Autonomous SLnSkein
open DefectTQFT.RelationModel TangleB TangleB.RibbonCat

noncomputable section

namespace Supplements.StateSum

attribute [local instance] braided rightRigid

/-- A colour with one of its indices. -/
abbrev Label : Type 1 := Σ X : HMat, X.ι

/-- An index of the object of a letter, as an index of its colour. -/
def letterLabel : (x : HMat × Bool) → (signedObj x).ι → Label
  | (X, true), i => ⟨X, i⟩
  | (X, false), i => ⟨X, i⟩

/-- The index of the object of a letter that is an index of its colour. -/
def letterIndex (X : HMat) : (s : Bool) → X.ι → (signedObj (X, s)).ι
  | true, i => i
  | false, i => i

theorem letterLabel_letterIndex (X : HMat) (s : Bool) (i : X.ι) :
    letterLabel (X, s) (letterIndex X s i) = ⟨X, i⟩ := by
  cases s <;> rfl

theorem letterLabel_fst (x : HMat × Bool) (i : (signedObj x).ι) : (letterLabel x i).1 = x.1 := by
  obtain ⟨X, _ | _⟩ := x <;> rfl

theorem letterLabel_injective (x : HMat × Bool) : Function.Injective (letterLabel x) := by
  obtain ⟨X, _ | _⟩ := x <;> exact fun i j h => eq_of_heq (Sigma.mk.inj h).2

/-- The indices of the letters that an index of the object of a coloured word consists of. -/
def labels : (w : List (HMat × Bool)) → (listObj signedObj w).ι → List Label
  | [], _ => []
  | x :: w, i => letterLabel x i.1 :: labels w i.2

theorem map_fst_labels : ∀ (w : List (HMat × Bool)) (i : (listObj signedObj w).ι),
    (labels w i).map Sigma.fst = w.map Prod.fst
  | [], _ => rfl
  | x :: w, i => congrArg₂ List.cons (letterLabel_fst x i.1) (map_fst_labels w i.2)

theorem length_labels (w : List (HMat × Bool)) (i : (listObj signedObj w).ι) :
    (labels w i).length = w.length := by
  simpa using congrArg List.length (map_fst_labels w i)

theorem labels_injective : ∀ w : List (HMat × Bool), Function.Injective (labels w)
  | [], _, _, _ => rfl
  | x :: w, _, _, h => Prod.ext (letterLabel_injective x (List.cons.inj h).1)
      (labels_injective w (List.cons.inj h).2)

/-- Two letters of a colour with opposite signs. -/
theorem letter_eq_iff (X : HMat) : ∀ (s : Bool) (q : (signedObj (X, s) ⊗ signedObj (X, !s)).ι),
    letterLabel (X, s) q.1 = letterLabel (X, !s) q.2 ↔
      (show X.ι × X.ι by cases s <;> exact q).1 = (show X.ι × X.ι by cases s <;> exact q).2
  | true, _ => (letterLabel_injective (X, true)).eq_iff
  | false, _ => (letterLabel_injective (X, true)).eq_iff

theorem exists_labels_eq : ∀ (w : List (HMat × Bool)) {α : List Label},
    α.map Sigma.fst = w.map Prod.fst → ∃ i, labels w i = α
  | [], [], _ => ⟨PUnit.unit, rfl⟩
  | (X, s) :: w, ⟨Y, a⟩ :: α, h => by
    obtain rfl : Y = X := (List.cons.inj h).1
    obtain ⟨i, hi⟩ := exists_labels_eq w (List.cons.inj h).2
    exact ⟨(letterIndex Y s a, i), congrArg₂ List.cons (letterLabel_letterIndex Y s a) hi⟩

/-- The indices of the two parts of a coloured word that an index of its object consists of. -/
def split : (v w : List (HMat × Bool)) → (listObj signedObj (v ++ w)).ι →
    (listObj signedObj v ⊗ listObj signedObj w).ι
  | [], _, i => (PUnit.unit, i)
  | _ :: v, w, i => ((i.1, (split v w i.2).1), (split v w i.2).2)

theorem labels_append : ∀ (v w : List (HMat × Bool)) (i : (listObj signedObj (v ++ w)).ι),
    labels (v ++ w) i = labels v (split v w i).1 ++ labels w (split v w i).2
  | [], _, _ => rfl
  | _ :: v, w, i => congrArg (List.cons _) (labels_append v w i.2)

theorem appIso_hom_eq : ∀ v w : List (HMat × Bool),
    (appIso signedObj v w).hom = RMat.perm (split v w)
  | [], w => rfl
  | x :: v, w => by
    rw [appIso_cons_hom, appIso_hom_eq v w, RMat.whiskerLeft_def, RMat.associator_inv,
      ← RMat.perm_id, RMat.kron_perm, RMat.perm_comp]
    rfl

/-- The entries of a morphism after the inverse of the matrix of a map. -/
theorem comp_inv_apply {A B X : HMat} (φ : A ≅ B) {e : A.ι → B.ι} (he : φ.hom = RMat.perm e)
    (f : X ⟶ B) (x : X.ι) (a : A.ι) : (f ≫ φ.inv) x a = f x (e a) := by
  have hinj : ∀ a a', e a = e a' → a = a' := fun a a' h => by
    by_contra hne
    have h1 : ∀ b c, φ.inv (e b) c = if b = c then 1 else 0 := fun b c => by
      rw [← RMat.perm_comp_apply e φ.inv, ← he, φ.hom_inv_id, RMat.id_apply]
    have h2 := h1 a a'
    rw [h, h1, if_pos rfl, if_neg hne] at h2
    exact one_ne_zero h2
  have h : f = (f ≫ φ.inv) ≫ RMat.perm e := by
    rw [← he, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  conv_rhs => rw [h, RMat.comp_apply]
  rw [Finset.sum_eq_single a (fun b _ hb => ?_) fun ha => absurd (Finset.mem_univ _) ha]
  · simp [RMat.perm]
  · simp [RMat.perm, mt (hinj b a) hb]

theorem exists_pair_iff {x y x' y' : Label} :
    (∃ z t, [x, y] = [z, t] ∧ [x', y'] = [t, z]) ↔ x' = y ∧ y' = x := by
  simp only [List.cons.injEq, and_true]
  exact ⟨fun ⟨_, _, ⟨h1, h2⟩, h3, h4⟩ => ⟨h3.trans h2.symm, h4.trans h1.symm⟩,
    fun ⟨h1, h2⟩ => ⟨x, y, ⟨rfl, rfl⟩, h1, h2⟩⟩

theorem exists_twice_iff {x y : Label} : (∃ z, [x, y] = [z, z]) ↔ x = y := by
  simp only [List.cons.injEq, and_true]
  exact ⟨fun ⟨_, h1, h2⟩ => h1.trans h2.symm, fun h => ⟨y, h, rfl⟩⟩

open Classical in
/-- A crossing exchanges the indices of two letters. -/
theorem crossing_apply (p s t : Bool) (X Y : HMat) (i : (listObj signedObj [(X, s), (Y, t)]).ι)
    (j : (listObj signedObj [(Y, t), (X, s)]).ι) {c : signedObj (X, s) ⊗ signedObj (Y, t) ⟶
      signedObj (Y, t) ⊗ signedObj (X, s)} (hc : c = RMat.perm Prod.swap) :
    (signedObj (X, s) ◁ (ρ_ (signedObj (Y, t))).hom ≫ c ≫
      signedObj (Y, t) ◁ (ρ_ (signedObj (X, s))).inv) i j =
      if (FramedHom.crossing p s t).Admits (labels [(X, s), (Y, t)] i)
        (labels [(Y, t), (X, s)] j) then 1 else 0 := by
  rw [hc, RMat.whiskerLeft_def, RMat.whiskerLeft_def, RMat.rightUnitor_hom, RMat.rightUnitor_inv,
    ← RMat.perm_id, ← RMat.perm_id, RMat.kron_perm, RMat.kron_perm, RMat.perm_comp, RMat.perm_comp]
  refine if_congr (Iff.trans ?_ ((FramedHom.isClassOf_mk _ _).admits_iff.trans
    ((TangleB.admits_crossing_iff p (!s) (!t)).trans exists_pair_iff)).symm) rfl rfl
  exact ⟨fun h => ⟨congrArg (fun j => letterLabel _ j.1) h.symm,
      congrArg (fun j => letterLabel _ j.2.1) h.symm⟩,
    fun h => Prod.ext (letterLabel_injective _ h.1.symm)
      (Prod.ext (letterLabel_injective _ h.2.symm) rfl)⟩

theorem twistedPairing_coevaluation (X : HMat) :
    (TensorCat.twistedPairing (Iso.refl (𝟭 HMat)) X).coevaluation' = cup X := by
  change (cup X ≫ RMat.perm (X := X ⊗ X) (Y := X ⊗ X) Prod.swap) ≫ X ◁ 𝟙 X = cup X
  rw [MonoidalCategory.whiskerLeft_id, Category.comp_id]
  ext a q
  rw [RMat.comp_perm_apply _ _ Prod.swap (fun _ => rfl) fun _ => rfl]
  exact if_congr eq_comm rfl rfl

theorem twistedPairing_evaluation (X : HMat) :
    (TensorCat.twistedPairing (Iso.refl (𝟭 HMat)) X).evaluation' = cap X := by
  change 𝟙 X ▷ X ≫ RMat.perm (X := X ⊗ X) (Y := X ⊗ X) Prod.swap ≫ cap X = cap X
  rw [MonoidalCategory.id_whiskerRight, Category.id_comp]
  ext q a
  rw [RMat.perm_comp_apply]
  exact if_congr eq_comm rfl rfl

open Classical in
/-- The two letters of a cup have the same index. -/
theorem cup_apply (s : Bool) (X : HMat) (i : (listObj signedObj ([] : List (HMat × Bool))).ι)
    (j : (listObj signedObj [(X, s), (X, !s)]).ι)
    {c : 𝟙_ HMat ⟶ signedObj (X, s) ⊗ signedObj (X, !s)}
    (hc : ∀ i q, c i q =
      if letterLabel (X, s) q.1 = letterLabel (X, !s) q.2 then 1 else 0) :
    (c ≫ signedObj (X, s) ◁ (ρ_ (signedObj (X, !s))).inv) i j =
      if (FramedHom.cup s).Admits (labels [] i) (labels [(X, s), (X, !s)] j) then 1 else 0 := by
  rw [RMat.comp_whiskerLeft_apply]
  simp only [RMat.rightUnitor_inv_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, hc]
  refine if_congr (Iff.trans ?_ (admits_genClass_iff (.cup s)).symm) rfl rfl
  refine exists_twice_iff.symm.trans (exists_congr fun z => ?_)
  exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩

open Classical in
/-- The two letters of a cap have the same index. -/
theorem cap_apply (s : Bool) (X : HMat) (i : (listObj signedObj [(X, !s), (X, s)]).ι)
    (j : (listObj signedObj ([] : List (HMat × Bool))).ι)
    {c : signedObj (X, !s) ⊗ signedObj (X, s) ⟶ 𝟙_ HMat}
    (hc : ∀ q i, c q i =
      if letterLabel (X, !s) q.1 = letterLabel (X, s) q.2 then 1 else 0) :
    (signedObj (X, !s) ◁ (ρ_ (signedObj (X, s))).hom ≫ c) i j =
      if (FramedHom.cap s).Admits (labels [(X, !s), (X, s)] i) (labels [] j) then 1 else 0 := by
  rw [RMat.whiskerLeft_def, RMat.rightUnitor_hom, ← RMat.perm_id, RMat.kron_perm,
    RMat.perm_comp_apply, hc]
  refine if_congr (Iff.trans ?_ (admits_genClass_iff (.cap s)).symm) rfl rfl
  refine exists_twice_iff.symm.trans (exists_congr fun z => ?_)
  exact ⟨fun h => ⟨h, rfl⟩, fun h => h.1⟩

open Classical in
/-- **The value of a coloured tangle in the finite matrices**: the entry at two choices of indices
is `1` when the two ends of every string have the same index, and `0` otherwise. -/
theorem hasValue_apply {v w : List Bool} {f : FramedHom v w} (hc : f.NoCircles)
    {vb vt : List (HMat × Bool)} {φ : listObj signedObj vb ⟶ listObj signedObj vt}
    (h : FramedHom.HasValue (Iso.refl (𝟭 HMat)) f vb vt φ) (i : (listObj signedObj vb).ι)
    (j : (listObj signedObj vt).ι) :
    φ i j = if f.Admits (labels vb i) (labels vt j) then 1 else 0 := by
  have hn : Nonempty HMat := ⟨𝟙_ HMat⟩
  have hn' : Nonempty Label := ⟨𝟙_ HMat, PUnit.unit⟩
  refine (h (fun {v w} f vb vt φ => (vb.map Prod.snd = v ∧ vt.map Prod.snd = w ∧
    f.Admits (vb.map Prod.fst) (vt.map Prod.fst)) ∧ (f.NoCircles → ∀ i j, φ i j =
      if f.Admits (labels vb i) (labels vt j) then 1 else 0))
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩).2 hc i j
  · refine fun vb => ⟨⟨rfl, rfl, FramedHom.admits_strands_map vb⟩, fun _ i j =>
      (RMat.id_apply _ i j).trans (if_congr ?_ rfl rfl)⟩
    rw [FramedHom.admits_strands_iff]
    exact ⟨fun h => h ▸ ⟨rfl, by rw [length_labels, List.length_map]⟩,
      fun h => labels_injective vb h.1⟩
  · exact fun s t X Y => ⟨⟨rfl, rfl, (FramedHom.isClassOf_mk _ _).admits_iff.trans
      (TangleB.admits_crossing_iff true (!s) (!t)) |>.2 ⟨X, Y, rfl, rfl⟩⟩,
      fun _ i j => crossing_apply true s t X Y i j rfl⟩
  · exact fun s t X Y => ⟨⟨rfl, rfl, (FramedHom.isClassOf_mk _ _).admits_iff.trans
      (TangleB.admits_crossing_iff false (!s) (!t)) |>.2 ⟨X, Y, rfl, rfl⟩⟩,
      fun _ i j => crossing_apply false s t X Y i j rfl⟩
  · refine fun X => ⟨⟨rfl, rfl, (admits_genClass_iff (.cup true)).2 ⟨X, rfl, rfl⟩⟩,
      fun _ i j => cup_apply true X i j fun i q => if_congr (letter_eq_iff X true q).symm rfl rfl⟩
  · refine fun X => ⟨⟨rfl, rfl, (admits_genClass_iff (.cup false)).2 ⟨X, rfl, rfl⟩⟩,
      fun _ i j => cup_apply false X i j fun i q => ?_⟩
    rw [twistedPairing_coevaluation]
    exact if_congr (letter_eq_iff X false q).symm rfl rfl
  · refine fun X => ⟨⟨rfl, rfl, (admits_genClass_iff (.cap true)).2 ⟨X, rfl, rfl⟩⟩,
      fun _ i j => cap_apply true X i j fun q i => if_congr (letter_eq_iff X false q).symm rfl rfl⟩
  · refine fun X => ⟨⟨rfl, rfl, (admits_genClass_iff (.cap false)).2 ⟨X, rfl, rfl⟩⟩,
      fun _ i j => cap_apply false X i j fun q i => ?_⟩
    rw [twistedPairing_evaluation]
    exact if_congr (letter_eq_iff X true q).symm rfl rfl
  · intro u v w f g h vb vm vt a b hh ha hb
    obtain rfl := (FramedHom.stacking.isComp_iff f g h).1 hh
    refine ⟨⟨ha.1.1, hb.1.2.1, (FramedHom.stacking.admits_comp_iff f g).2
      ⟨_, ha.1.2.2, hb.1.2.2⟩⟩, fun hc i k => ?_⟩
    obtain ⟨h1, h2⟩ := FramedHom.stacking.noCircles_comp hc
    have hmid : ∀ β, f.Admits (labels vb i) β → g.Admits β (labels vt k) →
        ∃ j, labels vm j = β := fun β hβ hβ' => by
      refine exists_labels_eq vm (FramedHom.stacking.admits_comp_mid_unique hc
        (α := vb.map Prod.fst) (γ := vt.map Prod.fst) ?_ ?_ ha.1.2.2 hb.1.2.2)
      · exact map_fst_labels vb i ▸ hβ.map Sigma.fst
      · exact map_fst_labels vt k ▸ hβ'.map Sigma.fst
    rw [RMat.comp_apply]
    simp only [ha.2 h1, hb.2 h2, ite_zero_mul_ite_zero, mul_one]
    by_cases h : (FramedHom.stacking.comp f g).Admits (labels vb i) (labels vt k)
    · obtain ⟨β, hβ, hβ'⟩ := (FramedHom.stacking.admits_comp_iff f g).1 h
      obtain ⟨j, rfl⟩ := hmid β hβ hβ'
      rw [if_pos h, Finset.sum_eq_single j (fun j' _ hj' => if_neg fun h' => hj' ?_)
        fun hj => absurd (Finset.mem_univ _) hj, if_pos ⟨hβ, hβ'⟩]
      exact labels_injective vm
        (FramedHom.stacking.admits_comp_mid_unique hc h'.1 h'.2 hβ hβ')
    · rw [if_neg h]
      exact Finset.sum_eq_zero fun j _ => if_neg fun h' =>
        h ((FramedHom.stacking.admits_comp_iff f g).2 ⟨_, h'⟩)
  · intro u v w z f g h vb vt vb' vt' a b hh ha hb
    obtain rfl := (FramedHom.stacking.isTensor_iff f g h).1 hh
    refine ⟨⟨?_, ?_, ?_⟩, fun hc i j => ?_⟩
    · rw [List.map_append, ha.1.1, hb.1.1]
    · rw [List.map_append, ha.1.2.1, hb.1.2.1]
    · rw [List.map_append, List.map_append]
      exact (FramedHom.stacking.admits_tensor_iff f g).2
        ⟨_, _, _, _, rfl, rfl, ha.1.2.2, hb.1.2.2⟩
    · obtain ⟨h1, h2⟩ := FramedHom.stacking.noCircles_tensor hc
      rw [appIso_hom_eq, RMat.perm_comp_apply, comp_inv_apply _ (appIso_hom_eq _ _)]
      refine (congrArg₂ (· * ·) (ha.2 h1 _ _) (hb.2 h2 _ _)).trans ?_
      rw [ite_zero_mul_ite_zero, mul_one, labels_append, labels_append]
      refine if_congr ?_ rfl rfl
      rw [FramedHom.stacking.admits_tensor_iff]
      refine ⟨fun h => ⟨_, _, _, _, rfl, rfl, h⟩, fun ⟨α, α', β, β', e, e', h, h'⟩ => ?_⟩
      have hb := (h.map Sigma.fst).length_eq
      have hb' := ha.1.2.2.length_eq
      rw [List.length_map, List.length_map] at hb hb'
      have hl := List.append_inj e (by rw [hb.1, ← hb'.1, length_labels])
      have hl' := List.append_inj e' (by rw [hb.2, ← hb'.2, length_labels])
      rw [hl.1, hl.2, hl'.1, hl'.2]
      exact ⟨h, h'⟩

end Supplements.StateSum

end
