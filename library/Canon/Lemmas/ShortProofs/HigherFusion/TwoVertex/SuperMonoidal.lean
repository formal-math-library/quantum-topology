import Canon.Lemmas.ShortProofs.HigherFusion.TwoVertex.SuperFunctor
import Canon.Lemmas.TensorCat.VecG.PushforwardBraided

/-!
# The functor of super vector spaces to the two-vertex model is braided

Two lines in a row correspond to the line of the pair of basis vectors.

## Main definitions

* `ShortProofs.HigherFusion.TwoVertex.tensorator`: the comparison with composition.
* `ShortProofs.HigherFusion.TwoVertex.superFunBraided`: the braided structure.
-/

universe u

open CategoryTheory MonoidalCategory HigherFusion TensorCat groupCohomology

namespace ShortProofs.HigherFusion.TwoVertex

variable {k : Type u} [Field k] {i : Fin 2}

theorem pair_mem {X Y : SV k} {s : State} (hs : s ∈ states i.val) (a : X.ι) (b : Y.ι) :
    line i X s a ++ line i Y s b ∈
      basis (compArrow (superArrow i X) (superArrow i Y)).word s := by
  refine (append_mem_basis (length_of_mem (line_mem hs a))).2 ⟨line_mem hs a, ?_⟩
  rw [(line_data hs a).1]
  exact line_mem hs b

theorem exists_pair {X Y : SV k} {s : State} (hs : s ∈ states i.val) {p : List ℕ}
    (hp : p ∈ basis (compArrow (superArrow i X) (superArrow i Y)).word s) :
    ∃ a b, line i X s a ++ line i Y s b = p := by
  obtain ⟨p₁, p₂, rfl, -, hp₁, hp₂⟩ := exists_split hp
  obtain ⟨a, rfl⟩ := exists_line hs hp₁
  rw [(line_data hs a).1] at hp₂
  obtain ⟨b, rfl⟩ := exists_line hs hp₂
  exact ⟨a, b, rfl⟩

theorem pair_injective (X Y : SV k) {s : State} (hs : s ∈ states i.val) :
    Function.Injective fun t : X.ι × Y.ι => line i X s t.1 ++ line i Y s t.2 := fun t t' h => by
  obtain ⟨h₁, h₂⟩ := List.append_inj h (by rw [length_line hs, length_line hs])
  exact Prod.ext (line_injective X hs h₁) (line_injective Y hs h₂)

theorem pair_data {X Y : SV k} {s : State} (hs : s ∈ states i.val) (a : X.ι) (b : Y.ι) :
    endState (compArrow (superArrow i X) (superArrow i Y)).word s
        (line i X s a ++ line i Y s b) = s ∧
      flux (compArrow (superArrow i X) (superArrow i Y)).word
        (line i X s a ++ line i Y s b) = 0 ∧
      parity (compArrow (superArrow i X) (superArrow i Y)).word
        (line i X s a ++ line i Y s b) = par X a + par Y b ∧
      sign (compArrow (superArrow i X) (superArrow i Y)).word
        (line i X s a ++ line i Y s b) = 0 ∧
      line i X (shift 1 s) a ++ line i Y (shift 1 s) b =
        flip (compArrow (superArrow i X) (superArrow i Y)).word
          (line i X s a ++ line i Y s b) := by
  obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₅⟩ := line_data hs a
  obtain ⟨hb₁, hb₂, hb₃, hb₄, hb₅⟩ := line_data hs b
  have hl := length_of_mem (line_mem (X := X) hs a)
  simp only [compArrow]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [endState_append _ _ _ hl, ha₁, hb₁]
  · rw [flux, total_append _ _ _ hl]
    change flux _ _ + flux _ _ = 0
    rw [ha₂, hb₂, add_zero]
  · rw [parity, total_append _ _ _ hl]
    change parity _ _ + parity _ _ = _
    rw [ha₃, hb₃]
  · rw [sign, total_append _ _ _ hl]
    change sign _ _ + sign _ _ = 0
    rw [ha₄, hb₄, add_zero]
  · rw [flip_append _ _ hl, ha₅, hb₅]

variable (i) in
/-- The comparison of composition with the tensor product of bases. -/
noncomputable def tensorator (X Y : SV k) :
    compArrow (superArrow i X) (superArrow i Y) ≅ superArrow i (X ⊗ Y) :=
  linkIso (T := X.ι × Y.ι) (u := fun s t => line i X s t.1 ++ line i Y s t.2)
    (v := fun s t => line i (X ⊗ Y) s t)
    (fun _ hs t => ⟨hs, pair_mem hs _ _, line_mem hs _,
      (pair_data hs _ _).1.trans (line_data hs _).1.symm,
      (pair_data hs _ _).2.1.trans (line_data hs _).2.1.symm,
      (pair_data hs _ _).2.2.1.trans (line_data (X := X ⊗ Y) hs t).2.2.1.symm⟩)
    (fun _ hs _ => ⟨pair_mem hs _ _, (pair_data hs _ _).2.2.2.2, (pair_data hs _ _).2.2.2.1⟩)
    (fun _ hs _ => ⟨line_mem hs _, (line_data hs _).2.2.2.2, (line_data hs _).2.2.2.1⟩)
    (fun _ hs => ⟨pair_injective X Y hs, fun _ ha =>
      let ⟨a, b, h⟩ := exists_pair hs ha
      ⟨(a, b), h⟩⟩)
    fun _ hs => ⟨line_injective (X ⊗ Y) hs, fun _ ha => exists_line hs ha⟩

variable (k i) in
/-- The comparison of the empty word with the unit basis. -/
noncomputable def unitComparison : idArrow (unitObj k i) ≅ superArrow i (𝟙_ (SV k)) :=
  linkIso (T := PUnit) (u := fun _ _ => []) (v := fun s t => line i (𝟙_ (SV k)) s t)
    (fun _ hs t => ⟨hs, mem_basis_nil.2 rfl, line_mem hs _, (line_data hs _).1.symm,
      (line_data hs _).2.1.symm, (line_data (X := 𝟙_ (SV k)) hs t).2.2.1.symm⟩)
    (fun _ _ _ => ⟨mem_basis_nil.2 rfl, rfl, rfl⟩)
    (fun _ hs _ => ⟨line_mem hs _, (line_data hs _).2.2.2.2, (line_data hs _).2.2.2.1⟩)
    (fun _ _ => ⟨fun _ _ _ => rfl, fun _ ha => ⟨PUnit.unit, (mem_basis_nil.1 ha).symm⟩⟩)
    fun _ hs => ⟨line_injective (𝟙_ (SV k)) hs, fun _ ha => exists_line hs ha⟩

section

variable {X Y Z : SV k} {U : Arrow (unitObj k i) (unitObj k i)} {s : State}

theorem tensorator_comp (g : superArrow i (X ⊗ Y) ⟶ U) (hs : s ∈ states i.val) (a : X.ι)
    (b : Y.ι) (q : List ℕ) :
    Mat.toFun ((tensorator i X Y).hom ≫ g) s (line i X s a ++ line i Y s b) q =
      Mat.toFun g s (line i (X ⊗ Y) s (a, b)) q :=
  linkIso_hom_comp (U := U) g hs (a, b) q

theorem comp_tensorator (g : U ⟶ compArrow (superArrow i X) (superArrow i Y))
    (hs : s ∈ states i.val) (p : List ℕ) (t : X.ι × Y.ι) :
    Mat.toFun (g ≫ (tensorator i X Y).hom) s p (line i (X ⊗ Y) s t) =
      Mat.toFun g s p (line i X s t.1 ++ line i Y s t.2) := by
  rw [toFun_comp, Finset.sum_eq_single (line i X s t.1 ++ line i Y s t.2)]
  · have h : Mat.toFun (tensorator i X Y).hom s (line i X s t.1 ++ line i Y s t.2)
        (line i (X ⊗ Y) s t) = _ := toFun_linkIso hs t _
    rw [h, if_pos rfl, mul_one]
  · intro m hm hne
    obtain ⟨a, b, rfl⟩ := exists_pair hs hm
    have h : Mat.toFun (tensorator i X Y).hom s (line i X s a ++ line i Y s b)
        (line i (X ⊗ Y) s t) = _ := toFun_linkIso hs (a, b) _
    rw [h, if_neg, mul_zero]
    exact fun h => hne (by rw [← line_injective (X ⊗ Y) hs h])
  · exact fun h => absurd (pair_mem hs _ _) h

theorem toFun_tensorator (hs : s ∈ states i.val) (a : X.ι) (b : Y.ι) (t : X.ι × Y.ι) :
    Mat.toFun (tensorator i X Y).hom s (line i X s a ++ line i Y s b) (line i (X ⊗ Y) s t) =
      if (a, b) = t then 1 else 0 := by
  have h : Mat.toFun (tensorator i X Y).hom s (line i X s a ++ line i Y s b)
      (line i (X ⊗ Y) s t) = _ := toFun_linkIso hs (a, b) _
  rw [h]
  exact if_congr ⟨fun h => line_injective (X ⊗ Y) hs h, fun h => by rw [h]⟩ rfl rfl

theorem tensorator_natural_left (f : X ⟶ Y) (X' : SV k) :
    whiskerRightMat (superMap i f) (superArrow i X') ≫ (tensorator i Y X').hom =
      (tensorator i X X').hom ≫ superMap i (f ▷ X') := by
  refine hom_ext' fun s p q hc => ?_
  have hs := hc.1
  obtain ⟨a, x, rfl⟩ := exists_pair hs hc.2.1
  obtain ⟨⟨b, x'⟩, rfl⟩ := exists_line hs hc.2.2.1
  have hx : line i X' s x ∈ basis (superArrow i X').word
      (endState (superArrow i X).word s (line i X s a)) := by
    rw [(line_data hs a).1]; exact line_mem hs x
  rw [comp_tensorator _ hs, tensorator_comp _ hs, toFun_superMap _ hs,
    toFun_whiskerRight _ _ _ (length_of_mem (line_mem hs a)) hx (length_of_mem (line_mem hs b)),
    toFun_superMap _ hs]
  refine Eq.trans ?_ (VecG.mat_whiskerRight f X' (a, x) (b, x')).symm
  exact if_congr ⟨fun h => line_injective X' hs h, fun h => by rw [show x = x' from h]⟩ rfl rfl

theorem tensorator_natural_right (X' : SV k) (f : X ⟶ Y) :
    whiskerLeftMat (superArrow i X') (superMap i f) ≫ (tensorator i X' Y).hom =
      (tensorator i X' X).hom ≫ superMap i (X' ◁ f) := by
  refine hom_ext' fun s p q hc => ?_
  have hs := hc.1
  obtain ⟨x, a, rfl⟩ := exists_pair hs hc.2.1
  obtain ⟨⟨x', b⟩, rfl⟩ := exists_line hs hc.2.2.1
  rw [comp_tensorator _ hs, tensorator_comp _ hs, toFun_superMap _ hs,
    toFun_whiskerLeft _ _ _ _ hs (line_mem hs x) (length_of_mem (line_mem hs x')),
    (line_data hs x).1, toFun_superMap _ hs]
  refine Eq.trans ?_ (VecG.mat_whiskerLeft X' f (x, a) (x', b)).symm
  exact if_congr ⟨fun h => line_injective X' hs h, fun h => by rw [show x = x' from h]⟩ rfl rfl

theorem mat_associator (X Y Z : SV k) (p : (X.ι × Y.ι) × Z.ι) (q : X.ι × Y.ι × Z.ι) :
    VecG.mat (α_ X Y Z).hom p q = if (p.1.1, p.1.2, p.2) = q then 1 else 0 :=
  rfl

theorem mat_leftUnitor (X : SV k) (p : PUnit × X.ι) (q : X.ι) :
    VecG.mat (λ_ X).hom p q = if p.2 = q then 1 else 0 := by
  refine (VecG.mat_mono_apply (X := 𝟙_ (SV k) ⊗ X) (Y := X) _ 
    (VecG.degPreserving_punitProd X) _ p q).trans (if_congr Iff.rfl ?_ rfl)
  change (((1 : kˣ)⁻¹ : kˣ) : k) = 1
  simp

theorem mat_rightUnitor (X : SV k) (p : X.ι × PUnit) (q : X.ι) :
    VecG.mat (ρ_ X).hom p q = if p.1 = q then 1 else 0 :=
  rfl

theorem tensorator_associativity (X Y Z : SV k)
    (e : compArrow (compArrow (superArrow i X) (superArrow i Y)) (superArrow i Z) =
      compArrow (superArrow i X) (compArrow (superArrow i Y) (superArrow i Z))) :
    whiskerRightMat (tensorator i X Y).hom (superArrow i Z) ≫ (tensorator i (X ⊗ Y) Z).hom ≫
        superMap i (α_ X Y Z).hom =
      eqToHom e ≫ whiskerLeftMat (superArrow i X) (tensorator i Y Z).hom ≫
        (tensorator i X (Y ⊗ Z)).hom := by
  refine hom_ext' fun s p q hc => ?_
  have hs := hc.1
  obtain ⟨p₁, p₂, rfl, -, hp₁, hp₂⟩ := exists_split hc.2.1
  obtain ⟨a, b, rfl⟩ := exists_pair hs hp₁
  rw [(pair_data hs a b).1] at hp₂
  obtain ⟨c, rfl⟩ := exists_line hs hp₂
  obtain ⟨⟨a', b', c'⟩, rfl⟩ := exists_line hs hc.2.2.1
  have hc₁ : line i Z s c ∈ basis (superArrow i Z).word
      (endState (compArrow (superArrow i X) (superArrow i Y)).word s
        (line i X s a ++ line i Y s b)) := by
    rw [(pair_data hs a b).1]; exact line_mem hs c
  have hlab := length_of_mem (pair_mem (i := i) (X := X) (Y := Y) hs a b)
  rw [toFun_comp, toFun_eqToHom_comp, comp_tensorator _ hs, List.append_assoc (line i X s a),
    toFun_whiskerLeft _ _ _ _ hs (line_mem hs a) (length_of_mem (line_mem hs a')),
    (line_data hs a).1, toFun_tensorator hs, ← List.append_assoc (line i X s a),
    Finset.sum_eq_single (line i (X ⊗ Y) s (a, b) ++ line i Z s c)]
  · rw [toFun_whiskerRight _ _ _ hlab hc₁ (length_of_mem (line_mem hs _)), if_pos rfl,
      toFun_tensorator hs, if_pos rfl, one_mul, tensorator_comp _ hs, toFun_superMap _ hs,
      mat_associator, ← ite_and]
    exact if_congr ⟨fun h => by obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩,
      fun h => Prod.ext (line_injective X hs h.1) h.2⟩ rfl rfl
  · intro m hm hne
    obtain ⟨t, c'', rfl⟩ := exists_pair hs hm
    rw [toFun_whiskerRight _ _ _ hlab hc₁ (length_of_mem (line_mem hs _)), toFun_tensorator hs]
    split_ifs with h₁ h₂
    · exact absurd (by rw [h₂, h₁]) hne
    all_goals rw [zero_mul]
  · exact fun h => absurd (pair_mem hs _ _) h

theorem unit_left (X : SV k) (e : compArrow (idArrow (unitObj k i)) (superArrow i X) =
      superArrow i X) :
    eqToHom e = whiskerRightMat (unitComparison k i).hom (superArrow i X) ≫
      (tensorator i (𝟙_ (SV k)) X).hom ≫ superMap i (λ_ X).hom := by
  refine hom_ext' fun s p q hc => ?_
  have hs := hc.1
  obtain ⟨a, rfl⟩ := exists_line hs (show p ∈ basis (superArrow i X).word s from hc.2.1)
  obtain ⟨b, rfl⟩ := exists_line hs hc.2.2.1
  rw [toFun_eqToHom, toFun_comp,
    Finset.sum_eq_single (line i (𝟙_ (SV k)) s PUnit.unit ++ line i X s a)]
  · have h₁ : Mat.toFun (whiskerRightMat (unitComparison k i).hom (superArrow i X)) s
        (line i X s a) (line i (𝟙_ (SV k)) s PUnit.unit ++ line i X s a) = 1 := by
      refine (toFun_whiskerRight (unitComparison k i).hom (superArrow i X) (a₁ := [])
        (line i X s a) rfl (line_mem hs a) (length_of_mem (line_mem hs _))).trans ?_
      rw [if_pos rfl]
      exact (toFun_linkIso hs PUnit.unit _).trans (if_pos rfl)
    rw [h₁, one_mul, tensorator_comp _ hs, toFun_superMap _ hs, mat_leftUnitor]
    exact if_congr ⟨fun h => line_injective X hs h.2.2,
      fun h => ⟨hs, hc.2.1, by rw [show a = b from h]⟩⟩ rfl rfl
  · intro m hm hne
    obtain ⟨t, c, rfl⟩ := exists_pair hs hm
    rw [show Mat.toFun (whiskerRightMat (unitComparison k i).hom (superArrow i X)) s
        (line i X s a) (line i (𝟙_ (SV k)) s t ++ line i X s c) = _ from
      toFun_whiskerRight (unitComparison k i).hom (superArrow i X) (a₁ := []) (line i X s c)
        rfl (line_mem hs a) (length_of_mem (line_mem hs _)), if_neg, zero_mul]
    exact fun h => hne (by cases t; rw [show a = c from line_injective X hs h])
  · exact fun h => absurd (pair_mem hs _ _) h

theorem unit_right (X : SV k) (e : compArrow (superArrow i X) (idArrow (unitObj k i)) =
      superArrow i X) :
    eqToHom e = whiskerLeftMat (superArrow i X) (unitComparison k i).hom ≫
      (tensorator i X (𝟙_ (SV k))).hom ≫ superMap i (ρ_ X).hom := by
  refine hom_ext' fun s p q hc => ?_
  have hs := hc.1
  obtain ⟨a, rfl⟩ := exists_line hs (show p ∈ basis (superArrow i X).word s by
    simpa [compArrow, idArrow] using hc.2.1)
  obtain ⟨b, rfl⟩ := exists_line hs hc.2.2.1
  rw [toFun_eqToHom, toFun_comp,
    Finset.sum_eq_single (line i X s a ++ line i (𝟙_ (SV k)) s PUnit.unit)]
  · have h₁ : Mat.toFun (whiskerLeftMat (superArrow i X) (unitComparison k i).hom) s
        (line i X s a) (line i X s a ++ line i (𝟙_ (SV k)) s PUnit.unit) = 1 := by
      refine (congrArg (Mat.toFun _ s · _) (List.append_nil (line i X s a)).symm).trans ?_
      rw [toFun_whiskerLeft _ _ _ _ hs (line_mem hs a) (length_of_mem (line_mem hs a)),
        if_pos rfl, (line_data hs a).1]
      exact (toFun_linkIso hs PUnit.unit _).trans (if_pos rfl)
    rw [h₁, one_mul, tensorator_comp _ hs, toFun_superMap _ hs, mat_rightUnitor]
    exact if_congr ⟨fun h => line_injective X hs h.2.2,
      fun h => ⟨hs, hc.2.1, by rw [show a = b from h]⟩⟩ rfl rfl
  · intro m hm hne
    obtain ⟨c, t, rfl⟩ := exists_pair hs hm
    refine (congrArg (fun p => Mat.toFun _ s p _ * _) 
      (List.append_nil (line i X s a)).symm).trans ?_
    rw [toFun_whiskerLeft _ _ _ _ hs (line_mem hs a) (length_of_mem (line_mem hs _)), if_neg,
      zero_mul]
    exact fun h => hne (by cases t; rw [h])
  · exact fun h => absurd (pair_mem hs _ _) h

end

variable (k i) in
/-- The monoidal structure of the functor. -/
noncomputable def superFunCore : (superFun k i).CoreMonoidal where
  εIso := unitComparison k i
  μIso X Y := tensorator i X Y
  μIso_hom_natural_left f X' := tensorator_natural_left f X'
  μIso_hom_natural_right X' f := tensorator_natural_right X' f
  associativity X Y Z := tensorator_associativity X Y Z (Arrow.ext (List.append_assoc _ _ _))
  left_unitality X := unit_left X (Arrow.ext (List.nil_append _))
  right_unitality X := unit_right X (Arrow.ext (List.append_nil _))

theorem mat_braiding (X Y : SV k) (p : X.ι × Y.ι) (q : Y.ι × X.ι) :
    VecG.mat (β_ X Y).hom p q =
      if (p.2, p.1) = q then unitSign k (par X p.1 * par Y p.2) else 0 := by
  refine (VecG.mat_mono_apply (X := X ⊗ Y) (Y := Y ⊗ X) _ 
    (VecG.degPreserving_prodComm X Y) _ p q).trans (if_congr Iff.rfl ?_ rfl)
  rcases eq_zero_or_one (par X p.1 * par Y p.2) with h | h <;>
    simp only [VecG.sVecCocycle_braid, par] at h ⊢ <;>
    simp [h, VecG.zsign, unitSign]

variable (k i) in
/-- The functor is braided. -/
@[instance_reducible]
noncomputable def superFunBraided : (superFun k i).Braided where
  toMonoidal := (superFunCore k i).toMonoidal
  braided X Y := by
    change (tensorator i X Y).hom ≫ superMap i (β_ X Y).hom =
      (β_ ((superFun k i).obj X) ((superFun k i).obj Y)).hom ≫ (tensorator i Y X).hom
    refine hom_ext' fun s p q hc => ?_
    have hs := hc.1
    obtain ⟨a, b, rfl⟩ := exists_pair hs hc.2.1
    obtain ⟨⟨b', a'⟩, rfl⟩ := exists_line hs hc.2.2.1
    rw [tensorator_comp _ hs, toFun_superMap _ hs, mat_braiding]
    refine Eq.trans ?_ (comp_tensorator (U := compArrow (superArrow i X) (superArrow i Y))
      (β_ ((superFun k i).obj X) ((superFun k i).obj Y)).hom hs _ (b', a')).symm
    refine Eq.trans ?_ (toFun_braiding (k := k) ((superFun k i).obj X) ((superFun k i).obj Y) hs
      _ (line_mem hs a) ?_).symm
    · refine if_congr ?_ ?_ rfl
      · change _ ↔ line i Y s b ++ flipBy (flux (superArrow i Y).word (line i Y s b))
          (superArrow i X).word (line i X s a) = line i Y s b' ++ line i X s a'
        rw [(line_data hs b).2.1, show flipBy 0 (superArrow i X).word (line i X s a) =
          line i X s a from if_pos rfl]
        exact ⟨fun h => by obtain ⟨rfl, rfl⟩ := h; rfl,
          fun h => pair_injective Y X hs (a₁ := (b, a)) (a₂ := (b', a')) h⟩
      · change _ = unitSign k (flux (superArrow i Y).word (line i Y s b) *
          sign (superArrow i X).word (line i X s a) + parity (superArrow i Y).word (line i Y s b) *
          parity (superArrow i X).word (line i X s a))
        rw [(line_data hs b).2.1, zero_mul, zero_add, (line_data hs a).2.2.1,
          (line_data hs b).2.2.1, mul_comm]
    · change _ ∈ basis (superArrow i Y).word (endState (superArrow i X).word s _)
      rw [(line_data hs a).1]
      exact line_mem hs b

end ShortProofs.HigherFusion.TwoVertex
