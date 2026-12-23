import Canon.Lemmas.TensorCat.GCentre.Setup

/-!
# Representative sets of simple objects of a whole graded category

The representative families of the components of a fusion graded category together form one set
of homogeneous simple objects of the category, and such a set determines the families and, up to
saturation, the grading.

* `TensorCat.Grading.IsGFusion.simples_hom_eq_zero`,
  `TensorCat.Grading.IsGFusion.exists_simples_bicone`: there is no non-zero morphism between
  different members of the union of the chosen families, and every object is a finite direct sum
  of members.
* `TensorCat.Grading.IsGFusion.existsUnique_simples_iso`: an object with scalar endomorphisms is
  isomorphic to exactly one member.
* `TensorCat.Grading.component_iff_forall_eq_zero`: the components are determined by the set.
* `TensorCat.Grading.exists_grading_of_simples`: classes of objects with no morphisms between
  different degrees and compatible with the tensor product, together with such a set of
  homogeneous objects, extend to a grading by the same degrees.
-/

universe w w' v u

noncomputable section

namespace TensorCat.Grading

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C]

omit [MonoidalCategory C] in
/-- An object with scalar endomorphisms is not zero. -/
private theorem id_ne_zero_of_end_scalar {X : C}
    (h : Function.Bijective (algebraMap k (End X))) : 𝟙 X ≠ 0 := fun h0 => by
  refine one_ne_zero (α := k) (h.1 ?_)
  rw [map_one, map_zero]
  exact h0

namespace IsGFusion

variable [RightRigidCategory C] [PivotalCategoryB C] {γ : Grading G C} (hγ : γ.IsGFusion k)

/-- There is no non-zero morphism between two different chosen simple objects of any degrees. -/
theorem simples_hom_eq_zero {p q : Σ g, Fin (hγ.rank g)} (hpq : p ≠ q)
    (f : hγ.simples p.1 p.2 ⟶ hγ.simples q.1 q.2) : f = 0 := by
  obtain ⟨g, i⟩ := p
  obtain ⟨h, j⟩ := q
  by_cases hgh : g = h
  · subst hgh
    exact (hγ.isRepresentativeSimples g).eq_zero i j (fun hij => hpq (hij ▸ rfl)) f
  · exact γ.eq_zero_of_ne hgh ((hγ.isRepresentativeSimples g).mem i)
      ((hγ.isRepresentativeSimples h).mem j) f

/-- Every object, homogeneous or not, is a finite direct sum of chosen simple objects. -/
theorem exists_simples_bicone (X : C) :
    ∃ (m : ℕ) (s : Fin m → Σ g, Fin (hγ.rank g))
      (b : Bicone fun a => hγ.simples (s a).1 (s a).2),
      Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
  classical
  obtain ⟨n, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  choose m s b' hb' e' using fun i =>
    (hγ.isRepresentativeSimples (d i)).exists_decomposition (Y i) (hY i)
  let E := (Fintype.equivFin (Σ i, Fin (m i))).symm
  let iP : ∀ p : Σ i, Fin (m i), hγ.simples (d p.1) (s p.1 p.2) ⟶ X := fun p =>
    (b' p.1).ι p.2 ≫ (e' p.1).some.inv ≫ b.ι p.1 ≫ e.inv
  let pP : ∀ p : Σ i, Fin (m i), X ⟶ hγ.simples (d p.1) (s p.1 p.2) := fun p =>
    e.hom ≫ b.π p.1 ≫ (e' p.1).some.hom ≫ (b' p.1).π p.2
  have h_self : ∀ p, iP p ≫ pP p = 𝟙 _ := fun p => by simp [iP, pP]
  have h_ne : ∀ p q, p ≠ q → iP p ≫ pP q = 0 := by
    rintro ⟨i, l⟩ ⟨i', l'⟩ hne
    by_cases hi : i = i'
    · subst hi
      have hl : l ≠ l' := fun h => hne (h ▸ rfl)
      simp [iP, pP, bicone_ι_π_ne (b' i) hl]
    · simp [iP, pP, bicone_ι_π_ne_assoc b hi]
  have htot : ∑ p, pP p ≫ iP p = 𝟙 X := by
    rw [Fintype.sum_sigma]
    have h : ∀ i, ∑ l, pP ⟨i, l⟩ ≫ iP ⟨i, l⟩ = e.hom ≫ (b.π i ≫ b.ι i) ≫ e.inv := fun i => by
      calc _ = e.hom ≫ b.π i ≫ (e' i).some.hom ≫ (∑ l, (b' i).π l ≫ (b' i).ι l) ≫
            (e' i).some.inv ≫ b.ι i ≫ e.inv := by
            simp [iP, pP, Preadditive.sum_comp, Preadditive.comp_sum]
        _ = _ := by rw [IsBilimit.total (hb' i).some]; simp
    simp only [h, ← Preadditive.comp_sum, ← Preadditive.sum_comp, IsBilimit.total hb,
      Category.id_comp, Iso.hom_inv_id]
  let s' : Fin (Fintype.card (Σ i, Fin (m i))) → Σ g, Fin (hγ.rank g) :=
    fun a => ⟨d (E a).1, s _ (E a).2⟩
  let c : Bicone fun a => hγ.simples (s' a).1 (s' a).2 :=
    { pt := X
      π := fun a => pP (E a)
      ι := fun a => iP (E a)
      ι_π := fun a a' => by
        by_cases ha : a = a'
        · subst ha
          simpa using h_self (E a)
        · rw [dif_neg ha]
          exact h_ne _ _ fun h => ha (E.injective h) }
  exact ⟨_, s', c, ⟨isBilimitOfTotal c ((Equiv.sum_comp E (fun p => pP p ≫ iP p)).trans htot)⟩,
    ⟨Iso.refl X⟩⟩

/-- An object with scalar endomorphisms is isomorphic to exactly one chosen simple object. -/
theorem existsUnique_simples_iso {X : C} (hX : Function.Bijective (algebraMap k (End X))) :
    ∃! p : Σ g, Fin (hγ.rank g), Nonempty (hγ.simples p.1 p.2 ≅ X) := by
  obtain ⟨m, s, b, ⟨hb⟩, ⟨e⟩⟩ := hγ.exists_simples_bicone X
  obtain ⟨a, ha⟩ : ∃ a, e.hom ≫ b.π a ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    refine id_ne_zero_of_end_scalar hX ?_
    calc 𝟙 X = ∑ a, (e.hom ≫ b.π a) ≫ b.ι a ≫ e.inv := by
          rw [show ∑ a, (e.hom ≫ b.π a) ≫ b.ι a ≫ e.inv =
            e.hom ≫ (∑ a, b.π a ≫ b.ι a) ≫ e.inv by
              simp [Preadditive.sum_comp, Preadditive.comp_sum], IsBilimit.total hb]
          simp
      _ = 0 := by simp [hall]
  obtain ⟨c, hc⟩ := hX.2 ((e.hom ≫ b.π a) ≫ b.ι a ≫ e.inv)
  rw [Algebra.algebraMap_eq_smul_one] at hc
  have hc' : c • (e.hom ≫ b.π a) = e.hom ≫ b.π a := by
    calc c • (e.hom ≫ b.π a) = (c • 𝟙 X) ≫ e.hom ≫ b.π a := by simp
      _ = ((e.hom ≫ b.π a) ≫ b.ι a ≫ e.inv) ≫ e.hom ≫ b.π a := by rw [← hc]; rfl
      _ = _ := by simp
  have hc1 : c = 1 := smul_left_injective k ha (hc'.trans (one_smul k _).symm)
  refine ⟨s a, ⟨⟨b.ι a ≫ e.inv, e.hom ≫ b.π a, by simp, ?_⟩⟩, ?_⟩
  · rw [← hc, hc1, one_smul]; rfl
  · rintro q ⟨eq⟩
    by_contra hne
    refine id_ne_zero_of_end_scalar ((hγ.isRepresentativeSimples q.1).end_scalar q.2) ?_
    have h0 := hγ.simples_hom_eq_zero hne (eq.hom ≫ e.hom ≫ b.π a)
    calc 𝟙 (hγ.simples q.1 q.2) = (eq.hom ≫ e.hom ≫ b.π a) ≫ b.ι a ≫ e.inv ≫ eq.inv := by
          rw [Category.assoc, Category.assoc]
          have hι : (e.hom ≫ b.π a) ≫ b.ι a ≫ e.inv = 𝟙 X := by rw [← hc, hc1, one_smul]; rfl
          rw [Category.assoc] at hι
          rw [reassoc_of% hι]
          simp
      _ = 0 := by rw [h0, zero_comp]

end IsGFusion

section Set

variable {n : G → ℕ} {I : ∀ g, Fin (n g) → C} {γ : Grading G C}

/-- The components of a fusion graded category are determined by representative families: an
object has degree `g` exactly when every morphism into it from a member of another degree is
zero. -/
theorem component_iff_forall_eq_zero (hI : ∀ g, γ.IsRepresentativeSimples k g (I g)) {g : G}
    {X : C} : γ.component g X ↔ ∀ h, h ≠ g → ∀ (i : Fin (n h)) (f : I h i ⟶ X), f = 0 := by
  classical
  refine ⟨fun hX h hne i f => γ.eq_zero_of_ne hne ((hI h).mem i) hX f, fun hX => ?_⟩
  obtain ⟨m, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  have := γ.isClosedUnderIsomorphisms g
  refine (γ.component g).prop_of_iso e.symm (γ.biproduct_mem g b hb fun j => ?_)
  by_cases hj : d j = g
  · exact hj ▸ hY j
  · refine γ.of_isZero g ((IsZero.iff_id_eq_zero _).2 ?_)
    obtain ⟨l, s, b', ⟨hb'⟩, ⟨e'⟩⟩ := (hI (d j)).exists_decomposition (Y j) (hY j)
    have h0 : ∀ a, b'.ι a ≫ e'.inv = 0 := fun a => by
      have h1 := hX (d j) hj (s a) ((b'.ι a ≫ e'.inv) ≫ b.ι j ≫ e.inv)
      calc b'.ι a ≫ e'.inv = ((b'.ι a ≫ e'.inv) ≫ b.ι j ≫ e.inv) ≫ e.hom ≫ b.π j := by simp
        _ = 0 := by rw [h1, zero_comp]
    calc 𝟙 (Y j) = ∑ a, (e'.hom ≫ b'.π a) ≫ b'.ι a ≫ e'.inv := by
          rw [show ∑ a, (e'.hom ≫ b'.π a) ≫ b'.ι a ≫ e'.inv =
            e'.hom ≫ (∑ a, b'.π a ≫ b'.ι a) ≫ e'.inv by
              simp [Preadditive.sum_comp, Preadditive.comp_sum], IsBilimit.total hb']
          simp
      _ = 0 := by simp [h0]

end Set

/-- Classes of objects, one for each degree, with no non-zero morphisms between different
degrees, compatible with the tensor product and the unit object, and containing a set of simple
objects of which every object is a finite direct sum, extend to a grading, of which that set is
then representative. -/
theorem exists_grading_of_simples [MonoidalPreadditive C] (P : G → ObjectProperty C)
    (hzero : ∀ {g h : G}, g ≠ h → ∀ {X Y : C}, P g X → P h Y → ∀ f : X ⟶ Y, f = 0)
    (htensor : ∀ {g h : G} {X Y : C}, P g X → P h Y → P (g * h) (X ⊗ Y))
    {n : G → ℕ} (hpos : ∀ g, 0 < n g) (I : ∀ g, Fin (n g) → C) (hmem : ∀ g i, P g (I g i))
    (hunit : ∃ i, I 1 i = 𝟙_ C)
    (hend : ∀ g i, Function.Bijective (algebraMap k (End (I g i))))
    (horth : ∀ g i j, i ≠ j → ∀ f : I g i ⟶ I g j, f = 0)
    (hdec : ∀ X : C, ∃ (m : ℕ) (s : Fin m → Σ g, Fin (n g))
      (b : Bicone fun a => I (s a).1 (s a).2), Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) :
    ∃ γ : Grading G C, (∀ g X, P g X → γ.component g X) ∧
      ∀ g, γ.IsRepresentativeSimples k g (I g) := by
  classical
  let Q : G → ObjectProperty C := fun g X =>
    ∀ h, h ≠ g → ∀ (i : Fin (n h)) (f : I h i ⟶ X), f = 0
  have hPQ : ∀ {g X}, P g X → Q g X := fun hX _ hne i f => hzero hne (hmem _ i) hX f
  have htotal : ∀ {m : ℕ} {X : C} {Y : Fin m → C} (b : Bicone Y), b.IsBilimit →
      ∀ e : X ≅ b.pt, ∑ a, (e.hom ≫ b.π a) ≫ b.ι a ≫ e.inv = 𝟙 X := fun b hb e => by
    rw [show ∑ a, (e.hom ≫ b.π a) ≫ b.ι a ≫ e.inv = e.hom ≫ (∑ a, b.π a ≫ b.ι a) ≫ e.inv by
      simp [Preadditive.sum_comp, Preadditive.comp_sum], IsBilimit.total hb]
    simp
  have hdeg : ∀ {g X} {m : ℕ} {s : Fin m → Σ g, Fin (n g)}
      (b : Bicone fun a => I (s a).1 (s a).2), Q g X → (X ≅ b.pt) → ∀ a, (s a).1 = g := by
    intro g X m s b hX e a
    by_contra hne
    refine id_ne_zero_of_end_scalar (hend _ (s a).2) ?_
    have h0 : b.ι a ≫ e.inv = 0 := hX _ hne _ _
    calc 𝟙 (I (s a).1 (s a).2) = (b.ι a ≫ e.inv) ≫ e.hom ≫ b.π a := by simp
      _ = 0 := by rw [h0, zero_comp]
  let γ : Grading G C := Grading.ofTensorAdditive Q
    (fun {g h X Y} hX hY r hr i f => by
      obtain ⟨m, s, b, ⟨hb⟩, ⟨e⟩⟩ := hdec X
      obtain ⟨m', s', b', ⟨hb'⟩, ⟨e'⟩⟩ := hdec Y
      have hsum : 𝟙 (X ⊗ Y) = ∑ a, ∑ a', ((e.hom ≫ b.π a) ⊗ₘ (e'.hom ≫ b'.π a')) ≫
          ((b.ι a ≫ e.inv) ⊗ₘ (b'.ι a' ≫ e'.inv)) := by
        simp only [tensorHom_comp_tensorHom, ← tensor_sum, ← sum_tensor, htotal b hb e,
            htotal b' hb' e', id_tensorHom_id]
      rw [← Category.comp_id f, hsum, Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [Preadditive.comp_sum]
      refine Finset.sum_eq_zero fun a' _ => ?_
      rw [← Category.assoc, hzero hr (hmem _ i) (hdeg b hX e a ▸ hdeg b' hY e' a' ▸
        htensor (hmem _ (s a).2) (hmem _ (s' a').2)) (f ≫ _), zero_comp])
    (fun {g h} hgh {X Y} hX hY f => by
      obtain ⟨m, s, b, ⟨hb⟩, ⟨e⟩⟩ := hdec X
      rw [← Category.id_comp f, ← htotal b hb e, Preadditive.sum_comp]
      refine Finset.sum_eq_zero fun a _ => ?_
      have hne : (s a).1 ≠ h := by rw [hdeg b hX e a]; exact hgh
      rw [Category.assoc, hY _ hne (s a).2 ((b.ι a ≫ e.inv) ≫ f), comp_zero])
    (fun X => by
      obtain ⟨m, s, b, hb, he⟩ := hdec X
      exact ⟨m, fun a => (s a).1, _, b, fun a => hPQ (hmem _ _), hb, he⟩)
    (fun g _ _ b hb hY h hne i f => by
      rw [← Category.comp_id f, ← IsBilimit.total hb, Preadditive.comp_sum]
      exact Finset.sum_eq_zero fun a _ => by
        rw [← Category.assoc, hY a h hne i (f ≫ b.π a), zero_comp])
  refine ⟨γ, fun g X => hPQ, fun g => IsRepresentativeSet.isRepresentativeSimples
    (γ := γ) ⟨hpos, hunit, fun h i => hPQ (hmem h i), hend, ?_, hdec⟩ g⟩
  rintro ⟨h, i⟩ ⟨h', j⟩ hne f
  by_cases hh : h = h'
  · subst hh
    exact horth h i j (fun e => hne (e ▸ rfl)) f
  · exact hzero hh (hmem h i) (hmem h' j) f

end TensorCat.Grading
