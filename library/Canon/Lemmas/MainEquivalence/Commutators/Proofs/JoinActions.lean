import Canon.Lemmas.MainEquivalence.Commutators.LeftActions
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.NaturalCommutators
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.SameLabels
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.SwappedTriples

/-!
# Sheaves act on maps of colours

A functor takes the colours of sheaves to other colours, of which there are more maps.  A sheaf `V`
with the same labels can be joined before such a map.  This is an action of the monoidal category of
sheaves on the maps.

## Main definitions

* `SatakeTheory.MainEquivalence.IsActed`: a map with a sheaf joined before it.
* `SatakeTheory.MainEquivalence.joinAction`: **the action** of sheaves by joins.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement InfinityCat InfinityCat.Operators LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor FactorisationOperad
open LanglandsTheory.RanTuples (Labels wholeObj)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Squares

private theorem conj_conj {C : Type*} [Category* C] {a a' b b' : C} (i : a ≅ b) (i' : a' ≅ b')
    (f : a ⟶ a') : i.hom ≫ (i.inv ≫ f ≫ i'.hom) ≫ i'.inv = f := by
  simp

private theorem conj_comp {C : Type*} [Category* C] {a a' a'' b b' b'' : C} (i : a ≅ b)
    (i' : a' ≅ b') (i'' : a'' ≅ b'') (f : b ⟶ b') (g : b' ⟶ b'') :
    (i.hom ≫ f ≫ i'.inv) ≫ i'.hom ≫ g ≫ i''.inv = i.hom ≫ (f ≫ g) ≫ i''.inv := by
  simp

private theorem comp_eq_of_conj {C : Type*} [Category* C] {a a' b b' c c' d d' : C} (i : a ≅ b)
    (i' : a' ≅ b') (j : c ≅ d) (j' : c' ≅ d') {f : b ⟶ b'} {g : d ⟶ d'} {v : a ⟶ c}
    {v' : a' ⟶ c'} {w : b ⟶ d} {w' : b' ⟶ d'}
    (e : (i.hom ≫ f ≫ i'.inv) ≫ v' = v ≫ j.hom ≫ g ≫ j'.inv) (h : v ≫ j.hom = i.hom ≫ w)
    (h' : v' ≫ j'.hom = i'.hom ≫ w') : f ≫ w' = w ≫ g := by
  have e' := congrArg (i.inv ≫ · ≫ j'.hom) e
  simpa [h', reassoc_of% h] using e'

private theorem associator_comp_of_comp_eq_id {C : Type*} [Category* C] [MonoidalCategory C]
    {u u' v v' a a' x y : C} {t : v' ⊗ a' ⟶ x} {p : x ⟶ v' ⊗ a'} (h : t ≫ p = 𝟙 _)
    {s : u' ⊗ v' ⟶ y} {q : y ⟶ u' ⊗ v'} (h' : s ≫ q = 𝟙 _) (f : u' ⟶ u) (g : v' ⟶ v)
    (l : a' ⟶ a) : ((α_ u' v' a').hom ≫ u' ◁ t) ≫ (f ⊗ₘ p) ≫ u ◁ (g ⊗ₘ l) =
      s ▷ a' ≫ (q ⊗ₘ l) ≫ (f ⊗ₘ g) ▷ a ≫ (α_ u v a).hom := by
  have h₁ : u' ◁ t ≫ (f ⊗ₘ p) ≫ u ◁ (g ⊗ₘ l) = f ⊗ₘ (g ⊗ₘ l) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id, Category.id_comp, reassoc_of% h]
  have h₂ : s ▷ a' ≫ (q ⊗ₘ l) ≫ (f ⊗ₘ g) ▷ a = (f ⊗ₘ g) ⊗ₘ l := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id, Category.id_comp, reassoc_of% h']
  rw [Category.assoc, h₁, reassoc_of% h₂, associator_naturality]

private theorem eq_of_conj_eq_conj {C D : Type*} [Category* C] [Category* D] (S : C ⥤ D)
    {x x' a a' b b' c c' d d' y y' z z' : C} {p : x ≅ a} {p' : x' ≅ a'} {q : a ≅ b} {q' : a' ≅ b'}
    {w : b ≅ c} {w' : b' ≅ c'} {r : x ≅ d} {r' : x' ≅ d'} {s : d ≅ y} {s' : d' ≅ y'} {v : y ≅ z}
    {v' : y' ≅ z'} {t : z ≅ c} {t' : z' ≅ c'}
    (h : p.hom ≫ q.hom ≫ w.hom = r.hom ≫ s.hom ≫ v.hom ≫ t.hom)
    (h' : p'.hom ≫ q'.hom ≫ w'.hom = r'.hom ≫ s'.hom ≫ v'.hom ≫ t'.hom)
    {g : S.obj c ⟶ S.obj c'} {l : S.obj z ⟶ S.obj z'} {l' : S.obj y ⟶ S.obj y'}
    (e : l' ≫ S.map v'.hom = S.map v.hom ≫ l)
    (e' : S.map p.hom ≫ (S.map q.hom ≫ (S.map w.hom ≫ g ≫ S.map w'.inv) ≫ S.map q'.inv) ≫
      S.map p'.inv = S.map r.hom ≫ (S.map s.hom ≫ l' ≫ S.map s'.inv) ≫ S.map r'.inv) :
    g = S.map t.inv ≫ l ≫ S.map t'.hom := by
  have k : t = (r ≪≫ s ≪≫ v).symm ≪≫ p ≪≫ q ≪≫ w := by
    ext
    simp [h]
  have k' : t' = (r' ≪≫ s' ≪≫ v').symm ≪≫ p' ≪≫ q' ≪≫ w' := by
    ext
    simp [h']
  have e₁ := congrArg (S.map (p ≪≫ q ≪≫ w).inv ≫ · ≫ S.map (p' ≪≫ q' ≪≫ w').hom) e'
  have e₂ : l = S.map v.inv ≫ l' ≫ S.map v'.hom := by
    rw [e, ← S.map_comp_assoc, v.inv_hom_id, S.map_id, Category.id_comp]
  rw [k, k', e₂]
  simpa using e₁

end Squares

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*}
  [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} {R : SheafReading hm X W P O}
  {𝒳 : Type*} [Category* 𝒳] {Q : 𝒳 ⥤ FactorisationOperad.{u + 1}} {Φ : 𝒴 ⥤ 𝒳}
  {hΦ : KeepsOperations P Q Φ} {n : ℕ}
  {V A A' A'' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))}

/-- The exterior product of two sheaves with the same labels. -/
def relabelIdTensor (V A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))) :
    (sheafRelabel id).obj V ⊗ (sheafRelabel id).obj A ≅ V ⊗ A :=
  tensorIso (relabelId.app V) (relabelId.app A)

theorem whiskerLeft_relabelIdTensor (V : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n)))
    (a : A ⟶ A') : (sheafRelabel id).obj V ◁ (sheafRelabel id).map a ≫
      (relabelIdTensor V A').hom = (relabelIdTensor V A).hom ≫ V ◁ a := by
  have e : (sheafRelabel id).map a ≫ relabelId.hom.app A' = relabelId.hom.app A ≫ a :=
    relabelId.hom.naturality a
  simp only [relabelIdTensor, tensorIso_hom, Iso.app_hom]
  rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, e,
    Category.id_comp, Category.comp_id]

theorem whiskerRight_relabelIdTensor (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n)))
    {V V' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))} (v : V ⟶ V') :
    (sheafRelabel id).map v ▷ (sheafRelabel id).obj A ≫ (relabelIdTensor V' A).hom =
      (relabelIdTensor V A).hom ≫ v ▷ A := by
  have e : (sheafRelabel id).map v ≫ relabelId.hom.app V' = relabelId.hom.app V ≫ v :=
    relabelId.hom.naturality v
  simp only [relabelIdTensor, tensorIso_hom, Iso.app_hom]
  rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, e,
    Category.id_comp, Category.comp_id]

variable (hΦ) (h : AreJointlySurjective (id : Fin (n + 1) → Fin (n + 1)) id)

/-- The map `f` is the map `r` of images with the sheaf `V` joined before it. -/
def IsActed (V : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n)))
    (r : (colourImage R hΦ n).obj A ⟶ (colourImage R hΦ n).obj A')
    (f : (colourImage R hΦ n).obj (V ⊗ A) ⟶ (colourImage R hΦ n).obj (V ⊗ A')) : Prop :=
  ∀ (E : SheafPair R A V) (E' : SheafPair R A' V),
    (E.image hΦ h (Equiv.swap 0 1)).IsMap (E'.image hΦ h (Equiv.swap 0 1)) r
      ((colourImage R hΦ n).map (relabelIdTensor V A).hom ≫ f ≫
        (colourImage R hΦ n).map (relabelIdTensor V A').inv)

variable {hΦ h}

/-- There is one such map. -/
theorem existsUnique_isActed (hP : HasTuples P) (hQ : HasTuples Q)
    (V : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n)))
    (r : (colourImage R hΦ n).obj A ⟶ (colourImage R hΦ n).obj A') :
    ∃! f, IsActed hΦ h V r f := by
  obtain ⟨E₀⟩ := SheafPair.nonempty R hP A V
  obtain ⟨E₀'⟩ := SheafPair.nonempty R hP A' V
  let i := (colourImage R hΦ n).mapIso (relabelIdTensor V A)
  let i' := (colourImage R hΦ n).mapIso (relabelIdTensor V A')
  obtain ⟨f, hf, hf'⟩ := MemberJoin.existsUnique_isMap hQ (E₀.image hΦ h (Equiv.swap 0 1))
    (E₀'.image hΦ h (Equiv.swap 0 1)) r
  refine ⟨i.inv ≫ f ≫ i'.hom, fun E E' => ?_, fun g hg => ?_⟩
  · exact (conj_conj i i' f).symm ▸
      hf.of_id (E.isMap_image_id hP E₀ _) (E₀'.isMap_image_id hP E' _)
  · rw [← hf' _ (hg E₀ E₀')]
    exact (conj_conj i.symm i'.symm g).symm

/-- Maps of sheaves with a sheaf joined before them. -/
theorem isActed_map (hP : HasTuples P) (V : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n)))
    (a : A ⟶ A') :
    IsActed hΦ h V ((colourImage R hΦ n).map a) ((colourImage R hΦ n).map (V ◁ a)) := by
  intro E E'
  have e : (colourImage R hΦ n).map ((sheafRelabel id).obj V ◁ (sheafRelabel id).map a) =
      (colourImage R hΦ n).map (relabelIdTensor V A).hom ≫ (colourImage R hΦ n).map (V ◁ a) ≫
        (colourImage R hΦ n).map (relabelIdTensor V A').inv := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Category.assoc, ← whiskerLeft_relabelIdTensor,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact e ▸ E.isMap_image hΦ hP h _ E' a

/-- Composites with a sheaf joined before them. -/
theorem IsActed.comp (hP : HasTuples P)
    {r : (colourImage R hΦ n).obj A ⟶ (colourImage R hΦ n).obj A'}
    {q : (colourImage R hΦ n).obj A' ⟶ (colourImage R hΦ n).obj A''} {f g}
    (hf : IsActed hΦ h V r f) (hg : IsActed hΦ h V q g) : IsActed hΦ h V (r ≫ q) (f ≫ g) := by
  intro E E''
  obtain ⟨E'⟩ := SheafPair.nonempty R hP A' V
  exact conj_comp ((colourImage R hΦ n).mapIso (relabelIdTensor V A))
    ((colourImage R hΦ n).mapIso (relabelIdTensor V A'))
    ((colourImage R hΦ n).mapIso (relabelIdTensor V A'')) f g ▸ (hf E E').comp (hg E' E'')

/-- The sheaf that is joined before a map can be changed. -/
theorem IsActed.natural (hP : HasTuples P) (hQ : HasTuples Q)
    {V' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))} (v : V ⟶ V')
    {r : (colourImage R hΦ n).obj A ⟶ (colourImage R hΦ n).obj A'} {f g}
    (hf : IsActed hΦ h V r f) (hg : IsActed hΦ h V' r g) :
    f ≫ (colourImage R hΦ n).map (v ▷ A') = (colourImage R hΦ n).map (v ▷ A) ≫ g := by
  obtain ⟨E⟩ := SheafPair.nonempty R hP A V
  obtain ⟨E'⟩ := SheafPair.nonempty R hP A' V
  obtain ⟨E₁⟩ := SheafPair.nonempty R hP A V'
  obtain ⟨E₁'⟩ := SheafPair.nonempty R hP A' V'
  exact comp_eq_of_conj ((colourImage R hΦ n).mapIso (relabelIdTensor V A))
    ((colourImage R hΦ n).mapIso (relabelIdTensor V A'))
    ((colourImage R hΦ n).mapIso (relabelIdTensor V' A))
    ((colourImage R hΦ n).mapIso (relabelIdTensor V' A'))
    (SheafPair.map_whiskerRight_comp hP hQ (hf E E') (hg E₁ E₁') v)
    ((Functor.map_comp _ _ _).symm.trans ((congrArg (colourImage R hΦ n).map
      (whiskerRight_relabelIdTensor A v)).trans (Functor.map_comp _ _ _)))
    ((Functor.map_comp _ _ _).symm.trans ((congrArg (colourImage R hΦ n).map
      (whiskerRight_relabelIdTensor A' v)).trans (Functor.map_comp _ _ _)))

/-- The exterior product of three sheaves with the same labels. -/
theorem firstIso_relabelIdTensor (U V A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))) :
    (SheafTriple.firstIso (χ := id) (φ := id) (ψ := id) (ω₁ := id) (ω₂ := id) (fun _ => rfl)
        (fun _ => rfl) ((sheafRelabel id).obj U) V A).hom ≫
      (relabelIdTensor U _).hom ≫ U ◁ (relabelIdTensor V A).hom =
    (relabelTensor (χ := id) (φ := id) (ψ := id) (ω₁ := id) (ω₂ := id) (fun _ => rfl)
        (fun _ => rfl) U V).hom ▷ (sheafRelabel id).obj A ≫
      (relabelIdTensor _ A).hom ≫ (relabelIdTensor U V).hom ▷ A ≫ (α_ U V A).hom :=
  associator_comp_of_comp_eq_id (relabelTensor_relabelId id id V A)
    (relabelTensor_relabelId id id U V) (relabelId.hom.app U) (relabelId.hom.app V)
    (relabelId.hom.app A)

/-- **Two sheaves joined before a map.** -/
theorem IsActed.tensor (hP : HasTuples P) (hQ : HasTuples Q)
    {U : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n))}
    {r : (colourImage R hΦ n).obj A ⟶ (colourImage R hΦ n).obj A'} {f g l}
    (hf : IsActed hΦ h V r f) (hg : IsActed hΦ h U f g) (hl : IsActed hΦ h (U ⊗ V) r l) :
    g = (colourImage R hΦ n).map (α_ U V A).inv ≫ l ≫ (colourImage R hΦ n).map (α_ U V A').hom := by
  obtain ⟨F⟩ := SheafPair.nonempty R hP A V
  obtain ⟨F'⟩ := SheafPair.nonempty R hP A' V
  obtain ⟨G⟩ := SheafPair.nonempty R hP ((sheafRelabel id).obj V ⊗ (sheafRelabel id).obj A) U
  obtain ⟨G'⟩ := SheafPair.nonempty R hP ((sheafRelabel id).obj V ⊗ (sheafRelabel id).obj A') U
  obtain ⟨K⟩ := SheafPair.nonempty R hP A ((sheafRelabel id).obj U ⊗ (sheafRelabel id).obj V)
  obtain ⟨K'⟩ := SheafPair.nonempty R hP A' ((sheafRelabel id).obj U ⊗ (sheafRelabel id).obj V)
  have hg' := (isActed_map hP (h := h) U (relabelIdTensor V A).hom).comp hP
    (hg.comp hP (isActed_map hP (h := h) U (relabelIdTensor V A').inv))
  obtain ⟨l', hl', -⟩ := existsUnique_isActed (h := h) hP hQ
    ((sheafRelabel id).obj U ⊗ (sheafRelabel id).obj V) r
  have e := hl'.natural hP hQ (relabelIdTensor U V).hom hl
  have e' := SheafPair.conj_eq_conj hP hQ (h₁ := h) (k₁ := h) (k₃ := h) h (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (hf F F') (hg' G G') (hl' K K')
  exact eq_of_conj_eq_conj (colourImage R hΦ n) (w := whiskerLeftIso U (relabelIdTensor V A))
    (w' := whiskerLeftIso U (relabelIdTensor V A')) (v := whiskerRightIso (relabelIdTensor U V) A)
    (v' := whiskerRightIso (relabelIdTensor U V) A')
    (r := whiskerRightIso (relabelTensor _ _ U V) _)
    (r' := whiskerRightIso (relabelTensor _ _ U V) _) (firstIso_relabelIdTensor U V A)
    (firstIso_relabelIdTensor U V A') e e'

variable (hΦ h) in
/-- **Sheaves act on the maps of images** by joining them first. -/
def joinAction (hP : HasTuples P) (hQ : HasTuples Q) : LeftAction (colourImage R hΦ n) where
  act V _ _ r := (existsUnique_isActed (h := h) hP hQ V r).choose
  act_map V _ _ a :=
    ((existsUnique_isActed (h := h) hP hQ V _).choose_spec.2 _ (isActed_map hP V a)).symm
  act_comp V _ _ _ r q := ((existsUnique_isActed (h := h) hP hQ V _).choose_spec.2 _
    (IsActed.comp hP (existsUnique_isActed (h := h) hP hQ V r).choose_spec.1
      (existsUnique_isActed (h := h) hP hQ V q).choose_spec.1)).symm
  act_natural v _ _ r := IsActed.natural hP hQ v
    (existsUnique_isActed (h := h) hP hQ _ r).choose_spec.1
    (existsUnique_isActed (h := h) hP hQ _ r).choose_spec.1
  act_act _ _ _ _ _ := IsActed.tensor hP hQ
    (existsUnique_isActed (h := h) hP hQ _ _).choose_spec.1
    (existsUnique_isActed (h := h) hP hQ _ _).choose_spec.1
    (existsUnique_isActed (h := h) hP hQ _ _).choose_spec.1

/-- The action is given by joins. -/
theorem isActed_act (hP : HasTuples P) (hQ : HasTuples Q)
    (V : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n)))
    (r : (colourImage R hΦ n).obj A ⟶ (colourImage R hΦ n).obj A') :
    IsActed hΦ h V r ((joinAction hΦ h hP hQ).act V r) :=
  (existsUnique_isActed hP hQ V r).choose_spec.1

end SatakeTheory.MainEquivalence
