import Canon.Lemmas.MainEquivalence.Reducible.LabelMaps
import Canon.Lemmas.MainEquivalence.Reducible.LabelTelescopes

/-!
# Products of labels with telescopes

Let `A` be a telescope of sums of invariants of products of labels.  Two homological functors that
agree on all products of labels, with the maps that are built from labels, agree on the products of
labels with `A`.

## Main results

* `SatakeTheory.MainEquivalence.LabelTelescope.hom_ext_tensor`: maps out of the values at a product
  with a telescope.
* `SatakeTheory.MainEquivalence.LabelTelescope.exists_iso_tensor`: functors that agree on products
  with a telescope.
* `SatakeTheory.MainEquivalence.isLabelMap_permPow`: the permutations of the factors of a power are
  built from labels.
* `SatakeTheory.MainEquivalence.isLabelMap_moveLabel`: the maps that move a label are built from
  labels.
* `SatakeTheory.MainEquivalence.LabelTelescope.exists_agree`: functors that agree on labels.
-/

noncomputable section

universe w t v' v u' u

open CategoryTheory Limits MonoidalCategory Pretriangulated BraidRep Functor.LaxMonoidal
  Functor.OplaxMonoidal SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

section Squares

variable {𝒞 𝒰 : Type*} [Category* 𝒞] [Category* 𝒰] {F F' : 𝒞 ⥤ 𝒰} {X Y X' Y' : 𝒞}

/-- Squares, conjugated with isomorphisms. -/
private theorem map_comp_conj {i : X' ≅ X} {i' : Y' ≅ Y} {f : X ⟶ Y} {a : F.obj X' ⟶ F'.obj X'}
    {b : F.obj Y' ⟶ F'.obj Y'}
    (h : F.map (i.hom ≫ f ≫ i'.inv) ≫ b = a ≫ F'.map (i.hom ≫ f ≫ i'.inv)) :
    F.map f ≫ F.map i'.inv ≫ b ≫ F'.map i'.hom =
      (F.map i.inv ≫ a ≫ F'.map i.hom) ≫ F'.map f := by
  simpa using congrArg (fun x => F.map i.inv ≫ x ≫ F'.map i'.hom) h

/-- Squares, composed with an isomorphism. -/
private theorem map_iso_comp {i : X' ≅ X} {f : X ⟶ Y} {a : F.obj X' ⟶ F'.obj X'}
    {b : F.obj Y ⟶ F'.obj Y} (h : F.map f ≫ b = (F.map i.inv ≫ a ≫ F'.map i.hom) ≫ F'.map f) :
    F.map (i.hom ≫ f) ≫ b = a ≫ F'.map (i.hom ≫ f) := by
  simp [h]

/-- Squares for isomorphic functors. -/
private theorem map_comp_of_iso {G G' : 𝒞 ⥤ 𝒰} (α : G ≅ F) (α' : G' ≅ F') {f : X ⟶ Y}
    {a : F.obj X ⟶ F'.obj X} {b : F.obj Y ⟶ F'.obj Y} (h : F.map f ≫ b = a ≫ F'.map f) :
    G.map f ≫ α.hom.app Y ≫ b ≫ α'.inv.app Y =
      (α.hom.app X ≫ a ≫ α'.inv.app X) ≫ G'.map f := by
  simp [reassoc_of% h]

end Squares

section Tensor

variable {𝒟 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] {𝒞 : Type u} [Category.{v} 𝒞]
  [MonoidalCategory 𝒞] [SymmetricCategory 𝒞] {Ψ : 𝒟 ⥤ 𝒞} [Ψ.OplaxMonoidal] {J : 𝒟} {C : 𝒞}
  {ι : Ψ.obj J ⟶ C} {𝒯 : Type u'} [Category.{v'} 𝒯] [Preadditive 𝒯] [HasZeroObject 𝒯]
  [HasShift 𝒯 ℤ] [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive] [Pretriangulated 𝒯] [HasCoproducts.{w} 𝒯]
  {Q : 𝒞 ⥤ 𝒯} {A : 𝒞} (T : LabelTelescope.{w} ι Q (Q.obj A))
  (F F' : 𝒯 ⥤ AddCommGrpCat.{t}) [F.IsHomological] [F'.IsHomological]
  [PreservesColimitsOfShape (Discrete ℕ) F] [PreservesColimitsOfShape (Discrete ℕ) F']
  [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) F]
  [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) F'] [IsIdempotentComplete 𝒯]
  [HasColimitsOfShape (Discrete ℕ) 𝒯] (h𝒯 : ∀ n : ℕ, n ≠ 0 → ∀ X : 𝒯, IsIso (n • 𝟙 X))
  {P : 𝒞} {t : 𝒯 ⥤ 𝒯} [t.CommShift ℤ] [t.IsTriangulated] [PreservesColimitsOfShape (Discrete ℕ) t]
  [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) t] (τ : Q ⋙ t ≅ tensorRight P ⋙ Q)

include h𝒯 τ in
/-- Maps out of the values at a product with a telescope are determined on the parts of the
telescope. -/
theorem LabelTelescope.hom_ext_tensor [Q.Full] {B : AddCommGrpCat} {f g : F.obj (Q.obj (A ⊗ P)) ⟶ B}
    (h : ∀ m n (r : (labelProducts Ψ C n).obj (T.label m) ⟶ A), Q.map r = T.toPart m n ≫ T.proj m →
      F.map (Q.map (r ▷ P)) ≫ f = F.map (Q.map (r ▷ P)) ≫ g) : f = g := by
  refine (cancel_epi (F.map (τ.hom.app A))).1 (T.hom_ext (t ⋙ F) h𝒯 fun m n => ?_)
  obtain ⟨r, hr⟩ := Q.map_surjective (T.toPart m n ≫ T.proj m)
  have h' : F.map (t.map (Q.map r)) ≫ F.map (τ.hom.app A) =
      F.map (τ.hom.app _) ≫ F.map (Q.map (r ▷ P)) := (Functor.isoWhiskerRight τ F).hom.naturality r
  rw [← hr, Functor.comp_map, reassoc_of% h', reassoc_of% h', h m n r hr]

include h𝒯 τ in
/-- **Functors that agree on products of labels with `P`** agree on the products of `P` with
telescopes of sums of invariants. -/
theorem LabelTelescope.exists_iso_tensor
    {Φ : ∀ n, labelProducts Ψ C n ⋙ tensorRight P ⋙ Q ⋙ F ≅
      labelProducts Ψ C n ⋙ tensorRight P ⋙ Q ⋙ F'}
    (hΦ : ∀ n K (σ : Equiv.Perm (Fin n)),
      F.map (Q.map ((Ψ.obj K ◁ (permPow C n σ).hom) ▷ P)) ≫ (Φ n).hom.app K =
        (Φ n).hom.app K ≫ F'.map (Q.map ((Ψ.obj K ◁ (permPow C n σ).hom) ▷ P)))
    (hΦ' : ∀ n K, F.map (Q.map (moveLabel ι n K ▷ P)) ≫ (Φ (n + 1)).hom.app K =
      (Φ n).hom.app (K ⊗ J) ≫ F'.map (Q.map (moveLabel ι n K ▷ P))) :
    ∃ Θ : F.obj (Q.obj (A ⊗ P)) ≅ F'.obj (Q.obj (A ⊗ P)),
      ∀ m n (r : (labelProducts Ψ C n).obj (T.label m) ⟶ A), Q.map r = T.toPart m n ≫ T.proj m →
        F.map (Q.map (r ▷ P)) ≫ Θ.hom = (Φ n).hom.app (T.label m) ≫ F'.map (Q.map (r ▷ P)) := by
  let α := Functor.isoWhiskerRight τ F
  let α' := Functor.isoWhiskerRight τ F'
  obtain ⟨Θ, hΘ⟩ := T.exists_iso_toPart (t ⋙ F) (t ⋙ F') h𝒯
    (Φ := fun n => Functor.isoWhiskerLeft (labelProducts Ψ C n) α ≪≫ Φ n ≪≫
      Functor.isoWhiskerLeft (labelProducts Ψ C n) α'.symm)
    (fun n K σ => map_comp_of_iso α α' (hΦ n K σ)) (fun n K => map_comp_of_iso α α' (hΦ' n K))
  refine ⟨α.symm.app A ≪≫ Θ ≪≫ α'.app A, fun m n r hr => ?_⟩
  refine (map_comp_of_iso (f := r) α.symm α'.symm (hr ▸ hΘ m n)).trans ?_
  simp

end Tensor

section Labels

variable {𝒟 𝒲 𝒥 𝒞 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] [Category* 𝒲]
  [MonoidalCategory 𝒲] [Category* 𝒥] [Category* 𝒞] [MonoidalCategory 𝒞]
  [SymmetricCategory 𝒞] {Ψ : 𝒟 ⥤ 𝒞} [Ψ.Monoidal] {C : 𝒲 ⥤ 𝒞} [C.OplaxMonoidal] {e : 𝒥 ⥤ 𝒟}
  {j : 𝒥 ⥤ 𝒲} {ι : e ⋙ Ψ ⟶ j ⋙ C} (W : 𝒲)

/-- The exchanges of two neighbours in a power are built from labels. -/
private theorem isLabelMap_gen : ∀ (n : ℕ) (i : Fin n),
    IsLabelMap ι (s := movingPower W (n + 1)) (t := movingPower W (n + 1))
      ((movingPowerIso Ψ C W (n + 1)).hom ≫ (gen (C.obj W) n i).hom ≫
        (movingPowerIso Ψ C W (n + 1)).inv)
  | n + 1, i => by
    induction i using Fin.cases with
    | zero =>
      let p := movingPowerIso Ψ C W n
      have h : C.obj W ◁ C.obj W ◁ p.hom ≫ (braidFirst (C.obj W) (tensorPow (C.obj W) n)).hom ≫
          C.obj W ◁ C.obj W ◁ p.inv =
            (α_ _ _ _).inv ≫ ((β_ _ _).hom ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom := by
        rw [braidFirst_hom, Category.assoc, Category.assoc, associator_inv_naturality_right_assoc,
          whisker_exchange_assoc, associator_naturality_right_assoc, ← whiskerLeft_comp,
          ← whiskerLeft_comp, p.hom_inv_id, whiskerLeft_id, whiskerLeft_id, Category.comp_id,
          tensorHom_id]
      exact (congrArg (IsLabelMap ι) h).mpr (.comp (.associator_inv _ _ _)
        (.comp (.tensor (.braiding _ _) (.id _)) (.associator _ _ _)))
    | succ i =>
      have h := (IsLabelMap.id (ι := ι) (movingLabel W)).tensor (isLabelMap_gen n i)
      rwa [id_tensorHom, whiskerLeft_comp, whiskerLeft_comp] at h

/-- The permutations of the factors of a power are built from labels. -/
theorem isLabelMap_permPow (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    IsLabelMap ι (s := movingPower W n) (t := movingPower W n) ((movingPowerIso Ψ C W n).hom ≫
      (permPow (C.obj W) n σ).hom ≫ (movingPowerIso Ψ C W n).inv) := by
  have h₁ (n : ℕ) : IsLabelMap ι (s := movingPower W n) (t := movingPower W n)
      ((movingPowerIso Ψ C W n).hom ≫ (permPow (C.obj W) n 1).hom ≫
        (movingPowerIso Ψ C W n).inv) := by
    rw [map_one]
    refine (congrArg (IsLabelMap ι) ?_).mpr (.id _)
    exact (congrArg _ (Category.id_comp _)).trans (Iso.hom_inv_id _)
  cases n with
  | zero => exact Subsingleton.elim σ 1 ▸ h₁ 0
  | succ n =>
    induction σ using perm_induction with
    | swap i =>
      rw [permPow_swap_castSucc]
      exact isLabelMap_gen W n i
    | one => exact h₁ _
    | mul σ τ hσ hτ =>
      refine (congrArg (IsLabelMap ι) ?_).mp (hτ.comp hσ)
      rw [map_mul, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
      exact congrArg _ (Category.assoc _ _ _).symm

/-- The maps that move a label are built from labels. -/
theorem isLabelMap_moveLabel (n : ℕ) (K : 𝒟) (J : 𝒥) :
    IsLabelMap ι (s := .tensor (fixedLabel (K ⊗ e.obj J)) (movingPower (j.obj J) n))
      (t := .tensor (fixedLabel K) (movingPower (j.obj J) (n + 1)))
      (Ψ.obj (K ⊗ e.obj J) ◁ (movingPowerIso Ψ C (j.obj J) n).hom ≫
        moveLabel (Ψ := Ψ) (J := e.obj J) (ι.app J) n K ≫
          Ψ.obj K ◁ (movingPowerIso Ψ C (j.obj J) (n + 1)).inv) := by
  let p := movingPowerIso Ψ C (j.obj J) n
  let i : Ψ.obj (e.obj J) ⟶ C.obj (j.obj J) := ι.app J
  have h : Ψ.obj (K ⊗ e.obj J) ◁ p.hom ≫ ((δ Ψ K (e.obj J) ≫ Ψ.obj K ◁ i) ▷ _ ≫
      (α_ _ _ _).hom) ≫ Ψ.obj K ◁ C.obj (j.obj J) ◁ p.inv =
        ((δ Ψ K (e.obj J) ≫ (𝟙 _ ⊗ₘ i)) ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom := by
    rw [Category.assoc, whisker_exchange_assoc, ← associator_naturality_right,
      ← whiskerLeft_comp_assoc, p.hom_inv_id, id_tensorHom, tensorHom_id, whiskerLeft_id,
      Category.id_comp]
  exact (congrArg (IsLabelMap ι (s := .tensor (fixedLabel (K ⊗ e.obj J)) (movingPower (j.obj J) n))
    (t := .tensor (fixedLabel K) (movingPower (j.obj J) (n + 1)))) h).mpr
      (.comp (.tensor (.comp (.comul _ _) (.tensor (.id _) (.insert J))) (.id _))
        (.associator (fixedLabel K) (movingLabel (j.obj J)) (movingPower (j.obj J) n)))

/-- Maps that are built from labels, times a product of labels. -/
private theorem IsLabelMap.whiskerRight {v v' : FreeMonoidalCategory (𝒟 ⊕ 𝒲)} {X Y : 𝒞}
    {i : labelProduct Ψ C v ≅ X} {i' : labelProduct Ψ C v' ≅ Y} {f : X ⟶ Y}
    (hf : IsLabelMap ι (i.hom ≫ f ≫ i'.inv)) (s : FreeMonoidalCategory (𝒟 ⊕ 𝒲)) :
    IsLabelMap ι (s := .tensor v s) (t := .tensor v' s)
      (i.hom ▷ labelProduct Ψ C s ≫ f ▷ labelProduct Ψ C s ≫ i'.inv ▷ labelProduct Ψ C s) := by
  have h := hf.tensor (.id s)
  rwa [tensorHom_id, comp_whiskerRight, comp_whiskerRight] at h

end Labels

section Agree

variable {𝒟 𝒲 𝒥 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] [Category* 𝒲]
  [MonoidalCategory 𝒲] [Category* 𝒥] {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞]
  [SymmetricCategory 𝒞] {Ψ : 𝒟 ⥤ 𝒞} [Ψ.Monoidal] {C : 𝒲 ⥤ 𝒞} [C.OplaxMonoidal] {e : 𝒥 ⥤ 𝒟}
  {j : 𝒥 ⥤ 𝒲} {ι : e ⋙ Ψ ⟶ j ⋙ C} {J : 𝒥}
  {𝒯 : Type u'} [Category.{v'} 𝒯] [Preadditive 𝒯] [HasZeroObject 𝒯]
  [HasShift 𝒯 ℤ] [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive] [Pretriangulated 𝒯] [HasCoproducts.{w} 𝒯]
  {Q : 𝒞 ⥤ 𝒯} {A : 𝒞}
  (F F' : 𝒯 ⥤ AddCommGrpCat.{t}) [F.IsHomological] [F'.IsHomological]
  [PreservesColimitsOfShape (Discrete ℕ) F] [PreservesColimitsOfShape (Discrete ℕ) F']
  [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) F]
  [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) F']

/-- **Functors that agree on labels** agree on the products of labels with a telescope of
labels, and with the maps from the parts of the telescope. -/
theorem LabelTelescope.exists_agree [Q.Full] [IsIdempotentComplete 𝒯]
    [HasColimitsOfShape (Discrete ℕ) 𝒯]
    (h𝒯 : ∀ n : ℕ, n ≠ 0 → ∀ X : 𝒯, IsIso (n • 𝟙 X))
    -- tensoring is exact
    (hQ : ∀ P : 𝒞, ∃ (t : 𝒯 ⥤ 𝒯) (_ : t.CommShift ℤ), t.IsTriangulated ∧
      PreservesColimitsOfShape (Discrete ℕ) t ∧
        PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) t ∧ Nonempty (Q ⋙ t ≅ tensorRight P ⋙ Q))
    (T : LabelTelescope.{w} (Ψ := Ψ) (J := e.obj J) (ι.app J) Q (Q.obj A))
    (h : AgreeOnLabels ι (Q ⋙ F) (Q ⋙ F')) :
    ∃ (φ : ∀ s, F.obj (Q.obj (labelProduct Ψ C s)) ≅ F'.obj (Q.obj (labelProduct Ψ C s)))
      (Θ : ∀ s, F.obj (Q.obj (A ⊗ labelProduct Ψ C s)) ≅ F'.obj (Q.obj (A ⊗ labelProduct Ψ C s))),
      (∀ {s t} {f : labelProduct Ψ C s ⟶ labelProduct Ψ C t}, IsLabelMap ι f →
        F.map (Q.map f) ≫ (φ t).hom = (φ s).hom ≫ F'.map (Q.map f) ∧
          F.map (Q.map (A ◁ f)) ≫ (Θ t).hom = (Θ s).hom ≫ F'.map (Q.map (A ◁ f))) ∧
      ∀ (m n s) (r : Ψ.obj (T.label m) ⊗ labelProduct Ψ C (movingPower (j.obj J) n) ⟶ A),
        Q.map (Ψ.obj (T.label m) ◁ (movingPowerIso Ψ C (j.obj J) n).inv ≫ r) =
          T.toPart m n ≫ T.proj m →
        F.map (Q.map (r ▷ labelProduct Ψ C s)) ≫ (Θ s).hom =
          (φ (.tensor (.tensor (fixedLabel (T.label m)) (movingPower (j.obj J) n)) s)).hom ≫
            F'.map (Q.map (r ▷ labelProduct Ψ C s)) := by
  obtain ⟨φ, hφ⟩ := h
  let L := labelProducts Ψ (C.obj (j.obj J))
  let q (n : ℕ) := movingPowerIso Ψ C (j.obj J) n
  let a (n : ℕ) (K : 𝒟) : FreeMonoidalCategory (𝒟 ⊕ 𝒲) :=
    .tensor (fixedLabel K) (movingPower (j.obj J) n)
  let p (n : ℕ) (K : 𝒟) : labelProduct Ψ C (a n K) ≅ (L n).obj K := whiskerLeftIso (Ψ.obj K) (q n)
  let i (s) (n : ℕ) (K : 𝒟) : labelProduct Ψ C (.tensor (a n K) s) ≅
      (L n).obj K ⊗ labelProduct Ψ C s := whiskerRightIso (p n K) (labelProduct Ψ C s)
  have hp {n n' : ℕ} {K K' : 𝒟} {f : (L n).obj K ⟶ (L n').obj K'}
      (hf : IsLabelMap ι ((p n K).hom ≫ f ≫ (p n' K').inv)) (s) :=
    map_comp_conj (F := Q ⋙ F) (F' := Q ⋙ F') (i := i s n K) (i' := i s n' K')
      (f := f ▷ labelProduct Ψ C s) (hφ (hf.whiskerRight s))
  have hnat (n : ℕ) {K K' : 𝒟} (g : K ⟶ K') :
      IsLabelMap ι (s := a n K) (t := a n K') ((p n K).hom ≫ (L n).map g ≫ (p n K').inv) := by
    have h : (p n K).hom ≫ (L n).map g ≫ (p n K').inv = Ψ.map g ⊗ₘ 𝟙 _ := by
      change Ψ.obj K ◁ (q n).hom ≫ Ψ.map g ▷ _ ≫ Ψ.obj K' ◁ (q n).inv = _
      rw [whisker_exchange_assoc, ← whiskerLeft_comp, (q n).hom_inv_id, whiskerLeft_id,
        Category.comp_id, tensorHom_id]
    exact h ▸ .tensor (.fixed g) (.id _)
  have hperm (n : ℕ) (K : 𝒟) (σ : Equiv.Perm (Fin n)) : IsLabelMap ι (s := a n K) (t := a n K)
      ((p n K).hom ≫ Ψ.obj K ◁ (permPow _ n σ).hom ≫ (p n K).inv) := by
    have h := (IsLabelMap.id (ι := ι) (fixedLabel K)).tensor (isLabelMap_permPow (j.obj J) n σ)
    rwa [id_tensorHom, whiskerLeft_comp, whiskerLeft_comp] at h
  let Φ (s) (n : ℕ) : L n ⋙ tensorRight (labelProduct Ψ C s) ⋙ Q ⋙ F ≅
      L n ⋙ tensorRight (labelProduct Ψ C s) ⋙ Q ⋙ F' :=
    NatIso.ofComponents (fun K => (Q ⋙ F).mapIso (i s n K).symm ≪≫ φ (.tensor (a n K) s) ≪≫
      (Q ⋙ F').mapIso (i s n K)) fun g => hp (hnat n g) s
  choose t _ _ _ _ τ using fun s => hQ (labelProduct Ψ C s)
  choose Θ hΘ using fun s => T.exists_iso_tensor F F' h𝒯 (τ s).some (Φ := Φ s)
    (fun n K σ => hp (hperm n K σ) s) (fun n K => hp (isLabelMap_moveLabel n K J) s)
  refine ⟨φ, Θ, fun {s s'} f hf => ⟨hφ hf, ?_⟩, fun m n s r hr => ?_⟩
  · refine T.hom_ext_tensor F h𝒯 (τ s).some fun m n r hr => ?_
    let K := T.label m
    let g := (L n).obj K ◁ f
    have h : (i s n K).hom ≫ g ≫ (i s' n K).inv = 𝟙 _ ⊗ₘ f := by
      change (p n K).hom ▷ _ ≫ _ ≫ (p n K).inv ▷ _ = _
      rw [← whisker_exchange_assoc, ← comp_whiskerRight, (p n K).hom_inv_id, id_whiskerRight,
        Category.comp_id, id_tensorHom]
    have h₁ : F.map (Q.map g) ≫ (Φ s' n).hom.app K = (Φ s n).hom.app K ≫ F'.map (Q.map g) :=
      map_comp_conj (F := Q ⋙ F) (F' := Q ⋙ F') (hφ (h ▸ .tensor (.id (a n K)) hf))
    have h₂ (G : 𝒯 ⥤ AddCommGrpCat.{t}) :
        G.map (Q.map (r ▷ labelProduct Ψ C s)) ≫ G.map (Q.map (A ◁ f)) =
          G.map (Q.map g) ≫ G.map (Q.map (r ▷ labelProduct Ψ C s')) := by
      rw [← G.map_comp, ← G.map_comp, ← Q.map_comp, ← Q.map_comp]
      exact congrArg (fun x => G.map (Q.map x)) (whisker_exchange r f).symm
    rw [reassoc_of% h₂ F, hΘ s' m n r hr, reassoc_of% h₁, reassoc_of% hΘ s m n r hr, h₂]
  · have h : (i s n (T.label m)).hom ≫ (Ψ.obj (T.label m) ◁ (q n).inv ≫ r) ▷ labelProduct Ψ C s =
        r ▷ labelProduct Ψ C s :=
      (comp_whiskerRight _ _ _).symm.trans
        (congrArg (· ▷ _) ((p n (T.label m)).hom_inv_id_assoc r))
    exact h ▸ map_iso_comp (F := Q ⋙ F) (F' := Q ⋙ F') (hΘ s m n _ hr)

end Agree

end SatakeTheory.MainEquivalence

end
