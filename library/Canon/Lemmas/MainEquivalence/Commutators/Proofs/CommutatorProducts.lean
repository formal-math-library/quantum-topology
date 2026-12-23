import Canon.Lemmas.MainEquivalence.Commutators.Proofs.TripleMaps

/-!
# Commutators with exterior products

The commutator of a map `κ` with the exterior product of two sheaves is the sum of those with the
sheaves, each of them tensored with the other sheaf.

## Main results

* `SatakeTheory.MainEquivalence.IsCommutator.exists_isMap`: commutators on any tuples.
* `SatakeTheory.MainEquivalence.SheafPair.isMap_image_sub`,
  `SatakeTheory.MainEquivalence.SheafPair.isMap_imageSnd_sub`: maps of joins are additive.
* `SatakeTheory.MainEquivalence.IsCommutator.tensor`: **the Leibniz rule**.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement InfinityCat InfinityCat.Operators
  LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor FactorisationOperad
open CategoryTheory.Functor (BaseChange)
open CategoryTheory.Functor.LaxMonoidal
open LanglandsTheory.RanTuples (Labels wholeObj)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)
open FactorisationColour (whole)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {r s t l n : ℕ} {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*}
  [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} {R : SheafReading hm X W P O}
  {𝒳 : Type*} [Category* 𝒳] {Q : 𝒳 ⥤ FactorisationOperad.{u + 1}} {Φ : 𝒴 ⥤ 𝒳}
  {hΦ : KeepsOperations P Q Φ}
  {A A' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))}
  {V V' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} s))}
  {U : ColoursQCoh hm (spreadPrestack X W (Labels.{u} t))}

section Pairs

variable {φ : Fin (r + 1) → Fin (n + 1)} {ψ : Fin (s + 1) → Fin (n + 1)}
  {h : AreJointlySurjective φ ψ}

/-- The image of a join does not depend on the tuple. -/
theorem SheafPair.isMap_image_id (hP : HasTuples P) (E E' : SheafPair R A V)
    (o : Equiv.Perm (Fin 2)) : (E.image hΦ h o).IsMap (E'.image hΦ h o) (𝟙 _) (𝟙 _) := by
  have e := E.isMap_image hΦ hP h o E' (𝟙 A)
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, whiskerLeft_id,
    CategoryTheory.Functor.map_id] at e
  exact e

variable [Preadditive (Q.Fiber (wholeObj.{u} n))]
  {κ : (colourImage R hΦ r).obj A ⟶ (colourImage R hΦ r).obj A'}
  {d : (sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A ⟶
    (sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A'}

/-- **Commutators** can be computed on any tuples. -/
theorem IsCommutator.exists_isMap (hP : HasTuples P) (hd : IsCommutator hΦ V h κ d)
    (E : SheafPair R A V) (E' : SheafPair R A' V) :
    ∃ f g : (colourImage R hΦ n).obj _ ⟶ (colourImage R hΦ n).obj _,
      (E.image hΦ h (Equiv.swap 0 1)).IsMap (E'.image hΦ h (Equiv.swap 0 1)) κ f ∧
        (E.image hΦ h (Equiv.refl _)).IsMap (E'.image hΦ h (Equiv.refl _)) κ g ∧
          (colourImage R hΦ n).map d = f - g := by
  obtain ⟨E₀, E₀', f, g, hf, hg, e⟩ := hd
  exact ⟨f, g, hf.of_id (E.isMap_image_id hP E₀ _) (E₀'.isMap_image_id hP E' _),
    hg.of_id (E.isMap_image_id hP E₀ _) (E₀'.isMap_image_id hP E' _), e⟩

end Pairs

namespace SheafTriple

/-- There is such a map. -/
theorem exists_isMap (hQ : HasTuples Q) (E : SheafTriple R A V U) (E' : SheafTriple R A' V U)
    (κ : (colourImage R hΦ r).obj A ⟶ (colourImage R hΦ r).obj A') :
    ∃ τ, IsMap hΦ E E' κ τ := by
  obtain ⟨τ, ⟨hτ, e⟩, -⟩ := hQ.hasMembers (𝟙 (tripleColours r s t))
    ((Functor.congr_obj hΦ.comp_eq _).trans E.obj_tuple)
    ((Functor.congr_obj hΦ.comp_eq _).trans E'.obj_tuple)
    (E := fun a : Fin 3 => match a with
      | 0 => Φ.obj ((R.colour r).obj A')
      | 1 => Φ.obj ((R.colour s).obj V)
      | 2 => Φ.obj ((R.colour t).obj U))
    (fun a : Fin 3 => match a with
      | 0 => Φ.map E'.fst
      | 1 => Φ.map E'.snd
      | 2 => Φ.map E'.trd)
    (fun a : Fin 3 => match a with
      | 0 => hΦ.keepsAt _ _ _ E'.isStronglyCocartesian_fst
      | 1 => hΦ.keepsAt _ _ _ E'.isStronglyCocartesian_snd
      | 2 => hΦ.keepsAt _ _ _ E'.isStronglyCocartesian_trd)
    (fun a : Fin 3 => match a with
      | 0 => Φ.map E.fst ≫ κ.1
      | 1 => Φ.map E.snd
      | 2 => Φ.map E.trd)
    (fun a : Fin 3 => match a with
      | 0 => isHomLift_comp (hΦ.isHomLift E.isStronglyCocartesian_fst.toIsHomLift) κ.2
          ((Category.id_comp _).trans (Category.comp_id _).symm)
      | 1 => isHomLift_congr (hΦ.isHomLift E.isStronglyCocartesian_snd.toIsHomLift)
          (Category.id_comp _).symm
      | 2 => isHomLift_congr (hΦ.isHomLift E.isStronglyCocartesian_trd.toIsHomLift)
          (Category.id_comp _).symm)
  exact ⟨τ, hτ, e (0 : Fin 3), e (1 : Fin 3), e (2 : Fin 3)⟩

variable {ω₁ : Fin (r + 1) → Fin (n + 1)} {ω₂ : Fin (s + 1) → Fin (n + 1)}
  {ω₃ : Fin (t + 1) → Fin (n + 1)}

/-- The exterior product is universal. -/
theorem isUniversalArrow_op (E : SheafTriple R A V U) :
    IsUniversalArrow (O n) (E.op ω₁ ω₂ ω₃) :=
  OpTo.isUniversalArrow_tensor _ (OpTo.isUniversalArrow_tensor _
    (SheafOp.isUniversalArrow_ofPart R E.isStronglyCocartesian_trd)
    (SheafOp.isUniversalArrow_ofPart R E.isStronglyCocartesian_snd))
    (SheafOp.isUniversalArrow_ofPart R E.isStronglyCocartesian_fst)

/-- A map of three colours gives maps of their joins in all orders. -/
theorem exists_isJoinMap {E : SheafTriple R A V U} {E' : SheafTriple R A' V U}
    {κ : (colourImage R hΦ r).obj A ⟶ (colourImage R hΦ r).obj A'}
    {τ : Φ.obj E.tuple ⟶ Φ.obj E'.tuple} (hτ : IsMap hΦ E E' κ τ)
    (f : tripleLabels.{u} ω₁ ω₂ ω₃ ⟶ CommonLabels.whole n)
    (hf : ∀ a : Fin 3, f.1.index a = some (0 : Fin 1)) :
    ∃ m, IsJoinMap hΦ ω₁ ω₂ ω₃ E E' τ f.1 m := by
  obtain ⟨c, ⟨rfl, hc⟩, -⟩ := E.existsUnique_total hf
  obtain ⟨c', ⟨hb, hc'⟩, -⟩ := E'.existsUnique_total hf
  have h := SheafOp.isStronglyCocartesian_of_ofHom R (f := c) (hc ▸ E.isUniversalArrow_op)
  have h' := SheafOp.isStronglyCocartesian_of_ofHom R (f := c') (hc' ▸ E'.isUniversalArrow_op)
  obtain ⟨m, hm, e⟩ := exists_fac (hΦ.keepsAt _ _ _ h) (isHomLift_comp hτ.1
    (hΦ.isHomLift h'.toIsHomLift) rfl) (g := 𝟙 _)
    ((Category.id_comp _).trans ((congrArg Subtype.val hb).trans (Category.comp_id _).symm))
  exact ⟨⟨m, hm⟩, c, c', ⟨rfl, hc⟩, ⟨congrArg Subtype.val hb, hc'⟩, e⟩

end SheafTriple

section Leibniz

variable {l₁ l₂ l₃ : ℕ} {φ₁ : Fin (r + 1) → Fin (l₁ + 1)} {ψ₁ : Fin (s + 1) → Fin (l₁ + 1)}
  {h₁ : AreJointlySurjective φ₁ ψ₁} {φ₂ : Fin (r + 1) → Fin (l₂ + 1)}
  {ψ₂ : Fin (t + 1) → Fin (l₂ + 1)} {h₂ : AreJointlySurjective φ₂ ψ₂}
  {φ₃ : Fin (s + 1) → Fin (l₃ + 1)} {ψ₃ : Fin (t + 1) → Fin (l₃ + 1)}
  (h₃ : AreJointlySurjective φ₃ ψ₃) {χ₁ : Fin (l₁ + 1) → Fin (n + 1)}
  {χ₂ : Fin (l₂ + 1) → Fin (n + 1)} {χ₃ : Fin (l₃ + 1) → Fin (n + 1)}
  {ω₁ : Fin (r + 1) → Fin (n + 1)} {ω₂ : Fin (s + 1) → Fin (n + 1)}
  {ω₃ : Fin (t + 1) → Fin (n + 1)} (k₁ : AreJointlySurjective χ₁ ω₃)
  (k₂ : AreJointlySurjective ω₂ χ₂) (k₃ : AreJointlySurjective ω₁ χ₃)
  (e₁ : ∀ i, χ₁ (φ₁ i) = ω₁ i) (e₁' : ∀ i, χ₁ (ψ₁ i) = ω₂ i)
  (e₂ : ∀ i, χ₂ (φ₂ i) = ω₁ i) (e₂' : ∀ i, χ₂ (ψ₂ i) = ω₃ i)
  (e₃ : ∀ i, χ₃ (φ₃ i) = ω₂ i) (e₃' : ∀ i, χ₃ (ψ₃ i) = ω₃ i)
  {κ : (colourImage R hΦ r).obj A ⟶ (colourImage R hΦ r).obj A'}
  {v : (sheafRelabel ψ₁).obj V ⊗ (sheafRelabel φ₁).obj A ⟶
    (sheafRelabel ψ₁).obj V ⊗ (sheafRelabel φ₁).obj A'}
  {w : (sheafRelabel ψ₂).obj U ⊗ (sheafRelabel φ₂).obj A ⟶
    (sheafRelabel ψ₂).obj U ⊗ (sheafRelabel φ₂).obj A'}
  [∀ n, Preadditive (Q.Fiber (wholeObj.{u} n))]
  [∀ n, HasFiniteCoproducts (Q.Fiber (wholeObj.{u} n))]
  {φ : Fin (r + 1) → Fin (n + 1)} {ψ : Fin (s + 1) → Fin (n + 1)}
  {h : AreJointlySurjective φ ψ} {o : Equiv.Perm (Fin 2)}


/-- Maps of joins are additive in the first colour. -/
theorem SheafPair.isMap_image_sub (hQ : HasTuples Q) {E : SheafPair R A V} {E' : SheafPair R A' V}
    (hs : MemberJoin.KeepsMemberSums Q (joinPair.{u + 1} h o) (0 : Fin 2))
    {f f' : (colourImage R hΦ r).obj A ⟶ (colourImage R hΦ r).obj A'}
    {g g' : (colourImage R hΦ n).obj _ ⟶ (colourImage R hΦ n).obj _}
    (hg : (E.image hΦ h o).IsMap (E'.image hΦ h o) f g)
    (hg' : (E.image hΦ h o).IsMap (E'.image hΦ h o) f' g') :
    (E.image hΦ h o).IsMap (E'.image hΦ h o) (f - f') (g - g') := by
  let : Preadditive (Q.Fiber (single ((pairColours.{u + 1} r s).colour (0 : Fin 2)))) :=
    ‹∀ n, Preadditive (Q.Fiber (wholeObj.{u} n))› r
  let : Preadditive (Q.Fiber (single (whole.{u + 1} n true))) :=
    ‹∀ n, Preadditive (Q.Fiber (wholeObj.{u} n))› n
  have : HasFiniteCoproducts (Q.Fiber (single ((pairColours.{u + 1} r s).colour (0 : Fin 2)))) :=
    ‹∀ n, HasFiniteCoproducts (Q.Fiber (wholeObj.{u} n))› r
  exact hg.sub hQ hs hg'

/-- The first colour moved past the second. -/
theorem SheafTriple.sub_eq_first (hP : HasTuples P) (hQ : HasTuples Q)
    (s₁ : MemberJoin.KeepsMemberSums Q (joinPair.{u + 1} k₁ (Equiv.refl _)) (0 : Fin 2))
    (hv : IsCommutator hΦ V h₁ κ v) {E : SheafTriple R A V U} {E' : SheafTriple R A' V U}
    {τ : Φ.obj E.tuple ⟶ Φ.obj E'.tuple} (hτ : IsMap hΦ E E' κ τ) {m₀ m₁}
    (hm₀ : IsJoinMap hΦ ω₁ ω₂ ω₃ E E' τ
      (joinFirst h₁ (Equiv.refl _) ≫ joinPair k₁ (Equiv.refl _)) m₀)
    (hm₁ : IsJoinMap hΦ ω₁ ω₂ ω₃ E E' τ
      (joinFirst h₁ (Equiv.swap 0 1) ≫ joinPair k₁ (Equiv.refl _)) m₁) :
    m₁ - m₀ = (colourImage R hΦ n).map ((firstIso e₁ e₁' _ V A).hom ≫
      (sheafRelabel ω₃).obj U ◁ (sheafRelabel χ₁).map v ≫ (firstIso e₁ e₁' _ V A').inv) := by
  obtain ⟨D⟩ := nonempty_firstJoin (h := h₁) hP E
  obtain ⟨D'⟩ := nonempty_firstJoin (h := h₁) hP E'
  obtain ⟨f, g, hf, hg, e⟩ := hv.exists_isMap hP D.pair D'.pair
  let i := (colourImage R hΦ n).mapIso (firstIso e₁ e₁' ((sheafRelabel ω₃).obj U) V A)
  let i' := (colourImage R hΦ n).mapIso (firstIso e₁ e₁' ((sheafRelabel ω₃).obj U) V A')
  have h₀ := D.isMap hQ hτ D' e₁ e₁' hm₀ hg (g := i.inv ≫ m₀ ≫ i'.hom) (i.hom_inv_id_assoc _)
  have h₁ := D.isMap hQ hτ D' e₁ e₁' hm₁ hf (g := i.inv ≫ m₁ ≫ i'.hom) (i.hom_inv_id_assoc _)
  have h := SheafPair.isMap_image_sub hQ s₁ h₁ h₀
  rw [← e] at h
  have h' := (MemberJoin.existsUnique_isMap hQ _ _ _).unique h
    (D.joined.isMap_image hΦ hP k₁ (Equiv.refl _) D'.joined v)
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, ← h']
  change _ = i.hom ≫ (i.inv ≫ m₁ ≫ i'.hom - i.inv ≫ m₀ ≫ i'.hom) ≫ i'.inv
  simp

/-- Maps of joins are additive in the second colour. -/
theorem SheafPair.isMap_imageSnd_sub (hQ : HasTuples Q) {E : SheafPair R A V}
    {E' : SheafPair R A V'}
    (hs : MemberJoin.KeepsMemberSums Q (joinPair.{u + 1} h o) (1 : Fin 2))
    {f f' : (colourImage R hΦ s).obj V ⟶ (colourImage R hΦ s).obj V'}
    {g g' : (colourImage R hΦ n).obj _ ⟶ (colourImage R hΦ n).obj _}
    (hg : (E.imageSnd hΦ h o).IsMap (E'.imageSnd hΦ h o) f g)
    (hg' : (E.imageSnd hΦ h o).IsMap (E'.imageSnd hΦ h o) f' g') :
    (E.imageSnd hΦ h o).IsMap (E'.imageSnd hΦ h o) (f - f') (g - g') := by
  let : Preadditive (Q.Fiber (single ((pairColours.{u + 1} r s).colour (1 : Fin 2)))) :=
    ‹∀ n, Preadditive (Q.Fiber (wholeObj.{u} n))› s
  let : Preadditive (Q.Fiber (single (whole.{u + 1} n true))) :=
    ‹∀ n, Preadditive (Q.Fiber (wholeObj.{u} n))› n
  have : HasFiniteCoproducts (Q.Fiber (single ((pairColours.{u + 1} r s).colour (1 : Fin 2)))) :=
    ‹∀ n, HasFiniteCoproducts (Q.Fiber (wholeObj.{u} n))› s
  exact hg.sub hQ hs hg'

/-- The first colour moved past the third. -/
theorem SheafTriple.sub_eq_outer (hP : HasTuples P) (hQ : HasTuples Q)
    (s₂ : MemberJoin.KeepsMemberSums Q (joinPair.{u + 1} k₂ (Equiv.refl _)) (1 : Fin 2))
    (hw : IsCommutator hΦ U h₂ κ w) {E : SheafTriple R A V U} {E' : SheafTriple R A' V U}
    {τ : Φ.obj E.tuple ⟶ Φ.obj E'.tuple} (hτ : IsMap hΦ E E' κ τ) {m₁ m₂}
    (hm₁ : IsJoinMap hΦ ω₁ ω₂ ω₃ E E' τ
      (joinOuter h₂ (Equiv.refl _) ≫ joinPair k₂ (Equiv.refl _)) m₁)
    (hm₂ : IsJoinMap hΦ ω₁ ω₂ ω₃ E E' τ
      (joinOuter h₂ (Equiv.swap 0 1) ≫ joinPair k₂ (Equiv.refl _)) m₂) :
    m₂ - m₁ = (colourImage R hΦ n).map ((outerIso e₂ e₂' U _ A).hom ≫
      (sheafRelabel χ₂).map w ▷ (sheafRelabel ω₂).obj V ≫ (outerIso e₂ e₂' U _ A').inv) := by
  obtain ⟨D⟩ := nonempty_outerJoin (h := h₂) hP E
  obtain ⟨D'⟩ := nonempty_outerJoin (h := h₂) hP E'
  obtain ⟨f, g, hf, hg, e⟩ := hw.exists_isMap hP D.pair D'.pair
  let i := (colourImage R hΦ n).mapIso (outerIso e₂ e₂' U ((sheafRelabel ω₂).obj V) A)
  let i' := (colourImage R hΦ n).mapIso (outerIso e₂ e₂' U ((sheafRelabel ω₂).obj V) A')
  have h₁ := D.isMap hQ hτ D' e₂ e₂' hm₁ hg (g := i.inv ≫ m₁ ≫ i'.hom) (i.hom_inv_id_assoc _)
  have h₂ := D.isMap hQ hτ D' e₂ e₂' hm₂ hf (g := i.inv ≫ m₂ ≫ i'.hom) (i.hom_inv_id_assoc _)
  have h := SheafPair.isMap_imageSnd_sub hQ s₂ h₂ h₁
  rw [← e] at h
  have h' := (MemberJoin.existsUnique_isMap hQ _ _ _).unique h
    (D.joined.isMap_imageSnd hΦ hP k₂ (Equiv.refl _) D'.joined w)
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, ← h']
  change _ = i.hom ≫ (i.inv ≫ m₂ ≫ i'.hom - i.inv ≫ m₁ ≫ i'.hom) ≫ i'.inv
  simp

include h₃ in
/-- **Commutators satisfy the Leibniz rule.** -/
theorem IsCommutator.tensor [Preadditive (ColoursQCoh hm (spreadPrestack X W (Labels.{u} n)))]
    [(colourImage R hΦ n).Additive] (hP : HasTuples P) (hQ : HasTuples Q)
    (s₁ : MemberJoin.KeepsMemberSums Q (joinPair.{u + 1} k₁ (Equiv.refl _)) (0 : Fin 2))
    (s₂ : MemberJoin.KeepsMemberSums Q (joinPair.{u + 1} k₂ (Equiv.refl _)) (1 : Fin 2))
    (hv : IsCommutator hΦ V h₁ κ v) (hw : IsCommutator hΦ U h₂ κ w)
    {d : (sheafRelabel χ₃).obj ((sheafRelabel ψ₃).obj U ⊗ (sheafRelabel φ₃).obj V) ⊗
        (sheafRelabel ω₁).obj A ⟶
      (sheafRelabel χ₃).obj ((sheafRelabel ψ₃).obj U ⊗ (sheafRelabel φ₃).obj V) ⊗
        (sheafRelabel ω₁).obj A'}
    (hd : (relabelTensor e₃ e₃' U V).hom ▷ (sheafRelabel ω₁).obj A ≫ d =
      ((SheafTriple.firstIso e₁ e₁' _ V A).hom ≫
          (sheafRelabel ω₃).obj U ◁ (sheafRelabel χ₁).map v ≫
            (SheafTriple.firstIso e₁ e₁' _ V A').inv +
        (SheafTriple.outerIso e₂ e₂' U _ A).hom ≫
          (sheafRelabel χ₂).map w ▷ (sheafRelabel ω₂).obj V ≫
            (SheafTriple.outerIso e₂ e₂' U _ A').inv) ≫
        (relabelTensor e₃ e₃' U V).hom ▷ (sheafRelabel ω₁).obj A') :
    IsCommutator hΦ ((sheafRelabel ψ₃).obj U ⊗ (sheafRelabel φ₃).obj V) k₃ κ d := by
  obtain ⟨E⟩ := SheafTriple.nonempty R A V U hP
  obtain ⟨E'⟩ := SheafTriple.nonempty R A' V U hP
  obtain ⟨τ, hτ⟩ := SheafTriple.exists_isMap hQ E E' κ
  obtain ⟨m₀, hm₀⟩ := SheafTriple.exists_isJoinMap hτ
    (tripleFirst (ω₃ := ω₃) (Equiv.refl _) h₁ e₁ e₁' ≫ pairedJoin k₁ (Equiv.refl _))
    fun a => match a with | 0 => rfl | 1 => rfl | 2 => rfl
  obtain ⟨m₁, hm₁⟩ := SheafTriple.exists_isJoinMap hτ
    (tripleFirst (ω₃ := ω₃) (Equiv.swap 0 1) h₁ e₁ e₁' ≫ pairedJoin k₁ (Equiv.refl _))
    fun a => match a with | 0 => rfl | 1 => rfl | 2 => rfl
  obtain ⟨m₂, hm₂⟩ := SheafTriple.exists_isJoinMap hτ
    (tripleOuter (ω₂ := ω₂) (Equiv.swap 0 1) h₂ e₂ e₂' ≫ pairedJoin k₂ (Equiv.refl _))
    fun a => match a with | 0 => rfl | 1 => rfl | 2 => rfl
  have d₁ := SheafTriple.sub_eq_first k₁ e₁ e₁' hP hQ s₁ hv hτ hm₀ hm₁
  replace hm₁ : SheafTriple.IsJoinMap hΦ ω₁ ω₂ ω₃ E E' τ
      (joinOuter h₂ (Equiv.refl _) ≫ joinPair k₂ (Equiv.refl _)) m₁ :=
    (joinFirst_swap_joinPair h₁ h₂ k₁ k₂ (fun i => (e₁ i).trans (e₂ i).symm) e₁'
      fun i => (e₂' i).symm) ▸ hm₁
  have d₂ := SheafTriple.sub_eq_outer k₂ e₂ e₂' hP hQ s₂ hw hτ hm₁ hm₂
  replace hm₀ : SheafTriple.IsJoinMap hΦ ω₁ ω₂ ω₃ E E' τ
      (joinLast h₃ (Equiv.refl _) ≫ joinPair k₃ (Equiv.refl _)) m₀ :=
    (joinFirst_joinPair h₁ h₃ k₁ k₃ e₁ (fun i => (e₁' i).trans (e₃ i).symm)
      fun i => (e₃' i).symm) ▸ hm₀
  replace hm₂ : SheafTriple.IsJoinMap hΦ ω₁ ω₂ ω₃ E E' τ
      (joinLast h₃ (Equiv.refl _) ≫ joinPair k₃ (Equiv.swap 0 1)) m₂ :=
    (joinOuter_swap_joinPair h₂ h₃ k₂ k₃ e₂ (fun i => (e₃ i).symm)
      fun i => (e₂' i).trans (e₃' i).symm) ▸ hm₂
  obtain ⟨D⟩ := SheafTriple.nonempty_lastJoin (h := h₃) hP E
  obtain ⟨D'⟩ := SheafTriple.nonempty_lastJoin (h := h₃) hP E'
  let i := (colourImage R hΦ n).mapIso
    (whiskerRightIso (relabelTensor e₃ e₃' U V) ((sheafRelabel ω₁).obj A))
  let i' := (colourImage R hΦ n).mapIso
    (whiskerRightIso (relabelTensor e₃ e₃' U V) ((sheafRelabel ω₁).obj A'))
  refine ⟨D.joined, D'.joined, i.inv ≫ m₂ ≫ i'.hom, i.inv ≫ m₀ ≫ i'.hom,
    D.isMap hQ hτ hP D' e₃ e₃' hm₂ (i.hom_inv_id_assoc _),
    D.isMap hQ hτ hP D' e₃ e₃' hm₀ (i.hom_inv_id_assoc _), ?_⟩
  rw [← Preadditive.comp_sub, ← Preadditive.sub_comp, Iso.eq_inv_comp]
  refine ((colourImage R hΦ n).map_comp _ _).symm.trans ((congrArg _ hd).trans ?_)
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_add, ← d₁, ← d₂]
  refine congrArg (· ≫ _) ?_
  abel

end Leibniz

end SatakeTheory.MainEquivalence
