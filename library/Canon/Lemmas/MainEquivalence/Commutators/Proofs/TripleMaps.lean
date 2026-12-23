import Canon.Lemmas.MainEquivalence.Commutators.Proofs.TripleJoins

/-!
# Maps of joins of three colours

A functor `Φ` over the factorisation operad takes the colours of three sheaves to other colours.  A
map `κ` of the image of the first colour gives maps of the images of all joins.  The map of a join
in two steps is that of its second step, for the map of the first.

## Main definitions and results

* `SatakeTheory.MainEquivalence.SheafPair.imageSnd`: the image of a join, the second colour apart.
* `SatakeTheory.MainEquivalence.SheafPair.isMap_image`,
  `SatakeTheory.MainEquivalence.SheafPair.isMap_imageSnd`: the maps of joins of maps of sheaves.
* `SatakeTheory.MainEquivalence.SheafTriple.IsMap`: the maps of three colours that come from `κ`.
* `SatakeTheory.MainEquivalence.SheafTriple.FirstJoin.isMap`,
  `SatakeTheory.MainEquivalence.SheafTriple.OuterJoin.isMap`,
  `SatakeTheory.MainEquivalence.SheafTriple.LastJoin.isMap`: their maps of joins in two steps.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement InfinityCat InfinityCat.Operators LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor FactorisationOperad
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
  (hΦ : KeepsOperations P Q Φ)
  {A A' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))}
  {V V' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} s))}
  {U : ColoursQCoh hm (spreadPrestack X W (Labels.{u} t))}

/-- The image of the join of two colours, with the second set apart. -/
@[simps]
def SheafPair.imageSnd (E : SheafPair R A V) {φ : Fin (r + 1) → Fin (n + 1)}
    {ψ : Fin (s + 1) → Fin (n + 1)} (h : AreJointlySurjective φ ψ) (o : Equiv.Perm (Fin 2)) :
    MemberJoin Q (joinPair.{u + 1} h o) (1 : Fin 2) (fun _ _ => Φ.obj ((R.colour r).obj A))
      ((colourImage R hΦ s).obj V)
      ((colourImage R hΦ n).obj ((sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A)) where
  tuple := Φ.obj E.tuple
  member := Φ.map E.snd
  isStronglyCocartesian_member := hΦ.keepsAt _ _ _ E.isStronglyCocartesian_snd
  others _ _ := Φ.map E.fst
  isStronglyCocartesian_others (b : Fin 2) h := match b, h with
    | 0, _ => hΦ.keepsAt _ _ _ E.isStronglyCocartesian_fst
    | 1, h => absurd rfl h
  arrow := Φ.map (E.join h o).total
  isStronglyCocartesian_arrow := hΦ.keepsAt _ _ _ (E.isStronglyCocartesian_join h o)

namespace SheafPair

variable (hP : HasTuples P) {φ : Fin (r + 1) → Fin (n + 1)} {ψ : Fin (s + 1) → Fin (n + 1)}
  (h : AreJointlySurjective φ ψ) (o : Equiv.Perm (Fin 2))

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
private theorem map_comp_eq_map_comp {a b b' z : 𝒴} {p : a ⟶ b} {q : b ⟶ z} {p' : a ⟶ b'}
    {q' : b' ⟶ z} (e : p ≫ q = p' ≫ q') : Φ.map p ≫ Φ.map q = Φ.map p' ≫ Φ.map q' :=
  (Φ.map_comp _ _).symm.trans ((congrArg Φ.map e).trans (Φ.map_comp _ _))

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] in
private theorem map_comp_eq_map {a b z : 𝒴} {p : a ⟶ b} {q : b ⟶ z} {w : a ⟶ z} {e : z ⟶ z}
    (h : p ≫ q = w ≫ e) (he : e = 𝟙 z) : Φ.map p ≫ Φ.map q = Φ.map w :=
  (Φ.map_comp _ _).symm.trans (congrArg Φ.map (by rw [h, he, Category.comp_id]))

include hP

/-- Maps of the first sheaf. -/
theorem isMap_image (E : SheafPair R A V) (E' : SheafPair R A' V) (a : A ⟶ A') :
    (E.image hΦ h o).IsMap (E'.image hΦ h o) ((colourImage R hΦ r).map a)
      ((colourImage R hΦ n).map ((sheafRelabel ψ).obj V ◁ (sheafRelabel φ).map a)) := by
  obtain ⟨u, hu, h₁, h₂, h₃⟩ := E.exists_map hP E' a (𝟙 V)
  refine ⟨Φ.map u, ⟨hΦ.isHomLift hu, ?_, fun _ _ => ?_⟩, ?_⟩
  · exact map_comp_eq_map_comp h₁
  · exact map_comp_eq_map h₂ ((R.colour s).map_id V)
  · refine (map_comp_eq_map_comp ((h₃ h o).trans (congrArg (_ ≫ (R.colour n).map ·) ?_))).symm
    rw [CategoryTheory.Functor.map_id, id_tensorHom]

/-- Maps of the second sheaf. -/
theorem isMap_imageSnd (E : SheafPair R A V) (E' : SheafPair R A V') (v : V ⟶ V') :
    (E.imageSnd hΦ h o).IsMap (E'.imageSnd hΦ h o) ((colourImage R hΦ s).map v)
      ((colourImage R hΦ n).map ((sheafRelabel ψ).map v ▷ (sheafRelabel φ).obj A)) := by
  obtain ⟨u, hu, h₁, h₂, h₃⟩ := E.exists_map hP E' (𝟙 A) v
  refine ⟨Φ.map u, ⟨hΦ.isHomLift hu, ?_, fun _ _ => ?_⟩, ?_⟩
  · exact map_comp_eq_map_comp h₂
  · exact map_comp_eq_map h₁ ((R.colour r).map_id A)
  · refine (map_comp_eq_map_comp ((h₃ h o).trans (congrArg (_ ≫ (R.colour n).map ·) ?_))).symm
    rw [CategoryTheory.Functor.map_id, tensorHom_id]

end SheafPair

namespace SheafTriple

variable {ω₁ : Fin (r + 1) → Fin (n + 1)} {ω₂ : Fin (s + 1) → Fin (n + 1)}
  {ω₃ : Fin (t + 1) → Fin (n + 1)}

/-- A map of the images of three colours that moves the first alone. -/
def IsMap (E : SheafTriple R A V U) (E' : SheafTriple R A' V U)
    (κ : (colourImage R hΦ r).obj A ⟶ (colourImage R hΦ r).obj A')
    (τ : Φ.obj E.tuple ⟶ Φ.obj E'.tuple) : Prop :=
  Q.IsHomLift (𝟙 (tripleColours.{u + 1} r s t)) τ ∧ τ ≫ Φ.map E'.fst = Φ.map E.fst ≫ κ.1 ∧
    τ ≫ Φ.map E'.snd = Φ.map E.snd ∧ τ ≫ Φ.map E'.trd = Φ.map E.trd

variable (ω₁ ω₂ ω₃) in
/-- The map `m` of the images of exterior products is that of `τ` on the joins along `b`. -/
def IsJoinMap (E : SheafTriple R A V U) (E' : SheafTriple R A' V U)
    (τ : Φ.obj E.tuple ⟶ Φ.obj E'.tuple) (b : tripleColours r s t ⟶ single (whole n true))
    (m : (colourImage R hΦ n).obj
        (((sheafRelabel ω₃).obj U ⊗ (sheafRelabel ω₂).obj V) ⊗ (sheafRelabel ω₁).obj A) ⟶
      (colourImage R hΦ n).obj
        (((sheafRelabel ω₃).obj U ⊗ (sheafRelabel ω₂).obj V) ⊗ (sheafRelabel ω₁).obj A')) : Prop :=
  ∃ (c : E.labelled ω₁ ω₂ ω₃ ⟶ (R.point n).obj _) (c' : E'.labelled ω₁ ω₂ ω₃ ⟶ (R.point n).obj _),
    (c.base.1 = b ∧ SheafOp.ofHom R c = E.op ω₁ ω₂ ω₃) ∧
      (c'.base.1 = b ∧ SheafOp.ofHom R c' = E'.op ω₁ ω₂ ω₃) ∧
        Φ.map c.total ≫ m.1 = τ ≫ Φ.map c'.total

variable {hΦ} (hQ : HasTuples Q) {E : SheafTriple R A V U} {E' : SheafTriple R A' V U}
  {κ : (colourImage R hΦ r).obj A ⟶ (colourImage R hΦ r).obj A'}
  {τ : Φ.obj E.tuple ⟶ Φ.obj E'.tuple} (hτ : IsMap hΦ E E' κ τ)
  {m : (colourImage R hΦ n).obj
      (((sheafRelabel ω₃).obj U ⊗ (sheafRelabel ω₂).obj V) ⊗ (sheafRelabel ω₁).obj A) ⟶
    (colourImage R hΦ n).obj
      (((sheafRelabel ω₃).obj U ⊗ (sheafRelabel ω₂).obj V) ⊗ (sheafRelabel ω₁).obj A')}

section Factor

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)]

variable {a a' b b' d d' z z' : 𝒴} {p : a ⟶ b} {q : b ⟶ z} {p' : a' ⟶ b'} {q' : b' ⟶ z'}
  {τ : Φ.obj a ⟶ Φ.obj a'}

theorem map_comp_map {w : a ⟶ z} (e : p ≫ q = w) {q' : b' ⟶ z} {w' : a' ⟶ z}
    (e' : p' ≫ q' = w') (h : Φ.map w = τ ≫ Φ.map w') :
    Φ.map p ≫ Φ.map q = τ ≫ Φ.map p' ≫ Φ.map q' := by
  subst e e'
  simpa using h

/-- Maps of images, on composites with the same end. -/
theorem map_comp_map_comp {w : a ⟶ z} (e : p ≫ q = w) {w' : a' ⟶ z'} (e' : p' ≫ q' = w')
    {g : Φ.obj z ⟶ Φ.obj z'} (h : Φ.map w ≫ g = τ ≫ Φ.map w') :
    Φ.map p ≫ Φ.map q ≫ g = τ ≫ Φ.map p' ≫ Φ.map q' := by
  subst e e'
  simpa using h

theorem map_comp_map_comp' {p₁ : a ⟶ d} {q₁ : d ⟶ z} (e : p ≫ q = p₁ ≫ q₁)
    {p₁' : a' ⟶ d'} {q₁' : d' ⟶ z'} (e' : p' ≫ q' = p₁' ≫ q₁') {g : Φ.obj z ⟶ Φ.obj z'}
    (h : Φ.map p₁ ≫ Φ.map q₁ ≫ g = τ ≫ Φ.map p₁' ≫ Φ.map q₁') :
    Φ.map p ≫ Φ.map q ≫ g = τ ≫ Φ.map p' ≫ Φ.map q' :=
  map_comp_map_comp e e' (by simpa using h)

end Factor

include hQ hτ

/-- A map of the first two colours joined. -/
theorem FirstJoin.isMap {φ : Fin (r + 1) → Fin (l + 1)} {ψ : Fin (s + 1) → Fin (l + 1)}
    {hh : AreJointlySurjective φ ψ} (D : E.FirstJoin hh) (D' : E'.FirstJoin hh)
    {χ : Fin (l + 1) → Fin (n + 1)} (h₁ : ∀ i, χ (φ i) = ω₁ i) (h₂ : ∀ i, χ (ψ i) = ω₂ i)
    {o o' : Equiv.Perm (Fin 2)} {h' : AreJointlySurjective χ ω₃}
    (hm : IsJoinMap hΦ ω₁ ω₂ ω₃ E E' τ (joinFirst hh o ≫ joinPair h' o') m) {f}
    (hf : (D.pair.image hΦ hh o).IsMap (D'.pair.image hΦ hh o) κ f) {g}
    (hg : (colourImage R hΦ n).map (firstIso h₁ h₂ _ V A).hom ≫ g =
      m ≫ (colourImage R hΦ n).map (firstIso h₁ h₂ _ V A').hom) :
    (D.joined.image hΦ h' o').IsMap (D'.joined.image hΦ h' o') f g := by
  obtain ⟨c, c', ⟨hb, hc⟩, ⟨hb', hc'⟩, h⟩ := hm
  refine MemberJoin.isMap_of_comp hQ (E := D.joined.image hΦ h' o')
    (E' := D'.joined.image hΦ h' o') (σ := Φ.map (D.arrow o)) (σ' := Φ.map (D'.arrow o))
    (hΦ.isHomLift (D'.isStronglyCocartesian_arrow o).toIsHomLift) hτ.1 ?_ ?_
    (hΦ.keepsAt _ _ _ (D.isStronglyCocartesian_arrow o)) ?_
  · refine map_comp_map_comp' (D.arrow_fst o) (D'.arrow_fst o) ?_
    exact hf.comp_arrow hQ (σ := Φ.map D.select) (σ' := Φ.map D'.select)
      (hΦ.isHomLift D'.isHomLift_select) hτ.1
      (map_comp_map_comp D.select_fst D'.select_fst hτ.2.1.symm)
      (fun _ _ => map_comp_map D.select_snd D'.select_snd hτ.2.2.1.symm)
      (hΦ.isHomLift D.isHomLift_select)
  · exact fun _ _ => map_comp_map (D.arrow_snd o) (D'.arrow_snd o) hτ.2.2.2.symm
  · refine map_comp_map_comp' (D.comp_join h₁ h₂ hc hb) (D'.comp_join h₁ h₂ hc' hb') ?_
    exact (congrArg (Φ.map c.total ≫ ·) (congrArg Subtype.val hg)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _)))

/-- A map of the outer two colours joined. -/
theorem OuterJoin.isMap {φ : Fin (r + 1) → Fin (l + 1)} {ψ : Fin (t + 1) → Fin (l + 1)}
    {hh : AreJointlySurjective φ ψ} (D : E.OuterJoin hh) (D' : E'.OuterJoin hh)
    {χ : Fin (l + 1) → Fin (n + 1)} (h₁ : ∀ i, χ (φ i) = ω₁ i) (h₃ : ∀ i, χ (ψ i) = ω₃ i)
    {o o' : Equiv.Perm (Fin 2)} {h' : AreJointlySurjective ω₂ χ}
    (hm : IsJoinMap hΦ ω₁ ω₂ ω₃ E E' τ (joinOuter hh o ≫ joinPair h' o') m) {f}
    (hf : (D.pair.image hΦ hh o).IsMap (D'.pair.image hΦ hh o) κ f) {g}
    (hg : (colourImage R hΦ n).map (outerIso h₁ h₃ U _ A).hom ≫ g =
      m ≫ (colourImage R hΦ n).map (outerIso h₁ h₃ U _ A').hom) :
    (D.joined.imageSnd hΦ h' o').IsMap (D'.joined.imageSnd hΦ h' o') f g := by
  obtain ⟨c, c', ⟨hb, hc⟩, ⟨hb', hc'⟩, h⟩ := hm
  refine MemberJoin.isMap_of_comp hQ (E := D.joined.imageSnd hΦ h' o')
    (E' := D'.joined.imageSnd hΦ h' o') (σ := Φ.map (D.arrow o)) (σ' := Φ.map (D'.arrow o))
    (hΦ.isHomLift (D'.isStronglyCocartesian_arrow o).toIsHomLift) hτ.1 ?_ ?_
    (hΦ.keepsAt _ _ _ (D.isStronglyCocartesian_arrow o)) ?_
  · refine map_comp_map_comp' (D.arrow_snd o) (D'.arrow_snd o) ?_
    exact hf.comp_arrow hQ (σ := Φ.map D.select) (σ' := Φ.map D'.select)
      (hΦ.isHomLift D'.isHomLift_select) hτ.1
      (map_comp_map_comp D.select_fst D'.select_fst hτ.2.1.symm)
      (fun _ _ => map_comp_map D.select_snd D'.select_snd hτ.2.2.2.symm)
      (hΦ.isHomLift D.isHomLift_select)
  · exact fun _ _ => map_comp_map (D.arrow_fst o) (D'.arrow_fst o) hτ.2.2.1.symm
  · refine map_comp_map_comp' (D.comp_join h₁ h₃ hc hb) (D'.comp_join h₁ h₃ hc' hb') ?_
    exact (congrArg (Φ.map c.total ≫ ·) (congrArg Subtype.val hg)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _)))

/-- A map of the first colour, with the last two joined. -/
theorem LastJoin.isMap (hP : HasTuples P) {φ : Fin (s + 1) → Fin (l + 1)}
    {ψ : Fin (t + 1) → Fin (l + 1)} {hh : AreJointlySurjective φ ψ} (D : E.LastJoin hh)
    (D' : E'.LastJoin hh) {χ : Fin (l + 1) → Fin (n + 1)} (h₂ : ∀ i, χ (φ i) = ω₂ i)
    (h₃ : ∀ i, χ (ψ i) = ω₃ i) {o o' : Equiv.Perm (Fin 2)} {h' : AreJointlySurjective ω₁ χ}
    (hm : IsJoinMap hΦ ω₁ ω₂ ω₃ E E' τ (joinLast hh o ≫ joinPair h' o') m) {g}
    (hg : (colourImage R hΦ n).map ((relabelTensor h₂ h₃ U V).hom ▷ (sheafRelabel ω₁).obj A) ≫ g =
      m ≫ (colourImage R hΦ n).map ((relabelTensor h₂ h₃ U V).hom ▷ (sheafRelabel ω₁).obj A')) :
    (D.joined.image hΦ h' o').IsMap (D'.joined.image hΦ h' o') κ g := by
  obtain ⟨c, c', ⟨hb, hc⟩, ⟨hb', hc'⟩, h⟩ := hm
  refine MemberJoin.isMap_of_comp hQ (E := D.joined.image hΦ h' o')
    (E' := D'.joined.image hΦ h' o') (σ := Φ.map (D.arrow o)) (σ' := Φ.map (D'.arrow o))
    (hΦ.isHomLift (D'.isStronglyCocartesian_arrow o).toIsHomLift) hτ.1 ?_ ?_
    (hΦ.keepsAt _ _ _ (D.isStronglyCocartesian_arrow o)) ?_
  · exact map_comp_map_comp (D.arrow_fst o) (D'.arrow_fst o) hτ.2.1.symm
  · intro _ _
    refine map_comp_map (D.arrow_snd o) (D'.arrow_snd o) ?_
    have e := (D.pair.isMap_image hΦ hP hh o D'.pair (𝟙 V)).comp_arrow hQ (σ := Φ.map D.select)
      (σ' := Φ.map D'.select) (hΦ.isHomLift D'.isHomLift_select) hτ.1
      (map_comp_map_comp D.select_fst D'.select_fst ?_)
      (fun _ _ => map_comp_map D.select_snd D'.select_snd hτ.2.2.2.symm)
      (hΦ.isHomLift D.isHomLift_select)
    · have h₀ : ((sheafRelabel ψ).obj U ◁ (sheafRelabel φ).map (𝟙 V)) = 𝟙 _ := by
        rw [CategoryTheory.Functor.map_id, whiskerLeft_id]
      have h₁ := congrArg Subtype.val ((congrArg (colourImage R hΦ l).map h₀).trans
        ((colourImage R hΦ l).map_id _))
      refine (Φ.map_comp _ _).trans (Eq.trans ?_ (e.trans (congrArg (τ ≫ ·) (Φ.map_comp _ _).symm)))
      exact congrArg (Φ.map D.select ≫ ·) ((Category.comp_id _).symm.trans
        (congrArg (Φ.map (D.pair.join hh o).total ≫ ·) h₁.symm))
    · exact (congrArg (Φ.map E.snd ≫ ·) (congrArg Subtype.val
        ((colourImage R hΦ s).map_id V))).trans ((Category.comp_id _).trans hτ.2.2.1.symm)
  · refine map_comp_map_comp' (D.comp_join h₂ h₃ hc hb) (D'.comp_join h₂ h₃ hc' hb') ?_
    exact (congrArg (Φ.map c.total ≫ ·) (congrArg Subtype.val hg)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _)))

end SheafTriple

end SatakeTheory.MainEquivalence
