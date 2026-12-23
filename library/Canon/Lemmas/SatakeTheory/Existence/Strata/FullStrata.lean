import Canon.Lemmas.SatakeTheory.Existence.FullTuples
import Canon.Lemmas.SatakeTheory.Existence.Strata.DiagonalSupport
import Canon.Lemmas.SatakeTheory.Existence.Strata.Functors
import Canon.Lemmas.SatakeTheory.Existence.Strata.SplitRigidity
import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Strata of full subcategories

Let triangulated categories over the tuples of colours have strata, and let full triangulated
subcategories be closed under transport and determined by the strata.  If such a subcategory also
contains each object with a restriction to disjoint labels that belongs to it and keeps the
endomorphisms apart, then the subcategories have strata, too.

## Main definitions and results

* `SatakeTheory.IsStrataClass`: such subcategories.
* `SatakeTheory.IsStrataClass.hasColourStrata`: their strata.
* `SatakeTheory.IsStrataClass.realisation`: a realisation from one of the whole.
-/

universe v' u' w v₂ u₂

open CategoryTheory Limits Pretriangulated InfinityCat LanglandsStatement

noncomputable section

namespace SatakeTheory

section Full

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (Q : ObjectProperty C)
  [Q.IsTriangulated]

/-- The inclusion of a full subcategory is exact. -/
theorem isExactFunctor_ι : IsExactFunctor Q.ι :=
  fun _ hT => ⟨_, hT⟩

variable {Q} in
/-- An object of a full subcategory is zero when it is so in the whole. -/
theorem isZero_full_iff {A : Q.FullSubcategory} : IsZero A ↔ IsZero A.obj :=
  ⟨fun h => Q.ι.map_isZero h, fun h => .of_full_of_faithful_of_isZero Q.ι A h⟩

variable {Q} in
/-- An exact functor with values in a full subcategory is exact as a functor to it. -/
theorem isExactFunctor_lift {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ]
    [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {G : D ⥤ C}
    (hG : IsExactFunctor G) (h : ∀ A, Q (G.obj A)) : IsExactFunctor (Q.lift G h) :=
  .of_comp (I := PUnit.{1}) (H := fun _ => Q.ι) (fun _ => isExactFunctor_ι _)
    (fun _ _ => ⟨fun _ _ e => Q.hom_ext (congrFun e ⟨⟩), fun φ => ⟨Q.homMk (φ ⟨⟩), rfl⟩⟩)
      fun _ => hG

end Full

variable {𝒯 : FactorisationOperad.{w} → Type u'} [∀ X, Category.{v'} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {T : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯 X ⥤ 𝒯 Y}

variable (T) in
/-- Classes of objects that are closed under transport and determined by the strata.  An object with
a restriction to disjoint labels in the class belongs to it as soon as its endomorphisms are
determined there. -/
structure IsStrataClass (𝒬 : ∀ X, ObjectProperty (𝒯 X)) : Prop where
  of_iso {X : FactorisationOperad.{w}} {A B : 𝒯 X} (i : A ≅ B) : 𝒬 X A → 𝒬 X B
  transport {X Y : FactorisationOperad.{w}} (f : X ⟶ Y) (A : 𝒯 X) : 𝒬 X A → 𝒬 Y ((T f).obj A)
  of_strata {X : FactorisationOperad.{w}} {A : 𝒯 X} : (∀ {U : FactorisationOperad.{w}} (r : X ⟶ U),
    IsUnaryMap r → (∃ c, IsSeparateAt U c) → 𝒬 U ((T r).obj A)) → 𝒬 X A
  of_injective {X U : FactorisationOperad.{w}} {a : Fin X.index.card} (ha : ∀ a', a' = a)
    {o : X ⟶ U} (ho : RestrictsTo o a ⊥ ⊥) {A : 𝒯 X} : 𝒬 U ((T o).obj A) →
      Function.Injective ((T o).map : (A ⟶ A) → _) → 𝒬 X A

namespace IsStrataClass

variable {𝒬 : ∀ X, ObjectProperty (𝒯 X)} [∀ X, (𝒬 X).IsTriangulated] (h𝒬 : IsStrataClass T 𝒬)

/-- Transport between the subcategories. -/
@[reducible] def restrict {X Y : FactorisationOperad.{w}} (f : X ⟶ Y) :
    (𝒬 X).FullSubcategory ⥤ (𝒬 Y).FullSubcategory :=
  (𝒬 Y).lift ((𝒬 X).ι ⋙ T f) fun A => h𝒬.transport f A.obj A.property

variable (h : HasColourStrata T)

include h in
/-- Transport between the subcategories is exact. -/
theorem isExactFunctor_restrict {X Y : FactorisationOperad.{w}} {f : X ⟶ Y} (hf : IsUnaryMap f) :
    IsExactFunctor (h𝒬.restrict f) :=
  isExactFunctor_lift ((isExactFunctor_ι (𝒬 X)).comp (h.isExact hf)) _

omit [∀ X, (𝒬 X).IsTriangulated] in
include h h𝒬 in
/-- Transport to a stratum of a part belongs to the class when transport to the part does. -/
theorem transport_comp {X Y U : FactorisationOperad.{w}} (f : X ⟶ Y) (g : Y ⟶ U) {A : 𝒯 X}
    (hA : 𝒬 Y ((T f).obj A)) : 𝒬 U ((T (f ≫ g)).obj A) := by
  obtain ⟨i⟩ := h.nonempty_comp f g
  exact h𝒬.of_iso (i.app A) (h𝒬.transport g _ hA)

omit [∀ X, (𝒬 X).IsTriangulated] in
include h h𝒬 in
/-- Objects are in the class when their restrictions to all positions are. -/
theorem of_positions {X : FactorisationOperad.{w}}
    {Y : Fin X.index.card → FactorisationOperad.{w}} {f : ∀ a, X ⟶ Y a}
    (hf : ∀ a, RestrictsTo (f a) a ⊥ (X.colour a).cluster) {A : 𝒯 X}
    (hA : ∀ a, 𝒬 (Y a) ((T (f a)).obj A)) : 𝒬 X A :=
  h𝒬.of_strata fun {U} r hr ⟨c, hc, _⟩ => by
    obtain ⟨a, R, C, hrR, -, hC⟩ := hr.exists_restrictsTo hc
    obtain ⟨r', -, rfl⟩ := (hf a).exists_factor hrR bot_le hC
    exact h𝒬.transport_comp h _ _ (hA a)

omit [∀ X, (𝒬 X).IsTriangulated] in
/-- A restriction to a stratum keeps two labels apart or factors through their diagonal. -/
theorem exists_factor_or_not {X Y U : FactorisationOperad.{w}} {a : Fin X.index.card}
    (ha : ∀ a', a' = a) {i j : (X.colour a).Label} {f : X ⟶ Y}
    (hf : RestrictsTo f a (pairSetoid i j) (X.colour a).cluster) {r : X ⟶ U} (hr : IsUnaryMap r)
    (hU : ∃ c, IsSeparateAt U c) : (∃ r' : Y ⟶ U, f ≫ r' = r) ∨
      ∃ R C : Setoid (X.colour a).Label, RestrictsTo r a R C ∧ ¬ C i j := by
  obtain ⟨c, hc, hcl⟩ := hU
  obtain ⟨a', R, C, hrR, -, hC⟩ := hr.exists_restrictsTo hc
  obtain rfl := ha a'
  by_cases hij : C i j
  · refine .inl ?_
    obtain ⟨t, hat, -, hR, hC'⟩ := hrR.exists_label
    obtain rfl := hc t
    have h' := (hC' i j).2 hij
    rw [hcl] at h'
    obtain ⟨r', -, e⟩ := hf.exists_factor hrR (pairSetoid_le.2 ((hR i j).1 h')) hC
    exact ⟨r', e⟩
  · exact .inr ⟨R, C, hrR, hij⟩

include h in
/-- **The strata of the subcategories.** -/
theorem hasColourStrata : HasColourStrata fun {X Y} => h𝒬.restrict (X := X) (Y := Y) where
  nonempty_comp {X Y Z} f g := by
    obtain ⟨i⟩ := h.nonempty_comp f g
    exact ⟨NatIso.ofComponents (fun A => (𝒬 Z).isoMk (i.app A.obj)) fun φ =>
      (𝒬 Z).hom_ext (i.hom.naturality φ.hom)⟩
  isExact hf := h𝒬.isExactFunctor_restrict h hf
  isEquivalence_pi' {X Y f} hf := by
    have hE := h.isEquivalence_pi' hf
    let E := Functor.pi' fun a => T (f a)
    have hm (A B : 𝒯 X) := (Functor.FullyFaithful.ofFullyFaithful E).map_bijective A B
    refine { faithful := ⟨fun {A B φ ψ} e => (𝒬 X).hom_ext ((hm _ _).1 (funext fun a =>
      congrArg (·.hom) (congrFun e a)))⟩, full := ⟨fun {A B} φ => ?_⟩, essSurj := ⟨fun B => ?_⟩ }
    · obtain ⟨ψ, hψ⟩ := (hm A.obj B.obj).2 fun a => (φ a).hom
      exact ⟨(𝒬 X).homMk ψ, funext fun a => (𝒬 (Y a)).hom_ext (congrFun hψ a)⟩
    · let i := E.objObjPreimageIso fun a => (B a).obj
      have hA : 𝒬 X (E.objPreimage fun a => (B a).obj) := h𝒬.of_positions h hf fun a =>
        h𝒬.of_iso (Pi.isoApp i a).symm (B a).property
      exact ⟨⟨_, hA⟩, ⟨Pi.isoMk fun a => (𝒬 (Y a)).isoMk (Pi.isoApp i a)⟩⟩
  exists_leftAdjoint {X Y a} ha {i j} hij hne {f} hf := by
    obtain ⟨L, adj, hu, hL⟩ := h.exists_leftAdjoint ha hij hne hf
    have hL' (B : (𝒬 Y).FullSubcategory) : 𝒬 X (L.obj B.obj) := h𝒬.of_strata fun {U} r hr hU => by
      rcases exists_factor_or_not ha hf hr hU with ⟨r', rfl⟩ | ⟨R, C, hrR, hC⟩
      · exact h𝒬.transport_comp h _ _ (h𝒬.of_iso ((asIso adj.unit).app B.obj) B.property)
      · obtain ⟨Z, hZ, hZ'⟩ := (𝒬 U).exists_prop_of_containsZero
        exact h𝒬.of_iso (hZ.iso (hL hrR hC B.obj)) hZ'
    have hff := adj.fullyFaithfulLOfIsIsoUnit
    have := hff.full
    have := hff.faithful
    let L' := (𝒬 X).lift ((𝒬 Y).ι ⋙ L) hL'
    let adj' : L' ⊣ h𝒬.restrict f := adj.restrictFullyFaithful (𝒬 Y).fullyFaithfulι
      (𝒬 X).fullyFaithfulι (Iso.refl _) (Iso.refl _)
    exact ⟨L', adj', inferInstance, fun hr hC B => isZero_full_iff.2 (hL hr hC B.obj)⟩
  exists_rightAdjoint {X Y a} ha {f} hf := by
    obtain ⟨R, adj, hc⟩ := h.exists_rightAdjoint ha hf
    have hR (B : (𝒬 Y).FullSubcategory) : 𝒬 X (R.obj B.obj) := h𝒬.of_injective ha hf
      (h𝒬.of_iso ((asIso adj.counit).app B.obj).symm B.property) fun φ ψ e =>
        (adj.homEquiv _ _).symm.injective (by simp [adj.homEquiv_counit, e])
    have hff := adj.fullyFaithfulROfIsIsoCounit
    have := hff.full
    have := hff.faithful
    let R' := (𝒬 X).lift ((𝒬 Y).ι ⋙ R) hR
    let adj' : h𝒬.restrict f ⊣ R' := adj.restrictFullyFaithful (𝒬 X).fullyFaithfulι
      (𝒬 Y).fullyFaithfulι (Iso.refl _) (Iso.refl _)
    exact ⟨R', adj', inferInstance⟩
  isZero {X a} ha {A} hA := isZero_full_iff.2 (h.isZero ha fun hr => isZero_full_iff.1 (hA hr))

include h h𝒬 in
/-- The objects of the subcategories are known on strata. -/
theorem isClosedOnStrata : h.stratification.IsClosedOnStrata 𝒬 := fun {X N N'} hN hp =>
  h𝒬.of_strata fun {U} r hr hU => by
    rcases hp r hr hU with ⟨⟨i⟩⟩ | hz
    · exact h𝒬.of_iso i.symm (h𝒬.transport r N hN)
    · obtain ⟨Z, hZ, hZ'⟩ := (𝒬 U).exists_prop_of_containsZero
      exact h𝒬.of_iso (hZ.iso hz) hZ'

variable {𝒳 : Type u₂} [Category.{v₂} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}} {𝒬₀ : ObjectProperty 𝒳}
  {h} (M : h.stratification.Realisation P)
  [∀ X, (𝒬₀.inverseImage (M.incl X)).IsTriangulated]
  (h𝒬 : IsStrataClass T fun X => 𝒬₀.inverseImage (M.incl X))

/-- **A realisation of the strata of the subcategories**, in a full subcategory. -/
def realisation (h𝒬₀ : IsTupleClass P 𝒬₀) :
    (h𝒬.hasColourStrata h).stratification.Realisation (𝒬₀.ι ⋙ P) where
  incl X := 𝒬₀.lift ((𝒬₀.inverseImage (M.incl X)).ι ⋙ M.incl X) fun A => A.property
  isHomLift φ := isHomLift_ι_comp_iff.2 (M.isHomLift φ.hom)
  existsUnique_map {X A B} ψ hψ := by
    obtain ⟨φ, hφ, hu⟩ := M.existsUnique_map ψ.hom (isHomLift_ι_comp_iff.1 hψ)
    exact ⟨(𝒬₀.inverseImage (M.incl X)).homMk φ, 𝒬₀.hom_ext hφ, fun φ' hφ' =>
      (𝒬₀.inverseImage (M.incl X)).hom_ext (hu φ'.hom (congrArg (·.hom) hφ'))⟩
  exists_iso {X} x hx := by
    obtain ⟨A, φ, hφ⟩ := M.exists_iso x.obj hx
    have hA : 𝒬₀ ((M.incl X).obj A) := h𝒬₀.image (.of_isIso P (𝟙 X) φ.hom) x.property
    exact ⟨⟨A, hA⟩, 𝒬₀.isoMk φ, isHomLift_ι_comp_iff.2 hφ⟩
  push f :=
    { app := fun A => 𝒬₀.homMk ((M.push f).app A.obj)
      naturality := fun _ _ φ => 𝒬₀.hom_ext ((M.push f).naturality φ.hom) }
  isStronglyCocartesian f A := isStronglyCocartesian_ι_comp (M.isStronglyCocartesian f A.obj)

end IsStrataClass

end SatakeTheory
