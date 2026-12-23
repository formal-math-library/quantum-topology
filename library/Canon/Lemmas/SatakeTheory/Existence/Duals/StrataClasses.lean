import Canon.Lemmas.SatakeTheory.Existence.Duals.RigidStrata
import Canon.Lemmas.SatakeTheory.Existence.Strata.Coaisles

/-!
# Maps from joins of values to objects given on strata

Let a functor of one label have values in a category whose fibres are triangulated categories with
strata, and let the strata of an object `N` over a colour belong to a class that is closed under
joining values after its objects.  The maps from joins of values to `N` are those over the locus of
disjoint labels, and over disjoint labels there are none to negative shifts of `N`, as soon as this
is so for joins of units.

## Main definitions and results

* `SatakeTheory.OneLabelFunctor.IsStratumClass`: the classes.
* `SatakeTheory.OneLabelFunctor.KeepsTriangles`, `SatakeTheory.OneLabelFunctor.KeepsColimits`: joining
  values after an object is exact, and preserves sums.
* `SatakeTheory.OneLabelFunctor.HasStrataIn`: objects with strata in a class.
* `SatakeTheory.OneLabelFunctor.isRigid_of_isCoaisle`: joins of pairs of values.
* `SatakeTheory.OneLabelFunctor.IsValueJoin.bijective_map`,
  `SatakeTheory.OneLabelFunctor.IsValueJoin.eq_zero`: maps from joins of values.
-/

universe t w v₁ u₁ v₂ u₂ v' u'

open CategoryTheory Limits MonoidalCategory Pretriangulated InfinityCat LanglandsStatement
  FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

/-- A tuple with one position is a colour. -/
theorem exists_eq_single {U : FactorisationOperad.{w}} {c : Fin U.index.card} (hc : ∀ c', c' = c) :
    ∃ d, U = single d := by
  obtain ⟨⟨n⟩, f⟩ := U
  change ∀ c' : Fin n, c' = c at hc
  obtain rfl : n = 1 := by
    simpa using Fintype.card_eq_one_iff.2 ⟨c, hc⟩
  exact ⟨f 0, congrArg _ (funext fun i => congrArg f (Subsingleton.elim _ _))⟩

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{w}} {F : OneLabelFunctor C P} {hP : HasTuples P} {p : ℕ}
  {V : Fin p → C} {c d : FactorisationColour.{w}} {hc : c.isHecke = true}
  {𝒯 : FactorisationOperad.{w} → Type u'} [∀ X, Category.{v'} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {T : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯 X ⥤ 𝒯 Y} {h : HasColourStrata T}

namespace OneLabelFunctor

/-- A join of values over a colour of base kind is a join of no units. -/
theorem IsValueJoin.of_isHecke_eq_false (hP : HasTuples P) (hc : c.isHecke = false)
    {f : steps p ⟶ single c} {J : 𝒳} (hJ : F.IsValueJoin V f J) :
    ∃ (m : ℕ) (f' : steps m ⟶ single c), F.IsValueJoin (fun _ => 𝟙_ C) f' J := by
  obtain ⟨m, g, φ, hφ, o, rfl⟩ := exists_select_word f
  have h (x : HeckeLabel (single c)) : False := Bool.noConfusion (x.1.2.symm.trans hc)
  refine ⟨m, word φ hφ o, ?_⟩
  have := hJ.of_select hP
  rwa [show V ∘ g = fun _ => 𝟙_ C from funext fun a => (h (φ a)).elim] at this

variable (F hP) in
/-- A class of objects is closed under negative shifts and, over disjoint labels, under joining
values after its objects. -/
structure IsStratumClass (M : h.stratification.Realisation P) (𝒮 : ObjectProperty 𝒳) : Prop where
  of_iso {X : FactorisationOperad.{w}} {x y : 𝒳} (i : x ≅ y) (hi : P.IsHomLift (𝟙 X) i.hom) :
    𝒮 x → 𝒮 y
  of_isZero {X : FactorisationOperad.{w}} {A : 𝒯 X} (hA : IsZero A) : 𝒮 ((M.incl X).obj A)
  shift {X : FactorisationOperad.{w}} {A : 𝒯 X} (hA : 𝒮 ((M.incl X).obj A)) :
    𝒮 ((M.incl X).obj (A⟦(-1 : ℤ)⟧))
  attach {d : FactorisationColour.{w}} (hd : d.isHecke = true) (hdc : d.cluster = ⊥) {x y : 𝒳}
    {V : C} {l : d.Label} {m : F.add hP x V ⟶ y} (hx : 𝒮 x)
    (hm : P.IsStronglyCocartesian (attachStep hd l (Equiv.swap 0 1)) m) : 𝒮 y

variable (F hP) in
/-- Joining a value after an object is an exact functor of the object. -/
def KeepsTriangles (M : h.stratification.Realisation P) : Prop :=
  ∀ ⦃d : FactorisationColour.{w}⦄ (hd : d.isHecke = true) (V : C) (l : d.Label),
    ∃ G : 𝒯 (single d) ⥤ 𝒯 (single d), IsExactFunctor G ∧
      ∀ A, ∃ m : F.add hP ((M.incl _).obj A) V ⟶ (M.incl _).obj (G.obj A),
        P.IsStronglyCocartesian (attachStep hd l (Equiv.swap 0 1)) m

variable (F hP) in
/-- Joining a value after an object is an exact functor of the object and preserves sums. -/
def KeepsColimits (M : h.stratification.Realisation P) : Prop :=
  ∀ ⦃d : FactorisationColour.{w}⦄ (hd : d.isHecke = true) (V : C) (l : d.Label),
    ∃ G : 𝒯 (single d) ⥤ 𝒯 (single d), IsExactFunctor G ∧
      (∀ J : Type t, PreservesColimitsOfShape (Discrete J) G) ∧
        ∀ A, ∃ m : F.add hP ((M.incl _).obj A) V ⟶ (M.incl _).obj (G.obj A),
          P.IsStronglyCocartesian (attachStep hd l (Equiv.swap 0 1)) m

/-- Joining values is exact when it is so and preserves sums. -/
theorem KeepsColimits.keepsTriangles {M : h.stratification.Realisation P}
    (hs : F.KeepsColimits.{t} hP M) : F.KeepsTriangles hP M := fun _ hd V l =>
  (hs hd V l).imp fun _ ⟨hG, _, hm⟩ => ⟨hG, hm⟩

/-- Ends of universal arrows out of isomorphic objects. -/
theorem exists_iso_attach (M : h.stratification.Realisation P) {x y : 𝒳} {A B : 𝒯 (single c)}
    {i : x ≅ (M.incl _).obj A} (hi : P.IsHomLift (𝟙 (single c)) i.hom) {V : C} {j : c.Label}
    {m : F.add hP x V ⟶ y}
    (hm : P.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) m)
    {m' : F.add hP ((M.incl _).obj A) V ⟶ (M.incl _).obj B}
    (hm' : P.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) m') :
    ∃ e : y ≅ (M.incl _).obj B, P.IsHomLift (𝟙 (single c)) e.hom := by
  have h₁ := F.isStronglyCocartesian_addMap hP
    (Functor.IsStronglyCocartesian.of_isIso P (𝟙 (single c)) i.hom) V
  have h₂ := isStronglyCocartesian_comp h₁ hm' (mapStep_id (single c) ▸ (Category.id_comp _).symm)
  exact ⟨Functor.IsCocartesian.codomainUniqueUpToIso P (attachStep hc j (Equiv.swap 0 1)) m
    (F.addMap hP i.hom (𝟙 V) ≫ m'), inferInstanceAs (P.IsHomLift _
      (Functor.IsCocartesian.map P (attachStep hc j (Equiv.swap 0 1)) m _))⟩

/-- Joins of values after an object of a fibre end in the fibre. -/
theorem exists_attach (M : h.stratification.Realisation P) (hc : c.isHecke = true)
    (N : 𝒯 (single c)) (V : C) (j : c.Label) :
    ∃ (L : 𝒯 (single c)) (m : F.add hP ((M.incl _).obj N) V ⟶ (M.incl _).obj L),
      P.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) m := by
  obtain ⟨L', m, hm⟩ := hP.hasImages (attachStep hc j (Equiv.swap 0 1))
    (F.add hP ((M.incl _).obj N) V) (F.obj_add hP (M.obj_incl N) V)
  obtain ⟨L, e, he⟩ :=
    M.exists_iso L' (IsHomLift.codomain_eq P (attachStep hc j (Equiv.swap 0 1)) m)
  exact ⟨L, m ≫ e.hom, isStronglyCocartesian_comp hm (.of_isIso P (𝟙 (single c)) e.hom)
    (Category.comp_id _).symm⟩

variable (M : h.stratification.Realisation P) {𝒮 : ObjectProperty 𝒳}

variable (𝒮) in
/-- The strata of an object belong to a class. -/
def HasStrataIn {X : FactorisationOperad.{w}} (N : 𝒯 X) : Prop :=
  ∀ {U : FactorisationOperad.{w}} {r : X ⟶ U}, IsUnaryMap r → (∃ c, IsSeparateAt U c) →
    𝒮 ((M.incl U).obj ((T r).obj N))

variable {M} (h𝒮 : F.IsStratumClass hP M 𝒮)

include h𝒮

/-- The strata of a restriction. -/
theorem HasStrataIn.transport {X Y : FactorisationOperad.{w}} {N : 𝒯 X} (hN : HasStrataIn M 𝒮 N)
    {f : X ⟶ Y} (hf : IsUnaryMap f) : HasStrataIn M 𝒮 ((T f).obj N) := fun {U r} hr hU => by
  obtain ⟨i⟩ := h.nonempty_comp f r
  exact h𝒮.of_iso ((M.incl U).mapIso (i.app N).symm) (M.isHomLift _) (hN (hf.comp hr) hU)

/-- The strata of a negative shift. -/
theorem HasStrataIn.shift {X : FactorisationOperad.{w}} {N : 𝒯 X} (hN : HasStrataIn M 𝒮 N) :
    HasStrataIn M 𝒮 (N⟦(-1 : ℤ)⟧) := fun {U r} hr hU => by
  obtain ⟨i⟩ := (h.isExact hr).nonempty_negShiftIso N
  exact h𝒮.of_iso ((M.incl U).mapIso i.symm) (M.isHomLift _) (h𝒮.shift (hN hr hU))

/-- The strata of joins of values after an object. -/
theorem HasStrataIn.attach {N L : 𝒯 (single c)} (hN : HasStrataIn M 𝒮 N) {V : C} {j : c.Label}
    {m : F.add hP ((M.incl _).obj N) V ⟶ (M.incl _).obj L}
    (hm : P.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) m) : HasStrataIn M 𝒮 L := by
  rintro U r hr ⟨b, hb, hcl⟩
  obtain ⟨d, rfl⟩ := exists_eq_single hb
  obtain ⟨a, ha, -⟩ := hr.existsUnique (0 : Fin 1)
  have hd : d.isHecke = true := (hr.isHecke_eq a (0 : Fin 1) ha).trans hc
  obtain ⟨l, L', m', ρ', -, hm', hρ', -⟩ := exists_restrict hd (M.isStronglyCocartesian r N) hm
  obtain ⟨u, hu, hρu⟩ := exists_fac hρ' (M.isStronglyCocartesian r L).toIsHomLift
    (Category.comp_id r).symm
  exact h𝒮.attach hd hcl (hN hr ⟨b, hb, hcl⟩) (isStronglyCocartesian_comp hm'
    (isStronglyCocartesian_of_fac hρ' hu (hρu ▸ M.isStronglyCocartesian r L)
      (Category.comp_id r).symm) (Category.comp_id _).symm)

/-- Ends of universal arrows with strata in a class. -/
theorem HasStrataIn.exists_iso {x y : 𝒳} {N : 𝒯 (single c)} {i : x ≅ (M.incl _).obj N}
    (hi : P.IsHomLift (𝟙 (single c)) i.hom) (hN : HasStrataIn M 𝒮 N) {V : C} {j : c.Label}
    {m : F.add hP x V ⟶ y} (hm : P.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) m) :
    ∃ (L : 𝒯 (single c)) (e : y ≅ (M.incl _).obj L), P.IsHomLift (𝟙 (single c)) e.hom ∧
      HasStrataIn M 𝒮 L := by
  obtain ⟨L, m', hm'⟩ := exists_attach M hc N V j
  obtain ⟨e, he⟩ := exists_iso_attach M hi hm hm'
  exact ⟨L, e, he, hN.attach h𝒮 hm'⟩

variable {𝒞 : ∀ X, ObjectProperty (𝒯 X)} (h𝒞 : IsCoaisle T 𝒞)
  (h𝒮𝒞 : ∀ {d : FactorisationColour.{w}}, d.cluster = ⊥ → ∀ {N : 𝒯 (single d)},
    𝒮 ((M.incl _).obj N) → 𝒞 _ N)

omit h𝒮 in
include h𝒮𝒞 in
/-- Objects with strata in a smaller class. -/
theorem HasStrataIn.mem {X : FactorisationOperad.{w}} {N : 𝒯 X} (hN : HasStrataIn M 𝒮 N)
    {U : FactorisationOperad.{w}} {r : X ⟶ U} (hr : IsUnaryMap r) (hU : ∃ c, IsSeparateAt U c) :
    𝒞 U ((T r).obj N) := by
  obtain ⟨b, hb, hcl⟩ := hU
  obtain ⟨d, rfl⟩ := exists_eq_single hb
  exact h𝒮𝒞 hcl (hN hr ⟨b, hb, hcl⟩)

omit h𝒮 in
include h𝒞 in
/-- **Joins of pairs of values are rigid** when the values belong to a class that is determined by
the strata, and no maps go from joins of units to its objects that are supported on a diagonal. -/
theorem isRigid_of_isCoaisle [RightRigidCategory C] (hF : F.KeepsUnits hP)
    (hF' : F.KeepsUnitsFirst hP) (h𝒞F : ∀ {W : C} {N : 𝒯 (steps 1)}
      (i : F.toFunctor.obj W ≅ (M.incl _).obj N), P.IsHomLift (𝟙 (steps 1)) i.hom → 𝒞 _ N)
    (H : ∀ {m : ℕ} {f : steps m ⟶ single twoLabels} {J : 𝒯 (single twoLabels)},
      F.IsValueJoin (fun _ => 𝟙_ C) f ((M.incl _).obj J) → ∀ {i j : twoLabels.{w}.Label}, i ≠ j →
        ∀ {G : 𝒯 (single twoLabels)}, 𝒞 _ G → IsSupportedOnDiagonal T (X := single twoLabels)
          (a := (0 : Fin 1)) i j G → ∀ φ : J ⟶ G, φ = 0) : F.IsRigid :=
  isRigid_of_supported M hF hF' fun {m f J G} hJ {i j} hne hG {W} w hw => by
    have hp : pairSetoid i j = ⊤ := top_le_iff.1 fun {x y} _ => by
      have key : ∀ i j x : Fin 2, i ≠ j → x = i ∨ x = j := by decide
      exact .inr ⟨key i j x hne, key i j y hne⟩
    have h₁ : 𝒞 _ (G⟦(1 : ℤ)⟧) := h𝒞.of_diagonal (a := (0 : Fin 1))
      (fun _ => Subsingleton.elim (α := Fin 1) _ _) trivial hne
        (hp.symm ▸ restrictsTo_mergeLabels 1) hG (h𝒞F w hw)
    exact ⟨H hJ hne (h𝒞.of_shift h₁) hG, H hJ hne h₁ (hG.shift h)⟩

include h𝒞 h𝒮𝒞

/-- **Maps from joins of values** to an object given on strata are those over labels apart. -/
theorem IsValueJoin.bijective_map [RightRigidCategory C] (hF : F.KeepsUnits hP)
    (hF' : F.KeepsUnitsFirst hP)
    (H : ∀ {m : ℕ} {f : steps m ⟶ single c} {J : 𝒯 (single c)},
      F.IsValueJoin (fun _ => 𝟙_ C) f ((M.incl _).obj J) → ∀ {i j : c.Label}, c.cluster i j →
        i ≠ j → ∀ {G : 𝒯 (single c)}, 𝒞 _ G →
          IsSupportedOnDiagonal T (X := single c) (a := (0 : Fin 1)) i j G → ∀ φ : J ⟶ G, φ = 0)
    {U : FactorisationOperad.{w}} {o : single c ⟶ U} (ho : RestrictsTo o (0 : Fin 1) ⊥ ⊥)
    {f : steps p ⟶ single c} {J N : 𝒯 (single c)} (hJ : F.IsValueJoin V f ((M.incl _).obj J))
    (hN : HasStrataIn M 𝒮 N) :
    Function.Bijective ((T o).map : (J ⟶ N) → ((T o).obj J ⟶ (T o).obj N)) := by
  have key {m : ℕ} {f : steps m ⟶ single c} {J N : 𝒯 (single c)}
      (hJ : F.IsValueJoin (fun _ => 𝟙_ C) f ((M.incl _).obj J)) (hN : HasStrataIn M 𝒮 N) :
      Function.Bijective ((T o).map : (J ⟶ N) → ((T o).obj J ⟶ (T o).obj N)) :=
    h𝒞.bijective_map h (fun _ => Subsingleton.elim (α := Fin 1) _ _) ho
      (fun {i j} hij hne {G} => H hJ hij hne) (hN.mem h𝒮𝒞)
  by_cases hc : c.isHecke = true
  swap
  · obtain ⟨m, f', hJ'⟩ := hJ.of_isHecke_eq_false hP (Bool.eq_false_iff.2 hc)
    exact key hJ' hN
  obtain ⟨b, hb, hbu, -⟩ := ho.exists_label
  obtain ⟨d, rfl⟩ := exists_eq_single hbu
  have hd : d.isHecke = true := (ho.isHecke_eq (0 : Fin 1) b hb).trans hc
  let 𝒩 : ObjectProperty 𝒳 := fun x => ∃ (N : 𝒯 (single c)) (i : x ≅ (M.incl _).obj N),
    P.IsHomLift (𝟙 (single c)) i.hom ∧ HasStrataIn M 𝒮 N
  have h𝒩 : ∀ {x y : 𝒳} {V : C} {j : c.Label} {m : F.add hP x V ⟶ y}, 𝒩 x →
      P.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) m → 𝒩 y :=
    fun ⟨N, i, hi, hN⟩ hm => hN.exists_iso h𝒮 hi hm
  have hunit {m : ℕ} {f : steps m ⟶ single c} {J : 𝒳} (hJ : F.IsValueJoin (fun _ => 𝟙_ C) f J)
      {x x' : 𝒳} {ρ : x ⟶ x'} (hx : 𝒩 x) (hρ : P.IsStronglyCocartesian o ρ) :
      Set.BijOn (fun u : J ⟶ x => u ≫ ρ) {u | P.IsHomLift (𝟙 (single c)) u}
        {u | P.IsHomLift o u} := by
    obtain ⟨J₀, α, hα⟩ := M.exists_iso J hJ.obj_eq
    obtain ⟨N, i, hi, hN⟩ := hx
    exact M.bijOn_comp hα hi hρ (key (hJ.of_iso hα) hN)
  have hN' : 𝒩 ((M.incl _).obj N) := ⟨N, (M.incl _).mapIso (Iso.refl N), M.isHomLift (𝟙 N), hN⟩
  have hρ := M.isStronglyCocartesian o N
  exact M.bijective_map_of_bijOn ⟨fun u hu => isHomLift_comp hu hρ.toIsHomLift
    (Category.id_comp o).symm, hJ.injOn hF hF' hd h𝒩 hN' hρ fun hJ _ _ _ hx hρ =>
      (hunit hJ hx hρ).injOn, hJ.surjOn hF hF' hd h𝒩 hN' hρ fun hJ _ _ _ hx hρ =>
        (hunit hJ hx hρ).surjOn⟩

omit h𝒞 in
/-- **No maps from joins of values to negative shifts** over disjoint labels. -/
theorem IsValueJoin.eq_zero [RightRigidCategory C] (hF : F.KeepsUnits hP)
    (hF' : F.KeepsUnitsFirst hP) (hs : F.KeepsTriangles hP M) (hdc : d.cluster = ⊥)
    (H : ∀ {m : ℕ} {f : steps m ⟶ single d} {J : 𝒯 (single d)},
      F.IsValueJoin (fun _ => 𝟙_ C) f ((M.incl _).obj J) → ∀ {N : 𝒯 (single d)}, 𝒞 _ N →
        ∀ φ : J ⟶ N⟦(-1 : ℤ)⟧, φ = 0) {f : steps p ⟶ single d} {J N : 𝒯 (single d)}
    (hJ : F.IsValueJoin V f ((M.incl _).obj J)) (hN : 𝒮 ((M.incl _).obj N))
    (φ : J ⟶ N⟦(-1 : ℤ)⟧) : φ = 0 := by
  by_cases hd : d.isHecke = true
  swap
  · obtain ⟨m, f', hJ'⟩ := hJ.of_isHecke_eq_false hP (Bool.eq_false_iff.2 hd)
    exact H hJ' (h𝒮𝒞 hdc hN) φ
  let 𝒩 : ObjectProperty 𝒳 := fun x => ∃ (A : 𝒯 (single d)) (i : x ≅ (M.incl _).obj (A⟦(-1 : ℤ)⟧)),
    P.IsHomLift (𝟙 (single d)) i.hom ∧ 𝒮 ((M.incl _).obj A)
  have h𝒩 : ∀ {x y : 𝒳} {V : C} {j : d.Label} {m : F.add hP x V ⟶ y}, 𝒩 x →
      P.IsStronglyCocartesian (attachStep hd j (Equiv.swap 0 1)) m → 𝒩 y :=
    fun {x y V j m} ⟨A, i, hi, hA⟩ hm => by
      obtain ⟨G, hG, hm'⟩ := hs hd V j
      obtain ⟨n, hn⟩ := hm' (A⟦(-1 : ℤ)⟧)
      obtain ⟨e, he⟩ := exists_iso_attach M hi hm hn
      obtain ⟨g⟩ := hG.nonempty_negShiftIso A
      have := M.isHomLift g.hom
      exact ⟨G.obj A, e ≪≫ (M.incl _).mapIso g,
        (inferInstance : P.IsHomLift (𝟙 (single d)) (e.hom ≫ (M.incl _).map g.hom)),
        h𝒮.attach hd hdc hA (hm' A).choose_spec⟩
  have hunit {m : ℕ} {f : steps m ⟶ single d} {J : 𝒳} (hJ : F.IsValueJoin (fun _ => 𝟙_ C) f J)
      {x : 𝒳} (hx : 𝒩 x) : {u : J ⟶ x | P.IsHomLift (𝟙 (single d)) u}.Subsingleton := by
    obtain ⟨J₀, α, hα⟩ := M.exists_iso J hJ.obj_eq
    obtain ⟨A, i, hi, hA⟩ := hx
    have key (u : J ⟶ x) (hu : P.IsHomLift (𝟙 (single d)) u) :
        α.inv ≫ u ≫ i.hom = (M.incl _).map 0 := by
      obtain ⟨φ, hφ, -⟩ := M.existsUnique_map (α.inv ≫ u ≫ i.hom) inferInstance
      rw [← hφ, H (hJ.of_iso hα) (h𝒮𝒞 hdc hA) φ]
    exact fun u hu u' hu' => (cancel_mono i.hom).1 ((cancel_epi α.inv).1
      ((key u hu).trans (key u' hu').symm))
  have hN' : 𝒩 ((M.incl _).obj (N⟦(-1 : ℤ)⟧)) :=
    ⟨N, (M.incl _).mapIso (Iso.refl _), M.isHomLift (𝟙 _), hN⟩
  exact (M.existsUnique_map _ (M.isHomLift (0 : J ⟶ N⟦(-1 : ℤ)⟧))).unique
    (hJ.subsingleton (hc := hd) hF hF' h𝒩 (fun hJ _ hx => hunit hJ hx) hN' (M.isHomLift φ)
      (M.isHomLift 0)) rfl

end OneLabelFunctor

end SatakeTheory
