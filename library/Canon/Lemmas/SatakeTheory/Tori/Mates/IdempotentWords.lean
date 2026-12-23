import Canon.Lemmas.SatakeTheory.Tori.Mates.WordFamilies

/-!
# Words that are their own squares

A word may be its own product, in an associative way.  Then its action is isomorphic to its square,
by a comparison on which the word acts as this comparison.  This holds for the objects of a section
with cocartesian arrows, if the arrows of the base satisfy the identities of a monoid that acts.

See more: Lurie, *Higher algebra*, Section 4.2.1.

## Main definitions and results

* `SatakeTheory.WordProduct.actIso`: the action of a product.
* `SatakeTheory.WordProduct.map_iso_hom`: associativity.
* `SatakeTheory.sectionWord`: words of a section.
* `SatakeTheory.exists_act_comp_act_iso`: words of a section that are their own squares.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Functor Category SegalAction IsHomLift

noncomputable section

namespace SatakeTheory

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] {𝒜 : Type u₂} [Category.{v₂} 𝒜]
  {𝒳 : Type u₃} [Category.{v₃} 𝒳]
  {q : 𝒜 ⥤ 𝒟} {r : 𝒳 ⥤ 𝒜} {o : 𝒟} {T : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop} (hr : IsTensored q r o T)

/-- The action of a product of words, as functors. -/
def WordProduct.actIso {W W₁ W₂ : Word q o T} (P : WordProduct W W₁ W₂) :
    act hr W ≅ act hr W₂ ⋙ act hr W₁ :=
  NatIso.ofComponents (P.iso hr) fun x => P.iso_naturality hr P (𝟙 _) (𝟙 _) (𝟙 _)
    ((comp_id _).trans (id_comp _).symm) (id_comp _).symm ((comp_id _).trans (id_comp _).symm) x

/-- **Associativity of an idempotent word**: if a word is its own product in an associative way,
then it acts on the comparison with its square as this comparison. -/
theorem WordProduct.map_iso_hom {W V : Word q o T} (P : WordProduct W W W) (c : Cut V P.pair W)
    (c' : Cut V W P.pair) (e₁ : c.left ≫ P.cut.left = c'.left)
    (e₂ : c.left ≫ P.cut.right = c'.right ≫ P.cut.left) (e₃ : c.right = c'.right ≫ P.cut.right)
    {h h' : V ⟶ P.pair} (hl : c.left ≫ P.toProduct.hom = h.hom ≫ P.cut.left)
    (hh : c.right = h.hom ≫ P.cut.right) (hl' : c'.left = h'.hom ≫ P.cut.left)
    (hh' : c'.right ≫ P.toProduct.hom = h'.hom ≫ P.cut.right)
    (hm : h ≫ P.toProduct = h' ≫ P.toProduct) (m : (r ⋙ q).Fiber o) :
    valueMap hr (𝟙 W) (P.iso hr m).hom = (P.iso hr (hr.valueFiber W m)).hom := by
  have h₁ := valueMap_comp_split hr c P.cut h P.toProduct (𝟙 W) hl
    ((comp_id _).trans hh) (𝟙 m)
  have h₂ := valueMap_comp_split hr c' P.cut h' (𝟙 W) P.toProduct ((comp_id _).trans hl') hh' (𝟙 m)
  have h₃ := split_assoc hr c P.cut c' P.cut e₁ e₂ e₃ m
  have h₄ : valueMap hr h (𝟙 m) ≫ split hr P.cut m = valueMap hr h' (𝟙 m) ≫ split hr P.cut m := by
    rw [← P.valueMap_comp_iso, ← assoc, ← assoc, valueMap_comp, valueMap_comp, hm]
  have : IsIso (split hr c' m ≫ valueMap hr (𝟙 W) (valueMap hr P.toProduct (𝟙 m))) :=
    have := isIso_valueMap hr P.toProduct P.cocartesian m
    have : IsIso (valueMap hr (𝟙 W) (valueMap hr P.toProduct (𝟙 m))) :=
      inferInstanceAs (IsIso ((act hr W).map _))
    inferInstance
  rw [← cancel_epi (split hr c' m ≫ valueMap hr (𝟙 W) (valueMap hr P.toProduct (𝟙 m)))]
  trans split hr c' m ≫ valueMap hr (𝟙 W) (split hr P.cut m)
  · rw [← P.valueMap_comp_iso, valueMap_map_comp, assoc]
  · rw [← h₂, ← h₄, h₁, valueMap_id, assoc, P.valueMap_comp_iso, h₃]

section Section

variable {s : 𝒟 ⥤ 𝒜} (hs : ∀ {d e : 𝒟} (f : d ⟶ e), q.IsStronglyCocartesian f (s.map f))

include hs in
/-- Objects of the section lie over objects of the base. -/
theorem obj_section_obj (d : 𝒟) : q.obj (s.obj d) = d :=
  have := (hs (𝟙 d)).toIsHomLift
  domain_eq q (𝟙 d) (s.map (𝟙 d))

/-- The word of an object over the base with two arrows. -/
def sectionWord {d : 𝒟} (a : d ⟶ o) {t : d ⟶ o} (ht : T t) : Word q o T :=
  (fibreWord a ht).obj (Fiber.mk (obj_section_obj hs d))

include hs in
/-- Arrows of the section lie over arrows of the base. -/
theorem map_section_map {d e : 𝒟} (f : d ⟶ e) (g : e ⟶ o) :
    q.map (s.map f) ≫ eqToHom (obj_section_obj hs e) ≫ g =
      eqToHom (obj_section_obj hs d) ≫ f ≫ g :=
  map_comp_eqToHom (a := Fiber.mk (obj_section_obj hs d)) (b := Fiber.mk (obj_section_obj hs e))
    (hs f).toIsHomLift g

/-- Arrows of the base as arrows of words. -/
def sectionWordHom {d e : 𝒟} {a t : d ⟶ o} (ht : T t) {a' t' : e ⟶ o} (ht' : T t') (f : d ⟶ e)
    (ha : f ≫ a' = a) (h : f ≫ t' = t) : sectionWord hs a ht ⟶ sectionWord hs a' ht' :=
  ⟨s.map f, (map_section_map hs f a').trans (congrArg (_ ≫ ·) ha),
    (map_section_map hs f t').trans (congrArg (_ ≫ ·) h)⟩

/-- Two arrows of the base cut a word. -/
def sectionCut {d e e' : 𝒟} {a t : d ⟶ o} (ht : T t) {a₁ t₁ : e ⟶ o} (ht₁ : T t₁) {a₂ t₂ : e' ⟶ o}
    (ht₂ : T t₂) (l : d ⟶ e) (k : d ⟶ e') (h₁ : l ≫ a₁ = a) (h₂ : l ≫ t₁ = k ≫ a₂)
    (h₃ : k ≫ t₂ = t) :
    Cut (sectionWord hs a ht) (sectionWord hs a₁ ht₁) (sectionWord hs a₂ ht₂) where
  left := s.map l
  right := s.map k
  left_s := (map_section_map hs l a₁).trans (congrArg (_ ≫ ·) h₁)
  left_t := (map_section_map hs l t₁).trans ((congrArg (_ ≫ ·) h₂).trans
    (map_section_map hs k a₂).symm)
  right_t := (map_section_map hs k t₂).trans (congrArg (_ ≫ ·) h₃)
  cocartesian_left := isStronglyCocartesian_map_self (hs l)
  cocartesian_right := isStronglyCocartesian_map_self (hs k)

variable {d₁ d₂ d₃ : 𝒟} {a t : d₁ ⟶ o} {l m k : d₂ ⟶ d₁} {L R H H' : d₃ ⟶ d₂}

/-- **Words that are their own squares**: the word of an object of a section acts like its square,
by a comparison on which it acts as this comparison, if its two arrows satisfy the identities of a
monoid that acts. -/
theorem exists_act_comp_act_iso (ht : T t) (ht₂ : T (k ≫ t)) (ht₃ : T (R ≫ k ≫ t))
    (h₁ : m ≫ a = l ≫ a) (h₂ : l ≫ t = k ≫ a) (h₃ : m ≫ t = k ≫ t) (h₄ : L ≫ k = R ≫ l)
    (h₅ : L ≫ m = H ≫ l) (h₆ : R ≫ k = H ≫ k) (h₇ : L ≫ l = H' ≫ l) (h₈ : R ≫ m = H' ≫ k)
    (h₉ : H ≫ m = H' ≫ m) :
    ∃ μ : act hr (sectionWord hs a ht) ⋙ act hr (sectionWord hs a ht) ≅
        act hr (sectionWord hs a ht),
      ∀ x, (act hr (sectionWord hs a ht)).map (μ.hom.app x) =
        μ.hom.app ((act hr (sectionWord hs a ht)).obj x) := by
  let P : WordProduct (sectionWord hs a ht) (sectionWord hs a ht) (sectionWord hs a ht) :=
    { pair := sectionWord hs (l ≫ a) ht₂
      cut := sectionCut hs ht₂ ht ht l k rfl h₂ rfl
      toProduct := sectionWordHom hs ht₂ ht m h₁ h₃
      cocartesian := isStronglyCocartesian_map_self (hs m) }
  let c : Cut (sectionWord hs (L ≫ l ≫ a) ht₃) P.pair (sectionWord hs a ht) :=
    sectionCut hs ht₃ ht₂ ht L (R ≫ k) rfl (by simp [h₂, reassoc_of% h₄]) (assoc _ _ _)
  let c' : Cut (sectionWord hs (L ≫ l ≫ a) ht₃) (sectionWord hs a ht) P.pair :=
    sectionCut hs ht₃ ht ht₂ (L ≫ l) R (assoc _ _ _) (by simp [h₂, reassoc_of% h₄]) rfl
  let h : sectionWord hs (L ≫ l ≫ a) ht₃ ⟶ P.pair :=
    sectionWordHom hs ht₃ ht₂ H (by rw [← reassoc_of% h₅, h₁]) (by rw [← reassoc_of% h₆])
  let h' : sectionWord hs (L ≫ l ≫ a) ht₃ ⟶ P.pair :=
    sectionWordHom hs ht₃ ht₂ H' (by rw [← reassoc_of% h₇]) (by rw [← reassoc_of% h₈, h₃])
  have e {x y z z' : 𝒟} {f : x ⟶ y} {g : y ⟶ z} {f' : x ⟶ z'} {g' : z' ⟶ z} (w : f ≫ g = f' ≫ g') :
      s.map f ≫ s.map g = s.map f' ≫ s.map g' := by
    rw [← s.map_comp, w, s.map_comp]
  have key (x) := P.map_iso_hom hr c c' (s.map_comp L l).symm (e h₄) (s.map_comp R k) (h := h)
    (h' := h') (e h₅) ((s.map_comp R k).trans (e h₆)) ((s.map_comp L l).trans (e h₇)) (e h₈)
    (WordHom.ext (e h₉)) x
  exact ⟨(P.actIso hr).symm, fun x => congrArg Iso.inv (Iso.ext (key x) :
    (act hr (sectionWord hs a ht)).mapIso (P.iso hr x) = P.iso hr (hr.valueFiber _ x))⟩

end Section

end SatakeTheory
