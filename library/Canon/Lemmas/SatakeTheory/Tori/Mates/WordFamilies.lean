import Canon.Lemmas.CategoryTheory.FiberedCategory.SegalActionOfEquivalence
import Canon.Lemmas.SatakeTheory.Tori.Mates.ActingCopowers

/-!
# Words over one object of the base

The objects over one object of the base are words for two fixed arrows out of it.  Families of
cocartesian spans compute the action of families of such words, and families of pairs give their
products.

See more: Lurie, *Higher algebra*, Section 4.2.1.

## Main definitions and results

* `SatakeTheory.fibreWord`: objects over one object of the base, as words.
* `SatakeTheory.exists_wordAction_iso`: families of spans compute the action.
* `SatakeTheory.wordProducts`: products of words from families of pairs.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Functor Category IsHomLift SegalAction

noncomputable section

namespace SatakeTheory

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] {𝒜 : Type u₂} [Category.{v₂} 𝒜]
  {𝒳 : Type u₃} [Category.{v₃} 𝒳] {q : 𝒜 ⥤ 𝒟} {r : 𝒳 ⥤ 𝒜} {d o : 𝒟}
  {T : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop}

/-- An arrow between objects of fibres lies over an arrow of the base. -/
theorem map_comp_eqToHom {d' : 𝒟} {a : q.Fiber d} {b : q.Fiber d'} {f : d ⟶ d'}
    {φ : Fiber.fiberInclusion.obj a ⟶ Fiber.fiberInclusion.obj b} (h : q.IsHomLift f φ)
    (g : d' ⟶ o) : q.map φ ≫ eqToHom b.2 ≫ g = eqToHom a.2 ≫ f ≫ g :=
  (assoc _ _ _).symm.trans ((congrArg (· ≫ g) (IsHomLift.commSq q f φ).w).trans (assoc _ _ _))

/-- Objects over `d` are words for two arrows from `d`. -/
def fibreWord (s : d ⟶ o) {t : d ⟶ o} (ht : T t) : q.Fiber d ⥤ Word q o T where
  obj a := {
    obj := Fiber.fiberInclusion.obj a
    s := eqToHom a.2 ≫ s
    t := eqToHom a.2 ≫ t
    mem := by
      obtain ⟨a, rfl⟩ := a
      exact (id_comp t).symm ▸ ht }
  map f := ⟨Fiber.fiberInclusion.map f,
    (map_comp_eqToHom f.2 s).trans (congrArg (_ ≫ ·) (id_comp s)),
    (map_comp_eqToHom f.2 t).trans (congrArg (_ ≫ ·) (id_comp t))⟩

/-- Cocartesian arrows over an arrow with another name of its source. -/
theorem isStronglyCocartesian_eqToHom_comp {p : 𝒳 ⥤ 𝒟} {a b : 𝒳} {s : d ⟶ o} {φ : a ⟶ b}
    (h : p.IsStronglyCocartesian s φ) {d' : 𝒟} (e : d' = d) :
    p.IsStronglyCocartesian (eqToHom e ≫ s) φ := by
  subst e
  exact (id_comp s).symm ▸ h

variable {𝒢 𝒦 : Type*} [Category* 𝒢] [Category* 𝒦]

/-- **Families of spans compute the action** of a family of words. -/
theorem exists_wordAction_iso (hr : IsTensored q r o T) {s t : d ⟶ o} (ht : T t)
    {w : 𝒢 ⥤ q.Fiber d} {J : 𝒦 ⥤ (r ⋙ q).Fiber o} {X : 𝒢 × 𝒦 ⥤ (r ⋙ q).Fiber d}
    {Y : 𝒢 × 𝒦 ⥤ (r ⋙ q).Fiber o} (i : X ⋙ fiberMap r q d ≅ CategoryTheory.Prod.fst _ _ ⋙ w)
    (π : X ⋙ Fiber.fiberInclusion ⟶ (CategoryTheory.Prod.snd _ _ ⋙ J) ⋙ Fiber.fiberInclusion)
    (hπ : ∀ x, (r ⋙ q).IsStronglyCocartesian (a := Fiber.fiberInclusion.obj (X.obj x))
      (b := Fiber.fiberInclusion.obj (J.obj x.2)) t (π.app x))
    (c : X ⋙ Fiber.fiberInclusion ⟶ Y ⋙ Fiber.fiberInclusion)
    (hc : ∀ x, (r ⋙ q).IsStronglyCocartesian (a := Fiber.fiberInclusion.obj (X.obj x))
      (b := Fiber.fiberInclusion.obj (Y.obj x)) s (c.app x)) :
    Nonempty (Y ≅ wordAction hr (w ⋙ fibreWord s ht) J) := by
  let W (x : 𝒢 × 𝒦) : Word q o T := (fibreWord s ht).obj (w.obj x.1)
  let g (x : 𝒢 × 𝒦) : r.obj (Fiber.fiberInclusion.obj (X.obj x)) ≅ (W x).obj :=
    Fiber.fiberInclusion.mapIso (i.app x)
  have hg (x) : q.IsHomLift (𝟙 (q.obj (W x).obj)) (g x).hom := by
    have h : q.IsHomLift (𝟙 d) (g x).hom := (i.app x).hom.2
    have e : q.obj (W x).obj = d := (w.obj x.1).2
    rwa [e]
  let π' (x : 𝒢 × 𝒦) : Fiber.fiberInclusion.obj (X.obj x) ⟶ Fiber.fiberInclusion.obj (J.obj x.2) :=
    π.app x
  let c' (x : 𝒢 × 𝒦) : Fiber.fiberInclusion.obj (X.obj x) ⟶ Fiber.fiberInclusion.obj (Y.obj x) :=
    c.app x
  have hπ' (x) : (r ⋙ q).IsStronglyCocartesian (W x).t (π' x) :=
    isStronglyCocartesian_eqToHom_comp (hπ x) _
  have hc' (x) : (r ⋙ q).IsStronglyCocartesian (W x).s (c' x) :=
    isStronglyCocartesian_eqToHom_comp (hc x) _
  choose α β hα hαA hαm hβ using fun x => exists_spanIso hr (W x) (g x) (π' x) (c' x)
  refine ⟨NatIso.ofComponents β fun {x y} f => ?_⟩
  let h : W x ⟶ W y := (fibreWord s ht).map (w.map f.1)
  let f' : Fiber.fiberInclusion.obj (X.obj x) ⟶ Fiber.fiberInclusion.obj (X.obj y) :=
    Fiber.fiberInclusion.map (X.map f)
  have hi : r.map f' ≫ (g y).hom = (g x).hom ≫ h.hom :=
    congrArg Fiber.fiberInclusion.map (i.hom.naturality f)
  have hf : f' ≫ π' y = π' x ≫ Fiber.fiberInclusion.map (J.map f.2) := π.naturality f
  have key : f' ≫ α y = α x ≫ pairMap hr h (J.map f.2) := hr.pair_hom_ext (W y) (J.obj y.2)
    (by
      rw [← cancel_mono (hr.wordIso (W y) (J.obj y.2)).hom, r.map_comp, r.map_comp, assoc, assoc,
        hαA, map_pairMap, reassoc_of% hαA x, hi])
    (by rw [assoc, assoc, hαm, pairMap_proj, reassoc_of% hαm x, hf])
  refine Fiber.hom_ext (@IsStronglyCocartesian.ext _ _ _ _ (r ⋙ q) _ _ _ _ (W x).s (c' x) _ _ _
    (𝟙 o) _ _ (Y.map f ≫ (β y).hom).2 ((β x).hom ≫ valueMap hr h (J.map f.2)).2 ?_)
  have hY : c' x ≫ Fiber.fiberInclusion.map (Y.map f) = f' ≫ c' y := (c.naturality f).symm
  refine (congrArg (c' x ≫ ·) (Fiber.fiberInclusion.map_comp _ _)).trans
    (Eq.trans ?_ (congrArg (c' x ≫ ·) (Fiber.fiberInclusion.map_comp _ _)).symm)
  rw [reassoc_of% hY, hβ, reassoc_of% hβ x, toValue_valueMap, reassoc_of% key]
  rfl

/-- Cocartesian arrows are cocartesian over their images. -/
theorem isStronglyCocartesian_map_self {p : 𝒳 ⥤ 𝒟} {a b : 𝒳} {s : d ⟶ o} {φ : a ⟶ b}
    (h : p.IsStronglyCocartesian s φ) : p.IsStronglyCocartesian (p.map φ) φ := by
  obtain rfl := domain_eq p s φ
  obtain rfl := codomain_eq p s φ
  exact IsHomLift.eq_of_isHomLift p s φ ▸ h

section Products

variable {e : 𝒟} {s t : d ⟶ o} (ht : T t) {s' t' : e ⟶ o} (ht' : T t') {l r m : e ⟶ d}
  (hl : l ≫ s = s') (hlr : l ≫ t = r ≫ s) (hr : r ≫ t = t') (hm : m ≫ s = s') (hm' : m ≫ t = t')
  {v : q.Fiber d} {w : 𝒢 ⥤ q.Fiber d} {A : 𝒢 ⥤ q.Fiber e} {S : 𝒢 ⥤ 𝒢}
  {L : A ⋙ Fiber.fiberInclusion ⟶ (Functor.const 𝒢).obj (Fiber.fiberInclusion.obj v)}
  {R : A ⋙ Fiber.fiberInclusion ⟶ w ⋙ Fiber.fiberInclusion}
  {M : A ⋙ Fiber.fiberInclusion ⟶ (S ⋙ w) ⋙ Fiber.fiberInclusion}
  (hL : ∀ x, q.IsStronglyCocartesian (a := Fiber.fiberInclusion.obj (A.obj x))
    (b := Fiber.fiberInclusion.obj v) l (L.app x))
  (hR : ∀ x, q.IsStronglyCocartesian (a := Fiber.fiberInclusion.obj (A.obj x))
    (b := Fiber.fiberInclusion.obj (w.obj x)) r (R.app x))
  (hM : ∀ x, q.IsStronglyCocartesian (a := Fiber.fiberInclusion.obj (A.obj x))
    (b := Fiber.fiberInclusion.obj (w.obj (S.obj x))) m (M.app x))

/-- **Products of words from families** of pairs over one object of the base. -/
def wordProducts : WordProducts ((fibreWord s ht).obj v) (w ⋙ fibreWord s ht) where
  shift := S
  product G := {
    pair := (fibreWord s' ht').obj (A.obj G)
    cut := {
      left := L.app G
      right := R.app G
      left_s := (map_comp_eqToHom (hL G).toIsHomLift s).trans (congrArg (_ ≫ ·) hl)
      left_t := (map_comp_eqToHom (hL G).toIsHomLift t).trans ((congrArg (_ ≫ ·) hlr).trans
        (map_comp_eqToHom (hR G).toIsHomLift s).symm)
      right_t := (map_comp_eqToHom (hR G).toIsHomLift t).trans (congrArg (_ ≫ ·) hr)
      cocartesian_left := isStronglyCocartesian_map_self (hL G)
      cocartesian_right := isStronglyCocartesian_map_self (hR G) }
    toProduct := ⟨M.app G,
      (map_comp_eqToHom (hM G).toIsHomLift s).trans (congrArg (_ ≫ ·) hm),
      (map_comp_eqToHom (hM G).toIsHomLift t).trans (congrArg (_ ≫ ·) hm')⟩
    cocartesian := isStronglyCocartesian_map_self (hM G) }
  pairMap t := (fibreWord s' ht').map (A.map t)
  toProduct_comp t := WordHom.ext (M.naturality t).symm
  left_comp t := ((L.naturality t).trans (comp_id _)).symm
  right_comp t := (R.naturality t).symm

end Products

end SatakeTheory
