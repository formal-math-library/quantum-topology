import Canon.Lemmas.HigherFusion.FusionTwo.CentralEndTransparent
import Canon.Lemmas.ShortProofs.HigherFusion.WittBimodule.Families

/-!
# Averages along condensations and transport of exchanges

The average of a 2-morphism along a condensation, its image under a strict 2-functor, and the
transport of squares and of interchanges along equalities of objects.
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace ShortProofs.HigherFusion.WittBimodule

section Average

variable {B : Type*} [Bicategory B] {a a' : B} {Za Za' : a ⟶ a} {Zb Zb' : a' ⟶ a'}

/-- The average of a 2-morphism along a condensation and exchanges with its two factors. -/
def average {F : a ⟶ a'} {G : a' ⟶ a} (n : Za ≫ F ≅ F ≫ Zb) (n' : Za' ≫ F ≅ F ≫ Zb')
    (ν : Zb ⟶ Zb') (S : 𝟙 a ⟶ F ≫ G) (R : F ≫ G ⟶ 𝟙 a) : Za ⟶ Za' :=
  (ρ_ Za).inv ≫ Za ◁ S ≫ (α_ Za F G).inv ≫ n.hom ▷ G ≫ (F ◁ ν) ▷ G ≫ n'.inv ▷ G ≫
    (α_ Za' F G).hom ≫ Za' ◁ R ≫ (ρ_ Za').hom

/-- A 2-morphism that commutes with the exchanges is its own average. -/
theorem average_eq {F : a ⟶ a'} {G : a' ⟶ a} {n : Za ≫ F ≅ F ≫ Zb} {n' : Za' ≫ F ≅ F ≫ Zb'}
    {ν : Zb ⟶ Zb'} {η : Za ⟶ Za'} {S : 𝟙 a ⟶ F ≫ G} {R : F ≫ G ⟶ 𝟙 a}
    (h : LegsComm n n' η ν) (hSR : S ≫ R = 𝟙 _) : average n n' ν S R = η := by
  have h' : n.hom ≫ F ◁ ν ≫ n'.inv = η ▷ F := by
    unfold LegsComm at h
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  unfold average
  rw [← comp_whiskerRight_assoc (F ◁ ν), ← comp_whiskerRight_assoc, h']
  calc _ = (ρ_ Za).inv ≫ (Za ◁ S ≫ η ▷ (F ≫ G)) ≫ Za' ◁ R ≫ (ρ_ Za').hom := by simp
    _ = η := by
      rw [whisker_exchange]
      simp [← Bicategory.whiskerLeft_comp_assoc, hSR, whiskerRight_id]

end Average

variable {k : Type w} [Field k]

section Transport

variable {B : LinearTwoCat.{w, u} k}

/-- Averages of data that agree up to transport agree up to transport. -/
theorem average_congr {a a' : B} {F F₁ : a ⟶ a'} {G G₁ : a' ⟶ a}
    {Za Za' Za₁ Za₁' : a ⟶ a} {Zb Zb' Zb₁ Zb₁' : a' ⟶ a'} {n : Za ≫ F ≅ F ≫ Zb}
    {n' : Za' ≫ F ≅ F ≫ Zb'} {ν : Zb ⟶ Zb'} {S : 𝟙 a ⟶ F ≫ G} {R : F ≫ G ⟶ 𝟙 a}
    {m : Za₁ ≫ F₁ ≅ F₁ ≫ Zb₁} {m' : Za₁' ≫ F₁ ≅ F₁ ≫ Zb₁'} {μ : Zb₁ ⟶ Zb₁'}
    {S₁ : 𝟙 a ⟶ F₁ ≫ G₁} {R₁ : F₁ ≫ G₁ ⟶ 𝟙 a}
    (hF : F = F₁) (hG : G = G₁) (hA : Za = Za₁) (hA' : Za' = Za₁') (hB : Zb = Zb₁)
    (hB' : Zb' = Zb₁') (hn : HEq n.hom m.hom) (hn' : HEq n'.hom m'.hom) (hν : HEq ν μ)
    (hS : HEq S S₁) (hR : HEq R R₁) : HEq (average n n' ν S R) (average m m' μ S₁ R₁) := by
  subst hF hG hA hA' hB hB'
  obtain rfl := Iso.ext (eq_of_heq hn); obtain rfl := Iso.ext (eq_of_heq hn')
  obtain rfl := eq_of_heq hν; obtain rfl := eq_of_heq hS; obtain rfl := eq_of_heq hR
  rfl

/-- 2-morphisms between the legs commute with squares as soon as they do up to transport. -/
theorem legsComm_of_heq {a b a₁ b₁ : B} {F : a ⟶ b} {F₁ : a₁ ⟶ b₁} {Za Za' : a ⟶ a}
    {Zb Zb' : b ⟶ b} {Za₁ Za₁' : a₁ ⟶ a₁} {Zb₁ Zb₁' : b₁ ⟶ b₁} {n : Za ≫ F ≅ F ≫ Zb}
    {n' : Za' ≫ F ≅ F ≫ Zb'} {m : Za₁ ≫ F₁ ≅ F₁ ≫ Zb₁} {m' : Za₁' ≫ F₁ ≅ F₁ ≫ Zb₁'}
    {s : Za ⟶ Za'} {t : Zb ⟶ Zb'} {s₁ : Za₁ ⟶ Za₁'} {t₁ : Zb₁ ⟶ Zb₁'}
    (ha : a = a₁) (hb : b = b₁) (hF : HEq F F₁) (hA : HEq Za Za₁) (hA' : HEq Za' Za₁')
    (hB : HEq Zb Zb₁) (hB' : HEq Zb' Zb₁') (hn : HEq n.hom m.hom) (hn' : HEq n'.hom m'.hom)
    (hs : HEq s s₁) (ht : HEq t t₁) (h : LegsComm n n' s t) : LegsComm m m' s₁ t₁ := by
  subst ha hb; obtain rfl := eq_of_heq hF
  obtain rfl := eq_of_heq hA; obtain rfl := eq_of_heq hA'
  obtain rfl := eq_of_heq hB; obtain rfl := eq_of_heq hB'
  obtain rfl := Iso.ext (eq_of_heq hn); obtain rfl := Iso.ext (eq_of_heq hn')
  obtain rfl := eq_of_heq hs; obtain rfl := eq_of_heq ht
  exact h

/-- A moved square has the moved inverse. -/
theorem castSquare_inv_heq {a b a' b' : B} (ha : a = a') (hb : b = b') {p : a ⟶ a}
    {q : a ⟶ b} {r : b ⟶ b} (e : p ≫ q ≅ q ≫ r) {f : a' ⟶ b'} (hf : HEq q f) :
    HEq (castSquare ha hb e hf).inv e.inv := by
  subst ha; subst hb; obtain rfl := eq_of_heq hf; rfl

end Transport

variable {κ : Type*} {A B : LinearTwoCat.{w, u} k} {o : κ → A} {o' : κ → B}

namespace Along

variable (P : Along A B o o') {s t : κ}

/-- The image of a square. -/
def mapSquare {Za : o s ⟶ o s} {Zb : o t ⟶ o t} {p : o s ⟶ o t} (n : Za ≫ p ≅ p ≫ Zb) :
    (P.map s s).obj Za ≫ (P.map s t).obj p ≅ (P.map s t).obj p ≫ (P.map t t).obj Zb :=
  eqToIso (P.map_comp Za p).symm ≪≫ (P.map s t).mapIso n ≪≫ eqToIso (P.map_comp p Zb)

/-- The image of an inclusion of an identity. -/
def mapUnit {p : o s ⟶ o t} {q : o t ⟶ o s} (η : 𝟙 (o s) ⟶ p ≫ q) :
    𝟙 (o' s) ⟶ (P.map s t).obj p ≫ (P.map t s).obj q :=
  eqToHom (P.map_id s).symm ≫ (P.map s s).map η ≫ eqToHom (P.map_comp p q)

/-- The image of a projection to an identity. -/
def mapCounit {p : o s ⟶ o t} {q : o t ⟶ o s} (η : p ≫ q ⟶ 𝟙 (o s)) :
    (P.map s t).obj p ≫ (P.map t s).obj q ⟶ 𝟙 (o' s) :=
  (eqToIso (P.map_comp p q)).inv ≫ (P.map s s).map η ≫ eqToHom (P.map_id s)

theorem mapUnit_mapCounit {p : o s ⟶ o t} {q : o t ⟶ o s} {η : 𝟙 (o s) ⟶ p ≫ q}
    {θ : p ≫ q ⟶ 𝟙 (o s)} (h : η ≫ θ = 𝟙 _) : P.mapUnit η ≫ P.mapCounit θ = 𝟙 _ := by
  simp [mapUnit, mapCounit, ← Functor.map_comp_assoc, h]

/-- The image of an average is the average of the images. -/
theorem map_average {Za Za' : o s ⟶ o s} {Zb Zb' : o t ⟶ o t} {F : o s ⟶ o t} {G : o t ⟶ o s}
    (n : Za ≫ F ≅ F ≫ Zb) (n' : Za' ≫ F ≅ F ≫ Zb') (ν : Zb ⟶ Zb') (S : 𝟙 (o s) ⟶ F ≫ G)
    (R : F ≫ G ⟶ 𝟙 (o s)) :
    (P.map s s).map (average n n' ν S R) =
      average (P.mapSquare n) (P.mapSquare n') ((P.map t t).map ν) (P.mapUnit S)
        (P.mapCounit R) := by
  simp [average, mapSquare, mapUnit, mapCounit, Bicategory.Strict.rightUnitor_eqToIso,
    Bicategory.Strict.associator_eqToIso, eqToHom_map, P.map_whiskerLeft, P.map_whiskerRight,
    Bicategory.whiskerLeft_eqToHom, Bicategory.eqToHom_whiskerRight]

end Along

namespace Family

variable {P : Along A B o o'} (Φ : Family P) {s₀ t : κ} (H : HalfBraid (Φ.endo s₀))

/-- The image of an inclusion of an identity commutes with the exchanges. -/
theorem squareComm_mapUnit {s t : κ} {p : o s ⟶ o t} {q : o t ⟶ o s} (η : 𝟙 (o s) ⟶ p ≫ q) :
    SquareComm (idNat (Φ.endo s)) (pasteNat (Φ.iso p) (Φ.iso q)) (P.mapUnit η) (P.mapUnit η) :=
  (SquareComm.inv (eqToIso (P.map_id s)) (eqToIso (P.map_id s)) (Φ.iso_id s)).comp
    ((Φ.natural η).comp (Φ.comp p q))

/-- The image of a projection to an identity commutes with the exchanges. -/
theorem squareComm_mapCounit {s t : κ} {p : o s ⟶ o t} {q : o t ⟶ o s}
    (η : p ≫ q ⟶ 𝟙 (o s)) :
    SquareComm (pasteNat (Φ.iso p) (Φ.iso q)) (idNat (Φ.endo s)) (P.mapCounit η)
      (P.mapCounit η) :=
  (SquareComm.inv (eqToIso (P.map_comp p q)) (eqToIso (P.map_comp p q)) (Φ.comp p q)).comp
    ((Φ.natural η).comp (Φ.iso_id s))

/-- Along a family that agrees with the half-braiding at `s₀`, a condensation makes a named
object a retract. -/
@[reducible] def retract (hH : ∀ a : o s₀ ⟶ o s₀, H.iso ((P.map s₀ s₀).obj a) = Φ.iso a)
    {p : o t ⟶ o s₀} {q : o s₀ ⟶ o t} (η : 𝟙 (o t) ⟶ p ≫ q) (θ : p ≫ q ⟶ 𝟙 (o t))
    (h : η ≫ θ = 𝟙 _) : Retract H where
  pt := o' t
  endo := Φ.endo t
  p := (P.map t s₀).obj p
  q := (P.map s₀ t).obj q
  s := P.mapUnit η
  r := P.mapCounit θ
  fac := P.mapUnit_mapCounit h
  φ := Φ.iso p
  ψ := Φ.iso q
  glue := by
    have e := H.natural (eqToIso (P.map_comp q p)).inv
    rw [hH] at e
    exact Retract.eq_of_squareComm_isIso
      (SquareComm.inv (eqToIso (P.map_comp q p)) (eqToIso (P.map_comp q p)) (Φ.comp q p)) e
  r_comm := Φ.squareComm_mapCounit θ

/-- On the values of the family the extension is the family. -/
theorem exchange_retract (hH : ∀ a : o s₀ ⟶ o s₀, H.iso ((P.map s₀ s₀).obj a) = Φ.iso a)
    {p : o t ⟶ o s₀} {q : o s₀ ⟶ o t} (η : 𝟙 (o t) ⟶ p ≫ q) (θ : p ≫ q ⟶ 𝟙 (o t))
    (h : η ≫ θ = 𝟙 _) (a : o t ⟶ o t) :
    Retract.exchange (Φ.retract H hH η θ h) (Φ.retract H hH η θ h) ((P.map t t).obj a) =
      Φ.iso a := by
  refine (Retract.IsExchange.eq_exchange ?_).symm
  have h1 := (((SquareComm.inv (eqToIso (P.map_comp q a)) (eqToIso (P.map_comp q a))
    (Φ.comp q a))).whiskerRight (Φ.iso p)).comp
      (SquareComm.inv (eqToIso (P.map_comp (q ≫ a) p)) (eqToIso (P.map_comp (q ≫ a) p))
        (Φ.comp (q ≫ a) p))
  have e := H.natural ((eqToIso (P.map_comp q a)).inv ▷ (P.map t s₀).obj p ≫
    (eqToIso (P.map_comp (q ≫ a) p)).inv)
  rw [hH] at e
  exact Retract.eq_of_squareComm_isIso h1 e

end Family

end ShortProofs.HigherFusion.WittBimodule
