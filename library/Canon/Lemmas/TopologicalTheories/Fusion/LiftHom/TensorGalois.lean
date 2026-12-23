/-
The Galois datum of a point on the image of an endomorphism of the unit.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.LiftHom.Galois
import Canon.Lemmas.TopologicalTheories.Fusion.LiftHom.Transport

/-!
# Galois data from the unit

An endomorphism `a` of the unit with a unit `η`, automorphisms `γ x` and a point `r` of its image
whose conjugates come from the automorphisms gives a Galois datum on every category of
1-morphisms as soon as the points see all 2-morphisms; a dual of the point then makes the lift
essentially surjective.

* `FarTopology.Fusion.UnitPoint`: the data on the unit.
* `FarTopology.Fusion.UnitPoint.isEquivalence_lift`: the lift is an equivalence.
-/

universe z w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.GradedTwoVect PointConjugation UnitTransport

variable {k : Type z} [Field k] {G : Type} [Group G] {ω : (Fin 4 → G) → kˣ}
  {hω : IsNormalizedCocycle ω} {Z : Type u} [Bicategory.{w, v} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  (K : CentralHomomorphism Br (GradedTwoVect.monoidal ω hω))
  [∀ a b : Z, Preadditive (a ⟶ b)] [Fintype G]

/-- An endomorphism of the unit with a point of its image. -/
structure UnitPoint where
  /-- The endomorphism. -/
  a : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit
  /-- Its unit. -/
  η : 𝟙 _ ⟶ a
  /-- A retraction of the unit. -/
  retr : a ⟶ 𝟙 _
  /-- The retraction splits the unit. -/
  η_retr : η ≫ retr = 𝟙 _
  /-- The automorphisms. -/
  γ : G → (a ⟶ a)
  /-- The sum of the automorphisms, as a map to the identity. -/
  π : a ⟶ 𝟙 _
  /-- The sum of the automorphisms passes the unit. -/
  sum_γ : ∑ x, γ x = π ≫ η
  /-- The point. -/
  r : K.map a ⟶ K.map (𝟙 MZ.tensorUnit.unit)
  /-- The unit followed by the point is the identity. -/
  η_r : K.map₂ η ≫ r = 𝟙 _
  /-- The conjugates of the point. -/
  related_r (x : G) : Related (K.cell a) (K.cell (𝟙 _)) (point x) r (K.map₂ (γ x) ≫ r)

variable {K} (P : UnitPoint K) {b b' : Z}

/-- The point at an object. -/
def UnitPoint.pointAt (c : Z) : K.map (twist MZ P.a c) ⟶ K.map (𝟙 c) :=
  transport K P.r c ≫ K.map₂ (twistId MZ c).hom

/-- The inclusion at an object. -/
def UnitPoint.unitAt (c : Z) : 𝟙 c ⟶ twist MZ P.a c :=
  (twistId MZ c).inv ≫ twist₂ MZ P.η c

omit [∀ a b : Z, Preadditive (a ⟶ b)] [Fintype G] in
/-- The image of an isomorphism followed by the image of its inverse. -/
theorem map₂_inv_hom {c d : Z} {f g : c ⟶ d} (e : f ≅ g) :
    K.map₂ e.inv ≫ K.map₂ e.hom = 𝟙 _ := by
  rw [← K.map₂_comp, e.inv_hom_id, K.map₂_id]

/-- The inclusion at an object followed by the point. -/
theorem UnitPoint.unitAt_pointAt (c : Z) : K.map₂ (P.unitAt c) ≫ P.pointAt c = 𝟙 _ := by
  rw [unitAt, pointAt, K.map₂_comp, Category.assoc, ← transport_map₂, ← Category.assoc
    (transport K _ c), ← transport_comp, P.η_r, transport_id, Category.id_comp, map₂_inv_hom]

/-- The conjugates of the point at an object. -/
theorem UnitPoint.related_pointAt (x : G) (c : Z) :
    Related (K.cell (twist MZ P.a c)) (K.cell (𝟙 c)) (point x) (P.pointAt c)
      (K.map₂ (twist₂ MZ (P.γ x) c) ≫ P.pointAt c) := by
  have h := (related_transport K (P.related_r x) c).comp
    (Related.of_compatible (K.cell_map₂ (twistId MZ c).hom) (point x))
  rw [transport_comp, transport_map₂, Category.assoc] at h
  exact h

/-- The extension of a 1-morphism. -/
abbrev UnitPoint.extension (f : b ⟶ b') : b ⟶ b' :=
  f ≫ twist MZ P.a b'

/-- The point of an extension. -/
def UnitPoint.extensionPoint (f : b ⟶ b') : K.map (P.extension f) ⟶ K.map f :=
  mapLeft K f (P.pointAt b') ≫ K.map₂ (ρ_ f).hom

variable [∀ a b : Z, Linear k (a ⟶ b)] (hMZ : MZ.IsLinear k) (hG : (Fintype.card G : k) ≠ 0)

include hMZ in
/-- The sum of the automorphisms at an object passes the inclusion. -/
theorem UnitPoint.sum_twist₂ (c : Z) :
    ∑ x, twist₂ MZ (P.γ x) c = (twist₂ MZ P.π c ≫ (twistId MZ c).hom) ≫ P.unitAt c := by
  rw [unitAt, Category.assoc, Iso.hom_inv_id_assoc, ← twist₂_comp, ← P.sum_γ]
  refine (map_sum (AddMonoidHom.mk' (fun η : P.a ⟶ P.a => twist₂ MZ η c) fun η θ => ?_) P.γ
    Finset.univ).symm
  have h := hMZ.map₂_add_smul_left η θ (𝟙 (𝟙 c)) 1
  rw [one_smul, one_smul] at h
  simp only [twist₂, h, hMZ.toLocallyLinear.add_whiskerRight,
    hMZ.toLocallyLinear.whiskerLeft_add]
  rfl

/-- **The Galois datum of a point on the unit.** -/
def UnitPoint.galoisDatum
    (hbij : ∀ f f' : b ⟶ b',
      Function.Bijective fun φ : f ⟶ P.extension f' => K.map₂ φ ≫ P.extensionPoint f') :
    GaloisDatum K b b' where
  W := P.extension
  ρ := P.extensionPoint
  γ x f := f ◁ twist₂ MZ (P.γ x) b'
  ι f := (ρ_ f).inv ≫ f ◁ P.unitAt b'
  ι_ρ f := by
    rw [K.map₂_comp, Category.assoc, ← mapLeft_map₂, extensionPoint, ← Category.assoc
        (mapLeft K _ _),
      ← mapLeft_comp, P.unitAt_pointAt, mapLeft_id, Category.id_comp, map₂_inv_hom]
  related_ρ x f := by
    have h := (related_mapLeft K f (P.related_pointAt x b')).comp
      (Related.of_compatible (K.cell_map₂ (ρ_ f).hom) (point x))
    rw [mapLeft_comp, mapLeft_map₂, Category.assoc] at h
    exact h
  bijective := hbij
  mono_ι f := by
    have e : P.unitAt b' ≫ twist₂ MZ P.retr b' ≫ (twistId MZ b').hom = 𝟙 _ := by
      rw [unitAt, Category.assoc, ← Category.assoc (twist₂ MZ _ _), ← twist₂_comp, P.η_retr,
        twist₂_id, Category.id_comp, Iso.inv_hom_id]
    refine (SplitMono.mk (f ◁ (twist₂ MZ P.retr b' ≫ (twistId MZ b').hom) ≫ (ρ_ f).hom)
      ?_).mono
    simp only [Category.assoc, ← Bicategory.whiskerLeft_comp_assoc, e,
      Bicategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]
  fixed {f f'} φ h := by
    have := hMZ.toLocallyLinear
    refine ⟨(Fintype.card G : k)⁻¹ • (φ ≫
      f' ◁ (twist₂ MZ P.π b' ≫ (twistId MZ b').hom) ≫ (ρ_ f').hom), ?_⟩
    have hs : ∑ x, φ ≫ f' ◁ twist₂ MZ (P.γ x) b' = (Fintype.card G : k) • φ := by
      rw [Finset.sum_congr rfl fun x _ => h x, Finset.sum_const, Finset.card_univ,
        Nat.cast_smul_eq_nsmul k]
    rw [← Preadditive.comp_sum] at hs
    have hw := map_sum (AddMonoidHom.mk' (fun t : twist MZ P.a b' ⟶ twist MZ P.a b' => f' ◁ t)
      fun t t' => this.whiskerLeft_add f' t t') (fun x => twist₂ MZ (P.γ x) b') Finset.univ
    simp only [AddMonoidHom.mk'_apply] at hw
    rw [← hw, P.sum_twist₂ hMZ] at hs
    rw [Linear.smul_comp, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
      ← Bicategory.whiskerLeft_comp, hs, smul_smul, inv_mul_cancel₀ hG, one_smul]

/-- A dual of the point at an extension. -/
def UnitPoint.extensionDual (s : K.map (𝟙 MZ.tensorUnit.unit) ⟶ K.map P.a) (f : b ⟶ b') :
    K.map f ⟶ K.map (P.extension f) :=
  K.map₂ (ρ_ f).inv ≫ mapLeft K f (K.map₂ (twistId MZ b').inv ≫ transport K s b')

omit [∀ a b : Z, Linear k (a ⟶ b)] in
/-- The conjugates of a dual at an extension meet the point as those at the unit do. -/
theorem UnitPoint.conj_extensionDual {s : K.map (𝟙 MZ.tensorUnit.unit) ⟶ K.map P.a} {x : G}
    {p : Prop} [Decidable p]
    (hs : conj ((K.lift _ _).obj (𝟙 _)) ((K.lift _ _).obj P.a) x s ≫ P.r = if p then 𝟙 _ else 0)
    (f : b ⟶ b') :
    conj ((K.lift b b').obj f) ((K.lift b b').obj (P.extension f)) x (P.extensionDual s f) ≫
      P.extensionPoint f = if p then 𝟙 _ else 0 := by
  let s' : K.map (𝟙 MZ.tensorUnit.unit) ⟶ K.map P.a :=
    conj ((K.lift _ _).obj (𝟙 _)) ((K.lift _ _).obj P.a) x s
  have hs' : s' ≫ P.r = if p then 𝟙 (K.map (𝟙 MZ.tensorUnit.unit)) else 0 := hs
  have hrel : Related (K.cell f) (K.cell (P.extension f)) (point x) (P.extensionDual s f)
      (P.extensionDual s' f) :=
    (Related.of_compatible (K.cell_map₂ (ρ_ f).inv) _).comp
      (related_mapLeft K f ((Related.of_compatible (K.cell_map₂ (twistId MZ b').inv) _).comp
        (related_transport K (related_conj (F := (K.lift _ _).obj (𝟙 MZ.tensorUnit.unit))
          (H := (K.lift _ _).obj P.a) x s) b')))
  refine (congrArg (· ≫ P.extensionPoint f) (unique (F := (K.lift b b').obj f)
    (H := (K.lift b b').obj (P.extension f)) (related_conj x _) hrel)).trans ?_
  change P.extensionDual s' f ≫ P.extensionPoint f = if p then 𝟙 (K.map f) else 0
  rw [extensionDual, extensionPoint, pointAt, Category.assoc, ← Category.assoc (mapLeft K _ _),
    ← mapLeft_comp, Category.assoc, ← Category.assoc (transport K _ _), ← transport_comp, hs']
  by_cases hx : p
  · rw [if_pos hx, if_pos hx, transport_id, Category.id_comp, map₂_inv_hom, mapLeft_id,
      Category.id_comp, map₂_inv_hom]
  · rw [if_neg hx, if_neg hx, transport_zero, Limits.zero_comp, Limits.comp_zero, mapLeft_zero,
      Limits.zero_comp, Limits.comp_zero]

include hMZ hG in
/-- **A dominant point on the unit makes the lift an equivalence.** -/
theorem UnitPoint.isEquivalence_lift [IsIdempotentComplete (b ⟶ b')]
    (hbij : ∀ f f' : b ⟶ b',
      Function.Bijective fun φ : f ⟶ P.extension f' => K.map₂ φ ≫ P.extensionPoint f')
    (s : K.map (𝟙 MZ.tensorUnit.unit) ⟶ K.map P.a)
    (hs : ∀ x : G, conj ((K.lift _ _).obj (𝟙 _)) ((K.lift _ _).obj P.a) x s ≫ P.r =
      if x = 1 then 𝟙 _ else 0)
    (hdom : ∀ t : K.obj b ⟶ K.obj b',
      ∃ (f : b ⟶ b') (e : t ⟶ K.map f) (p : K.map f ⟶ t), e ≫ p = 𝟙 t) :
    (K.lift b b').IsEquivalence :=
  (P.galoisDatum hMZ hG hbij).isEquivalence_lift hG (P.extensionDual s)
    (fun x => P.conj_extensionDual (hs x)) hdom

end FarTopology.Fusion

end
