import Canon.Lemmas.MainEquivalence.DirectImage.Proofs.FreeAffine
import Canon.Lemmas.MainEquivalence.DirectImage.UnitSections
import Canon.Lemmas.MainEquivalence.Families.GraphActions
import Canon.Lemmas.MainEquivalence.Families.Proofs.LinearShifts
import Canon.Lemmas.MainEquivalence.Slice.ConeSections
import Canon.Lemmas.MainEquivalence.Slice.NilpotentValues
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.AffineSections

/-!
# Direct images of localisations

Let `W'` and `W` be affines over `V` such that the functions on `W'` are those on `W` with a
function `a` on `V` inverted. Then `a` is nilpotent on the cone of the map of the direct images of
the functions.

## Main results

* `SatakeTheory.MainEquivalence.exists_map_pow_unitScalar_eq_zero`
-/

universe w u

open CategoryTheory Limits Pretriangulated Simplicial MonoidalCategory SSet InfinityCat
  InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Powers of the action of an endomorphism of the unit object. -/
theorem unitScalar_pow {D : Type*} [Category* D] [MonoidalCategory D] (c : End (𝟙_ D)) (X : D)
    (n : ℕ) : unitScalar c X ^ n = unitScalar (c ^ n) X := by
  induction n with
  | zero =>
    change 𝟙 X = (λ_ X).inv ≫ 𝟙 _ ▷ X ≫ (λ_ X).hom
    simp
  | succ n h =>
    rw [pow_succ', pow_succ', h, End.mul_def, End.mul_def]
    simp [unitScalar]

/-- An endomorphism of the unit object acts on this object by itself. -/
theorem unitScalar_unit {D : Type*} [Category* D] [MonoidalCategory D] (c : End (𝟙_ D)) :
    unitScalar c (𝟙_ D) = c := by
  simp [unitScalar, unitors_equal, unitors_inv_equal]

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftPullback
  isTriangulated_pullbackColourMap hasCoproductsColours

section Affine

variable {W W' : Prestack k} {q : W' ⟶ W} {x : W.points _⦋0⦌} (hx : IsStronglyInitial x)
  {A : CommAlgCat.{u} k} (hA : W.proj.app _ x = discreteVertex A) {x' : W'.points _⦋0⦌}
  (hx' : IsStronglyInitial x') {A' : CommAlgCat.{u} k} (hA' : W'.proj.app _ x' = discreteVertex A')
  {Q : ColoursQCoh hm W' ⥤ ColoursQCoh hm W} (adj : pullbackColourMap hm q ⊣ Q)

include hx hA hx' hA' in
/-- **A localisation of an affine**: the function is nilpotent on sections of the cone. -/
theorem exists_comp_unitScalar_pow_eq_zero {c : End (𝟙_ (ColoursQCoh hm W))}
    (hc : ∀ b, mapUnit (pullbackColourMap hm q) b = 0 → ∃ n : ℕ, c ^ n * b = 0)
    (hc' : ∀ b', ∃ (n : ℕ) (b : _), mapUnit (pullbackColourMap hm q) b =
      mapUnit (pullbackColourMap hm q) c ^ n * b')
    {L : ColoursQCoh hm W} {p : Q.obj (𝟙_ _) ⟶ L} {d : L ⟶ (𝟙_ (ColoursQCoh hm W))⟦(1 : ℤ)⟧}
    (hL : Triangle.mk (adj.unitSections 1) p d ∈ distTriang _) (i : ℤ)
    (f : (𝟙_ (ColoursQCoh hm W))⟦i⟧ ⟶ L) : ∃ n : ℕ, f ≫ unitScalar c L ^ n = 0 := by
  have : Q.Additive := adj.right_adjoint_additive
  have hb (b : End (𝟙_ (ColoursQCoh hm W))) : b ≫ adj.unitSections 1 =
      adj.unitSections (mapUnit (pullbackColourMap hm q) b) := by
    rw [adj.comp_unitSections]
    exact congrArg adj.unitSections (Category.comp_id _)
  have h₀ : adj.unitSections 0 = 0 := by
    rw [adj.unitSections_apply, adj.homEquiv_unit]
    refine (congrArg (fun f ↦ _ ≫ Q.map f) comp_zero).trans ?_
    rw [Q.map_zero, comp_zero]
  refine exists_comp_pow_eq_zero hL (fun n hn ↦ subsingleton_unit_shift_hom_unit hx hA hn)
    (fun n hn ↦ subsingleton_unit_shift_hom_pushforward (hq := hm) hx' hA' adj hn)
    (θ := unitScalar c _) (θ' := unitScalar c _) (comp_unitScalar c p) ?_ (fun t ht ↦ ?_)
    (fun t ↦ ?_) i f
  · rw [map_unitScalar_shift]
    exact comp_unitScalar c d
  · rw [hb, ← h₀, adj.unitSections.apply_eq_iff_eq] at ht
    obtain ⟨n, hn⟩ := hc t ht
    exact ⟨n, by rw [unitScalar_unit]; exact hn⟩
  · obtain ⟨b', rfl⟩ := adj.unitSections.surjective t
    obtain ⟨n, b, h⟩ := hc' b'
    refine ⟨n, b, ?_⟩
    rw [hb, h, unitScalar_pow, comp_unitScalar, unitScalar_unit, adj.comp_unitSections,
      ← map_pow]
    refine congrArg adj.unitSections ?_
    have h' := comp_unitScalar (mapUnit (pullbackColourMap hm q) (c ^ n)) b'
    rwa [unitScalar_unit] at h'

end Affine

variable {V W : Prestack k} {π : W ⟶ V} {x : W.points _⦋0⦌} (hx : IsStronglyInitial x)
  {A : CommAlgCat.{u} k} (hA : W.proj.app _ x = discreteVertex A)
  {G : ColoursQCoh hm W ⥤ ColoursQCoh hm V} (adj : pullbackColourMap hm π ⊣ G)

include hx hA in
/-- **The direct image of a localisation** differs from the direct image by torsion. -/
theorem exists_map_pow_unitScalar_eq_zero {W' : Prestack k} {π' : W' ⟶ V} {q : W' ⟶ W}
    (w : q ≫ π = π') {x' : W'.points _⦋0⦌} (hx' : IsStronglyInitial x') {A' : CommAlgCat.{u} k}
    (hA' : W'.proj.app _ x' = discreteVertex A')
    {G' : ColoursQCoh hm W' ⥤ ColoursQCoh hm V} (adj' : pullbackColourMap hm π' ⊣ G')
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) G] {a : End (𝟙_ (ColoursQCoh hm V))}
    (ha : ∀ c, mapUnit (pullbackColourMap hm q) c = 0 → ∃ n : ℕ,
      mapUnit (pullbackColourMap hm π) a ^ n * c = 0)
    (ha' : ∀ c, ∃ (n : ℕ) (b : _), mapUnit (pullbackColourMap hm q) b =
      mapUnit (pullbackColourMap hm π') a ^ n * c)
    {L : ColoursQCoh hm V} {p : G'.obj (𝟙_ _) ⟶ L} {d : L ⟶ (G.obj (𝟙_ _))⟦(1 : ℤ)⟧}
    (hL : Triangle.mk (directImageMap adj adj' q w) p d ∈ distTriang _) {R : Type*} [Ring R]
    (H : ColoursQCoh hm V ⥤ ModuleCat.{w} R) [H.Additive]
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) H] (y : H.obj L) :
    ∃ n : ℕ, H.map (unitScalar a L ^ n) y = 0 := by
  obtain ⟨y₀, -, -, hy₀, -⟩ := exists_chart_of_discretePoint (x := ⟨x, A, hA⟩) hx
  have : (pullbackColourMap hm q).IsLeftAdjoint :=
    isLeftAdjoint_pullbackColourMap_of_isStronglyInitial
      (isPerfectArtinStack_of_isStronglyInitial hy₀).1.2.1 q hx'
  let b := Adjunction.ofIsLeftAdjoint (pullbackColourMap hm q)
  obtain ⟨θ, hθ⟩ := Adjunction.exists_imageMap_eq adj adj' b (pullbackColourMapOfEq hm w)
  have hu : directImageMap adj adj' q w = G.map (b.unitSections 1) ≫ θ.hom.app (𝟙_ _) := by
    rw [b.unitSections_apply]
    exact (hθ _).trans (congrArg (fun f ↦ G.map (b.homEquiv _ _ f) ≫ _) (Category.comp_id _).symm)
  obtain ⟨L₀, p₀, d₀, hL₀⟩ := distinguished_cocone_triangle (b.unitSections 1)
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have := adj.isTriangulated_rightAdjoint
  let e : G.obj L₀ ≅ L := Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ (G.map_distinguished _ hL₀) hL
    (Iso.refl _) (θ.app _) (hu.symm.trans (Category.id_comp _).symm))
  have hq : mapUnit (pullbackColourMap hm q) (mapUnit (pullbackColourMap hm π) a) =
      mapUnit (pullbackColourMap hm π') a :=
    mapUnit_mapUnit _ (pullbackColourMapOfEq hm w).inv a
  obtain ⟨h₁, h₂, -⟩ := unit_of_isStronglyInitial (hm := hm) (x := ⟨x, A, hA⟩) hx
  obtain ⟨n, hn⟩ := exists_map_pow_eq_zero (K := fun _ : Unit ↦ 𝟙_ (ColoursQCoh hm W))
    (fun _ ↦ h₁) (fun X hX ↦ h₂ X fun i f ↦ hX () i f)
    (unitScalar (mapUnit (pullbackColourMap hm π) a) L₀)
    (fun _ i f ↦ exists_comp_unitScalar_pow_eq_zero hx hA hx' hA' b ha (by rwa [hq]) hL₀ i f)
    (G ⋙ H) (H.map e.inv y)
  have h : unitScalar a L ^ n =
      e.inv ≫ G.map (unitScalar (mapUnit (pullbackColourMap hm π) a) L₀ ^ n) ≫ e.hom := by
    rw [Iso.eq_inv_comp, unitScalar_pow, unitScalar_pow, comp_unitScalar,
      unitScalar_rightAdjoint adj, map_pow]
  refine ⟨n, ?_⟩
  rw [h, H.map_comp, H.map_comp]
  exact (congrArg (H.map e.hom) hn).trans (map_zero _)

end SatakeTheory.MainEquivalence

end
