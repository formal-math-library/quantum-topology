/-
The homology of satellites in different normalisations.
-/
import Canon.Lemmas.FoamCategories.Kirby.Normalisation.Satellites
import Canon.Lemmas.FoamCategories.Kirby.UnknotSatellite.Homology

/-!
# The homology of satellites in different normalisations

A satellite functor of a link is zero between colours of different parities, and on the colours of
given parities the normalisation takes the same degrees off all complexes.  So the homology in any
normalisation is that of the satellites with nothing off, moved by these degrees.

## Main results

* `RefinedNotions.Satellite.shiftHomologyIso`: the homology of a shifted complex.
* `RefinedNotions.Satellite.nonempty_iso_homology`: **two normalisations**.
* `RefinedNotions.Satellite.nonempty_iso_homology_writhe`: **the normalisation is one shift for all
  colours of the same parities**, by what it says of the writhe of their cables.
-/

open CategoryTheory BarNatan Opposite FoamCat

noncomputable section

namespace RefinedNotions.Satellite

/-- The maps from an object are those from its image under a fully faithful functor. -/
def linearCoyonedaIso {k : Type*} [CommRing k] {C D : Type*} [Category.{0} C] [Category.{0} D]
    [Preadditive C] [Linear k C] [Preadditive D] [Linear k D] (σ : C ⥤ D) [σ.Additive] [σ.Linear k]
    [σ.Full] [σ.Faithful] {E : C} {E' : D} (e : E' ≅ σ.obj E) :
    (linearCoyoneda k C).obj (op E) ≅ σ ⋙ (linearCoyoneda k D).obj (op E') :=
  NatIso.ofComponents (fun X => (LinearEquiv.ofBijective
    { toFun := fun f : E ⟶ X => e.hom ≫ σ.map f
      map_add' := fun f g => by simp
      map_smul' := fun c f => by simp [σ.map_smul] }
    ⟨fun f g h => σ.map_injective ((cancel_epi e.hom).1 h),
      fun g => ⟨σ.preimage (e.inv ≫ g), by simp⟩⟩).toModuleIso) fun f =>
    ModuleCat.hom_ext (LinearMap.ext fun u =>
      (congrArg (e.hom ≫ ·) (σ.map_comp u f)).trans (Category.assoc _ _ _).symm)

/-- On objects with one label a twisted functor is the given one, followed by one functor. -/
def twistIso {C D ι : Type*} [Category C] [Category D] [Preadditive D] [DecidableEq ι]
    (F : ι → D ⥤ D) [∀ i, (F i).Additive] (s : C → ι) {G : C ⥤ D}
    (hG : ∀ {X Y : C} (f : X ⟶ Y), s X ≠ s Y → G.map f = 0) {P : ObjectProperty C} {i : ι}
    (hP : ∀ X, P X → s X = i) : P.ι ⋙ Functor.twist F s hG ≅ P.ι ⋙ G ⋙ F i :=
  NatIso.ofComponents (fun X => eqToIso (congrArg (fun j => (F j).obj (G.obj X.obj)) (hP _ X.2)))
    fun {X Y} f => by
      obtain rfl := hP _ X.2
      have h := hP _ Y.2
      simp [h]

section Shift

variable {k : Type} [CommRing k] (d : ℤ × ℤ)

/-- The empty smoothing in one bidegree is that in another, shifted. -/
def emptyIso (p : ℤ × ℤ) :
    (tangleClass k 0).obj (summandKom p.1 (ShiftedDotted.emptyShifted k (-p.2))).1 ≅
      (strandsBelow k 0 0 d ⋙ arrowClass k 0 0).obj (komArrow (a := 0) (b := 0)
        (summandKom (p.1 - d.1) (ShiftedDotted.emptyShifted k (-(p.2 + d.2))))) :=
  ((arrowClass k 0 0).mapIso (belowArrowIso _ d.1 d.2) ≪≫ (tangleClass k 0).mapIso
    (shiftSingleIso (Smoothing.circles 0) d.1 d.2 (p.1 - d.1) (-(p.2 + d.2)) ≪≫
      eqToIso (by rw [add_sub_cancel, show d.2 + -(p.2 + d.2) = -p.2 by ring]; rfl))).symm

/-- **The homology of a shifted complex**, whose quantum degrees are counted downwards. -/
def shiftHomologyIso : (strandsBelow k 0 0 d ⋙ arrowClass k 0 0) ⋙ tautologicalHomology k ≅
    arrowClass k 0 0 ⋙ tautologicalHomology k ⋙
      GradedObject.comap _ fun p => (p.1 - d.1, p.2 + d.2) :=
  NatIso.pi' fun p =>
    (linearCoyonedaIso (strandsBelow k 0 0 d ⋙ arrowClass k 0 0) (emptyIso d p)).symm ≪≫
      linearCoyonedaIso (arrowClass k 0 0) (Iso.refl _)

end Shift

section Link

variable {k : Type} [Field k] [CharZero k] {r : ℕ} {T : FramedTangle r [] []}
  {Φ Φ' : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k 0} {ν ν' : Option (ℤ → ℤ × ℤ)}

/-- **The homology of the satellites of a link in two normalisations** is the same up to a shift, on
all colours whose cables have the same writhe. -/
theorem nonempty_iso_homology (h : IsSatelliteFunctor T Φ ν) (h' : IsSatelliteFunctor T Φ' ν')
    {P : ObjectProperty (Fin r → ShiftedDottedTL k)} {w : ℤ}
    (hP : ∀ X, P X → cableWrithe T.layers (strandNumbers X) = w) :
    Nonempty (P.ι ⋙ Φ' ⋙ tautologicalHomology k ≅ P.ι ⋙ Φ ⋙ tautologicalHomology k ⋙
      GradedObject.comap _ fun p => (p.1 - (degreeGap ν ν' w).1, p.2 + (degreeGap ν ν' w).2)) := by
  obtain ⟨G, ⟨i⟩, hG⟩ := h.exists_arrows ν'
  obtain ⟨e⟩ := h'.nonempty_iso_normalised (.refl T) (isSatelliteFunctor_twist (h.of_iso i) rfl hG)
  have j := twistIso (strandsBelow k 0 0) (colourGap T.layers ν ν') hG (P := P)
    (i := degreeGap ν ν' w) fun X hX => congrArg _ (hP X hX)
  exact ⟨Functor.isoWhiskerLeft P.ι (Functor.isoWhiskerRight e _) ≪≫
    Functor.isoWhiskerRight j (arrowClass k 0 0 ⋙ tautologicalHomology k) ≪≫
    Functor.isoWhiskerLeft (P.ι ⋙ G) (shiftHomologyIso (degreeGap ν ν' w)) ≪≫
    Functor.isoWhiskerLeft P.ι (Functor.isoWhiskerRight i _)⟩

/-- **One shift for all colours of the same parities**: let `Φ` be the satellite functor of a link
with nothing off and `Φ'` that in the normalisation `ν`.  On the colours whose multiplicities have
the parities of `m` the homology of `Φ'` is that of `Φ`, moved by the degrees that `ν` takes off for
the writhe of the directed cable with the multiplicities `m`. -/
theorem nonempty_iso_homology_writhe (h : IsSatelliteFunctor T Φ (some 0))
    (h' : IsSatelliteFunctor T Φ' ν) (m : Fin r → ℕ) :
    let P : ObjectProperty (Fin r → ShiftedDottedTL k) :=
      fun X => ∀ i, Odd (strandNumbers X i) ↔ Odd (m i)
    let w := crossingSum (fun _ _ => True) (cabledLayers T.layers (segmentBase T.layers m)).flatten
    let d := ν.elim (w / 2, 3 * w / 2) fun ν => ν w
    Nonempty (P.ι ⋙ Φ' ⋙ tautologicalHomology k ≅ P.ι ⋙ Φ ⋙ tautologicalHomology k ⋙
      GradedObject.comap _ fun p => (p.1 + d.1, p.2 - d.2)) := by
  intro P w d
  have hw : cableWrithe T.layers m = w :=
    (crossingSum_cabledLayers fun s σ hs => by simp [segmentBase, hs]).symm
  have hd : degreeGap (some 0) ν w = -d := zero_sub d
  simpa only [hd, Prod.fst_neg, Prod.snd_neg, sub_neg_eq_add, ← sub_eq_add_neg] using
    nonempty_iso_homology h h' (P := P) fun X hX => (cableWrithe_congr _ hX).trans hw

end Link

end RefinedNotions.Satellite

end
