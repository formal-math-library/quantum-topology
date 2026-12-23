import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.HoleCut
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.InvertibleMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.ColumnKinds

/-!
# The map of a cut that keeps its one hole

A diagram cut by the radial arc diagram along one piece has the bracket of the piece, by an
isomorphism of degree zero, and a map of cuts is the map of the pieces between these isomorphisms.
So it generates, or is invertible, where the map of the pieces is. In particular generators of a
degree pass from fillings of two holes to any other fillings with the same ends.

## Main definitions

* `BarNatan.Cut.keptIso`.

## Main results

* `BarNatan.Cut.map_radial`, `BarNatan.Cut.isDegreeGenerator_map_radial`;
* `Link.IsKept.isDegreeGenerator_map`, `Link.exists_isKept`,
  `Link.IsFilling.exists_isDegreeGenerator`.
-/

noncomputable section

namespace Canon.BarNatan.Cut

open CategoryTheory

variable {n : ℕ} {U V U' V' : VirtualTangleDiagram n} {hU : U.IsPlanar} {hV : V.IsPlanar}
  {hU' : U'.IsPlanar} {hV' : V'.IsPlanar} (c : Cut (ArcCode.radial n) (fun _ => U) V)
  (c' : Cut (ArcCode.radial n) (fun _ => U') V')

/-- A diagram that keeps one piece has its bracket. -/
def keptIso (hU : U.IsPlanar) (hV : V.IsPlanar) : U.bracket ℤ hU ≅ V.bracket ℤ hV :=
  haveI := (kobBracket ℤ U hU).property
  (radialSelfIso (U.bracket ℤ hU)).symm ≪≫ c.iso (fun _ => hU) hV ℤ

/-- The isomorphism has degree zero. -/
theorem isHomogeneousMap_keptIso :
    IsHomogeneousMap 0 (c.keptIso hU hV).hom ∧ IsHomogeneousMap 0 (c.keptIso hU hV).inv := by
  have := (kobBracket ℤ U hU).property
  have hr := isHomogeneousMap_radialSelfIso (U.bracket ℤ hU)
  have hc := c.isHomogeneousMap_iso (R := ℤ) (fun _ => hU) hV
  exact ⟨by simpa [keptIso] using hr.2.comp hc.1, by simpa [keptIso] using hc.2.comp hr.1⟩

/-- A map of such cuts is the map of the pieces between the isomorphisms. -/
theorem map_radial (u : U.bracket ℤ hU ⟶ U'.bracket ℤ hU') :
    c.map c' (hT := fun _ => hU) (hT' := fun _ => hU') hV hV' (fun _ => u) =
      (c.keptIso hU hV).inv ≫ u ≫ (c'.keptIso hU' hV').hom := by
  have := (kobBracket ℤ U hU).property
  have := (kobBracket ℤ U' hU').property
  have h := radialSelfIso_natural (U.bracket ℤ hU) u
  simp only [map, keptIso, Iso.trans_inv, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
    Category.assoc]
  rw [← reassoc_of% h, Iso.hom_inv_id_assoc]

/-- Generators of the pieces give generators. -/
theorem isDegreeGenerator_map_radial {d : ℤ} {u : U.bracket ℤ hU ⟶ U'.bracket ℤ hU'}
    (hu : IsDegreeGenerator d u) :
    IsDegreeGenerator d
      (c.map c' (hT := fun _ => hU) (hT' := fun _ => hU') hV hV' fun _ => u) := by
  obtain ⟨h₁, h₂⟩ := c.isHomogeneousMap_keptIso (hU := hU) (hV := hV)
  obtain ⟨h₁', h₂'⟩ := c'.isHomogeneousMap_keptIso (hU := hU') (hV := hV')
  rw [c.map_radial c']
  have h := hu.of_homotopyEquiv (HomotopyEquiv.ofIso (c.keptIso hU hV)) (a := 0) h₁
    (by rw [neg_zero]; exact h₂) (HomotopyEquiv.ofIso (c'.keptIso hU' hV')) (b := 0) h₁'
    (by rw [neg_zero]; exact h₂')
  simpa [HomotopyEquiv.ofIso] using h

end Canon.BarNatan.Cut

namespace Canon.Link

open CategoryTheory BarNatan

/-- Along an arc diagram that keeps its one hole generators go to generators, the sums of the
signs being kept. -/
theorem IsKept.isDegreeGenerator_map {q m : ℕ} {H : PictureHole} {e : Fin m → PictureEnd}
    {k' : Fin q → ℕ} {E : ArcCode k' m} {H' : Fin q → PictureHole}
    {e' : ∀ j, Fin (k' j) → PictureEnd} (hk : IsKept H e H' e' E.arc)
    (hfree : E.numFreeCircles = 0) {S S' : ∀ j, VirtualTangleDiagram (k' j)}
    {T T' : VirtualTangleDiagram m} {hS : ∀ j, (S j).IsPlanar} {hS' : ∀ j, (S' j).IsPlanar}
    (c : Cut E S T) (c' : Cut E S' T') (hT : T.IsPlanar) (hT' : T'.IsPlanar) {δ : ℤ}
    {f : ∀ j, (S j).bracket ℤ (hS j) ⟶ (S' j).bracket ℤ (hS' j)}
    (hf : ∀ j, IsDegreeGenerator δ (f j)) :
    IsDegreeGenerator δ (c.map c' (hT := hS) (hT' := hS') hT hT' f) ∧
      (∀ j, (S j).signSum = T.signSum ∧ (S' j).signSum = T'.signSum) := by
  obtain ⟨hq, -, hcard, -, harc⟩ := hk
  subst hq
  obtain rfl : k' = fun _ => m := funext hcard
  obtain rfl : E = ArcCode.radial m := ArcCode.eq_radial (fun o => by
    have h := harc 0 o
    rw [Fin.cast_eq_self] at h
    rw [← h, E.arc_arc]) hfree
  have e₀ : ∀ {P : Fin 1 → VirtualTangleDiagram m}, P = fun _ => P 0 := fun {P} =>
    funext fun j => congrArg P (Subsingleton.elim j 0)
  refine ⟨?_, fun j => ?_⟩
  · obtain ⟨S₀, rfl⟩ : ∃ S₀, S = fun _ => S₀ := ⟨_, e₀⟩
    obtain ⟨S₁, rfl⟩ : ∃ S₁, S' = fun _ => S₁ := ⟨_, e₀⟩
    obtain ⟨f₀, rfl⟩ : ∃ f₀, f = fun _ => f₀ :=
      ⟨f 0, funext fun j => by rw [Subsingleton.elim j 0]⟩
    exact c.isDegreeGenerator_map_radial c' (hf 0)
  · rw [Subsingleton.elim j 0, c.signSum_eq, c'.signSum_eq]
    simp

/-- A hole is kept by a radial arc diagram, its ends numbered alike. -/
theorem exists_isKept {m k : ℕ} {H : PictureHole} {e : Fin m → PictureEnd}
    {e' : Fin k → PictureEnd} (h : k = m) (he : ∀ j, e (Fin.cast h j) = e' j) :
    ∃ E : ArcCode (fun _ : Fin 1 => k) m, E.numFreeCircles = 0 ∧
      IsKept H e (fun _ => H) (fun _ => e') E.arc := by
  subst h
  exact ⟨ArcCode.radial k, rfl, rfl, fun _ => rfl, fun _ => rfl,
    fun _ x => (he x).symm, fun _ _ => rfl⟩

/-- Generators of a degree between fillings of two holes give generators between any other
fillings with the same ends, and the sums of the signs are the same. -/
theorem IsFilling.exists_isDegreeGenerator {L L' : Link} {H H' : PictureHole} {k m : ℕ}
    {eS eS' : Fin k → PictureEnd} {eT eT' : Fin m → PictureEnd} (h : k = m)
    (he : ∀ j, eT (Fin.cast h j) = eS j) (he' : ∀ j, eT' (Fin.cast h j) = eS' j)
    (F : L.HoleFilling H eS) (F' : L'.HoleFilling H' eS') (G : L.HoleFilling H eT)
    (G' : L'.HoleFilling H' eT') :
    F.code.signSum = G.code.signSum ∧ F'.code.signSum = G'.code.signSum ∧
      ∀ {δ : ℤ} {g : F.code.bracket ℤ F.isPlanar ⟶ F'.code.bracket ℤ F'.isPlanar},
        IsDegreeGenerator δ g → ∃ f : G.code.bracket ℤ G.isPlanar ⟶ G'.code.bracket ℤ G'.isPlanar,
          IsDegreeGenerator δ f := by
  subst h
  obtain rfl : eT = eS := funext he
  obtain rfl : eT' = eS' := funext he'
  have hk : IsKept H eT (fun _ : Fin 1 => H) (fun _ => eT) (ArcCode.radial k).arc :=
    ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hk' : IsKept H' eT' (fun _ : Fin 1 => H') (fun _ => eT') (ArcCode.radial k).arc :=
    ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨c, -⟩ := hk.exists_cut rfl G.isFilling (fun _ => F.isFilling) fun a => a.elim0
  obtain ⟨c', -⟩ := hk'.exists_cut rfl G'.isFilling (fun _ => F'.isFilling) fun a => a.elim0
  refine ⟨?_, ?_, fun hg => ⟨_, c.isDegreeGenerator_map_radial c' hg⟩⟩
  · rw [c.signSum_eq]
    simp
  · rw [c'.signSum_eq]
    simp

end Canon.Link

end
