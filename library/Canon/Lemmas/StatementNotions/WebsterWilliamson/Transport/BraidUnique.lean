import Canon.Lemmas.StatementNotions.WebsterWilliamson.OpenStratum
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.SeveralFunctions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.OpenStratum

/-!
# Complexes that are extended from the open cells

Let `j` be the inclusion of an open substack and `i` that of its complement. A complex `K` with
`i^! K = 0` is the direct image of its restriction to the open substack, and one with `i^* K = 0` is
the extension by zero. So a complex that satisfies one of these conditions for each crossing of a
closed braid is determined by its restriction to the intersection of the open cells.

## Main results

* `WebsterWilliamson.QuotientStack.OpenPart.eq_of_field`: an open substack is determined by its
  points with values in fields.
* `WebsterWilliamson.nonempty_iso_of_isZero_closedPart`
* `WebsterWilliamson.Weil.nonempty_iso_of_isZero_closedPart`
-/

open CategoryTheory Limits DerivedCategory Pretriangulated StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

/-- An open substack is determined by its points with values in fields. -/
theorem QuotientStack.OpenPart.eq_of_field {k : Type} [CommRing k] {S : QuotientStack k}
    {U V : OpenPart S} (h : ∀ (K : Type) [Field K] [Algebra k K] (x : S.Points K),
      x ∈ U.1 K ↔ x ∈ V.1 K) : U = V := by
  have key {U V : OpenPart S} (h : ∀ (K : Type) [Field K] [Algebra k K] (x : S.Points K),
      x ∈ U.1 K → x ∈ V.1 K) {A : Type} [CommRing A] [Algebra k A] {x : S.Points A}
      (hx : x ∈ U.1 A) : x ∈ V.1 A := by
    obtain ⟨I, hI⟩ := V.2 A x
    rw [← mapPoint_id x, hI]
    by_contra h₀
    obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I fun h ↦ h₀ (by rw [h, Ideal.map_top])
    let f := IsScalarTower.toAlgHom k A m.ResidueField
    have h₁ := (hI _ f).1 (h _ _ (OpenPart.map f hx))
    exact bot_ne_top (((Ideal.map_eq_bot_iff_le_ker f).2
      (hIm.trans (Ideal.ker_algebraMap_residueField m).ge)).symm.trans h₁)
  exact Subtype.ext (funext fun A ↦ funext fun _ ↦ funext fun _ ↦ SubMulAction.ext fun x ↦
    ⟨key fun K _ _ x ↦ (h K x).1, key fun K _ _ x ↦ (h K x).2⟩)

section Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- A complex has no direct image from an open substack if and only if it has no extension by zero
from it. -/
theorem isZero_extension_true_iff_false {U : OpenPart S} {X : Plus (WeilSheaf S F R)} :
    IsZero ((extension F R U true).obj X) ↔ IsZero ((extension F R U false).obj X) :=
  (isZero_extension_true_iff X).trans
    (isZero_extension_iff (extensionByZeroAdjunction F R U) (restrictionAdjunction F R U) X).symm

variable {ι : Type*} (c : ι → SemiInvariant S) (s : ι → Bool) {l : List ι} {a : ι}
  {X Y : Plus (WeilSheaf S F R)}

/-- A complex that vanishes on one of several open substacks has no iterated extensions from
them. -/
theorem isZero_foldr_extension (ha : a ∈ l)
    (h : IsZero ((extension F R (c a).openPart false).obj X)) :
    IsZero (l.foldr (fun a ↦ (extension F R (c a).openPart (s a)).obj) X) := by
  have h₁ (l : List ι) : IsZero ((extension F R (c a).openPart false).obj
      (l.foldr (fun a ↦ (extension F R (c a).openPart (s a)).obj) X)) := by
    induction l with
    | nil => exact h
    | cons b l ih =>
      rw [List.foldr_cons]
      cases s b
      · exact isZero_extension_extension (c b) ih
      · obtain ⟨e⟩ := nonempty_extension_true_comm_iso F R (c a) (c b)
        exact isZero_extension_true_iff_false.1 (((extension F R (c b).openPart true).map_isZero
          (isZero_extension_true_iff_false.2 ih)).of_iso (e.app _))
  induction l with
  | nil => exact absurd ha List.not_mem_nil
  | cons b l ih =>
    rw [List.foldr_cons]
    obtain rfl | ha := List.mem_cons.1 ha
    · cases s a
      · exact h₁ l
      · exact isZero_extension_true_iff_false.2 (h₁ l)
    · exact (extension F R (c b).openPart (s b)).map_isZero (ih ha)

/-- The iterated extensions from several open substacks depend on the restriction to their
intersection only. -/
theorem nonempty_foldr_extension_foldr_iso {l' : List ι} (hl : ∀ a ∈ l', a ∈ l) :
    Nonempty (l.foldr (fun a ↦ (extension F R (c a).openPart (s a)).obj)
      (l'.foldr (fun a ↦ (extension F R (c a).openPart false).obj) X) ≅
        l.foldr (fun a ↦ (extension F R (c a).openPart (s a)).obj) X) := by
  obtain ⟨G, _, _, hG⟩ := exists_functor_foldr
    (fun a ↦ exists_isTriangulated_extension F R (c a).openPart (s a)) l (H := id)
      ⟨𝟭 _, inferInstance, inferInstance, fun _ ↦ rfl⟩
  replace hG K : G.obj K = l.foldr (fun a ↦ (extension F R (c a).openPart (s a)).obj) K := hG K
  rw [← hG, ← hG]
  induction l' with
  | nil => exact ⟨Iso.refl _⟩
  | cons a l' ih =>
    let Y := l'.foldr (fun a ↦ (extension F R (c a).openPart false).obj) X
    have h := isLocalisation_extension (extensionByZeroAdjunction F R (c a).openPart)
      (restrictionAdjunction F R (c a).openPart)
    obtain ⟨δ, hδ⟩ := h.1 Y
    have := (Triangle.isZero₃_iff_isIso₁ _ (G.map_distinguished _ hδ)).1
      ((isZero_foldr_extension c s (hl a List.mem_cons_self) (h.2.1 Y)).of_iso (eqToIso (hG _)))
    exact ⟨@asIso _ _ _ _ _ this ≪≫ (ih fun b hb ↦ hl b (List.mem_cons_of_mem a hb)).some⟩

/-- A complex is an extension from an open substack if the corresponding restriction to the
complement is zero. -/
theorem nonempty_extension_iso_of_isZero_closedPart {U : OpenPart S} {b : Bool}
    (h : IsZero ((closedPart F R U b).obj X)) : Nonempty ((extension F R U b).obj X ≅ X) := by
  cases b
  · obtain ⟨δ, hδ⟩ := (isLocalisation_extension (extensionByZeroAdjunction F R U)
      (restrictionAdjunction F R U)).1 X
    exact ⟨@asIso _ _ _ _ _ ((Triangle.isZero₃_iff_isIso₁ _ hδ).1 h)⟩
  · obtain ⟨δ, hδ⟩ := (isLocalisation_directImage (extensionByZeroAdjunction F R U)
      (restrictionAdjunction F R U)).1 X
    exact ⟨(@asIso _ _ _ _ _ ((Triangle.isZero₁_iff_isIso₂ _ hδ).1 h)).symm⟩

theorem nonempty_foldr_extension_iso_of_isZero_closedPart
    (h : ∀ a ∈ l, IsZero ((closedPart F R (c a).openPart (s a)).obj X)) :
    Nonempty (l.foldr (fun a ↦ (extension F R (c a).openPart (s a)).obj) X ≅ X) := by
  induction l with
  | nil => exact ⟨Iso.refl _⟩
  | cons a l ih =>
    obtain ⟨e⟩ := ih fun b hb ↦ h b (List.mem_cons_of_mem a hb)
    obtain ⟨e'⟩ := nonempty_extension_iso_of_isZero_closedPart (h a List.mem_cons_self)
    exact ⟨(extension F R (c a).openPart (s a)).mapIso e ≪≫ e'⟩

/-- Complexes that are extended from several open substacks are isomorphic, if their restrictions
to the intersection are. -/
theorem nonempty_iso_of_isZero_closedPart
    (hX : ∀ a ∈ l, IsZero ((closedPart F R (c a).openPart (s a)).obj X))
    (hY : ∀ a ∈ l, IsZero ((closedPart F R (c a).openPart (s a)).obj Y))
    (h : Nonempty (l.foldr (fun a ↦ (extension F R (c a).openPart false).obj) X ≅
      l.foldr (fun a ↦ (extension F R (c a).openPart false).obj) Y)) : Nonempty (X ≅ Y) := by
  obtain ⟨e⟩ := nonempty_foldr_extension_iso_of_isZero_closedPart c s hX
  obtain ⟨e'⟩ := nonempty_foldr_extension_iso_of_isZero_closedPart c s hY
  obtain ⟨i⟩ := nonempty_foldr_extension_foldr_iso c s (X := X) (l := l) fun _ ↦ id
  obtain ⟨i'⟩ := nonempty_foldr_extension_foldr_iso c s (X := Y) (l := l) fun _ ↦ id
  obtain ⟨f⟩ := nonempty_foldr_mapIso (fun a ↦ extension F R (c a).openPart (s a)) l h.some
  exact ⟨e.symm ≪≫ i.symm ≪≫ f ≪≫ i' ≪≫ e'⟩

end Charts

/-- A complex on the stack of a closed braid is determined by its restriction to the stratum where
all matrices lie in the open cells, if for each crossing one of the two restrictions to the
complement of the open cell is zero. -/
theorem Weil.nonempty_iso_of_isZero_closedPart {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type}
    [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {R : Type}
    [CommRing R] {s : Fin w.length → Bool} {K L : Plus (WeilSystem (braidStack w k) F R)}
    (hK : ∀ a, IsZero ((closedPart F R (braidStack.openCell w k a) (s a)).obj K))
    (hL : ∀ a, IsZero ((closedPart F R (braidStack.openCell w k a) (s a)).obj L))
    (h : Nonempty (stratumPart ∅ false K ≅ stratumPart ∅ false L)) : Nonempty (K ≅ L) := by
  let T := (toSystem (braidStack w k) F R).mapDerivedPlus
  have h' := (nonempty_stratumPart_toSystem_iff ⟨T.objObjPreimageIso K⟩
    ⟨T.objObjPreimageIso L⟩).1 h
  simp only [Charts.stratumPart, Finset.notMem_empty, not_false_eq_true, decide_true,
    List.filter_true, decide_false, List.filter_false, List.foldr_nil] at h'
  have key {K : Plus (WeilSystem (braidStack w k) F R)}
      (hK : ∀ a, IsZero ((closedPart F R (braidStack.openCell w k a) (s a)).obj K)) a :=
    (isZero_closedPart_toSystem_iff _ _ ⟨T.objObjPreimageIso K⟩).1 (hK a)
  obtain ⟨e⟩ := WebsterWilliamson.nonempty_iso_of_isZero_closedPart (braidStack.letter w k) s
    (fun a _ ↦ key hK a) (fun a _ ↦ key hL a) h'
  exact ⟨(T.objObjPreimageIso K).symm ≪≫ T.mapIso e ≪≫ T.objObjPreimageIso L⟩

end WebsterWilliamson
