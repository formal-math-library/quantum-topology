import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Isomorphisms
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.DrawnRenumbering
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SameSlot
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SlotMaps

/-!
# Renumbering maps and the relabellings of drawn diagrams

A renumbering of a code gives a map of brackets, the signed renaming at each state. When two drawn
diagrams are cut along one arc diagram into pieces that a map of space carries onto each other and
all but one piece are unchanged crossings, the relabelling that goes along with it is, up to one
sign, the renumbering map in the one piece.

## Main definitions

* `Canon.VirtualTangleDiagram.IsRenumberingMap`.

## Main results

* `Canon.VirtualTangleDiagram.IsRenumberingMap.exists_iso`;
* `Canon.LinkDiagram.Drawing.exists_renumberingMap`.
-/

noncomputable section

namespace Canon.VirtualTangleDiagram

open BarNatan CategoryTheory UnorientedVirtualTangleDiagram

variable {n : ℕ} {P Q : VirtualTangleDiagram n}

/-- The identity of an unchanged piece is the isomorphism of the numbering that changes
nothing. -/
theorem eqToHom_entry_renumber (h : P = Q) {σ : Fin P.numCrossings ≃ Fin Q.numCrossings}
    {τ : Fin P.numFreeCircles ≃ Fin Q.numFreeCircles}
    (hσ : IsRenumbering (D := P.toUnorientedVirtualTangleDiagram)
      (D' := Q.toUnorientedVirtualTangleDiagram) σ)
    (hσe : ∀ x, (σ x : ℕ) = x) (hτe : ∀ a, (τ a : ℕ) = a)
    (hsign : ∀ x, Q.isPositive (σ x) = P.isPositive x) {R : Type} [CommRing R] (hP : P.IsPlanar)
    (hQ : Q.IsPlanar) (hb : P.bracket R hP = Q.bracket R hQ) (r : ℤ) (B : P.Layer r) :
    (eqToHom hb).f r B (renumberLayer σ hsign r B) = (renumberState R hσ τ hP hQ B.1).hom ∧
      ∀ B', B' ≠ renumberLayer σ hsign r B → (eqToHom hb).f r B B' = 0 := by
  subst h
  obtain rfl : σ = Equiv.refl _ := Equiv.ext fun x => Fin.ext (hσe x)
  obtain rfl : τ = Equiv.refl _ := Equiv.ext fun a => Fin.ext (hτe a)
  have hB : (renumberLayer (Equiv.refl _) hsign r B).1 = B.1 := Finset.map_refl
  have hentry : ∀ b, HomologicalComplex.homEntry (eqToHom hb) ⟨r, B⟩ ⟨r, b⟩ =
      (eqToHom hb).f r B b := fun b => by
    rw [HomologicalComplex.homEntry, HomologicalComplex.degreeMatrix_self]
  refine ⟨?_, fun B' hB' => ?_⟩
  · obtain ⟨θ, hm, hθ, he, -⟩ := (homEntry_eqToHom rfl hP hQ hb ⟨r, B⟩
      ⟨r, renumberLayer (Equiv.refl _) hsign r B⟩).2 (hB.trans (castState_self _).symm)
    refine (hentry _).symm.trans (he.trans ?_)
    obtain rfl : θ = renumberCircle (Equiv.refl _) hσ (Equiv.refl _) hP hQ B.1 :=
      Smoothing.eq_of_component_map hm hθ (fun q =>
        (hσ.stateComponent_eq (Equiv.refl _) hP hQ B.1 q).trans
          (by rcases q with (⟨x, j⟩ | o) | f <;> rfl))
        (exists_stateComponent_eq hQ _)
    have h0 : invertedPairs (D := P.toUnorientedVirtualTangleDiagram)
        (D' := P.toUnorientedVirtualTangleDiagram) (Equiv.refl _) B.1 = 0 :=
      Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x _ h => lt_asymm h.1 h.2)
    exact ((congrArg (fun m => ((-1) ^ m : R) • _) h0).trans
      ((congrArg (· • _) (pow_zero _)).trans (one_smul R _))).symm
  · refine (hentry _).symm.trans ?_
    exact (homEntry_eqToHom rfl hP hQ hb ⟨r, B⟩ ⟨r, B'⟩).1 fun e => hB'
      (Subtype.ext ((e.trans (castState_self _)).trans hB.symm))

/-- The isomorphism of a numbering and its inverse are homogeneous of degree zero. -/
theorem isHomogeneousMap_of_renumber {σ : Fin P.numCrossings ≃ Fin Q.numCrossings}
    {τ : Fin P.numFreeCircles ≃ Fin Q.numFreeCircles}
    (hσ : IsRenumbering (D := P.toUnorientedVirtualTangleDiagram)
      (D' := Q.toUnorientedVirtualTangleDiagram) σ)
    (hsign : ∀ x, Q.isPositive (σ x) = P.isPositive x) {R : Type} [CommRing R] (hP : P.IsPlanar)
    (hQ : Q.IsPlanar) (g : P.bracket R hP ≅ Q.bracket R hQ)
    (hg : ∀ r (B : P.Layer r), g.hom.f r B (renumberLayer σ hsign r B) =
      (renumberState R hσ τ hP hQ B.1).hom)
    (hg0 : ∀ r (B : P.Layer r) B', B' ≠ renumberLayer σ hsign r B → g.hom.f r B B' = 0) :
    IsHomogeneousMap 0 g.hom ∧ IsHomogeneousMap 0 g.inv := by
  classical
  have hdeg : ∀ (B : Finset (Fin P.numCrossings)),
      (renumberState R hσ τ hP hQ B).hom ∈ UndottedCob.homDegree R 0 _ _ ∧
        (renumberState R hσ τ hP hQ B).inv ∈ UndottedCob.homDegree R 0 _ _ := fun B =>
    ⟨Submodule.smul_mem _ _ (relabelIso_mem_homDegree _ (hσ.matching_eq hP hQ B)).1,
      Submodule.smul_mem _ _ (relabelIso_mem_homDegree _ (hσ.matching_eq hP hQ B)).2⟩
  constructor
  · intro r (B : P.Layer r) (B' : Q.Layer r)
    rcases eq_or_ne B' (renumberLayer σ hsign r B) with rfl | h
    · rw [hg r B]
      exact (hdeg B.1).1
    · rw [hg0 r B B' h]
      exact zero_mem _
  · intro r (B' : Q.Layer r) (A : P.Layer r)
    obtain ⟨B, rfl⟩ := (renumberLayer σ hsign r).surjective B'
    have h : g.hom.f r B (renumberLayer σ hsign r B) ≫ g.inv.f r (renumberLayer σ hsign r B) A =
        (𝟙 ((P.bracket R hP).X r) : _ ⟶ _) B A := by
      rw [← entry_comp (g.hom.f r) (g.inv.f r) B _ A fun z hz => hg0 r B z hz,
        ← HomologicalComplex.comp_f, g.hom_inv_id, HomologicalComplex.id_f]
    rw [hg r B] at h
    refine Eq.subst (motive := fun x => x ∈ UndottedCob.homDegree R 0 _ _)
      ((Iso.eq_inv_comp (renumberState R hσ τ hP hQ B.1)).2 h).symm ?_
    rcases eq_or_ne B A with rfl | hne
    · exact Eq.subst (motive := fun x => x ∈ UndottedCob.homDegree R 0 _ _)
        ((congrArg (_ ≫ ·) (Mat_.id_apply_self _ _)).trans (Category.comp_id _)).symm
        (hdeg B.1).2
    · exact Eq.subst (motive := fun x => x ∈ UndottedCob.homDegree R 0 _ _)
        ((congrArg (_ ≫ ·) (Mat_.id_apply_of_ne _ _ _ hne)).trans Limits.comp_zero).symm
        (zero_mem _)

/-- A map of brackets given by a renumbering: the signed renaming at each state. -/
def IsRenumberingMap {R : Type} [CommRing R] {hP : P.IsPlanar} {hQ : Q.IsPlanar}
    (f : P.bracket R hP ⟶ Q.bracket R hQ) : Prop :=
  ∃ (σ : Fin P.numCrossings ≃ Fin Q.numCrossings)
    (τ : Fin P.numFreeCircles ≃ Fin Q.numFreeCircles)
    (hσ : IsRenumbering (D := P.toUnorientedVirtualTangleDiagram)
      (D' := Q.toUnorientedVirtualTangleDiagram) σ)
    (hsign : ∀ x, Q.isPositive (σ x) = P.isPositive x), ∀ r (B : P.Layer r),
      f.f r B (renumberLayer σ hsign r B) = (renumberState R hσ τ hP hQ B.1).hom ∧
      ∀ B', B' ≠ renumberLayer σ hsign r B → f.f r B B' = 0

/-- A renumbering map is an isomorphism, homogeneous of degree zero both ways. -/
theorem IsRenumberingMap.exists_iso {R : Type} [CommRing R] {hP : P.IsPlanar} {hQ : Q.IsPlanar}
    {f : P.bracket R hP ⟶ Q.bracket R hQ} (hf : IsRenumberingMap f) :
    ∃ g : P.bracket R hP ≅ Q.bracket R hQ,
      g.hom = f ∧ IsHomogeneousMap 0 g.hom ∧ IsHomogeneousMap 0 g.inv := by
  obtain ⟨σ, τ, hσ, hsign, hent⟩ := hf
  obtain ⟨g, hg, hg0⟩ := exists_renumberIso (k := R) hσ τ hsign hP hQ
  refine ⟨g, ?_, isHomogeneousMap_of_renumber hσ hsign hP hQ g hg hg0⟩
  ext r : 1
  refine Mat_.hom_ext _ _ fun B B' => ?_
  rcases eq_or_ne B' (renumberLayer σ hsign r B) with rfl | h
  · exact (hg r B).trans (hent r B).1.symm
  · exact (hg0 r B B' h).trans ((hent r B).2 B' h).symm

end Canon.VirtualTangleDiagram

namespace Canon.LinkDiagram.Drawing

open CategoryTheory BarNatan LinkHomology Set Function
open UnorientedVirtualTangleDiagram (IsRenumbering)

variable {D D' : LinkDiagram} {L L' : Link} (V : D.Drawing L) (V' : D'.Drawing L') {d : ℕ}
  {k : Fin d → ℕ} {A : ArcCode k 0} {T T' : ∀ i, VirtualTangleDiagram (k i)}
  {hT : ∀ i, (T i).IsPlanar} {hT' : ∀ i, (T' i).IsPlanar}
  (c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D))
  (c' : Cut A T' (VirtualTangleDiagram.ofLinkDiagram D'))
  {ψ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)}
  (hψ : ∀ i, ∃ j, ψ '' range (L.curve i) = range (L'.curve j))
  (hψimg : ∀ x, ψ x ∈ L'.image → x ∈ L.image)
  {ends : ∀ i, Fin (T i).numCrossings → Fin 4 → PictureEnd}
  {ends' : ∀ i, Fin (T' i).numCrossings → Fin 4 → PictureEnd}
  {hole : ∀ i, Fin (k i) → PictureEnd}
  {circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {inner : ∀ i, Fin (T i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {inner' : ∀ i, Fin (T' i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {σ : ∀ i, Fin (T i).numCrossings ≃ Fin (T' i).numCrossings}
  {τ : ∀ i, Fin (T i).numFreeCircles ≃ Fin (T' i).numFreeCircles}
  (hσ : ∀ i, IsRenumbering (D := c.pieces i) (D' := c'.pieces i) (σ i))
  (hsign : ∀ i x, (T' i).isPositive (σ i x) = (T i).isPositive x)
  (hends : ∀ i x j, ends' i (σ i x) j = Prod.map ψ id (ends i x j))
  (hinner : ∀ i q, inner' i (τ i q) = ψ '' inner i q)
  (hc : ∀ z, V.circleSet (c.circle z) =
    L.filledCircle ends hole (fun o => o.elim0) circle inner (Equiv.sumAssoc _ _ _ z))
  (hc' : ∀ z, V'.circleSet (c'.circle z) =
    L'.filledCircle ends' (fun i j => Prod.map ψ id (hole i j)) (fun o => o.elim0)
      (fun j => ψ '' circle j) inner' (Equiv.sumAssoc _ _ _ z))
  {M : D.Relabelling D'} (hM : ∀ f, V'.circleSet (M.circle f) = ψ '' V.circleSet f)
  (hcross : ∀ i x, M.crossing (c.crossing ⟨i, x⟩) = c'.crossing ⟨i, σ i x⟩)
  {i₀ : Fin d} (hone : ∀ i, i ≠ i₀ →
    T i = T' i ∧ (T i).numCrossings = 1 ∧ (T i).numFreeCircles = 0)

include hψ hψimg hσ hsign hends hinner hc hc' hM hcross hone in
/-- **A relabelling that goes along with a map of space** is, up to one sign, the renumbering map
in the one piece that is not an unchanged crossing. -/
theorem exists_renumberingMap {χ : _}
    (hχ : (MovieStep.relabel M).IsFormalStepMap ℤ V.isPlanar_ofLinkDiagram
      V'.isPlanar_ofLinkDiagram χ) :
    ∃ f : (T i₀).bracket ℤ (hT i₀) ⟶ (T' i₀).bracket ℤ (hT' i₀),
      VirtualTangleDiagram.IsRenumberingMap f ∧ (toKobUpToSign ℤ).map χ =
        (toKobUpToSign ℤ).map (c.map c' V.isPlanar_ofLinkDiagram V'.isPlanar_ofLinkDiagram
          (slotFamily i₀ f)) := by
  have hfollow := c.followsPoints_relabel c' hT τ (M := M) hcross
    (V.fillCircle_renumbered V' c c' hψ hψimg hσ hends hinner hc hc' hM hT)
  obtain ⟨g, hg, hg0⟩ := VirtualTangleDiagram.exists_renumberIso (k := ℤ) (hσ i₀)
    (τ i₀) (hsign i₀) (hT i₀) (hT' i₀)
  have hentries : ∀ i r (B : (T i).Layer r),
      (slotFamily (hT := hT) (hT' := hT') i₀ g.hom i).f r B
          (VirtualTangleDiagram.renumberLayer (σ i) (hsign i) r B) =
        (UnorientedVirtualTangleDiagram.renumberState ℤ (hσ i) (τ i) (hT i) (hT' i) B.1).hom ∧
      ∀ B', B' ≠ VirtualTangleDiagram.renumberLayer (σ i) (hsign i) r B →
        (slotFamily (hT := hT) (hT' := hT') i₀ g.hom i).f r B B' = 0 := by
    intro i r B
    rcases eq_or_ne i i₀ with rfl | hi
    · rw [slotFamily_self]
      exact ⟨hg r B, hg0 r B⟩
    · obtain ⟨hTT, h₁, h₀⟩ := hone i hi
      rw [slotFamily_of_ne hi, sameMap, dif_pos hTT]
      refine VirtualTangleDiagram.eqToHom_entry_renumber hTT (hσ i) (fun y => ?_)
        (fun z => (Fin.cast h₀ z).elim0) (hsign i) _ _ _ r B
      have h₁' : (T' i).numCrossings = 1 := hTT ▸ h₁
      have := (σ i y).2
      have := y.2
      omega
  refine ⟨g.hom, ⟨σ i₀, τ i₀, hσ i₀, hsign i₀, fun r B => ⟨hg r B, hg0 r B⟩⟩,
    (toKobUpToSign_map_eq ?_).symm⟩
  rcases c.map_eq_or_eq_neg_relabel c' hT hT' V.isPlanar_ofLinkDiagram
      V'.isPlanar_ofLinkDiagram hcross hsign hσ (fun i r B => (hentries i r B).1)
      (fun i r B => (hentries i r B).2) hfollow hχ with e | e
  · exact .inl ⟨Homotopy.ofEq e⟩
  · exact .inr ⟨Homotopy.ofEq e⟩

end Canon.LinkDiagram.Drawing

end
