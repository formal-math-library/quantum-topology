import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.CarriedCoarsePicture
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.GroupedHeldMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.KeptCutMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.RenumberingMap

/-!
# Held maps and a map in a hole apart from the disc

A coarse outer picture may be carried with one of its holes filled anew. A map between the two
fillings of that hole gives one map of held objects, and through it the held maps of sections
before go over to those of sections after, the disc keeping its code. Between a picture and a
coarser one with the same filling over the disc the regrouping is read by the diagram that cuts
itself.

## Main definitions

* `BarNatan.Cut.keptSelf`: a code cut by the radial arc diagram along itself.

## Main results

* `OuterPicture.Grouping.exists_heldIso_self`;
* `OuterPicture.Section.exists_held_comp_slot`.
-/

noncomputable section

open Set Function Sum

namespace Canon

open CategoryTheory BarNatan

namespace BarNatan.Cut

variable {n : ℕ} (T : VirtualTangleDiagram n)

private theorem isEmpty_loops_kept :
    IsEmpty ((ArcCode.radial n).EdgeLoop fun _ => T.toUnorientedVirtualTangleDiagram) :=
  ArcCode.isEmpty_edgeLoop_kept fun _ => rfl

/-- A code cut by the radial arc diagram along itself. -/
def keptSelf : Cut (ArcCode.radial n) (fun _ => T) T where
  crossing := Equiv.uniqueSigma fun _ : Fin 1 => Fin T.numCrossings
  circle :=
    haveI := isEmpty_loops_kept T
    haveI : IsEmpty (Fin (ArcCode.radial n).numFreeCircles) :=
      ⟨fun a => (Fin.cast rfl a : Fin 0).elim0⟩
    (Equiv.sumEmpty _ _).trans ((Equiv.emptySum _ _).trans
      (Equiv.uniqueSigma fun _ : Fin 1 => Fin T.numFreeCircles))
  isPositive_eq j x := by
    obtain rfl := Subsingleton.elim j 0
    rfl
  isDirected := by
    rintro (⟨i, o⟩ | o)
    · show T.isInward o = !!T.isInward o
      simp
    · rfl
  isRenumbering x := by
    obtain ⟨q, rfl⟩ := ((ArcCode.radial n).fillPlace
      fun _ => T.toUnorientedVirtualTangleDiagram).surjective x
    obtain ⟨w, rfl⟩ := ArcCode.keptEnd_surjective q
    have hc : (fun y => (Equiv.uniqueSigma fun _ : Fin 1 => Fin T.numCrossings) ⟨0, y⟩) = id :=
      rfl
    rw [(ArcCode.radial n).fill_edge_fillPlace,
      ArcCode.pathPartner_keptEnd (S := fun _ => T.toUnorientedVirtualTangleDiagram)
        (fun _ => rfl) w,
      ArcCode.renumberPlace_keptEnd, ArcCode.renumberPlace_keptEnd]
    rcases h : T.edge w with z | o <;> rcases w with w | o' <;> simp_all

variable {T}

theorem keptSelf_crossing (j : Fin 1) (x : Fin T.numCrossings) :
    (keptSelf T).crossing ⟨j, x⟩ = x := by
  obtain rfl := Subsingleton.elim j 0
  rfl

theorem keptSelf_circle (j : Fin 1) (q : Fin T.numFreeCircles) :
    (keptSelf T).circle (.inl (.inr ⟨j, q⟩)) = q := by
  obtain rfl := Subsingleton.elim j 0
  rfl

end BarNatan.Cut

namespace OuterPicture

variable {n : ℕ} {L : Link} {c : ℝ × ℝ} {r ρ : ℝ} {W : VirtualTangleDiagram n}

/-- The regrouping read with one filling over the disc at both levels. -/
theorem Grouping.exists_heldIso_self {P Q : OuterPicture n} {G : Grouping P Q} (hG : G.Fits L)
    (hP : P.Fits L c r ρ) (hQ : Q.Fits L c r ρ) (hrim : P.rim = Q.rim) (hW : W.IsPlanar) :
    ∃ μ : P.heldObj hW ≅ Q.heldObj hW, ∀ (X : DrawnDiagram) (S : P.Section c r ρ X)
      (S₂ : Q.Section c r ρ X), L.AgreesOn X.link (openRoundDisc c r)ᶜ →
      ∀ (hcode : S.filling.code = S₂.filling.code),
        (∀ x, S₂.filling.point (Fin.cast (congrArg (·.numCrossings) hcode) x) =
          S.filling.point x) →
        (∀ q, S₂.filling.circle (Fin.cast (congrArg (·.numFreeCircles) hcode) q) =
          S.filling.circle q) →
        ∀ u, S.held hW u = μ.hom ≫ S₂.held hW
          (((Cut.keptSelf W).keptIso hW hW).inv ≫ u ≫
            ((Cut.keptSelf S.filling.code).keptIso S.filling.isPlanar S.filling.isPlanar).hom ≫
              eqToHom (by simp only [hcode])) := by
  obtain ⟨μ, hμ⟩ := Grouping.exists_heldIso hG hP hQ hrim hW (Cut.keptSelf W)
  refine ⟨μ, fun X S S₂ hag hcode hpoint hcirc u => ?_⟩
  have key : ∀ (U : VirtualTangleDiagram n) (h : S.filling.code = U) (hU : U.IsPlanar),
      ∃ cU : Cut (ArcCode.radial n) (fun _ => S.filling.code) U,
        (∀ j x, cU.crossing ⟨j, x⟩ = Fin.cast (congrArg (·.numCrossings) h) x) ∧
        (∀ j q, cU.circle (.inl (.inr ⟨j, q⟩)) =
          Fin.cast (congrArg (·.numFreeCircles) h) q) ∧
        (Cut.keptSelf W).map cU (hT := fun _ => hW) (hT' := fun _ => S.filling.isPlanar) hW hU
          (fun _ => u) = ((Cut.keptSelf W).keptIso hW hW).inv ≫ u ≫
            ((Cut.keptSelf S.filling.code).keptIso S.filling.isPlanar S.filling.isPlanar).hom ≫
              eqToHom (by simp only [h]) := by
    rintro _ rfl hU
    exact ⟨Cut.keptSelf _, fun _ _ => Cut.keptSelf_crossing _ _,
      fun _ _ => Cut.keptSelf_circle _ _,
      by rw [Cut.map_radial]; simp⟩
  obtain ⟨cU, hcr, hci, hmap⟩ := key _ hcode S₂.filling.isPlanar
  refine (hμ X S S₂ hag cU (fun j x => (congrArg _ (hcr j x)).trans (hpoint x)) (fun z => ?_)
    u).trans (by rw [hmap])
  rcases z with (a | ⟨j, q⟩) | l
  · exact (Fin.cast rfl a : Fin 0).elim0
  · exact (congrArg _ (hci j q)).trans (hcirc q)
  · exact (ArcCode.isEmpty_edgeLoop_kept
      (S := fun _ => S.filling.code.toUnorientedVirtualTangleDiagram)
      fun _ => rfl).elim l

variable {Q : OuterPicture n} {φ : ℝ × ℝ → ℝ × ℝ}
  {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {L' : Link} {F : ∀ i, L'.HoleFilling ((Q.moved φ ψ).place i) ((Q.moved φ ψ).ends i)}

/-- A map in one hole outside is one map of held objects for all sections whose filling over the
disc keeps its code. -/
theorem Section.exists_held_comp_slot {i₀ : Fin Q.numHoles}
    (hsame : ∀ i, i ≠ i₀ → (F i).code = Q.tangle i) (hW : W.IsPlanar)
    (g : (Q.tangle i₀).bracket ℤ (Q.isPlanar i₀) ⟶
      (F i₀).code.bracket ℤ (F i₀).isPlanar) :
    ∃ ν : Q.heldObj hW ⟶
        ((Q.moved φ ψ).withFillings F).heldObj hW,
      ∀ (X Y : DrawnDiagram) (S : Q.Section c r ρ X)
        (S' : ((Q.moved φ ψ).withFillings F).Section c r ρ Y)
        (hcode : S.filling.code = S'.filling.code)
        (u : W.bracket ℤ hW ⟶ S.filling.code.bracket ℤ S.filling.isPlanar),
        S.held hW u ≫ (toKobUpToSign ℤ).map (S.cut.cut.map S'.cut.cut
            X.drawing.isPlanar_ofLinkDiagram Y.drawing.isPlanar_ofLinkDiagram
            (slotFamily (hT := S.isPlanar_tangle) (hT' := S'.isPlanar_tangle) i₀.succ g)) =
          ν ≫ S'.held hW (u ≫ eqToHom (by simp only [hcode])) := by
  let Q' := (Q.moved φ ψ).withFillings F
  let w := slotFamily (T := Q.pieces W) (T' := Q'.pieces W) (hT := Q.isPlanar_pieces hW)
    (hT' := Q'.isPlanar_pieces hW) i₀.succ g
  have := fun i => (kobBracket ℤ (Q.pieces W i) (Q.isPlanar_pieces hW i)).property
  have := fun i => (kobBracket ℤ (Q'.pieces W i) (Q'.isPlanar_pieces hW i)).property
  refine ⟨(toKobUpToSign ℤ).map ((Q.code.cobFunctor ℤ).tensorMap w),
    fun X Y S S' hcode u => ?_⟩
  refine (S.cut.cut.formalHom_comp_map S'.cut.cut _ _ _ _).trans (Eq.trans ?_
    (S'.cut.cut.map_comp_formalHom (hT := S'.isPlanar_tangle) Y.drawing.isPlanar_ofLinkDiagram
      (K := fun i => kobBracket ℤ (Q.pieces W i) (Q.isPlanar_pieces hW i))
      (K' := fun i => kobBracket ℤ (Q'.pieces W i) (Q'.isPlanar_pieces hW i))
      (fun i => ObjectProperty.homMk (w i)) (S'.entries hW (u ≫ eqToHom _))).symm)
  refine congrArg _ (funext (Fin.cases ?_ fun i => ?_))
  · have hne : (0 : Fin (Q.numHoles + 1)) ≠ i₀.succ := (Fin.succ_ne_zero i₀).symm
    refine ((congrArg₂ (· ≫ ·) (S.entries_zero hW u)
      ((slotFamily_of_ne (R := ℤ) (hT := S.isPlanar_tangle)
      (hT' := S'.isPlanar_tangle) hne g).trans (dif_pos hcode))).trans ?_).trans
      (congrArg₂ (· ≫ ·) ((slotFamily_of_ne (R := ℤ) (hT := Q.isPlanar_pieces hW)
        (hT' := Q'.isPlanar_pieces hW) hne g).trans (dif_pos rfl)) (S'.entries_zero hW _)).symm
    exact (Category.id_comp _).symm
  · refine ((congrArg (· ≫ _) (S.entries_succ hW u i)).trans (Category.id_comp _)).trans
      (Eq.trans ?_
        (((congrArg (_ ≫ ·) (S'.entries_succ hW _ i))).trans (Category.comp_id _)).symm)
    rcases eq_or_ne i i₀ with rfl | hi
    · exact (slotFamily_self (R := ℤ) (hT := S.isPlanar_tangle) (hT' := S'.isPlanar_tangle)
        i.succ g).trans
        (slotFamily_self (R := ℤ) (hT := Q.isPlanar_pieces hW) (hT' := Q'.isPlanar_pieces hW)
          i.succ g).symm
    · have hne : i.succ ≠ i₀.succ := fun h => hi (Fin.succ_injective _ h)
      exact ((slotFamily_of_ne (R := ℤ) (hT := S.isPlanar_tangle) (hT' := S'.isPlanar_tangle)
        hne g).trans
        (dif_pos (hsame i hi).symm)).trans ((slotFamily_of_ne (R := ℤ) (hT := Q.isPlanar_pieces hW)
          (hT' := Q'.isPlanar_pieces hW) hne g).trans (dif_pos (hsame i hi).symm)).symm

end OuterPicture

end Canon

end
