import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.Grouping
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.HeldMap

/-!
# Held maps of a regrouped outer picture

When the holes outside are gathered into larger ones, the held maps of the finer outer picture are
those of the coarser one after one isomorphism, the map over the disc being carried through the
cuts of the kept first hole. The isomorphism refers to no link, so it serves every link that agrees
outside the disc.

## Main results

* `BarNatan.Cut.formalHom_eq_regroupIso_comp`;
* `OuterPicture.Grouping.exists_heldIso`.
-/

noncomputable section

open Set Function

namespace Canon

open CategoryTheory BarNatan

namespace BarNatan.Cut

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0} {d₂ : ℕ} {k₂ : Fin d₂ → ℕ}
  {A₂ : ArcCode k₂ 0} {d' : Fin d₂ → ℕ} {idx : ∀ i, Fin (d' i) → Fin d}
  {hidx : Bijective fun p => idx (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2}
  {E : ∀ i, ArcCode (fun j => k (idx i j)) (k₂ i)}
  (h : ArcCode.Reindexing (Equiv.ofBijective _ hidx) (A₂.comp E) A)
  {T₀ : ∀ i, VirtualTangleDiagram (k i)} (hT₀ : ∀ i, (T₀ i).IsPlanar)
  {U₀ : ∀ i, VirtualTangleDiagram (k₂ i)} (hU₀ : ∀ i, (U₀ i).IsPlanar)
  (cW : ∀ i, Cut (E i) (fun j => T₀ (idx i j)) (U₀ i))

/-- Any complexes in holes gathered into larger ones: the cuts of the gathering holes identify
the two operations. -/
def regroupIso : (toKobUpToSign ℤ).obj (A.kobOp fun i => kobBracket ℤ (T₀ i) (hT₀ i)).obj ≅
    (toKobUpToSign ℤ).obj (A₂.kobOp fun i => kobBracket ℤ (U₀ i) (hU₀ i)).obj :=
  haveI := fun i => (kobBracket ℤ (T₀ i) (hT₀ i)).property
  haveI := fun i => (kobBracket ℤ (U₀ i) (hU₀ i)).property
  (toKobUpToSign ℤ).mapIso (bracketPermutation h hT₀ ≪≫
    bracketSubstitution A₂ E (fun i j => hT₀ (idx i j)) ≪≫
    Functor.tensorMapIso (F := A₂.cobFunctor ℤ) fun i =>
      (cW i).iso (fun _ => hT₀ _) (hU₀ i) ℤ)

variable {T : ∀ i, VirtualTangleDiagram (k i)} {hT : ∀ i, (T i).IsPlanar}
  {U : ∀ i, VirtualTangleDiagram (k₂ i)} {hU : ∀ i, (U i).IsPlanar}
  {D : VirtualTangleDiagram 0} {c : Cut A T D} {cA : Cut A₂ U D}
  {cE : ∀ i, Cut (E i) (fun j => T (idx i j)) (U i)}
  {cC : Cut (A₂.comp E) (flatPieces fun i j => T (idx i j)) D}

/-- Maps into a diagram cut finely are those into the one cut coarsely, after this
isomorphism. -/
theorem formalHom_eq_regroupIso_comp (href : IsRefinement cA cE cC)
    (hre : IsReindexing h cC c) (hD : D.IsPlanar)
    (e : ∀ i, (T₀ i).bracket ℤ (hT₀ i) ⟶ (T i).bracket ℤ (hT i)) :
    c.formalHom (K := fun i => kobBracket ℤ (T₀ i) (hT₀ i)) hD e =
      (regroupIso h hT₀ hU₀ cW).hom ≫
        cA.formalHom (hT := hU) (K := fun i => kobBracket ℤ (U₀ i) (hU₀ i)) hD fun i =>
          (cW i).map (cE i) (hT := fun _ => hT₀ _) (hT' := fun _ => hT _) (hU₀ i) (hU i)
            fun j => e (idx i j) := by
  let v : ∀ i, (E i).kobOp (fun j => kobBracket ℤ (T₀ (idx i j)) (hT₀ _)) ⟶
      kobBracket ℤ (U₀ i) (hU₀ i) :=
    fun i => ObjectProperty.homMk ((cW i).iso (fun _ => hT₀ _) (hU₀ i) ℤ).hom
  refine (hre.formalHom_eq hD (fun i => kobBracket ℤ (T₀ i) (hT₀ i)) e).symm.trans ?_
  refine Eq.trans ?_ ((congrArg (· ≫ _) (((toKobUpToSign ℤ).map_comp _ _).trans
    (congrArg (_ ≫ ·) ((toKobUpToSign ℤ).map_comp _ _)))).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))).symm
  refine congrArg (_ ≫ ·) ?_
  refine (href.formalHom_eq (hT := hU) (hS := fun _ _ => hT _) hD
    (fun i j => kobBracket ℤ (T₀ (idx i j)) (hT₀ _)) (fun i j => e (idx i j))).symm.trans
      (congrArg (_ ≫ ·) ?_)
  refine Eq.trans (congrArg _ (funext fun i => ?_))
    (cA.map_comp_formalHom (hT := hU) hD v _).symm
  exact (Iso.hom_inv_id_assoc ((cW i).iso (fun _ => hT₀ _) (hU₀ i) ℤ) _).symm

end BarNatan.Cut

namespace OuterPicture.Grouping

variable {n : ℕ} {P Q : OuterPicture n} {G : Grouping P Q} {L : Link} {c : ℝ × ℝ} {r ρ : ℝ}
  {W : VirtualTangleDiagram n}

/-- A regrouping carries held maps to held maps by one isomorphism for all links that agree
outside the disc. -/
theorem exists_heldIso (hG : G.Fits L) (hP : P.Fits L c r ρ) (hQ : Q.Fits L c r ρ)
    (hrim : P.rim = Q.rim) (hW : W.IsPlanar) (cW : Cut (ArcCode.radial n) (fun _ => W) W) :
    ∃ μ : P.heldObj hW ≅ Q.heldObj hW, ∀ (X : DrawnDiagram) (S : P.Section c r ρ X)
      (S₂ : Q.Section c r ρ X), L.AgreesOn X.link (openRoundDisc c r)ᶜ →
      ∀ cU : Cut (ArcCode.radial n) (fun _ => S.filling.code) S₂.filling.code,
        (∀ j x, S₂.filling.point (cU.crossing ⟨j, x⟩) = S.filling.point x) →
        (∀ z, S₂.filling.circle (cU.circle z) = X.link.filledCircle (fun _ => S.filling.ends)
          (fun _ => P.rim) Q.rim (G.allCircles 0) (fun _ => S.filling.circle)
            (Equiv.sumAssoc _ _ _ z)) →
        ∀ u, S.held hW u = μ.hom ≫ S₂.held hW
          (cW.map cU (hT := fun _ => hW) (hT' := fun _ => S.filling.isPlanar) hW
            S₂.filling.isPlanar fun _ => u) := by
  obtain ⟨h, hh⟩ := exists_reindexing hG hP hQ hrim
  let cEW : ∀ i, Cut (G.allCodes i) (fun j => P.pieces W (G.index i j)) (Q.pieces W i) :=
    Fin.cases (motive := fun i => Cut (G.allCodes i) (fun j => P.pieces W (G.index i j))
      (Q.pieces W i)) cW G.cut
  refine ⟨Cut.regroupIso h (P.isPlanar_pieces hW) (Q.isPlanar_pieces hW) cEW,
    fun X S S₂ hag cU hcU hcU' u => ?_⟩
  -- the refinement and the reindexing of the cuts of this diagram
  have hG' := hG.of_agreesOn hP hQ hag
  have hr := isRefinedPiece hG' S₂.fits hrim
  let cE : ∀ i, Cut (G.allCodes i) (fun j => S.tangle (G.index i j)) (S₂.tangle i) :=
    Fin.cases (motive := fun i => Cut (G.allCodes i) (fun j => S.tangle (G.index i j))
      (S₂.tangle i)) cU G.cut
  have hD := X.drawing.isTangleIn_ofLinkDiagram S.fits.radius_pos S.shadow_mem
  have hfill : ∀ i j, X.link.IsFilling (P.holes c r (G.index i j)) (P.lists (G.index i j))
      (S.tangle (G.index i j)) (S.fits.parts S.filling (G.index i j)).point
      (S.fits.parts S.filling (G.index i j)).ends
      (S.fits.parts S.filling (G.index i j)).circle :=
    fun i j => (S.fits.parts S.filling _).isFilling
  obtain ⟨cC, hC, hC'⟩ := hr.exists_cut (fun _ _ => S.isPlanar_tangle _) hfill hD
  have href : Cut.IsRefinement S₂.cut.cut cE cC :=
    hr.isRefinement (circleT := fun i => (S₂.fits.parts S₂.filling i).circle) hfill hD
      S₂.cut.crossingPoint_cut
      (fun z => S₂.circle_cut ▸ S₂.cut.circle_cut z)
      (Fin.cases (fun j x => hcU j x) fun i => G.crossingPoint_cut i)
      (Fin.cases hcU' fun i => hG'.circle_cut i) hC hC'
  have hre : Cut.IsReindexing h cC S.cut.cut :=
    S.fits.isPiece.isReindexing (fun i => (S.fits.parts S.filling i).isFilling) hD
      (hh X.link hag) hC hC' S.cut.crossingPoint_cut
      fun z => S.circle_cut ▸ S.cut.circle_cut z
  refine (Cut.formalHom_eq_regroupIso_comp h (P.isPlanar_pieces hW) (Q.isPlanar_pieces hW)
    cEW (hU := S₂.isPlanar_tangle) href hre X.drawing.isPlanar_ofLinkDiagram
      (S.entries hW u)).trans ?_
  refine congrArg (_ ≫ ·) (congrArg _ (funext (Fin.cases ?_ fun i => ?_)))
  · rw [Section.entries_zero]
    exact congrArg (cW.map cU hW S₂.filling.isPlanar) (funext fun _ => S.entries_zero hW u)
  · rw [Section.entries_succ]
    refine (congrArg ((G.cut i).map (G.cut i) (hT := fun _ => P.isPlanar _)
      (hT' := fun _ => P.isPlanar _) (Q.isPlanar i) (Q.isPlanar i))
        (funext fun j => ?_)).trans ((G.cut i).map_id (Q.isPlanar i))
    exact S.entries_succ hW u _

end OuterPicture.Grouping

end Canon

end
