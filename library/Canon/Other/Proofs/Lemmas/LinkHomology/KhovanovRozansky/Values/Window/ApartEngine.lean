import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.CutParity
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.Regrouped
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.ApartSquare

/-!
# Held maps go along a column apart

Two drawings are cut along a picture whose other holes are crossings and along a coarser one with
the disc of a column apart at a hole, and so are the drawings at the last time. A common diagram
with two maps over the first disc then gives one at the last time: one map at the hole serves both
surfaces, and the maps over the disc are carried.

## Main results

* `OuterPicture.exists_carried_pair_apart`.
-/

noncomputable section

open Set

namespace Canon.OuterPicture

open LinkHomology.KhovanovRozansky BarNatan

variable {n : ℕ}

lemma Grouping.IsRegrouped.tangle_eq {P Q : OuterPicture n} {G : Grouping P Q}
    {h : ArcCode.Reindexing (k := Fin.cons n P.size) G.flatten (Q.code.comp G.allCodes) P.code}
    {l : P.Listing} {l' : Q.Listing} {D : LinkDiagram} {C : DiscCut l.code D}
    {B : DiscCut l'.code D} (hr : G.IsRegrouped h l l' C B) :
    B.tangle = fun i => Q.pieces C.disc (Q.discFirst i) := by
  obtain ⟨W, cl, cl', cP, cC, cA, et, -, eu, -⟩ := hr
  have hW : C.disc = W := congrFun et (Fin.castAdd P.numHoles 0)
  rw [hW, eu]

variable {P P₂ Q : OuterPicture n} {φ : ℝ × ℝ → ℝ × ℝ}
  {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {L : Link}
  {F : ∀ i, L.HoleFilling ((Q.moved φ ψ).place i) ((Q.moved φ ψ).ends i)}
  {G₁ : Grouping P Q} {G₂ : Grouping P₂ ((Q.moved φ ψ).withFillings F)}
  {h₁ : ArcCode.Reindexing (k := Fin.cons n P.size) G₁.flatten (Q.code.comp G₁.allCodes) P.code}
  {h₂ : ArcCode.Reindexing (k := Fin.cons n P₂.size) G₂.flatten
    (((Q.moved φ ψ).withFillings F).code.comp G₂.allCodes) P₂.code}
  {c : ℝ × ℝ} {r ρ : ℝ} {l : P.Listing} {l₂ : P₂.Listing} {lC : Q.Listing}
  {X X' Y Y' : DrawnDiagram} {S : P.ListedSection l c r ρ X} {S' : P.ListedSection l c r ρ X'}
  {SC : Q.ListedSection lC c r ρ X} {SC' : Q.ListedSection lC c r ρ X'}
  {S₂ : P₂.ListedSection l₂ c r ρ Y} {S₂' : P₂.ListedSection l₂ c r ρ Y'}
  {SD : ((Q.moved φ ψ).withFillings F).ListedSection ⟨lC.code, lC.reindexing⟩ c r ρ Y}
  {SD' : ((Q.moved φ ψ).withFillings F).ListedSection ⟨lC.code, lC.reindexing⟩ c r ρ Y'}
  {i₀ : Fin Q.numHoles} {m : ℕ} {d : ℤ} {H : LinkDiagram} {C : DiscCut l.code H}

/-- **A common diagram with two maps over the disc goes along a column apart**: one map at the
hole of the column serves both surfaces, and both maps over the disc are carried. -/
theorem exists_carried_pair_apart
    (hX : G₁.IsRegrouped h₁ l lC S.discCut SC.discCut)
    (hX' : G₁.IsRegrouped h₁ l lC S'.discCut SC'.discCut)
    (hY : G₂.IsRegrouped h₂ l₂ ⟨lC.code, lC.reindexing⟩ S₂.discCut SD.discCut)
    (hY' : G₂.IsRegrouped h₂ l₂ ⟨lC.code, lC.reindexing⟩ S₂'.discCut SD'.discCut)
    (hcode₁ : ∀ i, (G₁.code i).IsDirected (fun j => (P.tangle (G₁.incl i j)).isInward)
      (Q.tangle i).isInward)
    (hcode₂ : ∀ i, (G₂.code i).IsDirected (fun j => (P₂.tangle (G₂.incl i j)).isInward)
      (((Q.moved φ ψ).withFillings F).tangle i).isInward)
    (o13 : SC.discCut.SharesPiecesOff SD.discCut (Fin.natAdd 1 i₀))
    (o13' : SC'.discCut.SharesPiecesOff SD'.discCut (Fin.natAdd 1 i₀))
    (hG : HasGenerator m (SC.tangle (Fin.natAdd 1 i₀)) (SD.tangle (Fin.natAdd 1 i₀)) d)
    (hp : resolutionParity Y.diagram - resolutionParity X.diagram = (d : ZMod 2) +
      (SC.tangle (Fin.natAdd 1 i₀)).numCrossings + (SD.tangle (Fin.natAdd 1 i₀)).numCrossings)
    {g : (DiscCut.holeReplacement o13).marking.Chain →ₗ[ℚ]
      (DiscCut.holeReplacement o13).marking'.Chain}
    {χ : GradedMap m X.diagram Y.diagram}
    (hg : (DiscCut.holeReplacement o13).IsChainMap m
      (resolutionParity Y.diagram - resolutionParity X.diagram) ((1 - m) * d) g)
    (hg0 : ¬ (DiscCut.holeReplacement o13).IsNullHomotopic m
      (resolutionParity Y.diagram - resolutionParity X.diagram) ((1 - m) * d) g)
    (hχ : (DiscCut.holeReplacement o13).Induces m ((1 - m) * d) g χ)
    {g' : (DiscCut.holeReplacement o13').marking.Chain →ₗ[ℚ]
      (DiscCut.holeReplacement o13').marking'.Chain}
    {χ' : GradedMap m X'.diagram Y'.diagram}
    (hg' : (DiscCut.holeReplacement o13').IsChainMap m
      (resolutionParity Y'.diagram - resolutionParity X'.diagram) ((1 - m) * d) g')
    (hg'0 : ¬ (DiscCut.holeReplacement o13').IsNullHomotopic m
      (resolutionParity Y'.diagram - resolutionParity X'.diagram) ((1 - m) * d) g')
    (hχ' : (DiscCut.holeReplacement o13').Induces m ((1 - m) * d) g' χ')
    {h : C.SharesPieces S.discCut} {h' : C.SharesPieces S'.discCut} (hC : C.disc.IsPlanar)
    {q q' : ℤ} {f : (DiscCut.replacement h).marking.Chain →ₗ[ℚ]
      (DiscCut.replacement h).marking'.Chain}
    {f' : (DiscCut.replacement h').marking.Chain →ₗ[ℚ] (DiscCut.replacement h').marking'.Chain}
    {η : GradedMap m H X.diagram} {η' : GradedMap m H X'.diagram}
    (hf : DiscCut.IsPureMap m q h f) (hf' : DiscCut.IsPureMap m q' h' f')
    (hη : (DiscCut.replacement h).Induces m q f η)
    (hη' : (DiscCut.replacement h').Induces m q' f' η') :
    ∃ (H₂ : LinkDiagram) (B : DiscCut l₂.code H₂) (k : B.SharesPieces S₂.discCut)
      (k' : B.SharesPieces S₂'.discCut) (ω : GradedMap m H H₂)
      (u : (DiscCut.replacement k).marking.Chain →ₗ[ℚ] (DiscCut.replacement k).marking'.Chain)
      (u' : (DiscCut.replacement k').marking.Chain →ₗ[ℚ] (DiscCut.replacement k').marking'.Chain)
      (η₂ : GradedMap m H₂ Y.diagram) (η₂' : GradedMap m H₂ Y'.diagram),
      DiscCut.CarriesMap m h f k u ∧ DiscCut.CarriesMap m h' f' k' u' ∧
      DiscCut.IsPureMap m q k u ∧ DiscCut.IsPureMap m q' k' u' ∧
      (DiscCut.replacement k).Induces m q u η₂ ∧ (DiscCut.replacement k').Induces m q' u' η₂' ∧
      (GradedMap.comp η χ).upToFactor = (GradedMap.comp ω η₂).upToFactor ∧
      (GradedMap.comp η' χ').upToFactor = (GradedMap.comp ω η₂').upToFactor := by
  set Q₂ := (Q.moved φ ψ).withFillings F
  have hx : Fin.natAdd 1 i₀ ≠ Fin.castAdd Q.numHoles 0 := fun e => by
    simp [Fin.ext_iff] at e
  -- the pieces over the disc and their strands
  have hdX : SC.discCut.disc = S.discCut.disc :=
    congrFun hX.tangle_eq (Fin.castAdd Q.numHoles 0)
  have hdX' : SC'.discCut.disc = S'.discCut.disc :=
    congrFun hX'.tangle_eq (Fin.castAdd Q.numHoles 0)
  have hdY : SD.discCut.disc = S₂.discCut.disc :=
    congrFun hY.tangle_eq (Fin.castAdd Q.numHoles 0)
  have hdY' : SD'.discCut.disc = S₂'.discCut.disc :=
    congrFun hY'.tangle_eq (Fin.castAdd Q.numHoles 0)
  have hin₂ : C.disc.isInward = S₂.discCut.disc.isInward :=
    h.2.symm.trans (congrArg (·.isInward) (hdX.symm.trans ((o13.1 _ hx.symm).symm.trans hdY)))
  have hin₂' : S₂'.discCut.disc.isInward = C.disc.isInward :=
    (congrArg (·.isInward) (hdY'.symm.trans ((o13'.1 _ hx.symm).trans hdX'))).trans h'.2
  have hpieces : C.tangle = fun i => P.pieces C.disc (P.discFirst i) := funext fun i => by
    induction i using Fin.addCases with
    | left z => obtain rfl : z = 0 := Subsingleton.elim _ _; rfl
    | right x => exact (h.1 x).symm.trans (S.tangle_natAdd C.disc x)
  -- the common diagram along the coarser picture, at both times
  obtain ⟨B₁, hB₁⟩ := Grouping.exists_isRegrouped h₁ lC C hpieces hC hcode₁ (by
    convert SC.discCut.isDirected using 1
    funext i
    induction i using Fin.addCases with
    | left z =>
      obtain rfl : z = 0 := Subsingleton.elim _ _
      exact h.2.symm.trans (congrArg (·.isInward) hdX.symm)
    | right x => exact (congrArg (·.isInward) (SC.tangle_natAdd C.disc x)).symm)
  obtain ⟨H₂, B, hB⟩ := exists_discCut S₂.fits l₂ hC fun o =>
    (congrFun hin₂ o).trans (S₂.filling.isFilling.isInward_eq o)
  obtain ⟨B₂, hB₂⟩ := Grouping.exists_isRegrouped h₂ ⟨lC.code, lC.reindexing⟩ B hB hC hcode₂ (by
    convert SD.discCut.isDirected using 1
    · funext i
      induction i using Fin.addCases with
      | left z =>
        obtain rfl : z = 0 := Subsingleton.elim _ _
        exact hin₂.trans (congrArg (·.isInward) hdY.symm)
      | right x => exact (congrArg (·.isInward) (SD.tangle_natAdd C.disc x)).symm)
  have hBd : B.disc = C.disc := congrFun hB (Fin.castAdd P₂.numHoles 0)
  have hB₁d : B₁.disc = C.disc := congrFun hB₁.tangle_eq (Fin.castAdd Q.numHoles 0)
  have hB₂d : B₂.disc = C.disc :=
    (congrFun hB₂.tangle_eq (Fin.castAdd Q.numHoles 0)).trans hBd
  have e₁ : ∀ x, B₁.tangle (Fin.natAdd 1 x) = SC.tangle (Fin.natAdd 1 x) := fun x =>
    (congrFun hB₁.tangle_eq _).trans (SC.tangle_natAdd _ x).symm
  have e₂ : ∀ x : Fin Q₂.numHoles, B₂.tangle (Fin.natAdd 1 x) = SD.tangle (Fin.natAdd 1 x) :=
    fun x => (congrFun hB₂.tangle_eq _).trans (SD.tangle_natAdd _ x).symm
  have k : B.SharesPieces S₂.discCut :=
    ⟨fun x => (S₂.tangle_natAdd C.disc x).trans (congrFun hB _).symm,
      hin₂.symm.trans (congrArg (·.isInward) hBd.symm)⟩
  have k' : B.SharesPieces S₂'.discCut :=
    ⟨fun x => (S₂'.tangle_natAdd C.disc x).trans (congrFun hB _).symm,
      hin₂'.trans (congrArg (·.isInward) hBd.symm)⟩
  have a : B₁.SharesPieces SC.discCut := ⟨fun x => (e₁ x).symm,
    (congrArg (·.isInward) hdX).trans (h.2.trans (congrArg (·.isInward) hB₁d.symm))⟩
  have a' : B₁.SharesPieces SC'.discCut :=
    ⟨fun x => (SC'.tangle_natAdd C.disc x).trans (congrFun hB₁.tangle_eq _).symm,
      (congrArg (·.isInward) hdX').trans (h'.2.trans (congrArg (·.isInward) hB₁d.symm))⟩
  have b : B₂.SharesPieces SD.discCut := ⟨fun x => (e₂ x).symm,
    (congrArg (·.isInward) hdY).trans (hin₂.symm.trans (congrArg (·.isInward) hB₂d.symm))⟩
  have b' : B₂.SharesPieces SD'.discCut :=
    ⟨fun x => (SD'.tangle_natAdd B.disc x).trans (congrFun hB₂.tangle_eq _).symm,
      (congrArg (·.isInward) hdY').trans (hin₂'.trans (congrArg (·.isInward) hB₂d.symm))⟩
  have o02 : B₁.SharesPiecesOff B₂ (Fin.natAdd 1 i₀) := by
    refine ⟨fun i hi => ?_, ?_⟩
    · induction i using Fin.addCases with
      | left z => obtain rfl : z = 0 := Subsingleton.elim _ _; exact hB₂d.trans hB₁d.symm
      | right x => exact (e₂ x).trans ((o13.1 _ hi).trans (e₁ x).symm)
    · exact (congrArg (·.isInward) (e₂ i₀)).trans
        (o13.2.trans (congrArg (·.isInward) (e₁ i₀).symm))
  have hpl : ∀ {R : OuterPicture n} {l : R.Listing} {Z : DrawnDiagram}
      (T : R.ListedSection l c r ρ Z), T.discCut.disc.IsPlanar := fun T =>
    (T.fits.parts T.filling _).isPlanar
  have hsq := DiscCut.resolutionParity_sub_square hx a o02 b o13
  have hsq' := DiscCut.resolutionParity_sub_square hx a' o02 b' o13'
  have hG₀ : HasGenerator m (B₁.tangle (Fin.natAdd 1 i₀)) (B₂.tangle (Fin.natAdd 1 i₀)) d := by
    rw [e₁ i₀, e₂ i₀]; exact hG
  have hp₀ : resolutionParity H₂ - resolutionParity H = (d : ZMod 2) +
      (B₁.tangle (Fin.natAdd 1 i₀)).numCrossings + (B₂.tangle (Fin.natAdd 1 i₀)).numCrossings := by
    rw [e₁ i₀, e₂ i₀, ← hp]
    linear_combination -hsq
  obtain ⟨g₀, ω, hg₀, hg₀p, hg₀0, hω⟩ := DiscCut.exists_holeMap o02 hG₀ hp₀
  -- down, across and up again
  obtain ⟨fB, hfB, hfBp, hfBi⟩ :=
    (hB₁.exists_carriesMap hX hcode₁ hC (hpl S) h a m q).1 f hf
  obtain ⟨fB', hfB', hfBp', hfBi'⟩ :=
    (hB₁.exists_carriesMap hX' hcode₁ hC (hpl S') h' a' m q').1 f' hf'
  obtain ⟨v, ν, hv, hvp, hvi, hve⟩ := DiscCut.exists_carriesMap_square hx a o02 b o13 hsq hG₀ hp₀
    hg₀ hg₀p hg₀0 hω hg hg0 hχ hfBp ((hfBi η).2 hη)
  obtain ⟨v', ν', hv', hvp', hvi', hve'⟩ := DiscCut.exists_carriesMap_square hx a' o02 b' o13'
    hsq' hG₀ hp₀ hg₀ hg₀p hg₀0 hω hg' hg'0 hχ' hfBp' ((hfBi' η').2 hη')
  have hBp : B.disc.IsPlanar := hBd.symm ▸ hC
  obtain ⟨u, hu, hup, hui⟩ := (hB₂.exists_carriesMap hY hcode₂ hBp (hpl S₂) k b m q).2 v hvp
  obtain ⟨u', hu', hup', hui'⟩ :=
    (hB₂.exists_carriesMap hY' hcode₂ hBp (hpl S₂') k' b' m q').2 v' hvp'
  exact ⟨H₂, B, k, k', ω, u, u', ν, ν', (hfB.trans hv).trans hu, (hfB'.trans hv').trans hu', hup,
    hup', (hui ν).2 hvi, (hui' ν').2 hvi', hve, hve'⟩

end Canon.OuterPicture

end
