/-
Framed link diagrams of numbered codes.
-/
import Canon.Lemmas.Diagram.ComponentEquiv
import Canon.Lemmas.Diagram.PresentsIso
import Canon.Lemmas.RefinedNotions.Satellite.CabledCode
import Canon.Lemmas.RefinedNotions.Satellite.ClosedCurves
import Canon.Lemmas.RefinedNotions.Satellite.CodeNumbering
import Canon.Lemmas.RefinedNotions.Satellite.DirectedLayers
import Canon.Lemmas.RefinedNotions.Satellite.LinkingSigns
import Canon.Lemmas.RefinedNotions.Satellite.RelabelledLinking

/-!
# Framed link diagrams of numbered codes

Every link diagram that is given by its crossings is one of framed strands, and the strands take the
names and the directions of the components of the link.

## Main results

* `RefinedNotions.exists_framedTangle_of_code`: every link diagram is that of a framed link diagram.
* `RefinedNotions.exists_numberedTangle`: **its names and directions** are those of the link.
-/

open Diagram FoamCat Sliced

namespace RefinedNotions

variable {r : ℕ}

/-- **Every code of a link diagram** is that of a framed link diagram. -/
theorem exists_framedTangle_of_code (P : PD) (o : P.Orientation) :
    ∃ (n : ℕ) (T : FramedTangle n [] []), (diagramCode T).Iso P := by
  obtain ⟨ls, h, hi⟩ := exists_directedLayers P o
  obtain ⟨n, T, hT⟩ := exists_framedTangle h
  exact ⟨n, T, (iso_wordCode _ _ _).trans (hT ▸ hi)⟩

/-- Functions of labels. -/
theorem IsWordLabelling.map {S S' : Type*} (g : S → S') {F : ℕ → ℕ → S} : ∀ {n : ℕ}
    {w : List PlanarPiece} {h : Fits n w} {φ : Fin (wordCrossings w) → Fin 4 → S},
    IsWordLabelling F n w h φ →
      IsWordLabelling (fun j a => g (F j a)) n w h fun c d => g (φ c d)
  | _, [], _, _, _ => trivial
  | _, _ :: _, _, _, ⟨h1, h2⟩ => ⟨fun z => by
      have e : ∀ {N a b : ℕ} (x y : ℕ → S) (φ : Fin N → Fin 4 → S) z,
          arcLabel a b (fun a => g (x a)) (fun a => g (y a)) (fun c d => g (φ c d)) z =
            g (arcLabel a b x y φ z) := fun x y φ z => by
        rcases z with z | z
        · exact (apply_ite g _ _ _).symm
        · rfl
      rw [e, e, h1 z], h2.map g⟩

/-- **The names and directions** of the strands of a framed link diagram may be those of any link
that the diagram is one of. -/
theorem exists_numberedTangle {P : PD} {o : P.Orientation} {D : PlaneDiagram r}
    (h : P.Presents o D) : ∃ (T : FramedTangle r [] []) (o' : (diagramCode T).Orientation)
      (comp : (diagramCode T).Dart → Fin r) (par : (diagramCode T).Dart → ℝ)
      (e : (diagramCode T).Component ≃ Fin r), (diagramCode T).IsMarking o' D comp par ∧
        (∀ d, e ((diagramCode T).componentOf d) = comp d) ∧
        IsWordLabelling (lineName [] T.layers) 0 _ (fits_of_isPath T.isPath).1
          (fun c d => some (e ((diagramCode T).componentOf (c, d)))) ∧
        ∀ i j, (diagramCode T).linking o' (e.symm i) (e.symm j) = T.linkingNumber i j := by
  obtain ⟨n, T₀, hi⟩ := exists_framedTangle_of_code P o
  obtain ⟨f, s, hf⟩ := (PD.iso_iff _ _).1 hi.symm
  obtain ⟨comp, par, hm⟩ := hf.presents h
  obtain ⟨e, he⟩ := hm.exists_componentEquiv
  obtain ⟨o₁, e₁, h1, h2⟩ := exists_numbering T₀ (fits_of_isPath T₀.isPath).1
    (fits_of_isPath T₀.isPath).2
  obtain ⟨δ, hδ⟩ := exists_linking_eq_sign_mul (diagramCode T₀) (hf.mapOrientation o) o₁
  let σ : Fin n ≃ Fin r := e₁.symm.trans e
  obtain ⟨T, hT⟩ := exists_relabel σ (fun i => δ (e₁.symm i)) T₀
  have hw : T.layers.map PlanarPiece.ofLayer = T₀.layers.map PlanarPiece.ofLayer := by
    rw [hT, List.map_map]
    exact List.map_congr_left fun l _ => ofLayer_relabelLayer _ _ l
  have key : ∀ (w : List PlanarPiece) (hf : Fits 0 w) (hw : wordAfter 0 w = 0),
      w = T₀.layers.map PlanarPiece.ofLayer → ∃ (o' : (wordCode w hf hw).Orientation)
      (comp : (wordCode w hf hw).Dart → Fin r) (par : (wordCode w hf hw).Dart → ℝ)
      (e : (wordCode w hf hw).Component ≃ Fin r), (wordCode w hf hw).IsMarking o' D comp par ∧
        (∀ d, e ((wordCode w hf hw).componentOf d) = comp d) ∧
        IsWordLabelling (lineName [] T.layers) 0 w hf
          (fun c d => some (e ((wordCode w hf hw).componentOf (c, d)))) ∧
        ∀ i j, (wordCode w hf hw).linking o' (e.symm i) (e.symm j) = T.linkingNumber i j := by
    rintro _ _ _ rfl
    refine ⟨_, comp, par, e, hm, he, ?_, fun i j => ?_⟩
    · have h3 := h1.map (Option.map σ)
      have h4 : lineName [] T.layers = fun j a => (lineName [] T₀.layers j a).map σ := by
        funext j a
        rw [hT, lineName_relabel]
      rw [h4]
      convert h3 using 3
      exact congrArg some (congrArg e (e₁.symm_apply_apply _)).symm
    · obtain ⟨i, rfl⟩ := σ.surjective i
      obtain ⟨j, rfl⟩ := σ.surjective j
      rw [linkingNumber_relabel σ _ hT, ← h2]
      exact (congrArg₂ ((diagramCode T₀).linking _) (e.symm_apply_apply _)
        (e.symm_apply_apply _)).trans (hδ _ _)
  exact ⟨T, key _ _ _ hw⟩

end RefinedNotions
