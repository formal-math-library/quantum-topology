import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.InnerRefinement

/-!
# A column inside the disc of a column cut

Over the disc of a column the tangles at the times of two sections are cut along one arc diagram
into the tangle over the disc of a smaller column inside and crossings beside it, by places that a
motion of the smaller column keeping the larger disc carries from one time to the other. So the
map of the smaller column is the map of the sections given by its map in that cut.

## Main results

* `LinkCobordism.ColumnCut.Section.exists_innerCut`.
-/

noncomputable section

open Set Function

namespace Canon

namespace LinkCobordism.ColumnCut.Section

open CategoryTheory BarNatan LinkHomology

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c c' : ℝ × ℝ} {r r' a b s t : ℝ}
  {X Y W W' : DrawnDiagram} {K : T.ColumnCut c r a b X.drawing Y.drawing}

/-- **A column inside**: its map is the map of the sections given by a cut over the disc. -/
theorem exists_innerCut (S : K.Section s W) (S' : K.Section t W') (hcol : T.IsColumn c r a b)
    (hX : T.IsSliceAt a X.link) (hcol' : T.IsColumn c' r' s t)
    (hin : roundDisc c' r' ⊆ openRoundDisc c r)
    (K' : T.ColumnCut c' r' s t W.drawing W'.drawing) :
    ∃ (m : ℕ) (ρ : Fin (m + 1) → Fin (1 + K'.numOutside))
      (E : ArcCode (fun i => K'.numEnds (ρ i)) (K.numEnds K.discHole))
      (cE : BarNatan.Cut E (fun i => K'.tangle (ρ i)) (S.tangle K.discHole))
      (cE' : BarNatan.Cut E (fun i => K'.tangle' (ρ i)) (S'.tangle K.discHole)),
      ρ 0 = K'.discHole ∧ (∀ i, i ≠ 0 → K'.tangle (ρ i) = K'.tangle' (ρ i)) ∧
        E.IsDirected (fun i => (K'.tangle (ρ i)).isInward) (S.tangle K.discHole).isInward ∧
        (∀ g : K'.discBracket ⟶ K'.discBracket',
          ∃ f : (K'.tangle (ρ 0)).bracket ℤ (K'.isPlanar _) ⟶
              (K'.tangle' (ρ 0)).bracket ℤ (K'.isPlanar' _),
            HEq f g ∧ (∀ e, IsDegreeGenerator e g → IsDegreeGenerator e f) ∧ K'.map g = S.map S'
              (cE.map cE' (S.isPlanar _) (S'.isPlanar _)
                (slotFamily (hT := fun i => K'.isPlanar (ρ i))
                  (hT' := fun i => K'.isPlanar' (ρ i)) 0 f))) ∧
        ∃ (M : T.ColumnMotion c' r' (0, 0) K.largeRadius s t)
          (C : W.link.HoleCut S.discFilling E (fun j => K'.region.hole (ρ j))
            (fun j => K'.hole (ρ j)) fun j => K'.placedFilling (ρ j))
          (C' : W'.link.HoleCut S'.discFilling E
            (fun j => (K'.region.hole (ρ j)).map K'.motion.planeMap)
            (fun j x => Prod.map K'.motion.spaceMap id (K'.hole (ρ j) x))
            fun j => K'.placedFilling' (ρ j)),
          C.cut = cE ∧ C'.cut = cE' ∧ (∀ j, j ≠ 0 → ρ j ≠ K'.discHole) ∧
            (∀ u x, (M.planeFlow u x).1 ∈ roundDisc c r ↔ x.1 ∈ roundDisc c r) ∧
            (∀ q, C'.circle q = M.spaceMap '' C.circle q) ∧
            ∀ z, (K'.region.hole z).map K'.motion.planeMap =
              (K'.region.hole z).map M.planeMap := by
  obtain ⟨n, ξ, E, hbij, cE, cF, cC, cD, R, hroot, hinj, hinj₀, hI, hI', hA, hA', hdir,
    hheq, M, C, C', hC, hC', hplaces⟩ :=
    S.exists_innerRefinement S' hcol hX hcol' hin K'
  have hsame : ∀ i, i ≠ K.discHole → ∀ j, K'.tangle (ξ i j) = K'.tangle' (ξ i j) := fun i hi j =>
    (K'.unchanged_crossing (hinj i hi j)).1
  refine ⟨n K.discHole, ξ K.discHole, E K.discHole, cE _, cF _, hroot,
    fun j hj => (K'.unchanged_crossing (hinj₀ j hj)).1, hdir _, fun g => ?_,
    M, C, C', hC, hC', hinj₀, hplaces⟩
  let F := slotFamily (hT := K'.isPlanar) (hT' := K'.isPlanar') K'.discHole g
  refine ⟨F (ξ K.discHole 0), ?_, fun e he => ?_, ?_⟩
  · have hF : ∀ z, z = K'.discHole → HEq (F z) g := by
      rintro z rfl
      exact heq_of_eq (slotFamily_self _ g)
    exact hF _ hroot
  · show IsDegreeGenerator e (F (ξ K.discHole 0))
    have hF : ∀ z, z = K'.discHole → IsDegreeGenerator e (F z) := by
      rintro z rfl
      simpa only [F, slotFamily_self] using he
    exact hF _ hroot
  have hbig := hA.toKobUpToSign_map_slot hA' S.isPlanar S'.isPlanar
    W.drawing.isPlanar_ofLinkDiagram W'.drawing.isPlanar_ofLinkDiagram (i₀ := K.discHole)
    (fun i hi => S.tangle_eq S' hi) (fun i hi => funext (hsame i hi)) hheq
    (fun i j => F (ξ i j)) fun i hi => funext fun j => by
      rw [show F (ξ i j) = _ from slotFamily_of_ne (hinj i hi j) g]
      rfl
  refine Eq.trans ?_ (hbig.trans ?_)
  · exact toKobUpToSign_map_eq ((hI.map_eq_or_eq_neg hI' (hT := K'.isPlanar)
      (hT' := K'.isPlanar') W.drawing.isPlanar_ofLinkDiagram W'.drawing.isPlanar_ofLinkDiagram
      (slotFamily K'.discHole g)).imp (fun e => ⟨Homotopy.ofEq e⟩) fun e => ⟨Homotopy.ofEq e⟩)
  · refine congrArg (toKobUpToSign ℤ).map (congrArg _ (congrArg (slotFamily _)
      (congrArg ((cE _).map (cF _) _ _) (funext fun j => ?_))))
    rcases eq_or_ne j 0 with rfl | hj
    · exact (slotFamily_self (hT := fun i => K'.isPlanar (ξ K.discHole i))
        (hT' := fun i => K'.isPlanar' (ξ K.discHole i)) 0 _).symm
    · have hne := hinj₀ j hj
      rw [slotFamily_of_ne hj, show F (ξ K.discHole j) = _ from slotFamily_of_ne hne g]
      rfl

end LinkCobordism.ColumnCut.Section

end Canon

end
