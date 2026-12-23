import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.KindPairMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.MorseStep

/-!
# Values over simple elementary columns are maps of generators

The value over a simple elementary column is, for every pair of cuts of it, the map of the column
given by a generator of the maps over the disc of the degree of the column and the change of the
signs: without a critical point an invertible map, with one a primitive map, generate where there
is a generator, which the descending tangle of an isotopy window or the discs between crossingless
tangles give.

## Main results

* `LinkCobordism.IsElementaryColumn.exists_eq_map_generator`;
* `LinkCobordism.IsElementaryColumn.exists_generator`.
-/

noncomputable section

open Set

namespace Canon.LinkCobordism

open CategoryTheory BarNatan

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {x : ℝ × ℝ} {r a b : ℝ} {d : ℤ}
  {X Y : DrawnDiagram}

/-- **A value over a simple elementary column is the map of a generator** of its degree. -/
theorem IsElementaryColumn.exists_eq_map_generator (h : T.IsElementaryColumn x r a b d)
    (hT : T.IsFine) (hE : T.HasSmallValues) (hL : T.ColumnsAbsorb)
    (hsimple : T.IsSimpleColumn x r a b)
    (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link)
    {ψ : X.undottedBracket ℤ ⟶ Y.undottedBracket ℤ} (hψ : T.HasValue a X b Y ψ)
    (K : T.ColumnCut x r a b X.drawing Y.drawing) :
    ∃ g : K.discBracket ⟶ K.discBracket', IsDegreeGenerator (d + K.signShift) g ∧ ψ = K.map g := by
  obtain ⟨f, hf, hmap⟩ := hψ.exists_windowKindMap (d := d) hT hE hL h.toIsColumn hX hY
    (fun p hp q hq hpc hqc => h.critical_unique hpc hp.2.2 hqc hq.2.2)
    (fun p hp hpc => by
      rcases h.kind with ⟨-, hI⟩ | ⟨-, hk⟩
      · exact absurd hpc (hI.regular p hp)
      · exact hk p hp hpc) K
  refine ⟨f, ?_, hmap⟩
  have hfill := K.isFilling K.discHole
  simp only [PictureRegion.ofDisc, PictureRegion.hole_mk, ColumnCut.discHole,
      Fin.append_left] at hfill
  let F : X.link.HoleFilling (.disc x r) (K.hole K.discHole) :=
    ⟨_, _, _, _, K.isPlanar _, hfill⟩
  rcases h.kind with ⟨rfl, hI⟩ | ⟨hM, hk⟩
  · have hinv : IsInvertibleMap K.signShift f := hf.1 hI.regular
    obtain ⟨u, rfl, hu⟩ := hinv.exists_homotopyEquiv
    rw [zero_add]
    exact (hI.isDegreeGenerator_id hX h.generic_start F).homotopyEquiv u hinv.isHomogeneous hu
  · obtain ⟨p, hp, hnd, -⟩ := hM.exists_critical
    obtain ⟨_, _, φ, hφ, hd⟩ :=
      hsimple.resolve_left (fun hreg => hreg p hp.1 hp.2.2 hnd.1) h hX hY K
    obtain ⟨_, _, g, hg⟩ := VirtualTangleDiagram.hasGenerator_of_isDiscs (K.isPlanar K.discHole)
      (K.isPlanar' K.discHole) φ hφ
    subst hd
    exact (hf.2 ⟨p, hp, hnd.1⟩).isDegreeGenerator hg

/-- The maps over the disc of a simple elementary column of its degree have a generator. -/
theorem IsElementaryColumn.exists_generator (h : T.IsElementaryColumn x r a b d)
    (hT : T.IsFine) (hE : T.HasSmallValues) (hL : T.ColumnsAbsorb)
    (hsimple : T.IsSimpleColumn x r a b)
    (hX : T.IsSliceAt a X.link) (hY : T.IsSliceAt b Y.link)
    (K : T.ColumnCut x r a b X.drawing Y.drawing) :
    ∃ g : K.discBracket ⟶ K.discBracket', IsDegreeGenerator (d + K.signShift) g :=
  let ⟨_, hφ⟩ := hE 1 0 one_pos a b X Y h.lt.le (fun _ => h.subset) hX hY
  let ⟨g, hg, _⟩ := h.exists_eq_map_generator hT hE hL hsimple hX hY
    (hφ.mono fun _ _ _ _ _ => trivial) K
  ⟨g, hg⟩

end Canon.LinkCobordism

end
