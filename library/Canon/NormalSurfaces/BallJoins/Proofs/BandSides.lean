/-
The sphere round a strip closed up in a cap.
-/
import Canon.NormalSurfaces.BallJoins.Proofs.Crosscut
import Canon.NormalSurfaces.BallJoins.Proofs.Joins
import Canon.NormalSurfaces.BallJoins.Proofs.Blocks

/-!
# The sphere round an annulus of two discs

Two discs in a sphere that meet in two arcs of both rims make an annulus.  The rest of the sphere
is two discs, one on each of the circles made by the free arcs.

## Main results

* `NormalSurfaces.exists_annulus_sides`: the two discs.
-/

open Set Metric Topology BallCut

namespace NormalSurfaces

/-- One arc of each disc with an arc of the other bound a disc beside the band. -/
theorem exists_side_disc {X : Type*} [TopologicalSpace X] [T2Space X] {Z : Set X}
    (e : Z ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {P M G G' H₁ H₁' m₁ m₁' : Set X}
    (hP : IsBallPair (EuclideanSpace ℝ (Fin 2)) P (G ∪ G' ∪ H₁ ∪ H₁'))
    (hPrim : G ∪ G' ∪ H₁ ∪ H₁' ⊆ P) (hPZ : P ⊆ Z)
    (hM : IsBallPair (EuclideanSpace ℝ (Fin 2)) M (G ∪ G' ∪ m₁ ∪ m₁'))
    (hMrim : G ∪ G' ∪ m₁ ∪ m₁' ⊆ M) (hMZ : M ⊆ Z) (hPM : P ∩ M = G ∪ G') {H m : Set X}
    (hH : IsBallPair ℝ H (G ∪ G')) (hm : IsBallPair ℝ m (H ∩ (G ∪ G')))
    (hHr : H ⊆ G ∪ G' ∪ H₁ ∪ H₁') (hHP : H ⊆ P) (hmM : m ⊆ M) (hmr : m ⊆ G ∪ G' ∪ m₁ ∪ m₁')
    (hmG : H ∩ (G ∪ G') ⊆ m) (hmH : m ∩ (G ∪ G') ⊆ H) {x : X} (hxG : x ∈ G) (hx : x ∉ H ∪ m) :
    ∃ D D' : Set X, IsBallPair (EuclideanSpace ℝ (Fin 2)) D (H ∪ m) ∧
      IsBallPair (EuclideanSpace ℝ (Fin 2)) D' (H ∪ m) ∧ H ∪ m ⊆ D ∧ D ∪ D' = Z ∧
      D ∩ D' ⊆ H ∪ m ∧ D ∩ (P ∪ M) = H ∪ m := by
  have hHm : H ∩ m = H ∩ (G ∪ G') := subset_antisymm
    (fun y hy => ⟨hy.1, hPM.subset ⟨hHP hy.1, hmM hy.2⟩⟩) fun y hy => ⟨hy.1, hmG hy⟩
  obtain ⟨γ, hγ, hγi, hγr⟩ := exists_circle_of_arcs hH hm hHm
    (inter_eq_right.2 hmG)
  obtain ⟨A, A', hA, hA', hJA, hJA', hun, hint⟩ := exists_sides_of_circle e hγ hγi
    (hγr ▸ union_subset (hHP.trans hPZ) (hmM.trans hMZ))
  rw [hγr] at hA hA' hJA hJA' hint
  have hPc : IsPreconnected (P \ H) :=
    isPreconnected_diff_of_subset_rim hP hHr
  have hMc : IsPreconnected (M \ m) :=
    isPreconnected_diff_of_subset_rim hM hmr
  have hrest : (P ∪ M) \ (H ∪ m) = P \ H ∪ M \ m := by
    refine subset_antisymm (fun y hy => hy.1.imp (fun h' => ⟨h', fun hh => hy.2 (.inl hh)⟩)
      fun h' => ⟨h', fun hh => hy.2 (.inr hh)⟩) fun y hy => ?_
    rcases hy with ⟨hy, hn⟩ | ⟨hy, hn⟩
    · exact ⟨.inl hy, fun h' => h'.elim hn fun hh => hn (hmH ⟨hh, hPM.subset ⟨hy, hmM hh⟩⟩)⟩
    · exact ⟨.inr hy, fun h' => h'.elim (fun hh => hn (hmG ⟨hh, hPM.subset ⟨hHP hh, hy⟩⟩)) hn⟩
  have hN : IsPreconnected ((P ∪ M) \ (H ∪ m)) :=
    hrest ▸ hPc.union x ⟨hPrim (.inl (.inl (.inl hxG))), fun h' => hx (.inl h')⟩
      ⟨hMrim (.inl (.inl (.inl hxG))), fun h' => hx (.inr h')⟩ hMc
  have hJN : H ∪ m ⊆ P ∪ M := union_subset_union hHP hmM
  rcases subset_or_subset_of_sides hN hA.isClosed hA'.isClosed
    ((sdiff_subset.trans (union_subset hPZ hMZ)).trans hun.superset) hint
    (disjoint_left.2 fun y hy => hy.2) with ⟨-, hoff⟩ | ⟨-, hoff⟩
  · exact ⟨A', A, hA', hA, hJA', union_comm A' A ▸ hun, inter_comm A' A ▸ hint,
      subset_antisymm (fun y hy => by_contra fun hn => disjoint_left.1 hoff ⟨hy.2, hn⟩ hy.1)
        (subset_inter hJA' hJN)⟩
  · exact ⟨A, A', hA, hA', hJA, hun, hint,
      subset_antisymm (fun y hy => by_contra fun hn => disjoint_left.1 hoff ⟨hy.2, hn⟩ hy.1)
        (subset_inter hJA hJN)⟩

/-- Side discs of two disjoint circles, each avoiding the rest of the band, are disjoint. -/
theorem disjoint_of_sides {X : Type*} [TopologicalSpace X] [T2Space X]
    {D E E' Z N J J' C C' : Set X} (hD : IsBallPair (EuclideanSpace ℝ (Fin 2)) D C)
    (hE : IsBallPair (EuclideanSpace ℝ (Fin 2)) E C')
    (hE' : IsClosed E') (hDZ : D ⊆ Z) (hEun : E ∪ E' = Z) (hEI : E ∩ E' ⊆ J')
    (hd : Disjoint J J') (hJN' : J' ⊆ N) (hJD : J ⊆ D) (hDN : D ∩ N = J) (hEN : E ∩ N = J')
    (hne : J.Nonempty) : Disjoint D E := by
  have hoffJ : Disjoint D J' := disjoint_left.2 fun y hy hy' =>
    disjoint_left.1 hd (hDN.subset ⟨hy, hJN' hy'⟩) hy'
  rcases subset_or_subset_of_sides hD.isConnected.isPreconnected hE.isClosed hE'
    (hDZ.trans hEun.superset) hEI hoffJ with ⟨h, -⟩ | ⟨-, h⟩
  · obtain ⟨y, hy⟩ := hne
    exact absurd (hEN.subset ⟨h (hJD hy), (hDN.superset hy).2⟩) (disjoint_left.1 hd hy)
  · exact h

/-- **The complement of an annulus made of two discs.**  The discs `P` and `M` meet in the arcs `G`
and `G'`; their other arcs are `H`, `H'` on `P` and `m`, `m'` on `M`. -/
theorem exists_annulus_sides {X : Type*} [TopologicalSpace X] [T2Space X] {Z : Set X}
    (e : Z ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {P M G G' H H' m m' : Set X}
    (hP : IsBallPair (EuclideanSpace ℝ (Fin 2)) P (G ∪ G' ∪ H ∪ H'))
    (hPrim : G ∪ G' ∪ H ∪ H' ⊆ P) (hPZ : P ⊆ Z)
    (hM : IsBallPair (EuclideanSpace ℝ (Fin 2)) M (G ∪ G' ∪ m ∪ m'))
    (hMrim : G ∪ G' ∪ m ∪ m' ⊆ M) (hMZ : M ⊆ Z) (hPM : P ∩ M = G ∪ G')
    (hH : IsBallPair ℝ H (G ∪ G')) (hH' : IsBallPair ℝ H' (G ∪ G'))
    (hm : IsBallPair ℝ m (H ∩ (G ∪ G'))) (hm' : IsBallPair ℝ m' (H' ∩ (G ∪ G')))
    (hmG : H ∩ (G ∪ G') ⊆ m) (hmG' : H' ∩ (G ∪ G') ⊆ m')
    (hmH : m ∩ (G ∪ G') ⊆ H) (hmH' : m' ∩ (G ∪ G') ⊆ H')
    (hd : Disjoint (H ∪ m) (H' ∪ m')) (hfree : ∃ x ∈ G, x ∉ H ∪ m ∧ x ∉ H' ∪ m') :
    ∃ D E : Set X, IsBallPair (EuclideanSpace ℝ (Fin 2)) D (H ∪ m) ∧
      IsBallPair (EuclideanSpace ℝ (Fin 2)) E (H' ∪ m') ∧ H ∪ m ⊆ D ∧ H' ∪ m' ⊆ E ∧
      D ∪ E ∪ (P ∪ M) = Z ∧ Disjoint D E ∧ D ∩ (P ∪ M) = H ∪ m ∧ E ∩ (P ∪ M) = H' ∪ m' := by
  have hHP : H ⊆ P := fun x hx => hPrim (.inl (.inr hx))
  have hHP' : H' ⊆ P := fun x hx => hPrim (.inr hx)
  have hmM : m ⊆ M := fun x hx => hMrim (.inl (.inr hx))
  have hmM' : m' ⊆ M := fun x hx => hMrim (.inr hx)
  obtain ⟨x, hxG, hx, hx'⟩ := hfree
  obtain ⟨D, D', hD, hD', hJD, hDun, hDI, hDN⟩ := exists_side_disc e hP hPrim hPZ hM hMrim hMZ
    hPM hH hm (fun y hy => .inl (.inr hy)) hHP hmM (fun y hy => .inl (.inr hy)) hmG hmH hxG hx
  obtain ⟨E, E', hE, hE', hJE, hEun, hEI, hEN⟩ := exists_side_disc e hP hPrim hPZ hM hMrim hMZ
    hPM hH' hm' (fun y hy => .inr hy) hHP' hmM' (fun y hy => .inr hy) hmG' hmH' hxG hx'
  have hJN : H ∪ m ⊆ P ∪ M := union_subset_union hHP hmM
  have hJN' : H' ∪ m' ⊆ P ∪ M := union_subset_union hHP' hmM'
  have hDE : Disjoint D E := disjoint_of_sides hD hE hE'.isClosed (hDun ▸ subset_union_left)
    hEun hEI hd hJN' hJD hDN hEN (hH.isConnected.nonempty.mono subset_union_left)
  refine ⟨D, E, hD, hE, hJD, hJE, ?_, hDE, hDN, hEN⟩
  -- the four discs make a sphere
  have hDP : D ∩ P = H := subset_antisymm
    (fun y hy => (hDN.subset ⟨hy.1, .inl hy.2⟩).elim id fun h' =>
      hmH ⟨h', hPM.subset ⟨hy.2, hmM h'⟩⟩)
    (subset_inter (subset_union_left.trans hJD) hHP)
  have hQ₁ : IsBallPair (EuclideanSpace ℝ (Fin 2)) (D ∪ P) (m ∪ (G ∪ G' ∪ H')) := by
    refine isBallPair_congr_rim (isBallPair_disc_union hD hP hH hDP subset_union_left
      fun y hy => .inl (.inr hy)) ?_
    ext y
    constructor
    · rintro ⟨hy, hC, hn⟩
      refine ⟨hy, ?_⟩
      have hH0 : y ∈ H → y ∈ m ∪ (G ∪ G' ∪ H') := fun h' =>
        .inr (.inl (by_contra fun hn' => hn ⟨h', hn'⟩))
      rcases hC with ⟨-, h' | h'⟩ | ⟨-, ((h' | h') | h') | h'⟩
      exacts [hH0 h', .inl h', .inr (.inl (.inl h')), .inr (.inl (.inr h')), hH0 h',
        .inr (.inr h')]
    · rintro ⟨hy, hC⟩
      refine ⟨hy, ?_, fun hn => ?_⟩
      · rcases hC with h' | (h' | h') | h'
        exacts [.inl ⟨hJD (.inr h'), .inr h'⟩,
          .inr ⟨hPrim (.inl (.inl (.inl h'))), .inl (.inl (.inl h'))⟩,
          .inr ⟨hPrim (.inl (.inl (.inr h'))), .inl (.inl (.inr h'))⟩,
          .inr ⟨hPrim (.inr h'), .inr h'⟩]
      · rcases hC with h' | h' | h'
        exacts [hn.2 (hPM.subset ⟨hHP hn.1, hmM h'⟩), hn.2 h',
          disjoint_left.1 hd (.inl hn.1) (.inl h')]
  have hQ₁E : (D ∪ P) ∩ E = H' := by
    refine subset_antisymm ?_ fun y hy => ⟨.inr (hHP' hy), hJE (.inl hy)⟩
    rintro y ⟨hy | hy, hyE⟩
    · exact absurd hyE (disjoint_left.1 hDE hy)
    · exact (hEN.subset ⟨hyE, .inl hy⟩).elim id fun h' => hmH' ⟨h', hPM.subset ⟨hy, hmM' h'⟩⟩
  have hQ : IsBallPair (EuclideanSpace ℝ (Fin 2)) (D ∪ P ∪ E) (G ∪ G' ∪ m ∪ m') := by
    refine isBallPair_congr_rim (isBallPair_disc_union hQ₁ hE hH' hQ₁E
      (fun y hy => .inr (.inr hy)) subset_union_left) ?_
    ext y
    constructor
    · rintro ⟨hy, hC, hn⟩
      refine ⟨hy, ?_⟩
      have hH0 : y ∈ H' → y ∈ G ∪ G' ∪ m ∪ m' := fun h' =>
        .inl (.inl (by_contra fun hn' => hn ⟨h', hn'⟩))
      rcases hC with ⟨-, h' | h' | h'⟩ | ⟨-, h' | h'⟩
      exacts [.inl (.inr h'), .inl (.inl h'), hH0 h', hH0 h', .inr h']
    · rintro ⟨hy, hC⟩
      refine ⟨hy, ?_, fun hn => ?_⟩
      · rcases hC with ((h' | h') | h') | h'
        exacts [.inl ⟨.inr (hPrim (.inl (.inl (.inl h')))), .inr (.inl (.inl h'))⟩,
          .inl ⟨.inr (hPrim (.inl (.inl (.inr h')))), .inr (.inl (.inr h'))⟩,
          .inl ⟨.inl (hJD (.inr h')), .inl h'⟩, .inr ⟨hJE (.inr h'), .inr h'⟩]
      · rcases hC with (h' | h') | h'
        exacts [hn.2 h', disjoint_left.1 hd (.inr h') (.inl hn.1),
          hn.2 (hPM.subset ⟨hHP' hn.1, hmM' h'⟩)]
  have hQsub : G ∪ G' ∪ m ∪ m' ⊆ D ∪ P ∪ E := by
    rintro y ((hy | hy) | hy)
    · exact .inl (.inr (hPrim (.inl (.inl hy))))
    · exact .inl (.inl (hJD (.inr hy)))
    · exact .inr (hJE (.inr hy))
  have := union_eq_of_discs e hQ hM
    (by rw [inter_eq_right.2 hQsub, inter_eq_right.2 hMrim]) (fun y hy => ?_)
    (union_subset (union_subset (hDun ▸ subset_union_left) hPZ) (hEun ▸ subset_union_left)) hMZ
  · rw [← this]
    ac_rfl
  · rcases hy.1 with (h' | h') | h'
    · rcases hDN.subset ⟨h', .inr hy.2⟩ with h'' | h''
      exacts [.inl (.inl (hPM.subset ⟨hHP h'', hy.2⟩)), .inl (.inr h'')]
    · exact .inl (.inl (hPM.subset ⟨h', hy.2⟩))
    · rcases hEN.subset ⟨h', .inr hy.2⟩ with h'' | h''
      exacts [.inl (.inl (hPM.subset ⟨hHP' h'', hy.2⟩)), .inr h'']

end NormalSurfaces
