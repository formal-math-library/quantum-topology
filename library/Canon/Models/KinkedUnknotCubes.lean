import Canon.Topology.Knot.Khovanov.Basic
import Canon.Models.KinkedUnknotResolutions
import Canon.Lemmas.Khovanov.KinkCube

/-!
# The Khovanov cubes of the two kinked unknots

The circle with one curl: one circle splits into two, or two merge into one, by the sign.
-/

namespace KinkedUnknotModel

open Set Khovanov

/-- Each of the two smoothings of a kink is a smoothing in the disc, and the picture off it. -/
theorem exists_smoothing (c : ℝ) (hc : c ≠ 0) (b : Bool) :
    ∃ C, (kinkDiagram c hc).IsSmoothingAt (0, 0) b kinkDisc C ∧
      C \ interior kinkDisc = (kinkDiagram c hc).image \ interior kinkDisc := by
  obtain ⟨C₀, hsub, hS, hrim, hbd⟩ : ∃ C₀, C₀ ⊆ kinkDisc ∧
      (kinkDiagram c hc).IsSmoothingAt (0, 0) b kinkDisc C₀ ∧
      (kinkDiagram c hc).image ∩ frontier kinkDisc ⊆ C₀ ∧
      C₀ \ interior kinkDisc ⊆ (kinkDiagram c hc).image := by
    rcases hc.lt_or_gt with h | h
    · exact kinkDiagram_isSmoothingAt_of_neg h b
    · exact kinkDiagram_isSmoothingAt_of_pos h b
  have hKc : IsClosed kinkDisc := isClosed_le (by fun_prop) continuous_const
  refine ⟨((kinkDiagram c hc).image \ interior kinkDisc) ∪ C₀, ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, i, p, j, q, hx, y, z, γ, hγ, hd, hCK, rest⟩ := hS
    refine ⟨h1, h2, h3, h4, h5, i, p, j, q, hx, y, z, γ, hγ, hd, ?_, rest⟩
    rw [← hCK, inter_eq_left.2 hsub]
    ext P
    constructor
    · rintro ⟨⟨hP, hPi⟩ | hP, hPK⟩
      · exact hrim ⟨hP, hKc.frontier_eq ▸ ⟨hPK, hPi⟩⟩
      · exact hP
    · exact fun hP => ⟨Or.inr hP, hsub hP⟩
  · ext P
    constructor
    · rintro ⟨hP | hP, hPi⟩
      · exact hP
      · exact ⟨hbd ⟨hP, hPi⟩, hPi⟩
    · exact fun hP => ⟨Or.inl hP, hP.2⟩

/-- **The cube of a kink.**  The kink with height factor `c` has a Khovanov cube; the vertex `J`
has one circle when its smoothing and the sign of the crossing agree, and two otherwise. -/
theorem exists_khovanovCube_kinkDiagram (R : Type) [CommRing R] (c : ℝ) (hc : c ≠ 0) :
    ∃ K : (kinkDiagram c hc).KhovanovCube R, ∀ J x, Nat.card (ConnectedComponents (K.cube.res J)) =
      if (if J x then (1 : SignType) else -1) * -SignType.sign c = 1 then 1 else 2 := by
  choose C hC hCoff using exists_smoothing c hc
  have hX : ∀ x : (kinkDiagram c hc).crossingFinset, x.1 = ((0 : ℝ), (0 : ℝ)) := fun x => by
    have h : x.1 ∈ (kinkDiagram c hc).crossings := (Set.Finite.mem_toFinset _).1 x.2
    rw [kinkDiagram_crossings] at h
    exact h
  have : Subsingleton (kinkDiagram c hc).crossingFinset :=
    ⟨fun x y => Subtype.ext ((hX x).trans (hX y).symm)⟩
  obtain ⟨x₀⟩ : Nonempty (kinkDiagram c hc).crossingFinset :=
    ⟨⟨(0, 0), (Set.Finite.mem_toFinset _).2 (by rw [kinkDiagram_crossings]; rfl)⟩⟩
  have hn : ∀ b, Nat.card (ConnectedComponents (C b)) =
      if (if b then (1 : SignType) else -1) * -SignType.sign c = 1 then 1 else 2 := fun b =>
    ncomp_of_isSmoothingAt (hC b) (hCoff b)
  obtain ⟨K, hK⟩ := KinkCube.exists_khovanovCube_of_smoothings R x₀
    (fun b => (hX x₀).symm ▸ hC b) hCoff (by
      rcases hc.lt_or_gt with h | h
      · exact Or.inr ⟨by simp [hn, sign_neg h], by simp [hn, sign_neg h]⟩
      · exact Or.inl ⟨by simp [hn, sign_pos h], by simp [hn, sign_pos h]⟩)
  refine ⟨K, fun J x => ?_⟩
  rw [hK J, hn, Subsingleton.elim x x₀]

/-- The negative kink has a Khovanov cube whose edge splits one circle into two. -/
theorem exists_khovanovCube_negKink (R : Type) [CommRing R] :
    ∃ K : negKink.KhovanovCube R,
      (∀ J, (∀ x, J x = false) → Nat.card (ConnectedComponents (K.cube.res J)) = 1) ∧
        ∀ J, (∀ x, J x = true) → Nat.card (ConnectedComponents (K.cube.res J)) = 2 := by
  obtain ⟨K, hK⟩ := exists_khovanovCube_kinkDiagram R 1 one_ne_zero
  have x : negKink.crossingFinset :=
    ⟨(0, 0), (Set.Finite.mem_toFinset _).2 (by rw [negKink, kinkDiagram_crossings]; rfl)⟩
  refine ⟨K, fun J hJ => ?_, fun J hJ => ?_⟩ <;> rw [hK J x, hJ x] <;> simp

/-- The positive kink has a Khovanov cube whose edge merges two circles into one. -/
theorem exists_khovanovCube_posKink (R : Type) [CommRing R] :
    ∃ K : posKink.KhovanovCube R,
      (∀ J, (∀ x, J x = false) → Nat.card (ConnectedComponents (K.cube.res J)) = 2) ∧
        ∀ J, (∀ x, J x = true) → Nat.card (ConnectedComponents (K.cube.res J)) = 1 := by
  obtain ⟨K, hK⟩ := exists_khovanovCube_kinkDiagram R (-1) (by norm_num)
  have x : posKink.crossingFinset :=
    ⟨(0, 0), (Set.Finite.mem_toFinset _).2 (by rw [posKink, kinkDiagram_crossings]; rfl)⟩
  refine ⟨K, fun J hJ => ?_, fun J hJ => ?_⟩ <;> rw [hK J x, hJ x] <;> simp

end KinkedUnknotModel
