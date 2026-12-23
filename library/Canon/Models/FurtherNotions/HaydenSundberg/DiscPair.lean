/-
The two discs of Hayden and Sundberg, built from their band moves.
-/
import Canon.Knot.Movie.Sanity
import Canon.Lemmas.Knot.BallSurfaceChart
import Canon.Lemmas.FurtherNotions.HaydenSundberg.BandLink
import Canon.Lemmas.FurtherNotions.HaydenSundberg.Deaths
import Canon.Lemmas.FurtherNotions.HaydenSundberg.IsotopyMovie
import Canon.Lemmas.FurtherNotions.HaydenSundberg.KnotSaddles

/-!
# The discs of Hayden and Sundberg

On one drawing of the knot each band is a saddle to an unlink, an isotopy carries this unlink to
two round circles, and these die one after the other.  The two discs differ halfway.

## Main results

* `FurtherNotions.HaydenSundberg.exists_isBandDisc`: the disc of a band move.
* `FurtherNotions.HaydenSundberg.exists_isDiscPair`: the two discs, which are different.
-/

open Diagram Knot Knot.HaydenSundberg Set Metric

open scoped Manifold

noncomputable section

namespace FurtherNotions.HaydenSundberg

/-- The link after a band move is capped off. -/
theorem exists_isCappingMovie_bandCode (i : Fin 2) (G : Frame (bandCode i)) :
    ∃ (Z : Frame emptyCode) (J : List (Σ Y : Σ P : PD, P.Orientation, Frame Y))
      (m : Knot.Movie (bandCode i) emptyCode) (S : LinkCobordism G.link Z.link),
      IsCappingMovie m ∧ m.Represents G J Z S := by
  let X : Σ P : PD, P.Orientation := ⟨{ emptyCode.1 with loops := 2 },
    { emptyCode.2 with loopDir := fun _ => true }⟩
  obtain ⟨H, Z, J, m, S, hm, hr⟩ := exists_isCappingMovie (X := X) rfl rfl
  obtain ⟨L, e, hL, he⟩ := exists_isotopicB_of_loops_eq_two i G (X := X) rfl rfl H
  obtain ⟨J', m', S', hm', hr'⟩ := exists_isCappingMovie_of_isotopicB G H hL e he
  obtain ⟨J'', hr''⟩ := hr'.exists_comp hr
  exact ⟨Z, J'', _, _, FurtherProofs.DiscPair.isCappingMovie_comp hm' m hm, hr''⟩

/-- **The disc of a band move**, with the link after the saddle halfway. -/
theorem exists_isBandDisc {i : Fin 2} {F : Frame knotCode} {G : Frame (bandCode i)}
    {E : LinkCobordism F.link G.link} (hE : IsSaddleStep F G E (bandStep i)) :
    ∃ D, IsBandDisc i F D ∧ ∀ x, slabToBall (x, 1 / 2) ∈ D ↔ x ∈ G.link.carrier := by
  obtain ⟨Z, J, m, S, hm, hr⟩ := exists_isCappingMovie_bandCode i G
  have hE' : (bandStep i).IsRealizedBy F G E := hE
  obtain ⟨J', h⟩ := (Movie.represents_single_of_isShownBy hE'.isShownBy).exists_comp hr
  have hZ : Z.n = 0 := (isotopicB_unlink_of_numCrossings_eq_zero rfl Z).1
  obtain ⟨C, hC⟩ := FarFloer.HaydenSundberg.exists_cobordism_reindexed (E.stack S) (Equiv.refl _)
    (fun _ _ => rfl) (K₁ := Knot.unlink 0) (finCongr hZ.symm) fun j => j.elim0
  refine ⟨C.orientedBallSurface.carrier, ⟨Z, J', m, _, _, C, hm, h, hC, rfl⟩, fun x => ?_⟩
  have hhalf : ((x, (1 / 2 : ℝ)) : EuclideanSpace ℝ (Fin 3) × ℝ) ∈ (E.stack S).carrier ↔
      x ∈ G.link.carrier := by
    obtain ⟨ε, hε, htop⟩ := E.top'
    rw [← (htop 1 (by linarith)).1 x]
    have := (isPieceOn_stack_left E S (1 / 2) (mem_Iic.2 le_rfl) x).1
    norm_num at this
    exact this
  rw [← hhalf, ← hC]
  constructor
  · rintro ⟨p, ⟨hp, h0, h1⟩, hpx⟩
    rwa [← injOn_slabToBall (show p.2 < 2 by linarith) (show (1 / 2 : ℝ) < 2 by norm_num) hpx]
  · exact fun hx => ⟨_, ⟨hx, by norm_num, by norm_num⟩, rfl⟩

/-- A knot of space as a knot of the sphere, its number of components being one. -/
theorem exists_link_sphere {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (h : n = 1) :
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      K.carrier = stereoInv '' L.carrier := by
  subst h
  exact ⟨L.toSphere, L.carrier_toSphere⟩

/-- **The two discs exist on one drawing of the knot, and they are different**: halfway each is the
link after its band move, and these two links differ. -/
theorem exists_isDiscPair :
    ∃ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (F : Frame knotCode)
      (G : ∀ i, Frame (bandCode i)) (D : Fin 2 → Set (EuclideanSpace ℝ (Fin 4))),
      K.carrier = stereoInv '' F.link.carrier ∧ IsDiscPair K (D 0) (D 1) ∧ D 0 ≠ D 1 ∧
        ∀ i, IsBandDisc i F (D i) ∧ ∀ x, slabToBall (x, 1 / 2) ∈ D i ↔ x ∈ (G i).link.carrier := by
  obtain ⟨F, G, E, hF, hE, hne⟩ := exists_saddles
  choose D hD h using fun i => exists_isBandDisc (hE i)
  obtain ⟨K, hK⟩ := exists_link_sphere F.link hF
  exact ⟨K, F, G, D, hK, ⟨F, hK, hD 0, hD 1⟩,
    fun he => hne (Set.ext fun x => (h 0 x).symm.trans (he ▸ h 1 x)), fun i => ⟨hD i, h i⟩⟩

end FurtherNotions.HaydenSundberg

end
