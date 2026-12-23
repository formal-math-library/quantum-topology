/-
Framed links whose diagrams are related by isotopies and moves, with the same Tait numbers, are
ambient isotopic.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.TaitInvariance
import Canon.Lemmas.Skein.MarkedReidemeister.IsotopyStep
import Canon.Lemmas.Skein.MarkedReidemeister.Reindex
import Canon.Lemmas.Skein.MarkedReidemeister.Unique
import Canon.Lemmas.Skein.MarkedReidemeister.DiscReplacement
import Canon.Lemmas.Skein.MarkedReidemeister.Kink.Main

/-!
# From isotopies and moves of the diagrams to an ambient isotopy

Let `p : M → F` be the projection of a smooth `I`-bundle with zero section, and let the marked
diagrams `D₁`, `D₂` on `F`, realised by the framed links `L₁`, `L₂`, be related by a sequence of
isotopies of `F` and moves `R̄₁`, `R̄₂`, `R̄₃`, corresponding components having the same Tait
number.  Then `L₁` and `L₂` are ambient isotopic
(`Diagram.MarkedDiagram.ambientIsotopic_of_moveEquivalentVia`).

The bands of `L₁` are carried along the sequence, as bands over the cores of a realisation of
the current diagram with any framing
(`Diagram.MarkedDiagram.exists_framedOver_of_moveEquivalentVia`): an isotopy of the surface
lifts (`Diagram.MarkedDiagram.exists_framedOver_of_isotopicVia`), and a move is made inside a
fibre chart over its disc (`Diagram.MarkedDiagram.exists_framedOver_of_isMove`).  At the end the
framing differs from the framing of a realisation of `D₂` by full twists, which are traded for
kinks of the diagram (`Diagram.MarkedDiagram.exists_kinked`); the Tait numbers of the kinked
diagram are those of `D₁` (`Diagram.MarkedDiagram.tait_eq_of_image_eq`), so there are no kinks,
and two realisations of one diagram are carried to each other up to the sides of their bands
(`Diagram.MarkedDiagram.exists_bandCarries_of_isRealizationBand`).
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Diagram.MarkedDiagram

open Skein Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace H' F] [IsManifold J ∞ F] {n n' : ℕ}

omit [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- Renumbering the bands and running some of them backwards does not change the union of the
bands. -/
theorem bandSet_flipParam_comp_equiv (b : Fin n' → ℝ × ℝ → M) (e : Fin n ≃ Fin n')
    (ε : Fin n → Bool) :
    Skein.bandSet (fun i (q : ℝ × ℝ) => b (e i) (PlaneDiagram.flipParam (ε i) q.1, q.2)) =
      Skein.bandSet b := by
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨e i, PlaneDiagram.flipParam (ε i) s, t, ht, rfl⟩
  · rintro ⟨j, s, t, ht, rfl⟩
    refine ⟨e.symm j, PlaneDiagram.flipParam (ε (e.symm j)) s, t, ht, ?_⟩
    show b (e (e.symm j)) (PlaneDiagram.flipParam (ε (e.symm j))
      (PlaneDiagram.flipParam (ε (e.symm j)) s), t) = b j (s, t)
    rw [e.apply_symm_apply, PlaneDiagram.flipParam_involutive]

/-- **Lifting a sequence of isotopies and moves.**  A family of bands framed over `D` is carried
by a diffeotopy of `M` to a family framed over the last diagram of a sequence of isotopies and
moves, renumbered along the correspondence of components and with some components reversed. -/
theorem exists_framedOver_of_moveEquivalentVia (hE : Module.finrank ℝ E = 3)
    (hE' : Module.finrank ℝ E' = 2) (o : Manifold.Orientation I M) {p : M → F} {sec : F → M}
    (hps : Manifold.IsIBundleWithZeroSection I J p sec)
    {D : MarkedDiagram J F n} {D' : MarkedDiagram J F n'} {e : Fin n ≃ Fin n'}
    (h : D.MoveEquivalentVia e D') {g : Fin n → ℝ × ℝ → M} (hg : FramedOver D o p g) :
    ∃ (ε : Fin n → Bool) (g' : Fin n → ℝ × ℝ → M),
      FramedOver ((D'.reindex e).reorient ε) o p g' ∧ BandCarries I g g' := by
  have move : ∀ {m : ℕ} {e : Fin n ≃ Fin m} {X Y : MarkedDiagram J F m},
      (X.IsMove1 Y ∨ X.IsMove2 Y ∨ X.IsMove3 Y) →
      (∃ (ε : Fin n → Bool) (g' : Fin n → ℝ × ℝ → M),
        FramedOver ((X.reindex e).reorient ε) o p g' ∧ BandCarries I g g') →
      ∃ (ε : Fin n → Bool) (g' : Fin n → ℝ × ℝ → M),
        FramedOver ((Y.reindex e).reorient ε) o p g' ∧ BandCarries I g g' := by
    rintro m e X Y hXY ⟨ε, gX, hgX, hc⟩
    -- number the bands back and reverse the reversed ones again: a family framed over `X`
    have hX := framedOver_reorient_reindex o hgX e.symm fun j => ε (e.symm j)
    rw [reorient_reindex_symm_reorient_reindex] at hX
    obtain ⟨gY, hgY, hc'⟩ := exists_framedOver_of_isMove hE hE' o hps hXY hX
    refine ⟨ε, _, framedOver_reorient_reindex o hgY e ε, hc.trans ?_⟩
    have h2 := hc'.comp_equiv_flipParam e ε
    have h3 : (fun (i : Fin n) (q : ℝ × ℝ) => gX (e.symm (e i))
        (PlaneDiagram.flipParam (ε (e.symm (e i))) (PlaneDiagram.flipParam (ε i) q.1), q.2)) =
        gX := by
      funext i q
      rw [e.symm_apply_apply, PlaneDiagram.flipParam_involutive]
    rwa [h3] at h2
  induction h with
  | refl =>
    refine ⟨fun _ => false, g, ?_, BandCarries.refl g⟩
    rwa [reindex_refl', reorient_false']
  | @isotopy m m' e e' X Y _ hiso ih =>
    obtain ⟨ε, gX, hgX, hc⟩ := ih
    obtain ⟨ε', g', hg', hc'⟩ := exists_framedOver_of_isotopicVia hE hE' o hps
      (((isotopicVia_reindex' X e).trans' hiso).of_reorient ε) hgX
    exact ⟨ε', g', hg', hc.trans hc'⟩
  | move1 _ hm ih => exact move (Or.inl hm) ih
  | move2 _ hm ih => exact move (Or.inr (Or.inl hm)) ih
  | move3 _ hm ih => exact move (Or.inr (Or.inr hm)) ih

/-- **Equivalent diagrams have ambient isotopic framed links.**  Let `p : M → F` be the
projection of a smooth `I`-bundle with zero section from an oriented three-manifold to a
surface.  If the framed links `L₁`, `L₂` realise the marked diagrams `D₁`, `D₂`, a sequence of
isotopies and moves carries `D₁` to `D₂`, and corresponding components have the same Tait
number, then `L₁` and `L₂` are ambient isotopic. -/
theorem ambientIsotopic_of_moveEquivalentVia (hE : Module.finrank ℝ E = 3)
    (hE' : Module.finrank ℝ E' = 2) (o : Manifold.Orientation I M) {p : M → F} {sec : F → M}
    (hps : Manifold.IsIBundleWithZeroSection I J p sec)
    {D₁ : MarkedDiagram J F n} {D₂ : MarkedDiagram J F n'} {L₁ L₂ : Set M}
    (h₁ : D₁.IsRealization o p L₁) (h₂ : D₂.IsRealization o p L₂) {e : Fin n ≃ Fin n'}
    (hm : D₁.MoveEquivalentVia e D₂) (ht : ∀ i, D₁.tait i = D₂.tait (e i)) :
    Skein.AmbientIsotopic I L₁ L₂ := by
  obtain ⟨-, b₁, hb₁, rfl⟩ := isRealization_iff.1 h₁
  obtain ⟨-, b₂, hb₂, rfl⟩ := isRealization_iff.1 h₂
  -- the bands of the first diagram, carried along the sequence
  obtain ⟨ε, g', ⟨hg', b', hb', hcore, htype⟩, hc⟩ :=
    exists_framedOver_of_moveEquivalentVia hE hE' o hps hm hb₁.framedOver
  -- their framing differs from a realisation of the last diagram by kinks
  obtain ⟨κ, hκ, D', b'', hb'', hc'', htait⟩ := exists_kinked hE hE' o hps hg' hb' hcore htype
  -- the Tait numbers count the kinks, so there are none
  obtain ⟨Φ, hΦ1, hΦ0, -, hΦ⟩ := hc.trans hc''
  have hκ0 : ∀ i, κ i = 0 := fun i => by
    have h : D₁.tait i = D'.tait i :=
      tait_eq_of_image_eq hE hE' o hps hb₁ hb'' Φ hΦ1 hΦ0 (i := i) (i' := i) (by
        unfold Skein.band
        rw [Set.image_image]
        refine Set.image_congr fun q hq => ?_
        exact congrArg Prod.snd (hΦ (i, q) hq.2))
    have h2 := htait i
    rw [tait_reorient', tait_reindex'] at h2
    have h3 := ht i
    omega
  -- two realisations of the last diagram, renumbered and reversed
  obtain ⟨σ, hσ, hEU⟩ :=
    exists_bandCarries_of_isRealizationBand hE hE' o hps hb' (hb₂.reorient_reindex e ε)
  have hset : bandSet (fun i (q : ℝ × ℝ) =>
      b₂ (e i) (PlaneDiagram.flipParam (ε i) q.1, σ i * q.2)) = bandSet b₂ :=
    (Skein.bandSet_flip (fun i (q : ℝ × ℝ) => b₂ (e i) (PlaneDiagram.flipParam (ε i) q.1, q.2))
      hσ).trans (bandSet_flipParam_comp_equiv b₂ e ε)
  have hfin : Skein.AmbientIsotopic I (bandSet b₁) (bandSet fun i (q : ℝ × ℝ) =>
      b₂ (e i) (PlaneDiagram.flipParam (ε i) q.1, σ i * q.2)) :=
    ((hc.trans (hκ hκ0)).trans hEU).ambientIsotopic
  rwa [hset] at hfin

end Diagram.MarkedDiagram
