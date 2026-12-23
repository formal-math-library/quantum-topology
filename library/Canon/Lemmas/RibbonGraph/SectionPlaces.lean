/-
The section at a straight level.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.PlaceBoundary
import Canon.Lemmas.RibbonGraph.Surface.Slicing.LevelFigure

/-!
# The section at a straight level

At a height at which a diagram lies in the plane of the centres the section consists of its
crossings with the level, listed along the line.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open DefectTQFT.FRS
open scoped Topology Manifold

noncomputable section

universe v u

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- **The section at a straight level** of a diagram which there lies in the plane of the centres,
framed towards the viewer, consists of the crossings listed along the line. -/
theorem exists_isSection_places {D : Diagram A B} {t : ℝ}
    (hin : ∀ r s, (D.strand r s).2.2 = t →
      (D.strand r s).1 = 1 / 2 ∧ D.framing r s = (1, 0, 0))
    (ht : t ∈ Ioo (0 : ℝ) 1) (h : D.toSurface.IsStraightLevel t) {n : ℕ}
    (r : Fin n → Fin D.graph.ribbons) (s : Fin n → ℝ) (a : Fin n → ℝ) (ε : Fin n → Bool)
    (hs : ∀ i, s i ∈ Icc (0 : ℝ) 1 ∧ (D.strand (r i) (s i)).2 = (a i, t))
    (hall : ∀ r', ∀ u ∈ Icc (0 : ℝ) 1, (D.strand r' u).2.2 = t → ∃ i, r' = r i ∧ u = s i)
    (hε : ∀ i, ε i = if 0 < deriv (fun u => (D.strand (r i) u).2.2) (s i) then D.graph.dir (r i)
      else !D.graph.dir (r i))
    (ha : StrictMono a) :
    ∃ ha' : ∀ i, a i ∈ Ioo (0 : ℝ) 1,
      (placeBoundary ha.injective ha' (fun i => D.colouring.ribbon (r i)) ε).toSurface.IsSection
        D.toSurface.figure t := by
  have ha' : ∀ i, a i ∈ Ioo (0 : ℝ) 1 := fun i => by
    obtain ⟨hsi, hp⟩ := hs i
    have hm := D.strand_mem_openCube (r i) (s i) hsi fun e he hse => by
      obtain ⟨top, b, -, -, -, hv, -⟩ := D.free_end _ he
      rw [hse, hv] at hp
      have h2 := congrArg Prod.snd hp
      cases top <;> simp [level] at h2 <;> linarith [ht.1, ht.2]
    have h2 := hm.1.2
    rwa [congrArg Prod.fst hp] at h2
  refine ⟨ha', ?_⟩
  have hcross : ∀ i, D.toSurface.crossingPoint (r i) (s i) =
      (⟨((1 / 2 : ℝ), a i), ((1 : ℝ), (0 : ℝ))⟩, D.colouring.ribbon (r i), ε i) := fun i => by
    have h1 : (D.toSurface.strand (r i) (s i)).1 = ((1 / 2 : ℝ), a i) :=
      Prod.ext (hin _ _ (congrArg Prod.snd (hs i).2)).1 (congrArg Prod.fst (hs i).2)
    have h2 : (((D.toSurface.framing (r i) (s i)).1, (D.toSurface.framing (r i) (s i)).2.1) :
        ℝ × ℝ) = (1, 0) := by
      show ((D.framing (r i) (s i)).1, (D.framing (r i) (s i)).2.1) = _
      rw [(hin _ _ (congrArg Prod.snd (hs i).2)).2]
    show ((⟨(D.toSurface.strand (r i) (s i)).1, ((D.toSurface.framing (r i) (s i)).1,
      (D.toSurface.framing (r i) (s i)).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)),
        D.toSurface.colouring.ribbon (r i), _) = _
    rw [h1, h2, hε i]
    rfl
  have hpts : (D.toSurface.levelBoundary h).pts =
      (placeBoundary ha.injective ha' (fun i => D.colouring.ribbon (r i)) ε).toSurface.pts := by
    ext x
    constructor
    · rintro ⟨r', u, hu, hut, rfl⟩
      obtain ⟨i, rfl, rfl⟩ := hall r' u hu hut
      exact ⟨_, ⟨i, rfl⟩, (hcross i).symm⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨r i, s i, (hs i).1, congrArg Prod.snd (hs i).2, (hcross i).symm⟩
  obtain ⟨η, hη, h0, h1, hz, -⟩ := h.exists_window ht
  have hseg : ∀ I : Set ℝ, ((D.toSurface.levelBoundary h).segments I).1 =
      ((placeBoundary ha.injective ha' (fun i => D.colouring.ribbon (r i)) ε).toSurface.segments
        I).1 := fun I => by
    simp only [SurfaceBoundary.segments, hpts]
  show {z | z ∈ D.toSurface.figure.1 ∧ z.1.2 = t} = _
  ext z
  rw [← hseg, mem_ofPred_eq,
    SurfaceBoundary.mem_segments_iff _ (J := Icc (t - η) (t + η)) (singleton_subset_iff.2
      ⟨by linarith, by linarith⟩), mem_singleton_iff]
  exact and_congr_left fun hzt => hz z (by rw [hzt]; constructor <;> linarith)

end RibbonGraphB.Diagram

end
