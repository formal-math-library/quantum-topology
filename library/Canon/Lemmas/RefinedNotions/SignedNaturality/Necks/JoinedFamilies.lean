/-
Framed tori of families with one more circle.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.AbsoluteSigns.CrossingFamilies
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateFrames.JoinedFrames
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.SplitGauge

/-!
# Families with one more circle

Crossing families of circles of one surface and one circle of another surface for each of them are
carried to families of a third surface, and a map `Φ` of the symmetric products carries the tori to
the tori.  Where its derivative is complex linear it carries the velocities to the velocities.  So
the rigid frames of the families and of the new circles together are rigid frames of the images, and
they are the frames that the derivative of `Φ` makes.

## Main definitions

* `RefinedNotions.SignedNecks.AreJoined`: the families and their images.
* `RefinedNotions.SignedNecks.AreJoined.frame`, `RefinedNotions.SignedNecks.AreJoined.triple`: rigid
  frames of the images.

## Main results

* `RefinedNotions.SignedNecks.torusVector_join`: the velocities.
* `RefinedNotions.SignedNecks.AreJoined.isSplitFrame`: the frames are those that the derivative makes.
-/

open Set Filter HeegaardFloer HeegaardFloer.ClassMaslov HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Orientation FloerAnalysis.IndexBridge FarFloer.Signs
open RefinedNotions.SignedNaturality
open Supplements.ContactIndependence (withAngle)
open scoped Manifold ContDiff Topology

noncomputable section

namespace RefinedNotions.SignedNecks

variable {S E S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace E] [ChartedSpace ℂ E] [RiemannSurface E] [Nonempty E]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {d n : ℕ} {Φ : SymmetricProductSpace S d × SymmetricProductSpace E 1 →
    SymmetricProductSpace S' (d + 1)}

section Velocities

variable {c : Fin d → Circle → S} {δ : Fin 1 → Circle → E} {c' : Fin (d + 1) → Circle → S'}
  (hc : IsCurveFamily c) (hδ : IsCurveFamily δ) (hc' : IsCurveFamily c')
  (hΦ : ∀ (σ : Fin d → Circle) (τ : Fin 1 → Circle), Φ (SymmetricProductSpace.mk fun k => c k (σ k),
    SymmetricProductSpace.mk fun k => δ k (τ k)) =
      SymmetricProductSpace.mk fun k => c' k ((Fin.snoc σ (τ 0) : Fin (d + 1) → Circle) k))
  {σ : Fin d → Circle} {τ : Fin 1 → Circle}
  (hd : MDifferentiableAt ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) Φ
    (SymmetricProductSpace.mk fun k => c k (σ k), SymmetricProductSpace.mk fun k => δ k (τ k)))

include hc hδ hc' hΦ hd

/-- The map carries real combinations of the velocities to the same combinations. -/
theorem torusVector_join_real (r : Fin d → ℝ) (s : Fin 1 → ℝ) :
    torusVector SymmetricProductSpace.mk c' (Fin.snoc σ (τ 0))
        (fun k => (((Fin.snoc r (s 0) : Fin (d + 1) → ℝ) k : ℝ) : ℂ)) =
      pairDeriv Φ (SymmetricProductSpace.mk fun k => c k (σ k),
        SymmetricProductSpace.mk fun k => δ k (τ k))
          (torusVector SymmetricProductSpace.mk c σ fun k => (r k : ℂ),
            torusVector SymmetricProductSpace.mk δ τ fun k => (s k : ℂ)) := by
  choose φ hφ using fun j => Circle.exp_surjective (σ j)
  choose ψ hψ using fun j => Circle.exp_surjective (τ j)
  obtain rfl : (fun j => Circle.exp (φ j)) = σ := funext hφ
  obtain rfl : (fun j => Circle.exp (ψ j)) = τ := funext hψ
  obtain ⟨A, hA, hAr⟩ := exists_hasFDerivAt_torusPoint hc φ
  obtain ⟨B, hB, hBs⟩ := exists_hasFDerivAt_torusPoint hδ ψ
  obtain ⟨C, hC, hCr⟩ := exists_hasFDerivAt_torusPoint hc' (Fin.snoc φ (ψ 0))
  set x := torusPoint c φ
  set p := torusPoint δ ψ
  have hexp : ∀ (φ : Fin d → ℝ) (ψ : Fin 1 → ℝ), (fun k => Circle.exp
      ((Fin.snoc φ (ψ 0) : Fin (d + 1) → ℝ) k)) =
        Fin.snoc (fun j => Circle.exp (φ j)) (Circle.exp (ψ 0)) := fun φ ψ => funext fun k => by
    refine Fin.lastCases ?_ (fun k => ?_) k <;> simp
  have hP : ∀ φ ψ, torusPoint c' (Fin.snoc φ (ψ 0)) = Φ (torusPoint c φ, torusPoint δ ψ) :=
    fun φ ψ => by
      rw [torusPoint, torusPoint, torusPoint, hΦ]
      exact congrArg SymmetricProductSpace.mk (funext fun k => congrArg (c' k)
        (congrFun (hexp φ ψ) k))
  have hD : HasFDerivAt (fun z : (Fin d → ℂ) × (Fin 1 → ℂ) => chartAt (Fin (d + 1) → ℂ) (Φ (x, p))
      (Φ ((chartAt (Fin d → ℂ) x).symm z.1, (chartAt (Fin 1 → ℂ) p).symm z.2)))
      (pairDeriv Φ (x, p)) (chartAt (Fin d → ℂ) x x, chartAt (Fin 1 → ℂ) p p) := by
    have h := hd.hasMFDerivAt.2
    rw [ModelWithCorners.range_eq_univ] at h
    exact hasFDerivWithinAt_univ.1 h
  have hr : HasDerivAt (fun t : ℝ => φ + t • r) r 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const r).const_add φ
  have hs : HasDerivAt (fun t : ℝ => ψ + t • s) s 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const s).const_add ψ
  have hrs : HasDerivAt (fun t : ℝ => (Fin.snoc (φ + t • r) ((ψ + t • s) 0) : Fin (d + 1) → ℝ))
      (Fin.snoc r (s 0)) 0 := by
    refine hasDerivAt_pi.2 fun k => ?_
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simpa using hasDerivAt_pi.1 hs 0
    · simpa using hasDerivAt_pi.1 hr k
  have h1 := hC.comp_hasDerivAt_of_eq (0 : ℝ) hrs (by simp)
  have h2 := hD.comp_hasDerivAt_of_eq (0 : ℝ) ((hA.comp_hasDerivAt_of_eq (0 : ℝ) hr
    (by simp)).prodMk (hB.comp_hasDerivAt_of_eq (0 : ℝ) hs (by simp))) (by simp [x, p])
  have hx : ∀ᶠ t : ℝ in 𝓝 0, torusPoint c (φ + t • r) ∈ (chartAt (Fin d → ℂ) x).source :=
    ((continuous_torusPoint hc).continuousAt.comp hr.continuousAt).preimage_mem_nhds (by
      simpa using (chartAt (Fin d → ℂ) x).open_source.mem_nhds (mem_chart_source _ x))
  have hp : ∀ᶠ t : ℝ in 𝓝 0, torusPoint δ (ψ + t • s) ∈ (chartAt (Fin 1 → ℂ) p).source :=
    ((continuous_torusPoint hδ).continuousAt.comp hs.continuousAt).preimage_mem_nhds (by
      simpa using (chartAt (Fin 1 → ℂ) p).open_source.mem_nhds (mem_chart_source _ p))
  have key := (h2.congr_of_eventuallyEq (f₁ := (fun ψ' => chartAt (Fin (d + 1) → ℂ)
    (torusPoint c' (Fin.snoc φ (ψ 0))) (torusPoint c' ψ')) ∘ fun t : ℝ =>
      (Fin.snoc (φ + t • r) ((ψ + t • s) 0) : Fin (d + 1) → ℝ)) ?_).unique h1
  · rw [hCr, hAr, hBs, hexp] at key
    exact key.symm
  · filter_upwards [hx, hp] with t hx hp
    simp only [Function.comp_apply, hP, (chartAt (Fin d → ℂ) x).left_inv hx,
      (chartAt (Fin 1 → ℂ) p).left_inv hp]
    rfl

variable (hI : IsComplexAt d (d + 1) Φ (SymmetricProductSpace.mk fun k => c k (σ k),
  SymmetricProductSpace.mk fun k => δ k (τ k)))

include hI

/-- **The map carries the velocities to the velocities** where its derivative is complex linear. -/
theorem torusVector_join (v : Fin (d + 1) → ℂ) :
    torusVector SymmetricProductSpace.mk c' (Fin.snoc σ (τ 0)) v =
      pairDeriv Φ (SymmetricProductSpace.mk fun k => c k (σ k),
        SymmetricProductSpace.mk fun k => δ k (τ k))
          (torusVector SymmetricProductSpace.mk c σ fun k => v k.castSucc,
            torusVector SymmetricProductSpace.mk δ τ fun _ => v (Fin.last d)) := by
  have key := fun u : ℂ → ℝ => torusVector_join_real hc hδ hc' hΦ hd (fun k => u (v k.castSucc))
    fun _ => u (v (Fin.last d))
  have e (u : ℂ → ℝ) : (fun k => (((Fin.snoc (fun k => u (v k.castSucc)) (u (v (Fin.last d))) :
      Fin (d + 1) → ℝ) k : ℝ) : ℂ)) = fun k => (u (v k) : ℂ) := funext fun k => by
    refine Fin.lastCases ?_ (fun k => ?_) k <;> simp
  have h {m : ℕ} (w : Fin m → ℂ) : w =
      Complex.I • (fun k => ((w k).im : ℂ)) + fun k => ((w k).re : ℂ) := funext fun k => by
    simp [mul_comm Complex.I, add_comm _ ((w k).re : ℂ)]
  simp only [e] at key
  rw [h v, torusVector_add_smul, key, key, ← hI, ← map_add, Prod.mk_add_mk,
    ← torusVector_add_smul, ← torusVector_add_smul]
  rfl

/-- **The map carries the frames to the frames.** -/
theorem torusFrame_join (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ) :
    (torusFrame c' (Fin.snoc σ (τ 0)) (joinMatrix A B)).restrictScalars ℝ =
      splitMap (lastSplitting d) (pairDeriv Φ (SymmetricProductSpace.mk fun k => c k (σ k),
        SymmetricProductSpace.mk fun k => δ k (τ k))) ((torusFrame c σ A).restrictScalars ℝ)
          ((torusFrame δ τ B).restrictScalars ℝ) := by
  ext1 v
  rw [splitMap_apply]
  show torusFrame c' _ _ v = pairDeriv Φ _ (torusFrame c σ A _, torusFrame δ τ B _)
  rw [torusFrame_apply, torusFrame_apply, torusFrame_apply,
    torusVector_join hc hδ hc' hΦ hd hI]
  congr 4
  · funext i
    have h1 (j : Fin d) : joinMatrix A B i.castSucc j.castSucc = A i j := joinMatrix_castAdd A B i j
    have h2 : joinMatrix A B i.castSucc (Fin.last d) = 0 := joinMatrix_castAdd_natAdd A B i 0
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_castSucc, h1, h2]
    simp [lastSplitting, FibreSplitting.fst, Fin.init]
  · funext i
    have h1 (j : Fin d) : joinMatrix A B (Fin.last d) j.castSucc = 0 :=
      joinMatrix_natAdd_castAdd A B 0 j
    have h2 : joinMatrix A B (Fin.last d) (Fin.last d) = B 0 0 := joinMatrix_natAdd A B 0 0
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_castSucc, h1, h2]
    simp [lastSplitting, FibreSplitting.snd, Subsingleton.elim i 0]

end Velocities

variable {e : S → S'} {e₂ : E → S'} {C : Fin n → Fin d → Circle → S}
  {δ : Fin n → Fin 1 → Circle → E} {C' : Fin n → Fin (d + 1) → Circle → S'}

/-- The crossing families `C' i` are the images of the crossing families `C i` and of the circles
`δ i`, and the map `Φ` of the symmetric products carries the tori and their common points to the
tori and all their common points, with a complex linear derivative. -/
structure AreJoined (e : S → S') (e₂ : E → S') (Φ : SymmetricProductSpace S d ×
    SymmetricProductSpace E 1 → SymmetricProductSpace S' (d + 1)) (C : Fin n → Fin d → Circle → S)
    (δ : Fin n → Fin 1 → Circle → E) (C' : Fin n → Fin (d + 1) → Circle → S') : Prop where
  old : AreCrossing C
  new : AreCrossing δ
  joined : AreCrossing C'
  isJoinedFamily : ∀ i, IsJoinedFamily e e₂ (C i) (δ i) (C' i)
  apply_mk : ∀ i (σ : Fin d → Circle) (τ : Fin 1 → Circle),
    Φ (SymmetricProductSpace.mk fun k => C i k (σ k),
      SymmetricProductSpace.mk fun k => δ i k (τ k)) =
        SymmetricProductSpace.mk fun k => C' i k ((Fin.snoc σ (τ 0) : Fin (d + 1) → Circle) k)
  mdifferentiableAt : ∀ i, ∀ x ∈ torus (range ∘ C i), ∀ p ∈ torus (range ∘ δ i),
    MDifferentiableAt ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) Φ (x, p)
  isComplexAt : ∀ i, ∀ x ∈ torus (range ∘ C i), ∀ p ∈ torus (range ∘ δ i),
    IsComplexAt d (d + 1) Φ (x, p)
  inter_subset : ∀ i j, i < j → torus (range ∘ C' i) ∩ torus (range ∘ C' j) ⊆
    Φ '' ((torus (range ∘ C i) ∩ torus (range ∘ C j)) ×ˢ
      (torus (range ∘ δ i) ∩ torus (range ∘ δ j)))

namespace AreJoined

variable (h : AreJoined e e₂ Φ C δ C') {i j l : Fin n}
include h

/-- The parameters of the image of a pair of points of the tori. -/
theorem apply_mem {x : SymmetricProductSpace S d} {p : SymmetricProductSpace E 1}
    (hx : x ∈ torus (range ∘ C i)) (hp : p ∈ torus (range ∘ δ i)) :
    Φ (x, p) ∈ torus (range ∘ C' i) ∧
      torusParam (C' i) (Φ (x, p)) = Fin.snoc (torusParam (C i) x) (torusParam (δ i) p 0) := by
  obtain ⟨σ, rfl⟩ := exists_param_of_mem_torus hx
  obtain ⟨τ, rfl⟩ := exists_param_of_mem_torus hp
  rw [h.apply_mk, torusParam_apply (h.joined.isSmoothFamily i).1,
    torusParam_apply (h.old.isSmoothFamily i).1, torusParam_apply (h.new.isSmoothFamily i).1]
  exact ⟨⟨_, fun k => mem_range_self _, rfl⟩, rfl⟩

/-- The standard frames at a common point. -/
theorem crossingFrame_apply {x : SymmetricProductSpace S d}
    {p : SymmetricProductSpace E 1} (hx : x ∈ torus (range ∘ C i) ∩ torus (range ∘ C j))
    (hp : p ∈ torus (range ∘ δ i) ∩ torus (range ∘ δ j)) :
    (crossingFrame (C' i) (C' j) (Φ (x, p))).1 =
        withAngle ((crossingFrame (δ i) (δ j) p).1 0) (crossingFrame (C i) (C j) x).1 ∧
      ∀ m t, (crossingFrame (C' i) (C' j) (Φ (x, p))).2 m t =
        joinMatrix ((crossingFrame (C i) (C j) x).2 m t) ((crossingFrame (δ i) (δ j) p).2 m t) :=
  crossingFrame_join (h.old.isSmoothFamily i).1 (h.old.isSmoothFamily j).1
    (h.new.isSmoothFamily i).1 (h.new.isSmoothFamily j).1 (h.joined.isSmoothFamily i).1
    (h.isJoinedFamily i) (h.isJoinedFamily j) hx hp (h.apply_mem hx.1 hp.1).2
    (h.apply_mem hx.2 hp.2).2

/-- **The rigid frames together.** -/
def frame (i : Fin n) : RigidFrame (C' i) (C' '' {j | j < i}) (C' '' {j | i < j}) :=
  (h.old.frame i).join (h.new.frame i)
    (by
      rintro _ ⟨j, hj, rfl⟩ x' hx'
      obtain ⟨⟨x, p⟩, ⟨hx, hp⟩, rfl⟩ := h.inter_subset j i hj hx'
      exact ⟨C j, ⟨j, hj, rfl⟩, δ j, ⟨j, hj, rfl⟩, x, hx, p, hp, (h.apply_mem hx.2 hp.2).2,
        (h.crossingFrame_apply hx hp).2 1⟩)
    (by
      rintro _ ⟨j, hj, rfl⟩ x' hx'
      obtain ⟨⟨x, p⟩, ⟨hx, hp⟩, rfl⟩ := h.inter_subset i j hj hx'
      exact ⟨C j, ⟨j, hj, rfl⟩, δ j, ⟨j, hj, rfl⟩, x, hx, p, hp, (h.apply_mem hx.1 hp.1).2,
        (h.crossingFrame_apply hx hp).2 0⟩)

/-- The frame at the image of a pair of points is the one that the derivative makes. -/
theorem frame_apply {x : SymmetricProductSpace S d} {p : SymmetricProductSpace E 1}
    (hx : x ∈ torus (range ∘ C i)) (hp : p ∈ torus (range ∘ δ i)) :
    ((h.frame i).field.frame (Φ (x, p))).restrictScalars ℝ =
      splitMap (lastSplitting d) (pairDeriv Φ (x, p))
        (((h.old.frame i).field.frame x).restrictScalars ℝ)
          (((h.new.frame i).field.frame p).restrictScalars ℝ) := by
  have h1 := (h.apply_mem hx hp).2
  have hd := h.mdifferentiableAt i x hx p hp
  have hI := h.isComplexAt i x hx p hp
  obtain ⟨σ, rfl⟩ := exists_param_of_mem_torus hx
  obtain ⟨τ, rfl⟩ := exists_param_of_mem_torus hp
  have key := torusFrame_join (h.old.isSmoothFamily i).1 (h.new.isSmoothFamily i).1
    (h.joined.isSmoothFamily i).1 (h.apply_mk i) hd hI ((h.old.frame i).path 1 σ)
      ((h.new.frame i).path 1 τ)
  have e1 := torusParam_apply (h.old.isSmoothFamily i).1 σ
  have e2 := torusParam_apply (h.new.isSmoothFamily i).1 τ
  have e3 : (h.frame i).path 1 (Fin.snoc σ (τ 0)) =
      joinMatrix ((h.old.frame i).path 1 σ) ((h.new.frame i).path 1 τ) := by
    refine congrArg₂ (fun σ τ => joinMatrix ((h.old.frame i).path 1 σ) ((h.new.frame i).path 1 τ))
      (funext fun k => ?_) (funext fun k => ?_)
    · exact Fin.snoc_castSucc _ _ _
    · exact (Fin.snoc_last _ _).trans (congrArg τ (Subsingleton.elim _ _))
  rw [e1, e2] at h1
  rw [← e3] at key
  simp only [CrossingField.frame, h1, e1, e2]
  exact key

variable [IsManifold 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ (SymmetricProductSpace S' (d + 1))]

/-- The framed triple of the images. -/
def triple (hij : i < j) (hjl : j < l) : FramedTriple (d := d + 1) (torus (range ∘ C' i))
    (torus (range ∘ C' j)) (torus (range ∘ C' l)) :=
  (h.frame i).field.triple (h.frame j).field (h.frame l).field (h.joined.isSmoothFamily i)
    (h.joined.isSmoothFamily j) (h.joined.isSmoothFamily l) (h.joined.crosses i j hij)
    (h.joined.crosses j l hjl) (h.joined.crosses i l (hij.trans hjl)) ⟨j, hij, rfl⟩
    ⟨l, hij.trans hjl, rfl⟩ ⟨i, hij, rfl⟩ ⟨l, hjl, rfl⟩ ⟨i, hij.trans hjl, rfl⟩ ⟨j, hjl, rfl⟩

/-- **The frames of the images** are those that the derivative makes. -/
theorem isSplitFrame [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)]
    [IsManifold 𝓘(ℝ, Fin 1 → ℂ) ∞ (SymmetricProductSpace E 1)] (hij : i < j) (hjl : j < l) :
    IsSplitFrame (lastSplitting d) Φ (h.old.triple hij hjl) (h.new.triple hij hjl)
      (h.triple hij hjl) :=
  ⟨fun _ hx _ hp => ⟨(h.apply_mem hx hp).1, h.frame_apply hx hp⟩,
    fun _ hx _ hp => ⟨(h.apply_mem hx hp).1, h.frame_apply hx hp⟩,
    fun _ hx _ hp => ⟨(h.apply_mem hx hp).1, h.frame_apply hx hp⟩⟩

end AreJoined

end RefinedNotions.SignedNecks

end
