import Canon.Lemmas.Supplements.CobordismAction.Proofs.MotionChains
import Canon.Lemmas.Supplements.CobordismAction.Proofs.MovedTuple
import Canon.Lemmas.Supplements.CobordismAction.Proofs.PictureSpread

/-!
# The ends of the motions of bordisms with pictures

The positions of bordisms with pictures are first spread, so that they leave room for the positions
of the strand region.  Then the bordisms are carried along motions of the region, each of which
begins where the one before it ends.

## Main results

* `Supplements.spreadMotion_zero`: the spreading begins with the given bordisms.
* `Supplements.PictureTuple.moved_eq_spread`: where nothing moves and the strand region has no
  positions, the moved bordisms are the spread ones.
* `Supplements.PictureTuple.moved_eq_moved`: the moved bordisms depend on the positions and the
  moved points alone.
* `Supplements.PictureMotion.carry_zero_eq_spread`,
  `Supplements.PictureMotion.carry_zero_eq_carry_one`: the ends that motions have in common.
-/

open CobordismSingularities.Collar Function HigherBord HigherFusion
open scoped ContDiff

noncomputable section

namespace Supplements

variable {J : Cell} {a l m : ℕ} {k : Fin 3 → ℕ} {ι : ℕ → ℕ}

/-- The spreading begins with the given bordisms. -/
theorem spreadMotion_zero (hι : Injective ι) (hlt : ∀ i, i < ι i) (p : PictureTuple J m k l) :
    (spreadMotion J hι hlt).move (OrderHom.const _ 0) p = p := by
  have h₁ : spreadFrames (l := l) ι (OrderHom.const _ 0) = id := funext fun w => by
    simp only [spreadFrames, CobordismSingularities.Test.seqMove, motionTime_zero, placePath_zero]
    rfl
  have h₂ : (fun z : PicturePoint l => (spreadPoint ι (OrderHom.const _ 0) z.1, z.2)) = id :=
    funext fun x => by
      simp only [spreadPoint, motionTime_zero, placePath_zero]
      rfl
  exact PictureTuple.ext rfl (Subtype.ext (Prod.ext rfl (funext fun β => by
    change spreadFrames ι _ '' _ = _
    rw [h₁, Set.image_id]))) (funext fun β => by
    change (fun z : PicturePoint l => (spreadPoint ι _ z.1, z.2)) '' _ = _
    rw [h₂, Set.image_id])

section Congr

variable {D D' : RegionMotion J a} {τ τ' : (Fin (l + 1) → ℝ) → ℝ}
  (hpos : ∀ s : ExtSimplex l, D.pos (τ s.1) = D'.pos (τ' s.1))
  (hmap : ∀ s : ExtSimplex l, D.map (τ s.1) = D'.map (τ' s.1))
include hpos hmap

/-- The framing of the relation depends on the positions and the moved points alone. -/
theorem RegionMotion.relationGraph_congr : D.relationGraph τ = D'.relationGraph τ' := by
  ext w
  simp only [relationGraph, hpos, hmap]

/-- The moved picture depends on the positions and the moved points alone. -/
theorem RegionMotion.movedPicture_congr (P : Set (PicturePoint l)) :
    D.movedPicture τ ι P = D'.movedPicture τ' ι P := by
  ext w
  simp only [movedPicture, jacobian, hpos, hmap]

/-- The moved bordisms depend on the positions and the moved points alone. -/
theorem PictureTuple.moved_eq_moved (hcore : D.core = D'.core) {hι : ι.Injective}
    {hιa : ∀ n, a ≤ ι n} {hτ : ContDiff ℝ ∞ τ} {hτ₁ : ∀ v, τ v ∈ Set.Icc (0 : ℝ) 1}
    {hτ' : ContDiff ℝ ∞ τ'} {hτ₁' : ∀ v, τ' v ∈ Set.Icc (0 : ℝ) 1} (q : PictureTuple J m k l)
    (h : ∀ β, D.IsAdapted (q.1.2.2 β)) (h' : ∀ β, D'.IsAdapted (q.1.2.2 β)) :
    q.moved D hι hιa hτ hτ₁ h = q.moved D' hι hιa hτ' hτ₁' h' :=
  ext rfl (Subtype.ext (Prod.ext rfl (funext fun _ => by
    change baseChange _ _ _ _ _ = baseChange _ _ _ _ _
    rw [hcore, RegionMotion.relationGraph_congr hpos hmap])))
    (funext fun _ => RegionMotion.movedPicture_congr hpos hmap _)

end Congr

section Flat

variable {D : RegionMotion J a} {τ : (Fin (l + 1) → ℝ) → ℝ}
  (hpos : ∀ (s : ExtSimplex l) q, D.pos (τ s.1) q = 0)
  (hmap : ∀ (s : ExtSimplex l) q, D.map (τ s.1) q = q)
include hpos hmap

/-- Where nothing moves and the strand region has no positions, its framing is that of space. -/
theorem RegionMotion.relationGraph_eq :
    D.relationGraph τ = {w | w.1.1.1 = 0 ∧ w.1.2.1 = 0 ∧ w.1.2.2 = frameValue w} := by
  have h0 : extendZero a (0 : Fin a → ℝ) = 0 := funext fun i => by simp [extendZero]
  ext w
  have e₁ : D.pos (τ w.1.1.2.2.1) = fun _ => 0 := funext (hpos w.1.1.2.2)
  have e₂ : D.map (τ w.1.1.2.2.1) = id := funext (hmap w.1.1.2.2)
  simp only [relationGraph, e₁, e₂, h0, Set.mem_ofPred_eq, fderiv_id, fderiv_fun_const]
  constructor
  · rintro ⟨q, h₁, -, h₂⟩
    exact ⟨h₁, (congrArg Prod.fst h₂).trans h0, congrArg Prod.snd h₂⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨_, h₁, rfl, Prod.ext (h₂.trans h0.symm) h₃⟩

/-- The moved framings are the spread ones. -/
theorem RegionMotion.baseChange_relationGraph_eq (G : Set (FramedGraph l))
    (P : Set (PicturePoint l)) : baseChange ι D.core (D.relationGraph τ) G P =
      spreadFrames ι (OrderHom.const _ 1) '' G := by
  have hs : ∀ w : FramedGraph l, spreadFrames ι (OrderHom.const _ 1) w =
      (((push ι w.1.1.1, w.1.1.2), (push ι w.1.2.1, w.1.2.2)), w.2) := fun w => by
    simp only [spreadFrames, CobordismSingularities.Test.seqMove, motionTime_one, placePath_one]
  rw [D.relationGraph_eq hpos hmap]
  ext z
  constructor
  · rintro ⟨w, hw, u, ⟨e₁, e₂, e₃⟩, -, -, h₃, h₄, h₅, h₆⟩
    refine ⟨w, hw, (hs w).trans (Prod.ext (Prod.ext ?_ ?_) ?_)⟩
    · rw [h₄, e₁, add_zero]
    · rw [h₅, e₂, add_zero]
    · rw [h₆]
      exact Bundle.TotalSpace.ext rfl (heq_of_eq (WithLp.ofLp_injective 2 (h₃.symm.trans e₃)))
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, IsImageOutside P D.core w.1.1 q := by
      by_cases h : ∃ u, (w.1.1, u) ∈ P
      · obtain ⟨⟨q, B⟩, h⟩ := h
        exact ⟨q, Or.inl ⟨B, h⟩⟩
      · let s : ExtSimplex J.dim := ExtSimplex.vertex 0
        exact ⟨fun _ => (J.I 0).a 0 s, Or.inr ⟨fun u hu => h ⟨u, hu⟩,
          D.notMem_core (_, s) (Or.inl ⟨0, le_rfl, ((J.I 0).lt 0 s).le⟩)⟩⟩
    rw [hs]
    exact ⟨w, hw, (((0, (q, w.1.1.2.2)), (0, frameValue w)), w.2), ⟨rfl, rfl, rfl⟩, hq, rfl,
      rfl, Prod.ext (add_zero _).symm rfl, Prod.ext (add_zero _).symm rfl, rfl⟩

/-- The moved picture is the spread one. -/
theorem RegionMotion.movedPicture_eq (P : Set (PicturePoint l)) :
    D.movedPicture τ ι P = (fun z => (spreadPoint ι (OrderHom.const _ 1) z.1, z.2)) '' P := by
  have h0 : extendZero a (0 : Fin a → ℝ) = 0 := funext fun i => by simp [extendZero]
  have hs : ∀ x : TotalInf 3 l, spreadPoint ι (OrderHom.const _ 1) x = (push ι x.1, x.2) :=
    fun x => by rw [spreadPoint, motionTime_one, placePath_one]
  have hj : ∀ (s : ExtSimplex l) q, D.jacobian (τ s.1) q = 1 := fun s q => by
    have e : D.map (τ s.1) = id := funext (hmap s)
    rw [jacobian, e, fderiv_id]
    exact LinearMap.toMatrix'_id
  have hc : ∀ A : C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ), carriedPath 1 A = A := fun A =>
    ContinuousMap.ext fun t => by rw [carriedPath_apply, mul_one, add_sub_cancel]
  ext z'
  constructor
  · rintro ⟨z, hz, q, h₁, h₂, h₃⟩
    rw [hpos, h0, add_zero] at h₂
    rw [hj, hc] at h₃
    rw [hmap] at h₁
    exact ⟨z, hz, Prod.ext ((hs _).trans h₂.symm) (h₃.trans (Prod.ext h₁ rfl)).symm⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z, hz, z.2.1, hmap _ _, ?_, ?_⟩
    · rw [hpos, h0, add_zero]
      exact hs _
    · rw [hj, hc]

/-- Where nothing moves and the strand region has no positions, the moved bordisms are the spread
ones. -/
theorem PictureTuple.moved_eq_spread {hι : ι.Injective} {hιa : ∀ n, a ≤ ι n} (hlt : ∀ i, i < ι i)
    {hτ : ContDiff ℝ ∞ τ} {hτ' : ∀ v, τ v ∈ Set.Icc (0 : ℝ) 1} (q : PictureTuple J m k l)
    (h : ∀ β, D.IsAdapted (q.1.2.2 β)) :
    q.moved D hι hιa hτ hτ' h = (spreadMotion J hι hlt).move (OrderHom.const _ 1) q := by
  have h₁ := fun β =>
    RegionMotion.baseChange_relationGraph_eq (ι := ι) hpos hmap (q.1.2.1.1.2 β) (q.1.2.2 β)
  have h₂ := fun β => RegionMotion.movedPicture_eq (ι := ι) hpos hmap (q.1.2.2 β)
  exact ext rfl (Subtype.ext (Prod.ext rfl (funext h₁))) (funext h₂)

end Flat

namespace PictureMotion

variable {N : PictureMotion J} {D D' : RegionMotion J a} {hι : ι.Injective} {hιa : ∀ n, a ≤ ι n}
  {hD : ∀ {m : ℕ} {k : Fin 3 → ℕ} {l : ℕ} (q : PictureTuple J m k l), ∀ β,
    D.IsAdapted ((N.move (OrderHom.const _ 1) q).1.2.2 β)}

/-- When the positions of the strand region grow from zero, the motion begins with the spread
bordisms. -/
theorem carry_zero_eq_spread (hlt : ∀ i, i < ι i) (hpos : ∀ q, D.pos 0 q = 0)
    (hmap : ∀ q, D.map 0 q = q) (q : PictureTuple J m k l) :
    (N.carry D hι hιa hD).move (OrderHom.const _ 0) q =
      ((spreadMotion J hι hlt).after N).move (OrderHom.const _ 1) q := by
  have h0 : ∀ s : ExtSimplex l, ambientTime (OrderHom.const _ 0) s.1 = 0 := motionTime_zero
  exact PictureTuple.moved_eq_spread (hι := hι) (hιa := hιa) (hτ := contDiff_ambientTime _)
    (hτ' := ambientTime_mem_Icc _) (fun s q => by rw [h0, hpos]) (fun s q => by rw [h0, hmap]) hlt _
    (hD q)

/-- A motion that begins where another one ends. -/
theorem carry_zero_eq_carry_one
    {hD' : ∀ {m : ℕ} {k : Fin 3 → ℕ} {l : ℕ} (q : PictureTuple J m k l), ∀ β,
      D'.IsAdapted ((N.move (OrderHom.const _ 1) q).1.2.2 β)} (hcore : D'.core = D.core)
    (hpos : D'.pos 0 = D.pos 1) (hmap : D'.map 0 = D.map 1) (q : PictureTuple J m k l) :
    (N.carry D' hι hιa hD').move (OrderHom.const _ 0) q =
      (N.carry D hι hιa hD).move (OrderHom.const _ 1) q := by
  have h0 : ∀ s : ExtSimplex l, ambientTime (OrderHom.const _ 0) s.1 = 0 := motionTime_zero
  have h1 : ∀ s : ExtSimplex l, ambientTime (OrderHom.const _ 1) s.1 = 1 := motionTime_one
  exact PictureTuple.moved_eq_moved (hι := hι) (hιa := hιa) (hτ := contDiff_ambientTime _)
    (hτ₁ := ambientTime_mem_Icc _) (hτ' := contDiff_ambientTime _) (hτ₁' := ambientTime_mem_Icc _)
    (fun s => by rw [h0, h1, hpos]) (fun s => by rw [h0, h1, hmap]) hcore _ (hD' q) (hD q)

end PictureMotion

end Supplements
