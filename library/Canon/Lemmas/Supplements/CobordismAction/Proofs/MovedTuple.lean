import Canon.CobordismSingularities.Collar.Proofs.PointPush
import Canon.Lemmas.CobordismSingularities.LengthZero
import Canon.Lemmas.Supplements.CobordismAction.FrameStages
import Canon.Lemmas.Supplements.CobordismAction.Proofs.MovedPicture

/-!
# Bordisms with pictures that move with the strand region

A motion of the strand region of a cell moves the framed bordisms with pictures to the cell, once
their framings follow the pictures.  This commutes with all structure maps, so the motion gives a
motion of bordisms with pictures.

## Main definitions

* `Supplements.PictureTuple.moved`: the bordisms with pictures moved along a motion.
* `Supplements.PictureMotion.carry`: the motion that carries the end of another one along.

## Main results

* `Supplements.RegionMotion.exists_framedTuple`: the moved bordisms are framed bordisms.
* `Supplements.RegionMotion.isAdapted_reframe`: the pictures that the framings follow can move.
-/

open scoped ContDiff
open CobordismSingularities CobordismSingularities.Collar HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {J : Cell} {a l l' m m' : ℕ} {k k' : Fin 3 → ℕ} {ι : ℕ → ℕ}

/-- A framed bordism has the zero vector at each of its points. -/
theorem exists_frameValue_eq_zero (p : FramedTuple m k l) {β : Fin m} {w : FramedGraph l}
    (hw : w ∈ p.1.2 β) : ∃ w₀ ∈ p.1.2 β, w₀.1.1 = w.1.1 ∧ frameValue w₀ = 0 := by
  obtain ⟨⟨r, hr⟩, -⟩ := p.2
  obtain ⟨σ, -, hG⟩ := hr β
  rw [← hG] at hw ⊢
  obtain ⟨q, rfl⟩ := hw
  refine ⟨_, ⟨⟨(q.1.1, 0), q.2.1, Submodule.zero_mem _⟩, rfl⟩, rfl, ?_⟩
  exact congrArg (WithLp.ofLp (p := 2)) (map_zero (σ.triv ⟨q.1.1, q.2.1⟩))


namespace RegionMotion

variable (D : RegionMotion J a) {τ : (Fin (l + 1) → ℝ) → ℝ} (hτ : ContDiff ℝ ∞ τ)
  (hτ' : ∀ v, τ v ∈ Set.Icc (0 : ℝ) 1) (hι : ι.Injective) (hιa : ∀ n, a ≤ ι n)

include hτ hτ' hι hιa in
/-- The moved bordisms are framed bordisms. -/
theorem exists_framedTuple {θ : Fin (l + 1) →o Fin (J.dim + 1)} (p : FramedTuple m k l)
    {P : Fin m → Set (PicturePoint l)}
    (hP : ∀ β, IsPicture J θ p.1.1 (p.1.2 β) (P β)) (had : ∀ β, D.IsAdapted (P β)) :
    ∃ p' : FramedTuple m k l, p'.1 =
      (p.1.1, fun β => baseChange ι D.core (D.relationGraph τ) (p.1.2 β) (P β)) := by
  obtain ⟨r, σ, hdisj, hσ⟩ := exists_isFramedPart_baseChange (n := 3)
    (D.isPictureRelation hτ hτ' θ) rfl (fun x _ i hi => absurd hi (Nat.not_lt_zero _))
    (Nat.zero_le a) (D.isFramedRegion hτ hτ')
    (fun w hw hC q hq => D.mem_relationGraph_of_notMem hτ' hw hC hq) hι hιa p hP
    fun β => (had β).isAdapted_relation hτ hτ'
  obtain ⟨p', hI, hG⟩ := CobordismSingularities.relabel_isStratum (n := 3) (j := 0) (L := PUnit)
    ⟨r + 1, σ, hdisj, fun β => ⟨(hσ β).1, (hσ β).2.1,
      (hσ β).2.2.relabel (WithTopology.toTopology ⊥ PUnit.unit) (LinearEquiv.refl ℝ _)⟩⟩
  refine ⟨p', Prod.ext hI (funext fun β => (hG β).trans ?_)⟩
  rw [Set.image_image]
  exact Set.image_id _

/-- **The pictures that the framings follow are adapted to the motion.** -/
theorem isAdapted_reframe {F : FrameMotion J}
    (hF : ∀ y : SpacePoint J.dim, y.1 ∈ D.core → F.time y = 0)
    (hF' : ∀ y : SpacePoint J.dim, y.1 ∈ D.beads → F.factor y = 0) (q : PictureTuple J m k l)
    (β : Fin m) : D.IsAdapted ((q.reframe F (ContinuousMap.const _ 1)).1.2.2 β) where
  core _ hz hC r _ hi := PictureTuple.reframe_apply_of_ne F hz (hF _ hC) hi r
  beads _ hz hC hB := PictureTuple.reframe_eq_one F hz (hF _ hC) (hF' _ hB)

/-- The framing of the relation commutes with changes of the parameter. -/
theorem relationGraph_preimage (f : Fin (l' + 1) → Fin (l + 1)) {τ' : (Fin (l' + 1) → ℝ) → ℝ}
    (h : ∀ s : ExtSimplex l', τ' s.1 = τ (ExtSimplex.map f s).1) :
    D.relationGraph τ' = GraphInf.map f ⁻¹' D.relationGraph τ := by
  ext w
  have := h w.1.1.2.2
  simp only [relationGraph, Set.mem_ofPred_eq, Set.mem_preimage, this]
  rfl

/-- The moved picture commutes with changes of the parameter. -/
theorem movedPicture_preimage (f : Fin (l' + 1) → Fin (l + 1)) {τ' : (Fin (l' + 1) → ℝ) → ℝ}
    (h : ∀ s : ExtSimplex l', τ' s.1 = τ (ExtSimplex.map f s).1) (P : Set (PicturePoint l)) :
    D.movedPicture τ' ι {z | (TotalInf.map f z.1, z.2) ∈ P} =
      {z | (TotalInf.map f z.1, z.2) ∈ D.movedPicture τ ι P} := by
  ext z'
  constructor
  · rintro ⟨z, hz, q, h₁, h₂, h₃⟩
    rw [h] at h₁ h₂ h₃
    exact ⟨_, hz, q, h₁, congrArg (TotalInf.map f) h₂, h₃⟩
  · rintro ⟨z, hz, q, h₁, h₂, h₃⟩
    have e : TotalInf.map f (z.1.1, z'.1.2) = z.1 := Prod.ext rfl (congrArg Prod.snd h₂ :)
    have e' : (ExtSimplex.map f z'.1.2.2).1 = z.1.2.2.1 :=
      congrArg (fun x : TotalInf 3 l => x.2.2.1) e
    rw [← e', ← h] at h₁ h₂ h₃
    exact ⟨((z.1.1, z'.1.2), z.2), (congrArg (fun x => (x, z.2) ∈ P) e).mpr hz, q, h₁,
      Prod.ext (congrArg (fun x : TotalInf 3 l => x.1) h₂) rfl, h₃⟩

/-- The moved picture commutes with cutting down in the times and the parameter. -/
theorem movedPicture_inter (P : Set (PicturePoint l)) (B : Set ((Fin 3 → ℝ) × ExtSimplex l)) :
    D.movedPicture τ ι (P ∩ {z | z.1.2 ∈ B}) = D.movedPicture τ ι P ∩ {z | z.1.2 ∈ B} := by
  ext z'
  constructor
  · rintro ⟨z, ⟨hz, hB⟩, q, h₁, h₂, h₃⟩
    exact ⟨⟨z, hz, q, h₁, h₂, h₃⟩, by rw [Set.mem_ofPred_eq, h₂]; exact hB⟩
  · rintro ⟨⟨z, hz, q, h₁, h₂, h₃⟩, hB⟩
    rw [Set.mem_ofPred_eq, h₂] at hB
    exact ⟨z, ⟨hz, hB⟩, q, h₁, h₂, h₃⟩

/-- The moved picture commutes with unions. -/
theorem movedPicture_iUnion {κ : Sort*} (P : κ → Set (PicturePoint l)) :
    D.movedPicture τ ι (⋃ β, P β) = ⋃ β, D.movedPicture τ ι (P β) := by
  ext z'
  simp only [movedPicture, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨fun ⟨z, ⟨β, hz⟩, h⟩ => ⟨β, z, hz, h⟩, fun ⟨β, z, hz, h⟩ => ⟨z, ⟨β, hz⟩, h⟩⟩

end RegionMotion

namespace PictureTuple

/-- The bordisms with pictures moved along a motion. -/
def moved (D : RegionMotion J a) (hι : ι.Injective) (hιa : ∀ n, a ≤ ι n) {τ : (Fin (l + 1) → ℝ) → ℝ}
    (hτ : ContDiff ℝ ∞ τ) (hτ' : ∀ v, τ v ∈ Set.Icc (0 : ℝ) 1) (q : PictureTuple J m k l)
    (h : ∀ β, D.IsAdapted (q.1.2.2 β)) : PictureTuple J m k l :=
  ⟨(q.1.1, ⟨(q.1.2.1.1.1, fun β =>
      baseChange ι D.core (D.relationGraph τ) (q.1.2.1.1.2 β) (q.1.2.2 β)),
      let ⟨p, hp⟩ := D.exists_framedTuple hτ hτ' hι hιa q.1.2.1 q.2 h
      hp ▸ p.2⟩, fun β => D.movedPicture τ ι (q.1.2.2 β)),
    fun β => D.isPicture_movedPicture hτ hτ' hι hιa
      (fun _ hw => exists_frameValue_eq_zero q.1.2.1 hw) (q.2 β) (h β)⟩

section

variable {D : RegionMotion J a} {hι : ι.Injective} {hιa : ∀ n, a ≤ ι n}
  {τ τ' : (Fin (l + 1) → ℝ) → ℝ} {hτ : ContDiff ℝ ∞ τ} {hτ' : ∀ v, τ v ∈ Set.Icc (0 : ℝ) 1}

/-- Equal bordisms with pictures that are moved in the same way. -/
theorem moved_congr {q q' : PictureTuple J m k l} (e : q = q')
    (h : ∀ β, D.IsAdapted (q.1.2.2 β)) (h' : ∀ β, D.IsAdapted (q'.1.2.2 β)) :
    q.moved D hι hιa hτ hτ' h = q'.moved D hι hιa hτ hτ' h' := by
  subst e
  rfl

/-- Moving commutes with the spatial structure maps. -/
theorem moved_spatial (f : Fin (l' + 1) →o Fin (l + 1)) (q : PictureTuple J m k l)
    (h : ∀ β, D.IsAdapted (q.1.2.2 β)) {σ : (Fin (l' + 1) → ℝ) → ℝ} {hσ : ContDiff ℝ ∞ σ}
    {hσ' : ∀ v, σ v ∈ Set.Icc (0 : ℝ) 1}
    (hστ : ∀ s : ExtSimplex l', σ s.1 = τ (ExtSimplex.map f s).1)
    (h' : ∀ β, D.IsAdapted ((q.spatial f).1.2.2 β)) :
    (q.moved D hι hιa hτ hτ' h).spatial f = (q.spatial f).moved D hι hιa hσ hσ' h' :=
  ext rfl (Subtype.ext (Prod.ext rfl (funext fun β => by
      change GraphInf.map f ⁻¹' baseChange _ _ _ _ _ = baseChange _ _ _ _ _
      rw [D.relationGraph_preimage f hστ]
      exact (baseChange_preimage f).symm)))
    (funext fun β => (D.movedPicture_preimage f hστ _).symm)

/-- Moving commutes with the simplicial structure maps. -/
theorem moved_reindex (g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)) (q : PictureTuple J m k l)
    (h : ∀ β, D.IsAdapted (q.1.2.2 β)) (h' : ∀ β, D.IsAdapted ((q.reindex g).1.2.2 β)) :
    (q.moved D hι hιa hτ hτ' h).reindex g = (q.reindex g).moved D hι hιa hτ hτ' h' :=
  ext rfl (Subtype.ext (Prod.ext rfl (funext fun _ => (baseChange_inter _).symm)))
    (funext fun _ => (D.movedPicture_inter _ _).symm)

/-- Moving commutes with the action of pointed maps. -/
theorem moved_gamma (f : Fin (m + 1) → Fin (m' + 1)) (q : PictureTuple J m k l)
    (h : ∀ β, D.IsAdapted (q.1.2.2 β)) (h' : ∀ b, D.IsAdapted ((q.gamma f).1.2.2 b)) :
    (q.moved D hι hιa hτ hτ' h).gamma f = (q.gamma f).moved D hι hιa hτ hτ' h' :=
  ext rfl (Subtype.ext (Prod.ext rfl (funext fun b => (baseChange_gamma q f b).symm)))
    (funext fun _ => ((D.movedPicture_iUnion _).trans
      (Set.iUnion_congr fun _ => D.movedPicture_iUnion _)).symm)

end

end PictureTuple

/-- The motion that carries the end of another motion along a motion of the strand region. -/
def PictureMotion.carry (M : PictureMotion J) (D : RegionMotion J a) (hι : ι.Injective)
    (hιa : ∀ n, a ≤ ι n) (hM : ∀ {m : ℕ} {k : Fin 3 → ℕ} {l : ℕ} (q : PictureTuple J m k l), ∀ β,
      D.IsAdapted ((M.move (OrderHom.const _ 1) q).1.2.2 β)) : PictureMotion J where
  move θ q := (M.move (OrderHom.const _ 1) q).moved D hι hιa (contDiff_ambientTime θ)
    (ambientTime_mem_Icc θ) (hM q)
  spatial f θ q := by
    have e := M.spatial f (OrderHom.const _ 1) q
    exact (PictureTuple.moved_spatial f _ _ (motionTime_comp θ f) fun β => e ▸ hM _ β).trans
      (PictureTuple.moved_congr e _ _)
  reindex g θ q := by
    have e := M.reindex g (OrderHom.const _ 1) q
    exact (PictureTuple.moved_reindex g _ _ fun β => e ▸ hM _ β).trans
      (PictureTuple.moved_congr e _ _)
  gamma f θ q := by
    have e := M.gamma f (OrderHom.const _ 1) q
    exact (PictureTuple.moved_gamma f _ _ fun β => e ▸ hM _ β).trans
      (PictureTuple.moved_congr e _ _)

end Supplements
