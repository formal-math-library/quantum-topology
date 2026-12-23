import Canon.Lemmas.Topology.Knot.Clasper.TreeExamples
import Mathlib.Topology.Separation.Lemmas

/-!
# A clasper with two components in `ℂ × ℝ`

`PlaneClasper.twoLevelClasper` consists of two I-shaped claspers in parallel planes: two
disk-leaves and a band at height `0`, two leaves and a band at height `1`. It separates the notions
that are taken component by component from those that count all constituents at once.
-/

noncomputable section

open Set unitInterval
open scoped Manifold ContDiff

namespace PlaneClasper

open Clasper

/-- The height of a level: `0` for `false`, `1` for `true`. -/
def levelHeight (b : Bool) : ℝ := cond b 1 0

/-- Distinct levels have distinct heights. -/
theorem levelHeight_injective : Function.Injective levelHeight := by
  intro b b' h
  cases b <;> cases b' <;> simp_all [levelHeight]

/-- The band of the I-shaped claspers moved up by `h`. -/
def raisedBand (h : ℝ) : EmbeddedBand 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) where
  toFun := ⟨fun p => bandFun p + (0, h), continuous_bandFun.add continuous_const⟩
  contMDiff_toFun := SmoothBandKit.contMDiff_of _ (fun q => bandPlane q + (0, h)) rfl
    fun p => (contDiffAt_bandPlane p).add contDiffAt_const
  mfderiv_injective := SmoothBandKit.mfderiv_injective_of _ (fun q => bandPlane q + (0, h)) rfl
    (fun p => ((contDiffAt_bandPlane p).differentiableAt (by simp)).add_const (0, h))
    fun p => by
      rw [fderiv_add_const]
      exact fderiv_bandPlane_injective p
  isEmbedding := SmoothBandKit.isEmbedding_of _ ((add_left_injective _).comp bandFun_injective)

/-- The kinds: disk-leaves on the lower level, leaves on the upper one. -/
def levelKind (b : Bool) : ConstituentKind := cond b .leaf .diskLeaf

/-- Both kinds are a leaf or a disk-leaf. -/
theorem levelKind_cases (b : Bool) : levelKind b = .leaf ∨ levelKind b = .diskLeaf := by
  cases b <;> simp [levelKind]

/-- The clasper made of two disk-leaves joined by a band at height `0` and two leaves joined by a
band at height `1`, for the empty link of `ℂ × ℝ`. -/
def twoLevelClasper : Clasper link where
  Constituent := Fin 2 × Bool
  kind c := levelKind c.2
  Edge := Bool
  target x := (target ((), x.2), x.1)
  piece c := ⟨fun z => piece (levelKind c.2) c.1 z + (0, levelHeight c.2), by fun_prop⟩
  piece_tame c := by
    obtain ⟨T, hT, hT'⟩ := exists_thickening (levelKind c.2).model (BasicClasper.center c.1)
    refine ⟨⟨fun q => T q + (0, levelHeight c.2), by fun_prop⟩,
      (add_left_injective _).comp hT, fun z => ?_⟩
    show T _ + _ = piece (levelKind c.2) c.1 z + _
    rw [hT']
    rfl
  band e := raisedBand (levelHeight e)
  piece_injective := by
    rintro ⟨⟨c, b⟩, z⟩ ⟨⟨c', b'⟩, z'⟩ h
    have hb : b = b' := levelHeight_injective (by simpa [piece] using congrArg Prod.snd h)
    subst hb
    have h' : piece (levelKind b) c z = piece (levelKind b) c' z' := add_right_cancel h
    have hcz := piece_injective_of (S := fun _ => (levelKind b).model)
      (fun _ => model_subset_closedBall (levelKind_cases b)) (a₁ := ⟨c, z⟩) (a₂ := ⟨c', z'⟩) h'
    cases hcz
    rfl
  band_injective := by
    rintro ⟨b, p⟩ ⟨b', p'⟩ h
    have hb : b = b' :=
      levelHeight_injective (by simpa [raisedBand, bandFun] using congrArg Prod.snd h)
    subst hb
    exact Prod.ext rfl (bandFun_injective (add_right_cancel h))
  end_mem e b t := by
    obtain ⟨z, hz, hz'⟩ := exists_end (S := fun _ => (levelKind e).model)
      (fun _ => sphere_subset_model (levelKind_cases e)) b t
    exact ⟨z, hz, congrArg (· + ((0 : ℂ), levelHeight e)) hz'⟩
  band_meets e p c z h := by
    obtain ⟨c, b⟩ := c
    have hb : e = b :=
      levelHeight_injective (by simpa [raisedBand, bandFun, piece] using congrArg Prod.snd h)
    subst hb
    rcases band_meets_of (S := fun _ => (levelKind e).model)
      (fun _ => model_subset_closedBall (levelKind_cases e)) p c z (add_right_cancel h) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨h1, Prod.ext h2 rfl⟩
    · exact .inr ⟨h1, Prod.ext h2 rfl⟩
  mem_interior := by
    rw [ModelWithCorners.interior_eq_univ]
    exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  disjoint_link := ⟨fun _ _ x _ => isEmptyElim x, fun _ _ x => isEmptyElim x⟩
  diskLeaf_meets _ _ :=
    ⟨Set.finite_empty.subset fun _ ⟨x, _⟩ => isEmptyElim x, fun _ x _ => isEmptyElim x⟩
  card_ends c := by
    obtain ⟨c, b⟩ := c
    rw [Nat.card_eq_fintype_card]
    cases b <;> fin_cases c <;> rfl
  output c := absurd c.2 (by rcases levelKind_cases c.1.2 with h | h <;> simp [h])
  target_output c := absurd c.2 (by rcases levelKind_cases c.1.2 with h | h <;> simp [h])

/-- All points of a piece of the two-level clasper have the height of its level. -/
theorem twoLevelClasper_piece_snd (c : twoLevelClasper.Constituent)
    (z : (twoLevelClasper.kind c).model) :
    (twoLevelClasper.piece c z).2 = levelHeight c.2 :=
  zero_add _

/-- Two points in one component of the two-level clasper have the same height. -/
theorem twoLevelClasper_snd_eq (K : twoLevelClasper.Component) {p q : ℂ × ℝ}
    (hp : p ∈ K.carrier) (hq : q ∈ K.carrier) : p.2 = q.2 := by
  obtain ⟨x, -, hK⟩ := K.exists_eq
  have hsub : Prod.snd '' twoLevelClasper.surface ⊆ range levelHeight := by
    rintro _ ⟨_, hy, rfl⟩
    simp only [Clasper.surface, mem_union, mem_iUnion] at hy
    rcases hy with ⟨c, z, rfl⟩ | ⟨e, w, rfl⟩
    · exact ⟨c.2, (twoLevelClasper_piece_snd c z).symm⟩
    · exact ⟨e, by simp [twoLevelClasper, raisedBand, bandFun]⟩
  have hpre : IsPreconnected (Prod.snd '' K.carrier) :=
    (hK ▸ isPreconnected_connectedComponentIn).image _ continuous_snd.continuousOn
  have hfin : (Prod.snd '' K.carrier).Finite :=
    (finite_range levelHeight).subset ((image_mono (hK ▸ connectedComponentIn_subset _ _)).trans hsub)
  exact hfin.countable.isTotallyDisconnected _ Subset.rfl hpre (mem_image_of_mem _ hp)
    (mem_image_of_mem _ hq)

/-- Constituents in one component of the two-level clasper lie on one level. -/
theorem twoLevelClasper_level_eq (K : twoLevelClasper.Component)
    {c d : twoLevelClasper.Constituent} (hc : c ∈ K.constituents) (hd : d ∈ K.constituents) :
    c.2 = d.2 := by
  obtain ⟨z⟩ := (ConstituentKind.isConnected_model (twoLevelClasper.kind c)).nonempty.to_subtype
  obtain ⟨w⟩ := (ConstituentKind.isConnected_model (twoLevelClasper.kind d)).nonempty.to_subtype
  have h := twoLevelClasper_snd_eq K (hc (mem_range_self z)) (hd (mem_range_self w))
  rw [twoLevelClasper_piece_snd, twoLevelClasper_piece_snd] at h
  exact levelHeight_injective h

end PlaneClasper
