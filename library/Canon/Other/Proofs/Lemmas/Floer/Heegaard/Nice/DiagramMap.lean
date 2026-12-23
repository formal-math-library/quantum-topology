import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Admissible
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.SquareMap

/-!
# The combinatorial map of a transverse curve system

The darts with their edge involutions form a `SquareMap`. If the regions are polygons its faces
are the regions and every circle is crossed; if moreover each part off the alpha circles has a
base point, every dart is reached from a marked face without crossing an alpha edge.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.toSquareMap`: the map;
* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.sameFace_toSquareMap_iff`: faces are regions;
* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.isCovered_toSquareMap`: the covering;
* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.dartEquiv`: four darts for each alpha edge.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard.CurveSystem.CurveFrame

open Nice

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} (F : H.CurveFrame o)

/-- The other end of an edge is not the dart across it. -/
theorem edgeStep_ne_flipDart (a : Bool) (d : H.Dart) : F.edgeStep a d ≠ H.flipDart a d := by
  intro h
  obtain ⟨i, t, t', σ, v, -, -, hd, hd'⟩ := joined_edgeStep (F := F) a d
  have hv := (hd.flip_side.rep_eq (h ▸ hd')).2.2.1
  cases v <;> simp at hv

/-- The map of a transverse system, marked where the region has a base point. -/
@[simps]
def toSquareMap : SquareMap where
  Dart := H.Dart
  finite :=
    have := F.finite_crossings.to_subtype
    inferInstance
  sA := F.edgeStep true
  sB := F.edgeStep false
  fA := H.flipDart true
  fB := H.flipDart false
  parity d := decide (d.2.val % 2 = 1)
  marked d := ∃ i, H.base i ∈ H.regionSet (dartRegion F.isTransverse d)
  sA_sA := F.involutive_edgeStep true
  sB_sB := F.involutive_edgeStep false
  fA_fA d := Prod.ext rfl (flipSide_flipSide true d.2)
  fB_fB d := Prod.ext rfl (flipSide_flipSide false d.2)
  fA_fB d := Prod.ext rfl (flipSide_comm d.2)
  sA_fA := edgeStep_flipDart true
  sB_fB := edgeStep_flipDart false
  parity_sA d := by
    have := edgeStep_mod_two (F := F) true d
    simp only [← decide_not, decide_eq_decide]
    omega
  parity_sB d := by
    have := edgeStep_mod_two (F := F) false d
    simp only [← decide_not, decide_eq_decide]
    omega
  parity_fA d := by
    have := flipSide_mod_two true d.2
    show decide ((flipSide true d.2).val % 2 = 1) = !decide (d.2.val % 2 = 1)
    rw [← decide_not, decide_eq_decide]
    omega
  parity_fB d := by
    have := flipSide_mod_two false d.2
    show decide ((flipSide false d.2).val % 2 = 1) = !decide (d.2.val % 2 = 1)
    rw [← decide_not, decide_eq_decide]
    omega
  sA_ne_fA := F.edgeStep_ne_flipDart true
  sB_ne_fB := F.edgeStep_ne_flipDart false
  fA_ne_fB d h := (show ∀ q, flipSide true q ≠ flipSide false q by decide) d.2 (congrArg Prod.snd h)
  marked_sA d := by rw [dartRegion_edgeStep]
  marked_sB d := by rw [dartRegion_edgeStep]

/-- The side of a circle of a family on which a dart lies: the circle and the side. -/
def sideOf (a : Bool) (d : H.Dart) : Fin m × Bool :=
  ((F.exists_dartAt a d).choose, (F.exists_dartAt a d).choose_spec.choose_spec.choose_spec.choose)

variable {F}

omit [T2Space S] in
theorem DartAt.sideOf_eq {a : Bool} {i : Fin m} {t : ℝ} {σ v : Bool} {d : H.Dart}
    (h : F.DartAt a i t σ v d) : F.sideOf a d = (i, v) := by
  obtain ⟨h1, -, h3, -⟩ :=
    h.rep_eq (F.exists_dartAt a d).choose_spec.choose_spec.choose_spec.choose_spec
  exact Prod.ext h1 h3

theorem sideOf_edgeStep (a : Bool) (d : H.Dart) : F.sideOf a (F.edgeStep a d) = F.sideOf a d := by
  obtain ⟨i, t, t', σ, v, -, -, hd, hd'⟩ := joined_edgeStep (F := F) a d
  rw [hd.sideOf_eq, hd'.sideOf_eq]

omit [T2Space S] in
theorem sideOf_flipDart (a : Bool) (d : H.Dart) :
    F.sideOf a (H.flipDart (!a) d) = F.sideOf a d := by
  obtain ⟨i, t, σ, v, hd⟩ := F.exists_dartAt a d
  rw [hd.sideOf_eq, hd.flip_direction.sideOf_eq]

variable (F)

omit [T2Space S] in
/-- Each side of a crossed circle holds a dart. -/
theorem exists_sideOf_eq {a : Bool} {i : Fin m} (h : (F.times a i).Nonempty) (v : Bool) :
    ∃ d, F.sideOf a d = (i, v) := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨s, hs⟩ := F.exists_sign a i ht
  exact ⟨_, (hs true v).sideOf_eq⟩

omit [T2Space S] in
theorem exists_start (a : Bool) (p : H.crossings) :
    ∃ (d : H.Dart) (i : Fin m) (t : ℝ), d.1 = p ∧ F.DartAt a i t true true d := by
  obtain ⟨i, t, ht⟩ := F.exists_core_eq (a := a) ((mem_crossings_iff a).1 p.2).1
  obtain ⟨s, hs⟩ := F.exists_sign a i
    (show t ∈ F.times a i from show F.core a i t ∈ H.crossings from ht.symm ▸ p.2)
  exact ⟨_, i, t, Subtype.ext ht, hs true true⟩

/-- The dart at the start of the forward edge from a crossing, on the positive side. -/
def startDart (a : Bool) (p : H.crossings) : H.Dart :=
  (F.exists_start a p).choose

omit [T2Space S] in
theorem startDart_spec (a : Bool) (p : H.crossings) :
    ∃ (i : Fin m) (t : ℝ), (F.startDart a p).1 = p ∧ F.DartAt a i t true true (F.startDart a p) :=
  (F.exists_start a p).choose_spec

/-- The dart of the edge from a crossing at a given end, on a given side. -/
def edgeDart (a : Bool) : H.crossings × Bool × Bool → H.Dart
  | (p, e, f) =>
      let d := if e then F.edgeStep a (F.startDart a p) else F.startDart a p
      if f then H.flipDart a d else d

theorem edgeDart_injective (a : Bool) : Injective (F.edgeDart a) := by
  have hrep : ∀ p e f, ∃ i t, F.DartAt a i t (!e) (!f) (F.edgeDart a (p, e, f)) := by
    intro p e f
    obtain ⟨i, t, -, hd⟩ := F.startDart_spec a p
    obtain ⟨j, s, s', σ, v, -, -, hd₁, hd₁'⟩ := joined_edgeStep (F := F) a (F.startDart a p)
    obtain ⟨rfl, rfl, rfl, -⟩ := hd.rep_eq hd₁
    cases e <;> cases f
    exacts [⟨_, t, hd⟩, ⟨_, t, hd.flip_side⟩, ⟨_, s', hd₁'⟩, ⟨_, s', hd₁'.flip_side⟩]
  rintro ⟨p, e, f⟩ ⟨p', e', f'⟩ h
  obtain ⟨i, t, h1⟩ := hrep p e f
  obtain ⟨i', t', h2⟩ := hrep p' e' f'
  obtain ⟨-, he, hf, -⟩ := (h ▸ h1).rep_eq h2
  obtain rfl : e' = e := by simpa using he
  obtain rfl : f' = f := by simpa using hf
  have hflip : Injective (H.flipDart a) := fun x y hxy => by
    simpa [flipDart, flipSide_flipSide] using congrArg (H.flipDart a) hxy
  have hd : F.startDart a p = F.startDart a p' := by
    cases e' <;> cases f' <;> simp only [edgeDart, Bool.false_eq_true, if_false, if_true] at h
    exacts [h, hflip h, (F.involutive_edgeStep a).injective h,
      (F.involutive_edgeStep a).injective (hflip h)]
  obtain ⟨-, -, hp, -⟩ := F.startDart_spec a p
  obtain ⟨-, -, hp', -⟩ := F.startDart_spec a p'
  rw [← hp, ← hp', hd]

theorem edgeDart_bijective (a : Bool) : Bijective (F.edgeDart a) := by
  have := F.finite_crossings.fintype
  exact (Fintype.bijective_iff_injective_and_card _).2
    ⟨F.edgeDart_injective a, by simp [Fintype.card_prod]⟩

/-- Each edge of a family has four darts, and each dart is on one edge. -/
def dartEquiv (a : Bool) : H.crossings × Bool × Bool ≃ H.Dart :=
  Equiv.ofBijective _ (F.edgeDart_bijective a)

/-- The regions are polygons with a positive number of corners. -/
def _root_.Canon.Floer.Heegaard.CurveSystem.HasPolygonRegions (H : CurveSystem S m k)
    (o : ManifoldOrientation (𝓡 2) S) : Prop :=
  ∀ R : H.Region, ∃ n, 0 < n ∧ H.IsPolygonRegion o n R

omit [T2Space S] in
theorem _root_.Canon.Floer.Heegaard.CurveSystem.HasPolygonRegions.isDisc
    (h : H.HasPolygonRegions o) (R : H.Region) :
    Nonempty (H.regionSet R ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  (h R).choose_spec.2.1

variable {F}

/-- If the regions are polygons, each is the region of a dart. -/
theorem exists_dartRegion_eq (h : H.HasPolygonRegions o) (R : H.Region) :
    ∃ d, dartRegion F.isTransverse d = R := by
  classical
  have := F.finite_crossings.fintype
  obtain ⟨n, hn, hp⟩ := h R
  obtain ⟨d, hd⟩ := Finset.card_pos.1
    (show 0 < _ by rw [F.card_dartRegion_eq hp]; omega)
  exact ⟨d, (Finset.mem_filter.1 hd).2⟩

variable [CompactSpace S]

/-- If the regions are polygons, the faces of the map are the regions. -/
theorem sameFace_toSquareMap_iff (h : H.HasPolygonRegions o) {x y : H.Dart} :
    F.toSquareMap.SameFace x y ↔
      dartRegion F.isTransverse x = dartRegion F.isTransverse y := by
  refine ⟨fun hxy => ?_, fun hxy => ?_⟩
  · induction hxy with
    | refl => rfl
    | tail _ hs ih =>
      rcases hs with rfl | rfl
      exacts [ih.trans (dartRegion_edgeStep true _).symm,
        ih.trans (dartRegion_edgeStep false _).symm]
  · refine ((F.sameFace_of_isDisc (h.isDisc _) hxy.symm).mem_iff
      (T := {z | F.toSquareMap.SameFace x z}) fun a z hz => ?_).1 Relation.ReflTransGen.refl
    cases a
    exacts [hz.tail (Or.inr rfl), hz.tail (Or.inl rfl)]

/-- If the regions are polygons, every circle is crossed. -/
theorem times_nonempty (h : H.HasPolygonRegions o) [Finite H.Region]
    (hdense : closure H.complement = univ) (a : Bool) (i : Fin m) : (F.times a i).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hu : (0 : ℝ) ∉ F.times a i := hne ▸ notMem_empty _
  have hcl : F.core a i 0 ∈ closure (⋃ R : H.Region, H.regionSet R) :=
    closure_mono (fun y hy => mem_iUnion.2 ⟨_, mem_regionSet.2 ⟨hy, rfl⟩⟩)
      (hdense ▸ mem_univ _)
  rw [closure_iUnion_of_finite] at hcl
  obtain ⟨R, hR⟩ := mem_iUnion.1 hcl
  obtain ⟨v, hv⟩ := F.exists_sideMem_of_mem_closure hu hR
  obtain ⟨d, rfl⟩ := exists_dartRegion_eq (F := F) h R
  obtain ⟨d', ⟨-, t, σ, -, -, hd'⟩, -⟩ := F.exists_sameFace_onEdge (h.isDisc _) hu hv
  exact Set.notMem_empty t (hne ▸ hd'.mem_times)

/-- If the regions are polygons and each part off the alpha circles has a base point, every dart
is reached from a marked face without crossing alpha edges. -/
theorem isCovered_toSquareMap (h : H.HasPolygonRegions o) [Finite H.Region]
    (hdense : closure H.complement = univ) (hw : ∀ i, H.base i ∈ H.complement)
    (hbase : ∀ z ∉ H.alphaUnion, ∃ i, H.base i ∈ connectedComponentIn H.alphaUnionᶜ z) :
    F.toSquareMap.IsCovered := by
  intro x
  by_contra hx
  obtain ⟨d, hd, hb⟩ := F.exists_based_dart true hdense (fun R _ => h.isDisc R) hw hbase
    {y | ¬∃ j, F.toSquareMap.Reach j y} ⟨x, hx⟩
    (fun b y hy ⟨j, hj⟩ => hy ⟨j, hj.face (y := y) (by
      cases b
      exacts [Or.inr (F.involutive_edgeStep false y).symm,
        Or.inl (F.involutive_edgeStep true y).symm])⟩)
    fun y hy ⟨j, hj⟩ => hy ⟨j + 1, by
      have h' : F.toSquareMap.Reach (j + 1) (F.toSquareMap.fB (F.toSquareMap.fB y)) := hj.cross
      rwa [F.toSquareMap.fB_fB y] at h'⟩
  exact hd ⟨0, .marked hb⟩

end Canon.Floer.Heegaard.CurveSystem.CurveFrame

end
