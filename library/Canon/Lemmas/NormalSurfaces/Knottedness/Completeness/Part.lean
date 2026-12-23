/-
Product parts read in a complex made of some cells of another.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.BoundarySurface
import Canon.Lemmas.NormalSurfaces.Knottedness.ProductSet
import Canon.Lemmas.NormalSurfaces.Knottedness.Relabel

/-!
# Parts of a complex

An injection of darts that commutes with the three maps and keeps kinds and marks shows one complex
as some of the cells of another, glued among themselves. A product part inside the image, its
Euler characteristic, marked verticals and outer chains are the same read in the part.

## Main definitions

* `PatternedComplex.IsPartMap`: such injections.

## Main results

* `IsPartMap.isProductSet`, `IsPartMap.baseEuler_eq`, `IsPartMap.isOuterChain` and the like.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles Finset

variable {X U : PatternedComplex}

/-- An injection of darts that commutes with the maps of two complexes and keeps kinds and marks. -/
structure IsPartMap (f : Fin X.size → Fin U.size) : Prop where
  /-- Different darts go to different darts. -/
  injective : Function.Injective f
  /-- The rotations correspond. -/
  rot : ∀ d, U.rot (f d) = f (X.rot d)
  /-- The flips correspond. -/
  flip : ∀ d, U.flip (f d) = f (X.flip d)
  /-- The gluings correspond. -/
  glue : ∀ d, U.glue (f d) = f (X.glue d)
  /-- The kinds are kept. -/
  kind : ∀ d, U.kind (f d) = X.kind d
  /-- The marks are kept. -/
  mark : ∀ d, U.mark (f d) = X.mark d

namespace IsPartMap

variable {f : Fin X.size → Fin U.size} (h : IsPartMap f)
include h

/-- The maps along rims correspond. -/
theorem next (d : Fin X.size) : U.next (f d) = f (X.next d) := by
  rw [next_apply, next_apply, h.flip, h.rot]

/-- The other darts in the boundary correspond. -/
theorem boundaryMate (d : Fin X.size) : U.boundaryMate (f d) = f (X.boundaryMate d) := by
  by_cases hd : X.kind d = .glued
  · rw [boundaryMate_of_glued hd, boundaryMate_of_glued ((h.kind d).trans hd)]
  · have hcirc : circleSetoid U.flip U.glue (f d) (f (X.boundaryMate d)) :=
      circleSetoid_le (r := Setoid.comap f (circleSetoid U.flip U.glue))
        (fun x => show circleSetoid U.flip U.glue (f x) (f (X.flip x)) from
          h.flip x ▸ circleSetoid_left _ _ _)
        (fun x => show circleSetoid U.flip U.glue (f x) (f (X.glue x)) from
          h.glue x ▸ circleSetoid_right _ _ _) (circleSetoid_boundaryMate d)
    refine ((eq_or_eq_boundaryMate (by rwa [h.kind]) ?_ hcirc).resolve_left ?_).symm
    · rw [h.kind]
      exact kind_boundaryMate_ne hd
    · exact fun he => boundaryMate_ne hd (h.injective he)

variable {V : Finset (Fin U.size)} {V' : Finset (Fin X.size)} (hV' : ∀ x, x ∈ V' ↔ f x ∈ V)
include hV'

/-- The cells of a product part correspond. -/
theorem mem_productDarts_iff (x : Fin X.size) :
    x ∈ X.productDarts V' ↔ f x ∈ U.productDarts V := by
  simp only [PatternedComplex.productDarts, mem_union, mem_image, hV']
  refine or_congr (or_congr Iff.rfl ⟨?_, ?_⟩) ⟨?_, ?_⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨f a, ha, h.rot a⟩
  · rintro ⟨b, hb, e⟩
    have e' : b = f (X.rot (X.rot x)) := by rw [← h.rot, ← h.rot, ← e, U.rot_rot_rot]
    exact ⟨_, e' ▸ hb, X.rot_rot_rot x⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨f a, ha, by rw [h.rot, h.rot]⟩
  · rintro ⟨b, hb, e⟩
    have e' : b = f (X.rot x) := by rw [← h.rot, ← e, U.rot_rot_rot]
    exact ⟨_, e' ▸ hb, by rw [X.rot_rot_rot]⟩

/-- **A product part is one in the part.** -/
theorem isProductSet (hV : U.IsProductSet V) : X.IsProductSet V' := by
  constructor <;> intro d hd <;> rw [hV'] at hd
  · rw [hV', ← h.flip]
    exact hV.flip_mem _ hd
  · refine h.injective ?_
    rw [← h.next, ← h.next, ← h.next, ← h.next]
    exact hV.rim _ hd
  · rw [hV', ← h.next, ← h.next]
    exact hV.next_next_mem _ hd
  · intro e
    refine hV.next_next_ne _ hd ?_
    rw [h.next, h.next, e]
  · rw [hV', ← h.next]
    exact hV.next_not_mem _ hd
  · rw [← h.kind, ← h.flip, ← h.next]
    exact hV.kind_end _ hd
  · intro hg
    rw [hV', ← h.glue]
    refine hV.glue_mem _ hd ?_
    rw [h.glue]
    exact (h.mem_productDarts_iff hV' _).1 hg

/-- Full ends are full in the part. -/
theorem hasFullEnds (hV : U.HasFullEnds V) : X.HasFullEnds V' := fun d hd => by
  rw [← h.mark, ← h.next, ← h.kind]
  exact hV _ ((hV' d).1 hd)

variable (hsub : ∀ v ∈ V, v ∈ Set.range f)
include hsub

/-- **The Euler characteristic of the base is that in the part.** -/
theorem baseEuler_eq (hX : X.IsProductSet V') (hU : U.IsProductSet V) :
    baseEuler hX = baseEuler hU := by
  classical
  let Φ : V' ≃ V := Equiv.ofBijective (fun x => ⟨f x, (hV' x).1 x.2⟩)
    ⟨fun x y e => Subtype.ext (h.injective (congrArg Subtype.val e)), fun y => by
      obtain ⟨x, hx⟩ := hsub y y.2
      exact ⟨⟨x, (hV' x).2 (hx ▸ y.2)⟩, Subtype.ext hx⟩⟩
  have hend : ∀ x, hU.endPerm (Φ x) = Φ (hX.endPerm x) := fun x => Subtype.ext (h.flip x)
  have hside : ∀ x, hU.sidePerm (Φ x) = Φ (hX.sidePerm x) := fun x => Subtype.ext (by
    show U.next (U.next (f x)) = f (X.next (X.next x))
    rw [h.next, h.next])
  have hglue : ∀ x, hU.gluePerm (Φ x) = Φ (hX.gluePerm x) := fun x => by
    refine Subtype.ext ?_
    show (if hd : U.glue (f x) ∈ V then (⟨_, hd⟩ : V) else Φ x).1 =
      f (if hd : X.glue x ∈ V' then (⟨_, hd⟩ : V') else x).1
    by_cases hd : X.glue x ∈ V'
    · have : U.glue (f x) ∈ V := by
        rw [h.glue]
        exact (hV' _).1 hd
      rw [dif_pos this, dif_pos hd]
      exact h.glue x
    · have : U.glue (f x) ∉ V := fun e => hd ((hV' _).2 (h.glue x ▸ e))
      rw [dif_neg this, dif_neg hd]
      rfl
  rw [baseEuler, baseEuler, numCircles_congr Φ (fun x => (hend x).symm) (fun x => (hglue x).symm),
    numCircles_congr Φ (fun x => (hside x).symm) (fun x => (hglue x).symm),
    numCircles_congr Φ (fun x => (hend x).symm) (fun x => (hside x).symm)]

/-- The marked verticals are those in the part. -/
theorem verticalMarks_eq : X.verticalMarks V' = U.verticalMarks V := by
  classical
  refine Finset.card_bij (fun x _ => f x) (fun x hx => ?_) (fun x _ y _ e => h.injective e)
    fun y hy => ?_
  · obtain ⟨hx, hk⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨(hV' x).1 hx, by rwa [h.kind, h.mark]⟩
  · obtain ⟨hy, hk⟩ := mem_filter.1 hy
    obtain ⟨x, rfl⟩ := hsub y hy
    rw [h.kind, h.mark] at hk
    exact ⟨x, mem_filter.2 ⟨(hV' x).2 hy, hk⟩, rfl⟩

/-- A connected base is connected in the part. -/
theorem isBaseConnected (hV : U.IsBaseConnected V) : X.IsBaseConnected V' := by
  intro d hd e he
  suffices key : ∀ a b, Relation.EqvGen (U.BaseStep V) a b →
      (a ∈ Set.range f ↔ b ∈ Set.range f) ∧
        ∀ x y, f x = a → f y = b → Relation.EqvGen (X.BaseStep V') x y from
    (key _ _ (hV _ ((hV' d).1 hd) _ ((hV' e).1 he))).2 d e rfl rfl
  intro a b hab
  induction hab with
  | rel a b hab =>
    obtain ⟨ha, hb, hab⟩ := hab
    refine ⟨iff_of_true (hsub a ha) (hsub b hb), ?_⟩
    rintro x y rfl rfl
    refine .rel _ _ ⟨(hV' x).2 ha, (hV' y).2 hb, ?_⟩
    rw [h.flip, h.next, h.next, h.glue] at hab
    exact hab.imp (fun e => h.injective e) (Or.imp (fun e => h.injective e) fun e => h.injective e)
  | refl a => exact ⟨Iff.rfl, fun x y hx hy => h.injective (hx.trans hy.symm) ▸ .refl _⟩
  | symm a b _ ih => exact ⟨ih.1.symm, fun x y hx hy => (ih.2 y x hy hx).symm⟩
  | trans a b c _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun x y hx hy => ?_⟩
    obtain ⟨z, hz⟩ := ih.1.1 ⟨x, hx⟩
    exact (ih.2 x z hx hz).trans _ _ _ (ih'.2 z y hz hy)

omit hV' hsub in
/-- **An outer chain in the image is one in the part.** -/
theorem isOuterChain {out : List (Fin X.size)} {closed : Bool}
    (ho : U.IsOuterChain (out.map f) closed) : X.IsOuterChain out closed where
  ne_nil := fun e => ho.ne_nil (by simp [e])
  nodup := by
    refine List.Nodup.of_map f ?_
    simpa [List.flatMap_map, List.map_flatMap, h.next, -next_apply] using ho.nodup
  kind o hx := by rw [← h.kind]; exact ho.kind _ (List.mem_map_of_mem hx)
  rim o hx := by
    refine h.injective ?_
    rw [← h.next, ← h.next, ← h.next, ← h.next]
    exact ho.rim _ (List.mem_map_of_mem hx)
  mark_ends o hx := by
    rw [← h.mark, ← h.mark, ← h.next, ← h.next]
    exact ho.mark_ends _ (List.mem_map_of_mem hx)
  follows p hp := by
    have := ho.follows (Prod.map f f p)
      (by rw [← List.map_tail, List.zip_map]; exact List.mem_map_of_mem hp)
    simp only [Prod.map_fst, Prod.map_snd, h.next, h.mark, h.boundaryMate] at this
    exact this.imp_right (h.injective ·)
  ends a ha z hz := by
    have := ho.ends (f a) (by simp [Option.mem_def.1 ha]) (f z) (by simp [Option.mem_def.1 hz])
    simp only [h.next, h.mark, h.boundaryMate, h.injective.eq_iff] at this
    exact this

end IsPartMap

end NormalSurfaces.Knottedness.PatternedComplex
