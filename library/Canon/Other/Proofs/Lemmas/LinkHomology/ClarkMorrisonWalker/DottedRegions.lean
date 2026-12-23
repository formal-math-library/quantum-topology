import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Regluing
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.LinearCobordism

/-!
# A dot on a region

A dot is put on the region through a given atom, and
when surfaces are stacked it stays on the glued region.

## Main definitions

* `ClarkMorrisonWalker.DisorientedSurface.addDot`.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.isHomeomorphic_stack_addDot`.
-/

namespace Canon.BarNatan

open ComponentData

variable {A A' : Type*} [DecidableEq A]

/-- One more dot on a component that contains the atom. -/
def ComponentData.dotAt (a : A) (p : ComponentData A) : ComponentData A :=
  if a ∈ p.boundary then ⟨p.boundary, p.degree, p.dots + 1⟩ else p

theorem ComponentData.dotAt_boundary (a : A) (p : ComponentData A) :
    (p.dotAt a).boundary = p.boundary := by
  unfold ComponentData.dotAt
  split_ifs <;> rfl

theorem ComponentData.dotAt_degree (a : A) (p : ComponentData A) :
    (p.dotAt a).degree = p.degree := by
  unfold ComponentData.dotAt
  split_ifs <;> rfl

/-- A dot on a piece is a dot on the component into which it is glued. -/
theorem amalgamate_dotAt_cons {a : A} {p : ComponentData A} (ha : a ∈ p.boundary)
    (X : Multiset (ComponentData A)) :
    amalgamate (p.dotAt a ::ₘ X) = (amalgamate (p ::ₘ X)).map (dotAt a) := by
  have hm : ∀ q, Meets (p.dotAt a) q ↔ Meets p q := fun q => by simp [Meets, dotAt_boundary]
  have h : ∀ q : ComponentData A, amalgamate (q ::ₘ X) = insertComponent q (amalgamate X) :=
    fun q => by simp [amalgamate]
  rw [h, h, insertComponent, insertComponent, Multiset.map_cons]
  simp only [hm]
  refine congrArg₂ Multiset.cons ?_ ?_
  · refine Eq.trans ?_ (if_pos (Finset.mem_union_left _ ha)).symm
    rw [dotAt, if_pos ha]
    exact ComponentData.ext rfl rfl (Nat.add_right_comm _ _ _)
  · refine ((Multiset.map_congr rfl fun q hq => if_neg fun haq => ?_).trans
      (Multiset.map_id' _)).symm
    exact (Multiset.mem_filter.1 hq).2 (meets_iff.2 ⟨a, ha, haq⟩)

/-- Renaming the atoms keeps the dot with its atom, if no two pieces are confused. -/
theorem ComponentData.map_dotAt [DecidableEq A'] (f : A → A') {a : A} {p : ComponentData A}
    (h : f a ∈ (p.map f).boundary → a ∈ p.boundary) :
    (p.dotAt a).map f = (p.map f).dotAt (f a) := by
  by_cases ha : a ∈ p.boundary
  · rw [dotAt, if_pos ha, dotAt, if_pos (show f a ∈ (p.map f).boundary from
      Finset.mem_image_of_mem f ha)]
    rfl
  · rw [dotAt, if_neg ha, dotAt, if_neg (mt h ha)]

/-- Forgetting atoms keeps the dot, read at an atom of the same component. -/
theorem ComponentData.comap_dotAt [DecidableEq A'] [Fintype A'] (f : A' → A) {a : A} {b : A'}
    {p : ComponentData A} (h : a ∈ p.boundary ↔ f b ∈ p.boundary) :
    (p.dotAt a).comap f = (p.comap f).dotAt b := by
  by_cases ha : a ∈ p.boundary
  · rw [dotAt, if_pos ha, dotAt, if_pos ((mem_comap_boundary f).2 (h.1 ha))]
    rfl
  · rw [dotAt, if_neg ha, dotAt, if_neg fun hb => ha (h.2 ((mem_comap_boundary f).1 hb))]

end Canon.BarNatan

noncomputable section

namespace Canon.ClarkMorrisonWalker

open BarNatan ComponentData Sum

variable {S T U : DisorientedSmoothing}

namespace DisorientedSurface

/-- The surface with one more dot on the region through an atom. -/
def addDot (Y : DisorientedSurface S T) (a : SurfaceAtom S T Y.Seam) :
    DisorientedSurface S T where
  Seam := Y.Seam
  seamOf := Y.seamOf
  card_ends_le := Y.card_ends_le
  card_entries_eq := Y.card_entries_eq
  regions := Y.regions.map (dotAt a)
  countP_eq_one b := by
    rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter, ← Y.countP_eq_one b]
    simp only [dotAt_boundary]
  isRegion p hp := by
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    have := Y.isRegion q hq
    simp only [IsRegion, regionSides, dotAt_boundary, dotAt_degree] at this ⊢
    exact this

/-- Homeomorphic surfaces with a dot at corresponding atoms are homeomorphic. -/
theorem isHomeomorphic_addDot {Y Y' : DisorientedSurface S T} (e : Y.Seam ≃ Y'.Seam)
    (he : ∀ m, e (Y.seamOf m) = Y'.seamOf m)
    (hreg : Y.regions.map (ComponentData.map (renameSeams e)) = Y'.regions)
    (a : SurfaceAtom S T Y.Seam) :
    (Y.addDot a).IsHomeomorphic (Y'.addDot (renameSeams e a)) := by
  refine ⟨e, he, ?_⟩
  show (Y.regions.map _).map _ = Y'.regions.map _
  rw [← hreg]
  refine (Multiset.map_map _ _ _).trans (Eq.trans ?_ (Multiset.map_map _ _ _).symm)
  refine Multiset.map_congr rfl fun p _ => map_dotAt _ fun h => ?_
  obtain ⟨c, hc, hca⟩ := Finset.mem_image.1 h
  have hinj : Function.Injective (renameSeams (S := S) (T := T) e) := Function.injective_id.sumMap
    (Function.injective_id.sumMap (e.injective.prodMap Function.injective_id))
  exact hinj hca ▸ hc

/-- A dot above stays on the glued region. -/
theorem isHomeomorphic_stack_addDot (f : DisorientedSurface S T) (g : DisorientedSurface T U)
    (a : SurfaceAtom T U g.Seam) (b : SurfaceAtom S U (f.StackedSeam g))
    (h : GluedTogether (stackPieces f g) (upperAtom f g a) (outerAtom f g b)) :
    (f.stack (g.addDot a)).IsHomeomorphic ((f.stack g).addDot b) := by
  obtain ⟨p, hp, hap⟩ := Multiset.countP_pos.1 (Nat.one_pos.trans_eq (g.countP_eq_one a).symm)
  obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem hp
  have hR' : ∀ q ∈ R, a ∉ q.boundary := by
    have := g.countP_eq_one a
    rw [hR, Multiset.countP_cons, if_pos hap] at this
    exact Multiset.countP_eq_zero.1 (Nat.succ.inj this)
  have hRmap : R.map (dotAt a) = R :=
    (Multiset.map_congr rfl fun q hq => if_neg (hR' q hq)).trans (Multiset.map_id' _)
  set L := upperAtom f g
  have hpieces : stackPieces f (g.addDot a) =
      (p.map L).dotAt (L a) ::ₘ (f.regions.map (ComponentData.map (lowerAtom f g)) +
        R.map (ComponentData.map L)) := by
    show _ + ((g.regions.map (dotAt a)).map (ComponentData.map L)) = _
    rw [hR, Multiset.map_cons, Multiset.map_cons, map_dotAt L fun _ => hap, hRmap]
    exact Multiset.add_cons _ _ _
  have hX : amalgamate (stackPieces f (g.addDot a)) =
      (amalgamate (stackPieces f g)).map (dotAt (L a)) := by
    rw [hpieces]
    refine (amalgamate_dotAt_cons (Finset.mem_image_of_mem L hap) _).trans
      (congrArg (fun X => (amalgamate X).map (dotAt (L a))) ?_)
    rw [stackPieces, hR, Multiset.map_cons]
    exact (Multiset.add_cons _ _ _).symm
  refine ⟨Equiv.refl _, fun _ => rfl, ?_⟩
  show ((amalgamate (stackPieces f (g.addDot a))).map (comap (outerAtom f g))).map _ =
    ((amalgamate (stackPieces f g)).map (comap (outerAtom f g))).map (dotAt b)
  refine (congrArg (fun X => Multiset.map _ (Multiset.map _ X)) hX).trans
    ((Multiset.map_map _ _ _).trans ((Multiset.map_map _ _ _).trans
      (Eq.trans ?_ (Multiset.map_map _ _ _).symm)))
  refine Multiset.map_congr rfl fun Q hQ => ?_
  have : renameSeams (S := S) (T := U) (Equiv.refl (f.StackedSeam g)) = id := by
    funext x; rcases x with x | x | x <;> rfl
  refine Eq.trans (show ComponentData.map (renameSeams (Equiv.refl (f.StackedSeam g)))
    ((Q.dotAt (L a)).comap (outerAtom f g)) = (Q.dotAt (L a)).comap (outerAtom f g) by
      rw [this]; exact ComponentData.map_id _) ?_
  exact comap_dotAt _ (h Q hQ)

end DisorientedSurface

end Canon.ClarkMorrisonWalker

end
