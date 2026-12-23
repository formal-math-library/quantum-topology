import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.SingletonPieces
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.SeamAnnulus
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Puncture

/-!
# Cutting a closed seam into capped surfaces

Between markless diagrams a surface is `ω` times the surface cut along a seam with both sides
capped and a dot on the cap of the fringed side, plus `ω⁻¹` times the same with the dot on the
other cap.

## Main definitions

* `ClarkMorrisonWalker.DisorientedSurface.capSeam`.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.ofSurface_eq_capSeam`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open CategoryTheory BarNatan ComponentData Sum LocalPictures DottedDescent

variable {S T : DisorientedSmoothing}

namespace DisorientedSurface

variable (f : DisorientedSurface S T) (z : f.Seam)

/-- The atoms away from the seam cut. -/
def keptAtom : SurfaceAtom S T {w // w ≠ z} → SurfaceAtom S T f.Seam :=
  renameSeams Subtype.val

/-- Distinct atoms stay distinct. -/
theorem keptAtom_injective : Function.Injective (keptAtom f z) :=
  Function.injective_id.sumMap
    (Function.injective_id.sumMap (Subtype.val_injective.prodMap Function.injective_id))

/-- The atoms of a component are those kept and the sides of the seam cut on it. -/
theorem card_keptAtom_add (p : ComponentData (SurfaceAtom S T f.Seam)) :
    (p.comap (keptAtom f z)).boundary.card +
      (Finset.univ.filter fun b : Bool => inr (inr (z, b)) ∈ p.boundary).card =
        p.boundary.card := by
  classical
  rw [← Finset.card_image_of_injective _ (keptAtom_injective f z),
    ← Finset.card_image_of_injective (f := fun b => (inr (inr (z, b)) : SurfaceAtom S T f.Seam))
      _ fun a b h => by simpa using h, ← Finset.card_union_of_disjoint]
  · congr 1
    ext a
    simp only [Finset.mem_union, Finset.mem_image, mem_comap_boundary, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩) <;> exact hb
    · intro ha
      rcases a with a | a | ⟨w, b⟩
      · exact .inl ⟨inl a, ha, rfl⟩
      · exact .inl ⟨inr (inl a), ha, rfl⟩
      · by_cases hw : w = z
        · subst hw
          exact .inr ⟨b, ha, rfl⟩
        · exact .inl ⟨inr (inr (⟨w, hw⟩, b)), ha, rfl⟩
  · rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hb
    rcases b with b | b | ⟨w, j⟩ <;> simp [keptAtom, renameSeams] at hi
    exact w.2 hi.1.symm

variable [IsEmpty S.Mark] [IsEmpty T.Mark]

/-- The surface cut along a closed seam, both sides capped, with a dot on the cap of the side
`d`. -/
def capSeam (d : Bool) : DisorientedSurface S T where
  Seam := {w // w ≠ z}
  seamOf m := isEmptyElim m
  card_ends_le w := by simp [Finset.eq_empty_of_isEmpty]
  card_entries_eq w := by simp [Finset.eq_empty_of_isEmpty]
  regions := f.regions.map fun p =>
    ⟨(p.comap (keptAtom f z)).boundary,
      p.degree + 4 * (Finset.univ.filter fun b : Bool => inr (inr (z, b)) ∈ p.boundary).card,
      p.dots + if inr (inr (z, d)) ∈ p.boundary then 1 else 0⟩
  countP_eq_one a := by
    rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter,
      ← f.countP_eq_one (keptAtom f z a)]
    exact Multiset.countP_congr rfl fun p _ => propext (mem_comap_boundary _)
  isRegion q hq := by
    classical
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hq
    obtain ⟨g, hg⟩ := f.exists_degree_eq_of_markless hp
    refine isRegion_of_markless _ (g := g) ?_
    have := card_keptAtom_add f z p
    show _ + _ = 4 * (2 - 2 * (g : ℤ) - ((p.comap (keptAtom f z)).boundary.card : ℤ))
    rw [hg, ← this]
    push_cast
    ring

/-- The two sides of the seam cut among the kept atoms and two new circles. -/
def capAtom : SurfaceAtom S T f.Seam → SurfaceAtom S T {w // w ≠ z} ⊕ Bool :=
  Sum.elim (inl ∘ inl) (Sum.elim (inl ∘ inr ∘ inl)
    fun x => if h : x.1 = z then inr x.2 else inl (inr (inr (⟨x.1, h⟩, x.2))))

omit [IsEmpty S.Mark] [IsEmpty T.Mark] in
/-- Atoms are told apart. -/
theorem capAtom_eq_iff (a : SurfaceAtom S T f.Seam) (b : SurfaceAtom S T {w // w ≠ z} ⊕ Bool) :
    capAtom f z a = b ↔ a = Sum.elim (keptAtom f z) (fun i => inr (inr (z, i))) b := by
  constructor
  · rintro rfl
    rcases a with a | a | ⟨w, i⟩
    · rfl
    · rfl
    · by_cases h : w = z <;> simp [capAtom, keptAtom, renameSeams, h]
  · rintro rfl
    rcases b with (b | b | ⟨v, j⟩) | j
    · rfl
    · rfl
    · simp [capAtom, keptAtom, renameSeams, v.2]
    · simp [capAtom]

omit [IsEmpty S.Mark] [IsEmpty T.Mark] in
/-- Caps on the two new circles only add to the degrees and dots of the regions at the seam. -/
theorem amalgamate_capAtom (d : Bool) :
    (amalgamate (f.regions.map (ComponentData.map (capAtom f z)) +
        (Finset.univ : Finset Bool).val.map fun b =>
          (⟨{inr b}, 4, if b = d then 1 else 0⟩ :
            ComponentData (SurfaceAtom S T {w // w ≠ z} ⊕ Bool)))).map (comap inl) =
      f.regions.map fun p => ⟨(p.comap (keptAtom f z)).boundary,
        p.degree + 4 * (Finset.univ.filter fun b : Bool => inr (inr (z, b)) ∈ p.boundary).card,
        p.dots + if inr (inr (z, d)) ∈ p.boundary then 1 else 0⟩ := by
  rw [add_comm, amalgamate_singletons_add, Multiset.map_map, Multiset.map_map]
  · refine Multiset.map_congr rfl fun p _ => ?_
    have hmem : ∀ b : Bool, (inr b : SurfaceAtom S T {w // w ≠ z} ⊕ Bool) ∈
        p.boundary.image (capAtom f z) ↔ inr (inr (z, b)) ∈ p.boundary := fun b => by
      simp [Finset.mem_image, capAtom_eq_iff]
    refine ComponentData.ext (Finset.ext fun a => ?_) ?_ ?_
    · simp [capAtom_eq_iff]
    all_goals
      simp only [Function.comp_apply, comap_degree, comap_dots, map_boundary, map_degree,
        map_dots, Multiset.filter_map, Multiset.map_map, Finset.singleton_subset_iff, hmem,
        Function.comp_def]
      rw [← Finset.filter_val, ← Finset.sum_eq_multiset_sum]
      simp [Finset.sum_ite_eq', mul_comm, -Finset.mem_filter, Finset.mem_filter]
  · intro a
    rw [← f.countP_eq_one (Sum.elim (keptAtom f z) (fun i => inr (inr (z, i))) a)]
    induction f.regions using Multiset.induction with
    | empty => rfl
    | cons p s ih =>
      rw [Multiset.map_cons, Multiset.countP_cons, Multiset.countP_cons, ih]
      simp [capAtom_eq_iff]
  · intro q hq
    obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 hq
    exact ⟨_, rfl⟩

/-- The regions of a dotted pair of discs are discs. -/
theorem regions_dottedPair (d : Bool) : (dottedPair d).regions =
    (Finset.univ : Finset Bool).val.map fun b =>
      ⟨{inl b}, 4, if b = d then 1 else 0⟩ := by
  show (twoCircles false).regions.map _ = _
  rw [regions_twoCircles_false]
  cases d <;> rfl

/-- The surface with the seam opened, under a dotted pair of discs beside a product, is the
surface cut and capped. -/
theorem isHomeomorphic_openSeam_stack_dottedPair (d : Bool) :
    ((openSeam f z).stack (insertPicture T (dottedPair d))).IsHomeomorphic
      (capSeam f z d) := by
  classical
  let k : (openSeam f z).Seam ⊕ (dottedPair d).Seam → (capSeam f z d).Seam :=
    Sum.elim id fun e : Empty => e.elim
  refine isHomeomorphic_stack_insertPicture (capSeam f z d) k ?_ (fun w => ⟨inl w, rfl⟩) ?_
    (fun m => isEmptyElim m) (fun m => isEmptyElim m) ?_
  · rintro a b ⟨m, -⟩
    exact isEmptyElim (show Empty from m)
  · rintro (a | a) (b | b) h
    · obtain rfl : a = b := h
      exact .refl _
    all_goals first | exact Empty.elim a | exact Empty.elim b
  have hlow : ∀ p : ComponentData (SurfaceAtom S T f.Seam),
      (p.map (openAtom f z)).map (lowerPiece k) = p.map (capAtom f z) := fun p => by
    refine (ComponentData.map_map _ _ p).trans
      (congrArg (fun g => ComponentData.map g p) (funext fun a => ?_))
    rcases a with a | a | ⟨w, i⟩
    · rfl
    · rfl
    · show lowerPiece k (openAtom f z (inr (inr (w, i)))) = capAtom f z (inr (inr (w, i)))
      by_cases h : w = z
      · simp only [openAtom, capAtom, Sum.map_inr, Sum.elim_inr, dif_pos h]
        rfl
      · simp only [openAtom, capAtom, Sum.map_inr, Sum.elim_inr, dif_neg h]
        rfl
  refine (congrArg (fun X => (amalgamate X).map (comap inl)) (congrArg₂ (· + ·)
    (show (f.regions.map (ComponentData.map (openAtom f z))).map
        (ComponentData.map (lowerPiece k)) = f.regions.map (ComponentData.map (capAtom f z)) from
      (Multiset.map_map _ _ _).trans (Multiset.map_congr rfl fun p _ => hlow p))
    ((congrArg (Multiset.map _) (regions_dottedPair d)).trans (Multiset.map_map _ _ _)))).trans ?_
  refine (congrArg (fun X => (amalgamate (_ + X)).map (comap inl))
    (Multiset.map_congr rfl fun b _ => ?_)).trans (amalgamate_capAtom f z d)
  exact ComponentData.ext (Finset.image_singleton _ _) rfl rfl

variable {R : Type} [CommRing R] {ω : Rˣ} {rels : Set (DisorientedPicture R)}

/-- A surface is `ω` times the one cut along a seam with a dot on the fringed cap, plus `ω⁻¹`
times the one with a dot on the other cap. -/
theorem ofSurface_eq_capSeam (hrels : dottedNeckRelations R ω ⊆ rels) :
    (DisorientedLocalCob.ofSurface f :
      (DisorientedLocalCob.of S : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) =
      (ω : R) • DisorientedLocalCob.ofSurface (capSeam f z true) +
        ((ω⁻¹ : Rˣ) : R) • DisorientedLocalCob.ofSurface (capSeam f z false) := by
  rw [← ofSurface_congr (isHomeomorphic_openSeam_stack f z),
    ← DisorientedLocalCob.ofSurface_comp, ofSurface_insertPicture_seamAnnulus R ω hrels T,
    Preadditive.comp_add, Linear.comp_smul, Linear.comp_smul]
  refine congrArg₂ (· + ·) (congrArg _ ?_) (congrArg _ ?_) <;>
    exact (DisorientedLocalCob.ofSurface_comp _ _).trans
      (ofSurface_congr (isHomeomorphic_openSeam_stack_dottedPair f z _))

end DisorientedSurface

end Canon.ClarkMorrisonWalker

end
