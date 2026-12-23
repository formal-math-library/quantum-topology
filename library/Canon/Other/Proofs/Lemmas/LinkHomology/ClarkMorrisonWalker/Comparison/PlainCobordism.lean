import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Relabel
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.ClosedRegions
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.SeamedValue
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.LinearCobordism

/-!
# Surfaces without seams as abstract cobordisms

A cobordism between families of circles is a disoriented surface without seams. This respects
stacking and products, and a cobordism glued to a local picture goes to the surface glued to the
picture.

## Main definitions

* `ClarkMorrisonWalker.DisorientedSurface.plainSurface`.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.isHomeomorphic_plainSurface_comp`,
  `ClarkMorrisonWalker.DisorientedSurface.isHomeomorphic_insertPicture`;
* `ClarkMorrisonWalker.DisorientedSurface.seamedCoeff_plainSurface`.
-/

namespace Canon.ClarkMorrisonWalker

open BarNatan ComponentData LinkHomology Sum

variable {S T U M : DisorientedSmoothing}

namespace DisorientedSurface

/-- The labels of a cobordism between families of circles, ends forgotten. -/
def circleAtom {A B : Type} : A ⊕ (B ⊕ Fin 0) → A ⊕ B :=
  Sum.map id (Sum.elim id Fin.elim0)

/-- The atoms of a surface without seams at the labels of a cobordism. -/
def plainAtom : S.Circle ⊕ (T.Circle ⊕ Fin 0) → SurfaceAtom S T Empty :=
  Sum.map id (Sum.elim inl Fin.elim0)

/-- The atoms of circles are distinct. -/
theorem plainAtom_injective : Function.Injective (plainAtom (S := S) (T := T)) := by
  rintro (a | a | a) (b | b | b) h <;>
    first | exact a.elim0 | exact b.elim0 | simp [plainAtom] at h ⊢ <;> exact h

variable [IsEmpty S.Mark] [IsEmpty T.Mark]

/-- The surface without seams of a cobordism between the circles of two markless diagrams. -/
def plainSurface (f : Cobordism (Smoothing.ofCircles S.Circle) (Smoothing.ofCircles T.Circle)) :
    DisorientedSurface S T where
  Seam := Empty
  seamOf m := isEmptyElim m
  card_ends_le z := z.elim
  card_entries_eq z := z.elim
  regions := f.components.map fun p => (p.map plainAtom).scale 4
  countP_eq_one a := by
    rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
    rcases a with a | a | a
    · refine Eq.trans (Multiset.countP_congr rfl fun p _ => propext ?_) (f.countP_eq_one (inl a))
      exact plainAtom_injective.mem_finset_image (a := inl a)
    · refine Eq.trans (Multiset.countP_congr rfl fun p _ => propext ?_)
        (f.countP_eq_one (inr (inl a)))
      exact plainAtom_injective.mem_finset_image (a := inr (inl a))
    · exact a.1.elim
  isRegion p hp := by
    classical
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨g, hg⟩ := (ComponentData.isSurface_zero_iff _).1 (f.isSurface q hq)
    have : IsEmpty (BoundarySide S T) := inferInstance
    have hc : ∀ a, boundaryCurve (fun m => (isEmptyElim m : Empty))
        (a : SurfaceAtom S T Empty) = {a} := fun a => by
      ext b
      simp only [boundaryCurve, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      refine ⟨fun hab => ?_, fun hba => hba ▸ .refl _⟩
      induction hab with
      | rel a b hab => obtain ⟨x, -, -⟩ := hab; exact isEmptyElim x
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih'.trans ih
    refine ⟨fun x => isEmptyElim x, g, ?_⟩
    rw [funext hc, Finset.card_image_of_injective _ Finset.singleton_injective,
      Finset.eq_empty_of_isEmpty (regionSides _ _)]
    show 4 * q.degree + _ = 4 * (2 - 2 * (g : ℤ) - ((q.boundary.image plainAtom).card : ℤ))
    rw [Finset.card_image_of_injective _ plainAtom_injective]
    simp
    omega

instance (f : Cobordism (Smoothing.ofCircles S.Circle) (Smoothing.ofCircles T.Circle)) :
    IsEmpty (plainSurface f).Seam :=
  inferInstanceAs (IsEmpty Empty)

/-- The regions of the surface of a cobordism are its components. -/
theorem flat_plainSurface
    (f : Cobordism (Smoothing.ofCircles S.Circle) (Smoothing.ofCircles T.Circle)) :
    (plainSurface f).flat = (f.components.map (ComponentData.map circleAtom)).map (scale 4) := by
  refine (Multiset.map_map _ _ _).trans (Eq.trans ?_ (Multiset.map_map _ _ _).symm)
  refine Multiset.map_congr rfl fun p _ => ComponentData.ext ?_ rfl rfl
  show (p.boundary.image plainAtom).image flatAtom = p.boundary.image circleAtom
  rw [Finset.image_image]
  refine Finset.image_congr fun a _ => ?_
  rcases a with a | a | a
  exacts [rfl, rfl, a.elim0]

/-- The product cobordism goes to the product surface. -/
theorem isHomeomorphic_plainSurface_id (S : DisorientedSmoothing) [IsEmpty S.Mark] :
    (plainSurface (Cobordism.id (Smoothing.ofCircles S.Circle)) :
      DisorientedSurface S S).IsHomeomorphic (DisorientedSurface.refl S) := by
  classical
  have : IsEmpty (DisorientedSurface.refl S).Seam := inferInstanceAs (IsEmpty S.Mark)
  refine isHomeomorphic_of_flat ?_
  rw [flat_plainSurface]
  have hprod : (DisorientedSurface.refl S).flat =
      (Finset.univ.image fun c : S.Circle =>
        ({inl c, inr c} : Finset (S.Circle ⊕ S.Circle))).val.map fun B => ⟨B, 0, 0⟩ := by
    have himg : (Finset.univ.image fun a : S.Circle ⊕ S.Mark × Bool =>
        Sum.elim (fun c => ({inl c, inr (inl c)} : Finset (SurfaceAtom S S S.Mark)))
          (fun x => {inr (inr x), inr (inr (S.interval x))}) a) =
        Finset.univ.image fun c => {inl c, inr (inl c)} := by
      ext B
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨c | x, rfl⟩
        exacts [⟨c, rfl⟩, isEmptyElim x]
      · rintro ⟨c, rfl⟩; exact ⟨inl c, rfl⟩
    refine (Multiset.map_map _ _ _).trans ?_
    rw [himg, Finset.image_val_of_injOn, Finset.image_val_of_injOn, Multiset.map_map,
      Multiset.map_map]
    · refine Multiset.map_congr rfl fun c _ => ComponentData.ext ?_ rfl rfl
      show (({inl c, inr (inl c)} : Finset (SurfaceAtom S S S.Mark)).image
        (flatAtom (S := S) (T := S) (Z := S.Mark))) = ({inl c, inr c} : Finset _)
      ext b
      rw [Finset.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩
        rcases Finset.mem_insert.1 ha with rfl | ha
        · simp [flatAtom]
        · obtain rfl := Finset.mem_singleton.1 ha
          simp [flatAtom]
      · intro hb
        rcases Finset.mem_insert.1 hb with rfl | hb
        · exact ⟨inl c, Finset.mem_insert_self _ _, rfl⟩
        · obtain rfl := Finset.mem_singleton.1 hb
          exact ⟨inr (inl c), Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl⟩
    · intro a _ b _ h
      have := Finset.ext_iff.1 h (inl a)
      simpa using this
    · intro a _ b _ h
      have := Finset.ext_iff.1 h (inl a)
      simpa using this
  rw [hprod, Finset.image_val_of_injOn]
  · simp only [Cobordism.id_components, Cobordism.idComponents, Multiset.map_add,
      Multiset.map_map]
    rw [Finset.eq_empty_of_isEmpty (Finset.filter _ _), Finset.empty_val, Multiset.map_zero,
      add_zero]
    refine Multiset.map_congr rfl fun c _ => ComponentData.ext ?_ rfl rfl
    simp [Cobordism.cylinder, circleAtom, ComponentData.map, scale]
  · intro a _ b _ h
    have := Finset.ext_iff.1 h (inl a)
    simpa using this

variable [IsEmpty U.Mark]

/-- The stack of cobordisms goes to the stack of surfaces. -/
theorem isHomeomorphic_plainSurface_comp
    (f : Cobordism (Smoothing.ofCircles S.Circle) (Smoothing.ofCircles T.Circle))
    (g : Cobordism (Smoothing.ofCircles T.Circle) (Smoothing.ofCircles U.Circle)) :
    ((plainSurface f).stack (plainSurface g)).IsHomeomorphic (plainSurface (f.comp g)) := by
  classical
  refine isHomeomorphic_of_flat ?_
  let Φ : S.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ Fin 0)) → S.Circle ⊕ (T.Circle ⊕ U.Circle) :=
    Sum.map id (Sum.map id (Sum.elim id Fin.elim0))
  have hΦ : Function.Injective Φ := by
    rintro (a | a | a | a) (b | b | b | b) h <;>
      first | exact a.elim0 | exact b.elim0 | simp [Φ] at h ⊢ <;> exact h
  let Y := f.components.map (ComponentData.map (Cobordism.lowerIncl (U :=
      Smoothing.ofCircles U.Circle))) +
    g.components.map (ComponentData.map (Cobordism.upperIncl (S := Smoothing.ofCircles S.Circle)))
  have hp : (plainSurface f).flat.map (ComponentData.map lowerFlat) +
      (plainSurface g).flat.map (ComponentData.map upperFlat) =
        (Y.map (ComponentData.map Φ)).map (scale 4) := by
    simp only [flat_plainSurface, Y, Multiset.map_add, Multiset.map_map]
    congr 1 <;> refine Multiset.map_congr rfl fun p _ => ComponentData.ext ?_ rfl rfl <;>
    · show (p.boundary.image _).image _ = (p.boundary.image _).image _
      rw [Finset.image_image, Finset.image_image]
      refine Finset.image_congr fun a _ => ?_
      rcases a with a | a | a
      exacts [rfl, rfl, a.elim0]
  rw [flat_stack, hp, amalgamate_map_scale, amalgamate_map hΦ, flat_plainSurface]
  have hcomp : (f.comp g).components = (amalgamate Y).map (comap Cobordism.outerIncl) := rfl
  rw [hcomp]
  simp only [Multiset.map_map]
  refine Multiset.map_congr rfl fun p _ => ?_
  have hpull : (p.comap (Cobordism.outerIncl (S := Smoothing.ofCircles S.Circle)
      (T := Smoothing.ofCircles T.Circle) (U := Smoothing.ofCircles U.Circle))).map circleAtom =
      (p.map Φ).comap (outerFlat (S := S) (T := T) (U := U)) := by
    refine map_comap_of_pullback (Cobordism.outerIncl (S := Smoothing.ofCircles S.Circle)
      (T := Smoothing.ofCircles T.Circle) (U := Smoothing.ofCircles U.Circle)) ?_ ?_ p
    · rintro (a | a | a)
      exacts [rfl, rfl, a.elim0]
    · rintro (a | a | a | a) (b | b) h <;> simp [Φ, outerFlat] at h
      exacts [⟨inl a, rfl, congrArg inl h⟩, ⟨inr (inl a), rfl, congrArg inr h⟩, a.elim0]
  simp only [Function.comp_apply]
  rw [hpull]
  exact ComponentData.ext rfl rfl rfl

/-- The value of a surface without seams is that of its cobordism. -/
theorem seamedCoeff_plainSurface {R : Type*} [CommRing R] (ω : Rˣ)
    (f : Cobordism (Smoothing.ofCircles S.Circle) (Smoothing.ofCircles T.Circle))
    (x : S.Circle → KhovanovLabel) (y : T.Circle → KhovanovLabel) :
    (plainSurface f).seamedCoeff ω x y = cobordismCoeff R f x y := by
  classical
  have : IsEmpty (plainSurface f).Seam := inferInstance
  rw [seamedCoeff, Fintype.sum_unique, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
    cobordismCoeff]
  have hreg : (plainSurface f).seamRegions =
      f.components.map (ComponentData.map plainAtom) := by
    refine (Multiset.map_map _ _ _).trans (Multiset.map_congr rfl fun p _ => ?_)
    refine ComponentData.ext rfl ?_ rfl
    show 4 * p.degree / 4 = p.degree
    omega
  rw [hreg]
  refine (stateValue_map plainAtom_injective _ _).trans ?_
  refine stateValue_congr fun p _ a _ => ?_
  rcases a with a | a | a
  exacts [rfl, rfl, a.elim0]

variable [IsEmpty M.Mark]

/-- A picture without seams glued beside a product is the glued cobordism. -/
theorem isHomeomorphic_insertPicture {Q : DisorientedSurface M DisorientedSmoothing.empty}
    {P : Cobordism (Smoothing.ofCircles M.Circle) Smoothing.empty}
    (hQ : Q.IsHomeomorphic (plainSurface P)) :
    (insertPicture T Q).IsHomeomorphic
      (plainSurface (Cobordism.sideBySide (Cobordism.id (Smoothing.ofCircles T.Circle)) P)) := by
  classical
  rw [insertPicture_eq_relabel]
  refine ((((isHomeomorphic_plainSurface_id T).symm).sideBySide hQ).relabel _ _).trans ?_
  let W : DisorientedSurface (DisorientedSmoothing.disjointUnion T M) T :=
    ((plainSurface (Cobordism.id (Smoothing.ofCircles T.Circle)) :
      DisorientedSurface T T).sideBySide (plainSurface P)).relabel (Relabelling.refl _)
        (Relabelling.sumEmpty T)
  show W.IsHomeomorphic _
  have : IsEmpty W.Seam := inferInstanceAs (IsEmpty (Empty ⊕ Empty))
  refine isHomeomorphic_of_flat ?_
  rw [flat_plainSurface]
  simp only [W, flat, DisorientedSurface.relabel, DisorientedSurface.sideBySide, plainSurface,
    Cobordism.sideBySide, Multiset.map_add, Multiset.map_map]
  congr 1 <;> refine Multiset.map_congr rfl fun q _ => ComponentData.ext ?_ rfl rfl <;>
  · show ((((q.boundary.image _).image _).image _).image _) = (q.boundary.image _).image _
    simp only [Finset.image_image]
    refine Finset.image_congr fun a _ => ?_
    rcases a with a | a | a
    all_goals first | exact a.elim0 | rfl

end DisorientedSurface

end Canon.ClarkMorrisonWalker
