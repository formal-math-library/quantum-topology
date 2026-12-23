import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.CircleChainMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.ExtendedSpanned
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.NewCircle
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StateIso
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.DottedRegions
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Puncture

/-!
# A surface coloured with one circle reversed

Let a surface between families of circles be coloured false below, and above false but on one
circle. Then it is a surface coloured false followed by the cylinder with one seam on that circle,
and cutting this seam gives: if `ω ^ 2 = -1`, the surface is a unit times the plain surface that
joins as it does less that with the circle cut off by a punctured torus.

## Main results

* `ClarkMorrisonWalker.ofSurface_plainSurface_addTube`;
* `ClarkMorrisonWalker.exists_unit_ofSurface_eq_flipped`.
-/

noncomputable section

open scoped Classical

namespace Canon.BarNatan.Cobordism

open ComponentData Sum

variable {n : ℕ}

/-- A tube lowers the degree by two. -/
theorem degree_addTube {S T : Smoothing n} (f : Cobordism S T) (a b : Atom S T) :
    (f.addTube a b).degree = f.degree - 2 := by
  have key : ∀ φ : ComponentData (Atom S T) → ℤ,
      (∀ p q, φ (p + q) = φ p + φ q) → φ 0 = 0 →
      ((f.addTube a b).components.map φ).sum = φ (bridge a b) + (f.components.map φ).sum := by
    intro φ hadd hzero
    show ((insertComponent (bridge a b) f.components).map φ).sum = _
    rw [insertComponent, Multiset.map_cons, Multiset.sum_cons, hadd, add_assoc]
    refine congrArg (φ (bridge a b) + ·) ?_
    have hs : ∀ F : Multiset (ComponentData (Atom S T)), φ F.sum = (F.map φ).sum := fun F => by
      induction F using Multiset.induction with
      | empty => simpa using hzero
      | cons p F ih => simp [hadd, ih]
    rw [hs, ← Multiset.sum_add, ← Multiset.map_add, Multiset.filter_add_not]
  have hd := key ComponentData.degree (fun _ _ => rfl) rfl
  have he := key (fun p => (p.dots : ℤ)) (fun _ _ => Nat.cast_add _ _) rfl
  simp only [degree, Nat.cast_multiset_sum, Multiset.map_map, Function.comp_def]
  rw [hd, he, show (bridge a b).degree = -2 from rfl, show (bridge a b).dots = 0 from rfl]
  push_cast
  ring

/-- Links with the same classes span the same surface. -/
theorem spanned_eq_of_linkClass_eq {S T : Smoothing 0} {L L' : S.Circle → T.Circle → Prop}
    (h : ∀ C C', L C C' → linkClass L' (inl C) = linkClass L' (inr (inl C')))
    (h' : ∀ C C', L' C C' → linkClass L (inl C) = linkClass L (inr (inl C')))
    (handles : Atom S T → ℕ) : spanned L handles = spanned L' handles := by
  have e : (linkClass L : Atom S T → _) = linkClass L' := funext fun a => Finset.ext fun b =>
    ⟨fun hb => (linkClass_eq_iff L').1 (label_eq_of_mem_linkClass L h hb),
      fun hb => (linkClass_eq_iff L).1 (label_eq_of_mem_linkClass L' h' hb)⟩
  exact Cobordism.ext (by simp only [spanned, e])

end Canon.BarNatan.Cobordism

namespace Canon.ClarkMorrisonWalker

open CategoryTheory BarNatan BarNatan.ComponentData LinkHomology Sum DisorientedSurface

variable {R : Type} [CommRing R] {ω : Rˣ} {rels : Set (DisorientedPicture R)}

/-- A tube on a plain surface is the two ways of putting a dot at one of its ends. -/
theorem ofSurface_plainSurface_addTube {S T : DisorientedSmoothing} [IsEmpty S.Mark]
    [IsEmpty T.Mark] (hrels : dottedNeckRelations R ω ⊆ rels)
    (g : Cobordism (Smoothing.ofCircles S.Circle) (Smoothing.ofCircles T.Circle))
    (a b : Atom (Smoothing.ofCircles S.Circle) (Smoothing.ofCircles T.Circle)) :
    (DisorientedLocalCob.ofSurface (plainSurface (g.addTube a b)) :
      (DisorientedLocalCob.of S : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of T) =
      DisorientedLocalCob.ofSurface ((plainSurface g).addDot (plainAtom a)) +
        DisorientedLocalCob.ofSurface ((plainSurface g).addDot (plainAtom b)) := by
  have hreg : (g.addTube a b).components.map (fun p => (p.map plainAtom).scale 4) =
      insertComponent ⟨{plainAtom a, plainAtom b}, -8, 0⟩
        (g.components.map fun p => (p.map (plainAtom (S := S) (T := T))).scale 4) := by
    show (insertComponent (bridge a b) g.components).map (scale 4 ∘ ComponentData.map plainAtom) =
      insertComponent _ (g.components.map (scale 4 ∘ ComponentData.map plainAtom))
    rw [← g.isSeparated.amalgamate_cons, ← Multiset.map_map, ← Multiset.map_map,
      ← amalgamate_map plainAtom_injective, ← amalgamate_map_scale, Multiset.map_cons,
      Multiset.map_cons, amalgamate, Multiset.foldr_cons, ← amalgamate, amalgamate_map_scale,
      amalgamate_map plainAtom_injective, g.isSeparated.amalgamate_eq]
    refine congrArg (insertComponent · _) (ComponentData.ext ?_ rfl rfl)
    simp [bridge, ComponentData.scale]
  refine ofSurface_neckCut hrels (Y := plainSurface g) (H := plainSurface (g.addTube a b))
    (Equiv.refl Empty) (fun m => isEmptyElim m) (fun t => cond t (plainAtom a) (plainAtom b)) ?_
  have hid : (renameSeams (Equiv.refl Empty) : SurfaceAtom S T Empty → _) = id := by
    funext x; rcases x with x | x | x <;> rfl
  refine hreg.trans (congrArg₂ insertComponent (ComponentData.ext ?_ rfl rfl) ?_)
  · show _ = Finset.univ.image (renameSeams (Equiv.refl Empty) ∘ _)
    rw [hid]
    ext x
    simp only [Fintype.univ_bool, Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
      Finset.mem_singleton]
    exact Iff.rfl
  · refine ((Multiset.map_congr rfl fun p _ => ?_).trans (Multiset.map_id _)).symm
    exact (congrArg (ComponentData.map · p) hid).trans (ComponentData.map_id p)

variable {X X' : Type} [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] (z : X')

/-- Between families of circles, the colours false but on one circle. -/
abbrev flipColour : X' → Bool := fun x => decide (x = z)

/-- The label of an atom of the product with one circle cut off. -/
def cutOffPiece : Atom (Smoothing.ofCircles X') (Smoothing.ofCircles X') → X' × Bool :=
  Sum.elim (fun x => (x, false)) (Sum.elim (fun x => (x, flipColour z x)) Fin.elim0)

/-- The product with one circle cut off into two discs. -/
abbrev cutOff : Cobordism (Smoothing.ofCircles X') (Smoothing.ofCircles X') :=
  Cobordism.spanned (fun x x' : X' => x = x' ∧ x' ≠ z) fun _ => 0

/-- The atoms of a piece of the cylinder with a seam on one circle. -/
abbrev flipFibre (q : X' × Bool) : Finset (SurfaceAtom (DisorientedSmoothing.ofCircles X')
    (DisorientedSmoothing.ofCircles X') {x : X' // flipColour z x = true}) :=
  {a | cylinderPiece (S := DisorientedSmoothing.ofCircles X') (Equiv.refl X') (flipColour z) a = q}

/-- The atoms that are left of a piece when the seam is cut are those of the piece cut off. -/
theorem image_comap_flipFibre (zz : {x : X' // flipColour z x = true})
    (e : {w // w ≠ zz} → Empty) (q : X' × Bool) :
    ((⟨flipFibre z q, 0, 0⟩ : ComponentData _).comap
        (renameSeams fun w : {w // w ≠ zz} => w.1)).boundary.image (renameSeams e) =
      (Finset.univ.filter fun a => cutOffPiece z a = q).image
        (plainAtom (S := DisorientedSmoothing.ofCircles X')
          (T := DisorientedSmoothing.ofCircles X')) := by
  ext x
  simp only [Finset.mem_image, mem_comap_boundary, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases y with y | y | y
    · exact ⟨inl y, hy, rfl⟩
    · exact ⟨inr (inl y), hy, rfl⟩
    · exact (e y.1).elim
  · rintro ⟨y, hy, rfl⟩
    rcases y with y | y | y
    · exact ⟨inl y, hy, rfl⟩
    · exact ⟨inr (inl y), hy, rfl⟩
    · exact y.elim0

/-- A piece of the cylinder with a seam on one circle, when the seam is cut, is a piece of the
product with the circle cut off. -/
theorem capSeam_flip_region {zz : {x : X' // flipColour z x = true}} (d : Bool)
    (e : {w // w ≠ zz} ≃ Empty) (q : X' × Bool) :
    ComponentData.map (renameSeams e)
      (⟨((⟨flipFibre z q, 0, 0⟩ : ComponentData _).comap
          (renameSeams fun w : {w // w ≠ zz} => w.1)).boundary,
        4 * (2 - (((flipFibre z q).image (boundaryCurve (S := DisorientedSmoothing.ofCircles X')
            (T := DisorientedSmoothing.ofCircles X')
            (Sum.elim (fun m => m.elim) fun m => isEmptyElim m))).card : ℤ)) -
          ((Finset.univ.filter fun x => cylinderPiece (S := DisorientedSmoothing.ofCircles X')
              (Equiv.refl X') (flipColour z)
              (sideAtom (S := DisorientedSmoothing.ofCircles X')
                (T := DisorientedSmoothing.ofCircles X')
                (Sum.elim (fun m => m.elim) fun m => isEmptyElim m) x) = q).card : ℤ) +
          4 * ((Finset.univ.filter fun b : Bool => inr (inr (zz, b)) ∈ flipFibre z q).card : ℤ),
        0 + if inr (inr (zz, d)) ∈ flipFibre z q then 1 else 0⟩ : ComponentData _) =
      dotAt (plainAtom (S := DisorientedSmoothing.ofCircles X')
          (T := DisorientedSmoothing.ofCircles X') (cond d (inl z) (inr (inl z))))
        ((ComponentData.map (plainAtom (S := DisorientedSmoothing.ofCircles X')
            (T := DisorientedSmoothing.ofCircles X'))
          (⟨Finset.univ.filter fun a => cutOffPiece z a = q,
            2 - ((Finset.univ.filter fun a => cutOffPiece z a = q).card : ℤ), 0⟩ :
              ComponentData _)).scale 4) := by
  have hbd := image_comap_flipFibre z zz e q
  refine ComponentData.ext ?_ ?_ ?_
  · rw [dotAt_boundary]
    exact hbd
  · have hcard := congrArg Finset.card hbd
    rw [Finset.card_image_of_injective _ (show Function.Injective (renameSeams e) from
        Function.injective_id.sumMap (Function.injective_id.sumMap
          (e.injective.prodMap Function.injective_id))),
      Finset.card_image_of_injective _ plainAtom_injective] at hcard
    have hadd := (congrArg (· + _) hcard).symm.trans
      (card_keptAtom_add (colourCylinder (S := DisorientedSmoothing.ofCircles X') (Equiv.refl X')
        (flipColour z)) zz (⟨flipFibre z q, 0, 0⟩ : ComponentData _))
    rw [dotAt_degree, ComponentData.map_degree, Finset.card_image_of_injective _ fun u v h => ?_,
      Finset.eq_empty_of_isEmpty (Finset.univ.filter fun x => _), Finset.card_empty]
    · show 4 * (2 - ((flipFibre z q).card : ℤ)) - ((0 : ℕ) : ℤ) + 4 * _ = 4 * (2 - _)
      have hadd' : (Finset.univ.filter fun a => cutOffPiece z a = q).card +
          (Finset.univ.filter fun b : Bool => inr (inr (zz, b)) ∈ flipFibre z q).card =
            (flipFibre z q).card := by
        refine Eq.trans (congrArg (_ + ·) (congrArg Finset.card ?_)) (hadd.trans rfl)
        exact Finset.filter_congr fun _ _ => Iff.rfl
      omega
    · have : IsEmpty (BoundarySide (DisorientedSmoothing.ofCircles X')
          (DisorientedSmoothing.ofCircles X')) := inferInstance
      rw [boundaryCurve_eq_singleton_of_forall fun x => this.elim x,
        boundaryCurve_eq_singleton_of_forall fun x => this.elim x] at h
      exact Finset.singleton_inj.1 h
  · have hdot : inr (inr (zz, d)) ∈ flipFibre z q ↔
        cutOffPiece z (cond d (inl z) (inr (inl z))) = q := by
      obtain ⟨w, hw⟩ := zz
      obtain rfl : w = z := of_decide_eq_true hw
      cases d <;> refine Finset.mem_filter.trans ?_ <;>
        simp [cutOffPiece, cylinderPiece, flipColour]
    show 0 + _ = _
    simp only [dotAt, scale, map_boundary, hdot, plainAtom_injective.mem_finset_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> rfl

/-- The cylinder with a seam on one circle, cut along it with a dot on a cap, is the product with
the circle cut off and a dot on one of its discs. -/
theorem isHomeomorphic_capSeam_flip (d : Bool) :
    (capSeam (colourCylinder (S := DisorientedSmoothing.ofCircles X') (Equiv.refl X')
        (flipColour z))
      ⟨z, decide_eq_true rfl⟩ d).IsHomeomorphic
      ((plainSurface (S := DisorientedSmoothing.ofCircles X')
        (T := DisorientedSmoothing.ofCircles X') (cutOff z)).addDot
          (plainAtom (cond d (inl z) (inr (inl z))))) := by
  set f := colourCylinder (S := DisorientedSmoothing.ofCircles X') (Equiv.refl X') (flipColour z)
    with hf
  set zz : {x : X' // flipColour z x = true} := ⟨z, decide_eq_true rfl⟩
  have huniq : ∀ w : {x : X' // flipColour z x = true}, w = zz := fun w =>
    Subtype.ext (of_decide_eq_true w.2)
  have hempty : IsEmpty {w : f.Seam // w ≠ zz} := ⟨fun w => w.2 (huniq w.1)⟩
  let e : {w : f.Seam // w ≠ zz} ≃ Empty := Equiv.equivEmpty _
  let deg : X' × Bool → ℤ := fun q =>
    2 - (({a | cutOffPiece z a = q} : Finset _).card : ℤ)
  have hW : (cutOff z).components = labelComponents (cutOffPiece z) deg := by
    refine Cobordism.spanned_components _ _ _ deg ?_ (fun a b h => ?_) fun a => by simp [deg]
    · rintro x _ ⟨rfl, hne⟩
      simp [cutOffPiece, hne]
    · rcases a with a | a | a <;> rcases b with b | b | b <;>
        first | exact a.elim0 | exact b.elim0 | skip
      all_goals simp only [cutOffPiece, elim_inl, elim_inr, Prod.mk.injEq] at h
      all_goals obtain ⟨rfl, h⟩ := h
      · rfl
      · exact Cobordism.linkClass_eq_of_link _ ⟨rfl, by simpa using h.symm⟩
      · exact (Cobordism.linkClass_eq_of_link _ ⟨rfl, by simpa using h⟩).symm
      · rfl
  have himage : Finset.univ.image (cylinderPiece (S := DisorientedSmoothing.ofCircles X')
      (Equiv.refl X') (flipColour z)) = Finset.univ.image (cutOffPiece z) := by
    ext q
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x | x | ⟨w, b⟩, rfl⟩
      · exact ⟨inl x, rfl⟩
      · exact ⟨inr (inl x), rfl⟩
      · obtain rfl := huniq w
        cases b
        · exact ⟨inr (inl z), by simp [cutOffPiece, cylinderPiece, zz]⟩
        · exact ⟨inl z, by simp [cutOffPiece, cylinderPiece, zz]⟩
    · rintro ⟨x | x | x, rfl⟩
      exacts [⟨inl x, rfl⟩, ⟨inr (inl x), rfl⟩, x.elim0]
  refine ⟨e, fun m => isEmptyElim m, ?_⟩
  show ((f.regions.map _).map _) = ((cutOff z).components.map _).map _
  rw [hW, labelComponents]
  show ((Multiset.map _ (Finset.univ.image _).val).map _).map _ = _
  rw [himage]
  refine (Multiset.map_map _ _ _).trans ((Multiset.map_map _ _ _).trans
    (Eq.trans ?_ ((Multiset.map_map _ _ _).trans (Multiset.map_map _ _ _)).symm))
  refine Multiset.map_congr rfl fun q _ => ?_
  exact capSeam_flip_region z d e q

/-- The components of a spanned surface without handles. -/
theorem components_spanned_zero {S T : Smoothing 0} (L : S.Circle → T.Circle → Prop) :
    ∀ p ∈ (Cobordism.spanned L fun _ => 0).components,
      p.boundary.Nonempty ∧ p.dots = 0 ∧ p.degree = 2 - (p.boundary.card : ℤ) :=
    fun p hp => by
  obtain ⟨K, hK, rfl⟩ := Multiset.mem_map.1 hp
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hK
  exact ⟨⟨a, (Cobordism.mem_linkClass L).2 (.refl a)⟩, rfl, by simp⟩

/-- Labels extend over a spanned plain surface exactly if they agree on linked circles. -/
theorem isLabelledBy_plainSurface_spanned_iff {A A' : Type} [Fintype A] [DecidableEq A]
    [Fintype A'] [DecidableEq A'] (L : A → A' → Prop)
    {a : (DisorientedSmoothing.ofCircles A).Circle ⊕ (DisorientedSmoothing.ofCircles A).Mark →
      Bool}
    {b : (DisorientedSmoothing.ofCircles A').Circle ⊕ (DisorientedSmoothing.ofCircles A').Mark →
      Bool} :
    (plainSurface (S := DisorientedSmoothing.ofCircles A) (T := DisorientedSmoothing.ofCircles A')
      (Cobordism.spanned (S := Smoothing.ofCircles A)
        (T := Smoothing.ofCircles A') L fun _ => 0)).IsLabelledBy a b ↔
        ∀ C C', L C C' → a (inl C) = b (inl C') := by
  refine (isLabelledBy_plainSurface_iff (S := DisorientedSmoothing.ofCircles A)
    (T := DisorientedSmoothing.ofCircles A')).trans ?_
  constructor
  · intro h C C' hL
    exact h _ (Multiset.mem_map_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ (inl C))))
      _ ((Cobordism.mem_linkClass _).2 (.refl _))
      _ ((Cobordism.linkClass_eq_iff _).1 (Cobordism.linkClass_eq_of_link _ hL))
  · intro h p hp x hx y hy
    obtain ⟨K, hK, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hK
    exact (Cobordism.label_eq_of_mem_linkClass _ (G := componentLabel a b) h hx).symm.trans
      (Cobordism.label_eq_of_mem_linkClass _ (G := componentLabel a b) h hy)

/-- A tube between the two discs of a circle cut off gives back the product. -/
theorem addTube_cutOff :
    (cutOff z).addTube (inl z) (inr (inl z)) = Cobordism.id (Smoothing.ofCircles X') := by
  have hne : Cobordism.linkClass (fun x x' : X' => x = x' ∧ x' ≠ z)
      (inl z : Atom (Smoothing.ofCircles X') (Smoothing.ofCircles X')) ≠
        Cobordism.linkClass _ (inr (inl z)) := fun e => by
    have := Cobordism.label_eq_of_mem_linkClass (S := Smoothing.ofCircles X')
      (T := Smoothing.ofCircles X') (fun x x' : X' => x = x' ∧ x' ≠ z) (G := cutOffPiece z)
      (by rintro x _ ⟨rfl, hne⟩; simp [cutOffPiece, flipColour, hne])
      ((Cobordism.linkClass_eq_iff _).1 e)
    simp [cutOffPiece, flipColour] at this
  rw [Cobordism.spanned_addTube _ _ hne, Cobordism.spanned_eq_relabel (S := Smoothing.ofCircles X')
    (T := Smoothing.ofCircles X') _ (Equiv.refl X') rfl ?_ _ fun _ => rfl]
  · exact Cobordism.relabel_refl _
  · intro x x'
    constructor
    · rintro (⟨rfl, -⟩ | ⟨rfl, rfl⟩) <;> rfl
    · rintro rfl
      by_cases h : x = z
      · exact .inr ⟨h, h⟩
      · exact .inl ⟨rfl, h⟩

/-- The product with a circle cut off has Euler characteristic two. -/
theorem degree_cutOff : (cutOff z).degree = 2 := by
  have h := congrArg Cobordism.degree (addTube_cutOff z)
  rw [Cobordism.degree_addTube] at h
  have h0 : (Cobordism.id (Smoothing.ofCircles X')).degree = 0 := by
    simp [Cobordism.degree, Cobordism.id_components, Cobordism.idComponents, Cobordism.cylinder]
  omega

variable {L : X → X' → Prop} {x₀ : X}

/-- A spanned surface is that with a circle cut off, tubed to that circle. -/
theorem spanned_eq_addTube (hz : L x₀ z)
    (hjoin : ∀ x, L x z →
      Cobordism.linkClass (S := Smoothing.ofCircles X) (T := Smoothing.ofCircles X')
          (fun x x' => L x x' ∧ x' ≠ z) (inl x) =
        Cobordism.linkClass (fun x x' => L x x' ∧ x' ≠ z) (inl x₀)) :
    (Cobordism.spanned (S := Smoothing.ofCircles X) (T := Smoothing.ofCircles X') L fun _ => 0) =
      (Cobordism.spanned (S := Smoothing.ofCircles X) (T := Smoothing.ofCircles X')
        (fun x x' => L x x' ∧ x' ≠ z) fun _ => 0).addTube (inl x₀) (inr (inl z)) := by
  set L' : X → X' → Prop := fun x x' => L x x' ∧ x' ≠ z
  have hne : Cobordism.linkClass L'
      (inl x₀ : Atom (Smoothing.ofCircles X) (Smoothing.ofCircles X')) ≠
      Cobordism.linkClass L' (inr (inl z)) := fun e => by
    have := Cobordism.label_eq_of_mem_linkClass (S := Smoothing.ofCircles X)
      (T := Smoothing.ofCircles X') L' (G := fun a => decide (a = inr (inl z)))
      (fun x x' h => by simp [h.2]) ((Cobordism.linkClass_eq_iff _).1 e)
    simp at this
  rw [Cobordism.spanned_addTube _ _ hne]
  refine Cobordism.spanned_eq_of_linkClass_eq (S := Smoothing.ofCircles X)
    (T := Smoothing.ofCircles X') (L := L)
    (L' := fun C C' => L' C C' ∨ C = x₀ ∧ C' = z) (fun x x' h => ?_) (fun x x' h => ?_) _
  · by_cases hx : x' = z
    · rw [hx] at h ⊢
      exact (Cobordism.label_eq_of_mem_linkClass L'
          (G := Cobordism.linkClass (S := Smoothing.ofCircles X) (T := Smoothing.ofCircles X')
            fun C C' => L' C C' ∨ C = x₀ ∧ C' = z)
          (fun C C' hC => Cobordism.linkClass_eq_of_link _ (.inl hC))
          ((Cobordism.linkClass_eq_iff _).1 (hjoin x h))).trans
        (Cobordism.linkClass_eq_of_link (S := Smoothing.ofCircles X)
          (T := Smoothing.ofCircles X') (fun C C' => L' C C' ∨ C = x₀ ∧ C' = z) (C := x₀)
          (C' := z) (.inr ⟨rfl, rfl⟩))
    · exact Cobordism.linkClass_eq_of_link _ (.inl ⟨h, hx⟩)
  · rcases h with h | ⟨rfl, rfl⟩
    exacts [Cobordism.linkClass_eq_of_link _ h.1, Cobordism.linkClass_eq_of_link _ hz]

/-- A plain surface under the product with a circle cut off is that surface with the circle cut
off. -/
theorem isHomeomorphic_stack_cutOff (hz : L x₀ z)
    (hjoin : ∀ x, L x z →
      Cobordism.linkClass (S := Smoothing.ofCircles X) (T := Smoothing.ofCircles X')
          (fun x x' => L x x' ∧ x' ≠ z) (inl x) =
        Cobordism.linkClass (fun x x' => L x x' ∧ x' ≠ z) (inl x₀)) :
    ((plainSurface (S := DisorientedSmoothing.ofCircles X) (T := DisorientedSmoothing.ofCircles X')
        (Cobordism.spanned (S := Smoothing.ofCircles X) (T := Smoothing.ofCircles X') L
          fun _ => 0)).stack
      (plainSurface (S := DisorientedSmoothing.ofCircles X')
        (T := DisorientedSmoothing.ofCircles X') (cutOff z))).IsHomeomorphic
      (plainSurface (S := DisorientedSmoothing.ofCircles X)
        (T := DisorientedSmoothing.ofCircles X')
        (Cobordism.spanned (S := Smoothing.ofCircles X) (T := Smoothing.ofCircles X')
          (fun x x' => L x x' ∧ x' ≠ z) fun _ => 0)) := by
  set L' : X → X' → Prop := fun x x' => L x x' ∧ x' ≠ z
  set g := Cobordism.spanned (S := Smoothing.ofCircles X) (T := Smoothing.ofCircles X') L
    fun _ => 0
  set g₀ := Cobordism.spanned (S := Smoothing.ofCircles X) (T := Smoothing.ofCircles X') L'
    fun _ => 0
  set G := plainSurface (S := DisorientedSmoothing.ofCircles X)
    (T := DisorientedSmoothing.ofCircles X') g
  set W := plainSurface (S := DisorientedSmoothing.ofCircles X')
    (T := DisorientedSmoothing.ofCircles X') (cutOff z)
  have hg : g = g₀.addTube (inl x₀) (inr (inl z)) := spanned_eq_addTube z hz hjoin
  have : IsEmpty (G.stack W).Seam := isEmpty_stackedSeam G W
  have hG := components_spanned_zero (S := Smoothing.ofCircles X) (T := Smoothing.ofCircles X') L
  have hW := components_spanned_zero (S := Smoothing.ofCircles X') (T := Smoothing.ofCircles X')
    fun x x' : X' => x = x' ∧ x' ≠ z
  have hGu : G.IsUndotted := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hq
    exact (hG p hp).2.1
  have hWu : W.IsUndotted := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hq
    exact (hW p hp).2.1
  have hWs : W.Spans := spans_plainSurface_iff.2 fun p hp => (hW p hp).1
  have hGs : G.Spans := spans_plainSurface_iff.2 fun p hp => (hG p hp).1
  refine isHomeomorphic_plainSurface_of_isLabelledBy (S := DisorientedSmoothing.ofCircles X)
    (T := DisorientedSmoothing.ofCircles X') (G := G.stack W) (g := g₀)
    ((spans_stack_iff hGs hWs).2 fun b hb hd => funext fun c => ?_) (hGu.stack hWu)
    (components_spanned_zero (S := Smoothing.ofCircles X) (T := Smoothing.ofCircles X') L')
    (fun a d => ?_) ?_
  · rcases c with (c : X') | c
    · by_cases hc : c = z
      · rw [hc]
        exact ((isLabelledBy_plainSurface_spanned_iff L).1 hb x₀ z hz).symm
      · exact (isLabelledBy_plainSurface_spanned_iff _).1 hd c c ⟨rfl, hc⟩
    · exact c.elim
  · rw [isLabelledBy_stack_iff, isLabelledBy_plainSurface_spanned_iff]
    constructor
    · rintro ⟨b, hb, hd⟩ x x' ⟨hL, hx⟩
      exact ((isLabelledBy_plainSurface_spanned_iff L).1 hb x x' hL).trans
        ((isLabelledBy_plainSurface_spanned_iff _).1 hd x' x' ⟨rfl, hx⟩)
    · intro h
      refine ⟨Sum.elim (fun x' => if x' = z then a (inl x₀) else d (inl x')) Empty.elim,
        (isLabelledBy_plainSurface_spanned_iff L).2 fun x x' hL => ?_,
        (isLabelledBy_plainSurface_spanned_iff _).2 ?_⟩
      · show _ = if x' = z then _ else _
        by_cases hx : x' = z
        · rw [hx] at hL ⊢
          rw [if_pos rfl]
          exact (Cobordism.label_eq_of_mem_linkClass (S := Smoothing.ofCircles X)
            (T := Smoothing.ofCircles X') L' (G := componentLabel a d) h
            ((Cobordism.linkClass_eq_iff _).1 (hjoin x hL)) : _)
        · rw [if_neg hx]
          exact h x x' ⟨hL, hx⟩
      · rintro x _ ⟨rfl, hx⟩
        exact if_neg hx
  · rw [eulerChar_stack, eulerChar_plainSurface (Cobordism.isUndotted_spanned _ _),
      eulerChar_plainSurface (Cobordism.isUndotted_spanned _ _),
      show (Cobordism.spanned (S := Smoothing.ofCircles X) (T := Smoothing.ofCircles X') L
        fun _ => 0) = g₀.addTube (inl x₀) (inr (inl z)) from hg, Cobordism.degree_addTube]
    exact (congrArg (g₀.degree - 2 + ·) (degree_cutOff z)).trans (sub_add_cancel _ 2)

variable (hrels : dottedNeckRelations R ω ⊆ rels)
include hrels

/-- The product is the two ways of putting a dot on one of the discs of a circle cut off. -/
theorem one_eq_addDot_cutOff :
    𝟙 (DisorientedLocalCob.of (DisorientedSmoothing.ofCircles X') : DisorientedLocalCob rels) =
      DisorientedLocalCob.ofSurface ((plainSurface (S := DisorientedSmoothing.ofCircles X')
        (T := DisorientedSmoothing.ofCircles X') (cutOff z)).addDot (plainAtom (inl z))) +
      DisorientedLocalCob.ofSurface ((plainSurface (S := DisorientedSmoothing.ofCircles X')
        (T := DisorientedSmoothing.ofCircles X') (cutOff z)).addDot (plainAtom (inr (inl z)))) := by
  refine Eq.trans ?_ (ofSurface_plainSurface_addTube hrels (S := DisorientedSmoothing.ofCircles X')
    (T := DisorientedSmoothing.ofCircles X') (cutOff z) (inl z) (inr (inl z)))
  exact ((congrArg (fun g : Cobordism (Smoothing.ofCircles X') (Smoothing.ofCircles X') =>
    DisorientedLocalCob.ofSurface (rels := rels) (plainSurface
      (S := DisorientedSmoothing.ofCircles X') (T := DisorientedSmoothing.ofCircles X') g))
      (addTube_cutOff z)).trans ((ofSurface_congr (isHomeomorphic_plainSurface_id
      (DisorientedSmoothing.ofCircles X'))).trans
    ((CategoryTheory.Quotient.functor _).map_id _))).symm

/-- A surface that joins a circle on after the cylinder with a seam there: `ω` times itself less
that with the circle cut off by a punctured torus. -/
theorem ofSurface_plainSurface_comp_flip (hω : (ω : R) ^ 2 = -1) (hz : L x₀ z)
    (hjoin : ∀ x, L x z →
      Cobordism.linkClass (S := Smoothing.ofCircles X) (T := Smoothing.ofCircles X')
          (fun x x' => L x x' ∧ x' ≠ z) (inl x) =
        Cobordism.linkClass (fun x x' => L x x' ∧ x' ≠ z) (inl x₀)) :
    (DisorientedLocalCob.ofSurface (plainSurface (S := DisorientedSmoothing.ofCircles X)
        (T := DisorientedSmoothing.ofCircles X')
        (Cobordism.spanned (S := Smoothing.ofCircles X) (T := Smoothing.ofCircles X') L
          fun _ => 0)) :
      (DisorientedLocalCob.of _ : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of _) ≫
        DisorientedLocalCob.ofSurface
          (colourCylinder (S := DisorientedSmoothing.ofCircles X') (Equiv.refl X') (flipColour z)) =
      (ω : R) • (DisorientedLocalCob.ofSurface (plainSurface
          (S := DisorientedSmoothing.ofCircles X) (T := DisorientedSmoothing.ofCircles X')
          (Cobordism.spanned (S := Smoothing.ofCircles X) (T := Smoothing.ofCircles X') L
            fun _ => 0)) -
        DisorientedLocalCob.ofSurface (plainSurface (S := DisorientedSmoothing.ofCircles X)
          (T := DisorientedSmoothing.ofCircles X')
          ((Cobordism.spanned (S := Smoothing.ofCircles X) (T := Smoothing.ofCircles X')
            (fun x x' => L x x' ∧ x' ≠ z) fun _ => 0).addTube
              (inr (inl z)) (inr (inl z))))) := by
  set g₀ := Cobordism.spanned (S := Smoothing.ofCircles X) (T := Smoothing.ofCircles X')
    (fun x x' => L x x' ∧ x' ≠ z) fun _ => 0
  set G := plainSurface (S := DisorientedSmoothing.ofCircles X)
    (T := DisorientedSmoothing.ofCircles X')
    (Cobordism.spanned (S := Smoothing.ofCircles X) (T := Smoothing.ofCircles X') L fun _ => 0)
  set W := plainSurface (S := DisorientedSmoothing.ofCircles X')
    (T := DisorientedSmoothing.ofCircles X') (cutOff z)
  set U := plainSurface (S := DisorientedSmoothing.ofCircles X)
    (T := DisorientedSmoothing.ofCircles X') g₀
  have htop : (G.stack (W.addDot (plainAtom (inr (inl z))))).IsHomeomorphic
      (U.addDot (plainAtom (inr (inl z)))) := by
    obtain ⟨e, he, hreg⟩ := isHomeomorphic_stack_cutOff z hz hjoin
    exact (isHomeomorphic_stack_addDot G W _ (inr (inl z)) fun _ _ => Iff.rfl).trans
      (isHomeomorphic_addDot e he hreg _)
  have hinv : ((ω⁻¹ : Rˣ) : R) = -(ω : R) := by
    apply ω.isUnit.mul_left_cancel
    rw [Units.mul_inv, mul_neg, ← sq, hω, neg_neg]
  rw [ofSurface_eq_capSeam (colourCylinder (S := DisorientedSmoothing.ofCircles X')
      (Equiv.refl X') (flipColour z)) ⟨z, decide_eq_true rfl⟩ hrels,
    ofSurface_congr (isHomeomorphic_capSeam_flip z true),
    ofSurface_congr (isHomeomorphic_capSeam_flip z false), hinv, cond_true, cond_false,
    eq_sub_of_add_eq (one_eq_addDot_cutOff z hrels).symm, smul_sub, neg_smul,
    Preadditive.comp_add, Preadditive.comp_sub, Preadditive.comp_neg, Linear.comp_smul,
    Linear.comp_smul, Category.comp_id, DisorientedLocalCob.ofSurface_comp, ofSurface_congr htop,
    ofSurface_plainSurface_addTube hrels (S := DisorientedSmoothing.ofCircles X)
      (T := DisorientedSmoothing.ofCircles X'), smul_sub, smul_add]
  abel

/-- **A surface with one circle reversed**: undotted, spanned and coloured false below and false
but on one circle above, it is a unit times the plain surface that joins alike less that with the
circle cut off by a punctured torus. -/
theorem exists_unit_ofSurface_eq_flipped (hω : (ω : R) ^ 2 = -1)
    {f : DisorientedSurface (DisorientedSmoothing.ofCircles X) (DisorientedSmoothing.ofCircles X')}
    (hu : f.IsUndotted) (hsp : f.Spans)
    (hc : f.IsColouredBy (fun _ => false) (Sum.elim (flipColour z) fun x => x.1.elim))
    (hz : L x₀ z)
    (hjoin : ∀ x, L x z →
      Cobordism.linkClass (S := Smoothing.ofCircles X) (T := Smoothing.ofCircles X')
          (fun x x' => L x x' ∧ x' ≠ z) (inl x) =
        Cobordism.linkClass (fun x x' => L x x' ∧ x' ≠ z) (inl x₀))
    (hlab : ∀ a b, f.IsLabelledBy a b ↔ ∀ C C', L C C' → a (inl C) = b (inl C'))
    (hχ : f.eulerChar = (Cobordism.spanned (S := Smoothing.ofCircles X)
      (T := Smoothing.ofCircles X') L fun _ => 0).degree) :
    ∃ u : Rˣ, (DisorientedLocalCob.ofSurface f :
      (DisorientedLocalCob.of _ : DisorientedLocalCob rels) ⟶ DisorientedLocalCob.of _) =
      (u : R) • (DisorientedLocalCob.ofSurface (plainSurface
          (S := DisorientedSmoothing.ofCircles X) (T := DisorientedSmoothing.ofCircles X')
          (Cobordism.spanned (S := Smoothing.ofCircles X) (T := Smoothing.ofCircles X') L
            fun _ => 0)) -
        DisorientedLocalCob.ofSurface (plainSurface (S := DisorientedSmoothing.ofCircles X)
          (T := DisorientedSmoothing.ofCircles X')
          ((Cobordism.spanned (S := Smoothing.ofCircles X) (T := Smoothing.ofCircles X')
            (fun x x' => L x x' ∧ x' ≠ z) fun _ => 0).addTube
              (inr (inl z)) (inr (inl z))))) := by
  obtain ⟨P, Q, h, hP, v, hv⟩ :=
    exists_isColouredIso (S := DisorientedSmoothing.ofCircles X') hω hrels
    (Sum.elim (id : X' → X') Empty.elim) (Sum.elim (flipColour z) fun x => x.1.elim)
    (fun y => y.1.elim) (fun x => ⟨inl x, rfl⟩) (fun y => y.1.elim)
    (fun d _ x x' e => by
      rcases x with x | x
      · rcases x' with x' | x'
        · exact congrArg (fun t => d (inl t)) e
        · exact x'.elim
      · exact x.elim)
    (fun y => y.1.elim) (fun m => m.elim) (fun y => y.1.elim) fun m => m.elim
  obtain rfl : P = colourCylinder (S := DisorientedSmoothing.ofCircles X') (Equiv.refl X')
      (flipColour z) :=
    hP (Equiv.refl X') fun _ => rfl
  have hlab' : ∀ a d, (f.stack Q).IsLabelledBy a d ↔
      ∀ C C', L C C' → a (inl C) = d (inl C') := by
    intro a d
    rw [isLabelledBy_stack_iff]
    constructor
    · rintro ⟨b, hb, hd⟩ C C' hL
      exact ((hlab a b).1 hb C C' hL).trans ((h.isLabelledBy_inv_iff d b).1 hd (inl C'))
    · intro hL
      refine ⟨Sum.elim (fun x => d (inl x)) Empty.elim, (hlab _ _).2 hL,
        (h.isLabelledBy_inv_iff _ _).2 ?_⟩
      rintro (x | x)
      exacts [rfl, x.elim]
  obtain ⟨u, hu'⟩ := exists_unit_ofSurface_eq_plainSurface
    (S := DisorientedSmoothing.ofCircles X) (T := DisorientedSmoothing.ofCircles X')
    (f := f.stack Q) (g := Cobordism.spanned (S := Smoothing.ofCircles X)
      (T := Smoothing.ofCircles X') L fun _ => 0) hω hrels (hu.stack h.isUndotted_inv)
    ((spans_stack_iff hsp h.spans_inv).2 fun b _ hd => funext fun x =>
      (h.isLabelledBy_inv_iff (fun _ => false) b).1 hd x)
    (hc.stack h.isColouredBy_inv)
    (components_spanned_zero (S := Smoothing.ofCircles X) (T := Smoothing.ofCircles X') L)
    (fun a d => (hlab' a d).trans
      ((isLabelledBy_plainSurface_spanned_iff L).symm.trans (isLabelledBy_plainSurface_iff
        (S := DisorientedSmoothing.ofCircles X) (T := DisorientedSmoothing.ofCircles X'))))
    (by rw [eulerChar_stack, h.eulerChar_inv, add_zero, hχ])
  refine ⟨v⁻¹ * u * ω, ?_⟩
  rw [Units.val_mul, ← smul_smul, ← ofSurface_plainSurface_comp_flip z hrels hω hz hjoin,
    Units.val_mul, ← smul_smul, ← Linear.smul_comp, ← hu',
    ← DisorientedLocalCob.ofSurface_comp, Category.assoc, hv, Linear.comp_smul, Category.comp_id,
    smul_smul, Units.inv_mul, one_smul]

end Canon.ClarkMorrisonWalker

end
