import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LabelQuotient
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.SeamedValue
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.LinearCobordism

/-!
# Cutting off a closed seam

Between markless diagrams a seam is a closed curve. A collar of it is an annulus with the seam as
core, so the surface is the stack of one with fewer seams, having two further circles at the top,
and that annulus beside a product.

## Main definitions

* `ClarkMorrisonWalker.DisorientedSurface.seamAnnulus`,
  `ClarkMorrisonWalker.DisorientedSurface.openSeam`.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.isHomeomorphic_openSeam_stack`.
-/

noncomputable section

namespace Canon.ClarkMorrisonWalker

open BarNatan ComponentData Sum

variable {S T : DisorientedSmoothing}

namespace DisorientedSurface

/-- The annulus between two circles with a seam as its core, the fringed side at the circle
`true`. -/
def seamAnnulus : DisorientedSurface (DisorientedSmoothing.ofCircles Bool)
    DisorientedSmoothing.empty :=
  ofPieces (Z := Unit) (fun m => m.elim Empty.elim Empty.elim)
    (fun z => by simp) (fun z => by simp)
    (Sum.elim id (Sum.elim Fin.elim0 Prod.snd))
    fun x => x.1.elim Empty.elim Empty.elim

variable [IsEmpty S.Mark] [IsEmpty T.Mark]

/-- Without marks a boundary curve is one atom. -/
theorem boundaryCurve_of_markless {Z : Type} [Fintype Z]
    (o : S.Mark ⊕ T.Mark → Z) (a : SurfaceAtom S T Z) : boundaryCurve o a = {a} := by
  ext b
  simp only [boundaryCurve, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  refine ⟨fun hab => ?_, fun hba => hba ▸ .refl _⟩
  induction hab with
  | rel a b hab => obtain ⟨x, -, -⟩ := hab; exact isEmptyElim x.1
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih'.trans ih

/-- Without marks a region is a component whose degree is four times an Euler characteristic. -/
theorem isRegion_of_markless {Z : Type} [Fintype Z] [DecidableEq Z] (o : S.Mark ⊕ T.Mark → Z)
    {p : ComponentData (SurfaceAtom S T Z)} {g : ℕ}
    (hg : p.degree = 4 * (2 - 2 * (g : ℤ) - p.boundary.card)) : IsRegion o p := by
  classical
  refine ⟨fun x => isEmptyElim x.1, g, ?_⟩
  rw [funext (boundaryCurve_of_markless o),
    Finset.card_image_of_injective _ Finset.singleton_injective,
    Finset.eq_empty_of_isEmpty (regionSides _ _)]
  simpa using hg

/-- The regions of the seamed annulus are two annuli. -/
theorem mem_regions_seamAnnulus
    {q : ComponentData (SurfaceAtom (DisorientedSmoothing.ofCircles Bool)
      DisorientedSmoothing.empty seamAnnulus.Seam)} (hq : q ∈ seamAnnulus.regions) :
    ∃ b, q.degree = 0 ∧ q.dots = 0 ∧
      ∀ x, x ∈ q.boundary ↔ x = inl b ∨ x = inr (inr ((), b)) := by
  have hb : ∀ b, (Finset.univ.filter fun a : SurfaceAtom
      (DisorientedSmoothing.ofCircles Bool) DisorientedSmoothing.empty Unit =>
        Sum.elim id (Sum.elim Fin.elim0 Prod.snd) a = b) = {inl b, inr (inr ((), b))} := by
    decide
  unfold seamAnnulus ofPieces at hq
  dsimp only at hq
  replace hq := Multiset.mem_map.1 hq
  obtain ⟨b, -, he⟩ := hq
  subst he
  refine ⟨b, ?_, rfl, fun x => ?_⟩
  · show 4 * (2 - _) - _ = (0 : ℤ)
    rw [hb b, funext (boundaryCurve_of_markless (S := DisorientedSmoothing.ofCircles Bool)
      (T := DisorientedSmoothing.empty) _),
      Finset.card_image_of_injective _ Finset.singleton_injective]
    simp [Finset.eq_empty_of_isEmpty]
  · exact (Finset.ext_iff.1 (hb b) x).trans (Finset.mem_insert.trans
      (or_congr Iff.rfl Finset.mem_singleton))

variable (f : DisorientedSurface S T) (z : f.Seam)

/-- The sides of the seam cut off become the two new circles. -/
def openAtom : SurfaceAtom S T f.Seam →
    SurfaceAtom S (DisorientedSmoothing.disjointUnion T (DisorientedSmoothing.ofCircles Bool))
      {w // w ≠ z} :=
  Sum.map id (Sum.elim (inl ∘ inl)
    fun x => if h : x.1 = z then inl (inr x.2) else inr (⟨x.1, h⟩, x.2))

/-- The two new circles as the sides of the seam cut off. -/
def closeAtom : SurfaceAtom S
    (DisorientedSmoothing.disjointUnion T (DisorientedSmoothing.ofCircles Bool)) {w // w ≠ z} →
      SurfaceAtom S T f.Seam :=
  Sum.map id (Sum.elim (Sum.elim inl fun b => inr (z, b)) (inr ∘ Prod.map Subtype.val id))

omit [IsEmpty S.Mark] [IsEmpty T.Mark] in
/-- Cutting and closing are inverse. -/
theorem closeAtom_openAtom (a : SurfaceAtom S T f.Seam) :
    closeAtom f z (openAtom f z a) = a := by
  rcases a with a | a | ⟨w, b⟩
  · rfl
  · rfl
  · by_cases h : w = z
    · subst h; simp [openAtom, closeAtom]
    · simp [openAtom, closeAtom, h]

omit [IsEmpty S.Mark] [IsEmpty T.Mark] in
/-- Closing and cutting are inverse. -/
theorem openAtom_closeAtom (a : SurfaceAtom S
    (DisorientedSmoothing.disjointUnion T (DisorientedSmoothing.ofCircles Bool)) {w // w ≠ z}) :
    openAtom f z (closeAtom f z a) = a := by
  rcases a with a | (a | b) | ⟨⟨w, hw⟩, b⟩
  · rfl
  · rfl
  · simp [openAtom, closeAtom]
  · simp [openAtom, closeAtom, hw]

/-- The surface with the seam cut off: its two sides are new circles at the top. -/
def openSeam : DisorientedSurface S
    (DisorientedSmoothing.disjointUnion T (DisorientedSmoothing.ofCircles Bool)) where
  Seam := {w // w ≠ z}
  seamOf m := isEmptyElim m
  card_ends_le w := by simp [Finset.eq_empty_of_isEmpty]
  card_entries_eq w := by simp [Finset.eq_empty_of_isEmpty]
  regions := f.regions.map (ComponentData.map (openAtom f z))
  countP_eq_one a := by
    rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter, ← f.countP_eq_one (closeAtom f z a)]
    refine Multiset.countP_congr rfl fun p _ => propext ?_
    constructor
    · intro h
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h
      rwa [closeAtom_openAtom]
    · exact fun h => Finset.mem_image.2 ⟨_, h, openAtom_closeAtom f z a⟩
  isRegion p hp := by
    classical
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨g, hg⟩ := f.exists_degree_eq_of_markless hq
    refine isRegion_of_markless _ (g := g) ?_
    rw [ComponentData.map_degree, ComponentData.map_boundary,
      Finset.card_image_of_injective _ (Function.LeftInverse.injective (closeAtom_openAtom f z))]
    exact hg

/-- A surface is the one with a seam cut off under the seamed annulus beside a product. -/
theorem isHomeomorphic_openSeam_stack :
    ((openSeam f z).stack (insertPicture T seamAnnulus)).IsHomeomorphic f := by
  classical
  set h := openSeam f z
  set G := insertPicture T seamAnnulus with hG
  have : IsEmpty (DisorientedSmoothing.disjointUnion T
      (DisorientedSmoothing.ofCircles Bool)).Mark :=
    inferInstanceAs (IsEmpty (T.Mark ⊕ Empty))
  let k : {w // w ≠ z} ⊕ (T.Mark ⊕ Unit) → f.Seam := Sum.elim Subtype.val fun _ => z
  let e : h.StackedSeam G ≃ f.Seam := (stackedSeamEquiv h G).symm.trans
    { toFun := k
      invFun := fun w => if hw : w = z then inr (inr ()) else inl ⟨w, hw⟩
      left_inv := by
        rintro (⟨w, hw⟩ | x | x)
        · exact dif_neg hw
        · exact isEmptyElim (show T.Mark from x)
        · exact dif_pos rfl
      right_inv := fun w => by
        by_cases hw : w = z
        · simp only [dif_pos hw]; exact hw.symm
        · simp only [dif_neg hw]; rfl }
  refine ⟨e, fun m => isEmptyElim m, ?_⟩
  let ν : h.StackAtom G → SurfaceAtom S T f.Seam :=
    Sum.map id (Sum.elim (Sum.elim inl fun b => inr (z, b)) (Sum.map id (Prod.map e id)))
  have hlow : ∀ a, ν (lowerAtom h G a) = closeAtom f z a := by
    rintro (a | (a | b) | x) <;> rfl
  have hout : ν ∘ outerAtom h G = renameSeams e := by
    funext a; rcases a with a | a | a <;> rfl
  have hF : (h.regions.map (ComponentData.map (lowerAtom h G))).map (ComponentData.map ν) =
      f.regions := by
    simp only [h, openSeam, Multiset.map_map]
    refine (Multiset.map_congr rfl fun p _ => ?_).trans (Multiset.map_id' _)
    refine ((congrArg _ (ComponentData.map_map _ _ p)).trans (ComponentData.map_map _ _ p)).trans ?_
    refine (congrArg (fun q => ComponentData.map q p) (funext fun a => ?_)).trans
      (ComponentData.map_id p)
    exact (hlow _).trans (closeAtom_openAtom f z a)
  -- the pieces of the collar join the middle circles to the atoms above them
  have hup : ∀ x : SurfaceAtom (DisorientedSmoothing.disjointUnion T
      (DisorientedSmoothing.ofCircles Bool)) T G.Seam,
      ∃ p ∈ G.regions, x ∈ p.boundary := fun x => by
    obtain ⟨p, hp, hx⟩ := Multiset.countP_pos.1 (by rw [G.countP_eq_one x]; exact Nat.one_pos)
    exact ⟨p, hp, hx⟩
  have hpiece : ∀ p ∈ G.regions, p.degree = 0 ∧ p.dots = 0 ∧
      ((∃ c, ∀ x, x ∈ p.boundary ↔ x = inl (inl c) ∨ x = inr (inl c)) ∨
        ∃ b, ∀ x, x ∈ p.boundary ↔ x = inl (inr b) ∨ x = inr (inr (inr (), b))) := by
    intro p hp
    rcases Multiset.mem_map.1 hp with ⟨r, hr, rfl⟩
    rcases Multiset.mem_add.1 hr with hr | hr <;> obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hr
    · obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.1 hq
      obtain ⟨c | x, -, rfl⟩ := Finset.mem_image.1 hB
      · refine ⟨rfl, rfl, .inl ⟨c, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩⟩
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
          rcases Finset.mem_insert.1 hw with rfl | hw
          · exact .inl rfl
          · obtain rfl := Finset.mem_singleton.1 hw
            exact .inr rfl
        · rcases hx with rfl | rfl
          · exact Finset.mem_image.2 ⟨_, Finset.mem_image.2
              ⟨inl c, Finset.mem_insert_self _ _, rfl⟩, rfl⟩
          · exact Finset.mem_image.2 ⟨_, Finset.mem_image.2
              ⟨inr (inl c), Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl⟩, rfl⟩
      · exact isEmptyElim x.1
    · obtain ⟨b, hd, hd', hb⟩ := mem_regions_seamAnnulus hq
      refine ⟨hd, hd', .inr ⟨b, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
        rcases (hb w).1 hw with rfl | rfl
        · exact .inl rfl
        · exact .inr rfl
      · rcases hx with rfl | rfl
        · exact Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨_, (hb _).2 (.inl rfl), rfl⟩, rfl⟩
        · exact Finset.mem_image.2 ⟨_, Finset.mem_image.2 ⟨_, (hb _).2 (.inr rfl), rfl⟩, rfl⟩
  have hzero : ∀ q ∈ G.regions.map (ComponentData.map (upperAtom h G)),
      q.degree = 0 ∧ q.dots = 0 ∧ q.boundary.Nonempty ∧
        ∀ a ∈ q.boundary, ∀ b ∈ q.boundary, ν a = ν b := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hq
    have key : ∀ (u v : SurfaceAtom _ T G.Seam) (w : SurfaceAtom S T f.Seam),
        (∀ x, x ∈ p.boundary ↔ x = u ∨ x = v) → ν (upperAtom h G u) = w →
        ν (upperAtom h G v) = w → (p.map (upperAtom h G)).boundary.Nonempty ∧
          ∀ a ∈ (p.map (upperAtom h G)).boundary, ∀ b ∈ (p.map (upperAtom h G)).boundary,
            ν a = ν b := by
      intro u v w hx hu hv
      refine ⟨⟨_, Finset.mem_image_of_mem _ ((hx u).2 (.inl rfl))⟩, fun a ha b hb => ?_⟩
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
      rcases (hx a').1 ha' with rfl | rfl <;> rcases (hx b').1 hb' with rfl | rfl <;> simp [hu, hv]
    obtain ⟨hd, hd', ⟨c, hc⟩ | ⟨b, hb⟩⟩ := hpiece p hp
    · exact ⟨hd, hd', key _ _ (inr (inl c)) hc rfl rfl⟩
    · exact ⟨hd, hd', key _ _ (inr (inr (z, b))) hb rfl rfl⟩
  have hglue : ∀ a b, ν a = ν b → GluedTogether (stackPieces h G) a b := by
    have mid : ∀ c, GluedTogether (stackPieces h G) (upperAtom h G (inl (inl c)))
        (upperAtom h G (inr (inl c))) := fun c Q hQ => by
      obtain ⟨p, hp, hx⟩ := hup (inl (inl c))
      obtain ⟨-, -, ⟨c', hc⟩ | ⟨b, hb⟩⟩ := hpiece p hp
      · rcases (hc _).1 hx with e' | e'
        · obtain rfl := inl_injective (inl_injective e')
          exact GluedTogether.of_mem (Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ hp)))
            (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ ((hc _).2 (.inr rfl))) Q hQ
        · cases e'
      · rcases (hb _).1 hx with e' | e' <;> cases e'
    have col : ∀ b, GluedTogether (stackPieces h G) (upperAtom h G (inl (inr b)))
        (upperAtom h G (inr (inr (inr (), b)))) := fun b Q hQ => by
      obtain ⟨p, hp, hx⟩ := hup (inl (inr b))
      obtain ⟨-, -, ⟨c, hc⟩ | ⟨b', hb⟩⟩ := hpiece p hp
      · rcases (hc _).1 hx with e' | e' <;> cases e'
      · rcases (hb _).1 hx with e' | e'
        · obtain rfl := inr_injective (inl_injective e')
          exact GluedTogether.of_mem (Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ hp)))
            (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ ((hb _).2 (.inr rfl))) Q hQ
        · cases e'
    -- each atom is glued to the one above it
    have key : ∀ a, GluedTogether (stackPieces h G) a
        (outerAtom h G (renameSeams e.symm (ν a))) := by
      rintro (a | (a | b) | a | ⟨w, b⟩)
      · exact fun _ _ => Iff.rfl
      · exact mid a
      · refine Eq.mp (congrArg _ ?_) (col b)
        have hz : e.symm z = Quot.mk _ (inr (inr ())) := e.symm_apply_eq.2 rfl
        simp [ν, upperAtom, outerAtom, renameSeams, hz]; rfl
      · exact fun _ _ => Iff.rfl
      · intro Q hQ
        simp [ν, outerAtom, renameSeams]
    intro a b hab Q hQ
    exact ((key a Q hQ).trans (by rw [hab])).trans (key b Q hQ).symm
  show (stackedRegions h G).map (ComponentData.map (renameSeams e)) = f.regions
  have hX : amalgamate (stackPieces h G) = f.regions.map (comap ν) := by
    rw [stackPieces, add_comm, amalgamate_eq_map_comap ν hzero, hF,
      amalgamate_pointPieces_add, IsSeparated.amalgamate_eq fun a => (f.countP_eq_one a).le]
    · exact fun a => Multiset.countP_pos.1 (by rw [f.countP_eq_one a]; exact Nat.one_pos)
    · intro a
      rw [add_comm]
      rcases a with a | a | a | ⟨w, b⟩
      · obtain ⟨p, hp, ha⟩ := Multiset.countP_pos.1
          (by rw [h.countP_eq_one (inl a)]; exact Nat.one_pos)
        exact ⟨_, Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ hp)),
          Finset.mem_image.2 ⟨inl a, ha, rfl⟩⟩
      · obtain ⟨p, hp, ha⟩ := hup (inl a)
        exact ⟨_, Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ hp)),
          Finset.mem_image.2 ⟨inl a, ha, rfl⟩⟩
      · obtain ⟨p, hp, ha⟩ := hup (inr (inl a))
        exact ⟨_, Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ hp)),
          Finset.mem_image.2 ⟨inr (inl a), ha, rfl⟩⟩
      · induction w using Quot.ind with | mk w => ?_
        rcases w with w | w
        · obtain ⟨p, hp, ha⟩ := Multiset.countP_pos.1
            (by rw [h.countP_eq_one (inr (inr (w, b)))]; exact Nat.one_pos)
          exact ⟨_, Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ hp)),
            Finset.mem_image.2 ⟨_, ha, rfl⟩⟩
        · obtain ⟨p, hp, ha⟩ := hup (inr (inr (w, b)))
          exact ⟨_, Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ hp)),
            Finset.mem_image.2 ⟨_, ha, rfl⟩⟩
    · rintro (a | a | ⟨w, b⟩)
      · exact ⟨inl a, rfl⟩
      · exact ⟨inr (inr (inl a)), rfl⟩
      · exact ⟨inr (inr (inr (e.symm w, b))), by simp [ν]⟩
    · rw [add_comm]; exact hglue
  rw [stackedRegions, hX, Multiset.map_map, Multiset.map_map]
  refine (Multiset.map_congr rfl fun p _ => ?_).trans (Multiset.map_id' _)
  simp only [Function.comp_apply, ComponentData.comap_comap, hout]
  refine ComponentData.ext (Finset.ext fun a => ?_) rfl rfl
  simp only [map_boundary, Finset.mem_image, mem_comap_boundary]
  refine ⟨?_, fun ha => ⟨renameSeams e.symm a, ?_, ?_⟩⟩
  · rintro ⟨b, hb, rfl⟩; exact hb
  · rcases a with a | a | ⟨w, b⟩ <;> simpa [renameSeams] using ha
  · rcases a with a | a | ⟨w, b⟩ <;> simp [renameSeams]

end DisorientedSurface

end Canon.ClarkMorrisonWalker

end
