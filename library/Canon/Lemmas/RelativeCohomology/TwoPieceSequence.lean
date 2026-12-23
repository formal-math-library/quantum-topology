/-
The long exact cohomology sequence of a space glued from two pieces.
-/
import Canon.Lemmas.RelativeCohomology.Excision
import Canon.Lemmas.RelativeCohomology.TripleExact
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Maps.Proper.Basic

/-!
# The sequence of a gluing of two pieces

Let `π : X' → X` be a map of a compact space onto a Hausdorff space which is injective on the
clopen piece `P` and on its complement, with `π P` and `π (Pᶜ)` meeting in the image of a set
`Z ⊆ Pᶜ` that has a collar `C`, and let `T ⊆ X` be closed and away from the collar.  Then `π`
restricted to the pieces and the triple `(X, T ∪ π P, T)` give the long exact sequence

`H^n(Pᶜ, T ∪ Z) → H^n(X, T) → H^n(P, T) → H^(n + 1)(Pᶜ, T ∪ Z)`

with coefficients in any module.

## Main definitions

* `AlgebraicTopology.IsTwoPieceGluing π P Z T C h`: the hypotheses above, with `h` the
  deformation of the collar onto `Z`.

## Main results

* `AlgebraicTopology.IsTwoPieceGluing.bijective_map_compl`: excision of the piece `P`.
* `AlgebraicTopology.IsTwoPieceGluing.bijective_map_piece`: `H^n(T ∪ π P, T) ≅ H^n(P, T)`.
* `AlgebraicTopology.IsTwoPieceGluing.exists_exact_sequence`: the long exact sequence.
-/

universe u v w

open Set Topology

noncomputable section

namespace AlgebraicTopology

variable {X' X : Type u} [TopologicalSpace X'] [TopologicalSpace X]

/-- The map `π` glues the clopen piece `P` and its complement along `π Z`, where `Z ⊆ Pᶜ` has
the collar `C` with the deformation `h`, and `T` is closed and away from the closure of `C`. -/
structure IsTwoPieceGluing (π : C(X', X)) (P Z : Set X') (T : Set X) (C : Set X')
    (h : C(unitInterval × ↥C, ↥C)) : Prop where
  /-- The piece is open and closed. -/
  isClopen : IsClopen P
  /-- The map is onto. -/
  surjective : Function.Surjective π
  /-- The map is injective on the piece. -/
  injOn : InjOn π P
  /-- The map is injective on the complement of the piece. -/
  injOn_compl : InjOn π Pᶜ
  /-- The pieces meet in the image of `Z`. -/
  image_inter : π '' P ∩ π '' Pᶜ = π '' Z
  /-- The relative part is closed. -/
  isClosed : IsClosed T
  /-- The collar is open. -/
  isOpen_collar : IsOpen C
  /-- The collar contains `Z`. -/
  subset_collar : Z ⊆ C
  /-- The collar avoids the piece. -/
  disjoint_piece : Disjoint C P
  /-- The closure of the collar avoids the relative part. -/
  disjoint_rel : Disjoint (closure C) (π ⁻¹' T)
  /-- The deformation starts at the identity. -/
  deform_zero : ∀ x, h (0, x) = x
  /-- The deformation ends in `Z`. -/
  deform_one : ∀ x, (h (1, x) : X') ∈ Z
  /-- The deformation fixes `Z`. -/
  deform_fix : ∀ (t : unitInterval) (x : ↥C), (x : X') ∈ Z → h (t, x) = x

namespace IsTwoPieceGluing

variable {π : C(X', X)} {P Z : Set X'} {T : Set X} {C : Set X'} {h : C(unitInterval × ↥C, ↥C)}

/-- A point of the complement of the piece over the seam lies in `Z`. -/
theorem mem_of_mem_compl (g : IsTwoPieceGluing π P Z T C h) {x : X'} (hx : x ∉ P)
    (hπ : π x ∈ π '' Z) : x ∈ Z := by
  obtain ⟨z, hz, e⟩ := hπ
  rwa [g.injOn_compl hx (disjoint_left.1 g.disjoint_piece (g.subset_collar hz)) e.symm]

/-- Off the seam the map is injective. -/
theorem eq_of_eq (g : IsTwoPieceGluing π P Z T C h) {x y : X'} (e : π x = π y)
    (hx : π x ∉ π '' Z) : x = y := by
  have hc : ∀ a b, a ∈ P → b ∉ P → π a = π b → π a ∈ π '' Z := fun a b ha hb e =>
    g.image_inter.subset ⟨⟨a, ha, rfl⟩, ⟨b, hb, e.symm⟩⟩
  by_cases hxP : x ∈ P <;> by_cases hyP : y ∈ P
  · exact g.injOn hxP hyP e
  · exact absurd (hc x y hxP hyP e) hx
  · exact absurd (e ▸ hc y x hyP hxP e.symm) hx
  · exact g.injOn_compl hxP hyP e

/-- The relative part does not meet the seam. -/
theorem notMem_rel (g : IsTwoPieceGluing π P Z T C h) {y : X} (hy : y ∈ π '' Z) : y ∉ T := by
  obtain ⟨z, hz, rfl⟩ := hy
  exact fun hT => disjoint_left.1 g.disjoint_rel (subset_closure (g.subset_collar hz)) hT

/-- The preimage of the piece with the relative part and the collar. -/
theorem mem_of_mem_thickening (g : IsTwoPieceGluing π P Z T C h) {x : X'}
    (hx : π x ∈ T ∪ π '' P ∪ π '' C) : x ∈ P ∨ π x ∈ T ∨ x ∈ C := by
  by_cases hxP : x ∈ P
  · exact .inl hxP
  rcases hx with (hT | hP) | ⟨c, hc, e⟩
  · exact .inr (.inl hT)
  · exact .inr (.inr (g.subset_collar (g.mem_of_mem_compl hxP
      (g.image_inter.subset ⟨hP, ⟨x, hxP, rfl⟩⟩))))
  · rw [g.injOn_compl hxP (disjoint_left.1 g.disjoint_piece hc) e.symm]
    exact .inr (.inr hc)

open Classical in
/-- The deformation of the collar, extended by the identity. -/
def extendDeform (h : C(unitInterval × ↥C, ↥C)) (p : unitInterval × X') : X' :=
  if hp : p.2 ∈ C then (h (p.1, ⟨p.2, hp⟩) : X') else p.2

/-- The extended deformation is continuous on the collar and off its closure. -/
theorem continuousOn_extendDeform (g : IsTwoPieceGluing π P Z T C h) :
    ContinuousOn (extendDeform h) (univ ×ˢ (C ∪ (closure C)ᶜ)) := by
  rw [prod_union]
  refine ContinuousOn.union_of_isOpen ?_ ?_ (isOpen_univ.prod g.isOpen_collar)
    (isOpen_univ.prod isClosed_closure.isOpen_compl)
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp (h.continuous.comp ((continuous_fst.comp
      continuous_subtype_val).prodMk ((continuous_snd.comp continuous_subtype_val).subtype_mk
        fun p => p.2.2)))).congr fun p => ?_
    simp [extendDeform, show p.1.2 ∈ C from p.2.2]
  · refine continuous_snd.continuousOn.congr fun p hp => dif_neg fun hC => hp.2 ?_
    exact subset_closure hC

/-- The image in `X` of the extended deformation does not depend on the preimage. -/
theorem map_extendDeform_eq (g : IsTwoPieceGluing π P Z T C h) {t : unitInterval} {x y : X'}
    (e : π x = π y) : π (extendDeform h (t, x)) = π (extendDeform h (t, y)) := by
  by_cases hx : π x ∈ π '' Z
  · have fix : ∀ a, π a ∈ π '' Z → extendDeform h (t, a) = a := fun a ha => by
      rw [extendDeform]
      split_ifs with hc
      · exact congrArg Subtype.val (g.deform_fix t _ (g.mem_of_mem_compl
          (disjoint_left.1 g.disjoint_piece hc) ha))
      · rfl
    rw [fix x hx, fix y (e ▸ hx), e]
  · rw [g.eq_of_eq e hx]

/-- The extended deformation stays in the piece, the relative part and the collar. -/
theorem extendDeform_mem (t : unitInterval) {x : X'}
    (hx : π x ∈ T ∪ π '' P ∪ π '' C) :
    π (extendDeform h (t, x)) ∈ T ∪ π '' P ∪ π '' C := by
  rw [extendDeform]
  split_ifs with hc
  exacts [.inr ⟨_, (h (t, _)).2, rfl⟩, hx]

/-- The extended deformation fixes the piece and the relative part. -/
theorem extendDeform_eq_self (g : IsTwoPieceGluing π P Z T C h) (t : unitInterval) {x : X'}
    (hx : π x ∈ T ∪ π '' P) : extendDeform h (t, x) = x := by
  rw [extendDeform]
  split_ifs with hc
  · refine congrArg Subtype.val (g.deform_fix t _ ?_)
    rcases hx with hT | hP
    · exact absurd hT (disjoint_left.1 g.disjoint_rel (subset_closure hc))
    · have hxP := disjoint_left.1 g.disjoint_piece hc
      exact g.mem_of_mem_compl hxP (g.image_inter.subset ⟨hP, ⟨x, hxP, rfl⟩⟩)
  · rfl

/-- The extended deformation ends in the piece and the relative part. -/
theorem extendDeform_one_mem (g : IsTwoPieceGluing π P Z T C h) {x : X'}
    (hx : π x ∈ T ∪ π '' P ∪ π '' C) : π (extendDeform h (1, x)) ∈ T ∪ π '' P := by
  rw [extendDeform]
  split_ifs with hc
  · exact .inr (inter_subset_left (g.image_inter.symm.subset ⟨_, g.deform_one _, rfl⟩))
  · rcases g.mem_of_mem_thickening hx with hP | hT | hC
    exacts [.inr ⟨x, hP, rfl⟩, .inl hT, absurd hC hc]

/-- The thickened set lies where the extended deformation is continuous. -/
theorem thickening_subset (g : IsTwoPieceGluing π P Z T C h) :
    π ⁻¹' (T ∪ π '' P ∪ π '' C) ⊆ C ∪ (closure C)ᶜ := fun x hx => by
  rcases g.mem_of_mem_thickening hx with hP | hT | hC
  · exact .inr fun hc => disjoint_left.1
      ((g.disjoint_piece.closure_left g.isClopen.isOpen)) hc hP
  · exact .inr fun hc => disjoint_left.1 g.disjoint_rel hc hT
  · exact .inl hC

variable (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]

/-- **Excision of the piece.**  The map `π` induces an isomorphism of the cohomology of `X`
relative to `T ∪ π P` with that of the complement of `P` relative to `T ∪ Z`. -/
theorem bijective_map_compl [CompactSpace X'] [T2Space X] (g : IsTwoPieceGluing π P Z T C h)
    (n : ℕ) (hm : MapsTo (π.restrict Pᶜ) (Subtype.val ⁻¹' (π ⁻¹' T ∪ Z)) (T ∪ π '' P)) :
    Function.Bijective (relativeCohomology.map R A n (π.restrict Pᶜ) hm) := by
  classical
  set S := T ∪ π '' P with hS
  set V := S ∪ π '' C with hV
  have hπc : IsClosedMap π := π.continuous.isClosedMap
  set ι : C(↥Pᶜ, X) := π.restrict Pᶜ with hι
  set U₀ : Set ↥Pᶜ := Subtype.val ⁻¹' (π ⁻¹' T ∪ Z) with hU₀
  have hmem : ∀ x : ↥Pᶜ, π (x : X') ∈ V → (x : X') ∈ C ∨ x ∈ U₀ := fun x hx => by
    rcases g.mem_of_mem_thickening hx with hP | hT | hC
    exacts [absurd hP x.2, .inr (.inl hT), .inl hC]
  -- the deformation of the thickened piece onto the piece
  have hVS : ∀ k, Subsingleton (relativeCohomology R ↥V A (Subtype.val ⁻¹' S) k) := fun k => by
    have hsurj : Function.Surjective (V.restrictPreimage π) := fun v => by
      obtain ⟨x, hx⟩ := g.surjective v
      exact ⟨⟨x, show π x ∈ V from hx ▸ v.2⟩, Subtype.ext hx⟩
    choose sec hsec using hsurj
    have hq : IsQuotientMap (Prod.map (id : unitInterval → unitInterval) (V.restrictPreimage π)) :=
      (isProperMap_id.prodMap (π.continuous.isProperMap.restrictPreimage V)).isClosedMap
        |>.isQuotientMap (continuous_id.prodMap (π.continuous.restrictPreimage))
          (Function.surjective_id.prodMap fun v => ⟨sec v, hsec v⟩)
    let G : unitInterval × ↥V → ↥V := fun p =>
      ⟨π (extendDeform h (p.1, sec p.2)), extendDeform_mem p.1 (sec p.2).2⟩
    have hG : ∀ p : unitInterval × ↥(π ⁻¹' V), (G (Prod.map id (V.restrictPreimage π) p) : X) =
        π (extendDeform h (p.1, p.2)) := fun p =>
      g.map_extendDeform_eq (congrArg Subtype.val (hsec _))
    refine relativeCohomology.subsingleton_of_homotopy R A k ⟨G, ?_⟩ (fun v => ?_) ?_ fun v => ?_
    · rw [hq.continuous_iff, continuous_induced_rng]
      refine (π.continuous.comp ((g.continuousOn_extendDeform.comp_continuous
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
          fun p => ⟨trivial, g.thickening_subset p.2.2⟩))).congr fun p => (hG p).symm
    · refine Subtype.ext ?_
      change π (extendDeform h (0, sec v)) = v
      rw [extendDeform]
      split_ifs with hc
      · rw [g.deform_zero]; exact congrArg Subtype.val (hsec v)
      · exact congrArg Subtype.val (hsec v)
    · intro t v hv
      change π (extendDeform h (t, sec v)) ∈ S
      rw [g.extendDeform_eq_self t (by
        rw [show π (sec v : X') = v from congrArg Subtype.val (hsec v)]; exact hv),
        show π (sec v : X') = v from congrArg Subtype.val (hsec v)]
      exact hv
    · exact g.extendDeform_one_mem (sec v).2
  -- the deformation of the collar onto its bottom
  have hVU : ∀ k,
      Subsingleton (relativeCohomology R ↥(ι ⁻¹' V) A (Subtype.val ⁻¹' U₀) k) := fun k => by
    have hmap : ∀ (t : unitInterval) (x : ↥(ι ⁻¹' V)), extendDeform h (t, x.1.1) ∈ Pᶜ := by
      intro t x
      rw [extendDeform]
      split_ifs with hc
      exacts [disjoint_left.1 g.disjoint_piece (h (t, _)).2, x.1.2]
    have hfix : ∀ (t : unitInterval) (x : ↥(ι ⁻¹' V)), x.1 ∈ U₀ →
        extendDeform h (t, x.1.1) = x.1.1 := fun t x hx => g.extendDeform_eq_self t (by
      rcases hx with hT | hZ
      exacts [.inl hT, .inr (inter_subset_left (g.image_inter.symm.subset ⟨_, hZ, rfl⟩))])
    refine relativeCohomology.subsingleton_of_homotopy R A k
      ⟨fun p => ⟨⟨extendDeform h (p.1, p.2.1.1), hmap p.1 p.2⟩,
        extendDeform_mem p.1 p.2.2⟩, ?_⟩ (fun x => ?_) (fun t x hx => ?_) fun x => ?_
    · refine Continuous.subtype_mk (Continuous.subtype_mk
        (g.continuousOn_extendDeform.comp_continuous (continuous_fst.prodMk
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
            fun p => ⟨trivial, g.thickening_subset p.2.2⟩) _) _
    · refine Subtype.ext (Subtype.ext ?_)
      change extendDeform h (0, x.1.1) = _
      rw [extendDeform]
      split_ifs with hc
      · rw [g.deform_zero]
      · rfl
    · change (⟨extendDeform h (t, x.1.1), hmap t x⟩ : ↥Pᶜ) ∈ U₀
      rwa [show (⟨extendDeform h (t, x.1.1), hmap t x⟩ : ↥Pᶜ) = x.1 from
        Subtype.ext (hfix t x hx)]
    · change extendDeform h (1, x.1.1) ∈ π ⁻¹' T ∪ Z
      rw [extendDeform]
      split_ifs with hc
      · exact .inr (g.deform_one _)
      · exact (hmem x.1 x.2).resolve_left hc
  -- excision from the thickened piece
  have hemb : IsEmbedding ι := by
    have : CompactSpace ↥Pᶜ := isCompact_iff_compactSpace.1 g.isClopen.compl.isClosed.isCompact
    exact (ι.continuous.isClosedEmbedding fun a b e =>
      Subtype.ext (g.injOn_compl a.2 b.2 e)).isEmbedding
  have hcover : interior (range ι) ∪ interior V = univ := by
    refine eq_univ_iff_forall.2 fun y => ?_
    by_cases hy : y ∈ π '' P
    · right
      refine interior_maximal (s := V) (t := (π '' (Pᶜ ∩ Cᶜ))ᶜ) (fun z hz => ?_)
        (hπc _ (g.isClopen.compl.isClosed.inter g.isOpen_collar.isClosed_compl)).isOpen_compl ?_
      · obtain ⟨x, rfl⟩ := g.surjective z
        by_cases hxP : x ∈ P
        · exact .inl (.inr ⟨x, hxP, rfl⟩)
        · exact .inr ⟨x, by_contra fun hxC => hz ⟨x, ⟨hxP, hxC⟩, rfl⟩, rfl⟩
      · rintro ⟨x, ⟨hxP, hxC⟩, rfl⟩
        exact hxC (g.subset_collar (g.mem_of_mem_compl hxP
          (g.image_inter.subset ⟨hy, ⟨x, hxP, rfl⟩⟩)))
    · left
      refine interior_maximal (s := range ι) (t := (π '' P)ᶜ) (fun z hz => ?_)
        (hπc _ g.isClopen.isClosed).isOpen_compl hy
      obtain ⟨x, rfl⟩ := g.surjective z
      exact ⟨⟨x, fun hxP => hz ⟨x, hxP, rfl⟩⟩, rfl⟩
  have h₁ := relativeCohomology.bijective_map_excision R A ι hemb V hcover n (mapsTo_preimage ι V)
  have hid : MapsTo (ContinuousMap.id X) S V := fun _ hx => .inl hx
  have h₂ := relativeCohomology.bijective_map_id_of_subsingleton R A hVS n hid
  have hid' : MapsTo (ContinuousMap.id ↥Pᶜ) U₀ (ι ⁻¹' V) := fun x hx => .inl (hm hx)
  have h₃ := relativeCohomology.bijective_map_id_of_subsingleton R A hVU n hid'
  have hcomm : relativeCohomology.map R A n ι hm ∘
      relativeCohomology.map R A n (ContinuousMap.id X) hid =
      relativeCohomology.map R A n (ContinuousMap.id ↥Pᶜ) hid' ∘
        relativeCohomology.map R A n ι (mapsTo_preimage ι V) := funext fun c => by
    simp only [Function.comp_apply]
    rw [relativeCohomology.map_map R A n _ _ hid hm c (fun x hx => .inl (hm hx)),
      relativeCohomology.map_map R A n _ _ (mapsTo_preimage ι V) hid' c
        (fun x hx => .inl (hm hx))]
    congr 2
  exact (Function.Bijective.of_comp_iff _ h₂).1 (hcomm ▸ h₃.comp h₁)

/-- The map of the piece onto its image with the relative part. -/
def pieceMap (π : C(X', X)) (P : Set X') (T : Set X) : C(↥P, ↥(T ∪ π '' P)) :=
  ⟨fun x => ⟨π x, .inr ⟨x, x.2, rfl⟩⟩,
    (π.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- **The piece with the relative part.**  The cohomology of `T ∪ π P` relative to `T` is that
of `P` relative to the preimage of `T`. -/
theorem bijective_map_piece [CompactSpace X'] [T2Space X] (g : IsTwoPieceGluing π P Z T C h)
    (n : ℕ) :
    Function.Bijective (relativeCohomology.map R A n (pieceMap π P T)
      (mapsTo_preimage (pieceMap π P T) (Subtype.val ⁻¹' T))) := by
  have hπc : IsClosedMap π := π.continuous.isClosedMap
  have : CompactSpace ↥P := isCompact_iff_compactSpace.1 g.isClopen.isClosed.isCompact
  refine relativeCohomology.bijective_map_excision R A _
    ((pieceMap π P T).continuous.isClosedEmbedding fun a b e =>
      Subtype.ext (g.injOn a.2 b.2 (congrArg Subtype.val e))).isEmbedding _ ?_ n _
  refine eq_univ_iff_forall.2 fun y => ?_
  by_cases hy : (y : X) ∈ π '' P
  · left
    refine interior_maximal (s := range (pieceMap π P T))
      (t := Subtype.val ⁻¹' (T ∩ π '' Pᶜ)ᶜ) (fun z hz => ?_)
      ((g.isClosed.inter (hπc _ g.isClopen.compl.isClosed)).isOpen_compl.preimage
        continuous_subtype_val) ?_
    · rcases z.2 with hT | ⟨x, hx, e⟩
      · obtain ⟨x, hx⟩ := g.surjective z
        exact ⟨⟨x, by_contra fun hxP => hz ⟨hT, ⟨x, hxP, hx⟩⟩⟩, Subtype.ext hx⟩
      · exact ⟨⟨x, hx⟩, Subtype.ext e⟩
    · exact fun hc => g.notMem_rel (g.image_inter.subset ⟨hy, hc.2⟩) hc.1
  · right
    refine interior_maximal (s := Subtype.val ⁻¹' T) (t := Subtype.val ⁻¹' (π '' P)ᶜ)
      (fun z hz => z.2.resolve_right hz)
      ((hπc _ g.isClopen.isClosed).isOpen_compl.preimage continuous_subtype_val) hy

/-- **The long exact sequence of a gluing.**  With `a` the pull-back from `(X, T ∪ π P)` after
excision, `b` the restriction to the piece and `δ` the connecting homomorphism of the triple,
the sequence of the two pieces is exact, and `a` is injective in degree zero. -/
theorem exists_exact_sequence [CompactSpace X'] [T2Space X] (g : IsTwoPieceGluing π P Z T C h)
    (hm : MapsTo (π.restrict Pᶜ) (Subtype.val ⁻¹' (π ⁻¹' T ∪ Z)) (T ∪ π '' P))
    (hb : MapsTo (π.restrict P) (pieceMap π P T ⁻¹' (Subtype.val ⁻¹' T)) T)
    (hid : MapsTo (ContinuousMap.id X) T (T ∪ π '' P)) :
    ∃ (a : ∀ q, relativeCohomology R ↥Pᶜ A (Subtype.val ⁻¹' (π ⁻¹' T ∪ Z)) q →ₗ[R]
          relativeCohomology R X A T q)
      (δ : ∀ q, relativeCohomology R ↥P A (pieceMap π P T ⁻¹' (Subtype.val ⁻¹' T)) q →ₗ[R]
          relativeCohomology R ↥Pᶜ A (Subtype.val ⁻¹' (π ⁻¹' T ∪ Z)) (q + 1)),
      (∀ q c, a q (relativeCohomology.map R A q (π.restrict Pᶜ) hm c) =
          relativeCohomology.map R A q (ContinuousMap.id X) hid c) ∧
      (∀ q c, δ q (relativeCohomology.map R A q (pieceMap π P T)
          (mapsTo_preimage (pieceMap π P T) (Subtype.val ⁻¹' T)) c) =
        relativeCohomology.map R A (q + 1) (π.restrict Pᶜ) hm
          (relativeCohomology.connecting R A (T ∪ π '' P) (Subtype.val ⁻¹' T) q c)) ∧
      Function.Injective (a 0) ∧
      (∀ q, LinearMap.range (a q) =
        LinearMap.ker (relativeCohomology.map R A q (π.restrict P) hb)) ∧
      (∀ q, LinearMap.range (relativeCohomology.map R A q (π.restrict P) hb) =
        LinearMap.ker (δ q)) ∧
      ∀ q, LinearMap.range (δ q) = LinearMap.ker (a (q + 1)) := by
  let eC := fun q => LinearEquiv.ofBijective _ (g.bijective_map_compl R A q hm)
  let eP := fun q => LinearEquiv.ofBijective _ (g.bijective_map_piece R A q)
  refine ⟨fun q => relativeCohomology.map R A q (ContinuousMap.id X) hid ∘ₗ
      (eC q).symm.toLinearMap,
    fun q => (eC (q + 1)).toLinearMap ∘ₗ
      relativeCohomology.connecting R A (T ∪ π '' P) (Subtype.val ⁻¹' T) q ∘ₗ
        (eP q).symm.toLinearMap,
    fun q c => ?_, fun q c => ?_, ?_, ?_, ?_, ?_⟩
  · rw [LinearMap.comp_apply, LinearEquiv.coe_coe,
      ← LinearEquiv.ofBijective_apply (hf := g.bijective_map_compl R A q hm)
        (relativeCohomology.map R A q (π.restrict Pᶜ) hm) c, LinearEquiv.symm_apply_apply]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← LinearEquiv.ofBijective_apply (hf := g.bijective_map_piece R A q)
      (relativeCohomology.map R A q (pieceMap π P T) (mapsTo_preimage _ _)) c,
      LinearEquiv.symm_apply_apply]
    rfl
  · refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
    obtain ⟨d, rfl⟩ := (eC 0).surjective c
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at hc
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ d
    rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_zero_iff,
      mem_relativeCoboundaries_zero_iff] at hc
    change singularCochainMap R A 0 (ContinuousMap.id X) φ.1 = 0 at hc
    rw [singularCochainMap_id, LinearMap.id_apply] at hc
    rw [(relativeCohomology.mk_eq_zero_iff φ).2 (by rw [hc]; exact Submodule.zero_mem _), map_zero]
  all_goals
    intro q
    have hι : MapsTo ((ContinuousMap.id X).restrict (T ∪ π '' P))
      (Subtype.val ⁻¹' T) T := fun _ hx => hx
  · -- at `H(X, T)`
    have key : ∀ c, relativeCohomology.map R A q (π.restrict P) hb c =
        eP q (relativeCohomology.map R A q ((ContinuousMap.id X).restrict _) hι c) := fun c =>
      (relativeCohomology.map_map R A q _ (pieceMap π P T) hι
        (mapsTo_preimage (pieceMap π P T) (Subtype.val ⁻¹' T)) c hb).symm
    refine le_antisymm ?_ fun c hc => ?_
    · rintro _ ⟨c, rfl⟩
      rw [LinearMap.mem_ker, key, LinearMap.comp_apply,
        relativeCohomology.map_restrict_map_id R A q hid hι, map_zero]
    · rw [LinearMap.mem_ker, key, map_eq_zero_iff _ (eP q).injective] at hc
      obtain ⟨c', rfl⟩ :=
        relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero R A q hid hι c hc
      exact ⟨eC q c', congrArg _ ((eC q).symm_apply_apply c')⟩
  · -- at `H(P, T)`
    have key : ∀ c, relativeCohomology.map R A q (π.restrict P) hb c =
        eP q (relativeCohomology.map R A q ((ContinuousMap.id X).restrict _) hι c) := fun c =>
      (relativeCohomology.map_map R A q _ (pieceMap π P T) hι
        (mapsTo_preimage (pieceMap π P T) (Subtype.val ⁻¹' T)) c hb).symm
    refine le_antisymm ?_ fun c hc => ?_
    · rintro _ ⟨c, rfl⟩
      simp only [LinearMap.mem_ker, key, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply, relativeCohomology.connecting_map_restrict R A q hι,
        map_zero]
    · simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
        map_eq_zero_iff _ (eC (q + 1)).injective] at hc
      obtain ⟨c', hc'⟩ := relativeCohomology.exists_map_restrict_eq_of_connecting_eq_zero R A q
        subset_union_left hι _ hc
      exact ⟨c', by rw [key, hc', LinearEquiv.apply_symm_apply]⟩
  · -- at `H(Pᶜ, T ∪ Z)`
    refine le_antisymm ?_ fun c hc => ?_
    · rintro _ ⟨c, rfl⟩
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply, relativeCohomology.map_id_connecting R A q hid]
    · simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe] at hc
      obtain ⟨c', hc'⟩ :=
        relativeCohomology.exists_connecting_eq_of_map_id_eq_zero R A q hid _ hc
      exact ⟨eP q c', by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, hc',
          LinearEquiv.apply_symm_apply]⟩

end IsTwoPieceGluing

end AlgebraicTopology
