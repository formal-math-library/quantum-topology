import Canon.Other.Proofs.Lemmas.Knot.Cobordism.TangleCobordismLaws
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.InsertionExists
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.TangleMaps.Assembly
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.TangleMaps.Dotted
import Canon.Other.Proofs.LinkHomology.BarNatan.TangleCanopoly

/-!
# The morphism of canopolies of Theorem 5

The maps of cobordisms of tangle diagrams form a morphism of canopolies that restricts to the maps
of movies, and faithful closings show that there is only one up to homotopy and sign.

## Main definitions

* `Canon.TangleCobordism.chosenMap`: a map of each cobordism of tangle diagrams.

## Main results

* `Canon.TangleCobordism.exists_isCanopolyMorphism`: existence, degree and uniqueness.
-/

noncomputable section

namespace Canon.TangleCobordism

open CategoryTheory Set BarNatan LinkHomology

/-- A map of each cobordism of tangle diagrams. -/
def chosenMap ⦃X Y : DrawnDiagram⦄ ⦃c : ℝ × ℝ⦄ ⦃r : ℝ⦄ ⦃b : ℕ⦄ ⦃W W' : DrawnTangle b⦄
    (C : TangleCobordism X Y c r W W') : W.MapTo W' :=
  C.exists_isMap_isHomogeneousMap.choose

/-- It is a map. -/
theorem isMap_chosenMap {X Y : DrawnDiagram} {c : ℝ × ℝ} {r : ℝ} {b : ℕ} {W W' : DrawnTangle b}
    (C : TangleCobordism X Y c r W W') : C.IsMap (chosenMap C) :=
  C.exists_isMap_isHomogeneousMap.choose_spec.1

/-- Cobordisms agreeing over the disc have the same maps. -/
theorem IsMap.of_agreesOver {X Y X' Y' : DrawnDiagram} {c : ℝ × ℝ} {r : ℝ} {b : ℕ}
    {W W' : DrawnTangle b} {C : TangleCobordism X Y c r W W'}
    {C' : TangleCobordism X' Y' c r W W'}
    (h : C.toLinkCobordism.AgreesOver C'.toLinkCobordism c r) {f : W.MapTo W'}
    (hf : C'.IsMap f) : C.IsMap f :=
  fun A B S hS hmem hframe => hf A B S hS
    (fun p hp => (hmem p hp).trans (h.mem_iff p hp))
    (fun p u v hp => (hframe p u v hp).trans (h.isPositiveFrame_iff p u v hp))

/-- The chosen maps form a morphism of canopolies. -/
theorem isCanopolyMorphism_chosenMap : IsCanopolyMorphism chosenMap where
  isotopic C₀ C C' h h' :=
    (isMap_chosenMap C₀).homotopic (((isMap_chosenMap C').of_isIsotopic h').of_agreesOver h)
  product hW := (isMap_chosenMap _).homotopic (isMap_product_id hW)
  stack C C' := (isMap_chosenMap _).homotopic ((isMap_chosenMap C).stack (isMap_chosenMap C'))
  insertion C I := (isMap_chosenMap _).homotopic ((isMap_chosenMap C).widen I)

/-- A bounded picture inside a disc lies inside a smaller concentric one. -/
theorem exists_smaller_disc (L : Link) {c : ℝ × ℝ} {r a : ℝ} (ha : a ∈ Ioo 0 r)
    (hin : ∀ i s, L.shadow i s ∈ openRoundDisc c r) :
    ∃ t ∈ Ioo a r, ∀ i s, L.shadow i s ∈ openRoundDisc c t := by
  have hK : IsCompact (⋃ i, L.shadow i '' Icc 0 1) :=
    isCompact_iUnion fun i => isCompact_Icc.image (L.contDiff_shadow_infty i).continuous
  obtain ⟨m, hm, hmax⟩ : ∃ m < r ^ 2, ∀ x ∈ ⋃ i, L.shadow i '' Icc 0 1,
      (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 ≤ m := by
    rcases (⋃ i, L.shadow i '' Icc (0 : ℝ) 1).eq_empty_or_nonempty with h | h
    · exact ⟨0, by nlinarith [ha.1, ha.2], by simp [h]⟩
    obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn h
      ((by fun_prop : Continuous fun x : ℝ × ℝ =>
        (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2).continuousOn)
    obtain ⟨i, s, -, rfl⟩ := mem_iUnion.1 hx
    exact ⟨_, hin i s, fun y hy => hmax hy⟩
  have hr : 0 < r := ha.1.trans ha.2
  obtain ⟨t, ⟨ht1, ht2⟩, hmt⟩ : ∃ t ∈ Ioo a r, m < t ^ 2 := by
    refine ⟨√((max (a ^ 2) m + r ^ 2) / 2), ⟨?_, ?_⟩, ?_⟩
    · rw [Real.lt_sqrt ha.1.le]
      nlinarith [le_max_left (a ^ 2) m, pow_lt_pow_left₀ ha.2 ha.1.le two_ne_zero]
    · rw [Real.sqrt_lt' hr]
      have := max_lt (pow_lt_pow_left₀ ha.2 ha.1.le two_ne_zero) hm
      linarith
    · rw [Real.sq_sqrt (by positivity)]
      have := le_max_right (a ^ 2) m
      linarith
  refine ⟨t, ⟨ht1, ht2⟩, fun i s => ?_⟩
  have hmem : L.shadow i s ∈ ⋃ i, L.shadow i '' Icc 0 1 := by
    refine mem_iUnion.2 ⟨i, Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
    rw [Int.fract, sub_eq_add_neg, ← Int.cast_neg, L.shadow_add_int]
  exact lt_of_le_of_lt (hmax _ hmem) hmt

/-- They restrict to the maps of movies. -/
theorem restrictsToMovieMaps_chosenMap : RestrictsToMovieMaps chosenMap := by
  intro X Y c r C hin T hT J φ hφ
  obtain ⟨a, ha, hC⟩ := C.isSupported
  obtain ⟨t, ⟨hat, htr⟩, hXt⟩ := exists_smaller_disc X.link ha hin
  have ht : 0 < t := ha.1.trans hat
  have hsupp : C.toLinkCobordism.IsSupportedOver c t := ⟨a, ⟨ha.1, hat⟩, hC⟩
  obtain ⟨a', ha', hout⟩ := hsupp.agreesOn
  have hag : X.link.AgreesOn Y.link (openRoundDisc c t)ᶜ :=
    hout.mono fun x hx hmem => hx (lt_of_lt_of_le hmem (pow_le_pow_left₀ ha'.1.le ha'.2.le 2))
  have hsub : roundDisc c t ⊆ openRoundDisc c r := fun x hx =>
    lt_of_le_of_lt (show _ ≤ t ^ 2 from hx) (pow_lt_pow_left₀ htr ht.le two_ne_zero)
  have hYt := hout.shadow_mem (fun x hx =>
    lt_of_le_of_lt (show _ ≤ a' ^ 2 from hx) (pow_lt_pow_left₀ ha'.2 ha'.1.le two_ne_zero)) hXt
  let C₀ : TangleCobordism X Y c t X.asTangle Y.asTangle :=
    { toCollaredCobordism := C.toCollaredCobordism
      isSupported := hsupp
      isOver := X.isOver_asTangle ht hXt
      isOver' := Y.isOver_asTangle ht hYt
      rim_eq := C.rim_eq }
  obtain ⟨I⟩ := DrawnTangle.exists_insertion_asTangle hag C₀.isOver C₀.isOver' C₀.rim_eq hsub
    (ht.trans htr) hin
  have hmap : C.IsMap (I.map (chosenMap C₀)) :=
    ((isMap_chosenMap C₀).widen I).of_agreesOver ⟨fun _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩
  exact (toKobUpToSign_map_eq ((isMap_chosenMap C).homotopic hmap)).trans
    (isMap_chosenMap C₀ X Y C.toLinkCobordism hsupp (fun _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
      c r I hin T hT J φ hφ)

/-- The values are determined by the laws and the restriction. -/
theorem sameClass_of_isCanopolyMorphism
    {K : ∀ ⦃X Y : DrawnDiagram⦄ ⦃c : ℝ × ℝ⦄ ⦃r : ℝ⦄ ⦃b : ℕ⦄ ⦃W W' : DrawnTangle b⦄,
      TangleCobordism X Y c r W W' → W.MapTo W'}
    (hK : IsCanopolyMorphism K)
    (hres : RestrictsToMovieMaps K) {X Y : DrawnDiagram} {c : ℝ × ℝ} {r : ℝ} {b : ℕ}
    {W W' : DrawnTangle b} (C : TangleCobordism X Y c r W W') :
    SameClass (K C) (chosenMap C) := by
  obtain ⟨O, X', hc, hr, hfaith, ⟨P⟩, hX⟩ := DrawnTangle.exists_faithful_closing C.isOver
  obtain ⟨Y', Q, S, -, hS, hag⟩ := C.exists_filledTransplant hc hr P hX
  obtain ⟨T, hT, J, φ, hφ⟩ := S.toLinkCobordism.exists_isotopic_formalMovieMap
  subst hc hr
  let C' : TangleCobordism X' Y' O.center O.radius W W' :=
    { toCollaredCobordism := S
      isSupported := hS
      isOver := P.isOver
      isOver' := Q.isOver
      rim_eq := C.rim_eq }
  have key : ∀ L, IsCanopolyMorphism L → RestrictsToMovieMaps L →
      (toKobUpToSign ℤ).map ((P.insertion Q C.rim_eq).map (L C)) = (toKobUpToSign ℤ).map φ :=
    fun L hL hLres => by
      refine ((P.insertion Q C.rim_eq).toKobUpToSign_map_congr
        (hL.isotopic C C' C' ?_ (isIsotopic_equivalence.refl C'))).trans ?_
      · exact ⟨fun p hp => (hag.mem_iff p hp).symm,
          fun p u v hp => (hag.isPositiveFrame_iff p u v hp).symm⟩
      exact (toKobUpToSign_map_eq (hL.insertion C' (P.insertion Q C.rim_eq))).symm.trans
        (hLres (C'.widen (P.insertion Q C.rim_eq)) P.shadow_mem T hT J φ hφ)
  exact hfaith W' C.rim_eq X' Y' P Q (K C) (chosenMap C) ((key K hK hres).trans
    (key chosenMap isCanopolyMorphism_chosenMap restrictsToMovieMaps_chosenMap).symm)

/-- Cobordisms of tangle diagrams have the maps of exactly one morphism of canopolies that
restricts to the maps of movies, of degree the degree of the cobordism. -/
theorem exists_isCanopolyMorphism (k : Type*) [CommRing k] :
    ∃ K, IsCanopolyMorphism K ∧ RestrictsToMovieMaps K ∧
      (∀ X Y c r b (W W' : DrawnTangle b) (C : TangleCobordism X Y c r W W'),
        DrawnTangle.IsOfDegree k (K C) C.degree) ∧
      ∀ K', IsCanopolyMorphism K' → RestrictsToMovieMaps K' →
        ∀ X Y c r b (W W' : DrawnTangle b) (C : TangleCobordism X Y c r W W'),
          DrawnTangle.IsDottedEqual k (K' C) (K C) :=
  ⟨chosenMap, isCanopolyMorphism_chosenMap, restrictsToMovieMaps_chosenMap,
    fun _ _ _ _ _ _ _ C =>
      DrawnTangle.isOfDegree_of_isHomogeneousMap k C.exists_isMap_isHomogeneousMap.choose_spec.2,
    fun _ h h' _ _ _ _ _ _ _ C =>
      DrawnTangle.isDottedEqual_of_homotopic k (sameClass_of_isCanopolyMorphism h h' C)⟩

end Canon.TangleCobordism

end
