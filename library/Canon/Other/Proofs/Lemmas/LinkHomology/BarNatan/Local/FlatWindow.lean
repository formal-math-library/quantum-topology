import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Generator
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.TopDegree
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.LocalMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SameSlot
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.SignedReaching

/-!
# The value of a flat window

Over the disc of a flat window the pictures are crossingless. Where the time has no local maximum
there is no death: a birth or a saddle maps the brackets by a signed surface all of whose
components reach the target, in the small disc and so, through a cut, in the disc of the window.
Without local minima saddles and deaths reach the source in the same way. Composites are of the
same kind, and between a pairing at the start and one at the end whose union is one curve such a
map is known up to sign from its degree.

## Main definitions

* `IsReachingMap`.

## Main results

* `IsReachingMap.comp`, `Cut.isReachingMap_map`, `Cut.isReachingMap_map_slot`;
* `isReachingMap_of_renumber`;
* `IsReachingMap.eq_or_eq_neg`, `IsDegreeGenerator.isReachingMap`;
* `isReachingMap_of_isDiscs`, `IsDegreeGenerator.isReachingMap_of_degree`: births and saddles in
  their small discs.
-/

noncomputable section

namespace Canon.BarNatan

open CategoryTheory UndottedCob UnorientedVirtualTangleDiagram HomologicalComplex

variable {n : ℕ} {R : Type} [CommRing R] {T T' T'' : VirtualTangleDiagram n}
  {hT : T.IsPlanar} {hT' : T'.IsPlanar} {hT'' : T''.IsPlanar} {d e : ℤ} {side : Bool}

/-- All entries of a map of brackets are signed surfaces of degree `d` that reach the target
(`side = true`) or the source. -/
def IsReachingMap (side : Bool) (d : ℤ)
    (f : T.bracket R hT ⟶ T'.bracket R hT') : Prop :=
  ∀ (r : ℤ) (B : T.Layer r) (B' : T'.Layer r), IsSignedReaching side d (f.f r B B')

/-- A crossingless code has one state, in degree zero. -/
theorem layer_of_isEmpty (T : VirtualTangleDiagram n) [IsEmpty (Fin T.numCrossings)] {r : ℤ}
    (B : T.Layer r) : B.1 = ∅ ∧ r = 0 := by
  have hB : B.1 = ∅ := Finset.eq_empty_of_isEmpty _
  have h : ((B.1.card : ℕ) : ℤ) - T.numNegative = r := B.2
  rw [hB, VirtualTangleDiagram.numNegative, Finset.eq_empty_of_isEmpty (Finset.filter _ _)] at h
  simp only [Finset.card_empty, Nat.cast_zero, sub_zero] at h
  exact ⟨hB, h.symm⟩

/-- The only state of a crossingless code. -/
def emptyLayer (T : VirtualTangleDiagram n) [IsEmpty (Fin T.numCrossings)] : T.Layer 0 :=
  ⟨∅, by rw [VirtualTangleDiagram.numNegative, Finset.eq_empty_of_isEmpty (Finset.filter _ _)]
         rfl⟩

/-- A crossingless code without free circles has no circles. -/
theorem isEmpty_circle_of_isEmpty [IsEmpty (Fin T.numCrossings)] (hT : T.IsPlanar)
    (hfree : T.numFreeCircles = 0) (B : Finset (Fin T.numCrossings)) :
    IsEmpty (stateSmoothing hT B).Circle := by
  refine ⟨?_⟩
  rintro (K | x)
  · obtain ⟨z, hz⟩ := exists_mem_circle K
    rcases z with ⟨x, -⟩ | o
    · exact isEmptyElim x
    · exact (Finset.mem_filter.1 K.2).2 o hz
  · exact (Fin.cast hfree x).elim0

/-- A map between crossingless brackets is known from its only entry. -/
theorem hom_ext_emptyLayer [IsEmpty (Fin T.numCrossings)] [IsEmpty (Fin T'.numCrossings)]
    {u v : T.bracket R hT ⟶ T'.bracket R hT'}
    (h : u.f 0 (emptyLayer T) (emptyLayer T') = v.f 0 (emptyLayer T) (emptyLayer T')) : u = v := by
  ext r : 1
  refine Mat_.hom_ext _ _ fun (B : T.Layer r) (B' : T'.Layer r) => ?_
  obtain ⟨hB, rfl⟩ := layer_of_isEmpty T B
  obtain rfl : B = emptyLayer T := Subtype.ext hB
  obtain rfl : B' = emptyLayer T' := Subtype.ext (layer_of_isEmpty T' B').1
  exact h

namespace Cobordism

open ComponentData Sum

/-- Discs reach the end opposite to one without circles. -/
theorem IsDiscs.reachesEnd {S S' : Smoothing n} {side : Bool} {φ : Cobordism S S'}
    (hφ : φ.IsDiscs) (h : if side then IsEmpty S.Circle else IsEmpty S'.Circle) :
    φ.ReachesEnd side := by
  have hne : ∀ p ∈ φ.components, ∃ a, a ∈ p.boundary := fun p hp => by
    have h := (hφ p hp).1.2.1
    rw [boundaryCircles_eq_card_image] at h
    exact Finset.Nonempty.of_image (Finset.card_pos.1 (h ▸ one_pos))
  cases side
  · have h' : IsEmpty S'.Circle := h
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨a, ha⟩ := hne q hq
    rcases a with c | c | i
    exacts [⟨inl c, Finset.mem_image.2 ⟨_, ha, rfl⟩⟩, isEmptyElim c,
      ⟨inr i, Finset.mem_image.2 ⟨_, ha, rfl⟩⟩]
  · have h' : IsEmpty S.Circle := h
    intro p hp
    obtain ⟨a, ha⟩ := hne p hp
    rcases a with c | a
    exacts [isEmptyElim c, ⟨a, ha⟩]

end Cobordism

variable {f : T.bracket R hT ⟶ T'.bracket R hT'} {g : T'.bracket R hT' ⟶ T''.bracket R hT''}

/-- The identity of a crossingless bracket reaches both ends. -/
theorem isReachingMap_id [IsEmpty (Fin T.numCrossings)] :
    IsReachingMap side 0 (𝟙 (T.bracket R hT)) := by
  intro r B B'
  obtain ⟨hB, rfl⟩ := layer_of_isEmpty T B
  obtain rfl : B' = B := Subtype.ext ((layer_of_isEmpty T B').1.trans hB.symm)
  have h := isSignedReaching_relabel (side := side) (k := R)
    (S := stateSmoothing hT B'.1) (Equiv.refl _) rfl 0
  have he : ((-1) ^ 0 : R) • (relabelIso (k := R)
      (Equiv.refl (stateSmoothing hT B'.1).Circle) rfl).hom =
      𝟙 (⟨stateSmoothing hT B'.1⟩ : UndottedCob R n) := by
    rw [pow_zero, one_smul]
    exact Subtype.ext (congrArg (localClass _) (Cobordism.relabel_refl _))
  rw [he] at h
  rw [HomologicalComplex.id_f]
  exact (Mat_.id_apply_self ((T.bracket R hT).X 0) B').symm ▸ h

/-- Composites of such maps through a crossingless code are such, the degrees added. -/
theorem IsReachingMap.comp [IsEmpty (Fin T.numCrossings)] [IsEmpty (Fin T'.numCrossings)]
    (hf : IsReachingMap side d f) (hg : IsReachingMap side e g) :
    IsReachingMap side (d + e) (f ≫ g) := by
  intro r B B''
  obtain ⟨-, rfl⟩ := layer_of_isEmpty T B
  have h : (f ≫ g).f 0 B B'' = f.f 0 B (emptyLayer T') ≫ g.f 0 (emptyLayer T') B'' := by
    rw [HomologicalComplex.comp_f]
    exact entry_comp (f.f 0) (g.f 0) B (emptyLayer T') B'' fun z hz =>
      absurd (Subtype.ext ((layer_of_isEmpty T' z).1.trans rfl)) hz
  rw [h]
  exact (hf _ _ _).comp (hg _ _ _)

/-- Maps of crossingless pieces that reach one end give one that reaches that end. -/
theorem Cut.isReachingMap_map {m : ℕ} {k : Fin m → ℕ} {A : ArcCode k n}
    {P P' : ∀ i, VirtualTangleDiagram (k i)} {hP : ∀ i, (P i).IsPlanar}
    {hP' : ∀ i, (P' i).IsPlanar} [∀ i, IsEmpty (Fin (P i).numCrossings)]
    [∀ i, IsEmpty (Fin (P' i).numCrossings)] (c : Cut A P T) (c' : Cut A P' T')
    (e : Fin m → ℤ)
    {f : ∀ i, (P i).bracket R (hP i) ⟶ (P' i).bracket R (hP' i)}
    (hf : ∀ i, IsReachingMap side (e i) (f i)) :
    IsReachingMap side (∑ i, e i) (c.map c' hT hT' f) := by
  intro r B B'
  obtain ⟨x, rfl⟩ := (c.layerEquiv (R := R) hP r).surjective B
  obtain ⟨y, rfl⟩ := (c'.layerEquiv (R := R) hP' r).surjective B'
  obtain ⟨N, hN⟩ := c.exists_map_entry c' hT hT' f r x y
  rw [hN]
  have hmid : IsSignedReaching side (∑ i, e i) (Functor.mapEntry (A.cobFunctor R)
      (fun i => (P i).bracket R (hP i)) (fun i => (P' i).bracket R (hP' i)) f x.1 y.1) := by
    refine IsSignedReaching.fill A e fun i => ?_
    show IsSignedReaching side (e i) (homEntry (f i) (x.1 i) (y.1 i))
    obtain ⟨s, (u : (P i).Layer s)⟩ := x.1 i
    obtain ⟨t, (v : (P' i).Layer t)⟩ := y.1 i
    obtain ⟨-, rfl⟩ := layer_of_isEmpty _ u
    obtain ⟨-, rfl⟩ := layer_of_isEmpty _ v
    rw [homEntry, degreeMatrix_self]
    exact hf i 0 u v
  obtain ⟨a, φ, hφ, hφr, hφd, hφe⟩ := ((isSignedReaching_relabel (side := side)
    (c.circleEquiv hP hT fun i => summandState (x.1 i)).symm
    (c.matching_eq hP hT fun i => summandState (x.1 i)).symm N).comp hmid).comp
    (isSignedReaching_relabel (c'.circleEquiv hP' hT' fun i => summandState (y.1 i))
      (c'.matching_eq hP' hT' fun i => summandState (y.1 i)) 0)
  refine ⟨a, φ, hφ, hφr, hφd.trans (by ring), Eq.trans ?_ hφe⟩
  have hrw : ∀ {W X Y Z : UndottedCob R n} (u : W ⟶ X) (v : X ⟶ Y) (w : Y ⟶ Z) (b : R),
      b • (u ≫ v ≫ w) = ((b • u) ≫ v) ≫ ((-1 : R) ^ 0 • w) := fun u v w b => by
    simp [Category.assoc]
  exact hrw _ _ _ _

/-- The map of a renumbering of crossingless codes reaches both ends. -/
theorem isReachingMap_of_renumber [IsEmpty (Fin T.numCrossings)] [IsEmpty (Fin T'.numCrossings)]
    {σ : Fin T.numCrossings ≃ Fin T'.numCrossings}
    {τ : Fin T.numFreeCircles ≃ Fin T'.numFreeCircles}
    (hσ : IsRenumbering (D := T.toUnorientedVirtualTangleDiagram)
      (D' := T'.toUnorientedVirtualTangleDiagram) σ)
    (hsign : ∀ x, T'.isPositive (σ x) = T.isPositive x)
    (hf : ∀ r (B : T.Layer r), f.f r B (VirtualTangleDiagram.renumberLayer σ hsign r B) =
      (renumberState R hσ τ hT hT' B.1).hom) : IsReachingMap side 0 f := by
  intro r B B'
  obtain ⟨-, rfl⟩ := layer_of_isEmpty T B
  obtain rfl : B' = VirtualTangleDiagram.renumberLayer σ hsign 0 B :=
    Subtype.ext ((layer_of_isEmpty T' B').1.trans (Finset.eq_empty_of_isEmpty _).symm)
  rw [hf 0 B]
  exact isSignedReaching_relabel _ (hσ.matching_eq hT hT' B.1) _

/-- A map that reaches one end, put into one piece of crossingless cuts with identities at the
others, reaches that end. -/
theorem Cut.isReachingMap_map_slot {m : ℕ} {k : Fin m → ℕ} {A : ArcCode k n}
    {P P' : ∀ i, VirtualTangleDiagram (k i)} {hP : ∀ i, (P i).IsPlanar}
    {hP' : ∀ i, (P' i).IsPlanar} [∀ i, IsEmpty (Fin (P i).numCrossings)]
    [∀ i, IsEmpty (Fin (P' i).numCrossings)] (c : Cut A P T) (c' : Cut A P' T') {j : Fin m}
    (hsame : ∀ i, i ≠ j → P i = P' i) {f : (P j).bracket R (hP j) ⟶ (P' j).bracket R (hP' j)}
    (hf : IsReachingMap side d f) :
    IsReachingMap side d (c.map c' hT hT' (slotFamily j f)) := by
  classical
  have := c.isReachingMap_map c' (hT := hT) (hT' := hT') (fun i => if i = j then d else 0)
    (f := slotFamily j f) (side := side) fun i => by
      rcases eq_or_ne i j with rfl | hi
      · rwa [slotFamily_self, if_pos rfl]
      · rw [slotFamily_of_ne hi, if_neg hi, sameMap, dif_pos (hsame i hi)]
        have key : ∀ {U : VirtualTangleDiagram (k i)} {hU : U.IsPlanar}, P i = U →
            ∀ h : (P i).bracket R (hP i) = U.bracket R hU,
              IsReachingMap side 0 (eqToHom h) := by
          rintro U hU rfl h
          rw [eqToHom_refl]
          exact isReachingMap_id
        exact key (hsame i hi) _
  simpa using this

/-- Between a pairing at the start and one at the end on one curve, such maps of one degree agree
up to sign. -/
theorem IsReachingMap.eq_or_eq_neg [IsEmpty (Fin T.numCrossings)]
    [IsEmpty (Fin T'.numCrossings)] (hfree₀ : T.numFreeCircles = 0) (hfree : T'.numFreeCircles = 0)
    (hcurve : ∀ i j : Fin n, j ∈ closureUnder (stateSmoothing hT ∅).arc
      (stateSmoothing hT' ∅).arc i) {side' : Bool} {g : T.bracket R hT ⟶ T'.bracket R hT'}
    (hf : IsReachingMap side d f) (hg : IsReachingMap side' d g) : f = g ∨ f = -g := by
  have hempty0 : IsEmpty (stateSmoothing hT (emptyLayer T).1).Circle :=
    isEmpty_circle_of_isEmpty hT hfree₀ _
  have hempty : IsEmpty (stateSmoothing hT' (emptyLayer T').1).Circle :=
    isEmpty_circle_of_isEmpty hT' hfree _
  refine ((@IsSignedReaching.eq_or_eq_neg n R _ ((T.bracket R hT).X 0 |>.X (emptyLayer T))
    ((T'.bracket R hT').X 0 |>.X (emptyLayer T')) d side hempty0 hempty hcurve side' _ _ (hf 0 _ _)
    (hg 0 _ _))).imp
    hom_ext_emptyLayer hom_ext_emptyLayer

/-- A map of the brackets of crossingless codes whose entry is discs reaches the end opposite to
one without circles: so do births, saddles and deaths in their small discs. -/
theorem isReachingMap_of_isDiscs [IsEmpty (Fin T.numCrossings)] [IsEmpty (Fin T'.numCrossings)]
    (hfree : if side then T.numFreeCircles = 0 else T'.numFreeCircles = 0)
    (φ : Cobordism (stateSmoothing hT (emptyLayer T).1) (stateSmoothing hT' (emptyLayer T').1))
    (hφ : φ.IsDiscs) (m : ℕ) (h : f.f 0 (emptyLayer T) (emptyLayer T') =
      ((-1) ^ m : R) • ofCobordism φ hφ.isUndotted) : IsReachingMap side φ.degree f := by
  intro r B B'
  obtain ⟨hB, rfl⟩ := layer_of_isEmpty T B
  obtain rfl : B = emptyLayer T := Subtype.ext hB
  obtain rfl : B' = emptyLayer T' := Subtype.ext (layer_of_isEmpty T' B').1
  refine ⟨m, φ, hφ.isUndotted, hφ.reachesEnd ?_, rfl, h⟩
  cases side
  exacts [isEmpty_circle_of_isEmpty hT' hfree _, isEmpty_circle_of_isEmpty hT hfree _]

/-- Discs between crossingless codes give a map of their brackets. -/
theorem exists_hom_entry [IsEmpty (Fin T.numCrossings)] [IsEmpty (Fin T'.numCrossings)]
    (φ : Cobordism (stateSmoothing hT (emptyLayer T).1) (stateSmoothing hT' (emptyLayer T').1))
    (hφ : φ.IsDiscs) : ∃ u : T.bracket R hT ⟶ T'.bracket R hT',
      u.f 0 (emptyLayer T) (emptyLayer T') = ofCobordism φ hφ.isUndotted := by
  have key : ∀ (r : ℤ) (B : T.Layer r) (B' : T'.Layer r),
      ∃ x : ((T.bracket R hT).X r).X B ⟶ ((T'.bracket R hT').X r).X B',
        ∀ h : r = 0, HEq x (ofCobordism (k := R) φ hφ.isUndotted) := by
    intro r B B'
    obtain ⟨hB, rfl⟩ := layer_of_isEmpty T B
    obtain rfl : B = emptyLayer T := Subtype.ext hB
    obtain rfl : B' = emptyLayer T' := Subtype.ext (layer_of_isEmpty T' B').1
    exact ⟨ofCobordism φ hφ.isUndotted, fun _ => HEq.rfl⟩
  choose x hx using key
  refine ⟨⟨fun r => x r, fun i j hij => Mat_.hom_ext _ _
    fun (B : T.Layer i) (B' : T'.Layer j) => ?_⟩,
    eq_of_heq (hx 0 _ _ rfl)⟩
  have h : i + 1 = j := hij
  have hi := (layer_of_isEmpty T B).2
  have hj := (layer_of_isEmpty T' B').2
  omega

/-- Over crossingless codes a generator of the degree of discs is plus or minus the discs, and so
reaches the end opposite to one without circles. -/
theorem IsDegreeGenerator.isReachingMap {T T' : VirtualTangleDiagram n} {hT : T.IsPlanar}
    {hT' : T'.IsPlanar} [IsEmpty (Fin T.numCrossings)] [IsEmpty (Fin T'.numCrossings)]
    (hfree : if side then T.numFreeCircles = 0 else T'.numFreeCircles = 0)
    (φ : Cobordism (stateSmoothing hT (emptyLayer T).1) (stateSmoothing hT' (emptyLayer T').1))
    (hφ : φ.IsDiscs) {g : T.bracket ℤ hT ⟶ T'.bracket ℤ hT'}
    (hg : IsDegreeGenerator φ.degree g) : IsReachingMap side φ.degree g := by
  obtain ⟨u, hu⟩ := exists_hom_entry (R := ℤ) φ hφ
  let : Unique (((T.bracket ℤ hT).X 0).ι) :=
    ⟨⟨emptyLayer T⟩, fun B => Subtype.ext (layer_of_isEmpty T B).1⟩
  let : Unique (((T'.bracket ℤ hT').X 0).ι) :=
    ⟨⟨emptyLayer T'⟩, fun B => Subtype.ext (layer_of_isEmpty T' B).1⟩
  have hgu : IsDegreeGenerator φ.degree u := isDegreeGenerator_of_single 0
    (fun r hr => ⟨fun B => hr (layer_of_isEmpty T B).2⟩)
    (fun r hr => ⟨fun B => hr (layer_of_isEmpty T' B).2⟩) u φ hφ hu
  have heq : ∀ {x : T.bracket ℤ hT ⟶ T'.bracket ℤ hT'}, Homotopy g x → g = x := fun {x} h => by
    refine hom_ext_emptyLayer ?_
    suffices g.f 0 = x.f 0 from congrArg (fun v => v (emptyLayer T) (emptyLayer T')) this
    rw [h.comm 0, dNext_eq _ (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) (0 : ℤ) from rfl)]
    have hnext : IsEmpty ((T.bracket ℤ hT).X 1).ι :=
      ⟨fun B => one_ne_zero (layer_of_isEmpty T B).2⟩
    have hprev : IsEmpty ((T'.bracket ℤ hT').X (-1)).ι :=
      ⟨fun B => (neg_ne_zero.2 one_ne_zero) (layer_of_isEmpty T' B).2⟩
    refine Mat_.hom_ext _ _ fun i j => ?_
    simp [Mat_.add_apply, Mat_.comp_apply]
  rcases hg.homotopic_or_homotopic_neg hgu with ⟨⟨h⟩⟩ | ⟨⟨h⟩⟩ <;> obtain rfl := heq h
  · exact isReachingMap_of_isDiscs hfree φ hφ 0 (hu.trans (one_smul ℤ _).symm)
  · exact isReachingMap_of_isDiscs hfree φ hφ 1
      ((congrArg Neg.neg hu).trans (neg_one_smul ℤ _).symm)

/-- The circles of a crossingless code are its free ones. -/
theorem card_circle_of_isEmpty [IsEmpty (Fin T.numCrossings)] (hT : T.IsPlanar)
    (B : Finset (Fin T.numCrossings)) :
    Fintype.card (stateSmoothing hT B).Circle = T.numFreeCircles := by
  refine (Fintype.card_congr ?_).trans (Fintype.card_fin _)
  refine @Equiv.emptySum _ _ ⟨fun K => ?_⟩
  obtain ⟨z, hz⟩ := exists_mem_circle K
  rcases z with ⟨x, -⟩ | o
  · exact isEmptyElim x
  · exact (Finset.mem_filter.1 K.2).2 o hz

/-- Over crossingless codes a generator of at least one less than the degree given by the number
of their circles is discs up to sign: so are those of isotopies, births, deaths and saddles. Thus
it reaches the end opposite to one without circles. -/
theorem IsDegreeGenerator.isReachingMap_of_degree {T T' : VirtualTangleDiagram n}
    {hT : T.IsPlanar} {hT' : T'.IsPlanar} [IsEmpty (Fin T.numCrossings)]
    [IsEmpty (Fin T'.numCrossings)]
    (hfree : if side then T.numFreeCircles = 0 else T'.numFreeCircles = 0)
    (hd : (T.numFreeCircles + T'.numFreeCircles : ℤ) ≤ d + 1)
    {g : T.bracket ℤ hT ⟶ T'.bracket ℤ hT'} (hg : IsDegreeGenerator d g) :
    IsReachingMap side d g := by
  obtain ⟨φ, hφ, hφd⟩ := Cobordism.exists_isDiscs (stateSmoothing hT (emptyLayer T).1)
    (stateSmoothing hT' (emptyLayer T').1)
  have hne : g.f 0 (emptyLayer T) (emptyLayer T') ≠ 0 := fun h0 => one_ne_zero
    (hg.eq_zero_of_homotopy 1 ⟨Homotopy.ofEq (by
      rw [one_smul]; exact hom_ext_emptyLayer h0)⟩)
  obtain ⟨hle, hev⟩ : d ≤ φ.degree ∧ Even (φ.degree - d) :=
    le_of_mem_homDegree (k := ℤ) hφ (hg.isHomogeneous 0 _ _) hne
  have hcard := card_boundaryCurve_le (stateSmoothing hT (emptyLayer T).1)
    (stateSmoothing hT' (emptyLayer T').1)
  rw [card_circle_of_isEmpty, card_circle_of_isEmpty] at hcard
  obtain rfl : d = φ.degree := by
    obtain ⟨q, hq⟩ := hev
    omega
  exact hg.isReachingMap hfree φ hφ

/-- The two ends of a single arc are on one curve with those of another. -/
theorem mem_closureUnder_of_two {S S' : Smoothing 2} (i j : Fin 2) :
    j ∈ closureUnder S.arc S'.arc i := by
  rw [mem_closureUnder_iff S.arc.injective S'.arc.injective]
  rcases eq_or_ne j i with rfl | hne
  · exact .refl _
  · refine .rel _ _ (.inl ?_)
    have := S.arc_ne i
    omega

end Canon.BarNatan

end
