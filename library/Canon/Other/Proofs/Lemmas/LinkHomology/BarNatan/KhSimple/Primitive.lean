import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.FilledColour
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Generator
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.OrientedColour
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.FlatWindow
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SlotMaps

/-!
# Morse modifications are primitive

Between planar diagrams cut along one directed arc diagram, a map given by discs in a crossingless
piece and identities elsewhere is divisible by no number but a sign: between the oriented
resolutions its coloured value is a unit, and homotopies do not change this value.

## Main results

* `Canon.BarNatan.Cut.eq_one_or_neg_one_of_homotopy_map`.
-/

noncomputable section

namespace Canon.BarNatan

open CategoryTheory UndottedCob UnorientedVirtualTangleDiagram Sum

variable {n : ℕ}

/-- The value of a morphism without dots. -/
def undottedColour {X Y : UndottedCob ℤ n} (x : X.smoothing.Circle → Bool)
    (y : Y.smoothing.Circle → Bool) (e : Fin n → Bool) : (X ⟶ Y) →+ GaussianInt :=
  AddMonoidHom.mk' (fun u => colourHom x y e u.1) fun u v => map_add (colourHom x y e) u.1 v.1

theorem undottedColour_comp {X Y Z : UndottedCob ℤ n} (u : X ⟶ Y) (v : Y ⟶ Z)
    (x : X.smoothing.Circle → Bool) (z : Z.smoothing.Circle → Bool) (e : Fin n → Bool) :
    undottedColour x z e (u ≫ v) = ∑ y, undottedColour x y e u * undottedColour y z e v :=
  colourHom_localComp u.1 v.1 x z e

theorem undottedColour_ofCobordism {X Y : UndottedCob ℤ n} (f : Cobordism X.smoothing Y.smoothing)
    (hf : f.IsUndotted) (x : X.smoothing.Circle → Bool) (y : Y.smoothing.Circle → Bool)
    (e : Fin n → Bool) :
    undottedColour x y e (ofCobordism f hf) = cobordismColour f x y e :=
  colourHom_localClass f x y e

/-- Between coloured summands at which all edges have value zero, homotopic maps have one value. -/
theorem undottedColour_eq_of_homotopy {K L : CochainComplex (Mat_ (UndottedCob ℤ n)) ℤ}
    {f g : K ⟶ L} (h : Homotopy f g) {r : ℤ} {a : (K.X r).ι} {b : (L.X r).ι}
    {x : ((K.X r).X a).smoothing.Circle → Bool} {y : ((L.X r).X b).smoothing.Circle → Bool}
    {e : Fin n → Bool} (hout : ∀ a' w, undottedColour x w e (K.d r (r + 1) a a') = 0)
    (hin : ∀ r', r' + 1 = r → ∀ b' w, undottedColour w y e (L.d r' r b' b) = 0) :
    undottedColour x y e (f.f r a b) = undottedColour x y e (g.f r a b) := by
  rw [h.comm r, dNext_eq _ (show (ComplexShape.up ℤ).Rel r (r + 1) from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (r - 1) r from sub_add_cancel r 1),
    Mat_.add_apply, Mat_.add_apply, Mat_.comp_apply, Mat_.comp_apply]
  simp only [map_add, map_sum, undottedColour_comp, hout, hin _ (sub_add_cancel r 1), zero_mul,
    mul_zero,
    Finset.sum_const_zero, zero_add]

end Canon.BarNatan

namespace Canon.VirtualTangleDiagram

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory Sum

variable {b : ℕ} {T : VirtualTangleDiagram b} {hT : T.IsPlanar}

variable (T) in
/-- The oriented resolution in degree zero. -/
def orientedLayer : T.Layer 0 :=
  ⟨T.orientedState, T.card_orientedState⟩

/-- A map between brackets has unit value at the oriented resolutions, for every checkerboard
round the rim. -/
def HasUnitColour {T' : VirtualTangleDiagram b} {hT' : T'.IsPlanar}
    (f : T.bracket ℤ hT ⟶ T'.bracket ℤ hT') : Prop :=
  ∀ G : Fin b → Bool, (∀ j, G ((finRotate b).symm j) = !G j) →
    ∃ col col', IsOrientedColour T col ∧ IsOrientedColour T' col' ∧
      (∀ j, col (inr j) = xor (G j) (T.isInward j)) ∧ (∀ j, col' (inr j) = col (inr j)) ∧
      IsUnit (undottedColour (circleColour col hT) (circleColour col' hT') (col ∘ inr)
        (f.f 0 T.orientedLayer T'.orientedLayer))

theorem hasUnitColour_id : HasUnitColour (𝟙 (T.bracket ℤ hT)) := by
  intro G hG
  obtain ⟨col, hc, hr⟩ := exists_isOrientedColour hT G hG
  refine ⟨col, col, hc, hc, hr, fun _ => rfl, ?_⟩
  rw [HomologicalComplex.id_f, show
    (𝟙 ((T.bracket ℤ hT).X 0) : _ ⟶ _) T.orientedLayer T.orientedLayer = 𝟙 _ from
      Mat_.id_apply_self ((T.bracket ℤ hT).X 0) T.orientedLayer]
  show IsUnit (colourHom (circleColour col hT) (circleColour col hT) (col ∘ inr)
    (localClass _ (Cobordism.id (stateSmoothing hT T.orientedState))))
  rw [colourHom_localClass]
  refine isUnit_colourValue _ fun p hp => ?_
  rcases Multiset.mem_add.1 hp with hp | hp <;> obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hp
  · refine ⟨_, Finset.mem_insert_self _ _, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rfl
    · rw [Finset.mem_singleton.1 hx]
      rfl
  · refine ⟨_, Finset.mem_insert_self _ _, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rfl
    · rw [Finset.mem_singleton.1 hx]
      exact hc.arc z

/-- Identities between equal pieces have unit value. -/
theorem hasUnitColour_eqToHom {T' : VirtualTangleDiagram b} {hT' : T'.IsPlanar} (h : T = T')
    (e : T.bracket ℤ hT = T'.bracket ℤ hT') : HasUnitColour (eqToHom e) := by
  subst h
  exact hasUnitColour_id

end Canon.VirtualTangleDiagram

namespace Canon.BarNatan

open CategoryTheory UndottedCob UnorientedVirtualTangleDiagram VirtualTangleDiagram Sum

variable {b : ℕ} {T T' : VirtualTangleDiagram b} {hT : T.IsPlanar} {hT' : T'.IsPlanar}

/-- Discs between crossingless codes with the same directions at the rim have unit value under
every colouring. -/
theorem isUnit_cobordismColour_of_isDiscs {S S' : Smoothing b} {φ : Cobordism S S'}
    (hφ : φ.IsDiscs) {x : S.Circle → Bool} {y : S'.Circle → Bool} {e : Fin b → Bool}
    (hS : ∀ j, e (S.arc j) = e j) (hS' : ∀ j, e (S'.arc j) = e j) :
    IsUnit (cobordismColour φ x y e) := by
  refine isUnit_colourValue _ fun p hp => ?_
  have h1 := (hφ p hp).1.2.1
  have hne : p.boundary.Nonempty := by
    rw [ComponentData.boundaryCircles_eq_card_image] at h1
    exact Finset.Nonempty.of_image (Finset.card_pos.1 (h1 ▸ one_pos))
  obtain ⟨a, ha⟩ := hne
  refine ⟨a, ha, fun z hz => ?_⟩
  simp only [ComponentData.boundaryCircles] at h1
  have hpos : ∀ {α : Type} {s : Finset α} {u : α}, u ∈ s → 0 < s.card := fun h =>
    Finset.card_pos.2 ⟨_, h⟩
  have heq : ∀ {α : Type} {s : Finset α} {u v : α}, s.card ≤ 1 → u ∈ s → v ∈ s → u = v :=
    fun hs hu hv => Finset.card_le_one.1 hs _ hu _ hv
  rcases a with a | a | i <;> rcases z with z | z | j
  all_goals
    first
    | have hl : a ∈ p.boundary.toLeft := Finset.mem_toLeft.2 ha
      have := hpos hl
    | have hl : a ∈ p.boundary.toRight.toLeft := Finset.mem_toLeft.2 (Finset.mem_toRight.2 ha)
      have := hpos hl
    | have hl : closureUnder S.arc S'.arc i ∈
          (ComponentData.walls p).image (closureUnder S.arc S'.arc) :=
        Finset.mem_image_of_mem _ (by simpa [ComponentData.walls] using ha)
      have := hpos hl
  all_goals
    first
    | have hr : z ∈ p.boundary.toLeft := Finset.mem_toLeft.2 hz
      have := hpos hr
    | have hr : z ∈ p.boundary.toRight.toLeft := Finset.mem_toLeft.2 (Finset.mem_toRight.2 hz)
      have := hpos hr
    | have hr : closureUnder S.arc S'.arc j ∈
          (ComponentData.walls p).image (closureUnder S.arc S'.arc) :=
        Finset.mem_image_of_mem _ (by simpa [ComponentData.walls] using hz)
      have := hpos hr
  all_goals try omega
  · rw [heq (by omega) hr hl]
  · rw [heq (by omega) hr hl]
  · have hij : j ∈ closureUnder S.arc S'.arc i := by
      rw [← heq (by omega) hr hl, mem_closureUnder_iff S.arc.injective S'.arc.injective]
    rw [mem_closureUnder_iff S.arc.injective S'.arc.injective] at hij
    show e j = e i
    clear hl hr ha hz
    induction hij with
    | rel u v huv =>
      rcases huv with rfl | rfl
      exacts [hS u, hS' u]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih'.trans ih

/-- A generator of the degree of discs between crossingless codes with the same directions at the
rim has unit value. -/
theorem IsDegreeGenerator.hasUnitColour [IsEmpty (Fin T.numCrossings)]
    [IsEmpty (Fin T'.numCrossings)] (hin : T'.isInward = T.isInward)
    (φ : Cobordism (stateSmoothing hT (emptyLayer T).1) (stateSmoothing hT' (emptyLayer T').1))
    (hφ : φ.IsDiscs) {g : T.bracket ℤ hT ⟶ T'.bracket ℤ hT'}
    (hg : IsDegreeGenerator φ.degree g) : HasUnitColour g := by
  intro G hG
  obtain ⟨col, hc, hr⟩ := exists_isOrientedColour hT G hG
  obtain ⟨col', hc', hr'⟩ := exists_isOrientedColour hT' G hG
  have hrim : ∀ j, col' (inr j) = col (inr j) := fun j => by rw [hr', hr, hin]
  refine ⟨col, col', hc, hc', hr, hrim, ?_⟩
  obtain ⟨u, hu⟩ := exists_hom_entry (R := ℤ) φ hφ
  obtain ⟨c, ⟨h⟩⟩ := hg.exists_zsmul u fun r B B' => by
    obtain ⟨hB, rfl⟩ := layer_of_isEmpty T B
    obtain rfl : B = emptyLayer T := Subtype.ext hB
    obtain rfl : B' = emptyLayer T' := Subtype.ext (layer_of_isEmpty T' B').1
    rw [hu]
    exact ofCobordism_mem_homDegree _ _
  have key := undottedColour_eq_of_homotopy h (r := 0) (a := T.orientedLayer)
    (b := T'.orientedLayer) (x := circleColour col hT) (y := circleColour col' hT')
    (e := col ∘ inr) (fun a' => absurd (layer_of_isEmpty T a').2 one_ne_zero)
    (fun r' hr b' => absurd (layer_of_isEmpty T' b').2 (by omega))
  have hval : IsUnit (undottedColour (circleColour col hT) (circleColour col' hT') (col ∘ inr)
      (u.f 0 T.orientedLayer T'.orientedLayer)) := by
    have hSS : ∀ (B : T.Layer 0) (B' : T'.Layer 0) (x : (stateSmoothing hT B.1).Circle → Bool)
        (y : (stateSmoothing hT' B'.1).Circle → Bool),
        (∀ j, (col ∘ inr) ((stateSmoothing hT B.1).arc j) = (col ∘ inr) j) →
        (∀ j, (col ∘ inr) ((stateSmoothing hT' B'.1).arc j) = (col ∘ inr) j) →
          IsUnit (undottedColour x y (col ∘ inr) (u.f 0 B B')) := by
      intro B B' x y hx hy
      obtain rfl : B = emptyLayer T := Subtype.ext (layer_of_isEmpty T B).1
      obtain rfl : B' = emptyLayer T' := Subtype.ext (layer_of_isEmpty T' B').1
      have hv : undottedColour x y (col ∘ inr) (u.f 0 (emptyLayer T) (emptyLayer T')) =
          cobordismColour φ x y (col ∘ inr) :=
        (congrArg (undottedColour x y (col ∘ inr)) hu).trans
          (undottedColour_ofCobordism φ _ x y _)
      rw [hv]
      exact isUnit_cobordismColour_of_isDiscs hφ hx hy
    exact hSS T.orientedLayer T'.orientedLayer (circleColour col hT) (circleColour col' hT')
      (fun j => hc.arc (hT := hT) j)
      fun j => ((hrim _).symm.trans (hc'.arc (hT := hT') j)).trans (hrim j)
  exact isUnit_of_mul_isUnit_right ((congrArg IsUnit
    (key.trans ((map_zsmul _ c _).trans (zsmul_eq_mul _ _)))).mp hval)

namespace Cut

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {A : ArcCode k l}
  {T T' : ∀ i, VirtualTangleDiagram (k i)} {D D' : VirtualTangleDiagram l}
  {hT : ∀ i, (T i).IsPlanar} {hT' : ∀ i, (T' i).IsPlanar}
  (c : Cut A T D) (c' : Cut A T' D') (hD : D.IsPlanar) (hD' : D'.IsPlanar)
  {t : Fin l → Bool} (hdir : A.IsDirected (fun i => (T i).isInward) t)
  {f : ∀ i, (T i).bracket ℤ (hT i) ⟶ (T' i).bracket ℤ (hT' i)}
  (hf : ∀ i, HasUnitColour (f i))

variable (T hT) in
/-- The oriented resolutions of the pieces as a summand of degree zero. -/
def orientedSummand : TensorLayer ℤ T hT 0 :=
  ⟨fun i => ⟨0, (T i).orientedLayer⟩, Finset.sum_const_zero⟩

include hdir in
/-- The points of a directed diagram have colours, constant along arcs, that are a checkerboard
corrected by the directions at every hole. -/
theorem exists_pointColour :
    ∃ (p : ArcCode.Point k l → Bool) (G : ∀ i, Fin (k i) → Bool),
      (∀ z, p (A.arc z) = p z) ∧ (∀ i j, G i ((finRotate (k i)).symm j) = !G i j) ∧
        ∀ i j, p (inl ⟨i, j⟩) = xor (G i j) ((T i).isInward j) := by
  have hl : Even l := by
    have := Gluing.sum_eq_zero_of_invariant (p := A.arc) A.arc_arc A.arc_ne
      (f := fun _ => (1 : ZMod 2)) fun _ => rfl
    rw [Fintype.sum_sum_type, Fintype.sum_sigma, Finset.sum_eq_zero fun i _ => ?_, zero_add,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one] at this
    · exact ZMod.natCast_eq_zero_iff_even.1 this
    · simp [ZMod.natCast_eq_zero_iff_even, (T i).even_card]
  obtain ⟨F, hturn, harc⟩ := A.exists_faceFunction (g := fun _ => 1) (fun _ => rfl)
    (fun i => by simp [ZMod.natCast_eq_zero_iff_even, (T i).even_card])
    (by simp [ZMod.natCast_eq_zero_iff_even, hl])
  have key : ∀ z : ZMod 2, decide (z + 1 = 1) = !decide (z = 1) := by decide
  refine ⟨fun z => xor (decide (F z = 1))
      (!Sum.elim (fun y => !(T y.1).isInward y.2) t z),
    fun i j => decide (F (inl ⟨i, j⟩) = 1), fun z => ?_, fun i j => ?_, fun i j => ?_⟩
  · simp only [harc, key]
    rw [hdir z]
    cases decide (F z = 1) <;> simp
  · have h := hturn (inl ⟨i, (finRotate (k i)).symm j⟩)
    simp only [ArcCode.turn, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sigmaCongrRight_apply,
      Equiv.apply_symm_apply] at h
    simp only [h, key, Bool.not_not]
  · simp

variable (A) in
/-- An edge of the tensor product has value zero where the one in its piece has. -/
theorem undottedColour_map_tensorFamily {i : Fin d}
    {x y : ∀ i, Σ s, (((T i).bracket ℤ (hT i)).X s).ι}
    (hxy : ∀ j ≠ i, x j = y j)
    {u : (A.fillSmoothing fun j => stateSmoothing (hT j) (summandState (x j))).Circle → Bool}
    {v : (A.fillSmoothing fun j => stateSmoothing (hT j) (summandState (y j))).Circle → Bool}
    {e : Fin l → Bool}
    (h : ∀ g : ∀ j, Cobordism (stateSmoothing (hT j) (summandState (x j)))
        (stateSmoothing (hT j) (summandState (y j))),
      (∀ hc : summandState (x i) ⋖ summandState (y i), g i = stateSaddle (hT i) hc) →
        (summandState (x i) ⋖ summandState (y i)) →
          cobordismColour (A.fillCobordism g) u v e = 0) :
    undottedColour u v e ((A.cobFunctor ℤ).map
      (Functor.tensorFamily (fun i => (T i).bracket ℤ (hT i)) i x y : _ ⟶ _)) = 0 := by
  by_cases hc : summandState (x i) ⋖ summandState (y i)
  swap
  · refine (congrArg (undottedColour u v e) ((A.cobFunctor ℤ).map_eq_zero_of_coord i ?_)).trans
      (map_zero _)
    rw [Functor.tensorFamily_self, differentialEntry_bracket]
    exact edgeEntry_of_not_covBy hc
  obtain ⟨a₀, ha₀⟩ : ∃ a : ℤ, (edgeEntry ℤ (hT i) (summandState (x i)) (summandState (y i))).1 =
      a • localClass (localRelations ℤ) (stateSaddle (hT i) hc) := by
    rw [edgeEntry, dif_pos hc]
    exact ⟨_, rfl⟩
  have hall : ∀ j, ∃ (a : ℤ) (g : Cobordism (stateSmoothing (hT j) (summandState (x j)))
      (stateSmoothing (hT j) (summandState (y j)))),
      (∀ e : j = i, g = stateSaddle (hT j) (by subst e; exact hc)) ∧
        (Functor.tensorFamily (fun i => (T i).bracket ℤ (hT i)) i x y j).1 =
          a • localClass (localRelations ℤ) g := by
    intro j
    rcases eq_or_ne j i with rfl | hj
    · refine ⟨a₀, stateSaddle (hT j) hc, fun _ => rfl, ?_⟩
      rw [Functor.tensorFamily_self, differentialEntry_bracket]
      exact ha₀
    · rw [show Functor.tensorFamily (fun i => (T i).bracket ℤ (hT i)) i x y j =
        Functor.identityEntry (fun i => (T i).bracket ℤ (hT i)) j (x j) (y j) from if_neg hj]
      have key : ∀ z, x j = z → ∃ (a : ℤ) (g : Cobordism (stateSmoothing (hT j)
          (summandState (x j))) (stateSmoothing (hT j) (summandState z))),
          (Functor.identityEntry (fun i => (T i).bracket ℤ (hT i)) j (x j) z).1 =
            a • localClass (localRelations ℤ) g := by
        rintro z rfl
        refine ⟨1, Cobordism.id _, ?_⟩
        rw [Functor.identityEntry_self, one_smul]
        rfl
      obtain ⟨a, g, hg⟩ := key (y j) (hxy j hj)
      exact ⟨a, g, fun e => absurd e hj, hg⟩
  choose a g hg hval using hall
  show colourHom u v e (A.fillLocal (localRelations ℤ) fun j =>
    (Functor.tensorFamily (fun i => (T i).bracket ℤ (hT i)) i x y j).1) = 0
  refine (congrArg (colourHom u v e) (((congrArg _ (funext hval)).trans
    ((A.fillLocal (localRelations ℤ)).map_smul_univ a _)).trans
      (congrArg _ (A.fillLocal_localClass g)))).trans ?_
  rw [map_smul, colourHom_localClass, h g (fun _ => hg i rfl) hc, smul_zero]

include hdir hf in
/-- A map that in each piece has unit value is divisible by no number but a sign. -/
theorem eq_one_or_neg_one_of_homotopy_map {e : ℤ}
    {x : D.bracket ℤ hD ⟶ D'.bracket ℤ hD'} (h : Homotopy (c.map c' hD hD' f) (e • x)) :
    e = 1 ∨ e = -1 := by
  obtain ⟨p, G, harc, hG, hp⟩ := exists_pointColour hdir
  choose col col' hc hc' hr hr' hu using fun i => hf i (G i) (hG i)
  have hp₀ : ∀ i j, p (inl ⟨i, j⟩) = col i (inr j) := fun i j => (hp i j).trans (hr i j).symm
  have hp₁ : ∀ i j, p (inl ⟨i, j⟩) = col' i (inr j) := fun i j => (hp₀ i j).trans (hr' i j).symm
  have hS : ∀ i j, p (inl ⟨i, (stateSmoothing (hT i) (T i).orientedState).arc j⟩) =
      p (inl ⟨i, j⟩) := fun i j => by simpa [hp₀] using (hc i).arc j
  have hS' : ∀ i j, p (inl ⟨i, (stateSmoothing (hT' i) (T' i).orientedState).arc j⟩) =
      p (inl ⟨i, j⟩) := fun i j => by simpa [hp₁] using (hc' i).arc j
  let u := A.fillColour (fun i => stateSmoothing (hT i) (T i).orientedState) p
    fun i => circleColour (col i) (hT i)
  let v := A.fillColour (fun i => stateSmoothing (hT' i) (T' i).orientedState) p
    fun i => circleColour (col' i) (hT' i)
  let rim := fun o => p (inr o)
  have hh : Homotopy ((A.cobFunctor ℤ).tensorMap f)
      (e • ((c.iso hT hD ℤ).hom ≫ x ≫ (c'.iso hT' hD' ℤ).inv)) :=
    (Homotopy.ofEq (by simp [Cut.map])).trans
      (((h.compRight (c'.iso hT' hD' ℤ).inv).compLeft (c.iso hT hD ℤ).hom).trans
        (Homotopy.ofEq (by simp)))
  have key := undottedColour_eq_of_homotopy hh (r := 0) (a := orientedSummand T hT)
    (b := orientedSummand T' hT') (x := u) (y := v) (e := rim) (fun y w => ?_) (fun r' hr y w => ?_)
  · have hunit : IsUnit (undottedColour u v rim
        (((A.cobFunctor ℤ).tensorMap f).f 0 (orientedSummand T hT) (orientedSummand T' hT'))) := by
      show IsUnit (colourHom u v rim (A.fillLocal (localRelations ℤ) fun i =>
        (HomologicalComplex.homEntry (f i) ((orientedSummand T hT).1 i)
          ((orientedSummand T' hT').1 i)).1))
      refine A.isUnit_colourHom_fillLocal harc hS hS' fun i => ?_
      rw [funext (hp₀ i)]
      simp only [orientedSummand, HomologicalComplex.homEntry,
        HomologicalComplex.degreeMatrix_self]
      exact hu i
    have key' : undottedColour u v rim
        (((A.cobFunctor ℤ).tensorMap f).f 0 (orientedSummand T hT) (orientedSummand T' hT')) =
          (e : GaussianInt) * undottedColour u v rim
            (((c.iso hT hD ℤ).hom ≫ x ≫ (c'.iso hT' hD' ℤ).inv).f 0 (orientedSummand T hT)
              (orientedSummand T' hT')) :=
      key.trans ((map_zsmul (undottedColour u v rim) e _).trans (zsmul_eq_mul _ _))
    rw [key'] at hunit
    have := Zsqrtd.norm_eq_one_iff.2 (isUnit_of_mul_isUnit_left hunit)
    rw [Zsqrtd.norm_intCast, Int.natAbs_mul] at this
    exact Int.natAbs_eq_iff.1 (Nat.eq_one_of_mul_eq_one_left this)
  · refine (congrArg (undottedColour u w rim)
      ((A.cobFunctor ℤ).tensorComplex_d_apply _ 0 (orientedSummand T hT) y)).trans ?_
    refine (map_sum (undottedColour u w rim) _ _).trans (Finset.sum_eq_zero fun i _ => ?_)
    refine ((congrArg _ (Units.smul_def _ _)).trans (map_zsmul _ _ _)).trans ?_
    obtain ⟨-, ho⟩ | h0 := (A.cobFunctor ℤ).eq_or_map_tensorFamily_eq_zero
      (K := fun i => (T i).bracket ℤ (hT i)) (x := (orientedSummand T hT).1) (y := y.1) i
    swap
    · exact (congrArg _ ((congrArg _ h0).trans (map_zero _))).trans (smul_zero _)
    refine (congrArg _ (undottedColour_map_tensorFamily A ho ?_)).trans (smul_zero _)
    intro g hg hcov
    refine A.cobordismColour_fill_left g harc hS ⟨i, fun w => ?_⟩
    rw [hg hcov, funext (hp₀ i)]
    exact (hc i).cobordismColour_stateSaddle_left hcov w
  · obtain rfl : r' = -1 := by omega
    refine (congrArg (undottedColour w v rim)
      ((A.cobFunctor ℤ).tensorComplex_d_apply _ (-1) y (orientedSummand T' hT'))).trans ?_
    refine (map_sum (undottedColour w v rim) _ _).trans (Finset.sum_eq_zero fun i _ => ?_)
    refine ((congrArg _ (Units.smul_def _ _)).trans (map_zsmul _ _ _)).trans ?_
    obtain ⟨-, ho⟩ | h0 := (A.cobFunctor ℤ).eq_or_map_tensorFamily_eq_zero
      (K := fun i => (T' i).bracket ℤ (hT' i)) (x := y.1) (y := (orientedSummand T' hT').1) i
    swap
    · exact (congrArg _ ((congrArg _ h0).trans (map_zero _))).trans (smul_zero _)
    refine (congrArg _ (undottedColour_map_tensorFamily A ho ?_)).trans (smul_zero _)
    intro g hg hcov
    refine A.cobordismColour_fill_right g harc hS' ⟨i, fun w => ?_⟩
    rw [hg hcov, funext (hp₁ i)]
    exact (hc' i).cobordismColour_stateSaddle_right hcov w

end Cut

end Canon.BarNatan

end
