import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StateGluing
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.CobordismCategory

/-!
# The value of a surface with closed seams

Between diagrams without marks every seam is closed, and cutting along it leaves two boundary
circles of regions. Each choice of the side that a dot takes gives a product of Khovanov state
values of the regions and a power of `ω` for each seam; their sum is the value of the surface. It
does not depend on a colouring of the regions and is functorial.

## Main definitions

* `ClarkMorrisonWalker.DisorientedSurface.seamedCoeff`: the matrix entries of the value.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.IsHomeomorphic.seamedCoeff_eq`;
* `ClarkMorrisonWalker.DisorientedSurface.seamedCoeff_stack`.
-/

namespace Canon.BarNatan

open ComponentData

variable {A : Type*} [DecidableEq A]

namespace ComponentData

/-- A component with its degree multiplied by a number. -/
def scale (c : ℤ) (p : ComponentData A) : ComponentData A :=
  ⟨p.boundary, c * p.degree, p.dots⟩

/-- Multiplying the degrees commutes with sums. -/
theorem scale_sum (c : ℤ) (F : Multiset (ComponentData A)) :
    F.sum.scale c = (F.map (scale c)).sum := by
  induction F using Multiset.induction with
  | empty => simp [scale, ComponentData.ext_iff]
  | cons q F ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, ← ih]
    exact ComponentData.ext rfl (mul_add c _ _) rfl

omit [DecidableEq A] in
/-- Multiplying the degree by a number other than zero is injective. -/
theorem scale_injective {c : ℤ} (hc : c ≠ 0) : Function.Injective (scale (A := A) c) :=
  fun _ _ h => ComponentData.ext (congrArg ComponentData.boundary h :)
    (mul_left_cancel₀ hc (congrArg ComponentData.degree h :)) (congrArg ComponentData.dots h :)

end ComponentData

/-- Gluing commutes with multiplying the degrees. -/
theorem amalgamate_map_scale (c : ℤ) (X : Multiset (ComponentData A)) :
    amalgamate (X.map (scale c)) = (amalgamate X).map (scale c) := by
  induction X using Multiset.induction with
  | empty => rfl
  | cons p X ih =>
    simp only [amalgamate] at ih
    simp only [amalgamate, Multiset.map_cons, Multiset.foldr_cons, ih, insertComponent,
      Multiset.filter_map, Function.comp_def]
    have hm : ∀ q, Meets (p.scale c) (ComponentData.scale c q) ↔ Meets p q := fun _ => .rfl
    simp only [hm]
    rw [← scale_sum]
    congr 1
    exact ComponentData.ext rfl (mul_add c _ _).symm rfl

end Canon.BarNatan

namespace Canon.ClarkMorrisonWalker

open BarNatan ComponentData LinkHomology Sum

variable {S T U : DisorientedSmoothing} {R : Type*} [CommRing R]

/-- The labels of the two sides of seams, by the side that takes the dot: the fringed one where
`σ` holds. -/
def seamLabel {Z : Type} (σ : Z → Bool) : Z × Bool → KhovanovLabel :=
  fun x => if σ x.1 = x.2 then .one else .x

/-- The same labels for sides of seams counted among incoming circles. -/
def seamLabelBelow {Z : Type} (σ : Z → Bool) : Z × Bool → KhovanovLabel :=
  fun x => if σ x.1 = x.2 then .x else .one

namespace DisorientedSurface

section values

variable [IsEmpty S.Mark] [IsEmpty T.Mark]

/-- Without marks every boundary curve is one atom, so four divides the degree of a region. -/
theorem exists_degree_eq_of_markless (f : DisorientedSurface S T)
    {p : ComponentData (SurfaceAtom S T f.Seam)} (hp : p ∈ f.regions) :
    ∃ g : ℕ, p.degree = 4 * (2 - 2 * (g : ℤ) - p.boundary.card) := by
  classical
  obtain ⟨-, g, hg⟩ := f.isRegion p hp
  have : IsEmpty (BoundarySide S T) := inferInstance
  have hs : regionSides f.seamOf p = ∅ := Finset.eq_empty_of_isEmpty _
  have hc : ∀ a, boundaryCurve f.seamOf a = {a} := fun a => by
    ext b
    simp only [boundaryCurve, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hab => ?_, fun hba => hba ▸ .refl _⟩
    induction hab with
    | rel a b hab => obtain ⟨x, -, -⟩ := hab; exact isEmptyElim x
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih'.trans ih
  rw [hs, funext hc, Finset.card_image_of_injective _ Finset.singleton_injective] at hg
  exact ⟨g, by simpa using hg⟩

/-- The regions with their Euler characteristics for degrees. -/
def seamRegions (f : DisorientedSurface S T) : Multiset (ComponentData (SurfaceAtom S T f.Seam)) :=
  f.regions.map fun p => ⟨p.boundary, p.degree / 4, p.dots⟩

/-- Four times the Euler characteristics are the degrees. -/
theorem map_scale_seamRegions (f : DisorientedSurface S T) :
    f.seamRegions.map (scale 4) = f.regions := by
  refine (Multiset.map_map _ _ _).trans ((Multiset.map_congr rfl fun p hp => ?_).trans
    (Multiset.map_id' _))
  obtain ⟨g, hg⟩ := f.exists_degree_eq_of_markless hp
  refine ComponentData.ext rfl ?_ rfl
  show 4 * (p.degree / 4) = p.degree
  omega

/-- The regions share out the circles and the sides of the seams, and are surfaces. -/
theorem isClosedFamily_seamRegions (f : DisorientedSurface S T) :
    IsClosedFamily ∅ f.seamRegions where
  countP_eq a := by
    rw [seamRegions, Multiset.countP_map, ← Multiset.countP_eq_card_filter, if_neg (by simp)]
    exact f.countP_eq_one a
  hasGenus p hp := by
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨g, hg⟩ := f.exists_degree_eq_of_markless hq
    refine ⟨g, ?_⟩
    show q.degree / 4 = 2 - 2 * (g : ℤ) - q.boundary.card
    omega

/-- The value of a surface with closed seams from the labels `x` to the labels `y`: the sum, over
the sides that take a dot at each seam, of `ω` or `ω⁻¹` for each seam times the state value of the
regions. -/
def seamedCoeff (f : DisorientedSurface S T) (ω : Rˣ) (x : S.Circle → KhovanovLabel)
    (y : T.Circle → KhovanovLabel) : R :=
  ∑ σ : f.Seam → Bool, (∏ z, if σ z = true then (ω : R) else ((ω⁻¹ : Rˣ) : R)) *
    stateValue R (endWeight x (Sum.elim y (seamLabel σ))) f.seamRegions

omit [IsEmpty S.Mark] [IsEmpty T.Mark] in
/-- Homeomorphic surfaces have the same value. -/
theorem IsHomeomorphic.seamedCoeff_eq {f f' : DisorientedSurface S T} (h : f.IsHomeomorphic f')
    (ω : Rˣ) : f.seamedCoeff ω = f'.seamedCoeff ω := by
  classical
  obtain ⟨e, -, hreg⟩ := h
  funext x y
  have hren : Function.Injective (renameSeams (S := S) (T := T) e) :=
    Function.injective_id.sumMap
      (Function.injective_id.sumMap (e.injective.prodMap Function.injective_id))
  have hsr : f'.seamRegions = f.seamRegions.map (ComponentData.map (renameSeams e)) := by
    rw [seamRegions, seamRegions, ← hreg, Multiset.map_map, Multiset.map_map]
    rfl
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool)) _ _ fun σ => ?_
  congr 1
  · refine Fintype.prod_equiv e _ _ fun z => ?_
    simp
  · rw [hsr, stateValue_map hren]
    refine stateValue_congr fun p _ a _ => ?_
    rcases a with a | a | ⟨z, b⟩ <;> (simp [endWeight, renameSeams, seamLabel] <;>
      congr)

end values

section stacking

variable (f : DisorientedSurface S T) (g : DisorientedSurface T U) [IsEmpty T.Mark]

/-- Without middle marks the seams of a stack are those of the two surfaces. -/
def stackedSeamEquiv : f.Seam ⊕ g.Seam ≃ f.StackedSeam g where
  toFun := Quot.mk _
  invFun := Quot.lift id (by rintro _ _ ⟨m, -, -⟩; exact isEmptyElim m)
  left_inv _ := rfl
  right_inv := Quot.ind fun _ => rfl

/-- The atoms of the lower surface, its seams counted among the incoming circles. -/
def lowerSplit {Z : Type} : SurfaceAtom S T Z → (S.Circle ⊕ Z × Bool) ⊕ T.Circle :=
  Sum.elim (inl ∘ inl) (Sum.elim inr (inl ∘ inr))

omit [IsEmpty T.Mark] in
theorem lowerSplit_injective {Z : Type} :
    Function.Injective (lowerSplit (S := S) (T := T) (Z := Z)) := by
  rintro (a | a | a) (b | b | b) h <;> simp [lowerSplit] at h ⊢ <;> exact h

variable [IsEmpty S.Mark] [IsEmpty U.Mark]

/-- The atoms of the stack as labels of the two layers. -/
def stackSplit : (S.Circle ⊕ f.Seam × Bool) ⊕ (U.Circle ⊕ g.Seam × Bool) →
    SurfaceAtom S U (f.StackedSeam g) :=
  Sum.elim (Sum.elim inl fun z => inr (inr (Quot.mk _ (inl z.1), z.2)))
    (Sum.elim (inr ∘ inl) fun z => inr (inr (Quot.mk _ (inr z.1), z.2)))

omit [IsEmpty S.Mark] [IsEmpty U.Mark] in
theorem stackSplit_injective : Function.Injective (stackSplit f g) := by
  have hq : Function.Injective (Quot.mk _ : _ → f.StackedSeam g) :=
    (stackedSeamEquiv f g).injective
  rintro ((a | a) | (a | a)) ((b | b) | (b | b)) h <;>
    simp [stackSplit, hq.eq_iff, Prod.ext_iff] at h ⊢ <;> exact h

/-- The regions of a stack are those of its layers glued along the middle circles. -/
theorem seamRegions_stack :
    (f.stack g).seamRegions = (gluedFamily (f.seamRegions.map (ComponentData.map lowerSplit))
      g.seamRegions).map (ComponentData.map (stackSplit f g)) := by
  classical
  refine Multiset.map_injective (scale_injective (by norm_num : (4 : ℤ) ≠ 0)) ?_
  rw [map_scale_seamRegions]
  let Φ : (S.Circle ⊕ f.Seam × Bool) ⊕ (T.Circle ⊕ (U.Circle ⊕ g.Seam × Bool)) → f.StackAtom g :=
    Sum.elim (Sum.elim inl fun z => inr (inr (inr (Quot.mk _ (inl z.1), z.2))))
      (Sum.elim (inr ∘ inl) (Sum.elim (inr ∘ inr ∘ inl)
        fun z => inr (inr (inr (Quot.mk _ (inr z.1), z.2)))))
  have hq : Function.Injective (Quot.mk _ : _ → f.StackedSeam g) :=
    (stackedSeamEquiv f g).injective
  have hΦ : Function.Injective Φ := by
    rintro ((a | a) | (a | a | a)) ((b | b) | (b | b | b)) h <;>
      simp [Φ, hq.eq_iff, Prod.ext_iff] at h ⊢ <;> exact h
  let Y := (f.seamRegions.map (ComponentData.map lowerSplit)).map
      (ComponentData.map (Sum.map id inl)) + g.seamRegions.map (ComponentData.map inr)
  have hp : stackPieces f g = (Y.map (scale 4)).map (ComponentData.map Φ) := by
    simp only [stackPieces, Y, ← map_scale_seamRegions, Multiset.map_add, Multiset.map_map]
    congr 1 <;> refine Multiset.map_congr rfl fun p _ =>
      ComponentData.ext ?_ rfl rfl
    · show p.boundary.image _ = ((p.boundary.image _).image _).image _
      rw [Finset.image_image, Finset.image_image]
      refine Finset.image_congr fun a _ => ?_
      rcases a with a | a | a <;> rfl
    · show p.boundary.image _ = (p.boundary.image _).image _
      rw [Finset.image_image]
      refine Finset.image_congr fun a _ => ?_
      rcases a with a | a | a <;> rfl
  show (amalgamate (stackPieces f g)).map _ = _
  rw [hp, amalgamate_map hΦ, amalgamate_map_scale]
  show _ = (((amalgamate Y).map _).map _).map _
  rw [Multiset.map_map, Multiset.map_map]
  refine Eq.trans ?_ ((Multiset.map_map _ _ _).trans (Multiset.map_map _ _ _)).symm
  refine Multiset.map_congr rfl fun p _ => ?_
  refine Eq.trans (map_comap_of_pullback (h := Φ) (f := Sum.map id inr) (g := stackSplit f g)
    (f' := outerAtom f g) ?_ ?_ (p.scale 4)).symm ?_
  · rintro ((a | a) | (a | a)) <;> rfl
  · rintro ((a | a) | (a | a | a)) (b | b | ⟨z, s⟩) h <;> simp [Φ, outerAtom] at h
    · exact ⟨inl (inl a), rfl, congrArg inl h⟩
    · exact ⟨inl (inr a), rfl, by simp [stackSplit, h]⟩
    · exact ⟨inr (inl a), rfl, congrArg (inr ∘ inl) h⟩
    · exact ⟨inr (inr a), rfl, by simp [stackSplit, h]⟩
  · rfl

/-- The value of a stack is the product of the values. -/
theorem seamedCoeff_stack (ω : Rˣ) (x : S.Circle → KhovanovLabel)
    (z : U.Circle → KhovanovLabel) :
    (f.stack g).seamedCoeff ω x z = ∑ y, f.seamedCoeff ω x y * g.seamedCoeff ω y z := by
  classical
  let E := stackedSeamEquiv f g
  let term₁ : (f.Seam → Bool) → (T.Circle → KhovanovLabel) → R := fun σ y =>
    (∏ w, if σ w = true then (ω : R) else ((ω⁻¹ : Rˣ) : R)) *
      stateValue R (endWeight x (Sum.elim y (seamLabel σ))) f.seamRegions
  let term₂ : (g.Seam → Bool) → (T.Circle → KhovanovLabel) → R := fun σ y =>
    (∏ w, if σ w = true then (ω : R) else ((ω⁻¹ : Rˣ) : R)) *
      stateValue R (endWeight y (Sum.elim z (seamLabel σ))) g.seamRegions
  suffices h : ∀ σ : (f.stack g).Seam → Bool,
      (∏ w, if σ w = true then (ω : R) else ((ω⁻¹ : Rˣ) : R)) *
        stateValue R (endWeight x (Sum.elim z (seamLabel σ))) (f.stack g).seamRegions =
      ∑ y, term₁ (fun w => σ (E (inl w))) y * term₂ (fun w => σ (E (inr w))) y by
    simp only [seamedCoeff, h]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ((E.arrowCongr (Equiv.refl Bool)).symm.trans
      (Equiv.sumArrowEquivProdArrow _ _ _)) _ _ fun σ => rfl
  intro σ
  have hc : IsClosedFamily ∅ (f.seamRegions.map (ComponentData.map lowerSplit)) := by
    have hf := f.isClosedFamily_seamRegions
    refine ⟨fun a => ?_, fun p hp => ?_⟩
    · rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
      rcases a with (a | a) | a
      · simpa [lowerSplit] using hf.countP_eq (inl a)
      · simpa [lowerSplit] using hf.countP_eq (inr (inr a))
      · simpa [lowerSplit] using hf.countP_eq (inr (inl a))
    · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
      obtain ⟨k, hk⟩ := hf.hasGenus q hq
      exact ⟨k, by rwa [map_degree, map_boundary,
        Finset.card_image_of_injective _ lowerSplit_injective]⟩
  let σ₁ : f.Seam → Bool := fun z => σ (E (inl z))
  let σ₂ : g.Seam → Bool := fun z => σ (E (inr z))
  have hprod : (∏ w, if σ w = true then (ω : R) else ((ω⁻¹ : Rˣ) : R)) =
      (∏ w, if σ₁ w = true then (ω : R) else ((ω⁻¹ : Rˣ) : R)) *
        ∏ w, if σ₂ w = true then (ω : R) else ((ω⁻¹ : Rˣ) : R) := by
    refine (Fintype.prod_equiv E (fun w => if σ (E w) = true then (ω : R) else ((ω⁻¹ : Rˣ) : R))
      _ fun w => rfl).symm.trans (Fintype.prod_sum_type _)
  have hval : stateValue R (endWeight x (Sum.elim z (seamLabel σ))) (f.stack g).seamRegions =
      ∑ y, stateValue R (endWeight x (Sum.elim y (seamLabel σ₁))) f.seamRegions *
        stateValue R (endWeight y (Sum.elim z (seamLabel σ₂))) g.seamRegions := by
    rw [seamRegions_stack]
    refine (stateValue_map (stackSplit_injective f g) _ _).trans ?_
    have hw : endWeight x (Sum.elim z (seamLabel σ)) ∘ stackSplit f g =
        endWeight (Sum.elim x (seamLabelBelow σ₁)) (Sum.elim z (seamLabel σ₂)) := by
      funext a
      rcases a with (a | ⟨w, b⟩) | (a | ⟨w, b⟩)
      · rfl
      · show (if seamLabel σ (Quot.mk _ (inl w), b) = .one then 1 else 0) =
          if seamLabelBelow σ₁ (w, b) = .x then 1 else 0
        simp only [seamLabel, seamLabelBelow]
        change (if (if σ (E (inl w)) = b then _ else _) = _ then 1 else 0) = _
        by_cases h : σ (E (inl w)) = b <;> simp [σ₁, h]
      · rfl
      · rfl
    refine (congrArg (stateValue R · _) hw).trans ?_
    rw [← sum_stateValue_glue hc g.isClosedFamily_seamRegions]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [stateValue_map lowerSplit_injective]
    congr 1
    refine stateValue_congr fun p _ a _ => ?_
    rcases a with a | a | ⟨w, b⟩ <;>
      simp [lowerSplit, endWeight, seamLabel, seamLabelBelow] <;> congr
  rw [hprod, hval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [term₁, term₂, σ₁, σ₂]
  ring

end stacking

end DisorientedSurface

end Canon.ClarkMorrisonWalker
