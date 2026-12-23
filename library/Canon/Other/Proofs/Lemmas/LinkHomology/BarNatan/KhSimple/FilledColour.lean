import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.HorizontalGluing
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.ColourValue
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FilledLinear
import Canon.Other.Proofs.LinkHomology.BarNatan.ArcDiagramCobordism

/-!
# Coloured cobordisms in the holes of an arc diagram

Colour the marked points of an arc diagram so that arcs and the smoothings in the holes at one end
keep colours. Where that end is coloured accordingly, the colours of all segments are forced, so a
filled cobordism has value zero if the one in some hole has, and a unit if all have units.

## Main definitions

* `Canon.ArcCode.fillColour`: the colouring of the circles of a filled diagram.

## Main results

* `Canon.ArcCode.cobordismColour_fill_left`, `Canon.ArcCode.cobordismColour_fill_right`: zero;
* `Canon.ArcCode.isUnit_colourHom_fillLocal`: units.
-/

noncomputable section

namespace Canon.ArcCode

open Sum BarNatan BarNatan.ComponentData Relation

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (D : ArcCode k l) {S T U : ∀ i, Smoothing (k i)}
  {p : Point k l → Bool}

theorem colour_eq_of_eqvGen (harc : ∀ z, p (D.arc z) = p z)
    (hU : ∀ i j, p (inl ⟨i, (U i).arc j⟩) = p (inl ⟨i, j⟩)) {z w : Point k l}
    (h : EqvGen (Step [holePartner U, D.arc]) z w) : p w = p z := by
  induction h with
  | rel x y h =>
    obtain ⟨σ, hσ, rfl⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl
    · rcases x with ⟨i, j⟩ | o
      exacts [hU i j, rfl]
    · exact harc x
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih'.trans ih

variable (S p) in
/-- The colours of the circles of a filled diagram, given those of the circles in the holes and of
the marked points; closed arcs have the first colour. -/
def fillColour (x : ∀ i, (S i).Circle → Bool) : (D.fillSmoothing S).Circle → Bool :=
  Sum.elim (fun c => x c.1 c.2)
    (Sum.elim (fun C => p (loopPoints_nonempty C).choose) fun _ => false)

theorem fillColour_loop (harc : ∀ z, p (D.arc z) = p z)
    (hS : ∀ i j, p (inl ⟨i, (S i).arc j⟩) = p (inl ⟨i, j⟩)) (x : ∀ i, (S i).Circle → Bool)
    {C : D.HoleLoop S} {z : Point k l} (hz : z ∈ D.loopPoints S C) :
    D.fillColour S p x (inr (inl C)) = p z := by
  have h := (loopPoints_nonempty C).choose_spec
  exact D.colour_eq_of_eqvGen harc hS
    (mem_orbitSet.1 ((loopPoints_eq_orbitSet hz).le h))

variable (f : ∀ i, Cobordism (S i) (T i))

/-- Where the value is not zero the colours of the segments are forced by either end. -/
theorem colour_point_eq {κ : D.FillLabel S T → Bool}
    (hne : colourValue κ (D.gluingPieces f) ≠ 0) (hU : U = S ∨ U = T)
    (harc : ∀ z, p (D.arc z) = p z) (hpU : ∀ i j, p (inl ⟨i, (U i).arc j⟩) = p (inl ⟨i, j⟩))
    (hrim : ∀ o, κ (inl (inr (inr o))) = p (inr o)) (lab : D.HoleLoop U → D.FillLabel S T)
    (hlab : ∀ C, ∀ z ∈ D.loopPoints U C, κ (lab C) = p z ∧ ∃ q ∈ D.gluingPieces f,
      lab C ∈ q.boundary ∧ D.pointLabel S T z ∈ q.boundary)
    (z : Point k l) : κ (D.pointLabel S T z) = p z := by
  classical
  have mono : ∀ q ∈ D.gluingPieces f, ∀ a ∈ q.boundary, ∀ b ∈ q.boundary, κ a = κ b :=
    fun q hq a ha b hb => by
      by_contra h
      exact hne (colourValue_eq_zero κ hq (componentColourValue_eq_zero κ ha hb h))
  by_cases hz : ∃ o, EqvGen (Step [holePartner U, D.arc]) z (inr o)
  · obtain ⟨o, ho⟩ := hz
    have key : κ (D.pointLabel S T (inr o)) = κ (D.pointLabel S T z) := by
      refine D.colour_eq_of_eqvGen (U := U) (p := fun w => κ (D.pointLabel S T w))
        (fun w => ?_) (fun i j => ?_) ho
      · obtain ⟨q, hq, h, h'⟩ := D.exists_piece_of_point f w
        exact mono q hq _ h' _ h
      · obtain ⟨q, hq, hb, hmem⟩ := D.exists_piece_of_hole f i (inr (inr j))
        obtain ⟨hcl, -⟩ := (f i).isSurface q hq
        have h := hcl j (by simpa [walls] using hb)
        refine mono _ hmem _ (Finset.mem_image.2 ⟨inr (inr ((U i).arc j)), ?_, rfl⟩) _
          (Finset.mem_image.2 ⟨_, hb, rfl⟩)
        rcases hU with rfl | rfl
        · simpa [walls] using h.1
        · simpa [walls] using h.2
    rw [← key, ← D.colour_eq_of_eqvGen harc hpU ho]
    exact hrim o
  · obtain ⟨C, hC⟩ := exists_loopPoints_eq (D := D) (S := U) (x := z)
      fun o ho => hz ⟨o, mem_orbitSet.1 ho⟩
    obtain ⟨h, q, hq, ha, hb⟩ := hlab C z (hC ▸ mem_orbitSet_self)
    exact (mono q hq _ hb _ ha).trans h

/-- The value of a filled cobordism whose segments have forced colours. -/
theorem cobordismColour_fill_eq {x : (D.fillSmoothing S).Circle → Bool}
    {y : (D.fillSmoothing T).Circle → Bool} {e : Fin l → Bool}
    (h : ∀ κ : D.FillLabel S T → Bool, κ ∘ inl = boundaryColour x y e →
      colourValue κ (D.gluingPieces f) ≠ 0 → ∀ z, κ (inr z) = p (inl z)) :
    cobordismColour (D.fillCobordism f) x y e =
      colourValue (Sum.elim (boundaryColour x y e) fun z => p (inl z)) (D.gluingPieces f) := by
  classical
  rw [cobordismColour, fillCobordism_components, fillComponents,
    ← sum_colourValue_eq_comap inl_injective (fun a ha => ?_)]
  · simp only [colourValue_amalgamate]
    refine Finset.sum_eq_single _ (fun κ hκ hne => ?_) fun hn => absurd ?_ hn
    · by_contra h0
      have hκ' := (Finset.mem_filter.1 hκ).2
      refine hne (funext ?_)
      rintro (a | z)
      exacts [congrFun hκ' a, h κ hκ' h0 z]
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Sum.elim_comp_inl _ _⟩
  · rcases a with a | z
    · exact absurd ⟨a, rfl⟩ ha
    · obtain ⟨q, hq, hz, -⟩ := D.exists_piece_of_point f (inl z)
      exact countP_amalgamate ⟨q, hq, hz⟩

theorem colourValue_holePieces (κ : D.FillLabel S T → Bool) :
    colourValue κ (D.holePieces S T fun i => (f i).components) =
      ∏ i, colourValue (κ ∘ D.holeLabel S T i) (f i).components := by
  simp only [colourValue, holePieces, Multiset.map_bind, Multiset.prod_bind]
  rw [← Finset.prod_map_val]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun i _ => ?_)
  rw [← colourValue, colourValue_map]
  rfl

variable {x : ∀ i, (S i).Circle → Bool} {y : ∀ i, (T i).Circle → Bool}
  {z : (D.fillSmoothing T).Circle → Bool} {z' : (D.fillSmoothing S).Circle → Bool}
  (harc : ∀ z, p (D.arc z) = p z)

include harc in
/-- The value where the source has the colours of a filling. -/
theorem cobordismColour_fill_eq_left (hS : ∀ i j, p (inl ⟨i, (S i).arc j⟩) = p (inl ⟨i, j⟩)) :
    cobordismColour (D.fillCobordism f) (D.fillColour S p x) z (fun o => p (inr o)) =
      colourValue (Sum.elim (boundaryColour (D.fillColour S p x) z fun o => p (inr o))
        fun u => p (inl u)) (D.gluingPieces f) := by
  refine D.cobordismColour_fill_eq f fun κ hκ hne w => ?_
  exact D.colour_point_eq (U := S) f hne (.inl rfl) harc hS
    (fun o => congrFun hκ (inr (inr o))) (fun C => inl (inl (inr (inl C))))
    (fun C u hu => ⟨(congrFun hκ (inl (inr (inl C)))).trans (D.fillColour_loop harc hS x hu), _,
      Multiset.mem_add.2 (.inr (D.mem_joiningPieces.2 (.inr (.inr (.inl ⟨C, rfl⟩))))),
      Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu)⟩)
    (inl w)

include harc in
/-- The value where the target has the colours of a filling. -/
theorem cobordismColour_fill_eq_right (hT : ∀ i j, p (inl ⟨i, (T i).arc j⟩) = p (inl ⟨i, j⟩)) :
    cobordismColour (D.fillCobordism f) z' (D.fillColour T p y) (fun o => p (inr o)) =
      colourValue (Sum.elim (boundaryColour z' (D.fillColour T p y) fun o => p (inr o))
        fun u => p (inl u)) (D.gluingPieces f) := by
  refine D.cobordismColour_fill_eq f fun κ hκ hne w => ?_
  exact D.colour_point_eq (U := T) f hne (.inr rfl) harc hT
    (fun o => congrFun hκ (inr (inr o))) (fun C => inl (inr (inl (inr (inl C)))))
    (fun C u hu => ⟨(congrFun hκ (inr (inl (inr (inl C))))).trans
      (D.fillColour_loop harc hT y hu), _,
      Multiset.mem_add.2 (.inr (D.mem_joiningPieces.2 (.inr (.inr (.inr ⟨C, rfl⟩))))),
      Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu)⟩)
    (inl w)

/-- The value in a hole under a colouring of all labels. -/
theorem colourValue_hole (i : Fin d) (u : (D.fillSmoothing S).Circle → Bool)
    (v : (D.fillSmoothing T).Circle → Bool) (e : Fin l → Bool) :
    colourValue (Sum.elim (boundaryColour u v e) (fun a => p (inl a)) ∘ D.holeLabel S T i)
        (f i).components =
      cobordismColour (f i) (fun c => u (inl ⟨i, c⟩)) (fun c => v (inl ⟨i, c⟩))
        fun j => p (inl ⟨i, j⟩) :=
  congrArg (colourValue · _) (funext (by rintro (c | c | j) <;> rfl))

include harc in
/-- If the value in some hole is zero whatever the colours of its target, so is the value. -/
theorem cobordismColour_fill_left (hS : ∀ i j, p (inl ⟨i, (S i).arc j⟩) = p (inl ⟨i, j⟩))
    (h : ∃ i, ∀ w, cobordismColour (f i) (x i) w (fun j => p (inl ⟨i, j⟩)) = 0) :
    cobordismColour (D.fillCobordism f) (D.fillColour S p x) z (fun o => p (inr o)) = 0 := by
  obtain ⟨i, hi⟩ := h
  rw [D.cobordismColour_fill_eq_left f harc hS, colourValue_add, colourValue_holePieces]
  refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) ?_) _
  rw [D.colourValue_hole f i]
  exact hi _

include harc in
/-- If the value in some hole is zero whatever the colours of its source, so is the value. -/
theorem cobordismColour_fill_right (hT : ∀ i j, p (inl ⟨i, (T i).arc j⟩) = p (inl ⟨i, j⟩))
    (h : ∃ i, ∀ w, cobordismColour (f i) w (y i) (fun j => p (inl ⟨i, j⟩)) = 0) :
    cobordismColour (D.fillCobordism f) z' (D.fillColour T p y) (fun o => p (inr o)) = 0 := by
  obtain ⟨i, hi⟩ := h
  rw [D.cobordismColour_fill_eq_right f harc hT, colourValue_add, colourValue_holePieces]
  refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) ?_) _
  rw [D.colourValue_hole f i]
  exact hi _

include harc in
/-- If all holes have units, so does the filling, also of combinations of cobordisms. -/
theorem isUnit_colourHom_fillLocal (hS : ∀ i j, p (inl ⟨i, (S i).arc j⟩) = p (inl ⟨i, j⟩))
    (hT : ∀ i j, p (inl ⟨i, (T i).arc j⟩) = p (inl ⟨i, j⟩))
    {u : ∀ i, LocalHom (localRelations ℤ) (S i) (T i)}
    (h : ∀ i, IsUnit (colourHom (x i) (y i) (fun j => p (inl ⟨i, j⟩)) (u i))) :
    IsUnit (colourHom (D.fillColour S p x) (D.fillColour T p y) (fun o => p (inr o))
      (D.fillLocal (localRelations ℤ) u)) := by
  classical
  set κ : D.FillLabel S T → Bool := Sum.elim (boundaryColour (D.fillColour S p x)
    (D.fillColour T p y) fun o => p (inr o)) fun z => p (inl z)
  have hval : ∀ g : ∀ i, Cobordism (S i) (T i),
      cobordismColour (D.fillCobordism g) (D.fillColour S p x) (D.fillColour T p y)
          (fun o => p (inr o)) =
        (∏ i, cobordismColour (g i) (x i) (y i) fun j => p (inl ⟨i, j⟩)) *
          colourValue κ (D.joiningPieces S T) := by
    intro g
    rw [D.cobordismColour_fill_eq_left g harc hS, colourValue_add, colourValue_holePieces]
    refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
    exact D.colourValue_hole g i _ _ _
  obtain ⟨u, rfl⟩ : ∃ u', (fun i => Submodule.Quotient.mk (u' i)) = u :=
    ⟨fun i => (u i).out, funext fun i => Submodule.Quotient.mk_out _⟩
  let L : ∀ i, (Cobordism (S i) (T i) →₀ ℤ) →ₗ[ℤ] GaussianInt := fun i =>
    colourHom (x i) (y i) (fun j => p (inl ⟨i, j⟩)) ∘ₗ Submodule.mkQ _
  have key : ((colourHom (D.fillColour S p x) (D.fillColour T p y) fun o => p (inr o)) ∘ₗ
        Submodule.mkQ _).compMultilinearMap (D.fillLinear (S := S) (T := T) (K := ℤ)) =
      (LinearMap.mulRight ℤ (colourValue κ (D.joiningPieces S T))).compMultilinearMap
        ((MultilinearMap.mkPiAlgebra ℤ (Fin d) GaussianInt).compLinearMap L) := by
    refine Module.Basis.ext_multilinear (fun _ => Finsupp.basisSingleOne) fun g => ?_
    simp only [LinearMap.compMultilinearMap_apply, Finsupp.coe_basisSingleOne,
      fillLinear_single, Finset.prod_const_one, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply, LinearMap.mulRight_apply, L, LinearMap.comp_apply,
      Submodule.mkQ_apply]
    rw [← localClass, colourHom_localClass, hval]
    exact congrArg (· * _) (Finset.prod_congr rfl fun i _ => (colourHom_localClass _ _ _ _).symm)
  have hu : colourHom (D.fillColour S p x) (D.fillColour T p y) (fun o => p (inr o))
      (Submodule.Quotient.mk (D.fillLinear u)) =
        (∏ i, L i (u i)) * colourValue κ (D.joiningPieces S T) :=
    MultilinearMap.congr_fun key u
  rw [fillLocal_mk, hu]
  refine IsUnit.mul (IsUnit.prod_iff.2 fun i _ => h i) (isUnit_colourValue _ fun q hq => ?_)
  have hp : ∀ u, κ (D.pointLabel S T u) = p u := fun u => by rcases u with u | o <;> rfl
  rcases D.mem_joiningPieces.1 hq with ⟨u, rfl⟩ | ⟨c, rfl⟩ | ⟨C, rfl⟩ | ⟨C, rfl⟩
  · refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _), fun a ha => ?_⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
    rw [hp, hp]
    rcases Finset.mem_insert.1 hv with rfl | hv
    · rfl
    · rw [Finset.mem_singleton.1 hv, harc]
  · refine ⟨_, Finset.mem_insert_self _ _, fun a ha => ?_⟩
    rcases Finset.mem_insert.1 ha with rfl | ha
    · rfl
    · rw [Finset.mem_singleton.1 ha]
      rfl
  · refine ⟨_, Finset.mem_insert_self _ _, fun a ha => ?_⟩
    rcases Finset.mem_insert.1 ha with rfl | ha
    · rfl
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
      exact (hp v).trans (D.fillColour_loop harc hS x hv).symm
  · refine ⟨_, Finset.mem_insert_self _ _, fun a ha => ?_⟩
    rcases Finset.mem_insert.1 ha with rfl | ha
    · rfl
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
      exact (hp v).trans (D.fillColour_loop harc hT y hv).symm

end Canon.ArcCode

end
