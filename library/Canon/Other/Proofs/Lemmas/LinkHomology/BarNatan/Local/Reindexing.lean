import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Renaming

/-!
# Arc diagrams with their holes in another order

An arc diagram whose holes are listed in another order, and whose closed arcs are renumbered, has
the same action on smoothings and cobordisms, up to the renamings of circles that carry the
component through each point to that through the corresponding point.

## Main definitions

* `Canon.ArcCode.Reindexing`: such a relisting;
* `Canon.ArcCode.Reindexing.circleEquiv`, `Canon.ArcCode.Reindexing.functorIso`.

## Main results

* `Canon.ArcCode.Reindexing.fillComponent_eq`.
-/

noncomputable section

namespace Canon.ArcCode

open BarNatan BarNatan.Smoothing Sum Relation CategoryTheory

variable {d d₁ : ℕ} {k : Fin d → ℕ} {l : ℕ}

/-- The holes of `D₁` are those of `D` in the order `π`, with the same arcs, and the closed arcs
correspond by `free`. -/
structure Reindexing (π : Fin d₁ ≃ Fin d) (D₁ : ArcCode (fun i => k (π i)) l) (D : ArcCode k l)
    where
  /-- The closed arc of `D` at each closed arc of `D₁`. -/
  free : Fin D₁.numFreeCircles ≃ Fin D.numFreeCircles
  arc_eq : ∀ x, Equiv.sumCongr (Equiv.sigmaCongrLeft (β := fun j => Fin (k j)) π) (Equiv.refl _)
    (D₁.arc x) =
      D.arc (Equiv.sumCongr (Equiv.sigmaCongrLeft (β := fun j => Fin (k j)) π) (Equiv.refl _) x)

/-- The marked point at each marked point, for holes in another order. -/
abbrev reindexPoint (π : Fin d₁ ≃ Fin d) : Point (fun i => k (π i)) l ≃ Point k l :=
  Equiv.sumCongr (Equiv.sigmaCongrLeft (β := fun j => Fin (k j)) π) (Equiv.refl _)

namespace Reindexing

variable {π : Fin d₁ ≃ Fin d} {D₁ : ArcCode (fun i => k (π i)) l} {D : ArcCode k l}
  (h : Reindexing π D₁ D) (S T : ∀ j, Smoothing (k j))

theorem holePartner_eq (x : Point (fun i => k (π i)) l) :
    reindexPoint π (holePartner (fun i => S (π i)) x) = holePartner S (reindexPoint π x) := by
  rcases x with ⟨i, j⟩ | o <;> rfl

include h in
/-- An arc diagram is directed as the pieces if it is with its holes in another order. -/
theorem isDirected_of {s : ∀ i, Fin (k i) → Bool} {t : Fin l → Bool}
    (hD : D₁.IsDirected (fun i => s (π i)) t) : D.IsDirected s t := fun z => by
  have e : ∀ w, Sum.elim (fun y : Σ i, Fin (k (π i)) => !s (π y.1) y.2) t w =
      Sum.elim (fun y : Σ i, Fin (k i) => !s y.1 y.2) t (reindexPoint π w) := by
    rintro (y | o) <;> rfl
  obtain ⟨w, rfl⟩ := (reindexPoint (k := k) (l := l) π).surjective z
  exact (congrArg _ (h.arc_eq w)).symm.trans
    ((e _).symm.trans ((hD w).trans (congrArg (!·) (e w))))

include h in
/-- An arc diagram directed as the pieces stays directed with its holes in another order. -/
theorem isDirected {s : ∀ i, Fin (k i) → Bool} {t : Fin l → Bool}
    (hD : D.IsDirected s t) : D₁.IsDirected (fun i => s (π i)) t := fun z => by
  have e : ∀ w, Sum.elim (fun y : Σ i, Fin (k (π i)) => !s (π y.1) y.2) t w =
      Sum.elim (fun y : Σ i, Fin (k i) => !s y.1 y.2) t (reindexPoint π w) := by
    rintro (y | o) <;> rfl
  exact (e _).trans (((congrArg _ (h.arc_eq z)).trans (hD (reindexPoint π z))).trans
    (congrArg (!·) (e z).symm))

include h in
theorem eqvGen_iff {x y : Point (fun i => k (π i)) l} :
    EqvGen (Step [holePartner fun i => S (π i), D₁.arc]) x y ↔
      EqvGen (Step [holePartner S, D.arc]) (reindexPoint π x) (reindexPoint π y) := by
  constructor <;> intro hxy
  · induction hxy with
    | rel x y hs =>
      obtain ⟨σ, hσ, rfl⟩ := hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl
      · exact .rel _ _ ⟨holePartner S, by simp, (holePartner_eq S x).symm⟩
      · exact .rel _ _ ⟨D.arc, by simp, (h.arc_eq x).symm⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  · suffices ∀ u w, EqvGen (Step [holePartner S, D.arc]) u w →
        EqvGen (Step [holePartner fun i => S (π i), D₁.arc]) ((reindexPoint π).symm u)
          ((reindexPoint π).symm w) by
      simpa using this _ _ hxy
    intro u w huw
    induction huw with
    | rel u w hs =>
      obtain ⟨σ, hσ, rfl⟩ := hs
      obtain ⟨x, rfl⟩ := (reindexPoint π).surjective u
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl
      · rw [← holePartner_eq S x, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact .rel _ _ ⟨_, by simp, rfl⟩
      · rw [← h.arc_eq x, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact .rel _ _ ⟨_, by simp, rfl⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

include h in
theorem exists_loop_forward (L : D₁.HoleLoop fun i => S (π i)) :
    ∃ L' : D.HoleLoop S, EqvGen (Step [holePartner S, D.arc]) (loopPoint L')
      (reindexPoint π (loopPoint L)) :=
  exists_eqvGen_loopPoint fun o ho => not_eqvGen_loopPoint_inr L o ((h.eqvGen_iff S).2 ho)

include h in
theorem exists_loop_backward (L : D.HoleLoop S) :
    ∃ L' : D₁.HoleLoop (fun i => S (π i)), EqvGen (Step [holePartner S, D.arc])
      (reindexPoint π (loopPoint L')) (loopPoint L) := by
  obtain ⟨x, hx⟩ := (reindexPoint π).surjective (loopPoint L)
  obtain ⟨L', hL'⟩ := exists_eqvGen_loopPoint (D := D₁) (S := fun i => S (π i)) (x := x)
    fun o ho => not_eqvGen_loopPoint_inr L o (hx ▸ (h.eqvGen_iff S).1 ho)
  exact ⟨L', hx ▸ (h.eqvGen_iff S).1 hL'⟩

/-- The loop through the corresponding points. -/
def loopEquiv : D₁.HoleLoop (fun i => S (π i)) ≃ D.HoleLoop S where
  toFun L := (h.exists_loop_forward S L).choose
  invFun L := (h.exists_loop_backward S L).choose
  left_inv L := eq_of_eqvGen_loopPoint ((h.eqvGen_iff S).2 (.trans _ _ _
    (h.exists_loop_backward S _).choose_spec (h.exists_loop_forward S L).choose_spec))
  right_inv L := eq_of_eqvGen_loopPoint (.trans _ _ _
    (h.exists_loop_forward S _).choose_spec (h.exists_loop_backward S L).choose_spec)

theorem eqvGen_loopEquiv (L : D₁.HoleLoop fun i => S (π i)) :
    EqvGen (Step [holePartner S, D.arc]) (loopPoint (h.loopEquiv S L))
      (reindexPoint π (loopPoint L)) :=
  (h.exists_loop_forward S L).choose_spec

/-- The circles of the two filled diagrams. -/
def circleEquiv :
    (D₁.fillSmoothing fun i => S (π i)).Circle ≃ (D.fillSmoothing S).Circle :=
  (Equiv.sigmaCongrLeft (β := fun j => (S j).Circle) π).sumCongr
    ((h.loopEquiv S).sumCongr h.free)

include h in
theorem matching_eq :
    (D.fillSmoothing S).matching = (D₁.fillSmoothing fun i => S (π i)).matching := by
  refine PlanarMatching.ext (funext fun x => ?_)
  rcases x with x | o
  · exact x.elim0
  · refine congrArg inr ?_
    show D.rimEnd S o = D₁.rimEnd (fun i => S (π i)) o
    refine ((((D.eqvGen_inr_iff S (o := o) (o' := D₁.rimEnd (fun i => S (π i)) o)).1
      ((h.eqvGen_iff S).1 ((D₁.eqvGen_inr_iff _).2 (.inr rfl)))).resolve_left
        (D₁.rimEnd_ne _ o))).symm

/-- The component through a marked point is that through the corresponding point. -/
theorem pointComponent_eq (a : Point (fun i => k (π i)) l) :
    Component.map (h.circleEquiv S) (h.matching_eq S) (D₁.pointComponent (fun i => S (π i)) a) =
      D.pointComponent S (reindexPoint π a) := by
  by_cases ha : ∃ o, EqvGen (Step [holePartner fun i => S (π i), D₁.arc]) a (inr o)
  · obtain ⟨o, ho⟩ := ha
    rw [D₁.pointComponent_of_rim _ ho, D.pointComponent_of_rim S ((h.eqvGen_iff S).1 ho)]
    rfl
  · obtain ⟨L, hL⟩ := exists_eqvGen_loopPoint (not_exists.1 ha)
    rw [D₁.pointComponent_of_loop _ hL, D.pointComponent_of_loop S (L := h.loopEquiv S L)
      (.trans _ _ _ (h.eqvGen_loopEquiv S L) ((h.eqvGen_iff S).1 hL))]
    rfl

/-- A point of the relisted diagram as a point of the diagram. -/
def fillSpot {Q : Fin d → Type} : (D₁.FillSpot fun i => Q (π i)) → D.FillSpot Q :=
  Sum.map (Sum.map (Equiv.sigmaCongrLeft (β := Q) π) (reindexPoint π)) h.free

/-- The component through each point is that through the corresponding point. -/
theorem fillComponent_eq {Q : Fin d → Type} (τ : ∀ j, Q j → (S j).Component)
    (s : D₁.FillSpot fun i => Q (π i)) :
    Component.map (h.circleEquiv S) (h.matching_eq S)
      (D₁.fillComponent (fun i => S (π i)) (fun i => τ (π i)) s) =
      D.fillComponent S τ (h.fillSpot s) := by
  rcases s with (⟨i, q⟩ | a) | c
  · show Component.map _ _ (D₁.holeComponent (fun i => S (π i)) i (τ (π i) q)) = D.holeComponent S
        (π i) (τ (π i) q)
    generalize τ (π i) q = κ
    induction κ using Quot.ind with
    | mk x =>
      rcases x with x | o
      · rfl
      · exact h.pointComponent_eq S _
  · exact h.pointComponent_eq S a
  · rfl

/-- The labels of the relisted filled diagram as those of the diagram. -/
def label :
    D₁.FillLabel (fun i => S (π i)) (fun i => T (π i)) → D.FillLabel S T :=
  Sum.map (atomMap (S := D.fillSmoothing S) (T := D.fillSmoothing T) (h.circleEquiv S)
    (h.circleEquiv T) id) (Equiv.sigmaCongrLeft (β := fun j => Fin (k j)) π)

theorem label_injective : Function.Injective (h.label S T) :=
  ((h.circleEquiv S).injective.sumMap
    ((h.circleEquiv T).injective.sumMap Function.injective_id)).sumMap (Equiv.injective _)

theorem loopPoints_loopEquiv (L : D₁.HoleLoop fun i => S (π i)) :
    D.loopPoints S (h.loopEquiv S L) =
      (D₁.loopPoints (fun i => S (π i)) L).image (reindexPoint π) := by
  rw [loopPoints_eq_orbitSet (loopPoint_mem L), loopPoints_eq_orbitSet (loopPoint_mem _)]
  ext x
  obtain ⟨y, rfl⟩ := (reindexPoint π).surjective x
  simp only [Finset.mem_image, mem_orbitSet, EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
  rw [h.eqvGen_iff S]
  exact ⟨fun hy => .trans _ _ _ (.symm _ _ (h.eqvGen_loopEquiv S L)) hy,
    fun hy => .trans _ _ _ (h.eqvGen_loopEquiv S L) hy⟩

theorem joiningPieces_eq :
    D.joiningPieces S T = (D₁.joiningPieces (fun i => S (π i)) fun i => T (π i)).map
      (ComponentData.map (h.label S T)) := by
  have hpt : h.label S T ∘ D₁.pointLabel (fun i => S (π i)) (fun i => T (π i)) =
      D.pointLabel S T ∘ reindexPoint π := by
    funext x
    rcases x with x | x <;> rfl
  have himage : ∀ t : Finset (Point (fun i => k (π i)) l),
      (t.image (D₁.pointLabel (fun i => S (π i)) fun i => T (π i))).image (h.label S T) =
        (t.image (reindexPoint π)).image (D.pointLabel S T) := fun t => by
    rw [Finset.image_image, Finset.image_image, hpt]
  simp only [joiningPieces, Multiset.map_add, Multiset.map_map]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · have harcs : (Finset.univ.image fun x => ({x, D.arc x} : Finset (Point k l))) =
        (Finset.univ.image fun x => ({x, D₁.arc x} : Finset (Point (fun i => k (π i)) l))).image
          (Finset.image (reindexPoint π)) := by
      rw [Finset.image_image, ← Finset.image_univ_equiv (reindexPoint π), Finset.image_image]
      refine Finset.image_congr fun x _ => ?_
      simp only [Function.comp_apply, Finset.image_insert, Finset.image_singleton]
      rw [← h.arc_eq x]
    rw [harcs, Finset.image_val_of_injOn (Finset.image_injective
      (reindexPoint π).injective).injOn, Multiset.map_map]
    refine Multiset.map_congr rfl fun e _ => ComponentData.ext ?_ rfl rfl
    exact (himage e).symm
  · rw [← Multiset.map_univ_val_equiv h.free, Multiset.map_map]
    refine Multiset.map_congr rfl fun c _ => ComponentData.ext ?_ rfl rfl
    simp only [Function.comp_apply, ComponentData.map_boundary, Finset.image_insert,
      Finset.image_singleton]
    rfl
  all_goals
    rw [← Multiset.map_univ_val_equiv (h.loopEquiv _), Multiset.map_map]
    refine Multiset.map_congr rfl fun C _ => ComponentData.ext ?_ rfl rfl
    simp only [Function.comp_apply, ComponentData.map_boundary, Finset.image_insert]
    rw [himage]
    exact congrArg₂ insert rfl (congrArg (Finset.image (D.pointLabel S T))
      (h.loopPoints_loopEquiv _ C))

/-- The relisted diagram applied to cobordisms is the diagram applied to them. -/
theorem fillCobordism_eq (f : ∀ j, Cobordism (S j) (T j)) :
    (D.fillCobordism f).components =
      (D₁.fillCobordism fun i => f (π i)).components.map (ComponentData.map
        (atomMap (S := D.fillSmoothing S) (T := D.fillSmoothing T) (h.circleEquiv S)
          (h.circleEquiv T) id)) := by
  have hhole : D.holePieces S T (fun j => (f j).components) =
      (D₁.holePieces (fun i => S (π i)) (fun i => T (π i)) fun i => (f (π i)).components).map
        (ComponentData.map (h.label S T)) := by
    simp only [holePieces, Multiset.map_bind, Multiset.map_map]
    rw [← Multiset.map_univ_val_equiv π, Multiset.bind_map]
    refine Multiset.bind_congr fun i _ => Multiset.map_congr rfl fun p _ => ?_
    rw [Function.comp_apply, ComponentData.map_map]
    refine congrArg (fun F => ComponentData.map F p) (funext fun a => ?_)
    rcases a with a | a | a <;> rfl
  rw [fillCobordism_components, fillComponents, hhole, h.joiningPieces_eq S T, ← Multiset.map_add,
    amalgamate_map_of_forall _ (fun Q _ Q' _ a ha b _ e => h.label_injective S T e ▸ ha),
    fillCobordism_components, fillComponents, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun p _ => ?_
  refine ComponentData.ext (Finset.ext fun a => ?_) rfl rfl
  simp only [Function.comp_apply, ComponentData.mem_comap_boundary, ComponentData.map_boundary,
    Finset.mem_image]
  constructor
  · rintro ⟨b | b, hb, e⟩
    · exact ⟨b, hb, inl.inj e⟩
    · cases e
  · rintro ⟨b, hb, rfl⟩
    exact ⟨inl b, hb, rfl⟩

variable (R : Type*) [CommRing R]

/-- The relisted diagram as a multilinear operation on the holes of the diagram. -/
def reindexLocal :
    MultilinearMap R (fun j => LocalHom (localRelations R) (S j) (T j))
      (LocalHom (localRelations R) (D₁.fillSmoothing fun i => S (π i))
        (D₁.fillSmoothing fun i => T (π i))) where
  toFun x := D₁.fillLocal (S := fun i => S (π i)) (T := fun i => T (π i)) (localRelations R)
    fun i => x (π i)
  map_update_add' x j a b := by
    obtain ⟨i, rfl⟩ := π.surjective j
    simp only [Function.update_comp_eq_of_injective' x π.injective]
    exact MultilinearMap.map_update_add _ _ _ _ _
  map_update_smul' x j c a := by
    obtain ⟨i, rfl⟩ := π.surjective j
    simp only [Function.update_comp_eq_of_injective' x π.injective]
    exact MultilinearMap.map_update_smul _ _ _ _ _

include h in
theorem localComp_eq {x : ∀ j, LocalHom (localRelations R) (S j) (T j)}
    (hx : ∀ j, x j ∈ undottedHom R (S j) (T j)) :
    localComp (D₁.fillLocal (S := fun i => S (π i)) (T := fun i => T (π i)) (localRelations R)
        fun i => x (π i))
      (localClass _ (Cobordism.relabel (h.circleEquiv T) (h.matching_eq T))) =
    localComp (localClass _ (Cobordism.relabel (h.circleEquiv S) (h.matching_eq S)))
      (D.fillLocal (localRelations R) x) := by
  let H := (localComp.flip (localClass _ (Cobordism.relabel (h.circleEquiv T)
      (h.matching_eq T)))).compMultilinearMap (reindexLocal S T R (π := π) (D₁ := D₁)) -
    (localComp (localClass _ (Cobordism.relabel (h.circleEquiv S)
      (h.matching_eq S)))).compMultilinearMap (D.fillLocal (localRelations R))
  refine sub_eq_zero.1 ((Submodule.mem_bot R).1 (H.mem_of_forall_mem_span (P := ⊥)
    (s := fun j => localClass (localRelations R) '' {f : Cobordism (S j) (T j) | f.IsUndotted})
    (fun z hz => ?_) (x := x) hx))
  choose g _ hgz using hz
  obtain rfl : (fun j => localClass (localRelations R) (g j)) = z := funext hgz
  refine (Submodule.mem_bot R).2 (sub_eq_zero.2 ?_)
  show localComp (D₁.fillLocal (S := fun i => S (π i)) (T := fun i => T (π i)) (localRelations R)
      fun i => localClass _ (g (π i)))
      (localClass _ (Cobordism.relabel (h.circleEquiv T) (h.matching_eq T))) =
    localComp (localClass _ (Cobordism.relabel (h.circleEquiv S) (h.matching_eq S)))
      (D.fillLocal (localRelations R) fun j => localClass _ (g j))
  simp only [fillLocal_localClass, localComp_localClass]
  exact congrArg (localClass _) (Cobordism.relabel_comp_eq _ _ _ _
    (D₁.fillCobordism fun i => g (π i)) _ (h.fillCobordism_eq S T g)).symm

variable (π) in
/-- The objects at the holes in the other order. -/
abbrev reindexEval (R : Type*) [CommRing R] :
    (∀ j, UndottedCob R (k j)) ⥤ ∀ i, UndottedCob R (k (π i)) :=
  Functor.pi' fun i => Pi.eval (fun j => UndottedCob R (k j)) (π i)

/-- The action of the relisted diagram is that of the diagram, up to natural isomorphism. -/
def functorIso : reindexEval π R ⋙ D₁.cobFunctor R ≅ D.cobFunctor R :=
  NatIso.ofComponents
    (fun X => UndottedCob.relabelIso (h.circleEquiv fun j => (X j).smoothing) (h.matching_eq _))
    fun {_ _} f => Subtype.ext (h.localComp_eq _ _ R (x := fun j => (f j).1) fun j => (f j).2)

end Reindexing

end Canon.ArcCode

end
