import Canon.AlgebraicTopology.Quasicategory.ExactFunctor.Cone
import Canon.Lemmas.Quasicategory.NerveConeImage

/-!
# Left exact maps and limit cones

A map of simplicial sets is left exact in the sense of `SSet.IsLeftExact` (its opposite sends
colimit cocones under finite diagrams to colimit cocones) exactly when it sends limit cones over
finite diagrams to limit cones: `SSet.isLeftExact_iff_forall_mapsToLimit`.

For a map between nerves of preorders this says that the map of elements sends greatest lower
bounds of finite sets to greatest lower bounds (`SSet.isLeftExact_nerve_iff`); the finite sets are
realised by discrete simplicial sets (`SSet.LeftExactCone.discrete`).
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

namespace SSet

namespace LeftExactCone

/-- Taking the opposite twice gives the simplicial set back. -/
theorem op_op (X : SSet.{u}) : X.op.op = X := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) (fun n m f => heq_of_eq ?_)
  have h : SimplexCategory.rev.map (SimplexCategory.rev.map f.unop) = f.unop :=
    SimplexCategory.rev_map_rev_map f.unop
  exact congrArg (fun g : m.unop ⟶ n.unop => X.map g.op) h

/-- The opposite of the opposite of a map is the map itself, read through the equalities
`X.op.op = X`. -/
theorem opFunctor_map_opFunctor_map {A B : SSet.{u}} (f : A ⟶ B) :
    opFunctor.map (opFunctor.map f) = eqToHom (op_op A) ≫ f ≫ eqToHom (op_op B).symm := by
  ext n x
  simp only [NatTrans.comp_app, eqToHom_app]
  rfl

/-- Every finite diagram in `X.op` is the opposite of a finite diagram in `X`. -/
theorem exists_opFunctor_map_eq {X : SSet.{u}} (K' : SSet.{u}) [K'.Finite] (p' : K' ⟶ X.op) :
    ∃ (K : SSet.{u}) (_ : K.Finite) (p : K ⟶ X) (h : K.op = K'),
      opFunctor.map p = eqToHom h ≫ p' := by
  refine ⟨K'.op, finite_op K', opFunctor.map p' ≫ eqToHom (op_op X), op_op K', ?_⟩
  rw [Functor.map_comp, opFunctor_map_opFunctor_map, eqToHom_map, Category.assoc, Category.assoc,
    eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- A cocone under a diagram is a cocone under any equal diagram, with the same apex and legs. -/
theorem exists_cocone_of_eq (K : SSet.{u}) {X : SSet.{u}} {q q' : K ⟶ X} (h : q = q')
    (d : (coconeSpace q) _⦋0⦌) :
    ∃ d' : (coconeSpace q') _⦋0⦌, coconeApex d' = coconeApex d ∧ coconeLegs d' = coconeLegs d ∧
      (IsColimitCocone d → IsColimitCocone d') := by
  subst h
  exact ⟨d, rfl, rfl, id⟩

variable {X Y : SSet.{u}} (F : X ⟶ Y) (K : SSet.{u}) (p : K ⟶ X) (c : (coneSpace p) _⦋0⦌)

/-- The apex of the cocone matching the image of a cone is the image of the apex of the cocone
matching the cone. -/
theorem coconeApex_coneOpIso_coneSpaceMap :
    coconeApex ((coneOpIso K (p ≫ F)).hom.app _
        (opObjEquiv.symm ((coneSpaceMap F p).app _ c))) =
      (opFunctor.map F).app _ (coconeApex ((coneOpIso K p).hom.app _ (opObjEquiv.symm c))) := by
  have e1 : coconeApex ((coneOpIso K (p ≫ F)).hom.app _
      (opObjEquiv.symm ((coneSpaceMap F p).app _ c))) =
      opObjEquiv.symm (coneApex ((coneSpaceMap F p).app _ c)) :=
    congrArg (fun t => t.app (Opposite.op ⦋0⦌)
      (opObjEquiv.symm ((coneSpaceMap F p).app _ c))) (coneOpIso_hom_snd K (p ≫ F))
  have e2 : coconeApex ((coneOpIso K p).hom.app _ (opObjEquiv.symm c)) =
      opObjEquiv.symm (coneApex c) :=
    congrArg (fun t => t.app (Opposite.op ⦋0⦌) (opObjEquiv.symm c)) (coneOpIso_hom_snd K p)
  rw [e1, e2, coneApex_coneSpaceMap]
  rfl

/-- The legs of the cocone matching the image of a cone are the images of the legs of the cocone
matching the cone. -/
theorem coconeLegs_coneOpIso_coneSpaceMap :
    coconeLegs ((coneOpIso K (p ≫ F)).hom.app _
        (opObjEquiv.symm ((coneSpaceMap F p).app _ c))) =
      ((ihom K.op).map ((ihom Δ[1]).map (opFunctor.map F))).app _
        (coconeLegs ((coneOpIso K p).hom.app _ (opObjEquiv.symm c))) := by
  have e1 : coconeLegs ((coneOpIso K (p ≫ F)).hom.app _
      (opObjEquiv.symm ((coneSpaceMap F p).app _ c))) =
      (legsOpIso K Y).hom.app _ (opObjEquiv.symm (coneLegs ((coneSpaceMap F p).app _ c))) :=
    congrArg (fun t => t.app (Opposite.op ⦋0⦌)
      (opObjEquiv.symm ((coneSpaceMap F p).app _ c))) (coneOpIso_hom_fst K (p ≫ F))
  have e2 : coconeLegs ((coneOpIso K p).hom.app _ (opObjEquiv.symm c)) =
      (legsOpIso K X).hom.app _ (opObjEquiv.symm (coneLegs c)) :=
    congrArg (fun t => t.app (Opposite.op ⦋0⦌) (opObjEquiv.symm c)) (coneOpIso_hom_fst K p)
  have e3 : (legsOpIso K Y).hom.app _
      (opObjEquiv.symm (((ihom K).map ((ihom Δ[1]).map F)).app _ (coneLegs c))) =
      ((ihom K.op).map ((ihom Δ[1]).map (opFunctor.map F))).app _
        ((legsOpIso K X).hom.app _ (opObjEquiv.symm (coneLegs c))) :=
    congrArg (fun t => t.app (Opposite.op ⦋0⦌) (opObjEquiv.symm (coneLegs c)))
      (legsOpIso_naturality K F)
  rw [e1, e2, coneLegs_coneSpaceMap]
  exact e3

/-- If `F` sends the limit cones over a diagram to limit cones, then its opposite sends colimit
cocones under the opposite diagram to colimit cocones. -/
theorem mapsToColimit_opFunctor_map
    (H : ∀ c : (coneSpace p) _⦋0⦌, IsLimitCone c → MapsToLimit F c)
    (c' : (coconeSpace (opFunctor.map p)) _⦋0⦌) (hc' : IsColimitCocone c') :
    MapsToColimit (opFunctor.map F) c' := by
  obtain ⟨c, rfl⟩ : ∃ c : (coneSpace p) _⦋0⦌,
      (coneOpIso K p).hom.app _ (opObjEquiv.symm c) = c' :=
    ⟨opObjEquiv ((coneOpIso K p).inv.app _ c'), by
      rw [Equiv.symm_apply_apply, Iso.inv_hom_id_app_apply]⟩
  have h1 := (mapsToLimit_iff_isLimitCone_coneSpaceMap F c).1
    (H c ((isLimitCone_iff_isColimitCocone_coneOpIso K p c).2 hc'))
  have h2 := (isLimitCone_iff_isColimitCocone_coneOpIso K (p ≫ F) _).1 h1
  obtain ⟨d', ha, hl, hd⟩ := exists_cocone_of_eq K.op (opFunctor.map_comp p F)
    ((coneOpIso K (p ≫ F)).hom.app _ (opObjEquiv.symm ((coneSpaceMap F p).app _ c)))
  exact ⟨d', ha.trans (coconeApex_coneOpIso_coneSpaceMap F K p c),
    hl.trans (coconeLegs_coneOpIso_coneSpaceMap F K p c), hd h2⟩

section OpDuality

variable {K X : SSet.{u}}

/-- The diagram of shape `K.op` in `X` matching a diagram of shape `K` in `X.op`. -/
noncomputable def unopMap (p' : K ⟶ X.op) : K.op ⟶ X :=
  opFunctor.map p' ≫ eqToHom (op_op X)

/-- The diagram of shape `K` in `X.op` matching a diagram of shape `K.op` in `X`. -/
noncomputable def opMap (p : K.op ⟶ X) : K ⟶ X.op :=
  eqToHom (op_op K).symm ≫ opFunctor.map p

/-- The opposite of the diagram matching `p'` is `p'`, read through `K.op.op = K`. -/
theorem opFunctor_map_unopMap (p' : K ⟶ X.op) :
    opFunctor.map (unopMap p') = eqToHom (op_op K) ≫ p' := by
  rw [unopMap, Functor.map_comp, opFunctor_map_opFunctor_map, eqToHom_map, Category.assoc,
    Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- The values of the diagram matching `p'` are the values of `p'`. -/
theorem unopMap_app (p' : K ⟶ X.op) {n : SimplexCategoryᵒᵖ} (k : K.obj n) :
    (unopMap p').app n (opObjEquiv.symm k) = opObjEquiv (p'.app n k) := by
  simp only [unopMap, NatTrans.comp_app, eqToHom_app]
  rfl

/-- The values of the diagram matching `p` are the values of `p`. -/
theorem opMap_app (p : K.op ⟶ X) {n : SimplexCategoryᵒᵖ} (k : K.obj n) :
    (opMap p).app n k = opObjEquiv.symm (p.app n (opObjEquiv.symm k)) := by
  simp only [opMap, NatTrans.comp_app, eqToHom_app]
  rfl

/-- A cocone under a diagram is a cocone under any equal diagram, with the same apex, and is a
colimit cocone there exactly when it is one here. -/
theorem exists_cocone_of_eq' {K Y : SSet.{u}} {q q' : K ⟶ Y} (h : q = q')
    (d : (coconeSpace q) _⦋0⦌) :
    ∃ d' : (coconeSpace q') _⦋0⦌, coconeApex d' = coconeApex d ∧
      (IsColimitCocone d' ↔ IsColimitCocone d) := by
  subst h
  exact ⟨d, rfl, Iff.rfl⟩

/-- A cocone under a diagram is a cocone under the diagram read through an equality of shapes. -/
theorem exists_cocone_eqToHom_comp {K₁ K₂ Y : SSet.{u}} (h : K₁ = K₂) (q : K₂ ⟶ Y)
    (d : (coconeSpace q) _⦋0⦌) :
    ∃ d' : (coconeSpace (eqToHom h ≫ q)) _⦋0⦌, coconeApex d' = coconeApex d ∧
      (IsColimitCocone d' ↔ IsColimitCocone d) := by
  subst h
  exact exists_cocone_of_eq' (Category.id_comp q).symm d

/-- A cocone in `X.op` under a diagram of shape `K` is a cone in `X` over the matching diagram
of shape `K.op`, with the same apex; it is a colimit cocone exactly when the cone is a limit
cone. -/
theorem exists_cone_unopMap (p' : K ⟶ X.op) (c' : (coconeSpace p') _⦋0⦌) :
    ∃ c : (coneSpace (unopMap p')) _⦋0⦌, coneApex c = opObjEquiv (coconeApex c') ∧
      (IsLimitCone c ↔ IsColimitCocone c') := by
  obtain ⟨d₁, ha₁, hi₁⟩ := exists_cocone_eqToHom_comp (op_op K) p' c'
  obtain ⟨d₂, ha₂, hi₂⟩ := exists_cocone_of_eq' (opFunctor_map_unopMap p').symm d₁
  have hd : (coneOpIso K.op (unopMap p')).hom.app _
      (opObjEquiv.symm (opObjEquiv ((coneOpIso K.op (unopMap p')).inv.app _ d₂))) = d₂ := by
    rw [Equiv.symm_apply_apply, Iso.inv_hom_id_app_apply]
  refine ⟨opObjEquiv ((coneOpIso K.op (unopMap p')).inv.app _ d₂), ?_, ?_⟩
  · have e : coconeApex ((coneOpIso K.op (unopMap p')).hom.app _
        (opObjEquiv.symm (opObjEquiv ((coneOpIso K.op (unopMap p')).inv.app _ d₂)))) =
        opObjEquiv.symm
          (coneApex (opObjEquiv ((coneOpIso K.op (unopMap p')).inv.app _ d₂))) :=
      congrArg (fun t => t.app (Opposite.op ⦋0⦌)
        (opObjEquiv.symm (opObjEquiv ((coneOpIso K.op (unopMap p')).inv.app _ d₂))))
        (coneOpIso_hom_snd K.op (unopMap p'))
    rw [← ha₁, ← ha₂, (congrArg coconeApex hd).symm.trans e, Equiv.apply_symm_apply]
  · rw [isLimitCone_iff_isColimitCocone_coneOpIso, hd, hi₂, hi₁]

/-- A cone in `X` over a diagram of shape `K.op` is a cocone in `X.op` under the matching diagram
of shape `K`, with the same apex; the cone is a limit cone exactly when the cocone is a colimit
cocone. -/
theorem exists_cocone_opMap (p : K.op ⟶ X) (c : (coneSpace p) _⦋0⦌) :
    ∃ c' : (coconeSpace (opMap p)) _⦋0⦌, coconeApex c' = opObjEquiv.symm (coneApex c) ∧
      (IsColimitCocone c' ↔ IsLimitCone c) := by
  obtain ⟨d, ha, hi⟩ := exists_cocone_eqToHom_comp (op_op K).symm (opFunctor.map p)
    ((coneOpIso K.op p).hom.app _ (opObjEquiv.symm c))
  refine ⟨d, ha.trans ?_, hi.trans (isLimitCone_iff_isColimitCocone_coneOpIso K.op p c).symm⟩
  exact congrArg (fun t => t.app (Opposite.op ⦋0⦌) (opObjEquiv.symm c))
    (coneOpIso_hom_snd K.op p)

end OpDuality

end LeftExactCone

open LeftExactCone in
/-- A map of simplicial sets is left exact (`SSet.IsLeftExact`: its opposite sends colimit cocones
under finite diagrams to colimit cocones) exactly when it sends every limit cone over a diagram
indexed by a finite simplicial set to a limit cone. -/
theorem isLeftExact_iff_forall_mapsToLimit {X Y : SSet.{u}} (F : X ⟶ Y) :
    IsLeftExact F ↔ ∀ (K : SSet.{u}) [K.Finite] (p : K ⟶ X) (c : (coneSpace p) _⦋0⦌),
      IsLimitCone c → MapsToLimit F c := by
  refine ⟨fun hF K _ p c hc => (mapsToLimit_iff_isLimitCone_coneSpaceMap F c).2
    (hF.isLimitCone_coneSpaceMap K p c hc), fun H K' _ p' c' hc' => ?_⟩
  obtain ⟨K, hK, p, h, hp⟩ := exists_opFunctor_map_eq K' p'
  subst h
  obtain rfl : opFunctor.map p = p' := by rw [hp, eqToHom_refl, Category.id_comp]
  exact mapsToColimit_opFunctor_map F K p (H K p) c' hc'

namespace LeftExactCone

open NerveLimit NerveCube

section Discrete

/-- The discrete simplicial set on a type `S`: every simplex is a point of `S`. -/
def discrete (S : Type u) : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj S

/-- The map out of the discrete simplicial set on `S` with prescribed vertices. -/
def discreteDesc {S : Type u} {X : SSet.{u}} (f : S → X _⦋0⦌) : discrete S ⟶ X where
  app n := ↾fun s ↦ X.map (n.unop.const _ 0).op (f s)
  naturality n m g := by
    ext x
    change X.map (m.unop.const _ 0).op (f x) = X.map g (X.map (n.unop.const _ 0).op (f x))
    rw [← Functor.map_comp_apply]
    rfl

/-- The vertices of `discreteDesc f` are the values of `f`. -/
theorem discreteDesc_app {S : Type u} {X : SSet.{u}} (f : S → X _⦋0⦌)
    (s : (discrete S) _⦋0⦌) : (discreteDesc f).app _ s = f s := by
  change X.map ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0).op (f s) = f s
  rw [show (⦋0⦌ : SimplexCategory).const ⦋0⦌ 0 = 𝟙 _ from
    SimplexCategory.isTerminalZero.hom_ext _ _, op_id, Functor.map_id_apply]

/-- The discrete simplicial set on a finite type is finite. -/
theorem finite_discrete (S : Type u) [Finite S] : (discrete S).Finite := by
  have : (discrete S).HasDimensionLT 1 := ⟨fun n hn ↦ by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    have : Epi ((⦋n⦌ : SimplexCategory).const ⦋0⦌ 0) := by
      rw [SimplexCategory.epi_iff_surjective]
      exact fun y ↦ ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩
    rw [mem_degenerate_iff]
    exact ⟨0, hn, (⦋n⦌ : SimplexCategory).const ⦋0⦌ 0, inferInstance, x, rfl⟩⟩
  have hfin (i : ℕ) : Finite ((discrete S) _⦋i⦌) := (inferInstance : Finite S)
  exact finite_of_hasDimensionLT _ 1 fun i _ ↦ inferInstance

end Discrete

section Nerve

variable {P Q : Type u} [Preorder P] [Preorder Q] (F : nerve P ⟶ nerve Q)

/-- A map of nerves of preorders sends a cone to a limit cone exactly when the image of the apex
is a greatest lower bound of the images of the vertices of the diagram. -/
theorem mapsToLimit_nerve_iff {K : SSet.{u}} (q : K ⟶ nerve P) (c : (coneSpace q) _⦋0⦌) :
    MapsToLimit F c ↔
      IsGLB (value F '' Set.range fun k : K _⦋0⦌ ↦ nerveEquiv (q.app _ k))
        (value F (nerveEquiv (coneApex c))) :=
  NerveConeImage.exists_limitCone_image_iff F q c

end Nerve

end LeftExactCone

open LeftExactCone NerveLimit NerveCube in
/-- A map of nerves of preorders is left exact exactly when its map of elements sends every
greatest lower bound of a finite set to a greatest lower bound of the image. -/
theorem isLeftExact_nerve_iff {P Q : Type u} [Preorder P] [Preorder Q] (F : nerve P ⟶ nerve Q) :
    IsLeftExact F ↔
      ∀ S : Set P, S.Finite → ∀ a : P, IsGLB S a → IsGLB (value F '' S) (value F a) := by
  rw [isLeftExact_iff_forall_mapsToLimit]
  constructor
  · intro H S hS a ha
    have := hS.to_subtype
    have := LeftExactCone.finite_discrete S
    obtain ⟨q, hq⟩ : ∃ q : LeftExactCone.discrete S ⟶ nerve P,
        ∀ k : (LeftExactCone.discrete S) _⦋0⦌, nerveEquiv (q.app _ k) = (k : S).1 :=
      ⟨discreteDesc fun s ↦ nerveEquiv.symm s.1, fun k ↦
        (congrArg nerveEquiv (discreteDesc_app _ k)).trans (Equiv.apply_symm_apply _ _)⟩
    have hr : (Set.range fun k : (LeftExactCone.discrete S) _⦋0⦌ ↦ nerveEquiv (q.app _ k)) = S :=
      (congrArg Set.range (funext hq)).trans Subtype.range_coe
    obtain ⟨c, hc⟩ := (exists_coneApex_eq_iff q (nerveEquiv.symm a)).2 fun k ↦ by
      rw [Equiv.apply_symm_apply, hq]
      exact ha.1 (k : S).2
    have hlim : IsLimitCone c := by
      rw [isLimitCone_iff_isGLB, hr, hc, Equiv.apply_symm_apply]
      exact ha
    have h := (mapsToLimit_nerve_iff F q c).1 (H (LeftExactCone.discrete S) q c hlim)
    rwa [hc, Equiv.apply_symm_apply, hr] at h
  · intro H K _ q c hc
    rw [mapsToLimit_nerve_iff]
    exact H _ (Set.finite_range _) _ ((isLimitCone_iff_isGLB q c).1 hc)

end SSet
