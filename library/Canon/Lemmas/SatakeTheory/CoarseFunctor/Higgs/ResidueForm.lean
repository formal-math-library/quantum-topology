import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Thickening

/-!
# The residue form of a covector of the stack of bundles

Let a bundle have a frame on a disc.  The deformations of the bundle over the dual numbers that are
constant on the complement and on the disc are given by points `γ` of the group on the punctured
disc that are `1` modulo `ε`.  The values of a covector on them form a linear form on the tangent
vectors of the group over the functions on the punctured disc.

## Main definitions

* `SatakeTheory.CoarseFunctor.DiscCover.loopValue`: the value of a covector on a loop.
* `SatakeTheory.CoarseFunctor.DiscCover.residueForm`: the values on the loops `1 + ε v`.

## Main results

* `SatakeTheory.CoarseFunctor.DiscCover.deformationValue_eq_add_residueForm`: it measures the
  difference of two deformations with frames.
* `SatakeTheory.CoarseFunctor.DiscCover.loopValue_eq_zero`: loops from the disc, and from the open,
  have the value zero.
* `SatakeTheory.CoarseFunctor.DiscCover.loopValue_translate`: other frames conjugate the loop.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open scoped MonObj

namespace SatakeTheory.CoarseFunctor.DiscCover

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {R : CommAlgCat.{u} k}

section Change

variable [Algebra.FinitePresentation k H] {A : CommAlgCat.{u} k} {C : DiscCover (X ⊗ testScheme R)}
  {C' : DiscCover (X ⊗ testScheme A)} {C'' : DiscCover (X ⊗ testScheme (dual R))}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) C.off} {τ : C.punctured ⟶ P.tot}
  (T₀ : C.Glued P τ)
  (ξ : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) (bunPoint R T₀.torsor))
  {Q' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) C'.off} {κ' : C'.punctured ⟶ Q'.tot}
  {Q'' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) C''.off}
  {κ'' : C''.punctured ⟶ Q''.tot} (T' : C'.Glued Q' κ') (T'' : C''.Glued Q'' κ'') {q : A ⟶ R}
  {n' : MapOver (X ◁ testHom q) T₀.torsor T'.torsor}
  {n'' : MapOver (X ◁ testHom (dualπ R)) T₀.torsor T''.torsor}

/-- **The value of a covector on a deformation is determined by the data it is glued from**, up to
changes of the frame on the disc, and it is compatible with maps of the parameters. -/
theorem deformationValue_eq_of_glued (d : A ⟶ dual R) (hd : d ≫ dualπ R = q)
    (φ : Hom (X ◁ testHom d) C'' C') (m : MapOver φ.off Q'' Q')
    (c : C''.disc ⟶ (Spec (.of H)).asOver (Spec (.of k)))
    (hm : κ'' ≫ m.hom = lift (φ.punctured ≫ κ') (C''.toDisc ≫ c) ≫ Q'.act)
    (hκ'' : κ'' ≫ Q''.proj = C''.toOff) {m' : P.tot ⟶ Q'.tot} {m'' : P.tot ⟶ Q''.tot}
    (hn' : T₀.off.hom ≫ n'.hom = m' ≫ T'.off.hom)
    (hn'' : T₀.off.hom ≫ n''.hom = m'' ≫ T''.off.hom) (h : m'' ≫ m.hom = m') :
    deformationValue ξ n'' = familyValue ξ n' (dualTangent d hd) := by
  obtain ⟨N, hN, -⟩ := T'.exists_map φ T'' m c hm hκ''
  refine deformationValue_eq ξ n'' d N hd ?_
  refine congrArg MapOver.hom (T₀.map_ext (n := n''.compOver N (by
    rw [whiskerLeft_testHom_comp, hd])) (n' := n') ?_)
  change T₀.off.hom ≫ n''.hom ≫ N.hom = T₀.off.hom ≫ n'.hom
  rw [reassoc_of% hn'', hN, hn', ← h, Category.assoc]

end Change

section Constant

variable {C : DiscCover (X ⊗ testScheme R)}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) C.off} {τ : C.punctured ⟶ P.tot}

theorem closed_comp_thickFst :
    C.closed.off ≫ C.thickFst.off = 𝟙 _ ∧ C.closed.punctured ≫ C.thickFst.punctured = 𝟙 _ :=
  ⟨Hom.lift_off_fst _ _ _, Hom.lift_punctured_fst _ _ _⟩

/-- The frame of the constant deformation. -/
def constantFrame (hτ : τ ≫ P.proj = C.toOff) :
    C.thick.punctured ⟶ (P.pullback C.thickFst.off).tot :=
  (P.isPullback_pullbackFst C.thickFst.off).lift (C.thickFst.punctured ≫ τ) C.thick.toOff
    (by rw [Category.assoc, hτ, C.thickFst.punctured_comp_toOff])

/-- The closed fibre of the constant deformation. -/
def constantMap (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) C.off) :
    MapOver C.closed.off P (P.pullback C.thickFst.off) :=
  (MapOver.ofPullback P C.thickFst.off).lift (MapOver.idMap P rfl) C.closed.off
    closed_comp_thickFst.1

variable (hτ : τ ≫ P.proj = C.toOff)

theorem constantFrame_fst :
    constantFrame hτ ≫ P.pullbackFst C.thickFst.off = C.thickFst.punctured ≫ τ :=
  IsPullback.lift_fst _ _ _ _

theorem constantFrame_proj :
    constantFrame hτ ≫ (P.pullback C.thickFst.off).proj = C.thick.toOff :=
  IsPullback.lift_snd _ _ _ _

theorem constantMap_fst : (constantMap P).hom ≫ P.pullbackFst C.thickFst.off = 𝟙 _ :=
  MapOver.lift_hom_fst _ _ _ _

theorem closed_constantFrame :
    τ ≫ (constantMap P).hom = C.closed.punctured ≫ constantFrame hτ := by
  refine (P.isPullback_pullbackFst C.thickFst.off).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, constantMap_fst, constantFrame_fst, Category.comp_id,
      ← Category.assoc, closed_comp_thickFst.2, Category.id_comp]
  · rw [Category.assoc, Category.assoc, (constantMap P).isPullback.w, constantFrame_proj,
      ← Category.assoc, hτ, C.closed.punctured_comp_toOff]

end Constant

section LoopValue

variable [Algebra.FinitePresentation k H] [QuasiCompact X.hom] {C : DiscCover (X ⊗ testScheme R)}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) C.off} {τ : C.punctured ⟶ P.tot}
  (T₀ : C.Glued P τ) (hτ : τ ≫ P.proj = C.toOff)
  {γ γ' : C.thick.punctured ⟶ (Spec (.of H)).asOver (Spec (.of k))}

include hτ in
/-- The constant deformation, reglued by a loop. -/
theorem exists_reglued_constant (hγ : C.closed.punctured ≫ γ = 1) :
    ∃ (T : C.thick.Glued (P.pullback C.thickFst.off)
        (lift (constantFrame hτ) γ ≫ (P.pullback C.thickFst.off).act))
      (n : MapOver (X ◁ testHom (dualπ R)) T₀.torsor T.torsor),
      T₀.off.hom ≫ n.hom = (constantMap P).hom ≫ T.off.hom := by
  obtain ⟨T⟩ := nonempty_glued (C := C.thick) (P := P.pullback C.thickFst.off)
    (τ := lift (constantFrame hτ) γ ≫ (P.pullback C.thickFst.off).act)
    (by rw [act_lift_proj, constantFrame_proj])
  obtain ⟨n, hn, -⟩ := T.exists_map C.closed T₀ (constantMap P) 1 (by
    rw [MonObj.comp_one, (P.pullback C.thickFst.off).action.act_one_point, comp_lift_assoc, hγ,
      (P.pullback C.thickFst.off).action.act_one_point, closed_constantFrame hτ]) hτ
  exact ⟨T, n, hn⟩

variable (ξ : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k))))
  (bunPoint R T₀.torsor))

/-- **The value of a covector on a loop** that is `1` modulo `ε`: its value on the constant
deformation, reglued by the loop. -/
def loopValue (hγ : C.closed.punctured ≫ γ = 1) : R :=
  deformationValue ξ (exists_reglued_constant T₀ hτ hγ).choose_spec.choose

/-- The value of a covector on a loop measures **the change of its value on any deformation** that
is reglued by the loop. -/
theorem deformationValue_eq_add_loopValue (hγ : C.closed.punctured ≫ γ = 1)
    {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) C.thick.off}
    {κ κ' : C.thick.punctured ⟶ Q.tot} (hκ : κ ≫ Q.proj = C.thick.toOff)
    (hκ' : κ' = lift κ γ ≫ Q.act) {m : MapOver C.closed.off P Q}
    (hm : τ ≫ m.hom = C.closed.punctured ≫ κ) {T : C.thick.Glued Q κ} {T' : C.thick.Glued Q κ'}
    {n : MapOver (X ◁ testHom (dualπ R)) T₀.torsor T.torsor}
    {n' : MapOver (X ◁ testHom (dualπ R)) T₀.torsor T'.torsor}
    (hn : T₀.off.hom ≫ n.hom = m.hom ≫ T.off.hom)
    (hn' : T₀.off.hom ≫ n'.hom = m.hom ≫ T'.off.hom) :
    deformationValue ξ n' = deformationValue ξ n + loopValue T₀ hτ ξ hγ :=
  deformationValue_reglue T₀ ξ hγ hκ m hm T n hn hκ' T' n' hn' (constantFrame_proj hτ)
    (MapOver.ofPullback P _) (constantFrame_fst hτ) rfl _ _ (constantMap P) constantMap_fst
    (exists_reglued_constant T₀ hτ hγ).choose_spec.choose_spec

theorem loopValue_congr (h : γ = γ') (hγ : C.closed.punctured ≫ γ = 1)
    (hγ' : C.closed.punctured ≫ γ' = 1) : loopValue T₀ hτ ξ hγ = loopValue T₀ hτ ξ hγ' := by
  subst h
  rfl

omit [Algebra.FinitePresentation k H] [QuasiCompact X.hom] in
theorem closed_mul (hγ : C.closed.punctured ≫ γ = 1) (hγ' : C.closed.punctured ≫ γ' = 1) :
    C.closed.punctured ≫ (γ * γ') = 1 := by
  rw [MonObj.comp_mul, hγ, hγ', one_mul]

/-- The value on loops is additive. -/
theorem loopValue_mul (hγ : C.closed.punctured ≫ γ = 1) (hγ' : C.closed.punctured ≫ γ' = 1) :
    loopValue T₀ hτ ξ (closed_mul hγ hγ') = loopValue T₀ hτ ξ hγ + loopValue T₀ hτ ξ hγ' := by
  refine deformationValue_eq_add_loopValue T₀ hτ ξ hγ' (by rw [act_lift_proj, constantFrame_proj])
    ?_ ?_ (exists_reglued_constant T₀ hτ hγ).choose_spec.choose_spec
    (exists_reglued_constant T₀ hτ (closed_mul hγ hγ')).choose_spec.choose_spec
  · rw [← (P.pullback C.thickFst.off).action.act_mul]
  · rw [comp_lift_assoc, hγ, (P.pullback C.thickFst.off).action.act_one_point,
      closed_constantFrame hτ]

/-- The value on a loop from a map of the reglued constant deformation to a family. -/
theorem loopValue_eq_familyValue (hγ : C.closed.punctured ≫ γ = 1) {A : CommAlgCat.{u} k}
    {C' : DiscCover (X ⊗ testScheme A)}
    {Q' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) C'.off} {κ' : C'.punctured ⟶ Q'.tot}
    {T' : C'.Glued Q' κ'} {q : A ⟶ R} {n' : MapOver (X ◁ testHom q) T₀.torsor T'.torsor}
    (d : A ⟶ dual R) (hd : d ≫ dualπ R = q) (φ : Hom (X ◁ testHom d) C.thick C')
    (m : MapOver φ.off (P.pullback C.thickFst.off) Q')
    (c : C.thick.disc ⟶ (Spec (.of H)).asOver (Spec (.of k)))
    (hm : lift (constantFrame hτ ≫ m.hom) γ ≫ Q'.act =
      lift (φ.punctured ≫ κ') (C.thick.toDisc ≫ c) ≫ Q'.act)
    (hn' : T₀.off.hom ≫ n'.hom = (constantMap P).hom ≫ m.hom ≫ T'.off.hom) :
    loopValue T₀ hτ ξ hγ = familyValue ξ n' (dualTangent d hd) :=
  deformationValue_eq_of_glued T₀ ξ T' _ d hd φ m c ((act_lift_mapOver m _ _).trans hm)
    (by rw [act_lift_proj, constantFrame_proj]) (hn'.trans (Category.assoc _ _ _).symm)
    (exists_reglued_constant T₀ hτ hγ).choose_spec.choose_spec rfl

/-- **Loops that do not change the constant deformation** have the value zero: they come from the
disc, up to an automorphism on the open. -/
theorem loopValue_eq_zero (hγ : C.closed.punctured ≫ γ = 1)
    (m : MapOver C.thickFst.off (P.pullback C.thickFst.off) P)
    (hm : (constantMap P).hom ≫ m.hom = 𝟙 _)
    (c : C.thick.disc ⟶ (Spec (.of H)).asOver (Spec (.of k)))
    (hc : lift (constantFrame hτ ≫ m.hom) γ ≫ P.act =
      lift (C.thickFst.punctured ≫ τ) (C.thick.toDisc ≫ c) ≫ P.act) :
    loopValue T₀ hτ ξ hγ = 0 := by
  refine (loopValue_eq_familyValue T₀ hτ ξ hγ (T' := T₀) (n' := MapOver.idMap _ (by simp [testHom]))
    (dualι R) dualι_dualπ C.thickFst m c hc ?_).trans ?_
  · rw [reassoc_of% hm]
    exact Category.comp_id _
  · refine (congrArg (familyValue ξ _) (Subtype.ext (LinearMap.ext fun x => ?_))).trans
      (map_zero _)
    exact TrivSqZeroExt.snd_inl R x

/-- Scaling `ε` scales the value on a loop. -/
theorem loopValue_scale (hγ : C.closed.punctured ≫ γ = 1)
    (hγ' : C.closed.punctured ≫ γ' = 1) (a : R)
    (h : (C.change (dualι R) (dualι R) (dualScale a) (dualι_dualScale a)).punctured ≫ γ = γ') :
    loopValue T₀ hτ ξ hγ' = a * loopValue T₀ hτ ξ hγ := by
  let φ := C.change (dualι R) (dualι R) (dualScale a) (dualι_dualScale a)
  let m := (MapOver.ofPullback P C.thickFst.off).lift (MapOver.ofPullback P C.thickFst.off) φ.off
    (Hom.lift_off_fst _ _ _)
  have h1 : constantFrame hτ ≫ m.hom = φ.punctured ≫ constantFrame hτ := by
    refine (P.isPullback_pullbackFst C.thickFst.off).hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, constantFrame_fst]
      refine (congrArg (constantFrame hτ ≫ ·) (MapOver.lift_hom_fst _ _ _ _)).trans ?_
      refine (constantFrame_fst hτ).trans ?_
      rw [← Category.assoc]
      exact congrArg (· ≫ τ) (Hom.lift_punctured_fst _ _ _).symm
    · rw [Category.assoc, Category.assoc, m.isPullback.w, constantFrame_proj, ← Category.assoc,
        constantFrame_proj, φ.punctured_comp_toOff]
  have h2 := (C.fibre_comp_change (dualι R) (dualι R) (dualScale a) (dualι_dualScale a) (dualπ R)
    dualι_dualπ (dualπ R) dualι_dualπ (dualScale_dualπ a)).1
  have h3 : (constantMap P).hom ≫ m.hom = (constantMap P).hom := by
    refine (P.isPullback_pullbackFst C.thickFst.off).hom_ext ?_ ?_
    · rw [Category.assoc]
      exact congrArg ((constantMap P).hom ≫ ·) (MapOver.lift_hom_fst _ _ _ _)
    · rw [Category.assoc, m.isPullback.w, ← Category.assoc, (constantMap P).isPullback.w,
        Category.assoc, h2]
  refine (loopValue_eq_familyValue T₀ hτ ξ hγ' (dualScale a) (dualScale_dualπ a) φ m 1 ?_
    ((exists_reglued_constant T₀ hτ hγ).choose_spec.choose_spec.trans ?_)).trans ?_
  · rw [MonObj.comp_one, (P.pullback C.thickFst.off).action.act_one_point, comp_lift_assoc, h1, h]
  · rw [← Category.assoc, h3]
  · refine Eq.trans (congrArg (familyValue ξ _) (Subtype.ext (LinearMap.ext fun x => ?_)))
      (map_smul (familyValue ξ _) a _)
    simp [dualTangent, scaleAlgHom]

omit [Algebra.FinitePresentation k H] [QuasiCompact X.hom] in
theorem constantFrame_act (c : C.punctured ⟶ (Spec (.of H)).asOver (Spec (.of k)))
    (hτ' : (lift τ c ≫ P.act) ≫ P.proj = C.toOff) : constantFrame hτ' =
      lift (constantFrame hτ) (C.thickFst.punctured ≫ c) ≫ (P.pullback C.thickFst.off).act := by
  refine (P.isPullback_pullbackFst C.thickFst.off).hom_ext ?_ ?_
  · rw [constantFrame_fst, ← Category.assoc, comp_lift]
    refine Eq.trans ?_ (act_lift_mapOver (MapOver.ofPullback P C.thickFst.off) _ _).symm
    exact congrArg (fun a => lift a _ ≫ P.act) (constantFrame_fst hτ).symm
  · rw [act_lift_proj, constantFrame_proj, constantFrame_proj]

omit [QuasiCompact X.hom] [Algebra.FinitePresentation k H] in
/-- A glued torsor with the frame translated by a point of the group on the disc. -/
@[simps]
def Glued.translate (c : C.disc ⟶ (Spec (.of H)).asOver (Spec (.of k))) :
    C.Glued P (lift τ (C.toDisc ≫ c) ≫ P.act) where
  torsor := T₀.torsor
  off := T₀.off
  frame := lift T₀.frame c ≫ T₀.torsor.act
  frame_proj := by rw [act_lift_proj, T₀.frame_proj]
  comp_off := by rw [act_lift_mapOver, T₀.comp_off, comp_lift_assoc]

/-- **Other frames on the disc** conjugate the loop. -/
theorem loopValue_translate (hγ : C.closed.punctured ≫ γ = 1) (hγ' : C.closed.punctured ≫ γ' = 1)
    (c : C.disc ⟶ (Spec (.of H)).asOver (Spec (.of k)))
    (h : (C.thickFst.punctured ≫ C.toDisc ≫ c) * γ = γ' * (C.thickFst.punctured ≫ C.toDisc ≫ c)) :
    loopValue (T₀.translate c) (by rw [act_lift_proj, hτ]) ξ hγ = loopValue T₀ hτ ξ hγ' := by
  obtain ⟨h1, h2⟩ := C.change_id (dualι R) (Category.comp_id _)
  refine (loopValue_eq_familyValue (T₀.translate c) _ ξ hγ (𝟙 _) (Category.id_comp _)
    (C.change (dualι R) (dualι R) (𝟙 _) (Category.comp_id _)) (MapOver.idMap _ h1)
    (C.thickFst.disc ≫ c) ?_
    ((exists_reglued_constant T₀ hτ hγ').choose_spec.choose_spec.trans ?_)).trans rfl
  · rw [h2, constantFrame_act hτ, MapOver.idMap_hom, Category.comp_id, Category.id_comp,
      ← (P.pullback C.thickFst.off).action.act_mul, ← (P.pullback C.thickFst.off).action.act_mul, h,
      ← Category.assoc C.thick.toDisc, ← C.thickFst.punctured_comp_toDisc, Category.assoc]
  · rw [MapOver.idMap_hom, Category.id_comp]

end LoopValue

section ResidueForm

variable {C : DiscCover (X ⊗ testScheme R)} {Q : CommAlgCat.{u} k} (r : R ⟶ Q)
  (u : C.punctured ⟶ testScheme Q) (hu : u ≫ testHom r = C.puncι ≫ snd X (testScheme R))

include hu in
theorem thickFst_punctured_comp : (C.thickFst.punctured ≫ u) ≫ testHom r =
    (C.thick.puncι ≫ snd X (testScheme (dual R))) ≫ testHom (dualι R) := by
  rw [Category.assoc, hu, Hom.punctured_comp_puncι_assoc, whiskerLeft_snd, Category.assoc]

/-- **The loop `1 + ε v`** on the punctured disc over the dual numbers. -/
def loop (v : tangentSpace k H Q) : C.thick.punctured ⟶ (Spec (.of H)).asOver (Spec (.of k)) :=
  tangentLoop r (C.thickFst.punctured ≫ u) (C.thick.puncι ≫ snd X (testScheme (dual R)))
    (thickFst_punctured_comp r u hu) v

theorem closed_loop (v : tangentSpace k H Q) : C.closed.punctured ≫ loop r u hu v = 1 := by
  refine (comp_tangentLoop _ _ _ _ _ _ rfl rfl).trans
    (tangentLoop_eq_one _ _ _ _ (e₀ := C.puncι ≫ snd X (testScheme R)) ?_ _)
  rw [Hom.punctured_comp_puncι_assoc, whiskerLeft_snd, Category.assoc]

theorem loop_add (v w : tangentSpace k H Q) :
    loop r u hu (v + w) = loop r u hu v * loop r u hu w :=
  tangentLoop_add _ _ _ _ _ _

theorem change_loop (a : R) (v : tangentSpace k H Q) :
    (C.change (dualι R) (dualι R) (dualScale a) (dualι_dualScale a)).punctured ≫ loop r u hu v =
      loop r u hu (r.hom a • v) := by
  have h1 : (C.change (dualι R) (dualι R) (dualScale a) (dualι_dualScale a)).punctured ≫
      C.thickFst.punctured ≫ u = C.thickFst.punctured ≫ u := by
    rw [← Category.assoc, Hom.lift_punctured_fst]
  have h2 : (C.change (dualι R) (dualι R) (dualScale a) (dualι_dualScale a)).punctured ≫
      C.thick.puncι ≫ snd X (testScheme (dual R)) =
        (C.thick.puncι ≫ snd X (testScheme (dual R))) ≫ testHom (dualScale a) := by
    rw [Hom.punctured_comp_puncι_assoc, whiskerLeft_snd, Category.assoc]
  exact (comp_tangentLoop r _ _ _ _ v h1 rfl).trans (tangentLoop_smul r _ _ _ a v _ h2)

variable [Algebra.FinitePresentation k H] [QuasiCompact X.hom]
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) C.off} {τ : C.punctured ⟶ P.tot}
  (T₀ : C.Glued P τ) (hτ : τ ≫ P.proj = C.toOff)
  (ξ : Covector (X := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))) (bunPoint R T₀.torsor))

/-- **The residue form** of a covector of the stack of bundles on a disc: its values on the loops
`1 + ε v`. -/
def residueForm : tangentSpace k H Q →+ R :=
  .mk' (fun v => loopValue T₀ hτ ξ (closed_loop r u hu v)) fun v w =>
    (loopValue_congr T₀ hτ ξ (loop_add r u hu v w) _ _).trans (loopValue_mul T₀ hτ ξ _ _)

theorem residueForm_smul (a : R) (v : tangentSpace k H Q) :
    residueForm r u hu T₀ hτ ξ (r.hom a • v) = a * residueForm r u hu T₀ hτ ξ v :=
  loopValue_scale T₀ hτ ξ (closed_loop r u hu v) (closed_loop r u hu _) a (change_loop r u hu a v)

/-- **The residue form measures the difference of two deformations** that are identified on the open
and whose frames on the disc differ by `1 + ε v`. -/
theorem deformationValue_eq_add_residueForm (v : tangentSpace k H Q)
    {N N' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ testScheme (dual R))}
    (n : MapOver (X ◁ testHom (dualπ R)) T₀.torsor N)
    (n' : MapOver (X ◁ testHom (dualπ R)) T₀.torsor N') {s : C.thick.disc ⟶ N.tot}
    (hs : s ≫ N.proj = C.thick.discι) (hn : C.closed.disc ≫ s = T₀.frame ≫ n.hom)
    {s' : C.thick.disc ⟶ N'.tot} (hs' : s' ≫ N'.proj = C.thick.discι)
    {F : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) C.thick.off}
    (m : MapOver C.thick.offι F N) (m' : MapOver C.thick.offι F N') (m₀ : MapOver C.closed.off P F)
    (hm : T₀.off.hom ≫ n.hom = m₀.hom ≫ m.hom) (hm' : T₀.off.hom ≫ n'.hom = m₀.hom ≫ m'.hom)
    {κ : C.thick.punctured ⟶ F.tot} (hF : κ ≫ F.proj = C.thick.toOff)
    (hκ : κ ≫ m.hom = C.thick.toDisc ≫ s)
    (hκ' : κ ≫ m'.hom = lift (C.thick.toDisc ≫ s') (loop r u hu v) ≫ N'.act) :
    deformationValue ξ n = deformationValue ξ n' + residueForm r u hu T₀ hτ ξ v := by
  let γ : C.thick.punctured ⟶ (Spec (.of H)).asOver (Spec (.of k)) := loop r u hu v
  have hγ : C.closed.punctured ≫ γ⁻¹ = 1 :=
    (GrpObj.comp_inv _ _).trans (inv_eq_one.2 (closed_loop r u hu v))
  have h1 : τ ≫ m₀.hom = C.closed.punctured ≫ κ := by
    refine m.isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, hκ, ← hm, ← Category.assoc, T₀.comp_off, Category.assoc,
        ← hn, ← Category.assoc, ← C.closed.punctured_comp_toDisc, Category.assoc]
    · rw [Category.assoc, Category.assoc, m₀.isPullback.w, hF, ← Category.assoc, hτ,
        C.closed.punctured_comp_toOff]
  refine deformationValue_eq_add_loopValue T₀ hτ ξ (closed_loop r u hu v)
    (κ := lift κ γ⁻¹ ≫ F.act) (by rw [act_lift_proj, hF]) ?_ (m := m₀) ?_
    (T := ⟨N', m', s', hs', ?_⟩) (T' := ⟨N, m, s, hs, hκ⟩) hm' hm
  · rw [← F.action.act_mul, inv_mul_cancel, F.action.act_one_point]
  · rw [comp_lift_assoc, hγ, F.action.act_one_point, h1]
  · rw [act_lift_mapOver, hκ', ← N'.action.act_mul, mul_inv_cancel, N'.action.act_one_point]

end ResidueForm

end SatakeTheory.CoarseFunctor.DiscCover

end
