/-
External products commute with turning the torus round.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.DerivedTensor
import Canon.Lemmas.Algebra.Homology.Map2Square
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.BarOpen
import Canon.Lemmas.StatementNotions.EquivariantSheaf.Inversion.Basic
import Canon.Lemmas.StatementNotions.EquivariantSheaf.TotalLifting

/-!
# External products and turning the torus round

The external product of transported modules or complexes is the transport of their external
product.

## Main results

* `StatementNotions.EquivariantSheaf.Inversion.externalProductIso`
* `StatementNotions.EquivariantSheaf.Inversion.nonempty_derivedExternalProduct_transport`
-/

open CategoryTheory CategoryTheory.Linear CategoryTheory.Limits ComplexShape TensorProduct
  DirectSum HomologicalComplex AlgebraicGeometry GradedRingDiagram External

noncomputable section

namespace StatementNotions.EquivariantSheaf.Inversion

variable {P Q : Type} [Preorder P] [Preorder Q] {X X' : GradedRingDiagram P}
  {Y Y' : GradedRingDiagram Q} (e : Inversion X' X) (f : Inversion Y' Y) (M : X.Modules)
  (N : Y.Modules)

/-- The sections of a transported module are those of the module. -/
def sections (U : P) : Tot (e.restriction.obj M) U ≃ₗ[ℂ] Tot M U :=
  (DirectSum.lequivCongrLeft ℂ (Equiv.neg ℤ)
    (M := fun d : ℤ => M.obj.obj (⟨U, d⟩ : X.Site))).symm

theorem sections_totOf (U : P) (d : ℤ) (x : (e.restriction.obj M).obj.obj (⟨U, d⟩ : X'.Site)) :
    e.sections M U (totOf (e.restriction.obj M) U d x) = totOf M U (-d) x := by
  refine (LinearEquiv.symm_apply_eq _).2 (DirectSum.ext_component ℂ fun k => ?_)
  show (totOf (e.restriction.obj M) U d x) k = (totOf M U (-d) x) (-k)
  by_cases hk : d = k
  · subst hk
    exact (DirectSum.lof_apply (M := fun d : ℤ => (e.restriction.obj M).obj.obj
        (⟨U, d⟩ : X'.Site)) ℂ d x).trans
      (DirectSum.lof_apply (M := fun d : ℤ => M.obj.obj (⟨U, d⟩ : X.Site)) ℂ (-d) x).symm
  · exact (DirectSum.of_eq_of_ne _ _ _ (Ne.symm hk)).trans
      (DirectSum.of_eq_of_ne (β := fun d : ℤ => M.obj.obj (⟨U, d⟩ : X.Site)) _ _ _
        fun h => hk (neg_injective h.symm)).symm

theorem sections_smul (U : P) (a : X'.ring U) (t : Tot (e.restriction.obj M) U) :
    e.sections M U (a • t) = e.app U a • e.sections M U t := by
  induction t using DirectSum.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | add t t' ht ht' => simp only [smul_add, map_add, ht, ht']
  | of d x =>
    induction a using piece_induction with
    | hadd a b ha hb => simp only [map_add, add_smul, ha, hb]
    | hpiece i a ha =>
      show e.sections M U (a • totOf (e.restriction.obj M) U d x) =
        e.app U a • e.sections M U (totOf (e.restriction.obj M) U d x)
      rw [smul_totOf rfl ha, sections_totOf, sections_totOf]
      refine Eq.trans ?_ (smul_totOf (M := M) (neg_add d i).symm (e.app_mem_piece ha) x).symm
      rfl

theorem sections_totRes {U V : P} (h : U ≤ V) (t : Tot (e.restriction.obj M) U) :
    e.sections M V (totRes (e.restriction.obj M) h t) = totRes M h (e.sections M U t) := by
  induction t using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | of d x =>
    show e.sections M V (totRes _ h (totOf (e.restriction.obj M) U d x)) =
      totRes M h (e.sections M U (totOf (e.restriction.obj M) U d x))
    rw [BarOpen.totRes_totOf, sections_totOf, sections_totOf]
    refine Eq.trans ?_ (BarOpen.totRes_totOf M h (-d) x).symm
    refine congrArg (fun g => totOf M V (-d) (M.obj.map g x)) (Subtype.ext ?_)
    show e.app V (homComponent h d d (1 : X'.ring V)).1 = (homComponent h (-d) (-d) 1).1
    rw [homComponent_coe h (by rw [sub_self]; exact one_mem_piece V),
      homComponent_coe h (by rw [sub_self]; exact one_mem_piece V), map_one]

theorem sections_totMapLin {M' : X.Modules} (α : M ⟶ M') (U : P)
    (t : Tot (e.restriction.obj M) U) :
    e.sections M' U (totMapLin U (e.restriction.map α) t) = totMapLin U α (e.sections M U t) := by
  induction t using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | of d x =>
    show e.sections M' U (totMapLin U (e.restriction.map α) (totOf (e.restriction.obj M) U d x)) =
      totMapLin U α (e.sections M U (totOf (e.restriction.obj M) U d x))
    rw [totMapLin_totOf, sections_totOf, sections_totOf]
    exact (totMapLin_totOf α (-d) x).symm

/-- The isomorphism on the tensor products of sections. -/
def pairSections (U : P × Q) :
    PairTot (e.restriction.obj M) (f.restriction.obj N) U ≃ₗ[ℂ] PairTot M N U :=
  TensorProduct.congr (e.sections M U.1) (f.sections N U.2)

theorem pairSections_pairRes {U V : P × Q} (h : U ≤ V)
    (z : PairTot (e.restriction.obj M) (f.restriction.obj N) U) :
    e.pairSections f M N V (pairRes _ _ h z) = pairRes M N h (e.pairSections f M N U z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul x y =>
    exact congrArg₂ (· ⊗ₜ[ℂ] ·) (e.sections_totRes M h.1 x) (f.sections_totRes N h.2 y)

theorem pairSections_pairAct (U : P × Q) (s : X'.ring U.1 ⊗[ℂ] Y'.ring U.2)
    (z : PairTot (e.restriction.obj M) (f.restriction.obj N) U) :
    e.pairSections f M N U (pairAct _ _ U s z) =
      pairAct M N U ((e.prod f).app U s) (e.pairSections f M N U z) := by
  induction s using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, LinearMap.zero_apply, map_zero]
    erw [map_zero]
    exact (LinearMap.zero_apply _).symm
  | add s s' hs hs' =>
    rw [map_add, LinearMap.add_apply, map_add, hs, hs']
    erw [map_add, map_add]
    rfl
  | tmul a b =>
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | tmul x y =>
      rw [pairAct_tmul]
      refine (congrArg₂ (· ⊗ₜ[ℂ] ·) (e.sections_smul M U.1 a x) (f.sections_smul N U.2 b y)).trans
        (Eq.trans ?_ (LinearMap.congr_fun (pairAct_tmul M N U (e.app U.1 a) (f.app U.2 b)) _).symm)
      rfl

theorem pairSections_pairMap {A B : (X'.prod Y').Site} (g : A ⟶ B)
    (z : PairTot (e.restriction.obj M) (f.restriction.obj N) A.pos) :
    e.pairSections f M N B.pos (pairMap _ _ g z) =
      pairMap M N (A := ⟨A.pos, -A.wt⟩) (B := ⟨B.pos, -B.wt⟩) ((e.prod f).site.map g)
        (e.pairSections f M N A.pos z) := by
  by_cases h : A.pos ≤ B.pos
  · rw [pairMap_of_le _ _ g h]
    refine Eq.trans ?_ (pairMap_of_le M N (A := ⟨A.pos, -A.wt⟩) (B := ⟨B.pos, -B.wt⟩)
      ((e.prod f).site.map g) h _).symm
    exact (e.pairSections_pairAct f M N B.pos g.1 _).trans
      (congrArg _ (e.pairSections_pairRes f M N h z))
  · have h0 : pairMap M N (A := ⟨A.pos, -A.wt⟩) (B := ⟨B.pos, -B.wt⟩) ((e.prod f).site.map g) = 0 :=
      dif_neg h
    rw [h0, show pairMap _ _ g = 0 from dif_neg h]
    exact map_zero _

theorem map_weightPart (A : (X'.prod Y').Site) :
    (weightPart (e.restriction.obj M) (f.restriction.obj N) A).map
        (e.pairSections f M N A.pos).toLinearMap =
      weightPart M N ((e.prod f).site.obj A) := by
  rw [weightPart, Submodule.map_span, weightPart]
  congr 1
  have key {i j : ℤ} (x : (e.restriction.obj M).obj.obj (⟨A.pos.1, i⟩ : X'.Site))
      (y : (f.restriction.obj N).obj.obj (⟨A.pos.2, j⟩ : Y'.Site)) :
      e.pairSections f M N A.pos (totOf _ _ i x ⊗ₜ[ℂ] totOf _ _ j y) =
        totOf M A.pos.1 (-i) x ⊗ₜ[ℂ] totOf N A.pos.2 (-j) y := by
    refine (TensorProduct.congr_tmul _ _ _ _).trans ?_
    rw [sections_totOf, sections_totOf]
  ext z
  constructor
  · rintro ⟨_, ⟨i, j, x, y, hij, rfl⟩, rfl⟩
    exact ⟨-i, -j, x, y, (neg_add i j).symm.trans (congrArg _ hij), (key x y).symm⟩
  · rintro ⟨i, j, x, y, hij, rfl⟩
    obtain ⟨i, rfl⟩ : ∃ i', i = -i' := ⟨-i, (neg_neg i).symm⟩
    obtain ⟨j, rfl⟩ : ∃ j', j = -j' := ⟨-j, (neg_neg j).symm⟩
    exact ⟨_, ⟨i, j, x, y, neg_injective ((neg_add i j).trans hij), rfl⟩, key x y⟩

/-- The isomorphism on the sections of one weight. -/
def externalValue (A : (X'.prod Y').Site) :
    (obj (e.restriction.obj M) (f.restriction.obj N)).obj.obj A ≅
      ((e.prod f).restriction.obj (obj M N)).obj.obj A :=
  ((e.pairSections f M N A.pos).ofSubmodules _ _ (e.map_weightPart f M N A)).toModuleIso

/-- The external product of two transported modules is the transported external product. -/
def externalIso :
    obj (e.restriction.obj M) (f.restriction.obj N) ≅ (e.prod f).restriction.obj (obj M N) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (e.externalValue f M N)
    fun g => ModuleCat.hom_ext <| LinearMap.ext fun z =>
      Subtype.ext (e.pairSections_pairMap f M N g z.1))

variable {M N} in
theorem externalIso_naturality {M' : X.Modules} {N' : Y.Modules} (α : M ⟶ M') (β : N ⟶ N') :
    External.map (e.restriction.map α) (f.restriction.map β) ≫ (e.externalIso f M' N').hom =
      (e.externalIso f M N).hom ≫ (e.prod f).restriction.map (External.map α β) := by
  have key (U : P × Q) (z : PairTot (e.restriction.obj M) (f.restriction.obj N) U) :
      e.pairSections f M' N' U (pairTotMap (e.restriction.map α) (f.restriction.map β) U z) =
        pairTotMap α β U (e.pairSections f M N U z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | tmul x y =>
      exact congrArg₂ (· ⊗ₜ[ℂ] ·) (e.sections_totMapLin M α U.1 x) (f.sections_totMapLin N β U.2 y)
  exact ObjectProperty.hom_ext _ (NatTrans.ext (funext fun A => ModuleCat.hom_ext
    (LinearMap.ext fun z => Subtype.ext (key A.pos z.1))))

variable (X' Y') in
/-- The external product of transported modules, as a bifunctor. -/
abbrev transportedExternalProduct : X.Modules ⥤ Y.Modules ⥤ (X'.prod Y').Modules :=
  e.restriction ⋙ externalProduct X' Y' ⋙ (Functor.whiskeringLeft _ _ _).obj f.restriction

/-- **External products commute with turning the torus round**, naturally. -/
def externalProductIso :
    transportedExternalProduct X' Y' e f ≅
      externalProduct X Y ⋙ (Functor.whiskeringRight _ _ _).obj (e.prod f).restriction :=
  NatIso.ofComponents (fun M => NatIso.ofComponents (fun N => e.externalIso f M N)
    (fun β => by
      show External.map (𝟙 _) (f.restriction.map β) ≫ _ = _
      rw [← CategoryTheory.Functor.map_id e.restriction]
      exact e.externalIso_naturality f (𝟙 _) β))
    (fun α => NatTrans.ext <| funext fun N => by
      show External.map (e.restriction.map α) (𝟙 _) ≫ _ = _
      rw [← CategoryTheory.Functor.map_id f.restriction]
      exact e.externalIso_naturality f α (𝟙 N))

/-- **Derived external products commute with turning the torus round.** -/
theorem nonempty_derivedExternalProduct_transport (A : DerivedCategory X.Modules)
    (B : DerivedCategory Y.Modules) :
    Nonempty (((derivedExternalProduct X' Y').obj (e.transport.obj A)).obj (f.transport.obj B) ≅
      (e.prod f).transport.obj (((derivedExternalProduct X Y).obj A).obj B)) :=
  letI := liftingOfTotal (T := externalTotal X Y) rfl (isInvertedBy₂_externalTotal X Y)
    (L := derivedExternalProduct X Y) rfl
  letI := liftingOfTotal (T := externalTotal X' Y') rfl (isInvertedBy₂_externalTotal X' Y')
    (L := derivedExternalProduct X' Y') rfl
  Functor.nonempty_map₂_derived_iso_of_square (derivedExternalProduct X Y)
    (derivedExternalProduct X' Y') (e.externalProductIso f) A B

end StatementNotions.EquivariantSheaf.Inversion

end
