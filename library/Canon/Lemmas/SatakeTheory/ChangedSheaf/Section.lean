import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.MarkedDescent.InvertibleSections
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.LocalFinal

/-!
# Changing a coCartesian section at one vertex

A coCartesian section can be replaced by an equivalent one that has a given equivalent value at one
vertex and the same values on a simplicial subset without that vertex.

## Main results

* `InfinityCat.MarkedPair.areNaturallyEquivalentOver_sectionValues`
* `InfinityCat.MarkedPair.exists_changed_section`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.MarkedPair

variable {X S K : SSet.{u}} {q : X ⟶ S} {v : K ⟶ S}

/-- The values of a section over a map. -/
abbrev sectionValues (s : (sectionsOver q v : SSet.{u}) _⦋0⦌) : K ⟶ X :=
  lift (𝟙 K) (SSet.const s) ≫ familyOver q v

/-- They lie over the map. -/
theorem sectionValues_comp (s : (sectionsOver q v : SSet.{u}) _⦋0⦌) : sectionValues s ≫ q = v := by
  rw [Category.assoc, sectionFamily_comp, lift_fst_assoc, Category.id_comp, baseAt_fst]

/-- They take every edge to a coCartesian edge. -/
theorem isCoCartesianEdge_sectionValues (s : (sectionsOver q v : SSet.{u}) _⦋0⦌) (e : K _⦋1⦌) :
    IsCoCartesianEdge q ((sectionValues s).app _ e) := by
  have h := isCoCartesianEdge_sectionFamily (q := q) (g := fst K Δ[0] ≫ v)
    (t := stdSimplex.obj₀Equiv.symm 0) e s
  exact (congrArg (fun y => IsCoCartesianEdge q ((familyOver q v).app _ (e, y)))
    (const_app_one s e)).mpr h

/-- Sections are determined by their values. -/
theorem sectionValues_injective {s s' : (sectionsOver q v : SSet.{u}) _⦋0⦌}
    (h : sectionValues s = sectionValues s') : s = s' := by
  refine SSet.yonedaEquiv.symm.injective (sectionsAt_hom_ext ?_)
  have key : ∀ s : (sectionsOver q v : SSet.{u}) _⦋0⦌,
      K ◁ SSet.yonedaEquiv.symm s ≫ familyOver q v = fst _ _ ≫ sectionValues s := fun s => by
    rw [comp_lift_assoc, Category.comp_id, SSet.comp_const, SSet.yonedaEquiv_symm_zero]
    refine congrArg (· ≫ familyOver q v) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    rw [whiskerLeft_snd, lift_snd, SSet.comp_const]
  rw [key, key, h]

/-- The values of a restricted section. -/
theorem sectionValues_restriction {C : SSet.{u}} (r : C ⟶ K)
    (s : (sectionsOver q v : SSet.{u}) _⦋0⦌) :
    sectionValues ((restriction q r (rfl : r ≫ v = r ≫ v)).app _ s) = r ≫ sectionValues s := by
  have h := lift (𝟙 C) (SSet.const s) ≫= restriction_family (q := q) r (rfl : r ≫ v = r ≫ v)
  rw [lift_whiskerLeft_assoc, const_comp, lift_whiskerRight_assoc, Category.id_comp] at h
  refine h.trans ?_
  rw [comp_lift_assoc, Category.comp_id, SSet.comp_const]

variable {A : K.Subcomplex} {w : K _⦋0⦌}

/-- A simplex that is constant at a vertex outside a simplicial subset is not in it. -/
theorem notMem_of_mem_ofSimplex (hw : w ∉ A.obj (op ⦋0⦌)) {d : SimplexCategoryᵒᵖ} {x : K.obj d}
    (hx : x ∈ (Subcomplex.ofSimplex w).obj d) : x ∉ A.obj d := fun h => by
  obtain ⟨f, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hx
  have h' := A.map (SimplexCategory.const ⦋0⦌ d.unop 0).op h
  rw [Set.mem_preimage] at h'
  refine hw ?_
  have e : K.map (SimplexCategory.const ⦋0⦌ d.unop 0).op (K.map f.op w) = w := by
    rw [← K.map_comp_apply, ← op_comp]
    exact (congrArg (fun φ : ⦋0⦌ ⟶ ⦋0⦌ => K.map φ.op w) (Subsingleton.elim _ (𝟙 _))).trans
      (K.map_id_apply _ w)
  exact e ▸ h'

open Classical in
/-- The values of a map on a simplicial subset and those of an edge at a further vertex. -/
def changedFamily (hw : w ∉ A.obj (op ⦋0⦌)) (f : K ⟶ X) (e : X _⦋1⦌) :
    ((A ⊔ Subcomplex.ofSimplex w : K.Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ X where
  app d := ↾fun z => if z.1.1 ∈ A.obj d then f.app d z.1.1 else (SSet.yonedaEquiv.symm e).app d z.2
  naturality d d' θ := ConcreteCategory.hom_ext _ _ fun z => by
    obtain ⟨⟨x, hx⟩, t⟩ := z
    change (if K.map θ x ∈ A.obj d' then f.app d' (K.map θ x) else
      (SSet.yonedaEquiv.symm e).app d' ((Δ[1] : SSet.{u}).map θ t)) = X.map θ
        (if x ∈ A.obj d then f.app d x else (SSet.yonedaEquiv.symm e).app d t)
    by_cases h : x ∈ A.obj d
    · have h' : K.map θ x ∈ A.obj d' := A.map θ h
      rw [if_pos h, if_pos h']
      exact NatTrans.naturality_apply f θ x
    · have h' : K.map θ x ∉ A.obj d' := notMem_of_mem_ofSimplex hw
        ((Subcomplex.ofSimplex w).map θ (hx.resolve_left h))
      rw [if_neg h, if_neg h']
      exact NatTrans.naturality_apply (SSet.yonedaEquiv.symm e) θ t

variable {hw : w ∉ A.obj (op ⦋0⦌)} {f : K ⟶ X} {e : X _⦋1⦌}

/-- Its values on the simplicial subset. -/
theorem changedFamily_app_of_mem {d : SimplexCategoryᵒᵖ} {x} (h : x.1 ∈ A.obj d)
    (t : (Δ[1] : SSet.{u}).obj d) : (changedFamily hw f e).app d (x, t) = f.app d x.1 :=
  if_pos h

/-- Its values at the vertex. -/
theorem changedFamily_app_of_notMem {d : SimplexCategoryᵒᵖ} {x} (h : x.1 ∉ A.obj d)
    (t : (Δ[1] : SSet.{u}).obj d) :
    (changedFamily hw f e).app d (x, t) = (SSet.yonedaEquiv.symm e).app d t :=
  if_neg h

/-- At one time the values on the simplicial subset are those of the map. -/
theorem lift_const_changedFamily_app_of_mem {d : SimplexCategoryᵒᵖ}
    {x : ((A ⊔ Subcomplex.ofSimplex w : K.Subcomplex) : SSet.{u}).obj d} (h : x.1 ∈ A.obj d)
    (t : (Δ[1] : SSet.{u}) _⦋0⦌) :
    (lift (𝟙 _) (SSet.const t) ≫ changedFamily hw f e).app d x = f.app d x.1 :=
  changedFamily_app_of_mem (hw := hw) h ((SSet.const t : _ ⟶ (Δ[1] : SSet.{u})).app d x)

/-- At one time the value at the vertex is that of the edge. -/
theorem lift_const_changedFamily_app (t : (Δ[1] : SSet.{u}) _⦋0⦌)
    (h : w ∈ (A ⊔ Subcomplex.ofSimplex w : K.Subcomplex).obj (op ⦋0⦌)) :
    (lift (𝟙 _) (SSet.const t) ≫ changedFamily hw f e).app (op ⦋0⦌) ⟨w, h⟩ =
      (SSet.yonedaEquiv.symm e).app _ t :=
  (changedFamily_app_of_notMem (hw := hw) (x := ⟨w, h⟩) hw
    ((SSet.const t : ((A ⊔ Subcomplex.ofSimplex w : K.Subcomplex) : SSet.{u}) ⟶ Δ[1]).app _
      ⟨w, h⟩)).trans (congrArg ((SSet.yonedaEquiv.symm e).app _) (const_app_zero t _))

variable [Quasicategory S]

/-- Equivalent sections have naturally equivalent values. -/
theorem areNaturallyEquivalentOver_sectionValues (hq : IsCoCartesianFibration q)
    {s s' : (sectionsOver q v : SSet.{u}) _⦋0⦌} (g : Edge s s') (hg : Nonempty g.InvStruct) :
    AreNaturallyEquivalentOver q (sectionValues s) (sectionValues s') := by
  have hend : ∀ (i : Fin 2) (t : (sectionsOver q v : SSet.{u}) _⦋0⦌),
      (SSet.yonedaEquiv.symm g.edge).app _ (stdSimplex.obj₀Equiv.symm i) = t →
      lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm i)) ≫
        K ◁ SSet.yonedaEquiv.symm g.edge ≫ familyOver q v = sectionValues t := by
    rintro i _ rfl
    rw [lift_whiskerLeft_assoc, const_comp]
  refine (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hq).2
    ⟨K ◁ SSet.yonedaEquiv.symm g.edge ≫ familyOver q v, ⟨?_, fun x => ?_⟩, ?_, ?_⟩
  · rw [sectionValues_comp, Category.assoc, sectionFamily_comp, baseAt_fst, whiskerLeft_fst_assoc]
  · have h := isCoCartesianEdge_sectionFamily_of_isInvertibleEdge hq.1 (K.σ 0 x) g.edge
      (hg.map fun I => I.ofEq rfl)
    refine (congrArg (IsCoCartesianEdge q) ?_).mpr h
    rw [lift_whiskerLeft_assoc, Category.id_comp, SSet.yonedaEquiv_comp]
    exact congrArg ((familyOver q v).app _) (Prod.ext
      (const_app_one (A := (Δ[1] : SSet.{u})) x (stdSimplex.objEquiv.symm (𝟙 _)))
      (Equiv.apply_symm_apply SSet.yonedaEquiv g.edge))
  · exact hend 0 s ((yonedaEquiv_symm_app_zero _).trans g.src_eq)
  · exact hend 1 s' ((yonedaEquiv_symm_app_one _).trans g.tgt_eq)

/-- **A coCartesian section can be changed at one vertex** along an equivalence, and kept on a
simplicial subset without that vertex. -/
theorem exists_changed_section (hq : IsCoCartesianFibration q) (hw : w ∉ A.obj (op ⦋0⦌))
    (s : (sectionsOver q v : SSet.{u}) _⦋0⦌) (he : IsCoCartesianEdge q e)
    (hb : q.app _ e = S.σ 0 (v.app _ w)) (h₀ : X.δ 1 e = (sectionValues s).app _ w) :
    ∃ (s' : (sectionsOver q v : SSet.{u}) _⦋0⦌) (g : Edge s s'), Nonempty g.InvStruct ∧
      A.ι ≫ sectionValues s' = A.ι ≫ sectionValues s ∧
        (sectionValues s').app _ w = X.δ 0 e := by
  have hp := hq.1
  let C : K.Subcomplex := A ⊔ Subcomplex.ofSimplex w
  let F := changedFamily hw (sectionValues s) e
  have hv : SSet.yonedaEquiv.symm e ≫ q = SSet.const (v.app _ w) := by
    refine (SSet.yonedaEquiv_symm_comp e q).trans ((congrArg _ hb).trans ?_)
    exact SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
      (const_app_one (A := (Δ[1] : SSet.{u})) _ (stdSimplex.objEquiv.symm (𝟙 _))).symm)
  have hF : F ≫ q = fst _ _ ≫ baseAt (fst (C : SSet.{u}) Δ[0] ≫ C.ι ≫ v)
      (stdSimplex.obj₀Equiv.symm 0) := by
    rw [baseAt_fst]
    ext d ⟨x, t⟩
    by_cases h : x.1 ∈ A.obj d
    · refine (congrArg (q.app d) (changedFamily_app_of_mem h t)).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (sectionValues_comp s) d) x.1
    · refine (congrArg (q.app d) (changedFamily_app_of_notMem h t)).trans ?_
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hv d) t).trans ?_
      obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 (x.2.resolve_left h)
      refine Eq.trans ?_ (congrArg (v.app d) hφ)
      refine Eq.trans ?_ (NatTrans.naturality_apply v φ.op w).symm
      exact congrArg (fun ψ : d.unop ⟶ ⦋0⦌ => S.map ψ.op (v.app _ w)) (Subsingleton.elim _ _)
  obtain ⟨h, hh⟩ := exists_hom_sectionsAt (q := q) F hF (by
    intro c y
    by_cases h : c.1 ∈ A.obj (op ⦋1⦌)
    · exact (congrArg (IsCoCartesianEdge q) (changedFamily_app_of_mem h _)).mpr
        (isCoCartesianEdge_sectionValues s c.1)
    · refine (congrArg (IsCoCartesianEdge q) (changedFamily_app_of_notMem h _)).mpr ?_
      refine (congrArg (IsCoCartesianEdge q)
        (σ_naturality_apply (SSet.yonedaEquiv.symm e) 0 y)).mpr ?_
      exact isCoCartesianEdge_σ hp _)
  let ι : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  have hend : ∀ i : Fin 2, (Δ[1] : SSet.{u}).δ i ι = stdSimplex.obj₀Equiv.symm i.rev := fun i =>
    SSet.stdSimplex.ext _ _ fun j => by fin_cases i <;> fin_cases j <;> rfl
  have hval : ∀ i : Fin 2, sectionValues (h.app _ (stdSimplex.obj₀Equiv.symm i)) =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ F := fun i => by
    rw [← hh, lift_whiskerLeft_assoc, const_comp]
  have he' : ∀ i : Fin 2, (SSet.yonedaEquiv.symm e).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i.rev) =
      X.δ i e := fun i =>
    (congrArg ((SSet.yonedaEquiv.symm e).app _) (hend i).symm).trans
      ((δ_naturality_apply (SSet.yonedaEquiv.symm e) i ι).trans
        (congrArg (X.δ i) (Equiv.apply_symm_apply SSet.yonedaEquiv e)))
  let R := restriction q C.ι (rfl : C.ι ≫ v = C.ι ≫ v)
  have h₁ : h.app _ (stdSimplex.obj₀Equiv.symm 0) = R.app _ s := by
    refine sectionValues_injective ((hval 0).trans (Eq.trans ?_
      (sectionValues_restriction C.ι s).symm))
    have hw' : w ∈ C.obj (op ⦋0⦌) := Or.inr (Subcomplex.mem_ofSimplex_obj _)
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    by_cases hx : x.1 ∈ A.obj d
    · exact lift_const_changedFamily_app_of_mem hx _
    · obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 (x.2.resolve_left hx)
      obtain rfl : (C : SSet.{u}).map φ.op ⟨w, hw'⟩ = x := Subtype.ext hφ
      refine (NatTrans.naturality_apply _ φ.op _).trans (Eq.trans ?_
        (NatTrans.naturality_apply (C.ι ≫ sectionValues s) φ.op _).symm)
      exact congrArg (X.map φ.op) ((lift_const_changedFamily_app _ hw').trans ((he' 1).trans h₀))
  have hinv : (sectionsOver q (C.ι ≫ v) : SSet.{u}).IsInvertibleEdge (h.app _ ι) := by
    refine isInvertibleEdge_sectionsOver_of_forall hp _ fun x => ?_
    have hz : (familyOver q (C.ι ≫ v)).app (op ⦋1⦌) ((C : SSet.{u}).σ 0 x, h.app _ ι) =
        F.app _ ((C : SSet.{u}).σ 0 x, ι) := by
      rw [← hh]
      rfl
    rw [hz]
    by_cases hx : ((C : SSet.{u}).σ 0 x).1 ∈ A.obj (op ⦋1⦌)
    · rw [changedFamily_app_of_mem hx ι]
      exact isCoCartesianEdge_sectionValues s _
    · rw [changedFamily_app_of_notMem hx ι]
      exact (congrArg (IsCoCartesianEdge q) (Equiv.apply_symm_apply SSet.yonedaEquiv e)).mpr he
  obtain ⟨I⟩ := hinv
  let a : Edge (R.app _ s) (h.app _ (stdSimplex.obj₀Equiv.symm 1)) :=
    Edge.mk (h.app _ ι) ((δ_naturality_apply h 1 ι).symm.trans
      ((congrArg (h.app _) (hend 1)).trans h₁)) ((δ_naturality_apply h 0 ι).symm.trans
        (congrArg (h.app _) (hend 0)))
  obtain ⟨s', g, hg, hga⟩ := (isIsofibration_restriction hq C.ι rfl).2.2.2 s _ a ⟨I.ofEq rfl⟩
  have hs' : R.app _ s' = h.app _ (stdSimplex.obj₀Equiv.symm 1) := by
    rw [← g.tgt_eq, ← a.tgt_eq, ← hga]
    exact δ_naturality_apply R 0 g.edge
  have hv' : C.ι ≫ sectionValues s' = lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ F :=
    (sectionValues_restriction C.ι s').symm.trans ((congrArg sectionValues hs').trans (hval 1))
  have hs : ∀ {d : SimplexCategoryᵒᵖ} (x : (C : SSet.{u}).obj d), (sectionValues s').app d x.1 =
      (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ F).app d x := fun {d} x => by
    rw [← hv']
    rfl
  refine ⟨s', g, hg, SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_, ?_⟩
  · exact (hs ⟨x.1, Or.inl x.2⟩).trans (lift_const_changedFamily_app_of_mem x.2 _)
  · exact (hs ⟨w, Or.inr (Subcomplex.mem_ofSimplex_obj _)⟩).trans
      ((lift_const_changedFamily_app _ _).trans (he' 0))

end InfinityCat.MarkedPair
