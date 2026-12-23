import Canon.Lemmas.LanglandsTheory.UnitAssociative.UnaryClasses

/-!
# Classes of homology with their degrees

The classes of a dg module, each with its degree, are one set.  A map of tuples has values on tuples
of such classes, which depend only on the classes at the inputs of a position.  The values along a
composite are the values of the values, with the sign of regrouping the inputs.

## Main definitions

* `SatakeTheory.DegreeClass M`: the classes with their degrees.
* `SatakeTheory.degreeValue`: the values of a map of tuples.

## Main results

* `SatakeTheory.degreeValue_comp`: composites.
* `SatakeTheory.degreeValue_of_fibre_eq`: positions with one input.
* `SatakeTheory.degreeValue_signs`: signs of the classes.
-/

noncomputable section

universe u v

open CategoryTheory DerivedGeometry DerivedGeometry.Koszul LanglandsTheory

namespace SatakeTheory

variable {k : Type u} [CommRing k]

/-- The classes of a dg module, with their degrees. -/
abbrev DegreeClass {R : CommDGAlgCat.{u} k} (M : DGModule R.obj) : Type u :=
  Σ n, M.homology n

namespace DegreeClass

variable {R : CommDGAlgCat.{u} k} {M : DGModule R.obj}

/-- The class of a cycle. -/
def mk {n : ℤ} (x : M.cycles n) : DegreeClass M :=
  ⟨n, QuotientAddGroup.mk x⟩

theorem exists_eq_mk (ξ : DegreeClass M) : ∃ (n : ℤ) (x : M.cycles n), ξ = mk x :=
  ⟨ξ.1, ξ.2.out, Sigma.ext rfl (heq_of_eq (QuotientAddGroup.out_eq' _).symm)⟩

/-- Homologous cycles of one degree have one class. -/
theorem mk_eq {m n : ℤ} (h : m = n) {x : M.cycles m} {y : M.cycles n}
    (hxy : x.1 - y.1 ∈ M.boundaries n) : mk x = mk y := by
  subst h
  refine Sigma.ext rfl (heq_of_eq (QuotientAddGroup.eq.2 (AddSubgroup.mem_addSubgroupOf.2 ?_)))
  have h := neg_mem hxy
  rwa [neg_sub, ← neg_add_eq_sub] at h

/-- A class with a sign. -/
def smul (s : ℤˣ) (ξ : DegreeClass M) : DegreeClass M :=
  ⟨ξ.1, (s : ℤ) • ξ.2⟩

theorem smul_one (ξ : DegreeClass M) : smul 1 ξ = ξ :=
  Sigma.ext rfl (heq_of_eq (one_smul ℤ _))

theorem smul_smul (s t : ℤˣ) (ξ : DegreeClass M) : smul s (smul t ξ) = smul (s * t) ξ :=
  Sigma.ext rfl (heq_of_eq ((_root_.smul_smul (s : ℤ) (t : ℤ) ξ.2).trans
    (congrArg (· • ξ.2) (Units.val_mul s t).symm)))

theorem smul_mk (s : ℤˣ) {n : ℤ} (x : M.cycles n) : smul s (mk x) = mk ((s : ℤ) • x) :=
  Sigma.ext rfl (heq_of_eq (QuotientAddGroup.mk_zsmul _ _ _).symm)

end DegreeClass

variable {A B C : ModuleTuple.{u} k} (G G' : A ⟶ B) (j : Fin B.index.card)

/-- **The value of a map of tuples on classes with degrees.** -/
def degreeValue (ξ : ∀ c, DegreeClass (A.obj c)) : DegreeClass (B.obj j) :=
  ⟨_, classValue G j fun c => (ξ c).2⟩

/-- On classes of cycles it is the class of the value. -/
theorem degreeValue_mk {e : Fin A.index.card → ℤ} (x : ∀ c, (A.obj c).cycles (e c)) :
    degreeValue G j (fun c => DegreeClass.mk (x c)) =
      DegreeClass.mk ⟨_, toFun_mem_cycles G j x⟩ :=
  Sigma.ext rfl (heq_of_eq (classValue_mk G j x))

/-- It only depends on the classes at the inputs of the position. -/
theorem degreeValue_congr {ξ ξ' : ∀ c, DegreeClass (A.obj c)}
    (h : ∀ c ∈ fibre G.indexHom j, ξ c = ξ' c) : degreeValue G j ξ = degreeValue G j ξ' := by
  have hd : ∑ c ∈ fibre G.indexHom j, (ξ c).1 = ∑ c ∈ fibre G.indexHom j, (ξ' c).1 :=
    Finset.sum_congr rfl fun c hc => congrArg Sigma.fst (h c hc)
  refine DegreeClass.mk_eq hd ((congrArg (· ∈ _) (sub_eq_zero.2 ?_)).mpr (zero_mem _))
  refine (G.maps j).congr' fun c hc => ?_
  exact congrArg
    (fun ζ : DegreeClass (A.obj c) => (⟨ζ.1, ζ.2.out.1, ζ.2.out.2.1⟩ : (A.obj c).Homog))
    (h c hc)

variable {G G'} in
/-- Maps that are homologous on cycles have the same values. -/
theorem degreeValue_eq_of_isHomologousOnCycles (h : IsHomologousOnCycles G G')
    (hi : G.indexHom = G'.indexHom) (ξ : ∀ c, DegreeClass (A.obj c)) :
    degreeValue G j ξ = degreeValue G' j ξ := by
  choose e x hx using fun c => (ξ c).exists_eq_mk
  obtain rfl := funext hx
  rw [degreeValue_mk, degreeValue_mk]
  exact DegreeClass.mk_eq (by rw [hi]) (h j x)

/-- **Along a composite it is the value of the values**, with the sign of regrouping. -/
theorem degreeValue_comp (F : B ⟶ C) (l : Fin C.index.card) (ξ : ∀ c, DegreeClass (A.obj c)) :
    degreeValue (G ≫ F) l ξ =
      DegreeClass.smul (crossing G.indexHom (fibre (G ≫ F).indexHom l) fun c => (ξ c).1).negOnePow
        (degreeValue F l fun i => degreeValue G i ξ) := by
  choose e x hx using fun c => (ξ c).exists_eq_mk
  obtain rfl := funext hx
  simp only [degreeValue_mk]
  refine Eq.trans ?_ (Sigma.ext rfl (heq_of_eq (QuotientAddGroup.mk_zsmul _ _ _)) :
    DegreeClass.mk ((_ : ℤ) • _) = _)
  refine DegreeClass.mk_eq ((isPreimage_fibre G.indexHom F.indexHom l).sum e).symm ?_
  exact (congrArg (· ∈ _) (sub_eq_zero.2 (classValue_comp G F l x))).mpr (zero_mem _)

/-- **At a position with one input** it is the map on homology of that input. -/
theorem degreeValue_of_fibre_eq {i : Fin A.index.card} (hi : fibre G.indexHom j = {i})
    (ξ : ∀ c, DegreeClass (A.obj c)) :
    degreeValue G j ξ = ⟨(ξ i).1, unaryClass G j hi _ (ξ i).2⟩ := by
  choose e x hx using fun c => (ξ c).exists_eq_mk
  obtain rfl := funext hx
  rw [degreeValue_mk]
  refine Eq.trans ?_ (congrArg (Sigma.mk (e i)) (unaryClass_mk_positionHom G hi (x i)).symm)
  refine DegreeClass.mk_eq (by rw [hi, Finset.sum_singleton]) ?_
  exact (congrArg (· ∈ _) (sub_eq_zero.2 (positionHom_spec G hi (cycleTuple x)))).mpr (zero_mem _)

/-- The identity keeps all classes. -/
theorem degreeValue_id (j : Fin A.index.card) (ξ : ∀ c, DegreeClass (A.obj c)) :
    degreeValue (𝟙 A) j ξ = ξ j := by
  obtain ⟨n, x, hx⟩ := (ξ j).exists_eq_mk
  rw [degreeValue_of_fibre_eq _ _ (ModuleTuple.fibre_id j), hx]
  exact (congrArg (Sigma.mk n) (unaryClass_mk_positionHom (𝟙 A) (ModuleTuple.fibre_id j) x)).trans
    (DegreeClass.mk_eq rfl ((congrArg (· ∈ _) (sub_eq_zero.2
      (ModuleTuple.unaryPart_id _ rfl _ x.1))).mpr (zero_mem _)))

/-- **Signs of the classes** come out of the value. -/
theorem degreeValue_signs (s : Fin A.index.card → ℤ) (ξ : ∀ c, DegreeClass (A.obj c)) :
    degreeValue G j (fun c => (ξ c).smul (s c).negOnePow) =
      (degreeValue G j ξ).smul (∑ c ∈ fibre G.indexHom j, s c).negOnePow := by
  choose e x hx using fun c => (ξ c).exists_eq_mk
  obtain rfl := funext hx
  simp only [DegreeClass.smul_mk, degreeValue_mk]
  refine DegreeClass.mk_eq rfl ((congrArg (· ∈ _) (sub_eq_zero.2 ?_)).mpr (zero_mem _))
  exact (G.maps j).map_signs s (cycleTuple x) _ fun c _ => ⟨rfl, rfl⟩

end SatakeTheory
