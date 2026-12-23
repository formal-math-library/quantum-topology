import Canon.Lemmas.SatakeTheory.Existence.Duals.AddedProducts
import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.ObjectClasses
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.ColourObjects
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.MemberFunctors

/-!
# Joining a value after a sheaf is exact

In a family of sheaves on spaces over the operations let the points over the maps from a tuple to
its members be those over the members.  Then the universal arrows over these maps are equalities of
the sheaves at the colours, and transport of a pair to one colour is an exact functor of one of its
members.  So joining a value of a functor over one label after a sheaf is exact in the sheaf.

## Main results

* `SatakeTheory.pullbackClass_colourClass_of_isStronglyCocartesian`: sheaves along universal arrows.
* `SatakeTheory.exists_functor_first`: transport of pairs.
* `SatakeTheory.exists_functor_attachStep`: joining a value.
-/

universe u

open CategoryTheory Limits ZeroObject Simplicial SSet CartesianMonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsSpectral LanglandsTheory LanglandsStatement
  LanglandsStatement.FactorisationOperad

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {V : SSet.{u + 1}}
  {ω : V ⟶ nerve FactorisationOperation.{u + 1}} {a : V ⟶ animatedAlgebras k}
  {hV : leftFibrations (lift ω a)} [InnerFibration (sheafFamily.proj ω a)]
  (hq : IsCoCartesianFibration (sheafFamily.proj ω a)) {Y Z : FactorisationOperad.{u + 1}}

include hq

/-- **The sheaves at the end of a universal arrow**: where the points over an operator are those
over its outputs, the class at an output is the product of the classes at the inputs. -/
theorem pullbackClass_colourClass_of_isStronglyCocartesian {f : Y ⟶ Z}
    (M : ∀ c, OutputMaps (π := FactorisationOperad.toFinPtd.{u + 1}) hV f c)
    (hM : ∀ c, IsPointwiseEquivalence (M c).toOutput)
    {x : (fibre (sheafFamily.proj ω a) (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌}
    {y : (fibre (sheafFamily.proj ω a) (nerveEquiv.symm Z) : SSet.{u + 1}) _⦋0⦌}
    {φ : hoObj x.1 ⟶ hoObj y.1}
    (hφ : (indexFunctor (sheafFamily.proj ω a)).IsStronglyCocartesian f φ)
    (c : Fin Z.index.card) : pullbackClass (M c).toOutput (colourClass hV y c) =
      ∏ i, pullbackClass ((M c).toInput i) (colourClass hV x ((M c).input i)) := by
  choose d hd using fun c => (bijective_pullbackClass (hM c)).2
    (∏ i, pullbackClass ((M c).toInput i) (colourClass hV x ((M c).input i)))
  obtain ⟨y₀, hy₀⟩ := exists_colourClass hV d
  obtain ⟨φ₀, hφ₀⟩ := exists_isStronglyCocartesian_of_colourClass hV M hq hM (x := x) (y := y₀)
    fun c => (congrArg _ (hy₀ c)).trans (hd c)
  obtain ⟨e, he, -⟩ := Functor.exists_iso_of_isStronglyCocartesian
    (π := indexFunctor (sheafFamily.proj ω a)) (f := f) φ φ₀
  obtain ⟨i⟩ := (isFibreModel_fibreHo (p := sheafFamily.proj ω a) Z).nonempty_iso
    (x := hoObj y) (y := hoObj y₀) e he
  have h : colourClass hV y c = colourClass hV y₀ c :=
    sheafClass_eq_iff.2 ⟨(hoFunctor.map (colourSheaf hV Z c)).toFunctor.mapIso i⟩
  exact (congrArg _ (h.trans (hy₀ c))).trans (hd c)

/-- The sheaf at the only input of an output, as a functor of the sheaf over the output. -/
theorem exists_functor_input {d : FactorisationColour.{u + 1}} {f : Y ⟶ single d}
    (M : ∀ c, OutputMaps (π := FactorisationOperad.toFinPtd.{u + 1}) hV f c)
    (hM : ∀ c, IsPointwiseEquivalence (M c).toOutput) {i : Fin (M (0 : Fin 1)).card}
    (hi : ∀ j, j = i) (hM' : IsPointwiseEquivalence ((M (0 : Fin 1)).toInput i)) :
    ∃ E : StableHomotopy (isStableCategory_fibreQCat ω a (single d)) ⥤
        StableHomotopy (isStableCategory_qcoh (colourPrestack hV Y ((M (0 : Fin 1)).input i))),
      IsExactFunctor E ∧ ∀ {B N} {φ : (fibreHo (sheafFamily.proj ω a) Y).obj B ⟶
          (fibreHo (sheafFamily.proj ω a) (single d)).obj N},
        (indexFunctor (sheafFamily.proj ω a)).IsStronglyCocartesian f φ →
          Nonempty (E.obj N ≅ (colourSheafHo hV Y ((M (0 : Fin 1)).input i)).obj B) := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have hU := fun U : Prestack k => (isStableCategory_qcoh U).quasicategory
  obtain ⟨hP, hQ, E, h₁, h₂⟩ := isEquivalence_underlying_pullback_of_fibrewise _ hM'
  have hE := (isEquivalence_colourSheaf (ω := ω) (a := a) hV (Y := single d) (i := (0 : Fin 1))
    fun _ => Subsingleton.elim (α := Fin 1) _ _).comp
      ((isEquivalence_underlying_pullback_of_fibrewise _ (hM (0 : Fin 1))).comp
        ⟨hQ, hP, _, h₂.symm, h₁.symm⟩)
  have := hE.1
  refine ⟨StableHomotopy.map _ _ _, StableHomotopy.isExactFunctor_map.{u, u + 1}
    hE.preservesSmallColimits, fun {B N φ} hφ => ?_⟩
  have h := pullbackClass_colourClass_of_isStronglyCocartesian hq M hM
    (x := B.as.as) (y := N.as.as) hφ (0 : Fin 1)
  have h := h.trans (Fintype.prod_eq_single i fun j hj => absurd (hi j) hj)
  obtain ⟨g⟩ := sheafClass_eq_iff.1 (((pullbackClass_sheafClass _ _).symm.trans h).trans
    (pullbackClass_sheafClass _ _))
  obtain ⟨e⟩ := h₁.symm.nonempty_iso_hoFunctor
  exact ⟨(hoFunctor.map E).toFunctor.mapIso g ≪≫
    e.app (hoObj ((colourSheaf hV Y _).app _ B.as.as))⟩

omit [CharZero k] [InnerFibration (sheafFamily.proj ω a)] hq in
/-- The map to a member of a tuple has one input. -/
theorem exists_input_positionMap {b : Fin Y.index.card}
    (M : OutputMaps (π := FactorisationOperad.toFinPtd.{u + 1}) hV
      (SatakeTheory.positionMap Y b) (0 : Fin 1)) :
    ∃ i, (∀ j, j = i) ∧ M.input i = b := by
  have h (a : Fin Y.index.card) : a ∈ Set.range M.input ↔ a = b :=
    (M.mem_range a).symm.trans index_positionMap
  obtain ⟨i, hi⟩ := (h b).2 rfl
  exact ⟨i, fun j => M.strictMono.injective (((h _).1 ⟨j, rfl⟩).trans hi.symm), hi⟩

/-- **Transport to one colour as an exact functor of one member** of a pair. -/
theorem exists_functor_first {b₀ b₁ : Fin Y.index.card} (hb : ∀ b ≠ b₀, b = b₁)
    (M : ∀ b r, OutputMaps (π := FactorisationOperad.toFinPtd.{u + 1}) hV
      (SatakeTheory.positionMap Y b) r)
    (hM : ∀ b r, IsPointwiseEquivalence (M b r).toOutput)
    (hM' : ∀ b r i, IsPointwiseEquivalence ((M b r).toInput i)) {f : Y ⟶ Z}
    (L : ∀ r, OutputMaps (π := FactorisationOperad.toFinPtd.{u + 1}) hV f r)
    (hL : ∀ r, IsUniversallyLeftAdjointable (L r).toOutput) {c : Fin Z.index.card}
    (hc : ∀ c', c' = c) (hf : f.index b₀ = some c)
    {A : StableHomotopy (isStableCategory_fibreQCat ω a Y)}
    {T : StableHomotopy (isStableCategory_fibreQCat ω a (single (Y.colour b₁)))}
    {α : (fibreHo (sheafFamily.proj ω a) Y).obj A ⟶ (fibreHo (sheafFamily.proj ω a) _).obj T}
    (hα : (indexFunctor (sheafFamily.proj ω a)).IsStronglyCocartesian
      (SatakeTheory.positionMap Y b₁) α) :
    ∃ G : StableHomotopy (isStableCategory_fibreQCat ω a (single (Y.colour b₀))) ⥤
        StableHomotopy (isStableCategory_fibreQCat ω a Z), IsExactFunctor G ∧
      ∀ {B N J} {φ : (fibreHo (sheafFamily.proj ω a) Y).obj B ⟶
          (fibreHo (sheafFamily.proj ω a) _).obj N}
        {φ' : (fibreHo (sheafFamily.proj ω a) Y).obj B ⟶
          (fibreHo (sheafFamily.proj ω a) _).obj T}
        {ψ : (fibreHo (sheafFamily.proj ω a) Y).obj B ⟶
          (fibreHo (sheafFamily.proj ω a) Z).obj J},
        (indexFunctor (sheafFamily.proj ω a)).IsStronglyCocartesian
          (SatakeTheory.positionMap Y b₀) φ →
        (indexFunctor (sheafFamily.proj ω a)).IsStronglyCocartesian
          (SatakeTheory.positionMap Y b₁) φ' →
        (indexFunctor (sheafFamily.proj ω a)).IsStronglyCocartesian f ψ →
          Nonempty (J ≅ G.obj N) := by
  obtain ⟨i₀, hi₀, hb₀⟩ := exists_input_positionMap (M b₀ (0 : Fin 1))
  obtain ⟨i₁, hi₁, hb₁⟩ := exists_input_positionMap (M b₁ (0 : Fin 1))
  obtain ⟨E₀, hE₀, e₀⟩ := exists_functor_input hq (M b₀) (hM b₀) hi₀ (hM' b₀ _ _)
  obtain ⟨E₁, -, e₁⟩ := exists_functor_input hq (M b₁) (hM b₁) hi₁ (hM' b₁ _ _)
  obtain ⟨G, hG, -, g⟩ := exists_functor_colourSheaf hq L hL hc
    (i := (M b₀ (0 : Fin 1)).input i₀) ((congrArg f.index hb₀).trans hf) A
  refine ⟨E₀ ⋙ G, hE₀.comp hG, fun {B N J φ φ' ψ} hφ hφ' hψ => ?_⟩
  obtain ⟨h₀⟩ := e₀ hφ
  obtain ⟨h₁⟩ := e₁ hφ'
  obtain ⟨h₂⟩ := e₁ hα
  obtain ⟨h₃⟩ := g B fun j hj => by
    obtain rfl : j = (M b₁ (0 : Fin 1)).input i₁ := (hb j (hb₀ ▸ hj)).trans hb₁.symm
    exact ⟨h₁.symm ≪≫ h₂⟩
  have := (chosenTransport hq f).isStronglyCocartesian_arrowAt B
  obtain ⟨e, he, -⟩ := Functor.exists_iso_of_isStronglyCocartesian
    (π := indexFunctor (sheafFamily.proj ω a)) (f := f) ψ ((chosenTransport hq f).arrowAt B)
  obtain ⟨h₄⟩ := (isFibreModel_fibreHo (p := sheafFamily.proj ω a) Z).nonempty_iso e he
  exact ⟨h₄ ≪≫ h₃ ≪≫ G.mapIso h₀.symm⟩

/-- **Joining a value after a sheaf is exact** in the sheaf. -/
theorem exists_functor_attachStep {C : Type*} [Category* C] [MonoidalCategory C]
    {F : OneLabelFunctor C (indexFunctor (sheafFamily.proj ω a))} {hP : HasTuples _}
    {c : FactorisationColour.{u + 1}} (hc : c.isHecke = true) (j : c.Label)
    (M : ∀ b r, OutputMaps (π := FactorisationOperad.toFinPtd.{u + 1}) hV
      (SatakeTheory.positionMap (addStep (single c)) b) r)
    (hM : ∀ b r, IsPointwiseEquivalence (M b r).toOutput)
    (hM' : ∀ b r i, IsPointwiseEquivalence ((M b r).toInput i))
    (L : ∀ r, OutputMaps (π := FactorisationOperad.toFinPtd.{u + 1}) hV
      (attachStep hc j (Equiv.swap 0 1)) r)
    (hL : ∀ r, IsUniversallyLeftAdjointable (L r).toOutput) (W : C) :
    ∃ G : StableHomotopy (isStableCategory_fibreQCat ω a (single c)) ⥤
        StableHomotopy (isStableCategory_fibreQCat ω a (single c)), IsExactFunctor G ∧
      ∀ {N J : StableHomotopy (isStableCategory_fibreQCat ω a (single c))}
        (i : F.add hP ((fibreHo (sheafFamily.proj ω a) (single c)).obj N) W ⟶
          (fibreHo (sheafFamily.proj ω a) (single c)).obj J),
        (indexFunctor (sheafFamily.proj ω a)).IsStronglyCocartesian
          (attachStep hc j (Equiv.swap 0 1)) i → Nonempty (J ≅ G.obj N) := by
  have h₀ : forgetStep (single c) =
      SatakeTheory.positionMap (addStep (single c)) (keptStep (single c) (0 : Fin 1)) :=
    (Category.comp_id _).symm.trans ((congrArg (forgetStep (single c) ≫ ·)
      (positionMap_single c)).symm.trans (forgetStep_positionMap (single c) (0 : Fin 1)))
  have key {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z} {x y} {B T} (φ : x ⟶ y)
      (hφ : (indexFunctor (sheafFamily.proj ω a)).IsStronglyCocartesian f φ)
      (hx : x = (fibreHo (sheafFamily.proj ω a) Y).obj B)
      (hy : y = (fibreHo (sheafFamily.proj ω a) Z).obj T) :
      ∃ φ : (fibreHo (sheafFamily.proj ω a) Y).obj B ⟶ (fibreHo (sheafFamily.proj ω a) Z).obj T,
        (indexFunctor (sheafFamily.proj ω a)).IsStronglyCocartesian f φ := by
    subst hx hy
    exact ⟨φ, hφ⟩
  have hX (Z) := isFibreModel_fibreHo (p := sheafFamily.proj ω a) Z
  have hN (N : StableHomotopy (isStableCategory_fibreQCat ω a (single c))) :
      (indexFunctor (sheafFamily.proj ω a)).obj
        ((fibreHo (sheafFamily.proj ω a) (single c)).obj N) = single c :=
    have := (hX (single c)).isHomLift (𝟙 N)
    IsHomLift.domain_eq _ (𝟙 (single c)) ((fibreHo (sheafFamily.proj ω a) (single c)).map (𝟙 N))
  obtain ⟨T, hT⟩ := (hX _).exists_obj_eq (F.toFunctor.obj W) (F.obj_toFunctor W)
  choose B hB using fun N => (hX _).exists_obj_eq _ (F.obj_add hP (hN N) W)
  obtain ⟨α, hα⟩ := key _ (F.isStronglyCocartesian_added hP (hN 0)) (hB 0) hT
  obtain ⟨G, hG, g⟩ := exists_functor_first hq (b₀ := keptStep (single c) (0 : Fin 1))
    (b₁ := newStep (single c)) (Fin.cases (fun _ => rfl) fun x hx => absurd (by
      rw [Subsingleton.elim (α := Fin 1) x 0]) hx) M hM hM' L hL
    (c := (0 : Fin 1)) (fun _ => Subsingleton.elim (α := Fin 1) _ _) rfl hα
  refine ⟨G, hG, fun {N J} i hi => ?_⟩
  obtain ⟨φ, hφ⟩ := key _ (h₀ ▸ F.isStronglyCocartesian_base hP (hN N)) (hB N) rfl
  obtain ⟨φ', hφ'⟩ := key _ (F.isStronglyCocartesian_added hP (hN N)) (hB N) hT
  obtain ⟨ψ, hψ⟩ := key _ hi (hB N) rfl
  exact g hφ hφ' hψ

end SatakeTheory

end
