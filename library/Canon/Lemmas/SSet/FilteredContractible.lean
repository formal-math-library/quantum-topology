import Canon.AlgebraicTopology.HomotopyColimit.Cofinality
import Canon.Lemmas.HigherCat.KanReplacementFunctor
import Canon.Lemmas.SSet.CommaNerve
import Canon.Lemmas.SSet.ContractibleCompact
import Canon.Lemmas.SSet.ContractibleKan
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import Mathlib.CategoryTheory.Presentable.Finite

/-!
# Simplicial sets in which finite diagrams have cocones are weakly contractible

Let `K` be a simplicial set in which every map from a finite simplicial set is homotopic, by a
homotopy in `K`, to a constant map; a filtered quasi-category is one.  Then `K` is weakly
contractible.

Let `T` be the functorial Kan replacement by horns and let `R` be the colimit of `T A` over the
finite simplicial subsets `A` of `K`.  Horns and spheres are finite, so a map from one of them to
`R` factors through some `T A`; hence `R` is a Kan complex, and it is contractible, as the
inclusion of `A` is null homotopic in a larger finite simplicial subset.  A map `f : K ⟶ L` to a
Kan complex followed by the weak equivalence `L ⟶ T L` factors through `R`, so it is null
homotopic.

## Main result

* `SSet.isContractible_of_finite_eqvGen_homotopy`: chains of homotopies suffice.
* `SSet.isContractible_of_finite_nullhomotopic`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet

/-- A weak equivalence in the sense of homotopies of maps into Kan complexes is one in the sense
of chains of homotopies, which are single homotopies there. -/
theorem isWeakEquivalence_of_weakEquivalences {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : SSet.weakEquivalences f) : IsWeakEquivalence f := by
  intro L _
  have key : ∀ a b : X ⟶ L, Relation.EqvGen (fun a b => Nonempty (Homotopy a b)) a b →
      Nonempty (Homotopy a b) := by
    intro a b hab
    induction hab with
    | rel _ _ h => exact h
    | refl _ => exact ⟨RelativeMorphism.Homotopy.refl _⟩
    | symm _ _ _ ih => exact KanHomotopy.homotopy_symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact KanHomotopy.homotopy_trans ih₁ ih₂
  refine ⟨fun g => ?_, fun a b hab => .rel _ _ ((hf L inferInstance).2 _ _ (key _ _ hab))⟩
  obtain ⟨k, hk⟩ := (hf L inferInstance).1 g
  exact ⟨k, .rel _ _ hk⟩

namespace FilteredContractible

variable {K : SSet.{u}}

/-- The finite simplicial subsets of `K`, ordered by inclusion. -/
abbrev FiniteSub (K : SSet.{u}) : Type u := {A : K.Subcomplex // SSet.Finite (A : SSet.{u})}

instance finite_sub (A : FiniteSub K) : SSet.Finite (A.1 : SSet.{u}) := A.2

/-- Two finite simplicial subsets lie in a third. -/
theorem exists_le_le (A B : FiniteSub K) : ∃ C : FiniteSub K, A ≤ C ∧ B ≤ C := by
  refine ⟨⟨⨆ i : ULift.{u} Bool, cond i.down A.1 B.1, (finite_iSup_iff _).2 ?_⟩, ?_, ?_⟩
  · rintro ⟨_ | _⟩
    exacts [B.2, A.2]
  · exact le_iSup (fun i : ULift.{u} Bool => cond i.down A.1 B.1) ⟨true⟩
  · exact le_iSup (fun i : ULift.{u} Bool => cond i.down A.1 B.1) ⟨false⟩

/-- Every simplex lies in a finite simplicial subset. -/
theorem exists_mem {n : SimplexCategoryᵒᵖ} (x : K.obj n) : ∃ A : FiniteSub K, x ∈ A.1.obj n := by
  refine ⟨⟨Subcomplex.range (yonedaEquiv.symm x), inferInstance⟩, ?_⟩
  exact ⟨stdSimplex.objEquiv.symm (𝟙 _), yonedaEquiv_symm_app_id x⟩

instance : Nonempty (FiniteSub K) :=
  ⟨⟨⨆ i : PEmpty.{u + 1}, i.elim, (finite_iSup_iff _).2 fun i => i.elim⟩⟩

instance : IsDirectedOrder (FiniteSub K) := ⟨exists_le_le⟩

variable (K) in
/-- The diagram of the finite simplicial subsets of `K`. -/
noncomputable def diagram : FiniteSub K ⥤ SSet.{u} where
  obj A := A.1
  map f := Subcomplex.homOfLE (leOfHom f)

variable (T : SSet.{u} ⥤ SSet.{u}) (η : 𝟭 SSet.{u} ⟶ T)

variable (K) in
/-- The colimit of the replacements of the finite simplicial subsets of `K`. -/
noncomputable abbrev replacement : SSet.{u} := colimit (diagram K ⋙ T)

/-- A map from a finite simplicial set to the colimit factors through one replacement. -/
theorem exists_factor {S : SSet.{u}} [S.Finite] (s : S ⟶ replacement K T) :
    ∃ (A : FiniteSub K) (t : S ⟶ T.obj A.1), t ≫ colimit.ι (diagram K ⋙ T) A = s :=
  IsFinitelyPresentable.exists_hom_of_isColimit (colimit.isColimit _) s

/-- The colimit of Kan complexes indexed by the finite simplicial subsets is a Kan complex. -/
theorem kanComplex_replacement (hT : ∀ X, KanComplex (T.obj X)) :
    KanComplex (replacement K T) := by
  rw [KanComplex.iff]
  intro n i f hf
  obtain ⟨A, t, ht⟩ := exists_factor T hf.desc
  have := hT A.1
  obtain ⟨σ, hσ⟩ := KanComplex.hornFilling (S := T.obj A.1) t
  refine ⟨σ ≫ colimit.ι (diagram K ⋙ T) A, fun j hj => ?_⟩
  have e : Λ[n + 1, i].ι ≫ σ ≫ colimit.ι (diagram K ⋙ T) A = hf.desc :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hσ.symm).trans ht)
  rw [← horn.ι_ι i j hj, Category.assoc]
  exact (congrArg (horn.ι i j hj ≫ ·) e).trans (hf.ι_desc j hj)

/-- A simplex has the same image from all the finite simplicial subsets that contain it. -/
theorem leg_app_eq (A B : FiniteSub K) {k : SimplexCategoryᵒᵖ} (y : K.obj k) (hA : y ∈ A.1.obj k)
    (hB : y ∈ B.1.obj k) :
    (η.app _ ≫ colimit.ι (diagram K ⋙ T) A).app k ⟨y, hA⟩ =
      (η.app _ ≫ colimit.ι (diagram K ⋙ T) B).app k ⟨y, hB⟩ := by
  obtain ⟨C, hAC, hBC⟩ := exists_le_le A B
  have e : ∀ {A : FiniteSub K} (h : A ≤ C), η.app _ ≫ colimit.ι (diagram K ⋙ T) A =
      Subcomplex.homOfLE h ≫ η.app _ ≫ colimit.ι (diagram K ⋙ T) C := fun h => by
    rw [← colimit.w (diagram K ⋙ T) (homOfLE h)]
    exact (η.naturality_assoc _ _).symm
  rw [e hAC, e hBC]
  rfl

/-- The map of `K` into the colimit sends a simplex to its image in the replacement of a finite
simplicial subset that contains it. -/
noncomputable def toReplacement : K ⟶ replacement K T where
  app n := ↾fun x =>
    (η.app _ ≫ colimit.ι (diagram K ⋙ T) (exists_mem x).choose).app n
      ⟨x, (exists_mem x).choose_spec⟩
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact (leg_app_eq T η _ (exists_mem x).choose _ (exists_mem (K.map φ x)).choose_spec
      ((exists_mem x).choose.1.map φ (exists_mem x).choose_spec)).trans
      (NatTrans.naturality_apply (η.app _ ≫ colimit.ι (diagram K ⋙ T) (exists_mem x).choose) φ
        ⟨x, (exists_mem x).choose_spec⟩)

/-- On a finite simplicial subset the map into the colimit is the leg at it. -/
theorem ι_comp_toReplacement (A : FiniteSub K) :
    A.1.ι ≫ toReplacement T η = η.app _ ≫ colimit.ι (diagram K ⋙ T) A := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨x, hx⟩ => ?_
  exact leg_app_eq T η _ A x (exists_mem x).choose_spec hx

/-- Chains of homotopies are kept by composition. -/
theorem eqvGen_homotopy_postcomp {X Y Z : SSet.{u}} (e : Y ⟶ Z) {f g : X ⟶ Y}
    (h : Relation.EqvGen (fun a b : X ⟶ Y => Nonempty (Homotopy a b)) f g) :
    Relation.EqvGen (fun a b : X ⟶ Z => Nonempty (Homotopy a b)) (f ≫ e) (g ≫ e) := by
  induction h with
  | rel a b h =>
    obtain ⟨H⟩ := h
    exact .rel _ _ ⟨RelativeMorphism.Homotopy.mk (H.h ≫ e) (by rw [← Category.assoc, H.h₀]; rfl)
      (by rw [← Category.assoc, H.h₁]; rfl) (by ext k ⟨⟨x, hx⟩, _⟩; exact False.elim hx)⟩
  | refl a => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- The colimit is contractible: a sphere factors through some `T A`, and the inclusion of `A`
is joined to a constant map by homotopies. -/
theorem trivialFibrations_replacement
    (hK : ∀ (S : SSet.{u}) [S.Finite] (s : S ⟶ K), ∃ v : K _⦋0⦌,
      Relation.EqvGen (fun a b : S ⟶ K => Nonempty (Homotopy a b)) s (const v))
    (hT : ∀ X, KanComplex (T.obj X)) (hη : ∀ X, IsWeakEquivalence (η.app X)) :
    trivialFibrations (toUnit (replacement K T)) := by
  have := kanComplex_replacement (K := K) T hT
  rw [trivialFibrations_toUnit_iff_boundary]
  intro n s
  obtain ⟨A, t, rfl⟩ := exists_factor T s
  obtain ⟨v, hv⟩ := hK A.1 A.1.ι
  obtain ⟨g, hg'⟩ := (hη (Δ[0] : SSet.{u}) (replacement K T)).1
    (const ((toReplacement T η).app _ v))
  have hg : Relation.EqvGen (fun a b => Nonempty (Homotopy a b))
      (η.app A.1 ≫ colimit.ι (diagram K ⋙ T) A)
      (η.app A.1 ≫ T.map (stdSimplex.isTerminalObj₀.from (A.1 : SSet.{u})) ≫ g) := by
    have h₁ := eqvGen_homotopy_postcomp (toReplacement T η) hv
    rw [ι_comp_toReplacement, const_comp] at h₁
    refine .trans _ _ _ h₁ ?_
    have h₂ := eqvGen_homotopy_precomp (stdSimplex.isTerminalObj₀.from (A.1 : SSet.{u})) hg'
    rw [comp_const, ← Category.assoc] at h₂
    refine .trans _ _ _ (.symm _ _ h₂) ?_
    rw [show stdSimplex.isTerminalObj₀.from (A.1 : SSet.{u}) ≫ η.app (Δ[0] : SSet.{u}) =
      η.app A.1 ≫ T.map (stdSimplex.isTerminalObj₀.from (A.1 : SSet.{u})) from η.naturality _,
      Category.assoc]
    exact .refl _
  refine (exists_extension_iff_of_eqvGen_homotopy ∂Δ[n].ι
    (eqvGen_homotopy_precomp t ((hη A.1 _).2 _ _ hg))).2 ?_
  obtain ⟨τ, hτ⟩ : ∃ τ : Δ[n] ⟶ T.obj (Δ[0] : SSet.{u}),
      ∂Δ[n].ι ≫ τ = t ≫ T.map (stdSimplex.isTerminalObj₀.from (A.1 : SSet.{u})) := by
    have := hT (Δ[0] : SSet.{u})
    exact (trivialFibrations_toUnit_iff_boundary _).1
      (trivialFibrations_toUnit_of_isWeakEquivalence (by
        intro L _
        have e : η.app (Δ[0] : SSet.{u}) ≫ toUnit (T.obj (Δ[0] : SSet.{u})) =
            (Limits.IsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀
              isTerminalTensorUnit).hom := isTerminalTensorUnit.hom_ext _ _
        have h := isWeakEquivalence_of_isIso (Limits.IsTerminal.uniqueUpToIso
          (stdSimplex.isTerminalObj₀.{u}) isTerminalTensorUnit).hom L
        rw [← e] at h
        refine ⟨fun g => ?_, fun a b hab => h.2 _ _ ?_⟩
        · obtain ⟨k, hk⟩ := h.1 (η.app _ ≫ g)
          rw [Category.assoc] at hk
          exact ⟨k, (hη _ L).2 _ _ hk⟩
        · rw [Category.assoc, Category.assoc]
          exact eqvGen_homotopy_precomp (η.app _) hab)) n _
  exact ⟨τ ≫ g, by rw [reassoc_of% hτ]⟩


variable (K) in
/-- The comparison of the colimit with the replacement of `K`. -/
noncomputable def fromReplacement : replacement K T ⟶ T.obj K :=
  colimit.desc (diagram K ⋙ T)
    { pt := T.obj K
      ι :=
        { app := fun A => T.map A.1.ι
          naturality := fun A B f => by
            change T.map (Subcomplex.homOfLE (leOfHom f)) ≫ T.map B.1.ι = T.map A.1.ι ≫ 𝟙 _
            rw [← T.map_comp, Subcomplex.homOfLE_ι, Category.comp_id] } }

/-- Into the colimit and on to the replacement of `K` is the unit. -/
theorem toReplacement_fromReplacement :
    toReplacement T η ≫ fromReplacement K T = η.app K := by
  ext n x
  change (colimit.ι (diagram K ⋙ T) (exists_mem x).choose ≫ fromReplacement K T).app n
    ((η.app _).app n ⟨x, (exists_mem x).choose_spec⟩) = (η.app K).app n x
  rw [fromReplacement, colimit.ι_desc]
  exact congrArg (fun φ : ((exists_mem x).choose.1 : SSet.{u}) ⟶ T.obj K =>
    φ.app n ⟨x, (exists_mem x).choose_spec⟩) (η.naturality (exists_mem x).choose.1.ι).symm

end FilteredContractible

open FilteredContractible in
/-- A simplicial set in which every map from a finite simplicial set is joined by homotopies in it
to a constant map is weakly contractible. -/
theorem isContractible_of_finite_eqvGen_homotopy {K : SSet.{u}}
    (hK : ∀ (S : SSet.{u}) [S.Finite] (s : S ⟶ K), ∃ v : K _⦋0⦌,
      Relation.EqvGen (fun a b : S ⟶ K => Nonempty (Homotopy a b)) s (const v)) :
    IsContractible K := by
  obtain ⟨v, -⟩ := hK (⊥ : (Δ[0] : SSet.{u}).Subcomplex) (Subcomplex.isInitialBot.to K)
  intro L _
  refine ⟨fun f => ?_, fun a b hab => ?_⟩
  · obtain ⟨T, η, hT, hη⟩ := HigherCat.exists_functor_anodyneExtensions_kanComplex.{u}
    have hw : ∀ X, IsWeakEquivalence (η.app X) := fun X =>
      isWeakEquivalence_of_weakEquivalences
        (KanHomotopy.weakEquivalences_of_anodyneExtensions (hη X))
    have := kanComplex_replacement (K := K) T hT
    have hR := isWeakEquivalence_of_trivialFibrations
      (trivialFibrations_replacement T η hK hT hw)
    -- `f` followed by `L ⟶ T L` factors through the colimit
    have hf : f ≫ η.app L = toReplacement T η ≫ fromReplacement K T ≫ T.map f := by
      rw [← Category.assoc, toReplacement_fromReplacement]
      exact η.naturality f
    obtain ⟨r, hr⟩ := (hw L L).1 (𝟙 L)
    obtain ⟨k, hk⟩ := (hR L).1 (fromReplacement K T ≫ T.map f ≫ r)
    refine ⟨isTerminalTensorUnit.from _ ≫ k, ?_⟩
    have e := eqvGen_homotopy_precomp f hr
    rw [Category.comp_id, ← Category.assoc, hf, Category.assoc, Category.assoc] at e
    refine .trans _ _ _ ?_ e
    have e' := eqvGen_homotopy_precomp (toReplacement T η) hk
    rwa [← Category.assoc, isTerminalTensorUnit.hom_ext (toReplacement T η ≫ toUnit _)
      (stdSimplex.isTerminalObj₀.from K ≫ isTerminalTensorUnit.from _),
      Category.assoc] at e'
  · have h := eqvGen_homotopy_precomp (const v : Δ[0] ⟶ K) hab
    rwa [← Category.assoc, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext ((const v : Δ[0] ⟶ K) ≫ _) (𝟙 _),
      Category.id_comp, Category.id_comp] at h

/-- A simplicial set in which every map from a finite simplicial set is homotopic, by a homotopy
in it, to a constant map is weakly contractible. -/
theorem isContractible_of_finite_nullhomotopic {K : SSet.{u}}
    (hK : ∀ (S : SSet.{u}) [S.Finite] (s : S ⟶ K), ∃ (v : K _⦋0⦌) (H : S ⊗ Δ[1] ⟶ K),
      ι₀ ≫ H = s ∧ ι₁ ≫ H = const v) : IsContractible K := by
  refine isContractible_of_finite_eqvGen_homotopy fun S _ s => ?_
  obtain ⟨v, H, h₀, h₁⟩ := hK S s
  exact ⟨v, .rel _ _ ⟨RelativeMorphism.Homotopy.mk H h₀ h₁
    (by ext k ⟨⟨x, hx⟩, _⟩; exact False.elim hx)⟩⟩

end SSet
