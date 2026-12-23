import Canon.Other.Proofs.Lemmas.Category.Karoubi.Linear
import Canon.Other.Proofs.Lemmas.Category.Mat.Linear
import Mathlib.CategoryTheory.Idempotents.FunctorExtension
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Retract
import Mathlib.CategoryTheory.Simple

/-!
# Recognising an idempotent completion of an additive envelope

A fully faithful linear functor into an idempotent complete category with finite biproducts, whose
finite sums of values have every object as a retract, extends to an equivalence from the idempotent
completion of the category of matrices. The extension of a functor to matrices is built here for
arbitrary universes.

## Main statements

* `Canon.exists_karoubiMat_equivalence`: the equivalence, linear and compatible with the inclusion.
* `Canon.equivalence_simple_correspondence`: an equivalence gives a bijection of classes of simple
  objects.
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits

namespace Canon

variable {D Z : Type*} [Category* D] [Preadditive D] [Category* Z] [Preadditive Z]
  [HasFiniteBiproducts Z] (F : D ⥤ Z) [F.Additive]

/-- The extension of an additive functor to matrices, by biproducts of values. -/
def matExtension : Mat_ D ⥤ Z where
  obj M := ⨁ fun i => F.obj (M.X i)
  map f := biproduct.matrix fun i j => F.map (f i j)
  map_id M := by
    classical
    ext i j
    by_cases h : j = i
    · subst h; simp
    · simp [h, biproduct.ι_π_ne _ h]
  map_comp f g := by
    ext i j
    simp [Mat_.comp_apply, biproduct.lift_desc]

/-- Matrices between biproducts add entry by entry. -/
theorem biproduct_matrix_add {ι κ : Type} [Fintype ι] [Fintype κ] {f : ι → Z} {g : κ → Z}
    (a b : ∀ i j, f i ⟶ g j) :
    biproduct.matrix (fun i j => a i j + b i j) = biproduct.matrix a + biproduct.matrix b := by
  ext i j
  simp [Preadditive.add_comp, Preadditive.comp_add]

instance : (matExtension F).Additive where
  map_add {M N f g} := by
    show biproduct.matrix (fun i j => F.map (f i j + g i j)) =
      biproduct.matrix (fun i j => F.map (f i j)) + biproduct.matrix fun i j => F.map (g i j)
    simp only [F.map_add, biproduct_matrix_add]

instance [F.Faithful] : (matExtension F).Faithful where
  map_injective {M N f g} h := Mat_.hom_ext _ _ fun i j => F.map_injective <| by
    have := congrArg (fun m : (⨁ fun i => F.obj (M.X i)) ⟶ ⨁ fun j => F.obj (N.X j) =>
      biproduct.ι _ i ≫ m ≫ biproduct.π _ j) h
    simpa [matExtension] using this

instance [F.Full] : (matExtension F).Full where
  map_surjective {M N} m := ⟨fun i j => F.preimage (biproduct.ι (fun i => F.obj (M.X i)) i ≫ m ≫
      biproduct.π (fun j => F.obj (N.X j)) j), by
    refine biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => ?_
    simp only [matExtension, Functor.map_preimage]
    rw [biproduct.ι_matrix, biproduct.lift_π]
    exact (Category.assoc _ _ _).symm⟩

/-- On matrices of size one the extension is the functor. -/
def embeddingMatExtensionIso : Mat_.embedding D ⋙ matExtension F ≅ F :=
  NatIso.ofComponents (fun X =>
    { hom := biproduct.desc fun _ => 𝟙 (F.obj X)
      inv := biproduct.lift fun _ => 𝟙 (F.obj X)
      hom_inv_id := by
        refine biproduct.hom_ext' _ _ fun ⟨⟩ => biproduct.hom_ext _ _ fun ⟨⟩ => ?_
        show (biproduct.ι (fun _ : PUnit => F.obj X) PUnit.unit ≫
            (biproduct.desc fun _ => 𝟙 (F.obj X)) ≫ biproduct.lift fun _ => 𝟙 (F.obj X)) ≫
              biproduct.π (fun _ : PUnit => F.obj X) PUnit.unit =
          (biproduct.ι (fun _ : PUnit => F.obj X) PUnit.unit ≫ 𝟙 _) ≫
              biproduct.π (fun _ : PUnit => F.obj X) PUnit.unit
        simp
      inv_hom_id := by
        refine biproduct.lift_desc.trans ?_
        exact (Fintype.sum_subsingleton (ι := PUnit) _ PUnit.unit).trans (Category.id_comp _) })
    fun {X Y} f => by
      refine biproduct.hom_ext' _ _ fun ⟨⟩ => ?_
      show biproduct.ι (fun _ : PUnit => F.obj X) PUnit.unit ≫
          biproduct.matrix (fun (_ : PUnit) (_ : PUnit) => F.map f) ≫
            biproduct.desc (fun _ => 𝟙 (F.obj Y)) =
        biproduct.ι (fun _ : PUnit => F.obj X) PUnit.unit ≫
          biproduct.desc (fun _ => 𝟙 (F.obj X)) ≫ F.map f
      simp [biproduct.lift_desc]

attribute [local instance] karoubiLinear Mat_.linear

variable (k : Type*) [Semiring k] [Linear k D] [Linear k Z]

/-- Extending a linear functor to matrices keeps it linear. -/
theorem matExtension_linear [F.Linear k] : (matExtension F).Linear k where
  map_smul {M N} f r := by
    show biproduct.matrix (fun i j => F.map (r • f i j)) =
      r • biproduct.matrix fun i j => F.map (f i j)
    ext i j
    simp [Linear.smul_comp, Linear.comp_smul]

/-- A fully faithful linear functor into an idempotent complete category with finite biproducts,
whose finite sums of values have every object as a retract, extends to a linear equivalence from
the idempotent completion of the category of matrices. -/
theorem exists_karoubiMat_equivalence [F.Full] [F.Faithful] [F.Linear k] [IsIdempotentComplete Z]
    (h : ∀ Y : Z, ∃ M : Mat_ D, Nonempty (Retract Y (⨁ fun i => F.obj (M.X i)))) :
    ∃ E : Karoubi (Mat_ D) ≌ Z, (E.functor.Additive ∧ E.functor.Linear k) ∧
      Nonempty ((Mat_.embedding D ⋙ toKaroubi _) ⋙ E.functor ≅ F) := by
  let G : Karoubi (Mat_ D) ⥤ Karoubi Z := (functorExtension₂ _ _).obj (matExtension F)
  have : G.Additive := ⟨fun {P Q f g} => Karoubi.hom_ext _ _ (matExtension F).map_add⟩
  have := matExtension_linear F k
  have : G.Linear k := ⟨fun {P Q} f r => Karoubi.hom_ext _ _ ((matExtension F).map_smul r f.f)⟩
  have : G.Faithful := ⟨fun {P Q f g} h =>
    Karoubi.hom_ext _ _ ((matExtension F).map_injective (congrArg Karoubi.Hom.f h))⟩
  have : G.Full := ⟨fun {P Q} m => by
    obtain ⟨g, hg⟩ := (matExtension F).map_surjective (X := P.X) (Y := Q.X) m.f
    refine ⟨⟨g, (matExtension F).map_injective ?_⟩, Karoubi.hom_ext _ _ hg⟩
    simp only [Functor.map_comp, hg]
    exact m.comm⟩
  have : G.EssSurj := ⟨fun Q => by
    obtain ⟨Y, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := toKaroubi Z) Q
    obtain ⟨M, ⟨ρ₀⟩⟩ := h Y
    let ρ : Retract Y ((matExtension F).obj M) := ρ₀
    obtain ⟨q, hq⟩ := (matExtension F).map_surjective (X := M) (Y := M) (ρ.r ≫ ρ.i)
    have hq' : q ≫ q = q := (matExtension F).map_injective <| by
      rw [Functor.map_comp, hq, Category.assoc, ρ.retract_assoc]
    refine ⟨⟨M, q, hq'⟩, ⟨?_ ≪≫ e⟩⟩
    exact
      { hom := ⟨ρ.r, by
          show (matExtension F).map q ≫ ρ.r ≫ 𝟙 Y = ρ.r
          simp [hq]⟩
        inv := ⟨ρ.i, by
          show 𝟙 Y ≫ ρ.i ≫ (matExtension F).map q = ρ.i
          simp [hq]⟩
        hom_inv_id := Karoubi.hom_ext _ _ hq.symm
        inv_hom_id := Karoubi.hom_ext _ _ ρ.retract }⟩
  have : G.IsEquivalence := { }
  let T : Z ≌ Karoubi Z := toKaroubiEquivalence Z
  have : T.functor.Additive := inferInstanceAs (toKaroubi Z).Additive
  have : T.functor.Linear k := ⟨fun f r => rfl⟩
  have : T.inverse.Additive := T.inverse_additive
  refine ⟨G.asEquivalence.trans T.symm, ⟨?_, ?_⟩, ⟨?_⟩⟩
  · exact inferInstanceAs (G ⋙ T.inverse).Additive
  · exact inferInstanceAs ((G ⋙ T.inverse).Linear k)
  · let γ : (Mat_.embedding D ⋙ toKaroubi _) ⋙ G ≅ F ⋙ toKaroubi Z :=
      NatIso.ofComponents (fun X =>
        { hom := ⟨(embeddingMatExtensionIso F).hom.app X, by
            show (matExtension F).map (𝟙 _) ≫ _ ≫ 𝟙 _ = _
            rw [(matExtension F).map_id]
            exact (Category.id_comp _).trans (Category.comp_id _)⟩
          inv := ⟨(embeddingMatExtensionIso F).inv.app X, by
            show 𝟙 _ ≫ _ ≫ (matExtension F).map (𝟙 _) = _
            rw [(matExtension F).map_id]
            exact (Category.id_comp _).trans (Category.comp_id _)⟩
          hom_inv_id := Karoubi.hom_ext _ _
            (((embeddingMatExtensionIso F).hom_inv_id_app X).trans ((matExtension F).map_id _).symm)
          inv_hom_id := Karoubi.hom_ext _ _ ((embeddingMatExtensionIso F).inv_hom_id_app X) })
        fun f => Karoubi.hom_ext _ _ ((embeddingMatExtensionIso F).hom.naturality f)
    exact Functor.isoWhiskerRight γ T.inverse ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft F T.unitIso.symm ≪≫ F.rightUnitor

omit [Preadditive D] [Preadditive Z] [HasFiniteBiproducts Z] in
/-- An equivalence gives a bijection between the isomorphism classes of simple objects. -/
theorem equivalence_simple_correspondence [HasZeroMorphisms D] [HasZeroMorphisms Z] (E : D ≌ Z) :
    (∀ P, Simple (E.functor.obj P) ↔ Simple P) ∧
    (∀ P Q, Simple P → Simple Q →
      Nonempty (E.functor.obj P ≅ E.functor.obj Q) → Nonempty (P ≅ Q)) ∧
    (∀ Y, Simple Y → ∃ P, Simple P ∧ Nonempty (E.functor.obj P ≅ Y)) := by
  refine ⟨fun P => simple_obj_iff E.functor P, fun P Q _ _ ⟨e⟩ => ⟨E.functor.preimageIso e⟩,
    fun Y hY => ⟨E.inverse.obj Y, ?_, ⟨E.counitIso.app Y⟩⟩⟩
  have : Simple ((𝟭 Z).obj Y) := hY
  exact (simple_obj_iff E.functor _).1 (Simple.of_iso (E.counitIso.app Y))

end Canon
