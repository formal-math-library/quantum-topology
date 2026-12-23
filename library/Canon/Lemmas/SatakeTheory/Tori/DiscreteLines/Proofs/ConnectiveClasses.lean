import Canon.Lemmas.DerivedGeometry.BaseChange.Proofs.AffinePushforwardHomology
import Canon.Lemmas.DerivedGeometry.SchemeLineBundles.Proofs.Correspondence
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.Seesaw
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.ClassTensor
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.DeterminedAt

/-!
# Connective classes of sheaves

The classes of connective sheaves are closed under products and pullback, and tensoring with one
keeps connective sheaves connective.  So do affine pushforwards.

## Main definitions and results

* `SatakeTheory.Tori.connectiveClasses Y`: the submonoid of these classes, with
  `SatakeTheory.Tori.pullbackClass_mem_connectiveClasses`;
* `SatakeTheory.Tori.connectiveHo_tensorClass`: tensor products;
* `SatakeTheory.Tori.connectiveHo_of_couniversal`: affine pushforwards.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat InfinityCat.Operators DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] {X Y : Prestack k}

/-- The structure sheaf is connective. -/
theorem connectiveHo_unitSheaf (Y : Prestack k) : connectiveHo Y (unitSheaf Y) :=
  (isLineBundle_structureSheaf Y).1

/-- The classes of connective sheaves. -/
def connectiveClasses (Y : Prestack k) : Submonoid (SheafClasses Y) where
  carrier := {c | ∃ K, IsConnectiveSheaf Y K ∧ sheafClass K = c}
  one_mem' := ⟨structureSheaf Y, (isLineBundle_structureSheaf Y).1, sheafClass_structureSheaf Y⟩
  mul_mem' := by
    rintro _ _ ⟨K, hK, rfl⟩ ⟨L, hL, rfl⟩
    obtain ⟨T, hT⟩ := exists_sheafClass_eq (sheafClass K * sheafClass L)
    exact ⟨T, isConnectiveSheaf_of_iso_tensor _ hK hL (sheafClass_eq_mul_iff.1 hT).some, hT⟩

/-- Connective classes pull back to connective classes. -/
theorem pullbackClass_mem_connectiveClasses (f : X ⟶ Y) {c : SheafClasses Y}
    (hc : c ∈ connectiveClasses Y) : pullbackClass f c ∈ connectiveClasses X := by
  obtain ⟨K, hK, rfl⟩ := hc
  exact ⟨_, connectiveHo_pullback f (M := hoObj K) hK, (pullbackClass_sheafClass f K).symm⟩

/-- **Tensoring with a connective class** keeps connective sheaves connective. -/
theorem connectiveHo_tensorClass {c : SheafClasses Y} (hc : c ∈ connectiveClasses Y)
    {N : qcohHo.obj (op Y)} (hN : connectiveHo Y N) : connectiveHo Y ((tensorClass c).obj N) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨K, hK, rfl⟩ := hc
  obtain ⟨T, hT⟩ := exists_tensorProduct (qcohMonoidal hq Y)
  obtain ⟨i⟩ := nonempty_twist_iso_tensorClass hq hT K
  refine (connectiveHo Y).prop_of_iso (i.app N) ?_
  let x : (QCoh Y : SSet.{u + 1}) _⦋0⦌ := N.as.as
  obtain ⟨j⟩ := nonempty_tensor_objColour_iso (C := qcohMonoidal hq Y) hT (𝟙 _) (const K) x
  exact isConnectiveSheaf_of_iso_tensor (isSymmetricMonoidal_qcoh Y) hN
    ((congrArg (IsConnectiveSheaf Y) (const_app_zero K x)).mpr hK) j.symm

/-- The source of a couniversal arrow is a retract of the value of a right adjoint. -/
theorem nonempty_retract_of_couniversal {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D}
    {R : D ⥤ C} (A : F ⊣ R) {E : C} {M : D} {a : F.obj E ⟶ M}
    (ha : ∀ N, Function.Bijective fun f : N ⟶ E => F.map f ≫ a) :
    Nonempty (Retract E (R.obj M)) := by
  obtain ⟨r, hr⟩ := (ha (R.obj M)).2 (A.counit.app M)
  exact ⟨A.homEquiv _ _ a, r, (ha E).1 (by
    simp [show F.map r ≫ a = _ from hr, ← Adjunction.homEquiv_counit])⟩

/-- **Affine pushforwards** of connective sheaves are connective. -/
theorem connectiveHo_of_couniversal {j : X ⟶ Y} (hj : leftFibrations (dgPointsMap j))
    (haff : IsAffineMorphism (dgPointsMap j)) {E : qcohHo.obj (op Y)} {M : qcohHo.obj (op X)}
    {a : (sheafPullback j).obj E ⟶ M}
    (ha : ∀ N, Function.Bijective fun f : N ⟶ E => (sheafPullback j).map f ≫ a)
    (hM : connectiveHo X M) : connectiveHo Y E := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_dgPoints Y
  have hq : IsCoCartesianFibration (moduleOneProj k) :=
    (isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj
  obtain ⟨G, adj, -, -, -, hval⟩ := exists_affinePushforward j hj haff
    (isStableCategory_qcoh Y).quasicategory (isStableCategory_qcoh X).quasicategory
  obtain ⟨r⟩ := nonempty_retract_of_couniversal (F := sheafPullback j)
    adj.homotopyCategoryAdjunction ha
  refine (connectiveHo Y).prop_of_retract r fun y c n hn => ?_
  obtain ⟨w, hw⟩ :=
    (exists_isStronglyInitial_pointFibreProduct_iff (dgPointsMap j) y).1 (haff y)
  exact (forall_homologyVanishes_affinePushforward_iff hq (hval hq y w hw) M.as.as n).2
    (fun a => hM _ a n hn) c

end SatakeTheory.Tori

end
