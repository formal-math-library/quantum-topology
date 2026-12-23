import Canon.Other.Proofs.Lemmas.Algebra.MultilinearQuotient
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.FilledRelations
import Canon.Other.Proofs.LinkHomology.BarNatan.Undotted
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Multilinear.DFinsupp
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Filling an arc diagram with combinations of cobordisms

Filling extends multilinearly to combinations of cobordisms and passes to the quotients by any
local relations, where it respects stacking and the combinations without dots.
-/

namespace Canon.ArcCode

open BarNatan

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} (D : ArcCode k l) {S T U : ∀ i, Smoothing (k i)}
  {K : Type*} [CommRing K]

open scoped Classical in
/-- Filling, extended multilinearly to combinations of cobordisms. -/
noncomputable def fillLinear :
    MultilinearMap K (fun i => Cobordism (S i) (T i) →₀ K)
      (Cobordism (D.fillSmoothing S) (D.fillSmoothing T) →₀ K) :=
  (MultilinearMap.fromDFinsuppEquiv (fun i => Cobordism (S i) (T i)) K fun g =>
      MultilinearMap.mkPiRing K (Fin d) (Finsupp.single (D.fillCobordism g) 1)).compLinearMap
    fun _ => (finsuppLequivDFinsupp K).toLinearMap

theorem fillLinear_single (g : ∀ i, Cobordism (S i) (T i)) (a : Fin d → K) :
    D.fillLinear (fun i => Finsupp.single (g i) (a i)) =
      Finsupp.single (D.fillCobordism g) (∏ i, a i) := by
  classical
  simp [fillLinear, MultilinearMap.fromDFinsuppEquiv_single]

/-- A combination that lies among the relations in one hole fills to one among the relations. -/
theorem fillLinear_mem {R : Set (LocalPicture K)} {x : ∀ i, Cobordism (S i) (T i) →₀ K}
    {i : Fin d} (hx : x i ∈ localSubmodule R (S i) (T i)) :
    D.fillLinear x ∈ localSubmodule R (D.fillSmoothing S) (D.fillSmoothing T) := by
  classical
  rw [← Submodule.Quotient.mk_eq_zero]
  let F := (localSubmodule R (D.fillSmoothing S) (D.fillSmoothing T)).mkQ.compMultilinearMap
    (D.fillLinear (S := S) (T := T))
  suffices localSubmodule R (S i) (T i) ≤ LinearMap.ker (F.toLinearMap x i) by
    simpa [F] using this hx
  refine Submodule.span_le.2 ?_
  rintro _ ⟨r, hr, X, rfl⟩
  rcases isEmpty_or_nonempty (Cobordism (S i) (T i)) with he | ⟨⟨f₀⟩⟩
  · simp [Subsingleton.elim (glueLocal X r.2) 0]
  -- read the other holes multilinearly
  let L : ∀ j, (Cobordism (S j) (T j) →₀ K) →ₗ[K] Cobordism (S j) (T j) →₀ K :=
    Function.update (fun _ => LinearMap.id) i
      (Finsupp.lsum K fun _ => LinearMap.toSpanSingleton K _ (glueLocal X r.2))
  have key : F.compLinearMap L = 0 := by
    refine Module.Basis.ext_multilinear (fun _ => Finsupp.basisSingleOne) fun g => ?_
    obtain ⟨Y, hY⟩ := D.exists_fillCobordism_update_comp g i X
    have hfill : (D.fillLinear (S := S) (T := T) (K := K)).toLinearMap
        (fun j => Finsupp.single (g j) 1) i ∘ₗ
          Finsupp.lmapDomain K K (fun P => X.comp (Cobordism.sideBySide (Cobordism.id (T i)) P)) =
        Finsupp.lmapDomain K K
          fun P => Y.comp (Cobordism.sideBySide (Cobordism.id (D.fillSmoothing T)) P) := by
      refine Finsupp.lhom_ext fun P c => ?_
      simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
        MultilinearMap.toLinearMap_apply, ← hY]
      have : Function.update (fun j => Finsupp.single (g j) (1 : K)) i
          (Finsupp.single (X.comp (Cobordism.sideBySide (Cobordism.id (T i)) P)) c) = fun j =>
            Finsupp.single (Function.update g i
              (X.comp (Cobordism.sideBySide (Cobordism.id (T i)) P)) j)
              (Function.update (1 : Fin d → K) i c j) := by
        funext j
        rcases eq_or_ne j i with rfl | hj <;> simp [*]
      rw [this, fillLinear_single, Finset.prod_update_of_mem (Finset.mem_univ i)]
      simp
    have hL : (fun j => L j (Finsupp.single (g j) 1)) =
        Function.update (fun j => Finsupp.single (g j) 1) i (glueLocal X r.2) := by
      funext j
      rcases eq_or_ne j i with rfl | hj <;> simp [L, *]
    simp only [MultilinearMap.compLinearMap_apply, Finsupp.coe_basisSingleOne,
      zero_apply, hL]
    simp only [F, LinearMap.compMultilinearMap_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    convert glueLocal_mem hr Y using 1
    exact LinearMap.congr_fun hfill r.2
  have h := MultilinearMap.congr_fun key (Function.update x i (Finsupp.single f₀ 1))
  have hL : (fun j => L j (Function.update x i (Finsupp.single f₀ 1) j)) =
      Function.update x i (glueLocal X r.2) := by
    funext j
    rcases eq_or_ne j i with rfl | hj <;> simp [L, *]
  simpa [hL] using h

/-- Filling passed to classes modulo local relations. -/
noncomputable def fillLocal (R : Set (LocalPicture K)) :
    MultilinearMap K (fun i => LocalHom R (S i) (T i))
      (LocalHom R (D.fillSmoothing S) (D.fillSmoothing T)) :=
  ((localSubmodule R (D.fillSmoothing S) (D.fillSmoothing T)).mkQ.compMultilinearMap
      D.fillLinear).liftQ _ fun _ _ hx =>
    (Submodule.Quotient.mk_eq_zero _).2 (D.fillLinear_mem hx)

variable {R : Set (LocalPicture K)}

theorem fillLocal_mk (x : ∀ i, Cobordism (S i) (T i) →₀ K) :
    D.fillLocal R (fun i => Submodule.Quotient.mk (x i)) =
      Submodule.Quotient.mk (D.fillLinear x) :=
  MultilinearMap.liftQ_mk _ _ x

theorem fillLocal_localClass (g : ∀ i, Cobordism (S i) (T i)) :
    D.fillLocal R (fun i => localClass R (g i)) = localClass R (D.fillCobordism g) := by
  simp only [localClass]
  rw [fillLocal_mk, fillLinear_single, Finset.prod_const_one]

theorem fillLocal_id :
    D.fillLocal R (fun i => localClass R (Cobordism.id (S i))) =
      localClass R (Cobordism.id (D.fillSmoothing S)) := by
  rw [fillLocal_localClass, fillCobordism_id]

theorem fillLinear_compLinear (x : ∀ i, Cobordism (S i) (T i) →₀ K)
    (y : ∀ i, Cobordism (T i) (U i) →₀ K) :
    D.fillLinear (fun i => compLinear (x i) (y i)) =
      compLinear (D.fillLinear x) (D.fillLinear y) := by
  have h : (D.fillLinear (K := K)).compLinearMap (fun i => compLinear.flip (y i)) =
      (compLinear.flip (D.fillLinear y)).compMultilinearMap (D.fillLinear (S := S) (T := T)) := by
    refine Module.Basis.ext_multilinear (fun _ => Finsupp.basisSingleOne) fun f => ?_
    have h' : (D.fillLinear (K := K)).compLinearMap
        (fun i => compLinear (Finsupp.single (f i) 1)) =
        (compLinear (Finsupp.single (D.fillCobordism f) 1)).compMultilinearMap
          (D.fillLinear (S := T) (T := U)) := by
      refine Module.Basis.ext_multilinear (fun _ => Finsupp.basisSingleOne) fun g => ?_
      simp [fillLinear_single, fillCobordism_comp]
    simpa [fillLinear_single] using MultilinearMap.congr_fun h' y
  exact MultilinearMap.congr_fun h x

/-- Filling respects stacking of classes. -/
theorem fillLocal_localComp (x : ∀ i, LocalHom R (S i) (T i))
    (y : ∀ i, LocalHom R (T i) (U i)) :
    D.fillLocal R (fun i => localComp (x i) (y i)) =
      localComp (D.fillLocal R x) (D.fillLocal R y) := by
  obtain ⟨x, rfl⟩ : ∃ x', (fun i => Submodule.Quotient.mk (x' i)) = x :=
    ⟨fun i => (x i).out, funext fun i => Submodule.Quotient.mk_out _⟩
  obtain ⟨y, rfl⟩ : ∃ y', (fun i => Submodule.Quotient.mk (y' i)) = y :=
    ⟨fun i => (y i).out, funext fun i => Submodule.Quotient.mk_out _⟩
  simp only [fillLocal_mk, localComp, LinearMap.liftQ₂_mk, LinearMap.compr₂_apply,
    Submodule.mkQ_apply, fillLinear_compLinear]

theorem fillLocal_mem_undottedHom {x : ∀ i, LocalHom (localRelations K) (S i) (T i)}
    (hx : ∀ i, x i ∈ undottedHom K (S i) (T i)) :
    D.fillLocal (localRelations K) x ∈ undottedHom K (D.fillSmoothing S) (D.fillSmoothing T) := by
  refine MultilinearMap.mem_of_forall_mem_span (D.fillLocal (localRelations K))
    (s := fun i => localClass (localRelations K) '' {f : Cobordism (S i) (T i) | f.IsUndotted})
    (fun z hz => ?_) hx
  choose g hg hgz using hz
  obtain rfl : (fun i => localClass (localRelations K) (g i)) = z := funext hgz
  rw [fillLocal_localClass]
  exact localClass_mem_undottedHom (D.isUndotted_fillCobordism hg)

end Canon.ArcCode
