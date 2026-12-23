import Canon.Lemmas.StableMappingClass.RationalLoop.FreeChains
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd

/-!
# Classes of finite subcomplexes

Every rational homology class of a simplicial set comes from a finite subcomplex, and a class of a
finite one that dies under a map dies in a finite subcomplex of the target.

## Main results

* `StableMappingClass.RationalLoop.exists_finite_mapH_eq`: every class has a finite support.
* `StableMappingClass.RationalLoop.exists_finite_mapH_lift_eq_zero`: so has its death.
-/

open CategoryTheory Limits AlgebraicTopology Opposite Simplicial

noncomputable section

namespace StableMappingClass.RationalLoop

variable {M M' N : SMod}

/-- A class with a representing chain in the image of an injective map is in the image on
homology; the chain depends on the class alone. -/
theorem exists_chain (n : ℕ) (c : homol M n) : ∃ z : M.obj (op ⦋n⦌),
    ∀ {M' : SMod} (f : M' ⟶ M), (∀ p, Function.Injective (f.app (op ⦋p⦌))) →
      z ∈ Set.range (f.app (op ⦋n⦌)).hom → ∃ c', homolMap f n c' = c := by
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective ((chains M).homologyπ n)).1 inferInstance c
  refine ⟨((chains M).iCycles n).hom y, fun {M'} f hf ⟨z', hz'⟩ => ?_⟩
  let F := (alternatingFaceMapComplex _).map f
  let k : ModuleCat.of ℚ ℚ ⟶ (chains M').X n := ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ z')
  have hk : k ≫ (chains M').d n ((ComplexShape.down ℕ).next n) = 0 := by
    have : Mono (F.f ((ComplexShape.down ℕ).next n)) :=
      (ModuleCat.mono_iff_injective _).2 (hf _)
    rw [← cancel_mono (F.f ((ComplexShape.down ℕ).next n)), Category.assoc, ← F.comm, zero_comp]
    ext
    refine (congrArg ((chains M).d n _).hom ?_).trans
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((chains M).iCycles_d n _)) y)
    exact (congrArg (F.f n).hom (one_smul ℚ z')).trans hz'
  refine ⟨((chains M').homologyπ n).hom (((chains M').liftCycles k _ rfl hk).hom (1 : ℚ)), ?_⟩
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (HomologicalComplex.homologyπ_naturality F n)) _).trans ?_
  refine congrArg ((chains M).homologyπ n).hom ?_
  apply (ModuleCat.mono_iff_injective ((chains M).iCycles n)).1 inferInstance
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (HomologicalComplex.cyclesMap_i F n)) _).trans ?_
  refine (congrArg (F.f n).hom ?_).trans hz'
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((chains M').liftCycles_i k _ rfl hk)) (1 : ℚ)).trans (one_smul ℚ z')

/-- A class killed by a map is killed by a map through which it factors injectively, as soon as
that reaches a bounding chain; the chain depends on the class and the map alone. -/
theorem exists_bounding_chain (n : ℕ) (c : homol N n) (g : N ⟶ M) (hc : homolMap g n c = 0) :
    ∃ w : M.obj (op ⦋n + 1⦌), ∀ {M' : SMod} (f : M' ⟶ M) (g' : N ⟶ M'), g' ≫ f = g →
      (∀ p, Function.Injective (f.app (op ⦋p⦌))) → w ∈ Set.range (f.app (op ⦋n + 1⦌)).hom →
        homolMap g' n c = 0 := by
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective ((chains N).homologyπ n)).1 inferInstance c
  let G := (alternatingFaceMapComplex _).map g
  have h0 : ((chains M).homologyπ n).hom ((HomologicalComplex.cyclesMap G n).hom y) = 0 :=
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (HomologicalComplex.homologyπ_naturality G n)) y).symm.trans hc
  obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (ShortComplex.exact_of_g_is_cokernel
      (ShortComplex.mk _ _ ((chains M).toCycles_comp_homologyπ (n + 1) n))
      ((chains M).homologyIsCokernel (n + 1) n (by simp))) _ h0
  refine ⟨w, fun {M'} f g' e hf ⟨w', hw'⟩ => ?_⟩
  let F := (alternatingFaceMapComplex _).map f
  let G' := (alternatingFaceMapComplex _).map g'
  refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (HomologicalComplex.homologyπ_naturality G' n)) y).trans ?_
  refine Eq.trans (congrArg ((chains M').homologyπ n).hom ?_)
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((chains M').toCycles_comp_homologyπ (n + 1) n)) w')
  apply (ModuleCat.mono_iff_injective ((chains M').iCycles n)).1 inferInstance
  refine ((LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (HomologicalComplex.cyclesMap_i G' n)) y).trans ?_).trans
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((chains M').toCycles_i (n + 1) n)) w').symm
  apply hf n
  refine Eq.trans ?_ (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (F.comm (n + 1) n)) w')
  refine Eq.trans ?_ (congrArg ((chains M).d (n + 1) n).hom hw').symm
  refine Eq.trans ?_ (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((chains M).toCycles_i (n + 1) n)) w)
  refine Eq.trans ?_ (congrArg ((chains M).iCycles n).hom hw).symm
  refine Eq.trans ?_ (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (HomologicalComplex.cyclesMap_i G n)) y).symm
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (NatTrans.congr_app e (op ⦋n⦌))) _

variable {L X Y : SSet.{0}}

/-- The free vector space of an injective map is injective. -/
theorem freeS_map_injective (f : X ⟶ Y) [Mono f] (p : ℕ) :
    Function.Injective ((freeS.map f).app (op ⦋p⦌)) :=
  Finsupp.mapDomain_injective ((mono_iff_injective _).1 inferInstance)

/-- A union of two finite subcomplexes is finite. -/
theorem finite_sup (A B : X.Subcomplex) [SSet.Finite A] [SSet.Finite B] :
    SSet.Finite (A ⊔ B : X.Subcomplex) := by
  rw [show A ⊔ B = ⨆ t : Bool, cond t A B from sup_eq_iSup A B]
  exact (SSet.finite_iSup_iff _).2 fun t => by cases t <;> assumption

/-- A union of two subcomplexes of bounded dimension has bounded dimension. -/
theorem hasDimensionLT_sup (A B : X.Subcomplex) (d : ℕ) [(A : SSet.{0}).HasDimensionLT d]
    [(B : SSet.{0}).HasDimensionLT d] :
    ((A ⊔ B : X.Subcomplex) : SSet.{0}).HasDimensionLT d := by
  rw [show A ⊔ B = ⨆ t : Bool, cond t A B from sup_eq_iSup A B]
  exact (SSet.hasDimensionLT_iSup_iff _ d).2 fun t => by cases t <;> assumption

/-- Every chain is supported on a finite subcomplex of at most its dimension. -/
theorem exists_finite_mem_range {n : ℕ} (u : (freeS.obj X).obj (op ⦋n⦌)) :
    ∃ A : X.Subcomplex, SSet.Finite A ∧ (A : SSet.{0}).HasDimensionLT (n + 1) ∧
      ∀ B : X.Subcomplex, A ≤ B →
        u ∈ Set.range ((freeS.map B.ι).app (op ⦋n⦌)).hom := by
  have H : ∀ v : X _⦋n⦌ →₀ ℚ, ∃ A : X.Subcomplex, SSet.Finite A ∧
      (A : SSet.{0}).HasDimensionLT (n + 1) ∧ ∀ B : X.Subcomplex, A ≤ B →
        (show (freeS.obj X).obj (op ⦋n⦌) from v) ∈
          Set.range ((freeS.map B.ι).app (op ⦋n⦌)).hom := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero =>
      exact ⟨⨆ i : Empty, i.elim, (SSet.finite_iSup_iff _).2 fun i => i.elim,
        (SSet.hasDimensionLT_iSup_iff _ _).2 fun i => i.elim, fun B _ => ⟨0, map_zero _⟩⟩
    | add a b ha hb =>
      obtain ⟨A, hA, hd, hA'⟩ := ha
      obtain ⟨A₂, hA₂, hd₂, hA₂'⟩ := hb
      refine ⟨A ⊔ A₂, finite_sup A A₂, hasDimensionLT_sup A A₂ _, fun B hB => ?_⟩
      obtain ⟨a', ea⟩ := hA' B (le_sup_left.trans hB)
      obtain ⟨b', eb⟩ := hA₂' B (le_sup_right.trans hB)
      exact ⟨a' + b', (map_add _ a' b').trans (congrArg₂ (· + ·) ea eb)⟩
    | single x r =>
      refine ⟨SSet.Subcomplex.ofSimplex x, inferInstance, ?_, fun B hB =>
        ⟨Finsupp.single ⟨x, hB _ (SSet.Subcomplex.mem_ofSimplex_obj x)⟩ r,
          Finsupp.mapDomain_single⟩⟩
      rw [← Equiv.apply_symm_apply SSet.yonedaEquiv x, ← SSet.Subcomplex.range_eq_ofSimplex]
      infer_instance
  exact H u

/-- Every class comes from a finite subcomplex of at most its dimension. -/
theorem exists_finite_mapH_eq (n : ℕ) (c : homol (freeS.obj X) n) :
    ∃ A : X.Subcomplex, SSet.Finite A ∧ (A : SSet.{0}).HasDimensionLT (n + 1) ∧
      ∃ c', mapH A.ι n c' = c := by
  obtain ⟨z, hz⟩ := exists_chain n c
  obtain ⟨A, hA, hd, hA'⟩ := exists_finite_mem_range z
  exact ⟨A, hA, hd, hz _ (freeS_map_injective A.ι) (hA' A le_rfl)⟩

/-- A class of a finite simplicial set killed by a map is killed in a finite subcomplex of the
target of at most one more dimension. -/
theorem exists_finite_mapH_lift_eq_zero [L.Finite] (n : ℕ) [L.HasDimensionLT (n + 1)] (f : L ⟶ Y)
    (c : homol (freeS.obj L) n) (hc : mapH f n c = 0) :
    ∃ (B : Y.Subcomplex) (_ : SSet.Finite B) (_ : (B : SSet.{0}).HasDimensionLT (n + 2))
      (g : L ⟶ (B : SSet.{0})), g ≫ B.ι = f ∧ mapH g n c = 0 := by
  obtain ⟨w, hw⟩ := exists_bounding_chain n c (freeS.map f) hc
  obtain ⟨A, hA, hd, hA'⟩ := exists_finite_mem_range w
  let g : L ⟶ (SSet.Subcomplex.range f ⊔ A : Y.Subcomplex) :=
    SSet.Subcomplex.lift f le_sup_left
  have := (SSet.Subcomplex.range f : SSet.{0}).hasDimensionLT_of_le (n + 1) (n + 2)
  refine ⟨SSet.Subcomplex.range f ⊔ A, finite_sup _ A, hasDimensionLT_sup _ A _, g, rfl, ?_⟩
  exact hw _ (freeS.map g) (by rw [← Functor.map_comp]; rfl) (freeS_map_injective _)
    (hA' _ le_sup_right)

end StableMappingClass.RationalLoop
