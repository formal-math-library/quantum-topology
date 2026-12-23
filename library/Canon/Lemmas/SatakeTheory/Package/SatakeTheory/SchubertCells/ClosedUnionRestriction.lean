import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.SchubertCells.ClosedUnionClasses

/-!
# Restriction of classes to disjoint closed unions of cells

The extensions with supports in disjoint closed unions of cells inside a closed union inject
jointly into those with supports in the whole, so every family of classes on the smaller unions is
the restriction of one class.

## Main results

* `SatakeTheory.HasCellClasses.injective_sum_restr`: the joint injectivity.
* `SatakeTheory.exists_closedCohomology_restr_cells`: restriction of classes is surjective.
-/

universe w u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement Semipurity SheafOfModules

noncomputable section

namespace SatakePackage.SatakeTheory

open SatakePackage

section Functionals

variable {k : Type u} [Field k] {T : TopCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} [Linear k (SheafOfModules.{u} R)]
  [HasExt.{u} (SheafOfModules.{u} R)] {O M : SheafOfModules.{u} R} {Z : Set T}
  (hZ : IsLocallyClosed Z) {n : ℕ} (j : ℤ)

/-- Functionals of subsets whose extensions inject jointly extend to those of the whole. -/
theorem exists_equivariant_precomp_eq {ι : Type*} [Fintype ι] {Z' : ι → Set T}
    (hZ' : ∀ i, IsLocallyClosed (Z' i))
    (η : ∀ i, extendByZero (R := R) hZ ⟶ extendByZero (hZ' i))
    (τ : Ext.{u} O O (2 * n) →ₗ[k] k)
    (hτ : Function.Bijective ((yonedaMap k O (2 * n) O (2 * n) 0 (add_zero _)).compr₂ τ))
    (hinj : Function.Injective fun c : ∀ i, IntExt ((extendByZero (hZ' i)).obj M) O ((n : ℤ) - j) =>
      ∑ i, IntExt.precomp (k := k) ((η i).app M) O _ (c i))
    (x : ∀ i, SupportDual.equivariant (k := k) O M (hZ' i) n j) :
    ∃ φ : SupportDual.equivariant (k := k) O M hZ n j,
      ∀ i c, φ.1 (IntExt.precomp (k := k) ((η i).app M) O _ c) = (x i).1 c := by
  classical
  obtain ⟨e, he⟩ := LanglandsSatake.exists_linearEquiv_equivariant_dual (M := M) hZ j τ hτ
  choose e' he' using fun i =>
    LanglandsSatake.exists_linearEquiv_equivariant_dual (M := M) (hZ' i) j τ hτ
  let W := fun i => IntExt ((extendByZero (hZ' i)).obj M) O ((n : ℤ) - j)
  let P : (∀ i, W i) →ₗ[k] IntExt ((extendByZero hZ).obj M) O ((n : ℤ) - j) :=
    ∑ i, (IntExt.precomp (k := k) ((η i).app M) O _).comp (LinearMap.proj (φ := W) i)
  have hP : Function.Injective P := fun c c' h => hinj (by simpa [P] using h)
  obtain ⟨g, hg⟩ := LinearMap.dualMap_surjective_of_injective hP
    (∑ i, (e' i (x i)).comp (LinearMap.proj (φ := W) i))
  refine ⟨e.symm g, fun i => ?_⟩
  let ψ := ((SupportDual.equivariantMap (k := k) O (η i) n j).app M).hom (e.symm g)
  suffices hψ : ψ = x i from fun c => LinearMap.congr_fun (congrArg Subtype.val hψ) c
  refine (e' i).injective (LinearMap.ext fun (c : W i) => ?_)
  refine (he' i ψ c).trans ((he (e.symm g) _).symm.trans ?_)
  rw [LinearEquiv.apply_symm_apply]
  have h₂ := LinearMap.congr_fun hg (Pi.single i c)
  have h₃ : P (Pi.single i c) = IntExt.precomp (k := k) ((η i).app M) O _ c := by
    simp only [P, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [Finset.sum_eq_single i (fun l _ hl => by rw [Pi.single_eq_of_ne hl, map_zero])
      (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]
  rw [LinearMap.dualMap_apply, h₃] at h₂
  refine h₂.trans ?_
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  rw [Finset.sum_eq_single i (fun l _ hl => by rw [Pi.single_eq_of_ne hl, map_zero])
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]

end Functionals

namespace HasCellClasses

variable {k : Type u} [Field k] {T : TopCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} [Linear k (SheafOfModules.{u} R)]
  [HasExt.{u} (SheafOfModules.{u} R)] {Λ : Type*} [PartialOrder Λ] [Finite Λ]
  {S : Strata T Λ} {O : ℕ → SheafOfModules.{u} R} {m d : Λ → ℕ} (h : HasCellClasses k S O m d)

include h in
/-- The extensions with supports in disjoint closed unions inject jointly into those with supports
in a closed union containing them. -/
theorem injective_sum_restr (n : ℕ) {C : LowerSet Λ} {ι : Type*} [Fintype ι]
    (E : ι → LowerSet Λ) (hE : ∀ i, E i ≤ C) (hdisj : ∀ i j b, b ∈ E i → b ∈ E j → i = j)
    (q : ℕ) :
    Function.Injective fun y : ∀ i, Ext.{u}
      ((extendByZero (S.isClosed_closedUnion (E i)).isLocallyClosed).obj (O n)) (O n) q =>
      ∑ i, (Ext.mk₀ (S.restr (O n) (hE i))).comp (y i) (zero_add q) := by
  classical
  let T := S.toExtStratification (O n)
  let D : LowerSet Λ := ⨆ i, E i
  have hED : ∀ i, E i ≤ D := le_iSup E
  let V := fun i => Ext.{u} (T.closedObj (E i)) (O n) q
  let Ψ : (∀ i, V i) →ₗ[k] Ext.{u} (T.closedObj D) (O n) q :=
    ∑ i, (LanglandsStatement.extPrecomp (T.restr (hED i)) (O n) q).comp
      (LinearMap.proj (φ := V) i)
  have hfin : ∀ F : LowerSet Λ, FiniteDimensional k (Ext.{u} (T.closedObj F) (O n) q) := fun F =>
    (h.finrank_ext n F q).1
  have hsurj : Function.Surjective Ψ := by
    refine LinearMap.range_eq_top.1 (Submodule.Quotient.subsingleton_iff.1
      (subsingleton_of_forall_eq 0 fun z => ?_))
    obtain ⟨x, rfl⟩ := (LinearMap.range Ψ).mkQ_surjective z
    refine DFunLike.congr_fun (h.eq_zero_of_forall_restr n E hED
      (fun b hb => by simpa [D] using hb) (LinearMap.range Ψ).mkQ.toAddMonoidHom
        fun i (y : V i) => ?_) x
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨Pi.single (M := V) i y, ?_⟩
    simp only [Ψ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero])
      (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]
    rfl
  have := fun i => hfin (E i)
  have := hfin D
  have hdim : Module.finrank k (∀ i, V i) = Module.finrank k (Ext.{u} (T.closedObj D) (O n) q) := by
    rw [Module.finrank_pi_fintype]
    refine (Finset.sum_congr rfl fun i _ => (h.finrank_ext n (E i) q).2).trans ?_
    refine ((h.finrank_ext n D q).2.trans ?_).symm
    rw [← Nat.card_sigma]
    have hmem : ∀ b, b ∈ D ↔ ∃ i, b ∈ E i := fun b => by simp [D]
    exact (Nat.card_congr
      { toFun := fun b => ⟨b.2.1, (hmem _).2 ⟨b.1, b.2.2.1⟩, b.2.2.2⟩
        invFun := fun b => ⟨((hmem _).1 b.2.1).choose,
          ⟨b.1, ((hmem _).1 b.2.1).choose_spec, b.2.2⟩⟩
        left_inv := fun ⟨n, b⟩ => Sigma.subtype_ext
          (hdisj _ n b.1 ((hmem b.1).1 ((hmem _).2 ⟨n, b.2.1⟩)).choose_spec b.2.1) rfl
        right_inv := fun _ => rfl }).symm
  have hΨ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hsurj
  have hD : D ≤ C := iSup_le hE
  have hres : ∀ (F : LowerSet Λ) (hF : F ≤ C), Function.Injective
      (LanglandsStatement.extPrecomp (k := k) (T.restr hF) (O n) q) := fun F hF => by
    rcases hF.eq_or_lt with h' | h'
    · subst h'
      refine Function.LeftInverse.injective (g := id) fun z => ?_
      have hid : T.restr (le_refl F) = 𝟙 _ :=
        (S.isCanonical_restr (O n) le_rfl).eq isCanonical_id
      exact (congrArg (fun f => (Ext.mk₀ f).comp z (zero_add q)) hid).trans (Ext.mk₀_id_comp z)
    · exact T.injective_restr_of_parity (O n) 0 C
        (fun b _ => T.subsingleton_stratum_of_odd (O n) (h.subsingleton_stratum n) b) h' q
  intro (y : ∀ i, V i) (y' : ∀ i, V i) h'
  refine hΨ (hres D hD ?_)
  simp only [Ψ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  rw [map_sum, map_sum]
  have hcomp : ∀ i (z : V i), LanglandsStatement.extPrecomp (k := k) (T.restr hD) (O n) q
      (LanglandsStatement.extPrecomp (k := k) (T.restr (hED i)) (O n) q z) =
      (Ext.mk₀ (S.restr (O n) (hE i))).comp z (zero_add q) := fun i z => by
    simp only [LanglandsStatement.extPrecomp, LinearMap.coe_mk, AddHom.coe_mk,
      Ext.mk₀_comp_mk₀_assoc, T.restr_restr]
    rfl
  simp only [hcomp]
  exact h'

variable (hO : ∀ n, HasPerfectTrace k (O n) (2 * n))

include h hO in
/-- Every family of functionals of disjoint closed unions is the restriction of one of a closed
union containing them. -/
theorem exists_equivariant_restr {C : LowerSet Λ} {ι : Type*} [Finite ι] (E : ι → LowerSet Λ)
    (hE : ∀ i, E i ≤ C) (hdisj : ∀ i j b, b ∈ E i → b ∈ E j → i = j)
    (η : ∀ i, extendByZero (R := R) (S.isClosed_closedUnion C).isLocallyClosed ⟶
      extendByZero (S.isClosed_closedUnion (E i)).isLocallyClosed)
    (hη : ∀ i n, IsCanonical ((η i).app (O n))) {a n : ℕ}
    (x : ∀ i, SupportDual.equivariant (k := k) (O n) (O n)
      (S.isClosed_closedUnion (E i)).isLocallyClosed n ((a : ℤ) - n)) :
    ∃ y : SupportDual.equivariant (k := k) (O n) (O n)
        (S.isClosed_closedUnion C).isLocallyClosed n ((a : ℤ) - n),
      ∀ i c, y.1 (IntExt.precomp (k := k) ((η i).app (O n)) (O n) _ c) = (x i).1 c := by
  have := Fintype.ofFinite ι
  obtain ⟨τ, hτ⟩ := hO n
  have h₁ : ∀ i, (η i).app (O n) = S.restr (O n) (hE i) := fun i =>
    (hη i n).eq (S.isCanonical_restr _ (hE i))
  refine exists_equivariant_precomp_eq _ _ _ η τ hτ (fun c c' hcc => funext fun i => funext
    fun q => ?_) x
  have hi := h.injective_sum_restr n E hE hdisj q.1
  refine congrFun (@hi (fun i => c i q) (fun i => c' i q) ?_) i
  simpa [Finset.sum_apply, IntExt.precomp, h₁] using congrFun hcc q

end HasCellClasses

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom] {Λ : Type*} [PartialOrder Λ] [Finite Λ]
  (S : Strata X.left.toPresheafedSpace.carrier Λ) {m d : Λ → ℕ}
  (hm : ∀ b, IsCellChart X (S.stratum b) (m b))
  (hd : ∀ b, S.stratum b ⊆ dimensionLocus X (d b)) [IsProper X.hom]
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

include hm hd in
/-- **Every family of classes on disjoint closed unions of cells is the restriction of one class**
of a closed union containing them. -/
theorem exists_closedCohomology_restr_cells {C : LowerSet Λ} {ι : Type*} [Finite ι]
    (E : ι → LowerSet Λ) (hE : ∀ i, E i ≤ C) (hdisj : ∀ i j b, b ∈ E i → b ∈ E j → i = j)
    (η : ∀ i, extendByZero (R := differentialOperatorSheaf X)
        (S.isClosed_closedUnion C).isLocallyClosed ⟶
      extendByZero (S.isClosed_closedUnion (E i)).isLocallyClosed)
    (hη : ∀ i n, IsCanonical ((η i).app (structureModuleOfDim X n))) {a : ℕ}
    (x : ∀ i, Paired.closedCohomology X (S.isClosed_closedUnion (E i)) a) :
    ∃ y : Paired.closedCohomology X (S.isClosed_closedUnion C) a, ∀ i n c,
      (y n).1 (IntExt.precomp (k := k) ((η i).app (structureModuleOfDim X n))
        (structureModuleOfDim X n) _ c) = (x i n).1 c := by
  choose φ hφ using fun n => (hasCellClasses S hm hd).exists_equivariant_restr
    hasPerfectTrace_structureModuleOfDim E hE hdisj η hη (n := n) (a := a) fun i => x i n
  exact ⟨φ, fun i n c => hφ n i c⟩

end SatakePackage.SatakeTheory

end
