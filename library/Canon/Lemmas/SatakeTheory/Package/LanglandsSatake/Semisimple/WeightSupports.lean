import Canon.Lemmas.LanglandsSatake.Semisimple.SupportPairing
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ClassesFromClosed
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightBijOn
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WeightFlag
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.OppositeBorel

/-!
# Weights by two filtrations and by restriction to closures

For a Satake module and a cocharacter `l` let `S_l` and `S_l⁻` be the semi-infinite orbits for a
Borel subgroup and the opposite one. The classes of degree `⟨2ρ, l⟩` supported on the closure of
`S_l⁻` vanish on the boundary of `S_l`, and they are those that vanish on the closures of the orbits
`S_m`, `m ≠ l`, of that degree. So the classes that belong to both filtrations at `l` are those
seen on the closures of the orbits.

## Main results

* `LanglandsSatake.mem_closureWeights_iff`: the classes by their support.
* `LanglandsSatake.weightSubspace_eq_closureWeights`,
  `LanglandsSatake.cohomologyWeightPart_eq_closureWeightPart`: the weights of a module and of an
  object of the Satake category.
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard
  MatrixRealisation.smooth_latticeAmbient MatrixRealisation.isProper_latticeAmbient

/-- A class whose components are supported outside an open restricts to zero on the closed subsets
inside it. -/
theorem deRhamRestriction_eq_zero_of_classesOutside {k : Type u} [Field k] [CharZero k]
    (Y : Over (Spec (CommRingCat.of k))) [Smooth Y.hom] [IsProper Y.hom]
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y)} {e : ℤ} {U : Y.left.Opens}
    {Z : Set Y.left} (hZ : IsClosed Z) (hZU : Z ⊆ U) {w : (pointPushforward Y e).obj M}
    (hw : ∀ (n : ℕ) (m : {m : ℕ // (m : ℤ) = n + e}),
      w n m ∈ classesOutside U (structureModuleOfDim Y n) M m.1) :
    ((deRhamRestriction Y hZ e).app M).hom w = 0 := by
  refine funext fun n => Subtype.ext (ofExt_eq_zero_of_forall hZ (w n) fun m i hmi ψ => ?_)
  rw [← Ext.comp_assoc _ _ ψ (add_zero m.1) (zero_add i) (by omega),
    comp_restrictToClosed_eq_zero hZ hZU _ (hw n m), Ext.zero_comp]

/-- A family of values of maps is a family of members of their ranges. -/
private theorem exists_family_eq_iff {ι : Type*} {κ : ι → Type*} {φ ψ : ∀ i, κ i → Type*}
    (f : ∀ i j, φ i j → ψ i j) {w : ∀ i j, ψ i j} :
    (∃ b : ∀ i j, φ i j, (fun i j => f i j (b i j)) = w) ↔ ∀ i j, ∃ b, f i j b = w i j := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨b, rfl⟩ i j
    exact ⟨b i j, rfl⟩
  · choose b hb using h
    exact ⟨b, funext fun i => funext fun j => hb i j⟩

/-- The classes with support in a closed subset are those whose components are supported outside its
complement. -/
theorem mem_classesWithSupport_iff {k : Type u} [Field k] [CharZero k]
    (Y : Over (Spec (CommRingCat.of k))) [Smooth Y.hom] {T : Set Y.left} (hT : IsClosed T) {e : ℤ}
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y)} {w : (pointPushforward Y e).obj M} :
    w ∈ classesWithSupport Y hT e M ↔ ∀ (n : ℕ) (m : {m : ℕ // (m : ℤ) = n + e}),
      w n m ∈ classesOutside ⟨Tᶜ, hT.isOpen_compl⟩ (structureModuleOfDim Y n) M m.1 := by
  have h : w ∈ classesWithSupport Y hT e M ↔
      ∃ b : ∀ (n : ℕ) (m : {m : ℕ // (m : ℤ) = n + e}),
        Ext ((extendByZero hT.isLocallyClosed).obj (structureModuleOfDim Y n)) M m.1,
      (fun n m => (Ext.mk₀ (restrictToClosed (structureModuleOfDim Y n) hT)).comp (b n m)
        (zero_add m.1)) = w := Iff.rfl
  exact h.trans ((exists_family_eq_iff _).trans (forall_congr' fun n => forall_congr' fun m =>
    (mem_classesOutside_compl_iff hT (w n m)).symm))

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : IsReductive k H) {ρ : MatrixRealisation k H}
  {P P' : BorelTorus k H X} (htorus : P'.torus = P.torus)
  (hroots : ∀ α, α ∈ P'.positiveRoots ↔ -α ∈ P.positiveRoots) {N : ℕ}
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}

section Opposite

include hG htorus hroots

/-- The closure of the opposite orbit of `l` misses the closures of the other orbits of at most
its degree. -/
theorem disjoint_opposite_semiInfiniteClosure {l m : X →+ ℤ} (hne : m ≠ l)
    (hle : m P.twoRho ≤ l P.twoRho) :
    Disjoint (ρ.semiInfiniteClosure P' N l) (ρ.semiInfiniteClosure P N m) := by
  have : Algebra.Smooth k H := hG.1
  have : Algebra.FiniteType k H := inferInstance
  let F := fun i => (FDComod.exists_weightFrame P.torus (ρ.isComatrix i)).some
  exact Set.disjoint_of_subset_left
    (semiInfiniteClosure_subset_flagClosure F hG P' htorus hroots l)
    (disjoint_flagClosure_semiInfiniteClosure F hG hne hle)

/-- The closure of the opposite orbit of `l` misses the boundary of the orbit. -/
theorem disjoint_opposite_semiInfiniteClosure_diff_cell (l : X →+ ℤ) :
    Disjoint (ρ.semiInfiniteClosure P' N l)
      (ρ.semiInfiniteClosure P N l \ ρ.semiInfiniteCell P N l) := by
  refine Set.disjoint_left.2 fun x hx ⟨hxl, hxc⟩ => ?_
  rw [ρ.semiInfiniteClosure_eq_iUnion_cells hG P] at hxl
  obtain ⟨m, hm, hxm⟩ := Set.mem_iUnion₂.1 hxl
  obtain ⟨n, hn, -⟩ := P.exists_twoRho_eq_two_mul hG hm
  rw [AddMonoidHom.sub_apply] at hn
  exact Set.disjoint_left.1 (disjoint_opposite_semiInfiniteClosure hG htorus hroots
    (fun h : m = l => hxc (h ▸ hxm)) (by omega)) hx hxm.1

/-- **Classes by support on the opposite closure**: on a Satake module they are those that come from
`F_l` on the closure of `S_l` and vanish on the closures of the other orbits of the degree. -/
theorem mem_closureWeights_iff (hA : ρ.IsSatakeModule P N A) {l : X →+ ℤ}
    {w : (pointPushforward (ρ.latticeAmbient N k) (l P.twoRho)).obj A} :
    w ∈ ρ.closureWeights P N l A ↔ ∀ (n : ℕ) (m : {m : ℕ // (m : ℤ) = n + l P.twoRho}),
      w n m ∈ classesOutside ⟨(ρ.semiInfiniteClosure P' N l)ᶜ,
        (ρ.isClosed_semiInfiniteClosure P' N l).isOpen_compl⟩
        (structureModuleOfDim (ρ.latticeAmbient N k) n) A m.1 := by
  refine ⟨fun hw n m => mem_classesOutside_of_mem_closureWeights hG ρ htorus
    (twoRho_opposite hG P' hroots) (fun q p hpq hd =>
      disjoint_opposite_semiInfiniteClosure hG htorus hroots hpq hd.le) hA hw n m, fun hw => ?_⟩
  rw [ρ.closureWeights_eq_of_surjective P N l A
    (weightFunctorToClosure_and_bijOn_closureWeights hG ρ P hA l).1.2]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  exact fun m hm hd => deRhamRestriction_eq_zero_of_classesOutside _ _
    (Set.subset_compl_iff_disjoint_left.2
      (disjoint_opposite_semiInfiniteClosure hG htorus hroots hm hd.le)) hw

end Opposite

include hG

/-- **The two filtrations give the weights seen on the closures of the orbits.** -/
theorem weightSubspace_eq_closureWeights (hA : ρ.IsSatakeModule P N A) (l : X →+ ℤ) :
    ρ.weightSubspace P N l A = ρ.closureWeights P N l A := by
  have := hG.1
  obtain ⟨P₁, ht, hn, -⟩ := exists_oppositeBorel hG P
  ext w
  refine ⟨fun hw => ?_, fun hw => ⟨deRhamRestriction_eq_zero_of_classesOutside _ _
    (Set.subset_compl_iff_disjoint_left.2
      (disjoint_opposite_semiInfiniteClosure_diff_cell hG ht hn l))
    ((mem_closureWeights_iff hG ht hn hA).1 hw), ?_⟩⟩
  · have h := hw.2
    simp only [SetLike.mem_coe, Submodule.mem_iInf] at h
    exact (mem_closureWeights_iff hG ht hn hA).2 ((mem_classesWithSupport_iff _ _).1 (h P₁ ht hn))
  · simp only [SetLike.mem_coe, Submodule.mem_iInf]
    exact fun P' ht hn =>
      (mem_classesWithSupport_iff _ _).2 ((mem_closureWeights_iff hG ht hn hA).1 hw)

variable [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))

/-- The weights of the cohomology of an object of the Satake category are those seen on the closures
of the orbits. -/
theorem cohomologyWeightPart_eq_closureWeightPart (A : ρ.SatakeCategory P) (l : X →+ ℤ) :
    ρ.cohomologyWeightPart P γ A l = ρ.closureWeightPart P γ A l := by
  obtain ⟨b, hb⟩ := A.property
  exact ρ.cohomologyWeightPart_eq_of_forall_le P γ A l fun n hn =>
    weightSubspace_eq_closureWeights hG (hb n hn) l

end SatakePackage.LanglandsSatake

end
