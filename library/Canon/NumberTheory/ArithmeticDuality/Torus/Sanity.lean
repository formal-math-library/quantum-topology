import Canon.AlgebraicGeometry.Variety.Descent
import Canon.NumberTheory.ArithmeticDuality.Torus
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.Order.IntermediateValue

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry IsDedekindDomain
open scoped NumberField TensorProduct

namespace TorusSanity

/-- The additive group `𝔾_a : R ↦ R` (written multiplicatively). (Helper.) -/
def additiveGroup (k : Type) [Field k] : CommAlgCat.{0} k ⥤ CommGrpCat.{0} where
  obj R := CommGrpCat.of (Multiplicative R)
  map f := CommGrpCat.ofHom (AddMonoidHom.toMultiplicative f.hom.toRingHom.toAddMonoidHom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Continuous cohomology of a trivial group in degree `0` is `M`. (Helper.) -/
theorem nontrivial_inhomogeneousCohomology_zero {k G : Type} [CommRing k] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [Subsingleton G] (A : Rep.{0} k G)
    [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul k A] [Nontrivial A]
    (hA : Continuous fun p : G × A => A.ρ p.1 p.2) :
    Nontrivial (ContinuousCohomology.inhomogeneousCohomology A hA 0) := by
  have hρ : ∀ (g : G) (x : A), A.ρ g x = x := fun g x => by
    rw [Subsingleton.elim g 1, map_one, Module.End.one_apply]
  let K := ContinuousCohomology.inhomogeneousCochains A hA
  have hd : K.d 0 1 = 0 := by
    ext f : 2
    change C(Fin 0 → G, A) at f
    refine ContinuousMap.ext fun g => ?_
    change (_root_.inhomogeneousCochains.d A 0).hom (⇑f) g = 0
    rw [_root_.inhomogeneousCochains.d_hom_apply]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, hρ, add_zero]
    rw [Subsingleton.elim (Fin.contractNth _ _ g) (fun i => g i.succ)]
    simp only [Nat.reduceAdd, Fin.isValue, Fin.val_eq_zero, zero_add, pow_one, neg_smul, one_smul,
      add_neg_cancel]
  have e : K.homology 0 ≅ K.X 0 :=
    (asIso (K.homologyπ 0)).symm ≪≫
      K.iCyclesIso 0 1 (by simp only [CochainComplex.next, zero_add]) hd
  exact e.toLinearEquiv.toEquiv.nontrivial (β := C(Fin 0 → G, A))

/-- Continuous cohomology of a trivial group vanishes in degree `2`. (Helper.) -/
theorem subsingleton_inhomogeneousCohomology_two {k G : Type} [CommRing k] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [Subsingleton G] (A : Rep.{0} k G)
    [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul k A]
    (hA : Continuous fun p : G × A => A.ρ p.1 p.2) :
    Subsingleton (ContinuousCohomology.inhomogeneousCohomology A hA 2) := by
  have hρ : ∀ (g : G) (x : A), A.ρ g x = x := fun g x => by
    rw [Subsingleton.elim g 1, map_one, Module.End.one_apply]
  let K := ContinuousCohomology.inhomogeneousCochains A hA
  have hex : K.ExactAt 2 := by
    rw [HomologicalComplex.exactAt_iff' K 1 2 3 (by simp only [CochainComplex.prev_nat_succ])
        (by simp only [CochainComplex.next, Nat.reduceAdd]),
      ShortComplex.moduleCat_exact_iff]
    intro (x₂ : C(Fin 2 → G, A)) _
    refine ⟨(ContinuousMap.const _ (x₂ fun _ => 1) : C(Fin 1 → G, A)), ?_⟩
    refine ContinuousMap.ext fun g => ?_
    change (_root_.inhomogeneousCochains.d A 1).hom (fun _ => x₂ fun _ => 1) g = x₂ g
    rw [_root_.inhomogeneousCochains.d_hom_apply]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, hρ]
    rw [Subsingleton.elim g (fun _ => 1)]
    simp only [Nat.reduceAdd, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_add, pow_one,
      neg_smul, one_smul, Fin.succ_zero_eq_one, Nat.mod_succ, even_two, Even.neg_pow, one_pow,
      add_zero, neg_add_cancel]
  exact ModuleCat.subsingleton_of_isZero ((K.exactAt_iff_isZero_homology 2).1 hex)

end TorusSanity

open TorusSanity

/-- `Ext⁰_k(A,B) = Hom(A,B)`: degree `0` is the morphisms from `A` to `B`, not a shifted group.
Catalogue: nt-def-ext-groups-of-algebraic-group-schemes-over-a-field. -/
theorem ext_zero_equiv_hom {k : Type u} [Field k] [Abelian (AlgebraicGroup.CommCat k)]
    [HasExt.{w} (AlgebraicGroup.CommCat k)] (A B : AlgebraicGroup.CommCat k) :
    Nonempty (AlgebraicGroup.Ext.{u, w} A B 0 ≃ (A ⟶ B)) :=
  ⟨Abelian.Ext.homEquiv₀⟩

/-- The trivial group is algebraic: it is represented by `Spec k` itself.
Catalogue: nt-def-ext-groups-of-algebraic-group-schemes-over-a-field. -/
theorem isAlgebraic_trivial (k : Type u) [Field k] :
    AlgebraicGroup.IsAlgebraic
      ((Functor.const (CommAlgCat.{u} k)).obj (CommGrpCat.of PUnit)) := by
  refine ⟨Over.mk (𝟙 _), show LocallyOfFiniteType (𝟙 _) from inferInstance,
    show QuasiCompact (𝟙 _) from inferInstance, ⟨NatIso.ofComponents (fun R => Equiv.toIso
      { toFun := fun _ => Over.mkIdTerminal.from _
        invFun := fun _ => PUnit.unit
        left_inv := fun _ => rfl
        right_inv := fun _ => Over.mkIdTerminal.hom_ext _ _ }) fun _ => ?_⟩⟩
  ext
  exact Over.mkIdTerminal.hom_ext _ _

/-- For `k` separably closed, `H⁰(k,𝔾_a) = k ≠ 0`: degree `0` is the invariants of `A(k^s)`.
Catalogue: nt-not-notation-h-r-k-a-for-galois-cohomology-of-an-algebraic-group. -/
theorem galoisCohomology_additiveGroup_zero_nontrivial (k : Type) [Field k]
    [Subsingleton (SeparableClosure k ≃ₐ[k] SeparableClosure k)] :
    Nontrivial (AlgebraicGroup.galoisCohomology (additiveGroup k) 0) := by
  let P := AlgebraicGroup.pointsRep (additiveGroup k) (SeparableClosure k)
  let a : P := Additive.ofMul (Multiplicative.ofAdd (1 : SeparableClosure k))
  have ha : a ∈ P.discretePart.toSubmodule :=
    ⟨⊤, fun h _ => by rw [Subsingleton.elim h 1, map_one, Module.End.one_apply]⟩
  have ha0 : a ≠ 0 := fun h => one_ne_zero (α := SeparableClosure k) h
  let M := Rep.toDiscreteRep.obj P
  have _ : Nontrivial M.obj :=
    show Nontrivial P.discretePart.toSubmodule from
      ⟨⟨⟨a, ha⟩, 0, fun h => ha0 (congrArg Subtype.val h)⟩⟩
  let _ : TopologicalSpace M.obj := ⊥
  have _ : DiscreteTopology M.obj := ⟨rfl⟩
  have _ : ∀ [SMul ℤ M.obj], ContinuousConstSMul ℤ M.obj :=
    ⟨fun _ => continuous_of_discreteTopology⟩
  exact nontrivial_inhomogeneousCohomology_zero _ _

/-- For `k` separably closed, `H²(k,A) = 0` for every commutative group functor `A`.
Catalogue: nt-not-notation-h-r-k-a-for-galois-cohomology-of-an-algebraic-group. -/
theorem galoisCohomology_two_subsingleton (k : Type) [Field k]
    [Subsingleton (SeparableClosure k ≃ₐ[k] SeparableClosure k)]
    (A : CommAlgCat.{0} k ⥤ CommGrpCat.{0}) :
    Subsingleton (AlgebraicGroup.galoisCohomology A 2) := by
  let M := Rep.toDiscreteRep.obj (AlgebraicGroup.pointsRep A (SeparableClosure k))
  let _ : TopologicalSpace M.obj := ⊥
  have _ : DiscreteTopology M.obj := ⟨rfl⟩
  have _ : ∀ [SMul ℤ M.obj], ContinuousConstSMul ℤ M.obj :=
    ⟨fun _ => continuous_of_discreteTopology⟩
  exact subsingleton_inhomogeneousCohomology_two _ _

/-- At an archimedean place with trivial Galois group (`ℂ`), `Ĥ⁰(k,A) = 0` (Tate's modified
group), whereas `H⁰` is `A(k)`.
Catalogue: nt-not-cohomology-notation-h-r-gs-x-and-h-r-kv-x-for-algebraic-grou. -/
theorem tateGaloisCohomology_zero_subsingleton (k : Type) [Field k]
    [Subsingleton (SeparableClosure k ≃ₐ[k] SeparableClosure k)]
    [Fintype (SeparableClosure k ≃ₐ[k] SeparableClosure k)]
    (A : CommAlgCat.{0} k ⥤ CommGrpCat.{0}) :
    Subsingleton (AlgebraicGroup.tateGaloisCohomology A 0) := by
  have _ : Unique (SeparableClosure k ≃ₐ[k] SeparableClosure k) := uniqueOfSubsingleton 1
  have hρ : ∀ g, (AlgebraicGroup.pointsRep A (SeparableClosure k)).ρ g = 1 := fun g => by
    rw [Subsingleton.elim g 1, map_one]
  refine ModuleCat.subsingleton_of_isZero (HomologicalComplex.ExactAt.isZero_homology ?_)
  refine ((tateComplex _).exactAt_iff' (-1) 0 1
    (by simp only [CochainComplex.prev, zero_sub, Int.reduceNeg])
    (by simp only [CochainComplex.next, zero_add])).2 ?_
  rw [ShortComplex.moduleCat_exact_iff]
  intro x _
  refine ⟨Finsupp.single default (x default), ?_⟩
  show (Rep.tateNorm _).hom _ = x
  rw [Rep.tateNorm_eq]
  funext i
  rw [Subsingleton.elim i default]
  simp only [Representation.norm, Finset.univ_unique, hρ, Finset.sum_const,
    Finset.card_singleton, one_smul, ConcreteCategory.hom_ofHom, Pi.default_def, Finsupp.coe_lsum,
    map_zero, Finsupp.sum_single_index, LinearMap.pi_apply, Module.End.one_apply]

/-- `𝔸_{K,∅} = K_∞ ≠ 0`: the archimedean places always belong to `S`.
Catalogue: nt-con-adelic-points-of-an-algebraic-group. -/
theorem sAdeleRing_empty_nontrivial (K : Type u) [Field K] [NumberField K] :
    Nontrivial (NumberField.SAdeleRing K ∅) :=
  ⟨⟨(0, 0), (1, 0), fun h => zero_ne_one (congrArg Prod.fst h)⟩⟩

/-- `K_S → 𝔸_S` is injective: `𝔸_S` is an algebra over `K_S`, not only over `K`.
Catalogue: nt-con-adelic-points-of-an-algebraic-group. -/
theorem includeRight_sAdeleLimit_injective (K : Type u) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K))) :
    Function.Injective (Algebra.TensorProduct.includeRight (R := K)
      (A := NumberField.SAdeleRing K S) (B := NumberField.maximalExtensionRamifiedIn K S)) :=
  Algebra.TensorProduct.includeRight_injective (RingHom.injective _)

/-- `𝔾_m(𝔽₂) = 𝔽₂ˣ = 1` (whereas `𝔾_a(𝔽₂)` has two elements).
Catalogue: nt-def-t-r-s-x-t-z-e-s. -/
theorem multiplicativeGroup_zmod_two_subsingleton :
    Subsingleton ((AlgebraicGroup.commMultiplicativeGroup (ZMod 2)).obj
      (CommAlgCat.of (ZMod 2) (ZMod 2))) :=
  show Subsingleton (ZMod 2)ˣ from
    Fintype.card_le_one_iff_subsingleton.mp (by simp only [Fintype.card_unique, Std.le_refl])

/-- A cocharacter `μ ∈ X_*(T)` has SOURCE `𝔾_m`: its component at `L` is a homomorphism
`Lˣ → T(L)`, sending `u * v` to `μ(u) + μ(v)`. Fails (does not typecheck) if `X_*(T)` is
taken as maps `T → 𝔾_m` (characters).
Catalogue: nt-def-t-r-s-x-t-z-e-s. -/
theorem cocharacterGroup_app_ofMul_mul {k : Type u} [Field k]
    (T : CommAlgCat.{u} k ⥤ CommGrpCat.{u}) (L : CommAlgCat.{u} k)
    (μ : AlgebraicGroup.cocharacterGroup T L) (u v : Lˣ) :
    (μ.app (Under.mk (𝟙 L))).hom (Additive.ofMul (u * v)) =
      (μ.app (Under.mk (𝟙 L))).hom (Additive.ofMul u) +
        (μ.app (Under.mk (𝟙 L))).hom (Additive.ofMul v) :=
  map_add _ _ _

/-- The identity character of `𝔾_m` pairs `t ∈ 𝔾_m(𝔸_S)` to `t` itself (no inversion).
Catalogue: nt-con-cup-product-pairing-between-x-t-and-t-a-s-t-r-s. -/
theorem characterPairing_id (K : Type u) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K))) (x) :
    (NumberField.characterPairing (AlgebraicGroup.commMultiplicativeGroup K) S (𝟙 _)).hom x =
      x :=
  rfl

/-- The character `χ + χ` (the square of `χ = id` on `𝔾_m`) pairs `t` to `t²`: the pairing is
additive in the character.
Catalogue: nt-con-cup-product-pairing-between-x-t-and-t-a-s-t-r-s. -/
theorem characterPairing_id_add_id (K : Type u) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K))) (x) :
    (NumberField.characterPairing (AlgebraicGroup.commMultiplicativeGroup K) S
      (𝟙 _ + 𝟙 _)).hom x = x + x := by
  rw [map_add, AddCommGrpCat.hom_add, AddMonoidHom.add_apply]
  rfl

/-- Every regular function `T → 𝔸¹` is continuous on `T(R)`.
Catalogue: nt-def-k-t. -/
theorem continuous_app_pointsTopology {k : Type u} [Field k]
    (T : CommAlgCat.{u} k ⥤ CommGrpCat.{u})
    (R : CommAlgCat.{u} k) [TopologicalSpace R] (f : T ⋙ forget CommGrpCat ⟶ forget _) :
    @Continuous _ _ (AlgebraicGroup.pointsTopology T R) _ (fun x : T.obj R => f.app R x) :=
  continuous_iff_le_induced.2 (iInf_le _ f)

/-- The topology on `T(R)` is the coarsest making all regular functions continuous (so not the
discrete one).
Catalogue: nt-def-k-t. -/
theorem le_pointsTopology_iff {k : Type u} [Field k] (T : CommAlgCat.{u} k ⥤ CommGrpCat.{u})
    (R : CommAlgCat.{u} k) [TopologicalSpace R] (t : TopologicalSpace (T.obj R)) :
    t ≤ AlgebraicGroup.pointsTopology T R ↔
      ∀ f : T ⋙ forget CommGrpCat ⟶ forget _,
        @Continuous _ _ t _ (fun x : T.obj R => f.app R x) :=
  ⟨fun h f => continuous_iff_le_induced.2 (h.trans (iInf_le _ f)),
    fun h => le_iInf fun f => continuous_iff_le_induced.1 (h f)⟩

/-- The identity lies in `Π_k(T)`.
Catalogue: nt-def-k-t. -/
theorem one_mem_pointsIdentityComponent {k : Type u} [Field k] [TopologicalSpace k]
    (T : CommAlgCat.{u} k ⥤ CommGrpCat.{u}) : 1 ∈ AlgebraicGroup.pointsIdentityComponent T :=
  @mem_connectedComponent _ (AlgebraicGroup.pointsTopology T _) _

/-- For `k` with the indiscrete topology, `T(k)` is indiscrete, so `Π_k(T) = T(k)`: `Π_k` is the
connected component of `1`, not `{1}`, and `T(k)` is not discrete.
Catalogue: nt-def-k-t. -/
theorem pointsIdentityComponent_top {k : Type u} [Field k]
    (T : CommAlgCat.{u} k ⥤ CommGrpCat.{u}) :
    @AlgebraicGroup.pointsIdentityComponent k _ T ⊤ = Set.univ := by
  let : TopologicalSpace k := ⊤
  have h : AlgebraicGroup.pointsTopology T (CommAlgCat.of k k) = ⊤ :=
    iInf_eq_top.2 fun _ => induced_top
  show @connectedComponent _ (AlgebraicGroup.pointsTopology T (CommAlgCat.of k k)) 1 = _
  rw [h]
  let : TopologicalSpace (T.obj (CommAlgCat.of k k)) := ⊤
  have : PreconnectedSpace (T.obj (CommAlgCat.of k k)) :=
    ⟨PreirreducibleSpace.isPreirreducible_univ.isPreconnected⟩
  exact PreconnectedSpace.connectedComponent_eq_univ 1

namespace ContinuousCohomology

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{u} k G) [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul k A]
  (hA : Continuous fun p : G × A => A.ρ p.1 p.2)

/-- At a place whose local group is `G` itself, localisation is the identity. (Helper.) -/
theorem localization_id' (r : ℕ) :
    localization A hA (fun _ : Unit => ContinuousMonoidHom.id G) () r = 𝟙 _ := by
  have h : inhomogeneousCochainsMap (Rep.res (ContinuousMonoidHom.id G).toMonoidHom A) _ hA
      (ContinuousMonoidHom.id G) (𝟙 _) continuous_id = 𝟙 _ :=
    HomologicalComplex.hom_ext _ _ fun n =>
      ModuleCat.hom_ext (LinearMap.ext fun x => ContinuousMap.ext fun g => rfl)
  exact (congrArg (fun f => HomologicalComplex.homologyMap f r) h).trans
    (HomologicalComplex.homologyMap_id _ _)

/-- The Hasse principle holds when some place has local group all of `G`.
Catalogue: nt-def-hasse-principle. -/
theorem hasHassePrinciple_of_id :
    HasHassePrinciple A hA (fun _ : Unit => ContinuousMonoidHom.id G)
      (fun _ : Unit => (1 : PUnit.{u + 1} →* G)) := by
  intro x y h
  have h1 : (localization A hA (fun _ : Unit => ContinuousMonoidHom.id G) () 1).hom x =
      (localization A hA (fun _ : Unit => ContinuousMonoidHom.id G) () 1).hom y :=
    congrArg (fun p => p.1 ()) h
  rw [localization_id'] at h1
  exact h1

/-- The Hasse principle for `M` is the vanishing of `Ш¹`.
Catalogue: nt-def-hasse-principle. -/
theorem hasHassePrinciple_iff {V : Type*} {Gv : V → Type u} [∀ v, Group (Gv v)]
    [∀ v, TopologicalSpace (Gv v)] [∀ v, IsTopologicalGroup (Gv v)] (ι : ∀ v, Gv v →ₜ* G)
    {W : Type*} {Gw : W → Type u} [∀ w, Group (Gw w)] [∀ w, Fintype (Gw w)]
    (κ : ∀ w, Gw w →* G) :
    HasHassePrinciple A hA ι κ ↔ tateShafarevich A hA ι κ 1 = ⊥ :=
  LinearMap.ker_eq_bot.symm

end ContinuousCohomology

/-- For `k` separably closed and no places, every group satisfies the Hasse principle
(`H¹(k,G) = 1`): a cocycle of the trivial group is trivial.
Catalogue: nt-def-hasse-principle-for-algebraic-groups. -/
theorem hasHassePrinciple_of_subsingleton (k : Type) [Field k]
    [Subsingleton (SeparableClosure k ≃ₐ[k] SeparableClosure k)]
    (G : CommAlgCat.{0} k ⥤ GrpCat.{0}) :
    AlgebraicGroup.HasHassePrinciple G (V := PEmpty.{1}) (fun _ => k) (fun _ => PUnit)
      (fun _ => 1) (fun v => v.elim) (fun _ => 1) (fun v => v.elim) := by
  intro a b _ _ ha hb _
  have h1 : ∀ c : (SeparableClosure k ≃ₐ[k] SeparableClosure k) →
      G.obj (CommAlgCat.of k (SeparableClosure k)),
      AlgebraicGroup.IsCocycle G (MonoidHom.id _) c → ∀ σ, c σ = 1 := by
    intro c hc σ
    have h := hc 1 1
    rw [mul_one] at h
    have hX : (G.map (CommAlgCat.ofHom (((MonoidHom.id _) 1 :
        SeparableClosure k ≃ₐ[k] SeparableClosure k) : SeparableClosure k →ₐ[k]
          SeparableClosure k))).hom (c 1) = c 1 :=
      congrArg (fun f : G.obj _ ⟶ G.obj _ => f.hom (c 1)) (G.map_id _)
    rw [Subsingleton.elim σ 1]
    exact mul_left_cancel ((h.trans (congrArg (c 1 * ·) hX)).symm.trans (mul_one _).symm)
  exact ⟨1, fun σ => by simp only [h1 b hb σ, inv_one, h1 a ha σ, mul_one, MonoidHom.id_apply,
    map_one]⟩

/-- Every cocycle is cohomologous to itself (`m = 1`).
Catalogue: nt-def-hasse-principle-for-algebraic-groups. -/
theorem cohomologous_refl {k : Type u} [Field k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
    {L : Type u} [Field L] [Algebra k L] {Γ : Type*} [Group Γ] (ρ : Γ →* (L ≃ₐ[k] L))
    (a : Γ → G.obj (CommAlgCat.of k L)) : AlgebraicGroup.Cohomologous G ρ a a :=
  ⟨1, fun σ => by simp only [inv_one, one_mul, map_one, mul_one]⟩

namespace TorusSanity

/-- The constant functor `R ↦ ℤ` (not representable: it is not a point at `R = 0`). (Helper.) -/
def constZ (k : Type u) [Field k] : CommAlgCat.{u} k ⥤ CommGrpCat.{u} :=
  (Functor.const _).obj (CommGrpCat.of (ULift (Multiplicative ℤ)))

/-- The trivial group functor `R ↦ 1`. (Helper.) -/
def trivGp (k : Type u) [Field k] : CommAlgCat.{u} k ⥤ CommGrpCat.{u} :=
  (Functor.const _).obj (CommGrpCat.of PUnit)

end TorusSanity

open TorusSanity

/-- The constant functor `ℤ` is not algebraic: a representable functor is a point at `R = 0`.
Catalogue: nt-def-ext-groups-of-algebraic-group-schemes-over-a-field. -/
theorem not_isAlgebraic_constZ {k : Type u} [Field k] :
    ¬ AlgebraicGroup.IsAlgebraic (constZ k) := by
  rintro ⟨X, -, -, ⟨e⟩⟩
  let R : CommAlgCat k := CommAlgCat.of k PUnit
  have hs : Subsingleton
      (((AlgebraicGeometry.algSpec (CommRingCat.of k)).rightOp ⋙ yoneda.obj X).obj R) :=
    ⟨fun f g => Over.OverMorphism.ext (AlgebraicGeometry.specPUnitIsInitial.hom_ext _ _)⟩
  have hz := (e.app R).toEquiv.subsingleton
  have h := @Subsingleton.elim _ hz (ULift.up (Multiplicative.ofAdd (0 : ℤ)))
    (ULift.up (Multiplicative.ofAdd 1))
  have := congrArg (fun x : ULift (Multiplicative ℤ) => Multiplicative.toAdd x.down) h
  exact zero_ne_one this

/-- On `𝔾_m(L) = Lˣ`, `σ ∈ Gal(L/k)` acts by `σ` itself (not trivially, not by `σ⁻¹`).
Catalogue: nt-not-notation-h-r-k-a-for-galois-cohomology-of-an-algebraic-group. -/
theorem pointsRep_gm_action {k L : Type} [Field k] [Field L] [Algebra k L] (σ : L ≃ₐ[k] L)
    (x : Lˣ) :
    (AlgebraicGroup.pointsRep (AlgebraicGroup.commMultiplicativeGroup k) L).ρ σ
      (Additive.ofMul x) = Additive.ofMul (Units.map (σ : L →* L) x) :=
  rfl

/-- `X_*(T)` over `L = k` is Canon's base-level `AffineGroupScheme.cocharacterGroup T`.
Catalogue: nt-def-t-r-s-x-t-z-e-s. -/
theorem nonempty_cocharacterGroup_addEquiv {k : Type u} [Field k]
    (T : CommAlgCat.{u} k ⥤ CommGrpCat.{u}) :
    Nonempty (AlgebraicGroup.cocharacterGroup T (CommAlgCat.of k k) ≃+
      Additive (AffineGroupScheme.cocharacterGroup T)) := by
  have hu : ∀ {R : CommAlgCat.{u} k} (f g : CommAlgCat.of k k ⟶ R), f = g := fun f g =>
    CommAlgCat.hom_ext (Subsingleton.elim _ _)
  let u (R : CommAlgCat.{u} k) : Under (CommAlgCat.of k k) :=
    Under.mk (CommAlgCat.ofHom (Algebra.ofId k R))
  refine ⟨{
    toFun := fun μ => Additive.ofMul ⟨fun R => MonoidHom.toAdditive.symm (μ.app (u R)).hom,
      fun R S φ x => ConcreteCategory.congr_hom
        (μ.naturality (Under.homMk φ (hu _ _) : u R ⟶ u S)) (Additive.ofMul x)⟩
    invFun := fun η =>
      { app := fun X => AddCommGrpCat.ofHom (MonoidHom.toAdditive (η.toMul.1 X.right))
        naturality := fun X Y f => by
          ext x
          exact η.toMul.2 X.right Y.right f.right x.toMul }
    left_inv := fun μ => by
      ext X x
      obtain ⟨⟨⟨⟩⟩, R, f⟩ := X
      obtain rfl := hu f (CommAlgCat.ofHom (Algebra.ofId k R))
      rfl
    right_inv := fun η => rfl
    map_add' := fun μ ν => rfl }⟩

/-- `X^*(T)` over `L = k` is Canon's base-level `AffineGroupScheme.characterGroup`.
Catalogue: nt-con-cup-product-pairing-between-x-t-and-t-a-s-t-r-s. -/
theorem nonempty_characterGroup_addEquiv {k : Type u} [Field k]
    (T : CommAlgCat.{u} k ⥤ CommGrpCat.{u}) :
    Nonempty (AlgebraicGroup.characterGroup T (CommAlgCat.of k k) ≃+
      Additive (AffineGroupScheme.characterGroup (T ⋙ forget₂ CommGrpCat GrpCat))) := by
  have hu : ∀ {R : CommAlgCat.{u} k} (f g : CommAlgCat.of k k ⟶ R), f = g := fun f g =>
    CommAlgCat.hom_ext (Subsingleton.elim _ _)
  let u (R : CommAlgCat.{u} k) : Under (CommAlgCat.of k k) :=
    Under.mk (CommAlgCat.ofHom (Algebra.ofId k R))
  refine ⟨{
    toFun := fun χ => Additive.ofMul ⟨fun R => MonoidHom.toAdditive.symm (χ.app (u R)).hom,
      fun R S φ x => ConcreteCategory.congr_hom
        (χ.naturality (Under.homMk φ (hu _ _) : u R ⟶ u S)) (Additive.ofMul x)⟩
    invFun := fun η =>
      { app := fun X => AddCommGrpCat.ofHom (MonoidHom.toAdditive (η.toMul.1 X.right))
        naturality := fun X Y f => by
          ext x
          exact η.toMul.2 X.right Y.right f.right x.toMul }
    left_inv := fun χ => by
      ext X x
      obtain ⟨⟨⟨⟩⟩, R, f⟩ := X
      obtain rfl := hu f (CommAlgCat.ofHom (Algebra.ofId k R))
      rfl
    right_inv := fun η => rfl
    map_add' := fun χ ψ => rfl }⟩

section SIntegerPoints

variable {K : Type u} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))

/-- `T(R_S) = X_*(T) ⊗ E_S` vanishes for the trivial group (it is not `E_S` itself).
Catalogue: nt-def-t-r-s-x-t-z-e-s. -/
theorem sIntegerPoints_trivGp_subsingleton :
    Subsingleton (NumberField.sIntegerPoints (trivGp K) S) := by
  refine ⟨fun a b => ?_⟩
  have key : ∀ z : NumberField.sIntegerPoints (trivGp K) S, z = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul x y =>
      have : x = 0 := by ext R t; rfl
      rw [this, TensorProduct.zero_tmul]
    | add x y hx hy => rw [hx, hy, add_zero]
  rw [key a, key b]

/-- `-1 ∈ E_S`: it is a unit of `𝒪_K`. (Helper.) -/
theorem TorusSanity.neg_one_mem_sUnitsLimit : (-1 : (SeparableClosure K)ˣ) ∈
    NumberField.sUnitsLimit K S := by
  let F : NumberField.FiniteSubext K S := ⟨⊥, bot_le, inferInstance⟩
  refine (le_iSup (fun F : NumberField.FiniteSubext K S =>
    ((NumberField.primesAbove F.1 S).unit F.1).map
      (Units.map (F.1.val : F.1 →* SeparableClosure K))) F) ⟨-1, fun v _ => ?_, ?_⟩
  · rw [Units.val_neg, Units.val_one, Valuation.map_neg, map_one]
  · exact Units.ext <| by
      simp only [Units.coe_map, Units.val_neg, Units.val_one, MonoidHom.coe_coe, map_neg, map_one]

/-- For `𝔾_m`, `T(R_S) → T(𝔸_S)` sends `𝟙 ⊗ e` to `e ∈ E_S ⊆ 𝔸_Sˣ`: the
identity cocharacter applied to the `S`-unit.
Catalogue: nt-def-t-r-s-x-t-z-e-s. -/
theorem sIntegerPointsToAdelicPoints_gm_tmul (e : Additive (NumberField.sUnitsLimit K S)) :
    NumberField.sIntegerPointsToAdelicPoints (AlgebraicGroup.commMultiplicativeGroup K) S
      (𝟙 _ ⊗ₜ e) = NumberField.sUnitsToAdeleUnits S e :=
  rfl

/-- `E_S ⊆ K_Sˣ`: an `S`-unit of a finite `F ⊆ K_S` is a unit of `K_S`. (Helper.) -/
theorem TorusSanity.sUnitsLimit_le_range :
    NumberField.sUnitsLimit K S ≤ (Units.map ((NumberField.maximalExtensionRamifiedIn K S).val :
      NumberField.maximalExtensionRamifiedIn K S →* SeparableClosure K)).range :=
  iSup_le fun F => Subgroup.map_le_iff_le_comap.2 fun y _ =>
    ⟨Units.map (IntermediateField.inclusion F.2.1 :
      F.1 →* NumberField.maximalExtensionRamifiedIn K S) y, Units.ext rfl⟩

/-- `E_S → 𝔸_Sˣ` is injective (so `E_S ⊆ K_Sˣ ↪ 𝔸_Sˣ`). (Helper.) -/
theorem TorusSanity.sUnitsToAdeleUnits_injective :
    Function.Injective (NumberField.sUnitsToAdeleUnits S) := by
  intro x y h
  have h' := congrArg (fun t : (NumberField.SAdeleLimit S)ˣ => (t : NumberField.SAdeleLimit S))
    (show (Additive.toMul (NumberField.sUnitsToAdeleUnits S x) : (NumberField.SAdeleLimit S)ˣ) =
      Additive.toMul (NumberField.sUnitsToAdeleUnits S y) from congrArg Additive.toMul h)
  have hinj := Algebra.TensorProduct.includeRight_injective (R := K)
    (A := NumberField.SAdeleRing K S) (B := NumberField.maximalExtensionRamifiedIn K S)
    (RingHom.injective _) h'
  have h2 := congrArg (fun t : NumberField.maximalExtensionRamifiedIn K S =>
    (t : SeparableClosure K)) hinj
  have hx := MonoidHom.apply_ofInjective_symm (Units.map_injective
    (f := ((NumberField.maximalExtensionRamifiedIn K S).val :
      NumberField.maximalExtensionRamifiedIn K S →* SeparableClosure K)) Subtype.val_injective)
  have key : ∀ z : NumberField.sUnitsLimit K S,
      (((NumberField.sUnitsToUnits S z : (NumberField.maximalExtensionRamifiedIn K S)ˣ) :
        NumberField.maximalExtensionRamifiedIn K S) : SeparableClosure K) =
        ((z : (SeparableClosure K)ˣ) : SeparableClosure K) := fun z =>
    congrArg (fun t : (SeparableClosure K)ˣ => (t : SeparableClosure K))
      (hx (Subgroup.inclusion (TorusSanity.sUnitsLimit_le_range S) z))
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  exact (key _).symm.trans (h2.trans (key _))

/-- `T(R_S)` sees the `S`-units: for `𝔾_m`, `𝟙 ⊗ (-1) ≠ 0` (zero for `E_S` trivial).
Catalogue: nt-def-t-r-s-x-t-z-e-s. -/
theorem gm_tmul_neg_one_ne_zero :
    (𝟙 _ ⊗ₜ Additive.ofMul (⟨-1, TorusSanity.neg_one_mem_sUnitsLimit S⟩ :
      NumberField.sUnitsLimit K S) :
        NumberField.sIntegerPoints (AlgebraicGroup.commMultiplicativeGroup K) S) ≠ 0 := by
  intro h
  have h1 := congrArg (NumberField.sIntegerPointsToAdelicPoints _ S) h
  rw [sIntegerPointsToAdelicPoints_gm_tmul, map_zero,
    ← map_zero (NumberField.sUnitsToAdeleUnits S)] at h1
  have h2 := congrArg (fun x : Additive (NumberField.sUnitsLimit K S) =>
    (((Additive.toMul x : NumberField.sUnitsLimit K S) : (SeparableClosure K)ˣ) :
      SeparableClosure K)) (TorusSanity.sUnitsToAdeleUnits_injective S h1)
  simp only [toMul_ofMul, Units.val_neg, Units.val_one, toMul_zero, OneMemClass.coe_one] at h2
  have : CharZero (SeparableClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (SeparableClosure K)).injective
  exact (by norm_num : (-1 : SeparableClosure K) ≠ 1) h2

/-- `T(R_S) → T(𝔸_S)/T(R_S)` is zero: the quotient kills the image of `T(R_S)`.
Catalogue: nt-con-cup-product-pairing-between-x-t-and-t-a-s-t-r-s. -/
theorem adelicPointsModSIntegerPoints_mk_map (T : CommAlgCat.{u} K ⥤ CommGrpCat.{u})
    (x : NumberField.sIntegerPoints T S) :
    (QuotientAddGroup.mk (NumberField.sIntegerPointsToAdelicPoints T S x) :
      NumberField.adelicPointsModSIntegerPoints T S) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).2 ⟨x, rfl⟩

/-- The class of `t ∈ T(𝔸_S)` vanishes exactly when `t` comes from `T(R_S)` (quotient by the
image, not by `0` or by everything).
Catalogue: nt-con-cup-product-pairing-between-x-t-and-t-a-s-t-r-s. -/
theorem adelicPointsModSIntegerPoints_mk_eq_zero_iff (T : CommAlgCat.{u} K ⥤ CommGrpCat.{u})
    (t : (Under.forget _ ⋙ T ⋙ CommGrpCat.toAddCommGrp).obj (NumberField.sAdeleLimitUnder S)) :
    (QuotientAddGroup.mk t : NumberField.adelicPointsModSIntegerPoints T S) = 0 ↔
      ∃ x, NumberField.sIntegerPointsToAdelicPoints T S x = t :=
  QuotientAddGroup.eq_zero_iff t

omit [NumberField K] in
/-- The identity character of `𝔾_m` is `G_S`-fixed.
Catalogue: nt-con-cup-product-pairing-between-x-t-and-t-a-s-t-r-s. -/
theorem characterRep_gm_id (σ : NumberField.GaloisGroupRamifiedIn K S) :
    (NumberField.characterRep (AlgebraicGroup.commMultiplicativeGroup K) S).ρ σ (𝟙 _) = 𝟙 _ :=
  rfl

omit [NumberField K] in
/-- `σ ∈ G_S` acts on `χ ∈ X^*(T)` by reindexing along `σ : K_S → K_S`: the component of `σχ`
at `(A, φ)` is that of `χ` at `(A, φ ∘ σ)` (not `χ` itself).
Catalogue: nt-con-cup-product-pairing-between-x-t-and-t-a-s-t-r-s. -/
theorem characterRep_app (T : CommAlgCat.{u} K ⥤ CommGrpCat.{u})
    (σ : NumberField.GaloisGroupRamifiedIn K S) (χ : NumberField.characterRep T S)
    (A : Under (CommAlgCat.of K (NumberField.maximalExtensionRamifiedIn K S))) :
    ((NumberField.characterRep T S).ρ σ χ).app A = χ.app ((Under.map (CommAlgCat.ofHom
      (σ : NumberField.maximalExtensionRamifiedIn K S →ₐ[K] _))).obj A) :=
  rfl

omit [NumberField K] in
/-- `σ ∈ G_S` acts on `μ ∈ X_*(T)` by reindexing along `σ : K_S → K_S`.
Catalogue: nt-con-cup-product-pairing-between-x-t-and-t-a-s-t-r-s. -/
theorem cocharacterRep_app (T : CommAlgCat.{u} K ⥤ CommGrpCat.{u})
    (σ : NumberField.GaloisGroupRamifiedIn K S) (μ : NumberField.cocharacterRep T S)
    (A : Under (CommAlgCat.of K (NumberField.maximalExtensionRamifiedIn K S))) :
    ((NumberField.cocharacterRep T S).ρ σ μ).app A = μ.app ((Under.map (CommAlgCat.ofHom
      (σ : NumberField.maximalExtensionRamifiedIn K S →ₐ[K] _))).obj A) :=
  rfl

/-- `σ ∈ G_S` acts on `𝔾_m(𝔸_S) = 𝔸_Sˣ` by `Units.map (id ⊗ σ)`.
Catalogue: nt-con-cup-product-pairing-between-x-t-and-t-a-s-t-r-s. -/
theorem adelicPointsRep_gm_apply (σ : NumberField.GaloisGroupRamifiedIn K S)
    (x : (NumberField.SAdeleLimit S)ˣ) :
    (NumberField.adelicPointsRep (AlgebraicGroup.commMultiplicativeGroup K) S).ρ σ
      (Additive.ofMul x) = Additive.ofMul (Units.map (Algebra.TensorProduct.map
        (AlgHom.id K (NumberField.SAdeleRing K S)) σ.toAlgHom).toMonoidHom x) :=
  rfl

/-- For `𝔾_m`, `σ(𝟙 ⊗ e) = 𝟙 ⊗ σe` on `T(R_S)`: `σ` acts on `E_S` as PoitouTate's `sUnitsRep`.
Catalogue: nt-con-cup-product-pairing-between-x-t-and-t-a-s-t-r-s. -/
theorem sIntegerPointsRep_gm_tmul (σ : NumberField.GaloisGroupRamifiedIn K S)
    (e : Additive (NumberField.sUnitsLimit K S)) :
    (NumberField.sIntegerPointsRep (AlgebraicGroup.commMultiplicativeGroup K) S).ρ σ
      (𝟙 _ ⊗ₜ e) = (𝟙 _ ⊗ₜ (NumberField.sUnitsRep K S).ρ σ e :
        NumberField.sIntegerPoints (AlgebraicGroup.commMultiplicativeGroup K) S) :=
  rfl

/-- `T(R_S) → T(𝔸_S)` is `G_S`-equivariant.
Catalogue: nt-con-cup-product-pairing-between-x-t-and-t-a-s-t-r-s. -/
theorem sIntegerPointsToAdelicPoints_rep (T : CommAlgCat.{u} K ⥤ CommGrpCat.{u})
    (σ : NumberField.GaloisGroupRamifiedIn K S) (x : NumberField.sIntegerPoints T S) :
    NumberField.sIntegerPointsToAdelicPoints T S ((NumberField.sIntegerPointsRep T S).ρ σ x) =
      (NumberField.adelicPointsRep T S).ρ σ (NumberField.sIntegerPointsToAdelicPoints T S x) :=
  Representation.IntertwiningMap.isIntertwining _ _
    (NumberField.sIntegerPointsToAdelicPointsIntertwining T S) σ x

/-- On `T(𝔸_S)/T(R_S)`, `σ[t] = [σt]`: `G_S` acts on classes through `T(𝔸_S)`.
Catalogue: nt-con-cup-product-pairing-between-x-t-and-t-a-s-t-r-s. -/
theorem adelicPointsModSIntegerPointsRep_mk (T : CommAlgCat.{u} K ⥤ CommGrpCat.{u})
    (σ : NumberField.GaloisGroupRamifiedIn K S)
    (t : (Under.forget _ ⋙ T ⋙ CommGrpCat.toAddCommGrp).obj (NumberField.sAdeleLimitUnder S)) :
    (NumberField.adelicPointsModSIntegerPointsRep T S).ρ σ (Submodule.Quotient.mk t) =
      Submodule.Quotient.mk ((NumberField.adelicPointsRep T S).ρ σ t) :=
  rfl

end SIntegerPoints

/-- The image of the identity component of `T(𝔸_K)` lies in `Π_K(T)`: the quotient map is
continuous for the quotient topology.
Catalogue: nt-def-k-t. -/
theorem image_connectedComponent_subset_adelicQuotientIdentityComponent {K : Type u} [Field K]
    [NumberField K] (T : CommAlgCat.{u} K ⥤ CommGrpCat.{u}) :
    QuotientGroup.mk '' @connectedComponent _
      (AlgebraicGroup.pointsTopology T (CommAlgCat.of K (NumberField.AdeleRing (𝓞 K) K))) 1 ⊆
      NumberField.adelicQuotientIdentityComponent T := by
  let t := AlgebraicGroup.pointsTopology T (CommAlgCat.of K (NumberField.AdeleRing (𝓞 K) K))
  let _ : TopologicalSpace (T.obj (CommAlgCat.of K (NumberField.AdeleRing (𝓞 K) K))) := t
  let _ : TopologicalSpace (T.obj (CommAlgCat.of K (NumberField.AdeleRing (𝓞 K) K)) ⧸
      (T.map (CommAlgCat.ofHom (Algebra.ofId K (NumberField.AdeleRing (𝓞 K) K)))).hom.range) :=
    TopologicalSpace.coinduced QuotientGroup.mk t
  exact continuous_coinduced_rng.image_connectedComponent_subset 1

namespace TorusSanity

/-- Continuous cohomology in degree `0` is nonzero when some `a ≠ 0` is fixed by `G`. (Helper.) -/
theorem nontrivial_inhomogeneousCohomology_zero_of_fixed {k G : Type} [CommRing k] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (A : Rep.{0} k G)
    [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul k A]
    (hA : Continuous fun p : G × A => A.ρ p.1 p.2) (a : A) (ha0 : a ≠ 0)
    (ha : ∀ g, A.ρ g a = a) :
    Nontrivial (ContinuousCohomology.inhomogeneousCohomology A hA 0) := by
  let K := ContinuousCohomology.inhomogeneousCochains A hA
  let c : C(Fin 0 → G, A) := ContinuousMap.const _ a
  have hc : (K.d 0 1).hom c = 0 := by
    refine ContinuousMap.ext fun g => ?_
    change (_root_.inhomogeneousCochains.d A 0).hom (⇑c) g = 0
    rw [_root_.inhomogeneousCochains.d_hom_apply]
    simp only [Fin.isValue, ContinuousMap.const_apply, ha, Nat.reduceAdd, Finset.univ_unique,
      Fin.default_eq_zero, Fin.val_eq_zero, zero_add, pow_one, neg_smul, one_smul,
      Finset.sum_neg_distrib, Finset.sum_const, Finset.card_singleton, add_neg_cancel, c]
  let z := K.cyclesMk (i := 0) c 1 (by simp only [CochainComplex.next, zero_add]) hc
  have hz : z ≠ 0 := fun h => by
    have := K.i_cyclesMk (i := 0) c 1 (by simp only [CochainComplex.next, zero_add]) hc
    rw [show K.cyclesMk (i := 0) c 1 _ hc = z from rfl, h, map_zero] at this
    exact ha0 (congrArg (fun f : C(Fin 0 → G, A) => f default) this.symm)
  have _ : Nontrivial ((forget₂ (ModuleCat k) Ab).obj (K.cycles 0)) := ⟨⟨z, 0, hz⟩⟩
  exact (asIso (K.homologyπ 0)).symm.toLinearEquiv.toEquiv.nontrivial

end TorusSanity

open TorusSanity

/-- `H⁰(G_S, 𝔾_a) ≠ 0`: `1 ∈ K_S` is fixed by `G_S`, so degree `0` is the invariants of
`X(K_S)` (a degree shift, or coefficients without invariants, would make it vanish).
Catalogue: nt-not-cohomology-notation-h-r-gs-x-and-h-r-kv-x-for-algebraic-grou. -/
theorem cohomologyRamifiedIn_additiveGroup_zero_nontrivial (K : Type) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K))) :
    Nontrivial (NumberField.cohomologyRamifiedIn (additiveGroup K) S 0) := by
  let P := AlgebraicGroup.pointsRep (additiveGroup K) (NumberField.maximalExtensionRamifiedIn K S)
  let a : P :=
    Additive.ofMul (Multiplicative.ofAdd (1 : NumberField.maximalExtensionRamifiedIn K S))
  have ha0 : a ≠ 0 := fun h => one_ne_zero (α := NumberField.maximalExtensionRamifiedIn K S) h
  have hfix : ∀ g, P.ρ g a = a := fun g =>
    congrArg (fun x => Additive.ofMul (Multiplicative.ofAdd x)) (map_one g)
  have ha : a ∈ P.discretePart.toSubmodule := ⟨⊤, fun h _ => hfix h⟩
  let M := Rep.toDiscreteRep.obj P
  let _ : TopologicalSpace M.obj := ⊥
  have _ : DiscreteTopology M.obj := ⟨rfl⟩
  have _ : ∀ [SMul ℤ M.obj], ContinuousConstSMul ℤ M.obj :=
    ⟨fun _ => continuous_of_discreteTopology⟩
  refine nontrivial_inhomogeneousCohomology_zero_of_fixed _ _
    (⟨a, ha⟩ : P.discretePart.toSubmodule)
    (fun h => ha0 (congrArg Subtype.val h)) fun g => Subtype.ext (hfix g)

namespace TorusSanity

/-- The coordinate `t : 𝔾_m → 𝔸¹` as a regular function. (Helper.) -/
def gmCoord (k : Type u) [Field k] :
    AlgebraicGroup.commMultiplicativeGroup k ⋙ forget CommGrpCat ⟶ forget (CommAlgCat k) where
  app R := TypeCat.ofHom fun u => ((show (R : Type u)ˣ from u) : R)
  naturality _ _ _ := rfl

/-- The coordinate `t` is continuous on `𝔾_m(k)`. (Helper.) -/
theorem continuous_gmCoord {k : Type u} [Field k] [TopologicalSpace k] :
    @Continuous _ k (AlgebraicGroup.pointsTopology (AlgebraicGroup.commMultiplicativeGroup k)
      (CommAlgCat.of k k)) _
      (fun u : (AlgebraicGroup.commMultiplicativeGroup k).obj (CommAlgCat.of k k) =>
        ((show kˣ from u) : k)) :=
  continuous_iff_le_induced.2 (iInf_le_of_le (gmCoord k) le_rfl)

/-- `Π_k(𝔾_m) = 1` for a totally disconnected field `k`. (Helper.) -/
theorem pointsIdentityComponent_gm_of_totallyDisconnected {k : Type u} [Field k]
    [TopologicalSpace k] [TotallyDisconnectedSpace k] :
    AlgebraicGroup.pointsIdentityComponent (AlgebraicGroup.commMultiplicativeGroup k) = {1} := by
  let _ := AlgebraicGroup.pointsTopology (AlgebraicGroup.commMultiplicativeGroup k)
    (CommAlgCat.of k k)
  refine Set.eq_singleton_iff_unique_mem.2 ⟨mem_connectedComponent, fun x hx => ?_⟩
  have hp := (isPreconnected_connectedComponent (x := x)).image _
    (continuous_gmCoord (k := k)).continuousOn
  have h := isTotallyDisconnected_of_totallyDisconnectedSpace _ _ subset_rfl hp
    ⟨x, mem_connectedComponent, rfl⟩
    ⟨1, connectedComponent_eq hx ▸ mem_connectedComponent, rfl⟩
  exact Units.ext h

end TorusSanity

/-- Test (Milne): `Π_{ℚ_p}(𝔾_m) = 1`.
Catalogue: nt-def-k-t. -/
theorem pointsIdentityComponent_gm_padic (p : ℕ) [Fact p.Prime] :
    AlgebraicGroup.pointsIdentityComponent (AlgebraicGroup.commMultiplicativeGroup ℚ_[p]) = {1} :=
  pointsIdentityComponent_gm_of_totallyDisconnected

/-- Test (Milne), one inclusion: `Π_ℝ(𝔾_m) ⊆ ℝ_{>0}`.
Catalogue: nt-def-k-t. -/
theorem pointsIdentityComponent_gm_real_subset :
    ∀ x ∈ AlgebraicGroup.pointsIdentityComponent (AlgebraicGroup.commMultiplicativeGroup ℝ),
      0 < ((show ℝˣ from x) : ℝ) := by
  let _ := AlgebraicGroup.pointsTopology (AlgebraicGroup.commMultiplicativeGroup ℝ)
    (CommAlgCat.of ℝ ℝ)
  intro x hx
  have hp := (isPreconnected_connectedComponent (x := 1)).image _
    (continuous_gmCoord (k := ℝ)).continuousOn
  by_contra hneg
  push Not at hneg
  obtain ⟨y, -, hy⟩ := hp.Icc_subset ⟨x, hx, rfl⟩ ⟨1, mem_connectedComponent, rfl⟩
    ⟨hneg, zero_le_one⟩
  exact (show ℝˣ from y).ne_zero hy

/-- For `Γ = Gal(k^s/k)`, `ρ = id`, `IsCocycle` is Canon's crossed-homomorphism identity for the
Galois action `σ • x = G(σ)(x)` of `Canon.AlgebraicGeometry.Variety.Descent`.
Catalogue: nt-def-hasse-principle-for-algebraic-groups. -/
theorem isCocycle_id_iff {k : Type u} [Field k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
    (a : (SeparableClosure k ≃ₐ[k] SeparableClosure k) →
      G.obj (CommAlgCat.of k (SeparableClosure k))) :
    AlgebraicGroup.IsCocycle G (MonoidHom.id _) a ↔ ∀ σ τ, a (σ * τ) = a σ * σ • a τ :=
  Iff.rfl

/-- For `Γ = Gal(k^s/k)`, `ρ = id`, `Cohomologous` is Canon's
`ContinuousCrossedHom.Cohomologous`.
Catalogue: nt-def-hasse-principle-for-algebraic-groups. -/
theorem cohomologous_id_iff {k : Type u} [Field k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
    (a b : ContinuousCrossedHom (SeparableClosure k ≃ₐ[k] SeparableClosure k)
      (G.obj (CommAlgCat.of k (SeparableClosure k)))) :
    AlgebraicGroup.Cohomologous G (MonoidHom.id _) a.toFun b.toFun ↔ a.Cohomologous b :=
  Iff.rfl

namespace TorusSanity

/-- `𝔾_m` over `ℚ` as a group-valued functor. (Helper.) -/
abbrev gmQ : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} :=
  AlgebraicGroup.commMultiplicativeGroup ℚ ⋙ forget₂ _ _

/-- The constant group functor `R ↦ ℤ/2` over `ℝ` (trivial Galois action). (Helper.) -/
def constZModTwoReal : CommAlgCat.{0} ℝ ⥤ GrpCat.{0} :=
  (Functor.const _).obj (GrpCat.of (Multiplicative (ZMod 2)))

end TorusSanity

/-- The constant cochain `2` is not a cocycle (`a(1·1) = a(1)·a(1)` forces `a(1) = 1`).
Catalogue: nt-def-hasse-principle-for-algebraic-groups. -/
theorem not_isCocycle_const_two :
    ¬ AlgebraicGroup.IsCocycle gmQ (MonoidHom.id (ℚ ≃ₐ[ℚ] ℚ))
      (fun _ => (Units.mk0 (2 : ℚ) two_ne_zero : ℚˣ)) := fun h => by
  have h11 := congrArg Units.val (h 1 1)
  change (2 : ℚ) = 2 * 2 at h11
  norm_num at h11

/-- Over `ℚ`, the constant cochains `1` and `2` of `𝔾_m` are not cohomologous.
Catalogue: nt-def-hasse-principle-for-algebraic-groups. -/
theorem not_cohomologous_one_two :
    ¬ AlgebraicGroup.Cohomologous gmQ (MonoidHom.id (ℚ ≃ₐ[ℚ] ℚ))
      (fun _ => (1 : ℚˣ)) (fun _ => (Units.mk0 (2 : ℚ) two_ne_zero : ℚˣ)) := by
  rintro ⟨m, hm⟩
  have h1 : (Units.mk0 (2 : ℚ) two_ne_zero : ℚˣ) =
      (show ℚˣ from m)⁻¹ * 1 * (show ℚˣ from m) :=
    hm 1
  rw [mul_one, inv_mul_cancel, Units.ext_iff] at h1
  norm_num at h1

/-- The Hasse principle fails for `ℤ/2` over `ℝ` with no places: the quadratic character of
`ℝ(i) = ℂ` is a continuous cocycle that is not cohomologous to the trivial one.
Catalogue: nt-def-hasse-principle-for-algebraic-groups. -/
theorem not_hasHassePrinciple_constZModTwoReal :
    ¬ AlgebraicGroup.HasHassePrinciple constZModTwoReal (V := PEmpty.{1}) (fun _ => ℝ)
      (fun _ => PUnit) (fun _ => 1) (fun v => v.elim) (fun _ => 1) (fun v => v.elim) := by
  classical
  intro hH
  have : CharZero (SeparableClosure ℝ) :=
    charZero_of_injective_algebraMap (algebraMap ℝ (SeparableClosure ℝ)).injective
  obtain ⟨i, hi⟩ := IsSepClosed.exists_pow_nat_eq (k := SeparableClosure ℝ) (-1) 2
  have hne : -i ≠ i := fun h => by
    have h2 : i = 0 := by
      have : (2 : SeparableClosure ℝ) * i = 0 := by
        rw [two_mul]; nth_rw 1 [← h]; exact neg_add_cancel i
      exact (mul_eq_zero.1 this).resolve_left two_ne_zero
    rw [h2] at hi
    norm_num at hi
  have hσ : ∀ σ : SeparableClosure ℝ ≃ₐ[ℝ] SeparableClosure ℝ,
      σ i = i ∨ σ i = -i := fun σ =>
    sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, hi, map_neg, map_one])
  have hirr : Irreducible (Polynomial.X ^ 2 + Polynomial.C 1 : Polynomial ℝ) := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx => ?_
    · rw [Polynomial.natDegree_X_pow_add_C, Finset.mem_Icc]
      omega
    · have : x ^ 2 + 1 = 0 := by simpa only [Polynomial.IsRoot, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] using hx
      nlinarith [sq_nonneg x]
  have hmin : Polynomial.X ^ 2 + Polynomial.C 1 = minpoly ℝ i :=
    minpoly.eq_of_irreducible_of_monic hirr (by simp only [map_add, map_pow, Polynomial.aeval_X,
      map_one, hi, neg_add_cancel])
      (Polynomial.monic_X_pow_add_C _ two_ne_zero)
  have : IsGalois ℝ (SeparableClosure ℝ) := IsSepClosure.isGalois
  have : Algebra.IsIntegral ℝ (SeparableClosure ℝ) := Algebra.IsAlgebraic.isIntegral
  obtain ⟨σ₀, hσ₀⟩ :=
    minpoly.exists_algEquiv_of_root (K := ℝ) (L := SeparableClosure ℝ)
      (Algebra.IsIntegral.isIntegral i).isAlgebraic (x := -i)
      (by rw [← hmin]; simp only [map_add, map_pow, Polynomial.aeval_X, map_one, even_two,
        Even.neg_pow, hi, neg_add_cancel])
  have hσ₀i : σ₀ i ≠ i := fun h => hne (by rw [map_neg, h] at hσ₀; exact hσ₀)
  let a : (SeparableClosure ℝ ≃ₐ[ℝ] SeparableClosure ℝ) → Multiplicative (ZMod 2) :=
    fun σ => if σ i = i then 1 else Multiplicative.ofAdd 1
  have hU : IsOpen {σ : SeparableClosure ℝ ≃ₐ[ℝ] SeparableClosure ℝ | σ i = i} :=
    stabilizer_isOpen_of_isIntegral i
  have hcl : IsClosed {σ : SeparableClosure ℝ ≃ₐ[ℝ] SeparableClosure ℝ | σ i = i} :=
    OpenSubgroup.isClosed ⟨MulAction.stabilizer _ i, hU⟩
  have hca : @Continuous _ _ _ ⊥ a := by
    let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
    show Continuous fun σ : SeparableClosure ℝ ≃ₐ[ℝ] SeparableClosure ℝ =>
      if σ i = i then (1 : Multiplicative (ZMod 2)) else Multiplicative.ofAdd 1
    refine continuous_if (fun σ hσ => ?_) continuousOn_const continuousOn_const
    rw [(IsClopen.frontier_eq ⟨hcl, hU⟩)] at hσ
    exact hσ.elim
  have hcoc : AlgebraicGroup.IsCocycle constZModTwoReal (MonoidHom.id _) a := fun σ τ => by
    change a (σ * τ) = a σ * a τ
    simp only [a, AlgEquiv.mul_apply]
    rcases hσ σ with h1 | h1 <;> rcases hσ τ with h2 | h2 <;>
      simp only [h1, h2, map_neg, hne, neg_neg, if_true, if_false] <;> rfl
  have h := hH a 1 hca (@continuous_const _ _ _ ⊥ _) hcoc
    (fun σ τ => (mul_one (1 : Multiplicative (ZMod 2))).symm) (fun v => v.elim)
  obtain ⟨m, hm⟩ := h
  have := hm σ₀
  change (1 : Multiplicative (ZMod 2)) =
    (show Multiplicative (ZMod 2) from m)⁻¹ * a σ₀ *
      (show Multiplicative (ZMod 2) from m) at this
  rw [mul_comm, ← mul_assoc, mul_inv_cancel, one_mul] at this
  simp only [a, hσ₀i, if_false] at this
  exact absurd this (by decide)

