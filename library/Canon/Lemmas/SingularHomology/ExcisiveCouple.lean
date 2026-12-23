/-
Integral singular chains of an excisive couple.
-/
import Canon.AlgebraicTopology.CellularHomology.Axiomatic
import Canon.AlgebraicTopology.SingularChain
import Canon.Lemmas.SingularCohomology.Simplex
import Canon.Lemmas.SingularHomology.IntegralChains
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# Chains of an excisive couple

Let `S` and `T` be subsets of a topological space.  The integral singular chains of the subspace
`S ∪ T` that are sums of a chain of `S` and a chain of `T` form a subcomplex, and `{S, T}` is an
excisive couple when its inclusion into the chains of `S ∪ T` is a quasi-isomorphism
(`TopCat.IsExcisiveCouple`).  The complex of the chains of `S ∪ T` modulo these sums is then
acyclic, and since it is free with basis the simplices that lie neither in `S` nor in `T`, it is
contractible: there is an operator `D` raising the degree by one that vanishes on the sums and for
which `1 - ∂ D - D ∂` takes values in the sums.  For two open sets this is the theorem on small
simplices.

## Main results

* `AlgebraicTopology.exists_eq_add_d_of_quasiIso_of_mono`: the cokernel of an injective
  quasi-isomorphism of complexes of abelian groups is acyclic, in terms of elements.
* `AlgebraicTopology.exists_sub_boundary_mem_sumChains`: the chains of `S ∪ T` modulo the sums of
  a chain of `S` and a chain of `T` are acyclic, for an excisive couple.
* `AlgebraicTopology.exists_sumChains_operator`: the operator `D`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite

noncomputable section

namespace AlgebraicTopology

/-- The cokernel of an injective quasi-isomorphism `i : K ⟶ L` of complexes of abelian groups is
acyclic: an element of `L` whose boundary comes from `K` is the sum of an element of `K` and a
boundary. -/
theorem exists_eq_add_d_of_quasiIso_of_mono {K L : ChainComplex AddCommGrpCat.{u} ℕ} (i : K ⟶ L)
    [Mono i] (hi : QuasiIso i) {j k : ℕ} (hk : (ComplexShape.down ℕ).next j = k)
    (z : L.X j) (y : K.X k) (hy : L.d j k z = i.f _ y) :
    ∃ (x : K.X j) (b : L.X (j + 1)), z = i.f j x + L.d (j + 1) j b := by
  let S : ShortComplex (ChainComplex AddCommGrpCat.{u} ℕ) :=
    ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_cokernel i }
  have hex : ∀ n : ℕ, ((S.map (HomologicalComplex.eval _ _ n))).ShortExact := fun n =>
    hS.map_of_exact (HomologicalComplex.eval _ _ n)
  have hzero : ∀ (n : ℕ) (x : K.X n), (cokernel.π i).f n (i.f n x) = 0 := fun n x =>
    congrArg (fun f : K ⟶ cokernel i => (f.f n).hom x) (cokernel.condition i)
  have hker : ∀ (n : ℕ) (w : L.X n), (cokernel.π i).f n w = 0 → ∃ x : K.X n, i.f n x = w :=
    fun n w hw => (ShortComplex.ab_exact_iff _).1 (hex n).exact w hw
  have hsurj : ∀ n : ℕ, Function.Surjective ((cokernel.π i).f n) := fun n =>
    (AddCommGrpCat.epi_iff_surjective _).1 (hex n).epi_g
  have hcomm : ∀ (m n : ℕ) (w : L.X m),
      (cokernel i).d m n ((cokernel.π i).f m w) = (cokernel.π i).f n (L.d m n w) := fun m n w =>
    congrArg (fun f : L.X m ⟶ (cokernel i).X n => f.hom w) ((cokernel.π i).comm m n)
  have hcyc : (cokernel i).d j k ((cokernel.π i).f j z) = 0 := by
    rw [hcomm, hy, hzero]
  obtain ⟨v, hv⟩ := (ShortComplex.ab_exact_iff _).1
    ((HomologicalComplex.exactAt_iff' _ (j + 1) j k (by simp) hk).1 (hS.acyclic_X₃ hi j)) _ hcyc
  obtain ⟨b, rfl⟩ := hsurj _ v
  have hb : (cokernel i).d (j + 1) j ((cokernel.π i).f (j + 1) b) = (cokernel.π i).f j z := hv
  obtain ⟨x, hx⟩ := hker j (z - L.d (j + 1) j b) (by
    rw [map_sub, ← hcomm, hb, sub_self])
  exact ⟨x, b, by rw [hx, sub_add_cancel]⟩

/-- Conversely, an injective map `i : K ⟶ L` of complexes of abelian groups is a quasi-isomorphism
when every element of `L` whose boundary comes from `K` is the sum of an element of `K` and a
boundary. -/
theorem quasiIso_of_mono_of_forall_exists {K L : ChainComplex AddCommGrpCat.{u} ℕ} (i : K ⟶ L)
    [Mono i] (h : ∀ (j : ℕ) (z : L.X j) (y : K.X ((ComplexShape.down ℕ).next j)),
      L.d j _ z = i.f _ y → ∃ (x : K.X j) (b : L.X (j + 1)), z = i.f j x + L.d (j + 1) j b) :
    QuasiIso i := by
  let S : ShortComplex (ChainComplex AddCommGrpCat.{u} ℕ) :=
    ShortComplex.mk i (cokernel.π i) (cokernel.condition i)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_cokernel i }
  have hex : ∀ n : ℕ, ((S.map (HomologicalComplex.eval _ _ n))).ShortExact := fun n =>
    hS.map_of_exact (HomologicalComplex.eval _ _ n)
  have hzero : ∀ (n : ℕ) (x : K.X n), (cokernel.π i).f n (i.f n x) = 0 := fun n x =>
    congrArg (fun f : K ⟶ cokernel i => (f.f n).hom x) (cokernel.condition i)
  have hker : ∀ (n : ℕ) (w : L.X n), (cokernel.π i).f n w = 0 → ∃ x : K.X n, i.f n x = w :=
    fun n w hw => (ShortComplex.ab_exact_iff _).1 (hex n).exact w hw
  have hsurj : ∀ n : ℕ, Function.Surjective ((cokernel.π i).f n) := fun n =>
    (AddCommGrpCat.epi_iff_surjective _).1 (hex n).epi_g
  have hcomm : ∀ (m n : ℕ) (w : L.X m),
      (cokernel i).d m n ((cokernel.π i).f m w) = (cokernel.π i).f n (L.d m n w) := fun m n w =>
    congrArg (fun f : L.X m ⟶ (cokernel i).X n => f.hom w) ((cokernel.π i).comm m n)
  have hacyclic : (cokernel i).Acyclic := fun j => by
    refine (HomologicalComplex.exactAt_iff' _ (j + 1) j _ (by simp) rfl).2
      ((ShortComplex.ab_exact_iff _).2 fun w hw => ?_)
    obtain ⟨z, rfl⟩ := hsurj j w
    obtain ⟨y, hy⟩ := hker _ _ ((hcomm j _ z).symm.trans hw)
    obtain ⟨x, b, rfl⟩ := h j z y hy.symm
    refine ⟨(cokernel.π i).f (j + 1) b, ?_⟩
    change (cokernel i).d (j + 1) j ((cokernel.π i).f (j + 1) b) = _
    rw [hcomm, map_add, hzero, zero_add]
  rw [quasiIso_iff]
  intro j
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hz : ∀ n, IsZero ((cokernel i).homology n) := fun n => (hacyclic n).isZero_homology
  have hmono : Mono (HomologicalComplex.homologyMap i j) :=
    (hS.homology_exact₁ (j + 1) j (by simp)).mono_g ((hz _).eq_of_src _ _)
  have hepi : Epi (HomologicalComplex.homologyMap i j) :=
    (hS.homology_exact₂ j).epi_f ((hz _).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-! ### Integral chains as elements of Mathlib's chain groups -/

/-- The element of the sum of copies of the integers indexed by `I` that an integral combination
of elements of `I` gives. -/
def chainElement {I : Type u} (c : I →₀ ℤ) : ↑(∐ fun _ : I => AddCommGrpCat.of (ULift.{u} ℤ)) :=
  (SingularHomology.chainHom (AddCommGrpCat.of (ULift.{u} ℤ)) c).hom (ULift.up 1)

theorem chainElement_add {I : Type u} (c d : I →₀ ℤ) :
    chainElement (c + d) = chainElement c + chainElement d := by
  rw [chainElement, SingularHomology.chainHom_add]
  rfl

theorem chainElement_zero {I : Type u} : chainElement (0 : I →₀ ℤ) = 0 := by
  rw [chainElement, SingularHomology.chainHom_zero]
  rfl

theorem chainElement_freeMap {I J : Type u} (f : (I →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ)) (c : I →₀ ℤ) :
    (SingularHomology.freeMap (AddCommGrpCat.of (ULift.{u} ℤ)) f).hom (chainElement c) =
      chainElement (f c) :=
  congrArg (fun g : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ ∐ fun _ : J => AddCommGrpCat.of (ULift.{u} ℤ)
    => g.hom (ULift.up 1)) (SingularHomology.chainHom_freeMap (AddCommGrpCat.of (ULift.{u} ℤ)) f c)

/-- The projection onto the summand of `t` takes the element of `c` to the coefficient `c t`. -/
theorem chainHom_comp_coefficient {I : Type u} [DecidableEq I] (c : I →₀ ℤ) (t : I) :
    SingularHomology.chainHom (AddCommGrpCat.of (ULift.{u} ℤ)) c ≫
      Sigma.desc (fun s => if s = t then 𝟙 (AddCommGrpCat.of (ULift.{u} ℤ)) else 0) =
        c t • 𝟙 (AddCommGrpCat.of (ULift.{u} ℤ)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp [SingularHomology.chainHom_zero]
  | add c d hc hd => rw [SingularHomology.chainHom_add, Preadditive.add_comp, hc, hd,
      Finsupp.add_apply, add_smul]
  | single s n =>
    rw [SingularHomology.chainHom_single, Preadditive.zsmul_comp, Sigma.ι_desc,
      Finsupp.single_apply]
    split_ifs <;> simp

theorem chainElement_injective {I : Type u} : Function.Injective (chainElement (I := I)) := by
  classical
  have h0 : ∀ c : I →₀ ℤ, chainElement c = 0 → c = 0 := fun c hc => by
    ext t
    have h := congrArg (fun g : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ AddCommGrpCat.of (ULift.{u} ℤ) =>
      g.hom (ULift.up 1)) (chainHom_comp_coefficient c t)
    have h1 : (SingularHomology.chainHom (AddCommGrpCat.of (ULift.{u} ℤ)) c ≫
      Sigma.desc (fun s => if s = t then 𝟙 (AddCommGrpCat.of (ULift.{u} ℤ)) else 0)).hom
        (ULift.up 1) = 0 := (congrArg (Sigma.desc (fun s => if s = t then
          𝟙 (AddCommGrpCat.of (ULift.{u} ℤ)) else 0)).hom hc).trans (map_zero _)
    have h2 : (c t • 𝟙 (AddCommGrpCat.of (ULift.{u} ℤ)) :
      AddCommGrpCat.of (ULift.{u} ℤ) ⟶ AddCommGrpCat.of (ULift.{u} ℤ)).hom (ULift.up 1) = 0 :=
      h.symm.trans h1
    have h3 : (c t • (ULift.up 1 : ULift.{u} ℤ)) = 0 := h2
    simpa using congrArg ULift.down h3
  intro c d h
  have h' : chainElement (c - d) + chainElement d = chainElement d := by
    rw [← chainElement_add, sub_add_cancel, h]
  exact sub_eq_zero.1 (h0 _ (by simpa using h'))

theorem chainElement_surjective {I : Type u} : Function.Surjective (chainElement (I := I)) := by
  let φ : (I →₀ ℤ) →+ ↑(∐ fun _ : I => AddCommGrpCat.of (ULift.{u} ℤ)) :=
    AddMonoidHom.mk' chainElement chainElement_add
  let q : (∐ fun _ : I => AddCommGrpCat.of (ULift.{u} ℤ)) ⟶
      AddCommGrpCat.of (↑(∐ fun _ : I => AddCommGrpCat.of (ULift.{u} ℤ)) ⧸ φ.range) :=
    AddCommGrpCat.ofHom (QuotientAddGroup.mk' φ.range)
  have hq : q = 0 := by
    refine Sigma.hom_ext _ _ fun s => ?_
    ext t
    change QuotientAddGroup.mk' φ.range ((Sigma.ι (fun _ : I => AddCommGrpCat.of (ULift.{u} ℤ))
      s).hom t) = 0
    refine (QuotientAddGroup.eq_zero_iff _).2 ⟨Finsupp.single s t.down, ?_⟩
    change (SingularHomology.chainHom (AddCommGrpCat.of (ULift.{u} ℤ))
      (Finsupp.single s t.down)).hom (ULift.up 1) = _
    rw [SingularHomology.chainHom_single]
    change t.down • (Sigma.ι (fun _ : I => AddCommGrpCat.of (ULift.{u} ℤ)) s).hom (ULift.up 1) = _
    rw [← map_zsmul]
    congr 1
    ext
    simp
  intro x
  have hx : QuotientAddGroup.mk' φ.range x = 0 := congrArg (fun g => g.hom x) hq
  exact (QuotientAddGroup.eq_zero_iff x).1 hx

/-- The differential of Mathlib's chain complex of a simplicial set, on an integral chain. -/
theorem d_chainElement (S : SSet.{u}) (n : ℕ) (c : S _⦋n + 1⦌ →₀ ℤ) :
    (S.chainComplex (AddCommGrpCat.of (ULift.{u} ℤ))).d (n + 1) n (chainElement c) =
      chainElement (SingularHomology.intBoundary S n c) :=
  (congrArg (fun f => f.hom (chainElement c)) (SingularHomology.d_eq_ofInt
    (AddCommGrpCat.of (ULift.{u} ℤ)) S n)).trans (chainElement_freeMap _ c)

/-- The map that a map of simplicial sets induces on Mathlib's chain complexes, on an integral
chain. -/
theorem chainComplexMap_chainElement {S T : SSet.{u}} (f : S ⟶ T) (n : ℕ) (c : S _⦋n⦌ →₀ ℤ) :
    (SSet.chainComplexMap f (AddCommGrpCat.of (ULift.{u} ℤ))).f n (chainElement c) =
      chainElement (Finsupp.lmapDomain ℤ ℤ (f.app (op ⦋n⦌)) c) :=
  (congrArg (fun g => g.hom (chainElement c)) (SingularHomology.chainComplexMap_f_eq_ofInt
    (AddCommGrpCat.of (ULift.{u} ℤ)) f n)).trans (chainElement_freeMap _ c)

/-- The boundary of a boundary is zero. -/
theorem intBoundary_intBoundary (S : SSet.{u}) (n : ℕ) (c : S _⦋n + 2⦌ →₀ ℤ) :
    SingularHomology.intBoundary S n (SingularHomology.intBoundary S (n + 1) c) = 0 := by
  apply chainElement_injective
  have h : (S.chainComplex (AddCommGrpCat.of (ULift.{u} ℤ))).d (n + 1) n
      ((S.chainComplex (AddCommGrpCat.of (ULift.{u} ℤ))).d (n + 2) (n + 1) (chainElement c)) = 0 :=
    congrArg (fun g => g.hom (chainElement c))
      ((S.chainComplex (AddCommGrpCat.of (ULift.{u} ℤ))).d_comp_d (n + 2) (n + 1) n)
  rw [d_chainElement, d_chainElement] at h
  exact h.trans chainElement_zero.symm

/-- The boundary of the integral chains of a simplicial set commutes with the map that a map of
simplicial sets induces. -/
theorem intBoundary_lmapDomain {S T : SSet.{u}} (f : S ⟶ T) (n : ℕ) (c : S _⦋n + 1⦌ →₀ ℤ) :
    SingularHomology.intBoundary T n (Finsupp.lmapDomain ℤ ℤ (f.app (op ⦋n + 1⦌)) c) =
      Finsupp.lmapDomain ℤ ℤ (f.app (op ⦋n⦌)) (SingularHomology.intBoundary S n c) := by
  have h : SingularHomology.intBoundary T n ∘ₗ Finsupp.lmapDomain ℤ ℤ (f.app (op ⦋n + 1⦌)) =
      Finsupp.lmapDomain ℤ ℤ (f.app (op ⦋n⦌)) ∘ₗ SingularHomology.intBoundary S n := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
    have hδ : ∀ i : Fin (n + 2), T.δ i (f.app (op ⦋n + 1⦌) x) = f.app (op ⦋n⦌) (S.δ i x) :=
      fun i => (congrArg (fun g => g x) (SimplicialObject.δ_naturality f i)).symm
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, SingularHomology.intBoundary_single, Finsupp.mapDomain_finsetSum,
      Finsupp.mapDomain_smul, hδ]
  exact LinearMap.congr_fun h c

/-! ### Sums of chains of two subspaces -/

variable {X : Type u} [TopologicalSpace X] (S T : Set X)

/-- The chains of the subspace `S ∪ T` that are sums of a chain of `S` and a chain of `T`. -/
def sumChains (n : ℕ) : Submodule ℤ (singularChain ↥(S ∪ T) n) :=
  LinearMap.range (Finsupp.lmapDomain ℤ ℤ ((TopCat.toSSet.map (TopCat.subsetInclusion (s := S)
    (t := S ∪ T) Set.subset_union_left)).app (op ⦋n⦌))) ⊔
  LinearMap.range (Finsupp.lmapDomain ℤ ℤ ((TopCat.toSSet.map (TopCat.subsetInclusion (s := T)
    (t := S ∪ T) Set.subset_union_right)).app (op ⦋n⦌)))

/-- The boundary of the integral singular chains of the subspace `S ∪ T`. -/
abbrev unionBoundary (n : ℕ) : singularChain ↥(S ∪ T) (n + 1) →ₗ[ℤ] singularChain ↥(S ∪ T) n :=
  SingularHomology.intBoundary (TopCat.toSSet.obj (TopCat.of ↥(S ∪ T))) n

variable {S T}

/-- A homomorphism that is zero on the simplices of `S` and on the simplices of `T` is zero on the
sums of a chain of `S` and a chain of `T`. -/
theorem eq_zero_of_mem_sumChains {n : ℕ} {M : Type*} [AddCommGroup M]
    (f : singularChain ↥(S ∪ T) n →ₗ[ℤ] M)
    (hf : ∀ σ, Finsupp.single σ 1 ∈ sumChains S T n → f (Finsupp.single σ 1) = 0)
    {c : singularChain ↥(S ∪ T) n} (hc : c ∈ sumChains S T n) : f c = 0 := by
  obtain ⟨_, ⟨a₁, rfl⟩, _, ⟨a₂, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hc
  rw [map_add]
  have h1 : f ∘ₗ Finsupp.lmapDomain ℤ ℤ ((TopCat.toSSet.map (TopCat.subsetInclusion (s := S)
      (t := S ∪ T) Set.subset_union_left)).app (op ⦋n⦌)) = 0 := by
    refine Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_
    have h : Finsupp.lmapDomain ℤ ℤ ((TopCat.toSSet.map (TopCat.subsetInclusion (s := S)
      (t := S ∪ T) Set.subset_union_left)).app (op ⦋n⦌)) (Finsupp.single σ 1) =
        Finsupp.single _ 1 := Finsupp.mapDomain_single
    exact (congrArg f h).trans (hf _ (h ▸ Submodule.mem_sup_left ⟨_, rfl⟩))
  have h2 : f ∘ₗ Finsupp.lmapDomain ℤ ℤ ((TopCat.toSSet.map (TopCat.subsetInclusion (s := T)
      (t := S ∪ T) Set.subset_union_right)).app (op ⦋n⦌)) = 0 := by
    refine Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_
    have h : Finsupp.lmapDomain ℤ ℤ ((TopCat.toSSet.map (TopCat.subsetInclusion (s := T)
      (t := S ∪ T) Set.subset_union_right)).app (op ⦋n⦌)) (Finsupp.single σ 1) =
        Finsupp.single _ 1 := Finsupp.mapDomain_single
    exact (congrArg f h).trans (hf _ (h ▸ Submodule.mem_sup_right ⟨_, rfl⟩))
  rw [show f _ = 0 from LinearMap.congr_fun h1 a₁, show f _ = 0 from LinearMap.congr_fun h2 a₂,
    add_zero]

/-- The boundary of a sum of a chain of `S` and a chain of `T` is such a sum. -/
theorem unionBoundary_mem_sumChains {n : ℕ} {c : singularChain ↥(S ∪ T) (n + 1)}
    (hc : c ∈ sumChains S T (n + 1)) : unionBoundary S T n c ∈ sumChains S T n := by
  obtain ⟨_, ⟨a₁, rfl⟩, _, ⟨a₂, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hc
  rw [map_add, unionBoundary, intBoundary_lmapDomain, intBoundary_lmapDomain]
  exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩

variable (S T) in
/-- The map from the direct sum of Mathlib's integral singular chains of `S` and of `T` to those of
`S ∪ T`. -/
abbrev chainSumMap := biprod.desc
  (((singularChainComplexFunctor AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))).map
    (TopCat.subsetInclusion (s := S) (t := S ∪ T) Set.subset_union_left))
  (((singularChainComplexFunctor AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))).map
    (TopCat.subsetInclusion (s := T) (t := S ∪ T) Set.subset_union_right))

/-- The image of Mathlib's chains of `S` and of `T` in those of `S ∪ T` consists of the sums of a
chain of `S` and a chain of `T`. -/
theorem exists_image_eq_chainElement_iff {n : ℕ} {c : singularChain ↥(S ∪ T) n} :
    (∃ x, (image.ι (chainSumMap S T)).f n x = chainElement c) ↔ c ∈ sumChains S T n := by
  let F := (singularChainComplexFunctor AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))
  let fS := F.map (TopCat.subsetInclusion (s := S) (t := S ∪ T) Set.subset_union_left)
  let fT := F.map (TopCat.subsetInclusion (s := T) (t := S ∪ T) Set.subset_union_right)
  let g := biprod.desc fS fT
  have hfS : ∀ a : singularChain ↥S n, fS.f n (chainElement a) =
      chainElement (Finsupp.lmapDomain ℤ ℤ ((TopCat.toSSet.map (TopCat.subsetInclusion (s := S)
        (t := S ∪ T) Set.subset_union_left)).app (op ⦋n⦌)) a) :=
    fun a => chainComplexMap_chainElement _ n a
  have hfT : ∀ a : singularChain ↥T n, fT.f n (chainElement a) =
      chainElement (Finsupp.lmapDomain ℤ ℤ ((TopCat.toSSet.map (TopCat.subsetInclusion (s := T)
        (t := S ∪ T) Set.subset_union_right)).app (op ⦋n⦌)) a) :=
    fun a => chainComplexMap_chainElement _ n a
  have himage : ∀ w : (F.obj (TopCat.of ↥S) ⊞ F.obj (TopCat.of ↥T)).X n,
      (image.ι g).f n ((factorThruImage g).f n w) = g.f n w :=
    fun w => congrArg (fun f => (f.f n).hom w) (image.fac g)
  constructor
  · rintro ⟨x, hx⟩
    have hepi : Epi ((factorThruImage g).f n) := inferInstance
    obtain ⟨w, rfl⟩ := (AddCommGrpCat.epi_iff_surjective _).1 hepi x
    have h1 : g.f n w =
        fS.f n ((biprod.fst : F.obj (TopCat.of ↥S) ⊞ F.obj (TopCat.of ↥T) ⟶ _).f n w) +
          fT.f n ((biprod.snd : F.obj (TopCat.of ↥S) ⊞ F.obj (TopCat.of ↥T) ⟶ _).f n w) :=
      congrArg (fun f => (f.f n).hom w) (biprod.desc_eq (f := fS) (g := fT))
    obtain ⟨y₁, hy₁⟩ := chainElement_surjective
      ((biprod.fst : F.obj (TopCat.of ↥S) ⊞ F.obj (TopCat.of ↥T) ⟶ _).f n w)
    obtain ⟨y₂, hy₂⟩ := chainElement_surjective
      ((biprod.snd : F.obj (TopCat.of ↥S) ⊞ F.obj (TopCat.of ↥T) ⟶ _).f n w)
    rw [← hy₁, ← hy₂, hfS, hfT] at h1
    rw [← chainElement_injective ((chainElement_add _ _).trans
      (h1.symm.trans ((himage w).symm.trans hx)))]
    exact Submodule.add_mem_sup ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
  · intro hc
    obtain ⟨_, ⟨a₁, rfl⟩, _, ⟨a₂, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hc
    refine ⟨(factorThruImage g).f n
      ((biprod.inl : _ ⟶ F.obj (TopCat.of ↥S) ⊞ F.obj (TopCat.of ↥T)).f n (chainElement a₁) +
        (biprod.inr : _ ⟶ F.obj (TopCat.of ↥S) ⊞ F.obj (TopCat.of ↥T)).f n (chainElement a₂)),
      (himage _).trans ?_⟩
    rw [map_add, chainElement_add, ← hfS, ← hfT]
    exact congrArg₂ (· + ·)
      (congrArg (fun f => (f.f n).hom (chainElement a₁)) (biprod.inl_desc fS fT))
      (congrArg (fun f => (f.f n).hom (chainElement a₂)) (biprod.inr_desc fS fT))

/-- A `0`-chain of `S ∪ T` is a sum of a chain of `S` and a chain of `T`: a `0`-simplex is a
point. -/
theorem mem_sumChains_zero (c : singularChain ↥(S ∪ T) 0) : c ∈ sumChains S T 0 := by
  induction c using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add c d hc hd => exact Submodule.add_mem _ hc hd
  | single σ a =>
    obtain ⟨x, rfl⟩ := SingularSimplex.exists_vertexAt σ
    rcases x.2 with hx | hx
    · refine Submodule.mem_sup_left ⟨Finsupp.single (SingularSimplex.vertexAt ⟨x, hx⟩) a, ?_⟩
      exact Finsupp.mapDomain_single
    · refine Submodule.mem_sup_right ⟨Finsupp.single (SingularSimplex.vertexAt ⟨x, hx⟩) a, ?_⟩
      exact Finsupp.mapDomain_single

/-- For an excisive couple, a chain of `S ∪ T` of positive degree whose boundary is a sum of a
chain of `S` and a chain of `T` is such a sum plus a boundary. -/
theorem exists_sub_boundary_mem_sumChains (h : TopCat.IsExcisiveCouple S T) {n : ℕ}
    (c : singularChain ↥(S ∪ T) (n + 1)) (hc : unionBoundary S T n c ∈ sumChains S T n) :
    ∃ b : singularChain ↥(S ∪ T) (n + 2),
      c - unionBoundary S T (n + 1) b ∈ sumChains S T (n + 1) := by
  have hg : QuasiIso (image.ι (chainSumMap S T)) := h
  obtain ⟨y, hy⟩ := exists_image_eq_chainElement_iff.2 hc
  obtain ⟨x, b, hxb⟩ := exists_eq_add_d_of_quasiIso_of_mono _ hg (ChainComplex.next_nat_succ n)
    (chainElement c) y ((d_chainElement _ n c).trans hy.symm)
  obtain ⟨b, rfl⟩ := chainElement_surjective b
  refine ⟨b, exists_image_eq_chainElement_iff.1 ⟨x, ?_⟩⟩
  have h1 : chainElement (c - unionBoundary S T (n + 1) b) +
      chainElement (unionBoundary S T (n + 1) b) = chainElement c := by
    rw [← chainElement_add, sub_add_cancel]
  have h2 := h1.trans (hxb.trans (congrArg (_ + ·) (d_chainElement _ (n + 1) b)))
  exact (add_right_cancel h2).symm

/-- Conversely, `{S, T}` is an excisive couple when every chain of `S ∪ T` of positive degree whose
boundary is a sum of a chain of `S` and a chain of `T` is such a sum plus a boundary. -/
theorem isExcisiveCouple_of_forall_exists
    (h : ∀ (n : ℕ) (c : singularChain ↥(S ∪ T) (n + 1)), unionBoundary S T n c ∈ sumChains S T n →
      ∃ b : singularChain ↥(S ∪ T) (n + 2),
        c - unionBoundary S T (n + 1) b ∈ sumChains S T (n + 1)) :
    TopCat.IsExcisiveCouple S T := by
  change QuasiIso (image.ι (chainSumMap S T))
  refine quasiIso_of_mono_of_forall_exists _ fun j z y hy => ?_
  obtain ⟨c, rfl⟩ := chainElement_surjective z
  match j, c, y, hy with
  | 0, c, _, _ =>
    obtain ⟨x, hx⟩ := exists_image_eq_chainElement_iff.2 (mem_sumChains_zero c)
    exact ⟨x, 0, by rw [map_zero, add_zero, hx]⟩
  | n + 1, c, y, hy =>
    have hy' : ∃ y : (image (chainSumMap S T)).X n,
        (image.ι (chainSumMap S T)).f n y = chainElement (unionBoundary S T n c) := by
      rw [← d_chainElement]
      generalize hk : (ComplexShape.down ℕ).next (n + 1) = k at y hy
      obtain rfl : k = n := hk.symm.trans (ChainComplex.next_nat_succ n)
      exact ⟨y, hy.symm⟩
    obtain ⟨b, hb⟩ := h n c (exists_image_eq_chainElement_iff.1 hy')
    obtain ⟨x, hx⟩ := exists_image_eq_chainElement_iff.2 hb
    refine ⟨x, chainElement b, ?_⟩
    have h1 : chainElement (c - unionBoundary S T (n + 1) b) +
        chainElement (unionBoundary S T (n + 1) b) = chainElement c := by
      rw [← chainElement_add, sub_add_cancel]
    rw [← h1, hx]
    exact congrArg (_ + ·) (d_chainElement _ (n + 1) b).symm

/-- If `f` preserves the sums of a chain of `S` and a chain of `T`, and every value of `f` is such
a sum up to a boundary, then these boundaries can be chosen linearly, and zero on the sums. -/
theorem exists_linearMap_sub_boundary_mem_sumChains {n : ℕ}
    (f : singularChain ↥(S ∪ T) n →ₗ[ℤ] singularChain ↥(S ∪ T) n)
    (hf : ∀ c ∈ sumChains S T n, f c ∈ sumChains S T n)
    (hex : ∀ c, ∃ b, f c - unionBoundary S T n b ∈ sumChains S T n) :
    ∃ D : singularChain ↥(S ∪ T) n →ₗ[ℤ] singularChain ↥(S ∪ T) (n + 1),
      (∀ c ∈ sumChains S T n, D c = 0) ∧
        ∀ c, f c - unionBoundary S T n (D c) ∈ sumChains S T n := by
  classical
  choose b hb using hex
  let b' : (TopCat.toSSet.obj (TopCat.of ↥(S ∪ T))) _⦋n⦌ → singularChain ↥(S ∪ T) (n + 1) :=
    fun σ => if Finsupp.single σ 1 ∈ sumChains S T n then 0 else b (Finsupp.single σ 1)
  have hb' : ∀ σ, f (Finsupp.single σ 1) - unionBoundary S T n (b' σ) ∈ sumChains S T n := by
    intro σ
    by_cases h : Finsupp.single σ 1 ∈ sumChains S T n
    · simp only [b', if_pos h, map_zero, sub_zero]
      exact hf _ h
    · simp only [b', if_neg h]
      exact hb _
  refine ⟨Finsupp.linearCombination ℤ b',
    fun c hc => eq_zero_of_mem_sumChains _ (fun σ hσ => ?_) hc, fun c => ?_⟩
  · rw [Finsupp.linearCombination_single, one_smul]
    exact if_pos hσ
  · induction c using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd =>
      rw [map_add, map_add, map_add, add_sub_add_comm]
      exact Submodule.add_mem _ hc hd
    | single σ a =>
      have h : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp
      rw [h, map_smul, map_smul, map_smul, ← smul_sub, Finsupp.linearCombination_single, one_smul]
      exact Submodule.smul_mem _ _ (hb' σ)

/-- **The contraction of the chains modulo the sums.**  For an excisive couple `{S, T}` there are
operators `D` raising the degree of the chains of `S ∪ T` by one which vanish on the sums of a
chain of `S` and a chain of `T` and for which `c - ∂ D c - D ∂ c` is such a sum, for every chain
`c` of positive degree. -/
theorem exists_sumChains_operator (h : TopCat.IsExcisiveCouple S T) :
    ∃ D : ∀ n, singularChain ↥(S ∪ T) n →ₗ[ℤ] singularChain ↥(S ∪ T) (n + 1),
      (∀ n, ∀ c ∈ sumChains S T n, D n c = 0) ∧
        ∀ (n : ℕ) (c : singularChain ↥(S ∪ T) (n + 1)),
          c - D n (unionBoundary S T n c) - unionBoundary S T (n + 1) (D (n + 1) c) ∈
            sumChains S T (n + 1) := by
  let P : ∀ n, (singularChain ↥(S ∪ T) n →ₗ[ℤ] singularChain ↥(S ∪ T) (n + 1)) → Prop := fun n D =>
    (∀ c ∈ sumChains S T n, D c = 0) ∧ ∀ c : singularChain ↥(S ∪ T) (n + 1),
      unionBoundary S T n c - unionBoundary S T n (D (unionBoundary S T n c)) ∈ sumChains S T n
  have h0 : ∃ D, P 0 D := by
    exact ⟨0, fun c _ => rfl, fun c => mem_sumChains_zero _⟩
  have hs : ∀ (n : ℕ) (D : { D // P n D }), ∃ E, P (n + 1) E ∧
      ∀ c : singularChain ↥(S ∪ T) (n + 1),
        c - D.1 (unionBoundary S T n c) - unionBoundary S T (n + 1) (E c) ∈
          sumChains S T (n + 1) := by
    rintro n ⟨D, hD, hD'⟩
    obtain ⟨E, hE, hE'⟩ := exists_linearMap_sub_boundary_mem_sumChains (S := S) (T := T)
      (n := n + 1) (LinearMap.id - D ∘ₗ unionBoundary S T n)
      (fun c hc => by
        have h1 : D (unionBoundary S T n c) = 0 := hD _ (unionBoundary_mem_sumChains hc)
        simpa [h1] using hc)
      (fun c => exists_sub_boundary_mem_sumChains h _ (by
        rw [LinearMap.sub_apply, map_sub]
        exact hD' c))
    refine ⟨E, ⟨hE, fun c => ?_⟩, hE'⟩
    have h1 := hE' (unionBoundary S T (n + 1) c)
    rw [LinearMap.sub_apply, LinearMap.comp_apply,
      show unionBoundary S T n (unionBoundary S T (n + 1) c) = 0 from
        intBoundary_intBoundary _ n c, map_zero, sub_zero] at h1
    exact h1
  obtain ⟨D₀, hD₀⟩ := h0
  choose E hE hE' using hs
  let D : ∀ n, { D // P n D } := fun n =>
    Nat.rec ⟨D₀, hD₀⟩ (fun n D => ⟨E n D, hE n D⟩) n
  exact ⟨fun n => (D n).1, fun n => (D n).2.1, fun n c => hE' n (D n) c⟩

end AlgebraicTopology
