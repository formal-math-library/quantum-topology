/-
Singular cohomology and subspaces that contain every compact set.
-/
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.OpenCochains.QuotientTransfer
import Canon.Lemmas.RelativeCohomology.BundlePullback
import Canon.Lemmas.RelativeCohomology.ForgetEmpty
import Canon.Lemmas.SingularCohomology.IntegralExtension

/-!
# Classes on subspaces that contain every compact set

A singular chain lies in a compact set.  So compatible classes on a directed family of subspaces
that contain every compact set are the restrictions of exactly one class, with coefficients in a
divisible group.

## Main definitions

* `OpenCochains.IsExhaustion`: a directed family of subspaces that contain every compact set.

## Main results

* `OpenCochains.IsExhaustion.ext_map`: uniqueness.
* `OpenCochains.IsExhaustion.exists_map_eq`: existence.
-/

open AlgebraicTopology Set Topology

universe u v w

noncomputable section

namespace OpenCochains

variable {X : Type u} [TopologicalSpace X] {I : Type*} {Y : I → Type u}
  [∀ i, TopologicalSpace (Y i)]

/-- The subspaces `Y i` are directed and **contain every compact set**. -/
structure IsExhaustion (e : ∀ i, C(Y i, X)) : Prop where
  isEmbedding : ∀ i, IsEmbedding (e i)
  directed : ∀ i j, ∃ k, range (e i) ⊆ range (e k) ∧ range (e j) ⊆ range (e k)
  exists_subset : ∀ C : Set X, IsCompact C → ∃ i, C ⊆ range (e i)

namespace IsExhaustion

variable {e : ∀ i, C(Y i, X)} (h : IsExhaustion e) {R : Type w} [CommRing R] {A : Type v}
  [AddCommGroup A] [Module R A] {S : Set X} {n : ℕ}

include h

/-- A chain lies in a member of the family. -/
theorem exists_push_eq (c : singularChain X n) : ∃ i d, singularChainPush n (e i) d = c := by
  have hC : IsCompact (⋃ σ ∈ c.support, range (SingularSimplex.toMap σ)) :=
    c.support.finite_toSet.isCompact_biUnion fun _ _ =>
      isCompact_range (SingularSimplex.toMap _).continuous
  obtain ⟨i, hi⟩ := h.exists_subset _ hC
  exact ⟨i, exists_singularChainPush_eq_of_isEmbedding (h.isEmbedding i)
    ((mem_singularChainsIn_iff c).2 fun σ hσ t => hi (mem_biUnion hσ (mem_range_self t)))⟩

omit h in
/-- A chain of a subspace lies in the trace of a subset when its image lies in the subset. -/
theorem mem_preimage_of_push_mem {Z : Type u} [TopologicalSpace Z] {f : C(Z, X)}
    (hf : Function.Injective f) {z : singularChain Z n}
    (hz : singularChainPush n f z ∈ singularChainsIn X S n) :
    z ∈ singularChainsIn Z (f ⁻¹' S) n := by
  refine mem_singularChainsIn_of_singularChainPush_mem hf ((mem_singularChainsIn_iff _).2
    fun σ hσ t => ?_)
  obtain ⟨x, hx⟩ := (mem_singularChainsIn_iff _).1 (singularChainPush_mem_singularChainsIn_of_forall
    n f (T := range f) (fun x => mem_range_self x) z) σ hσ t
  exact ⟨x, mem_of_eq_of_mem (s := S) hx ((mem_singularChainsIn_iff _).1 hz σ hσ t), hx⟩

omit h in
/-- A chain of a subspace is a relative cycle when its image is one. -/
theorem boundary_mem_of_push_mem {Z : Type u} [TopologicalSpace Z] {f : C(Z, X)}
    (hf : Function.Injective f) {z : singularChain Z n}
    (hz : singularChainPush n f z ∈ relativeCycles X S n) :
    singularChainBoundary Z n z ∈ singularChainsIn Z (f ⁻¹' S) (n - 1) :=
  mem_preimage_of_push_mem hf (singularChainBoundary_singularChainPush n f z ▸ hz)

/-- **Uniqueness**: a class is determined by its restrictions. -/
theorem ext_map (hA : Module.Baer ℤ A) {a b : relativeCohomology R X A S n}
    (hab : ∀ i, relativeCohomology.map R A n (e i) (mapsTo_preimage _ S) a =
      relativeCohomology.map R A n (e i) (mapsTo_preimage _ S) b) : a = b := by
  refine ext_evalChain hA fun z hz => ?_
  obtain ⟨i, z, rfl⟩ := h.exists_push_eq z
  have hz' := boundary_mem_of_push_mem (h.isEmbedding i).injective hz
  exact (evalChain_map_eq _ a hz').symm.trans
    ((congrArg (relativeCohomology.evalChain R A z hz') (hab i)).trans (evalChain_map_eq _ b hz'))

/-- **Existence**: compatible classes are the restrictions of a class. -/
theorem exists_map_eq (hA : Module.Baer ℤ A) {T : ∀ i, Set (Y i)} (hT : ∀ i, T i = e i ⁻¹' S)
    (a : ∀ i, relativeCohomology R (Y i) A (T i) n)
    (ha : ∀ i j (k : C(Y i, Y j)) (hk : MapsTo k (T i) (T j)),
      (e j).comp k = e i → relativeCohomology.map R A n k hk (a j) = a i) :
    ∃ x : relativeCohomology R X A S n, ∀ i (hi : MapsTo (e i) (T i) S),
      relativeCohomology.map R A n (e i) hi x = a i := by
  obtain rfl : T = fun i => e i ⁻¹' S := funext hT
  have hz {i} {z : singularChain (Y i) n}
      (hz : singularChainPush n (e i) z ∈ relativeCycles X S n) :=
    boundary_mem_of_push_mem (h.isEmbedding i).injective hz
  have hk {i k} (hik : range (e i) ⊆ range (e k)) : ∃ m : C(Y i, Y k), (e k).comp m = e i := by
    refine ⟨⟨fun y => (h.isEmbedding k).toHomeomorph.symm ⟨e i y, hik (mem_range_self y)⟩,
      by fun_prop⟩, ContinuousMap.ext fun y => ?_⟩
    exact congrArg Subtype.val ((h.isEmbedding k).toHomeomorph.apply_symm_apply ⟨e i y, _⟩)
  have key {i j} {z : singularChain (Y i) n} {w : singularChain (Y j) n}
      (hzw : singularChainPush n (e i) z = singularChainPush n (e j) w)
      (h' : singularChainPush n (e i) z ∈ relativeCycles X S n)
      (h'' : singularChainPush n (e j) w ∈ relativeCycles X S n) :
      relativeCohomology.evalChain R A z (hz h') (a i) =
        relativeCohomology.evalChain R A w (hz h'') (a j) := by
    obtain ⟨k, hi, hj⟩ := h.directed i j
    obtain ⟨m, hm⟩ := hk hi
    obtain ⟨l, hl⟩ := hk hj
    have hm' : MapsTo m (e i ⁻¹' S) (e k ⁻¹' S) := fun y hy =>
      mem_of_eq_of_mem (s := S) (DFunLike.congr_fun hm y) hy
    have hl' : MapsTo l (e j ⁻¹' S) (e k ⁻¹' S) := fun y hy =>
      mem_of_eq_of_mem (s := S) (DFunLike.congr_fun hl y) hy
    have h1 : singularChainPush n m z = singularChainPush n l w := by
      refine singularChainPush_injective n (h.isEmbedding k).injective ?_
      rw [← singularChainPush_comp, ← singularChainPush_comp, hm, hl, hzw]
    rw [← ha i k m hm' hm, ← ha j k l hl' hl, evalChain_map_eq, evalChain_map_eq]
    simp only [h1]
  choose i d hd using fun z : relativeCycles X S n => h.exists_push_eq z.1
  have hd' (z) : singularChainPush n (e (i z)) (d z) ∈ relativeCycles X S n := (hd z).symm ▸ z.2
  let l : relativeCycles X S n →+ A := AddMonoidHom.mk'
    (fun z => relativeCohomology.evalChain R A (d z) (hz (hd' z)) (a (i z))) fun z w => by
      obtain ⟨k, h1, h2⟩ := h.directed (i z) (i w)
      obtain ⟨m₁, hm₁⟩ := hk h1
      obtain ⟨m₂, hm₂⟩ := hk h2
      have h3 : singularChainPush n (e k) (singularChainPush n m₁ (d z)) = z := by
        rw [← singularChainPush_comp, hm₁, hd]
      have h4 : singularChainPush n (e k) (singularChainPush n m₂ (d w)) = w := by
        rw [← singularChainPush_comp, hm₂, hd]
      have h5 := (map_add (singularChainPush n (e k)) _ _).trans (congrArg₂ (· + ·) h3 h4)
      rw [key ((hd z).trans h3.symm) (hd' z) (h3.symm ▸ z.2),
        key ((hd w).trans h4.symm) (hd' w) (h4.symm ▸ w.2),
        key ((hd (z + w)).trans h5.symm) (hd' (z + w)) (h5.symm ▸ (z + w).2)]
      obtain ⟨φ, hφ⟩ := Submodule.Quotient.mk_surjective _ (a k)
      rw [← hφ]
      exact map_add (Finsupp.linearCombination ℤ φ.1) _ _
  have hl (z : relativeCycles X S n) (hz : z.1 ∈ singularChainsIn X S n) :
      l.toIntLinearMap z = 0 := by
    obtain ⟨φ, hφ⟩ := Submodule.Quotient.mk_surjective _ (a (i z))
    refine (congrArg _ hφ.symm).trans (linearCombination_eq_zero_of_mem_relativeCochains φ.2.1
      (mem_preimage_of_push_mem (h.isEmbedding _).injective ((hd z).symm ▸ hz)))
  have hb (w : singularChain X (n + 1)) (z : relativeCycles X S n)
      (hz : z.1 = singularChainBoundary X (n + 1) w) : l.toIntLinearMap z = 0 := by
    obtain ⟨j, w, rfl⟩ := h.exists_push_eq w
    rw [singularChainBoundary_singularChainPush] at hz
    obtain ⟨φ, hφ⟩ := Submodule.Quotient.mk_surjective _ (a j)
    refine (key ((hd z).trans hz) (hd' z) (hz ▸ z.2)).trans ?_
    rw [← hφ]
    exact (linearCombination_singularCoboundary_eq (R := R) ..).symm.trans
      ((congrArg (Finsupp.linearCombination ℤ · w) φ.2.2).trans
        (Finsupp.linearCombination_zero_apply ..))
  obtain ⟨φ, hφ, hφl⟩ := exists_mem_relativeCocycles_eq_int l.toIntLinearMap hl hb
  refine ⟨Submodule.Quotient.mk ⟨φ, mem_relativeCochains_iff_forall.2
    (mem_relativeCochains_iff_forall.1 hφ.1), funext fun σ => congrFun hφ.2 σ⟩,
    fun j _ => ext_evalChain hA fun z hz' => ?_⟩
  rw [evalChain_map_eq]
  have h1 : singularChainPush n (e j) z ∈ relativeCycles X S n :=
    singularChainBoundary_push_mem (mapsTo_preimage _ S) hz'
  exact (hφl ⟨_, h1⟩).trans (key (hd ⟨_, h1⟩) (hd' ⟨_, h1⟩) h1)

/-- **Uniqueness** for classes that are not relative. -/
theorem ext_map_absolute (hA : Module.Baer ℤ A) {a b : singularCohomologyB R X A n}
    (hab : ∀ i, singularCohomologyB.map R A n (e i) a = singularCohomologyB.map R A n (e i) b) :
    a = b := by
  obtain ⟨a, rfl⟩ := (relativeCohomology.forget_empty_bijective R A (S := (∅ : Set X)) rfl n).2 a
  obtain ⟨b, rfl⟩ := (relativeCohomology.forget_empty_bijective R A (S := (∅ : Set X)) rfl n).2 b
  refine congrArg _ (h.ext_map hA fun i =>
    (relativeCohomology.forget_empty_bijective R A preimage_empty n).1 ?_)
  rw [relativeCohomology.forget_map, relativeCohomology.forget_map, hab]

/-- **Existence** for classes that are not relative. -/
theorem exists_map_eq_absolute (hA : Module.Baer ℤ A) (a : ∀ i, singularCohomologyB R (Y i) A n)
    (ha : ∀ i j (k : C(Y i, Y j)), (e j).comp k = e i →
      singularCohomologyB.map R A n k (a j) = a i) :
    ∃ x, ∀ i, singularCohomologyB.map R A n (e i) x = a i := by
  have h' := fun i => relativeCohomology.forget_empty_bijective R A (X := Y i) (S := ∅) rfl n
  choose b hb using fun i => (h' i).2 (a i)
  obtain ⟨x, hx⟩ := h.exists_map_eq hA (S := ∅) (T := fun _ => ∅) (fun _ => rfl) b
    fun i j k hk hkj => (h' i).1 (by rw [relativeCohomology.forget_map, hb, hb, ha i j k hkj])
  exact ⟨relativeCohomology.forget R X A ∅ n x, fun i => by
    rw [← relativeCohomology.forget_map _ _ _ _ (mapsTo_empty (e i) ∅), ← hb, ← hx]⟩

end IsExhaustion

end OpenCochains
