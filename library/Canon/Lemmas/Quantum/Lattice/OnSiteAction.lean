/-
Local algebras of regions and the existence of on-site actions.
-/
import Canon.Lemmas.Quantum.Lattice.QuasiLocalAlgebra
import Canon.Lemmas.Quantum.Lattice.QuasiLocalNet
import Canon.Quantum.Lattice.OnSite

/-!
# On-site actions exist

A family of unitaries, one at every site, defines one automorphism of the quasi-local algebra
that is conjugation by their tensor product on every finite volume: it is the limit of the inner
automorphisms of the growing volumes. It maps the algebra of every set of sites onto itself. The
algebras of two disjoint sets of sites commute, and those of a set and of its complement generate
the whole algebra.

## Main results

* `Quantum.Lattice.productOp_mul`, `Quantum.Lattice.productOp_eq_mul`: products of product
  operators.
* `Quantum.Lattice.IsQuasiLocalAlgebra.exists_siteAut`: the automorphism of a family of unitaries.
* `Quantum.Lattice.IsQuasiLocalAlgebra.existsUnique_isOnSiteAction`: the on-site action.
* `Quantum.Lattice.IsQuasiLocalAlgebra.IsOnSiteAction.image_regionAlgebra`: it fixes regions.
* `Quantum.Lattice.IsQuasiLocalAlgebra.commute_of_mem_regionAlgebra`: disjoint regions commute.
* `Quantum.Lattice.IsQuasiLocalAlgebra.eq_top_of_regionAlgebra_le`: two complementary regions
  generate.
-/

open Filter Topology

namespace Quantum.Lattice

variable {V : Type*} [DecidableEq V] {d : V → ℕ}

section ProductOp

variable {Λ : Finset V}

/-- The matrix of a product operator. -/
theorem opMatrix_productOp (u : ∀ x : Λ, Matrix (Fin (d x)) (Fin (d x)) ℂ)
    (a b : ∀ x : Λ, Fin (d x)) : opMatrix (productOp u) a b = ∏ x, u x (a x) (b x) := by
  simp [opMatrix, productOp]

/-- The matrix of an included operator. -/
theorem opMatrix_includeOp {X : Finset V} (h : X ⊆ Λ) (a : VolumeOp d X)
    (u v : ∀ x : Λ, Fin (d x)) :
    opMatrix (includeOp h a) u v =
      if (∀ i : Λ, (i : V) ∉ X → u i = v i) then
        opMatrix a (fun i : X => u ⟨i, h i.2⟩) (fun i : X => v ⟨i, h i.2⟩) else 0 := by
  simp only [opMatrix, includeOp, localOpOn, StarAlgEquiv.symm_apply_apply, Matrix.of_apply,
    Finset.mem_filter, Finset.mem_univ, true_and]

/-- Two operators of a volume with the same matrix are equal. -/
theorem opMatrix_injective {X : Finset V} : Function.Injective (opMatrix (d := d) (X := X)) :=
  EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm

/-- Product operators multiply site by site. -/
theorem productOp_mul (u v : ∀ x : Λ, Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    productOp u * productOp v = productOp (fun x => u x * v x) := by
  refine opMatrix_injective (Matrix.ext fun a b => ?_)
  rw [opMatrix_productOp, show opMatrix (productOp u * productOp v) =
    opMatrix (productOp u) * opMatrix (productOp v) from map_mul _ _ _, Matrix.mul_apply]
  simp only [opMatrix_productOp, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun x j => u x (a x) j * v x j (b x)).symm

/-- The product of identities is the identity. -/
theorem productOp_one : productOp (d := d) (fun _ : Λ => 1) = 1 := by
  refine opMatrix_injective (Matrix.ext fun a b => ?_)
  rw [opMatrix_productOp, show opMatrix (1 : VolumeOp d Λ) = 1 from map_one _]
  simp only [Matrix.one_apply, Fintype.prod_boole, ← funext_iff]

/-- The adjoint of a product operator. -/
theorem star_productOp (u : ∀ x : Λ, Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    star (productOp u) = productOp (fun x => star (u x)) := by
  refine opMatrix_injective (Matrix.ext fun a b => ?_)
  rw [opMatrix_productOp, show opMatrix (star (productOp u)) = star (opMatrix (productOp u)) from
    (Matrix.toEuclideanCLM (n := ∀ x : Λ, Fin (d x)) (𝕜 := ℂ)).symm.map_star' _]
  simp [Matrix.star_apply, opMatrix_productOp]

/-- A product operator is the product of its parts on the two pieces of a partition of the
volume. -/
theorem productOp_eq_mul {X Y : Finset V} (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (hd : Disjoint X Y)
    (hu : X ∪ Y = Λ) (u : ∀ x : Λ, Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    productOp u = includeOp hX (productOp fun x : X => u ⟨x, hX x.2⟩) *
      includeOp hY (productOp fun x : Y => u ⟨x, hY x.2⟩) := by
  classical
  refine opMatrix_injective (Matrix.ext fun a b => ?_)
  let c : ∀ x : Λ, Fin (d x) := fun i => if (i : V) ∈ X then b i else a i
  rw [show opMatrix (includeOp hX (productOp fun x : X => u ⟨x, hX x.2⟩) *
      includeOp hY (productOp fun x : Y => u ⟨x, hY x.2⟩)) =
    opMatrix (includeOp hX (productOp fun x : X => u ⟨x, hX x.2⟩)) *
      opMatrix (includeOp hY (productOp fun x : Y => u ⟨x, hY x.2⟩)) from map_mul _ _ _,
    Matrix.mul_apply, Finset.sum_eq_single c]
  · have hnot : ∀ i : Λ, (i : V) ∉ Y → (i : V) ∈ X := fun i hi => by
      have := hu.symm.subset i.2
      rw [Finset.mem_union] at this
      tauto
    rw [opMatrix_includeOp, opMatrix_includeOp, if_pos fun i hi => by simp [c, hi],
      if_pos fun i hi => by simp [c, hnot i hi], opMatrix_productOp, opMatrix_productOp,
      opMatrix_productOp]
    set f : Λ → ℂ := fun x => u x (a x) (b x) with hf
    let F : V → ℂ := fun x => if h : x ∈ Λ then f ⟨x, h⟩ else 1
    have e1 : ∏ x, f x = ∏ x ∈ Λ, F x := by
      rw [← Finset.prod_coe_sort Λ]
      exact Finset.prod_congr rfl fun x _ => by simp [F, x.2]
    have e2 : ∏ x : X, u ⟨x, hX x.2⟩ (a ⟨x, hX x.2⟩) (c ⟨x, hX x.2⟩) = ∏ x ∈ X, F x := by
      rw [← Finset.prod_coe_sort X]
      exact Finset.prod_congr rfl fun x _ => by simp [F, f, c, hX x.2]
    have e3 : ∏ x : Y, u ⟨x, hY x.2⟩ (c ⟨x, hY x.2⟩) (b ⟨x, hY x.2⟩) = ∏ x ∈ Y, F x := by
      rw [← Finset.prod_coe_sort Y]
      exact Finset.prod_congr rfl fun x _ => by
        simp [F, f, c, hY x.2, Finset.disjoint_right.1 hd x.2]
    exact e1.trans (by rw [e2, e3, ← Finset.prod_union hd, hu])
  · intro e _ he
    rw [opMatrix_includeOp, opMatrix_includeOp]
    split_ifs with h1 h2
    · refine absurd (funext fun i => ?_) he
      by_cases hi : (i : V) ∈ X
      · simp only [c, if_pos hi]
        exact h2 i (Finset.disjoint_left.1 hd hi)
      · simp only [c, if_neg hi]
        exact (h1 i hi).symm
    all_goals simp
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Conjugation by a product of unitaries commutes with the inclusion of volumes. -/
theorem productOp_conj_includeOp {X : Finset V} (h : X ⊆ Λ)
    (w : ∀ x, Matrix.unitaryGroup (Fin (d x)) ℂ) (a : VolumeOp d X) :
    productOp (fun x : Λ => (w x : Matrix (Fin (d x)) (Fin (d x)) ℂ)) * includeOp h a *
        star (productOp (fun x : Λ => (w x : Matrix (Fin (d x)) (Fin (d x)) ℂ))) =
      includeOp h (productOp (fun x : X => (w x : Matrix (Fin (d x)) (Fin (d x)) ℂ)) * a *
        star (productOp (fun x : X => (w x : Matrix (Fin (d x)) (Fin (d x)) ℂ)))) := by
  have hY : Λ \ X ⊆ Λ := Finset.sdiff_subset
  rw [productOp_eq_mul h hY Finset.disjoint_sdiff (Finset.union_sdiff_of_subset h)]
  set P := productOp fun x : X => (w x : Matrix (Fin (d x)) (Fin (d x)) ℂ)
  set Q := productOp fun x : ↥(Λ \ X) => (w x : Matrix (Fin (d x)) (Fin (d x)) ℂ) with hQ
  have hQQ : includeOp hY Q * star (includeOp hY Q) = 1 := by
    rw [← includeHom_apply, ← map_star, ← map_mul, hQ, star_productOp, productOp_mul]
    simp only [Matrix.mem_unitaryGroup_iff.1 (w _).2, productOp_one, map_one]
  have hc : Commute (includeOp hY Q) (includeOp h a) :=
    (isLocalNet_volumeNet Λ).commute Finset.sdiff_disjoint _ (includeOp_mem_volumeNet hY Q) _
      (includeOp_mem_volumeNet h a)
  rw [star_mul, mul_assoc (includeOp h P), hc.eq, ← mul_assoc (includeOp h P), mul_assoc,
    ← mul_assoc (includeOp hY Q), hQQ, one_mul]
  simp only [← includeHom_apply, map_mul, map_star]

end ProductOp

variable {A : Type*} [CStarAlgebra A] {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}

namespace IsQuasiLocalAlgebra

/-- A star homomorphism of C*-algebras is continuous. -/
private theorem continuous_starAlgHom {B C : Type*} [CStarAlgebra B] [CStarAlgebra C]
    (f : B →⋆ₐ[ℂ] C) : Continuous f :=
  AddMonoidHomClass.continuous_of_bound f 1 fun a => by
    simpa using NonUnitalStarAlgHom.norm_apply_le f a

/-- Two star homomorphisms from a quasi-local algebra that agree on every finite volume are
equal. -/
theorem hom_ext {B : Type*} [CStarAlgebra B] (hι : IsQuasiLocalAlgebra d ι)
    {f g : A →⋆ₐ[ℂ] B} (h : ∀ X a, f (ι X a) = g (ι X a)) : f = g := by
  refine DFunLike.coe_injective ((continuous_starAlgHom f).ext_on hι.dense
    (continuous_starAlgHom g) fun x hx => ?_)
  obtain ⟨X, a, rfl⟩ := Set.mem_iUnion.1 hx
  exact h X a

/-- The inner automorphisms of the products of unitaries over growing volumes converge on every
element to a star homomorphism, which on each volume is conjugation by its product. -/
theorem exists_siteHom (hι : IsQuasiLocalAlgebra d ι)
    (w : ∀ x, Matrix.unitaryGroup (Fin (d x)) ℂ) :
    ∃ α : A →⋆ₐ[ℂ] A, ∀ (X : Finset V) (a : VolumeOp d X), α (ι X a) =
      ι X (productOp (fun x : X => (w x : Matrix (Fin (d x)) (Fin (d x)) ℂ)) * a *
        star (productOp (fun x : X => (w x : Matrix (Fin (d x)) (Fin (d x)) ℂ)))) := by
  set W : Finset V → A := fun Λ =>
    ι Λ (productOp fun x : Λ => (w x : Matrix (Fin (d x)) (Fin (d x)) ℂ)) with hW
  have hWu : ∀ Λ, W Λ ∈ unitary A := fun Λ => by
    refine Unitary.map_mem (ι Λ) ⟨?_, ?_⟩
    · simp only [star_productOp, productOp_mul, Matrix.mem_unitaryGroup_iff'.1 (w _).2,
        productOp_one]
    · simp only [star_productOp, productOp_mul, Matrix.mem_unitaryGroup_iff.1 (w _).2,
        productOp_one]
  let AdW : Finset V → A ≃⋆ₐ[ℂ] A := fun Λ => Unitary.conjStarAlgAut ℂ A ⟨W Λ, hWu Λ⟩
  have hAd : ∀ Λ x, AdW Λ x = W Λ * x * star (W Λ) := fun Λ x =>
    Unitary.conjStarAlgAut_apply _ _
  have hnorm : ∀ Λ x, ‖AdW Λ x‖ = ‖x‖ := fun Λ x => StarAlgEquiv.norm_map (AdW Λ) x
  have hloc : ∀ (X Λ : Finset V), X ⊆ Λ → ∀ a : VolumeOp d X, AdW Λ (ι X a) =
      ι X (productOp (fun x : X => (w x : Matrix (Fin (d x)) (Fin (d x)) ℂ)) * a *
        star (productOp (fun x : X => (w x : Matrix (Fin (d x)) (Fin (d x)) ℂ)))) := by
    intro X Λ h a
    rw [hAd, hW, ← hι.apply_includeOp h a]
    simp only [← map_star, ← map_mul]
    rw [productOp_conj_includeOp h w a, hι.apply_includeOp]
  have hconv : ∀ x, ∃ y, Tendsto (fun Λ => AdW Λ x) atTop (𝓝 y) := by
    intro x
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
    obtain ⟨z, hz, hxz⟩ := Metric.mem_closure_iff.1 (hι.dense x) (ε / 2) (half_pos hε)
    obtain ⟨X, a, rfl⟩ := Set.mem_iUnion.1 hz
    rw [dist_eq_norm] at hxz
    refine ⟨X, fun Λ hΛ => ?_⟩
    rw [dist_eq_norm, show AdW Λ x - AdW X x = AdW Λ (x - ι X a) - AdW X (x - ι X a) by
      rw [map_sub, map_sub, hloc X Λ hΛ, hloc X X subset_rfl]; abel]
    exact (norm_sub_le _ _).trans_lt (by rw [hnorm, hnorm]; linarith)
  choose α hα using hconv
  refine ⟨
    { toFun := α
      map_one' := tendsto_nhds_unique (hα 1) (by simp)
      map_mul' := fun x y => tendsto_nhds_unique (hα (x * y)) (by
        simpa [map_mul] using (hα x).mul (hα y))
      map_zero' := tendsto_nhds_unique (hα 0) (by simp)
      map_add' := fun x y => tendsto_nhds_unique (hα (x + y)) (by
        simpa [map_add] using (hα x).add (hα y))
      commutes' := fun r => tendsto_nhds_unique (hα _) (by simp [AlgHomClass.commutes])
      map_star' := fun x => tendsto_nhds_unique (hα (star x)) (by
        simpa [map_star] using (hα x).star) }, fun X a => ?_⟩
  exact tendsto_nhds_unique (hα _)
    (tendsto_const_nhds.congr' ((eventually_ge_atTop X).mono fun Λ h => (hloc X Λ h a).symm))

/-- A family of unitaries, one at every site, gives an automorphism that is conjugation by their
product on every finite volume. -/
theorem exists_siteAut (hι : IsQuasiLocalAlgebra d ι)
    (w : ∀ x, Matrix.unitaryGroup (Fin (d x)) ℂ) :
    ∃ α : A ≃⋆ₐ[ℂ] A, ∀ (X : Finset V) (a : VolumeOp d X), α (ι X a) =
      ι X (productOp (fun x : X => (w x : Matrix (Fin (d x)) (Fin (d x)) ℂ)) * a *
        star (productOp (fun x : X => (w x : Matrix (Fin (d x)) (Fin (d x)) ℂ)))) := by
  obtain ⟨α, hα⟩ := hι.exists_siteHom w
  obtain ⟨α', hα'⟩ := hι.exists_siteHom fun x => star (w x)
  refine ⟨StarAlgEquiv.ofStarAlgHom α α' (hι.hom_ext fun X a => ?_) (hι.hom_ext fun X a => ?_),
    hα⟩
  all_goals
    have hstar : ∀ x, ((star (w x) : Matrix.unitaryGroup (Fin (d x)) ℂ) :
        Matrix (Fin (d x)) (Fin (d x)) ℂ) = star (w x : Matrix (Fin (d x)) (Fin (d x)) ℂ) :=
      fun _ => rfl
    simp only [StarAlgHom.comp_apply, hα, hα', hstar, star_productOp, star_star]
    refine congrArg (ι X) ?_
    simp only [← mul_assoc, productOp_mul, Matrix.mem_unitaryGroup_iff'.1 (w _).2,
      Matrix.mem_unitaryGroup_iff.1 (w _).2, productOp_one, one_mul]
    simp only [mul_assoc, productOp_mul, Matrix.mem_unitaryGroup_iff'.1 (w _).2,
      Matrix.mem_unitaryGroup_iff.1 (w _).2, productOp_one, mul_one]

/-! ### Regions -/

/-- The generators of the algebra of a set of sites. -/
theorem apply_mem_regionAlgebra (hι : IsQuasiLocalAlgebra d ι) {Γ : Set V} {X : Finset V}
    (h : (X : Set V) ⊆ Γ) (a : VolumeOp d X) : ι X a ∈ hι.regionAlgebra Γ :=
  StarSubalgebra.le_topologicalClosure _
    (StarAlgebra.subset_adjoin ℂ _ (Set.mem_iUnion₂.2 ⟨X, h, a, rfl⟩))

/-- The algebra of a set of sites is closed. -/
theorem isClosed_regionAlgebra (hι : IsQuasiLocalAlgebra d ι) (Γ : Set V) :
    IsClosed (hι.regionAlgebra Γ : Set A) :=
  StarSubalgebra.isClosed_topologicalClosure _

/-- A closed star subalgebra that holds the finite volumes of a set of sites holds its algebra. -/
theorem regionAlgebra_le (hι : IsQuasiLocalAlgebra d ι) {Γ : Set V} {C : StarSubalgebra ℂ A}
    (hC : IsClosed (C : Set A))
    (h : ∀ X : Finset V, (X : Set V) ⊆ Γ → ∀ a, ι X a ∈ C) : hι.regionAlgebra Γ ≤ C :=
  StarSubalgebra.topologicalClosure_minimal
    (StarAlgebra.adjoin_le fun x hx => by
      obtain ⟨X, hX, a, rfl⟩ := Set.mem_iUnion₂.1 hx
      exact h X hX a) hC

/-- The algebra of a larger set of sites is larger. -/
theorem regionAlgebra_mono (hι : IsQuasiLocalAlgebra d ι) {Γ Γ' : Set V} (h : Γ ⊆ Γ') :
    hι.regionAlgebra Γ ≤ hι.regionAlgebra Γ' :=
  hι.regionAlgebra_le (hι.isClosed_regionAlgebra _) fun _ hX a =>
    hι.apply_mem_regionAlgebra (hX.trans h) a

/-- A star homomorphism that maps the finite volumes of a set of sites into its algebra maps the
algebra into itself. -/
theorem map_mem_regionAlgebra (hι : IsQuasiLocalAlgebra d ι) {Γ : Set V} (f : A →⋆ₐ[ℂ] A)
    (h : ∀ X : Finset V, (X : Set V) ⊆ Γ → ∀ a, f (ι X a) ∈ hι.regionAlgebra Γ) {x : A}
    (hx : x ∈ hι.regionAlgebra Γ) : f x ∈ hι.regionAlgebra Γ :=
  hι.regionAlgebra_le (C := (hι.regionAlgebra Γ).comap f)
    ((hι.isClosed_regionAlgebra Γ).preimage (continuous_starAlgHom f)) h hx

/-- The centralizer of the finite volumes of `Γ'` holds the algebra of a disjoint set of sites. -/
private theorem regionAlgebra_le_centralizer (hι : IsQuasiLocalAlgebra d ι) {Γ : Set V}
    {S : Set A} (hS : ∀ X : Finset V, (X : Set V) ⊆ Γ → ∀ a, ∀ y ∈ S, Commute y (ι X a))
    (hS' : ∀ y ∈ S, star y ∈ S) : hι.regionAlgebra Γ ≤ StarSubalgebra.centralizer ℂ S := by
  refine hι.regionAlgebra_le (Set.isClosed_centralizer _) fun X hX a => ?_
  rw [StarSubalgebra.mem_centralizer_iff]
  exact fun y hy => ⟨hS X hX a y hy, hS X hX a _ (hS' y hy)⟩

/-- The algebras of disjoint sets of sites commute. -/
theorem commute_of_mem_regionAlgebra (hι : IsQuasiLocalAlgebra d ι) {Γ Γ' : Set V}
    (hΓ : Disjoint Γ Γ') {a b : A} (ha : a ∈ hι.regionAlgebra Γ) (hb : b ∈ hι.regionAlgebra Γ') :
    Commute a b := by
  have h1 : ∀ X : Finset V, (X : Set V) ⊆ Γ' → ∀ c, Commute (ι X c) a := by
    intro X hX c
    have := hι.regionAlgebra_le_centralizer (S := Set.range (ι X)) (Γ := Γ)
      (fun Y hY e y hy => by
        obtain ⟨c, rfl⟩ := hy
        exact hι.commute_apply (Finset.disjoint_coe.1 ((hΓ.mono hY hX).symm)) c e)
      (fun y hy => by
        obtain ⟨c, rfl⟩ := hy
        exact ⟨star c, map_star _ _⟩) ha
    exact ((StarSubalgebra.mem_centralizer_iff ℂ).1 this _ ⟨c, rfl⟩).1
  have h2 := hι.regionAlgebra_le_centralizer (S := (hι.regionAlgebra Γ : Set A)) (Γ := Γ')
    (fun X hX c y hy => by
      have := hι.regionAlgebra_le_centralizer (S := Set.range (ι X)) (Γ := Γ)
        (fun Y hY e y hy => by
          obtain ⟨c, rfl⟩ := hy
          exact hι.commute_apply (Finset.disjoint_coe.1 ((hΓ.mono hY hX).symm)) c e)
        (fun y hy => by
          obtain ⟨c, rfl⟩ := hy
          exact ⟨star c, map_star _ _⟩) hy
      exact ((StarSubalgebra.mem_centralizer_iff ℂ).1 this _ ⟨c, rfl⟩).1.symm)
    (fun y hy => star_mem hy) hb
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).1 h2 a ha).1

open scoped Classical in
/-- The algebras of a set of sites and of its complement generate the whole algebra. -/
theorem eq_top_of_regionAlgebra_le (hι : IsQuasiLocalAlgebra d ι) {Γ : Set V}
    {C : StarSubalgebra ℂ A} (hC : IsClosed (C : Set A)) (h : hι.regionAlgebra Γ ≤ C)
    (h' : hι.regionAlgebra Γᶜ ≤ C) : C = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  refine (closure_minimal ?_ hC) (hι.dense x)
  refine Set.iUnion_subset fun X => ?_
  rintro _ ⟨a, rfl⟩
  have hXm : ({x ∈ X | x ∈ Γ} : Finset V) ⊆ X := Finset.filter_subset _ _
  have hYm : ({x ∈ X | x ∉ Γ} : Finset V) ⊆ X := Finset.filter_subset _ _
  have hunit : ∀ u v : ∀ x : X, Fin (d x),
      ι X (productOp fun x => Matrix.single (u x) (v x) 1) ∈ C := by
    intro u v
    rw [productOp_eq_mul hXm hYm (Finset.disjoint_filter_filter_not _ _ _)
      (Finset.filter_union_filter_not_eq _ _), map_mul, hι.apply_includeOp, hι.apply_includeOp]
    exact mul_mem (h (hι.apply_mem_regionAlgebra (fun y hy => (Finset.mem_filter.1 hy).2) _))
      (h' (hι.apply_mem_regionAlgebra (fun y hy => (Finset.mem_filter.1 hy).2) _))
  have ha : a = ∑ u, ∑ v, opMatrix a u v • productOp fun x => Matrix.single (u x) (v x) 1 := by
    have hsingle : ∀ u v : ∀ x : X, Fin (d x),
        opMatrix (productOp fun x => Matrix.single (u x) (v x) 1) = Matrix.single u v 1 := by
      intro u v
      ext p q
      rw [opMatrix_productOp]
      simp only [Matrix.single, Matrix.of_apply, Fintype.prod_ite_zero, Finset.prod_const_one,
        funext_iff, forall_and]
    refine opMatrix_injective ?_
    rw [show opMatrix (∑ u, ∑ v, opMatrix a u v •
        productOp fun x => Matrix.single (u x) (v x) 1) = ∑ u, ∑ v, opMatrix a u v •
        opMatrix (productOp fun x => Matrix.single (u x) (v x) 1) by simp [opMatrix]]
    simp only [hsingle, Matrix.smul_single, smul_eq_mul, mul_one]
    exact Matrix.matrix_eq_sum_single _
  rw [ha, map_sum]
  refine sum_mem fun u _ => ?_
  rw [map_sum]
  refine sum_mem fun v _ => ?_
  rw [map_smul]
  exact SMulMemClass.smul_mem _ (hunit u v)

/-! ### On-site actions -/

section OnSite

variable {n : ℕ} {G : Type*} [Group G] {κ : ∀ X : Finset V, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}

open scoped Classical in
/-- A unitary representation has exactly one on-site action on every set of sites. -/
theorem existsUnique_isOnSiteAction (hκ : IsQuasiLocalAlgebra (fun _ => n) κ)
    (U : G →* Matrix.unitaryGroup (Fin n) ℂ) (Γ : Set V) :
    ∃! β, hκ.IsOnSiteAction U Γ β := by
  choose β hβ using fun g => hκ.exists_siteAut fun x => if x ∈ Γ then U g else 1
  refine ⟨β, fun g X a => ?_, fun β' hβ' => funext fun g => ?_⟩
  · rw [hβ g X a]
    simp only [apply_ite (Subtype.val : Matrix.unitaryGroup (Fin n) ℂ → _),
      Matrix.UnitaryGroup.one_val]
  · refine DFunLike.coe_injective ?_
    have := congrArg DFunLike.coe (hκ.hom_ext (f := (β' g : A →⋆ₐ[ℂ] A))
      (g := (β g : A →⋆ₐ[ℂ] A)) fun X a => by
        simp only [StarAlgHom.coe_coe, hβ' g X a, hβ g X a,
          apply_ite (Subtype.val : Matrix.unitaryGroup (Fin n) ℂ → _),
          Matrix.UnitaryGroup.one_val])
    exact this

/-- An on-site action on the sites of `Γ` maps the algebra of every set of sites onto itself. -/
theorem IsOnSiteAction.image_regionAlgebra {hκ : IsQuasiLocalAlgebra (fun _ => n) κ}
    {U : G →* Matrix.unitaryGroup (Fin n) ℂ} {Γ : Set V} {β : G → A ≃⋆ₐ[ℂ] A}
    (hβ : hκ.IsOnSiteAction U Γ β) (g : G) (Γ' : Set V) :
    β g '' (hκ.regionAlgebra Γ' : Set A) = hκ.regionAlgebra Γ' := by
  classical
  have hmem : ∀ k x, x ∈ hκ.regionAlgebra Γ' → β k x ∈ hκ.regionAlgebra Γ' := fun k x hx =>
    hκ.map_mem_regionAlgebra (β k : A →⋆ₐ[ℂ] A) (fun X hX a => by
      show β k (κ X a) ∈ _
      rw [hβ k X a]
      exact hκ.apply_mem_regionAlgebra hX _) hx
  refine Set.Subset.antisymm (Set.image_subset_iff.2 fun x hx => hmem g x hx) fun x hx =>
    ⟨β g⁻¹ x, hmem _ x hx, ?_⟩
  have : ((β g : A →⋆ₐ[ℂ] A).comp (β g⁻¹ : A →⋆ₐ[ℂ] A)) = StarAlgHom.id ℂ A :=
    hκ.hom_ext fun X a => by
      show β g (β g⁻¹ (κ X a)) = κ X a
      rw [hβ g⁻¹ X a, hβ g X, star_productOp, star_productOp]
      congr 1
      simp only [← mul_assoc, productOp_mul]
      simp only [mul_assoc, productOp_mul]
      have h1 : ∀ x : X,
          (if (x : V) ∈ Γ then (U g : Matrix (Fin n) (Fin n) ℂ) else 1) *
            (if (x : V) ∈ Γ then (U g⁻¹ : Matrix (Fin n) (Fin n) ℂ) else 1) = 1 := fun x => by
        split_ifs
        · rw [← Matrix.UnitaryGroup.mul_val, ← map_mul, mul_inv_cancel, map_one,
            Matrix.UnitaryGroup.one_val]
        · rw [one_mul]
      simp only [h1, productOp_one, one_mul, ← star_mul, star_one, mul_one]
  exact DFunLike.congr_fun this x

end OnSite

end IsQuasiLocalAlgebra

end Quantum.Lattice
