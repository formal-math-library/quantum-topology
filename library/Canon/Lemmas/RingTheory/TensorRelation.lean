/-
Tensor products of relations between algebras over two fields.
-/
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Tensor products of relations between algebras

Let `U` be an algebra over a field `K` and `U'` one over a ring `k`.  The pairs of an element of `U`
that can be specialised and of its specialisation are a subring of `U × U'`.  Such relations have
tensor products, and an identity in `U ⊗ W` between elements that can be specialised gives one in
`U' ⊗ W'`.

## Main definitions

* `Subring.IsSingleValued Γ`: the second member of a pair in `Γ` is determined by the first.
* `Subring.IsStable Γ₀ Γ`: the pairs in `Γ` have multiples by the pairs of scalars in `Γ₀`.
* `Subring.IsLattice Γ₀ Γ`: the first members are combinations, with coefficients in `Γ₀`, of a
  linearly independent family, and the second members are the corresponding combinations.
* `Subring.tensorRel K k Γ Δ`: the tensor product.

## Main results

* `Subring.IsLattice.isSingleValued_tensorRel`: the tensor product with a lattice is single-valued.
-/

open scoped TensorProduct

namespace Subring

variable {K k U U' W W' : Type*} [Field K] [CommRing k] [Ring U] [Algebra K U] [Ring U']
  [Algebra k U'] [Ring W] [Algebra K W] [Ring W'] [Algebra k W']

/-- The second member of a pair in `Γ` is determined by the first. -/
def IsSingleValued {R R' : Type*} [Ring R] [Ring R'] (Γ : Subring (R × R')) : Prop :=
  ∀ p ∈ Γ, p.1 = 0 → p.2 = 0

/-- Pairs with equal first members have equal second members. -/
theorem IsSingleValued.eq {R R' : Type*} [Ring R] [Ring R'] {Γ : Subring (R × R')}
    (h : Γ.IsSingleValued) {x : R} {y z : R'} (hy : (x, y) ∈ Γ) (hz : (x, z) ∈ Γ) : y = z :=
  sub_eq_zero.1 (h _ (sub_mem hy hz) (sub_self x))

/-- An equation between first members gives one between second members. -/
theorem IsSingleValued.congr {R R' : Type*} [Ring R] [Ring R'] {Γ : Subring (R × R')}
    (h : Γ.IsSingleValued) {x y : R} {x' y' : R'} (hx : (x, x') ∈ Γ) (hy : (y, y') ∈ Γ)
    (hxy : x = y) : x' = y' :=
  h.eq hx (hxy ▸ hy)

/-- The image of a relation under an algebra map of the second members. -/
def mapSnd {U'' : Type*} [Ring U''] [Algebra k U''] (Γ : Subring (U × U')) (g : U' →ₐ[k] U'') :
    Subring (U × U'') :=
  Γ.map ((RingHom.id U).prodMap g.toRingHom)

/-- The image of a pair. -/
theorem mk_mem_mapSnd {U'' : Type*} [Ring U''] [Algebra k U''] {Γ : Subring (U × U')}
    (g : U' →ₐ[k] U'') {x : U} {y : U'} (h : (x, y) ∈ Γ) : (x, g y) ∈ Γ.mapSnd g :=
  ⟨_, h, rfl⟩

/-- The image of a single-valued relation is single-valued. -/
theorem IsSingleValued.mapSnd {U'' : Type*} [Ring U''] [Algebra k U''] {Γ : Subring (U × U')}
    (h : Γ.IsSingleValued) (g : U' →ₐ[k] U'') : (Γ.mapSnd g).IsSingleValued := by
  rintro _ ⟨p, hp, rfl⟩ h0
  exact (congrArg g (h p hp h0)).trans (map_zero g)

/-- Products of pairs in a relation, member by member. -/
theorem mk_mul_mem {R R' : Type*} [Ring R] [Ring R'] {Γ : Subring (R × R')} {x y : R} {x' y' : R'}
    (h : (x, x') ∈ Γ) (h' : (y, y') ∈ Γ) : (x * y, x' * y') ∈ Γ :=
  mul_mem h h'

/-- Sums of two pairs in a relation, member by member. -/
theorem mk_add_mem {R R' : Type*} [Ring R] [Ring R'] {Γ : Subring (R × R')} {x y : R} {x' y' : R'}
    (h : (x, x') ∈ Γ) (h' : (y, y') ∈ Γ) : (x + y, x' + y') ∈ Γ :=
  add_mem h h'

/-- Sums of pairs in a relation, member by member. -/
theorem sum_mk_mem {R R' α : Type*} [Ring R] [Ring R'] {Γ : Subring (R × R')} {s : Finset α}
    {f : α → R} {g : α → R'} (h : ∀ a ∈ s, (f a, g a) ∈ Γ) :
    (∑ a ∈ s, f a, ∑ a ∈ s, g a) ∈ Γ := by
  have h' := sum_mem h
  rwa [show (∑ a ∈ s, (f a, g a)) = (_, _) from Prod.ext Prod.fst_sum Prod.snd_sum] at h'

/-- The pairs in `Γ` have multiples by the pairs of scalars in `Γ₀`. -/
def IsStable (Γ₀ : Subring (K × k)) (Γ : Subring (U × U')) : Prop :=
  ∀ c ∈ Γ₀, ∀ p ∈ Γ, (c.1 • p.1, c.2 • p.2) ∈ Γ

/-- The first members of the pairs in `Γ` are combinations, with coefficients in `Γ₀`, of a linearly
independent family, and the second members are the corresponding combinations. -/
def IsLattice (Γ₀ : Subring (K × k)) (Γ : Subring (U × U')) : Prop :=
  ∃ (ι : Type) (b : ι → U) (b' : ι → U'), LinearIndependent K b ∧ ∀ p ∈ Γ,
    ∃ c : ι →₀ K × k, (∀ i, c i ∈ Γ₀) ∧
      p = (c.sum fun i x => x.1 • b i, c.sum fun i x => x.2 • b' i)

/-- The image of a stable relation under an algebra map is stable. -/
theorem IsStable.mapSnd {U'' : Type*} [Ring U''] [Algebra k U''] {Γ₀ : Subring (K × k)}
    {Γ : Subring (U × U')} (h : IsStable Γ₀ Γ) (g : U' →ₐ[k] U'') :
    IsStable Γ₀ (Γ.mapSnd g) := by
  rintro c hc _ ⟨p, hp, rfl⟩
  exact ⟨_, h c hc p hp, Prod.ext rfl (map_smul g _ _)⟩

/-- The image of a lattice under an algebra map is a lattice. -/
theorem IsLattice.mapSnd {U'' : Type*} [Ring U''] [Algebra k U''] {Γ₀ : Subring (K × k)}
    {Γ : Subring (U × U')} (h : IsLattice Γ₀ Γ) (g : U' →ₐ[k] U'') :
    IsLattice Γ₀ (Γ.mapSnd g) := by
  obtain ⟨ι, b, b', hb, h⟩ := h
  refine ⟨ι, b, fun i => g (b' i), hb, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨c, hc, rfl⟩ := h p hp
  exact ⟨c, hc, Prod.ext rfl ((map_finsuppSum g c fun i x => x.2 • b' i).trans
    (Finset.sum_congr rfl fun i _ => map_smul g (c i).2 (b' i)))⟩

/-- A lattice over single-valued scalars is single-valued. -/
theorem IsLattice.isSingleValued {Γ₀ : Subring (K × k)} {Γ : Subring (U × U')}
    (h : IsLattice Γ₀ Γ) (h₀ : Γ₀.IsSingleValued) : Γ.IsSingleValued := by
  obtain ⟨ι, b, b', hb, h⟩ := h
  intro p hp hp0
  obtain ⟨c, hc, rfl⟩ := h p hp
  exact Finset.sum_eq_zero fun i hi => (congrArg (· • b' i)
    (h₀ _ (hc i) (linearIndependent_iff'.1 hb c.support _ hp0 i hi))).trans (zero_smul k _)

/-- A multiplicative set with the negatives of its members generates the ring of their sums. -/
theorem closure_submonoid_induction {R : Type*} [Ring R] {M : Submonoid R} (hM : ∀ x ∈ M, -x ∈ M)
    {P : R → Prop} (zero : P 0) (mem : ∀ x ∈ M, P x) (add : ∀ x y, P x → P y → P (x + y)) {p : R}
    (hp : p ∈ closure (M : Set R)) : P p := by
  rw [mem_closure_iff, Submonoid.closure_eq, ← AddSubgroup.mem_toAddSubmonoid,
    AddSubgroup.closure_toAddSubmonoid] at hp
  induction hp using AddSubmonoid.closure_induction with
  | mem x hx => exact mem x (hx.elim id fun h => neg_neg x ▸ hM _ h)
  | zero => exact zero
  | add x y _ _ hx hy => exact add x y hx hy

section Multiples

variable (Γ₀ : Subring (K × k)) (Γ : Subring (U × U'))

/-- The multiples of the pairs in `Γ` by the pairs of scalars in `Γ₀`. -/
def scaledPairs : Submonoid (U × U') where
  carrier := {p | ∃ c ∈ Γ₀, ∃ a ∈ Γ, (c.1 • a.1, c.2 • a.2) = p}
  one_mem' := ⟨1, one_mem Γ₀, 1, one_mem Γ, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨c, hc, a, ha, rfl⟩ ⟨d, hd, b, hb, rfl⟩
    exact ⟨c * d, mul_mem hc hd, a * b, mul_mem ha hb, Prod.ext (smul_mul_smul_comm _ _ _ _).symm
      (smul_mul_smul_comm _ _ _ _).symm⟩

/-- The relation that the multiples of the pairs in `Γ` generate. -/
def scale : Subring (U × U') :=
  closure (scaledPairs Γ₀ Γ)

variable {Γ₀ Γ}

/-- The multiples of the pairs in `Γ`. -/
theorem smul_mem_scale {c : K × k} (hc : c ∈ Γ₀) {a : U × U'} (ha : a ∈ Γ) :
    (c.1 • a.1, c.2 • a.2) ∈ scale Γ₀ Γ :=
  subset_closure ⟨c, hc, a, ha, rfl⟩

/-- The pairs in `Γ`. -/
theorem le_scale : Γ ≤ scale Γ₀ Γ := fun a ha => by
  simpa using smul_mem_scale (one_mem Γ₀) ha

/-- The relation consists of the sums of multiples of pairs. -/
theorem scale_induction {P : U × U' → Prop} (zero : P 0)
    (smul : ∀ c ∈ Γ₀, ∀ a ∈ Γ, P (c.1 • a.1, c.2 • a.2)) (add : ∀ x y, P x → P y → P (x + y)) {p}
    (hp : p ∈ scale Γ₀ Γ) : P p := by
  refine closure_submonoid_induction (M := scaledPairs Γ₀ Γ) ?_ zero ?_ add hp
  · rintro _ ⟨c, hc, a, ha, rfl⟩
    exact ⟨-c, neg_mem hc, a, ha, by simp⟩
  · rintro _ ⟨c, hc, a, ha, rfl⟩
    exact smul c hc a ha

/-- The relation is stable. -/
theorem isStable_scale : IsStable Γ₀ (scale Γ₀ Γ) := fun c hc p hp =>
  scale_induction (P := fun p => (c.1 • p.1, c.2 • p.2) ∈ scale Γ₀ Γ)
    (by simp only [Prod.fst_zero, Prod.snd_zero, smul_zero]; exact zero_mem _)
    (fun d hd a ha => by simpa [smul_smul] using smul_mem_scale (mul_mem hc hd) ha)
    (fun x y hx hy => by simpa using add_mem hx hy) hp

/-- A lattice remains one. -/
theorem IsLattice.scale (h : IsLattice Γ₀ Γ) : IsLattice Γ₀ (Subring.scale Γ₀ Γ) := by
  obtain ⟨ι, b, b', hb, h⟩ := h
  refine ⟨ι, b, b', hb, fun p hp => scale_induction (P := fun p => ∃ c : ι →₀ K × k,
    (∀ i, c i ∈ Γ₀) ∧ p = (c.sum fun i x => x.1 • b i, c.sum fun i x => x.2 • b' i))
    ⟨0, fun i => zero_mem _, by simp; rfl⟩ (fun d hd a ha => ?_) ?_ hp⟩
  · obtain ⟨c, hc, rfl⟩ := h a ha
    refine ⟨c.mapRange (d * ·) (mul_zero d), fun i => ?_, ?_⟩
    · rw [Finsupp.mapRange_apply]
      exact mul_mem hd (hc i)
    · rw [Finsupp.sum_mapRange_index (by simp), Finsupp.sum_mapRange_index (by simp)]
      simp [Finsupp.smul_sum, smul_smul]
  · rintro _ _ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
    refine ⟨c + d, fun i => add_mem (hc i) (hd i), ?_⟩
    rw [Finsupp.sum_add_index' (by simp) (by simp [add_smul]),
      Finsupp.sum_add_index' (by simp) (by simp [add_smul])]
    rfl

end Multiples

variable (K k) in
/-- The pairs of tensors of the members of pairs. -/
def pureTensors (Γ : Subring (U × U')) (Δ : Subring (W × W')) :
    Submonoid ((U ⊗[K] W) × (U' ⊗[k] W')) where
  carrier := {p | ∃ a ∈ Γ, ∃ b ∈ Δ, (a.1 ⊗ₜ b.1, a.2 ⊗ₜ b.2) = p}
  one_mem' := ⟨1, one_mem Γ, 1, one_mem Δ, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
    exact ⟨a * c, mul_mem ha hc, b * d, mul_mem hb hd, by simp⟩

variable (K k) in
/-- **The tensor product of two relations.** -/
def tensorRel (Γ : Subring (U × U')) (Δ : Subring (W × W')) :
    Subring ((U ⊗[K] W) × (U' ⊗[k] W')) :=
  closure (pureTensors K k Γ Δ)

variable {Γ : Subring (U × U')} {Δ : Subring (W × W')}

/-- Tensors of members of pairs are in the tensor product. -/
theorem tmul_mem_tensorRel {a : U × U'} (ha : a ∈ Γ) {b : W × W'} (hb : b ∈ Δ) :
    (a.1 ⊗ₜ[K] b.1, a.2 ⊗ₜ[k] b.2) ∈ tensorRel K k Γ Δ :=
  subset_closure ⟨a, ha, b, hb, rfl⟩

/-- The tensor product is monotone in the second relation. -/
theorem tensorRel_mono {Δ' : Subring (W × W')} (h : Δ ≤ Δ') :
    tensorRel K k Γ Δ ≤ tensorRel K k Γ Δ' := by
  refine closure_mono ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact ⟨a, ha, b, h hb, rfl⟩

/-- The tensor product of two relations consists of the sums of pairs of tensors. -/
theorem tensorRel_induction {P : (U ⊗[K] W) × (U' ⊗[k] W') → Prop} (zero : P 0)
    (tmul : ∀ a ∈ Γ, ∀ b ∈ Δ, P (a.1 ⊗ₜ b.1, a.2 ⊗ₜ b.2))
    (add : ∀ x y, P x → P y → P (x + y)) {p} (hp : p ∈ tensorRel K k Γ Δ) : P p := by
  refine closure_submonoid_induction (M := pureTensors K k Γ Δ) ?_ zero ?_ add hp
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨-a, neg_mem ha, b, hb, by simp [TensorProduct.neg_tmul]⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact tmul a ha b hb

/-- Two algebra maps that send the pairs of tensors into a relation send the tensor product into
it. -/
theorem map_mem_of_mem_tensorRel {X X' : Type*} [Ring X] [Algebra K X] [Ring X'] [Algebra k X']
    {Θ : Subring (X × X')} (f : U ⊗[K] W →ₐ[K] X) (f' : U' ⊗[k] W' →ₐ[k] X')
    (h : ∀ a ∈ Γ, ∀ b ∈ Δ, (f (a.1 ⊗ₜ b.1), f' (a.2 ⊗ₜ b.2)) ∈ Θ) {p}
    (hp : p ∈ tensorRel K k Γ Δ) : (f p.1, f' p.2) ∈ Θ :=
  tensorRel_induction (P := fun p => (f p.1, f' p.2) ∈ Θ)
    (by simp only [Prod.fst_zero, Prod.snd_zero, map_zero]; exact zero_mem _) h
    (fun x y hx hy => by simpa using add_mem hx hy) hp

/-- Algebra maps of the second factors that respect the relations respect the tensor products. -/
theorem map_id_mem_tensorRel {X X' : Type*} [Ring X] [Algebra K X] [Ring X'] [Algebra k X']
    {Θ : Subring (X × X')} (g : W →ₐ[K] X) (g' : W' →ₐ[k] X') (h : ∀ b ∈ Δ, (g b.1, g' b.2) ∈ Θ)
    {p} (hp : p ∈ tensorRel K k Γ Δ) :
    (Algebra.TensorProduct.map (AlgHom.id K U) g p.1,
      Algebra.TensorProduct.map (AlgHom.id k U') g' p.2) ∈ tensorRel K k Γ Θ :=
  map_mem_of_mem_tensorRel (Algebra.TensorProduct.map (AlgHom.id K U) g)
    (Algebra.TensorProduct.map (AlgHom.id k U') g')
    (fun _ ha b hb => tmul_mem_tensorRel ha (h b hb)) hp

/-- The exchange of the factors. -/
theorem comm_mem_tensorRel {p} (hp : p ∈ tensorRel K k Γ Δ) :
    (Algebra.TensorProduct.comm K U W p.1, Algebra.TensorProduct.comm k U' W' p.2) ∈
      tensorRel K k Δ Γ :=
  map_mem_of_mem_tensorRel (Algebra.TensorProduct.comm K U W).toAlgHom
    (Algebra.TensorProduct.comm k U' W').toAlgHom
    (fun _ ha _ hb => tmul_mem_tensorRel hb ha) hp

/-- Tensors with a third factor, associated to the right. -/
theorem assoc_mem_tensorRel {X X' : Type*} [Ring X] [Algebra K X] [Ring X'] [Algebra k X']
    {Θ : Subring (X × X')} {p} (hp : p ∈ tensorRel K k Γ Δ) {b : X × X'} (hb : b ∈ Θ) :
    (Algebra.TensorProduct.assoc K K K U W X (p.1 ⊗ₜ b.1),
      Algebra.TensorProduct.assoc k k k U' W' X' (p.2 ⊗ₜ b.2)) ∈
        tensorRel K k Γ (tensorRel K k Δ Θ) := by
  refine tensorRel_induction (P := fun p => (Algebra.TensorProduct.assoc K K K U W X (p.1 ⊗ₜ b.1),
    Algebra.TensorProduct.assoc k k k U' W' X' (p.2 ⊗ₜ b.2)) ∈ tensorRel K k Γ (tensorRel K k Δ Θ))
    (by simp [← Prod.zero_eq_mk, zero_mem]) (fun a ha d hd => ?_) (fun x y hx hy => ?_) hp
  · exact tmul_mem_tensorRel ha (tmul_mem_tensorRel hd hb)
  · simpa [TensorProduct.add_tmul] using add_mem hx hy

variable {Γ₀ : Subring (K × k)}

/-- The tensor product with a stable relation is stable. -/
theorem IsStable.tensorRel (hΔ : IsStable Γ₀ Δ) : IsStable Γ₀ (tensorRel K k Γ Δ) := by
  intro c hc p hp
  refine tensorRel_induction (P := fun p => (c.1 • p.1, c.2 • p.2) ∈ Subring.tensorRel K k Γ Δ)
    (by simp only [Prod.fst_zero, Prod.snd_zero, smul_zero]; exact zero_mem _)
    (fun a ha b hb => ?_) (fun x y hx hy => by simpa using add_mem hx hy) hp
  rw [← TensorProduct.tmul_smul, ← TensorProduct.tmul_smul]
  exact tmul_mem_tensorRel ha (hΔ c hc b hb)

/-- **The tensor product of a lattice with a stable single-valued relation is single-valued.** -/
theorem IsLattice.isSingleValued_tensorRel (hΓ : IsLattice Γ₀ Γ) (hs : IsStable Γ₀ Δ)
    (hΔ : Δ.IsSingleValued) : (Subring.tensorRel K k Γ Δ).IsSingleValued := by
  classical
  obtain ⟨ι, b, b', hb, hΓ⟩ := hΓ
  have key : ∀ p ∈ Subring.tensorRel K k Γ Δ, ∃ w : ι →₀ W × W', (∀ i, w i ∈ Δ) ∧
      p = (w.sum fun i x => b i ⊗ₜ x.1, w.sum fun i x => b' i ⊗ₜ x.2) := by
    intro p hp
    refine tensorRel_induction (P := fun p => ∃ w : ι →₀ W × W', (∀ i, w i ∈ Δ) ∧
      p = (w.sum fun i x => b i ⊗ₜ x.1, w.sum fun i x => b' i ⊗ₜ x.2))
      ⟨0, fun i => zero_mem _, by simp; rfl⟩ (fun a ha d hd => ?_) ?_ hp
    · obtain ⟨c, hc, rfl⟩ := hΓ a ha
      refine ⟨c.mapRange (fun x => (x.1 • d.1, x.2 • d.2)) (by simp), fun i => ?_, ?_⟩
      · rw [Finsupp.mapRange_apply]
        exact hs _ (hc i) d hd
      · rw [Finsupp.sum_mapRange_index (by simp), Finsupp.sum_mapRange_index (by simp)]
        simp [Finsupp.sum, TensorProduct.sum_tmul, TensorProduct.smul_tmul]
    · rintro _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
      refine ⟨v + w, fun i => add_mem (hv i) (hw i), ?_⟩
      rw [Finsupp.sum_add_index' (by simp) (by simp [TensorProduct.tmul_add]),
        Finsupp.sum_add_index' (by simp) (by simp [TensorProduct.tmul_add])]
      rfl
  intro p hp h0
  obtain ⟨w, hw, rfl⟩ := key p hp
  obtain ⟨g, hg⟩ := (Finsupp.linearCombination K b).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hb)
  have hgb : ∀ i, g (b i) = Finsupp.single i 1 := fun i => by
    simpa using LinearMap.congr_fun hg (Finsupp.single i 1)
  have hw1 : ∀ i, (w i).1 = 0 := by
    intro i
    have h1 := congrArg (TensorProduct.lid K W)
      (congrArg ((Finsupp.lapply i ∘ₗ g).rTensor W) h0)
    rw [map_finsuppSum, map_finsuppSum, map_zero, map_zero] at h1
    have h2 : ¬ w i = 0 → (w i).1 = 0 := by
      simpa [hgb, Finsupp.single_apply, ite_smul, Finsupp.sum_ite_eq'] using h1
    exact (em (w i = 0)).elim (congrArg Prod.fst) h2
  refine Finset.sum_eq_zero fun i _ => ?_
  show b' i ⊗ₜ[k] (w i).2 = 0
  rw [hΔ _ (hw i) (hw1 i), TensorProduct.tmul_zero]

end Subring
