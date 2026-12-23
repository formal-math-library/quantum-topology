import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.UnitsPart
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.LevelKoszul

/-!
# The classes of Koszul cycles for commuting operators

Let `P` be a cube in an abelian category whose complex is exact in positive degrees. Let the
extension groups of its vertices be isomorphic to the pieces of a graded module, such that the
edges of the cube are commuting operators of degree two. Then the classes of the Koszul cycles of
these operators are the generalised eigenspaces on the extension groups of the cycles of degree
zero.

## Main definitions

* `StatementNotions.WebsterWilliamson.chainClasses`: the Koszul cycles and their classes.

## Main results

* `StatementNotions.WebsterWilliamson.exists_mem_chainClasses`: every cycle has a class.
* `StatementNotions.WebsterWilliamson.exists_mem_koszulCycles`: every class comes from a cycle.
* `StatementNotions.WebsterWilliamson.zero_mem_chainClasses_iff`: the cycles with the class zero are
  the boundaries.
-/

universe w v u

open CategoryTheory Abelian Limits TensorProduct WebsterWilliamson

noncomputable section

namespace StatementNotions.WebsterWilliamson

open Edge

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] {R : Type} [CommRing R]
  [Linear R A] {K : Type} [Field K] [Algebra R K] {L : A}

section Submodule

variable {C : CochainComplex A ℤ} (hC : ∀ p : ℤ, 0 < p → C.ExactAt p) (t : C ⟶ C)

variable (R K L) in
/-- The cycles of a complex and their classes. -/
def cycleClasses (α : K) {j n a : ℕ} (h : j + n = a) :
    Submodule K ((K ⊗[R] Ext (C.X j) L a) × (K ⊗[R] Ext (C.cycles (0 : ℕ)) L n)) :=
  (LinearMap.eqLocus (extPre R K (cyclesClass hC j) L h ∘ₗ LinearMap.snd K _ _)
    (extPre R K (Ext.mk₀ (C.iCycles j)) L (zero_add a) ∘ₗ LinearMap.fst K _ _)) ⊓
      ((extOperator C R K t L n).maxGenEigenspace α).comap (LinearMap.snd K _ _)

theorem mem_cycleClasses {α : K} {j n a : ℕ} {h : j + n = a} {x : K ⊗[R] Ext (C.X j) L a}
    {y : K ⊗[R] Ext (C.cycles (0 : ℕ)) L n} :
    (x, y) ∈ cycleClasses R K L hC t α h ↔ IsCycleClass hC t α h x y :=
  ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩

variable {m : ℕ} (hm : ∀ j : ℕ, m ≤ j → IsZero (C.X j)) {μ : ℤ → K} (hμ : Function.Injective μ)
  (ht : ∀ (j a : ℕ) (x : K ⊗[R] Ext (C.X j) L a),
    extPre R K (Ext.mk₀ (t.f j)) L (zero_add a) x = μ a • x) [Module.Flat R K]

include hC hm hμ ht in
theorem maxGenEigenspace_extOperator_eq_bot {n : ℕ} {α : K} (hα : ∀ j : ℕ, α ≠ μ (n + j : ℕ)) :
    (extOperator C R K t L n).maxGenEigenspace α = ⊥ := by
  let := HasDerivedCategory.standard A
  let T := extTower hC hm hμ ht
  refine (Submodule.eq_bot_iff _).2 fun y hy ↦ (extMaps R K _ L n).map_eq_zero_iff.1 ?_
  have h : extMaps R K _ L n y ∈ (T.op 0 (towerDegree n 0)).maxGenEigenspace α :=
    map_mem_maxGenEigenspace (extMaps R K _ L n).toLinearMap (fun y ↦ extMaps_extPre K _ L n y) hy
  exact (Submodule.mem_bot K).1
    (T.maxGenEigenspace_eq_bot (towerDegree n) (towerDegree_succ n) hα ▸ h)

end Submodule

section Koszul

variable {N : ℕ} {Y : Type*} [AddCommGroup Y] [Module K Y] {θ : Fin N → Module.End K Y}
  {G : ℤ → Submodule K Y} (hθ : ∀ s q, ∀ y ∈ G q, θ s y ∈ G (q + 2)) {l p : ℤ}

include hθ in
/-- The Koszul differential of chains. -/
theorem koszulMap_mem_koszulChains {x : Finset (Fin N) → Y} (hx : x ∈ koszulChains G (l + 1) p) :
    koszulMap θ x ∈ koszulChains G l p := by
  rw [mem_koszulChains] at hx ⊢
  have hc {B : Finset (Fin N)} {i : Fin N} (hi : i ∈ Bᶜ) :
      ((insert i B).card : ℤ) = B.card + 1 := by
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hi), Nat.cast_succ]
  refine fun B ↦ ⟨fun hB ↦ ?_, fun hB ↦ ?_⟩ <;> rw [koszulMap_apply]
  · refine sum_mem fun i hi ↦ zsmul_mem ?_ _
    have h := hθ i _ _ ((hx (insert i B)).1 (by rw [hc hi, hB]))
    rwa [show p - 2 * (l + 1) + 2 = p - 2 * l by ring] at h
  · exact Finset.sum_eq_zero fun i hi ↦ by
      rw [(hx (insert i B)).2 fun h ↦ hB (by rw [hc hi] at h; exact add_right_cancel h), map_zero,
        smul_zero]

end Koszul

section Chains

variable [HasFiniteBiproducts A] {N : ℕ} {P : Finset (Fin N) ⥤ A}
  (hP : ∀ p : ℤ, 0 < p → (cubeComplex.obj P).ExactAt p) (t : P ⟶ P) {j n a : ℕ} (h : j + n = a)
  {Y : Type*} [AddCommGroup Y] [Module K Y] {θ : Fin N → Module.End K Y}
  (τ : ∀ B : Finset (Fin N), Y →ₗ[K] K ⊗[R] Ext (P.obj B) L a)

/-- The chains for which the families of classes of the vertices are cycles, and their classes. -/
def chainClasses (α : K) :
    Submodule K ((Finset (Fin N) → Y) × (K ⊗[R] Ext (cubeCycles P) L n)) :=
  (cycleClasses R K L hP (cubeComplex.map t) α h).comap
    ((vertexSum R K P L a j ∘ₗ .pi fun B ↦ τ B ∘ₗ .proj B).prodMap .id)

theorem mem_chainClasses {α : K} {x : Finset (Fin N) → Y} {z : K ⊗[R] Ext (cubeCycles P) L n} :
    (x, z) ∈ chainClasses hP t h τ α ↔ IsCycleClass hP (cubeComplex.map t) α h
      (vertexSum R K P L a j fun B ↦ τ B (x B)) z :=
  mem_cycleClasses hP _

theorem zero_mem_chainClasses {α : K} {x : Finset (Fin N) → Y}
    (hx : ∀ B : Finset (Fin N), B.card = j → τ B (x B) = 0) : (x, 0) ∈ chainClasses hP t h τ α := by
  rw [mem_chainClasses, (vertexSum_eq_iff (y := 0)).2 fun B hB ↦ hx B (Nat.cast_inj.1 hB), map_zero]
  exact (mem_cycleClasses hP _).1 (zero_mem _)

omit [HasFiniteBiproducts A] in
theorem vertexDiff_congr {v v' : ∀ B : Finset (Fin N), K ⊗[R] Ext (P.obj B) L a}
    {B : Finset (Fin N)} (h : ∀ B' : Finset (Fin N), B'.card = B.card + 1 → v B' = v' B') :
    vertexDiff R K P L a v B = vertexDiff R K P L a v' B := by
  rw [vertexDiff, LinearMap.pi_apply, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun s hs ↦ congrArg (edgeSign s B • extRestrict R K _ L a ·)
    (h _ (Finset.card_insert_of_notMem (Finset.mem_compl.1 hs)))

variable {τ} (hτ : ∀ (B : Finset (Fin N)), ∀ s ∉ B, ∀ y,
    extRestrict R K (P.map (homOfLE (Finset.subset_insert s B))) L a (τ (insert s B) y) =
      τ B (θ s y))

include hτ in
omit [HasFiniteBiproducts A] in
/-- The edges of the cube give the Koszul differential. -/
theorem vertexDiff_eq (x : Finset (Fin N) → Y) (B : Finset (Fin N)) :
    vertexDiff R K P L a (fun B ↦ τ B (x B)) B = τ B (koszulMap θ x B) := by
  rw [koszulMap_apply, map_sum, vertexDiff, LinearMap.pi_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [map_zsmul, ← hτ B s (Finset.mem_compl.1 hs), edgeSign, Finset.filter_insert,
    if_neg (lt_irrefl s)]
  rfl

variable {μ : ℤ → K} (hμ : Function.Injective μ)
  (ht : ∀ (B : Finset (Fin N)) (a : ℕ) (x : K ⊗[R] Ext (P.obj B) L a),
    extRestrict R K (t.app B) L a x = μ a • x) [Module.Flat R K]

include hP hμ ht in
/-- The operator on the classes of the cycles has no other eigenvalues than the scalars of the
degrees. -/
theorem maxGenEigenspace_cubeOperator_eq_bot {α : K} (hα : ∀ j : ℕ, α ≠ μ (n + j : ℕ)) :
    (extOperator (cubeComplex.obj P) R K (cubeComplex.map t) L n).maxGenEigenspace α = ⊥ :=
  maxGenEigenspace_extOperator_eq_bot hP _ (isZero_cubeComplex P) hμ
    (fun _ _ x ↦ extRestrict_cubeComplex_map ht _ _ x) hα

include hμ ht in
theorem eq_zero_of_mem_chainClasses {z : K ⊗[R] Ext (cubeCycles P) L n}
    (hz : (0, z) ∈ chainClasses hP t h τ (μ a)) : z = 0 :=
  IsCycleClass.unique hP (isZero_cubeComplex P) hμ
    (fun _ _ x ↦ extRestrict_cubeComplex_map ht _ _ x) ((mem_chainClasses hP t h τ).1 hz)
      ((mem_chainClasses hP t h τ).1 (zero_mem _))

include hτ hμ ht in
/-- Every Koszul cycle has a class. -/
theorem exists_mem_chainClasses {x : Finset (Fin N) → Y} (hx : koszulMap θ x = 0) :
    ∃ z, (x, z) ∈ chainClasses hP t h τ (μ a) := by
  obtain ⟨z, hz⟩ := exists_vertexClass hP hμ ht h (fun B ↦ τ B (x B)) fun B _ ↦
    (vertexDiff_eq hτ x B).trans ((congrArg (fun y ↦ τ B (y B)) hx).trans (map_zero _))
  exact ⟨z, (mem_chainClasses hP t h τ).2 hz⟩

variable {G : ℤ → Submodule K Y} {p : ℤ} (hinj : ∀ B : Finset (Fin N), ∀ y ∈ G (p - 2 * B.card),
    τ B y = 0 → y = 0) (hsurj : ∀ (B : Finset (Fin N)) v, ∃ y ∈ G (p - 2 * B.card), τ B y = v)
  (hθ : ∀ s q, ∀ y ∈ G q, θ s y ∈ G (q + 2))

omit [HasFiniteBiproducts A] [Module.Flat R K] in
include hsurj in
theorem exists_mem_koszulChains (v : ∀ B : Finset (Fin N), K ⊗[R] Ext (P.obj B) L a) (j : ℕ) :
    ∃ x ∈ koszulChains G j p, ∀ B : Finset (Fin N), B.card = j → τ B (x B) = v B := by
  choose y hy hyv using hsurj
  refine ⟨fun B ↦ if B.card = j then y B (v B) else 0, mem_koszulChains.2 fun B ↦ ⟨fun hB ↦ ?_,
    fun hB ↦ if_neg fun h ↦ hB (congrArg Nat.cast h)⟩, fun B hB ↦ ?_⟩
  · exact hB ▸ (if_pos (Nat.cast_inj.1 hB)).symm ▸ hy B (v B)
  · exact (congrArg (τ B) (if_pos hB)).trans (hyv B _)

omit [HasFiniteBiproducts A] [Module.Flat R K] in
include hinj in
theorem eq_of_mem_koszulChains {x x' : Finset (Fin N) → Y} (hx : x ∈ koszulChains G j p)
    (hx' : x' ∈ koszulChains G j p)
    (h : ∀ B : Finset (Fin N), B.card = j → τ B (x B) = τ B (x' B)) : x = x' := by
  refine sub_eq_zero.1 (funext fun B ↦ ?_)
  have := mem_koszulChains.1 (sub_mem hx hx') B
  by_cases hB : B.card = j
  · refine hinj B _ (hB ▸ this.1 (congrArg Nat.cast hB)) ?_
    rw [Pi.sub_apply, map_sub, h B hB, sub_self]
  · exact this.2 fun h ↦ hB (Nat.cast_inj.1 h)

include hτ hμ ht hinj hsurj hθ in
/-- Every element of the eigenspace is the class of a Koszul cycle. -/
theorem exists_mem_koszulCycles {z : K ⊗[R] Ext (cubeCycles P) L n}
    (hz : z ∈ (extOperator (cubeComplex.obj P) R K (cubeComplex.map t) L n).maxGenEigenspace
      (μ a)) : ∃ x ∈ koszulCycles θ G j p, (x, z) ∈ chainClasses hP t h τ (μ a) := by
  obtain ⟨v, hv, hvz⟩ := exists_isCycleClass_vertexSum hP hμ ht h hz
  obtain ⟨x, hx, hxv⟩ := exists_mem_koszulChains hsurj v j
  refine ⟨x, ⟨hx, LinearMap.mem_ker.2 (funext fun B ↦ ?_)⟩, (mem_chainClasses hP t h τ).2 ?_⟩
  · have h₁ := mem_koszulChains.1 (koszulMap_mem_koszulChains hθ (l := j - 1)
      ((sub_add_cancel (j : ℤ) 1).symm ▸ hx)) B
    by_cases hB : B.card + 1 = j
    · have hB' : (B.card : ℤ) = j - 1 := by omega
      refine hinj B _ (hB' ▸ h₁.1 hB') ?_
      rw [← vertexDiff_eq hτ, vertexDiff_congr fun B' hB' ↦ hxv B' (by omega), hv B hB]
    · exact h₁.2 (by omega)
  · rwa [vertexSum_eq_iff.2 fun B hB ↦ hxv B (Nat.cast_inj.1 hB)]

include hτ hμ ht hinj hsurj hθ in
/-- The class of a Koszul cycle is zero if and only if it is a boundary. -/
theorem zero_mem_chainClasses_iff {x : Finset (Fin N) → Y} (hx : x ∈ koszulCycles θ G j p) :
    (x, 0) ∈ chainClasses hP t h τ (μ a) ↔
      x ∈ (koszulChains G (j + 1 : ℤ) p).map (koszulMap θ) := by
  refine (mem_chainClasses hP t h τ).trans ((isCycleClass_vertexSum_zero_iff hP hμ ht h
    fun B _ ↦ (vertexDiff_eq hτ x B).trans
      ((congrArg (fun y ↦ τ B (y B)) hx.2).trans (map_zero _))).trans ?_)
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨y, hy, hyv⟩ := exists_mem_koszulChains hsurj v (j + 1)
    rw [Nat.cast_succ] at hy
    refine ⟨y, hy, eq_of_mem_koszulChains hinj (koszulMap_mem_koszulChains hθ hy) hx.1
      fun B hB ↦ ?_⟩
    rw [← vertexDiff_eq hτ, vertexDiff_congr fun B' hB' ↦ hyv B' (by omega), hv B hB]
  · rintro ⟨y, -, rfl⟩
    exact ⟨fun B ↦ τ B (y B), fun B _ ↦ vertexDiff_eq hτ y B⟩

end Chains

end StatementNotions.WebsterWilliamson
