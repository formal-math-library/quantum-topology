import Canon.Lemmas.AlgebraicTopology.CochainCup
import Canon.Lemmas.StableMappingClass.GroupCompletion.WeakEquivalence

/-!
# Chains of a map over the simplices of its base

For a map `p : E ⟶ B` of simplicial sets the chains over a simplex `σ` of `B` of dimension `n`
are the chains of `E ⊗ Δ[n]` supported on the simplices `(x, θ)` with `p x = B.map θ σ`, so the
faces of `σ` need no dependent equalities. A transfer is a family of such chains, two degrees up,
whose boundary is the alternating sum of the family on the faces.

## Main definitions

* `StableMappingClass.FibreTransfer.over`: the simplices over a simplex of the base.
* `StableMappingClass.FibreTransfer.faces`: the alternating sum of a family over the faces.
* `StableMappingClass.FibreTransfer.IsSurfaceFibration`: over every simplex the homology above
  degree one is that of an oriented closed surface, detected by a class of degree two.
* `StableMappingClass.FibreTransfer.IsTransfer`: transfers along a map to the base.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace StableMappingClass.FibreTransfer

variable {k : Type u} [CommRing k] {E E' B B' : SSet.{u}}

/-- The simplices of `E ⊗ Δ[n]` over a simplex of the base of dimension `n`. -/
def over (p : E ⟶ B) {n : ℕ} (σ : B _⦋n⦌) : (E ⊗ Δ[n] : SSet.{u}).Subcomplex where
  obj j := {s | p.app j s.1 = B.map (SSet.stdSimplex.objEquiv s.2).op σ}
  map {i j} g s hs := by
    change p.app j (E.map g s.1) = B.map ((g.unop ≫ SSet.stdSimplex.objEquiv s.2).op) σ
    rw [NatTrans.naturality_apply p g s.1, show p.app i s.1 = _ from hs, op_comp, B.map_comp]
    rfl

/-- Membership of the simplices over a simplex. -/
theorem mem_over_iff (p : E ⟶ B) {n : ℕ} (σ : B _⦋n⦌) {j : SimplexCategoryᵒᵖ}
    (s : (E ⊗ Δ[n] : SSet.{u}).obj j) :
    s ∈ (over p σ).obj j ↔ p.app j s.1 = B.map (SSet.stdSimplex.objEquiv s.2).op σ :=
  Iff.rfl

variable (E) in
/-- The map of `E ⊗ Δ[m]` to `E ⊗ Δ[n]` given by a map of the simplices. -/
abbrev push {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) : (E ⊗ Δ[m] : SSet.{u}) ⟶ E ⊗ Δ[n] :=
  E ◁ SSet.stdSimplex.map θ

/-- A map of subcomplexes takes supported chains to supported chains. -/
theorem chainMap_mem_supp {X Y : SSet.{u}} (f : X ⟶ Y) {A : X.Subcomplex} {C : Y.Subcomplex}
    {j : ℕ} (h : ∀ s ∈ A.obj (op ⦋j⦌), f.app _ s ∈ C.obj (op ⦋j⦌)) {c : Chains k X j}
    (hc : c ∈ supp A j) : chainMap f j c ∈ supp C j := by
  intro y hy
  classical
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hy)
  exact h x (hc hx)

/-- Chains over a face of a simplex are pushed to chains over the simplex. -/
theorem push_mem_over (p : E ⟶ B) {m n j : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (σ : B _⦋n⦌)
    {c : Chains k (E ⊗ Δ[m] : SSet.{u}) j} (hc : c ∈ supp (over p (B.map θ.op σ)) j) :
    chainMap (push E θ) j c ∈ supp (over p σ) j := by
  refine chainMap_mem_supp _ (fun s hs => ?_) hc
  change p.app _ s.1 = B.map ((SSet.stdSimplex.objEquiv s.2 ≫ θ).op) σ
  rw [show p.app _ s.1 = _ from hs, op_comp, B.map_comp]
  rfl

/-- The map along a composite of maps of simplices. -/
theorem push_comp {l m n : ℕ} (θ : ⦋l⦌ ⟶ ⦋m⦌) (θ' : ⦋m⦌ ⟶ ⦋n⦌) :
    push E (θ ≫ θ') = push E θ ≫ push E θ' :=
  (congrArg (E ◁ ·) (SSet.stdSimplex.map_comp θ θ')).trans
    (MonoidalCategory.whiskerLeft_comp _ _ _)

/-- The alternating sum of a family of chains over the faces of a simplex. -/
def faces {n j : ℕ} :
    (B' _⦋n⦌ → Chains k (E ⊗ Δ[n] : SSet.{u}) j) →ₗ[k]
      B' _⦋n + 1⦌ → Chains k (E ⊗ Δ[n + 1] : SSet.{u}) j :=
  LinearMap.pi fun σ => ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
    (chainMap (push E (SimplexCategory.δ i)) j ∘ₗ LinearMap.proj (B'.δ i σ))

/-- The value of the alternating sum over the faces. -/
theorem faces_apply {n j : ℕ} (T : B' _⦋n⦌ → Chains k (E ⊗ Δ[n] : SSet.{u}) j)
    (σ : B' _⦋n + 1⦌) :
    faces T σ = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      chainMap (push E (SimplexCategory.δ i)) j (T (B'.δ i σ)) := by
  simp only [faces, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  rfl

/-- The boundary of the sum over the faces is the sum over the faces of the boundaries. -/
theorem chainBoundary_faces {n j : ℕ} (T : B' _⦋n⦌ → Chains k (E ⊗ Δ[n] : SSet.{u}) (j + 1))
    (σ : B' _⦋n + 1⦌) :
    chainBoundary j (faces T σ) = faces (fun τ => chainBoundary j (T τ)) σ := by
  simp only [faces_apply, map_sum, map_zsmul, ← chainMap_chainBoundary]

/-- The sum over the faces taken twice vanishes. -/
theorem faces_faces {n j : ℕ} (T : B' _⦋n⦌ → Chains k (E ⊗ Δ[n] : SSet.{u}) j)
    (σ : B' _⦋n + 2⦌) : faces (faces T) σ = 0 := by
  let Φ : (Δ[n + 2] : SSet.{u}) _⦋n⦌ → Chains k (E ⊗ Δ[n + 2] : SSet.{u}) j := fun θ =>
    chainMap (push E (SSet.stdSimplex.objEquiv θ)) j
      (T (B'.map (SSet.stdSimplex.objEquiv θ).op σ))
  refine Eq.trans ?_ (AlgebraicTopology.alternating_faces_sq (Δ[n + 2] : SSet.{u}) n Φ
    (SSet.stdSimplex.objEquiv.symm (𝟙 _)))
  simp only [faces_apply, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun i _ => congrArg _ (Finset.sum_congr rfl fun l _ => congrArg _ ?_)
  rw [← chainMap_comp, ← push_comp]
  change chainMap (push E (SimplexCategory.δ l ≫ SimplexCategory.δ i)) j
      (T (B'.map (SimplexCategory.δ l).op (B'.map (SimplexCategory.δ i).op σ))) =
    chainMap (push E (SimplexCategory.δ l ≫ SimplexCategory.δ i ≫ 𝟙 _)) j
      (T (B'.map (SimplexCategory.δ l ≫ SimplexCategory.δ i ≫ 𝟙 _).op σ))
  rw [Category.comp_id, op_comp, B'.map_comp]
  rfl

/-- Sums over the faces of chains over simplices of the base lie over the simplex. -/
theorem faces_mem_over (p : E ⟶ B) (f : B' ⟶ B) {n j : ℕ}
    {T : B' _⦋n⦌ → Chains k (E ⊗ Δ[n] : SSet.{u}) j}
    (hT : ∀ τ, T τ ∈ supp (over p (f.app _ τ)) j) (σ : B' _⦋n + 1⦌) :
    faces T σ ∈ supp (over p (f.app _ σ)) j := by
  rw [faces_apply]
  refine Submodule.sum_mem _ fun i _ => zsmul_mem (push_mem_over p _ _ ?_) _
  have h : f.app _ (B'.δ i σ) = B.map (SimplexCategory.δ i).op (f.app _ σ) :=
    NatTrans.naturality_apply f _ σ
  exact h ▸ hT _

/-- The cochain of `E ⊗ Δ[n]` given by a cochain of `E`. -/
abbrev lift {n j : ℕ} (a : E _⦋j⦌ → k) : (E ⊗ Δ[n] : SSet.{u}) _⦋j⦌ → k :=
  SSet.pullCochain (fst E Δ[n]) a

/-- The value of a cochain of `E` does not change when a chain is pushed along simplices. -/
theorem value_push {m n j : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (a : E _⦋j⦌ → k)
    (c : Chains k (E ⊗ Δ[m] : SSet.{u}) j) :
    Finsupp.linearCombination k (lift a) (chainMap (push E θ) j c) =
      Finsupp.linearCombination k (lift a) c := by
  rw [← linearCombination_pullCochain]
  rfl

/-- The value on a sum over faces is the coboundary of the values. -/
theorem value_faces {n j : ℕ} (a : E _⦋j⦌ → k)
    (T : B' _⦋n⦌ → Chains k (E ⊗ Δ[n] : SSet.{u}) j) (σ : B' _⦋n + 1⦌) :
    Finsupp.linearCombination k (lift a) (faces T σ) =
      SSet.coboundary (fun τ => Finsupp.linearCombination k (lift a) (T τ)) σ := by
  simp only [faces_apply, map_sum, map_zsmul, value_push, SSet.coboundary]

/-- Over every simplex of the base the homology of `p` above degree one is that of an oriented
closed surface, detected by the class of `e`. -/
structure IsSurfaceFibration (p : E ⟶ B) (e : E _⦋2⦌ → k) : Prop where
  cocycle : SSet.coboundary e = 0
  fill : ∀ {n : ℕ} (σ : B _⦋n⦌) {j : ℕ} (c : Chains k (E ⊗ Δ[n] : SSet.{u}) (j + 3)),
    c ∈ supp (over p σ) (j + 3) → chainBoundary (j + 2) c = 0 →
      ∃ d ∈ supp (over p σ) (j + 4), chainBoundary (j + 3) d = c
  fill_two : ∀ {n : ℕ} (σ : B _⦋n⦌) (c : Chains k (E ⊗ Δ[n] : SSet.{u}) 2),
    c ∈ supp (over p σ) 2 → chainBoundary 1 c = 0 →
      Finsupp.linearCombination k (lift e) c = 0 →
      ∃ d ∈ supp (over p σ) 3, chainBoundary 2 d = c
  exists_cycle : ∀ v : B _⦋0⦌, ∃ c ∈ supp (over p v) 2,
    chainBoundary 1 c = 0 ∧ Finsupp.linearCombination k (lift e) c = 1

/-- A **transfer** of `p` along `f : B' ⟶ B` starting at the value `r` of `e`: chains over the
images of the simplices of `B'`, two degrees up, whose boundary is the sum over the faces. -/
structure IsTransfer (p : E ⟶ B) (e : E _⦋2⦌ → k) (r : k) (f : B' ⟶ B)
    (T : ∀ n, B' _⦋n⦌ → Chains k (E ⊗ Δ[n] : SSet.{u}) (n + 2)) : Prop where
  mem : ∀ n σ, T n σ ∈ supp (over p (f.app _ σ)) (n + 2)
  cycle : ∀ v, chainBoundary 1 (T 0 v) = 0
  boundary : ∀ n σ, chainBoundary (n + 2) (T (n + 1) σ) = faces (T n) σ
  value : ∀ v, Finsupp.linearCombination k (lift e) (T 0 v) = r

/-- Integration along a family of chains: a cochain evaluated on the family. -/
def integral {n : ℕ} (T : B' _⦋n⦌ → Chains k (E ⊗ Δ[n] : SSet.{u}) (n + 2)) :
    (E _⦋n + 2⦌ → k) →ₗ[k] B' _⦋n⦌ → k :=
  LinearMap.pi fun σ => LinearMap.applyₗ (T σ) ∘ₗ Finsupp.bilinearCombination k k ∘ₗ
    LinearMap.funLeft k k ((fst E Δ[n]).app (op ⦋n + 2⦌) : _ → _)

/-- The value of the integral. -/
theorem integral_apply {n : ℕ} (T : B' _⦋n⦌ → Chains k (E ⊗ Δ[n] : SSet.{u}) (n + 2))
    (a : E _⦋n + 2⦌ → k) (σ : B' _⦋n⦌) :
    integral T a σ = Finsupp.linearCombination k (lift a) (T σ) :=
  rfl

end StableMappingClass.FibreTransfer
