/-
Parallel copies of a surface in a product, and the classes that they carry.
-/
import Canon.Lemmas.SingularHomology.Basic
import Canon.Lemmas.SingularHomology.SurfaceClass
import Canon.Lemmas.TopManifold.FlatChart
import Canon.Lemmas.TopManifold.SubmanifoldBasic

/-!
# Parallel slices of a product

Let `Y` be a space whose whole carries a class `β` and let `p` run over finitely many distinct
points of a path-connected space `P`.  The slices `Y × {p i}` are disjoint and their inclusions
are homotopic, so together they carry the multiple of the image of `β` by their number.

* `AlgebraicTopology.singularHomology_map_slice_eq`: the inclusions of two slices agree on
  homology.
* `AlgebraicTopology.isSurfaceClass_slices`: the union of `n` slices carries `n` times the class.
* `TopManifold.IsProperSubmanifold.union`: the union of two disjoint proper submanifolds is one.
* `TopManifold.isProperSubmanifold_slices`: the union of finitely many slices is one.
-/

universe u

open CategoryTheory

namespace AlgebraicTopology

variable {Y P : Type u} [TopologicalSpace Y] [TopologicalSpace P]

/-- Two slices of a product with a path-connected space have the same image in homology. -/
theorem singularHomology_map_slice_eq [PathConnectedSpace P] (n : ℕ) (p q : P)
    (β : ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of Y)) :
    ((((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
        (⟨fun y => (y, p), continuous_id.prodMk continuous_const⟩ : C(Y, Y × P)))).hom β) =
      ((((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
          (⟨fun y => (y, q), continuous_id.prodMk continuous_const⟩ : C(Y, Y × P)))).hom β) := by
  obtain ⟨γ⟩ := PathConnectedSpace.joined p q
  have h : ContinuousMap.Homotopic
      (⟨fun y => (y, p), continuous_id.prodMk continuous_const⟩ : C(Y, Y × P))
      ⟨fun y => (y, q), continuous_id.prodMk continuous_const⟩ :=
    ⟨{ toFun := fun x => (x.2, γ x.1)
       continuous_toFun := continuous_snd.prodMk (γ.continuous.comp continuous_fst)
       map_zero_left := fun y => by simp
       map_one_left := fun y => by simp }⟩
  exact congrArg (fun k => k.hom β)
    (singularHomologyFunctor_map_eq_of_homotopic (ModuleCat.of ℤ (ULift.{u} ℤ)) n
      (X := TopCat.of Y) (Y := TopCat.of (Y × P)) (f := TopCat.ofHom _) (g := TopCat.ofHom _) h)

/-- `n` slices at distinct points carry `n` times the class of one slice. -/
theorem isSurfaceClass_slices [T2Space Y] [T2Space P] [PathConnectedSpace P]
    {β : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of Y)}
    (hβ : IsSurfaceClass (Set.univ : Set Y) β) (p₀ : P) {n : ℕ} (p : Fin n → P)
    (hp : Function.Injective p) :
    IsSurfaceClass ((Set.univ : Set Y) ×ˢ Set.range p)
      ((n : ℤ) • ((((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
          (⟨fun y => (y, p₀), continuous_id.prodMk continuous_const⟩ : C(Y, Y × P)))).hom β)) := by
  induction n with
  | zero =>
    rw [Set.range_eq_empty, Set.prod_empty, Nat.cast_zero, zero_smul]
    exact isSurfaceClass_empty_iff.2 rfl
  | succ n ih =>
    have h2 := hβ.map (⟨fun y => (y, p (Fin.last n)), continuous_id.prodMk continuous_const⟩ :
      C(Y, Y × P)) (isEmbedding_prodMkLeft _)
    rw [singularHomology_map_slice_eq 2 (p (Fin.last n)) p₀] at h2
    have hd : Disjoint ((Set.univ : Set Y) ×ˢ Set.range (p ∘ Fin.castSucc))
        ((fun y : Y => (y, p (Fin.last n))) '' Set.univ) := by
      refine Set.disjoint_left.2 ?_
      rintro ⟨y, q⟩ ⟨-, i, hi⟩ ⟨y', -, hy'⟩
      exact (Fin.castSucc_lt_last i).ne (hp (hi.trans (congrArg Prod.snd hy').symm))
    have hu := (ih (p ∘ Fin.castSucc) (hp.comp (Fin.castSucc_injective n))).union h2 hd
    have hset : (Set.univ : Set Y) ×ˢ Set.range (p ∘ Fin.castSucc) ∪
        (fun y : Y => (y, p (Fin.last n))) '' Set.univ = (Set.univ : Set Y) ×ˢ Set.range p := by
      ext ⟨y, q⟩
      simp [Fin.exists_fin_succ', eq_comm]
    rw [← hset, Nat.cast_succ, add_zsmul, one_zsmul]
    exact hu

end AlgebraicTopology

namespace TopManifold

variable {M : Type*} [TopologicalSpace M]

/-- The union of two disjoint proper submanifolds of the same dimension is a proper
submanifold. -/
theorem IsProperSubmanifold.union {n k : ℕ} [NeZero n] {S T : Set M}
    (hS : IsProperSubmanifold n k S) (hT : IsProperSubmanifold n k T) (hd : Disjoint S T) :
    IsProperSubmanifold n k (S ∪ T) := by
  refine ⟨hS.1, hS.2.1.union hT.2.1, ?_⟩
  have key : ∀ {A B : Set M}, IsProperSubmanifold n k A → IsClosed B → Disjoint A B →
      ∀ x ∈ A, HasFlatChartAt n k (A ∪ B) x ∨ HasBoundaryChartAt n k (A ∪ B) x := by
    intro A B hA hB hAB x hx
    have hxB : x ∈ Bᶜ := fun h => Set.disjoint_left.1 hAB hx h
    rcases hA.2.2 x hx with ⟨Φ, hxs, hΦ⟩ | ⟨hk, Φ, hxs, h0, hΦ⟩
    · refine Or.inl ⟨Φ.restrOpen Bᶜ hB.isOpen_compl, ⟨hxs, hxB⟩,
        image_source_inter_eq_of_mem_iff _ _ _ fun y hy => ?_⟩
      have hy' : y ∈ Φ.source ∧ y ∈ Bᶜ := hy
      change y ∈ A ∪ B ↔ Φ y ∈ coordPlane n k
      rw [← mem_iff_of_image_source_inter_eq Φ hΦ hy'.1]
      exact ⟨fun h => h.resolve_right hy'.2, Or.inl⟩
    · refine Or.inr ⟨hk, Φ.restrOpen Bᶜ hB.isOpen_compl, ⟨hxs, hxB⟩, h0,
        image_source_inter_eq_of_mem_iff _ _ _ fun y hy => ?_⟩
      have hy' : y ∈ Φ.source ∧ y ∈ Bᶜ := hy
      change y ∈ A ∪ B ↔ Φ y ∈ {y : EuclideanHalfSpace n | y.1 ∈ coordPlane n k}
      rw [← mem_iff_of_image_source_inter_eq Φ hΦ hy'.1]
      exact ⟨fun h => h.resolve_right hy'.2, Or.inl⟩
  rintro x (hx | hx)
  · exact key hS hT.2.1 hd x hx
  · rw [Set.union_comm]
    exact key hT hS.2.1 hd.symm x hx

/-- Finitely many slices of a product of charted spaces form a proper submanifold. -/
theorem isProperSubmanifold_slices {Y P : Type*} [TopologicalSpace Y] [TopologicalSpace P]
    [T1Space P] {k m : ℕ} [NeZero (k + m)]
    (hY : ∀ y : Y, ∃ ψ : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin k)), y ∈ ψ.source)
    (hP : ∀ p : P, ∃ φ : OpenPartialHomeomorph P (EuclideanSpace ℝ (Fin m)), p ∈ φ.source)
    {n : ℕ} (p : Fin n → P) (hp : Function.Injective p) :
    IsProperSubmanifold (k + m) k ((Set.univ : Set Y) ×ˢ Set.range p) := by
  induction n with
  | zero =>
    rw [Set.range_eq_empty, Set.prod_empty]
    exact isProperSubmanifold_empty (Nat.le_add_right k m)
  | succ n ih =>
    have hd : Disjoint ((Set.univ : Set Y) ×ˢ Set.range (p ∘ Fin.castSucc))
        ((Set.univ : Set Y) ×ˢ {p (Fin.last n)}) := by
      refine Set.disjoint_left.2 ?_
      rintro ⟨y, q⟩ ⟨-, i, hi⟩ ⟨-, hq⟩
      exact (Fin.castSucc_lt_last i).ne (hp (hi.trans hq))
    have hu := (ih (p ∘ Fin.castSucc) (hp.comp (Fin.castSucc_injective n))).union
      (isProperSubmanifold_prod_singleton (k := k) (m := m) hY (hP (p (Fin.last n)))) hd
    have hset : (Set.univ : Set Y) ×ˢ Set.range (p ∘ Fin.castSucc) ∪
        (Set.univ : Set Y) ×ˢ {p (Fin.last n)} = (Set.univ : Set Y) ×ˢ Set.range p := by
      ext ⟨y, q⟩
      simp [Fin.exists_fin_succ', eq_comm]
    rwa [hset] at hu

end TopManifold
